import TMAM.SixFivePrelift
import TMAM.SixFiveColumnDonors

namespace TMAM

set_option backward.isDefEq.respectTransparency true

-- The settlement proof uses the same moving-layer definitions as Physics.
local macro "physics%" n:ident : term =>
  let name := Lean.Name.num `_private.TMAM.Physics 0 |>.str "TMAM"
  let ns := if n.getId.toString == "landed_block" then name.str "ColumnRelabel" else name
  return Lean.mkIdent (ns.str n.getId.toString)

private def fixedAt (raw : Raw n Role) (height : Nat) (p : Site n) : Prop :=
  p ∈ (stationaryGroups (adhesionGroups raw height)).flatten

private theorem fixedAt_pair {raw : Raw n Role} {height : Nat} {p : Site n}
    (fixed : fixedAt raw height p) : (p,p) ∈ settlement raw height [] := by
  obtain ⟨g,hg,hp⟩ := List.mem_flatten.mp fixed
  exact settlement_keeps_fixed raw height [] hg hp

private theorem fixedAt_neighbor {raw : Raw n Role} {height : Nat} {p q : Site n}
    (fixed : fixedAt raw height p) (live : q ∈ occupied raw height)
    (edge : connected raw q p = true) : fixedAt raw height q := by
  obtain ⟨g,hg,hp⟩ := List.mem_flatten.mp fixed
  have domain := stationaryGroups_subset _ hg
  exact List.mem_flatten.mpr ⟨g,hg,adhesionGroups_closed raw height domain hp
    (.step live edge (.seed (adhesionGroups_occupied raw height domain hp) (by simp)))⟩

private theorem fixedAt_ground {raw : Raw n Role} {height : Nat} {p : Site n}
    (live : p ∈ occupied raw height) (row : p.z = 0) : fixedAt raw height p := by
  obtain ⟨g,hg,hp⟩ := adhesionGroups_cover raw height live
  exact List.mem_flatten.mpr ⟨g,stationaryGroups_ground _ hg (List.any_eq_true.mpr ⟨p,hp,beq_iff_eq.mpr row⟩),hp⟩

private theorem moving_row_has_block (raw : Raw n Role) (height : Nat) {p : Site n}
    (live : p ∈ occupied raw height) (moving : ¬ fixedAt raw height p) (ordinary : raw p ≠ .C) :
    ∃ g ∈ (physics% movingLayers) raw height (stationaryGroups (adhesionGroups raw height)).flatten, p ∈ g := by
  let fixed := (stationaryGroups (adhesionGroups raw height)).flatten
  let band := ((occupied raw height).filter (fun v => !fixed.contains v && raw v != .C)).filter (·.z == p.z)
  have mem : p ∈ band := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_filter.mpr ⟨live,?_⟩,by simp⟩
    simpa only [Bool.and_eq_true_iff,Bool.not_eq_true',List.contains_eq_mem,decide_eq_false_iff_not,bne_iff_ne]
      using And.intro (show ¬ _ ∈ fixed from moving) ordinary
  obtain ⟨g,hg,hp⟩ := components_cover band (connected raw) mem
  exact ⟨g,List.mem_flatMap.mpr ⟨p.z,List.mem_range.mpr ((occupied_iff _ _ _).mp live).1,hg⟩,hp⟩

private theorem moving_row_neighbor {raw : Raw n Role} {height : Nat} {g : Group n} {p q : Site n}
    (group : g ∈ (physics% movingLayers) raw height (stationaryGroups (adhesionGroups raw height)).flatten)
    (member : p ∈ g) (same : q.z = p.z) (live : q ∈ occupied raw height)
    (moving : ¬ fixedAt raw height q) (ordinary : raw q ≠ .C) (edge : connected raw q p = true) : q ∈ g := by
  let fixed := (stationaryGroups (adhesionGroups raw height)).flatten
  obtain ⟨row,_,hg⟩ := List.mem_flatMap.mp group
  let band := ((occupied raw height).filter (fun v => !fixed.contains v && raw v != .C)).filter (·.z == row)
  change g ∈ (physics% components) band (connected raw) at hg
  obtain ⟨seed,_,rfl⟩ := components_seed _ _ hg
  have pPath := (reach_iff _ _ _ _).mp member
  have inRow : p.z = row := beq_iff_eq.mp (List.mem_filter.mp (reaches_domain pPath)).2
  have qIn : q ∈ band := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_filter.mpr ⟨live,?_⟩,beq_iff_eq.mpr (same.trans inRow)⟩
    simpa only [Bool.and_eq_true_iff,Bool.not_eq_true',List.contains_eq_mem,decide_eq_false_iff_not,bne_iff_ne]
      using And.intro (show ¬ _ ∈ fixed from moving) ordinary
  exact (reach_iff _ _ _ _).mpr (.step qIn edge pPath)

private theorem moving_row_common_dest {raw : Raw n Role} {height : Nat} {g : Group n} {p d : Site n}
    (group : g ∈ (physics% movingLayers) raw height (stationaryGroups (adhesionGroups raw height)).flatten)
    (member : p ∈ g) (placed : (d,p) ∈ settlement raw height []) :
    ∀ q ∈ g, (⟨d.z,q.q⟩,q) ∈ settlement raw height [] := by
  let fixed := (stationaryGroups (adhesionGroups raw height)).flatten
  have nonempty : g ≠ [] := fun h => List.not_mem_nil (h ▸ member)
  obtain ⟨land,landed⟩ := (physics% landed_block) fixed _ [] group nonempty
  have fromBlock (v : Site n) (hv : v ∈ g) : (⟨land,v.q⟩,v) ∈ settlement raw height [] :=
    List.mem_append_right _ (landed v hv)
  have same := settlement_unique_destination raw height [] placed (fromBlock p member)
  have row : d.z = land := congrArg Site.z same
  intro q hq
  rw [row]
  exact fromBlock q hq

/-- Horizontal neighbours of a moving ordinary source land on the same row. A neighbouring crystal
cannot move with it. -/
theorem sixFive_moving_row_connected_origin {raw : Raw 6 Role} {p q d : Site 6}
    (placed : (d,p) ∈ settlement raw 5 []) (fell : d.z < p.z)
    (same : q.z = p.z) (live : q ∈ occupied raw 5) (edge : connected raw q p = true)
    (other : raw q ≠ .C) : (⟨d.z,q.q⟩,q) ∈ settlement raw 5 [] := by
  have moving : ¬ fixedAt raw 5 p := by
    intro fixed
    exact (Nat.ne_of_lt fell) (congrArg Site.z (settlement_unique_destination raw 5 [] placed (fixedAt_pair fixed)))
  have ordinary : raw p ≠ .C := fun hit => (Nat.ne_of_lt fell)
    (congrArg Site.z (settlement_crystal_fixed raw 5 [] placed hit))
  have present := settlement_preserves_occupied_source raw 5 placed
  have noFixed : ¬ fixedAt raw 5 q := fun h => moving
    (fixedAt_neighbor h present ((connected_symmetric raw q p).symm.trans edge))
  obtain ⟨g,hg,hp⟩ := moving_row_has_block raw 5 present moving ordinary
  exact moving_row_common_dest hg hp placed q (moving_row_neighbor hg hp same live noFixed other edge)

private theorem shiftPin_keeps (x : Skeleton sixFive) (row : Nat) (q : Fin 6)
    (fit : row < 4) (unbroken : ¬ pinDeletes x ⟨row,q⟩) :
    pinInput spatial x ⟨row+1,q⟩ = Grid.raw .empty x ⟨row,q⟩ := by
  let raw := Grid.raw .empty x
  have delete : (pinBroken sixFive raw).any (·.contains ⟨row,q⟩) = false := by
    cases found : (pinBroken sixFive raw).any (·.contains ⟨row,q⟩)
    · rfl
    · obtain ⟨g,hg,hp⟩ := List.any_eq_true.mp found
      exact (unbroken ⟨g,hg,List.contains_iff_mem.mp hp⟩).elim
  change (if row < 4 && !(pinBroken sixFive raw).any (·.contains ⟨row,q⟩) then raw ⟨row,q⟩ else .empty) = _
  rw [delete]
  exact ite_eq_left (by simp [fit])

private theorem pin_input_keeps_noncrystal (x : Skeleton sixFive) (row : Nat) (q : Fin 6)
    (fit : row < 4) (noncrystal : Grid.raw .empty x ⟨row,q⟩ ≠ .C) :
    pinInput spatial x ⟨row+1,q⟩ = Grid.raw .empty x ⟨row,q⟩ :=
  shiftPin_keeps x row q fit (fun ⟨_,hg,mem⟩ =>
    noncrystal (fusionGroups_sites_crystal _ _ (List.mem_filter.mp hg).1 mem))

/-- A row-one ordinary cell marked for removal supplied the new ground cell before the second pin. -/
def sixFiveDropMoving (first second : Skeleton sixFive) (q : Fin 6) : Bool :=
  decide (first 0 q = .empty ∧ first 1 q = .N ∧ second 0 q ≠ .empty)

private theorem moving_input_N (first : Skeleton sixFive) (q : Fin 6) (ordinary : first 1 q = .N) :
    pinInput spatial first ⟨2,q⟩ = .N := by
  have orig : Grid.raw .empty first ⟨1,q⟩ = .N := ordinary
  exact (pin_input_keeps_noncrystal first 1 q (by decide) (by rw [orig]; decide)).trans orig

private theorem pin_floor_read (x : Skeleton sixFive) (q : Fin 6) :
    pinInput spatial x ⟨0,q⟩ = (if x 0 q != .empty then .P else .empty) := rfl

private theorem shift_ground_origin_aux (input : Raw 6 Role) (after second : Skeleton sixFive) (q : Fin 6)
    (pref : ColumnPrefix after second) (srcN : input ⟨2,q⟩ = .N) (arrives : second 0 q ≠ .empty)
    (floor : input ⟨0,q⟩ = .empty) (aboveFloor : input ⟨1,q⟩ = .empty)
    (reads : ∀ {d s}, (d,s) ∈ settlement input 5 [] → (fit : d.z < 5) → after ⟨d.z,fit⟩ d.q = input s)
    (floorOrigin : after 0 q ≠ .empty → ∃ s, ((⟨0,q⟩ : Site 6),s) ∈ settlement input 5 []) :
    ((⟨0,q⟩ : Site 6),⟨2,q⟩) ∈ settlement input 5 [] := by
  have srcLive : (⟨2,q⟩ : Site 6) ∈ occupied input 5 := (occupied_iff _ _ _).mpr
    ⟨show 2 < 5 by decide, by rw [srcN]; decide⟩
  obtain ⟨d, hd⟩ := settlement_noncrystal_origin input 5 [] srcLive
    (by rw [srcN]; decide) (fun _ hg => (List.not_mem_nil hg).elim)
  have fit : d.z < 5 := Nat.lt_of_le_of_lt (settlement_nonascending input 5 [] hd) (show 2 < 5 by decide)
  have col : d.q = q := settlement_column input 5 [] hd
  have material := (reads hd fit).trans srcN
  obtain ⟨cap, _, prior, _⟩ := pref q
  have within : d.z < cap := by
    by_cases h : d.z < cap
    · exact h
    · have blank := (prior ⟨d.z,fit⟩).trans (ite_eq_right h)
      rw [col, blank] at material
      exact Role.noConfusion material
  obtain ⟨s, atFloor⟩ := floorOrigin (by
    rwa [prior, ite_eq_left (show (0 : Fin 5).val < cap by change 0 < cap; omega)])
  have sc : s.q = q := (settlement_column input 5 [] atFloor).symm
  have live := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source input 5 atFloor)).2
  have lower : 2 ≤ s.z := by
    rcases s with ⟨row,k⟩
    change k = q at sc
    subst k
    match row with
    | 0 => exact (live floor).elim
    | 1 => exact (live aboveFloor).elim
    | n+2 => exact Nat.le_add_left 2 n
  rcases Nat.eq_or_lt_of_le lower with eq | later
  · have point : s = ⟨2,q⟩ := by cases s; rw [Site.mk.injEq]; exact ⟨eq.symm, sc⟩
    rwa [point] at atFloor
  · exact (Nat.not_lt_zero _ (settlement_ordered input 5 [] _ hd _ atFloor sc.symm later)).elim

private theorem shiftFloorOrigin65 (input : Raw 6 Role) (q : Fin 6)
    (live : collapse sixFive .empty id input 5 [] 0 q ≠ .empty) :
    ∃ s, ((⟨0,q⟩ : Site 6),s) ∈ settlement input 5 [] := by
  change select Role.empty input (settlement input 5 []) ⟨0,q⟩ ≠ .empty at live
  obtain ⟨s, source, _⟩ := select_origin Role.empty input (settlement input 5 []) (p := ⟨0,q⟩) live
  exact ⟨s, source⟩

private theorem shift_ground_origin {first second : Skeleton sixFive} (pref : ColumnPrefix (pin spatial first) second)
    (q : Fin 6) (gap : first 0 q = .empty) (normal : first 1 q = .N) (arrives : second 0 q ≠ .empty) :
    ((⟨0,q⟩ : Site 6),⟨2,q⟩) ∈ settlement (pinInput spatial first) 5 [] := by
  let input := pinInput spatial first
  have floor : input ⟨0,q⟩ = .empty := (pin_floor_read first q).trans (by simp [gap])
  have old : Grid.raw .empty first ⟨0,q⟩ = .empty := gap
  have aboveFloor := (pin_input_keeps_noncrystal first 0 q (by decide) (by rw [old]; decide)).trans old
  exact shift_ground_origin_aux input (pin spatial first) second q pref (moving_input_N first q normal)
    arrives floor aboveFloor (fun h fit => (dite_eq_left fit).symm.trans (collapse_read_origin sixFive input 5 h fit).2)
    (shiftFloorOrigin65 input q)

/-- A marked row-one ordinary must have moved to the floor. Its ordinary neighbors move with it,
    and any neighboring crystal must be removed by the pin before settlement. -/
theorem sixFive_dropMoving_horizontal {first second : Skeleton sixFive}
    (chain : StackAppend (pin spatial first) second) (rules : A first) {p : Fin 6}
    (marked : sixFiveDropMoving first second p = true) :
    ∀ q, ringAdjacent p q = true →
      (first 1 q = .N → sixFiveDropMoving first second q = true) ∧
      (first 1 q = .C → pinDeletes first ⟨1,q⟩) := by
  let raw := Grid.raw .empty first
  let input := pinInput spatial first
  obtain ⟨gap, normal, arrives⟩ := of_decide_eq_true marked
  have pref : ColumnPrefix (pin spatial first) second := stackAppend_columnPrefix (sixFive_pin_K_of_A first rules) chain
  have placed : ((⟨0,p⟩ : Site 6),⟨2,p⟩) ∈ settlement input 5 [] := shift_ground_origin pref p gap normal arrives
  have nP : input ⟨2,p⟩ = .N := moving_input_N first p normal
  intro q near
  have bond (material : input ⟨2,q⟩ = .N ∨ input ⟨2,q⟩ = .C) :
      connected input ⟨2,q⟩ ⟨2,p⟩ = true := by
    rw [connected_symmetric input]
    rcases material with h | h <;> simp [connected, nP, h, near]
  constructor
  · intro other
    have nQ : input ⟨2,q⟩ = .N := moving_input_N first q other
    have liveQ : (⟨2,q⟩ : Site 6) ∈ occupied input 5 :=
      (occupied_iff input 5 _).mpr ⟨by change 2 < 5; decide, fun h => Role.noConfusion (nQ.symm.trans h)⟩
    have origin := sixFive_moving_row_connected_origin (raw := input) (q := ⟨2,q⟩) placed
      (show 0 < 2 by decide) rfl liveQ (bond (Or.inl nQ)) (fun h => Role.noConfusion (nQ.symm.trans h))
    have noFloor : first 0 q = .empty := by
      by_cases empty : first 0 q = .empty
      · exact empty
      · have needle := (pin_floor_read first q).trans (ite_eq_left (bne_iff_ne.mpr empty))
        have floor := fixedAt_ground ((occupied_iff input 5 (⟨0,q⟩ : Site 6)).mpr
          ⟨by change 0 < 5; decide, fun h => Role.noConfusion (needle.symm.trans h)⟩) rfl
        exact Nat.noConfusion (congrArg Site.z (settlement_unique_origin input 5 [] origin (fixedAt_pair floor)))
    have source := (collapse_read_origin sixFive input 5 origin (show 0 < 5 by decide)).1
    have liveRaw : Grid.raw .empty (pin spatial first) ⟨0,q⟩ ≠ .empty := ((occupied_iff _ _ _).mp source).2
    have kept := columnPrefix_keeps pref ⟨0,q⟩ liveRaw
    exact decide_eq_true ⟨noFloor, other, fun blank =>
      liveRaw (kept.symm.trans ((dite_eq_left (show 0 < 5 by decide)).trans blank))⟩
  · intro crystal
    apply Classical.byContradiction
    intro retained
    have onBase : raw ⟨0,q⟩ ≠ .empty := by
      intro empty
      obtain ⟨z, below, h, _⟩ := ((admissible_iff_column_rules first).mp rules).2.2.1
        1 (by decide) q crystal (by decide) empty
      have eq : z = 0 := by omega
      exact Role.noConfusion (h.symm.trans (eq ▸ empty))
    have baseKept : ¬ pinDeletes first ⟨0,q⟩ := by
      rintro ⟨g,hg,mem⟩
      have member := (List.mem_filter.mp hg).1
      have floor : raw ⟨0,q⟩ = .C := fusionGroups_sites_crystal _ _ member mem
      have bondC : fused raw ⟨1,q⟩ ⟨0,q⟩ = true := by
        simp [fused, connected, floor, show raw ⟨1,q⟩ = .C from crystal]
      exact retained ⟨g,hg,fusionGroups_closed_at_edge raw 5 member mem (show 1 < 5 by decide) bondC⟩
    have live0 : input ⟨0,q⟩ ≠ .empty := by
      change pinInput spatial first ⟨0,q⟩ ≠ .empty
      rw [pin_floor_read, ite_eq_left (bne_iff_ne.mpr (show first 0 q ≠ .empty from onBase))]
      decide
    have live1 : input ⟨1,q⟩ ≠ .empty := fun h => onBase ((shiftPin_keeps first 0 q (by decide) baseKept).symm.trans h)
    have cQ : input ⟨2,q⟩ = .C := (shiftPin_keeps first 1 q (by decide) retained).trans crystal
    have fixed0 := fixedAt_ground ((occupied_iff input 5 _).mpr ⟨show 0 < 5 by decide, live0⟩) rfl
    have fixed1 := stationary_cell_above input 5 0 q fixed0 ((occupied_iff input 5 _).mpr ⟨show 1 < 5 by decide, live1⟩)
    have fixed2 := stationary_cell_above input 5 1 q fixed1
      ((occupied_iff input 5 _).mpr ⟨show 2 < 5 by decide, by rw [cQ]; decide⟩)
    have srcP : (⟨2,p⟩ : Site 6) ∈ occupied input 5 :=
      (occupied_iff _ _ _).mpr ⟨show 2 < 5 by decide, by rw [nP]; decide⟩
    have fixedP := fixedAt_neighbor fixed2 srcP ((connected_symmetric input _ _) ▸ bond (Or.inr cQ))
    exact (by decide : (0 : Nat) ≠ 2)
      (congrArg Site.z (settlement_unique_destination input 5 [] placed (fixedAt_pair fixedP)))

private theorem row_member {raw : Raw n Role} {height row : Nat} {p : Site n}
    (live : p ∈ occupied raw height) (level : p.z = row) : p ∈ occupiedRow raw height row :=
  List.mem_filter.mpr ⟨live,beq_iff_eq.mpr level⟩

private theorem row_path_of_moving_block {raw : Raw n Role} {height : Nat} {g : Group n} {p q : Site n}
    (block : g ∈ (physics% movingLayers) raw height (stationaryGroups (adhesionGroups raw height)).flatten)
    (hp : p ∈ g) (hq : q ∈ g) : ConnectedIn (occupiedRow raw height p.z) (connected raw) p q := by
  obtain ⟨z,_,hg⟩ := List.mem_flatMap.mp block
  obtain ⟨seed,_,rfl⟩ := components_seed _ _ hg
  have path := connectedIn_trans ((reach_iff _ _ _ _).mp hp)
    (connectedIn_symm (fun a b h => connected_symmetric raw a b ▸ h) ((reach_iff _ _ _ _).mp hq))
  have level : p.z = z := beq_iff_eq.mp (List.mem_filter.mp (reaches_domain path)).2
  rw [level]
  clear hp hq level block
  unfold ConnectedIn at path ⊢
  induction path with
  | seed live hit => exact .seed (List.mem_filter.mpr ⟨(List.mem_filter.mp (List.mem_filter.mp live).1).1,
      (List.mem_filter.mp live).2⟩) hit
  | step live edge _ ih => exact .step (List.mem_filter.mpr ⟨(List.mem_filter.mp (List.mem_filter.mp live).1).1,
      (List.mem_filter.mp live).2⟩) edge ih

private theorem row_path_to_crystal {raw : Raw n Role} {height : Nat} {p t : Site n}
    (path : ConnectedIn (occupied raw height) (connected raw) p t) (target : raw t = .C) :
    ∃ q, raw q = .C ∧ ConnectedIn (occupiedRow raw height p.z) (connected raw) p q := by
  unfold ConnectedIn at path ⊢
  induction path with
  | @seed p live hit =>
    have eq : p = t := of_decide_eq_true hit
    exact ⟨p,eq ▸ target,.seed (row_member live rfl) (by simp)⟩
  | @step p q live edge rest ih =>
    by_cases crystal : raw p = .C
    · exact ⟨p,crystal,.seed (row_member live rfl) (by simp)⟩
    · have same : p.z = q.z := by
        simp [connected,crystal] at edge
        exact edge.1.2
      obtain ⟨u,hit,tail⟩ := ih
      exact ⟨u,hit,.step (row_member live rfl) edge (same ▸ tail)⟩

private theorem row_path_of_flat_group {raw : Raw n Role} {height : Nat} {g : Group n} {p q : Site n}
    (group : g ∈ adhesionGroups raw height) (hp : p ∈ g) (hq : q ∈ g)
    (flat : ∀ a ∈ g, a.z = p.z) : ConnectedIn (occupiedRow raw height p.z) (connected raw) p q := by
  have path := adhesionGroups_connectedIn raw height group hp hq
  unfold ConnectedIn at path ⊢
  induction path with
  | @seed a live atQ =>
    have same : a = q := of_decide_eq_true atQ
    exact .seed (row_member live (same.symm ▸ flat q hq)) atQ
  | @step a b live edge rest ih =>
    have inside := adhesionGroups_closed raw height group hq (.step live edge rest)
    have bInside := adhesionGroups_closed raw height group hq rest
    have same := flat b bInside
    exact .step (row_member live (flat a inside)) edge (same ▸ ih bInside (fun p hp => (flat p hp).trans same.symm))

private theorem fixed_row_foot {raw : Raw n Role} {height : Nat} {p : Site n}
    (positive : 0 < p.z) (fixed : fixedAt raw height p)
    (crystalFoot : ∀ q, raw ⟨p.z,q⟩ = .C → raw ⟨p.z-1,q⟩ ≠ .empty) :
    ∃ q, ConnectedIn (occupiedRow raw height p.z) (connected raw) p q ∧ raw ⟨p.z-1,q.q⟩ ≠ .empty := by
  obtain ⟨g,hg,hp⟩ := List.mem_flatten.mp fixed
  have group := stationaryGroups_subset _ hg
  by_cases crystal : ∃ t ∈ g, raw t = .C
  · obtain ⟨t,ht,role⟩ := crystal
    obtain ⟨q,hit,path⟩ := row_path_to_crystal (adhesionGroups_connectedIn raw height group hp ht) role
    have level := beq_iff_eq.mp (List.mem_filter.mp (reaches_domain (connectedIn_symm
      (fun a b e => connected_symmetric raw a b ▸ e) path))).2
    have read : raw ⟨p.z,q.q⟩ = .C := by obtain ⟨z,k⟩ := q; change z = p.z at level; subst z; exact hit
    exact ⟨q,path,crystalFoot q.q read⟩
  have flat := adhesionGroup_layer_of_no_crystal raw height group (fun p hp hit => crystal ⟨p,hp,hit⟩)
  rcases stationaryGroups_supported _ hg with onGround | ⟨other,otherFixed,_,supportsOther⟩
  · obtain ⟨q,hq,zero⟩ := List.any_eq_true.mp onGround
    exact (Nat.ne_of_gt positive ((flat q hq p hp).symm.trans (beq_iff_eq.mp zero))).elim
  · obtain ⟨q,hq,stops⟩ := List.any_eq_true.mp supportsOther
    obtain ⟨v,hv,edge⟩ := List.any_eq_true.mp stops
    have col := beq_iff_eq.mp (Bool.and_eq_true_iff.mp edge).1
    have level := beq_iff_eq.mp (Bool.and_eq_true_iff.mp edge).2
    have row := flat q hq p hp
    have neighbour : v = ⟨p.z-1,q.q⟩ := by
      have vrow : v.z = p.z-1 := by omega
      cases v; rw [Site.mk.injEq]; exact ⟨vrow,col.symm⟩
    have feet := ((occupied_iff _ _ _).mp (adhesionGroups_occupied raw height
      (stationaryGroups_subset _ otherFixed) hv)).2
    exact ⟨q,row_path_of_flat_group group hp hq (fun a ha => flat a ha p hp),neighbour ▸ feet⟩

private theorem moving_pair_mem {raw : Raw n Role} {height : Nat} {p d : Site n}
    (placed : (d,p) ∈ settlement raw height []) (moving : ¬ fixedAt raw height p) :
    (d,p) ∈ ((physics% movingLayers) raw height (stationaryGroups (adhesionGroups raw height)).flatten).foldl
      ((physics% land) (stationaryGroups (adhesionGroups raw height)).flatten) [] := by
  change (d,p) ∈ _ ++ _ at placed
  rcases List.mem_append.mp placed with stayed | lands
  · obtain ⟨v,hv,eq⟩ := List.mem_map.mp stayed
    exact (moving ((Prod.mk.inj eq).2 ▸ hv)).elim
  · exact lands

private theorem moving_row_foot {raw : Raw 6 Role} {p d : Site 6}
    (placed : (d,p) ∈ settlement raw 5 []) (moving : ¬ fixedAt raw 5 p) (positive : 0 < d.z)
    (lowerFixed : ∀ t ∈ occupied raw 5, t.z < p.z → fixedAt raw 5 t) :
    ∃ q, ConnectedIn (occupiedRow raw 5 p.z) (connected raw) p q ∧ raw ⟨d.z-1,q.q⟩ ≠ .empty := by
  rcases lands_support _ _ [] (moving_pair_mem placed moving) positive with blank | ⟨g,hg,hp,land,q,hq,b,col,level,source⟩
  · exact (List.not_mem_nil blank).elim
  have position : b = ⟨d.z-1,q.q⟩ := by
    have row : b.z = d.z-1 := by omega
    cases b; rw [Site.mk.injEq]; exact ⟨row,col.symm⟩
  refine ⟨q,row_path_of_moving_block hg hp hq,?_⟩
  rw [← position]
  have dest : ((⟨d.z,q.q⟩ : Site 6),q) ∈ settlement raw 5 [] := List.mem_append_right _ (land q hq)
  rcases source with fixture | ⟨s,hs⟩
  · exact ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ (fixedAt_pair fixture))).2
  · have entry : (b,s) ∈ settlement raw 5 [] := List.mem_append_right _ hs
    have under := settlement_reflects_column_order raw 5 [] entry dest col.symm (by change b.z < d.z; omega)
    have qRow : q.z = p.z := by
      obtain ⟨row,_,members⟩ := movingLayers_member _ _ _ hg
      exact (members q hq).1.trans (members p hp).1.symm
    have live := settlement_preserves_occupied_source _ _ entry
    have fixed := lowerFixed s live (qRow ▸ under)
    have same := settlement_unique_destination raw 5 [] entry (fixedAt_pair fixed)
    exact same.symm ▸ ((occupied_iff _ _ _).mp live).2

/-- The landing row is the first row above the highest lower blocker reachable in the source row.
A block with no lower blocker lands on the floor. -/
def SixFiveRowLanding (raw : Raw 6 Role) (p : Site 6) (row : Nat) : Prop :=
  (∀ q, ConnectedIn (occupiedRow raw 5 p.z) (connected raw) p q →
    ∀ z < p.z, raw ⟨z,q.q⟩ ≠ .empty → z < row) ∧
  (row = 0 ∨ ∃ q, ConnectedIn (occupiedRow raw 5 p.z) (connected raw) p q ∧ raw ⟨row-1,q.q⟩ ≠ .empty)

/-- When all lower rows are fixed and each crystal in the source row is directly supported,
only connectivity in the source row and lower occupancy determine its landing. -/
theorem sixFive_row_landing {raw : Raw 6 Role} {p d : Site 6} (placed : (d,p) ∈ settlement raw 5 [])
    (positive : 0 < p.z)
    (lowerFixed : ∀ t ∈ occupied raw 5, t.z < p.z → t ∈ (stationaryGroups (adhesionGroups raw 5)).flatten)
    (crystalFoot : ∀ q, raw ⟨p.z,q⟩ = .C → raw ⟨p.z-1,q⟩ ≠ .empty) :
    SixFiveRowLanding raw p d.z := by
  have source := settlement_preserves_occupied_source raw 5 placed
  have within := ((occupied_iff _ _ _).mp source).1
  have nonascending := settlement_nonascending raw 5 [] placed
  have crystallized {q : Site 6} (row : q.z = p.z) (hit : raw q = .C) : fixedAt raw 5 q := by
    have read : raw ⟨p.z,q.q⟩ = .C := by cases q; cases row; exact hit
    have top : q.z = p.z-1+1 := by omega
    have base : (⟨p.z-1,q.q⟩ : Site 6) ∈ occupied raw 5 := (occupied_iff _ _ _).mpr
      ⟨by change p.z-1 < 5; omega,crystalFoot q.q read⟩
    have fixed := lowerFixed _ base (show p.z-1 < p.z by omega)
    have coord : q = ⟨p.z-1+1,q.q⟩ := by cases q; rw [Site.mk.injEq]; exact ⟨top,rfl⟩
    have atQ : q ∈ occupied raw 5 := (occupied_iff _ _ _).mpr
      ⟨row.symm ▸ within,fun h => Role.noConfusion (hit.symm.trans h)⟩
    exact coord.symm ▸ stationary_cell_above raw 5 (p.z-1) q.q fixed (coord ▸ atQ)
  constructor
  · intro q path z low material
    by_cases same : d.z = p.z
    · exact same.symm ▸ low
    have falls : d.z < p.z := by omega
    have starts : ((⟨d.z,p.q⟩ : Site 6),p) ∈ settlement raw 5 [] := by
      have col := settlement_column raw 5 [] placed
      have eq : d = ⟨d.z,p.q⟩ := by cases d; rw [Site.mk.injEq]; exact ⟨rfl,col⟩
      exact eq ▸ placed
    have transport {a b : Site 6} (path : ConnectedIn (occupiedRow raw 5 p.z) (connected raw) a b)
        (origin : ((⟨d.z,a.q⟩ : Site 6),a) ∈ settlement raw 5 []) :
        ((⟨d.z,b.q⟩ : Site 6),b) ∈ settlement raw 5 [] := by
      unfold ConnectedIn at path
      induction path with
      | seed _ hit => exact (of_decide_eq_true hit) ▸ origin
      | @step a b ha bond rest ih =>
        have ar := beq_iff_eq.mp (List.mem_filter.mp ha).2
        have hb := reaches_domain rest
        have br := beq_iff_eq.mp (List.mem_filter.mp hb).2
        have back := (connected_symmetric raw a b).symm.trans bond
        have notCrystal : raw b ≠ .C := by
          intro hit
          have aFixed := fixedAt_neighbor (crystallized br hit) (List.mem_filter.mp ha).1 bond
          have lands := settlement_unique_destination raw 5 [] origin (fixedAt_pair aFixed)
          have level := congrArg Site.z lands
          change d.z = a.z at level
          omega
        exact ih (sixFive_moving_row_connected_origin (d := ⟨d.z,a.q⟩) origin
          (show d.z < a.z by omega) (br.trans ar.symm)
          (List.mem_filter.mp hb).1 back notCrystal)
    have origin := transport path starts
    have row : q.z = p.z := beq_iff_eq.mp (List.mem_filter.mp (reaches_domain
      (connectedIn_symm (fun a b e => connected_symmetric raw a b ▸ e) path))).2
    have floor : (⟨z,q.q⟩ : Site 6) ∈ occupied raw 5 := (occupied_iff _ _ _).mpr ⟨by change z < 5; omega,material⟩
    exact settlement_ordered raw 5 [] _ (fixedAt_pair (lowerFixed _ floor low)) _ origin rfl (show z < q.z by omega)
  · by_cases ground : d.z = 0
    · exact Or.inl ground
    right
    by_cases fixed : fixedAt raw 5 p
    · have same : d = p := settlement_unique_destination raw 5 [] placed (fixedAt_pair fixed)
      rw [same]
      exact fixed_row_foot positive fixed crystalFoot
    · exact moving_row_foot placed fixed (Nat.pos_of_ne_zero ground) lowerFixed

/-- Shifting a source row and all its lower blockers up by one raises a positive landing by one. -/
theorem sixFive_shift_top_landing {a b : Raw 6 Role} {q : Fin 6} {d e : Site 6} {row : Nat}
    (oldPlaced : (d,⟨row,q⟩) ∈ settlement a 5 []) (newPlaced : (e,⟨row+1,q⟩) ∈ settlement b 5 [])
    (rowPos : 0 < row) (positive : 0 < d.z)
    (aFixed : ∀ t ∈ occupied a 5, t.z < row → t ∈ (stationaryGroups (adhesionGroups a 5)).flatten)
    (bFixed : ∀ t ∈ occupied b 5, t.z < row+1 → t ∈ (stationaryGroups (adhesionGroups b 5)).flatten)
    (aCrystal : ∀ w, a ⟨row,w⟩ = .C → a ⟨row-1,w⟩ ≠ .empty)
    (bCrystal : ∀ w, b ⟨row+1,w⟩ = .C → b ⟨row,w⟩ ≠ .empty)
    (paths : ∀ w, ConnectedIn (occupiedRow a 5 row) (connected a) ⟨row,q⟩ ⟨row,w⟩ ↔
      ConnectedIn (occupiedRow b 5 (row+1)) (connected b) ⟨row+1,q⟩ ⟨row+1,w⟩)
    (blockers : ∀ w, ConnectedIn (occupiedRow a 5 row) (connected a) ⟨row,q⟩ ⟨row,w⟩ →
      ∀ z < row, (b ⟨z+1,w⟩ ≠ .empty ↔ a ⟨z,w⟩ ≠ .empty)) :
    e = {d with z := d.z+1} := by
  have old := sixFive_row_landing oldPlaced rowPos aFixed aCrystal
  have bUnder : row + 1 - 1 = row := by omega
  have new := sixFive_row_landing newPlaced (show 0 < row+1 by omega) bFixed (by simpa only [bUnder] using bCrystal)
  have dCap : d.z ≤ row := settlement_nonascending a 5 [] oldPlaced
  have eCap : e.z ≤ row+1 := settlement_nonascending b 5 [] newPlaced
  obtain ⟨s,oldPath,foot⟩ := old.2.resolve_left (Nat.ne_of_gt positive)
  have sRow : s.z = row := beq_iff_eq.mp (List.mem_filter.mp (reaches_domain (connectedIn_symm
    (fun u v edge => connected_symmetric a u v ▸ edge) oldPath))).2
  have sEq : s = ⟨row,s.q⟩ := by cases s; rw [Site.mk.injEq]; exact ⟨sRow,rfl⟩
  rw [sEq] at oldPath
  have bFoot := (blockers s.q oldPath (d.z-1) (by omega)).mpr foot
  have lower : d.z-1+1 < e.z := new.1 _ ((paths s.q).mp oldPath) (d.z-1+1) (by change d.z-1+1 < row+1; omega) bFoot
  obtain ⟨t,newPath,stop⟩ := new.2.resolve_left (by omega)
  have tRow : t.z = row+1 := beq_iff_eq.mp (List.mem_filter.mp (reaches_domain (connectedIn_symm
    (fun u v edge => connected_symmetric b u v ▸ edge) newPath))).2
  have tEq : t = ⟨row+1,t.q⟩ := by cases t; rw [Site.mk.injEq]; exact ⟨tRow,rfl⟩
  rw [tEq] at newPath
  have oldReach := (paths t.q).mpr newPath
  have shifted : e.z-2+1 = e.z-1 := by omega
  have aStop := (blockers t.q oldReach (e.z-2) (by omega)).mp (by rwa [shifted])
  have upper : e.z-2 < d.z := old.1 _ oldReach (e.z-2) (by change e.z-2 < row; omega) aStop
  have rowEq : e.z = d.z+1 := by omega
  cases e
  rw [Site.mk.injEq]
  exact ⟨rowEq, (settlement_column b 5 [] newPlaced).trans (settlement_column a 5 [] oldPlaced).symm⟩

private theorem transport_row_path {a b : Raw 6 Role} {low high : Nat} (highFits : high < 5)
    (keep : Fin 6 → Prop) (copy : ∀ q, keep q → b ⟨high,q⟩ = a ⟨low,q⟩)
    (closed : ∀ q w, keep q → connected a ⟨low,q⟩ ⟨low,w⟩ = true → keep w)
    {q w : Fin 6} (kept : keep q)
    (path : ConnectedIn (occupiedRow a 5 low) (connected a) ⟨low,q⟩ ⟨low,w⟩) :
    ConnectedIn (occupiedRow b 5 high) (connected b) ⟨high,q⟩ ⟨high,w⟩ := by
  let lift (p : Site 6) : Site 6 := ⟨high,p.q⟩
  have reads {p : Site 6} (hp : p ∈ occupiedRow a 5 low) : p = ⟨low,p.q⟩ := by
    have row := beq_iff_eq.mp (List.mem_filter.mp hp).2
    cases p
    rw [Site.mk.injEq]
    exact ⟨row,rfl⟩
  have live {p : Site 6} (hp : p ∈ occupiedRow a 5 low) (hk : keep p.q) :
      lift p ∈ occupiedRow b 5 high := by
    apply row_member ((occupied_iff _ _ _).mpr ⟨highFits,?_⟩) rfl
    change b ⟨high,p.q⟩ ≠ .empty
    rw [copy _ hk,← reads hp]
    exact ((occupied_iff _ _ _).mp (List.mem_filter.mp hp).1).2
  have walk {p : Site 6} (walk : ConnectedIn (occupiedRow a 5 low) (connected a) p ⟨low,w⟩)
      (hp : keep p.q) : ConnectedIn (occupiedRow b 5 high) (connected b) (lift p) (lift ⟨low,w⟩) := by
    induction walk with
    | @seed p member hit =>
      have eq : p = ⟨low,w⟩ := of_decide_eq_true hit
      exact .seed (live member hp) (decide_eq_true (congrArg lift eq))
    | @step p s mem edge tail ih =>
      have pRow := reads mem
      have sRow := reads (reaches_domain tail)
      have bond : connected a ⟨low,p.q⟩ ⟨low,s.q⟩ = true := by
        conv at edge => lhs; rw [pRow,sRow]
        exact edge
      have hs := closed p.q s.q hp bond
      have mapped : connected b (lift p) (lift s) = true := by
        simpa [lift,connected,copy _ hp,copy _ hs] using bond
      exact .step (live mem hp) mapped (ih hs)
  exact walk path kept

/-- Raising an occupied row does not change its horizontal paths away from a removed union of
horizontal components. -/
theorem sixFive_shift_top_paths {a b : Raw 6 Role} {keep : Fin 6 → Bool} {row : Nat}
    (fits : row+1 < 5) (copy : ∀ q, b ⟨row+1,q⟩ = if keep q then a ⟨row,q⟩ else .empty)
    (closed : ∀ q w, keep q = true → connected a ⟨row,q⟩ ⟨row,w⟩ = true → keep w = true)
    (q w : Fin 6) (kept : keep q = true) :
    ConnectedIn (occupiedRow a 5 row) (connected a) ⟨row,q⟩ ⟨row,w⟩ ↔
      ConnectedIn (occupiedRow b 5 (row+1)) (connected b) ⟨row+1,q⟩ ⟨row+1,w⟩ := by
  have back (v : Fin 6) (hk : keep v = true) : b ⟨row+1,v⟩ = a ⟨row,v⟩ := (copy v).trans (ite_eq_left hk)
  refine ⟨transport_row_path fits (fun v => keep v = true) back closed kept,?_⟩
  intro path
  apply transport_row_path (by omega) (fun v => keep v = true) (fun v hv => (back v hv).symm) _ kept path
  intro u v _ edge
  cases flag : keep v
  · have empty := (copy v).trans (ite_eq_right (by simp [flag]))
    simp [connected,empty] at edge
  · rfl

/-- A view that retains a moving block's landed source row retains a path from any cell of the
block to a supporting contact. -/
theorem sixFive_landed_block_support {raw view : Raw 6 Role} {d s : Site 6}
    (pair : (d,s) ∈ settlement raw 5 []) (above : 0 < d.z) (fell : d.z < s.z) (fits : d.z < 5)
    (reads : ∀ a b, (a,b) ∈ settlement raw 5 [] → a.z = d.z → b.z = s.z → view a = raw b) :
    ∃ u v, ConnectedIn (occupied view 5) (connected view) d u ∧ (∃ origin, (v,origin) ∈ settlement raw 5 []) ∧
      u.z = d.z ∧ u.q = v.q ∧ v.z+1 = u.z := by
  let fixed := (stationaryGroups (adhesionGroups raw 5)).flatten
  let blocks := (physics% movingLayers) raw 5 fixed
  have listed : (d,s) ∈ fixed.map (fun p => (p,p)) ++ blocks.foldl ((physics% land) fixed) [] := pair
  have moving : (d,s) ∈ blocks.foldl ((physics% land) fixed) [] := by
    rcases List.mem_append.mp listed with same | moves
    · obtain ⟨p,_,eq⟩ := List.mem_map.mp same
      cases eq
      exact (Nat.lt_irrefl _ fell).elim
    · exact moves
  rcases lands_support fixed blocks [] moving above with no | ⟨g,hg,hs,landed,u,hu,v,hq,hz,foot⟩
  · exact (List.not_mem_nil no).elim
  let place (p : Site 6) : Site 6 := ⟨d.z,p.q⟩
  have sameRow (p : Site 6) (hp : p ∈ g) : p.z = s.z := by
    obtain ⟨_,_,row⟩ := movingLayers_member raw 5 fixed hg
    exact (row p hp).1.trans (row s hs).1.symm
  have values (p : Site 6) (hp : p ∈ g) : place p ∈ occupied view 5 ∧ view (place p) = raw p := by
    have origin : (place p,p) ∈ settlement raw 5 [] := List.mem_append_right _ (landed p hp)
    have same := reads _ _ origin rfl (sameRow p hp)
    have source := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source raw 5 origin)).2
    exact ⟨(occupied_iff _ _ _).mpr ⟨fits,same ▸ source⟩,same⟩
  have lift (p : Site 6) (hp : p ∈ g) (q : Site 6) (hq : q ∈ g)
      (edge : connected raw p q = true) : connected view (place p) (place q) = true := by
    have level := (sameRow p hp).trans (sameRow q hq).symm
    simpa [connected,place,(values p hp).2,(values q hq).2,level] using edge
  have path := movingLayers_path raw 5 fixed hg hs hu
  have projected : ConnectedIn (occupied view 5) (connected view) (place s) (place u) := by
    refine reaches_map g _ _ _ (fun p => decide (p = u)) (fun p => decide (p = place u)) place
      (fun p hp => (values p hp).1) lift ?_ path
    intro p hp finish
    have equal : p = u := of_decide_eq_true finish
    subst p
    exact .seed (values u hp).1 (by simp)
  have atD : place s = d := by
    have col := settlement_column raw 5 [] pair
    cases d
    rw [Site.mk.injEq]
    exact ⟨rfl,col.symm⟩
  refine ⟨place u,v,atD ▸ projected,?_,rfl,hq,hz⟩
  rcases foot with h | ⟨origin,placed⟩
  · exact ⟨v,fixedAt_pair h⟩
  · exact ⟨origin,List.mem_append_right _ placed⟩

/-- Removing complete ordinary components from row two leaves each other cell grounded if the
other rows still have their vertical supports. -/
private theorem pruneRaisedGround65 {a b : Skeleton sixFive} (control : K a) (drop : Fin 6 → Bool)
    (read : ∀ p, Grid.raw .empty b p = if p.z = 2 ∧ drop p.q = true then .empty else Grid.raw .empty a p)
    (base : ∀ q, b 1 q ≠ .empty → b 0 q ≠ .empty)
    (foot : ∀ q, b 2 q = .P ∨ b 2 q = .C → b 1 q ≠ .empty)
    (tower : ∀ q, b 3 q ≠ .empty → b 2 q = .C)
    (top : ∀ q, b 4 q ≠ .empty → b 3 q ≠ .empty)
    (crystalKeep : ∀ q, a 2 q = .C → drop q = false)
    (closed : ∀ q w, a 2 q = .N → a 2 w = .N → ringAdjacent q w = true →
      drop q = false → drop w = false) : G b := by
  let raw := Grid.raw .empty a
  let out := Grid.raw .empty b
  let Walk := fun p => Reaches (occupied out 5) (supportWalk out) (·.z == 0) p
  have occ (p : Site 6) (fit : p.z < 5) (live : out p ≠ .empty) : p ∈ occupied out 5 :=
    (occupied_iff _ _ _).mpr ⟨fit,live⟩
  have down (z : Nat) (q : Fin 6) (fit : z+1 < 5) (live : out ⟨z+1,q⟩ ≠ .empty) (below : Walk ⟨z,q⟩) :
      Walk ⟨z+1,q⟩ := .step (occ _ fit live) (by simp [supportWalk,lowerStep]) below
  have ground (q : Fin 6) (live : out ⟨0,q⟩ ≠ .empty) : Walk ⟨0,q⟩ :=
    .seed (occ _ (by change 0 < 5; decide) live) rfl
  have one (q : Fin 6) (live : out ⟨1,q⟩ ≠ .empty) : Walk ⟨1,q⟩ :=
    down 0 q (by decide) live (ground q (base q live))
  have two (q : Fin 6) (live : out ⟨2,q⟩ ≠ .empty) (under : out ⟨1,q⟩ ≠ .empty) : Walk ⟨2,q⟩ :=
    down 1 q (by decide) live (one q under)
  have isTwo {p : Site 6} (row : p.z = 2) : p = ⟨2,p.q⟩ := by
    cases p
    rw [Site.mk.injEq]
    exact ⟨row,rfl⟩
  have unchanged (q : Fin 6) (keep : drop q = false) : out ⟨2,q⟩ = raw ⟨2,q⟩ := (read _).trans (ite_eq_right (fun h => Bool.noConfusion (keep.symm.trans h.2)))
  have follows {p : Site 6} (path : Reaches (occupied raw 5) (supportWalk raw) (supportSeed raw true) p)
      (row : p.z = 2) (ordinary : raw p = .N) (keep : drop p.q = false) : Walk ⟨2,p.q⟩ := by
    induction path with
    | @seed p live seed => simp [supportSeed,row,ordinary] at seed
    | @step p n hp edge rest ih =>
      have atP : out ⟨2,p.q⟩ = .N := (unchanged p.q keep).trans ((congrArg raw (isTwo row)).symm.trans ordinary)
      have nonempty : out ⟨2,p.q⟩ ≠ .empty := fun h => Role.noConfusion (atP.symm.trans h)
      rcases Bool.or_eq_true_iff.mp edge with join | below
      · have horizontal : (raw n != .empty && raw n != .P && p.z == n.z && ringAdjacent p.q n.q) = true := by
          simpa [connected,ordinary] using join
        have nRow : n.z = 2 := (beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp horizontal).1).2).symm.trans row
        have near := (Bool.and_eq_true_iff.mp horizontal).2
        have nRead : raw ⟨2,n.q⟩ = raw n := congrArg raw (isTwo nRow).symm
        have follow (val : raw n ≠ .empty) (notPin : raw n ≠ .P) (hold : drop n.q = false)
            (tail : Walk ⟨2,n.q⟩) : Walk ⟨2,p.q⟩ := by
          have atN : out ⟨2,n.q⟩ = raw n := (unchanged n.q hold).trans nRead
          exact .step (occ _ (by change 2 < 5; decide) nonempty) (by simp [supportWalk,connected,atP,atN,val,notPin,near]) tail
        cases h : raw n with
        | empty => simp [h] at horizontal
        | P => simp [h] at horizontal
        | N =>
          have hold := closed p.q n.q ((congrArg raw (isTwo row)).symm.trans ordinary) (nRead.trans h) near keep
          exact follow (by simp [h]) (by simp [h]) hold (ih nRow h hold)
        | C =>
          have hold := crystalKeep n.q (nRead.trans h)
          have atN := (unchanged n.q hold).trans (nRead.trans h)
          exact follow (by simp [h]) (by simp [h]) hold
            (two n.q (fun blank => Role.noConfusion (atN.symm.trans blank)) (foot n.q (Or.inr atN)))
      · obtain ⟨same,lower⟩ := Bool.and_eq_true_iff.mp below
        have atOne : n.z = 1 := by have := beq_iff_eq.mp lower; omega
        have q : n.q = p.q := (beq_iff_eq.mp same).symm
        have eq : n = ⟨1,p.q⟩ := by cases n; rw [Site.mk.injEq]; exact ⟨atOne,q⟩
        have tail := ((occupied_iff _ _ _).mp (reaches_domain rest)).2
        rw [eq] at tail
        have low : out ⟨1,p.q⟩ = raw ⟨1,p.q⟩ := (read ⟨1,p.q⟩).trans (ite_eq_right (by simp))
        exact two p.q nonempty (low ▸ tail)
  have three (q : Fin 6) (live : out ⟨3,q⟩ ≠ .empty) : Walk ⟨3,q⟩ := by
    have crystal := tower q live
    exact down 2 q (by decide) live
      (two q (fun blank => Role.noConfusion (crystal.symm.trans blank)) (foot q (Or.inr crystal)))
  apply grounded_of_walks b
  intro p mem
  obtain ⟨within,live⟩ := (occupied_iff _ _ _).mp mem
  obtain ⟨z,q⟩ := p
  have casesZ : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by change z < 5 at within; omega
  rcases casesZ with rfl | rfl | rfl | rfl | rfl
  · exact ground q live
  · exact one q live
  · have keep : drop q = false := by
      cases flag : drop q
      · rfl
      · exact (live ((read ⟨2,q⟩).trans (ite_eq_left ⟨rfl,flag⟩))).elim
    cases role : out ⟨2,q⟩ with
    | empty => exact (live role).elim
    | C => exact two q live (foot q (Or.inr role))
    | P => exact two q live (foot q (Or.inl role))
    | N =>
      have original := (unchanged q keep).symm.trans role
      have oldOcc : (⟨2,q⟩ : Site 6) ∈ occupied raw 5 := (occupied_iff _ _ _).mpr
        ⟨by change 2 < 5; decide, (unchanged q keep) ▸ live⟩
      exact follows (controllable_walk_in a control raw 5 (fun _ p => ⟨p,rfl⟩) oldOcc) rfl original keep
  · exact three q live
  · exact down 3 q (by decide) live (three q (top q live))

/-- Removing whole components of a one-row ordinary delta preserves its append certificate. -/
theorem sixFive_prune_band_append {a b a' b' : Skeleton sixFive} {row : Nat} (append : AppendableDelta a b)
    (pref : ColumnPrefix a' b') (drop : Fin 6 → Bool)
    (band : ∀ p, deltaRaw a b p ≠ .empty → p.z = row)
    (result : ∀ p, deltaRaw a' b' p = if drop p.q then .empty else deltaRaw a b p)
    (foot : ∀ q, Grid.raw .empty b' ⟨row-1,q⟩ = Grid.raw .empty b ⟨row-1,q⟩)
    (closed : ∀ p q, connected (deltaRaw a b) p q = true → drop p.q = false → drop q.q = false) :
    AppendableDelta a' b' := by
  let raw := deltaRaw a b
  let out := deltaRaw a' b'
  refine ⟨pref,columnPrefix_delta_crystal_free pref,?_⟩
  intro h hh
  obtain ⟨p,hp⟩ := adhesionGroup_has_site out 5 hh
  have live := adhesionGroups_occupied out 5 hh hp
  obtain ⟨fit,value⟩ := (occupied_iff _ _ _).mp live
  have keep : drop p.q = false := by
    cases flag : drop p.q
    · rfl
    · exact (value ((result p).trans (ite_eq_left flag))).elim
  have copied {v : Site 6} (kept : drop v.q = false) : out v = raw v := (result v).trans (ite_eq_right (fun h => Bool.noConfusion (kept.symm.trans h)))
  have oldLive : p ∈ occupied raw 5 := (occupied_iff _ _ _).mpr ⟨fit,copied keep ▸ value⟩
  obtain ⟨g,hg,inG⟩ := adhesionGroups_cover raw 5 oldLive
  have transport {v : Site 6} (path : ConnectedIn (occupied raw 5) (connected raw) v p) :
      drop v.q = false ∧ ConnectedIn (occupied out 5) (connected out) v p := by
    induction path with
    | @seed v mem hit =>
      have eq : v = p := of_decide_eq_true hit
      subst v
      exact ⟨keep,.seed live (by simp)⟩
    | @step u v mem edge tail ih =>
      have both := closed v u (connected_symmetric raw u v ▸ edge) ih.1
      have liveU := (occupied_iff _ _ _).mp mem
      have present : u ∈ occupied out 5 := (occupied_iff _ _ _).mpr ⟨liveU.1,copied both ▸ liveU.2⟩
      have bond : connected out u v = true := by simpa only [connected,copied both,copied ih.1] using edge
      exact ⟨both,.step present bond ih.2⟩
  obtain ⟨u,hu,support⟩ := append.2.2 g hg
  have uLive := ((occupied_iff _ _ _).mp (adhesionGroups_occupied raw 5 hg hu)).2
  have atRow := band u uLive
  have inH := adhesionGroups_closed out 5 hh hp (transport (adhesionGroups_connectedIn raw 5 hg hu inG)).2
  refine ⟨u,inH,support.imp id ?_⟩
  change Grid.raw .empty b ⟨u.z-1,u.q⟩ ≠ .empty → Grid.raw .empty b' ⟨u.z-1,u.q⟩ ≠ .empty
  rw [atRow,foot]; exact id

private def shiftBandRead (x : Skeleton sixFive) (q : Fin 6) (z : Nat) : Role :=
  Grid.raw .empty x ⟨z,q⟩

private def shiftSolid (r : Role) : Bool := r != .empty && r != .P

private def shiftPeel (x : Skeleton sixFive) (side : Fin 6) : Bool :=
  (List.range 5).all fun z =>
    if 0 < z && shiftBandRead x 1 (z-1) == .empty && shiftSolid (shiftBandRead x 1 z) then
      (List.range 5).any fun w => shiftSolid (shiftBandRead x side w) &&
        (w == z || (z < w && (List.range 5).all fun i =>
          if z ≤ i && i ≤ w then shiftBandRead x 1 i == .C else true))
    else true

private theorem shiftPeel_normal (x : Skeleton sixFive) (side : Fin 6) (normal : x 2 1 = .N) :
    ((List.range 5).any fun w => shiftSolid (shiftBandRead x side w) &&
      (w == 2 || (2 < w && (List.range 5).all fun i =>
        if 2 ≤ i && i ≤ w then shiftBandRead x 1 i == .C else true))) = shiftSolid (x 2 side) := by
  have rows : List.range 5 = [0,1,2,3,4] := by decide
  simp [rows, shiftBandRead, Grid.raw, normal]

private theorem pruneRaisedPeel65 {a b : Skeleton sixFive} (drop : Fin 6 → Bool)
    (read : ∀ p, Grid.raw .empty b p = if p.z = 2 ∧ drop p.q = true then .empty else Grid.raw .empty a p)
    (base : ∀ q, b 1 q ≠ .empty → b 0 q ≠ .empty)
    (foot : ∀ q, b 2 q = .P ∨ b 2 q = .C → b 1 q ≠ .empty)
    (tower : ∀ q, b 3 q ≠ .empty → b 2 q = .C) (top : ∀ q, b 4 q ≠ .empty → b 3 q ≠ .empty)
    (crystalKeep : ∀ q, a 2 q = .C → drop q = false)
    (closed : ∀ q w, a 2 q = .N → a 2 w = .N → ringAdjacent q w = true →
      drop q = false → drop w = false)
    (side : Fin 6) (near : ringAdjacent (1 : Fin 6) side = true) (peels : shiftPeel a side = true) :
    shiftPeel b side = true := by
  have same (q : Fin 6) (kept : drop q = false) : b 2 q = a 2 q := by
    exact (read ⟨2,q⟩).trans (ite_eq_right (by simp [kept]))
  have low : b 1 1 = a 1 1 := (read ⟨1,1⟩).trans (ite_eq_right (by simp))
  unfold shiftPeel at peels ⊢
  apply List.all_eq_true.mpr
  intro z hz
  split
  · rename_i test
    have check : (0 < z ∧ shiftBandRead b 1 (z-1) = .empty) ∧ shiftSolid (shiftBandRead b 1 z) = true := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using test
    have cap := List.mem_range.mp hz
    have rows : z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega
    rcases rows with rfl | rfl | rfl | rfl
    · have solid : shiftSolid (b 1 1) = true := check.2
      have live : b 1 1 ≠ .empty := fun h => by rw [h] at solid; contradiction
      exact (base 1 live check.1.2).elim
    · have gap : b 1 1 = .empty := check.1.2
      have normal : b 2 1 = .N := by
        have solid : shiftSolid (b 2 1) = true := check.2
        cases h : b 2 1 with
        | N => rfl
        | C => exact (foot 1 (Or.inr h) gap).elim
        | empty => rw [h] at solid; contradiction
        | P => rw [h] at solid; contradiction
      have kept : drop 1 = false := by
        cases h : drop 1
        · rfl
        · have zero : b 2 1 = .empty := (read ⟨2,1⟩).trans (ite_eq_left ⟨rfl,h⟩)
          exact Role.noConfusion (normal.symm.trans zero)
      have oldNormal := (same 1 kept).symm.trans normal
      have old := List.all_eq_true.mp peels 2 (by decide)
      have oldTest : (0 < 2 && shiftBandRead a 1 (2-1) == .empty && shiftSolid (shiftBandRead a 1 2)) = true := by
        simp [shiftBandRead, Grid.raw, ← low, gap, oldNormal, shiftSolid]
      simp only [ite_eq_left oldTest, shiftPeel_normal a side oldNormal] at old
      rw [shiftPeel_normal b side normal]
      have sideKept : drop side = false := by
        cases value : a 2 side with
        | empty => simp [shiftSolid, value] at old
        | P => simp [shiftSolid, value] at old
        | N => exact closed 1 side oldNormal value near kept
        | C => exact crystalKeep side value
      rw [same side sideKept]
      exact old
    · have solid : shiftSolid (b 3 1) = true := check.2
      have live : b 3 1 ≠ .empty := fun h => by rw [h] at solid; contradiction
      exact Role.noConfusion ((tower 1 live).symm.trans check.1.2)
    · have solid : shiftSolid (b 4 1) = true := check.2
      have live : b 4 1 ≠ .empty := fun h => by rw [h] at solid; contradiction
      exact (top 1 live check.1.2).elim
  · rfl

/-- Pruning whole row-two ordinary components preserves grounding and the original peel direction,
    including a crystal trigger extending up to row four. -/
theorem sixFive_prune_raised_grounded {a b : Skeleton sixFive} (control : K a) (drop : Fin 6 → Bool)
    (read : ∀ p, Grid.raw .empty b p = if p.z = 2 ∧ drop p.q = true then .empty else Grid.raw .empty a p)
    (base : ∀ q, b 1 q ≠ .empty → b 0 q ≠ .empty)
    (foot : ∀ q, b 2 q = .P ∨ b 2 q = .C → b 1 q ≠ .empty)
    (tower : ∀ q, b 3 q ≠ .empty → b 2 q = .C) (top : ∀ q, b 4 q ≠ .empty → b 3 q ≠ .empty)
    (crystalKeep : ∀ q, a 2 q = .C → drop q = false)
    (closed : ∀ q w, a 2 q = .N → a 2 w = .N → ringAdjacent q w = true →
      drop q = false → drop w = false) (peels : peels65 a = true) : G b ∧ peels65 b = true := by
  refine ⟨pruneRaisedGround65 control drop read base foot tower top crystalKeep closed, ?_⟩
  have keep := pruneRaisedPeel65 drop read base foot tower top crystalKeep closed
  rcases Bool.or_eq_true_iff.mp peels with left | right
  · exact Bool.or_eq_true_iff.mpr (Or.inl (keep 2 (by decide) left))
  · exact Bool.or_eq_true_iff.mpr (Or.inr (keep 0 (by decide) right))

private theorem shiftAccepted (x : Skeleton sixFive)
    (pins : supportedPins (Grid.raw .empty x) 5 = true) (q : Q x)
    (foot : CrystalFoot (Grid.raw .empty x) 5) (bridges : CrystalBridge (Grid.raw .empty x) 5) : A x := by
  refine (admissible_iff_column_rules x).mpr ⟨pins,q,?_,bridges⟩
  intro z hz col crystal pos gap
  rcases foot z hz col crystal pos with close | full | stop
  · rw [close] at gap; contradiction
  · rw [full (z-1) (by omega)] at gap; contradiction
  · exact stop

local macro "stacking%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.SixFiveStacking 0 |>.str "TMAM" |>.str n.getId.toString)

private theorem shiftStack_A {D T : Skeleton sixFive} (steps : StackAppend D T) (rules : A D) : A T := by
  induction steps with
  | refl => exact rules
  | step _ _ _ ih => exact (stacking% stack_preserves_A) _ _ ih

private theorem shiftTailRules {r y : Skeleton sixFive} {i : Nat} (tail : TailForm r y i) (rules : A r) :
    A y ∧ (0 < i → K y) := by
  induction tail with
  | zero chain => exact ⟨shiftStack_A chain rules, fun h => (Nat.lt_irrefl _ h).elim⟩
  | @step x k y prior chain ih =>
    obtain ⟨_,q,_,bridge⟩ := (admissible_iff_column_rules x).mp ih.1
    have accepted := shiftAccepted (pin spatial x) (collapse_supported_pins sixFive (pinInput spatial x) _)
      (pin_preserves_Q x q) (pin_preserves_crystalFoot x ((stacking% crystalFoot_of_A) x ih.1))
      (pin_preserves_crystalBridge x bridge q)
    exact ⟨shiftStack_A chain accepted, fun _ => stackAppend_preserves_K (sixFive_pin_K_of_A x ih.1) chain⟩

private theorem shiftLowSupport {r y : Skeleton sixFive} {i : Nat} (tail : TailForm r y i)
    (steady : Stable y) (rules : A y) (controls : 0 < i → K y) :
    SupportClosed (Grid.raw .empty y) 5 ((occupied (Grid.raw .empty y) 5).filter fun p => p.z ≤ 1 + i) := by
  let raw := Grid.raw Role.empty y
  let U := (occupied raw 5).filter fun p => p.z ≤ 1 + i
  have inside (p : Site 6) : p ∈ U ↔ p ∈ occupied raw 5 ∧ p.z ≤ 1+i := by simp [U]
  have columnPath (p : Site 6) (live : p ∈ U) (packed : ∀ t < p.z, raw ⟨t,p.q⟩ ≠ .empty) :
      Reaches U (supportWalk raw) (supportSeed raw true) p := by
    rcases p with ⟨z,q⟩
    induction z with
    | zero => exact .seed live (by simp [supportSeed])
    | succ z ih =>
      obtain ⟨high,low⟩ := (inside _).mp live
      have cap : z+1 < 5 := ((occupied_iff _ _ _).mp high).1
      have below : (⟨z,q⟩ : Site 6) ∈ U := (inside _).mpr
        ⟨(occupied_iff _ _ _).mpr ⟨by change z < 5; omega, packed z (Nat.lt_succ_self _)⟩,
         show z ≤ 1 + i from Nat.le_trans (Nat.le_succ z) low⟩
      exact .step live (by simp [supportWalk,lowerStep]) (ih below (fun t ht => packed t (Nat.lt_succ_of_lt ht)))
  have pull {p : Site 6} (path : Reaches (occupied raw 5) (supportWalk raw) (supportSeed raw true) p)
      (low : p.z ≤ 1+i) : Reaches U (supportWalk raw) (supportSeed raw true) p := by
    induction path with
    | seed live seed => exact .seed ((inside _).mpr ⟨live,low⟩) seed
    | @step a b live edge rest ih =>
      have member := (inside a).mpr ⟨live,low⟩
      by_cases stays : b.z ≤ 1+i
      · exact .step member edge (ih stays)
      · have crystal : raw a = .C := by
          rcases Bool.or_eq_true_iff.mp edge with bonded | down
          · simp only [connected,Bool.or_eq_true_iff,Bool.and_eq_true_iff,beq_iff_eq] at bonded
            rcases bonded with ⟨⟨⟨ca,_⟩,_⟩,_⟩ | ⟨⟨_,row⟩,_⟩
            · exact ca
            · omega
          · have desc := beq_iff_eq.mp (Bool.and_eq_true_iff.mp down).2
            omega
        have fit := ((occupied_iff _ _ _).mp live).1
        exact columnPath a member (tailForm_low_crystal_column_full tail rules ⟨a.z,fit⟩ a.q low
          ((dite_eq_left fit).symm.trans crystal))
  refine ⟨fun p hp => ((inside p).mp hp).1, ?_, ?_⟩
  · intro p hp
    obtain ⟨live,low⟩ := (inside p).mp hp
    apply pull _ low
    by_cases pos : 0 < i
    · exact controllable_walk_in y (controls pos) raw 5 (fun _ h => ⟨h,rfl⟩) live
    · obtain ⟨g,hg,mem⟩ := adhesionGroups_cover raw 5 live
      have path := stationary_group_low_reaches_ground y rules (stationaryGroups_of_stable y steady g hg) mem (by omega)
      have walk : Reaches (adhesionGroups raw 5) supportEdge (fun h => h.any (supportSeed raw false)) g := by
        simpa only [group_support_seed, Bool.false_and, Bool.or_false] using path
      exact reaches_map (occupied raw 5) (occupied raw 5) (supportWalk raw) (supportWalk raw)
        (supportSeed raw false) (supportSeed raw true) id (fun _ h => h) (fun _ _ _ _ h => h)
        (fun v h seed => .seed h (by simp [supportSeed] at seed ⊢; exact Or.inl seed))
        (walk_of_group_reaches raw raw 5 5 false _ (fun _ h => h)
          (fun _ hh q hq => ⟨adhesionGroups_occupied raw 5 hh hq,rfl⟩) walk mem)
  · intro p hp isPin pos
    obtain ⟨live,low⟩ := (inside p).mp hp
    have fit := ((occupied_iff _ _ _).mp live).1
    refine (inside _).mpr ⟨(occupied_iff _ _ _).mpr ⟨by change p.z-1 < 5; omega,?_⟩,?_⟩
    · rcases p with ⟨z,q⟩
      cases z with
      | zero => exact (Nat.lt_irrefl _ pos).elim
      | succ z =>
        exact (supportedPins_iff _ _).mp ((admissible_iff_column_rules y).mp rules).1
          z (Nat.lt_of_succ_lt fit) q isPin fit
    · change p.z-1 ≤ 1+i; omega

-- The column-prefix criterion uses only fixed old cells and the ordering of new arrivals.
local macro "columnPrefixOfArrivals%" : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.PinBoundFourFive 0 |>.str "TMAM" |>.str "columnPrefix_of_arrivals")

/-- After a clean slot, all vacancies filled in the retained low band are appendable arrivals.
    The bound `i + 2 < 5` covers source rows one through three. -/
theorem sixFive_pin_low_arrivals {r y : Skeleton sixFive} {i : Nat} (tail : TailForm r y i)
    (built : SpatialMake r) (steady : Stable y) (room : i+2 < 5) (clean : ¬ SixFiveLowSlot y (1+i)) :
    AppendableDelta
      (prefixGrid (fun z q => pinInput spatial y ⟨z.val,q⟩ : Skeleton sixFive) (fun _ => i+3))
      (prefixGrid (pin spatial y) (fun _ => i+3)) := by
  let input := pinInput spatial y
  let out := Grid.raw .empty (pin spatial y)
  let D := prefixGrid (fun z q => input ⟨z.val,q⟩ : Skeleton sixFive) (fun _ => i+3)
  let T := prefixGrid (pin spatial y) (fun _ => i+3)
  let delta := deltaRaw D T
  obtain ⟨rules,controls⟩ := shiftTailRules tail (spatialMake_implies_A r built)
  have noDelete : ¬ StageDeletesLow (i,y) := fun ⟨g,hg,p,hp,low⟩ => clean ⟨p,⟨g,hg,hp⟩,low⟩
  obtain ⟨_,stationary,arrival⟩ := pin_closed_low_origins y i room (shiftLowSupport tail steady rules controls) noDelete
  have read (p : Site 6) (low : p.z ≤ i+2) :
      Grid.raw .empty D p = input p ∧ Grid.raw .empty T p = out p := by
    have fit : p.z < 5 := by omega
    have cap : p.z < i+3 := by omega
    simp [D,T,prefixGrid,Grid.raw,out,fit,cap,sixFive]
  have data (z : Fin 5) (q : Fin 6) (low : z.val ≤ i+2) :
      D z q = input ⟨z.val,q⟩ ∧ T z q = out ⟨z.val,q⟩ := by
    obtain ⟨a,b⟩ := read ⟨z.val,q⟩ low
    exact ⟨(dite_eq_left z.isLt).symm.trans a, (dite_eq_left z.isLt).symm.trans b⟩
  have lowOf (x : Skeleton sixFive) (z : Fin 5) (q : Fin 6)
      (live : prefixGrid x (fun _ => i+3) z q ≠ .empty) : z.val ≤ i+2 := by
    by_cases cap : z.val < i+3
    · omega
    · exact (live (ite_eq_right cap)).elim
  have pref : ColumnPrefix D T := by
    apply columnPrefixOfArrivals%
    · intro z q live
      have low := lowOf _ z q live
      obtain ⟨a,b⟩ := data z q low
      have fixed := fixedAt_pair (stationary ⟨z.val,q⟩ low (fun h => live (a.trans h)))
      exact b.trans ((collapse_read_origin sixFive input 5 fixed z.isLt).2.trans a.symm)
    · intro z q crystal empty
      have low := lowOf _ z q (show T z q ≠ .empty by rw [crystal]; decide)
      obtain ⟨a,b⟩ := data z q low
      have outC := b.symm.trans crystal
      obtain ⟨_,pair,_,_,noC,_⟩ := arrival ⟨z.val,q⟩ low (a.symm.trans empty)
        (fun h => Role.noConfusion (outC.symm.trans h))
      exact noC ((collapse_read_origin sixFive input 5 pair z.isLt).2.symm.trans outC)
    · intro z w q empty live prior
      have low := lowOf _ z q live
      obtain ⟨a,b⟩ := data z q low
      have wLow := lowOf _ w q prior
      obtain ⟨_,_,_,_,_,above⟩ := arrival ⟨z.val,q⟩ low (a.symm.trans empty) (fun h => live (b.trans h))
      exact above ⟨w.val,q⟩ wLow rfl (fun h => prior ((data w q wLow).1.trans h))
  refine ⟨pref,columnPrefix_delta_crystal_free pref,?_⟩
  intro g hg
  obtain ⟨d,hd⟩ := adhesionGroup_has_site delta 5 hg
  by_cases ground : d.z = 0
  · exact ⟨d,hd,Or.inl ground⟩
  obtain ⟨fit,live⟩ := (occupied_iff _ _ _).mp (adhesionGroups_occupied delta 5 hg hd)
  have targetLive : Grid.raw .empty T d ≠ .empty := fun h => live (by simp [delta,deltaRaw,h])
  have tRead : Grid.raw .empty T d = T ⟨d.z,fit⟩ d.q := dite_eq_left fit
  have dLow : d.z ≤ i+2 := lowOf _ ⟨d.z,fit⟩ d.q (tRead ▸ targetLive)
  have empty : input d = .empty := by
    by_cases h : input d = .empty
    · exact h
    · exact (live (by simp [delta,deltaRaw,(read d dLow).1,h])).elim
  have dLive : d ∈ occupied out 5 := (occupied_iff _ _ _).mpr ⟨fit,(read d dLow).2 ▸ targetLive⟩
  have unfixed : ¬ fixedAt input 5 d := fun h =>
    ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source input 5 (fixedAt_pair h))).2 empty
  obtain ⟨u,v,path,vLive,stop,level⟩ := collapse_at_row_moved_support sixFive input 5 delta dLive
    (Nat.pos_of_ne_zero ground) unfixed (by
      intro a b pair same moving
      have low : a.z ≤ i+2 := same.symm ▸ dLow
      have vacant : input a = .empty := by
        by_cases h : input a = .empty
        · exact h
        · have stays := stationary a low h
          have eq := settlement_unique_origin input 5 [] pair (fixedAt_pair stays)
          exact (moving (eq.symm ▸ stays)).elim
      simp [delta,deltaRaw,(read a low).1,(read a low).2,vacant]
      rfl)
  have inGroup := adhesionGroups_closed delta 5 hg hd
    (connectedIn_symm (fun a b h => connected_symmetric delta a b ▸ h) path)
  have below := beq_iff_eq.mp (Bool.and_eq_true_iff.mp stop).2
  have col := beq_iff_eq.mp (Bool.and_eq_true_iff.mp stop).1
  have same : ({u with z := u.z-1} : Site 6) = v := by
    have row : u.z-1 = v.z := by omega
    cases u; cases v; simp_all
  exact ⟨u,inGroup,Or.inr (by rw [same,(read v (by omega)).2]; exact ((occupied_iff _ _ _).mp vLive).2)⟩

end TMAM
