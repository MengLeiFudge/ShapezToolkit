import TMAM.SixFourPinBound

namespace TMAM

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
theorem sixFour_moving_row_connected_origin {raw : Raw 6 Role} {p q d : Site 6}
    (placed : (d,p) ∈ settlement raw 4 []) (fell : d.z < p.z)
    (same : q.z = p.z) (live : q ∈ occupied raw 4) (edge : connected raw q p = true)
    (other : raw q ≠ .C) : (⟨d.z,q.q⟩,q) ∈ settlement raw 4 [] := by
  have moving : ¬ fixedAt raw 4 p := by
    intro fixed
    exact (Nat.ne_of_lt fell) (congrArg Site.z (settlement_unique_destination raw 4 [] placed (fixedAt_pair fixed)))
  have ordinary : raw p ≠ .C := fun hit => (Nat.ne_of_lt fell)
    (congrArg Site.z (settlement_crystal_fixed raw 4 [] placed hit))
  have present := settlement_preserves_occupied_source raw 4 placed
  have noFixed : ¬ fixedAt raw 4 q := fun h => moving
    (fixedAt_neighbor h present ((connected_symmetric raw q p).symm.trans edge))
  obtain ⟨g,hg,hp⟩ := moving_row_has_block raw 4 present moving ordinary
  exact moving_row_common_dest hg hp placed q (moving_row_neighbor hg hp same live noFixed other edge)

private theorem pin_input_keeps_noncrystal (x : Skeleton sixFour) (row : Nat) (q : Fin 6)
    (fit : row < 3) (noncrystal : Grid.raw .empty x ⟨row,q⟩ ≠ .C) :
    pinInput spatial x ⟨row+1,q⟩ = Grid.raw .empty x ⟨row,q⟩ := by
  let raw := Grid.raw .empty x
  have delete : (pinBroken sixFour raw).any (·.contains ⟨row,q⟩) = false := by
    cases found : (pinBroken sixFour raw).any (·.contains ⟨row,q⟩)
    · rfl
    · obtain ⟨g,hg,hp⟩ := List.any_eq_true.mp found
      exact (noncrystal (fusionGroups_sites_crystal _ _ (List.mem_filter.mp hg).1 (List.contains_iff_mem.mp hp))).elim
  change (if row < 3 && !(pinBroken sixFour raw).any (·.contains ⟨row,q⟩) then raw ⟨row,q⟩ else .empty) = _
  rw [delete]
  exact ite_eq_left (by simp [fit])

/-- A row-one ordinary cell marked for removal supplied the new ground cell before the second pin. -/
def sixFourDropMoving (first second : Skeleton sixFour) (q : Fin 6) : Bool :=
  decide (first 0 q = .empty ∧ first 1 q = .N ∧ second 0 q ≠ .empty)

private theorem moving_input_N (first : Skeleton sixFour) (q : Fin 6) (ordinary : first 1 q = .N) :
    pinInput spatial first ⟨2,q⟩ = .N := by
  have orig : Grid.raw .empty first ⟨1,q⟩ = .N := ordinary
  exact (pin_input_keeps_noncrystal first 1 q (by decide) (by rw [orig]; decide)).trans orig

private theorem pin_floor_read (x : Skeleton sixFour) (q : Fin 6) :
    pinInput spatial x ⟨0,q⟩ = (if x 0 q != .empty then .P else .empty) := rfl

private theorem prefix_keeps_cell {a b : Skeleton sixFour} (pref : ColumnPrefix a b) (z : Fin 4)
    (q : Fin 6) (live : a z q ≠ .empty) : b z q = a z q := by
  obtain ⟨k,_,reads,_⟩ := pref q
  by_cases holds : z.val < k
  · exact ((reads z).trans (ite_eq_left holds)).symm
  · exact (live ((reads z).trans (ite_eq_right holds))).elim

/-- All horizontally joined ordinary cells of a ground arrival are marked together. -/
theorem sixFour_dropMoving_horizontal {first second : Skeleton sixFour}
    (chain : StackAppend (pin spatial first) second) (rules : A first) {p q : Fin 6}
    (marked : sixFourDropMoving first second p = true) (near : ringAdjacent p q = true) (other : first 1 q = .N) :
    sixFourDropMoving first second q = true := by
  let input := pinInput spatial first
  unfold sixFourDropMoving at marked ⊢
  obtain ⟨gap,ordinary,arrives⟩ := of_decide_eq_true marked
  have placed := (sixFour_first_pin_ground_arrival chain rules p gap).2 arrives ordinary
  have nP : input ⟨2,p⟩ = .N := moving_input_N first p ordinary
  have nQ : input ⟨2,q⟩ = .N := moving_input_N first q other
  have bond : connected input ⟨2,q⟩ ⟨2,p⟩ = true := by
    rw [connected_symmetric input]
    simp [connected,nP,nQ,near]
  have origin : ((⟨0,q⟩ : Site 6),⟨2,q⟩) ∈ settlement input 4 [] :=
    sixFour_moving_row_connected_origin (raw := input) (q := ⟨2,q⟩) placed (show 0 < 2 by decide) rfl
    ((occupied_iff _ _ _).mpr ⟨show 2 < 4 by decide,by rw [nQ]; decide⟩) bond (by rw [nQ]; decide)
  have atGround : pin spatial first 0 q = .N :=
    (collapse_read_origin sixFour input 4 origin (show 0 < 4 by decide)).2.trans nQ
  have noFloor : first 0 q = .empty := by
    by_cases empty : first 0 q = .empty
    · exact empty
    · have needle : input ⟨0,q⟩ = .P := by
        exact (pin_floor_read first q).trans (by simp [empty])
      have live : (⟨0,q⟩ : Site 6) ∈ occupied input 4 := (occupied_iff input 4 _).mpr
        ⟨show 0 < 4 by decide,by rw [needle]; decide⟩
      have still := fixedAt_pair (fixedAt_ground live rfl)
      have clash := settlement_unique_origin input 4 [] origin still
      exact (by decide : (2 : Nat) ≠ 0) (congrArg Site.z clash) |>.elim
  have pref := stackAppend_columnPrefix (sixFour_pin_K first rules) chain
  have live : pin spatial first 0 q ≠ .empty := fun blank => Role.noConfusion (atGround.symm.trans blank)
  have kept := prefix_keeps_cell pref 0 q live
  exact decide_eq_true ⟨noFloor,other,fun blank => Role.noConfusion (atGround.symm.trans (kept.symm.trans blank))⟩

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
    (placed : (d,p) ∈ settlement raw 4 []) (moving : ¬ fixedAt raw 4 p) (positive : 0 < d.z)
    (lowerFixed : ∀ t ∈ occupied raw 4, t.z < p.z → fixedAt raw 4 t) :
    ∃ q, ConnectedIn (occupiedRow raw 4 p.z) (connected raw) p q ∧ raw ⟨d.z-1,q.q⟩ ≠ .empty := by
  rcases lands_support _ _ [] (moving_pair_mem placed moving) positive with blank | ⟨g,hg,hp,land,q,hq,b,col,level,source⟩
  · exact (List.not_mem_nil blank).elim
  have position : b = ⟨d.z-1,q.q⟩ := by
    have row : b.z = d.z-1 := by omega
    cases b; rw [Site.mk.injEq]; exact ⟨row,col.symm⟩
  refine ⟨q,row_path_of_moving_block hg hp hq,?_⟩
  rw [← position]
  have dest : ((⟨d.z,q.q⟩ : Site 6),q) ∈ settlement raw 4 [] := List.mem_append_right _ (land q hq)
  rcases source with fixture | ⟨s,hs⟩
  · exact ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ (fixedAt_pair fixture))).2
  · have entry : (b,s) ∈ settlement raw 4 [] := List.mem_append_right _ hs
    have under := settlement_reflects_column_order raw 4 [] entry dest col.symm (by change b.z < d.z; omega)
    have qRow : q.z = p.z := by
      obtain ⟨row,_,members⟩ := movingLayers_member _ _ _ hg
      exact (members q hq).1.trans (members p hp).1.symm
    have live := settlement_preserves_occupied_source _ _ entry
    have fixed := lowerFixed s live (qRow ▸ under)
    have same := settlement_unique_destination raw 4 [] entry (fixedAt_pair fixed)
    exact same.symm ▸ ((occupied_iff _ _ _).mp live).2

/-- The landing row is the first row above the highest lower blocker reachable in the source row.
A block with no lower blocker lands on the floor. -/
def SixFourRowLanding (raw : Raw 6 Role) (p : Site 6) (row : Nat) : Prop :=
  (∀ q, ConnectedIn (occupiedRow raw 4 p.z) (connected raw) p q →
    ∀ z < p.z, raw ⟨z,q.q⟩ ≠ .empty → z < row) ∧
  (row = 0 ∨ ∃ q, ConnectedIn (occupiedRow raw 4 p.z) (connected raw) p q ∧ raw ⟨row-1,q.q⟩ ≠ .empty)

/-- When all lower rows are fixed and each crystal in the source row is directly supported,
only connectivity in the source row and lower occupancy determine its landing. -/
theorem sixFour_row_landing {raw : Raw 6 Role} {p d : Site 6} (placed : (d,p) ∈ settlement raw 4 [])
    (positive : 0 < p.z)
    (lowerFixed : ∀ t ∈ occupied raw 4, t.z < p.z → t ∈ (stationaryGroups (adhesionGroups raw 4)).flatten)
    (crystalFoot : ∀ q, raw ⟨p.z,q⟩ = .C → raw ⟨p.z-1,q⟩ ≠ .empty) :
    SixFourRowLanding raw p d.z := by
  have source := settlement_preserves_occupied_source raw 4 placed
  have within := ((occupied_iff _ _ _).mp source).1
  have nonascending := settlement_nonascending raw 4 [] placed
  have crystallized {q : Site 6} (row : q.z = p.z) (hit : raw q = .C) : fixedAt raw 4 q := by
    have read : raw ⟨p.z,q.q⟩ = .C := by cases q; cases row; exact hit
    have top : q.z = p.z-1+1 := by omega
    have base : (⟨p.z-1,q.q⟩ : Site 6) ∈ occupied raw 4 := (occupied_iff _ _ _).mpr
      ⟨by change p.z-1 < 4; omega,crystalFoot q.q read⟩
    have fixed := lowerFixed _ base (show p.z-1 < p.z by omega)
    have coord : q = ⟨p.z-1+1,q.q⟩ := by cases q; rw [Site.mk.injEq]; exact ⟨top,rfl⟩
    have atQ : q ∈ occupied raw 4 := (occupied_iff _ _ _).mpr
      ⟨row.symm ▸ within,fun h => Role.noConfusion (hit.symm.trans h)⟩
    exact coord.symm ▸ stationary_cell_above raw 4 (p.z-1) q.q fixed (coord ▸ atQ)
  constructor
  · intro q path z low material
    by_cases same : d.z = p.z
    · exact same.symm ▸ low
    have falls : d.z < p.z := by omega
    have starts : ((⟨d.z,p.q⟩ : Site 6),p) ∈ settlement raw 4 [] := by
      have col := settlement_column raw 4 [] placed
      have eq : d = ⟨d.z,p.q⟩ := by cases d; rw [Site.mk.injEq]; exact ⟨rfl,col⟩
      exact eq ▸ placed
    have transport {a b : Site 6} (path : ConnectedIn (occupiedRow raw 4 p.z) (connected raw) a b)
        (origin : ((⟨d.z,a.q⟩ : Site 6),a) ∈ settlement raw 4 []) :
        ((⟨d.z,b.q⟩ : Site 6),b) ∈ settlement raw 4 [] := by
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
          have lands := settlement_unique_destination raw 4 [] origin (fixedAt_pair aFixed)
          have level := congrArg Site.z lands
          change d.z = a.z at level
          omega
        exact ih (sixFour_moving_row_connected_origin (d := ⟨d.z,a.q⟩) origin
          (show d.z < a.z by omega) (br.trans ar.symm)
          (List.mem_filter.mp hb).1 back notCrystal)
    have origin := transport path starts
    have row : q.z = p.z := beq_iff_eq.mp (List.mem_filter.mp (reaches_domain
      (connectedIn_symm (fun a b e => connected_symmetric raw a b ▸ e) path))).2
    have floor : (⟨z,q.q⟩ : Site 6) ∈ occupied raw 4 := (occupied_iff _ _ _).mpr ⟨by change z < 4; omega,material⟩
    exact settlement_ordered raw 4 [] _ (fixedAt_pair (lowerFixed _ floor low)) _ origin rfl (show z < q.z by omega)
  · by_cases ground : d.z = 0
    · exact Or.inl ground
    right
    by_cases fixed : fixedAt raw 4 p
    · have same : d = p := settlement_unique_destination raw 4 [] placed (fixedAt_pair fixed)
      rw [same]
      exact fixed_row_foot positive fixed crystalFoot
    · exact moving_row_foot placed fixed (Nat.pos_of_ne_zero ground) lowerFixed

/-- Shifting a source row and all its lower blockers up by one raises a positive landing by one. -/
theorem sixFour_shift_top_landing {a b : Raw 6 Role} {q : Fin 6} {d e : Site 6}
    (oldPlaced : (d,⟨2,q⟩) ∈ settlement a 4 []) (newPlaced : (e,⟨3,q⟩) ∈ settlement b 4 [])
    (positive : 0 < d.z)
    (aFixed : ∀ t ∈ occupied a 4, t.z < 2 → t ∈ (stationaryGroups (adhesionGroups a 4)).flatten)
    (bFixed : ∀ t ∈ occupied b 4, t.z < 3 → t ∈ (stationaryGroups (adhesionGroups b 4)).flatten)
    (aCrystal : ∀ w, a ⟨2,w⟩ = .C → a ⟨1,w⟩ ≠ .empty)
    (bCrystal : ∀ w, b ⟨3,w⟩ = .C → b ⟨2,w⟩ ≠ .empty)
    (paths : ∀ w, ConnectedIn (occupiedRow a 4 2) (connected a) ⟨2,q⟩ ⟨2,w⟩ ↔
      ConnectedIn (occupiedRow b 4 3) (connected b) ⟨3,q⟩ ⟨3,w⟩)
    (blockers : ∀ w, ConnectedIn (occupiedRow a 4 2) (connected a) ⟨2,q⟩ ⟨2,w⟩ →
      ∀ z < 2, (b ⟨z+1,w⟩ ≠ .empty ↔ a ⟨z,w⟩ ≠ .empty)) :
    e = {d with z := d.z+1} := by
  have old := sixFour_row_landing oldPlaced (show 0 < 2 by decide) aFixed aCrystal
  have new := sixFour_row_landing newPlaced (show 0 < 3 by decide) bFixed bCrystal
  have dCap : d.z ≤ 2 := settlement_nonascending a 4 [] oldPlaced
  have eCap : e.z ≤ 3 := settlement_nonascending b 4 [] newPlaced
  have oldFoot := old.2.resolve_left (Nat.ne_of_gt positive)
  obtain ⟨s,oldPath,foot⟩ := oldFoot
  have sRow : s.z = 2 := beq_iff_eq.mp (List.mem_filter.mp (reaches_domain (connectedIn_symm
    (fun u v edge => connected_symmetric a u v ▸ edge) oldPath))).2
  have sEq : s = ⟨2,s.q⟩ := by cases s; rw [Site.mk.injEq]; exact ⟨sRow,rfl⟩
  rw [sEq] at oldPath
  have dUnder : d.z-1 < 2 := by omega
  have bFoot := (blockers s.q oldPath (d.z-1) dUnder).mpr foot
  have lower : d.z-1+1 < e.z :=
    new.1 _ ((paths s.q).mp oldPath) (d.z-1+1) (by change d.z-1+1 < 3; omega) bFoot
  obtain ⟨t,newPath,stop⟩ := new.2.resolve_left (by omega)
  have tRow : t.z = 3 := beq_iff_eq.mp (List.mem_filter.mp (reaches_domain (connectedIn_symm
    (fun u v edge => connected_symmetric b u v ▸ edge) newPath))).2
  have tEq : t = ⟨3,t.q⟩ := by cases t; rw [Site.mk.injEq]; exact ⟨tRow,rfl⟩
  rw [tEq] at newPath
  have oldReach := (paths t.q).mpr newPath
  have shifted : e.z-2+1 = e.z-1 := by omega
  have aStop := (blockers t.q oldReach (e.z-2) (by omega)).mp
    (by rw [shifted]; exact stop)
  have upper : e.z-2 < d.z := old.1 _ oldReach (e.z-2) (by change e.z-2 < 2; omega) aStop
  have rowEq : e.z = d.z+1 := by omega
  cases e
  rw [Site.mk.injEq]
  exact ⟨rowEq,(settlement_column b 4 [] newPlaced).trans (settlement_column a 4 [] oldPlaced).symm⟩

private theorem transport_row_path {a b : Raw 6 Role} {low high : Nat} (highFits : high < 4)
    (keep : Fin 6 → Prop) (copy : ∀ q, keep q → b ⟨high,q⟩ = a ⟨low,q⟩)
    (closed : ∀ q w, keep q → connected a ⟨low,q⟩ ⟨low,w⟩ = true → keep w)
    {q w : Fin 6} (kept : keep q)
    (path : ConnectedIn (occupiedRow a 4 low) (connected a) ⟨low,q⟩ ⟨low,w⟩) :
    ConnectedIn (occupiedRow b 4 high) (connected b) ⟨high,q⟩ ⟨high,w⟩ := by
  let lift (p : Site 6) : Site 6 := ⟨high,p.q⟩
  have reads {p : Site 6} (hp : p ∈ occupiedRow a 4 low) : p = ⟨low,p.q⟩ := by
    have row := beq_iff_eq.mp (List.mem_filter.mp hp).2
    cases p
    rw [Site.mk.injEq]
    exact ⟨row,rfl⟩
  have live {p : Site 6} (hp : p ∈ occupiedRow a 4 low) (hk : keep p.q) :
      lift p ∈ occupiedRow b 4 high := by
    apply row_member ((occupied_iff _ _ _).mpr ⟨highFits,?_⟩) rfl
    change b ⟨high,p.q⟩ ≠ .empty
    rw [copy _ hk,← reads hp]
    exact ((occupied_iff _ _ _).mp (List.mem_filter.mp hp).1).2
  have walk {p : Site 6} (walk : ConnectedIn (occupiedRow a 4 low) (connected a) p ⟨low,w⟩)
      (hp : keep p.q) : ConnectedIn (occupiedRow b 4 high) (connected b) (lift p) (lift ⟨low,w⟩) := by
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
theorem sixFour_shift_top_paths {a b : Raw 6 Role} {keep : Fin 6 → Bool}
    (copy : ∀ q, b ⟨3,q⟩ = if keep q then a ⟨2,q⟩ else .empty)
    (closed : ∀ q w, keep q = true → connected a ⟨2,q⟩ ⟨2,w⟩ = true → keep w = true)
    (q w : Fin 6) (kept : keep q = true) :
    ConnectedIn (occupiedRow a 4 2) (connected a) ⟨2,q⟩ ⟨2,w⟩ ↔
      ConnectedIn (occupiedRow b 4 3) (connected b) ⟨3,q⟩ ⟨3,w⟩ := by
  have back (v : Fin 6) (hk : keep v = true) : b ⟨3,v⟩ = a ⟨2,v⟩ := (copy v).trans (ite_eq_left hk)
  refine ⟨transport_row_path (by decide) (fun v => keep v = true) back closed kept,?_⟩
  intro path
  apply transport_row_path (by decide) (fun v => keep v = true) (fun v hv => (back v hv).symm) _ kept path
  intro u v _ edge
  cases flag : keep v
  · have empty := (copy v).trans (ite_eq_right (by simp [flag]))
    simp [connected,empty] at edge
  · rfl

/-- A view that retains a moving block's landed source row retains a path from any cell of the
block to a supporting contact. -/
theorem sixFour_landed_block_support {raw view : Raw 6 Role} {d s : Site 6}
    (pair : (d,s) ∈ settlement raw 4 []) (above : 0 < d.z) (fell : d.z < s.z) (fits : d.z < 4)
    (reads : ∀ a b, (a,b) ∈ settlement raw 4 [] → a.z = d.z → b.z = s.z → view a = raw b) :
    ∃ u v, ConnectedIn (occupied view 4) (connected view) d u ∧ (∃ origin, (v,origin) ∈ settlement raw 4 []) ∧
      u.z = d.z ∧ u.q = v.q ∧ v.z+1 = u.z := by
  let fixed := (stationaryGroups (adhesionGroups raw 4)).flatten
  let blocks := (physics% movingLayers) raw 4 fixed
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
    obtain ⟨_,_,row⟩ := movingLayers_member raw 4 fixed hg
    exact (row p hp).1.trans (row s hs).1.symm
  have values (p : Site 6) (hp : p ∈ g) : place p ∈ occupied view 4 ∧ view (place p) = raw p := by
    have origin : (place p,p) ∈ settlement raw 4 [] := List.mem_append_right _ (landed p hp)
    have same := reads _ _ origin rfl (sameRow p hp)
    have source := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source raw 4 origin)).2
    exact ⟨(occupied_iff _ _ _).mpr ⟨fits,same ▸ source⟩,same⟩
  have lift (p : Site 6) (hp : p ∈ g) (q : Site 6) (hq : q ∈ g)
      (edge : connected raw p q = true) : connected view (place p) (place q) = true := by
    have level := (sameRow p hp).trans (sameRow q hq).symm
    simpa [connected,place,(values p hp).2,(values q hq).2,level] using edge
  have path := movingLayers_path raw 4 fixed hg hs hu
  have projected : ConnectedIn (occupied view 4) (connected view) (place s) (place u) := by
    refine reaches_map g _ _ _ (fun p => decide (p = u)) (fun p => decide (p = place u)) place
      (fun p hp => (values p hp).1) lift ?_ path
    intro p hp finish
    have equal : p = u := of_decide_eq_true finish
    subst p
    exact .seed (values u hp).1 (by simp)
  have atD : place s = d := by
    have col := settlement_column raw 4 [] pair
    cases d
    rw [Site.mk.injEq]
    exact ⟨rfl,col.symm⟩
  refine ⟨place u,v,atD ▸ projected,?_,rfl,hq,hz⟩
  rcases foot with h | ⟨origin,placed⟩
  · exact ⟨v,fixedAt_pair h⟩
  · exact ⟨origin,List.mem_append_right _ placed⟩


/-- Removing complete ordinary components from row two leaves each other cell grounded if the
other rows still have their vertical supports. -/
theorem sixFour_prune_raised_grounded {a b : Skeleton sixFour} (control : K a) (drop : Fin 6 → Bool)
    (read : ∀ p, Grid.raw .empty b p = if p.z = 2 ∧ drop p.q = true then .empty else Grid.raw .empty a p)
    (base : ∀ q, b 1 q ≠ .empty → b 0 q ≠ .empty)
    (foot : ∀ q, b 2 q = .P ∨ b 2 q = .C → b 1 q ≠ .empty)
    (tower : ∀ q, b 3 q ≠ .empty → b 2 q = .C)
    (crystalKeep : ∀ q, a 2 q = .C → drop q = false)
    (closed : ∀ q w, a 2 q = .N → a 2 w = .N → ringAdjacent q w = true →
      drop q = false → drop w = false) : G b := by
  let raw := Grid.raw .empty a
  let out := Grid.raw .empty b
  let Walk := fun p => Reaches (occupied out 4) (supportWalk out) (·.z == 0) p
  have occ (p : Site 6) (fit : p.z < 4) (live : out p ≠ .empty) : p ∈ occupied out 4 :=
    (occupied_iff _ _ _).mpr ⟨fit,live⟩
  have down (z : Nat) (q : Fin 6) (fit : z+1 < 4) (live : out ⟨z+1,q⟩ ≠ .empty) (below : Walk ⟨z,q⟩) :
      Walk ⟨z+1,q⟩ := .step (occ _ fit live) (by simp [supportWalk,lowerStep]) below
  have ground (q : Fin 6) (live : out ⟨0,q⟩ ≠ .empty) : Walk ⟨0,q⟩ :=
    .seed (occ _ (by change 0 < 4; decide) live) rfl
  have one (q : Fin 6) (live : out ⟨1,q⟩ ≠ .empty) : Walk ⟨1,q⟩ :=
    down 0 q (by decide) live (ground q (base q live))
  have two (q : Fin 6) (live : out ⟨2,q⟩ ≠ .empty) (under : out ⟨1,q⟩ ≠ .empty) : Walk ⟨2,q⟩ :=
    down 1 q (by decide) live (one q under)
  have isTwo {p : Site 6} (row : p.z = 2) : p = ⟨2,p.q⟩ := by
    cases p
    rw [Site.mk.injEq]
    exact ⟨row,rfl⟩
  have unchanged (q : Fin 6) (keep : drop q = false) : out ⟨2,q⟩ = raw ⟨2,q⟩ := (read _).trans (ite_eq_right (fun h => Bool.noConfusion (keep.symm.trans h.2)))
  have follows {p : Site 6} (path : Reaches (occupied raw 4) (supportWalk raw) (supportSeed raw true) p)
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
          exact .step (occ _ (by change 2 < 4; decide) nonempty) (by simp [supportWalk,connected,atP,atN,val,notPin,near]) tail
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
  apply grounded_of_walks b
  intro p mem
  obtain ⟨within,live⟩ := (occupied_iff _ _ _).mp mem
  obtain ⟨z,q⟩ := p
  have casesZ : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by change z < 4 at within; omega
  rcases casesZ with rfl | rfl | rfl | rfl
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
      have oldOcc : (⟨2,q⟩ : Site 6) ∈ occupied raw 4 := (occupied_iff _ _ _).mpr
        ⟨by change 2 < 4; decide, (unchanged q keep) ▸ live⟩
      exact follows (controllable_walk_in a control raw 4 (fun _ p => ⟨p,rfl⟩) oldOcc) rfl original keep
  · have crystal := tower q live
    exact down 2 q (by decide) live (two q (fun blank => Role.noConfusion (crystal.symm.trans blank)) (foot q (Or.inr crystal)))


/-- Removing whole components of a one-row ordinary delta preserves its append certificate. -/
theorem sixFour_prune_band_append {a b a' b' : Skeleton sixFour} (append : AppendableDelta a b)
    (pref : ColumnPrefix a' b') (drop : Fin 6 → Bool)
    (band : ∀ p, deltaRaw a b p ≠ .empty → p.z = 2)
    (result : ∀ p, deltaRaw a' b' p = if drop p.q then .empty else deltaRaw a b p)
    (foot : ∀ q, Grid.raw .empty b' ⟨1,q⟩ = Grid.raw .empty b ⟨1,q⟩)
    (closed : ∀ p q, connected (deltaRaw a b) p q = true → drop p.q = false → drop q.q = false) :
    AppendableDelta a' b' := by
  let raw := deltaRaw a b
  let out := deltaRaw a' b'
  refine ⟨pref,columnPrefix_delta_crystal_free pref,?_⟩
  intro h hh
  obtain ⟨p,hp⟩ := adhesionGroup_has_site out 4 hh
  have live := adhesionGroups_occupied out 4 hh hp
  obtain ⟨fit,value⟩ := (occupied_iff _ _ _).mp live
  have keep : drop p.q = false := by
    cases flag : drop p.q
    · rfl
    · exact (value ((result p).trans (ite_eq_left flag))).elim
  have copied {v : Site 6} (kept : drop v.q = false) : out v = raw v := (result v).trans (ite_eq_right (fun h => Bool.noConfusion (kept.symm.trans h)))
  have oldLive : p ∈ occupied raw 4 := (occupied_iff _ _ _).mpr ⟨fit,copied keep ▸ value⟩
  obtain ⟨g,hg,inG⟩ := adhesionGroups_cover raw 4 oldLive
  have transport {v : Site 6} (path : ConnectedIn (occupied raw 4) (connected raw) v p) :
      drop v.q = false ∧ ConnectedIn (occupied out 4) (connected out) v p := by
    induction path with
    | @seed v mem hit =>
      have eq : v = p := of_decide_eq_true hit
      subst v
      exact ⟨keep,.seed live (by simp)⟩
    | @step u v mem edge tail ih =>
      have both := closed v u (connected_symmetric raw u v ▸ edge) ih.1
      have liveU := (occupied_iff _ _ _).mp mem
      have present : u ∈ occupied out 4 := (occupied_iff _ _ _).mpr ⟨liveU.1,copied both ▸ liveU.2⟩
      have bond : connected out u v = true := by simpa only [connected,copied both,copied ih.1] using edge
      exact ⟨both,.step present bond ih.2⟩
  obtain ⟨u,hu,support⟩ := append.2.2 g hg
  have uLive := ((occupied_iff _ _ _).mp (adhesionGroups_occupied raw 4 hg hu)).2
  have row : u.z = 2 := band u uLive
  have inH := adhesionGroups_closed out 4 hh hp (transport (adhesionGroups_connectedIn raw 4 hg hu inG)).2
  refine ⟨u,inH,Or.inr ?_⟩
  have below : ({u with z := u.z-1} : Site 6) = ⟨1,u.q⟩ := by
    rw [Site.mk.injEq]
    exact ⟨by change u.z-1 = 1; omega,rfl⟩
  rcases support with atGround | under
  · omega
  · rw [below,foot]; rwa [below] at under


end TMAM
