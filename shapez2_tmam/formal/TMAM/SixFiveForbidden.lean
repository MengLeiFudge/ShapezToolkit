import TMAM.SixFiveCutStable
import TMAM.SixFivePeel

namespace TMAM

/-! The three oriented obstructions in §03-14-local. The low group faces left
and the high crystal run faces right. Rows are numbered from the ground. -/

private def Solid65 (r : Role) : Prop := r = .N ∨ r = .C

private theorem Solid65.live {r : Role} (h : Solid65 r) : r ≠ .empty := by
  rcases h with h | h <;> rw [h] <;> decide

private theorem Solid65.noPin {r : Role} (h : Solid65 r) : r ≠ .P := by
  rcases h with h | h <;> rw [h] <;> decide

private def Packed65 (x : Skeleton sixFive) (q : Fin 6) (cap : Fin 5) : Prop :=
  x cap q = .C ∧ ∀ z : Fin 5, z.val < cap.val → x z q ≠ .empty

private theorem Packed65.live {x : Skeleton sixFive} {q : Fin 6} {cap z : Fin 5}
    (packed : Packed65 x q cap) (le : z.val ≤ cap.val) : x z q ≠ .empty := by
  rcases Nat.lt_or_eq_of_le le with lt | same
  · exact packed.2 z lt
  · rw [Fin.ext same,packed.1]; decide

private def ObstructionAtTwo65 (x : Skeleton sixFive) (l r : Fin 6) : Prop :=
  x 1 l = .C ∨ x 2 l = .C ∨ Solid65 (x 2 r)

/-- The three rows in §03-14-local, with the two suspended groups facing their
respective flanks. The foot condition records the support of a normal left
neighbor in the original three-column half. -/
structure ForbiddenThreeRowWindow65 (x : Skeleton sixFive) (l m r : Fin 6) : Prop where
  flanks : ∀ q, ringAdjacent m q = true ↔ q = l ∨ q = r
  ground : x 0 m = .empty
  low : x 1 m = .N
  leftLow : Solid65 (x 1 l)
  leftFoot : x 1 l = .N → x 0 l ≠ .empty
  rightPin : x 1 r = .P
  rows :
    (x 2 m = .empty ∧ x 3 m = .C ∧ ¬ Solid65 (x 3 l) ∧
      (x 4 m = .C → ¬ Solid65 (x 4 l)) ∧
      (Packed65 x r 3 ∨ x 4 m = .C ∧ Packed65 x r 4) ∧ ObstructionAtTwo65 x l r) ∨
    (x 2 m = .N ∧ x 3 m = .empty ∧ x 4 m = .C ∧ ¬ Solid65 (x 4 l) ∧
      Packed65 x r 4 ∧ Solid65 (x 3 r) ∧ ObstructionAtTwo65 x l r) ∨
    (x 2 m = .empty ∧ x 3 m = .empty ∧ x 4 m = .C ∧ ¬ Solid65 (x 4 l) ∧
      Packed65 x r 4 ∧ Solid65 (x 2 r) ∧ Solid65 (x 3 r) ∧ (x 1 l = .C ∨ x 2 l = .C))

/-- A consecutive three-column window oriented from its low support flank to its high support flank. -/
def ForbiddenThreeRow65 (x : Skeleton sixFive) : Prop :=
  ∃ l m r, ForbiddenThreeRowWindow65 x l m r

private def Settled65 (raw : Raw 6 Role) : Skeleton sixFive := collapse sixFive .empty id raw 5 []
private theorem rawRead65 (x : Skeleton sixFive) (z : Fin 5) (q : Fin 6) :
    Grid.raw .empty x ⟨z.val,q⟩ = x z q := dite_eq_left z.isLt

private abbrev Fixed65 (raw : Raw 6 Role) : Group 6 := (stationaryGroups (adhesionGroups raw 5)).flatten
private abbrev Origins65 (raw : Raw 6 Role) := settlement raw 5 []

private theorem origin65 (raw : Raw 6 Role) (z : Fin 5) (q : Fin 6)
    (live : Settled65 raw z q ≠ .empty) : ∃ s, (⟨z.val,q⟩,s) ∈ Origins65 raw :=
  collapse_has_origin sixFive raw 5 ((occupied_iff _ _ _).mpr ⟨z.isLt,fun h => live ((dite_eq_left z.isLt).symm.trans h)⟩)

private theorem read65 (raw : Raw 6 Role) (z : Fin 5) (q : Fin 6) {s : Site 6}
    (origin : (⟨z.val,q⟩,s) ∈ Origins65 raw) : Settled65 raw z q = raw s :=
  (dite_eq_left z.isLt).symm.trans (collapse_read_origin sixFive raw 5 origin z.isLt).2

private theorem fixedPair65 (raw : Raw 6 Role) {p : Site 6} (mem : p ∈ Fixed65 raw) :
    (p,p) ∈ Origins65 raw := by
  obtain ⟨g,hg,hp⟩ := List.mem_flatten.mp mem
  exact settlement_keeps_fixed raw 5 [] (by simpa [removeBroken] using hg) hp

private theorem siteOf65 {a b : Site 6} (row : a.z = b.z) (col : a.q = b.q) : a = b := by
  cases a; cases b; exact (Site.mk.injEq _ _ _ _).mpr ⟨row,col⟩

private theorem packedOrigins65 (raw : Raw 6 Role) (q : Fin 6) (cap : Fin 5)
    (packed : Packed65 (Settled65 raw) q cap) (z : Fin 5) (le : z.val ≤ cap.val) :
    (⟨z.val,q⟩,⟨z.val,q⟩) ∈ Origins65 raw := by
  have atCap : (⟨cap.val,q⟩,⟨cap.val,q⟩) ∈ Origins65 raw := by
    obtain ⟨s,h⟩ := origin65 raw cap q (packed.live (Nat.le_refl _))
    have fixed := settlement_crystal_fixed raw 5 [] h ((read65 raw cap q h).symm.trans packed.1)
    exact fixed ▸ h
  obtain ⟨s,h⟩ := origin65 raw z q (packed.live le)
  have bound (i : Nat) (remaining : i ≤ cap.val) (s : Site 6) (pair : (⟨i,q⟩,s) ∈ Origins65 raw) : s.z ≤ i := by
    suffices aux : ∀ d : Nat, ∀ i : Nat, i + d = cap.val → ∀ s : Site 6,
        (⟨i,q⟩,s) ∈ Origins65 raw → s.z ≤ i by
      exact aux (cap.val-i) i (by omega) s pair
    intro d
    induction d with
    | zero =>
      intro j jEq u hu
      have eq : j = cap.val := by omega
      subst j
      have unique := settlement_unique_origin raw 5 [] hu atCap
      exact Nat.le_of_eq (congrArg Site.z unique)
    | succ d ih =>
      intro j eq u hu
      have fit : j+1 < 5 := by have := cap.isLt; omega
      obtain ⟨next,hn⟩ := origin65 raw ⟨j+1,fit⟩ q (packed.live (by change j+1 ≤ cap.val; omega))
      have upper := ih (j+1) (by omega) next hn
      have earlier := settlement_reflects_column_order raw 5 [] hu hn rfl (by change j < j+1; omega)
      omega
  have row := Nat.le_antisymm (bound z.val le s h) (settlement_nonascending raw 5 [] h)
  have col := (settlement_column raw 5 [] h).symm
  exact siteOf65 row col ▸ h

private theorem packedFixed65 (raw : Raw 6 Role) (q : Fin 6) (cap : Fin 5)
    (packed : Packed65 (Settled65 raw) q cap) (z : Nat) (le : z ≤ cap.val) :
    (⟨z,q⟩ : Site 6) ∈ Fixed65 raw := by
  induction z with
  | zero =>
    have live := settlement_preserves_occupied_source raw 5 (packedOrigins65 raw q cap packed 0 le)
    obtain ⟨g,hg,hp⟩ := adhesionGroups_cover raw 5 live
    exact List.mem_flatten.mpr ⟨g,stationaryGroups_ground _ hg (List.any_eq_true.mpr ⟨_,hp,rfl⟩),hp⟩
  | succ z ih =>
    have fits : z+1 < 5 := by have := cap.isLt; omega
    have source := settlement_preserves_occupied_source raw 5
      (packedOrigins65 raw q cap packed ⟨z+1,fits⟩ le)
    exact stationary_cell_above raw 5 z q (ih (by omega)) source

private theorem fixedNeighbor65 (raw : Raw 6 Role) (a b : Site 6) (aFixed : a ∈ Fixed65 raw)
    (bLive : b ∈ occupied raw 5) (edge : connected raw b a = true) : b ∈ Fixed65 raw := by
  obtain ⟨g,hg,ha⟩ := List.mem_flatten.mp aFixed
  have group := stationaryGroups_subset _ hg
  exact List.mem_flatten.mpr ⟨g,hg,adhesionGroups_closed raw 5 group ha
    (.step bLive edge (.seed (adhesionGroups_occupied _ _ group ha) (by simp)))⟩

private theorem connectedNormal65 (raw : Raw 6 Role) (p q : Site 6) (normal : raw p = .N)
    (edge : connected raw p q = true) : p.z = q.z ∧ ringAdjacent p.q q.q = true ∧ raw q ≠ .P := by
  simp [connected,normal,Bool.and_eq_true,and_assoc] at edge
  exact ⟨edge.2.2.1,edge.2.2.2,edge.2.1⟩

private theorem noMovedIsolated65 (raw : Raw 6 Role) (m : Fin 6)
    (p : Site 6) (origin : (⟨1,m⟩,p) ∈ Origins65 raw) (later : p.z ≠ 1)
    (normal : Settled65 raw 1 m = .N) (floor : Settled65 raw 0 m = .empty)
    (neighbors : ∀ q, ringAdjacent m q = true → Settled65 raw 1 q = .C ∨ Settled65 raw 1 q = .P) : False := by
  let dst : Site 6 := ⟨1,m⟩
  let after := Grid.raw .empty (Settled65 raw)
  let view : Raw 6 Role := fun p => if after p = .C then .empty else after p
  have shifting : dst ∉ Fixed65 raw := by
    intro h
    have same := settlement_unique_origin raw 5 [] origin (fixedPair65 raw h)
    exact later (congrArg Site.z same)
  have afterOne (q : Fin 6) : after ⟨1,q⟩ = Settled65 raw 1 q := rawRead65 _ 1 q
  have viewOne (q : Fin 6) : view ⟨1,q⟩ = (if Settled65 raw 1 q = .C then .empty else Settled65 raw 1 q) :=
    congrArg (fun r : Role => if r = .C then .empty else r) (afterOne q)
  have start : dst ∈ occupied after 5 := (occupied_iff _ _ _).mpr
    ⟨show 1 < 5 by decide,fun h => Role.noConfusion (normal.symm.trans ((afterOne m).symm.trans h))⟩
  obtain ⟨u,v,path,present,below,_⟩ := collapse_projected_moved_support sixFive raw 5 view start (show 0 < 1 by decide) shifting (by
    intro a b origin fit moving
    have read : after a = raw b := (collapse_read_origin sixFive raw 5 origin fit).2
    by_cases crystal : after a = .C
    · exact (moving (List.mem_flatten.mpr (settlement_crystal_group_fixed raw 5 origin (read.symm.trans crystal)))).elim
    · exact ite_eq_right crystal)
  have viewNormal : view dst = .N := (viewOne m).trans (by rw [normal]; rfl)
  cases path with
  | seed _ eq =>
    have same : dst = u := of_decide_eq_true eq
    subst u
    change lowerStep dst v = true at below
    have bv := Bool.and_eq_true_iff.mp below
    have loc : v = ⟨0,m⟩ := siteOf65 (Nat.succ.inj (beq_iff_eq.mp bv.2 : 1 = v.z+1)).symm (beq_iff_eq.mp bv.1).symm
    subst v
    exact ((occupied_iff _ _ _).mp present).2 floor
  | @step _ next _ edge rest =>
    obtain ⟨row,near,nonpin⟩ := connectedNormal65 view dst next viewNormal edge
    have eq : next = ⟨1,next.q⟩ := siteOf65 row.symm rfl
    rcases neighbors next.q near with c | p
    · exact ((occupied_iff _ _ _).mp (reaches_domain rest)).2 (by rw [eq,viewOne,c]; rfl)
    · exact nonpin (by rw [eq,viewOne,p]; rfl)

private theorem pinnedWallBlocks65 (raw : Raw 6 Role) (z : Fin 5) (m q : Fin 6)
    (near : ringAdjacent m q = true) (fixed : (⟨z.val,q⟩ : Site 6) ∈ Fixed65 raw)
    (wall : Solid65 (raw ⟨z.val,q⟩)) (normal : raw ⟨z.val,m⟩ = .N)
    {d : Site 6} (origin : (d,⟨z.val,m⟩) ∈ Origins65 raw) : d.z = z.val := by
  have live : (⟨z.val,m⟩ : Site 6) ∈ occupied raw 5 := (occupied_iff _ _ _).mpr ⟨z.isLt,by simp [normal]⟩
  have bond : connected raw ⟨z.val,m⟩ ⟨z.val,q⟩ = true := by
    rcases wall with h | h <;> simp [connected,near,normal,h]
  have pair := fixedPair65 raw (fixedNeighbor65 raw _ _ fixed live bond)
  exact congrArg Site.z (settlement_unique_destination raw 5 [] origin pair)

private theorem windowWall65 {x : Skeleton sixFive} {l m r : Fin 6}
    (bad : ForbiddenThreeRowWindow65 x l m r) : ∃ cap : Fin 5, 3 ≤ cap.val ∧ Packed65 x r cap := by
  rcases bad.rows with ⟨_,_,_,_,h,_⟩ | ⟨_,_,_,_,h,_,_⟩ | ⟨_,_,_,_,h,_,_,_⟩
  · rcases h with h | ⟨_,h⟩
    · exact ⟨3,by decide,h⟩
    · exact ⟨4,by decide,h⟩
  · exact ⟨4,by decide,h⟩
  · exact ⟨4,by decide,h⟩

private theorem crystalFixed65 (raw : Raw 6 Role) (z : Fin 5) (q : Fin 6)
    (crystal : Settled65 raw z q = .C) : (⟨z.val,q⟩ : Site 6) ∈ Fixed65 raw := by
  obtain ⟨s,pair⟩ := origin65 raw z q (by rw [crystal]; decide)
  have role := (read65 raw z q pair).symm.trans crystal
  have eq := settlement_crystal_fixed raw 5 [] pair role
  subst s
  exact List.mem_flatten.mpr (settlement_crystal_group_fixed raw 5 pair role)

private theorem lowOrigin65 (raw : Raw 6 Role) (l m r : Fin 6)
    (bad : ForbiddenThreeRowWindow65 (Settled65 raw) l m r) :
    ((⟨1,m⟩ : Site 6),⟨1,m⟩) ∈ Origins65 raw := by
  obtain ⟨s,origin⟩ := origin65 raw 1 m (by rw [bad.low]; decide)
  obtain ⟨cap,atLeast,wall⟩ := windowWall65 bad
  have rightNear := (bad.flanks r).mpr (.inr rfl)
  have leftNear := (bad.flanks l).mpr (.inl rfl)
  have lower : 1 ≤ s.z := settlement_nonascending raw 5 [] origin
  have col : s.q = m := (settlement_column raw 5 [] origin).symm
  have row : s.z = 1 := by
    have noRight (z d : Fin 5) (p : Site 6) (within : z.val ≤ cap.val)
        (pRow : p.z = z.val) (pair : (⟨d.val,m⟩,p) ∈ Origins65 raw)
        (normal : Settled65 raw d m = .N) (solid : Solid65 (Settled65 raw z r)) : d.val = z.val := by
      have addr : p = ⟨z.val,m⟩ := siteOf65 pRow (settlement_column raw 5 [] pair).symm
      subst p
      have wEq := read65 raw z r (packedOrigins65 raw r cap wall z within)
      exact pinnedWallBlocks65 raw z m r rightNear (packedFixed65 raw r cap wall _ within) (wEq ▸ solid)
        ((read65 raw d m pair).symm.trans normal) pair
    rcases bad.rows with ⟨_,hi,_,_,_,obstacle⟩ | ⟨second,_,hi,_,_,r3,_⟩ | ⟨_,_,hi,_,_,r2,r3,_⟩
    · have top := fixedPair65 raw (crystalFixed65 raw 3 m hi)
      have upper : s.z < 3 := settlement_reflects_column_order raw 5 [] origin top rfl (show 1 < (3 : Nat) by decide)
      by_cases eq : s.z = 1
      · exact eq
      have two : s.z = 2 := by omega
      rcases obstacle with leftLow | leftHigh | right
      · exact (noMovedIsolated65 raw m s origin eq bad.low bad.ground (by
          intro q near
          rcases (bad.flanks q).mp near with rfl | rfl
          · exact .inl leftLow
          · exact .inr bad.rightPin)).elim
      · have pair : (⟨1,m⟩,⟨2,m⟩) ∈ Origins65 raw := (show s = (⟨2,m⟩ : Site 6) from siteOf65 two col) ▸ origin
        have h := crystalFixed65 raw 2 l leftHigh
        have value := (read65 raw 2 l (fixedPair65 raw h)).symm.trans leftHigh
        have clash := pinnedWallBlocks65 raw 2 m l leftNear h (.inr value) ((read65 raw 1 m pair).symm.trans bad.low) pair
        exact (by decide : (1 : Nat) ≠ 2) clash |>.elim
      · have clash := noRight 2 1 s (by omega) two origin bad.low right
        exact (by decide : (1 : Nat) ≠ 2) clash |>.elim
    · obtain ⟨t,secondPair⟩ := origin65 raw 2 m (by rw [second]; decide)
      have top := fixedPair65 raw (crystalFixed65 raw 4 m hi)
      have tUpper : t.z < 4 := settlement_reflects_column_order raw 5 [] secondPair top rfl (show 2 < 4 by decide)
      have tLower : 2 ≤ t.z := settlement_nonascending raw 5 [] secondPair
      have tRow : t.z = 2 := by
        by_cases same : t.z = 2
        · exact same
        · have clash := noRight 3 2 t atLeast (by omega) secondPair second r3
          exact ((by decide : (2 : Nat) ≠ 3) clash).elim
      have earlier : s.z < t.z := settlement_reflects_column_order raw 5 [] origin secondPair rfl (show 1 < 2 by decide)
      omega
    · have top := fixedPair65 raw (crystalFixed65 raw 4 m hi)
      have upper : s.z < 4 := settlement_reflects_column_order raw 5 [] origin top rfl (show 1 < (4 : Nat) by decide)
      have cases : s.z = 1 ∨ s.z = 2 ∨ s.z = 3 := by omega
      rcases cases with eq | eq | eq
      · exact eq
      · exact ((by decide : (1 : Nat) ≠ 2) (noRight 2 1 s (by omega) eq origin bad.low r2)).elim
      · exact ((by decide : (1 : Nat) ≠ 3) (noRight 3 1 s atLeast eq origin bad.low r3)).elim
  exact (show s = (⟨1,m⟩ : Site 6) from siteOf65 row col) ▸ origin

/-- A pin would need to raise a ground normal into the middle low cell,
so its new ground needle would occupy the required gap. -/
theorem forbiddenThreeRow65_no_pin (x : Skeleton sixFive) (good : A x) :
    ¬ ForbiddenThreeRow65 (pin spatial x) := by
  rintro ⟨l,m,r,bad⟩
  have low := lowOrigin65 (pinInput spatial x) l m r bad
  have value := (read65 (pinInput spatial x) 1 m low).symm.trans bad.low
  have live : x 0 m ≠ .empty := by
    intro empty
    change (if (0 : Nat) < 4 && !(pinBroken sixFive (Grid.raw .empty x)).any (·.contains ⟨0,m⟩) then
      Grid.raw .empty x ⟨0,m⟩ else .empty) = .N at value
    have blank : Grid.raw .empty x ⟨0,m⟩ = .empty := empty
    simp [blank] at value
  have needle := (pin_ground_pin_iff_of_A x good m).mpr live
  exact Role.noConfusion (bad.ground.symm.trans needle)

private theorem groundFixed65 (raw : Raw 6 Role) (q : Fin 6) (live : raw ⟨0,q⟩ ≠ .empty) :
    (⟨0,q⟩ : Site 6) ∈ Fixed65 raw := by
  obtain ⟨g,hg,hp⟩ := adhesionGroups_cover raw 5 ((occupied_iff _ _ _).mpr ⟨show 0 < 5 by decide,live⟩)
  exact List.mem_flatten.mpr ⟨g,stationaryGroups_ground _ hg (List.any_eq_true.mpr ⟨_,hp,rfl⟩),hp⟩

private theorem blankGround65 (raw : Raw 6 Role) (q : Fin 6) (blank : Settled65 raw 0 q = .empty) :
    raw ⟨0,q⟩ = .empty := by
  apply Classical.byContradiction
  intro live
  exact live ((read65 raw 0 q (fixedPair65 raw (groundFixed65 raw q live))).symm.trans blank)

private theorem leftFootOrigin65 (raw : Raw 6 Role) (l : Fin 6)
    (one : ((⟨1,l⟩ : Site 6),⟨1,l⟩) ∈ Origins65 raw) (foot : Settled65 raw 0 l ≠ .empty) :
    ((⟨0,l⟩ : Site 6),⟨0,l⟩) ∈ Origins65 raw := by
  obtain ⟨s,h⟩ := origin65 raw 0 l foot
  have lower : s.z < 1 := settlement_reflects_column_order raw 5 [] h one rfl (show 0 < 1 by decide)
  have eq : s = ⟨0,l⟩ := siteOf65 (show s.z = 0 by omega) (settlement_column raw 5 [] h).symm
  exact eq ▸ h

private theorem leftLowFixed65 (raw : Raw 6 Role) (l m r : Fin 6)
    (bad : ForbiddenThreeRowWindow65 (Settled65 raw) l m r) : (⟨1,l⟩ : Site 6) ∈ Fixed65 raw := by
  let p : Site 6 := ⟨1,m⟩
  let a : Site 6 := ⟨1,l⟩
  let fixed := Fixed65 raw
  have origin : (p,p) ∈ Origins65 raw := lowOrigin65 raw l m r bad
  have normal : raw p = .N := (read65 raw 1 m origin).symm.trans bad.low
  obtain ⟨cap,lower,packed⟩ := windowWall65 bad
  have pin := (read65 raw 1 r (packedOrigins65 raw r cap packed 1 (by omega))).symm.trans bad.rightPin
  have neighbor {q : Site 6} (edge : connected raw p q = true) : q = a := by
    obtain ⟨row,near,nopin⟩ := connectedNormal65 raw p q normal edge
    change 1 = q.z at row
    rcases (bad.flanks q.q).mp near with left | right
    · exact siteOf65 row.symm left
    · have eq : q = ⟨1,r⟩ := siteOf65 row.symm right
      exact (nopin (eq.symm ▸ pin)).elim
  simp only [Origins65,settlement,removeBroken,List.filter_nil,List.any_nil,Bool.false_eq_true,ite_false] at origin
  rcases List.mem_append.mp origin with stay | move
  · obtain ⟨w,hw,eq⟩ := List.mem_map.mp stay
    have same : w = p := congrArg Prod.fst eq
    subst w
    obtain ⟨g,hg,hp⟩ := List.mem_flatten.mp hw
    by_cases joined : a ∈ g
    · exact List.mem_flatten.mpr ⟨g,hg,joined⟩
    have singleton (t : Site 6) (ht : t ∈ g) : p = t := by
      have original := stationaryGroups_subset _ hg
      have path := adhesionGroups_connectedIn raw 5 original hp ht
      cases path with
      | seed _ same => exact of_decide_eq_true same
      | step _ edge rest =>
        have inG := adhesionGroups_closed raw 5 original hp (.step (reaches_domain rest)
          (connected_symmetric raw _ _ ▸ edge) (.seed (adhesionGroups_occupied raw 5 original hp) (by simp)))
        exact (joined (neighbor edge ▸ inG)).elim
    rcases stationaryGroups_supported _ hg with ground | ⟨h,hh,_,support⟩
    · obtain ⟨t,ht,zero⟩ := List.any_eq_true.mp ground
      have eq := singleton t ht
      subst t
      simp [p] at zero
    · obtain ⟨t,ht,contact⟩ := List.any_eq_true.mp support
      obtain ⟨v,hv,edge⟩ := List.any_eq_true.mp contact
      have eq := singleton t ht
      subst t
      have near := Bool.and_eq_true_iff.mp edge
      have vEq : v = ⟨0,m⟩ := siteOf65 (Nat.succ.inj (beq_iff_eq.mp near.2 : 1 = v.z+1)).symm (beq_iff_eq.mp near.1).symm
      subst v
      exact (((occupied_iff _ _ _).mp (adhesionGroups_occupied raw 5 (stationaryGroups_subset _ hh) hv)).2
        (blankGround65 raw m bad.ground)).elim
  · rcases lands_support fixed _ [] move (show 0 < 1 by decide) with none | supported
    · simp at none
    obtain ⟨g,hg,hp,places,u,hu,v,col,row,floor⟩ := supported
    have path := movingLayers_path raw 5 fixed hg hp hu
    cases path with
    | seed _ done =>
      have same : p = u := of_decide_eq_true done
      subst u
      have loc : v = ⟨0,m⟩ := siteOf65 (Nat.succ.inj (show 1 = v.z+1 from row.symm)).symm col.symm
      subst v
      obtain ⟨s,hs⟩ : ∃ s, (⟨0,m⟩,s) ∈ Origins65 raw := by
        rcases floor with grounded | ⟨s,hs⟩
        · exact ⟨_,fixedPair65 raw grounded⟩
        · exact ⟨s,List.mem_append_right _ hs⟩
      exact (((collapse_read_origin sixFive raw 5 hs (show 0 < 5 by decide)).1 |>
        (occupied_iff _ _ _).mp).2 bad.ground).elim
    | step _ edge rest =>
      have same := neighbor edge
      have pair : (a,a) ∈ Origins65 raw := List.mem_append_right _ (places _ (same ▸ reaches_domain rest))
      rcases bad.leftLow with role | role
      · have zero := leftFootOrigin65 raw l pair (bad.leftFoot role)
        have stop := groundFixed65 raw l (fun h => bad.leftFoot role ((read65 raw 0 l zero).trans h))
        exact stationary_cell_above raw 5 0 l stop (settlement_preserves_occupied_source raw 5 pair)
      · exact crystalFixed65 raw 1 l role

private theorem lowFixed65 (raw : Raw 6 Role) (l m r : Fin 6)
    (bad : ForbiddenThreeRowWindow65 (Settled65 raw) l m r) : (⟨1,m⟩ : Site 6) ∈ Fixed65 raw := by
  have left := leftLowFixed65 raw l m r bad
  have low := lowOrigin65 raw l m r bad
  have mid := (read65 raw 1 m low).symm.trans bad.low
  have side := (read65 raw 1 l (fixedPair65 raw left)) ▸ bad.leftLow
  have near := (bad.flanks l).mpr (.inl rfl)
  have bond : connected raw ⟨1,m⟩ ⟨1,l⟩ = true := by
    rcases side with h | h <;> change raw ⟨1,l⟩ = _ at h <;> simp [connected,mid,h,near]
  exact fixedNeighbor65 raw _ _ left (settlement_preserves_occupied_source raw 5 low) bond

private abbrev cutMask65 (x : Skeleton sixFive) (side : Side) : Raw 6 Role :=
  fun p => if side.keeps p.q then Grid.raw .empty x p else .empty

private abbrev cutRaw65 (x : Skeleton sixFive) (side : Side) : Raw 6 Role :=
  removeBroken (cutMask65 x side) (fusionGroups (Grid.raw .empty x) 5)

private theorem cutRead65 (x : Skeleton sixFive) (side : Side) (p : Site 6)
    (live : cutRaw65 x side p ≠ .empty) : cutRaw65 x side p = Grid.raw .empty x p := by
  rcases removeBroken_eq_or_empty (cutMask65 x side) (fusionGroups (Grid.raw .empty x) 5) p with kept | gone
  · cases sel : side.keeps p.q
    · exact (live (kept.trans (by simp [cutMask65,sel]))).elim
    · exact kept.trans (by simp [cutMask65,sel])
  · exact (live gone).elim

private theorem cutNoncrystal65 (x : Skeleton sixFive) (side : Side) (p : Site 6)
    (keep : side.keeps p.q = true) (normal : Grid.raw .empty x p ≠ .C) : cutRaw65 x side p = Grid.raw .empty x p := by
  unfold cutRaw65
  rw [removeBroken_eq_of_not_member]
  · simp [cutMask65,keep]
  · intro g hg hp; exact normal (fusionGroups_sites_crystal _ _ hg hp)

private theorem cutKeepsFused65 (x : Skeleton sixFive) (side : Side) (p q : Site 6)
    (keep : side.keeps p.q = true) (qFit : q.z < 5) (edge : fused (Grid.raw .empty x) p q = true)
    (anchor : cutRaw65 x side q ≠ .empty) : cutRaw65 x side p = Grid.raw .empty x p := by
  let raw := Grid.raw .empty x
  let deleted := (fusionGroups raw 5).filter fun g => g.any (fun p => cutMask65 x side p == .empty)
  change (if deleted.any (·.contains p) then .empty else cutMask65 x side p) = raw p
  cases removes : deleted.any (·.contains p)
  · simp [cutMask65,keep,raw]
  · obtain ⟨g,hg,hp⟩ := List.any_eq_true.mp removes
    have hq := fusionGroups_closed_at_edge raw 5 (List.mem_filter.mp hg).1
      (show p ∈ g from by simpa using hp) qFit (fused_symmetric _ _ _ ▸ edge)
    have dropped : deleted.any (·.contains q) = true := List.any_eq_true.mpr ⟨g,hg,by simpa using hq⟩
    apply (anchor ?_).elim
    change (if deleted.any (·.contains q) then .empty else cutMask65 x side q) = .empty
    rw [dropped]; rfl

private theorem cutNoLostCrystal65 (x : Skeleton sixFive) (side : Side) (p : Site 6)
    (keep : side.keeps p.q = true) (gap : cutRaw65 x side p = .empty)
    (neighbors : ∀ q, q.z < 5 → fused (Grid.raw .empty x) p q = true → cutRaw65 x side q ≠ .empty) :
    Grid.raw .empty x p = .empty := by
  let raw := Grid.raw .empty x
  let dom := (sites 6 5).filter fun a => raw a == .C
  let deleted := (fusionGroups raw 5).filter fun g => g.any (fun p => cutMask65 x side p == .empty)
  by_cases removes : deleted.any (·.contains p) = true
  · obtain ⟨g,hg,hp⟩ := List.any_eq_true.mp removes
    obtain ⟨q,hq,blank⟩ := List.any_eq_true.mp (List.mem_filter.mp hg).2
    have apart : q ≠ p := by
      intro eq; subst q
      have empty : raw p = .empty := by simpa [cutMask65,keep,raw] using blank
      have c := fusionGroups_sites_crystal raw 5 (List.mem_filter.mp hg).1 (by simpa using hp)
      exact Role.noConfusion (empty.symm.trans c)
    obtain ⟨seed,_,shape⟩ := components_seed dom (fused raw) (List.mem_filter.mp hg).1
    have pm : p ∈ g := by simpa using hp
    rw [shape] at pm hq
    have pPath : ConnectedIn dom (fused raw) p seed := (reach_iff _ _ _ _).mp pm
    have qPath : ConnectedIn dom (fused raw) q seed := (reach_iff _ _ _ _).mp hq
    cases connectedIn_trans pPath (connectedIn_symm (fun a b h => fused_symmetric raw a b ▸ h) qPath) with
    | seed _ eq => exact (apart (of_decide_eq_true eq).symm).elim
    | @step _ v _ bond rest =>
      have inG : v ∈ g := by
        rw [shape]
        exact (reach_iff _ _ _ _).mpr (connectedIn_trans rest qPath)
      have removed : deleted.any (·.contains v) = true := List.any_eq_true.mpr ⟨g,hg,by simpa using inG⟩
      have site := (List.mem_filter.mp (reaches_domain rest)).1
      obtain ⟨z,hz,row⟩ := List.mem_flatMap.mp site
      obtain ⟨col,_,same⟩ := List.mem_map.mp row
      have fit : v.z < 5 := (congrArg Site.z same) ▸ List.mem_range.mp hz
      apply (neighbors v fit bond ?_).elim
      change (if deleted.any (·.contains v) then .empty else cutMask65 x side v) = .empty
      rw [removed]; rfl
  · change (if deleted.any (·.contains p) then .empty else cutMask65 x side p) = .empty at gap
    have off := Bool.eq_false_iff.mpr removes
    rw [off,ite_eq_right (by decide),cutMask65,ite_eq_left keep] at gap
    exact gap

private theorem fusedLocation65 (raw : Raw 6 Role) (p q : Site 6) (bond : fused raw p q = true) :
    raw q = .C ∧ ((p.q = q.q ∧ (p.z+1 = q.z ∨ q.z+1 = p.z)) ∨
      p.z = q.z ∧ ringAdjacent p.q q.q = true) := by
  have c := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp bond).1).2
  have contact := fused_connected raw p q bond
  simp only [connected,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at contact
  rcases contact with ⟨⟨⟨_,_⟩,col⟩,rows⟩ | ⟨⟨_,row⟩,near⟩
  · exact ⟨c,.inl ⟨col,rows⟩⟩
  · exact ⟨c,.inr ⟨row,near⟩⟩

private theorem blankAboveFixed65 (raw : Raw 6 Role) (z : Fin 5) (q : Fin 6) (pos : 0 < z.val)
    (stop : (⟨z.val-1,q⟩ : Site 6) ∈ Fixed65 raw) (blank : Settled65 raw z q = .empty) :
    raw ⟨z.val,q⟩ = .empty := by
  apply Classical.byContradiction
  intro live
  have occ : (⟨z.val,q⟩ : Site 6) ∈ occupied raw 5 := (occupied_iff _ _ _).mpr ⟨z.isLt,live⟩
  have next : z.val-1+1 = z.val := Nat.sub_add_cancel pos
  have fixed := stationary_cell_above raw 5 (z.val-1) q stop (next.symm ▸ occ)
  have pair := fixedPair65 raw (next ▸ fixed)
  exact live ((read65 raw z q pair).symm.trans blank)

private theorem blankUnderCrystal65 (raw : Raw 6 Role) (b z t : Fin 5) (m : Fin 6)
    (above : z.val+1 = t.val) (low : ((⟨b.val,m⟩ : Site 6),⟨b.val,m⟩) ∈ Origins65 raw)
    (after : b.val < z.val) (crystal : Settled65 raw t m = .C)
    (empty : ∀ j : Fin 5, b.val < j.val → j.val ≤ z.val → Settled65 raw j m = .empty) : raw ⟨z.val,m⟩ = .empty := by
  apply Classical.byContradiction
  intro live
  have occ := (occupied_iff raw 5 ⟨z.val,m⟩).mpr ⟨z.isLt,live⟩
  by_cases c : raw ⟨z.val,m⟩ = .C
  · have cap := crystalFixed65 raw t m crystal
    have capRead := (read65 raw t m (fixedPair65 raw cap)).symm.trans crystal
    have edge : connected raw ⟨z.val,m⟩ ⟨t.val,m⟩ = true := by simp [connected,c,capRead,above]
    have fixed := fixedNeighbor65 raw _ _ cap occ edge
    exact live ((read65 raw z m (fixedPair65 raw fixed)).symm.trans (empty z after (Nat.le_refl _)))
  · obtain ⟨d,pair⟩ := settlement_noncrystal_origin raw 5 [] occ c (by simp)
    have upper := settlement_nonascending raw 5 [] pair
    have lower := settlement_ordered raw 5 [] _ low _ pair rfl after
    have fit : d.z < 5 := Nat.lt_of_le_of_lt upper z.isLt
    have col := settlement_column raw 5 [] pair
    have role := (collapse_read_origin sixFive raw 5 pair fit).2
    have had : Grid.raw .empty (Settled65 raw) d = .empty := by
      cases d with
      | mk row q =>
        change q = m at col
        subst q
        exact (dite_eq_left fit).trans (empty ⟨row,fit⟩ lower upper)
    exact live (role.symm.trans had)

set_option maxHeartbeats 350000 in
private theorem cutWindowCore65 (x : Skeleton sixFive) (side : Side) (l m r : Fin 6)
    (raw : Raw 6 Role) (sameRaw : raw = cutRaw65 x side)
    (bad : ForbiddenThreeRowWindow65 (cut spatial x side) l m r) : ForbiddenThreeRowWindow65 x l m r := by
  let out := Settled65 raw
  have result : cut spatial x side = out := (collapse_spatial_prepared sixFive _ 5 _).trans (congrArg Settled65 sameRaw.symm)
  have unchanged (p : Site 6) (live : raw p ≠ .empty) : raw p = Grid.raw .empty x p := by
    rw [sameRaw] at live ⊢
    exact cutRead65 x side p live
  have noncrystal (p : Site 6) (keep : side.keeps p.q = true) (nc : Grid.raw .empty x p ≠ .C) :
      raw p = Grid.raw .empty x p := by
    rw [sameRaw]; exact cutNoncrystal65 x side p keep nc
  have fusedRead (p q : Site 6) (keep : side.keeps p.q = true) (fit : q.z < 5)
      (bond : fused (Grid.raw .empty x) p q = true) (anchor : raw q ≠ .empty) : raw p = Grid.raw .empty x p := by
    rw [sameRaw] at anchor ⊢
    exact cutKeepsFused65 x side p q keep fit bond anchor
  have noLost (p : Site 6) (keep : side.keeps p.q = true) (gap : raw p = .empty)
      (around : ∀ q, q.z < 5 → fused (Grid.raw .empty x) p q = true → raw q ≠ .empty) : Grid.raw .empty x p = .empty := by
    rw [sameRaw] at gap around
    exact cutNoLostCrystal65 x side p keep gap around
  have kept (z : Fin 5) (q : Fin 6) (live : cut spatial x side z q ≠ .empty) : side.keeps q = true := by
    cases tag : side.keeps q
    · exact (live (cut_spatial_confined x side z q tag)).elim
    · rfl
  have lKeep := kept 1 l bad.leftLow.live
  have mKeep := kept 1 m (fun e => Role.noConfusion (bad.low.symm.trans e))
  have rKeep := kept 1 r (fun e => Role.noConfusion (bad.rightPin.symm.trans e))
  have b : ForbiddenThreeRowWindow65 out l m r := result ▸ bad
  have low := lowOrigin65 raw l m r b
  have fixedLow := lowFixed65 raw l m r b
  have fixedLeft := leftLowFixed65 raw l m r b
  have copy (z : Fin 5) (q : Fin 6) (p : (⟨z.val,q⟩ : Site 6) ∈ Fixed65 raw) : x z q = out z q := by
    have origin := fixedPair65 raw p
    have live := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source raw 5 origin)).2
    exact (dite_eq_left z.isLt).symm.trans ((unchanged _ live).symm.trans (read65 raw z q origin).symm)
  have crystal (z : Fin 5) (q : Fin 6) (h : out z q = .C) : x z q = .C :=
    (copy z q (crystalFixed65 raw z q h)).trans h
  have lOne := copy 1 l fixedLeft
  have mOne := (copy 1 m fixedLow).trans b.low
  have wallCopy (cap z : Fin 5) (pack : Packed65 out r cap) (fit : z.val ≤ cap.val) : x z r = out z r :=
    copy z r (packedFixed65 raw r cap pack z.val fit)
  have wall (cap : Fin 5) (pack : Packed65 out r cap) : Packed65 x r cap :=
    ⟨crystal cap r pack.1,fun z lt => fun h => pack.2 z lt ((wallCopy cap z pack (Nat.le_of_lt lt)).symm.trans h)⟩
  obtain ⟨cap,capHigh,pack⟩ := windowWall65 b
  have keepR (z : Fin 5) (fit : z.val ≤ 3) : (⟨z.val,r⟩ : Site 6) ∈ Fixed65 raw :=
    packedFixed65 raw r cap pack z.val (Nat.le_trans fit capHigh)
  have occupiedFixed {p : Site 6} (h : p ∈ Fixed65 raw) : raw p ≠ .empty :=
    ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source raw 5 (fixedPair65 raw h))).2
  have inheritedFoot (h : x 1 l = .N) : x 0 l ≠ .empty := by
    have foot := b.leftFoot (lOne.symm.trans h)
    have origin := leftFootOrigin65 raw l (fixedPair65 raw fixedLeft) foot
    have live := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source raw 5 origin)).2
    have read : raw ⟨0,l⟩ = x 0 l := (unchanged _ live).trans (dite_eq_left (show 0 < 5 by decide))
    exact fun e => live (read.trans e)
  have originalGround : x 0 m = .empty := by
    apply (rawRead65 x 0 m).symm.trans
    apply noLost ⟨0,m⟩ mKeep (blankGround65 raw m b.ground)
    intro q fit bond
    obtain ⟨qC,loc⟩ := fusedLocation65 _ _ _ bond
    rcases loc with ⟨col,row⟩ | ⟨row,near⟩
    · have addr : q = ⟨1,m⟩ := siteOf65 (show q.z = 1 by change 1 = q.z ∨ q.z+1 = 0 at row; omega) col.symm
      subst q
      exact Role.noConfusion (mOne.symm.trans ((rawRead65 x 1 m).symm.trans qC))
    · change 0 = q.z at row
      rcases (b.flanks q.q).mp near with col | col
      · have addr : q = ⟨0,l⟩ := siteOf65 row.symm col
        subst q
        rcases b.leftLow with n | c
        ·
          have p := leftFootOrigin65 raw l (fixedPair65 raw fixedLeft) (b.leftFoot n)
          exact ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source raw 5 p)).2
        · have edge : fused (Grid.raw .empty x) ⟨0,l⟩ ⟨1,l⟩ = true := by
            have h : Grid.raw .empty x ⟨1,l⟩ = .C := lOne.trans c
            simp [fused,connected,qC,h]
          have stay := fusedRead ⟨0,l⟩ ⟨1,l⟩ lKeep (show 1 < 5 by decide) edge (occupiedFixed fixedLeft)
          rw [stay,qC]; decide
      · have addr : q = ⟨0,r⟩ := siteOf65 row.symm col
        subst q; exact occupiedFixed (keepR 0 (by decide))
  have under (z t : Fin 5) (succ : z.val+1 = t.val) (blank : raw ⟨z.val,m⟩ = .empty)
      (top : out t m = .C) : x z m = .empty := by
    have anc := crystalFixed65 raw t m top
    by_cases c : x z m = .C
    · have r1 : Grid.raw .empty x ⟨z.val,m⟩ = .C := (dite_eq_left z.isLt).trans c
      have r2 : Grid.raw .empty x ⟨t.val,m⟩ = .C := (dite_eq_left t.isLt).trans (crystal t m top)
      have bond : fused (Grid.raw .empty x) ⟨z.val,m⟩ ⟨t.val,m⟩ = true := by simp [fused,connected,r1,r2,succ]
      exact Role.noConfusion (blank.symm.trans ((fusedRead _ _ mKeep t.isLt bond (occupiedFixed anc)).trans r1))
    · exact (dite_eq_left z.isLt).symm.trans ((noncrystal ⟨z.val,m⟩ mKeep
        (fun h => c ((dite_eq_left z.isLt).symm.trans h))).symm.trans blank)
  have highLeft (z : Fin 5) (top : out z m = .C) (empty : ¬ Solid65 (out z l)) : ¬ Solid65 (x z l) := by
    intro s
    let p : Site 6 := ⟨z.val,l⟩
    let a : Site 6 := ⟨z.val,m⟩
    have fixed := crystalFixed65 raw z m top
    have near := (b.flanks l).mpr (.inl rfl)
    have rev : ringAdjacent l m = true := by simpa [ringAdjacent,Bool.or_comm] using near
    have same : raw p = x z l := by
      rcases s with n | c
      · exact (noncrystal p lKeep (fun h => Role.noConfusion (n.symm.trans ((rawRead65 x z l).symm.trans h)))).trans (rawRead65 x z l)
      · have here : Grid.raw .empty x p = .C := (dite_eq_left z.isLt).trans c
        have there : Grid.raw .empty x a = .C := (dite_eq_left z.isLt).trans (crystal z m top)
        have bond : fused (Grid.raw .empty x) p a = true := by simp [fused,connected,here,there,p,a,rev]
        exact (fusedRead p a lKeep z.isLt bond (occupiedFixed fixed)).trans (dite_eq_left z.isLt)
    have anc : raw a = .C := (read65 raw z m (fixedPair65 raw fixed)).symm.trans top
    have bond : connected raw p a = true := by
      have rRole : Solid65 (raw p) := same.symm ▸ s
      rcases rRole with n | c
      · change connected raw ⟨z.val,l⟩ ⟨z.val,m⟩ = true
        change raw ⟨z.val,l⟩ = .N at n
        change raw ⟨z.val,m⟩ = .C at anc
        simp [connected,n,anc,rev]
      · change connected raw ⟨z.val,l⟩ ⟨z.val,m⟩ = true
        change raw ⟨z.val,l⟩ = .C at c
        change raw ⟨z.val,m⟩ = .C at anc
        simp [connected,c,anc,rev]
    have occ : p ∈ occupied raw 5 := (occupied_iff _ _ _).mpr ⟨z.isLt,fun h => s.live (same.symm.trans h)⟩
    have memory := fixedNeighbor65 raw a p fixed occ bond
    exact empty (copy z l memory ▸ s)
  have obstruction (h : ObstructionAtTwo65 out l r) : ObstructionAtTwo65 x l r := by
    rcases h with n | c | solid
    · exact .inl (lOne.trans n)
    · exact .inr (.inl (crystal 2 l c))
    · exact .inr (.inr ((copy 2 r (keepR 2 (by decide))).symm ▸ solid))
  refine ⟨b.flanks,originalGround,mOne,lOne.symm ▸ b.leftLow,inheritedFoot,
    (copy 1 r (keepR 1 (by decide))).trans b.rightPin,?_⟩
  rcases b.rows with ⟨g2,c3,l3,l4,w,block⟩ | ⟨n2,g3,c4,l4,w,r3,block⟩ | ⟨g2,g3,c4,l4,w,r2,r3,block⟩
  · have high4 (h : x 4 m = .C) : out 4 m = .C := by
      have r1 : Grid.raw .empty x ⟨4,m⟩ = .C := h
      have r2 : Grid.raw .empty x ⟨3,m⟩ = .C := crystal 3 m c3
      have cap := crystalFixed65 raw 3 m c3
      have edge : fused (Grid.raw .empty x) ⟨4,m⟩ ⟨3,m⟩ = true := by simp [fused,connected,r1,r2]
      have read := (fusedRead ⟨4,m⟩ ⟨3,m⟩ mKeep (show 3 < 5 by decide) edge (occupiedFixed cap)).trans r1
      have occ : (⟨4,m⟩ : Site 6) ∈ occupied raw 5 := (occupied_iff _ _ _).mpr ⟨show 4 < 5 by decide,fun h => Role.noConfusion (read.symm.trans h)⟩
      exact (read65 raw 4 m (fixedPair65 raw (stationary_cell_above raw 5 3 m cap occ))).trans read
    have blank := blankAboveFixed65 raw 2 m (by decide) fixedLow g2
    refine .inl ⟨under 2 3 (by decide) blank c3,crystal 3 m c3,highLeft 3 c3 l3,
      fun h => highLeft 4 (high4 h) (l4 (high4 h)),?_,obstruction block⟩
    rcases w with w | ⟨c,w⟩
    · exact .inl (wall 3 w)
    · exact .inr ⟨crystal 4 m c,wall 4 w⟩
  · obtain ⟨s,p⟩ := origin65 raw 2 m (fun h => Role.noConfusion (n2.symm.trans h))
    have top := fixedPair65 raw (crystalFixed65 raw 4 m c4)
    have upper : s.z < 4 := settlement_reflects_column_order raw 5 [] p top rfl (show 2 < 4 by decide)
    have lower : 2 ≤ s.z := settlement_nonascending raw 5 [] p
    have row : s.z = 2 := by
      by_cases h : s.z = 2
      · exact h
      have position : s = (⟨3,m⟩ : Site 6) := siteOf65 (show s.z = 3 by omega) (settlement_column raw 5 [] p).symm
      subst s
      have value : out 3 r = raw ⟨3,r⟩ := read65 raw 3 r (fixedPair65 raw (keepR 3 (by decide)))
      have right : Solid65 (raw ⟨3,r⟩) := value ▸ r3
      have clash := pinnedWallBlocks65 raw 3 m r ((b.flanks r).mpr (.inr rfl)) (keepR 3 (by decide)) right
        ((read65 raw 2 m p).symm.trans n2) p
      exact ((by decide : (2 : Nat) ≠ 3) clash).elim
    have position : s = (⟨2,m⟩ : Site 6) := siteOf65 row (settlement_column raw 5 [] p).symm
    subst s
    have fixed := stationary_cell_above raw 5 1 m fixedLow (settlement_preserves_occupied_source raw 5 p)
    have blank := blankAboveFixed65 raw 3 m (by decide) fixed g3
    exact .inr (.inl ⟨(copy 2 m fixed).trans n2,under 3 4 (by decide) blank c4,crystal 4 m c4,highLeft 4 c4 l4,
      wall 4 w,(wallCopy 4 3 w (by decide)).symm ▸ r3,obstruction block⟩)
  · have blank2 := blankAboveFixed65 raw 2 m (by decide) fixedLow g2
    have blank3 := blankUnderCrystal65 raw 1 3 4 m (by decide) low (by decide) c4 (by
      intro j lower upper
      have options : ∀ j : Fin 5, 1 < j.val → j.val ≤ 3 → j = 2 ∨ j = 3 := by decide
      rcases options j lower upper with rfl | rfl
      · exact g2
      · exact g3)
    have mThree := under 3 4 (by decide) blank3 c4
    have mTwo : x 2 m = .empty := by
      apply (rawRead65 x 2 m).symm.trans
      apply noLost ⟨2,m⟩ mKeep blank2
      intro q fit bond
      obtain ⟨qC,loc⟩ := fusedLocation65 _ _ _ bond
      rcases loc with ⟨col,row⟩ | ⟨row,near⟩
      · change 2+1 = q.z ∨ q.z+1 = 2 at row
        have h : q = ⟨1,m⟩ ∨ q = ⟨3,m⟩ := by
          rcases row with hi | lo
          · exact .inr (siteOf65 hi.symm col.symm)
          · exact .inl (siteOf65 (show q.z = 1 by omega) col.symm)
        rcases h with rfl | rfl
        · exact Role.noConfusion (mOne.symm.trans ((rawRead65 x 1 m).symm.trans qC))
        · exact Role.noConfusion (mThree.symm.trans ((rawRead65 x 3 m).symm.trans qC))
      · change 2 = q.z at row
        rcases (b.flanks q.q).mp near with col | col
        · have addr : q = ⟨2,l⟩ := siteOf65 row.symm col
          subst q
          rcases block with l1 | l2
          · have one : Grid.raw .empty x ⟨1,l⟩ = .C := lOne.trans l1
            have edge : fused (Grid.raw .empty x) ⟨2,l⟩ ⟨1,l⟩ = true := by simp [fused,connected,qC,one]
            rw [fusedRead _ _ lKeep (show 1 < 5 by decide) edge (occupiedFixed fixedLeft),qC]
            decide
          · exact occupiedFixed (crystalFixed65 raw 2 l l2)
        · have addr : q = ⟨2,r⟩ := siteOf65 row.symm col
          subst q; exact occupiedFixed (keepR 2 (by decide))
    exact .inr (.inr ⟨mTwo,mThree,crystal 4 m c4,highLeft 4 c4 l4,wall 4 w,
      (wallCopy 4 2 w (by decide)).symm ▸ r2,(wallCopy 4 3 w (by decide)).symm ▸ r3,
      block.imp (fun h => lOne.trans h) (crystal 2 l)⟩)

private theorem cutWindow65 (x : Skeleton sixFive) (side : Side) (l m r : Fin 6)
    (bad : ForbiddenThreeRowWindow65 (cut spatial x side) l m r) : ForbiddenThreeRowWindow65 x l m r :=
  cutWindowCore65 x side l m r (cutRaw65 x side) rfl bad

private theorem noStationaryIsland65 (raw : Raw 6 Role) (p : Site 6) (fixed : p ∈ Fixed65 raw)
    (inside : Site 6 → Prop) (entry : inside p) (above : ∀ a, inside a → a.z ≠ 0)
    (bond : ∀ a b, a ∈ occupied raw 5 → b ∈ occupied raw 5 → inside a → connected raw a b = true → inside b)
    (foot : ∀ a b, a ∈ occupied raw 5 → b ∈ occupied raw 5 → inside a → lowerStep a b = true → connected raw a b = true) : False := by
  obtain ⟨g,hg,hp⟩ := List.mem_flatten.mp fixed
  have orig := stationaryGroups_subset _ hg
  have all (t : Site 6) (ht : t ∈ g) : inside t := by
    have path := adhesionGroups_connectedIn raw 5 orig ht hp
    clear ht
    induction path with
    | seed _ eq =>
      have same := of_decide_eq_true eq
      exact same.symm ▸ entry
    | step live edge rest ih =>
      exact bond _ _ (reaches_domain rest) live ih (connected_symmetric raw _ _ ▸ edge)
  rcases stationaryGroups_supported _ hg with ground | ⟨h,hh,apart,rests⟩
  · obtain ⟨q,hq,row⟩ := List.any_eq_true.mp ground
    exact above q (all q hq) (beq_iff_eq.mp row)
  · obtain ⟨a,ha,c⟩ := List.any_eq_true.mp rests
    obtain ⟨b,hb,below⟩ := List.any_eq_true.mp c
    have hOrig := stationaryGroups_subset _ hh
    have aLive := adhesionGroups_occupied raw 5 orig ha
    have bLive := adhesionGroups_occupied raw 5 hOrig hb
    have same := foot a b aLive bLive (all a ha) below
    have bG := adhesionGroups_closed raw 5 orig ha
      (.step bLive (connected_symmetric raw _ _ ▸ same) (.seed aLive (by simp)))
    exact apart (adhesionGroups_eq_of_shared raw 5 orig hOrig bG hb)

private theorem stableLowCannotBeIsolated65 (x : Skeleton sixFive) (stable : Stable x) (m : Fin 6)
    (normal : x 1 m = .N) (ground : x 0 m = .empty)
    (neighbors : ∀ q, ringAdjacent m q = true → ¬ Solid65 (x 1 q)) : False := by
  let raw := Grid.raw .empty x
  let p : Site 6 := ⟨1,m⟩
  have out : Settled65 raw = x := stable
  have edgeFree {q : Site 6} (edge : connected raw p q = true) : False := by
    obtain ⟨row,near,nopin⟩ := connectedNormal65 raw p q normal edge
    have addr : q = ⟨1,q.q⟩ := siteOf65 row.symm rfl
    have qLive : raw q ≠ .empty := by
      intro blank
      simp [connected,blank] at edge
    apply neighbors q.q near
    have qLive' : x 1 q.q ≠ .empty := addr ▸ qLive
    have nopin' : x 1 q.q ≠ .P := addr ▸ nopin
    cases role : x 1 q.q
    · exact (qLive' role).elim
    · exact .inl rfl
    · exact .inr rfl
    · exact (nopin' role).elim
  have occ : p ∈ occupied raw 5 := (occupied_iff _ _ _).mpr ⟨show 1 < 5 by decide,by change x 1 m ≠ .empty; rw [normal]; decide⟩
  have noFoot {q : Site 6} (live : q ∈ occupied raw 5) (support : lowerStep p q = true) : False := by
    have h := Bool.and_eq_true_iff.mp support
    have eq : q = ⟨0,m⟩ := siteOf65 (Nat.succ.inj (beq_iff_eq.mp h.2 : 1 = q.z+1)).symm (beq_iff_eq.mp h.1).symm
    subst q
    exact ((occupied_iff _ _ _).mp live).2 ground
  by_cases fixed : p ∈ Fixed65 raw
  · exact noStationaryIsland65 raw p fixed (· = p) rfl (by rintro _ rfl; exact (show (1 : Nat) ≠ 0 by decide))
      (by rintro a b _ _ rfl h; exact (edgeFree h).elim) (by rintro a b _ live rfl h; exact (noFoot live h).elim)
  · have outOcc : p ∈ occupied (Grid.raw .empty (Settled65 raw)) 5 := out.symm ▸ occ
    obtain ⟨u,v,path,hv,step,_⟩ := collapse_moved_support sixFive raw 5 outOcc (show 0 < 1 by decide) fixed
    change ConnectedIn (occupied (Grid.raw .empty (Settled65 raw)) 5) (connected (Grid.raw .empty (Settled65 raw))) p u at path
    change v ∈ occupied (Grid.raw .empty (Settled65 raw)) 5 at hv
    rw [out] at path hv
    cases path with
    | seed _ eq => exact noFoot hv ((of_decide_eq_true eq : p = u).symm ▸ step)
    | step _ edge _ => exact edgeFree edge

private theorem stableHighCannotBeIsolated65 (x : Skeleton sixFive) (stable : Stable x) (m : Fin 6) (h : Fin 5)
    (highEnough : 3 ≤ h.val) (crystal : x h m = .C) (gap : x ⟨h.val-1,Nat.lt_of_le_of_lt (Nat.sub_le ..) h.isLt⟩ m = .empty)
    (neighbors : ∀ (z : Fin 5) q, h.val ≤ z.val → x z m = .C →
      ringAdjacent m q = true → ¬ Solid65 (x z q)) : False := by
  let raw := Grid.raw .empty x
  let region (p : Site 6) := p.q = m ∧ h.val ≤ p.z ∧ raw p = .C
  have out : Settled65 raw = x := stable
  have fixed := crystalFixed65 raw h m (out.symm ▸ crystal)
  have regionLive (p : Site 6) (hp : p ∈ occupied raw 5) : p.z < 5 ∧ raw p ≠ .empty := (occupied_iff _ _ _).mp hp
  have noGap (p : Site 6) (atGap : p.z = h.val-1) (col : p.q = m) (live : raw p ≠ .empty) : False := by
    have addr : p = ⟨h.val-1,m⟩ := siteOf65 atGap col
    subst p
    exact live ((dite_eq_left (Nat.lt_of_le_of_lt (Nat.sub_le ..) h.isLt)).trans gap)
  apply noStationaryIsland65 raw _ fixed region ⟨rfl,Nat.le_refl _,(dite_eq_left h.isLt).trans crystal⟩
  · intro p hp zero; exact (by have := hp.2.1; omega : False)
  · intro a b ha hb ⟨am,ha',ca⟩ bond
    have bIn := regionLive b hb
    simp only [connected,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at bond
    rcases bond with ⟨⟨⟨_,cb⟩,col⟩,row⟩ | ⟨⟨⟨⟨⟨_,live⟩,_⟩,nonpin⟩,height⟩,near⟩
    · have bm := col.symm.trans am
      by_cases below : b.z < h.val
      · have atGap : b.z = h.val-1 := by rcases row with hi | lo <;> omega
        exact (noGap b atGap bm bIn.2).elim
      · exact ⟨bm,Nat.le_of_not_gt below,cb⟩
    · have row : a.z = b.z := height
      let z : Fin 5 := ⟨a.z,(regionLive a ha).1⟩
      have mC : x z m = .C := by
        have addr : a = ⟨z.val,m⟩ := siteOf65 rfl am
        exact (rawRead65 x z m).symm.trans (addr ▸ ca)
      have bAddr : b = ⟨z.val,b.q⟩ := siteOf65 row.symm rfl
      have nz : x z b.q ≠ .empty := fun h => live (bAddr.symm ▸ (dite_eq_left z.isLt).trans h)
      have np : x z b.q ≠ .P := fun h => nonpin (bAddr.symm ▸ (dite_eq_left z.isLt).trans h)
      have near : ringAdjacent m b.q = true := am ▸ near
      cases role : x z b.q
      · exact (nz role).elim
      · exact (neighbors z b.q ha' mC near (.inl role)).elim
      · exact (neighbors z b.q ha' mC near (.inr role)).elim
      · exact (np role).elim
  · intro a b ha hb ⟨am,ha',ca⟩ below
    have floor := Bool.and_eq_true_iff.mp below
    have col : a.q = b.q := beq_iff_eq.mp floor.1
    have row : a.z = b.z+1 := beq_iff_eq.mp floor.2
    have bIn := regionLive b hb
    by_cases cliff : b.z < h.val
    · exact (noGap b (by omega) (col.symm.trans am) bIn.2).elim
    · -- A lower crystal is already part of the same island.
      have upper : a.z < 5 := (regionLive a ha).1
      have high : h.val = 4 ∨ h.val = 3 := by omega
      cases high with
      | inl hz => omega
      | inr hz =>
        have row3 : b.z = h.val := by omega
        have addr : b = ⟨h.val,m⟩ := siteOf65 row3 (col.symm.trans am)
        have cb : raw b = .C := addr.symm ▸ (dite_eq_left h.isLt).trans crystal
        simp [connected,ca,cb,col,row]

private theorem transferWindow65 {x y : Skeleton sixFive} {l m r a b c : Fin 6}
    (old : ForbiddenThreeRowWindow65 x l m r) (near : ∀ q, ringAdjacent b q = true ↔ q = a ∨ q = c)
    (left : ∀ z, y z a = x z l) (mid : ∀ z, y z b = x z m) (right : ∀ z, y z c = x z r) :
    ForbiddenThreeRowWindow65 y a b c := by
  refine ⟨near, (mid 0).trans old.ground, (mid 1).trans old.low, (left 1).symm ▸ old.leftLow,
    fun h => fun blank => old.leftFoot ((left 1).symm.trans h) ((left 0).symm.trans blank),
    (right 1).trans old.rightPin,?_⟩
  simpa only [Packed65,ObstructionAtTwo65,left,mid,right] using old.rows

private theorem gatherWindow65 (x y : Skeleton sixFive) (side : Side) (l m r : Fin 6)
    (stable : Stable y) (confined : ∀ z q, side.keeps q = false → y z q = .empty)
    (copy : ∀ z q, side.keeps q = true → y z q = x z q)
    (mKeep : side.keeps m = true) (bad : ForbiddenThreeRowWindow65 x l m r) :
    ForbiddenThreeRowWindow65 y l m r := by
  have left : side.keeps l = true := by
    cases off : side.keeps l
    · exfalso
      apply stableLowCannotBeIsolated65 y stable m ((copy 1 m mKeep).trans bad.low) ((copy 0 m mKeep).trans bad.ground)
      intro q near live
      rcases (bad.flanks q).mp near with eq | eq
      · subst q; exact live.live (confined 1 l off)
      · subst q
        cases on : side.keeps r
        · exact live.live (confined 1 r on)
        · exact live.noPin ((copy 1 r on).trans bad.rightPin)
    · rfl
  have right : side.keeps r = true := by
    cases off : side.keeps r
    · exfalso
      have high (z : Fin 5) (q : Fin 6) (near : ringAdjacent m q = true)
          (noL : ¬ Solid65 (x z l)) : ¬ Solid65 (y z q) := by
        intro solid
        rcases (bad.flanks q).mp near with eq | eq
        · subst q; exact noL (copy z l left ▸ solid)
        · subst q; exact solid.live (confined z r off)
      rcases bad.rows with ⟨gap,cap,noL,noTop,_,_⟩ | ⟨_,gap,cap,noL,_,_,_⟩ | ⟨_,gap,cap,noL,_,_,_,_⟩
      · refine stableHighCannotBeIsolated65 y stable m 3 (by decide) ((copy 3 m mKeep).trans cap)
          ((copy 2 m mKeep).trans gap) ?_
        intro z q atTop live near
        have rows : ∀ z : Fin 5, 3 ≤ z.val → z = 3 ∨ z = 4 := by decide
        rcases rows z atTop with rfl | rfl
        · exact high 3 q near noL
        · exact high 4 q near (noTop ((copy 4 m mKeep).symm.trans live))
      · refine stableHighCannotBeIsolated65 y stable m 4 (by decide) ((copy 4 m mKeep).trans cap)
          ((copy 3 m mKeep).trans gap) ?_
        intro z q bound _ near
        have z4 : z = 4 := (show ∀ z : Fin 5, 4 ≤ z.val → z = 4 by decide) z bound
        subst z; exact high 4 q near noL
      · refine stableHighCannotBeIsolated65 y stable m 4 (by decide) ((copy 4 m mKeep).trans cap)
          ((copy 3 m mKeep).trans gap) ?_
        intro z q bound _ near
        have z4 : z = 4 := (show ∀ z : Fin 5, 4 ≤ z.val → z = 4 by decide) z bound
        subst z; exact high 4 q near noL
    · rfl
  exact transferWindow65 bad bad.flanks (fun z => copy z l left) (fun z => copy z m mKeep) (fun z => copy z r right)

private theorem mergeWindow65 (x y : Skeleton sixFive) (rulesX : A x) (rulesY : A y) (l m r : Fin 6)
    (bad : ForbiddenThreeRowWindow65 (swap spatial x y .front) l m r) :
    ForbiddenThreeRowWindow65 x l m r ∨ ForbiddenThreeRowWindow65 y l m r := by
  have back : ∀ q : Fin 6, Side.back.keeps q = !Side.front.keeps q := by decide
  cases keep : Side.front.keeps m
  · apply Or.inr (cutWindow65 y .back l m r ?_)
    refine gatherWindow65 _ _ .back l m r (sixFive_cut_stable y rulesY .back) (cut_spatial_confined y .back) ?_
      (by rw [back,keep]; rfl) bad
    intro z q on
    rw [back] at on
    have off : Side.front.keeps q = false := by cases h : Side.front.keeps q <;> simp_all
    change cut spatial y .back z q = mergeHalves (cut spatial x .front) (cut spatial y .back) z q
    simp [mergeHalves,off]
  · apply Or.inl (cutWindow65 x .front l m r ?_)
    refine gatherWindow65 _ _ .front l m r (sixFive_cut_stable x rulesX .front) (cut_spatial_confined x .front) ?_ keep bad
    intro z q on
    change cut spatial x .front z q = mergeHalves (cut spatial x .front) (cut spatial y .back) z q
    simp [mergeHalves,on]

private theorem windowCrystal65 {x : Skeleton sixFive} {l m r : Fin 6} (bad : ForbiddenThreeRowWindow65 x l m r) :
    ∃ z : Fin 5, 3 ≤ z.val ∧ x z m = .C := by
  rcases bad.rows with ⟨_,high,_,_,_,_⟩ | ⟨_,_,high,_,_,_,_⟩ | ⟨_,_,high,_,_,_,_,_⟩
  · exact ⟨3,by decide,high⟩
  · exact ⟨4,by decide,high⟩
  · exact ⟨4,by decide,high⟩

private theorem prefixWindow65 {x y : Skeleton sixFive} (stable : Stable x) (pref : ColumnPrefix x y)
    (l m r : Fin 6) (bad : ForbiddenThreeRowWindow65 y l m r) : ForbiddenThreeRowWindow65 x l m r := by
  have transfer (z : Fin 5) (q : Fin 6) : x z q = y z q ∨ x z q = .empty := by
    obtain ⟨_,_,rows,_⟩ := pref q
    rw [rows]; split <;> simp
  have crystal (q : Fin 6) (cap : Fin 5) (c : y cap q = .C) (z : Fin 5) (bound : z.val ≤ cap.val) : x z q = y z q := by
    obtain ⟨_,_,rows,keep⟩ := pref q
    rw [rows,ite_eq_left (Nat.lt_of_le_of_lt bound (keep cap c))]
  have packed {cap : Fin 5} (h : Packed65 y r cap) : Packed65 x r cap :=
    ⟨(crystal r cap h.1 cap (Nat.le_refl _)).trans h.1,fun z lt => by
      rw [crystal r cap h.1 z (Nat.le_of_lt lt)]; exact h.2 z lt⟩
  obtain ⟨top,high,topC⟩ := windowCrystal65 bad
  obtain ⟨wall,wallHigh,wallPack⟩ := windowWall65 bad
  have mid (z : Fin 5) (h : z.val ≤ 3) : x z m = y z m := crystal m top topC z (Nat.le_trans h high)
  have right (z : Fin 5) (h : z.val ≤ 3) : x z r = y z r := crystal r wall wallPack.1 z (Nat.le_trans h wallHigh)
  have lOne : x 1 l = y 1 l := by
    rcases transfer 1 l with equal | empty
    · exact equal
    · exfalso
      apply stableLowCannotBeIsolated65 x stable m ((mid 1 (by decide)).trans bad.low) ((mid 0 (by decide)).trans bad.ground)
      intro q near solid
      rcases (bad.flanks q).mp near with rfl | rfl
      · exact solid.live empty
      · exact solid.noPin ((right 1 (by decide)).trans bad.rightPin)
  have lFoot (h : x 1 l = .N) : x 0 l ≠ .empty := by
    obtain ⟨k,_,rows,_⟩ := pref l
    have le : (1 : Nat) < k := by
      have live := (rows 1).symm.trans h
      split at live
      · assumption
      · contradiction
    rw [rows,ite_eq_left (show (0 : Fin 5).val < k by change 0 < k; omega)]
    exact bad.leftFoot (lOne.symm.trans h)
  have lCrystal (z : Fin 5) (h : y z l = .C) : x z l = .C := (crystal l z h z (Nat.le_refl _)).trans h
  have noSolid (z : Fin 5) (h : ¬ Solid65 (y z l)) : ¬ Solid65 (x z l) := by
    intro s
    rcases transfer z l with equal | empty
    · exact h (equal ▸ s)
    · exact s.live empty
  have blocker (h : ObstructionAtTwo65 y l r) : ObstructionAtTwo65 x l r := by
    rcases h with h | h | h
    · exact .inl (lOne.trans h)
    · exact .inr (.inl (lCrystal 2 h))
    · exact .inr (.inr ((right 2 (by decide)).symm ▸ h))
  refine ⟨bad.flanks,(mid 0 (by decide)).trans bad.ground,(mid 1 (by decide)).trans bad.low,
    lOne.symm ▸ bad.leftLow,lFoot,(right 1 (by decide)).trans bad.rightPin,?_⟩
  rcases bad.rows with ⟨a,b,c,d,e,f⟩ | ⟨a,b,c,d,e,f,g⟩ | ⟨a,b,c,d,e,f,g,h⟩
  · refine .inl ⟨(mid 2 (by decide)).trans a,(mid 3 (by decide)).trans b,noSolid 3 c,?_,?_,blocker f⟩
    · intro h
      rcases transfer 4 m with eq | blank
      · exact noSolid 4 (d (eq.symm.trans h))
      · exact Role.noConfusion (blank.symm.trans h)
    · exact e.imp (fun h => packed h) (fun ⟨h,hw⟩ => ⟨(crystal m 4 h 4 (Nat.le_refl _)).trans h,packed hw⟩)
  · exact .inr (.inl ⟨(mid 2 (by decide)).trans a,(mid 3 (by decide)).trans b,
      (crystal m 4 c 4 (Nat.le_refl _)).trans c,noSolid 4 d,packed e,(right 3 (by decide)).symm ▸ f,blocker g⟩)
  · exact .inr (.inr ⟨(mid 2 (by decide)).trans a,(mid 3 (by decide)).trans b,
      (crystal m 4 c 4 (Nat.le_refl _)).trans c,noSolid 4 d,packed e,(right 2 (by decide)).symm ▸ f,
      (right 3 (by decide)).symm ▸ g,h.imp (fun v => lOne.trans v) (lCrystal 2)⟩)

private theorem rotateWindow65 (x : Skeleton sixFive) (k : Nat) (l m r : Fin 6)
    (bad : ForbiddenThreeRowWindow65 (rotate x k) l m r) :
    ForbiddenThreeRowWindow65 x (unturnCol (c := sixFive) l k) (unturnCol (c := sixFive) m k) (unturnCol (c := sixFive) r k) := by
  let back := fun q : Fin 6 => unturnCol (c := sixFive) q k
  have flanks (q : Fin 6) : ringAdjacent (back m) q = true ↔ q = back l ∨ q = back r := by
    let p := turnCol (c := sixFive) q k
    have rev : back p = q := unturn_turn (c := sixFive) q k
    have arc := rotate_adjacency (c := sixFive) (back m) q k
    change ringAdjacent (turnCol (c := sixFive) (unturnCol (c := sixFive) m k) k) p = ringAdjacent (back m) q at arc
    rw [turn_unturn (c := sixFive)] at arc
    rw [← arc,bad.flanks p]
    constructor
    · exact fun h => h.imp (fun a => rev.symm.trans (congrArg back a)) (fun a => rev.symm.trans (congrArg back a))
    · have forward (a : Fin 6) (h : q = back a) : p = a := by
        have eq := congrArg (fun q => turnCol (c := sixFive) q k) h
        simpa only [back,turn_unturn (c := sixFive)] using eq
      exact fun h => h.imp (forward l) (forward r)
  exact transferWindow65 bad flanks (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- No manufacturing tree produces any of the three oriented windows. -/
theorem forbiddenThreeRow65_not_spatialMake (x : Skeleton sixFive) :
    ForbiddenThreeRow65 x → ¬ SpatialMake x := by
  intro bad made
  induction made with
  | @base x feed =>
    obtain ⟨l,m,r,bad⟩ := bad
    obtain ⟨z,_,crystal⟩ := windowCrystal65 bad
    rcases feed.2 z m with blank | ⟨_,normal⟩
    · exact Role.noConfusion (blank.symm.trans crystal)
    · exact Role.noConfusion (normal.symm.trans crystal)
  | @unary x op before _ ih =>
    cases op with
    | rotate k =>
      obtain ⟨l,m,r,bad⟩ := bad
      exact ih ⟨_,_,_,rotateWindow65 x k l m r bad⟩
    | cut side =>
      obtain ⟨l,m,r,bad⟩ := bad
      exact ih ⟨l,m,r,cutWindow65 x side l m r bad⟩
    | pin => exact forbiddenThreeRow65_no_pin x (spatialMake_implies_A x before) bad
    | paint _ => exact ih bad
    | crystallize color =>
      obtain ⟨l,m,r,bad⟩ := bad
      obtain ⟨z,q,live⟩ := made_nonempty before
      have cell : (⟨z.val,q⟩ : Site 6) ∈ occupied (Grid.raw .empty x) 5 :=
        (occupied_iff _ _ _).mpr ⟨z.isLt,fun h => live ((dite_eq_left z.isLt).symm.trans h)⟩
      have any : (occupied (Grid.raw .empty x) 5).any (fun p => decide ((0 : Nat) ≤ p.z)) = true :=
        List.any_eq_true.mpr ⟨⟨z.val,q⟩,cell,by simp⟩
      have blank := bad.ground
      change crystallize spatial color x 0 m = .empty at blank
      change (if (occupied (Grid.raw .empty x) 5).any (fun p => (0 : Nat) ≤ p.z) &&
        (x 0 m == .empty || x 0 m == .P) then .C else x 0 m) = .empty at blank
      rw [any] at blank
      split at blank
      · contradiction
      · rename_i kept; simp [blank] at kept
  | @binary x y op mx my _ ihX ihY =>
    obtain ⟨l,m,r,bad⟩ := bad
    cases op with
    | swap side =>
      cases side with
      | front =>
        exact (mergeWindow65 x y (spatialMake_implies_A x mx) (spatialMake_implies_A y my) l m r bad).elim
          (fun h => ihX ⟨l,m,r,h⟩) (fun h => ihY ⟨l,m,r,h⟩)
      | back =>
        exact (mergeWindow65 y x (spatialMake_implies_A y my) (spatialMake_implies_A x mx) l m r bad).elim
          (fun h => ihY ⟨l,m,r,h⟩) (fun h => ihX ⟨l,m,r,h⟩)
    | stack =>
      rcases sixFive_spatialMake_invariant mx with stable | same
      · exact ihX ⟨l,m,r,prefixWindow65 stable.1 (columnPrefix_stack_of_stable x y stable.1) l m r bad⟩
      · obtain ⟨z,high,crystal⟩ := windowCrystal65 bad
        have old := stackAppend_crystal_source (sameSpineV3_stackAppend_of_collapse same y) z m crystal
        have ground := sameSpineV3_collapse_ground_crystals same old
        omega

/-- Reflection preserves the manufacturing obstruction. -/
theorem forbiddenThreeRow65_mirror_not_spatialMake (x : Skeleton sixFive) :
    ForbiddenThreeRow65 (mirror65 x) → ¬ SpatialMake x := by
  intro bad made
  exact forbiddenThreeRow65_not_spatialMake _ bad (spatialMake_mirror65 made)

/-- The material roles of a labeled shape already obstruct its manufacture. -/
theorem forbiddenThreeRow65_not_make (x : Shape sixFive) : ForbiddenThreeRow65 (erase x) → ¬ Make x := by
  intro bad made
  exact forbiddenThreeRow65_not_spatialMake _ bad (make_erase _ made)

/-- Reflection also preserves the exclusion for labeled shapes. -/
theorem forbiddenThreeRow65_mirror_not_make (x : Shape sixFive) :
    ForbiddenThreeRow65 (mirror65 (erase x)) → ¬ Make x := by
  intro bad made
  exact forbiddenThreeRow65_mirror_not_spatialMake _ bad (make_erase _ made)

end TMAM
