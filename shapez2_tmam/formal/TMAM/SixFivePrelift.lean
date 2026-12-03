import TMAM.SixFiveRoots
import TMAM.SixFivePeel

namespace TMAM

/-- The two pin inputs and the chain of single-layer stacks between the pins. -/
structure SixFiveTwoTrace (r x first second : Skeleton sixFive) : Prop where
  before : StackAppend r first
  between : StackAppend (pin spatial first) second
  after : StackAppend (pin spatial second) x

/-- A two-pin tail unfolds into three append chains around the two pins. -/
theorem sixFive_two_trace {r x : Skeleton sixFive} (tail : TailForm r x 2) :
    ∃ first second, SixFiveTwoTrace r x first second := by
  cases tail with
  | step prior after =>
    cases prior with
    | step initial between =>
      cases initial with
      | zero before => exact ⟨_,_,⟨before,between,after⟩⟩

private theorem prelift_raw_read (x : Skeleton sixFive) (z : Fin 5) (q : Fin 6) :
    Grid.raw .empty x ⟨z.val,q⟩ = x z q := dite_eq_left z.isLt

private theorem prelift_pin_origin (x : Skeleton sixFive) (row : Nat) (q : Fin 6) (inside : row + 1 < 5)
    (hit : Grid.raw .empty (pin spatial x) ⟨row + 1,q⟩ = .C) :
    Grid.raw .empty x ⟨row,q⟩ = .C ∧ ¬ pinDeletes x ⟨row,q⟩ := by
  have src := pin_crystal_origin_unbroken x ⟨row + 1,q⟩ inside hit
  have h : (row + 1) - 1 = row := by omega
  rw [show ({z := row + 1 - 1, q := q} : Site 6) = ⟨row,q⟩ from congrArg (fun z => Site.mk z q) h] at src
  exact ⟨src.2.1,fun ⟨g,hg,mem⟩ => src.2.2 g hg mem⟩

private theorem prelift_deleted_role {x : Skeleton sixFive} {p : Site 6} (deleted : pinDeletes x p) :
    Grid.raw .empty x p = .C := by
  obtain ⟨g,hg,mem⟩ := deleted
  exact fusionGroups_sites_crystal _ _ (List.mem_filter.mp hg).1 mem

private theorem prelift_fused_horizontal (raw : Raw 6 Role) (row : Nat) {a b : Fin 6}
    (near : ringAdjacent a b = true) (ca : raw ⟨row,a⟩ = .C) (cb : raw ⟨row,b⟩ = .C) :
    fused raw ⟨row,a⟩ ⟨row,b⟩ = true := by
  simp [fused, connected, ca, cb, near]

private theorem prelift_deletes_along {x : Skeleton sixFive} {p v : Site 6} (within : v.z < 5)
    (edge : fused (Grid.raw .empty x) v p = true) (deleted : pinDeletes x p) : pinDeletes x v := by
  obtain ⟨g,hg,inGroup⟩ := deleted
  exact ⟨g,hg,fusionGroups_closed_at_edge _ _ (List.mem_filter.mp hg).1 inGroup within edge⟩

/-- Neighbouring crystals at the same height have the same deletion status. -/
private theorem prelift_pinDeletes_horizontal {x : Skeleton sixFive} (row : Nat) (within : row < 5)
    {a b : Fin 6} (near : ringAdjacent a b = true)
    (ca : Grid.raw .empty x ⟨row,a⟩ = .C) (cb : Grid.raw .empty x ⟨row,b⟩ = .C) :
    pinDeletes x ⟨row,a⟩ ↔ pinDeletes x ⟨row,b⟩ := by
  let raw := Grid.raw .empty x
  have edge := prelift_fused_horizontal raw row near ca cb
  exact ⟨prelift_deletes_along within (fused_symmetric raw _ _ ▸ edge), prelift_deletes_along within edge⟩

private theorem prelift_ring_place : ∀ a b : Fin 6,
    (a ≠ 0 ∧ a ≠ 1 ∧ a ≠ 5) → (b ≠ 0 ∧ b ≠ 1 ∧ b ≠ 5) →
    a ≠ b → ringAdjacent a b = false → (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2) := by decide +kernel

private theorem prelift_deletes_not_near_anchor {x : Skeleton sixFive} {row : Nat} {q : Fin 6}
    (inside : row + 1 < 5) (kept : Grid.raw .empty (pin spatial x) ⟨row + 1,0⟩ = .C)
    (deleted : pinDeletes x ⟨row,q⟩) : q ≠ 0 ∧ q ≠ 1 ∧ q ≠ 5 := by
  have ⟨crystal,retained⟩ := prelift_pin_origin x row 0 inside kept
  have noAdjacent (h : ringAdjacent q 0 = true) : False :=
    retained ((prelift_pinDeletes_horizontal row (by omega) h (prelift_deleted_role deleted) crystal).mp deleted)
  exact ⟨fun eq => retained (eq ▸ deleted), fun eq => noAdjacent (eq ▸ (by decide : ringAdjacent (1 : Fin 6) 0 = true)),
    fun eq => noAdjacent (eq ▸ (by decide : ringAdjacent (5 : Fin 6) 0 = true))⟩

private def prelift_crystals (raw : Raw 6 Role) : List (Site 6) :=
  (sites 6 5).filter fun p => raw p == .C

private theorem prelift_fusion_path (raw : Raw 6 Role) {g : Group 6} (hg : g ∈ fusionGroups raw 5)
    {a b : Site 6} (ha : a ∈ g) (hb : b ∈ g) : ConnectedIn (prelift_crystals raw) (fused raw) a b := by
  obtain ⟨seed,_,identity⟩ := components_seed (prelift_crystals raw) (fused raw) hg
  subst g
  have ap : ConnectedIn (prelift_crystals raw) (fused raw) a seed := (reach_iff _ _ _ _).mp ha
  have bp : ConnectedIn (prelift_crystals raw) (fused raw) b seed := (reach_iff _ _ _ _).mp hb
  exact connectedIn_trans ap (connectedIn_symm (fun p q h => fused_symmetric raw p q ▸ h) bp)

private theorem prelift_crystal_domain {raw : Raw 6 Role} {p : Site 6} (mem : p ∈ prelift_crystals raw) :
    p.z < 5 ∧ raw p = .C := by
  obtain ⟨site,role⟩ := List.mem_filter.mp mem
  obtain ⟨z,hz,r⟩ := List.mem_flatMap.mp site
  obtain ⟨q,_,eq⟩ := List.mem_map.mp r
  exact ⟨(congrArg Site.z eq) ▸ List.mem_range.mp hz, beq_iff_eq.mp role⟩

private theorem prelift_fused_up {raw : Raw 6 Role} {a b : Site 6} (edge : fused raw a b = true)
    (up : a.z < b.z) : b.z = a.z + 1 ∧ b.q = a.q := by
  have bond := fused_connected raw a b edge
  simp only [connected, Bool.or_eq_true_iff, Bool.and_eq_true_iff, beq_iff_eq] at bond
  rcases bond with ⟨⟨⟨_,_⟩,same⟩,next|next⟩ | ⟨⟨_,same⟩,_⟩
  · exact ⟨next.symm,same.symm⟩
  · omega
  · omega

private theorem prelift_broken_bridge (x : Skeleton sixFive) {g : Group 6}
    (broken : g ∈ pinBroken sixFive (Grid.raw .empty x)) {a : Site 6} (ha : a ∈ g)
    (row : Nat) (below : a.z ≤ row) (top : row < 4) :
    ∃ q, (⟨row,q⟩ : Site 6) ∈ g ∧ (⟨row+1,q⟩ : Site 6) ∈ g := by
  let raw := Grid.raw Role.empty x
  obtain ⟨group,touches⟩ := List.mem_filter.mp broken
  obtain ⟨b,hb,height⟩ := List.any_eq_true.mp touches
  have level : b.z = 4 := beq_iff_eq.mp height
  have path := prelift_fusion_path raw group ha hb
  unfold ConnectedIn at path
  induction path with
  | seed _ endAt =>
    have hz := congrArg Site.z (of_decide_eq_true endAt)
    omega
  | @step p q _ edge tail ih =>
    have hq := fusionGroups_closed_at_edge raw 5 group ha (prelift_crystal_domain (reaches_domain tail)).1
      (fused_symmetric raw _ _ ▸ edge)
    by_cases low : q.z ≤ row
    · exact ih hq low
    · obtain ⟨next,col⟩ := prelift_fused_up edge (by omega)
      have hp : p.z = row := by omega
      have hq' : q.z = row+1 := by omega
      refine ⟨p.q, ?_, ?_⟩
      · cases p
        exact hp ▸ ha
      · have eq : q = ⟨row+1,p.q⟩ := by
          cases q
          rw [Site.mk.injEq]
          exact ⟨hq',col⟩
        exact eq ▸ hq


/-- The three pin inputs and the append chains between them. -/
structure SixFiveThreeTrace (r x first second third : Skeleton sixFive) : Prop where
  before : StackAppend r first
  between : StackAppend (pin spatial first) second
  middle : StackAppend (pin spatial second) third
  after : StackAppend (pin spatial third) x

theorem sixFive_three_trace {r x : Skeleton sixFive} (tail : TailForm r x 3) :
    ∃ first second third, SixFiveThreeTrace r x first second third := by
  cases tail with
  | step prior after =>
    obtain ⟨first,second,earlier⟩ := sixFive_two_trace prior
    exact ⟨first,second,_,⟨earlier.before,earlier.between,earlier.after,after⟩⟩

/-- A pin deletes a fusion component meeting the low part of its input. -/
def SixFiveLowSlot (x : Skeleton sixFive) (row : Nat) : Prop :=
  ∃ p : Site 6, pinDeletes x p ∧ p.z ≤ row

theorem sixFive_lowSlot_iff_row (x : Skeleton sixFive) (row : Nat) (belowCap : row < 4) :
    SixFiveLowSlot x row ↔ ∃ q : Fin 6, pinDeletes x ⟨row,q⟩ := by
  constructor
  · rintro ⟨p,⟨g,broken,mem⟩,below⟩
    obtain ⟨q,atRow,_⟩ := prelift_broken_bridge x broken mem row below belowCap
    exact ⟨q,g,broken,atRow⟩
  · rintro ⟨q,deleted⟩
    exact ⟨⟨row,q⟩,deleted,Nat.le_refl _⟩

theorem sixFive_lowSlot_columns {x : Skeleton sixFive} {row : Nat} {q : Fin 6}
    (inside : row + 1 < 5) (anchor : Grid.raw .empty (pin spatial x) ⟨row + 1,0⟩ = .C)
    (deleted : pinDeletes x ⟨row,q⟩) : q = 2 ∨ q = 3 ∨ q = 4 := by
  obtain ⟨zero,one,five⟩ := prelift_deletes_not_near_anchor inside anchor deleted
  have places : ∀ q : Fin 6, q ≠ 0 → q ≠ 1 → q ≠ 5 → q = 2 ∨ q = 3 ∨ q = 4 := by decide +kernel
  exact places q zero one five

private theorem prelift_append_source {a b : Skeleton sixFive} (chain : StackAppend a b)
    (row : Nat) (inside : row < 5) (q : Fin 6) (hit : Grid.raw .empty b ⟨row,q⟩ = .C) :
    Grid.raw .empty a ⟨row,q⟩ = .C := by
  rw [prelift_raw_read b ⟨row,inside⟩ q] at hit
  exact (prelift_raw_read a ⟨row,inside⟩ q).trans (stackAppend_crystal_source chain ⟨row,inside⟩ q hit)

private theorem prelift_slot_pair {a b : Skeleton sixFive} {i j : Nat} {q t : Fin 6}
    (hi : i + 1 < 5) (hj : j + 1 < 5)
    (keepA : Grid.raw .empty (pin spatial a) ⟨i+1,0⟩ = .C)
    (keepB : Grid.raw .empty (pin spatial b) ⟨j+1,0⟩ = .C)
    (keepT : Grid.raw .empty (pin spatial a) ⟨i+1,t⟩ = .C)
    (early : pinDeletes a ⟨i,q⟩) (late : pinDeletes b ⟨j,t⟩) :
    (q = 2 ∧ t = 4) ∨ (q = 4 ∧ t = 2) := by
  obtain ⟨crystal,safe⟩ := prelift_pin_origin a i t hi keepT
  apply prelift_ring_place q t (prelift_deletes_not_near_anchor hi keepA early)
    (prelift_deletes_not_near_anchor hj keepB late)
  · intro eq
    exact safe (eq ▸ early)
  · cases near : ringAdjacent q t
    · rfl
    · exact (safe ((prelift_pinDeletes_horizontal i (by omega) near
        (prelift_deleted_role early) crystal).mp early)).elim

theorem sixFive_twoTrace_two_slots_columns {r x first second : Skeleton sixFive}
    (trace : SixFiveTwoTrace r x first second) (anchor : x 3 0 = .C)
    {q t : Fin 6} (early : pinDeletes first ⟨1,q⟩) (late : pinDeletes second ⟨2,t⟩) :
    (q = 2 ∧ t = 4) ∨ (q = 4 ∧ t = 2) := by
  have last := prelift_append_source trace.after 3 (by decide) 0
    ((prelift_raw_read x 3 0).trans anchor)
  have carry := prelift_append_source trace.between 2 (by decide) 0
    (prelift_pin_origin second 2 0 (by decide) last).1
  exact prelift_slot_pair (by decide) (by decide) carry last
    (prelift_append_source trace.between 2 (by decide) t (prelift_deleted_role late)) early late

/-- Any two dirty slots use opposite trigger columns, so three dirty slots are impossible. -/
theorem sixFive_three_trace_has_clean_slot {r x first second third : Skeleton sixFive}
    (trace : SixFiveThreeTrace r x first second third) (anchor : x 4 0 = .C) :
    ¬ SixFiveLowSlot first 1 ∨ ¬ SixFiveLowSlot second 2 ∨ ¬ SixFiveLowSlot third 3 := by
  classical
  by_cases cleanFirst : ¬ SixFiveLowSlot first 1
  · exact Or.inl cleanFirst
  by_cases cleanSecond : ¬ SixFiveLowSlot second 2
  · exact Or.inr (Or.inl cleanSecond)
  refine Or.inr (Or.inr ?_)
  intro thirdDirty
  obtain ⟨a,early⟩ := (sixFive_lowSlot_iff_row first 1 (by decide)).mp (Classical.not_not.mp cleanFirst)
  obtain ⟨b,mid⟩ := (sixFive_lowSlot_iff_row second 2 (by decide)).mp (Classical.not_not.mp cleanSecond)
  obtain ⟨c,late⟩ := (sixFive_lowSlot_iff_row third 3 (by decide)).mp thirdDirty
  have last := prelift_append_source trace.after 4 (by decide) 0 ((prelift_raw_read x 4 0).trans anchor)
  have carrySecond (q : Fin 6) (hit : Grid.raw .empty third ⟨3,q⟩ = .C) :
      Grid.raw .empty (pin spatial second) ⟨3,q⟩ = .C :=
    prelift_append_source trace.middle 3 (by decide) q hit
  have carryFirst (q : Fin 6) (hit : Grid.raw .empty (pin spatial second) ⟨3,q⟩ = .C) :
      Grid.raw .empty (pin spatial first) ⟨2,q⟩ = .C :=
    prelift_append_source trace.between 2 (by decide) q (prelift_pin_origin second 2 q (by decide) hit).1
  have secondAnchor := carrySecond 0 (prelift_pin_origin third 3 0 (by decide) last).1
  have firstAnchor := carryFirst 0 secondAnchor
  have lateCarry := carrySecond c (prelift_deleted_role late)
  have ab := prelift_slot_pair (by decide) (by decide) firstAnchor secondAnchor
    (prelift_append_source trace.between 2 (by decide) b (prelift_deleted_role mid)) early mid
  have ac := prelift_slot_pair (by decide) (by decide) firstAnchor last (carryFirst c lateCarry) early late
  have bc := prelift_slot_pair (by decide) (by decide) secondAnchor last lateCarry mid late
  rcases ab with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rcases ac with ⟨ha',hc⟩ | ⟨ha',hc⟩ <;>
    rcases bc with ⟨hb',hc'⟩ | ⟨hb',hc'⟩ <;> simp_all


/-- Raise the bottom two rows onto a new floor and cap the selected crystal columns. -/
def preliftGrid65 (old : Skeleton sixFive) (base arrival : Fin 6 → Role)
    (tower : Fin 6 → Nat) : Skeleton sixFive := fun z q =>
  match z.val with
  | 0 => if base q = .empty then arrival q else .P
  | 1 => base q
  | 2 => old 1 q
  | 3 => if 3 ≤ tower q then .C else .empty
  | _ => if 4 ≤ tower q then .C else .empty

private theorem prelift_low_walk (x : Skeleton sixFive) (rules : A x) (steady : Stable x)
    (p : Site 6) (live : p ∈ occupied (Grid.raw .empty x) 5) (low : p.z ≤ 1) :
    Reaches (occupied (Grid.raw .empty x) 5) (supportWalk (Grid.raw .empty x))
      (supportSeed (Grid.raw .empty x) true) p := by
  let raw := Grid.raw Role.empty x
  let groups := adhesionGroups raw 5
  obtain ⟨g,member,inside⟩ := adhesionGroups_cover raw 5 live
  have path := stationary_group_low_reaches_ground x rules
    (stationaryGroups_of_stable x steady g member) inside low
  have path' : Reaches groups supportEdge (fun h => h.any (supportSeed raw false)) g := by
    simpa only [group_support_seed, Bool.false_and, Bool.or_false] using path
  have walk := walk_of_group_reaches raw raw 5 5 false groups (fun _ h => h)
    (fun h hh q hq => ⟨adhesionGroups_occupied raw 5 hh hq,rfl⟩) path' inside
  exact reaches_map (occupied raw 5) (occupied raw 5) (supportWalk raw) (supportWalk raw)
    (supportSeed raw false) (supportSeed raw true) id (fun _ h => h)
    (fun _ _ _ _ h => h) (fun v mem h => .seed mem (by
      simp [supportSeed] at h ⊢
      exact Or.inl h)) walk

private theorem prelift_admissible_column (a b arrival : Role) (tower cap : Bool)
    (pinFoot : b = .P → a ≠ .empty) (crystalFoot : b = .C → a ≠ .empty)
    (arrivalOrdinary : arrival ≠ .C) (towerFoot : tower = true → b = .C)
    (capFoot : cap = true → tower = true) :
    admissible [if a = .empty then arrival else .P, a, b, if tower then .C else .empty,
      if cap then .C else .empty] = true := by
  cases a <;> cases b <;> cases arrival <;> cases tower <;> cases cap <;>
    simp at pinFoot crystalFoot arrivalOrdinary towerFoot capFoot <;> decide

private theorem prelift_raw (old : Skeleton sixFive) (base arrival : Fin 6 → Role)
    (tower : Fin 6 → Nat) (q : Fin 6) :
    Grid.raw .empty (preliftGrid65 old base arrival tower) ⟨0,q⟩ =
      (if base q = .empty then arrival q else .P) ∧
    Grid.raw .empty (preliftGrid65 old base arrival tower) ⟨1,q⟩ = base q ∧
    Grid.raw .empty (preliftGrid65 old base arrival tower) ⟨2,q⟩ = old 1 q ∧
    Grid.raw .empty (preliftGrid65 old base arrival tower) ⟨3,q⟩ =
      (if 3 ≤ tower q then .C else .empty) ∧
    Grid.raw .empty (preliftGrid65 old base arrival tower) ⟨4,q⟩ =
      (if 4 ≤ tower q then .C else .empty) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem prelift_old_foot (old : Skeleton sixFive) (rules : A old) (q : Fin 6)
    (role : old 1 q = .P ∨ old 1 q = .C) : old 0 q ≠ .empty := by
  have columnRules := (admissible_iff_column_rules old).mp rules
  rcases role with pin | crystal
  · exact (supportedPins_iff _ _).mp columnRules.1 0 (by decide) q pin (by decide)
  · intro gap
    obtain ⟨t,lower,ordinary,_⟩ := columnRules.2.2.1 1 (by decide) q crystal (by decide) gap
    have zero : t = 0 := by omega
    subst t
    have impossible : Role.empty = .N := gap.symm.trans ordinary
    exact Role.noConfusion impossible

private theorem six_preLift_A (old : Skeleton sixFive) (base arrival : Fin 6 → Role)
    (tower : Fin 6 → Nat) (rules : A old) (arrives : ∀ q, arrival q ≠ .C)
    (floor : ∀ q, old 0 q ≠ .empty → base q ≠ .empty)
    (towerFoot : ∀ q, 3 ≤ tower q → old 1 q = .C) :
    A (preliftGrid65 old base arrival tower) := by
  intro q
  have rows : List.finRange 5 = [0,1,2,3,4] := by decide
  change admissible ((List.finRange 5).map _) = true
  rw [rows]
  have test := prelift_admissible_column (base q) (old 1 q) (arrival q) (decide (3 ≤ tower q)) (decide (4 ≤ tower q))
    (fun needle => floor q (prelift_old_foot old rules q (Or.inl needle)))
    (fun crystal => floor q (prelift_old_foot old rules q (Or.inr crystal))) (arrives q)
    (fun tall => towerFoot q (of_decide_eq_true tall))
    (fun cap => decide_eq_true (by have := of_decide_eq_true cap; omega))
  obtain ⟨a,b,d,e,f⟩ := prelift_raw old base arrival tower q
  let raw := Grid.raw .empty (preliftGrid65 old base arrival tower)
  change admissible [raw ⟨0,q⟩,raw ⟨1,q⟩,raw ⟨2,q⟩,raw ⟨3,q⟩,raw ⟨4,q⟩] = true
  change admissible [Grid.raw .empty (preliftGrid65 old base arrival tower) ⟨0,q⟩,
    Grid.raw .empty (preliftGrid65 old base arrival tower) ⟨1,q⟩,
    Grid.raw .empty (preliftGrid65 old base arrival tower) ⟨2,q⟩,
    Grid.raw .empty (preliftGrid65 old base arrival tower) ⟨3,q⟩,
    Grid.raw .empty (preliftGrid65 old base arrival tower) ⟨4,q⟩] = true
  rw [a,b,d,e,f]
  simpa only [decide_eq_true_eq] using test

private theorem six_preLift_G (old : Skeleton sixFive) (base arrival : Fin 6 → Role)
    (tower : Fin 6 → Nat) (rules : A old) (steady : Stable old)
    (floor : ∀ q, old 0 q ≠ .empty → base q ≠ .empty)
    (towerFoot : ∀ q, 3 ≤ tower q → old 1 q = .C) :
    G (preliftGrid65 old base arrival tower) := by
  let x := preliftGrid65 old base arrival tower
  let a := Grid.raw .empty old
  let b := Grid.raw .empty x
  let Ground := fun p : Site 6 => Reaches (occupied b 5) (supportWalk b) (·.z == 0) p
  have rowZero (q : Fin 6) : b ⟨0,q⟩ = if base q = .empty then arrival q else .P := (prelift_raw _ _ _ _ q).1
  have rowOne (q : Fin 6) : b ⟨1,q⟩ = base q := (prelift_raw _ _ _ _ q).2.1
  have rowTwo (q : Fin 6) : b ⟨2,q⟩ = a ⟨1,q⟩ := (prelift_raw old base arrival tower q).2.2.1
  have rowThree (q : Fin 6) : b ⟨3,q⟩ = if 3 ≤ tower q then .C else .empty := (prelift_raw _ _ _ _ q).2.2.2.1
  have rowFour (q : Fin 6) : b ⟨4,q⟩ = if 4 ≤ tower q then .C else .empty := (prelift_raw _ _ _ _ q).2.2.2.2
  have down (z : Nat) (q : Fin 6) (inside : z+1 < 5) (live : b ⟨z+1,q⟩ ≠ .empty)
      (lower : Ground ⟨z,q⟩) : Ground ⟨z+1,q⟩ :=
    .step ((occupied_iff _ _ _).mpr ⟨inside,live⟩) (by simp [supportWalk,lowerStep]) lower
  have atFloor (q : Fin 6) (live : b ⟨0,q⟩ ≠ .empty) : Ground ⟨0,q⟩ :=
    .seed ((occupied_iff _ _ _).mpr ⟨by change 0 < 5; decide,live⟩) rfl
  have atBase (q : Fin 6) (live : base q ≠ .empty) : Ground ⟨1,q⟩ :=
    down 0 q (by decide) ((rowOne q).symm ▸ live)
      (atFloor q (by rw [rowZero, ite_eq_right live]; decide))
  have fixed (q : Fin 6) (role : old 1 q = .P ∨ old 1 q = .C) : Ground ⟨2,q⟩ := by
    have live : b ⟨2,q⟩ ≠ .empty := by
      rw [rowTwo]
      change old 1 q ≠ .empty
      rcases role with needle | crystal
      · rw [needle]; decide
      · rw [crystal]; decide
    exact down 1 q (by decide) live (atBase q (floor q (prelift_old_foot old rules q role)))
  have ordin {p : Site 6} (path : Reaches (occupied a 5) (supportWalk a) (supportSeed a true) p)
      (row : p.z = 1) (role : a p = .N) : Ground ⟨2,p.q⟩ := by
    induction path with
    | @seed p _ hit => simp [supportSeed,row,role] at hit
    | @step p n live edge rest ih =>
      have top : b ⟨2,p.q⟩ = .N := by
        rw [rowTwo]
        obtain ⟨z,q⟩ := p
        change z = 1 at row
        subst z
        exact role
      by_cases baseLive : base p.q ≠ .empty
      · exact down 1 p.q (by decide) (by rw [top]; decide) (atBase _ baseLive)
      rcases Bool.or_eq_true_iff.mp edge with bond | below
      · have horizontal : (a n != .empty && a n != .P && p.z == n.z && ringAdjacent p.q n.q) = true := by
          simpa [connected,role] using bond
        have same : n.z = 1 := (beq_iff_eq.mp (Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp horizontal).1).2).symm.trans row
        have next : a ⟨1,n.q⟩ = a n := by
          obtain ⟨z,q⟩ := n
          change z = 1 at same
          subst z
          rfl
        have other : b ⟨2,n.q⟩ = a n := (rowTwo n.q).trans next
        have join (value : a n ≠ .empty) (nonPin : a n ≠ .P) (tail : Ground ⟨2,n.q⟩) : Ground ⟨2,p.q⟩ :=
          .step ((occupied_iff _ _ _).mpr ⟨by change 2 < 5; decide,by rw [top]; decide⟩)
            (by simp [supportWalk,connected,top,other,value,nonPin,(Bool.and_eq_true_iff.mp horizontal).2]) tail
        cases h : a n with
        | empty => simp [h] at horizontal
        | P => simp [h] at horizontal
        | C => exact join (by rw [h]; decide) (by rw [h]; decide) (fixed n.q (Or.inr (next.trans h)))
        | N => exact join (by rw [h]; decide) (by rw [h]; decide) (ih same h)
      · obtain ⟨same,lower⟩ := Bool.and_eq_true_iff.mp below
        have z : n.z = 0 := by
          have := beq_iff_eq.mp lower
          omega
        have q : n.q = p.q := (beq_iff_eq.mp same).symm
        have eq : n = ⟨0,p.q⟩ := by cases n; simp_all
        have stop := ((occupied_iff _ _ _).mp (reaches_domain rest)).2
        rw [eq] at stop
        exact (baseLive (floor p.q stop)).elim
  apply grounded_of_walks x
  intro p live
  obtain ⟨within,nonempty⟩ := (occupied_iff _ _ _).mp live
  obtain ⟨z,q⟩ := p
  have rows : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by change z < 5 at within; omega
  rcases rows with rfl | rfl | rfl | rfl | rfl
  · exact atFloor q nonempty
  · exact atBase q ((rowOne q) ▸ nonempty)
  · have orig : a ⟨1,q⟩ ≠ .empty := (rowTwo q) ▸ nonempty
    cases h : old 1 q with
    | empty => exact (orig h).elim
    | P => exact fixed q (Or.inl h)
    | C => exact fixed q (Or.inr h)
    | N => exact ordin (prelift_low_walk old rules steady ⟨1,q⟩
        ((occupied_iff _ _ _).mpr ⟨by change 1 < 5; decide,orig⟩) (by change 1 ≤ 1; decide)) rfl h
  · have tall : 3 ≤ tower q := by
      apply Classical.byContradiction
      intro h
      exact nonempty ((rowThree q).trans (ite_eq_right h))
    exact down 2 q (by decide) nonempty (fixed q (Or.inr (towerFoot q tall)))
  · have tall : 4 ≤ tower q := by
      apply Classical.byContradiction
      intro h
      exact nonempty ((rowFour q).trans (ite_eq_right h))
    have towerLive : b ⟨3,q⟩ ≠ .empty := by rw [rowThree, ite_eq_left (by omega)]; decide
    exact down 3 q (by decide) nonempty
      (down 2 q (by decide) towerLive (fixed q (Or.inr (towerFoot q (by omega)))))

/-- The prelift is admissible and grounded even when the original grid has a suspended high block. -/
theorem sixFive_prelift_grounded (old : Skeleton sixFive) (base arrival : Fin 6 → Role)
    (tower : Fin 6 → Nat) (rules : A old) (steady : Stable old)
    (arrives : ∀ q, arrival q ≠ .C) (floor : ∀ q, old 0 q ≠ .empty → base q ≠ .empty)
    (towerFoot : ∀ q, 3 ≤ tower q → old 1 q = .C) :
    A (preliftGrid65 old base arrival tower) ∧ G (preliftGrid65 old base arrival tower) :=
  ⟨six_preLift_A old base arrival tower rules arrives floor towerFoot,
    six_preLift_G old base arrival tower rules steady floor towerFoot⟩

private def preliftChecks (x : Skeleton sixFive) (q : Fin 6) : Bool :=
  (List.range 5).all fun z =>
    if 0 < z && Grid.raw .empty x ⟨z-1,1⟩ == .empty &&
        (Grid.raw .empty x ⟨z,1⟩ != .empty && Grid.raw .empty x ⟨z,1⟩ != .P) then
      (List.range 5).any fun w =>
        (Grid.raw .empty x ⟨w,q⟩ != .empty && Grid.raw .empty x ⟨w,q⟩ != .P) &&
        (w == z || (z < w && (List.range 5).all fun i =>
          if z ≤ i && i ≤ w then Grid.raw .empty x ⟨i,1⟩ == .C else true))
    else true

private theorem preliftPeelPass (old : Skeleton sixFive) (base arrival : Fin 6 → Role)
    (tower : Fin 6 → Nat) (q : Fin 6) (rules : A old)
    (floor : ∀ q, old 0 q ≠ .empty → base q ≠ .empty)
    (towerFoot : ∀ q, 3 ≤ tower q → old 1 q = .C)
    (neighborSupport : base 1 = .empty → old 1 1 = .N → old 1 q ≠ .empty ∧ old 1 q ≠ .P) :
    preliftChecks (preliftGrid65 old base arrival tower) q = true := by
  let x := preliftGrid65 old base arrival tower
  let raw := Grid.raw Role.empty x
  have above (z : Nat) (range : z < 5) (pos : 0 < z) (gap : raw ⟨z-1,1⟩ = .empty)
      (nonempty : raw ⟨z,1⟩ ≠ .empty) (nonPin : raw ⟨z,1⟩ ≠ .P) : z = 2 := by
    have rows : z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega
    obtain ⟨zero,one,two,three,four⟩ := prelift_raw old base arrival tower 1
    rcases rows with rfl | rfl | rfl | rfl
    · exact ((by
        have live : base 1 ≠ .empty := fun h => nonempty (one.trans h)
        exact Role.noConfusion (gap.symm.trans (zero.trans (ite_eq_right live))) : False)).elim
    · rfl
    · have tall : 3 ≤ tower 1 := by
        by_cases h : 3 ≤ tower 1
        · exact h
        · exact (nonempty (three.trans (ite_eq_right h))).elim
      exact (Role.noConfusion ((two.symm.trans gap).symm.trans (towerFoot 1 tall)))
    · have tall : 4 ≤ tower 1 := by
        by_cases h : 4 ≤ tower 1
        · exact h
        · exact (nonempty (four.trans (ite_eq_right h))).elim
      exact (Role.noConfusion (gap.symm.trans (three.trans (ite_eq_left (by omega)))))
  apply List.all_eq_true.mpr
  intro z hz
  change (if _ then _ else true) = true
  split
  · rename_i hit
    have facts : (0 < z ∧ raw ⟨z-1,1⟩ = .empty) ∧ raw ⟨z,1⟩ ≠ .empty ∧ raw ⟨z,1⟩ ≠ .P := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] using hit
    have row := above z (List.mem_range.mp hz) facts.1.1 facts.1.2 facts.2.1 facts.2.2
    subst z
    apply List.any_eq_true.mpr
    refine ⟨2,by decide,?_⟩
    have blank : base 1 = .empty := (prelift_raw old base arrival tower 1).2.1.symm.trans facts.1.2
    have ordinary : old 1 1 = .N := by
      have notCr : old 1 1 ≠ .C := by
        intro crystal
        exact (floor 1 (prelift_old_foot old rules 1 (.inr crystal))) blank
      have clear := (prelift_raw old base arrival tower 1).2.2.1
      cases role : old 1 1
      · exact (facts.2.1 (clear.trans role)).elim
      · rfl
      · exact (notCr role).elim
      · exact (facts.2.2 (clear.trans role)).elim
    obtain ⟨live,notPin⟩ := neighborSupport blank ordinary
    have eq := (prelift_raw old base arrival tower q).2.2.1
    simp only [eq, bne_iff_ne, Bool.and_eq_true, beq_self_eq_true, Bool.true_or, and_true]
    exact ⟨live,notPin⟩
  · rfl

private theorem prelift_half_peels (old : Skeleton sixFive) (base arrival : Fin 6 → Role)
    (tower : Fin 6 → Nat) (rules : A old) (steady : Stable old)
    (floor : ∀ q, old 0 q ≠ .empty → base q ≠ .empty)
    (towerFoot : ∀ q, 3 ≤ tower q → old 1 q = .C) :
    peels65 (preliftGrid65 old base arrival tower) = true := by
  let x := preliftGrid65 old base arrival tower
  by_cases check : base 1 = .empty ∧ old 1 1 = .N
  · let raw := Grid.raw Role.empty old
    have eq : Grid.raw .empty old ⟨1,1⟩ = .N := (prelift_raw_read old 1 1).trans check.2
    have walk := prelift_low_walk old rules steady ⟨1,1⟩
      ((occupied_iff _ _ _).mpr ⟨by decide,by rw [eq]; decide⟩) (by decide)
    cases walk with
    | seed _ stop => simp [supportSeed,eq] at stop
    | @step _ u _ edge path =>
      rcases Bool.or_eq_true_iff.mp edge with bond | below
      · have contact : (raw u != .empty && raw u != .P && 1 == u.z && ringAdjacent (1 : Fin 6) u.q) = true := by
          simpa [connected,eq] using bond
        have d := Bool.and_eq_true_iff.mp contact
        have same : u.z = 1 := (beq_iff_eq.mp (Bool.and_eq_true_iff.mp d.1).2).symm
        have guards := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp d.1).1
        have fromRaw : raw u = old 1 u.q := by
          cases u with
          | mk z q => change z = 1 at same; subst z; rfl
        have neighbor : old 1 u.q ≠ .empty ∧ old 1 u.q ≠ .P := by
          exact ⟨fun h => (bne_iff_ne.mp guards.1) (fromRaw.trans h),
            fun h => (bne_iff_ne.mp guards.2) (fromRaw.trans h)⟩
        have cols : ∀ q : Fin 6, ringAdjacent 1 q = true → q = 0 ∨ q = 2 := by decide +kernel
        apply Bool.or_eq_true_iff.mpr
        rcases cols u.q d.2 with col | col
        · exact Or.inr (preliftPeelPass old base arrival tower 0 rules floor towerFoot
            (fun _ _ => col ▸ neighbor))
        · exact Or.inl (preliftPeelPass old base arrival tower 2 rules floor towerFoot
            (fun _ _ => col ▸ neighbor))
      · obtain ⟨col,row⟩ := Bool.and_eq_true_iff.mp below
        have height : u.z = 0 := by
          have h : (1 : Nat) = u.z + 1 := beq_iff_eq.mp row
          omega
        have same : u = ⟨0,1⟩ := by
          cases u
          exact Site.mk.injEq .. |>.mpr ⟨height,(beq_iff_eq.mp col).symm⟩
        have loaded := ((occupied_iff _ _ _).mp (reaches_domain path)).2
        rw [same] at loaded
        exact (floor 1 loaded check.1).elim
  · exact Bool.or_eq_true_iff.mpr (Or.inl (preliftPeelPass old base arrival tower 2 rules floor towerFoot
      (fun gap ordinary => (check ⟨gap,ordinary⟩).elim)))


/-- The prelift of a stable half is admissible, stable, and peelable. -/
theorem sixFive_prelift_half (old : Skeleton sixFive) (base arrival : Fin 6 → Role)
    (tower : Fin 6 → Nat) (rules : A old) (steady : Stable old)
    (arrives : ∀ q, arrival q ≠ .C) (floor : ∀ q, old 0 q ≠ .empty → base q ≠ .empty)
    (towerFoot : ∀ q, 3 ≤ tower q → old 1 q = .C) :
    let x := preliftGrid65 old base arrival tower
    A x ∧ Stable x ∧ peels65 x = true := by
  obtain ⟨rules',ground⟩ := sixFive_prelift_grounded old base arrival tower rules steady arrives floor towerFoot
  exact ⟨rules',grounded_stable _ ground,prelift_half_peels old base arrival tower rules steady floor towerFoot⟩

private theorem prelift_mask65 (old : Skeleton sixFive) (base arrival : Fin 6 → Role)
    (tower : Fin 6 → Nat) (side : Side) :
    stripMask (preliftGrid65 old base arrival tower) side =
      preliftGrid65 (stripMask old side) (fun q => if side.keeps q then base q else .empty)
        (fun q => if side.keeps q then arrival q else .empty)
        (fun q => if side.keeps q then tower q else 0) := by
  funext z q
  have rows : ∀ z : Fin 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
  rcases rows z with rfl | rfl | rfl | rfl | rfl <;>
    cases h : side.keeps q <;> simp [stripMask,preliftGrid65,h] <;> rfl

private theorem prelift_rotate65 (old : Skeleton sixFive) (base arrival : Fin 6 → Role)
    (tower : Fin 6 → Nat) (turns : Nat) :
    rotate (preliftGrid65 old base arrival tower) turns =
      preliftGrid65 (rotate old turns) (fun q => base (unturnCol (c := sixFive) q turns))
        (fun q => arrival (unturnCol (c := sixFive) q turns)) (fun q => tower (unturnCol (c := sixFive) q turns)) := by
  funext z q
  have rows : ∀ z : Fin 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
  rcases rows z with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem prelift_A_mask (x : Skeleton sixFive) (rules : A x) (side : Side) : A (stripMask x side) := by
  intro q
  cases h : side.keeps q
  · simp only [stripMask,h,Bool.false_eq_true,ite_false]
    decide
  · simpa only [stripMask,h,ite_true] using rules q

private theorem prelift_seam_half65 (old : Skeleton sixFive) (base arrival : Fin 6 → Role)
    (tower : Fin 6 → Nat) (rules : A old) (steady : Stable (stripMask old .front))
    (arrives : ∀ q, arrival q ≠ .C) (floor : ∀ q, old 0 q ≠ .empty → base q ≠ .empty)
    (towerFoot : ∀ q, 3 ≤ tower q → old 1 q = .C) :
    let a := stripMask (preliftGrid65 old base arrival tower) .front
    A a ∧ Stable a ∧ peels65 a = true := by
  dsimp only
  rw [prelift_mask65]
  apply sixFive_prelift_half _ _ _ _ (prelift_A_mask old rules .front) steady
  · intro q; cases h : Side.front.keeps q
    · simp
    · simpa only [h,ite_true] using arrives q
  · intro q; cases h : Side.front.keeps q
    · simp [stripMask,h]
    · simpa only [stripMask,h,ite_true] using floor q
  · intro q; cases h : Side.front.keeps q
    · simp [stripMask,h]
    · simpa only [stripMask,h,ite_true] using towerFoot q

private theorem prelift_swap_mask65 (x : Skeleton sixFive) :
    stripMask (rotate x 3) .front = rotate (stripMask x .back) 3 := by
  funext z q
  have sides : ∀ q : Fin 6, Side.front.keeps q = Side.back.keeps (unturnCol (c := sixFive) q 3) := by decide
  exact congrArg (fun keep => if keep then rotate x 3 z q else .empty) (sides q)


/-- Rebuild a stable grid from its peelable seam, including an empty half. -/
theorem sixFive_root_of_peeling_seam (x : Skeleton sixFive) (donors : HasCornerDonors65)
    (live : NonemptyGrid spatial x) (steady : Stable x)
    (front : A (stripMask x .front) ∧ Stable (stripMask x .front) ∧ peels65 (stripMask x .front) = true)
    (back : let b := rotate (stripMask x .back) 3; A b ∧ Stable b ∧ peels65 b = true) : SixFiveRoot x := by
  let a := stripMask x .front
  let b := stripMask x .back
  have aSide : ∀ z q, Side.front.keeps q = false → a z q = .empty := by
    intro z q h; simp [a,stripMask,h]
  have bSide : ∀ z q, Side.back.keeps q = false → b z q = .empty := by
    intro z q h; simp [b,stripMask,h]
  have frontOutside : ∀ q : Fin 6, 3 ≤ q.val → Side.front.keeps q = false := by decide
  have backOutside : ∀ q : Fin 6, 3 ≤ q.val → Side.back.keeps (unturnCol (c := sixFive) q 3) = false := by decide
  have twice : rotate (rotate b 3) 3 = b := rotate_cancel b 3
  have bStable : Stable b := twice ▸ stable_rotate65 _ 3 back.2.1
  have makeA (existsA : NonemptyGrid spatial a) : SpatialMake a :=
    sixFive_peel_spatialMake_of_corners a ⟨existsA,fun z q h => aSide z q (frontOutside q h)⟩
      front.1 front.2.1 front.2.2 donors
  have makeB (existsB : NonemptyGrid spatial b) : SpatialMake b := by
    have liveRot : NonemptyGrid spatial (rotate b 3) := by
      obtain ⟨z,q,h⟩ := existsB
      exact ⟨z,turnCol q 3,by change b z (unturnCol (turnCol q 3) 3) ≠ .empty; rwa [unturn_turn]⟩
    have made := sixFive_peel_spatialMake_of_corners (rotate b 3)
      ⟨liveRot,fun z q h => bSide z _ (backOutside q h)⟩ back.1 back.2.1 back.2.2 donors
    have rotatedLive : NonemptyGrid spatial (rotate (rotate b 3) 3) := by rw [twice]; exact existsB
    have goes : SpatialMake (rotate (rotate b 3) 3) := MakeWith.unary (.rotate 3) made rotatedLive
    rw [twice] at goes
    exact goes
  have opposite : ∀ q : Fin 6, Side.back.keeps q = !Side.front.keeps q := by decide
  have merged : mergeHalves a b = x := by
    funext z q
    cases h : Side.front.keeps q <;> simp [a,b,mergeHalves,stripMask,h,opposite q]
  have confinedCut (u : Skeleton sixFive) (side : Side) (stable : Stable u)
      (inSide : ∀ z q, side.keeps q = false → u z q = .empty) : cut spatial u side = u := by
    have eq : stripMask u side = u := by
      funext z q
      cases h : side.keeps q <;> simp [stripMask,h,inSide]
    rw [← eq] at stable
    rw [strip_cut_eq_stable_mask u side (fun z q crystal => by
      cases h : side.keeps q
      · exact (Role.noConfusion (crystal.symm.trans (inSide z q h)))
      · rfl) stable,eq]
  have cutA := confinedCut a .front front.2.1 aSide
  have cutB := confinedCut b .back bStable bSide
  classical
  by_cases liveA : NonemptyGrid spatial a
  · by_cases liveB : NonemptyGrid spatial b
    · have swapEq : swap spatial a b .front = x := by
        change mergeHalves (cut spatial a .front) (cut spatial b .back) = x
        rw [cutA,cutB,merged]
      exact swapEq ▸ SixFiveRoot.swap (makeA liveA) (makeB liveB) .front (swapEq.symm ▸ live) (swapEq.symm ▸ steady)
    · have eq : a = x := by
        funext z q
        cases h : Side.front.keeps q
        · have blank : b z q = .empty := Classical.byContradiction (fun cell => liveB ⟨z,q,cell⟩)
          simpa [a,mergeHalves,stripMask,h,blank] using congrFun (congrFun merged z) q
        · simp [a,stripMask,h]
      exact (cutA.trans eq) ▸ SixFiveRoot.cut (makeA liveA) .front (cutA.symm ▸ liveA)
  · have eq : b = x := by
      funext z q
      cases h : Side.front.keeps q
      · simp [b,stripMask,opposite q,h]
      · have blank : a z q = .empty := Classical.byContradiction (fun cell => liveA ⟨z,q,cell⟩)
        simpa [b,mergeHalves,stripMask,opposite q,h,blank] using congrFun (congrFun merged z) q
    exact (cutB.trans eq) ▸ SixFiveRoot.cut (makeB (eq.symm ▸ live)) .back ((cutB.trans eq).symm ▸ live)

/-- Rebuild the raised low rows along an aligned seam with two stable projections. -/
private theorem prelift_root_at_seam (old : Skeleton sixFive) (base arrival : Fin 6 → Role)
    (tower : Fin 6 → Nat) (rules : A old) (steady : Stable old)
    (seam : ∀ side, Stable (stripMask old side)) (donors : HasCornerDonors65)
    (arrives : ∀ q, arrival q ≠ .C) (floor : ∀ q, old 0 q ≠ .empty → base q ≠ .empty)
    (towerFoot : ∀ q, 3 ≤ tower q → old 1 q = .C)
    (live : NonemptyGrid spatial (preliftGrid65 old base arrival tower)) :
    SixFiveRoot (preliftGrid65 old base arrival tower) ∧ SpatialMake (preliftGrid65 old base arrival tower) := by
  let x := preliftGrid65 old base arrival tower
  have front := prelift_seam_half65 old base arrival tower rules (seam .front) arrives floor towerFoot
  have back : let b := rotate (stripMask x .back) 3; A b ∧ Stable b ∧ peels65 b = true := by
    dsimp only [x]
    rw [← prelift_swap_mask65,prelift_rotate65]
    apply prelift_seam_half65
    · exact fun q => rules (unturnCol q 3)
    · rw [prelift_swap_mask65]; exact stable_rotate65 _ 3 (seam .back)
    · exact fun q => arrives (unturnCol (c := sixFive) q 3)
    · exact fun q => floor (unturnCol (c := sixFive) q 3)
    · exact fun q => towerFoot (unturnCol (c := sixFive) q 3)
  have inv := sixFive_prelift_grounded old base arrival tower rules steady arrives floor towerFoot
  have root := sixFive_root_of_peeling_seam x donors live (grounded_stable x inv.2) front back
  exact ⟨root,root.made_and_inv.1⟩


/-- A top crystal follows the same column from row one through both pin stages. -/
private theorem prelift_twoTrace_top_crystal {r x first second : Skeleton sixFive}
    (trace : SixFiveTwoTrace r x first second) (q : Fin 6) (hit : x 3 q = .C) :
    first 1 q = .C ∧ pin spatial first 2 q = .C ∧ second 2 q = .C ∧ pin spatial second 3 q = .C := by
  have after := stackAppend_crystal_source trace.after 3 q hit
  have midRaw := (prelift_pin_origin second 2 q (by decide)
    ((dite_eq_left (by decide : 3 < 5)).trans after)).1
  have mid : second 2 q = .C := (prelift_raw_read second 2 q).symm.trans midRaw
  have fromFirst := stackAppend_crystal_source trace.between 2 q mid
  have initial := (prelift_pin_origin first 1 q (by decide)
    ((dite_eq_left (by decide : 2 < 5)).trans fromFirst)).1
  exact ⟨(prelift_raw_read first 1 q).symm.trans initial, fromFirst,mid,after⟩

private theorem prelift_pinInput_floor (x : Skeleton sixFive) (q : Fin 6) :
    pinInput spatial x ⟨0,q⟩ = if x 0 q = .empty then .empty else .P := by
  change (if Grid.raw .empty x ⟨0,q⟩ != .empty then Role.P else .empty) = _
  rw [show Grid.raw .empty x ⟨0,q⟩ = x 0 q from prelift_raw_read x 0 q]
  cases x 0 q <;> rfl

private theorem prelift_pinInput_lift (x : Skeleton sixFive) (row : Nat) (q : Fin 6) (h : row < 4) :
    pinInput spatial x ⟨row+1,q⟩ =
      if (pinBroken sixFive (Grid.raw .empty x)).any (·.contains ⟨row,q⟩) then .empty
      else Grid.raw .empty x ⟨row,q⟩ := by
  change (if row < 4 && !(pinBroken sixFive (Grid.raw .empty x)).any (·.contains ⟨row,q⟩)
      then Grid.raw .empty x ⟨row,q⟩ else .empty) = _
  cases (pinBroken sixFive (Grid.raw .empty x)).any (·.contains ⟨row,q⟩) <;> simp [h]

private theorem prelift_delete_test (x : Skeleton sixFive) (p : Site 6) :
    (pinBroken sixFive (Grid.raw .empty x)).any (·.contains p) = true ↔ pinDeletes x p := by
  simp only [pinDeletes, List.any_eq_true, List.contains_iff_mem]

private theorem prelift_input_keeps (x : Skeleton sixFive) (row : Nat) (q : Fin 6) (h : row < 4)
    (notDeleted : ¬ pinDeletes x ⟨row,q⟩) :
    pinInput spatial x ⟨row+1,q⟩ = Grid.raw .empty x ⟨row,q⟩ := by
  rw [prelift_pinInput_lift x row q h]
  split
  · expose_names
    exact (notDeleted ((prelift_delete_test x ⟨row,q⟩).mp ‹_›)).elim
  · rfl

private theorem prelift_ground_fixed (raw : Raw 6 Role) (q : Fin 6) (live : raw ⟨0,q⟩ ≠ .empty) :
    (⟨0,q⟩ : Site 6) ∈ (stationaryGroups (adhesionGroups raw 5)).flatten := by
  obtain ⟨g,hg,hp⟩ := adhesionGroups_cover raw 5 ((occupied_iff _ _ _).mpr ⟨by change 0 < 5; decide,live⟩)
  exact List.mem_flatten.mpr ⟨g,stationaryGroups_ground _ hg (List.any_eq_true.mpr ⟨_,hp,rfl⟩),hp⟩

private theorem prelift_above_fixed (raw : Raw 6 Role) (row : Nat) (q : Fin 6) (inside : row+1<5)
    (base : (⟨row,q⟩ : Site 6) ∈ (stationaryGroups (adhesionGroups raw 5)).flatten)
    (live : raw ⟨row+1,q⟩ ≠ .empty) :
    (⟨row+1,q⟩ : Site 6) ∈ (stationaryGroups (adhesionGroups raw 5)).flatten :=
  stationary_cell_above raw 5 row q base ((occupied_iff _ _ _).mpr ⟨inside,live⟩)

private theorem prelift_at_fixed (raw : Raw 6 Role) (p : Site 6) (inside : p.z < 5)
    (pinned : p ∈ (stationaryGroups (adhesionGroups raw 5)).flatten) :
    Grid.raw .empty (collapse sixFive .empty id raw 5 []) p = raw p := by
  obtain ⟨g,hg,mem⟩ := List.mem_flatten.mp pinned
  exact (collapse_read_origin sixFive raw 5 (settlement_keeps_fixed raw 5 [] hg mem) inside).2

private theorem prelift_rowOne_foot (x : Skeleton sixFive) (rules : A x) (q : Fin 6)
    (crystal : Grid.raw .empty x ⟨1,q⟩ = .C) : Grid.raw .empty x ⟨0,q⟩ ≠ .empty := by
  intro gap
  obtain ⟨t,below,ordinary,_⟩ := ((admissible_iff_column_rules x).mp rules).2.2.1
    1 (by decide) q crystal (by decide) gap
  have eq : t = 0 := by omega
  subst t
  rw [gap] at ordinary
  cases ordinary

private theorem prelift_lift_below_crystal (x : Skeleton sixFive) (q : Fin 6)
    (retained : ¬ pinDeletes x ⟨1,q⟩)
    (crystal : Grid.raw .empty x ⟨1,q⟩ = .C) :
    ¬ pinDeletes x ⟨0,q⟩ := by
  intro removed
  have bottom := prelift_deleted_role removed
  exact retained (prelift_deletes_along (show 1 < 5 by decide)
    (by simp [fused, connected, crystal, bottom]) removed)

private theorem prelift_pin_rowOne_crystal (x : Skeleton sixFive) (rules : A x) (q : Fin 6)
    (crystal : Grid.raw .empty x ⟨1,q⟩ = .C) (kept : ¬ pinDeletes x ⟨1,q⟩) :
    Grid.raw .empty (pin spatial x) ⟨2,q⟩ = .C := by
  let raw := pinInput spatial x
  have live := prelift_rowOne_foot x rules q crystal
  have needle : raw ⟨0,q⟩ = .P := by
    change pinInput spatial x ⟨0,q⟩ = .P
    rw [prelift_pinInput_floor x q]
    exact ite_eq_right (fun h => live ((prelift_raw_read x 0 q).trans h))
  have underneath : raw ⟨1,q⟩ ≠ .empty := by
    change pinInput spatial x ⟨0+1,q⟩ ≠ .empty
    rw [prelift_input_keeps x 0 q (by decide) (prelift_lift_below_crystal x q kept crystal)]
    exact live
  have top : raw ⟨2,q⟩ = .C := (prelift_input_keeps x 1 q (by decide) kept).trans crystal
  have p0 := prelift_ground_fixed raw q (by rw [needle]; decide)
  have p1 := prelift_above_fixed raw 0 q (by decide) p0 underneath
  have p2 := prelift_above_fixed raw 1 q (by decide) p1 (by rw [top]; decide)
  exact (prelift_at_fixed raw ⟨2,q⟩ (by change 2 < 5; decide) p2).trans top

/-- In the double-deletion case, the only row-one crystals are the anchor and the two triggers. -/
theorem sixFive_twoTrace_double_slot_rowOne {r x first second : Skeleton sixFive}
    (trace : SixFiveTwoTrace r x first second) (rules : A first) (anchor : x 3 0 = .C)
    {early late : Fin 6} (deletedFirst : pinDeletes first ⟨1,early⟩)
    (deletedSecond : pinDeletes second ⟨2,late⟩) (q : Fin 6) :
    first 1 q = .C ↔ q = 0 ∨ q = early ∨ q = late := by
  obtain ⟨initial,carried,inSecond,_⟩ := prelift_twoTrace_top_crystal trace 0 anchor
  have pair := sixFive_twoTrace_two_slots_columns trace anchor deletedFirst deletedSecond
  have lateSecond : second 2 late = .C := (prelift_raw_read second 2 late).symm.trans (prelift_deleted_role deletedSecond)
  have lateBefore := stackAppend_crystal_source trace.between 2 late lateSecond
  have ⟨lateFirst,kept⟩ := prelift_pin_origin first 1 late (by decide)
    ((dite_eq_left (by decide : 2 < 5)).trans lateBefore)
  constructor
  · intro hit
    by_cases allowed : q = 0 ∨ q = early ∨ q = late
    · exact allowed
    have alternatives : ringAdjacent q 0 = true ∨ (ringAdjacent q early = true ∧ ringAdjacent q late = true) := by
      have check : ∀ q a b : Fin 6, ((a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2)) →
          ¬ (q = 0 ∨ q = a ∨ q = b) →
          ringAdjacent q 0 = true ∨ (ringAdjacent q a = true ∧ ringAdjacent q b = true) := by decide +kernel
      exact check q early late pair allowed
    have raw := (prelift_raw_read first 1 q).trans hit
    rcases alternatives with near | ⟨nearEarly,nearLate⟩
    · have protect := (prelift_pin_origin first 1 0 (by decide)
          ((dite_eq_left (by decide : 2 < 5)).trans carried)).2
      have safe : ¬ pinDeletes first ⟨1,q⟩ := fun broken => protect
        ((prelift_pinDeletes_horizontal 1 (by decide) near raw ((prelift_raw_read first 1 0).trans initial)).mp broken)
      have carriedQ := prelift_pin_rowOne_crystal first rules q raw safe
      have ctrl : K (pin spatial first) := sixFive_pin_K_of_A first rules
      have pref := stackAppend_columnPrefix ctrl trace.between
      have goes := columnPrefix_keeps pref ⟨2,q⟩ (by rw [carriedQ]; decide)
      have atSecond : Grid.raw .empty second ⟨2,q⟩ = .C := goes.trans carriedQ
      have forced : ringAdjacent q late = true ∨ ringAdjacent q early = true := by
        have check : ∀ a b q : Fin 6, ((a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2)) →
            ringAdjacent q 0 = true → ringAdjacent q b = true ∨ ringAdjacent q a = true := by decide
        exact check early late q pair near
      rcases forced with adjacent | adjacent
      · have bad := (prelift_pinDeletes_horizontal 2 (by decide) adjacent atSecond
            ((prelift_raw_read second 2 late).trans lateSecond)).mpr deletedSecond
        have finish := (prelift_twoTrace_top_crystal trace 0 anchor).2.2.2
        have keep := (prelift_pin_origin second 2 0 (by decide)
          ((dite_eq_left (by decide : 3 < 5)).trans finish)).2
        exact (keep ((prelift_pinDeletes_horizontal 2 (by decide) near atSecond
          ((prelift_raw_read second 2 0).trans inSecond)).mp bad)).elim
      · exact (safe ((prelift_pinDeletes_horizontal 1 (by decide) adjacent raw
          (prelift_deleted_role deletedFirst)).mpr deletedFirst)).elim
    · have deletedQ := (prelift_pinDeletes_horizontal 1 (by decide) nearEarly raw
          (prelift_deleted_role deletedFirst)).mpr deletedFirst
      exact (kept ((prelift_pinDeletes_horizontal 1 (by decide) nearLate raw lateFirst).mp deletedQ)).elim
  · rintro (rfl | rfl | rfl)
    · exact initial
    · exact (prelift_raw_read first 1 q).symm.trans (prelift_deleted_role deletedFirst)
    · exact (prelift_raw_read first 1 q).symm.trans lateFirst


private theorem prelift_rotate_add (x : Skeleton sixFive) (a b : Nat) :
    rotate (rotate x a) b = rotate x (a + b) := by
  funext z q
  change x z (unturnCol (unturnCol q b) a) = x z (unturnCol q (a+b))
  congr 1
  apply Fin.ext
  have aq : a % 6 < 6 := Nat.mod_lt _ (by decide)
  have bq : b % 6 < 6 := Nat.mod_lt _ (by decide)
  have qv : q.val < 6 := q.isLt
  change ((q.val + 6 - b % 6) % 6 + 6 - a % 6) % 6 = (q.val + 6 - (a + b) % 6) % 6
  omega

private theorem prelift_rotate_zero (x : Skeleton sixFive) : rotate x 0 = x := by
  funext z q
  have eq : ∀ q : Fin 6, unturnCol (c := sixFive) q 0 = q := by decide
  change x z (unturnCol q 0) = x z q
  rw [eq]

private theorem prelift_packed_mask (x : Skeleton sixFive) (side : Side)
    (solid : ∀ (z : Fin 5) q (pos : 0 < z.val), x z q ≠ .empty →
      x ⟨z.val-1,by change z.val - 1 < 5; have _hz := z.isLt; omega⟩ q ≠ .empty) : Stable (stripMask x side) := by
  apply grounded_stable
  apply solid_columns_grounded
  intro z q pos live
  cases tag : side.keeps q
  · exact (live (by simp [stripMask,tag])).elim
  · simp only [stripMask,tag,ite_true] at live ⊢
    exact solid z q pos live

private theorem prelift_crystallize_packed (x : Skeleton sixFive) (color : Color)
    (z : Fin 5) (q : Fin 6) (pos : 0 < z.val) (live : crystallize spatial color x z q ≠ .empty) :
    crystallize spatial color x ⟨z.val-1,by change z.val - 1 < 5; have _hz := z.isLt; omega⟩ q ≠ .empty := by
  let raw := Grid.raw Role.empty x
  let filled (h : Nat) := (occupied raw 5).any (fun p => h ≤ p.z)
  have test : filled z.val = true := by
    by_cases above : x z q ≠ .empty
    · exact List.any_eq_true.mpr ⟨⟨z.val,q⟩, (occupied_iff _ _ _).mpr
        ⟨z.isLt,fun h => above ((prelift_raw_read x z q).symm.trans h)⟩,by simp⟩
    · have blank := Classical.not_not.mp above
      cases h : filled z.val
      · change (if filled z.val && (x z q == .empty || x z q == .P) then Role.C else x z q) ≠ .empty at live
        simp only [h,Bool.false_and,Bool.false_eq_true,ite_false,blank] at live
        exact (live rfl).elim
      · rfl
  obtain ⟨p,mem,high⟩ := List.any_eq_true.mp test
  have under : filled (z.val-1) = true := List.any_eq_true.mpr
    ⟨p,mem,decide_eq_true (by have := of_decide_eq_true high; omega)⟩
  let lower : Fin 5 := ⟨z.val-1,by have _hz := z.isLt; omega⟩
  change (if filled (z.val-1) && (x lower q == .empty || x lower q == .P) then Role.C else x lower q) ≠ .empty
  generalize x lower q = value
  cases value <;> simp [under]

private theorem prelift_cut_mask (x : Skeleton sixFive) (side : Side) (steady : Stable x)
    (inside : ∀ z q, side.keeps q = false → x z q = .empty) :
    ∀ s, Stable (stripMask x s) := by
  intro s
  by_cases same : s = side
  · subst s
    have eq : stripMask x side = x := by
      funext z q; cases h : side.keeps q <;> simp [stripMask,h,inside]
    exact eq.symm ▸ steady
  · have tags (a b : Side) (q : Fin 6) : a ≠ b → a.keeps q = true → b.keeps q = false := by
      cases a <;> cases b <;> simp [Side.keeps] <;> omega
    have empty : stripMask x s = (fun _ _ => .empty) := by
      funext z q
      cases h : s.keeps q
      · simp [stripMask,h]
      · simp [stripMask,h,inside z q (tags s side q same h)]
    apply grounded_stable
    apply grounded_of_walks
    intro p mem
    exact (((occupied_iff _ _ _).mp mem).2 (by simp [Grid.raw,empty])).elim

/-- Each root has a seam whose masked halves are already stable. -/
theorem sixFiveRoot_stable_seam {x : Skeleton sixFive} (root : SixFiveRoot x) :
    ∃ k : Nat, ∀ side, Stable (stripMask (rotate x k) side) := by
  have merge (a b : Skeleton sixFive) (sa : Stable a) (sb : Stable b)
      (ia : ∀ z q, Side.front.keeps q = false → a z q = .empty)
      (ib : ∀ z q, Side.back.keeps q = false → b z q = .empty) :
      ∀ side, Stable (stripMask (mergeHalves a b) side) := by
    have tags : ∀ q : Fin 6, Side.back.keeps q = !Side.front.keeps q := by decide
    intro side
    cases side
    · have eq : stripMask (mergeHalves a b) .front = a := by
        funext z q; cases h : Side.front.keeps q <;> simp [stripMask,mergeHalves,h,ia]
      exact eq.symm ▸ sa
    · have eq : stripMask (mergeHalves a b) .back = b := by
        funext z q; cases h : Side.front.keeps q <;> simp [stripMask,mergeHalves,tags q,h,ib]
      exact eq.symm ▸ sb
  induction root with
  | @base x base =>
    refine ⟨0,?_⟩
    rw [prelift_rotate_zero]
    intro side
    apply prelift_packed_mask
    intro z q pos live
    rcases base.2 z q with blank | atFloor
    · exact (live blank).elim
    · omega
  | @crystallize x made color live =>
    refine ⟨0,?_⟩
    rw [prelift_rotate_zero]
    exact fun side => prelift_packed_mask _ side (prelift_crystallize_packed x color)
  | @cut x made side live =>
    refine ⟨0,?_⟩
    rw [prelift_rotate_zero]
    exact prelift_cut_mask _ side (sixFive_cut_stable x (spatialMake_implies_A x made) side)
      (cut_spatial_confined x side)
  | @swap x y mx my side live stable =>
    refine ⟨0,?_⟩
    rw [prelift_rotate_zero]
    have rulesX := spatialMake_implies_A x mx
    have rulesY := spatialMake_implies_A y my
    cases side
    · exact merge _ _ (sixFive_cut_stable x rulesX .front) (sixFive_cut_stable y rulesY .back)
        (cut_spatial_confined x .front) (cut_spatial_confined y .back)
    · exact merge _ _ (sixFive_cut_stable y rulesY .front) (sixFive_cut_stable x rulesX .back)
        (cut_spatial_confined y .front) (cut_spatial_confined x .back)
  | @rotate x old turns ih =>
    obtain ⟨k,seam⟩ := ih
    refine ⟨sixFive.n - turns % sixFive.n + k,?_⟩
    rw [← prelift_rotate_add,rotate_cancel]
    exact seam


private theorem prelift_pinInput_spine (x : Skeleton sixFive) (rules : A x) (q : Fin 6)
    (crystal : Grid.raw .empty x ⟨1,q⟩ = .C) (kept : ¬ pinDeletes x ⟨1,q⟩) :
    pinInput spatial x ⟨0,q⟩ = .P ∧ pinInput spatial x ⟨1,q⟩ ≠ .empty ∧
      pinInput spatial x ⟨2,q⟩ = .C := by
  have live := prelift_rowOne_foot x rules q crystal
  refine ⟨?_,?_,(prelift_input_keeps x 1 q (by decide) kept).trans crystal⟩
  · rw [prelift_pinInput_floor]
    exact ite_eq_right (fun h => live ((prelift_raw_read x 0 q).trans h))
  · exact fun h => live ((prelift_input_keeps x 0 q (by decide)
      (prelift_lift_below_crystal x q kept crystal)).symm.trans h)

private theorem prelift_input_deleted (x : Skeleton sixFive) (row : Nat) (q : Fin 6) (h : row < 4)
    (deleted : pinDeletes x ⟨row,q⟩) : pinInput spatial x ⟨row+1,q⟩ = .empty := by
  rw [prelift_pinInput_lift x row q h, ite_eq_left ((prelift_delete_test x ⟨row,q⟩).mpr deleted)]

/-- Geometry of the first pin's input and the second pin's surviving trigger. -/
structure SixFiveDoubleSlotGeometry (first second : Skeleton sixFive) (early late : Fin 6) : Prop where
  columns : (early = 2 ∧ late = 4) ∨ (early = 4 ∧ late = 2)
  anchor : pinInput spatial first ⟨0,0⟩ = .P ∧ pinInput spatial first ⟨1,0⟩ ≠ .empty ∧ pinInput spatial first ⟨2,0⟩ = .C
  tower : pinInput spatial first ⟨0,late⟩ = .P ∧ pinInput spatial first ⟨1,late⟩ ≠ .empty ∧
    pinInput spatial first ⟨2,late⟩ = .C ∧ pinInput spatial first ⟨3,late⟩ = .C
  earlyBlank : pinInput spatial first ⟨2,early⟩ = .empty ∧ pinInput spatial first ⟨3,early⟩ = .empty
  earlyFoot : pinInput spatial first ⟨0,early⟩ = .P
  secondCrystals : ∀ q, second 2 q = .C ↔ q = 0 ∨ q = late
  secondTower : second 3 late = .C

/-- The early tower is erased and the late tower keeps its base and first two crystals. -/
theorem sixFive_twoTrace_double_slot_geometry {r x first second : Skeleton sixFive}
    (trace : SixFiveTwoTrace r x first second) (rules : A first) (anchor : x 3 0 = .C)
    {early late : Fin 6} (deletedFirst : pinDeletes first ⟨1,early⟩)
    (deletedSecond : pinDeletes second ⟨2,late⟩) : SixFiveDoubleSlotGeometry first second early late := by
  obtain ⟨_,carry,anchorSecond,finish⟩ := prelift_twoTrace_top_crystal trace 0 anchor
  have columns := sixFive_twoTrace_two_slots_columns trace anchor deletedFirst deletedSecond
  have line := sixFive_twoTrace_double_slot_rowOne trace rules anchor deletedFirst deletedSecond
  have ⟨initial,keepInitial⟩ := prelift_pin_origin first 1 0 (by decide) ((dite_eq_left (by decide : 2<5)).trans carry)
  have ⟨anchorHit,keepAnchor⟩ := prelift_pin_origin second 2 0 (by decide) ((dite_eq_left (by decide : 3<5)).trans finish)
  have lateSecond : second 2 late = .C := (prelift_raw_read second 2 late).symm.trans (prelift_deleted_role deletedSecond)
  have carriedLate := stackAppend_crystal_source trace.between 2 late lateSecond
  have ⟨initialLate,keepLate⟩ := prelift_pin_origin first 1 late (by decide)
    ((dite_eq_left (by decide : 2<5)).trans carriedLate)
  have lowCrystals (q : Fin 6) : second 2 q = .C ↔ q = 0 ∨ q = late := by
    constructor
    · intro hit
      have prior := stackAppend_crystal_source trace.between 2 q hit
      have ⟨old,kept⟩ := prelift_pin_origin first 1 q (by decide) ((dite_eq_left (by decide : 2<5)).trans prior)
      rcases (line q).mp ((prelift_raw_read first 1 q).symm.trans old) with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (kept deletedFirst).elim
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact anchorSecond
      · exact lateSecond
  have qEarlyUp : pinDeletes first ⟨2,early⟩ := by
    obtain ⟨g,hg,mem⟩ := deletedFirst
    obtain ⟨q,atOne,atTwo⟩ := prelift_broken_bridge first hg mem 1 (Nat.le_refl _) (by decide)
    have hit : first 1 q = .C := (prelift_raw_read first 1 q).symm.trans (prelift_deleted_role ⟨g,hg,atOne⟩)
    rcases (line q).mp hit with rfl | rfl | rfl
    · exact (keepInitial ⟨g,hg,atOne⟩).elim
    · exact ⟨g,hg,atTwo⟩
    · exact (keepLate ⟨g,hg,atOne⟩).elim
  have towerTop : second 3 late = .C := by
    obtain ⟨g,hg,mem⟩ := deletedSecond
    obtain ⟨q,atTwo,atThree⟩ := prelift_broken_bridge second hg mem 2 (Nat.le_refl _) (by decide)
    have hit := (prelift_raw_read second 2 q).symm.trans (prelift_deleted_role ⟨g,hg,atTwo⟩)
    rcases (lowCrystals q).mp hit with rfl | rfl
    · exact (keepAnchor ⟨g,hg,atTwo⟩).elim
    · exact (prelift_raw_read second 3 q).symm.trans (prelift_deleted_role ⟨g,hg,atThree⟩)
  have carryTop := stackAppend_crystal_source trace.between 3 late towerTop
  have ⟨oldTop,keptTop⟩ := prelift_pin_origin first 2 late (by decide)
    ((dite_eq_left (by decide : 3<5)).trans carryTop)
  have firstSpine := prelift_pinInput_spine first rules 0 initial keepInitial
  have lateSpine := prelift_pinInput_spine first rules late initialLate keepLate
  refine ⟨columns,firstSpine,⟨lateSpine.1,lateSpine.2.1,lateSpine.2.2,
    (prelift_input_keeps first 2 late (by decide) keptTop).trans oldTop⟩,
    ⟨prelift_input_deleted first 1 early (by decide) deletedFirst,
      prelift_input_deleted first 2 early (by decide) qEarlyUp⟩,?_,lowCrystals,towerTop⟩
  rw [prelift_pinInput_floor]
  have foot := prelift_rowOne_foot first rules early (prelift_deleted_role deletedFirst)
  exact ite_eq_right (fun h => foot ((prelift_raw_read first 0 early).trans h))


/-- A stable manufacturing root can be aligned at its seam and prelifted in its original orientation. -/
theorem sixFive_prelift_root {old : Skeleton sixFive} (root : SixFiveRoot old)
    (base arrival : Fin 6 → Role) (tower : Fin 6 → Nat) (donors : HasCornerDonors65)
    (arrives : ∀ q, arrival q ≠ .C) (floor : ∀ q, old 0 q ≠ .empty → base q ≠ .empty)
    (towerFoot : ∀ q, 3 ≤ tower q → old 1 q = .C)
    (live : NonemptyGrid spatial (preliftGrid65 old base arrival tower)) :
    SixFiveRoot (preliftGrid65 old base arrival tower) ∧ SpatialMake (preliftGrid65 old base arrival tower) := by
  obtain ⟨k,seam⟩ := sixFiveRoot_stable_seam root
  have inv := root.stableInv
  let u := preliftGrid65 old base arrival tower
  have live' : NonemptyGrid spatial (rotate u k) := by
    obtain ⟨z,q,h⟩ := live
    exact ⟨z,turnCol q k,by change u z (unturnCol (turnCol q k) k) ≠ .empty; rwa [unturn_turn]⟩
  rw [prelift_rotate65] at live'
  have built := prelift_root_at_seam (rotate old k)
    (fun q => base (unturnCol (c := sixFive) q k))
    (fun q => arrival (unturnCol (c := sixFive) q k))
    (fun q => tower (unturnCol (c := sixFive) q k))
    (fun q => inv.2.1 (unturnCol q k)) (stable_rotate65 old k inv.1) seam donors
    (fun q => arrives (unturnCol (c := sixFive) q k)) (fun q => floor (unturnCol (c := sixFive) q k))
    (fun q => towerFoot (unturnCol (c := sixFive) q k)) live'
  have atSeam : SixFiveRoot (rotate u k) := by
    rw [prelift_rotate65]
    exact built.1
  have back := SixFiveRoot.rotate atSeam (sixFive.n - k % sixFive.n)
  rw [rotate_cancel] at back
  exact ⟨back,back.made_and_inv.1⟩

/-- In the no-top-crystal case, the surviving anchor has no crystal above it before the second pin. -/
theorem sixFive_twoTrace_double_slot_anchor_top {r x first second : Skeleton sixFive}
    (trace : SixFiveTwoTrace r x first second) (rules : A first) (rulesSecond : A second) (anchor : x 3 0 = .C)
    (noTop : ∀ q, x 4 q ≠ .C) {early late : Fin 6}
    (deletedFirst : pinDeletes first ⟨1,early⟩) (deletedSecond : pinDeletes second ⟨2,late⟩) :
    second 3 0 ≠ .C := by
  intro top
  obtain ⟨_,_,anchorSecond,finish⟩ := prelift_twoTrace_top_crystal trace 0 anchor
  have anchorSafe := (prelift_pin_origin second 2 0 (by decide)
    ((prelift_raw_read (pin spatial second) 3 0).trans finish)).2
  have geometry := sixFive_twoTrace_double_slot_geometry trace rules anchor deletedFirst deletedSecond
  let input := pinInput spatial first
  have fixed0 := prelift_ground_fixed input 0 (by change pinInput spatial first ⟨0,0⟩ ≠ .empty; rw [geometry.anchor.1]; decide)
  have fixed1 := prelift_above_fixed input 0 0 (by decide) fixed0 geometry.anchor.2.1
  have at0 := (prelift_at_fixed input ⟨0,0⟩ (by decide) fixed0).trans geometry.anchor.1
  have at1 := prelift_at_fixed input ⟨1,0⟩ (by decide) fixed1
  have keptColumns := stackAppend_columnPrefix (sixFive_pin_K_of_A first rules) trace.between
  have ground : Grid.raw .empty second ⟨0,0⟩ = .P :=
    (columnPrefix_keeps keptColumns ⟨0,0⟩ (fun h => Role.noConfusion (h.symm.trans at0))).trans at0
  have baseLive : Grid.raw .empty second ⟨1,0⟩ ≠ .empty := by
    have before : Grid.raw .empty (pin spatial first) ⟨1,0⟩ ≠ .empty := fun h =>
      geometry.anchor.2.1 (at1.symm.trans h)
    exact fun h => before ((columnPrefix_keeps keptColumns ⟨1,0⟩ before).symm.trans h)
  have rawAnchor : Grid.raw .empty second ⟨2,0⟩ = .C := (prelift_raw_read second 2 0).trans anchorSecond
  have rawTop : Grid.raw .empty second ⟨3,0⟩ = .C := (prelift_raw_read second 3 0).trans top
  have notDeleted (z : Nat) (h : z ≤ 3) : ¬ pinDeletes second ⟨z,0⟩ := by
    intro bad
    have rows : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by omega
    rcases rows with rfl | rfl | rfl | rfl
    · exact Role.noConfusion (ground.symm.trans (prelift_deleted_role bad))
    · apply anchorSafe (prelift_deletes_along (show 2 < 5 by decide) ?_ bad)
      have crystal := prelift_deleted_role bad
      simp [fused,connected,rawAnchor,crystal]
    · exact anchorSafe bad
    · apply anchorSafe (prelift_deletes_along (show 2 < 5 by decide) ?_ bad)
      simp [fused,connected,rawAnchor,rawTop]
  let after := pinInput spatial second
  have newFloor : after ⟨0,0⟩ = .P := by
    change pinInput spatial second ⟨0,0⟩ = .P
    rw [prelift_pinInput_floor]
    have cell := (prelift_raw_read second 0 0).symm.trans ground
    rw [cell]; rfl
  have upper (z : Nat) (h : z ≤ 3) : after ⟨z+1,0⟩ = Grid.raw .empty second ⟨z,0⟩ :=
    prelift_input_keeps second z 0 (by omega) (notDeleted z h)
  have f0 := prelift_ground_fixed after 0 (by rw [newFloor]; decide)
  have f1 := prelift_above_fixed after 0 0 (by decide) f0 (by rw [upper 0 (by decide),ground]; decide)
  have f2 := prelift_above_fixed after 1 0 (by decide) f1 (by rw [upper 1 (by decide)]; exact baseLive)
  have f3 := prelift_above_fixed after 2 0 (by decide) f2 (by rw [upper 2 (by decide),rawAnchor]; decide)
  have f4 := prelift_above_fixed after 3 0 (by decide) f3 (by rw [upper 3 (by decide),rawTop]; decide)
  have out := (prelift_at_fixed after ⟨4,0⟩ (by decide) f4).trans ((upper 3 (by decide)).trans rawTop)
  have pref := stackAppend_columnPrefix (sixFive_pin_K_of_A second rulesSecond) trace.after
  exact noTop 0 ((prelift_raw_read x 4 0).symm.trans
    ((columnPrefix_keeps pref ⟨4,0⟩ (fun h => Role.noConfusion (h.symm.trans out))).trans out))

end TMAM

namespace TMAM

/-- Classify both low-deletion slots of a manufactured two-pin tail with no top crystal. -/
theorem sixFive_twoTrace_double_slot {r x first second : Skeleton sixFive}
    (trace : SixFiveTwoTrace r x first second) (root : SixFiveRoot r)
    (anchor : x 3 0 = .C) (noTop : ∀ q, x 4 q ≠ .C)
    (dirtyFirst : SixFiveLowSlot first 1) (dirtySecond : SixFiveLowSlot second 2) :
    ∃ early late, SixFiveDoubleSlotGeometry first second early late ∧ second 3 0 ≠ .C := by
  obtain ⟨early,he⟩ := (sixFive_lowSlot_iff_row first 1 (by decide)).mp dirtyFirst
  obtain ⟨late,hl⟩ := (sixFive_lowSlot_iff_row second 2 (by decide)).mp dirtySecond
  have madeFirst := stackAppend_preserves_spatialMake root.made_and_inv.1 trace.before
  have crystal := (prelift_twoTrace_top_crystal trace 0 anchor).2.1
  have livePin : NonemptyGrid spatial (pin spatial first) := ⟨2,0,by rw [crystal]; decide⟩
  have madePin : SpatialMake (pin spatial first) := MakeWith.unary .pin madeFirst livePin
  have madeSecond := stackAppend_preserves_spatialMake madePin trace.between
  have firstRules := spatialMake_implies_A first madeFirst
  have secondRules := spatialMake_implies_A second madeSecond
  exact ⟨early,late,sixFive_twoTrace_double_slot_geometry trace firstRules anchor he hl,
    sixFive_twoTrace_double_slot_anchor_top trace firstRules secondRules anchor noTop he hl⟩

end TMAM
