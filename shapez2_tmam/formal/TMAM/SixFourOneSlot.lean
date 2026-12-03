import TMAM.SixFourShift

namespace TMAM

noncomputable section

open scoped Classical

private def oneSlotArrival (first second : Skeleton sixFour) (q : Fin 6) : Role :=
  if first 0 q = .empty then second 0 q else .empty

private def oneSlotTower (first : Skeleton sixFour) (q : Fin 6) : Nat :=
  if pinDeletes first ⟨1,q⟩ then 3 else 0

private def pruneRowTwo (x : Skeleton sixFour) (drop : Fin 6 → Bool) : Skeleton sixFour :=
  fun z q => if z.val = 2 ∧ drop q = true then .empty else x z q

private def oneSlotPrelift (first second : Skeleton sixFour) : Skeleton sixFour :=
  pruneRowTwo (preliftGrid first (first 0) (oneSlotArrival first second) (fun _ => false)
    (oneSlotTower first)) (sixFourDropMoving first second)

private theorem oneSlotTower_spec (first : Skeleton sixFour) (q : Fin 6) :
    3 ≤ oneSlotTower first q ↔ pinDeletes first ⟨1,q⟩ := by
  by_cases h : pinDeletes first ⟨1,q⟩ <;> simp [oneSlotTower,h]

private theorem oneSlotArrival_no_crystal {first second : Skeleton sixFour}
    (chain : StackAppend (pin spatial first) second) (rules : A first) (q : Fin 6) :
    oneSlotArrival first second q ≠ .C := by
  by_cases h : first 0 q = .empty
  · simpa only [oneSlotArrival,ite_eq_left h] using (sixFour_first_pin_ground_arrival chain rules q h).1
  · simp [oneSlotArrival,h]

private theorem pinDeletes_eq_of_crystals {a b : Skeleton sixFour}
    (same : ∀ p, Grid.raw .empty a p = .C ↔ Grid.raw .empty b p = .C) (p : Site 6) :
    pinDeletes a p ↔ pinDeletes b p := by
  have occ : ((sites 6 4).filter fun p => Grid.raw .empty a p == .C) =
      ((sites 6 4).filter fun p => Grid.raw .empty b p == .C) := by
    apply List.filter_congr
    intro p _
    exact Bool.eq_iff_iff.mpr (by simpa only [beq_iff_eq] using same p)
  have edges : fused (Grid.raw .empty a) = fused (Grid.raw .empty b) := by
    funext p q
    apply Bool.eq_iff_iff.mpr
    suffices ∀ (raw : Raw 6 Role), fused raw p q = true ↔
        raw p = .C ∧ raw q = .C ∧
          ((p.z == q.z && ringAdjacent p.q q.q) ||
            (p.q == q.q && (p.z + 1 == q.z || q.z + 1 == p.z))) = true by
      rw [this,this,same p,same q]
    intro raw
    by_cases hp : raw p = .C <;> by_cases hq : raw q = .C <;> simp [fused,connected,hp,hq,or_comm]
  unfold pinDeletes pinBroken fusionGroups
  change (sites sixFour.n sixFour.H).filter (fun p => Grid.raw .empty a p == .C) = _ at occ
  rw [occ,edges]

private theorem oneSlotPrelift_deletions {first second : Skeleton sixFour}
    (chain : StackAppend (pin spatial first) second) (rules : A first) (p : Site 6) (low : p.z < 2) :
    pinDeletes (oneSlotPrelift first second) {p with z := p.z+1} ↔ pinDeletes first p := by
  let a := oneSlotPrelift first second
  let b := preliftGrid first (first 0) (oneSlotArrival first second) (fun _ => false) (oneSlotTower first)
  have same (s : Site 6) : Grid.raw .empty a s = .C ↔ Grid.raw .empty b s = .C := by
    obtain ⟨z,q⟩ := s
    by_cases Hz : z < 4
    · have rows : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by omega
      rcases rows with rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · have read : Grid.raw .empty a ⟨2,q⟩ =
            if sixFourDropMoving first second q then .empty else first 1 q := by
          simp only [a,oneSlotPrelift,Grid.raw,show 2 < sixFour.H by decide,dite_true,pruneRowTwo,
            true_and]
          rfl
        have base : Grid.raw .empty b ⟨2,q⟩ = first 1 q := rfl
        rw [read,base]
        cases flag : sixFourDropMoving first second q
        · simp
        · have ordinary := (of_decide_eq_true (p := first 0 q = .empty ∧ first 1 q = .N ∧
            second 0 q ≠ .empty) flag).2.1
          simp [ordinary]
      · rfl
    · simp only [Grid.raw,show ¬ z < sixFour.H from Hz,dite_false]
  exact (pinDeletes_eq_of_crystals same _).trans (sixFour_prelift_preserves_deletions _ _ _
    (oneSlotArrival_no_crystal chain rules) (oneSlotTower_spec first) p low)

private theorem pinInput_upper6 (x : Skeleton sixFour) (z : Nat) (q : Fin 6) :
    pinInput spatial x ⟨z+1,q⟩ =
      if z < 3 ∧ ¬ pinDeletes x ⟨z,q⟩ then Grid.raw .empty x ⟨z,q⟩ else .empty := by
  let hit := (pinBroken sixFour (Grid.raw .empty x)).any (·.contains ⟨z,q⟩)
  have hits : hit = true ↔ pinDeletes x ⟨z,q⟩ := by
    simp only [hit,pinDeletes,List.any_eq_true,List.contains_iff_mem]
  change (if decide (z < 3) && !hit then Grid.raw .empty x ⟨z,q⟩ else .empty) = _
  cases equal : hit
  · have safe : ¬ pinDeletes x ⟨z,q⟩ := fun p => by rw [equal] at hits; exact Bool.noConfusion (hits.mpr p)
    simp [safe]
  · have bad : pinDeletes x ⟨z,q⟩ := hits.mp equal
    simp [bad]

/-- After restoring the floor contacts in advance, the pin input carries the original low band
one row higher and omits the ordinary cells that already supplied those contacts. -/
theorem sixFour_oneSlot_pin_input {first second : Skeleton sixFour}
    (chain : StackAppend (pin spatial first) second) (rules : A first) (q : Fin 6) :
    let v := pinInput spatial (oneSlotPrelift first second)
    let a := pinInput spatial first
    v ⟨0,q⟩ = pinInput spatial second ⟨0,q⟩ ∧
    v ⟨1,q⟩ = second 0 q ∧ v ⟨2,q⟩ = a ⟨1,q⟩ ∧
    v ⟨3,q⟩ = (if sixFourDropMoving first second q then .empty else a ⟨2,q⟩) := by
  let y := oneSlotPrelift first second
  have floor : y 0 q = second 0 q := by
    change (if first 0 q = .empty then oneSlotArrival first second q else Role.P) = second 0 q
    by_cases h : first 0 q = .empty
    · simp only [ite_eq_left h,oneSlotArrival]
    · have needle := pin_ground_pin_of_ground_live first rules q h
      have live : pin spatial first 0 q ≠ .empty := fun gap => Role.noConfusion (needle.symm.trans gap)
      obtain ⟨cut,_,reads,_⟩ := stackAppend_columnPrefix (sixFour_pin_K first rules) chain q
      have low : (0 : Fin 4).val < cut := by
        by_cases inside : (0 : Fin 4).val < cut
        · exact inside
        · exact (live ((reads 0).trans (ite_eq_right inside))).elim
      exact (ite_eq_right h).trans (needle.symm.trans ((reads 0).trans (ite_eq_left low)))
  have oldOne : Grid.raw .empty y ⟨1,q⟩ = Grid.raw .empty first ⟨0,q⟩ := rfl
  have oldTwo : Grid.raw .empty y ⟨2,q⟩ =
      if sixFourDropMoving first second q then .empty else Grid.raw .empty first ⟨1,q⟩ := by
    simp only [y,oneSlotPrelift,Grid.raw,show 2 < sixFour.H by decide,dite_true,pruneRowTwo,
      true_and]
    rfl
  have groundSafe : ¬ pinDeletes y ⟨0,q⟩ := by
    intro deleted
    obtain ⟨g,hg,hp⟩ := deleted
    have fusion := (List.mem_filter.mp hg).1
    have crystal := fusionGroups_sites_crystal _ _ fusion hp
    exact (oneSlotArrival_no_crystal chain rules q) (by
      by_cases h : first 0 q = .empty
      · change (if first 0 q = .empty then oneSlotArrival first second q else Role.P) = .C at crystal
        simpa only [ite_eq_left h] using crystal
      · change (if first 0 q = .empty then oneSlotArrival first second q else Role.P) = .C at crystal
        simp [h] at crystal)
  refine ⟨?_,?_,?_,?_⟩
  · change (if y 0 q != .empty then Role.P else .empty) =
      (if second 0 q != .empty then Role.P else .empty)
    rw [floor]
  · rw [pinInput_upper6,ite_eq_left ⟨by decide,groundSafe⟩]
    exact floor
  · rw [pinInput_upper6 y 1,pinInput_upper6 first 0,oldOne]
    rw [show pinDeletes y ⟨1,q⟩ ↔ pinDeletes first ⟨0,q⟩ from
      oneSlotPrelift_deletions chain rules ⟨0,q⟩ (by change 0 < 2; decide)]
    simp
  · rw [pinInput_upper6 y 2,pinInput_upper6 first 1,oldTwo]
    rw [show pinDeletes y ⟨2,q⟩ ↔ pinDeletes first ⟨1,q⟩ from
      oneSlotPrelift_deletions chain rules ⟨1,q⟩ (by change 1 < 2; decide)]
    cases sixFourDropMoving first second q <;> simp

private theorem low_pin_or_crystal_foot {x : Skeleton sixFour} (rules : A x) (q : Fin 6)
    (role : x 1 q = .P ∨ x 1 q = .C) : x 0 q ≠ .empty := by
  have col := (admissible_iff_column_rules x).mp rules
  rcases role with pin | crystal
  · exact (supportedPins_iff _ _).mp col.1 0 (by decide) q pin (by decide)
  · intro blank
    obtain ⟨z,lower,ordinary,_⟩ := col.2.2.1 1 (by decide) q crystal (by decide) blank
    have atZero : z = 0 := by omega
    subst z
    exact Role.noConfusion (blank.symm.trans ordinary)

private theorem row_four_live {a : Raw 6 Role} {p : Site 6} (room : p.z < 4)
    (nonempty : a p ≠ .empty) : p ∈ occupied a 4 :=
  (occupied_iff _ _ _).mpr ⟨room,nonempty⟩

private theorem ground_fixed4 {a : Raw 6 Role} {q : Fin 6} (live : a ⟨0,q⟩ ≠ .empty) :
    (⟨0,q⟩ : Site 6) ∈ (stationaryGroups (adhesionGroups a 4)).flatten := by
  obtain ⟨g,hg,hp⟩ := adhesionGroups_cover a 4
    (row_four_live (p := ⟨0,q⟩) (by change 0 < 4; decide) live)
  exact List.mem_flatten.mpr ⟨g,stationaryGroups_ground _ hg (List.any_eq_true.mpr ⟨_,hp,rfl⟩),hp⟩

private theorem low_fixed4_pair {a : Raw 6 Role} {p : Site 6}
    (mem : p ∈ (stationaryGroups (adhesionGroups a 4)).flatten) : (p,p) ∈ settlement a 4 [] := by
  obtain ⟨g,hg,hp⟩ := List.mem_flatten.mp mem
  exact settlement_keeps_fixed a 4 [] hg hp

private theorem old_input_live_lower {first : Skeleton sixFour} {z : Nat} {q : Fin 6}
    (live : pinInput spatial first ⟨z+1,q⟩ ≠ .empty) : Grid.raw .empty first ⟨z,q⟩ ≠ .empty := by
  rw [pinInput_upper6] at live
  split at live
  · exact live
  · exact (live rfl).elim

private theorem old_input_keeps_crystal_foot {first : Skeleton sixFour} (rules : A first)
    (q : Fin 6) (hit : pinInput spatial first ⟨2,q⟩ = .C) : pinInput spatial first ⟨1,q⟩ ≠ .empty := by
  rw [pinInput_upper6 first 1] at hit
  split at hit
  next safe =>
    have foot := low_pin_or_crystal_foot rules q (Or.inr hit)
    rw [pinInput_upper6 first 0]
    have intact : ¬ pinDeletes first ⟨0,q⟩ := by
      rintro ⟨g,hg,hp⟩
      have fusion := (List.mem_filter.mp hg).1
      have bottom := fusionGroups_sites_crystal _ _ fusion hp
      have edge : fused (Grid.raw .empty first) ⟨1,q⟩ ⟨0,q⟩ = true := by simp [fused,connected,bottom,hit]
      exact safe.2 ⟨g,hg,fusionGroups_closed_at_edge _ _ fusion hp (by change 1 < 4; decide) edge⟩
    rw [ite_eq_left ⟨by decide,intact⟩]
    exact foot
  next => exact Role.noConfusion hit

private theorem old_input_low_fixed {first : Skeleton sixFour} {p : Site 6}
    (live : p ∈ occupied (pinInput spatial first) 4) (low : p.z < 2) :
    p ∈ (stationaryGroups (adhesionGroups (pinInput spatial first) 4)).flatten := by
  obtain ⟨z,q⟩ := p
  have role := ((occupied_iff _ _ _).mp live).2
  have rows : z = 0 ∨ z = 1 := by change z < 2 at low; omega
  rcases rows with rfl | rfl
  · exact ground_fixed4 role
  · have original : first 0 q ≠ .empty := old_input_live_lower (z := 0) role
    have floor : pinInput spatial first ⟨0,q⟩ ≠ .empty := by
      change (if first 0 q != .empty then Role.P else .empty) ≠ .empty
      simp [original]
    exact stationary_cell_above _ _ 0 q (ground_fixed4 floor) live

private theorem second_ground_of_first_pin {first second : Skeleton sixFour} {q : Fin 6}
    (chain : StackAppend (pin spatial first) second) (rules : A first)
    (live : pin spatial first 0 q ≠ .empty) : second 0 q = pin spatial first 0 q := by
  obtain ⟨k,_,reads,_⟩ := stackAppend_columnPrefix (sixFour_pin_K first rules) chain q
  by_cases h : (0 : Fin 4).val < k
  · exact ((reads 0).trans (ite_eq_left h)).symm
  · exact (live ((reads 0).trans (ite_eq_right h))).elim

private theorem prelift_input_low_fixed {first second : Skeleton sixFour}
    (chain : StackAppend (pin spatial first) second) (rules : A first) {p : Site 6}
    (live : p ∈ occupied (pinInput spatial (oneSlotPrelift first second)) 4) (low : p.z < 3) :
    p ∈ (stationaryGroups (adhesionGroups (pinInput spatial (oneSlotPrelift first second)) 4)).flatten := by
  let b := pinInput spatial (oneSlotPrelift first second)
  obtain ⟨z,q⟩ := p
  have role : b ⟨z,q⟩ ≠ .empty := ((occupied_iff _ _ _).mp live).2
  obtain ⟨floor,base,band,_⟩ := sixFour_oneSlot_pin_input chain rules q
  change b ⟨1,q⟩ = second 0 q at base
  have baseFixed (nonempty : b ⟨1,q⟩ ≠ .empty) :
      (⟨1,q⟩ : Site 6) ∈ (stationaryGroups (adhesionGroups b 4)).flatten := by
    have atGround : b ⟨0,q⟩ ≠ .empty := by
      change b ⟨0,q⟩ = _ at floor
      rw [floor]
      change (if second 0 q != .empty then Role.P else .empty) ≠ .empty
      have material : second 0 q ≠ .empty := base ▸ nonempty
      simp [material]
    exact stationary_cell_above b 4 0 q (ground_fixed4 atGround)
      (row_four_live (p := ⟨1,q⟩) (by change 1 < 4; decide) nonempty)
  have rows : z = 0 ∨ z = 1 ∨ z = 2 := by change z < 3 at low; omega
  rcases rows with rfl | rfl | rfl
  · exact ground_fixed4 role
  · exact baseFixed role
  · have original : first 0 q ≠ .empty := old_input_live_lower (z := 0) (band ▸ role)
    have needle : pin spatial first 0 q = .P := pin_ground_pin_of_ground_live first rules q original
    have kept := second_ground_of_first_pin chain rules (fun h => Role.noConfusion (needle.symm.trans h))
    exact stationary_cell_above b 4 1 q (baseFixed (by rw [base,kept,needle]; decide)) live

/-- A retained row-two source cannot use the floor contact that has been supplied in advance. -/
theorem sixFour_oneSlot_retained_positive {first second : Skeleton sixFour}
    (chain : StackAppend (pin spatial first) second) (rules : A first) {q : Fin 6} {d : Site 6}
    (kept : sixFourDropMoving first second q = false)
    (placed : (d,⟨2,q⟩) ∈ settlement (pinInput spatial first) 4 []) : 0 < d.z := by
  let a := pinInput spatial first
  by_cases pos : 0 < d.z
  · exact pos
  have dRow : d.z = 0 := by omega
  have dCol : d.q = q := settlement_column a 4 [] placed
  have dest : d = ⟨0,q⟩ := by cases d; rw [Site.mk.injEq]; exact ⟨dRow,dCol⟩
  have onFloor : (⟨0,q⟩,⟨2,q⟩) ∈ settlement a 4 [] := dest ▸ placed
  have gap : first 0 q = .empty := by
    by_cases blank : first 0 q = .empty
    · exact blank
    · have floor : a ⟨0,q⟩ ≠ .empty := by
        change (if first 0 q != .empty then Role.P else .empty) ≠ .empty
        simp [blank]
      have same := settlement_unique_origin a 4 [] onFloor (low_fixed4_pair (ground_fixed4 floor))
      exact ((by decide : (2 : Nat) ≠ 0) (congrArg Site.z same)).elim
  have origin := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source a 4 onFloor)).2
  have live : first 1 q ≠ .empty := old_input_live_lower (z := 1) origin
  have ordinary : first 1 q = .N := by
    cases h : first 1 q
    · exact (live h).elim
    · rfl
    · exact (low_pin_or_crystal_foot rules q (Or.inr h) gap).elim
    · exact (low_pin_or_crystal_foot rules q (Or.inl h) gap).elim
  have land := (collapse_read_origin sixFour a 4 onFloor (by change 0 < 4; decide)).1
  have used : pin spatial first 0 q ≠ .empty := ((occupied_iff _ _ _).mp land).2
  have arrives : second 0 q ≠ .empty := fun h => used ((second_ground_of_first_pin chain rules used).symm ▸ h)
  have marked : sixFourDropMoving first second q = true := decide_eq_true ⟨gap,ordinary,arrives⟩
  rw [kept] at marked
  exact Bool.noConfusion marked


private theorem top_row_kept_closed {first second : Skeleton sixFour}
    (chain : StackAppend (pin spatial first) second) (rules : A first) {q w : Fin 6}
    (kept : sixFourDropMoving first second q = false)
    (edge : connected (pinInput spatial first) ⟨2,q⟩ ⟨2,w⟩ = true) :
    sixFourDropMoving first second w = false := by
  let a := pinInput spatial first
  cases marked : sixFourDropMoving first second w
  · rfl
  · obtain ⟨gap,ordinary,arrives⟩ := of_decide_eq_true
      (p := first 0 w = .empty ∧ first 1 w = .N ∧ second 0 w ≠ .empty) marked
    have oldRole : Grid.raw .empty first ⟨1,w⟩ = .N := ordinary
    have read : a ⟨2,w⟩ = .N := by
      change pinInput spatial first ⟨1+1,w⟩ = .N
      rw [pinInput_upper6,oldRole]
      refine ite_eq_left ⟨by decide,?_⟩
      rintro ⟨g,hg,hp⟩
      have crystal := fusionGroups_sites_crystal _ _ (List.mem_filter.mp hg).1 hp
      exact Role.noConfusion (oldRole.symm.trans crystal)
    have bond : (a ⟨2,q⟩ != .empty && a ⟨2,q⟩ != .P && ringAdjacent q w) = true := by
      change connected a ⟨2,q⟩ ⟨2,w⟩ = true at edge
      simpa [connected,read] using edge
    have near := (Bool.and_eq_true_iff.mp bond).2
    have atQ : a ⟨2,q⟩ = .N ∨ a ⟨2,q⟩ = .C := by
      cases value : a ⟨2,q⟩
      · simp [value] at bond
      · exact Or.inl rfl
      · exact Or.inr rfl
      · simp [value] at bond
    rcases atQ with normal | crystal
    · have normalOld : first 1 q = .N := by
        change pinInput spatial first ⟨1+1,q⟩ = .N at normal
        rw [pinInput_upper6] at normal
        split at normal
        · exact normal
        · exact Role.noConfusion normal
      have near' : ringAdjacent w q = true := by simpa only [ringAdjacent,Bool.or_comm] using near
      have both := sixFour_dropMoving_horizontal chain rules marked near' normalOld
      rw [kept] at both
      exact Bool.noConfusion both
    · have fromMark := (sixFour_first_pin_ground_arrival chain rules w gap).2 arrives ordinary
      have landed : SixFourRowLanding a ⟨2,w⟩ 0 :=
        sixFour_row_landing fromMark (by change 0 < 2; decide) (fun _ => old_input_low_fixed) (old_input_keeps_crystal_foot rules)
      have liveQ : (⟨2,q⟩ : Site 6) ∈ occupied a 4 :=
        row_four_live (by change 2 < 4; decide) (fun h => Role.noConfusion (crystal.symm.trans h))
      have liveW := settlement_preserves_occupied_source a 4 fromMark
      have memberQ : (⟨2,q⟩ : Site 6) ∈ occupiedRow a 4 2 := List.mem_filter.mpr ⟨liveQ,rfl⟩
      have memberW : (⟨2,w⟩ : Site 6) ∈ occupiedRow a 4 2 := List.mem_filter.mpr ⟨liveW,rfl⟩
      have path : ConnectedIn (occupiedRow a 4 2) (connected a) ⟨2,w⟩ ⟨2,q⟩ :=
        .step memberW (connected_symmetric a _ _ ▸ edge) (.seed memberQ (by simp))
      have impossible := landed.1 _ path 1 (by change 1 < 2; decide) (old_input_keeps_crystal_foot rules q crystal)
      exact (Nat.not_lt_zero _ impossible).elim

/-- The replay pin lands every retained row-two source exactly one row higher than the first pin. -/
theorem sixFour_oneSlot_shift_landing {first second : Skeleton sixFour}
    (chain : StackAppend (pin spatial first) second) (rules : A first) {q : Fin 6} {d e : Site 6}
    (kept : sixFourDropMoving first second q = false)
    (before : (d,⟨2,q⟩) ∈ settlement (pinInput spatial first) 4 [])
    (after : (e,⟨3,q⟩) ∈ settlement (pinInput spatial (oneSlotPrelift first second)) 4 []) :
    e = {d with z := d.z + 1} := by
  let a := pinInput spatial first
  let b := pinInput spatial (oneSlotPrelift first second)
  have reads (w : Fin 6) : b ⟨0,w⟩ = pinInput spatial second ⟨0,w⟩ ∧ b ⟨1,w⟩ = second 0 w ∧
      b ⟨2,w⟩ = a ⟨1,w⟩ ∧ b ⟨3,w⟩ = (if sixFourDropMoving first second w then .empty else a ⟨2,w⟩) :=
    sixFour_oneSlot_pin_input chain rules w
  have copy (w : Fin 6) : b ⟨3,w⟩ = if !sixFourDropMoving first second w then a ⟨2,w⟩ else .empty := by
    cases flag : sixFourDropMoving first second w <;> simpa [flag] using (reads w).2.2.2
  have closed (u w : Fin 6) (inBand : (!sixFourDropMoving first second u) = true)
      (bond : connected a ⟨2,u⟩ ⟨2,w⟩ = true) : (!sixFourDropMoving first second w) = true := by
    have stay : sixFourDropMoving first second u = false := by
      cases flag : sixFourDropMoving first second u <;> simp [flag] at inBand ⊢
    rw [top_row_kept_closed chain rules stay bond]
    rfl
  have paths (w : Fin 6) := sixFour_shift_top_paths copy closed q w (by rw [kept]; rfl)
  have positive := sixFour_oneSlot_retained_positive chain rules kept before
  refine sixFour_shift_top_landing (a := a) (b := b) before after positive (fun _ => old_input_low_fixed)
    (fun _ => prelift_input_low_fixed chain rules) (old_input_keeps_crystal_foot rules) ?_ paths ?_
  · intro w crystal
    change b ⟨3,w⟩ = .C at crystal
    change b ⟨2,w⟩ ≠ .empty
    have atTop := (reads w).2.2.2
    have input : a ⟨2,w⟩ = .C := by
      rw [atTop] at crystal
      split at crystal
      · exact Role.noConfusion crystal
      · exact crystal
    exact (reads w).2.2.1 ▸ old_input_keeps_crystal_foot rules w input
  · intro w path z low
    have rows : z = 0 ∨ z = 1 := by omega
    rcases rows with rfl | rfl
    · have live : a ⟨2,w⟩ ≠ .empty := ((occupied_iff _ _ _).mp (List.mem_filter.mp (reaches_domain
        (connectedIn_symm (fun u v bond => connected_symmetric a u v ▸ bond) path))).1).2
      have stays : sixFourDropMoving first second w = false := by
        have path' := (paths w).mp path
        have live' := ((occupied_iff _ _ _).mp (List.mem_filter.mp (reaches_domain
          (connectedIn_symm (fun u v bond => connected_symmetric b u v ▸ bond) path'))).1).2
        cases h : sixFourDropMoving first second w
        · rfl
        · exact (live' (((reads w).2.2.2).trans (ite_eq_left h))).elim
      have ground : a ⟨0,w⟩ = (if first 0 w != .empty then .P else .empty) := rfl
      change b ⟨1,w⟩ ≠ .empty ↔ a ⟨0,w⟩ ≠ .empty
      rw [(reads w).2.1,ground]
      by_cases foot : first 0 w = .empty
      · have oldLive : first 1 w ≠ .empty := old_input_live_lower (z := 1) live
        have normal : first 1 w = .N := by
          cases h : first 1 w
          · exact (oldLive h).elim
          · rfl
          · exact (low_pin_or_crystal_foot rules w (Or.inr h) foot).elim
          · exact (low_pin_or_crystal_foot rules w (Or.inl h) foot).elim
        have noArrival : second 0 w = .empty := by
          by_cases h : second 0 w = .empty
          · exact h
          · have mark : sixFourDropMoving first second w = true := decide_eq_true ⟨foot,normal,h⟩
            rw [stays] at mark
            exact Bool.noConfusion mark
        simp [foot,noArrival]
      · have needle := pin_ground_pin_of_ground_live first rules w foot
        have present : pin spatial first 0 w ≠ .empty := fun h => Role.noConfusion (needle.symm.trans h)
        have keptFloor := second_ground_of_first_pin chain rules present
        simpa [foot,keptFloor] using present
    · change b ⟨2,w⟩ ≠ .empty ↔ a ⟨1,w⟩ ≠ .empty
      rw [(reads w).2.2.1]


private def lowerPinSettlement (first : Skeleton sixFour) : Skeleton sixFour :=
  let raw := pinInput spatial first
  fun z q => select .empty raw ((settlement raw 4 []).filter (fun entry => entry.2.z ≤ 2)) ⟨z.val,q⟩

private theorem lowerPinSettlement_read {first : Skeleton sixFour} {z : Fin 4} {q : Fin 6}
    {s : Site 6} (mem : (⟨z.val,q⟩,s) ∈ settlement (pinInput spatial first) 4 [])
    (low : s.z ≤ 2) : lowerPinSettlement first z q = pinInput spatial first s := by
  let raw := pinInput spatial first
  have kept : (⟨z.val,q⟩,s) ∈ (settlement raw 4 []).filter (fun entry => entry.2.z ≤ 2) :=
    List.mem_filter.mpr ⟨mem,decide_eq_true low⟩
  unfold lowerPinSettlement select
  split
  · rename_i missing
    exact ((List.find?_eq_none.mp missing) _ kept (by simp)).elim
  · rename_i found hit
    have onDest : found.1 = (⟨z.val,q⟩ : Site 6) := by simpa using List.find?_some hit
    have placed : (⟨z.val,q⟩,found.2) ∈ settlement raw 4 [] := by
      rw [← onDest]
      exact (List.mem_filter.mp (List.mem_of_find?_eq_some hit)).1
    rw [settlement_unique_origin raw 4 [] placed mem]

private theorem top_input_origin {a : Raw 6 Role} {s : Site 6}
    (inside : s.z < 4) (positive : 0 < s.z) (present : a s ≠ .empty)
    (lowFixed : ∀ t ∈ occupied a 4, t.z < s.z → t ∈ (stationaryGroups (adhesionGroups a 4)).flatten)
    (foot : a s = .C → a ⟨s.z-1,s.q⟩ ≠ .empty) :
    ∃ d, (d,s) ∈ settlement a 4 [] := by
  have live := row_four_live inside present
  by_cases h : a s = .C
  · have lower : (⟨s.z-1,s.q⟩ : Site 6) ∈ occupied a 4 :=
      row_four_live (by change s.z-1 < 4; omega) (foot h)
    have fixed := lowFixed _ lower (by change s.z-1 < s.z; omega)
    have rowEq : s.z - 1 + 1 = s.z := by omega
    have above : (⟨s.z-1+1,s.q⟩ : Site 6) = s := by
      cases s
      rw [Site.mk.injEq]
      exact ⟨rowEq,rfl⟩
    exact ⟨s,low_fixed4_pair (above ▸ stationary_cell_above a 4 _ _ fixed (above.symm ▸ live))⟩
  · exact settlement_noncrystal_origin a 4 [] live h fun _ g => (List.not_mem_nil g).elim

private theorem oneSlot_eq_of_reads {a b : Role} (ab : a ≠ .empty → a = b) (ba : b ≠ .empty → a = b) :
    a = b := by
  by_cases h : a = .empty
  · by_cases g : b = .empty
    · exact h.trans g.symm
    · exact ba g
  · exact ab h

/-- Replay settlement is the raised settlement of low sources. Higher original sources that fall
into this band are reserved for the later ordinary appends. -/
theorem sixFour_oneSlot_pin_settlement {first second : Skeleton sixFour}
    (chain : StackAppend (pin spatial first) second) (rules : A first) :
    pin spatial (oneSlotPrelift first second) =
      raiseWithFloor (lowerPinSettlement first) (fun q => pinInput spatial second ⟨0,q⟩) (second 0) := by
  let a := pinInput spatial first
  let b := pinInput spatial (oneSlotPrelift first second)
  let Bout := Grid.raw .empty (pin spatial (oneSlotPrelift first second))
  have rows (q : Fin 6) : b ⟨0,q⟩ = pinInput spatial second ⟨0,q⟩ ∧ b ⟨1,q⟩ = second 0 q ∧
      b ⟨2,q⟩ = a ⟨1,q⟩ ∧ b ⟨3,q⟩ = (if sixFourDropMoving first second q then .empty else a ⟨2,q⟩) :=
    sixFour_oneSlot_pin_input chain rules q
  have crystalNew (q : Fin 6) (crystal : b ⟨3,q⟩ = .C) : b ⟨2,q⟩ ≠ .empty := by
    rw [(rows q).2.2.1]
    apply old_input_keeps_crystal_foot rules q
    rw [(rows q).2.2.2] at crystal
    split at crystal
    · exact Role.noConfusion crystal
    · exact crystal
  have fromOld (q : Fin 6) (live : a ⟨2,q⟩ ≠ .empty) : ∃ d, (d,⟨2,q⟩) ∈ settlement a 4 [] := by
    apply top_input_origin (by change 2 < 4; decide) (by change 0 < 2; decide) live
    · exact fun _ => old_input_low_fixed
    · exact old_input_keeps_crystal_foot rules q
  have fromNew (q : Fin 6) (live : b ⟨3,q⟩ ≠ .empty) : ∃ d, (d,⟨3,q⟩) ∈ settlement b 4 [] := by
    apply top_input_origin (by change 3 < 4; decide) (by change 0 < 3; decide) live
    · exact fun _ => prelift_input_low_fixed chain rules
    · exact crystalNew q
  have back {e : Site 6} (q : Fin 6) (pair : (e,⟨3,q⟩) ∈ settlement b 4 []) :
      ∃ d, (d,⟨2,q⟩) ∈ settlement a 4 [] ∧ e = {d with z := d.z+1} ∧ b ⟨3,q⟩ = a ⟨2,q⟩ := by
    have live := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source b 4 pair)).2
    have kept : sixFourDropMoving first second q = false := by
      cases flag : sixFourDropMoving first second q
      · rfl
      · exact (live ((rows q).2.2.2.trans (ite_eq_left flag))).elim
    have value := (rows q).2.2.2.trans (ite_eq_right (by simp [kept]))
    obtain ⟨d,old⟩ := fromOld q (value ▸ live)
    exact ⟨d,old,sixFour_oneSlot_shift_landing chain rules kept old pair,value⟩
  have lowRead (z : Fin 4) (q : Fin 6) (low : z.val < 2) : Bout ⟨z.val,q⟩ = b ⟨z.val,q⟩ := by
    apply oneSlot_eq_of_reads
    · intro live
      obtain ⟨s,pair⟩ := collapse_has_origin sixFour b 4 (row_four_live z.isLt live)
      have src := settlement_preserves_occupied_source b 4 pair
      have cap := ((occupied_iff _ _ _).mp src).1
      by_cases under : s.z < 3
      · have stayed := settlement_unique_destination b 4 [] pair
          (low_fixed4_pair (prelift_input_low_fixed chain rules src under))
        exact stayed.symm ▸ (collapse_read_origin sixFour b 4 pair z.isLt).2
      · have atThree : s.z = 3 := by omega
        have eq : s = ⟨3,s.q⟩ := by cases s; rw [Site.mk.injEq]; exact ⟨atThree,rfl⟩
        rw [eq] at pair
        obtain ⟨d,hd,he,_⟩ := back s.q pair
        have pos : 0 < d.z := by
          have nz := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source b 4 pair)).2
          have drop : sixFourDropMoving first second s.q = false := by
            cases flag : sixFourDropMoving first second s.q
            · rfl
            · exact (nz ((rows s.q).2.2.2.trans (ite_eq_left flag))).elim
          exact sixFour_oneSlot_retained_positive chain rules drop hd
        have level := congrArg Site.z he
        change z.val = d.z + 1 at level
        omega
    · intro live
      exact (collapse_read_origin sixFour b 4
        (low_fixed4_pair (prelift_input_low_fixed chain rules (row_four_live z.isLt live) (by change z.val < 3; omega))) z.isLt).2
  have upperRead (i : Nat) (fit : i + 2 < 4) (q : Fin 6) :
      Bout ⟨i+2,q⟩ = lowerPinSettlement first ⟨i+1,Nat.lt_trans (Nat.lt_succ_self _) fit⟩ q := by
    let z : Fin 4 := ⟨i+2,fit⟩
    let low : Fin 4 := ⟨i+1,Nat.lt_trans (Nat.lt_succ_self _) fit⟩
    have high : 2 ≤ z.val := by change 2 ≤ i+2; omega
    let d : Site 6 := ⟨low.val,q⟩
    let e : Site 6 := ⟨z.val,q⟩
    have asMove : ({d with z := d.z+1} : Site 6) = e := by
      rw [Site.mk.injEq]
      exact ⟨by change z.val-1+1 = z.val; omega,rfl⟩
    change Bout e = lowerPinSettlement first low q
    apply oneSlot_eq_of_reads
    · intro live
      obtain ⟨s,pair⟩ := collapse_has_origin sixFour b 4 (row_four_live z.isLt live)
      have src := settlement_preserves_occupied_source b 4 pair
      have cap := ((occupied_iff _ _ _).mp src).1
      have sRow : s.z = 2 ∨ s.z = 3 := by
        have lower : e.z ≤ s.z := settlement_nonascending b 4 [] pair
        change z.val ≤ s.z at lower
        omega
      have sCol : s.q = q := (settlement_column b 4 [] pair).symm
      have value := (collapse_read_origin sixFour b 4 pair z.isLt).2
      rcases sRow with row | row
      · have eq : s = ⟨2,q⟩ := by cases s; rw [Site.mk.injEq]; exact ⟨row,sCol⟩
        have stays := settlement_unique_destination b 4 [] pair
          (low_fixed4_pair (prelift_input_low_fixed chain rules src (by omega)))
        have zTwo : z.val = 2 := (congrArg Site.z stays).trans row
        have dOne : d = ⟨1,q⟩ := by
          rw [Site.mk.injEq]
          exact ⟨by change z.val-1 = 1; omega,rfl⟩
        have lowLive : a ⟨1,q⟩ ≠ .empty := by
          have rawLive := ((occupied_iff _ _ _).mp src).2
          rwa [eq,(rows q).2.2.1] at rawLive
        have old := low_fixed4_pair (old_input_low_fixed (first := first)
          (row_four_live (p := ⟨1,q⟩) (by change 1 < 4; decide) lowLive) (by change 1 < 2; decide))
        have pairOld : (d,⟨1,q⟩) ∈ settlement a 4 [] := by rw [dOne]; exact old
        have same := lowerPinSettlement_read (z := low) (q := q) pairOld (by change 1 ≤ 2; decide)
        exact (value.trans (congrArg b eq)).trans ((rows q).2.2.1.trans same.symm)
      · have eq : s = ⟨3,q⟩ := by cases s; rw [Site.mk.injEq]; exact ⟨row,sCol⟩
        rw [eq] at pair
        obtain ⟨origin,old,lands,reads⟩ := back q pair
        have atD : origin = d := by
          have sameZ := congrArg Site.z lands
          have sameQ := settlement_column a 4 [] old
          change z.val = origin.z + 1 at sameZ
          have level : origin.z = z.val - 1 := by omega
          cases origin
          rw [Site.mk.injEq]
          exact ⟨level,sameQ⟩
        rw [atD] at old
        have saved := lowerPinSettlement_read (z := low) (q := q) old (by change 2 ≤ 2; decide)
        exact (value.trans (congrArg b eq)).trans (reads.trans saved.symm)
    · intro live
      obtain ⟨s,member,reads⟩ := select_origin _ _ _ live
      have pair : (d,s) ∈ settlement a 4 [] := (List.mem_filter.mp member).1
      have cap : s.z ≤ 2 := of_decide_eq_true (List.mem_filter.mp member).2
      change lowerPinSettlement first low q = a s at reads
      have lowSrc : d.z ≤ s.z := settlement_nonascending a 4 [] pair
      have dPositive : 0 < d.z := by change 0 < z.val-1; omega
      have srcCol : s.q = q := (settlement_column a 4 [] pair).symm
      have srcRow : s.z = 1 ∨ s.z = 2 := by omega
      have srcLive := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source a 4 pair)).2
      rcases srcRow with one | two
      · have eq : s = ⟨1,q⟩ := by cases s; rw [Site.mk.injEq]; exact ⟨one,srcCol⟩
        have stayed := settlement_unique_destination a 4 [] pair
          (low_fixed4_pair (old_input_low_fixed (settlement_preserves_occupied_source a 4 pair) (by omega)))
        have eTwo : e = ⟨2,q⟩ := by
          rw [← asMove,stayed,eq]
        have material : b ⟨2,q⟩ ≠ .empty := fun blank => srcLive
          ((congrArg a eq).trans ((rows q).2.2.1.symm.trans blank))
        have placed := low_fixed4_pair (prelift_input_low_fixed chain rules
          (row_four_live (p := ⟨2,q⟩) (by change 2 < 4; decide) material) (by change 2 < 3; decide))
        rw [eTwo,reads,eq]
        exact (collapse_read_origin sixFour b 4 placed (by change 2 < 4; decide)).2.trans (rows q).2.2.1
      · have eq : s = ⟨2,q⟩ := by cases s; rw [Site.mk.injEq]; exact ⟨two,srcCol⟩
        rw [eq] at pair reads srcLive
        have kept : sixFourDropMoving first second q = false := by
          cases flag : sixFourDropMoving first second q
          · rfl
          · obtain ⟨gap,normal,arrives⟩ := of_decide_eq_true
              (p := first 0 q = .empty ∧ first 1 q = .N ∧ second 0 q ≠ .empty) flag
            have atFloor := (sixFour_first_pin_ground_arrival chain rules q gap).2 arrives normal
            have equal := congrArg Site.z (settlement_unique_destination a 4 [] pair atFloor)
            change d.z = 0 at equal
            omega
        have value := (rows q).2.2.2.trans (ite_eq_right (by simp [kept]))
        obtain ⟨v,land⟩ := fromNew q (value.symm ▸ srcLive)
        have same := (sixFour_oneSlot_shift_landing chain rules kept pair land).trans asMove
        rw [same] at land
        exact ((collapse_read_origin sixFour b 4 land z.isLt).2.trans value).trans reads.symm
  funext z q
  obtain ⟨i,fit⟩ := z
  have read : Bout ⟨i,q⟩ = pin spatial (oneSlotPrelift first second) ⟨i,fit⟩ q := dite_eq_left fit
  refine read.symm.trans ?_
  unfold raiseWithFloor
  match i with
  | 0 => exact (lowRead 0 q (by decide)).trans (rows q).1
  | 1 => exact (lowRead 1 q (by decide)).trans (rows q).2.1
  | i + 2 => exact upperRead i fit q


private theorem columnPrefix_of_oneSlot_arrivals {D T : Skeleton sixFour}
    (keeps : ∀ z q, D z q ≠ .empty → T z q = D z q)
    (crystals : ∀ z q, T z q = .C → D z q ≠ .empty)
    (above : ∀ z w q, D z q = .empty → T z q ≠ .empty → D w q ≠ .empty → w.val < z.val) :
    ColumnPrefix D T := by
  intro q
  let rows := (List.finRange 4).filter (fun z => D z q != .empty)
  have inRows (z : Fin 4) (live : D z q ≠ .empty) : z.val ∈ rows.map Fin.val :=
    List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨by simp,by simpa using live⟩,rfl⟩
  cases highest : (rows.map Fin.val).max? with
  | none =>
    have empty (z : Fin 4) : D z q = .empty := by
      by_cases live : D z q = .empty
      · exact live
      · have mem := inRows z live
        rw [List.max?_eq_none_iff.mp highest] at mem
        exact (List.not_mem_nil mem).elim
    exact ⟨0,Nat.zero_le _,fun z => by simp [empty z],fun z role => (crystals z q role (empty z)).elim⟩
  | some top =>
    obtain ⟨w,member,eq⟩ := List.mem_map.mp (List.max?_eq_some_iff.mp highest).1
    have wLive : D w q ≠ .empty := by simpa using (List.mem_filter.mp member).2
    have bound (z : Fin 4) (live : D z q ≠ .empty) : z.val ≤ top :=
      (List.max?_eq_some_iff.mp highest).2 _ (inRows z live)
    refine ⟨top + 1,by rw [← eq]; exact w.isLt,?_,fun z role => Nat.lt_succ_of_le (bound z (crystals z q role))⟩
    intro z
    by_cases live : D z q = .empty
    · by_cases low : z.val < top + 1
      · have empty : T z q = .empty := by
          by_cases material : T z q = .empty
          · exact material
          · have := above z w q live material wLive
            omega
        simp [live,low,empty]
      · simp [live,low]
    · simp [Nat.lt_succ_of_le (bound z live),keeps z q live]

private theorem low_pin_settlement_append (first : Skeleton sixFour) :
    AppendableDelta (lowerPinSettlement first) (prefixGrid (pin spatial first) (fun _ => 3)) := by
  let a := pinInput spatial first
  let D := lowerPinSettlement first
  let T := prefixGrid (pin spatial first) (fun _ => 3)
  let rawOut := Grid.raw .empty (pin spatial first)
  let view := deltaRaw D T
  have fromD (z : Fin 4) (q : Fin 6) (live : D z q ≠ .empty) :
      ∃ s, (⟨z.val,q⟩,s) ∈ settlement a 4 [] ∧ s.z ≤ 2 ∧ D z q = a s := by
    obtain ⟨s,mem,role⟩ := select_origin _ _ _ live
    exact ⟨s,(List.mem_filter.mp mem).1,of_decide_eq_true (List.mem_filter.mp mem).2,role⟩
  have tRead (z : Fin 4) (q : Fin 6) (low : z.val < 3) : T z q = rawOut ⟨z.val,q⟩ := by
    have rawRead : rawOut ⟨z.val,q⟩ = pin spatial first z q := dite_eq_left z.isLt
    exact (ite_eq_left low).trans rawRead.symm
  have tLow (z : Fin 4) (q : Fin 6) (live : T z q ≠ .empty) : z.val < 3 := by
    by_cases low : z.val < 3
    · exact low
    · exact (live (ite_eq_right low)).elim
  have fullOrigin (z : Fin 4) (q : Fin 6) (live : T z q ≠ .empty) :
      ∃ s, (⟨z.val,q⟩,s) ∈ settlement a 4 [] ∧ T z q = a s := by
    have reads := tRead z q (tLow z q live)
    obtain ⟨s,pair⟩ := collapse_has_origin sixFour a 4 (row_four_live z.isLt (reads ▸ live))
    exact ⟨s,pair,reads.trans (collapse_read_origin sixFour a 4 pair z.isLt).2⟩
  have pref : ColumnPrefix D T := by
    apply columnPrefix_of_oneSlot_arrivals
    · intro z q live
      obtain ⟨s,pair,src,value⟩ := fromD z q live
      have low : z.val < 3 := by have := settlement_nonascending a 4 [] pair; change z.val ≤ s.z at this; omega
      exact (tRead z q low).trans ((collapse_read_origin sixFour a 4 pair z.isLt).2.trans value.symm)
    · intro z q crystal empty
      obtain ⟨s,pair,v⟩ := fullOrigin z q (fun h => Role.noConfusion (crystal.symm.trans h))
      have same := settlement_crystal_fixed a 4 [] pair (v.symm.trans crystal)
      have low : s.z ≤ 2 := by
        have h := tLow z q (fun h => Role.noConfusion (crystal.symm.trans h))
        rw [← same]
        exact Nat.le_of_lt_succ h
      exact Role.noConfusion (empty.symm.trans ((lowerPinSettlement_read pair low).trans (v.symm.trans crystal)))
    · intro z w q empty live prior
      obtain ⟨s,late,v⟩ := fullOrigin z q live
      obtain ⟨u,early,cap,_⟩ := fromD w q prior
      have high : 2 < s.z := by
        by_cases fits : s.z ≤ 2
        · exact (live (v.trans ((lowerPinSettlement_read late fits).symm.trans empty))).elim
        · omega
      have cEarly : q = u.q := settlement_column a 4 [] early
      have cLate : q = s.q := settlement_column a 4 [] late
      have nearer : u.z < s.z := by omega
      exact settlement_ordered a 4 [] _ early _ late (cEarly.symm.trans cLate) nearer
  refine ⟨pref,columnPrefix_delta_crystal_free pref,?_⟩
  intro g hg
  obtain ⟨d,hd⟩ := adhesionGroup_has_site view 4 hg
  by_cases ground : d.z = 0
  · exact ⟨d,hd,Or.inl ground⟩
  have dOcc := adhesionGroups_occupied view 4 hg hd
  obtain ⟨within,material⟩ := (occupied_iff _ _ _).mp dOcc
  have deltaRead (p : Site 6) (fit : p.z < 4) :
      view p = if D ⟨p.z,fit⟩ p.q = .empty then T ⟨p.z,fit⟩ p.q else .empty := by
    have fit' : p.z < sixFour.H := fit
    simp only [view,deltaRaw,Grid.raw,fit',dite_true]
  have dEmpty : D ⟨d.z,within⟩ d.q = .empty := by
    by_cases empty : D ⟨d.z,within⟩ d.q = .empty
    · exact empty
    · exact (material ((deltaRead d within).trans (ite_eq_right empty))).elim
  have dLive : T ⟨d.z,within⟩ d.q ≠ .empty := (deltaRead d within).trans (ite_eq_left dEmpty) ▸ material
  have low := tLow ⟨d.z,within⟩ d.q dLive
  obtain ⟨s,pair,val⟩ := fullOrigin ⟨d.z,within⟩ d.q dLive
  have originSite : (⟨d.z,d.q⟩ : Site 6) = d := by cases d; rfl
  rw [originSite] at pair
  have highSrc : 2 < s.z := by
    by_cases cap : s.z ≤ 2
    · have kept := lowerPinSettlement_read (z := ⟨d.z,within⟩) (q := d.q) (originSite.symm ▸ pair) cap
      exact (dLive (val.trans (kept.symm.trans dEmpty))).elim
    · omega
  obtain ⟨u,v,path,⟨origin,hb⟩,uz,uq,below⟩ := sixFour_landed_block_support pair (Nat.pos_of_ne_zero ground)
    (by change d.z < 3 at low; omega) within (by
      intro p t placement pd ts
      have fits : p.z < 4 := by omega
      have bounded : (⟨p.z,fits⟩ : Fin 4).val < 3 := by change p.z < 3; rw [pd]; exact low
      have pEq : (⟨p.z,p.q⟩ : Site 6) = p := by cases p; rfl
      have empty : D ⟨p.z,fits⟩ p.q = .empty := by
        by_cases h : D ⟨p.z,fits⟩ p.q = .empty
        · exact h
        · obtain ⟨u,first,cap,_⟩ := fromD ⟨p.z,fits⟩ p.q h
          rw [pEq] at first
          have same := congrArg Site.z (settlement_unique_origin a 4 [] first placement)
          omega
      exact ((deltaRead p fits).trans (ite_eq_left empty)).trans
        ((tRead ⟨p.z,fits⟩ p.q bounded).trans (pEq.symm ▸ (collapse_read_origin sixFour a 4 placement fits).2)))
  have belongs := adhesionGroups_closed view 4 hg hd
    (connectedIn_symm (fun a b edge => connected_symmetric view a b ▸ edge) path)
  have vFits : v.z < 4 := by omega
  have vLow : (⟨v.z,vFits⟩ : Fin 4).val < 3 := by change d.z < 3 at low; change v.z < 3; omega
  have contact : ({u with z := u.z-1} : Site 6) = v := by
    rw [Site.mk.injEq]
    exact ⟨by change u.z-1 = v.z; omega,uq⟩
  refine ⟨u,belongs,Or.inr ?_⟩
  rw [contact]
  have vRead : Grid.raw .empty T v = rawOut v := by
    obtain ⟨row,col⟩ := v
    exact (dite_eq_left vFits).trans (tRead ⟨row,vFits⟩ col vLow)
  rw [vRead]
  exact ((occupied_iff _ _ _).mp (collapse_read_origin sixFour a 4 hb vFits).1).2

/-- The replay reaches the clean second pin's full input by adding only ordinary material. -/
theorem sixFour_oneSlot_append_replay {first second : Skeleton sixFour}
    (chain : StackAppend (pin spatial first) second) (rules : A first) (clean : ¬ SixFourLowSlot second 2) :
    AppendableDelta (pin spatial (oneSlotPrelift first second)) (fun z q => pinInput spatial second ⟨z.val,q⟩) := by
  let T := prefixGrid second (fun _ => 3)
  let floor := fun q => pinInput spatial second ⟨0,q⟩
  have delta := appendableDelta_trans (low_pin_settlement_append first)
    (appendableDelta_truncate ((stackAppend_iff_appendable _ _ (sixFour_pin_K first rules)).mp chain) 3)
  have raised := appendableDelta_raiseWithFloor delta floor
  have exactInput : raiseWithFloor T floor (T 0) = (fun z q => pinInput spatial second ⟨z.val,q⟩) := by
    have clear (z : Nat) (fits : z < 3) (q : Fin 6) : ¬ pinDeletes second ⟨z,q⟩ := by
      rintro ⟨g,hg,hp⟩
      exact clean ((sixFour_lowSlot_iff_stageDeletesLow second 1 (by decide)).mpr
        ⟨g,hg,⟨z,q⟩,hp,by change z ≤ 2; omega⟩)
    funext z q
    obtain ⟨i,fit⟩ := z
    match i with
    | 0 => rfl
    | i + 1 =>
      have h : i < 3 := by change i+1 < 4 at fit; omega
      rw [pinInput_upper6,ite_eq_left ⟨h,clear i h q⟩]
      cases i with
      | zero => rfl
      | succ i =>
        change T ⟨i+1,by change i+1 < 4; omega⟩ q = _
        have fits : i+1 < sixFour.H := Nat.lt_trans h (by decide : 3 < 4)
        have oldRow : Grid.raw .empty second ⟨i+1,q⟩ = second ⟨i+1,fits⟩ q := dite_eq_left fits
        exact (ite_eq_left h).trans oldRow.symm
  change AppendableDelta (raiseWithFloor (lowerPinSettlement first) floor (second 0)) (raiseWithFloor T floor (T 0)) at raised
  rw [exactInput] at raised
  rw [sixFour_oneSlot_pin_settlement chain rules]
  exact raised


private theorem pruneRowTwo_raw (x : Skeleton sixFour) (drop : Fin 6 → Bool) (p : Site 6) :
    Grid.raw .empty (pruneRowTwo x drop) p =
      if p.z = 2 ∧ drop p.q = true then .empty else Grid.raw .empty x p := by
  by_cases fits : p.z < sixFour.H
  · simp [Grid.raw,pruneRowTwo,fits]
  · have notTwo : p.z ≠ 2 := by intro h; apply fits; rw [h]; decide
    simp [Grid.raw,fits,notTwo]

private theorem dropMoving_spec {first second : Skeleton sixFour} {q : Fin 6}
    (marked : sixFourDropMoving first second q = true) :
    first 0 q = .empty ∧ first 1 q = .N ∧ second 0 q ≠ .empty := of_decide_eq_true marked

private theorem dropMoving_false_of_horizontal {first second : Skeleton sixFour}
    (chain : StackAppend (pin spatial first) second) (rules : A first) {q w : Fin 6}
    (left : first 1 q = .N) (near : ringAdjacent q w = true)
    (kept : sixFourDropMoving first second q = false) : sixFourDropMoving first second w = false := by
  cases flag : sixFourDropMoving first second w
  · rfl
  · have reverse : ringAdjacent w q = true := by simpa only [ringAdjacent,Bool.or_comm] using near
    exact Bool.noConfusion (kept.symm.trans (sixFour_dropMoving_horizontal chain rules flag reverse left))

private theorem role_of_live_delta {a b : Skeleton sixFour} {p : Site 6} (live : deltaRaw a b p ≠ .empty) :
    deltaRaw a b p = Grid.raw .empty b p := by
  by_cases gap : Grid.raw .empty a p = .empty
  · exact ite_eq_left gap
  · exact (live (ite_eq_right gap)).elim

private theorem oneSlot_pruned_setup {r first second : Skeleton sixFour}
    (chain : StackAppend (pin spatial first) second) (rules : A first)
    (append : AppendableDelta r first) :
    let start := pruneRowTwo (preliftGrid r (first 0) (oneSlotArrival first second) (fun _ => false)
      (oneSlotTower first)) (sixFourDropMoving first second)
    AppendableDelta start (oneSlotPrelift first second) := by
  let drop := sixFourDropMoving first second
  let a := preliftGrid r (first 0) (oneSlotArrival first second) (fun _ => false) (oneSlotTower first)
  let b := preliftGrid first (first 0) (oneSlotArrival first second) (fun _ => false) (oneSlotTower first)
  let a' := pruneRowTwo a drop
  let b' := pruneRowTwo b drop
  have firstCrystal (q : Fin 6) (tower : 3 ≤ oneSlotTower first q) : first 1 q = .C := by
    obtain ⟨g,hg,hp⟩ := (oneSlotTower_spec first q).mp tower
    exact fusionGroups_sites_crystal _ _ (List.mem_filter.mp hg).1 hp
  have raised : AppendableDelta a b := appendableDelta_prelift append (by decide) _ _ firstCrystal
  have agree (z : Fin 4) (q : Fin 6) (other : z.val ≠ 2) : a z q = b z q := by
    have rows : ∀ z : Fin 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
    rcases rows z with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · exact (other rfl).elim
    · rfl
  have pref : ColumnPrefix a' b' := by
    intro q
    cases flag : drop q
    · obtain ⟨cut,bound,reads,crystal⟩ := raised.1 q
      refine ⟨cut,bound,?_,?_⟩
      · intro z; simpa [a',b',pruneRowTwo,flag] using reads z
      · intro z h; apply crystal z; simpa [b',pruneRowTwo,flag] using h
    · refine ⟨4,by decide,?_, fun z _ => z.isLt⟩
      intro z
      rw [ite_eq_left z.isLt]
      by_cases h : z.val = 2
      · simp [a',b',pruneRowTwo,h,flag]
      · simpa [a',b',pruneRowTwo,h] using agree z q h
  have band (p : Site 6) (live : deltaRaw a b p ≠ .empty) : p.z = 2 := by
    by_cases row : p.z = 2
    · exact row
    · have same : Grid.raw .empty a p = Grid.raw .empty b p := by
        by_cases hz : p.z < sixFour.H
        · simp only [Grid.raw,hz,dite_true]; exact agree ⟨p.z,hz⟩ p.q row
        · simp [Grid.raw,hz]
      have blank : deltaRaw a b p = .empty := by simp [deltaRaw,same]
      exact (live blank).elim
  have result (p : Site 6) : deltaRaw a' b' p = if drop p.q then .empty else deltaRaw a b p := by
    have ra := pruneRowTwo_raw a drop p
    have rb := pruneRowTwo_raw b drop p
    change Grid.raw .empty a' p = _ at ra
    change Grid.raw .empty b' p = _ at rb
    by_cases row : p.z = 2 <;> cases flag : drop p.q
    · simp [deltaRaw,ra,rb,row,flag]
    · simp [deltaRaw,ra,rb,row,flag]
    · simp [deltaRaw,ra,rb,row,flag]
    · have blank : deltaRaw a b p = .empty := by
        by_cases h : deltaRaw a b p = .empty
        · exact h
        · exact (row (band p h)).elim
      simpa [deltaRaw,ra,rb,row,flag] using blank
  refine sixFour_prune_band_append raised pref drop band result (fun _ => rfl) ?_
  intro p q edge keep
  let d := deltaRaw a b
  change connected d p q = true at edge
  have haveMat : d p ≠ .empty ∧ d q ≠ .empty := by
    constructor
    · intro h; simp [connected,h] at edge
    · intro h; simp [connected,h] at edge
  have atP := band p haveMat.1
  have atQ := band q haveMat.2
  have pEq : p = ⟨2,p.q⟩ := by cases p; rw [Site.mk.injEq]; exact ⟨atP,rfl⟩
  have horizontal : (d p != .empty && d q != .empty && d p != .P && d q != .P && ringAdjacent p.q q.q) = true := by
    change connected d p q = true at edge
    simpa [connected,atP,atQ] using edge
  have notCrystal (s : Site 6) : d s ≠ .C := raised.2.1 s
  have ordinary (s : Site 6) (live : d s ≠ .empty) (notPin : d s ≠ .P) : d s = .N := by
    cases role : d s
    · exact (live role).elim
    · rfl
    · exact (notCrystal s role).elim
    · exact (notPin role).elim
  have pN := ordinary p haveMat.1 (bne_iff_ne.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp horizontal).1).1).2)
  have pOld : first 1 p.q = .N := ((congrArg (Grid.raw .empty b) pEq).symm.trans
    (role_of_live_delta haveMat.1).symm).trans pN
  exact dropMoving_false_of_horizontal chain rules pOld (Bool.and_eq_true_iff.mp horizontal).2 keep

private theorem mask_A_oneSlot (x : Skeleton sixFour) (side : Side) (rules : A x) : A (sixCutMask x side) := by
  intro q
  cases keeps : side.keeps q
  · have blank : admissible ((List.finRange 4).map (fun _ => Role.empty)) = true := by decide
    simpa only [sixCutMask, keeps, Bool.false_eq_true, ite_false] using blank
  · simpa only [sixCutMask, keeps, ite_true] using rules q

private theorem no_forbidden_oneSlot {x : Skeleton sixFour}
    (foot : ∀ q, x 1 q ≠ .empty → x 0 q ≠ .empty) : sixFourForbidden x = false := by
  cases h : sixFourForbidden x
  · rfl
  · obtain ⟨gap,ordinary,_⟩ := bilateralFailure6_window x (Bool.and_eq_true_iff.mp h).1
    exact (foot 1 (by rw [ordinary]; decide) gap).elim


private theorem oneSlot_pruned_root {r first second : Skeleton sixFour}
    (chain : StackAppend (pin spatial first) second) (rules : A first)
    (before : StackAppend r first) (made : SpatialMake r) (anchor : r 1 0 = .C)
    (towerFoot : ∀ q, 3 ≤ oneSlotTower first q → r 1 q = .C)
    (oldChecked : rootCheck6 (preliftGrid r (first 0) (oneSlotArrival first second) (fun _ => false)
      (oneSlotTower first)) = true) :
    let start := pruneRowTwo (preliftGrid r (first 0) (oneSlotArrival first second) (fun _ => false)
      (oneSlotTower first)) (sixFourDropMoving first second)
    rootCheck6 start = true ∧ SpatialMake start := by
  let a := preliftGrid r (first 0) (oneSlotArrival first second) (fun _ => false) (oneSlotTower first)
  let drop := sixFourDropMoving first second
  let start := pruneRowTwo a drop
  have pref := stackAppend_columnPrefix (six_four_closure_K r made) before
  have prefixLive (z : Fin 4) (q : Fin 6) (nonempty : r z q ≠ .empty) : first z q = r z q := by
    have rawA : Grid.raw .empty r ⟨z.val,q⟩ = r z q := dite_eq_left z.isLt
    have rawB : Grid.raw .empty first ⟨z.val,q⟩ = first z q := dite_eq_left z.isLt
    exact rawB.symm.trans ((columnPrefix_keeps pref ⟨z.val,q⟩ (rawA ▸ nonempty)).trans rawA)
  have firstCrystal (q : Fin 6) (hit : r 1 q = .C) : first 1 q = .C :=
    (prefixLive 1 q (fun h => Role.noConfusion (hit.symm.trans h))).trans hit
  have keepCrystal (q : Fin 6) (hit : r 1 q = .C) : drop q = false := by
    cases flag : drop q
    · rfl
    · exact Role.noConfusion ((firstCrystal q hit).symm.trans (dropMoving_spec flag).2.1)
  have live : NonemptyGrid spatial start := by
    refine ⟨2,0,?_⟩
    change (pruneRowTwo a drop) 2 0 ≠ .empty
    have hit : start 2 0 = .C := (pruneRowTwo_raw a drop ⟨2,0⟩).trans
      ((ite_eq_right (fun h => Bool.noConfusion ((keepCrystal 0 anchor).symm.trans h.2))).trans anchor)
    exact fun h => Role.noConfusion (hit.symm.trans h)
  have oldA := spatialMake_implies_A a (rootCheck6_sound a oldChecked)
  have newA : A start := by
    intro q
    cases flag : drop q
    · simpa [start,pruneRowTwo,flag] using oldA q
    · obtain ⟨blank,normal,_⟩ := dropMoving_spec flag
      have noTower : ¬ 3 ≤ oneSlotTower first q := fun h => Role.noConfusion ((firstCrystal q (towerFoot q h)).symm.trans normal)
      have atZero : start 0 q = oneSlotArrival first second q := by
        change (if first 0 q = .empty then oneSlotArrival first second q else Role.P) = _
        exact ite_eq_left blank
      have atOne : start 1 q = .empty := blank
      have atTwo : start 2 q = .empty := pruneRowTwo_raw a drop ⟨2,q⟩ |>.trans (ite_eq_left ⟨rfl,flag⟩)
      have atThree : start 3 q = .empty := by
        change (if 3 ≤ oneSlotTower first q then Role.C else .empty) = _
        exact ite_eq_right noTower
      change admissible ((List.finRange 4).map fun z => start z q) = true
      rw [show List.finRange 4 = [0,1,2,3] by decide]
      change admissible [start 0 q,start 1 q,start 2 q,start 3 q] = true
      rw [atZero,atOne,atTwo,atThree]
      have crystal := oneSlotArrival_no_crystal chain rules q
      cases role : oneSlotArrival first second q <;> first | exact (crystal role).elim | decide
  have foot1 (q : Fin 6) (positive : start 1 q ≠ .empty) : start 0 q ≠ .empty := by
    change (if first 0 q = .empty then oneSlotArrival first second q else Role.P) ≠ .empty
    exact fun h => Role.noConfusion ((ite_eq_right positive).symm.trans h)
  have foot2 (q : Fin 6) (material : start 2 q = .P ∨ start 2 q = .C) : start 1 q ≠ .empty := by
    have hr := pruneRowTwo_raw a drop ⟨2,q⟩
    have original : r 1 q = .P ∨ r 1 q = .C := by
      cases flag : drop q
      · have same : start 2 q = r 1 q := hr.trans (ite_eq_right (fun h => Bool.noConfusion (flag.symm.trans h.2)))
        exact material.imp (fun h => same.symm.trans h) (fun h => same.symm.trans h)
      · have lost : start 2 q = .empty := hr.trans (ite_eq_left ⟨rfl,flag⟩)
        rcases material with hit | hit
        · exact Role.noConfusion (lost.symm.trans hit)
        · exact Role.noConfusion (lost.symm.trans hit)
    have rFloor := low_pin_or_crystal_foot (spatialMake_implies_A r made) q original
    exact fun h => rFloor ((prefixLive 0 q rFloor).symm ▸ h)
  have foot3 (q : Fin 6) (nonempty : start 3 q ≠ .empty) : start 2 q = .C := by
    have tall : 3 ≤ oneSlotTower first q := by
      by_cases high : 3 ≤ oneSlotTower first q
      · exact high
      · exact (nonempty (ite_eq_right high)).elim
    have atC := towerFoot q tall
    have same := pruneRowTwo_raw a drop ⟨2,q⟩
    exact same.trans ((ite_eq_right (fun h => Bool.noConfusion ((keepCrystal q atC).symm.trans h.2))).trans atC)
  obtain ⟨k,stableFront,stableBack⟩ := rootCheck6_implies_stableSplit6_of_crystal oldChecked ⟨2,0,anchor⟩
  let col (q : Fin 6) := unturnCol (c := sixFour) q k.val
  have maskReads (side : Side) (q : Fin 6) :
      ∀ z, sixCutMask (rotate start k.val) side z q = if side.keeps q then start z (col q) else .empty := fun _ => rfl
  have maskBase (side : Side) (q : Fin 6) (h : sixCutMask (rotate start k.val) side 1 q ≠ .empty) :
      sixCutMask (rotate start k.val) side 0 q ≠ .empty := by
    cases keep : side.keeps q
    · exact (h ((maskReads side q 1).trans (ite_eq_right (by simp [keep])))).elim
    · simpa only [maskReads,keep,ite_true] using foot1 (col q) (by simpa only [maskReads,keep,ite_true] using h)
  have halfGround (side : Side) (stable : Stable (sixCutMask (rotate a k.val) side)) :
      G (sixCutMask (rotate start k.val) side) := by
    let old := sixCutMask (rotate a k.val) side
    let moved := sixCutMask (rotate start k.val) side
    have oldGood := mask_A_oneSlot (rotate a k.val) side (fun q => oldA (col q))
    have stays (p : Site 6) (crystal : Grid.raw .empty old p = .C) : side.keeps p.q = true := by
      cases flag : side.keeps p.q
      · by_cases inside : p.z < sixFour.H
        · simp [Grid.raw,inside,old,sixCutMask,flag] at crystal
        · simp [Grid.raw,inside] at crystal
      · rfl
    have same := sixFour_cut_stable_mask old side stays
    have maskAgain : sixCutMask old side = old := by
      funext z q; cases h : side.keeps q <;> simp [old,sixCutMask,h]
    have steady : Stable (sixCutMask old side) := maskAgain.symm ▸ stable
    have actual : cut spatial old side = old := (same steady).trans maskAgain
    have ctrl : K old := actual ▸ sixFour_cut_K old oldGood side
    have commute : moved = pruneRowTwo old (drop ∘ col) := by
      funext z q
      cases keep : side.keeps q <;> simp [moved,old,sixCutMask,start,pruneRowTwo,rotate,col,keep,unturnCol]
    have rawReads (p : Site 6) : Grid.raw .empty moved p =
        if p.z = 2 ∧ (drop ∘ col) p.q = true then .empty else Grid.raw .empty old p :=
      (congrArg (fun shape => Grid.raw .empty shape p) commute).trans (pruneRowTwo_raw old (drop ∘ col) p)
    refine sixFour_prune_raised_grounded (a := old) (b := moved) ctrl (drop ∘ col) rawReads
      (maskBase side) ?_ ?_ ?_ ?_
    · intro q hit
      cases keep : side.keeps q
      · have blank : moved 2 q = .empty := (maskReads side q 2).trans (ite_eq_right (by simp [keep]))
        rcases hit with pin | crystal
        · exact Role.noConfusion (blank.symm.trans pin)
        · exact Role.noConfusion (blank.symm.trans crystal)
      · have roles : start 2 (col q) = .P ∨ start 2 (col q) = .C := by
          simpa only [moved,maskReads,keep,ite_true] using hit
        simpa only [moved,maskReads,keep,ite_true] using foot2 (col q) roles
    · intro q live
      cases keep : side.keeps q
      · exact (live ((maskReads side q 3).trans (ite_eq_right (by simp [keep])))).elim
      · have material : start 3 (col q) ≠ .empty := by simpa only [moved,maskReads,keep,ite_true] using live
        simpa only [moved,maskReads,keep,ite_true] using foot3 (col q) material
    · intro q hit
      cases keep : side.keeps q
      · simp [old,sixCutMask,keep] at hit
      · have exactRead : old 2 q = r 1 (col q) := ite_eq_left keep
        exact keepCrystal (col q) (exactRead.symm.trans hit)
    · intro q w qN _ near kept
      have strip (u : Fin 6) (ordinary : old 2 u = .N) : first 1 (col u) = .N := by
        have atR : r 1 (col u) = .N := by
          cases keep : side.keeps u
          · simp [old,sixCutMask,keep] at ordinary
          · have exactRead : old 2 u = r 1 (col u) := ite_eq_left keep
            exact exactRead.symm.trans ordinary
        exact (prefixLive 1 (col u) (fun h => Role.noConfusion (atR.symm.trans h))).trans atR
      have rotated : ringAdjacent (col q) (col w) = true := by
        have law : ∀ (q w k : Fin 6), ringAdjacent (unturnCol (c := sixFour) q k.val) (unturnCol w k.val) = ringAdjacent q w := by decide +kernel
        exact (law q w k).trans near
      exact dropMoving_false_of_horizontal chain rules (strip q qN) rotated kept
  have front := halfGround .front stableFront
  have back := halfGround .back stableBack
  have frontSafe := no_forbidden_oneSlot (maskBase .front)
  have frontMirror := no_forbidden_oneSlot (x := mirror6 (sixCutMask (rotate start k.val) .front))
    (fun q => maskBase .front (mirrorCol6 q))
  have backFoot (q : Fin 6) := maskBase .back (unturnCol (c := sixFour) q 3)
  have backSafe := no_forbidden_oneSlot (x := rotate (sixCutMask (rotate start k.val) .back) 3) backFoot
  have backMirror := no_forbidden_oneSlot (x := mirror6 (rotate (sixCutMask (rotate start k.val) .back) 3))
    (fun q => backFoot (mirrorCol6 q))
  exact rootCheck6_of_seam_halves start live ⟨k.val,
    Or.inr ⟨mask_A_oneSlot _ .front (fun q => newA (col q)),front,frontSafe,frontMirror⟩,
    Or.inr ⟨fun q => mask_A_oneSlot _ .back (fun q => newA (col q)) (unturnCol q 3),
      grounded_rotate _ 3 back,backSafe,backMirror⟩⟩

/-- Case D1b. Prelift the first slot's surviving low band and replay the clean second slot by appends. -/
theorem sixFour_skip_clean_second {r x first second : Skeleton sixFour} (root : SixFourRoot r)
    (made : SpatialMake r) (trace : SixFourTwoTrace r x first second) (top : x 3 0 = .C)
    (clean : ¬ SixFourLowSlot second 2) :
    ∃ r', SpatialMake r' ∧ rootCheck6 r' = true ∧ TailForm r' x 1 := by
  have firstMade := stackAppend_preserves_spatialMake made trace.before
  have rules := spatialMake_implies_A first firstMade
  obtain ⟨anchor,_⟩ := sixFour_twoTrace_top_crystal trace 0 top
  have original : r 1 0 = .C := stackAppend_crystal_source trace.before 1 0 anchor
  have towerFoot (q : Fin 6) (tall : 3 ≤ oneSlotTower first q) : first 1 q = .C := by
    obtain ⟨g,hg,hp⟩ := (oneSlotTower_spec first q).mp tall
    exact fusionGroups_sites_crystal _ _ (List.mem_filter.mp hg).1 hp
  obtain ⟨checked,_,_⟩ := sixFour_prelift_first_stage root made trace.before (oneSlotArrival first second)
    (oneSlotTower first) anchor (oneSlotArrival_no_crystal trace.between rules) towerFoot
  obtain ⟨startCheck,startMade⟩ := oneSlot_pruned_root trace.between rules trace.before made original
    (fun q ht => stackAppend_crystal_source trace.before 1 q (towerFoot q ht)) checked
  have append := oneSlot_pruned_setup trace.between rules
    ((stackAppend_iff_appendable _ _ (six_four_closure_K r made)).mp trace.before)
  have setup := (stackAppend_iff_appendable _ _ (six_four_closure_K _ startMade)).mpr append
  exact sixFour_finish_clean_second_replay trace made clean startMade startCheck setup
    (sixFour_oneSlot_append_replay trace.between rules clean)


end

/-- Either clean low slot can be absorbed into a checked root. -/
theorem sixFour_oneSlot_reduce : SixFourOneSlotReduce := by
  intro r x first second root made trace top clean
  obtain ⟨r',built,checked,replayed⟩ := clean.elim
    (sixFour_skip_clean_first root made trace top) (sixFour_skip_clean_second root made trace top)
  exact ⟨r',1,built,checked,replayed,Nat.le_refl _⟩

/-- Every two-pin tail with a high survivor admits a shorter replay from a checked root. -/
theorem six_four_two_reduce : SixFourTwoReduce :=
  sixFourTwoReduce_of_oneSlot sixFour_oneSlot_reduce

/-- Theory III, Theorem 3.1. Every manufacturable target admits a tail with at most one pin. -/
theorem six_4l_tail_pin_le_one (x : Skeleton sixFour) (made : SpatialMake x) :
    ∃ r p, SpatialMake r ∧ rootCheck6 r = true ∧ TailForm r x p ∧ p ≤ 1 :=
  six_4l_tail_pin_le_one_of_two_reduce six_four_two_reduce x made

/-- The worst-case bound is attained by the explicit six-quadrant witness. -/
theorem six_4l_tail_pin_exact :
    (∀ x : Skeleton sixFour, SpatialMake x →
      ∃ r p, SpatialMake r ∧ rootCheck6 r = true ∧ TailForm r x p ∧ p ≤ 1) ∧
    SpatialMake witness6q4l ∧
    (∃ r, SpatialMake r ∧ rootCheck6 r = true ∧ TailForm r witness6q4l 1) ∧
    ¬ ∃ r, SpatialMake r ∧ rootCheck6 r = true ∧ TailForm r witness6q4l 0 :=
  six_4l_tail_pin_exact_of_two_reduce six_four_two_reduce

/-- Theory III, Theorem 3.2. The six-quadrant solver decides spatial manufacturing. -/
theorem solveSixFour_iff_spatialMake (x : Skeleton sixFour) : solveSixFour x = true ↔ SpatialMake x :=
  solveSixFour_iff_of_two_reduce six_four_two_reduce x

/-- Erasing labels preserves the solver verdict. -/
theorem solveSixFour_make_iff (x : Shape sixFour) : solveSixFour (erase x) = true ↔ Make x :=
  solveSixFour_make_iff_of_two_reduce six_four_two_reduce x

def decidableSpatialMake_six_4l (x : Skeleton sixFour) : Decidable (SpatialMake x) :=
  decidableSpatialMake_six_4l_of_two_reduce six_four_two_reduce x

def decidableMake_six_4l (x : Shape sixFour) : Decidable (Make x) :=
  decidableMake_six_4l_of_two_reduce six_four_two_reduce x

end TMAM
