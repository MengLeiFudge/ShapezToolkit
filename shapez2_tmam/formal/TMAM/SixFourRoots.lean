import TMAM.SixFourSolver
import TMAM.SixFourHalfEquiv
import TMAM.FourLayerClosure

namespace TMAM

/-! ## 根检查与三条接缝 -/

private theorem rootsRotateAdd (x : Skeleton sixFour) (a b : Nat) :
    rotate (rotate x a) b = rotate x (a + b) := by
  funext z q
  change x z (unturnCol (unturnCol q b) a) = x z (unturnCol q (a + b))
  congr 1
  apply turnCol_injective (a + b)
  rw [turnCol_add, turn_unturn, turn_unturn, turn_unturn]

private theorem rootsRotateMod (x : Skeleton sixFour) (k : Nat) :
    rotate x (k % 6) = rotate x k := by
  funext z q
  unfold rotate
  congr 1
  apply Fin.ext
  change (q.val + 6 - (k % 6) % 6) % 6 = (q.val + 6 - k % 6) % 6
  simp

private theorem rootsRotateZero (x : Skeleton sixFour) : rotate x 0 = x := by
  funext z q
  change x z (unturnCol q 0) = x z q
  congr 1
  apply Fin.ext
  change (q.val + 6 - 0 % 6) % 6 = q.val
  simp [Nat.mod_eq_of_lt q.isLt]

private theorem rootsRotateSix (x : Skeleton sixFour) (k : Nat) : rotate x (k + 6) = rotate x k := by
  rw [← rootsRotateMod x (k + 6), Nat.add_mod_right, rootsRotateMod]

private theorem rootsRotateHasCell (x : Skeleton sixFour) (k : Nat) (role : Role) :
    hasCell (rotate x k) role = hasCell x role := by
  apply Bool.eq_iff_iff.mpr
  simp only [hasCell_iff]
  constructor
  · rintro ⟨z,q,h⟩
    exact ⟨z,unturnCol (c := sixFour) q k,h⟩
  · rintro ⟨z,q,h⟩
    refine ⟨z,turnCol (c := sixFour) q k,?_⟩
    change x z (unturnCol (turnCol q k) k) = role
    rwa [unturn_turn]

private theorem rootsRotateLive (x : Skeleton sixFour) (k : Nat) :
    NonemptyGrid spatial (rotate x k) ↔ NonemptyGrid spatial x := by
  constructor
  · rintro ⟨z,q,h⟩
    exact ⟨z,unturnCol (c := sixFour) q k,h⟩
  · rintro ⟨z,q,h⟩
    refine ⟨z,turnCol (c := sixFour) q k,?_⟩
    change spatial.role (x z (unturnCol (turnCol q k) k)) ≠ .empty
    rwa [unturn_turn]

private theorem rootsRotateStable (x : Skeleton sixFour) (k : Nat) :
    Stable (rotate x k) ↔ Stable x := by
  have eq := collapse_rotate (Grid.raw .empty x) (Grid.raw .empty (rotate x k)) 4 k (by
    intro p
    simp only [Grid.raw]
    split
    · change x _ (unturnCol (turnCol p.q k) k) = x _ p.q
      rw [unturn_turn]
    · rfl)
  change rotate (spatialF x) k = spatialF (rotate x k) at eq
  change spatialF (rotate x k) = rotate x k ↔ spatialF x = x
  rw [← eq]
  constructor
  · intro same
    funext z q
    have cell := congrFun (congrFun same z) (turnCol q k)
    change spatialF x z (unturnCol (turnCol q k) k) = x z (unturnCol (turnCol q k) k) at cell
    rwa [unturn_turn] at cell
  · exact congrArg (fun x => rotate x k)

private theorem rootsMaskBack (x : Skeleton sixFour) :
    rotate (sixCutMask x .back) 3 = sixCutMask (rotate x 3) .front := by
  have eq : ∀ q : Fin 6, Side.back.keeps (unturnCol (c := sixFour) q 3) = Side.front.keeps q := by decide
  funext z q
  exact congrArg (fun keep => if keep then rotate x 3 z q else .empty) (eq q)

private def rootHalfPass (x : Skeleton sixFour) : Prop :=
  hasMaterial x = false ∨ acceptsHalf6 x = true

private def rootSeamPass (x : Skeleton sixFour) (k : Nat) : Prop :=
  rootHalfPass (sixCutMask (rotate x k) .front) ∧
    rootHalfPass (sixCutMask (rotate x (k + 3)) .front)

private theorem rootTest (x : Skeleton sixFour) : rootCheck6 x = true ↔
    NonemptyGrid spatial x ∧ ((hasCell x .C = false ∧ Stable x) ∨ ∃ k, rootSeamPass x k) := by
  change (hasMaterial x && ((!hasCell x .C && stableB x) || (List.range 3).any fun k =>
    (!hasMaterial (sixCutMask (rotate x k) .front) || acceptsHalf6 (sixCutMask (rotate x k) .front)) &&
    (!hasMaterial (rotate (sixCutMask (rotate x k) .back) 3) ||
      acceptsHalf6 (rotate (sixCutMask (rotate x k) .back) 3)))) = true ↔ _
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', hasMaterial_iff, stableB,
    sameGrid6_iff, List.any_eq_true, List.mem_range, rootsMaskBack, rootsRotateAdd]
  apply and_congr_right
  intro _
  apply or_congr_right
  change (∃ k, k < 3 ∧ rootSeamPass x k) ↔ ∃ k, rootSeamPass x k
  refine ⟨fun ⟨k,_,h⟩ => ⟨k,h⟩, ?_⟩
  rintro ⟨k,h⟩
  let j := k % 6
  have small : j < 6 := Nat.mod_lt k (by decide)
  have reduced : rootSeamPass x j := by
    unfold rootSeamPass at h ⊢
    rw [rootsRotateAdd x k 3 |>.symm] at h
    rw [rootsRotateAdd x j 3 |>.symm, show rotate x j = rotate x k from rootsRotateMod x k]
    exact h
  by_cases front : j < 3
  · exact ⟨j,front,reduced⟩
  · refine ⟨j - 3, by omega, ?_⟩
    have a : j - 3 + 3 = j := by omega
    have b : j + 3 = j - 3 + 6 := by omega
    rw [rootSeamPass, a]
    rw [rootSeamPass, b, rootsRotateSix] at reduced
    exact reduced.symm

/-- Rotating a root permutes the three seams without changing its verdict. -/
theorem rootCheck6_rotate (x : Skeleton sixFour) (turns : Nat) :
    rootCheck6 (rotate x turns) = rootCheck6 x := by
  apply Bool.eq_iff_iff.mpr
  rw [rootTest, rootTest, rootsRotateLive, rootsRotateStable, rootsRotateHasCell]
  apply and_congr_right
  intro _
  apply or_congr_right
  constructor
  · rintro ⟨k,h⟩
    refine ⟨turns+k, ?_⟩
    simpa only [rootSeamPass, rootsRotateAdd, Nat.add_assoc] using h
  · rintro ⟨k,h⟩
    let shift := 6 - turns % 6
    have cancel : rotate (rotate x turns) shift = x := by
      rw [← rootsRotateMod x turns, rootsRotateAdd, show turns % 6 + shift = 6 by
        dsimp [shift]
        have := Nat.mod_lt turns (by decide : 0 < 6)
        omega, ← rootsRotateMod x 6]
      exact rootsRotateZero x
    refine ⟨shift + k, ?_⟩
    unfold rootSeamPass
    rw [Nat.add_assoc shift k 3, ← rootsRotateAdd _ shift k,
      ← rootsRotateAdd _ shift (k + 3), cancel]
    exact h

private theorem rootHalfPassStable {x : Skeleton sixFour} (found : rootHalfPass x) : Stable x := by
  rcases found with blank | accepted
  · apply grounded_stable
    apply solid_columns_grounded
    intro z q _ live
    have hit := (hasMaterial_iff x).mpr ⟨z,q,live⟩
    simp [blank] at hit
  · exact ((acceptsHalf6_iff x).mp accepted).1

/-- On a crystal-bearing root the checker certifies a seam with two stable halves. -/
theorem rootCheck6_implies_stableSplit6_of_crystal {x : Skeleton sixFour}
    (found : rootCheck6 x = true) (crystal : ∃ z q, x z q = .C) : StableSplit6 x := by
  rcases ((rootTest x).mp found).2 with ⟨clear,_⟩ | ⟨k,seam⟩
  · have hit := (hasCell_iff x .C).mpr crystal
    simp [clear] at hit
  · refine ⟨⟨k % 6, Nat.mod_lt _ (by decide)⟩, ?_, ?_⟩
    · simpa only [rootsRotateMod] using rootHalfPassStable seam.1
    · rw [rootsRotateMod]
      apply (rootsRotateStable _ 3).mp
      rw [rootsMaskBack, rootsRotateAdd]
      exact rootHalfPassStable seam.2

/-- The inverse search returns only manufacturable grids. -/
theorem solveSixFour_sound (x : Skeleton sixFour) (found : solveSixFour x = true) : SpatialMake x :=
  solveSixFour_sound_of_root rootCheck6_sound x found

private theorem rootsRotateMake (x : Skeleton sixFour) (k : Nat) (made : SpatialMake x) :
    SpatialMake (rotate x k) :=
  .unary (.rotate k) made ((rootsRotateLive x k).mpr (made_nonempty made))

private theorem rootFrontPassOfMake {x : Skeleton sixFour} (outside : ∀ z q, 3 ≤ q.val → x z q = .empty)
    (made : NonemptyGrid spatial x → SpatialMake x) : rootHalfPass x := by
  cases h : hasMaterial x
  · exact Or.inl h
  · have live := (hasMaterial_iff x).mp h
    exact Or.inr ((six_four_half_spatialMake_iff x ⟨live,outside⟩).mp (made live))

private theorem rootsMaskOutside (x : Skeleton sixFour) (z : Fin 4) (q : Fin 6) (h : 3 ≤ q.val) :
    sixCutMask x .front z q = .empty := by
  simp [sixCutMask, Side.keeps, Nat.not_lt_of_ge h]

private theorem rootsMaskFlip (q : Fin 6) : Side.front.keeps q = !Side.back.keeps q := by
  have eq : ∀ q : Fin 6, Side.front.keeps q = !Side.back.keeps q := by decide
  exact eq q

private theorem rootsMaskSwap (a b : Skeleton sixFour) :
    sixCutMask (swap spatial a b .front) .front = cut spatial a .front ∧
    sixCutMask (swap spatial a b .front) .back = cut spatial b .back := by
  constructor
  · funext z q
    change (if Side.front.keeps q then
      (if Side.front.keeps q then cut spatial a .front z q else cut spatial b .back z q)
      else .empty) = cut spatial a .front z q
    cases keep : Side.front.keeps q
    · simp only [Bool.false_eq_true, ite_false]
      exact (cut_spatial_confined a .front z q keep).symm
    · simp only [ite_true]
  · funext z q
    change (if Side.back.keeps q then (if Side.front.keeps q then cut spatial a .front z q
      else cut spatial b .back z q) else .empty) = cut spatial b .back z q
    rw [rootsMaskFlip q]
    cases keep : Side.back.keeps q
    · simp only [Bool.false_eq_true, ite_false]
      exact (cut_spatial_confined b .back z q keep).symm
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]

private theorem rootsAtSeam {x : Skeleton sixFour} (live : NonemptyGrid spatial x)
    (front : rootHalfPass (sixCutMask x .front)) (back : rootHalfPass (rotate (sixCutMask x .back) 3)) :
    rootCheck6 x = true := by
  apply (rootTest x).mpr
  refine ⟨live,Or.inr ⟨0,?_⟩⟩
  rw [rootSeamPass, rootsRotateZero, Nat.zero_add, ← rootsMaskBack]
  exact ⟨front,back⟩

private theorem rootsPlain {x : Skeleton sixFour} (made : SpatialMake x)
    (clear : ∀ z q, x z q ≠ .C) : rootCheck6 x = true := by
  apply (rootTest x).mpr
  refine ⟨made_nonempty made, Or.inl ⟨?_,controllable_stable _ (six_four_closure_K _ made)⟩⟩
  cases h : hasCell x .C
  · rfl
  · obtain ⟨z,q,hit⟩ := (hasCell_iff x .C).mp h
    exact (clear z q hit).elim

private theorem rootsBlankHalf (x : Skeleton sixFour) (blank : ∀ z q, x z q = .empty) : rootHalfPass x := by
  left
  cases hit : hasMaterial x
  · rfl
  · obtain ⟨z,q,live⟩ := (hasMaterial_iff x).mp hit
    exact (live (blank z q)).elim

private theorem rootsCheckConfined {x : Skeleton sixFour} (side : Side)
    (confined : ∀ z q, side.keeps q = false → x z q = .empty) (made : SpatialMake x) : rootCheck6 x = true := by
  have same : sixCutMask x side = x := by
    funext z q
    cases keep : side.keeps q
    · exact (ite_eq_right (by simp only [keep, Bool.false_eq_true, not_false_eq_true])).trans (confined z q keep).symm
    · exact ite_eq_left keep
  cases side with
  | front =>
    apply rootsAtSeam (made_nonempty made)
    · exact rootFrontPassOfMake (rootsMaskOutside x) (fun _ => same.symm ▸ made)
    · apply rootsBlankHalf
      intro z q
      have gone : ∀ z q, sixCutMask x .back z q = .empty := by
        intro z q
        cases kept : Side.back.keeps q
        · simp [sixCutMask, kept]
        · simp [sixCutMask, kept, confined z q (by simp [rootsMaskFlip q, kept])]
      exact gone z _
  | back =>
    apply rootsAtSeam (made_nonempty made)
    · apply rootsBlankHalf
      intro z q
      cases kept : Side.front.keeps q
      · simp [sixCutMask, kept]
      · have gone : Side.back.keeps q = false := by
          cases h : Side.back.keeps q <;> simp [rootsMaskFlip q, h] at kept ⊢
        simp [sixCutMask, kept, confined z q gone]
    · rw [rootsMaskBack]
      apply rootFrontPassOfMake (rootsMaskOutside (rotate x 3))
      rw [← rootsMaskBack, same]
      exact fun _ => rootsRotateMake x 3 made

private def RootsSolid (x : Skeleton sixFour) : Prop :=
  ∀ (z : Fin 4) (q : Fin 6), 0 < z.val → x z q ≠ .empty →
    x ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ q ≠ .empty

private theorem rootsMaskSolid (x : Skeleton sixFour) (side : Side) (solid : RootsSolid x) :
    RootsSolid (sixCutMask x side) := by
  intro z q above live
  cases keep : side.keeps q
  · exact (live (by simp only [sixCutMask, keep, Bool.false_eq_true, ite_false])).elim
  · simpa only [sixCutMask, keep, ite_true] using solid z q above (by simpa only [sixCutMask, keep, ite_true] using live)

private theorem rootsMaskA (x : Skeleton sixFour) (side : Side) (rules : A x) : A (sixCutMask x side) := by
  intro q
  cases keep : side.keeps q
  · have blank : admissible ((List.finRange 4).map (fun _ => Role.empty)) = true := by decide
    simpa only [sixCutMask, keep, Bool.false_eq_true, ite_false] using blank
  · simpa only [sixCutMask, keep, ite_true] using rules q

-- A cut may have an arbitrary input in `SixFourRoot`. Rule A of the output
-- supplies the floor under row-one crystals, including cells that landed there.
private theorem rootsSettledHalfGrounded (input : Skeleton sixFour) (side : Side)
    (confined : ∀ p, Grid.raw .empty input p ≠ .empty → side.keeps p.q = true)
    (rules : A (spatialF input)) : G (spatialF input) := by
  let raw := Grid.raw Role.empty input
  let out := Grid.raw Role.empty (spatialF input)
  let groups := adhesionGroups raw 4
  let fixed := stationaryGroups groups
  let Walk (p : Site 6) := Reaches (occupied out 4) (supportWalk out) (·.z == 0) p
  obtain ⟨rank, ranked⟩ := highSupportRank_of_half raw side confined
  have preserve (g : Group 6) (hg : g ∈ fixed) (a : Site 6) (ha : a ∈ g) :
      a ∈ occupied out 4 ∧ out a = raw a := spatialF_fixed_site input (List.mem_flatten.mpr ⟨g,hg,ha⟩)
  have flatWalk (g : Group 6) (hg : g ∈ fixed) {a b : Site 6} (ha : a ∈ g) (hb : b ∈ g)
      (tail : Walk b) : Walk a :=
    walk_of_group_connection raw out 4 4 _ (stationaryGroups_subset groups hg) (preserve g hg) ha hb tail
  have floor (p : Site 6) (live : p ∈ occupied out 4) (z : p.z = 0) : Walk p := .seed live (by simp [z])
  have foot (q : Fin 6) (hit : out ⟨1,q⟩ = .C) : out ⟨0,q⟩ ≠ .empty := by
    intro blank
    obtain ⟨t,ht,ordinary,_⟩ := ((admissible_iff_column_rules _).mp rules).2.2.1
      1 (by decide) q hit (by decide) blank
    have eq : t = 0 := by omega
    subst t
    change out ⟨0,q⟩ = .N at ordinary
    rw [blank] at ordinary
    cases ordinary
  have walkLow (g : Group 6) (hg : g ∈ fixed) {a : Site 6} (ha : a ∈ g)
      (low : ∃ p ∈ g, p.z ≤ 1) : Walk a := by
    obtain ⟨p,hp,low⟩ := low
    by_cases ground : ∃ b ∈ g, b.z = 0
    · obtain ⟨b,hb,zb⟩ := ground
      exact flatWalk g hg ha hb (floor b (preserve g hg b hb).1 zb)
    by_cases tall : ∃ b ∈ g, 1 < b.z
    · obtain ⟨b,hb,zb⟩ := tall
      obtain ⟨q,c1,_,crystal,_⟩ := adhesionGroup_crosses_level raw 4 1
        (stationaryGroups_subset groups hg) hp hb low zb
      have one := preserve g hg ⟨1,q⟩ c1
      have zero : (⟨0,q⟩ : Site 6) ∈ occupied out 4 :=
        (occupied_iff _ _ _).mpr ⟨by change 0 < 4; decide,foot q (one.2.trans crystal)⟩
      exact flatWalk g hg ha c1 (.step one.1 (by simp [supportWalk, lowerStep]) (floor ⟨0,q⟩ zero rfl))
    rcases stationaryGroups_supported groups hg with seed | ⟨h,hh,_,supports⟩
    · obtain ⟨b,hb,zb⟩ := List.any_eq_true.mp seed
      exact (ground ⟨b,hb,beq_iff_eq.mp zb⟩).elim
    · obtain ⟨u,hu,contact⟩ := List.any_eq_true.mp supports
      obtain ⟨v,hv,edge⟩ := List.any_eq_true.mp contact
      have zu : u.z ≤ 1 := Nat.le_of_not_gt (fun h => tall ⟨u,hu,h⟩)
      have step := beq_iff_eq.mp (Bool.and_eq_true_iff.mp edge).2
      have zv : v.z = 0 := by omega
      exact flatWalk g hg ha hu (.step (preserve g hg u hu).1
        (Bool.or_eq_true_iff.mpr (Or.inr edge)) (floor v (preserve h hh v hv).1 zv))
  have paths (fuel : Nat) : ∀ g ∈ fixed, rank g = fuel → ∀ a ∈ g, Walk a := by
    induction fuel using Nat.strongRecOn with
    | ind fuel ih =>
      intro g hg level a ha
      by_cases low : ∃ p ∈ g, p.z ≤ 1
      · exact walkLow g hg ha low
      rcases stationaryGroups_supported groups hg with seed | ⟨h,hh,apart,supports⟩
      · obtain ⟨b,hb,zb⟩ := List.any_eq_true.mp seed
        exact (low ⟨b,hb,by have := beq_iff_eq.mp zb; omega⟩).elim
      obtain ⟨u,hu,contact⟩ := List.any_eq_true.mp supports
      obtain ⟨v,hv,edge⟩ := List.any_eq_true.mp contact
      have descend : Walk v := by
        by_cases hLow : ∃ p ∈ h, p.z ≤ 1
        · exact walkLow h hh hv hLow
        · have drop := ranked g h (stationaryGroups_subset groups hg) (stationaryGroups_subset groups hh)
            (fun p hp => Nat.le_of_not_gt (fun bad => low ⟨p,hp,by omega⟩))
            (fun p hp => Nat.le_of_not_gt (fun bad => hLow ⟨p,hp,by omega⟩))
            (by simp [supportEdge, apart, supports])
          exact ih (rank h) (level ▸ drop) h hh rfl v hv
      exact flatWalk g hg ha hu (.step (preserve g hg u hu).1 (Bool.or_eq_true_iff.mpr (Or.inr edge)) descend)
  have seed : supportSeed out false = (·.z == 0) := by
    funext p
    simp [supportSeed]
  apply grounded_of_walks
  intro p hp
  have reach := collapse_walk_of_fixed_paths sixFour raw 4 false (fun a ha _ => by
    obtain ⟨g,hg,member⟩ := List.mem_flatten.mp ha
    change Reaches (occupied out 4) (supportWalk out) (supportSeed out false) a
    rw [seed]
    exact paths (rank g) g hg rfl a member) hp
  change Reaches (occupied out 4) (supportWalk out) (supportSeed out false) p at reach
  rw [seed] at reach
  exact reach

private theorem rootsCutStableOfOutputA (x : Skeleton sixFour) (side : Side) (rules : A (cut spatial x side)) :
    Stable (cut spatial x side) := by
  let raw := Grid.raw Role.empty x
  let mask : Raw 6 Role := fun p => if side.keeps p.q then raw p else .empty
  let y : Skeleton sixFour := fun z q => removeBroken mask (fusionGroups raw 4) ⟨z.val,q⟩
  have prep : Grid.raw .empty y = removeBroken mask (fusionGroups raw 4) := by
    funext p
    by_cases inside : p.z < 4
    · exact dite_eq_left inside
    · have zero : mask p = .empty := by simp [mask, raw, Grid.raw, inside]
      rw [show Grid.raw .empty y p = .empty from dite_eq_right inside]
      exact ((removeBroken_eq_or_empty _ _ _).elim (·.trans zero) id).symm
  have eq : cut spatial x side = spatialF y := by
    change collapse sixFour .empty id mask 4 (fusionGroups raw 4) = spatialF y
    rw [collapse_spatial_prepared, spatialF, prep]
  rw [eq] at rules ⊢
  apply grounded_stable _ (rootsSettledHalfGrounded y side ?_ rules)
  intro p live
  rw [prep] at live
  cases keep : side.keeps p.q
  · have zero : mask p = .empty := by simp [mask, keep]
    exact (live ((removeBroken_eq_or_empty _ _ _).elim (·.trans zero) id)).elim
  · rfl

private theorem rootsSolidPass (x : Skeleton sixFour) (solid : RootsSolid x) (rules : A x) : rootHalfPass x := by
  right
  apply (acceptsHalf6_iff x).mpr
  refine ⟨grounded_stable _ (solid_columns_grounded _ solid), rules, Or.inl ?_⟩
  have passed : peelLeftPass x = true := by
    cases verdict : peelLeftPass x
    · obtain ⟨z,hz,above,_,live,foot,_⟩ := peelLeftPass_failure_hangs x verdict
      exact (solid ⟨z,hz⟩ 1 above live foot).elim
    · rfl
  exact Bool.or_eq_true_iff.mpr (Or.inl passed)

private theorem rootsCrystallizeSolid (x : Skeleton sixFour) (color : Color) :
    RootsSolid (crystallize spatial color x) := by
  intro z q _ live
  let f (i : Nat) := (occupied (Grid.raw Role.empty x) 4).any (fun p => i ≤ p.z)
  have code (t : Fin 4) (p : Fin 6) : crystallize spatial color x t p =
      if f t.val && (x t p == .empty || x t p == .P) then .C else x t p := rfl
  have full : f z.val = true := by
    rw [code] at live
    split at live
    · rename_i yes
      exact (Bool.and_eq_true_iff.mp yes).1
    · exact List.any_eq_true.mpr ⟨⟨z.val,q⟩,
        (occupied_iff _ _ _).mpr ⟨z.isLt, by simpa only [Grid.raw, z.isLt, dite_true] using live⟩, by simp⟩
  obtain ⟨p,hp,over⟩ := List.any_eq_true.mp full
  have fullLower : f (z.val - 1) = true := List.any_eq_true.mpr ⟨p,hp,
    decide_eq_true (Nat.le_trans (Nat.sub_le _ _) (of_decide_eq_true over))⟩
  rw [code, fullLower]
  cases x ⟨z.val - 1, _⟩ q <;> decide

private theorem rootsRotateSolid (x : Skeleton sixFour) (k : Nat) (solid : RootsSolid x) :
    RootsSolid (rotate x k) :=
  fun z q above live => solid z (unturnCol (c := sixFour) q k) above live

private theorem rootsRotateA (x : Skeleton sixFour) (k : Nat) (rules : A x) :
    A (rotate x k) := fun q => rules (unturnCol (c := sixFour) q k)

private theorem rootsCheckCrystallize (x : Skeleton sixFour) (color : Color)
    (made : SpatialMake (crystallize spatial color x)) : rootCheck6 (crystallize spatial color x) = true := by
  let y := crystallize spatial color x
  have solid := rootsCrystallizeSolid x color
  have rules := spatialMake_implies_A y made
  exact rootsAtSeam (made_nonempty made)
    (rootsSolidPass _ (rootsMaskSolid y .front solid) (rootsMaskA y .front rules))
    (rootsSolidPass _ (rootsRotateSolid _ 3 (rootsMaskSolid y .back solid))
      (rootsRotateA _ 3 (rootsMaskA y .back rules)))

private theorem rootsCheckBase {x : Skeleton sixFour} (base : Base spatial x) : rootCheck6 x = true := by
  apply rootsPlain (.base base)
  intro z q crystal
  rcases base.2 z q with empty | ⟨_,ordinary⟩
  · rw [show spatial.role (x z q) = x z q from rfl, crystal] at empty
    cases empty
  · rw [show spatial.role (x z q) = x z q from rfl, crystal] at ordinary
    cases ordinary

private theorem rootsTailMade {r x : Skeleton sixFour} {pins : Nat}
    (made : SpatialMake r) (tail : TailForm r x pins) : SpatialMake x := by
  induction tail with
  | zero chain => exact stackAppend_preserves_spatialMake made chain
  | step _ chain ih =>
    exact stackAppend_preserves_spatialMake
      (.unary .pin ih (pin_nonempty_of_K _ (six_four_closure_K _ ih) (made_nonempty ih))) chain

private theorem rootsMaskWindow (x : Skeleton sixFour)
    (bad : ForbiddenWindow6 (sixCutMask x .front) 0 1 2) : ForbiddenWindow6 x 0 1 2 := by
  have q0 (z : Fin 4) : sixCutMask x .front z 0 = x z 0 := rfl
  have q1 (z : Fin 4) : sixCutMask x .front z 1 = x z 1 := rfl
  have q2 (z : Fin 4) : sixCutMask x .front z 2 = x z 2 := rfl
  refine ⟨bad.flanks, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | simpa only [q0,q1,q2] using bad.middleGround | simpa only [q0,q1,q2] using bad.middleLow |
      simpa only [q0,q1,q2] using bad.middleGap | simpa only [q0,q1,q2] using bad.leftGround |
      simpa only [q0,q1,q2] using bad.leftLow | simpa only [q0,q1,q2] using bad.leftTop |
      simpa only [q0,q1,q2] using bad.rightFull | simpa only [q0,q1,q2] using bad.rightPin |
      simpa only [q0,q1,q2] using bad.rightTop | simpa only [q0,q1,q2] using bad.obstruction

private theorem rootsMaskMirror (x : Skeleton sixFour) :
    mirror6 (sixCutMask x .front) = sixCutMask (mirror6 x) .front := by
  have keep : ∀ q : Fin 6, Side.front.keeps (mirrorCol6 q) = Side.front.keeps q := by decide
  funext z q
  exact congrArg (fun h => if h then mirror6 x z q else .empty) (keep q)

private theorem rootsFrontOfStable (x : Skeleton sixFour) (made : SpatialMake x)
    (steady : Stable (sixCutMask x .front)) : rootHalfPass (sixCutMask x .front) := by
  let h := sixCutMask x .front
  cases material : hasMaterial h
  · exact Or.inl material
  · right
    have half : StandardHalf6 h := ⟨(hasMaterial_iff _).mp material,rootsMaskOutside x⟩
    have rules := rootsMaskA x .front (spatialMake_implies_A _ made)
    apply (acceptsHalf6_iff h).mpr
    refine ⟨steady,rules,?_⟩
    cases peel : peelB h
    · have permitted (y : Skeleton sixFour) (built : SpatialMake y)
          (form : bilateralFailure6 (sixCutMask y .front) = true) :
          (bilateralFailure6 (sixCutMask y .front) && bilateralB (sixCutMask y .front)) = true := by
        refine Bool.and_eq_true_iff.mpr ⟨form,?_⟩
        cases flag : bilateralB (sixCutMask y .front)
        · have test : sixFourForbidden (sixCutMask y .front) = true := by
            rw [sixFourForbidden_eq_not_bilateralB _ form, flag]
            decide
          exact (spatialMake_avoids_forbiddenWindow6 y built 0 1 2
            (rootsMaskWindow y (forbiddenWindow6_of_test _ test))).elim
        · rfl
      rcases bilateral_failure_shape h half steady rules peel with direct | reflected
      · exact Or.inr (Or.inl (permitted x made direct))
      · change bilateralFailure6 (mirror6 (sixCutMask x .front)) = true at reflected
        rw [rootsMaskMirror] at reflected
        right
        right
        change (bilateralFailure6 (mirror6 (sixCutMask x .front)) && bilateralB (mirror6 (sixCutMask x .front))) = true
        rw [rootsMaskMirror]
        exact permitted (mirror6 x) (spatialMake_mirror6 x made) reflected
    · exact Or.inl rfl

private theorem rootsCheckSwapOutput (a b : Skeleton sixFour) (side : Side)
    (made : SpatialMake (swap spatial a b side)) : rootCheck6 (swap spatial a b side) = true := by
  have check (a b : Skeleton sixFour) (made : SpatialMake (swap spatial a b .front)) :
      rootCheck6 (swap spatial a b .front) = true := by
    let x := swap spatial a b .front
    obtain ⟨front,back⟩ := rootsMaskSwap a b
    have rules := spatialMake_implies_A x made
    have steadyA : Stable (sixCutMask x .front) := by
      have good := rootsMaskA x .front rules
      change A (sixCutMask (swap spatial a b .front) .front) at good
      rw [front] at good
      change Stable (sixCutMask (swap spatial a b .front) .front)
      rw [front]
      exact rootsCutStableOfOutputA a .front good
    have steadyB : Stable (sixCutMask x .back) := by
      have good := rootsMaskA x .back rules
      change A (sixCutMask (swap spatial a b .front) .back) at good
      rw [back] at good
      change Stable (sixCutMask (swap spatial a b .front) .back)
      rw [back]
      exact rootsCutStableOfOutputA b .back good
    apply rootsAtSeam (made_nonempty made) (rootsFrontOfStable x made steadyA)
    rw [rootsMaskBack]
    apply rootsFrontOfStable (rotate x 3) (rootsRotateMake x 3 made)
    rw [← rootsMaskBack]
    exact (rootsRotateStable _ 3).mpr steadyB
  cases side with
  | front => exact check a b made
  | back =>
    rw [swap_back_eq_front] at made ⊢
    exact check b a made

/-- Every manufacturable member of the six-column root family passes the root check. -/
theorem rootCheck6_complete_of_sixFourRoot (r : Skeleton sixFour) (root : SixFourRoot r)
    (made : SpatialMake r) : rootCheck6 r = true := by
  induction root with
  | base feed => exact rootsCheckBase feed
  | @cut x side => exact rootsCheckConfined side (cut_spatial_confined x side) made
  | @swap x y side => exact rootsCheckSwapOutput x y side made
  | @crystallize color x => exact rootsCheckCrystallize x color made
  | @rotate x turns prior ih =>
    have original := rootsRotateMake (rotate x turns) (6 - turns % 6) made
    rw [rotate_cancel] at original
    rw [rootCheck6_rotate]
    exact ih original

/-- The leaf of a manufactured tail can be chosen with a successful root check. -/
theorem spatialMake_six_four_checked_tailForm (x : Skeleton sixFour) (made : SpatialMake x) :
    ∃ r k, SixFourRoot r ∧ SpatialMake r ∧ rootCheck6 r = true ∧ TailForm r x k := by
  obtain ⟨r,k,root,built,tail⟩ := (spatialMake_six_four_tailForm x).mp made
  exact ⟨r,k,root,built,rootCheck6_complete_of_sixFourRoot r root built,tail⟩

/-! ## 尾针预算与地面来源改写 -/

private def rootCrystalSites (x : Skeleton sixFour) : List (Fin 4 × Fin 6) :=
  ((List.finRange 4).flatMap fun z => (List.finRange 6).map fun q => (z, q)).filter
    fun p => x p.1 p.2 == .C

private def rootFirstCrystals (x : Skeleton sixFour) : List (Fin 4 × Fin 6) :=
  (rootCrystalSites x).filter fun p => !(List.finRange 4).any (fun z => z.val < p.1.val && x z p.2 == .C)

private theorem rootCrystalSitesMem (x : Skeleton sixFour) (p : Fin 4 × Fin 6) :
    p ∈ rootCrystalSites x ↔ x p.1 p.2 = .C := by
  obtain ⟨z,q⟩ := p
  simp [rootCrystalSites, List.mem_flatMap, List.mem_map]

private theorem rootLeMin {xs : List Nat} {k fallback : Nat} (lower : k ≤ fallback)
    (entries : ∀ z ∈ xs, k ≤ z) : k ≤ xs.min?.getD fallback := by
  cases eq : xs.min? with
  | none => exact lower
  | some v => exact entries _ (List.min?_mem eq)

/-- A surviving crystal above the clock supplies the upper-row term of the six-column budget. -/
theorem tailForm_le_tailDepthBound6_of_high_crystal {r x : Skeleton sixFour} {p : Nat}
    (tail : TailForm r x p) (shallow : p ≤ 1) (high : ∃ z q, p < z.val ∧ x z q = .C) :
    p ≤ tailDepthBound6 x := by
  obtain ⟨z,q,above,crystal⟩ := high
  apply le_tailDepthBound6 _ shallow
  let heights := (rootCrystalSites x).map (·.1.val)
  let caps := (rootFirstCrystals x).map fun p => p.1.val - ordinaryBelow x p.1 p.2 - holeBelow x p.1 p.2
  change p ≤ min (heights.min?.getD 4) (min (heights.max?.getD 0 - 1) (caps.min?.getD 4))
  have defaultLe : p ≤ 4 := by omega
  refine Nat.le_min.mpr ⟨rootLeMin defaultLe ?_, Nat.le_min.mpr ⟨?_,rootLeMin defaultLe ?_⟩⟩
  · intro v hv
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hv
    exact tailForm_pin_le_crystal tail s.1 s.2 ((rootCrystalSitesMem x s).mp hs)
  · have hz : z.val ∈ heights := List.mem_map.mpr ⟨(z,q),(rootCrystalSitesMem x _).mpr crystal,rfl⟩
    have le := List.le_max?_getD_of_mem (k := 0) hz
    omega
  · intro v hv
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hv
    exact tailForm_pin_le_column_cap tail s.1 s.2 ((rootCrystalSitesMem x s).mp (List.mem_filter.mp hs).1)

private def floorSource6 (x : Skeleton sixFour) (top : Fin 4) : Skeleton sixFour := fun z q =>
  if x top q = .C then
    if z.val < top.val then .P else if z = top then .C else .empty
  else .empty

private theorem floorSourceSolid (x : Skeleton sixFour) (top : Fin 4) : RootsSolid (floorSource6 x top) := by
  intro z q above live
  by_cases crystal : x top q = .C
  · have under : z.val ≤ top.val := by
      apply Nat.le_of_not_gt
      intro high
      have away : z ≠ top := fun eq => (Nat.ne_of_gt high) (congrArg Fin.val eq)
      exact live (by simp [floorSource6, crystal, away, Nat.not_lt.mpr (Nat.le_of_lt high)])
    have lower : z.val - 1 < top.val := by omega
    simp [floorSource6, crystal, lower]
  · exact (live (by simp [floorSource6, crystal])).elim

private theorem floorSourceA (x : Skeleton sixFour) (top : Fin 4) : A (floorSource6 x top) := by
  have valid : ∀ t : Fin 4, admissible ((List.finRange 4).map fun z =>
      if z.val < t.val then Role.P else if z = t then .C else .empty) = true := by decide +kernel
  intro q
  by_cases crystal : x top q = .C
  · simpa only [floorSource6, crystal, ite_true] using valid top
  · change admissible ((List.finRange 4).map fun z => floorSource6 x top z q) = true
    simp only [floorSource6, crystal, ite_false]
    decide

private theorem floorSourceChecked (x : Skeleton sixFour) (top : Fin 4) (q : Fin 6)
    (marked : x top q = .C) : rootCheck6 (floorSource6 x top) = true := by
  let r := floorSource6 x top
  have live : NonemptyGrid spatial r := ⟨top,q, by simp [r, floorSource6, spatial, marked]⟩
  have solid := floorSourceSolid x top
  have rules := floorSourceA x top
  exact rootsAtSeam live
    (rootsSolidPass _ (rootsMaskSolid r .front solid) (rootsMaskA r .front rules))
    (rootsSolidPass _ (rootsRotateSolid _ 3 (rootsMaskSolid r .back solid))
      (rootsRotateA _ 3 (rootsMaskA r .back rules)))

private theorem floorSourcePrefix {start x : Skeleton sixFour} {k : Nat} (tail : TailForm start x k)
    (top : Fin 4) (clock : top.val = k) (positive : 0 < k) (onlyRow : ∀ z q, x z q = .C → z = top) :
    ColumnPrefix (floorSource6 x top) x := by
  intro q
  by_cases crystal : x top q = .C
  · have cap := tailForm_pin_le_column_cap tail top q crystal
    have ordinary : ordinaryBelow x top q = 0 := by omega
    have holes : holeBelow x top q = 0 := by omega
    refine ⟨top.val + 1, by exact top.isLt, ?_, fun z hit => ?_⟩
    · intro z
      by_cases low : z.val < top.val
      · have inside : z.val < top.val + 1 := by omega
        have notOrdinary : x z q ≠ .N := by
          intro value
          change ((List.range top.val).filter (fun i => Grid.raw .empty x ⟨i,q⟩ == .N)).length = 0 at ordinary
          have member : z.val ∈ (List.range top.val).filter (fun i => Grid.raw .empty x ⟨i,q⟩ == .N) :=
            List.mem_filter.mpr ⟨List.mem_range.mpr low, by simp [Grid.raw, z.isLt, value]⟩
          rw [List.length_eq_zero_iff.mp ordinary] at member
          contradiction
        have notBlank : x z q ≠ .empty := by
          intro value
          have hit : (List.range top.val).any (fun i => Grid.raw .empty x ⟨i,q⟩ == .empty) = true :=
            List.any_eq_true.mpr ⟨z.val,List.mem_range.mpr low,by simp [Grid.raw, z.isLt, value]⟩
          simp [holeBelow, hit] at holes
        have notCrystal : x z q ≠ .C := fun hit => (Nat.ne_of_lt low) (congrArg Fin.val (onlyRow z q hit))
        have pin : x z q = .P := by cases h : x z q <;> simp_all
        simp [floorSource6, crystal, low, inside, pin]
      · by_cases atTop : z = top
        · subst z
          simp [floorSource6, crystal]
        · have diff : z.val ≠ top.val := fun h => atTop (Fin.ext h)
          have above : ¬ z.val < top.val + 1 := by omega
          simp [floorSource6, crystal, low, atTop, above]
    · rw [onlyRow z q hit]
      omega
  · refine ⟨0, Nat.zero_le _, fun z => by simp [floorSource6, crystal], fun z hit => ?_⟩
    exact (crystal ((onlyRow z q hit) ▸ hit)).elim

private theorem floorClockRaw (x : Skeleton sixFour) (top : Fin 4) (p : Site 6) :
    Grid.raw .empty (pinClockPrefix x top.val) p =
      if p.z ≤ top.val && Grid.raw .empty x p != .C then Grid.raw .empty x p else .empty := by
  by_cases inside : p.z < 4
  · change (if h : p.z < 4 then pinClockPrefix x top.val ⟨p.z,h⟩ p.q else .empty) = _
    rw [dite_eq_left inside]
    rfl
  · have above : ¬ p.z ≤ top.val := by have := top.isLt; omega
    simp [Grid.raw, inside, above]

private theorem floorSourceAppendable {r x : Skeleton sixFour} (controls : K x) (pref : ColumnPrefix r x)
    (top : Fin 4) (onlyRow : ∀ z q, x z q = .C → z = top)
    (grounded : G (pinClockPrefix x top.val)) (noOrdinary : ∀ p : Site 6, Grid.raw .empty r p ≠ .N) :
    AppendableDelta r x := by
  let raw := Grid.raw Role.empty x
  let prior := Grid.raw Role.empty r
  let delta := deltaRaw r x
  have noC := columnPrefix_delta_crystal_free pref
  refine ⟨pref, noC, ?_⟩
  intro g hg
  obtain ⟨p, hp⟩ := adhesionGroup_has_site delta 4 hg
  have row (q : Site 6) (hq : q ∈ g) : q.z = p.z :=
    adhesionGroups_crystal_free_single_layer delta 4 (fun p _ => noC p) hg q hq p hp
  have source (p : Site 6) (hp : p ∈ occupied delta 4) : p ∈ occupied raw 4 ∧ delta p = raw p := by
    obtain ⟨cap, live⟩ := (occupied_iff _ _ _).mp hp
    have value : delta p = raw p := by
      change (if prior p = .empty then raw p else .empty) = _
      split
      · rfl
      · exact False.elim (live (ite_eq_right (by assumption)))
    exact ⟨(occupied_iff _ _ _).mpr ⟨cap, value ▸ live⟩, value⟩
  have walkFloor (view : Raw 6 Role)
      (relabel : ∀ p ∈ occupied view 4, view p = raw p)
      (clear : ∀ a : Site 6, a.z = p.z → view a ≠ .C) (withPin : Bool)
      {a : Site 6} (path : Reaches (occupied view 4) (supportWalk view) (supportSeed view withPin) a)
      (inside : a ∈ g) : ∃ p ∈ g, p.z = 0 ∨ raw {p with z := p.z - 1} ≠ .empty := by
    induction path with
    | @seed v hv seed =>
      rcases Bool.or_eq_true_iff.mp seed with bottom | pin
      · exact ⟨v, inside, Or.inl (beq_iff_eq.mp bottom)⟩
      · have atPin : raw v = .P := (relabel v hv).symm.trans (beq_iff_eq.mp (Bool.and_eq_true_iff.mp pin).2)
        have live := (source v (adhesionGroups_occupied delta 4 hg inside)).1
        have test := List.all_eq_true.mp (Bool.and_eq_true_iff.mp controls).1 v live
        change (raw v != .P || v.z == 0 || raw {v with z := v.z - 1} != .empty) = true at test
        exact ⟨v, inside, by simpa [atPin] using test⟩
    | @step a b aa edge path ih =>
      have bb := reaches_domain path
      rcases Bool.or_eq_true_iff.mp edge with bonded | below
      · have aNo := clear a (row a inside)
        have flat : view a != .empty && view b != .empty && view a != .P && view b != .P &&
            a.z == b.z && ringAdjacent a.q b.q = true := by
          simpa [connected, aNo] using bonded
        have sameRow : a.z = b.z := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp flat).1).2
        have bNo := clear b (sameRow.symm.trans (row a inside))
        have bNonempty := ((occupied_iff _ _ _).mp bb).2
        have bNoPin : view b ≠ .P := by
          have data := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp flat).1).1
          simpa using (Bool.and_eq_true_iff.mp data).2
        have bOrd : view b = .N := by cases h : view b <;> simp_all
        have bRaw : raw b = .N := (relabel b bb).symm.trans bOrd
        obtain ⟨cap, _⟩ := (occupied_iff _ _ _).mp bb
        have empty : prior b = .empty := by
          apply Classical.byContradiction
          intro live
          exact noOrdinary b ((columnPrefix_keeps pref b live).symm.trans bRaw)
        have bDelta : delta b = raw b := ite_eq_left empty
        have bLive : b ∈ occupied delta 4 := (occupied_iff _ _ _).mpr ⟨cap, by rw [bDelta, bRaw]; decide⟩
        have aDelta := (source a (adhesionGroups_occupied delta 4 hg inside)).2
        have connect : connected delta b a = true := by
          rw [connected_symmetric delta b a]
          simpa only [connected, aDelta, bDelta, ← relabel a aa, ← relabel b bb] using bonded
        have pathWithin : ConnectedIn (occupied delta 4) (connected delta) b a :=
          .step bLive connect (.seed (adhesionGroups_occupied delta 4 hg inside) (by simp))
        exact ih (adhesionGroups_closed delta 4 hg inside pathWithin)
      · have aligned : a.q = b.q := beq_iff_eq.mp (Bool.and_eq_true_iff.mp below).1
        have single : a.z = b.z + 1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp below).2
        have step : b.z = a.z - 1 := by omega
        have eq : b = {a with z := a.z - 1} := by
          cases a
          cases b
          rw [Site.mk.injEq]
          exact ⟨step, aligned.symm⟩
        have live := ((occupied_iff _ _ _).mp bb).2
        exact ⟨a, inside, Or.inr (eq ▸ ((relabel b bb) ▸ live))⟩
  have pLive := (source p (adhesionGroups_occupied delta 4 hg hp)).1
  have pRole : raw p ≠ .C := ((source p (adhesionGroups_occupied delta 4 hg hp)).2) ▸ noC p
  by_cases low : p.z ≤ top.val
  · let lowShape := pinClockPrefix x top.val
    let view := Grid.raw Role.empty lowShape
    have reads (v : Site 6) : view v = if v.z ≤ top.val && raw v != .C then raw v else .empty :=
      floorClockRaw x top v
    have live : p ∈ occupied view 4 := by
      obtain ⟨cap,h⟩ := (occupied_iff _ _ _).mp pLive
      exact (occupied_iff _ _ _).mpr ⟨cap, by simpa [reads, low, pRole] using h⟩
    have path := grounded_walk_in lowShape grounded view 4 (fun _ h => ⟨h,rfl⟩) live
    have seed : supportSeed view false = (·.z == 0) := by funext s; simp [supportSeed]
    apply walkFloor view _ _ false (seed.symm ▸ path) hp
    · intro v hv
      rw [reads]
      split
      · rfl
      · exact ((((occupied_iff _ _ _).mp hv).2) (by rw [reads, ite_eq_right (by assumption)])).elim
    · intro v _
      rw [reads]
      split <;> rename_i h
      · simpa using (Bool.and_eq_true_iff.mp h).2
      · decide
  · have path := controllable_walk_in x controls raw 4 (fun _ h => ⟨h,rfl⟩) pLive
    apply walkFloor raw (fun _ _ => rfl) _ true path hp
    intro v atRow hit
    have cap : v.z < 4 := by
      rw [atRow]
      exact ((occupied_iff _ _ _).mp pLive).1
    have crystal : x ⟨v.z,cap⟩ v.q = .C := by simpa [raw, Grid.raw, cap] using hit
    have equal := congrArg Fin.val (onlyRow ⟨v.z,cap⟩ v.q crystal)
    exact low (by change v.z = top.val at equal; omega)

/-- When every surviving crystal comes from the ground, rebuild its pin spine as a checked root. -/
theorem sixFour_zero_pin_of_all_ground_crystals {r x : Skeleton sixFour} {k : Nat}
    (made : SpatialMake r) (tail : TailForm r x k) (positive : 0 < k)
    (onlyRow : ∀ z q, x z q = .C → z.val = k) :
    ∃ r', SpatialMake r' ∧ rootCheck6 r' = true ∧ TailForm r' x 0 := by
  classical
  have target := rootsTailMade made tail
  by_cases crystal : ∃ z q, x z q = .C
  · obtain ⟨top,q,hit⟩ := crystal
    have check := floorSourceChecked x top q hit
    have built := rootCheck6_sound _ check
    have clock := onlyRow top q hit
    have same (z : Fin 4) (q : Fin 6) (hit : x z q = .C) : z = top :=
      Fin.ext ((onlyRow z q hit).trans clock.symm)
    have low : G (pinClockPrefix x top.val) := by
      rw [clock]
      exact pin_clock_prefix_grounded tail (clock ▸ top.isLt)
    have append := floorSourceAppendable (six_four_closure_K _ target) (floorSourcePrefix tail top clock positive same)
      top same low (by
        intro p
        by_cases inside : p.z < 4
        · simp only [Grid.raw, inside, dite_true, floorSource6]
          split
          · split
            · decide
            · split <;> decide
          · decide
        · simp [Grid.raw, inside])
    exact ⟨_,built,check,.zero ((stackAppend_iff_appendable _ _ (six_four_closure_K _ built)).mpr append)⟩
  · exact ⟨x,target,rootsPlain target (fun z q hit => crystal ⟨z,q,hit⟩),.zero .refl⟩

/-! ## 归约到含顶晶的两针尾部 -/

/-- The remaining reduction is a two-pin tail with a crystal in the top row. -/
def SixFourTwoReduce : Prop :=
  ∀ (r x : Skeleton sixFour), SixFourRoot r → SpatialMake r → TailForm r x 2 →
    (∃ q : Fin 6, x 3 q = .C) →
    ∃ r' p, SpatialMake r' ∧ rootCheck6 r' = true ∧ TailForm r' x p ∧ p ≤ 1

private theorem shallowRootBudget {r x : Skeleton sixFour} {p : Nat}
    (made : SpatialMake r) (checked : rootCheck6 r = true) (tail : TailForm r x p) (shallow : p ≤ 1) :
    ∃ r' n, SpatialMake r' ∧ rootCheck6 r' = true ∧ TailForm r' x n ∧ n ≤ tailDepthBound6 x := by
  classical
  by_cases zero : p = 0
  · exact ⟨r,p,made,checked,tail,by simp [zero]⟩
  by_cases high : ∃ z q, p < z.val ∧ x z q = .C
  · exact ⟨r,p,made,checked,tail,tailForm_le_tailDepthBound6_of_high_crystal tail shallow high⟩
  have onlyRow (z : Fin 4) (q : Fin 6) (hit : x z q = .C) : z.val = p := by
    have le := tailForm_pin_le_crystal tail z q hit
    have ge := Nat.le_of_not_gt (fun h => high ⟨z,q,h,hit⟩)
    omega
  obtain ⟨root,built,pass,trail⟩ := sixFour_zero_pin_of_all_ground_crystals made tail (Nat.pos_of_ne_zero zero) onlyRow
  exact ⟨root,0,built,pass,trail,Nat.zero_le _⟩

/-- Every checked tail outside the two-pin, top-crystal case fits the inverse search budget. -/
theorem sixFour_tail_budget_of_not_two_high {r x : Skeleton sixFour} {pins : Nat}
    (made : SpatialMake r) (checked : rootCheck6 r = true) (tail : TailForm r x pins)
    (ordinaryCase : ¬ (pins = 2 ∧ ∃ q : Fin 6, x 3 q = .C)) :
    ∃ r' p, SpatialMake r' ∧ rootCheck6 r' = true ∧ TailForm r' x p ∧ p ≤ tailDepthBound6 x := by
  classical
  by_cases shallow : pins ≤ 1
  · exact shallowRootBudget made checked tail shallow
  have onlyRow (z : Fin 4) (q : Fin 6) (hit : x z q = .C) : z.val = pins := by
    have lower := tailForm_pin_le_crystal tail z q hit
    have upper := z.isLt
    apply Nat.le_antisymm _ lower
    apply Nat.le_of_not_gt
    intro high
    have clock : pins = 2 := by omega
    have top : z = 3 := Fin.ext (by change z.val = 3; omega)
    exact ordinaryCase ⟨clock,q,top ▸ hit⟩
  obtain ⟨root,built,pass,trail⟩ := sixFour_zero_pin_of_all_ground_crystals made tail (by omega) onlyRow
  exact ⟨root,0,built,pass,trail,Nat.zero_le _⟩

private theorem sixFourCheckedBudget (twoReduce : SixFourTwoReduce) (x : Skeleton sixFour)
    (made : SpatialMake x) :
    ∃ r p, SpatialMake r ∧ rootCheck6 r = true ∧ TailForm r x p ∧ p ≤ tailDepthBound6 x := by
  classical
  obtain ⟨r,k,root,built,checked,tail⟩ := spatialMake_six_four_checked_tailForm x made
  by_cases special : k = 2 ∧ ∃ q : Fin 6, x 3 q = .C
  · obtain ⟨r',p,made',check',tail',one⟩ := twoReduce r x root built (special.1 ▸ tail) special.2
    exact shallowRootBudget made' check' tail' one
  · exact sixFour_tail_budget_of_not_two_high built checked tail special

/-- The single outstanding reduction implies the uniform one-pin bound of Theory III. -/
theorem six_4l_tail_pin_le_one_of_two_reduce (twoReduce : SixFourTwoReduce)
    (x : Skeleton sixFour) (made : SpatialMake x) :
    ∃ r p, SpatialMake r ∧ rootCheck6 r = true ∧ TailForm r x p ∧ p ≤ 1 := by
  obtain ⟨r,p,built,checked,tail,budget⟩ := sixFourCheckedBudget twoReduce x made
  exact ⟨r,p,built,checked,tail,Nat.le_trans budget (b6_le_one x)⟩

/-- The explicit witness rules out a uniform zero-pin bound for checked roots. -/
theorem six_4l_tail_pin_exact_of_two_reduce (twoReduce : SixFourTwoReduce) :
    (∀ x : Skeleton sixFour, SpatialMake x →
      ∃ r p, SpatialMake r ∧ rootCheck6 r = true ∧ TailForm r x p ∧ p ≤ 1) ∧
    SpatialMake witness6q4l ∧
    (∃ r, SpatialMake r ∧ rootCheck6 r = true ∧ TailForm r witness6q4l 1) ∧
    ¬ ∃ r, SpatialMake r ∧ rootCheck6 r = true ∧ TailForm r witness6q4l 0 := by
  have upper := six_4l_tail_pin_le_one_of_two_reduce twoReduce
  have noZero : ¬ ∃ r, SpatialMake r ∧ rootCheck6 r = true ∧ TailForm r witness6q4l 0 := by
    rintro ⟨r,made,checked,tail⟩
    have hit : witness6q4l 2 0 = .C := rfl
    have crystal : r 2 0 = .C := by
      cases tail with
      | zero chain => exact stackAppend_crystal_source chain 2 0 hit
    exact witness6q4l_minimum_pin.2 ⟨r,six_four_closure_K _ made,
      rootCheck6_implies_stableSplit6_of_crystal checked ⟨2,0,crystal⟩,tail⟩
  refine ⟨upper,witness6q4l_make,?_,noZero⟩
  obtain ⟨r,p,made,checked,tail,shallow⟩ := upper witness6q4l witness6q4l_make
  have positive : p ≠ 0 := fun zero => noZero ⟨r,made,checked,zero ▸ tail⟩
  have one : p = 1 := by omega
  exact ⟨r,made,checked,one ▸ tail⟩

/-- The checker and manufacturing agree once the exceptional two-pin tail can be reduced. -/
theorem solveSixFour_iff_of_two_reduce (twoReduce : SixFourTwoReduce) (x : Skeleton sixFour) :
    solveSixFour x = true ↔ SpatialMake x := by
  refine ⟨solveSixFour_sound x,?_⟩
  intro made
  obtain ⟨r,p,built,checked,tail,budget⟩ := sixFourCheckedBudget twoReduce x made
  exact solveSixFour_complete_of_tail six_four_closure_K built checked tail budget

/-- The conditional spatial decision procedure also applies to labeled shapes. -/
theorem solveSixFour_make_iff_of_two_reduce (twoReduce : SixFourTwoReduce) (x : Shape sixFour) :
    solveSixFour (erase x) = true ↔ Make x :=
  (solveSixFour_iff_of_two_reduce twoReduce (erase x)).trans (make_iff_spatialMake x).symm

def decidableSpatialMake_six_4l_of_two_reduce (twoReduce : SixFourTwoReduce) (x : Skeleton sixFour) :
    Decidable (SpatialMake x) := decidable_of_iff (solveSixFour x = true) (solveSixFour_iff_of_two_reduce twoReduce x)

def decidableMake_six_4l_of_two_reduce (twoReduce : SixFourTwoReduce) (x : Shape sixFour) :
    Decidable (Make x) := decidable_of_iff (solveSixFour (erase x) = true) (solveSixFour_make_iff_of_two_reduce twoReduce x)

end TMAM
