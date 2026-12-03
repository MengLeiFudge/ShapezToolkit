import TMAM.SixFiveColumnDonors
import TMAM.SixFiveCutStable

namespace TMAM

/-- The local constructions keep columns zero through two and put helpers just outside that window. -/
def scaffold65 (core : Skeleton sixFive) (leftCol rightCol : Fin 5 → Role) : Skeleton sixFive :=
  fun z q => if Side.front.keeps q then core z q else
    if q = 5 then leftCol z else if q = 3 then rightCol z else .empty

/-- The three columns beginning at `start`, rotated into the standard front half. -/
def scaffoldHalf65 (x : Skeleton sixFive) (start : Nat) : Skeleton sixFive :=
  stripMask (rotate x (6 - start % 6)) .front

/-- A seam half is either empty or passes the three checks for manufacture by peeling. -/
def ScaffoldHalfReady65 (x : Skeleton sixFive) : Prop :=
  (∀ z q, x z q = .empty) ∨ (A x ∧ Stable x ∧ peels65 x = true)

/-- The two complementary half windows at one of the two cross seams in `_prepare`. -/
def ScaffoldPeel65 (x : Skeleton sixFive) (seam : Nat) : Prop :=
  (seam = 1 ∨ seam = 2) ∧ ScaffoldHalfReady65 (scaffoldHalf65 x seam) ∧
    ScaffoldHalfReady65 (scaffoldHalf65 x (seam + 3))

private theorem localColumns65 : ∀ q : Fin 6, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by decide

private theorem localRotate65_made {x : Skeleton sixFive} (made : SpatialMake x) (k : Nat) :
    SpatialMake (rotate x k) := by
  apply MakeWith.unary (.rotate k) made
  obtain ⟨z,q,live⟩ := made_nonempty made
  refine ⟨z,turnCol q k,?_⟩
  change x z (unturnCol (turnCol q k) k) ≠ .empty
  rwa [unturn_turn]

/-- Explicit column order in the two normalized seam windows. -/
theorem scaffold65_seam_one_columns (core : Skeleton sixFive) (leftCol rightCol : Fin 5 → Role) (z : Fin 5) :
    let x := scaffold65 core leftCol rightCol
    (scaffoldHalf65 x 1 z 0, scaffoldHalf65 x 1 z 1, scaffoldHalf65 x 1 z 2) =
      (core z 1, core z 2, rightCol z) ∧
    (scaffoldHalf65 x 4 z 0, scaffoldHalf65 x 4 z 1, scaffoldHalf65 x 4 z 2) =
      (.empty, leftCol z, core z 0) := ⟨rfl,rfl⟩

theorem scaffold65_seam_two_columns (core : Skeleton sixFive) (leftCol rightCol : Fin 5 → Role) (z : Fin 5) :
    let x := scaffold65 core leftCol rightCol
    (scaffoldHalf65 x 2 z 0, scaffoldHalf65 x 2 z 1, scaffoldHalf65 x 2 z 2) =
      (core z 2, rightCol z, .empty) ∧
    (scaffoldHalf65 x 5 z 0, scaffoldHalf65 x 5 z 1, scaffoldHalf65 x 5 z 2) =
      (leftCol z, core z 0, core z 1) := ⟨rfl,rfl⟩

private theorem scaffoldHalf65_front (x : Skeleton sixFive) (start : Nat) :
    ∀ z q, Side.front.keeps q = false → scaffoldHalf65 x start z q = .empty := by
  intro z q out
  simp [scaffoldHalf65,stripMask,out]

private theorem scaffoldHalf65_back (x : Skeleton sixFive) (start : Nat) :
    ∀ z q, Side.back.keeps q = false → rotate (scaffoldHalf65 x start) 3 z q = .empty := by
  intro z q out
  rcases localColumns65 q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | cases out

private theorem scaffoldHalf65_ready_or_empty (x : Skeleton sixFive) (start : Nat)
    (ok : ScaffoldHalfReady65 (scaffoldHalf65 x start)) :
    (∀ z q, scaffoldHalf65 x start z q = .empty) ∨
      (SpatialMake (scaffoldHalf65 x start) ∧ Stable (scaffoldHalf65 x start)) := by
  rcases ok with empty | ⟨rules,stable,peels⟩
  · exact Or.inl empty
  by_cases live : NonemptyGrid spatial (scaffoldHalf65 x start)
  · have half : Half65 (scaffoldHalf65 x start) := ⟨live,fun z q outside =>
      scaffoldHalf65_front x start z q (by
        change decide (q.val < 6 / 2) = false
        exact decide_eq_false (by omega))⟩
    exact Or.inr ⟨sixFive_peel_spatialMake _ half rules stable peels,stable⟩
  · refine Or.inl (fun z q => Classical.byContradiction fun cell => ?_)
    exact live ⟨z,q,cell⟩

private theorem rejoinScaffoldHalves65 (x : Skeleton sixFive) (seam : Nat) (cross : seam = 1 ∨ seam = 2) :
    rotate (mergeHalves (scaffoldHalf65 x seam) (rotate (scaffoldHalf65 x (seam + 3)) 3)) seam = x := by
  funext z q
  rcases cross with rfl | rfl <;> rcases localColumns65 q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem merge_local65 (x : Skeleton sixFive) (seam : Nat) (prep : ScaffoldPeel65 x seam)
    (live : NonemptyGrid spatial x) : SpatialMake x := by
  obtain ⟨cross,first,second⟩ := prep
  let a := scaffoldHalf65 x seam
  let b := scaffoldHalf65 x (seam+3)
  let back := rotate b 3
  have leftOnly := scaffoldHalf65_front x seam
  have rightOnly := scaffoldHalf65_back x (seam+3)
  have eq : rotate (mergeHalves a back) seam = x := rejoinScaffoldHalves65 x seam cross
  rcases scaffoldHalf65_ready_or_empty x seam first with emptyA | ⟨madeA,stableA⟩ <;>
    rcases scaffoldHalf65_ready_or_empty x (seam+3) second with emptyB | ⟨madeB,stableB⟩
  · obtain ⟨z,q,present⟩ := live
    apply (present ?_).elim
    rw [← eq]
    change (if Side.front.keeps (unturnCol q seam) then a z (unturnCol q seam) else
      b z (unturnCol (unturnCol q seam) 3)) = .empty
    split
    · exact emptyA _ _
    · exact emptyB _ _
  · have onlyB : mergeHalves a back = back := by
      funext z q
      cases keep : Side.front.keeps q
      · simp [mergeHalves,keep]
      · exact (ite_eq_left keep).trans ((emptyA z q).trans
          (rightOnly z q (by rcases localColumns65 q with rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | rfl | cases keep)).symm)
    exact eq ▸ localRotate65_made (onlyB.symm ▸ localRotate65_made madeB 3) seam
  · have onlyA : mergeHalves a back = a := by
      funext z q
      cases keep : Side.front.keeps q
      · have blank : back z q = .empty := emptyB z (unturnCol q 3)
        have outside : a z q = .empty := leftOnly z q keep
        simp [mergeHalves,keep,blank,outside]
      · simp [mergeHalves,keep]
    exact eq ▸ localRotate65_made (onlyA.symm ▸ madeA) seam
  · have joined := strip_make_merge_stable a back madeA (localRotate65_made madeB 3) stableA
      (stable_rotate65 _ 3 stableB) leftOnly rightOnly
    exact eq ▸ localRotate65_made joined seam

/-- The two normalized donors survive the exchange at their original row and column coordinates. -/
theorem scaffold65_spatialMake_of_peel (core : Skeleton sixFive) (leftCol rightCol : Fin 5 → Role)
    (seam : Nat) (prep : ScaffoldPeel65 (scaffold65 core leftCol rightCol) seam)
    (live : NonemptyGrid spatial (scaffold65 core leftCol rightCol)) :
    SpatialMake (scaffold65 core leftCol rightCol) :=
  merge_local65 _ seam prep live

private theorem localFrontSource65 {x : Skeleton sixFive} (live : NonemptyGrid spatial (cut spatial x .front)) :
    NonemptyGrid spatial x := by
  by_cases present : NonemptyGrid spatial x
  · exact present
  let blank : Skeleton sixFive := fun _ _ => .empty
  have eq : x = blank := by
    funext z q
    exact Classical.byContradiction fun cell => present ⟨z,q,cell⟩
  have fixed : Stable blank := grounded_stable _ (solid_columns_grounded blank (by
    intro z q _ cell
    exact (cell rfl).elim))
  have mask : stripMask blank .front = blank := by
    funext z q
    simp [stripMask,blank]
  have cutEq : cut spatial blank .front = blank :=
    (strip_cut_eq_stable_mask _ .front (fun _ _ crystal => Role.noConfusion crystal) (mask.symm ▸ fixed)).trans mask
  rw [eq,cutEq] at live
  obtain ⟨_,_,cell⟩ := live
  exact (cell rfl).elim

private theorem localCut65 {x target : Skeleton sixFive} (made : SpatialMake x)
    (checked : cut spatial x .front = target) (live : NonemptyGrid spatial target) : SpatialMake target := by
  have cutLive : NonemptyGrid spatial (cut spatial x .front) := checked.symm ▸ live
  have cutMade : SpatialMake (cut spatial x .front) := MakeWith.unary (x := x) (.cut .front) made cutLive
  exact checked ▸ cutMade

/-- The checked final cut may break helper crystals and settle the remaining material. -/
theorem sixFive_release_spatialMake (core : Skeleton sixFive) (leftCol rightCol : Fin 5 → Role)
    (seam : Nat) (target : Skeleton sixFive) (prep : ScaffoldPeel65 (scaffold65 core leftCol rightCol) seam)
    (checked : cut spatial (scaffold65 core leftCol rightCol) .front = target)
    (live : NonemptyGrid spatial target) : SpatialMake target :=
  localCut65 (scaffold65_spatialMake_of_peel core leftCol rightCol seam prep
    (localFrontSource65 (x := scaffold65 core leftCol rightCol) (checked.symm ▸ live))) checked live

theorem sixFive_release_make (core : Skeleton sixFive) (leftCol rightCol : Fin 5 → Role)
    (seam : Nat) (target : Shape sixFive) (prep : ScaffoldPeel65 (scaffold65 core leftCol rightCol) seam)
    (checked : cut spatial (scaffold65 core leftCol rightCol) .front = erase target)
    (live : NonemptyGrid spatial (erase target)) : Make target :=
  (make_iff_spatialMake target).mpr (sixFive_release_spatialMake core leftCol rightCol seam _ prep checked live)

/-- Crystal-free helpers can be cut away from an already stable front-half target. -/
theorem sixFive_append_cut_eq (target : Skeleton sixFive) (leftEnd rightEnd : Fin 5 → Role)
    (leftFree : ∀ z, leftEnd z ≠ .C) (rightFree : ∀ z, rightEnd z ≠ .C)
    (half : Half65 target) (fixed : Stable target) :
    cut spatial (scaffold65 target leftEnd rightEnd) .front = target := by
  let x := scaffold65 target leftEnd rightEnd
  have mask : stripMask x .front = target := by
    funext z q
    cases keep : Side.front.keeps q
    · have outside : 3 ≤ q.val := by
        change decide (q.val < 6 / 2) = false at keep
        have := of_decide_eq_false keep
        omega
      simpa [stripMask,show Side.front.keeps q = false from decide_eq_false (by
        change ¬ q.val < 6 / 2; omega)] using (half.2 z q outside).symm
    · change (if Side.front.keeps q then x z q else .empty) = _
      rw [ite_eq_left keep]
      exact ite_eq_left keep
  have crystals (z : Fin 5) (q : Fin 6) (crystal : x z q = .C) : Side.front.keeps q = true := by
    rcases localColumns65 q with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · exact (rightFree z crystal).elim
    · exact Role.noConfusion crystal
    · exact (leftFree z crystal).elim
  exact (strip_cut_eq_stable_mask x .front crystals (mask.symm ▸ fixed)).trans mask

/-- A stable manufactured prefix admits the safe append chain, including prefixes with cyclic support. -/
theorem sixFive_append_spatialMake (pref target : Skeleton sixFive) (leftEnd rightEnd : Fin 5 → Role)
    (made : SpatialMake pref) (prefFixed : Stable pref)
    (delta : AppendableDelta pref (scaffold65 target leftEnd rightEnd))
    (leftFree : ∀ z, leftEnd z ≠ .C) (rightFree : ∀ z, rightEnd z ≠ .C)
    (half : Half65 target) (fixed : Stable target) : SpatialMake target := by
  have inv : SixFiveStableInv pref := by
    rcases sixFive_spatialMake_invariant made with inv | same
    · exact inv
    · exact (sameSpineV3_not_stable same prefFixed).elim
  have chain := (sixFive_stackAppend_iff_appendable _ _ inv).mpr delta
  exact localCut65 (stackAppend_preserves_spatialMake made chain)
    (sixFive_append_cut_eq target leftEnd rightEnd leftFree rightFree half fixed) half.1

theorem sixFive_append_make (pref : Skeleton sixFive) (target : Shape sixFive) (leftEnd rightEnd : Fin 5 → Role)
    (made : SpatialMake pref) (prefFixed : Stable pref)
    (delta : AppendableDelta pref (scaffold65 (erase target) leftEnd rightEnd))
    (leftFree : ∀ z, leftEnd z ≠ .C) (rightFree : ∀ z, rightEnd z ≠ .C)
    (half : Half65 (erase target)) (fixed : Stable (erase target)) : Make target :=
  (make_iff_spatialMake target).mpr (sixFive_append_spatialMake pref _ leftEnd rightEnd made prefFixed
    delta leftFree rightFree half fixed)

/-- The final cut witnesses that the intermediate Pin output is nonempty. -/
theorem sixFive_onePin_spatialMake (pre target : Skeleton sixFive) (made : SpatialMake pre)
    (checked : cut spatial (pin spatial pre) .front = target) (live : NonemptyGrid spatial target) :
    SpatialMake target := by
  have pinnedLive : NonemptyGrid spatial (pin spatial pre) :=
    localFrontSource65 (x := pin spatial pre) (checked.symm ▸ live)
  have pinned := MakeWith.unary (x := pre) .pin made pinnedLive
  exact localCut65 pinned checked live

theorem sixFive_onePin_make (pre : Skeleton sixFive) (target : Shape sixFive) (made : SpatialMake pre)
    (checked : cut spatial (pin spatial pre) .front = erase target) (live : NonemptyGrid spatial (erase target)) :
    Make target :=
  (make_iff_spatialMake target).mpr (sixFive_onePin_spatialMake pre _ made checked live)

end TMAM
