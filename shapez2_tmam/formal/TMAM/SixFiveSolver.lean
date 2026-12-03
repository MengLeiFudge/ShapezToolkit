import TMAM.SixFiveDoubleSlotSeam
import TMAM.SixFiveCleanSlot
import TMAM.SixFiveHalfLocal
import TMAM.SixFiveProjection
import TMAM.SixFiveForbidden

namespace TMAM

set_option backward.isDefEq.respectTransparency true

/-- A stable manufactured target without a cap crystal needs at most one tail pin. -/
theorem six_5l_no_top_crystal_le_one (x : Skeleton sixFive) (made : SpatialMake x)
    (stable : Stable x) (noTop : ∀ q, x 4 q ≠ .C) :
    ∃ r p, SixFiveRoot r ∧ SpatialMake r ∧ TailForm r x p ∧ p ≤ 1 :=
  six_5l_no_top_crystal_le_one_of_clean sixFive_cleanSlot_reduce x made stable noTop

/-- The remaining tail bound needed for completeness in the presence of a cap crystal. -/
def SixFiveTwoPinBound : Prop :=
  ∀ x : Skeleton sixFive, SpatialMake x → Stable x →
    ∃ r p, SixFiveRoot r ∧ SpatialMake r ∧ TailForm r x p ∧ p ≤ 2

private def front65 (x : Skeleton sixFive) : Skeleton sixFive := stripMask x .front
private def rear65 (x : Skeleton sixFive) : Skeleton sixFive := rotate (stripMask x .back) 3

private def leftSpineCheck65 (x : Skeleton sixFive) : Bool := leftSkeletons65.any (sameGrid x)

private theorem leftSpineCheck65_iff (x : Skeleton sixFive) :
    leftSpineCheck65 x = true ↔ NonKSkeletonLeft65 x := by
  simp [leftSpineCheck65, List.any_eq_true, sameGrid_iff, ← mem_leftSkeletons65]

/-- Test the two equal spine orientations at each of the three native seams. -/
def sameSpineV3Check65 (x : Skeleton sixFive) : Bool := (List.finRange 3).any fun k =>
  let y := rotate x k.val
  let a := front65 y
  let b := rear65 y
  (leftSpineCheck65 a && leftSpineCheck65 b) || (leftSpineCheck65 (mirror65 a) && leftSpineCheck65 (mirror65 b))

theorem sameSpineV3Check65_iff (x : Skeleton sixFive) : sameSpineV3Check65 x = true ↔ SameSpineV3 x := by
  change _ ↔ ∃ k : Fin 3, let y := rotate x k.val; let a := front65 y; let b := rear65 y;
    (NonKSkeletonLeft65 a ∧ NonKSkeletonLeft65 b) ∨
      (NonKSkeletonLeft65 (mirror65 a) ∧ NonKSkeletonLeft65 (mirror65 b))
  simp [sameSpineV3Check65, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, leftSpineCheck65_iff]

private def ruleCheck65 (x : Skeleton sixFive) : Bool :=
  (List.finRange 6).all fun q => admissible ((List.finRange 5).map fun z => x z q)

private theorem ruleCheck65_iff (x : Skeleton sixFive) : ruleCheck65 x = true ↔ A x := by
  simp [ruleCheck65, A]

private def stableCheck65 (x : Skeleton sixFive) : Bool := sameGrid (spatialF x) x

private theorem stableCheck65_iff (x : Skeleton sixFive) : stableCheck65 x = true ↔ Stable x :=
  sameGrid_iff _ _

private theorem noMaterial65 {x : Skeleton sixFive} (empty : hasMaterial x = false) (z : Fin 5) (q : Fin 6) :
    x z q = .empty := Classical.byContradiction fun live =>
  Bool.noConfusion (empty.symm.trans ((hasMaterial_iff _).mpr ⟨z,q,live⟩))

private theorem noCrystal65 {x : Skeleton sixFive} (free : hasCell x .C = false) (z : Fin 5) (q : Fin 6) :
    x z q ≠ .C := fun crystal => Bool.noConfusion (free.symm.trans ((hasCell_iff _ _).mpr ⟨z,q,crystal⟩))

private theorem rotateLive65 {x : Skeleton sixFive} (live : NonemptyGrid spatial x) (k : Nat) :
    NonemptyGrid spatial (rotate x k) := by
  obtain ⟨z,q,h⟩ := live
  refine ⟨z,turnCol q k,?_⟩
  change x z (unturnCol (turnCol q k) k) ≠ .empty
  rwa [unturn_turn]

private theorem rotateMade65 {x : Skeleton sixFive} (made : SpatialMake x) (k : Nat) : SpatialMake (rotate x k) :=
  .unary (.rotate k) made (rotateLive65 (made_nonempty made) k)

private theorem rotateAdd65 (x : Skeleton sixFive) (a b : Nat) : rotate (rotate x a) b = rotate x (a+b) := by
  funext z q
  change x z (unturnCol (unturnCol q b) a) = x z (unturnCol q (a+b))
  congr 1
  apply turnCol_injective (a+b)
  rw [turnCol_add, turn_unturn, turn_unturn, turn_unturn]

private theorem rotateMod65 (x : Skeleton sixFive) (a b : Nat) (eq : a % 6 = b % 6) : rotate x a = rotate x b := by
  funext z q
  change x z ⟨(q.val+6-a%6)%6,_⟩ = x z ⟨(q.val+6-b%6)%6,_⟩
  simp only [eq]

private theorem rotateZero65 (x : Skeleton sixFive) : rotate x 0 = x := by
  funext z q
  have same : ∀ q : Fin 6, unturnCol (c := sixFive) q 0 = q := by decide
  exact congrArg (x z) (same q)

private theorem exchangeHalves65 (x : Skeleton sixFive) :
    front65 (rotate x 3) = rear65 x ∧ rear65 (rotate x 3) = front65 x := by
  have sides : ∀ q : Fin 6, Side.front.keeps q = Side.back.keeps (unturnCol (c := sixFive) q 3) := by decide
  have twice : ∀ q : Fin 6, unturnCol (c := sixFive) (unturnCol q 3) 3 = q := by decide
  constructor <;> funext z q
  · change (if Side.front.keeps q then x z (unturnCol q 3) else .empty) =
      (if Side.back.keeps (unturnCol q 3) then x z (unturnCol q 3) else .empty)
    rw [sides]
  · change (if Side.back.keeps (unturnCol q 3) then x z (unturnCol (unturnCol q 3) 3) else .empty) =
      (if Side.front.keeps q then x z q else .empty)
    rw [← sides, twice]

private theorem frontOutside65 (x : Skeleton sixFive) (z : Fin 5) (q : Fin 6) (outside : 3 ≤ q.val) :
    front65 x z q = .empty := by
  have off : ∀ q : Fin 6, 3 ≤ q.val → Side.front.keeps q = false := by decide
  simp [front65, stripMask, off q outside]

private def splitCheck65 (halfCheck : Skeleton sixFive → Bool) (h : Skeleton sixFive) : Bool :=
  !hasMaterial h || (stableCheck65 h && halfCheck h)

private def rootCheck65 (halfCheck : Skeleton sixFive → Bool) (x : Skeleton sixFive) : Bool :=
  stableCheck65 x && (List.finRange 3).any fun k =>
    let y := rotate x k.val
    splitCheck65 halfCheck (front65 y) && splitCheck65 halfCheck (rear65 y)

private theorem splitCheck65_sound {halfCheck : Skeleton sixFive → Bool}
    (sound : ∀ h, Half65 h → halfCheck h = true → SpatialMake h) {x : Skeleton sixFive}
    (check : splitCheck65 halfCheck (front65 x) = true) :
    (∀ z q, front65 x z q = .empty) ∨ (Stable (front65 x) ∧ SpatialMake (front65 x)) := by
  rcases Bool.or_eq_true_iff.mp check with blank | ready
  · exact Or.inl (noMaterial65 (by simpa only [Bool.not_eq_true'] using blank))
  obtain ⟨steady, accept⟩ := Bool.and_eq_true_iff.mp ready
  cases live : hasMaterial (front65 x)
  · exact Or.inl (noMaterial65 live)
  · exact Or.inr ⟨(stableCheck65_iff _).mp steady,
      sound _ ⟨(hasMaterial_iff _).mp live, frontOutside65 x⟩ accept⟩

private theorem rootCheck65_sound {halfCheck : Skeleton sixFive → Bool}
    (sound : ∀ h, Half65 h → halfCheck h = true → SpatialMake h) {x : Skeleton sixFive}
    (live : NonemptyGrid spatial x) (check : rootCheck65 halfCheck x = true) : SpatialMake x ∧ Stable x := by
  obtain ⟨steady,seams⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨k,_,ok⟩ := List.any_eq_true.mp seams
  let y := rotate x k.val
  let a := front65 y
  let b := stripMask y .back
  have choices : splitCheck65 halfCheck a = true ∧ splitCheck65 halfCheck (rear65 y) = true :=
    Bool.and_eq_true_iff.mp ok
  have rear := choices.2
  rw [← (exchangeHalves65 y).1] at rear
  have yLive := rotateLive65 live k.val
  have tags : ∀ q : Fin 6, Side.back.keeps q = !Side.front.keeps q := by decide
  have aIn : ∀ z q, Side.front.keeps q = false → a z q = .empty := by
    intro z q h; simp [a,front65,stripMask,h]
  have bIn : ∀ z q, Side.back.keeps q = false → b z q = .empty := by
    intro z q h; simp [b,stripMask,h]
  have merge : mergeHalves a b = y := by
    funext z q
    cases h : Side.front.keeps q <;> simp [a,b,front65,stripMask,mergeHalves,h,tags q]
  have aBlank (empty : ∀ z q, a z q = .empty) : b = y := by
    funext z q
    cases h : Side.front.keeps q
    · simp [b,stripMask,tags q,h]
    · have blank : y z q = .empty := by simpa [a,front65,stripMask,h] using empty z q
      simp [b,stripMask,tags q,h,blank]
  have bBlank (empty : ∀ z q, b z q = .empty) : a = y := by
    funext z q
    cases h : Side.front.keeps q
    · have blank : y z q = .empty := by simpa [b,stripMask,tags q,h] using empty z q
      simp [a,front65,stripMask,h,blank]
    · simp [a,front65,stripMask,h]
  have backReady : (∀ z q, b z q = .empty) ∨ (Stable b ∧ SpatialMake b) := by
    have eq : front65 (rotate y 3) = rotate b 3 := (exchangeHalves65 y).1
    have facts := splitCheck65_sound sound rear
    rw [eq] at facts
    rcases facts with bEmpty | ⟨bStable,bMade⟩
    · left
      intro z q
      have h := bEmpty z (turnCol q 3)
      change b z (unturnCol (turnCol q 3) 3) = .empty at h
      rwa [unturn_turn] at h
    · exact Or.inr ⟨rotate_cancel b 3 ▸ stable_rotate65 (rotate b 3) 3 bStable,
        rotate_cancel b 3 ▸ rotateMade65 bMade 3⟩
  have made : SpatialMake y := by
    rcases splitCheck65_sound sound choices.1 with aEmpty | ⟨aStable,aMade⟩ <;>
      rcases backReady with bEmpty | ⟨bStable,bMade⟩
    · obtain ⟨z,q,present⟩ := yLive
      exact (present ((congrFun (congrFun (bBlank bEmpty).symm z) q).trans (aEmpty z q))).elim
    · exact aBlank aEmpty ▸ bMade
    · exact bBlank bEmpty ▸ aMade
    · exact merge ▸ strip_make_merge_stable a b aMade bMade aStable bStable aIn bIn
  exact ⟨rotate_cancel x k.val ▸ rotateMade65 made (6-k.val%6),(stableCheck65_iff x).mp steady⟩

private def ReadyHalf65 (h : Skeleton sixFive) : Prop := Stable h ∧ (NonemptyGrid spatial h → SpatialMake h)

private theorem rotateReady65 {h : Skeleton sixFive} (ready : ReadyHalf65 h) (k : Nat) :
    ReadyHalf65 (rotate h k) := by
  refine ⟨stable_rotate65 _ k ready.1, fun live => rotateMade65 (ready.2 ?_) k⟩
  exact rotate_cancel h k ▸ rotateLive65 live (6-k%6)

private theorem cutReady65 (x : Skeleton sixFive) (made : SpatialMake x) (side : Side) :
    ReadyHalf65 (cut spatial x side) := by
  have steady := sixFive_cut_stable x (spatialMake_implies_A x made) side
  refine ⟨steady, fun live => ?_⟩
  change SpatialMake (Unary.apply spatial (.cut side) x)
  exact MakeWith.unary (m := spatial) (.cut side) made live

private theorem crystalColumnsPacked65 (x : Skeleton sixFive) (color : Color) (z : Fin 5) (q : Fin 6)
    (_pos : 0 < z.val) (live : crystallize spatial color x z q ≠ .empty) :
    crystallize spatial color x ⟨z.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ q ≠ .empty := by
  let raw := Grid.raw Role.empty x
  let filled (row : Nat) := (occupied raw 5).any (fun p => row ≤ p.z)
  have high : filled z.val = true := by
    by_cases h : x z q = .empty
    · change (if filled z.val && (x z q == .empty || x z q == .P) then Role.C else x z q) ≠ .empty at live
      cases test : filled z.val
      · simp [test,h] at live
      · rfl
    · exact List.any_eq_true.mpr ⟨⟨z.val,q⟩, (occupied_iff _ _ _).mpr
        ⟨z.isLt,fun empty => h ((dite_eq_left z.isLt).symm.trans empty)⟩, decide_eq_true (Nat.le_refl _)⟩
  obtain ⟨p,existsAt,reach⟩ := List.any_eq_true.mp high
  have lowerFilled : filled (z.val-1) = true := List.any_eq_true.mpr
    ⟨p,existsAt,decide_eq_true (Nat.le_trans (Nat.sub_le _ _) (of_decide_eq_true reach))⟩
  let lower : Fin 5 := ⟨z.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩
  change (if filled (z.val-1) && (x lower q == .empty || x lower q == .P) then Role.C else x lower q) ≠ .empty
  cases x lower q <;> simp [lowerFilled]

private theorem packedFront65 (x : Skeleton sixFive) (good : A x)
    (solid : ∀ (z : Fin 5) q, 0 < z.val → x z q ≠ .empty →
      x ⟨z.val-1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ q ≠ .empty) :
    ReadyHalf65 (front65 x) := by
  let side := Side.front
  let h := stripMask x side
  have packed (z : Fin 5) (q : Fin 6) (pos : 0 < z.val) (live : h z q ≠ .empty) :
      h ⟨z.val-1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ q ≠ .empty := by
    cases keep : side.keeps q
    · exact (live (by simp [h,stripMask,keep])).elim
    · simpa [h,stripMask,keep] using solid z q pos (by simpa [h,stripMask,keep] using live)
  have steady := grounded_stable h (solid_columns_grounded h packed)
  have front (half : Half65 h) : SpatialMake h := by
    refine sixFive_peel_spatialMake h half ?_ steady ?_
    · intro q
      cases keep : side.keeps q
      · have blank : admissible ((List.finRange 5).map (fun _ => Role.empty)) = true := by decide
        simpa [h,stripMask,keep] using blank
      · simpa [h,stripMask,keep] using good q
    · apply Bool.or_eq_true_iff.mpr
      left
      let raw := Grid.raw Role.empty h
      change ((List.range 5).all fun z =>
        if 0 < z && raw ⟨z-1,1⟩ == .empty && (raw ⟨z,1⟩ != .empty && raw ⟨z,1⟩ != .P)
        then _ else true) = true
      apply List.all_eq_true.mpr
      intro z within
      split
      · rename_i needs
        have fit := List.mem_range.mp within
        obtain ⟨low,mat⟩ := Bool.and_eq_true_iff.mp needs
        obtain ⟨pos,gap⟩ := Bool.and_eq_true_iff.mp low
        have live : h ⟨z,fit⟩ 1 ≠ .empty := fun empty =>
          bne_iff_ne.mp (Bool.and_eq_true_iff.mp mat).1 ((dite_eq_left fit).trans empty)
        have below : z-1 < 5 := by omega
        exact (packed ⟨z,fit⟩ 1 (of_decide_eq_true pos) live ((dite_eq_left below).symm.trans (beq_iff_eq.mp gap))).elim
      · rfl
  exact ⟨steady,fun live => front ⟨live,frontOutside65 x⟩⟩

private theorem packedPair65 (x : Skeleton sixFive) (good : A x)
    (solid : ∀ (z : Fin 5) q, 0 < z.val → x z q ≠ .empty →
      x ⟨z.val-1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ q ≠ .empty) :
    ReadyHalf65 (front65 x) ∧ ReadyHalf65 (rear65 x) :=
  ⟨packedFront65 x good solid, (exchangeHalves65 x).1 ▸
    packedFront65 (rotate x 3) (fun q => good (unturnCol q 3)) (fun z q pos => solid z (unturnCol q 3) pos)⟩

private theorem rootParts65 {x : Skeleton sixFive} (root : SixFiveRoot x) :
    ∃ k : Nat, ReadyHalf65 (front65 (rotate x k)) ∧ ReadyHalf65 (rear65 (rotate x k)) := by
  have confined (h : Skeleton sixFive) (side : Side) (ready : ReadyHalf65 h)
      (inside : ∀ z q, side.keeps q = false → h z q = .empty) :
      ReadyHalf65 (stripMask h .front) ∧ ReadyHalf65 (stripMask h .back) := by
    have both (s : Side) : ReadyHalf65 (stripMask h s) := by
      by_cases same : s = side
      · subst s
        have eq : stripMask h side = h := by
          funext z q; cases keep : side.keeps q <;> simp [stripMask,keep,inside]
        exact eq.symm ▸ ready
      · have blank (z q) : stripMask h s z q = .empty := by
          cases keep : s.keeps q
          · simp [stripMask,keep]
          · have opposite : ∀ (s t : Side) (q : Fin 6), s ≠ t → s.keeps q = true → t.keeps q = false := by
              intro s t; cases s <;> cases t <;> decide
            simp [stripMask,keep,inside z q (opposite s side q same keep)]
        refine ⟨grounded_stable _ (grounded_of_walks _ ?_), fun ⟨z,q,live⟩ => (live (blank z q)).elim⟩
        intro p mem
        obtain ⟨fit,live⟩ := (occupied_iff _ _ _).mp mem
        exact (live ((dite_eq_left fit).trans (blank ⟨p.z,fit⟩ p.q))).elim
    exact ⟨both _,both _⟩
  have merged (a b : Skeleton sixFive) (readyA : ReadyHalf65 a) (readyB : ReadyHalf65 b)
      (aIn : ∀ z q, Side.front.keeps q = false → a z q = .empty)
      (bIn : ∀ z q, Side.back.keeps q = false → b z q = .empty) :
      ReadyHalf65 (front65 (mergeHalves a b)) ∧ ReadyHalf65 (rear65 (mergeHalves a b)) := by
    have tags : ∀ q : Fin 6, Side.back.keeps q = !Side.front.keeps q := by decide
    have ea : front65 (mergeHalves a b) = a := by
      funext z q; cases keep : Side.front.keeps q <;> simp [front65,stripMask,mergeHalves,keep,aIn]
    have eb : stripMask (mergeHalves a b) .back = b := by
      funext z q; cases keep : Side.front.keeps q <;> simp [stripMask,mergeHalves,keep,tags q,bIn]
    exact ⟨ea.symm ▸ readyA, rotateReady65 (eb.symm ▸ readyB) 3⟩
  induction root with
  | @base x feed =>
    have solid (z : Fin 5) q (pos : 0 < z.val) (live : x z q ≠ .empty) :
        x ⟨z.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ q ≠ .empty := by
      rcases feed.2 z q with blank | floor
      · exact (live blank).elim
      · omega
    have good := spatialMake_implies_A x (MakeWith.base feed)
    exact ⟨0,by rw [rotateZero65]; exact packedPair65 x good solid⟩
  | @crystallize x made color live =>
    let y := crystallize spatial color x
    have good := spatialMake_implies_A y (MakeWith.unary (.crystallize color) made live)
    have filled := crystalColumnsPacked65 x color
    exact ⟨0,by rw [rotateZero65]; exact packedPair65 y good filled⟩
  | @cut x made side live =>
    obtain ⟨front,back⟩ := confined _ side (cutReady65 x made side) (cut_spatial_confined x side)
    exact ⟨0,by rw [rotateZero65]; exact ⟨front,rotateReady65 back 3⟩⟩
  | @swap x y mx my side live steady =>
    refine ⟨0,?_⟩
    rw [rotateZero65]
    cases side
    · exact merged _ _ (cutReady65 x mx .front) (cutReady65 y my .back) (cut_spatial_confined x .front) (cut_spatial_confined y .back)
    · exact merged _ _ (cutReady65 y my .front) (cutReady65 x mx .back) (cut_spatial_confined y .front) (cut_spatial_confined x .back)
  | @rotate x root turns ih =>
    obtain ⟨k,ready⟩ := ih
    refine ⟨6-turns%6+k,?_⟩
    rw [← rotateAdd65,rotate_cancel]
    exact ready

private theorem rootCheck65_complete {halfCheck : Skeleton sixFive → Bool}
    (complete : ∀ h, Half65 h → SpatialMake h → halfCheck h = true) {x : Skeleton sixFive}
    (root : SixFiveRoot x) : rootCheck65 halfCheck x = true := by
  obtain ⟨k,ready⟩ := rootParts65 root
  let j : Fin 3 := ⟨k%3,Nat.mod_lt _ (by decide)⟩
  let y := rotate x j.val
  have choose : k%6 = j.val%6 ∨ k%6 = (j.val+3)%6 := by dsimp [j]; omega
  have dy : ReadyHalf65 (front65 y) ∧ ReadyHalf65 (rear65 y) := by
    rcases choose with first | second
    · rw [rotateMod65 x k j.val first] at ready
      exact ready
    · rw [rotateMod65 x k (j.val+3) second, ← rotateAdd65] at ready
      exact ⟨(exchangeHalves65 y).2 ▸ ready.2,(exchangeHalves65 y).1 ▸ ready.1⟩
  have check (w : Skeleton sixFive) (ready : ReadyHalf65 (front65 w)) : splitCheck65 halfCheck (front65 w) = true := by
    cases live : hasMaterial (front65 w)
    · simp [splitCheck65,live]
    · have h := (hasMaterial_iff _).mp live
      simp [splitCheck65,live,(stableCheck65_iff _).mpr ready.1,complete _ ⟨h,frontOutside65 w⟩ (ready.2 h)]
  refine Bool.and_eq_true_iff.mpr ⟨(stableCheck65_iff x).mpr root.stableInv.1,?_⟩
  apply List.any_eq_true.mpr
  refine ⟨j,List.mem_finRange _,Bool.and_eq_true_iff.mpr ⟨check y dy.1,?_⟩⟩
  rw [← (exchangeHalves65 y).1]
  exact check _ ((exchangeHalves65 y).1.symm ▸ dy.2)

/-- Choose each column independently, stopping at the first accepted combination. -/
private def chooseColumns65 {α : Type} : (n : Nat) → (Fin n → List α) → ((Fin n → α) → Bool) → Bool
  | 0, _, accept => accept Fin.elim0
  | n+1, choices, accept => (choices 0).any fun head =>
      chooseColumns65 n (fun q => choices q.succ) (fun tail => accept (Fin.cases head tail))

private theorem chooseColumns65_iff {α : Type} (n : Nat) (choices : Fin n → List α) (accept : (Fin n → α) → Bool) :
    chooseColumns65 n choices accept = true ↔ ∃ col, (∀ q, col q ∈ choices q) ∧ accept col = true := by
  induction n with
  | zero =>
    constructor
    · intro hit; exact ⟨Fin.elim0,fun q => q.elim0,hit⟩
    · rintro ⟨col,_,hit⟩
      have same : col = Fin.elim0 := funext (fun q => q.elim0)
      change accept Fin.elim0 = true
      exact same ▸ hit
  | succ n ih =>
    simp only [chooseColumns65,List.any_eq_true,ih]
    constructor
    · rintro ⟨head,mem,tail,each,hit⟩
      exact ⟨Fin.cases head tail,fun q => Fin.cases mem each q,hit⟩
    · rintro ⟨col,each,hit⟩
      refine ⟨col 0,each 0,fun q => col q.succ,fun q => each q.succ,?_⟩
      have same : Fin.cases (col 0) (fun q => col q.succ) = col :=
        funext (fun q => Fin.cases rfl (fun _ => rfl) q)
      exact same.symm ▸ hit

private def searchPrefixes65 (x : Skeleton sixFive) (check : Skeleton sixFive → Bool) : Bool :=
  chooseColumns65 6 (fun q => (List.range 6).filter fun h => crystalCut x q ≤ h) fun cut =>
    let d := prefixGrid x cut
    hasMaterial d && additionsSupported d x && check d

private theorem searchPrefixes65_iff (x : Skeleton sixFive) (check : Skeleton sixFive → Bool) :
    searchPrefixes65 x check = true ↔
      ∃ d, NonemptyGrid spatial d ∧ AppendableDelta d x ∧ check d = true := by
  rw [searchPrefixes65,chooseColumns65_iff]
  constructor
  · rintro ⟨cut,each,hit⟩
    have pref := prefixGrid_columnPrefix x cut
      (fun q => Nat.le_of_lt_succ (List.mem_range.mp (List.mem_filter.mp (each q)).1))
      (fun q => of_decide_eq_true (List.mem_filter.mp (each q)).2)
    obtain ⟨prefixOk,ok⟩ := Bool.and_eq_true_iff.mp hit
    obtain ⟨live,append⟩ := Bool.and_eq_true_iff.mp prefixOk
    exact ⟨_,(hasMaterial_iff _).mp live,(additionsSupported_iff pref).mp append,ok⟩
  · rintro ⟨d,live,append,ok⟩
    obtain ⟨cut,bound,keeps,rfl⟩ := columnPrefix_exists_cut append.1
    exact ⟨cut,fun q => List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le (bound q)),decide_eq_true (keeps q)⟩,
      by simp [(hasMaterial_iff _).mpr live,(additionsSupported_iff append.1).mpr append,ok]⟩

-- Ground pins and retained crystals constrain each source column before settlement.
private def pinColumns65 (p : Skeleton sixFive) (q : Fin 6) : List (List Role) :=
  admissibleColumns65.filter fun col =>
    ((p 0 q == .P) == (col[0]?.getD .empty != .empty)) &&
    (List.finRange 5).all fun z => p z q != .C || (0 < z.val && col[z.val-1]?.getD .empty == .C)

-- Exact settlement checks the interactions between candidate columns.
private def searchPins65 (p : Skeleton sixFive) (check : Skeleton sixFive → Bool) : Bool :=
  chooseColumns65 6 (pinColumns65 p) fun cols =>
    let y : Skeleton sixFive := fun z q => (cols q)[z.val]?.getD .empty
    sameGrid (pin spatial y) p && check y

private theorem searchPins65_sound {p : Skeleton sixFive} {check : Skeleton sixFive → Bool}
    (hit : searchPins65 p check = true) : ∃ y, pin spatial y = p ∧ check y = true := by
  obtain ⟨cols,_,ok⟩ := (chooseColumns65_iff _ _ _).mp hit
  obtain ⟨exactPin,pass⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨_,(sameGrid_iff _ _).mp exactPin,pass⟩

private theorem searchPins65_complete {y : Skeleton sixFive} {check : Skeleton sixFive → Bool}
    (good : A y) (hit : check y = true) : searchPins65 (pin spatial y) check = true := by
  let col (q : Fin 6) := (List.finRange 5).map (fun z => y z q)
  have read (q : Fin 6) (i : Nat) (fit : i < 5) : (col q)[i]?.getD .empty = y ⟨i,fit⟩ q := by
    simp [col, fit]
  have each (q) : col q ∈ pinColumns65 (pin spatial y) q := by
    apply List.mem_filter.mpr
    refine ⟨(mem_admissibleColumns65 _).mpr ((admissibleCol65_iff_A y).mpr good q),Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
    · rw [read q 0 (by decide)]
      exact beq_iff_eq.mpr (Bool.eq_iff_iff.mpr (by
        simp only [beq_iff_eq,bne_iff_ne]
        exact pin_ground_pin_iff_of_A y good q))
    · apply List.all_eq_true.mpr
      intro z _
      by_cases isC : pin spatial y z q = .C
      · have raw : Grid.raw .empty (pin spatial y) ⟨z.val,q⟩ = .C := (dite_eq_left z.isLt).trans isC
        obtain ⟨pos,source⟩ := pin_crystal_origin y ⟨z.val,q⟩ z.isLt raw
        have within := Nat.lt_of_le_of_lt (Nat.sub_le z.val 1) z.isLt
        simp [isC, show 0 < z.val from pos, read q _ within, Grid.raw, within] at source ⊢
        exact source
      · simp [isC]
  have rebuilt : (fun (z : Fin 5) q => (col q)[z.val]?.getD .empty) = y := by
    funext z q
    exact read q z.val z.isLt
  apply (chooseColumns65_iff _ _ _).mpr
  refine ⟨col,each,?_⟩
  change (sameGrid (pin spatial (fun z q => (col q)[z.val]?.getD .empty)) (pin spatial y) &&
    check (fun z q => (col q)[z.val]?.getD .empty)) = true
  rw [rebuilt,(sameGrid_iff _ _).mpr rfl,hit]
  rfl

private def solveTail65 (halfCheck : Skeleton sixFive → Bool) : Nat → Skeleton sixFive → Bool
  | 0, x => searchPrefixes65 x (rootCheck65 halfCheck)
  | fuel+1, x => searchPrefixes65 x fun d =>
      rootCheck65 halfCheck d || searchPins65 d (solveTail65 halfCheck fuel)

private def topCrystal65 (x : Skeleton sixFive) : Bool := (List.finRange 6).any fun q => x 4 q == .C

/-- Rule A and stability select the exceptional spine branch, the crystal-free
    branch, or the prefix and pin search. The caller supplies the half recognizer. -/
def solveSixFive (halfCheck : Skeleton sixFive → Bool) (x : Skeleton sixFive) : Bool :=
  ruleCheck65 x &&
    if stableCheck65 x then
      if hasCell x .C then solveTail65 halfCheck (if topCrystal65 x then 2 else 1) x
      else hasMaterial x
    else sameSpineV3Check65 x

private theorem invOfStableMade65 {x : Skeleton sixFive} (made : SpatialMake x) (stable : Stable x) :
    SixFiveStableInv x := by
  rcases sixFive_spatialMake_invariant made with inv | spine
  · exact inv
  · exact (sameSpineV3_not_stable spine stable).elim

private theorem solveTail65_sound {halfCheck : Skeleton sixFive → Bool}
    (sound : ∀ h, Half65 h → halfCheck h = true → SpatialMake h) (fuel : Nat) {x : Skeleton sixFive}
    (hit : solveTail65 halfCheck fuel x = true) : SpatialMake x := by
  have append {d t : Skeleton sixFive} (made : SpatialMake d) (check : AppendableDelta d t)
      (stable : Stable d) : SpatialMake t :=
    stackAppend_preserves_spatialMake made ((sixFive_stackAppend_iff_appendable d t (invOfStableMade65 made stable)).mpr check)
  induction fuel generalizing x with
  | zero =>
    obtain ⟨d,live,more,root⟩ := (searchPrefixes65_iff _ _).mp hit
    obtain ⟨made,stable⟩ := rootCheck65_sound sound live root
    exact append made more stable
  | succ fuel ih =>
    obtain ⟨d,live,more,found⟩ := (searchPrefixes65_iff _ _).mp hit
    rcases Bool.or_eq_true_iff.mp found with root | step
    · obtain ⟨made,stable⟩ := rootCheck65_sound sound live root
      exact append made more stable
    · obtain ⟨y,rfl,prev⟩ := searchPins65_sound step
      have built := ih prev
      have stable := controllable_stable _ (sixFive_pin_K_of_A y (spatialMake_implies_A y built))
      have pinMade : SpatialMake (Unary.apply spatial .pin y) := MakeWith.unary .pin built live
      exact append pinMade more stable

/-- Every accepted target has a spatial manufacturing certificate. -/
theorem solveSixFive_sound {halfCheck : Skeleton sixFive → Bool}
    (halfSound : ∀ h, Half65 h → halfCheck h = true → SpatialMake h) (x : Skeleton sixFive)
    (hit : solveSixFive halfCheck x = true) : SpatialMake x := by
  have path := (Bool.and_eq_true_iff.mp hit).2
  split at path
  · rename_i steady
    split at path
    · exact solveTail65_sound halfSound _ path
    · rename_i crystal
      exact (crystal_free_spatialMake_iff x (noCrystal65 (Bool.eq_false_iff.mpr crystal))).mpr
        ⟨(stableCheck65_iff _).mp steady,(hasMaterial_iff _).mp path⟩
  · exact sameSpineV3_spatialMake ((sameSpineV3Check65_iff _).mp path)

private theorem solveTail65_complete {halfCheck : Skeleton sixFive → Bool}
    (halfCorrect : ∀ h, Half65 h → (halfCheck h = true ↔ SpatialMake h))
    {r x : Skeleton sixFive} {pins : Nat} (root : SixFiveRoot r) (tail : TailForm r x pins)
    (crystal : ∃ z q, x z q = .C) (fuel : Nat) (bound : pins ≤ fuel) : solveTail65 halfCheck fuel x = true := by
  have ok := rootCheck65_complete (fun h half => (halfCorrect h half).mpr) root
  induction tail generalizing fuel with
  | zero chain =>
    have append := (sixFive_stackAppend_iff_appendable _ _ root.stableInv).mp chain
    have live := made_nonempty root.made_and_inv.1
    cases fuel with
    | zero => exact (searchPrefixes65_iff _ _).mpr ⟨r,live,append,ok⟩
    | succ n => exact (searchPrefixes65_iff _ _).mpr ⟨r,live,append,Bool.or_eq_true_iff.mpr (Or.inl ok)⟩
  | @step y pins x before chain ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      obtain ⟨z,q,isC⟩ := crystal
      have retained := stackAppend_crystal_source chain z q isC
      have raw : Grid.raw .empty (pin spatial y) ⟨z.val,q⟩ = .C := (dite_eq_left z.isLt).trans retained
      have origin := (pin_crystal_origin y ⟨z.val,q⟩ z.isLt raw).2
      have fit := Nat.lt_of_le_of_lt (Nat.sub_le z.val 1) z.isLt
      have old : y ⟨z.val-1,fit⟩ q = .C := (dite_eq_left fit).symm.trans origin
      have prev := ih ⟨_,q,old⟩ n (by omega)
      have made := solveTail65_sound (fun h half => (halfCorrect h half).mp) n prev
      have good := spatialMake_implies_A y made
      have live : NonemptyGrid spatial (pin spatial y) := ⟨z,q, fun h => Role.noConfusion (retained.symm.trans h)⟩
      have pinMade : SpatialMake (pin spatial y) := MakeWith.unary (m := spatial) .pin made live
      have inv := invOfStableMade65 pinMade (controllable_stable _ (sixFive_pin_K_of_A y good))
      have append := (sixFive_stackAppend_iff_appendable _ _ inv).mp chain
      have candidate : searchPins65 (pin spatial y) (solveTail65 halfCheck n) = true := searchPins65_complete good prev
      exact (searchPrefixes65_iff x _).mpr ⟨pin spatial y,live,append,Bool.or_eq_true_iff.mpr (Or.inr candidate)⟩

/-- The two-pin bound and a complete half test give a complete six-by-five solver. -/
theorem solveSixFive_iff_of_twoPin_and_half (twoPin : SixFiveTwoPinBound) {halfCheck : Skeleton sixFive → Bool}
    (halfCorrect : ∀ h, Half65 h → (halfCheck h = true ↔ SpatialMake h)) (x : Skeleton sixFive) :
    solveSixFive halfCheck x = true ↔ SpatialMake x := by
  refine ⟨solveSixFive_sound (fun h half => (halfCorrect h half).mp) x,?_⟩
  intro made
  have good := (ruleCheck65_iff x).mpr (spatialMake_implies_A x made)
  simp only [solveSixFive,good,Bool.true_and]
  rcases sixFive_spatialMake_invariant made with inv | spine
  · rw [ite_eq_left ((stableCheck65_iff x).mpr inv.1)]
    cases crystal : hasCell x .C
    · simpa [crystal] using (hasMaterial_iff _).mpr (made_nonempty made)
    · simp only [ite_true]
      cases top : topCrystal65 x
      · have noTop : ∀ q, x 4 q ≠ .C := by
          intro q h
          have found : topCrystal65 x = true := List.any_eq_true.mpr ⟨q,List.mem_finRange _,beq_iff_eq.mpr h⟩
          exact Bool.noConfusion (top.symm.trans found)
        obtain ⟨r,p,root,_,tail,bound⟩ := six_5l_no_top_crystal_le_one x made inv.1 noTop
        exact solveTail65_complete halfCorrect root tail ((hasCell_iff _ _).mp crystal) 1 bound
      · obtain ⟨r,p,root,_,tail,bound⟩ := twoPin x made inv.1
        exact solveTail65_complete halfCorrect root tail ((hasCell_iff _ _).mp crystal) 2 bound
  · rw [ite_eq_right (fun stable => sameSpineV3_not_stable spine ((stableCheck65_iff _).mp stable))]
    exact (sameSpineV3Check65_iff _).mpr spine

/-- The same solver recognizes labelled shapes through erasure. -/
theorem solveSixFive_make_iff_of_twoPin_and_half (twoPin : SixFiveTwoPinBound) {halfCheck : Skeleton sixFive → Bool}
    (halfCorrect : ∀ h, Half65 h → (halfCheck h = true ↔ SpatialMake h)) (x : Shape sixFive) :
    solveSixFive halfCheck (erase x) = true ↔ Make x :=
  (solveSixFive_iff_of_twoPin_and_half twoPin halfCorrect (erase x)).trans (make_iff_spatialMake x).symm

def decidableSpatialMake_six_5l (twoPin : SixFiveTwoPinBound) {halfCheck : Skeleton sixFive → Bool}
    (halfCorrect : ∀ h, Half65 h → (halfCheck h = true ↔ SpatialMake h)) (x : Skeleton sixFive) : Decidable (SpatialMake x) :=
  decidable_of_iff (solveSixFive halfCheck x = true) (solveSixFive_iff_of_twoPin_and_half twoPin halfCorrect x)

def decidableMake_six_5l (twoPin : SixFiveTwoPinBound) {halfCheck : Skeleton sixFive → Bool}
    (halfCorrect : ∀ h, Half65 h → (halfCheck h = true ↔ SpatialMake h)) (x : Shape sixFive) : Decidable (Make x) :=
  decidable_of_iff (solveSixFive halfCheck (erase x) = true) (solveSixFive_make_iff_of_twoPin_and_half twoPin halfCorrect x)

end TMAM
