import TMAM.SixFiveHalfDecider
import TMAM.SixFiveCandidateExact

namespace TMAM

local macro "count%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.SixFiveCandidateCount 0 |>.str "TMAM") name.getId.toString)
local macro "decider%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.SixFiveHalfDecider 0 |>.str "TMAM") name.getId.toString)
local macro "closure%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.SixFiveClosure 0 |>.str "TMAM") name.getId.toString)

theorem half65_mirror_iff (h : Skeleton sixFive) : Half65 (mirror65 h) ↔ Half65 h :=
  ⟨fun hh => mirror65_twice h ▸ half65_mirror hh, half65_mirror⟩

theorem spatialMake_mirror65_iff (h : Skeleton sixFive) : SpatialMake (mirror65 h) ↔ SpatialMake h :=
  ⟨fun hh => mirror65_twice h ▸ spatialMake_mirror65 hh, spatialMake_mirror65⟩

theorem A_mirror65_iff (h : Skeleton sixFive) : A (mirror65 h) ↔ A h :=
  ⟨fun hh => mirror65_twice h ▸ A_mirror65 hh, A_mirror65⟩

theorem stable_mirror65_iff (h : Skeleton sixFive) : Stable (mirror65 h) ↔ Stable h :=
  ⟨fun hh => mirror65_twice h ▸ stable_mirror65 hh, stable_mirror65⟩

theorem peels65_mirror (h : Skeleton sixFive) : peels65 (mirror65 h) = peels65 h := by
  unfold peels65
  rw [← peelsRight65_eq_peelsLeft65_mirror h, peelsRight65_eq_peelsLeft65_mirror (mirror65 h),
    mirror65_twice, Bool.or_comm]

/-- Run the constructibility tests in both orientations. -/
def halfDecider65 (h : Skeleton sixFive) : Bool :=
  fiveLayerHalfCheck65 h || fiveLayerHalfCheck65 (mirror65 h)

theorem halfDecider65_mirror (h : Skeleton sixFive) : halfDecider65 (mirror65 h) = halfDecider65 h := by
  simp only [halfDecider65,mirror65_twice,Bool.or_comm]

theorem halfDecider65_sound (h : Skeleton sixFive) (half : Half65 h) (hit : halfDecider65 h = true) : SpatialMake h := by
  rcases Bool.or_eq_true_iff.mp hit with direct | reflected
  · exact fiveLayerHalfCheck65_sound h half direct
  · exact (spatialMake_mirror65_iff h).mp (fiveLayerHalfCheck65_sound _ (half65_mirror half) reflected)

private theorem spine_row₂ (h : Skeleton sixFive) (spine : NonKSkeletonLeft65 h) :
    ∀ q : Fin 6, q.val < 3 → h 2 q ≠ .empty := by
  intro q inside
  have positions : ∀ q : Fin 6, q.val < 3 → q = 0 ∨ q = 1 ∨ q = 2 := by decide
  obtain ⟨_,_,⟨_,_,c,_,_⟩,⟨_,_,_,mid⟩,⟨_,_,_,right,_⟩⟩ := spine
  rcases positions q inside with rfl | rfl | rfl
  · simp [c]
  · rcases mid with n | c <;> first | simp [n] | simp [c]
  · rcases right with n | c <;> first | simp [n] | simp [c]

private theorem reflected_spine_row₂ (h : Skeleton sixFive) (spine : NonKSkeletonLeft65 (mirror65 h)) :
    ∀ q : Fin 6, q.val < 3 → h 2 q ≠ .empty := by
  intro q inside
  have reflects : ∀ q : Fin 6, q.val < 3 → (mirrorCol6 q).val < 3 := by decide
  have twice : ∀ q : Fin 6, mirrorCol6 (mirrorCol6 q) = q := by decide
  simpa only [mirror65,twice] using spine_row₂ _ spine (mirrorCol6 q) (reflects q inside)

private theorem sameSpineV3_row₂ {h : Skeleton sixFive} (spine : SameSpineV3 h) :
    ∀ q : Fin 6, h 2 q ≠ .empty := by
  obtain ⟨k,pair⟩ := spine
  let y := rotate h k.val
  let a := (closure% SplitFront65) y
  let b := (closure% SplitBack65) y
  have liveA : ∀ q : Fin 6, q.val < 3 → a 2 q ≠ .empty := by
    rcases pair with ⟨left,_⟩ | ⟨left,_⟩
    · exact spine_row₂ _ left
    · exact reflected_spine_row₂ _ left
  have liveB : ∀ q : Fin 6, q.val < 3 → b 2 q ≠ .empty := by
    rcases pair with ⟨_,right⟩ | ⟨_,right⟩
    · exact spine_row₂ _ right
    · exact reflected_spine_row₂ _ right
  have liveY (q : Fin 6) : y 2 q ≠ .empty := by
    rcases (count% columns65) q with rfl | rfl | rfl | outside
    · exact liveA 0 (by decide)
    · exact liveA 1 (by decide)
    · exact liveA 2 (by decide)
    · have back : ∀ q : Fin 6, 3 ≤ q.val → q = 3 ∨ q = 4 ∨ q = 5 := by decide
      rcases back q outside with rfl | rfl | rfl
      · exact liveB 0 (by decide)
      · exact liveB 1 (by decide)
      · exact liveB 2 (by decide)
  intro q
  have live := liveY (turnCol (c := sixFive) q k.val)
  change h 2 (unturnCol (turnCol (c := sixFive) q k.val) k.val) ≠ .empty at live
  rwa [unturn_turn] at live

/-- The exceptional unstable shape occupies both halves, so every manufactured half is stable. -/
theorem spatialMake_half65_stable {h : Skeleton sixFive} (half : Half65 h) (made : SpatialMake h) : Stable h := by
  rcases sixFive_spatialMake_invariant made with fixed | spine
  · exact fixed.1
  · exact (sameSpineV3_row₂ spine 3 (half.2 2 3 (by decide))).elim

abbrev HalfKey65 := List Role × List Role × List Role

def gridOfKey65 (key : HalfKey65) : Skeleton sixFive :=
  (count% triple65) key.1 key.2.1 key.2.2

/-- A positive test or one of the three sound obstructions resolves a normalized key. -/
def HalfKeyResolved65 (key : HalfKey65) : Prop :=
  halfDecider65 (gridOfKey65 key) = true ∨
    ForbiddenThreeRow65 (gridOfKey65 key) ∨
    ForbiddenThreeRow65 (mirror65 (gridOfKey65 key)) ∨ ¬ ProjReachable65 (gridOfKey65 key)

/-- Coverage of the exact, duplicate-free list of normalized keys. -/
def HalfKeyCoverage65 : Prop := ∀ key ∈ interfaceCandidates65, HalfKeyResolved65 key

/-- The finite coverage hypothesis is indexed by 69,744 distinct normalized keys. -/
theorem halfKeyCoverage65_exact_domain :
    interfaceCandidates65.Nodup ∧ interfaceCandidates65.length = 69744 ∧
      ∀ l m r, (l,m,r) ∈ interfaceCandidates65 ↔ BidirectionalFailLeft65 l m r :=
  ⟨interfaceCandidates65_nodup,interfaceCandidates65_length,fun l m r =>
    (mem_interfaceCandidates65 l m r).trans (interfaceStable_iff_bidirectionalFailLeft65 l m r)⟩

/-- On a resolved candidate, constructibility agrees with the symmetric test. -/
theorem halfDecider65_of_resolved (key : HalfKey65) (present : key ∈ interfaceCandidates65)
    (resolved : HalfKeyResolved65 key) : halfDecider65 (gridOfKey65 key) = true ↔ SpatialMake (gridOfKey65 key) := by
  obtain ⟨l,m,r⟩ := key
  have normalized := (halfKeyCoverage65_exact_domain.2.2 l m r).mp present
  have half := (bidirectionalFailLeft65_reconstruct l m r normalized).1
  refine ⟨halfDecider65_sound _ half,fun made => ?_⟩
  rcases resolved with pass | forbid | mirrorForbid | unreachable
  · exact pass
  · exact (forbiddenThreeRow65_not_spatialMake _ forbid made).elim
  · exact (forbiddenThreeRow65_mirror_not_spatialMake _ mirrorForbid made).elim
  · exact (not_spatialMake_of_not_projReachable65 _ half unreachable made).elim

/-- Every manufactured non-peelable half is a normalized key or its mirror. -/
theorem half65_normalized_of_not_peels {h : Skeleton sixFive} (half : Half65 h) (made : SpatialMake h)
    (failed : peels65 h = false) :
    ∃ key ∈ interfaceCandidates65, h = gridOfKey65 key ∨ mirror65 h = gridOfKey65 key := by
  obtain ⟨eq,mir,left | right⟩ := bidirectionalFail65_orientation h half
    (spatialMake_implies_A h made) (spatialMake_half65_stable half made) failed
  · exact ⟨_,(halfKeyCoverage65_exact_domain.2.2 _ _ _).mpr left.1,Or.inl eq⟩
  · exact ⟨_,(halfKeyCoverage65_exact_domain.2.2 _ _ _).mpr right.1,Or.inr mir⟩

/-- Resolving the normalized keys suffices for every six-by-five half. -/
theorem halfDecider65_iff_of_coverage (coverage : HalfKeyCoverage65) (h : Skeleton sixFive) (half : Half65 h) :
    halfDecider65 h = true ↔ SpatialMake h := by
  refine ⟨halfDecider65_sound h half,fun made => ?_⟩
  cases peel : peels65 h with
  | true =>
    exact Bool.or_eq_true_iff.mpr (.inl (fiveLayerHalfCheck65_of_peels h
      (spatialMake_implies_A h made) (spatialMake_half65_stable half made) peel))
  | false =>
    obtain ⟨key,member,eq | eq⟩ := half65_normalized_of_not_peels half made peel
    · rw [eq] at made ⊢
      exact (halfDecider65_of_resolved key member (coverage key member)).mpr made
    · have hit := (halfDecider65_of_resolved key member (coverage key member)).mpr (eq ▸ spatialMake_mirror65 made)
      rw [← halfDecider65_mirror h,eq]
      exact hit

/-- Exact half coverage supplies the half hypothesis of the two-pin solver theorem. -/
theorem solveSixFive_iff_of_twoPin_and_keyCoverage (twoPin : SixFiveTwoPinBound)
    (coverage : HalfKeyCoverage65) (x : Skeleton sixFive) :
    solveSixFive halfDecider65 x = true ↔ SpatialMake x :=
  solveSixFive_iff_of_twoPin_and_half twoPin (halfDecider65_iff_of_coverage coverage) x

/-- Supply the three source columns once instead of searching their Cartesian product. -/
inductive HalfBaseHint65 where
  | peel
  | release (left middle right : List Role)

private def checkReleaseColumn65 (h : Skeleton sixFive) (q : Fin 6) (word : List Role) : Bool :=
  let src := (decider% columnOf65) word
  let target := fun z => h z q
  let retained := (List.finRange 5).filter fun z => target z == .C
  let desired := (decider% noncrystalRows65) target
  let old := (decider% noncrystalRows65) src
  admissibleCol65 word &&
    (((List.finRange 5).all fun z =>
      if target z == .C then src z == .C else !(src z == .C && (decider% touchesRetained65) h z q)) &&
    old.length == desired.length && (old.zip desired).all fun (s,d) =>
      src s == target d && d.val ≤ s.val && !(retained.any fun r => d.val ≤ r.val && r.val ≤ s.val))

private theorem releaseColumn_of_hint {h : Skeleton sixFive} {q : Fin 6} {word : List Role}
    (hit : checkReleaseColumn65 h q word = true) :
    (decider% columnOf65) word ∈ (decider% releaseColumns65) h q := by
  obtain ⟨valid, rows⟩ := Bool.and_eq_true_iff.mp hit
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨word,(mem_admissibleColumns65 word).mpr valid,rfl⟩,rows⟩

private def checkBasePath65 (h : Skeleton sixFive) : HalfBaseHint65 → Bool
  | .peel => peels65 h
  | .release l m r =>
    checkReleaseColumn65 h 0 l && checkReleaseColumn65 h 1 m && checkReleaseColumn65 h 2 r &&
      (decider% releaseTrial65) h ((decider% columnOf65) l) ((decider% columnOf65) m) ((decider% columnOf65) r)

private theorem basePath_of_hint {h : Skeleton sixFive} {hint : HalfBaseHint65}
    (hit : checkBasePath65 h hint = true) : (peels65 h || releaseCheck65 h) = true := by
  apply Bool.or_eq_true_iff.mpr
  cases hint with
  | peel => exact Or.inl hit
  | release l m r =>
    obtain ⟨checked,trial⟩ := Bool.and_eq_true_iff.mp hit
    obtain ⟨columns,right⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨left,middle⟩ := Bool.and_eq_true_iff.mp columns
    exact Or.inr (List.any_eq_true.mpr ⟨_,releaseColumn_of_hint middle,List.any_eq_true.mpr
      ⟨_,releaseColumn_of_hint left,List.any_eq_true.mpr ⟨_,releaseColumn_of_hint right,trial⟩⟩⟩)

private def checkBaseHint65 (h : Skeleton sixFive) (hint : HalfBaseHint65) : Bool :=
  hasMaterial h && (decider% halfRules65) h && (decider% halfStable65) h && checkBasePath65 h hint

private theorem baseCheck_of_hint {h : Skeleton sixFive} {hint : HalfBaseHint65}
    (hit : checkBaseHint65 h hint = true) : (decider% baseHalfCheck65) h = true := by
  obtain ⟨checked,path⟩ := Bool.and_eq_true_iff.mp hit
  exact Bool.and_eq_true_iff.mpr ⟨checked,basePath_of_hint path⟩

inductive HalfAppendHint65 where
  | base (hint : HalfBaseHint65)
  | crossSeam

private def checkAppendPrep65 (core before : Skeleton sixFive) : HalfAppendHint65 → Bool
  | .base hint => checkBaseHint65 core hint
  | .crossSeam => (decider% anyCrossSeam65) before

/-- Explicit choices for the bounded searches in the half checker. -/
inductive HalfConstructHint65 where
  | base (hint : HalfBaseHint65)
  | append (left middle right leftStart rightStart leftEnd rightEnd : Nat) (prep : HalfAppendHint65)
  | onePin (dropped : Bool) (hint : HalfBaseHint65)

private def checkAppendHint65 (h : Skeleton sixFive) (l m r ls rs le re : Nat) (prep : HalfAppendHint65) : Bool :=
  let cuts := (decider% cutVector65) l m r
  let core := prefixGrid h cuts
  let before := scaffold65 core ((decider% ordinaryPillar65) ls) ((decider% ordinaryPillar65) rs)
  ([l,m,r,ls,rs,le,re].all fun n => n < 6) &&
    (decider% prefixHeightsCheck65) h cuts && (hasMaterial core && !sameGrid core h) &&
    (decider% halfStable65) before && checkAppendPrep65 core before prep &&
    (decider% appendFinish65) h cuts ls rs le re

private theorem appendCheck_of_hint {h : Skeleton sixFive} {l m r ls rs le re : Nat} {prep : HalfAppendHint65}
    (hit : checkAppendHint65 h l m r ls rs le re prep = true) : appendCheck65 h = true := by
  obtain ⟨checks,finish⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨checks,basis⟩ := Bool.and_eq_true_iff.mp checks
  obtain ⟨checks,steady⟩ := Bool.and_eq_true_iff.mp checks
  obtain ⟨checks,live⟩ := Bool.and_eq_true_iff.mp checks
  obtain ⟨bounds,valid⟩ := Bool.and_eq_true_iff.mp checks
  have inRange (n : Nat) (member : n ∈ [l,m,r,ls,rs,le,re]) : n ∈ List.range 6 :=
    List.mem_range.mpr (of_decide_eq_true (List.all_eq_true.mp bounds n member))
  have basis' : ((decider% baseHalfCheck65) (prefixGrid h ((decider% cutVector65) l m r)) ||
      (decider% anyCrossSeam65) (scaffold65 (prefixGrid h ((decider% cutVector65) l m r))
        ((decider% ordinaryPillar65) ls) ((decider% ordinaryPillar65) rs))) = true := by
    apply Bool.or_eq_true_iff.mpr
    cases prep with
    | base hint => exact Or.inl (baseCheck_of_hint basis)
    | crossSeam => exact Or.inr basis
  refine List.any_eq_true.mpr ⟨l,inRange l (by simp),List.any_eq_true.mpr ⟨m,inRange m (by simp),
    List.any_eq_true.mpr ⟨r,inRange r (by simp),Bool.and_eq_true_iff.mpr ⟨valid,?_⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨live,List.any_eq_true.mpr ⟨ls,inRange ls (by simp),
    List.any_eq_true.mpr ⟨rs,inRange rs (by simp),Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨steady,basis'⟩,List.any_eq_true.mpr ⟨le,inRange le (by simp),
        List.any_eq_true.mpr ⟨re,inRange re (by simp),finish⟩⟩⟩⟩⟩⟩

private def checkOnePinHint65 (h : Skeleton sixFive) (dropped : Bool) (hint : HalfBaseHint65) : Bool :=
  (h 0 0 == .P && h 0 2 == .P) &&
    ((decider% middleMatches65) h (!dropped) &&
      sameGrid (cut spatial (pin spatial ((decider% pinPrepared65) h dropped)) .front) h) &&
    checkBaseHint65 ((decider% pinSeed65) h dropped) hint

private theorem onePinCheck_of_hint {h : Skeleton sixFive} {dropped : Bool} {hint : HalfBaseHint65}
    (hit : checkOnePinHint65 h dropped hint = true) : onePinCheck65 h = true := by
  obtain ⟨checks,base⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨pins,trial⟩ := Bool.and_eq_true_iff.mp checks
  have replay : (decider% onePinTrial65) h dropped = true :=
    Bool.and_eq_true_iff.mpr ⟨trial,baseCheck_of_hint base⟩
  apply Bool.and_eq_true_iff.mpr
  refine ⟨pins,Bool.or_eq_true_iff.mpr ?_⟩
  cases dropped
  · exact Or.inl replay
  · exact Or.inr replay

private def checkConstructPath65 (h : Skeleton sixFive) : HalfConstructHint65 → Bool
  | .base hint => checkBasePath65 h hint
  | .append l m r ls rs le re prep => checkAppendHint65 h l m r ls rs le re prep
  | .onePin dropped hint => checkOnePinHint65 h dropped hint

/-- Replays one chosen branch without enumerating release columns or pillar heights. -/
def checkHalfConstructHint65 (h : Skeleton sixFive) (hint : HalfConstructHint65) : Bool :=
  ((decider% halfRules65) h && (decider% halfStable65) h) && checkConstructPath65 h hint

theorem fiveLayerHalfCheck65_of_hint {h : Skeleton sixFive} {hint : HalfConstructHint65}
    (hit : checkHalfConstructHint65 h hint = true) : fiveLayerHalfCheck65 h = true := by
  obtain ⟨checks,path⟩ := Bool.and_eq_true_iff.mp hit
  refine Bool.and_eq_true_iff.mpr ⟨checks,Bool.or_eq_true_iff.mpr ?_⟩
  cases hint with
  | base hint => exact Or.inl (Bool.or_eq_true_iff.mpr (Or.inl (basePath_of_hint path)))
  | append l m r ls rs le re prep => exact Or.inl (Bool.or_eq_true_iff.mpr (Or.inr (appendCheck_of_hint path)))
  | onePin dropped hint => exact Or.inr (onePinCheck_of_hint path)

theorem checkHalfConstructHint65_sound {h : Skeleton sixFive} {hint : HalfConstructHint65}
    (half : Half65 h) (hit : checkHalfConstructHint65 h hint = true) : SpatialMake h :=
  fiveLayerHalfCheck65_sound h half (fiveLayerHalfCheck65_of_hint hit)

/-- A reverse-closed barrier disjoint from the terminal windows. -/
structure ProjBarrier65 (h : Skeleton sixFive) : Prop where
  blocks : ¬ ProjReachable65 h

theorem projBarrier65_of_reverse_closed {h : Skeleton sixFive} (blocked : Skeleton sixFive → Prop)
    (contains : blocked h) (noTerminal : ∀ v, blocked v → ¬ ProjTerminal65 v)
    (back : ∀ {prev next}, ProjStep65 prev next → blocked next → blocked prev) : ProjBarrier65 h := by
  refine ⟨fun reachable => ?_⟩
  induction reachable with
  | terminal terminal => exact noTerminal _ contains terminal
  | step edge _ ih => exact ih (back edge contains)

/-- Positive certificates replay a concrete recipe. Negative certificates carry their obstruction. -/
inductive HalfCert65 (h : Skeleton sixFive) : Type where
  | construct (hint : HalfConstructHint65) (valid : checkHalfConstructHint65 h hint = true)
  | constructMirror (hint : HalfConstructHint65) (valid : checkHalfConstructHint65 (mirror65 h) hint = true)
  | forbidden (obstruction : ForbiddenThreeRow65 h)
  | forbiddenMirror (obstruction : ForbiddenThreeRow65 (mirror65 h))
  | projection (barrier : ProjBarrier65 h)

theorem halfKeyResolved65_of_cert {key : HalfKey65} (cert : HalfCert65 (gridOfKey65 key)) : HalfKeyResolved65 key := by
  cases cert with
  | construct _ valid => exact .inl (Bool.or_eq_true_iff.mpr (.inl (fiveLayerHalfCheck65_of_hint valid)))
  | constructMirror _ valid => exact .inl (Bool.or_eq_true_iff.mpr (.inr (fiveLayerHalfCheck65_of_hint valid)))
  | forbidden obstruction => exact .inr (.inl obstruction)
  | forbiddenMirror obstruction => exact .inr (.inr (.inl obstruction))
  | projection barrier => exact .inr (.inr (.inr barrier.blocks))

theorem halfKeyCoverage65_of_certs
    (certs : ∀ key ∈ interfaceCandidates65, Nonempty (HalfCert65 (gridOfKey65 key))) : HalfKeyCoverage65 :=
  fun key member => (certs key member).elim halfKeyResolved65_of_cert

/-- Join independent middle-column batches using the single-key interface test. -/
theorem halfKeyCoverage65_of_middle_families
    (families : ∀ m ∈ bidirectionalFailMiddle65, ∀ l r, interfaceCandidate65 l m r = true →
      Nonempty (HalfCert65 (gridOfKey65 (l,m,r)))) : HalfKeyCoverage65 := by
  apply halfKeyCoverage65_of_certs
  rintro ⟨l,m,r⟩ member
  have accepted := (mem_interfaceCandidates65 l m r).mp member
  have inFamily : m ∈ bidirectionalFailMiddle65 :=
    List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).2
  exact families m inFamily l r accepted

/-- The normalized count for each of the 22 middle columns, in enumeration order. -/
def middleFamilySizes65 : List (List Role × Nat) :=
  bidirectionalFailMiddle65.map fun m =>
    (m, (((count% middleProfile65) m).map ((count% countProfile65) (count% candidateFlanks65))).getD 0)

private def sampleKey65 : HalfKey65 :=
  ([.N,.N,.N,.empty,.empty], [.empty,.empty,.N,.empty,.N], [.N,.N,.P,.N,.N])

private def sampleHint65 : HalfConstructHint65 :=
  .base (.release [.N,.N,.N,.empty,.C] sampleKey65.2.1 sampleKey65.2.2)

private theorem sampleHint65_checked : checkHalfConstructHint65 (gridOfKey65 sampleKey65) sampleHint65 = true := by
  decide +kernel

example : sampleKey65 ∈ interfaceCandidates65 ∧ HalfKeyResolved65 sampleKey65 := by
  refine ⟨(mem_interfaceCandidates65 _ _ _).mpr ?_, halfKeyResolved65_of_cert (.construct _ sampleHint65_checked)⟩
  decide +kernel

end TMAM
