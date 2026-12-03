import TMAM.SixFiveFactorAppend

namespace TMAM

local macro "releaseDecider%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.SixFiveHalfDecider 0 |>.str "TMAM") name.getId.toString)
local macro "releaseBridge%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.SixFiveHalfBridge 0 |>.str "TMAM") name.getId.toString)
local macro "releaseCount%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.SixFiveCandidateCount 0 |>.str "TMAM") name.getId.toString)
local macro "releaseExact%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.SixFiveCandidateExact 0 |>.str "TMAM") name.getId.toString)
local macro "releasePilot%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.SixFiveCertPilot 0 |>.str "TMAM") name.getId.toString)

private abbrev ReleaseWord65 := (releaseDecider% columnOf65)
private abbrev ReleaseCore65 := (releaseDecider% core65)
private abbrev ReleaseHelper65 := (releaseDecider% releaseHelper65)

/-- The padded source whose outer crystal runs may be destroyed by the final cut. -/
def releaseScaffold65 (key src : HalfKey65) : Skeleton sixFive :=
  let h := gridOfKey65 key
  scaffold65 (ReleaseCore65 (ReleaseWord65 src.1) (ReleaseWord65 src.2.1) (ReleaseWord65 src.2.2))
    (ReleaseHelper65 h 0 (ReleaseWord65 src.1)) (ReleaseHelper65 h 2 (ReleaseWord65 src.2.2))

private abbrev ReleaseBlank65 : Fin 5 → Role := fun _ => .empty

/-- Each seam donor depends on just one flank when the target and source middle words are fixed. -/
def releaseDonors65 (firstSeam : Bool) (key src : HalfKey65) : Skeleton sixFive × Skeleton sixFive :=
  let h := gridOfKey65 key
  let a := ReleaseWord65 src.1
  let b := ReleaseWord65 src.2.1
  let c := ReleaseWord65 src.2.2
  let l := ReleaseHelper65 h 0 a
  let r := ReleaseHelper65 h 2 c
  if firstSeam then (ReleaseCore65 ReleaseBlank65 l a, ReleaseCore65 b c r)
  else (ReleaseCore65 l a b, ReleaseCore65 c r ReleaseBlank65)

/-- Column identities used to reuse the seam checks across a rectangle of recipes. -/
theorem releaseDonors65_seams (firstSeam : Bool) (key src : HalfKey65) :
    let x := releaseScaffold65 key src
    let (left,right) := releaseDonors65 firstSeam key src
    let seam := if firstSeam then 1 else 2
    scaffoldHalf65 x seam = right ∧ scaffoldHalf65 x (seam + 3) = left := by
  cases firstSeam <;> constructor <;> funext z q <;>
    rcases (releaseDecider% halfColumns65) q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem seamHalfCheck_of_ready65 {x : Skeleton sixFive} (ready : ScaffoldHalfReady65 x) :
    (releaseDecider% seamHalfCheck65) x = true := by
  apply Bool.or_eq_true_iff.mpr
  rcases ready with blank | ⟨rules,fixed,peels⟩
  · apply Or.inl
    cases eq : hasMaterial x
    · rfl
    · obtain ⟨z,q,live⟩ := (hasMaterial_iff _).mp eq
      exact (live (blank z q)).elim
  · exact Or.inr (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨((releaseDecider% halfRules65_iff) _).mpr rules,((releaseDecider% halfStable65_iff) _).mpr fixed⟩,peels⟩)

/-- The nonempty donor branch can use column summaries, without settling the donor. -/
theorem releaseDonor_ready_of_summary65 {key : HalfKey65}
    (rules : A (gridOfKey65 key)) (steady : checkHalfWordsStable65 key = true)
    (peels : peels65 (gridOfKey65 key) = true) : ScaffoldHalfReady65 (gridOfKey65 key) :=
  .inr ⟨rules,stable_of_checkHalfWordsStable65 steady,peels⟩

/-- The column checks, source peel, seam donors and final cut are independent proof inputs. -/
theorem factorRelease_resolved65 (key src : HalfKey65) (firstSeam : Bool)
    (rules : A (gridOfKey65 key)) (steady : Stable (gridOfKey65 key))
    (columns : let h := gridOfKey65 key
      (releaseBridge% checkReleaseColumn65) h 0 src.1 = true ∧
      (releaseBridge% checkReleaseColumn65) h 1 src.2.1 = true ∧
      (releaseBridge% checkReleaseColumn65) h 2 src.2.2 = true)
    (left : ScaffoldHalfReady65 (releaseDonors65 firstSeam key src).1)
    (right : ScaffoldHalfReady65 (releaseDonors65 firstSeam key src).2)
    (peel : let seed := ReleaseCore65 (ReleaseWord65 src.1) (ReleaseWord65 src.2.1) (ReleaseWord65 src.2.2)
      (if firstSeam then peelsLeft65 seed else peelsRight65 seed) = true)
    (replay : cut spatial (releaseScaffold65 key src) .front = gridOfKey65 key) : HalfKeyResolved65 key := by
  let h := gridOfKey65 key
  let hint : HalfConstructHint65 := .base (.release src.1 src.2.1 src.2.2)
  obtain ⟨l,m,r⟩ := columns
  have cutCheck := (sameGrid_iff _ _).mpr replay
  have window := releaseDonors65_seams firstSeam key src
  have cross : (releaseDecider% crossSeamCheck65) (releaseScaffold65 key src) (if firstSeam then 1 else 2) = true := by
    change ((releaseDecider% seamHalfCheck65) _ && (releaseDecider% seamHalfCheck65) _) = true
    rw [window.1,window.2]
    exact Bool.and_eq_true_iff.mpr ⟨seamHalfCheck_of_ready65 right,seamHalfCheck_of_ready65 left⟩
  have valid : checkHalfConstructHint65 h hint = true := by
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨((releaseDecider% halfRules65_iff) _).mpr rules,((releaseDecider% halfStable65_iff) _).mpr steady⟩,?_⟩
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨l,m⟩,r⟩,?_⟩
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_,cutCheck⟩,?_⟩
    · cases firstSeam
      · exact Bool.or_eq_true_iff.mpr (.inl peel)
      · exact Bool.or_eq_true_iff.mpr (.inr peel)
    · cases firstSeam
      · exact Bool.or_eq_true_iff.mpr (.inl (Bool.and_eq_true_iff.mpr ⟨peel,cross⟩))
      · exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨peel,cross⟩))
  exact halfKeyResolved65_of_cert (.construct hint valid)

/-- If crystal deletion already exposes the stable target, the final-cut certificate
    needs only the prepared mask. No settlement need be evaluated on that path. -/
theorem release_cut_of_prepared65 {key src : HalfKey65} (fixed : Stable (gridOfKey65 key))
    (prepared : ∀ p : Site 6,
      removeBroken (fun t => if Side.front.keeps t.q then Grid.raw .empty (releaseScaffold65 key src) t else .empty)
        (fusionGroups (Grid.raw .empty (releaseScaffold65 key src)) 5) p = Grid.raw .empty (gridOfKey65 key) p) :
    cut spatial (releaseScaffold65 key src) .front = gridOfKey65 key := by
  let x := releaseScaffold65 key src
  change collapse sixFive .empty id (fun p => if Side.front.keeps p.q then Grid.raw .empty x p else .empty)
    5 (fusionGroups (Grid.raw .empty x) 5) = gridOfKey65 key
  rw [collapse_spatial_prepared,funext prepared]
  exact fixed

/-- The two pin preparations read each column independently after the low-side flag is fixed. -/
theorem factorOnePin_seed_column65 {key other : HalfKey65} (dropped : Bool) (q : Fin 6)
    (sameSide : (releaseDecider% lowSide65) (gridOfKey65 key) dropped =
      (releaseDecider% lowSide65) (gridOfKey65 other) dropped)
    (sameColumn : ∀ z, gridOfKey65 key z q = gridOfKey65 other z q) :
    ∀ z, (releaseDecider% pinSeedColumn65) (gridOfKey65 key) dropped q z =
      (releaseDecider% pinSeedColumn65) (gridOfKey65 other) dropped q z := by
  intro z
  have raw : Grid.raw .empty (gridOfKey65 key) ⟨z.val+1,q⟩ =
      Grid.raw .empty (gridOfKey65 other) ⟨z.val+1,q⟩ := by
    by_cases bound : z.val+1 < 5
    · simpa only [Grid.raw,dite_eq_left bound] using sameColumn ⟨z.val+1,bound⟩
    · simp [Grid.raw,bound]
  let view (h : Skeleton sixFive) (side : Fin 6) : Role :=
    if dropped && q == 1 then
      if z == 1 then h 1 1 else if z == 3 then h 4 1 else .empty
    else if dropped && q == side then
      if z == 0 then .C else if z == 1 || z == 2 then h z q else .empty
    else Grid.raw .empty h ⟨z.val+1,q⟩
  change view (gridOfKey65 key) ((releaseDecider% lowSide65) (gridOfKey65 key) dropped) =
    view (gridOfKey65 other) ((releaseDecider% lowSide65) (gridOfKey65 other) dropped)
  rw [sameSide]
  by_cases mid : q = 1
  · subst q
    simp [view,sameColumn,raw]
  · have different : (q == 1) = false := Bool.eq_false_iff.mpr (fun hit => mid (beq_iff_eq.mp hit))
    simp [view,different,sameColumn,raw]

/-- A reusable seed certificate and a separate replay establish the selected one-pin branch. -/
theorem factorOnePin_resolved65 (key : HalfKey65) (dropped : Bool) (hint : HalfBaseHint65)
    (rules : A (gridOfKey65 key)) (steady : Stable (gridOfKey65 key))
    (pins : gridOfKey65 key 0 0 = .P ∧ gridOfKey65 key 0 2 = .P)
    (middle : (releaseDecider% middleMatches65) (gridOfKey65 key) (!dropped) = true)
    (seed : (releaseBridge% checkBaseHint65) ((releaseDecider% pinSeed65) (gridOfKey65 key) dropped) hint = true)
    (replay : cut spatial (pin spatial ((releaseDecider% pinPrepared65) (gridOfKey65 key) dropped)) .front =
      gridOfKey65 key) : HalfKeyResolved65 key := by
  let h := gridOfKey65 key
  have valid : checkHalfConstructHint65 h (.onePin dropped hint) = true :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨((releaseDecider% halfRules65_iff) _).mpr rules,((releaseDecider% halfStable65_iff) _).mpr steady⟩,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr pins.1,beq_iff_eq.mpr pins.2⟩,
          Bool.and_eq_true_iff.mpr ⟨middle,(sameGrid_iff _ _).mpr replay⟩⟩,seed⟩⟩
  exact halfKeyResolved65_of_cert (.construct _ valid)

local macro "releaseAppend%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.SixFiveFactorAppend 0 |>.str "TMAM") name.getId.toString)

private abbrev blankCol65 := (releaseAppend% blankWord65)
private abbrev row3Cuts65 := (releaseDecider% cutVector65) 5 3 3
private abbrev rowSummary65 := (releaseExact% summary65)

/-- Dropping the suffix of the middle and right columns changes no cell in the left column. -/
theorem rowThree_delta_right65 (a b c : List Role) :
    let h := gridOfKey65 (a,b,c)
    let right := gridOfKey65 (blankCol65,b,c)
    deltaRaw (prefixGrid h row3Cuts65) h = deltaRaw (prefixGrid right row3Cuts65) right := by
  funext p
  obtain ⟨z,q⟩ := p
  by_cases bound : z < 5
  · rcases (releaseDecider% halfColumns65) q with rfl | rfl | rfl | rfl | rfl | rfl
    · have height : row3Cuts65 0 = 5 := rfl
      simp only [deltaRaw,Grid.raw,dite_eq_left bound,prefixGrid,height,ite_eq_left bound]
      split <;> split <;> simp_all
    all_goals rfl
  · simp [deltaRaw,Grid.raw,bound]

/-- A single right-pair support check covers every left flank, even when the
    middle strip needs horizontal support from the right. -/
theorem rowThree_additionsSupported65 (a b c : List Role) :
    let h := gridOfKey65 (a,b,c)
    let right := gridOfKey65 (blankCol65,b,c)
    additionsSupported (prefixGrid right row3Cuts65) right = true →
      additionsSupported (prefixGrid h row3Cuts65) h = true := by
  let h := gridOfKey65 (a,b,c)
  let right := gridOfKey65 (blankCol65,b,c)
  let d := deltaRaw (prefixGrid right row3Cuts65) right
  change additionsSupported (prefixGrid right row3Cuts65) right = true →
    additionsSupported (prefixGrid h row3Cuts65) h = true
  intro checked
  unfold additionsSupported at checked ⊢
  rw [rowThree_delta_right65 a b c]
  apply List.all_eq_true.mpr
  intro g hg
  obtain ⟨p,hp,stop⟩ := List.any_eq_true.mp (List.all_eq_true.mp checked g hg)
  have live := (occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ hg hp)
  have nonzero : p.q ≠ 0 := by
    intro atZero
    apply live.2
    obtain ⟨z,q⟩ := p
    change q = 0 at atZero
    subst q
    have height : row3Cuts65 0 = 5 := rfl
    simp only [deltaRaw,Grid.raw,dite_eq_left live.1,prefixGrid,height,ite_eq_left live.1]
    split <;> simp_all
  have same : Grid.raw .empty h {p with z := p.z - 1} = Grid.raw .empty right {p with z := p.z - 1} := by
    obtain ⟨z,q⟩ := p
    change q ≠ 0 at nonzero
    rcases (releaseDecider% halfColumns65) q with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (nonzero rfl).elim
    all_goals rfl
  exact List.any_eq_true.mpr ⟨p,hp,by rw [same]; exact stop⟩

/-- Appending from row three uses a left-local peel test and a right-local delta check. -/
theorem factorRowThree_resolved65 (a b c : List Role)
    (rules : A (gridOfKey65 (a,b,c))) (steady : Stable (gridOfKey65 (a,b,c)))
    (prefixRules : A (prefixGrid (gridOfKey65 (a,b,c)) row3Cuts65))
    (prefixStable : Stable (prefixGrid (gridOfKey65 (a,b,c)) row3Cuts65))
    (live : NonemptyGrid spatial (prefixGrid (gridOfKey65 (a,b,c)) row3Cuts65))
    (top : gridOfKey65 (a,b,c) 3 1 = .N)
    (crystals : ∀ q, crystalCut (gridOfKey65 (a,b,c)) q ≤ row3Cuts65 q)
    (peel : peelsRight65 (prefixGrid (gridOfKey65 (a,b,blankCol65)) row3Cuts65) = true)
    (support : let right := gridOfKey65 (blankCol65,b,c)
      additionsSupported (prefixGrid right row3Cuts65) right = true) : HalfKeyResolved65 (a,b,c) := by
  let h := gridOfKey65 (a,b,c)
  let pref := prefixGrid h row3Cuts65
  have prefixed : ColumnPrefix pref h :=
    prefixGrid_columnPrefix h row3Cuts65 (by decide) crystals
  have diff : pref ≠ h := by
    intro same
    have read := congrFun (congrFun same 3) 1
    change Role.empty = h 3 1 at read
    exact Role.noConfusion (read.trans top)
  exact factorAppend_resolved_of_delta65 (a,b,c) 5 3 3 (by decide) (.inr peel) rules steady
    ⟨prefixRules,prefixStable,live,diff,crystals,
      (additionsSupported_iff prefixed).mp (rowThree_additionsSupported65 a b c support)⟩

private def row3Word65 (word : List Role) : List Role := word.take 3 ++ [.empty,.empty]

private def row3Key65 (key : HalfKey65) : HalfKey65 := (key.1,row3Word65 key.2.1,row3Word65 key.2.2)

private def row3Local65 (key : HalfKey65) : Bool :=
  let h := gridOfKey65 key
  let pref := prefixGrid h row3Cuts65
  (((releasePilot% wordsAdmissible65) (row3Key65 key) && (releaseDecider% halfRules65) pref) &&
    (releaseDecider% prefixHeightsCheck65) h row3Cuts65) && sameGrid pref (gridOfKey65 (row3Key65 key))

private theorem row3Local_combine65 {a b c : List Role}
    (left : row3Local65 (a,b,blankCol65) = true) (right : row3Local65 (blankCol65,b,c) = true) :
    row3Local65 (a,b,c) = true := by
  unfold row3Local65 at left right ⊢
  obtain ⟨left,le⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨right,re⟩ := Bool.and_eq_true_iff.mp right
  obtain ⟨left,lc⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨right,rc⟩ := Bool.and_eq_true_iff.mp right
  obtain ⟨lw,la⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨rw',ra⟩ := Bool.and_eq_true_iff.mp right
  have words : (releasePilot% wordsAdmissible65) (row3Key65 (a,b,c)) = true :=
    Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp lw).1,(Bool.and_eq_true_iff.mp rw').2⟩
  have rules : (releaseDecider% halfRules65) (prefixGrid (gridOfKey65 (a,b,c)) row3Cuts65) = true :=
    (releaseAppend% lift_column_test65) a b c (fun col q => admissible ((List.finRange 5).map fun (z : Fin 5) =>
      if z.val < row3Cuts65 q then col z else .empty)) la ra
  have keeps : (releaseDecider% prefixHeightsCheck65) (gridOfKey65 (a,b,c)) row3Cuts65 = true := by
    apply List.all_eq_true.mpr
    intro q member
    have l := List.all_eq_true.mp lc q member
    have r := List.all_eq_true.mp rc q member
    rcases (releaseDecider% halfColumns65) q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact l | exact r
  have equal : sameGrid (prefixGrid (gridOfKey65 (a,b,c)) row3Cuts65) (gridOfKey65 (row3Key65 (a,b,c))) = true := by
    apply (sameGrid_iff _ _).mpr
    funext z q
    have l := congrFun (congrFun ((sameGrid_iff _ _).mp le) z) q
    have r := congrFun (congrFun ((sameGrid_iff _ _).mp re) z) q
    rcases (releaseDecider% halfColumns65) q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact l | exact r
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨words,rules⟩,keeps⟩,equal⟩

private def row3LeftSummary65 (a b : List Role) : Option AppendSummary65 :=
  rowSummary65 (row3Key65 (a,b,blankCol65)) 0

private def row3RightSummary65 (b c : List Role) : Option AppendSummary65 :=
  rowSummary65 (row3Key65 (blankCol65,b,c)) 2

/-- Batch test for any fixed middle column. The normalized-key hypothesis supplies
    the target stability. Only prefix summaries are combined across the two flanks. -/
def checkRowThreeBatch65 (b : List Role) (left right : List (List Role))
    (leftSummaries rightSummaries : List AppendSummary65) : Bool :=
  let h := gridOfKey65 (blankCol65,b,blankCol65)
  let p := prefixGrid h row3Cuts65
  ((h 3 1 == .N && p 1 1 != .empty) &&
    left.all (fun a => row3Local65 (a,b,blankCol65) &&
      peelsRight65 (prefixGrid (gridOfKey65 (a,b,blankCol65)) row3Cuts65) &&
      (row3LeftSummary65 a b).any leftSummaries.contains)) &&
    right.all (fun c =>
      let half := gridOfKey65 (blankCol65,b,c)
      row3Local65 (blankCol65,b,c) && additionsSupported (prefixGrid half row3Cuts65) half &&
        (row3RightSummary65 b c).any rightSummaries.contains) &&
    match rowSummary65 (row3Key65 (blankCol65,b,blankCol65)) 1 with
    | none => false
    | some mid => leftSummaries.all fun l => rightSummaries.all fun r => (releaseCount% checkInterface65) (l ++ mid ++ r)

/-- One proof covers all normalized keys in the checked rectangle. -/
theorem factorRowThreeBatch_resolved65 {a b c : List Role} {left right : List (List Role)}
    {leftSummaries rightSummaries : List AppendSummary65}
    (checked : checkRowThreeBatch65 b left right leftSummaries rightSummaries = true)
    (ha : a ∈ left) (hc : c ∈ right) (normalized : (a,b,c) ∈ interfaceCandidates65) : HalfKeyResolved65 (a,b,c) := by
  obtain ⟨sides,profiles⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨ready,rights⟩ := Bool.and_eq_true_iff.mp sides
  obtain ⟨mid,lefts⟩ := Bool.and_eq_true_iff.mp ready
  obtain ⟨top,live⟩ := Bool.and_eq_true_iff.mp mid
  obtain ⟨localL,la⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp lefts a ha)
  obtain ⟨localL,peel⟩ := Bool.and_eq_true_iff.mp localL
  obtain ⟨localR,ra⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp rights c hc)
  obtain ⟨localR,support⟩ := Bool.and_eq_true_iff.mp localR
  obtain ⟨l,ls,lin⟩ := (releaseAppend% checkedOption65) la
  obtain ⟨r,rs,rin⟩ := (releaseAppend% checkedOption65) ra
  have combined := row3Local_combine65 localL localR
  obtain ⟨checks,eq⟩ := Bool.and_eq_true_iff.mp combined
  obtain ⟨checks,keeps⟩ := Bool.and_eq_true_iff.mp checks
  obtain ⟨words,rules⟩ := Bool.and_eq_true_iff.mp checks
  obtain ⟨_,targetA,targetStable,_⟩ := bidirectionalFailLeft65_reconstruct a b c
    ((halfKeyCoverage65_exact_domain.2.2 a b c).mp normalized)
  have summaries : (releaseExact% interfaceSummaries65) (row3Key65 (a,b,c)) = true := by
    cases key : rowSummary65 (row3Key65 (blankCol65,b,blankCol65)) 1 with
    | none => simp [key] at profiles
    | some middle =>
      have test : (leftSummaries.all fun l => rightSummaries.all fun r =>
          (releaseCount% checkInterface65) (l ++ middle ++ r)) = true := by simpa [key] using profiles
      change (match row3LeftSummary65 a b, rowSummary65 (row3Key65 (blankCol65,b,blankCol65)) 1,
          row3RightSummary65 b c with
        | some l, some m, some r => (releaseCount% checkInterface65) (l ++ m ++ r) | _,_,_ => false) = true
      rw [ls,key,rs]
      exact List.all_eq_true.mp (List.all_eq_true.mp test l (List.contains_iff_mem.mp lin)) r
        (List.contains_iff_mem.mp rin)
  have prefStable := stable_of_checkHalfWordsStable65 (Bool.and_eq_true_iff.mpr ⟨words,summaries⟩)
  exact factorRowThree_resolved65 a b c targetA targetStable (((releaseDecider% halfRules65_iff) _).mp rules)
    ((sameGrid_iff _ _).mp eq ▸ prefStable) ⟨1,1,bne_iff_ne.mp live⟩ (beq_iff_eq.mp top)
    (fun q => of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp keeps q (List.mem_finRange _))).2) peel support

private abbrev readFactorWords65 := (releaseAppend% factWords65)

def rowThreeMiddleWords65 : List (List Role) := readFactorWords65 [".N.N.",".N.NN",".N.NP"]

def rowThreeLeftWords65 : List (List Role) := readFactorWords65
  ["NN...", "NNN..", "NNNP.", "NNNPN", "NNNPP", "NNP..", "NNPP.", "NNPPN", "NNPPP",
   "NNC..", "NNCP.", "NNCPN", "NNCPP", "NC...", "NCN..", "NCNP.", "NCNPN", "NCNPP",
   "NCP..", "NCPP.", "NCPPN", "NCPPP", "NCC..", "NCCP.", "NCCPN", "NCCPP", "PN...",
   "PNN..", "PNNP.", "PNNPN", "PNNPP", "PNP..", "PNPP.", "PNPPN", "PNPPP", "PNC..",
   "PNCP.", "PNCPN", "PNCPP", "PC...", "PCN..", "PCNP.", "PCNPN", "PCNPP", "PCP..",
   "PCPP.", "PCPPN", "PCPPP", "PCC..", "PCCP.", "PCCPN", "PCCPP", "CN...", "CNN..",
   "CNNP.", "CNNPN", "CNNPP", "CNP..", "CNPP.", "CNPPN", "CNPPP", "CNC..", "CNCP.",
   "CNCPN", "CNCPP", "CC...", "CCN..", "CCNP.", "CCNPN", "CCNPP", "CCP..", "CCPP.",
   "CCPPN", "CCPPP", "CCC..", "CCCP.", "CCCPN", "CCCPP"]

def rowThreeRightWords65 : List (List Role) := readFactorWords65
  ["CPPNP", "PPNNN", "NPPNP", "CPNNN", "NPNNN", "PPNNP", "CPNNP", "NPNNP", "PPCN.",
   "PPPN.", "CPPN.", "NPPN.", "PPNN.", "CPNN.", "NPNN.", "PPCNN", "PPPNN", "CPPNN", "NPPNN", "PPCNP", "PPPNP"]

private def rowThreeChecked65 (b : List Role) : Bool :=
  let l := (row3LeftSummary65 [.N,.N,.empty,.empty,.empty] b).toList
  let r := (row3RightSummary65 b [.N,.P,.N,.N,.empty]).toList
  checkRowThreeBatch65 b rowThreeLeftWords65 rowThreeRightWords65 l r

set_option maxRecDepth 12000 in
private theorem rowThreeBatches_checked65 : rowThreeMiddleWords65.all rowThreeChecked65 = true := by
  decide +kernel

theorem rowThreeBatches_size65 :
    rowThreeMiddleWords65.length = 3 ∧ rowThreeLeftWords65.length = 78 ∧ rowThreeRightWords65.length = 21 ∧
      rowThreeMiddleWords65.Nodup ∧ rowThreeLeftWords65.Nodup ∧ rowThreeRightWords65.Nodup := by
  decide +kernel

/-- Three append rectangles with 78 by 21 flanks. The input membership filters
    to the normalized candidate domain. -/
theorem rowThreeBatches_resolved65 {a b c : List Role}
    (ha : a ∈ rowThreeLeftWords65) (hb : b ∈ rowThreeMiddleWords65) (hc : c ∈ rowThreeRightWords65)
    (key : (a,b,c) ∈ interfaceCandidates65) : HalfKeyResolved65 (a,b,c) :=
  factorRowThreeBatch_resolved65 (List.all_eq_true.mp rowThreeBatches_checked65 b hb) ha hc key

private def releaseHelperWords65 (key : HalfKey65) (q : Fin 6) (word : List Role) : List Role :=
  (List.finRange 5).map (ReleaseHelper65 (gridOfKey65 key) q (ReleaseWord65 word))

/-- Finite donor words let the same seam certificate serve every compatible opposite flank. -/
def releaseDonorWords65 (firstSeam : Bool) (key src : HalfKey65) : HalfKey65 × HalfKey65 :=
  let l := releaseHelperWords65 key 0 src.1
  let r := releaseHelperWords65 key 2 src.2.2
  if firstSeam then ((blankCol65,l,src.1),(src.2.1,src.2.2,r))
  else ((l,src.1,src.2.1),(src.2.2,r,blankCol65))

theorem releaseDonorWords65_grid (firstSeam : Bool) (key src : HalfKey65) :
    let words := releaseDonorWords65 firstSeam key src
    releaseDonors65 firstSeam key src = (gridOfKey65 words.1,gridOfKey65 words.2) := by
  have rows : ∀ z : Fin 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
  cases firstSeam <;> apply Prod.ext <;> funext z q <;>
    rcases (releaseDecider% halfColumns65) q with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | rcases rows z with rfl | rfl | rfl | rfl | rfl <;> rfl

private def donorWordsReady65 (key : HalfKey65) : Bool :=
  let x := gridOfKey65 key
  !hasMaterial x || (((releaseDecider% halfRules65) x && checkHalfWordsStable65 key) && peels65 x)

private theorem ready_of_donorWords65 {key : HalfKey65} (hit : donorWordsReady65 key = true) :
    ScaffoldHalfReady65 (gridOfKey65 key) := by
  rcases Bool.or_eq_true_iff.mp hit with blank | good
  · apply Or.inl
    intro z q
    cases role : gridOfKey65 key z q
    · rfl
    all_goals
      have live : hasMaterial (gridOfKey65 key) = true := (hasMaterial_iff _).mpr ⟨z,q,by simp [spatial,role]⟩
      simp [live] at blank
  · obtain ⟨checks,peels⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨rules,steady⟩ := Bool.and_eq_true_iff.mp checks
    exact releaseDonor_ready_of_summary65 (((releaseDecider% halfRules65_iff) _).mp rules) steady peels

private def preparedReleaseRaw65 (key src : HalfKey65) : Raw 6 Role :=
  let x := releaseScaffold65 key src
  removeBroken (fun p => if Side.front.keeps p.q then Grid.raw .empty x p else .empty)
    (fusionGroups (Grid.raw .empty x) 5)

/-- Read the final fusion mask of a no-motion release, without a call to `spatialF`. -/
def checkStaticRelease65 (key src : HalfKey65) : Bool :=
  sameGrid (fun z q => preparedReleaseRaw65 key src ⟨z.val,q⟩) (gridOfKey65 key)

theorem release_cut_of_checkStatic65 {key src : HalfKey65} (steady : Stable (gridOfKey65 key))
    (hit : checkStaticRelease65 key src = true) : cut spatial (releaseScaffold65 key src) .front = gridOfKey65 key := by
  refine release_cut_of_prepared65 steady (fun p => ?_)
  obtain ⟨z,q⟩ := p
  by_cases inside : z < 5
  · exact (congrFun (congrFun ((sameGrid_iff _ _).mp hit) ⟨z,inside⟩) q).trans
      (by simp [Grid.raw,inside])
  · have empty : Grid.raw .empty (gridOfKey65 key) ⟨z,q⟩ = .empty := by simp [Grid.raw,inside]
    rw [empty]
    rcases removeBroken_eq_or_empty (fun p => if Side.front.keeps p.q then
        Grid.raw .empty (releaseScaffold65 key src) p else .empty)
      (fusionGroups (Grid.raw .empty (releaseScaffold65 key src)) 5) ⟨z,q⟩ with same | blank
    · rw [same]
      simp [Grid.raw,inside]
    · exact blank

private def checkReleaseSeamWords65 (key src : HalfKey65) (firstSeam : Bool) : Bool :=
  let words := releaseDonorWords65 firstSeam key src
  let seed := gridOfKey65 src
  ((if firstSeam then peelsLeft65 seed else peelsRight65 seed) && donorWordsReady65 words.1) &&
    donorWordsReady65 words.2

/-- A static packet checks only the donor summary and the fusion mask. The target's
    rule A and stability are obtained from its normalized membership proof. -/
def checkStaticReleaseRecipe65 (key src : HalfKey65) : Bool :=
  let h := gridOfKey65 key
  (((releaseBridge% checkReleaseColumn65) h 0 src.1 && (releaseBridge% checkReleaseColumn65) h 1 src.2.1 &&
    (releaseBridge% checkReleaseColumn65) h 2 src.2.2) &&
    (checkReleaseSeamWords65 key src false || checkReleaseSeamWords65 key src true)) && checkStaticRelease65 key src

theorem staticReleaseRecipe_resolved65 {key src : HalfKey65} (normalized : key ∈ interfaceCandidates65)
    (checked : checkStaticReleaseRecipe65 key src = true) : HalfKeyResolved65 key := by
  obtain ⟨l,m,r⟩ := key
  obtain ⟨_,rules,steady,_⟩ := bidirectionalFailLeft65_reconstruct l m r
    ((halfKeyCoverage65_exact_domain.2.2 l m r).mp normalized)
  obtain ⟨checks,mask⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨columns,seam⟩ := Bool.and_eq_true_iff.mp checks
  obtain ⟨lm,right⟩ := Bool.and_eq_true_iff.mp columns
  have ⟨left,middle⟩ := Bool.and_eq_true_iff.mp lm
  have prove (firstSeam : Bool) (ready : checkReleaseSeamWords65 (l,m,r) src firstSeam = true) :
      HalfKeyResolved65 (l,m,r) := by
    obtain ⟨leftChecks,rightReady⟩ := Bool.and_eq_true_iff.mp ready
    obtain ⟨peel,leftReady⟩ := Bool.and_eq_true_iff.mp leftChecks
    refine factorRelease_resolved65 (l,m,r) src firstSeam rules steady ⟨left,middle,right⟩ ?_ ?_ peel
      (release_cut_of_checkStatic65 steady mask)
    · rw [releaseDonorWords65_grid]
      exact ready_of_donorWords65 leftReady
    · rw [releaseDonorWords65_grid]
      exact ready_of_donorWords65 rightReady
  exact (Bool.or_eq_true_iff.mp seam).elim (prove false) (prove true)

/-- Check each distinct donor before checking the seams and fusion masks of the packets. -/
def checkStaticReleaseBatch65 (firstSeam : Bool) (recipes : List (HalfKey65 × HalfKey65)) : Bool :=
  let donors := recipes.map (fun (key,src) => releaseDonorWords65 firstSeam key src)
  ((donors.map Prod.fst).eraseDups.all donorWordsReady65 &&
    (donors.map Prod.snd).eraseDups.all donorWordsReady65) &&
  recipes.all (fun (key,src) =>
    let h := gridOfKey65 key
    let seed := gridOfKey65 src
    ((((releaseBridge% checkReleaseColumn65) h 0 src.1 && (releaseBridge% checkReleaseColumn65) h 1 src.2.1 &&
      (releaseBridge% checkReleaseColumn65) h 2 src.2.2) &&
      (if firstSeam then peelsLeft65 seed else peelsRight65 seed)) && checkStaticRelease65 key src))

theorem staticReleaseBatch_resolved65 {firstSeam : Bool} {recipes : List (HalfKey65 × HalfKey65)}
    {key src : HalfKey65} (listed : (key,src) ∈ recipes) (normalized : key ∈ interfaceCandidates65)
    (checked : checkStaticReleaseBatch65 firstSeam recipes = true) : HalfKeyResolved65 key := by
  obtain ⟨donors,packets⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp donors
  obtain ⟨conditions,mask⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp packets _ listed)
  obtain ⟨columns,peel⟩ := Bool.and_eq_true_iff.mp conditions
  have leftReady := List.all_eq_true.mp left _ (List.mem_eraseDups.mpr
    (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,listed,rfl⟩,rfl⟩))
  have rightReady := List.all_eq_true.mp right _ (List.mem_eraseDups.mpr
    (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,listed,rfl⟩,rfl⟩))
  have seam : checkReleaseSeamWords65 key src firstSeam = true :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨peel,leftReady⟩,rightReady⟩
  apply staticReleaseRecipe_resolved65 normalized
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨columns,?_⟩,mask⟩
  cases firstSeam
  · exact Bool.or_eq_true_iff.mpr (Or.inl seam)
  · exact Bool.or_eq_true_iff.mpr (Or.inr seam)

private def readStaticPilot65 (packet : String) : Option (HalfKey65 × HalfKey65) := do
  let chars := packet.toList
  let a ← (releasePilot% readWord65) (chars.take 5)
  let c ← (releasePilot% readWord65) ((chars.drop 5).take 5)
  let l ← (releasePilot% readWord65) ((chars.drop 10).take 5)
  let m ← (releasePilot% readWord65) ((chars.drop 15).take 5)
  let r ← (releasePilot% readWord65) (chars.drop 20)
  pure ((a,pilotMiddle65,c),(l,m,r))

private def pilotStaticPackets65 : List String :=
  ["NNN..PPPNCNNN.C..N.NPPPNC", "NNN..PPPCCNNN.C..N.NPPPCC", "NNNN.PPPNCNNNNC..N.NPPPNC",
   "NNNN.PPPPCNNNNC..N.NPPPPC", "NNNN.PPPCCNNNNC..N.NPPPCC", "NNCN.PPPNCNNCNC..N.NPPPNC",
   "NNCN.PPPPCNNCNC..N.NPPPPC", "NNCN.PPPCCNNCNC..N.NPPPCC", "NCN..PPPNCNCNC...NCNPPPNC",
   "NCN..PPPCCNCNCC..N.NPPPCC", "NCNN.PPPNCNCNNC..N.NPPPNC", "NCNN.PPPPCNCNNC..N.NPPPPC",
   "NCNN.PPPCCNCNNC..N.NPPPCC", "NCCN.PPPNCNCCNC..N.NPPPNC", "NCCN.PPPPCNCCNC..N.NPPPPC",
   "NCCN.PPPCCNCCNC..N.NPPPCC", "PNN..PPPNCPNN.C..N.NPPPNC", "PNN..PPPCCPNN.C..N.NPPPCC",
   "PNNN.PPPNCPNNNC..N.NPPPNC", "PNNN.PPPPCPNNNC..N.NPPPPC", "PNNN.PPPCCPNNNC..N.NPPPCC",
   "PNCN.PPPNCPNCNC..N.NPPPNC", "PNCN.PPPPCPNCNC..N.NPPPPC", "PNCN.PPPCCPNCNC..N.NPPPCC",
   "PPN..PPPNCPPN.C..N.NPPPNC", "PPN..PPPCCPPN.C..N.NPPPCC", "PPNN.PPPNCPPNNC..N.NPPPNC",
   "PPNN.PPPPCPPNNC..N.NPPPPC", "PPNN.PPPCCPPNNC..N.NPPPCC", "PPCN.PPPNCPPCNC..N.NPPPNC",
   "PPCN.PPPPCPPCNC..N.NPPPPC", "PPCN.PPPCCPPCNC..N.NPPPCC", "PCN..PPPNCPCNC...NCNPPPNC",
   "PCN..PPPCCPCNCC..N.NPPPCC", "PCNN.PPPNCPCNNC..N.NPPPNC", "PCNN.PPPPCPCNNC..N.NPPPPC",
   "PCNN.PPPCCPCNNC..N.NPPPCC", "PCCN.PPPNCPCCNC..N.NPPPNC", "PCCN.PPPPCPCCNC..N.NPPPPC",
   "PCCN.PPPCCPCCNC..N.NPPPCC", "CNN..PPPNCCNN.C..N.NPPPNC", "CNN..PPPCCCNN.C..N.NPPPCC",
   "CNNN.PPPNCCNNNC..N.NPPPNC", "CNNN.PPPPCCNNNC..N.NPPPPC", "CNNN.PPPCCCNNNC..N.NPPPCC",
   "CNCN.PPPNCCNCNC..N.NPPPNC", "CNCN.PPPPCCNCNC..N.NPPPPC", "CNCN.PPPCCCNCNC..N.NPPPCC",
   "CCN..PPPNCCCNC...NCNPPPNC", "CCN..PPPCCCCNCC..N.NPPPCC", "CCNN.PPPNCCCNNC..N.NPPPNC",
   "CCNN.PPPPCCCNNC..N.NPPPPC", "CCNN.PPPCCCCNNC..N.NPPPCC", "CCCN.PPPNCCCCNC..N.NPPPNC",
   "CCCN.PPPPCCCCNC..N.NPPPPC", "CCCN.PPPCCCCCNC..N.NPPPCC"]

def pilotStaticReleaseRecipes65 : List (HalfKey65 × HalfKey65) := pilotStaticPackets65.filterMap readStaticPilot65

set_option maxRecDepth 12000 in
private theorem pilotStaticRelease_checked65 :
    checkStaticReleaseBatch65 false pilotStaticReleaseRecipes65 = true := by
  decide +kernel

theorem pilotStaticRelease_size65 :
    pilotStaticReleaseRecipes65.length = 56 ∧ (pilotStaticReleaseRecipes65.map Prod.fst).Nodup := by
  decide +kernel

theorem pilotStaticRelease_resolved65 {key : HalfKey65} (listed : key ∈ pilotStaticReleaseRecipes65.map Prod.fst)
    (normalized : key ∈ interfaceCandidates65) : HalfKeyResolved65 key := by
  obtain ⟨pair,mem,rfl⟩ := List.mem_map.mp listed
  exact staticReleaseBatch_resolved65 mem normalized pilotStaticRelease_checked65

/-- Reusing a left-column guard never requires matching the right flank, and conversely. -/
theorem releaseFlankGuards65 (a b c leftSource rightSource : List Role) :
    (releaseBridge% checkReleaseColumn65) (gridOfKey65 (a,b,c)) 0 leftSource =
      (releaseBridge% checkReleaseColumn65) (gridOfKey65 (a,b,blankCol65)) 0 leftSource ∧
    (releaseBridge% checkReleaseColumn65) (gridOfKey65 (a,b,c)) 2 rightSource =
      (releaseBridge% checkReleaseColumn65) (gridOfKey65 (blankCol65,b,c)) 2 rightSource := by
  exact ⟨rfl,rfl⟩

/-- Donor words on one side can be cached by the target and source words on that side. -/
theorem releaseDonorWords65_factor (firstSeam : Bool) (a b c l m r : List Role) :
    (releaseDonorWords65 firstSeam (a,b,c) (l,m,r)).1 =
      (releaseDonorWords65 firstSeam (a,b,blankCol65) (l,m,blankCol65)).1 ∧
    (releaseDonorWords65 firstSeam (a,b,c) (l,m,r)).2 =
      (releaseDonorWords65 firstSeam (blankCol65,b,c) (blankCol65,m,r)).2 := by
  cases firstSeam <;> exact ⟨rfl,rfl⟩

/-- For a fixed drop choice, the middle pin pattern requires no flank reads. -/
theorem onePinMiddle_factor65 (a b c : List Role) (dropped : Bool) :
    (releaseDecider% middleMatches65) (gridOfKey65 (a,b,c)) (!dropped) =
      (releaseDecider% middleMatches65) (gridOfKey65 (blankCol65,b,blankCol65)) (!dropped) := by
  rfl

/-- A seed summary and a selected base path discharge the one-pin seed check. -/
theorem onePinSeed_of_summary65 {key words : HalfKey65} {dropped : Bool} {hint : HalfBaseHint65}
    (seedWords : (releaseDecider% pinSeed65) (gridOfKey65 key) dropped = gridOfKey65 words)
    (live : hasMaterial (gridOfKey65 words) = true) (rules : A (gridOfKey65 words))
    (steady : checkHalfWordsStable65 words = true)
    (path : (releaseBridge% checkBasePath65) (gridOfKey65 words) hint = true) :
    (releaseBridge% checkBaseHint65) ((releaseDecider% pinSeed65) (gridOfKey65 key) dropped) hint = true := by
  rw [seedWords]
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨live,((releaseDecider% halfRules65_iff) _).mpr rules⟩,
    ((releaseDecider% halfStable65_iff) _).mpr (stable_of_checkHalfWordsStable65 steady)⟩,path⟩

end TMAM
