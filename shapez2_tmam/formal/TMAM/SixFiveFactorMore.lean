import TMAM.SixFiveFactorRelease

namespace TMAM

local macro "moreDecider%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.SixFiveHalfDecider 0 |>.str "TMAM") name.getId.toString)
local macro "moreBridge%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.SixFiveHalfBridge 0 |>.str "TMAM") name.getId.toString)
local macro "moreRelease%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.SixFiveFactorRelease 0 |>.str "TMAM") name.getId.toString)
local macro "morePilot%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.SixFiveCertPilot 0 |>.str "TMAM") name.getId.toString)

private def mirroredKey65 (key : HalfKey65) : HalfKey65 := (key.2.2,key.2.1,key.1)

private theorem mirroredKey_grid65 (key : HalfKey65) :
    gridOfKey65 (mirroredKey65 key) = mirror65 (gridOfKey65 key) := by
  funext z q
  rcases (moreDecider% halfColumns65) q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private def orientedKey65 (key : HalfKey65) (reflected : Bool) : HalfKey65 :=
  if reflected then mirroredKey65 key else key

private theorem oriented_resolved65 {key : HalfKey65} {reflected : Bool}
    (proof : halfDecider65 (gridOfKey65 (orientedKey65 key reflected)) = true) :
    HalfKeyResolved65 key := by
  apply Or.inl
  cases reflected
  · exact proof
  · simpa only [orientedKey65,ite_true,Bool.true_eq,mirroredKey_grid65,halfDecider65_mirror] using proof

private theorem normalized_rules65 {key : HalfKey65} (member : key ∈ interfaceCandidates65) :
    A (gridOfKey65 key) ∧ Stable (gridOfKey65 key) := by
  obtain ⟨l,m,r⟩ := key
  obtain ⟨_,rules,steady,_⟩ := bidirectionalFailLeft65_reconstruct l m r
    ((halfKeyCoverage65_exact_domain.2.2 l m r).mp member)
  exact ⟨rules,steady⟩

private def releaseColumnsPass65 (key src : HalfKey65) : Bool :=
  let h := gridOfKey65 key
  (moreBridge% checkReleaseColumn65) h 0 src.1 && (moreBridge% checkReleaseColumn65) h 1 src.2.1 &&
    (moreBridge% checkReleaseColumn65) h 2 src.2.2

local macro "morePhysics%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.Physics 0 |>.str "TMAM") name.getId.toString)

private def pruneUntilFixed65 : Nat → List (Group 6) → List (Group 6)
  | 0, active => active
  | fuel+1, active =>
    let next := (morePhysics% prune) active
    if next == active then active else pruneUntilFixed65 fuel next

private theorem pruneUntilFixed_eq65 (fuel : Nat) (active : List (Group 6)) :
    pruneUntilFixed65 fuel active = (morePhysics% pruneRounds) fuel active := by
  induction fuel generalizing active with
  | zero => rfl
  | succ fuel ih =>
    by_cases fixed : (morePhysics% prune) active = active
    · have repeats (k : Nat) : (morePhysics% pruneRounds) k active = active := by
        induction k with
        | zero => rfl
        | succ k step => change (morePhysics% pruneRounds) k ((morePhysics% prune) active) = active; rwa [fixed]
      simp only [pruneUntilFixed65,fixed,beq_self_eq_true,ite_true,repeats]
    · have differs : ((morePhysics% prune) active == active) = false :=
        Bool.eq_false_iff.mpr fun same => fixed (beq_iff_eq.mp same)
      simp only [pruneUntilFixed65,differs,Bool.false_eq_true,ite_false,ih]
      rfl

local macro "moreReach%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.Reach 0 |>.str "TMAM") name.getId.toString)

private def growUntilFixed65 (domain : Group 6) (edge : Site 6 → Site 6 → Bool) :
    Nat → Group 6 → Group 6
  | 0, seen => seen
  | fuel+1, seen =>
    let next := (moreReach% grow) domain edge seen
    if next == seen then seen else growUntilFixed65 domain edge fuel next

private theorem growUntilFixed_eq65 (domain : Group 6) (edge : Site 6 → Site 6 → Bool)
    (fuel : Nat) (seen : Group 6) :
    growUntilFixed65 domain edge fuel seen = (moreReach% growRounds) domain edge fuel seen := by
  induction fuel generalizing seen with
  | zero => rfl
  | succ fuel ih =>
    by_cases fixed : (moreReach% grow) domain edge seen = seen
    · have repeats (k : Nat) : (moreReach% growRounds) domain edge k seen = seen := by
        induction k with
        | zero => rfl
        | succ k step =>
          change (moreReach% growRounds) domain edge k ((moreReach% grow) domain edge seen) = seen
          rwa [fixed]
      simp only [growUntilFixed65,fixed,beq_self_eq_true,ite_true,repeats]
    · have differs : ((moreReach% grow) domain edge seen == seen) = false :=
        Bool.eq_false_iff.mpr fun same => fixed (beq_iff_eq.mp same)
      simp only [growUntilFixed65,differs,Bool.false_eq_true,ite_false,ih]
      rfl

private def replayComponents65 (domain : Group 6) (edge : Site 6 → Site 6 → Bool) : List (Group 6) :=
  domain.foldl (fun groups seed => if groups.any (·.contains seed) then groups else
    groups ++ [growUntilFixed65 domain edge domain.length (domain.filter fun p => decide (p = seed))]) []

private theorem replayComponents_eq65 (domain : Group 6) (edge : Site 6 → Site 6 → Bool) :
    replayComponents65 domain edge = (morePhysics% components) domain edge := by
  simp only [replayComponents65,growUntilFixed_eq65]
  rfl

private def replayLayers65 (raw : Raw 6 Role) (fixed : Group 6) : List (Group 6) :=
  let moving := (occupied raw 5).filter fun p => !fixed.contains p && raw p != .C
  (List.range 5).flatMap fun z => replayComponents65 (moving.filter (·.z == z)) (connected raw)

private theorem replayLayers_eq65 (raw : Raw 6 Role) (fixed : Group 6) :
    replayLayers65 raw fixed = (morePhysics% movingLayers) raw 5 fixed := by
  simp only [replayLayers65,replayComponents_eq65]
  rfl

private def replaySettlement65 (raw : Raw 6 Role) : List (Site 6 × Site 6) :=
  let groups := replayComponents65 (occupied raw 5) (connected raw)
  let fixed := (pruneUntilFixed65 groups.length groups).flatten
  (fixed.map fun p => (p,p)) ++ (replayLayers65 raw fixed).foldl ((morePhysics% land) fixed) []

private theorem replaySettlement_eq65 (raw : Raw 6 Role) : replaySettlement65 raw = settlement raw 5 [] := by
  simp only [replaySettlement65,pruneUntilFixed_eq65,replayLayers_eq65,replayComponents_eq65]
  rfl

/-- Verify the settlement list against a prepared snapshot, then check the word
    image using the supplied list. This keeps grid equality separate from settlement. -/
def checkPlacement65 (feed : Skeleton sixFive) (origins : List (Site 6 × Site 6))
    (target : Skeleton sixFive) : Bool :=
  decide (replaySettlement65 (Grid.raw .empty feed) = origins) &&
    sameGrid (fun z q => select .empty (Grid.raw .empty feed) origins ⟨z.val,q⟩) target

theorem collapse_of_checkPlacement65 {feed target : Skeleton sixFive} {origins : List (Site 6 × Site 6)}
    (hit : checkPlacement65 feed origins target = true) : spatialF feed = target := by
  obtain ⟨settled,checked⟩ := Bool.and_eq_true_iff.mp hit
  unfold spatialF collapse
  change (fun z q => select .empty (Grid.raw .empty feed) (settlement (Grid.raw .empty feed) 5 [])
    ⟨z.val,q⟩) = target
  rw [← replaySettlement_eq65,of_decide_eq_true settled]
  exact (sameGrid_iff _ _).mp checked

private def fastPreparedRelease65 (key src : HalfKey65) (p : Site 6) : Role :=
  if Side.front.keeps p.q then
    let role := Grid.raw .empty (releaseScaffold65 key src) p
    if role == .C then (moreRelease% preparedReleaseRaw65) key src p else role
  else .empty

private theorem fastPreparedRelease_eq65 (key src : HalfKey65) (p : Site 6) :
    fastPreparedRelease65 key src p = (moreRelease% preparedReleaseRaw65) key src p := by
  let raw := Grid.raw .empty (releaseScaffold65 key src)
  let mask : Raw 6 Role := fun p => if Side.front.keeps p.q then raw p else .empty
  change (if Side.front.keeps p.q then if raw p == .C then removeBroken mask (fusionGroups raw 5) p
    else raw p else .empty) = removeBroken mask (fusionGroups raw 5) p
  by_cases keep : Side.front.keeps p.q = true
  · simp only [keep,ite_true]
    by_cases crystal : raw p = .C
    · simp only [crystal,beq_self_eq_true,ite_true]
    · have unchanged : removeBroken mask (fusionGroups raw 5) p = mask p :=
        removeBroken_eq_of_not_member _ _ _ (fun _ member inside => crystal (fusionGroups_sites_crystal _ _ member inside))
      rw [unchanged]
      simp [crystal,mask,keep]
  · have off : Side.front.keeps p.q = false := Bool.eq_false_iff.mpr keep
    simp only [off,Bool.false_eq_true,ite_false]
    rcases removeBroken_eq_or_empty mask (fusionGroups raw 5) p with same | blank
    · simp [same,mask,off]
    · exact blank.symm

private def cutKeepsCrystals65 (x : Skeleton sixFive) : Bool :=
  (List.finRange 5).all fun z => x z 3 != .C && x z 4 != .C && x z 5 != .C

private def checkReleaseSnapshot65 (key src feed : HalfKey65) : Bool :=
  let x := releaseScaffold65 key src
  if cutKeepsCrystals65 x then sameGrid (stripMask x .front) (gridOfKey65 feed)
  else sameGrid (fun z q => fastPreparedRelease65 key src ⟨z.val,q⟩) (gridOfKey65 feed)

private theorem releaseSnapshot_of_check65 {key src feed : HalfKey65}
    (hit : checkReleaseSnapshot65 key src feed = true) :
    (fun (z : Fin 5) (q : Fin 6) => (moreRelease% preparedReleaseRaw65) key src ⟨z.val,q⟩) = gridOfKey65 feed := by
  let x := releaseScaffold65 key src
  change (if cutKeepsCrystals65 x then sameGrid (stripMask x .front) (gridOfKey65 feed)
    else sameGrid (fun z q => fastPreparedRelease65 key src ⟨z.val,q⟩) (gridOfKey65 feed)) = true at hit
  cases keeps : cutKeepsCrystals65 x
  · have checked : sameGrid (fun z q => fastPreparedRelease65 key src ⟨z.val,q⟩) (gridOfKey65 feed) = true := by
      simpa only [keeps,Bool.false_eq_true,ite_false] using hit
    have eq := (sameGrid_iff _ _).mp checked
    funext z q
    rw [← fastPreparedRelease_eq65]
    exact congrFun (congrFun eq z) q
  · have checked : sameGrid (stripMask x .front) (gridOfKey65 feed) = true := by
      simpa only [keeps,ite_true] using hit
    have every (z : Fin 5) := List.all_eq_true.mp (show ((List.finRange 5).all fun z =>
      x z 3 != .C && x z 4 != .C && x z 5 != .C) = true from keeps) z (List.mem_finRange z)
    have kept (z : Fin 5) (q : Fin 6) (crystal : x z q = .C) : Side.front.keeps q = true := by
      obtain ⟨ab,last⟩ := Bool.and_eq_true_iff.mp (every z)
      obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp ab
      rcases (moreDecider% halfColumns65) q with rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · rfl
      · exact (bne_iff_ne.mp first crystal).elim
      · exact (bne_iff_ne.mp second crystal).elim
      · exact (bne_iff_ne.mp last crystal).elim
    let raw := Grid.raw .empty x
    let mask : Raw 6 Role := fun p => if Side.front.keeps p.q then raw p else .empty
    have noBroken : removeBroken mask (fusionGroups raw 5) = mask := by
      funext p
      unfold removeBroken
      split
      · rename_i deletes
        obtain ⟨g,hg,_⟩ := List.any_eq_true.mp deletes
        obtain ⟨present,outside⟩ := List.mem_filter.mp hg
        obtain ⟨a,ha,empty⟩ := List.any_eq_true.mp outside
        have crystal := fusionGroups_sites_crystal raw 5 present ha
        have fits : a.z < 5 := by
          by_cases high : a.z < 5
          · exact high
          · simp [raw,Grid.raw,high] at crystal
        have read : x ⟨a.z,fits⟩ a.q = .C := by simpa [raw,Grid.raw,fits] using crystal
        simp [mask,kept _ _ read,crystal] at empty
      · rfl
    funext z q
    change removeBroken mask (fusionGroups raw 5) ⟨z.val,q⟩ = gridOfKey65 feed z q
    rw [noBroken]
    simpa [mask,raw,Grid.raw,stripMask,z.isLt] using congrFun (congrFun ((sameGrid_iff _ _).mp checked) z) q

/-- The fusion mask and the settlement list can be verified in independent stages. -/
def checkMovingRelease65 (key src feed : HalfKey65) (origins : List (Site 6 × Site 6)) : Bool :=
  (releaseColumnsPass65 key src &&
    ((moreRelease% checkReleaseSeamWords65) key src false || (moreRelease% checkReleaseSeamWords65) key src true)) &&
    (checkReleaseSnapshot65 key src feed &&
      checkPlacement65 (gridOfKey65 feed) origins (gridOfKey65 key))

private theorem releasePath_of_moving65 {key src feed : HalfKey65} {origins : List (Site 6 × Site 6)}
    (checked : checkMovingRelease65 key src feed origins = true) :
    (moreBridge% checkBasePath65) (gridOfKey65 key) (.release src.1 src.2.1 src.2.2) = true := by
  obtain ⟨prep,landing⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨snapshot,placement⟩ := Bool.and_eq_true_iff.mp landing
  have snapshotEq := releaseSnapshot_of_check65 snapshot
  have raw : (moreRelease% preparedReleaseRaw65) key src = Grid.raw .empty (gridOfKey65 feed) := by
    funext p
    obtain ⟨z,q⟩ := p
    by_cases inside : z < 5
    · exact (congrFun (congrFun snapshotEq ⟨z,inside⟩) q).trans (by simp [Grid.raw,inside])
    · let x := releaseScaffold65 key src
      have blank : Grid.raw .empty (gridOfKey65 feed) ⟨z,q⟩ = .empty := by simp [Grid.raw,inside]
      rw [blank]
      change removeBroken (fun p => if Side.front.keeps p.q then Grid.raw .empty x p else .empty)
        (fusionGroups (Grid.raw .empty x) 5) ⟨z,q⟩ = .empty
      rcases removeBroken_eq_or_empty (fun p => if Side.front.keeps p.q then Grid.raw .empty x p else .empty)
        (fusionGroups (Grid.raw .empty x) 5) ⟨z,q⟩ with same | empty
      · rw [same]
        simp [Grid.raw,inside]
      · exact empty
  have replay : cut spatial (releaseScaffold65 key src) .front = gridOfKey65 key := by
    let x := releaseScaffold65 key src
    change collapse sixFive .empty id (fun p => if Side.front.keeps p.q then Grid.raw .empty x p else .empty)
      5 (fusionGroups (Grid.raw .empty x) 5) = gridOfKey65 key
    rw [collapse_spatial_prepared]
    change collapse sixFive .empty id ((moreRelease% preparedReleaseRaw65) key src) 5 = _
    rw [raw]
    exact collapse_of_checkPlacement65 placement
  obtain ⟨columns,seams⟩ := Bool.and_eq_true_iff.mp prep
  obtain ⟨leftMiddle,right⟩ := Bool.and_eq_true_iff.mp columns
  obtain ⟨left,middle⟩ := Bool.and_eq_true_iff.mp leftMiddle
  have trial (seam : Bool) (valid : (moreRelease% checkReleaseSeamWords65) key src seam = true) :
      (moreDecider% releaseTrial65) (gridOfKey65 key) ((moreDecider% columnOf65) src.1)
        ((moreDecider% columnOf65) src.2.1) ((moreDecider% columnOf65) src.2.2) = true := by
    obtain ⟨prep,r⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨peel,l⟩ := Bool.and_eq_true_iff.mp prep
    have windows := releaseDonors65_seams seam key src
    have cross : (moreDecider% crossSeamCheck65) (releaseScaffold65 key src) (if seam then 1 else 2) = true := by
      change ((moreDecider% seamHalfCheck65) _ && (moreDecider% seamHalfCheck65) _) = true
      rw [windows.1,windows.2]
      refine Bool.and_eq_true_iff.mpr ⟨(moreRelease% seamHalfCheck_of_ready65) ?_,(moreRelease% seamHalfCheck_of_ready65) ?_⟩
      · change ScaffoldHalfReady65 (releaseDonors65 seam key src).2
        rw [releaseDonorWords65_grid]
        exact (moreRelease% ready_of_donorWords65) r
      · change ScaffoldHalfReady65 (releaseDonors65 seam key src).1
        rw [releaseDonorWords65_grid]
        exact (moreRelease% ready_of_donorWords65) l
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_,(sameGrid_iff _ _).mpr replay⟩,?_⟩
    · cases seam
      · exact Bool.or_eq_true_iff.mpr (.inl peel)
      · exact Bool.or_eq_true_iff.mpr (.inr peel)
    · cases seam
      · exact Bool.or_eq_true_iff.mpr (.inl (Bool.and_eq_true_iff.mpr ⟨peel,cross⟩))
      · exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨peel,cross⟩))
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨left,middle⟩,right⟩,
    (Bool.or_eq_true_iff.mp seams).elim (trial false) (trial true)⟩

theorem movingRelease_resolved65 {key src feed : HalfKey65} {origins : List (Site 6 × Site 6)}
    (normalized : key ∈ interfaceCandidates65)
    (checked : checkMovingRelease65 key src feed origins = true) : HalfKeyResolved65 key := by
  obtain ⟨rules,steady⟩ := normalized_rules65 normalized
  exact halfKeyResolved65_of_cert (.construct (.base (.release src.1 src.2.1 src.2.2))
    (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨((moreDecider% halfRules65_iff) _).mpr rules,((moreDecider% halfStable65_iff) _).mpr steady⟩,
      releasePath_of_moving65 checked⟩))

private def pinWithoutBreak65 (source : Skeleton sixFive) (p : Site 6) : Role :=
  match p.z with
  | 0 => if Grid.raw .empty source p != .empty then .P else .empty
  | z + 1 => if z < 4 then Grid.raw .empty source ⟨z,p.q⟩ else .empty

private theorem pinInput_of_clearTop65 (source : Skeleton sixFive)
    (top : ∀ q, source 4 q ≠ .C) : pinInput spatial source = pinWithoutBreak65 source := by
  have clear : pinBroken sixFive (Grid.raw .empty source) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro g hg hit
    obtain ⟨p,hp,high⟩ := List.any_eq_true.mp hit
    have row : p.z = 4 := beq_iff_eq.mp high
    have crystal := fusionGroups_sites_crystal _ _ hg hp
    obtain ⟨z,q⟩ := p
    change z = 4 at row
    subst z
    exact top q crystal
  funext p
  obtain ⟨z,q⟩ := p
  cases z with
  | zero => rfl
  | succ z =>
    change (if z < 4 && !(pinBroken sixFive (Grid.raw .empty source)).any (·.contains ⟨z,q⟩)
      then Grid.raw .empty source ⟨z,q⟩ else .empty) = pinWithoutBreak65 source ⟨z+1,q⟩
    simp [clear,pinWithoutBreak65]

private def onePinLandingPass65 (key : HalfKey65) (dropped : Bool) : Bool :=
  let h := gridOfKey65 key
  let source := (moreDecider% pinPrepared65) h dropped
  if dropped then sameGrid (cut spatial (pin spatial source) .front) h
  else ((List.finRange 6).all fun q => source 4 q != .C) &&
    sameGrid (fun z q => pinWithoutBreak65 source ⟨z.val,q⟩) h

private theorem onePinLanding_of_check65 {key : HalfKey65} {dropped : Bool}
    (fixed : Stable (gridOfKey65 key)) (hit : onePinLandingPass65 key dropped = true) :
    cut spatial (pin spatial ((moreDecider% pinPrepared65) (gridOfKey65 key) dropped)) .front = gridOfKey65 key := by
  cases dropped
  · let h := gridOfKey65 key
    let src := (moreDecider% pinPrepared65) h false
    change (((List.finRange 6).all fun q => src 4 q != .C) &&
      sameGrid (fun z q => pinWithoutBreak65 src ⟨z.val,q⟩) h) = true at hit
    obtain ⟨top,matched⟩ := Bool.and_eq_true_iff.mp hit
    have clear : pinInput spatial src = pinWithoutBreak65 src :=
      pinInput_of_clearTop65 _ (fun q => bne_iff_ne.mp (List.all_eq_true.mp top q (List.mem_finRange q)))
    have grid := (sameGrid_iff _ _).mp matched
    have raw : pinInput spatial src = Grid.raw .empty h := by
      rw [clear]
      funext p
      obtain ⟨z,q⟩ := p
      by_cases hz : z < 5
      · exact (congrFun (congrFun grid ⟨z,hz⟩) q).trans (by simp [Grid.raw,hz,h])
      · cases z with
        | zero => omega
        | succ z =>
          have high : ¬ z < 4 := by omega
          simp [pinWithoutBreak65,high,Grid.raw,hz]
    have pinned : pin spatial src = h := by
      change collapse sixFive .empty id (pinInput spatial src) 5 = h
      rw [raw]
      exact fixed
    change cut spatial (pin spatial src) .front = h
    rw [pinned]
    have mask : stripMask h .front = h := by
      funext z q
      rcases (moreDecider% halfColumns65) q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    refine (strip_cut_eq_stable_mask h .front ?_ (mask.symm ▸ fixed)).trans mask
    intro z q crystal
    rcases (moreDecider% halfColumns65) q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | cases crystal
  · exact (sameGrid_iff _ _).mp hit

/-- Replay only checks the pin/cut and the chosen seed path. Target legality and stability
    come from normalized candidate membership, in either orientation. -/
def checkFactorOnePin65 (key : HalfKey65) (dropped : Bool) (seedHint : HalfBaseHint65) : Bool :=
  let h := gridOfKey65 key
  ((h 0 0 == .P && h 0 2 == .P) && (moreDecider% middleMatches65) h (!dropped)) &&
    (onePinLandingPass65 key dropped && (moreBridge% checkBaseHint65) ((moreDecider% pinSeed65) h dropped) seedHint)

theorem factorOnePin_reflected_resolved65 {key : HalfKey65} {reflected dropped : Bool} {seedHint : HalfBaseHint65}
    (normalized : key ∈ interfaceCandidates65)
    (hit : checkFactorOnePin65 (orientedKey65 key reflected) dropped seedHint = true) : HalfKeyResolved65 key := by
  obtain ⟨rules,steady⟩ := normalized_rules65 normalized
  let target := gridOfKey65 (orientedKey65 key reflected)
  have targetRules : A target := by
    cases reflected
    · exact rules
    · simpa only [target,orientedKey65,ite_true,Bool.true_eq,mirroredKey_grid65] using A_mirror65 rules
  have targetSteady : Stable target := by
    cases reflected
    · exact steady
    · simpa only [target,orientedKey65,ite_true,Bool.true_eq,mirroredKey_grid65] using stable_mirror65 steady
  obtain ⟨pattern,replaySeed⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨pins,middle⟩ := Bool.and_eq_true_iff.mp pattern
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp pins
  obtain ⟨replay,seed⟩ := Bool.and_eq_true_iff.mp replaySeed
  let hint : HalfConstructHint65 := .onePin dropped seedHint
  have checked : checkHalfConstructHint65 target hint = true :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨((moreDecider% halfRules65_iff) _).mpr targetRules,((moreDecider% halfStable65_iff) _).mpr targetSteady⟩,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨left,right⟩,Bool.and_eq_true_iff.mpr
          ⟨middle,(sameGrid_iff _ _).mpr (onePinLanding_of_check65 targetSteady replay)⟩⟩,seed⟩⟩
  exact oriented_resolved65 (Bool.or_eq_true_iff.mpr (Or.inl (fiveLayerHalfCheck65_of_hint checked)))

/-- A key stores the three five-row words as low-to-high pairs of bits. -/
private def unpackReplayKey65 (key : Nat) : HalfKey65 :=
  let word (n : Nat) := [0,2,4,6,8].map fun z =>
    match (n / 2^z) % 4 with
    | 0 => Role.empty
    | 1 => .N
    | 2 => .P
    | _ => .C
  (word key,word (key / 1024),word (key / 1048576))

private abbrev MovingPacket65 := Nat × Nat × Nat × String
private abbrev PinPacket65 := Nat × Nat × Nat × Bool × Bool × String

private def readPlacements65 : List Char → Option (List (Site 6 × Site 6))
  | [] => some []
  | dest :: src :: col :: rest => do
    let dest ← (morePilot% readHeight65) dest
    let src ← (morePilot% readHeight65) src
    let q ← (morePilot% readHeight65) col
    if h : q < 6 then pure ((⟨dest,⟨q,h⟩⟩,⟨src,⟨q,h⟩⟩) :: (← readPlacements65 rest)) else none
  | _ => none

private def checkMovingPacket65 : MovingPacket65 → Bool
  | (key,src,feed,encoded) => (readPlacements65 encoded.toList).any fun origins =>
      checkMovingRelease65 (unpackReplayKey65 key) (unpackReplayKey65 src) (unpackReplayKey65 feed) origins

private theorem movingPacket_resolved65 (packet : MovingPacket65)
    (hit : checkMovingPacket65 packet = true)
    (normalized : unpackReplayKey65 packet.1 ∈ interfaceCandidates65) : HalfKeyResolved65 (unpackReplayKey65 packet.1) := by
  obtain ⟨key,src,feed,encoded⟩ := packet
  change ((readPlacements65 encoded.toList).any (checkMovingRelease65 (unpackReplayKey65 key)
    (unpackReplayKey65 src) (unpackReplayKey65 feed))) = true at hit
  cases h : readPlacements65 encoded.toList with
  | none => rw [h] at hit; exact (Bool.noConfusion hit)
  | some origins =>
    rw [h] at hit
    exact movingRelease_resolved65 normalized hit

private def checkPinSeedRelease65 (target : HalfKey65) (dropped : Bool) (src key : HalfKey65)
    (origins : List (Site 6 × Site 6)) : Bool :=
  let seed := (moreDecider% pinSeed65) (gridOfKey65 target) dropped
  ((sameGrid seed (gridOfKey65 key) && hasMaterial (gridOfKey65 key)) &&
    ((moreDecider% halfRules65) (gridOfKey65 key) && checkHalfWordsStable65 key)) &&
    checkMovingRelease65 key src src origins

private theorem pinSeedRelease_of_check65 {target src key : HalfKey65} {dropped : Bool}
    {origins : List (Site 6 × Site 6)} (hit : checkPinSeedRelease65 target dropped src key origins = true) :
    (moreBridge% checkBaseHint65) ((moreDecider% pinSeed65) (gridOfKey65 target) dropped)
      (.release src.1 src.2.1 src.2.2) = true := by
  obtain ⟨base,released⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨geometry,checks⟩ := Bool.and_eq_true_iff.mp base
  obtain ⟨same,live⟩ := Bool.and_eq_true_iff.mp geometry
  obtain ⟨rules,steady⟩ := Bool.and_eq_true_iff.mp checks
  exact onePinSeed_of_summary65 ((sameGrid_iff _ _).mp same) live
    (((moreDecider% halfRules65_iff) _).mp rules) steady (releasePath_of_moving65 released)

private def checkOnePinPacket65 : PinPacket65 → Bool
  | (key,src,seed,mirrored,dropped,encoded) => (readPlacements65 encoded.toList).any fun origins =>
    let target := orientedKey65 (unpackReplayKey65 key) mirrored
    let h := gridOfKey65 target
    (((h 0 0 == .P && h 0 2 == .P) && (moreDecider% middleMatches65) h (!dropped)) &&
      onePinLandingPass65 target dropped) &&
      checkPinSeedRelease65 target dropped (unpackReplayKey65 src) (unpackReplayKey65 seed) origins

private theorem onePinPacket_resolved65 (packet : PinPacket65)
    (hit : checkOnePinPacket65 packet = true)
    (normalized : unpackReplayKey65 packet.1 ∈ interfaceCandidates65) : HalfKeyResolved65 (unpackReplayKey65 packet.1) := by
  obtain ⟨key,src,seed,mirrored,dropped,encoded⟩ := packet
  let target := orientedKey65 (unpackReplayKey65 key) mirrored
  let grid := gridOfKey65 target
  change ((readPlacements65 encoded.toList).any fun origins =>
    (((grid 0 0 == .P && grid 0 2 == .P) && (moreDecider% middleMatches65) grid (!dropped)) &&
      onePinLandingPass65 target dropped) &&
      checkPinSeedRelease65 target dropped (unpackReplayKey65 src) (unpackReplayKey65 seed) origins) = true at hit
  cases h : readPlacements65 encoded.toList with
  | none => rw [h] at hit; exact (Bool.noConfusion hit)
  | some origins =>
    rw [h] at hit
    obtain ⟨checks,seed⟩ := Bool.and_eq_true_iff.mp hit
    obtain ⟨pattern,replay⟩ := Bool.and_eq_true_iff.mp checks
    exact factorOnePin_reflected_resolved65 normalized
      (Bool.and_eq_true_iff.mpr ⟨pattern,Bool.and_eq_true_iff.mpr ⟨replay,pinSeedRelease_of_check65 seed⟩⟩)

private def movingReleasePackets65 : List MovingPacket65 :=
  [(983842837,983892052,983892052,"002112222332441442010120230231"),
   (916734101,916931285,916734485,"000002110112220221222332441442340"),
   (983842965,983892564,983892564,"002112222332441442010120230231340"),
   (983842841,983892068,983892068,"002112222332441442010120230231"),
   (983842969,983892580,983892580,"002112222332441442010120230231340"),
   (983842845,983892045,983892045,"000002110112222332441442230231"),
   (916734109,916931293,916734493,"000002110112220221222332441442340"),
   (983842973,983892557,983892557,"000002110112222332441442230231340"),
   (983842838,983892050,983892050,"000002112222332441442120230231"),
   (916734102,916931286,916734486,"000002110112220221222332441442340"),
   (983842966,983892562,983892562,"000002112222332441442120230231340"),
   (983842842,983892042,983892042,"000002110112222332441442230231"),
   (916734106,916931290,916734490,"000002110112220221222332441442340"),
   (983842970,983892554,983892554,"000002110112222332441442230231340"),
   (983842846,983892046,983892046,"000002110112222332441442230231"),
   (916734110,916931294,916734494,"000002110112220221222332441442340"),
   (983842974,983892558,983892558,"000002110112222332441442230231340"),
   (983842839,983892051,983892051,"000002112222332441442120230231"),
   (916734103,916931287,916734487,"000002110112220221222332441442340"),
   (983842967,983892563,983892563,"000002112222332441442120230231340"),
   (983842843,983892043,983892043,"000002110112222332441442230231"),
   (983842971,983892555,983892555,"000002110112222332441442230231340"),
   (983842847,983892047,983892047,"000110002112222332441442230231"),
   (916734111,916931295,916734495,"000110002112220221222332441442340"),
   (983842975,983892559,983892559,"000110002112222332441442230231340")]

private def onePinPackets65 : List PinPacket65 :=
  let a := "002112222331332010120121240"
  let b := "002112222331332010120121230340"
  let c := "000002112222331332120121240"
  let d := "000002112222331332120121230340"
  let e := "000002110220330331121122242"
  [(443301974,110313748,110301205,false,false,a), (447496278,111362324,111349781,false,false,a),
   (984367190,245580052,245567509,false,false,a), (451690582,112410900,112398357,false,false,a),
   (443302550,110314132,110301349,false,false,b), (447496854,111362708,111349925,false,false,b),
   (984367766,245580436,245567653,false,false,b), (451691158,112411284,112398501,false,false,b),
   (443301978,110313746,110301206,false,false,c), (447496282,111362322,111349782,false,false,c),
   (984367194,245580050,245567510,false,false,c), (451690586,112410898,112398358,false,false,c),
   (443302554,110314130,110301350,false,false,d), (447496858,111362706,111349926,false,false,d),
   (984367770,245580434,245567654,false,false,d), (451691162,112411282,112398502,false,false,d),
   (443301982,110313747,110301207,false,false,c), (447496286,111362323,111349783,false,false,c),
   (984367198,245580051,245567511,false,false,c), (451690590,112410899,112398359,false,false,c),
   (443302558,110314131,110301351,false,false,d), (447496862,111362707,111349927,false,false,d),
   (984367774,245580435,245567655,false,false,d), (451691166,112411283,112398503,false,false,d),
   (447483926,288571498,24318058,true,true,e), (984354838,288571626,24318186,true,true,e)]

def movingReleaseKeys65 : List HalfKey65 := movingReleasePackets65.map (unpackReplayKey65 ∘ Prod.fst)
def onePinReplayKeys65 : List HalfKey65 := onePinPackets65.map (unpackReplayKey65 ∘ Prod.fst)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem movingRelease_checked65 : movingReleasePackets65.all checkMovingPacket65 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem onePinReplay_checked65 : onePinPackets65.all checkOnePinPacket65 = true := by
  decide +kernel

local macro "moreCount%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.SixFiveCandidateCount 0 |>.str "TMAM") name.getId.toString)
local macro "moreEquiv%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.SixFiveCandidateEquiv 0 |>.str "TMAM") name.getId.toString)

private def moreNormalized65 (key : HalfKey65) : Bool :=
  let (l,m,r) := key
  (admissibleCol65 l && admissibleCol65 r && admissibleCol65 m) &&
    (match (moreCount% gaps65) m with | [a,b] => decide (a < b) | _ => false) &&
    ((moreCount% middleProfile65) m).any (fun profile => (moreEquiv% acceptsProfiles65) profile l r)

private theorem moreNormalized_of_check65 {key : HalfKey65} (hit : moreNormalized65 key = true) :
    key ∈ interfaceCandidates65 := by
  obtain ⟨l,m,r⟩ := key
  obtain ⟨conditions,profile⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨words,gaps⟩ := Bool.and_eq_true_iff.mp conditions
  obtain ⟨flanks,center⟩ := Bool.and_eq_true_iff.mp words
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp flanks
  have middle : m ∈ bidirectionalFailMiddle65 := by
    apply (mem_bidirectionalFailMiddle65 m).mpr
    refine ⟨(mem_admissibleColumns65 m).mpr center, ?_⟩
    match h : (moreCount% gaps65) m with
    | [a,b] => exact ⟨a,b,of_decide_eq_true (by simpa only [h] using gaps),rfl⟩
    | [] | [_] | _::_::_::_ => rw [h] at gaps; cases gaps
  exact (mem_interfaceCandidates65 l m r).mpr (Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨List.contains_iff_mem.mpr ((mem_admissibleColumns65 l).mpr left),
       List.contains_iff_mem.mpr ((mem_admissibleColumns65 r).mpr right)⟩,
      List.contains_iff_mem.mpr middle⟩,profile⟩)

set_option maxRecDepth 12000 in
private theorem moreReplayKeys_normalized65 : (movingReleaseKeys65 ++ onePinReplayKeys65).all moreNormalized65 = true := by
  decide +kernel

private theorem moreNormalized_mem65 {key : HalfKey65} (listed : key ∈ movingReleaseKeys65 ++ onePinReplayKeys65) :
    key ∈ interfaceCandidates65 := by
  exact moreNormalized_of_check65 (List.all_eq_true.mp moreReplayKeys_normalized65 _ listed)

theorem movingReleaseKeys_resolved65 {key : HalfKey65} (listed : key ∈ movingReleaseKeys65) : HalfKeyResolved65 key := by
  have normalized := moreNormalized_mem65 (List.mem_append_left _ listed)
  obtain ⟨packet,member,rfl⟩ := List.mem_map.mp listed
  exact movingPacket_resolved65 packet (List.all_eq_true.mp movingRelease_checked65 packet member) normalized

theorem onePinReplayKeys_resolved65 {key : HalfKey65} (listed : key ∈ onePinReplayKeys65) : HalfKeyResolved65 key := by
  have normalized := moreNormalized_mem65 (List.mem_append_right _ listed)
  obtain ⟨packet,member,rfl⟩ := List.mem_map.mp listed
  exact onePinPacket_resolved65 packet (List.all_eq_true.mp onePinReplay_checked65 packet member) normalized

theorem moreReplayKeys_card65 : movingReleaseKeys65.length = 25 ∧ onePinReplayKeys65.length = 26 ∧
    ((pilotStaticReleaseRecipes65.map Prod.fst) ++ movingReleaseKeys65 ++ onePinReplayKeys65).Nodup := by
  decide +kernel

/-- A cut prefix may use a release certificate in place of a direct peel. The append
    stage takes the column heights and support proof separately from that certificate. -/
theorem factorCutPrefixAppend_resolved65 (key : HalfKey65) (l m r : Nat) (seed : HalfBaseHint65)
    (bounds : l < 6 ∧ m < 6 ∧ r < 6)
    (normalized : key ∈ interfaceCandidates65)
    (prepared : let h := gridOfKey65 key
      let cuts := (moreDecider% cutVector65) l m r
      let pref := prefixGrid h cuts
      (moreBridge% checkBaseHint65) pref seed = true ∧ pref ≠ h ∧
        (∀ q, crystalCut h q ≤ cuts q) ∧ AppendableDelta pref h) : HalfKeyResolved65 key := by
  let h := gridOfKey65 key
  let cuts := (moreDecider% cutVector65) l m r
  let pref := prefixGrid h cuts
  let blank := (moreDecider% ordinaryPillar65) 0
  obtain ⟨rules,stable⟩ := normalized_rules65 normalized
  obtain ⟨base,different,crystals,delta⟩ := prepared
  obtain ⟨hl,hm,hr⟩ := bounds
  have clip : (moreDecider% prefixHeightsCheck65) h cuts = true := by
    apply List.all_eq_true.mpr
    intro q _
    have fits : cuts q ≤ 5 := by
      rcases (moreDecider% halfColumns65) q with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Nat.le_of_lt_succ hl
      · exact Nat.le_of_lt_succ hm
      · exact Nat.le_of_lt_succ hr
      all_goals exact Nat.zero_le 5
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true fits,decide_eq_true (crystals q)⟩
  have targetScaffold : scaffold65 h blank blank = h := by
    funext z q
    rcases (moreDecider% halfColumns65) q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have prefixScaffold : scaffold65 pref blank blank = pref := by
    funext z q
    rcases (moreDecider% halfColumns65) q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have scaffoldCuts : (moreDecider% scaffoldCuts65) cuts 0 0 = cuts := by
    funext q
    rcases (moreDecider% halfColumns65) q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have finish : (moreDecider% appendFinish65) h cuts 0 0 0 0 = true := by
    change (0 ≤ 0 && 0 ≤ 0 && (moreDecider% prefixHeightsCheck65) (scaffold65 h blank blank)
      ((moreDecider% scaffoldCuts65) cuts 0 0) && additionsSupported (scaffold65 pref blank blank)
      (scaffold65 h blank blank)) = true
    rw [targetScaffold,prefixScaffold,scaffoldCuts,clip,(additionsSupported_iff delta.1).mpr delta]
    rfl
  obtain ⟨checks,_⟩ := Bool.and_eq_true_iff.mp base
  obtain ⟨liveRules,prefStable⟩ := Bool.and_eq_true_iff.mp checks
  have live := (Bool.and_eq_true_iff.mp liveRules).1
  have before : (moreDecider% halfStable65) (scaffold65 pref blank blank) = true := by
    rwa [prefixScaffold]
  have changed : (!sameGrid pref h) = true := by
    cases eq : sameGrid pref h
    · rfl
    · exact (different ((sameGrid_iff _ _).mp eq)).elim
  have indices : ([l,m,r,0,0,0,0].all fun n => n < 6) = true := by simp [hl,hm,hr]
  have checked : checkHalfConstructHint65 h (.append l m r 0 0 0 0 (.base seed)) = true :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨((moreDecider% halfRules65_iff) _).mpr rules,((moreDecider% halfStable65_iff) _).mpr stable⟩,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨indices,clip⟩,
          Bool.and_eq_true_iff.mpr ⟨live,changed⟩⟩,before⟩,base⟩,finish⟩⟩
  exact halfKeyResolved65_of_cert (.construct _ checked)

/-- With a stable cut prefix, each new group needs just one landing foot. The foot
    test can be discharged on the unextended target before applying the append theorem. -/
theorem cutPrefixAppend_spatialMake65 {source pref target : Skeleton sixFive} (side : Side)
    (made : SpatialMake source) (cutEq : cut spatial source side = pref)
    (prefLive : NonemptyGrid spatial pref) (prefStable : Stable pref)
    (prefixed : ColumnPrefix pref target)
    (feet : ∀ g ∈ adhesionGroups (deltaRaw pref target) 5,
      ∃ p ∈ g, p.z = 0 ∨ Grid.raw .empty target {p with z := p.z - 1} ≠ .empty) :
    SpatialMake target := by
  have cutLive : NonemptyGrid spatial (cut spatial source side) := cutEq.symm ▸ prefLive
  have before : SpatialMake (cut spatial source side) := MakeWith.unary (.cut side) made cutLive
  have cutMade : SpatialMake pref := cutEq ▸ before
  have inv : SixFiveStableInv pref := by
    rcases sixFive_spatialMake_invariant cutMade with fixed | same
    · exact fixed
    · exact (sameSpineV3_not_stable same prefStable).elim
  exact stackAppend_preserves_spatialMake cutMade ((sixFive_stackAppend_iff_appendable _ _ inv).mpr
    ⟨prefixed,columnPrefix_delta_crystal_free prefixed,feet⟩)

/-- The temporary crystal runs can be destroyed before the tail is added. Each
    donor is checked on its own half, and the retained prefix is a stable mask. -/
theorem topCrystalPrefix_spatialMake65 (core pref target : Skeleton sixFive)
    (left right : Fin 5 → Role) (seam : Nat)
    (donors : ScaffoldPeel65 (scaffold65 core left right) seam)
    (mask : let x := scaffold65 core left right
      ∀ p, removeBroken (fun t => if Side.front.keeps t.q then Grid.raw .empty x t else .empty)
        (fusionGroups (Grid.raw .empty x) 5) p = Grid.raw .empty pref p)
    (live : NonemptyGrid spatial pref) (fixed : Stable pref) (tail : AppendableDelta pref target) :
    SpatialMake target := by
  let x := scaffold65 core left right
  have cutEq : cut spatial x .front = pref := by
    change collapse sixFive .empty id (fun p => if Side.front.keeps p.q then Grid.raw .empty x p else .empty)
      5 (fusionGroups (Grid.raw .empty x) 5) = pref
    rw [collapse_spatial_prepared,funext mask]
    exact fixed
  have made := sixFive_release_spatialMake core left right seam pref donors cutEq live
  have inv : SixFiveStableInv pref := by
    rcases sixFive_spatialMake_invariant made with stable | same
    · exact stable
    · exact (sameSpineV3_not_stable same fixed).elim
  exact stackAppend_preserves_spatialMake made ((sixFive_stackAppend_iff_appendable _ _ inv).mpr tail)

private def cutPrefixExamples65 : List (Nat × MovingPacket65) :=
  let n : MovingPacket65 := (983842841,983892068,983892068,"002112222332441442010120230231")
  let c : MovingPacket65 := (983842843,983892043,983892043,"000002110112222332441442230231")
  [(983842905,n),(983843417,n),(983842907,c),(983843419,c)]

private def cutPrefixExampleCheck65 (entry : Nat × MovingPacket65) : Bool :=
  let (code,packet) := entry
  let key := unpackReplayKey65 code
  let h := gridOfKey65 key
  let cuts := (moreDecider% cutVector65) 3 5 5
  let pref := prefixGrid h cuts
  ((movingReleasePackets65.contains packet && moreNormalized65 key) &&
    (sameGrid pref (gridOfKey65 (unpackReplayKey65 packet.1)) && !sameGrid pref h)) &&
    ((moreDecider% prefixHeightsCheck65) h cuts && additionsSupported pref h)

private theorem cutPrefixExamples_checked65 : cutPrefixExamples65.all cutPrefixExampleCheck65 = true := by
  decide +kernel

private theorem cutPrefixExample_resolved65 (entry : Nat × MovingPacket65) (hit : cutPrefixExampleCheck65 entry = true) :
    HalfKeyResolved65 (unpackReplayKey65 entry.1) := by
  obtain ⟨code,packet⟩ := entry
  let key := unpackReplayKey65 code
  let h := gridOfKey65 key
  let cuts := (moreDecider% cutVector65) 3 5 5
  let pref := prefixGrid h cuts
  obtain ⟨root,tail⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨membership,shape⟩ := Bool.and_eq_true_iff.mp root
  obtain ⟨packetHit,normalized⟩ := Bool.and_eq_true_iff.mp membership
  obtain ⟨prefixHit,diff⟩ := Bool.and_eq_true_iff.mp shape
  obtain ⟨clip,support⟩ := Bool.and_eq_true_iff.mp tail
  have same : pref = gridOfKey65 (unpackReplayKey65 packet.1) := (sameGrid_iff _ _).mp prefixHit
  have different : pref ≠ h := by
    intro eq
    change (!sameGrid pref h) = true at diff
    rw [(sameGrid_iff _ _).mpr eq] at diff
    cases diff
  have prefixed := (moreDecider% prefixHeightsCheck65_sound) clip
  have crystals (q : Fin 6) : crystalCut h q ≤ cuts q :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp clip q (List.mem_finRange q))).2
  have delta := (additionsSupported_iff prefixed).mp support
  have listed : packet ∈ movingReleasePackets65 := List.contains_iff_mem.mp packetHit
  have domain : unpackReplayKey65 packet.1 ∈ interfaceCandidates65 :=
    moreNormalized_mem65 (List.mem_append_left _ (List.mem_map.mpr ⟨packet,listed,rfl⟩))
  have halfOfNormalized (k : HalfKey65) (d : k ∈ interfaceCandidates65) : Half65 (gridOfKey65 k) := by
    obtain ⟨l,m,r⟩ := k
    exact (bidirectionalFailLeft65_reconstruct l m r ((halfKeyCoverage65_exact_domain.2.2 l m r).mp d)).1
  have half := halfOfNormalized _ domain
  obtain ⟨rules,steady⟩ := normalized_rules65 domain
  obtain ⟨keyCode,src,feed,encoded⟩ := packet
  have releaseHit := List.all_eq_true.mp movingRelease_checked65 _ listed
  change (readPlacements65 encoded.toList).any (checkMovingRelease65 (unpackReplayKey65 keyCode)
    (unpackReplayKey65 src) (unpackReplayKey65 feed)) = true at releaseHit
  cases placement : readPlacements65 encoded.toList with
  | none => rw [placement] at releaseHit; exact (Bool.noConfusion releaseHit)
  | some origins =>
    rw [placement] at releaseHit
    let source := unpackReplayKey65 src
    have seed : (moreBridge% checkBaseHint65) pref (.release source.1 source.2.1 source.2.2) = true := by
      rw [same]
      exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨(hasMaterial_iff _).mpr half.1,((moreDecider% halfRules65_iff) _).mpr rules⟩,
        ((moreDecider% halfStable65_iff) _).mpr steady⟩,releasePath_of_moving65 releaseHit⟩
    exact factorCutPrefixAppend_resolved65 key 3 5 5 _ (by decide) (moreNormalized_of_check65 normalized)
      ⟨seed,different,crystals,delta⟩

def cutPrefixPilotKeys65 : List HalfKey65 := cutPrefixExamples65.map (unpackReplayKey65 ∘ Prod.fst)

theorem cutPrefixPilotKeys_resolved65 {key : HalfKey65} (listed : key ∈ cutPrefixPilotKeys65) : HalfKeyResolved65 key := by
  obtain ⟨entry,member,rfl⟩ := List.mem_map.mp listed
  exact cutPrefixExample_resolved65 entry (List.all_eq_true.mp cutPrefixExamples_checked65 entry member)

theorem cutPrefixPilotKeys_card65 : cutPrefixPilotKeys65.length = 4 ∧
    (movingReleaseKeys65 ++ onePinReplayKeys65 ++ cutPrefixPilotKeys65).Nodup := by
  decide +kernel

end TMAM
