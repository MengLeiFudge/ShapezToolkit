import TMAM.SixFiveSolver
import TMAM.SixFiveHalfLocal
import TMAM.SixFiveForbidden
import TMAM.SixFiveProjection

namespace TMAM

set_option backward.isDefEq.respectTransparency true

private def halfRules65 (x : Skeleton sixFive) : Bool :=
  (List.finRange 6).all fun q => admissible ((List.finRange 5).map fun z => x z q)

private theorem halfRules65_iff (x : Skeleton sixFive) : halfRules65 x = true ↔ A x := by
  simp [halfRules65,A]

private def halfStable65 (x : Skeleton sixFive) : Bool := sameGrid (spatialF x) x

private theorem halfStable65_iff (x : Skeleton sixFive) : halfStable65 x = true ↔ Stable x :=
  sameGrid_iff _ _

private theorem halfColumns65 : ∀ q : Fin 6, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by decide

private def core65 (a b c : Fin 5 → Role) : Skeleton sixFive :=
  fun z q => if q = 0 then a z else if q = 1 then b z else if q = 2 then c z else .empty

private def blank65 : Skeleton sixFive := fun _ _ => .empty

private theorem blank_of_noMaterial65 {x : Skeleton sixFive} (h : hasMaterial x = false) (z : Fin 5) (q : Fin 6) :
    x z q = .empty := Classical.byContradiction fun ne =>
  Bool.noConfusion (h.symm.trans ((hasMaterial_iff x).mpr ⟨z,q,ne⟩))

private theorem prefixHalf65 {x : Skeleton sixFive} (half : Half65 x) (cuts : Fin 6 → Nat)
    (live : NonemptyGrid spatial (prefixGrid x cuts)) : Half65 (prefixGrid x cuts) := by
  refine ⟨live, fun z q off => ?_⟩
  simp [prefixGrid,half.2 z q off]

private def seamHalfCheck65 (x : Skeleton sixFive) : Bool :=
  !hasMaterial x || (halfRules65 x && halfStable65 x && peels65 x)

private theorem seamHalfCheck65_sound {x : Skeleton sixFive} (h : seamHalfCheck65 x = true) :
    ScaffoldHalfReady65 x := by
  rcases Bool.or_eq_true_iff.mp h with empty | ready
  · exact Or.inl (blank_of_noMaterial65 (by simpa only [Bool.not_eq_true'] using empty))
  · obtain ⟨checks,peel⟩ := Bool.and_eq_true_iff.mp ready
    obtain ⟨rules,steady⟩ := Bool.and_eq_true_iff.mp checks
    exact Or.inr ⟨(halfRules65_iff _).mp rules,(halfStable65_iff _).mp steady,peel⟩

private def crossSeamCheck65 (x : Skeleton sixFive) (seam : Nat) : Bool :=
  seamHalfCheck65 (scaffoldHalf65 x seam) && seamHalfCheck65 (scaffoldHalf65 x (seam+3))

private theorem crossSeamCheck65_sound {x : Skeleton sixFive} {seam : Nat} (cross : seam = 1 ∨ seam = 2)
    (h : crossSeamCheck65 x seam = true) : ScaffoldPeel65 x seam :=
  ⟨cross,seamHalfCheck65_sound (Bool.and_eq_true_iff.mp h).1,seamHalfCheck65_sound (Bool.and_eq_true_iff.mp h).2⟩

private def anyCrossSeam65 (x : Skeleton sixFive) : Bool := crossSeamCheck65 x 1 || crossSeamCheck65 x 2

private theorem anyCrossSeam65_sound {x : Skeleton sixFive} (h : anyCrossSeam65 x = true) :
    ∃ seam, ScaffoldPeel65 x seam := by
  rcases Bool.or_eq_true_iff.mp h with first | second
  · exact ⟨1,crossSeamCheck65_sound (Or.inl rfl) first⟩
  · exact ⟨2,crossSeamCheck65_sound (Or.inr rfl) second⟩

private def columnOf65 (word : List Role) (z : Fin 5) : Role := word[z.val]?.getD .empty

private def noncrystalRows65 (col : Fin 5 → Role) : List (Fin 5) :=
  (List.finRange 5).filter fun z => col z == .N || col z == .P

private def touchesRetained65 (x : Skeleton sixFive) (z : Fin 5) (q : Fin 6) : Bool :=
  let raw := Grid.raw Role.empty x
  raw ⟨z.val+1,q⟩ == .C || (0 < z.val && raw ⟨z.val-1,q⟩ == .C) ||
    raw ⟨z.val,q+1⟩ == .C || raw ⟨z.val,q-1⟩ == .C

private def releaseColumns65 (h : Skeleton sixFive) (q : Fin 6) : List (Fin 5 → Role) :=
  let target := fun z => h z q
  let retained := (List.finRange 5).filter fun z => target z == .C
  let desired := noncrystalRows65 target
  (admissibleColumns65.map columnOf65).filter fun src =>
    let old := noncrystalRows65 src
    ((List.finRange 5).all fun z =>
      if target z == .C then src z == .C else !(src z == .C && touchesRetained65 h z q)) &&
    old.length == desired.length && (old.zip desired).all fun (s,d) =>
      src s == target d && d.val ≤ s.val && !(retained.any fun r => d.val ≤ r.val && r.val ≤ s.val)

private def releaseHelper65 (h : Skeleton sixFive) (q : Fin 6) (src : Fin 5 → Role) (z : Fin 5) : Role :=
  if src z == .C && h z q != .C then .C else .N

private def releaseTrial65 (h : Skeleton sixFive) (a b c : Fin 5 → Role) : Bool :=
  let seed := core65 a b c
  let padded := scaffold65 seed (releaseHelper65 h 0 a) (releaseHelper65 h 2 c)
  let left := peelsRight65 seed
  let right := peelsLeft65 seed
  (left || right) && sameGrid (cut spatial padded .front) h &&
    ((left && crossSeamCheck65 padded 2) || (right && crossSeamCheck65 padded 1))

/-- Keep the target crystals and the column order of ordinary cells and pins,
    then check the final cut with the outer crystal helpers in place. -/
def releaseCheck65 (h : Skeleton sixFive) : Bool :=
  let left := releaseColumns65 h 0
  let right := releaseColumns65 h 2
  (releaseColumns65 h 1).any fun b => left.any fun a => right.any fun c => releaseTrial65 h a b c

theorem releaseCheck65_sound (h : Skeleton sixFive) (live : NonemptyGrid spatial h)
    (check : releaseCheck65 h = true) : SpatialMake h := by
  obtain ⟨b,_,middle⟩ := List.any_eq_true.mp check
  obtain ⟨a,_,left⟩ := List.any_eq_true.mp middle
  obtain ⟨c,_,ok⟩ := List.any_eq_true.mp left
  let seed := core65 a b c
  let l := releaseHelper65 h 0 a
  let r := releaseHelper65 h 2 c
  let padded := scaffold65 seed l r
  have facts : ((peelsRight65 seed || peelsLeft65 seed) && sameGrid (cut spatial padded .front) h) = true ∧
      ((peelsRight65 seed && crossSeamCheck65 padded 2) || (peelsLeft65 seed && crossSeamCheck65 padded 1)) = true :=
    Bool.and_eq_true_iff.mp ok
  have exactCut : cut spatial padded .front = h := (sameGrid_iff _ _).mp (Bool.and_eq_true_iff.mp facts.1).2
  rcases Bool.or_eq_true_iff.mp facts.2 with atTwo | atOne
  · exact sixFive_release_spatialMake seed l r 2 h
      (crossSeamCheck65_sound (Or.inr rfl) (Bool.and_eq_true_iff.mp atTwo).2) exactCut live
  · exact sixFive_release_spatialMake seed l r 1 h
      (crossSeamCheck65_sound (Or.inl rfl) (Bool.and_eq_true_iff.mp atOne).2) exactCut live

private def baseHalfCheck65 (h : Skeleton sixFive) : Bool :=
  hasMaterial h && halfRules65 h && halfStable65 h && (peels65 h || releaseCheck65 h)

private theorem baseHalfCheck65_live {h : Skeleton sixFive} (hit : baseHalfCheck65 h = true) :
    NonemptyGrid spatial h :=
  (hasMaterial_iff _).mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).1).1).1

private theorem baseHalfCheck65_sound {h : Skeleton sixFive} (half : Half65 h) (hit : baseHalfCheck65 h = true) :
    SpatialMake h ∧ Stable h := by
  obtain ⟨checked,path⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨accepted,fixed⟩ := Bool.and_eq_true_iff.mp checked
  have steady := (halfStable65_iff _).mp fixed
  refine ⟨?_,steady⟩
  rcases Bool.or_eq_true_iff.mp path with peel | release
  · exact sixFive_peel_spatialMake h half ((halfRules65_iff _).mp (Bool.and_eq_true_iff.mp accepted).2) steady peel
  · exact releaseCheck65_sound h half.1 release

private theorem scaffoldLive65 {x : Skeleton sixFive} (half : Half65 x) (l r : Fin 5 → Role) :
    NonemptyGrid spatial (scaffold65 x l r) := by
  obtain ⟨z,q,live⟩ := half.1
  have kept : q.val < 3 := Nat.lt_of_not_ge (fun outside => live (half.2 z q outside))
  exact ⟨z,q,by simpa [scaffold65,Side.keeps,kept] using live⟩

private theorem attachScaffold65 {x : Skeleton sixFive} {l r : Fin 5 → Role} (half : Half65 x)
    (made : SpatialMake x) (steady : Stable x) (fixed : Stable (scaffold65 blank65 l r))
    (construct : NonemptyGrid spatial (scaffold65 blank65 l r) → SpatialMake (scaffold65 blank65 l r)) :
    SpatialMake (scaffold65 x l r) := by
  let helpers := scaffold65 blank65 l r
  have complementary : ∀ q : Fin 6, Side.back.keeps q = !Side.front.keeps q := by decide
  have inside (z : Fin 5) (q : Fin 6) (out : Side.front.keeps q = false) : x z q = .empty := by
    have off : ∀ q : Fin 6, Side.front.keeps q = false → 3 ≤ q.val := by decide
    exact half.2 z q (off q out)
  have outside (z : Fin 5) (q : Fin 6) (out : Side.back.keeps q = false) : helpers z q = .empty := by
    have kept : Side.front.keeps q = true := by simpa [complementary] using out
    simp [helpers,scaffold65,kept,blank65]
  by_cases live : NonemptyGrid spatial helpers
  · have joined : mergeHalves x helpers = scaffold65 x l r := by
      funext z q
      cases kept : Side.front.keeps q <;> simp [mergeHalves,helpers,scaffold65,kept]
    exact joined ▸ strip_make_merge_stable x helpers made (construct live) steady fixed inside outside
  · have eq : scaffold65 x l r = x := by
      funext z q
      cases kept : Side.front.keeps q
      · have blank : helpers z q = .empty := Classical.byContradiction (fun h => live ⟨z,q,h⟩)
        rw [inside _ _ kept]
        simpa [helpers,scaffold65,kept] using blank
      · simp [scaffold65,kept]
    exact eq.symm ▸ made

private def ordinaryPillar65 (height : Nat) (z : Fin 5) : Role := if z.val < height then .N else .empty

private theorem ordinaryPillar65_free (height : Nat) (z : Fin 5) : ordinaryPillar65 height z ≠ .C := by
  unfold ordinaryPillar65; split <;> decide

private theorem ordinaryScaffold65_ready (left right : Nat) :
    let helpers := scaffold65 blank65 (ordinaryPillar65 left) (ordinaryPillar65 right)
    Stable helpers ∧ (NonemptyGrid spatial helpers → SpatialMake helpers) := by
  let helpers := scaffold65 blank65 (ordinaryPillar65 left) (ordinaryPillar65 right)
  have free (z : Fin 5) (q : Fin 6) : helpers z q ≠ .C := by
    rcases halfColumns65 q with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Role.noConfusion
    · exact Role.noConfusion
    · exact Role.noConfusion
    · exact ordinaryPillar65_free right z
    · exact Role.noConfusion
    · exact ordinaryPillar65_free left z
  have foot (height : Nat) (z : Fin 5) (live : ordinaryPillar65 height z ≠ .empty) :
      ordinaryPillar65 height ⟨z.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ ≠ .empty := by
    have inside : z.val < height := Classical.byContradiction (fun h => live (ite_eq_right h))
    have below : z.val-1 < height := by omega
    simp [ordinaryPillar65,below]
  have stable : Stable helpers := grounded_stable _ (solid_columns_grounded helpers (by
    intro z q _ live
    rcases halfColumns65 q with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (live rfl).elim
    · exact (live rfl).elim
    · exact (live rfl).elim
    · exact foot right z live
    · exact (live rfl).elim
    · exact foot left z live))
  exact ⟨stable,fun live => (crystal_free_spatialMake_iff _ free).mpr ⟨stable,live⟩⟩

private def cutVector65 (l m r : Nat) : Fin 6 → Nat := fun q =>
  if q = 0 then l else if q = 1 then m else if q = 2 then r else 0

private def scaffoldCuts65 (cuts : Fin 6 → Nat) (left right : Nat) : Fin 6 → Nat :=
  fun q => if q = 5 then left else if q = 3 then right else cuts q

private theorem ordinaryScaffold65_prefix (h : Skeleton sixFive) (cuts : Fin 6 → Nat)
    (ls rs le re : Nat) (left : ls ≤ le) (right : rs ≤ re) :
    prefixGrid (scaffold65 h (ordinaryPillar65 le) (ordinaryPillar65 re)) (scaffoldCuts65 cuts ls rs) =
      scaffold65 (prefixGrid h cuts) (ordinaryPillar65 ls) (ordinaryPillar65 rs) := by
  have pillar (s e : Nat) (bound : s ≤ e) (z : Fin 5) :
      (if z.val < s then ordinaryPillar65 e z else .empty) = ordinaryPillar65 s z := by
    by_cases retained : z.val < s
    · simp [ordinaryPillar65,retained,Nat.lt_of_lt_of_le retained bound]
    · simp [ordinaryPillar65,retained]
  funext z q
  rcases halfColumns65 q with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · rfl
  · exact pillar rs re right z
  · change (if z.val < cuts 4 then Role.empty else .empty) = .empty
    split <;> rfl
  · exact pillar ls le left z

private def prefixHeightsCheck65 (h : Skeleton sixFive) (cuts : Fin 6 → Nat) : Bool :=
  (List.finRange 6).all fun q => cuts q ≤ 5 && crystalCut h q ≤ cuts q

private theorem prefixHeightsCheck65_sound {h : Skeleton sixFive} {cuts : Fin 6 → Nat}
    (hit : prefixHeightsCheck65 h cuts = true) : ColumnPrefix (prefixGrid h cuts) h := by
  have every (q : Fin 6) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hit q (List.mem_finRange _))
  exact prefixGrid_columnPrefix h cuts (fun q => of_decide_eq_true (every q).1) (fun q => of_decide_eq_true (every q).2)

private def appendFinish65 (h : Skeleton sixFive) (cuts : Fin 6 → Nat) (ls rs le re : Nat) : Bool :=
  let finish := scaffold65 h (ordinaryPillar65 le) (ordinaryPillar65 re)
  let before := scaffold65 (prefixGrid h cuts) (ordinaryPillar65 ls) (ordinaryPillar65 rs)
  ls ≤ le && rs ≤ re && prefixHeightsCheck65 finish (scaffoldCuts65 cuts ls rs) && additionsSupported before finish

private def appendTrial65 (h : Skeleton sixFive) (cuts : Fin 6 → Nat) : Bool :=
  let core := prefixGrid h cuts
  hasMaterial core && !sameGrid core h &&
    let base := baseHalfCheck65 core
    (List.range 6).any fun ls => (List.range 6).any fun rs =>
      let before := scaffold65 core (ordinaryPillar65 ls) (ordinaryPillar65 rs)
      halfStable65 before && (base || anyCrossSeam65 before) &&
        (List.range 6).any fun le => (List.range 6).any fun re => appendFinish65 h cuts ls rs le re

/-- Search crystal-preserving prefixes and ordinary helper heights. The delta
    check tests the support of each new adhesion group, including the helper cells. -/
def appendCheck65 (h : Skeleton sixFive) : Bool :=
  (List.range 6).any fun l => (List.range 6).any fun m => (List.range 6).any fun r =>
    let cuts := cutVector65 l m r
    prefixHeightsCheck65 h cuts && appendTrial65 h cuts

private theorem appendFinish65_sound {h : Skeleton sixFive} {cuts : Fin 6 → Nat} {ls rs le re : Nat}
    (hit : appendFinish65 h cuts ls rs le re = true) :
    AppendableDelta (scaffold65 (prefixGrid h cuts) (ordinaryPillar65 ls) (ordinaryPillar65 rs))
      (scaffold65 h (ordinaryPillar65 le) (ordinaryPillar65 re)) := by
  obtain ⟨checks,supported⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨grows,valid⟩ := Bool.and_eq_true_iff.mp checks
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp grows
  have pref := prefixHeightsCheck65_sound valid
  rw [ordinaryScaffold65_prefix h cuts ls rs le re (of_decide_eq_true left) (of_decide_eq_true right)] at pref
  exact (additionsSupported_iff pref).mp supported

theorem appendCheck65_sound (h : Skeleton sixFive) (half : Half65 h) (stable : Stable h)
    (hit : appendCheck65 h = true) : SpatialMake h := by
  obtain ⟨l,_,outer⟩ := List.any_eq_true.mp hit
  obtain ⟨m,_,middle⟩ := List.any_eq_true.mp outer
  obtain ⟨r,_,inner⟩ := List.any_eq_true.mp middle
  let cuts := cutVector65 l m r
  let core := prefixGrid h cuts
  have trial : appendTrial65 h cuts = true := (Bool.and_eq_true_iff.mp inner).2
  obtain ⟨coreCheck,search⟩ := Bool.and_eq_true_iff.mp trial
  have coreHalf := prefixHalf65 half cuts ((hasMaterial_iff core).mp (Bool.and_eq_true_iff.mp coreCheck).1)
  obtain ⟨ls,_,starts⟩ := List.any_eq_true.mp search
  obtain ⟨rs,_,start⟩ := List.any_eq_true.mp starts
  let before := scaffold65 core (ordinaryPillar65 ls) (ordinaryPillar65 rs)
  have checks : (halfStable65 before && (baseHalfCheck65 core || anyCrossSeam65 before)) = true ∧
      ((List.range 6).any fun le => (List.range 6).any fun re => appendFinish65 h cuts ls rs le re) = true :=
    Bool.and_eq_true_iff.mp start
  obtain ⟨steady,prep⟩ := Bool.and_eq_true_iff.mp checks.1
  have built : SpatialMake before := by
    rcases Bool.or_eq_true_iff.mp prep with base | seam
    · obtain ⟨made,fixed⟩ := baseHalfCheck65_sound coreHalf base
      obtain ⟨helpersFixed,helpersMade⟩ := ordinaryScaffold65_ready ls rs
      exact attachScaffold65 coreHalf made fixed helpersFixed helpersMade
    · obtain ⟨k,cross⟩ := anyCrossSeam65_sound seam
      exact scaffold65_spatialMake_of_peel core _ _ k cross (scaffoldLive65 coreHalf _ _)
  obtain ⟨le,_,ends⟩ := List.any_eq_true.mp checks.2
  obtain ⟨re,_,finish⟩ := List.any_eq_true.mp ends
  exact sixFive_append_spatialMake before h _ _ built ((halfStable65_iff before).mp steady)
    (appendFinish65_sound finish) (ordinaryPillar65_free le) (ordinaryPillar65_free re) half stable

private def middleMatches65 (h : Skeleton sixFive) (raised : Bool) : Bool :=
  h 0 1 == .empty && h 1 1 == (if raised then .empty else .N) &&
    h 2 1 == (if raised then .N else .empty) && h 3 1 == .empty && h 4 1 == .C

private def lowSide65 (h : Skeleton sixFive) (dropped : Bool) : Fin 6 :=
  let low := h (if dropped then 1 else 2) 0
  if low != .empty && low != .P then 0 else 2

private def pinSeedColumn65 (h : Skeleton sixFive) (dropped : Bool) (q : Fin 6) (z : Fin 5) : Role :=
  if dropped && q == 1 then
    if z == 1 then h 1 1 else if z == 3 then h 4 1 else .empty
  else if dropped && q == lowSide65 h dropped then
    if z == 0 then .C else if z == 1 || z == 2 then h z q else .empty
  else Grid.raw .empty h ⟨z.val+1,q⟩

private def pinSeed65 (h : Skeleton sixFive) (dropped : Bool) : Skeleton sixFive :=
  core65 (pinSeedColumn65 h dropped 0) (pinSeedColumn65 h dropped 1) (pinSeedColumn65 h dropped 2)

private theorem pinSeedHalf65 {h : Skeleton sixFive} {dropped : Bool}
    (live : NonemptyGrid spatial (pinSeed65 h dropped)) : Half65 (pinSeed65 h dropped) := by
  refine ⟨live,fun z q off => ?_⟩
  have inside : ∀ q : Fin 6, 3 ≤ q.val → q ≠ 0 ∧ q ≠ 1 ∧ q ≠ 2 := by decide
  have ⟨l,m,r⟩ := inside q off
  simp [pinSeed65,core65,l,m,r]

private def pinTowerLeft65 (h : Skeleton sixFive) (dropped : Bool) (_ : Fin 5) : Role :=
  if dropped && lowSide65 h dropped == 0 then .C else .empty

private def pinTowerRight65 (h : Skeleton sixFive) (dropped : Bool) (_ : Fin 5) : Role :=
  if dropped && lowSide65 h dropped == 2 then .C else .empty

private def pinPrepared65 (h : Skeleton sixFive) (dropped : Bool) : Skeleton sixFive :=
  scaffold65 (pinSeed65 h dropped) (pinTowerLeft65 h dropped) (pinTowerRight65 h dropped)

private def crystalTower65 (q : Fin 6) : Skeleton sixFive := fun _ j => if j = q then .C else .empty

private theorem crystalTower65_stable (q : Fin 6) : Stable (crystalTower65 q) := by
  apply grounded_stable
  apply solid_columns_grounded
  intro z j _ live
  exact live

private theorem crystalTower65_made (q : Fin 6) : SpatialMake (crystalTower65 q) := by
  have seed : SpatialMake (crystalTower65 0) := by
    refine sixFive_peel_spatialMake _ ⟨⟨0,0,by decide⟩,?_⟩ ?_ (crystalTower65_stable 0) ?_
    · intro z j off
      simp [crystalTower65, show j ≠ 0 from fun eq => by subst j; contradiction]
    · exact (halfRules65_iff _).mp (by decide +kernel)
    · decide +kernel
  have eq : rotate (crystalTower65 0) q.val = crystalTower65 q := by
    funext z j
    change (if unturnCol j q.val = 0 then Role.C else .empty) = if j = q then .C else .empty
    have turn : ∀ q : Fin 6, turnCol (c := sixFive) 0 q.val = q := by decide
    have same : unturnCol (c := sixFive) j q.val = 0 ↔ j = q := by
      constructor
      · intro hit
        rw [← turn_unturn j q.val,hit,turn]
      · intro eq
        rw [eq]
        have self : ∀ q : Fin 6, unturnCol (c := sixFive) q q.val = 0 := by decide
        exact self q
    simp [same]
  have nonempty : NonemptyGrid spatial (crystalTower65 q) := ⟨0,q,by
    change (if q = q then Role.C else .empty) ≠ .empty
    simp⟩
  have live : NonemptyGrid spatial (rotate (crystalTower65 0) q.val) := eq.symm ▸ nonempty
  have made : SpatialMake (rotate (crystalTower65 0) q.val) := MakeWith.unary (.rotate q.val) seed live
  exact eq ▸ made

private theorem pinPrepared65_made {h : Skeleton sixFive} {dropped : Bool}
    (hit : baseHalfCheck65 (pinSeed65 h dropped) = true) : SpatialMake (pinPrepared65 h dropped) := by
  let core := pinSeed65 h dropped
  have half := pinSeedHalf65 (baseHalfCheck65_live hit)
  obtain ⟨made,fixed⟩ := baseHalfCheck65_sound half hit
  cases dropped with
  | false =>
    have eq : pinPrepared65 h false = core := by
      funext z q
      rcases halfColumns65 q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    exact eq.symm ▸ made
  | true =>
    let l := pinTowerLeft65 h true
    let r := pinTowerRight65 h true
    let helpers := scaffold65 blank65 l r
    let q : Fin 6 := if lowSide65 h true == 0 then 5 else 3
    have eq : helpers = crystalTower65 q := by
      have choice : lowSide65 h true = 0 ∨ lowSide65 h true = 2 := by
        change (if h 1 0 != .empty && h 1 0 != .P then (0 : Fin 6) else 2) = 0 ∨
          (if h 1 0 != .empty && h 1 0 != .P then (0 : Fin 6) else 2) = 2
        by_cases solid : (h 1 0 != .empty && h 1 0 != .P) = true <;> simp [solid]
      funext z j
      rcases choice with low | low <;>
        rcases halfColumns65 j with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [helpers,l,r,q,scaffold65,blank65,crystalTower65,pinTowerLeft65,pinTowerRight65,low,Side.keeps] <;> decide
    have helperStable : Stable helpers := eq.symm ▸ crystalTower65_stable q
    have helperMade : SpatialMake helpers := eq.symm ▸ crystalTower65_made q
    exact attachScaffold65 half made fixed helperStable (fun _ => helperMade)

private def onePinTrial65 (h : Skeleton sixFive) (dropped : Bool) : Bool :=
  middleMatches65 h (!dropped) && sameGrid (cut spatial (pin spatial (pinPrepared65 h dropped)) .front) h &&
    baseHalfCheck65 (pinSeed65 h dropped)

/-- Check the two middle-column patterns, then replay the prescribed pin and cut. -/
def onePinCheck65 (h : Skeleton sixFive) : Bool :=
  h 0 0 == .P && h 0 2 == .P && (onePinTrial65 h false || onePinTrial65 h true)

theorem onePinCheck65_sound (h : Skeleton sixFive) (live : NonemptyGrid spatial h)
    (hit : onePinCheck65 h = true) : SpatialMake h := by
  have trial (dropped : Bool) (check : onePinTrial65 h dropped = true) : SpatialMake h := by
    obtain ⟨checked,seed⟩ := Bool.and_eq_true_iff.mp check
    have exactCut := (sameGrid_iff _ _).mp (Bool.and_eq_true_iff.mp checked).2
    exact sixFive_onePin_spatialMake _ h (pinPrepared65_made seed) exactCut live
  exact (Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).2).elim (trial false) (trial true)

/-- Check rule A and stability, then try peeling, release, append and one-pin preparation. -/
def fiveLayerHalfCheck65 (h : Skeleton sixFive) : Bool :=
  halfRules65 h && halfStable65 h && (peels65 h || releaseCheck65 h || appendCheck65 h || onePinCheck65 h)

/-- An admissible, stable half that peels is accepted before the local searches. -/
theorem fiveLayerHalfCheck65_of_peels (h : Skeleton sixFive) (rules : A h) (stable : Stable h)
    (peels : peels65 h = true) : fiveLayerHalfCheck65 h = true := by
  simp only [fiveLayerHalfCheck65,(halfRules65_iff h).mpr rules,(halfStable65_iff h).mpr stable,
    peels,Bool.true_or,Bool.and_self]

/-- This includes all 192 suspended skeletons classified outside the support class. -/
theorem fiveLayerHalfCheck65_of_nonKSkeletonHalf (h : Skeleton sixFive) (form : NonKSkeletonHalf65 h) :
    fiveLayerHalfCheck65 h = true :=
  fiveLayerHalfCheck65_of_peels h (spatialMake_implies_A h (nonKSkeletonHalf65_spatialMake h form))
    (nonKSkeletonHalf65_stable h form) (nonKSkeletonHalf65_peels form)

theorem fiveLayerHalfCheck65_sound (h : Skeleton sixFive) :
    Half65 h → fiveLayerHalfCheck65 h = true → SpatialMake h := by
  intro half hit
  obtain ⟨initial,paths⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨a,s⟩ := Bool.and_eq_true_iff.mp initial
  have stable := (halfStable65_iff _).mp s
  rcases Bool.or_eq_true_iff.mp paths with prior | onePin
  · rcases Bool.or_eq_true_iff.mp prior with seed | append
    · rcases Bool.or_eq_true_iff.mp seed with peel | release
      · exact sixFive_peel_spatialMake h half ((halfRules65_iff _).mp a) stable peel
      · exact releaseCheck65_sound h half.1 release
    · exact appendCheck65_sound h half stable append
  · exact onePinCheck65_sound h half.1 onePin

theorem fiveLayerHalfCheck65_make_sound (h : Shape sixFive) :
    Half65 (erase h) → fiveLayerHalfCheck65 (erase h) = true → Make h :=
  fun half hit => (make_iff_spatialMake h).mpr (fiveLayerHalfCheck65_sound _ half hit)

/-- The full solver using the local five-layer half checks at its roots. -/
def solveSixFiveFull (x : Skeleton sixFive) : Bool := solveSixFive fiveLayerHalfCheck65 x

theorem solveSixFiveFull_sound (x : Skeleton sixFive) : solveSixFiveFull x = true → SpatialMake x :=
  solveSixFive_sound fiveLayerHalfCheck65_sound x

theorem solveSixFiveFull_make_sound (x : Shape sixFive) : solveSixFiveFull (erase x) = true → Make x :=
  fun hit => (make_iff_spatialMake x).mpr (solveSixFiveFull_sound _ hit)

end TMAM
