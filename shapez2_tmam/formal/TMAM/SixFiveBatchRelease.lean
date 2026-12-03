import TMAM.SixFiveBatchAppend
import TMAM.SixFiveFactorRelease

namespace TMAM

local macro "releaseBatch%" mod:ident name:ident : term =>
  return Lean.mkIdent (Lean.Name.num (Lean.Name.str `_private.TMAM mod.getId.toString) 0 |>.str "TMAM" |>.str name.getId.toString)
local macro "releaseBatchUnfold" mod:ident name:ident : tactic => do
  let id := Lean.mkIdent (Lean.Name.num (Lean.Name.str `_private.TMAM mod.getId.toString) 0 |>.str "TMAM" |>.str name.getId.toString)
  `(tactic| unfold $id)

private abbrev BatchWord := List Role
private abbrev BatchFlank := BatchWord × BatchWord
private abbrev BatchRecipe := HalfKey65 × HalfKey65
private abbrev blankWord := (releaseBatch% SixFiveFactorAppend blankWord65)
private abbrev halfCols := (releaseBatch% SixFiveHalfDecider halfColumns65)
private abbrev releaseGuard := (releaseBatch% SixFiveHalfBridge checkReleaseColumn65)
private abbrev donorReady := (releaseBatch% SixFiveFactorRelease donorWordsReady65)

private def batchCrystals (raw : Raw 6 Role) : List (Site 6) :=
  (sites 6 5).filter fun p => raw p == .C

private theorem mem_batchCrystals (raw : Raw 6 Role) (p : Site 6) :
    p ∈ batchCrystals raw ↔ p.z < 5 ∧ raw p = .C := by
  cases p
  simp [batchCrystals,sites,List.mem_flatMap]

private abbrev crystalEdge : Site 6 → Site 6 → Bool := fused (fun _ => .C)

private theorem crystalEdge_eq (raw : Raw 6 Role) {p q : Site 6} (a : raw p = .C) (b : raw q = .C) :
    fused raw p q = crystalEdge p q := by simp [crystalEdge,fused,connected,a,b]

-- Force each list spine once so kernel reduction can reuse the finite domain.
private def withPrepared (k : List α → β) : List α → β
  | [] => k []
  | x :: xs => withPrepared (fun tail => k (x :: tail)) xs

private theorem withPrepared_eq (k : List α → β) (xs : List α) : withPrepared k xs = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x tail ih => exact ih _

private def batchCrystalCheck (raw target : Raw 6 Role) : Bool :=
  withPrepared (fun source => withPrepared (fun kept =>
    withPrepared (fun extra =>
      kept.all (fun p => Side.front.keeps p.q && source.contains p) &&
      kept.all (fun p => extra.all (fun q => !crystalEdge q p)) &&
      withPrepared (fun gone => extra.all gone.contains)
        (reach extra crystalEdge (fun p => !Side.front.keeps p.q)))
      (source.filter fun p => !kept.contains p))
    (batchCrystals target)) (batchCrystals raw)

private def batchClip (raw : Raw 6 Role) (p : Site 6) : Role :=
  if Side.front.keeps p.q then raw p else .empty

private def batchOrdinary : Role → Role
  | .C => .empty
  | r => r

private theorem batchCrystalCheck_sound (raw target : Raw 6 Role) (hit : batchCrystalCheck raw target = true)
    (ordinary : ∀ p, p.z < 5 → batchOrdinary (batchClip raw p) = batchOrdinary (target p)) :
    ∀ p, p.z < 5 → removeBroken (batchClip raw) (fusionGroups raw 5) p = target p := by
  let source := batchCrystals raw
  let kept := batchCrystals target
  let extra := source.filter fun p => !kept.contains p
  let outside := fun p : Site 6 => !Side.front.keeps p.q
  simp only [batchCrystalCheck,withPrepared_eq] at hit
  obtain ⟨localCheck,goneCheck⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨valid,sep⟩ := Bool.and_eq_true_iff.mp localCheck
  have keep (p : Site 6) (hp : p ∈ kept) : Side.front.keeps p.q = true ∧ p ∈ source := by
    obtain ⟨front,mem⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid p hp)
    exact ⟨front,List.contains_iff_mem.mp mem⟩
  have separate {p q : Site 6} (hp : p ∈ kept) (hq : q ∈ source) (edge : fused raw q p = true) : q ∈ kept := by
    by_cases no : q ∈ kept
    · exact no
    · have ex : q ∈ extra := List.mem_filter.mpr ⟨hq,by simp [no]⟩
      have disconnected := List.all_eq_true.mp (List.all_eq_true.mp sep p hp) q ex
      have pp := ((mem_batchCrystals raw p).mp (keep p hp).2).2
      have qq := ((mem_batchCrystals raw q).mp hq).2
      simp [(crystalEdge_eq raw qq pp).symm,edge] at disconnected
  have symmetry (a b : Site 6) (h : fused raw a b = true) : fused raw b a = true := by
    obtain ⟨cs,bond⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨ca,cb⟩ := Bool.and_eq_true_iff.mp cs
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨cb,ca⟩,(connected_symmetric raw a b) ▸ bond⟩
  have stays {p q : Site 6} (path : ConnectedIn source (fused raw) q p) (hp : p ∈ kept) : q ∈ kept := by
    unfold ConnectedIn at path
    induction path with
    | seed _ stop => exact (of_decide_eq_true stop).symm ▸ hp
    | step into edge _ ih => exact separate ih into edge
  have findOutside {g : Group 6} (hg : g ∈ fusionGroups raw 5) {p : Site 6}
      (path : Reaches extra crystalEdge outside p) (hp : p ∈ g) :
      ∃ q ∈ g, Side.front.keeps q.q = false := by
    induction path with
    | @seed q _ stop => exact ⟨q,hp,by simpa only [outside,Bool.not_eq_true'] using stop⟩
    | @step a b ha edge tail ih =>
      have aa := ((mem_batchCrystals raw a).mp (List.mem_filter.mp ha).1).2
      have ⟨within,bb⟩ := (mem_batchCrystals raw b).mp (List.mem_filter.mp (reaches_domain tail)).1
      have rawEdge := (crystalEdge_eq raw aa bb).trans edge
      exact ih (fusionGroups_closed_at_edge raw 5 hg hp within (symmetry a b rawEdge))
  intro p fit
  by_cases hp : p ∈ kept
  · have same : removeBroken (batchClip raw) (fusionGroups raw 5) p = .C := by
      have live := ((mem_batchCrystals raw p).mp (keep p hp).2).2
      unfold removeBroken
      split
      · rename_i fail
        obtain ⟨g,hg,hm⟩ := List.any_eq_true.mp fail
        obtain ⟨group,broken⟩ := List.mem_filter.mp hg
        obtain ⟨q,hq,blank⟩ := List.any_eq_true.mp broken
        have path : ConnectedIn source (fused raw) q p := by
          obtain ⟨seed,_,rfl⟩ := components_seed source (fused raw) group
          exact connectedIn_trans (show ConnectedIn source (fused raw) q seed from (reach_iff _ _ _ _).mp hq)
            (connectedIn_symm symmetry (show ConnectedIn source (fused raw) p seed from
              (reach_iff _ _ _ _).mp (List.contains_iff_mem.mp hm)))
        have qKeep := keep q (stays path hp)
        have qLive := ((mem_batchCrystals raw q).mp qKeep.2).2
        simp [batchClip,qKeep.1,qLive] at blank
      · simp [batchClip,(keep p hp).1,live]
    exact same.trans ((mem_batchCrystals target p).mp hp).2.symm
  · have targetNot : target p ≠ .C := fun hc => hp ((mem_batchCrystals target p).mpr ⟨fit,hc⟩)
    by_cases live : raw p = .C
    · have exc : p ∈ extra := List.mem_filter.mpr ⟨(mem_batchCrystals raw p).mpr ⟨fit,live⟩,
        by simp [hp]⟩
      have path : Reaches extra crystalEdge outside p := (reach_iff _ _ _ _).mp
        (List.contains_iff_mem.mp (List.all_eq_true.mp goneCheck p exc))
      obtain ⟨g,hg,hm⟩ := components_cover source (fused raw) (List.mem_filter.mp exc).1
      obtain ⟨q,hq,off⟩ := findOutside hg path hm
      have kill : ((fusionGroups raw 5).filter (fun g => g.any fun q => batchClip raw q == .empty)).any
          (·.contains p) = true :=
        List.any_eq_true.mpr ⟨g,List.mem_filter.mpr ⟨hg,List.any_eq_true.mpr ⟨q,hq,by simp [batchClip,off]⟩⟩,
          List.contains_iff_mem.mpr hm⟩
      have empty : target p = .empty := by
        have clipOrd : batchOrdinary (batchClip raw p) = .empty := by
          unfold batchClip
          split <;> simp [live,batchOrdinary]
        have eq := (ordinary p fit).symm.trans clipOrd
        cases h : target p <;> simp [h,batchOrdinary] at targetNot eq ⊢
      unfold removeBroken
      rw [ite_eq_left kill,empty]
    · rw [removeBroken_eq_of_not_member _ _ _ (fun g hg hm => live (fusionGroups_sites_crystal _ _ hg hm))]
      have matchOrd := ordinary p fit
      have clipNot : batchClip raw p ≠ .C := by unfold batchClip; split <;> simp [live]
      cases h₁ : batchClip raw p <;> cases h₂ : target p <;>
        simp [h₁,h₂,batchOrdinary] at clipNot targetNot matchOrd ⊢

private def releaseAt (key src : HalfKey65) : Raw 6 Role := Grid.raw .empty (releaseScaffold65 key src)

private theorem batchMask_sound {key src : HalfKey65}
    (mask : batchCrystalCheck (releaseAt key src) (Grid.raw .empty (gridOfKey65 key)) = true)
    (ordinary : ∀ p, p.z < 5 → batchOrdinary (batchClip (releaseAt key src) p) =
      batchOrdinary (Grid.raw .empty (gridOfKey65 key) p)) :
    checkStaticRelease65 key src = true := by
  apply (sameGrid_iff _ _).mpr
  funext z q
  exact (batchCrystalCheck_sound _ _ mask ordinary ⟨z.val,q⟩ z.isLt).trans (dite_eq_left z.isLt)

private def crystalRole (r : Role) : Role := if r = .C then .C else .empty

private def wordCrystal (w : BatchWord) : BatchWord := w.map crystalRole

private abbrev wordAt := (releaseBatch% SixFiveCandidateCount word65)

private theorem wordAt_map (f : Role → Role) (empty : f .empty = .empty) (w : BatchWord) (z : Fin 5) :
    wordAt (w.map f) z = f (wordAt w z) := by
  change (w.map f)[z.val]?.getD .empty = f (w[z.val]?.getD .empty)
  rw [List.getElem?_map]
  cases w[z.val]? <;> simp [empty]

private theorem wordCrystal_iff (w : BatchWord) (z : Fin 5) : wordAt (wordCrystal w) z = .C ↔ wordAt w z = .C := by
  rw [wordCrystal,wordAt_map crystalRole rfl]
  cases wordAt w z <;> decide

private theorem crystalCheck_congr {raw raw' target target' : Raw 6 Role}
    (r : ∀ p, raw' p = .C ↔ raw p = .C) (t : ∀ p, target' p = .C ↔ target p = .C) :
    batchCrystalCheck raw' target' = batchCrystalCheck raw target := by
  have dom {x y : Raw 6 Role} (roles : ∀ p, x p = .C ↔ y p = .C) : batchCrystals x = batchCrystals y := by
    unfold batchCrystals
    apply List.filter_congr
    intro p _
    exact Bool.eq_iff_iff.mpr (by simpa only [beq_iff_eq] using roles p)
  unfold batchCrystalCheck
  rw [dom r,dom t]

private def keyCrystal (k : HalfKey65) : HalfKey65 :=
  (wordCrystal k.1,wordCrystal k.2.1,wordCrystal k.2.2)

private theorem keyCrystal_grid (k : HalfKey65) (z : Fin 5) (q : Fin 6) :
    gridOfKey65 (keyCrystal k) z q = .C ↔ gridOfKey65 k z q = .C := by
  rcases halfCols q with rfl | rfl | rfl | rfl | rfl | rfl
  · exact wordCrystal_iff k.1 z
  · exact wordCrystal_iff k.2.1 z
  · exact wordCrystal_iff k.2.2 z
  all_goals rfl

private theorem releaseCrystal (key src : HalfKey65) (p : Site 6) :
    releaseAt (keyCrystal key) (keyCrystal src) p = .C ↔ releaseAt key src p = .C := by
  obtain ⟨z,q⟩ := p
  by_cases fit : z < 5
  · let i : Fin 5 := ⟨z,fit⟩
    change Grid.raw .empty (releaseScaffold65 (keyCrystal key) (keyCrystal src)) ⟨z,q⟩ = .C ↔
      Grid.raw .empty (releaseScaffold65 key src) ⟨z,q⟩ = .C
    rw [show Grid.raw .empty (releaseScaffold65 (keyCrystal key) (keyCrystal src)) ⟨z,q⟩ = _ from dite_eq_left fit,
      show Grid.raw .empty (releaseScaffold65 key src) ⟨z,q⟩ = _ from dite_eq_left fit]
    have helper (a b : BatchWord) :
        (if wordAt (wordCrystal b) i == .C && wordAt (wordCrystal a) i != .C then Role.C else .N) = .C ↔
        (if wordAt b i == .C && wordAt a i != .C then Role.C else .N) = .C := by
      have bEq : (wordAt (wordCrystal b) i == .C) = (wordAt b i == .C) :=
        Bool.eq_iff_iff.mpr (by simpa only [beq_iff_eq] using wordCrystal_iff b i)
      have aEq : (wordAt (wordCrystal a) i != .C) = (wordAt a i != .C) :=
        Bool.eq_iff_iff.mpr (by simpa only [bne_iff_ne] using not_congr (wordCrystal_iff a i))
      rw [bEq,aEq]
    rcases halfCols q with rfl | rfl | rfl | rfl | rfl | rfl
    · exact wordCrystal_iff src.1 i
    · exact wordCrystal_iff src.2.1 i
    · exact wordCrystal_iff src.2.2 i
    · exact helper key.2.2 src.2.2
    · rfl
    · exact helper key.1 src.1
  · simp [releaseAt,Grid.raw,fit]

private theorem mask_from_crystals (key src : HalfKey65) :
    batchCrystalCheck (releaseAt (keyCrystal key) (keyCrystal src)) (Grid.raw .empty (gridOfKey65 (keyCrystal key))) =
    batchCrystalCheck (releaseAt key src) (Grid.raw .empty (gridOfKey65 key)) := by
  apply crystalCheck_congr (releaseCrystal key src)
  intro p
  obtain ⟨z,q⟩ := p
  by_cases h : z < 5
  · simp only [Grid.raw,h,dite_true]
    exact keyCrystal_grid key ⟨z,h⟩ q
  · simp [Grid.raw,h]

private def sameOrdinary (f : BatchFlank) : Bool :=
  f.1.map batchOrdinary == f.2.map batchOrdinary

private theorem ordinaryColumns (key src : HalfKey65)
    (a : sameOrdinary (key.1,src.1) = true) (m : sameOrdinary (key.2.1,src.2.1) = true)
    (r : sameOrdinary (key.2.2,src.2.2) = true) :
    ∀ p, p.z < 5 → batchOrdinary (batchClip (releaseAt key src) p) =
      batchOrdinary (Grid.raw .empty (gridOfKey65 key) p) := by
  intro p h
  obtain ⟨z,q⟩ := p
  let i : Fin 5 := ⟨z,h⟩
  have word (u v : BatchWord) (same : sameOrdinary (u,v) = true) :
      batchOrdinary (wordAt v i) = batchOrdinary (wordAt u i) := by
    rw [← wordAt_map batchOrdinary rfl,← wordAt_map batchOrdinary rfl]
    exact congrArg (fun w => wordAt w i) (beq_iff_eq.mp same).symm
  change batchOrdinary (if Side.front.keeps q then Grid.raw .empty (releaseScaffold65 key src) ⟨z,q⟩ else .empty) =
    batchOrdinary (Grid.raw .empty (gridOfKey65 key) ⟨z,q⟩)
  simp only [Grid.raw,h,dite_true]
  rcases halfCols q with rfl | rfl | rfl | rfl | rfl | rfl
  · exact word _ _ a
  · exact word _ _ m
  · exact word _ _ r
  all_goals rfl

private def batchCross [BEq α] [BEq β] (ls : List α) (rs : List β) (test : α → β → Bool) : Bool :=
  withPrepared (fun right => ls.eraseDups.all fun l => right.all (test l)) rs.eraseDups

private theorem batchCross_hit [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {ls : List α} {rs : List β} {test : α → β → Bool} {a : α} {b : β}
    (hit : batchCross ls rs test = true) (l : a ∈ ls) (r : b ∈ rs) : test a b = true := by
  rw [batchCross, withPrepared_eq] at hit
  exact List.all_eq_true.mp (List.all_eq_true.mp hit a (List.mem_eraseDups.mpr l)) b (List.mem_eraseDups.mpr r)

private structure ReleaseRect where
  middle : BatchWord
  source : BatchWord
  firstSeam : Bool
  left : List BatchFlank
  right : List BatchFlank

private def ReleaseRect.key (p : ReleaseRect) (l r : BatchFlank) : HalfKey65 := (l.1,p.middle,r.1)
private def ReleaseRect.src (p : ReleaseRect) (l r : BatchFlank) : HalfKey65 := (l.2,p.source,r.2)

private def ReleaseRect.recipes (p : ReleaseRect) : List BatchRecipe :=
  p.left.flatMap fun l => p.right.map fun r => (p.key l r,p.src l r)

private theorem ReleaseRect.mem_recipes {p : ReleaseRect} {recipe : BatchRecipe} :
    recipe ∈ p.recipes ↔ ∃ l ∈ p.left, ∃ r ∈ p.right, (p.key l r,p.src l r) = recipe := by
  simp only [ReleaseRect.recipes,List.mem_flatMap,List.mem_map]

private def centerMask (l m r : BatchWord) : HalfKey65 := (wordCrystal l,m,wordCrystal r)

private theorem centerGuard_mask (l m r sm : BatchWord) :
    releaseGuard (gridOfKey65 (centerMask l m r)) 1 sm = releaseGuard (gridOfKey65 (l,m,r)) 1 sm := by
  have reads (w : BatchWord) (z : Nat) :
      (if h : z < 5 then wordAt (wordCrystal w) ⟨z,h⟩ else .empty) = .C ↔
      (if h : z < 5 then wordAt w ⟨z,h⟩ else .empty) = .C := by
    by_cases fit : z < 5
    · simpa only [fit,dite_true] using wordCrystal_iff w ⟨z,fit⟩
    · simp [fit]
  have bits (w : BatchWord) (z : Nat) :
      ((if h : z < 5 then wordAt (wordCrystal w) ⟨z,h⟩ else .empty) == .C) =
      ((if h : z < 5 then wordAt w ⟨z,h⟩ else .empty) == .C) :=
    Bool.eq_iff_iff.mpr (by simpa only [beq_iff_eq] using reads w z)
  have touch (z : Fin 5) :
      (releaseBatch% SixFiveHalfDecider touchesRetained65) (gridOfKey65 (centerMask l m r)) z 1 =
      (releaseBatch% SixFiveHalfDecider touchesRetained65) (gridOfKey65 (l,m,r)) z 1 := by
    releaseBatchUnfold SixFiveHalfDecider touchesRetained65
    change (_ || _ || ((if h : z.val < 5 then wordAt (wordCrystal r) ⟨z.val,h⟩ else .empty) == .C) ||
      ((if h : z.val < 5 then wordAt (wordCrystal l) ⟨z.val,h⟩ else .empty) == .C)) = _
    have center (n : Nat) : Grid.raw .empty (gridOfKey65 (centerMask l m r)) ⟨n,1⟩ =
      Grid.raw .empty (gridOfKey65 (l,m,r)) ⟨n,1⟩ := rfl
    rw [bits r,bits l,center,center]
    rfl
  unfold releaseGuard
  releaseBatchUnfold SixFiveHalfBridge checkReleaseColumn65
  have read (z : Fin 5) : gridOfKey65 (centerMask l m r) z 1 = gridOfKey65 (l,m,r) z 1 := rfl
  simp only [read,touch]

private def quickDonor (d : HalfKey65) : Bool := checkHalfWordsStable65 d && peels65 (gridOfKey65 d)

private theorem quickDonor_sound {d : HalfKey65} (hit : quickDonor d = true) : donorReady d = true := by
  obtain ⟨a,b,c⟩ := d
  obtain ⟨stable,peel⟩ := Bool.and_eq_true_iff.mp hit
  have rules := (releaseBatch% SixFiveBatchAppend batchWord_rules) (Bool.and_eq_true_iff.mp stable).1
  exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rules,stable⟩,peel⟩))

private def leftLocal (p : ReleaseRect) (l : BatchFlank) : Bool :=
  let target := p.key l (blankWord,blankWord)
  let source := p.src l (blankWord,blankWord)
  sameOrdinary l && releaseGuard (gridOfKey65 target) 0 l.2 &&
    quickDonor (releaseDonorWords65 p.firstSeam target source).1 &&
    (p.firstSeam || peelsRight65 (gridOfKey65 source))

private def rightLocal (p : ReleaseRect) (r : BatchFlank) : Bool :=
  let target := p.key (blankWord,blankWord) r
  let source := p.src (blankWord,blankWord) r
  sameOrdinary r && releaseGuard (gridOfKey65 target) 2 r.2 &&
    quickDonor (releaseDonorWords65 p.firstSeam target source).2 &&
    (!p.firstSeam || peelsLeft65 (gridOfKey65 source))

private def flankMask (l : BatchFlank) : BatchFlank := (wordCrystal l.1,wordCrystal l.2)

private def maskPair (p : ReleaseRect) (l r : BatchFlank) : Bool :=
  let key := (l.1,wordCrystal p.middle,r.1)
  let src := (l.2,wordCrystal p.source,r.2)
  releaseGuard (gridOfKey65 (l.1,p.middle,r.1)) 1 p.source &&
    batchCrystalCheck (releaseAt key src) (Grid.raw .empty (gridOfKey65 key))

private def checkRectStatic (p : ReleaseRect) : Bool :=
  p.left.all (leftLocal p) && p.right.all (rightLocal p) && sameOrdinary (p.middle,p.source) &&
    batchCross (p.left.map flankMask) (p.right.map flankMask) (maskPair p)

private theorem checkRectStatic_sound {p : ReleaseRect} (hit : checkRectStatic p = true) :
    checkStaticReleaseBatch65 p.firstSeam p.recipes = true := by
  obtain ⟨flanks,cross⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨flanks,midOrd⟩ := Bool.and_eq_true_iff.mp flanks
  obtain ⟨lefts,rights⟩ := Bool.and_eq_true_iff.mp flanks
  have left (l r : BatchFlank) (mem : l ∈ p.left) :
      sameOrdinary l = true ∧ releaseGuard (gridOfKey65 (p.key l r)) 0 l.2 = true ∧
      donorReady (releaseDonorWords65 p.firstSeam (p.key l r) (p.src l r)).1 = true ∧
      (p.firstSeam || peelsRight65 (gridOfKey65 (p.src l r))) = true := by
    have ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp lefts l mem)
    have ⟨a,d⟩ := Bool.and_eq_true_iff.mp a
    have ⟨a,c⟩ := Bool.and_eq_true_iff.mp a
    have guard := (releaseFlankGuards65 l.1 p.middle r.1 l.2 r.2).1
    have donor := (releaseDonorWords65_factor p.firstSeam l.1 p.middle r.1 l.2 p.source r.2).1
    exact ⟨a,guard.trans c,(congrArg donorReady donor).trans (quickDonor_sound d),b⟩
  have right (l r : BatchFlank) (mem : r ∈ p.right) :
      sameOrdinary r = true ∧ releaseGuard (gridOfKey65 (p.key l r)) 2 r.2 = true ∧
      donorReady (releaseDonorWords65 p.firstSeam (p.key l r) (p.src l r)).2 = true ∧
      (!p.firstSeam || peelsLeft65 (gridOfKey65 (p.src l r))) = true := by
    have ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp rights r mem)
    have ⟨a,d⟩ := Bool.and_eq_true_iff.mp a
    have ⟨a,c⟩ := Bool.and_eq_true_iff.mp a
    have guard := (releaseFlankGuards65 l.1 p.middle r.1 l.2 r.2).2
    have donor := (releaseDonorWords65_factor p.firstSeam l.1 p.middle r.1 l.2 p.source r.2).2
    exact ⟨a,guard.trans c,(congrArg donorReady donor).trans (quickDonor_sound d),b⟩
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_,?_⟩,?_⟩
  · apply List.all_eq_true.mpr
    intro word mem
    obtain ⟨_,h,eq⟩ := List.mem_map.mp (List.mem_eraseDups.mp mem)
    obtain ⟨pair,hm,rfl⟩ := List.mem_map.mp h
    obtain ⟨l,hl,r,hr,rfl⟩ := p.mem_recipes.mp hm
    exact eq ▸ (left l r hl).2.2.1
  · apply List.all_eq_true.mpr
    intro word mem
    obtain ⟨_,h,eq⟩ := List.mem_map.mp (List.mem_eraseDups.mp mem)
    obtain ⟨pair,hm,rfl⟩ := List.mem_map.mp h
    obtain ⟨l,hl,r,hr,rfl⟩ := p.mem_recipes.mp hm
    exact eq ▸ (right l r hr).2.2.1
  · apply List.all_eq_true.mpr
    intro pair mem
    obtain ⟨l,hl,r,hr,rfl⟩ := p.mem_recipes.mp mem
    obtain ⟨a,lg,_,lp⟩ := left l r hl
    obtain ⟨b,rg,_,rp⟩ := right l r hr
    have maskHit : maskPair p (flankMask l) (flankMask r) = true :=
      batchCross_hit (test := maskPair p) cross (List.mem_map_of_mem hl) (List.mem_map_of_mem hr)
    obtain ⟨mg,mask⟩ := Bool.and_eq_true_iff.mp maskHit
    have mid := (centerGuard_mask l.1 p.middle r.1 p.source).symm.trans mg
    have peel : (if p.firstSeam then peelsLeft65 (gridOfKey65 (p.src l r)) else
        peelsRight65 (gridOfKey65 (p.src l r))) = true := by
      cases seam : p.firstSeam <;> simp_all
    have cut := batchMask_sound ((mask_from_crystals (p.key l r) (p.src l r)).symm.trans mask)
      (ordinaryColumns (p.key l r) (p.src l r) a midOrd b)
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨lg,mid⟩,rg⟩,peel⟩,cut⟩

-- Expand the compact table to role literals before the kernel checks its certificates.
private def releaseWordSyntax (chars : List Char) : Lean.MacroM (Lean.TSyntax `term) := do
  unless chars.length = 5 do Lean.Macro.throwError "expected a five-cell column"
  let cells ← chars.toArray.mapM fun ch => match ch with
    | '.' => `(Role.empty)
    | 'N' => `(Role.N)
    | 'P' => `(Role.P)
    | 'C' => `(Role.C)
    | _ => Lean.Macro.throwError "unknown role in release column"
  `([$cells,*])

private def releaseFlankSyntax (s : Lean.TSyntax `str) : Lean.MacroM (Lean.TSyntax `term) := do
  let chars := s.getString.toList
  let target ← releaseWordSyntax (chars.take 5)
  let source ← releaseWordSyntax (chars.drop 5)
  `(($target,$source))

local macro "packet" mid:str src:str seam:term:max "[" ls:str,* "]" "[" rs:str,* "]" : term => do
  let middle ← releaseWordSyntax mid.getString.toList
  let source ← releaseWordSyntax src.getString.toList
  let left ← ls.getElems.mapM releaseFlankSyntax
  let right ← rs.getElems.mapM releaseFlankSyntax
  `(ReleaseRect.mk $middle $source $seam [$left,*] [$right,*])

-- Regenerate the rectangles with .codex/tests/formal-certs/batch_static_release.py.
private def releaseRects65 : List ReleaseRect :=
-- BEGIN GENERATED STATIC RELEASE RECTANGLES
[
  packet "..N.N" "..N.N" false
    ["CCN..CCNCC", "NCN..NCNCC", "PCN..PCNCC"]
    ["PPPCCPPPCC"],
  packet "..N.N" "..N.N" false
    ["CCCN.CCCNC", "CCNN.CCNNC", "CNCN.CNCNC", "CNN..CNN.C", "CNNN.CNNNC", "NCCN.NCCNC", "NCNN.NCNNC",
     "NNCN.NNCNC", "NNN..NNN.C", "NNNN.NNNNC", "PCCN.PCCNC", "PCNN.PCNNC", "PNCN.PNCNC", "PNN..PNN.C",
     "PNNN.PNNNC", "PPCN.PPCNC", "PPN..PPN.C", "PPNN.PPNNC"]
    ["PPPCCPPPCC", "PPPNCPPPNC", "PPPPCPPPPC"],
  packet "..N.N" "..NCN" false
    ["CCN..CCNC.", "NCN..NCNC.", "PCN..PCNC."]
    ["PPPNCPPPNC", "PPPPCPPPPC"],
  packet ".N..N" ".N..N" false
    ["CCCN.CCCNC", "CCNN.CCNNC", "CNCN.CNCNC", "CNN..CNN.C", "CNNN.CNNNC", "NCCN.NCCNC", "NCNN.NCNNC",
     "NN...NN..C", "NNCN.NNCNC", "NNN..NNN.C", "NNNN.NNNNC", "PCCN.PCCNC", "PCNN.PCNNC", "PN...PN..C",
     "PNCN.PNCNC", "PNN..PNN.C", "PNNN.PNNNC"]
    ["PPCCCPPCCC", "PPCNCPPCNC", "PPNCCPPNCC", "PPNNCPPNNC", "PPPCCPPPCC", "PPPNCPPPNC", "PPPPCPPPPC"],
  packet ".N..N" ".N..N" false
    ["CCN..CCNCC", "CN...CNCCC", "NCN..NCNCC", "PCN..PCNCC"]
    ["PPCCCPPCCC", "PPNCCPPNCC", "PPPCCPPPCC"],
  packet ".N..N" ".N.CN" false
    ["CN...CNCC."]
    ["PPCNCPPCNC"],
  packet ".N..N" ".N.CN" false
    ["CCN..CCNC.", "NCN..NCNC.", "PCN..PCNC."]
    ["PPCNCPPCNC", "PPNNCPPNNC", "PPPNCPPPNC", "PPPPCPPPPC"],
  packet ".N..N" ".NCCN" false
    ["CN...CNC.."]
    ["PPNNCPPNNC", "PPPNCPPPNC", "PPPPCPPPPC"],
  packet ".N.N." ".N.N." false
    ["CN...CNCC."]
    ["PPCC.PPCC.", "PPCCCPPCCC", "PPCCNPPCCN", "PPCCPPPCCP", "PPCNCPPCNC"],
  packet ".N.N." ".N.N." false
    ["CCN..CCNC.", "CNN..CNNC.", "NCN..NCNC.", "NN...NN.C.", "NNN..NNNC.", "PCN..PCNC.", "PN...PN.C.",
     "PNN..PNNC."]
    ["PPCC.PPCC.", "PPCCCPPCCC", "PPCCNPPCCN", "PPCCPPPCCP", "PPCNCPPCNC", "PPNC.PPNC.", "PPNCCPPNCC",
     "PPNCNPPNCN", "PPNCPPPNCP", "PPNNCPPNNC", "PPPC.PPPC.", "PPPCCPPPCC", "PPPCNPPPCN", "PPPCPPPPCP",
     "PPPNCPPPNC"],
  packet ".N.N." ".NCN." false
    ["CN...CNC.."]
    ["PPNC.PPNC.", "PPNCCPPNCC", "PPNCNPPNCN", "PPNCPPPNCP", "PPNNCPPNNC", "PPPC.PPPC.", "PPPCCPPPCC",
     "PPPCNPPPCN", "PPPCPPPPCP", "PPPNCPPPNC"],
  packet ".N.NC" ".N.NC" false
    ["CCN..CCNC.", "CCN.NCCNCN", "CNN..CNNC.", "CNN.NCNNCN", "NCN..NCNC.", "NCN.NNCNCN", "NN...NN.C.",
     "NN..NNN.CN", "NNN..NNNC.", "NNN.NNNNCN", "PCN..PCNC.", "PCN.NPCNCN", "PN...PN.C.", "PN..NPN.CN",
     "PNN..PNNC.", "PNN.NPNNCN"]
    ["CPNN.CPNN.", "CPNNNCPNNN", "CPNNPCPNNP", "CPPN.CPPN.", "CPPNNCPPNN", "CPPNPCPPNP", "NPNN.NPNN.",
     "NPNNNNPNNN", "NPNNPNPNNP", "NPPN.NPPN.", "NPPNNNPPNN", "NPPNPNPPNP", "PPCC.PPCC.", "PPCCCPPCCC",
     "PPCCNPPCCN", "PPCCPPPCCP", "PPCN.PPCN.", "PPCNCPPCNC", "PPCNNPPCNN", "PPCNPPPCNP", "PPNC.PPNC.",
     "PPNCCPPNCC", "PPNCNPPNCN", "PPNCPPPNCP", "PPNN.PPNN.", "PPNNCPPNNC", "PPNNNPPNNN", "PPNNPPPNNP",
     "PPPC.PPPC.", "PPPCCPPPCC", "PPPCNPPPCN", "PPPCPPPPCP", "PPPN.PPPN.", "PPPNCPPPNC", "PPPNNPPPNN",
     "PPPNPPPPNP"],
  packet ".N.NC" ".N.NC" false
    ["CN...CNCC.", "CN..NCNCCN"]
    ["PPCC.PPCC.", "PPCCCPPCCC", "PPCCNPPCCN", "PPCCPPPCCP", "PPCN.PPCN.", "PPCNCPPCNC", "PPCNNPPCNN",
     "PPCNPPPCNP"],
  packet ".N.NC" ".NCNC" false
    ["CN...CNC..", "CN..NCNC.N"]
    ["CPNN.CPNN.", "CPNNNCPNNN", "CPNNPCPNNP", "CPPN.CPPN.", "CPPNNCPPNN", "CPPNPCPPNP", "NPNN.NPNN.",
     "NPNNNNPNNN", "NPNNPNPNNP", "NPPN.NPPN.", "NPPNNNPPNN", "NPPNPNPPNP", "PPNC.PPNC.", "PPNCCPPNCC",
     "PPNCNPPNCN", "PPNCPPPNCP", "PPNN.PPNN.", "PPNNCPPNNC", "PPNNNPPNNN", "PPNNPPPNNP", "PPPC.PPPC.",
     "PPPCCPPPCC", "PPPCNPPPCN", "PPPCPPPPCP", "PPPN.PPPN.", "PPPNCPPPNC", "PPPNNPPPNN", "PPPNPPPPNP"],
  packet ".N.NN" ".N.NN" false
    ["CCN.NCCNCN", "CNN.NCNNCN", "NCN.NNCNCN", "NN..NNN.CN", "NNN.NNNNCN", "PCN.NPCNCN", "PN..NPN.CN",
     "PNN.NPNNCN"]
    ["CPNN.CPNN.", "CPNNNCPNNN", "CPNNPCPNNP", "CPPN.CPPN.", "CPPNNCPPNN", "CPPNPCPPNP", "NPNN.NPNN.",
     "NPNNNNPNNN", "NPNNPNPNNP", "NPPN.NPPN.", "NPPNNNPPNN", "NPPNPNPPNP", "PPCC.PPCC.", "PPCCCPPCCC",
     "PPCCNPPCCN", "PPCCPPPCCP", "PPCN.PPCN.", "PPCNCPPCNC", "PPCNNPPCNN", "PPCNPPPCNP", "PPNC.PPNC.",
     "PPNCCPPNCC", "PPNCNPPNCN", "PPNCPPPNCP", "PPNN.PPNN.", "PPNNCPPNNC", "PPNNNPPNNN", "PPNNPPPNNP",
     "PPPC.PPPC.", "PPPCCPPPCC", "PPPCNPPPCN", "PPPCPPPPCP", "PPPN.PPPN.", "PPPNCPPPNC", "PPPNNPPPNN",
     "PPPNPPPPNP"],
  packet ".N.NN" ".N.NN" false
    ["CN..NCNCCN"]
    ["PPCC.PPCC.", "PPCCCPPCCC", "PPCCNPPCCN", "PPCCPPPCCP", "PPCN.PPCN.", "PPCNCPPCNC", "PPCNNPPCNN",
     "PPCNPPPCNP"],
  packet ".N.NN" ".N.NN" false
    ["CN...CNCC."]
    ["PPCC.PPCC.", "PPCCCPPCCC", "PPCCNPPCCN", "PPCCPPPCCP", "PPCNCPPCNC"],
  packet ".N.NN" ".N.NN" false
    ["CCN..CCNC.", "CNN..CNNC.", "NCN..NCNC.", "NN...NN.C.", "NNN..NNNC.", "PCN..PCNC.", "PN...PN.C.",
     "PNN..PNNC."]
    ["PPCC.PPCC.", "PPCCCPPCCC", "PPCCNPPCCN", "PPCCPPPCCP", "PPCNCPPCNC", "PPNC.PPNC.", "PPNCCPPNCC",
     "PPNCNPPNCN", "PPNCPPPNCP", "PPNNCPPNNC", "PPPC.PPPC.", "PPPCCPPPCC", "PPPCNPPPCN", "PPPCPPPPCP",
     "PPPNCPPPNC"],
  packet ".N.NN" ".NCNN" false
    ["CN..NCNC.N"]
    ["CPNN.CPNN.", "CPNNNCPNNN", "CPNNPCPNNP", "CPPN.CPPN.", "CPPNNCPPNN", "CPPNPCPPNP", "NPNN.NPNN.",
     "NPNNNNPNNN", "NPNNPNPNNP", "NPPN.NPPN.", "NPPNNNPPNN", "NPPNPNPPNP", "PPNC.PPNC.", "PPNCCPPNCC",
     "PPNCNPPNCN", "PPNCPPPNCP", "PPNN.PPNN.", "PPNNCPPNNC", "PPNNNPPNNN", "PPNNPPPNNP", "PPPC.PPPC.",
     "PPPCCPPPCC", "PPPCNPPPCN", "PPPCPPPPCP", "PPPN.PPPN.", "PPPNCPPPNC", "PPPNNPPPNN", "PPPNPPPPNP"],
  packet ".N.NN" ".NCNN" false
    ["CN...CNC.."]
    ["PPNC.PPNC.", "PPNCCPPNCC", "PPNCNPPNCN", "PPNCPPPNCP", "PPNNCPPNNC", "PPPC.PPPC.", "PPPCCPPPCC",
     "PPPCNPPPCN", "PPPCPPPPCP", "PPPNCPPPNC"],
  packet ".N.NP" ".N.NP" false
    ["CN...CNCC."]
    ["PPCC.PPCC.", "PPCCCPPCCC", "PPCCNPPCCN", "PPCCPPPCCP", "PPCNCPPCNC"],
  packet ".N.NP" ".N.NP" false
    ["CCN..CCNC.", "CNN..CNNC.", "NCN..NCNC.", "NN...NN.C.", "NNN..NNNC.", "PCN..PCNC.", "PN...PN.C.",
     "PNN..PNNC."]
    ["PPCC.PPCC.", "PPCCCPPCCC", "PPCCNPPCCN", "PPCCPPPCCP", "PPCNCPPCNC", "PPNC.PPNC.", "PPNCCPPNCC",
     "PPNCNPPNCN", "PPNCPPPNCP", "PPNNCPPNNC", "PPPC.PPPC.", "PPPCCPPPCC", "PPPCNPPPCN", "PPPCPPPPCP",
     "PPPNCPPPNC"],
  packet ".N.NP" ".NCNP" false
    ["CN...CNC.."]
    ["PPNC.PPNC.", "PPNCCPPNCC", "PPNCNPPNCN", "PPNCPPPNCP", "PPNNCPPNNC", "PPPC.PPPC.", "PPPCCPPPCC",
     "PPPCNPPPCN", "PPPCPPPPCP", "PPPNCPPPNC"],
  packet ".NC.N" ".NC.N" false
    ["CCCN.CCCNC", "CCN..CCNCC", "CCNN.CCNNC", "CNCN.CNCNC", "CNN..CNN.C", "CNNN.CNNNC", "NCCN.NCCNC",
     "NCN..NCNCC", "NCNN.NCNNC", "NN...NN..C", "NNCN.NNCNC", "NNN..NNN.C", "NNNN.NNNNC", "PCCN.PCCNC",
     "PCN..PCNCC", "PCNN.PCNNC", "PN...PN..C", "PNCN.PNCNC", "PNN..PNN.C", "PNNN.PNNNC"]
    ["N.CCCN.CCC", "N.CNCN.CNC", "PPCCCPPCCC", "PPCNCPPCNC", "PPNCCPPNCC", "PPNNCPPNNC", "PPPCCPPPCC",
     "PPPNCPPPNC", "PPPPCPPPPC"],
  packet ".NC.N" ".NC.N" true
    ["CC...CC...", "CCC..CCC..", "CCCC.CCCC.", "CCCCPCCCCP", "CCCN.CCCN.", "CCCNPCCCNP", "CCCP.CCCP.",
     "CCCPPCCCPP", "CCN..CCN..", "CCNC.CCNC.", "CCNCPCCNCP", "CCNN.CCNN.", "CCNNPCCNNP", "CCNP.CCNP.",
     "CCNPPCCNPP", "CCP..CCP..", "CCPN.CCPN.", "CCPNPCCPNP", "CCPP.CCPP.", "CCPPPCCPPP", "CN...CN...",
     "CNC..CNC..", "CNCC.CNCC.", "CNCCPCNCCP", "CNCN.CNCN.", "CNCNPCNCNP", "CNCP.CNCP.", "CNCPPCNCPP",
     "CNN..CNN..", "CNNC.CNNC.", "CNNCPCNNCP", "CNNN.CNNN.", "CNNNPCNNNP", "CNNP.CNNP.", "CNNPPCNNPP",
     "CNP..CNP..", "CNPN.CNPN.", "CNPNPCNPNP", "CNPP.CNPP.", "CNPPPCNPPP", "NC...NC...", "NCC..NCC..",
     "NCCC.NCCC.", "NCCCPNCCCP", "NCCN.NCCN.", "NCCNPNCCNP", "NCCP.NCCP.", "NCCPPNCCPP", "NCN..NCN..",
     "NCNC.NCNC.", "NCNCPNCNCP", "NCNN.NCNN.", "NCNNPNCNNP", "NCNP.NCNP.", "NCNPPNCNPP", "NCP..NCP..",
     "NCPN.NCPN.", "NCPNPNCPNP", "NCPP.NCPP.", "NCPPPNCPPP", "NN...NN...", "NNC..NNC..", "NNCC.NNCC.",
     "NNCCPNNCCP", "NNCN.NNCN.", "NNCNPNNCNP", "NNCP.NNCP.", "NNCPPNNCPP", "NNN..NNN..", "NNNC.NNNC.",
     "NNNCPNNNCP", "NNNN.NNNN.", "NNNNPNNNNP", "NNNP.NNNP.", "NNNPPNNNPP", "NNP..NNP..", "NNPN.NNPN.",
     "NNPNPNNPNP", "NNPP.NNPP.", "NNPPPNNPPP", "PC...PC...", "PCC..PCC..", "PCCC.PCCC.", "PCCCPPCCCP",
     "PCCN.PCCN.", "PCCNPPCCNP", "PCCP.PCCP.", "PCCPPPCCPP", "PCN..PCN..", "PCNC.PCNC.", "PCNCPPCNCP",
     "PCNN.PCNN.", "PCNNPPCNNP", "PCNP.PCNP.", "PCNPPPCNPP", "PCP..PCP..", "PCPN.PCPN.", "PCPNPPCPNP",
     "PCPP.PCPP.", "PCPPPPCPPP", "PN...PN...", "PNC..PNC..", "PNCC.PNCC.", "PNCCPPNCCP", "PNCN.PNCN.",
     "PNCNPPNCNP", "PNCP.PNCP.", "PNCPPPNCPP", "PNN..PNN..", "PNNC.PNNC.", "PNNCPPNNCP", "PNNN.PNNN.",
     "PNNNPPNNNP", "PNNP.PNNP.", "PNNPPPNNPP", "PNP..PNP..", "PNPN.PNPN.", "PNPNPPNPNP", "PNPP.PNPP.",
     "PNPPPPNPPP"]
    ["..NCCCCNCC", "..NNCCCNNC", "N.NCCNCNCC", "N.NNCNCNNC", "P.NCCPCNCC", "P.NNCPCNNC"],
  packet ".NN.C" ".NN.C" true
    ["CC...CC...", "CCC..CCC..", "CCCC.CCCC.", "CCCCPCCCCP", "CCCN.CCCN.", "CCCNPCCCNP", "CCCP.CCCP.",
     "CCCPPCCCPP", "CCN..CCN..", "CCNC.CCNC.", "CCNCPCCNCP", "CCNN.CCNN.", "CCNNPCCNNP", "CCNP.CCNP.",
     "CCNPPCCNPP", "CCP..CCP..", "CCPN.CCPN.", "CCPNPCCPNP", "CCPP.CCPP.", "CCPPPCCPPP", "CN...CN...",
     "CNC..CNC..", "CNCC.CNCC.", "CNCCPCNCCP", "CNCN.CNCN.", "CNCNPCNCNP", "CNCP.CNCP.", "CNCPPCNCPP",
     "CNN..CNN..", "CNNC.CNNC.", "CNNCPCNNCP", "CNNN.CNNN.", "CNNNPCNNNP", "CNNP.CNNP.", "CNNPPCNNPP",
     "CNP..CNP..", "CNPN.CNPN.", "CNPNPCNPNP", "CNPP.CNPP.", "CNPPPCNPPP", "NC...NC...", "NCC..NCC..",
     "NCCC.NCCC.", "NCCCPNCCCP", "NCCN.NCCN.", "NCCNPNCCNP", "NCCP.NCCP.", "NCCPPNCCPP", "NCN..NCN..",
     "NCNC.NCNC.", "NCNCPNCNCP", "NCNN.NCNN.", "NCNNPNCNNP", "NCNP.NCNP.", "NCNPPNCNPP", "NCP..NCP..",
     "NCPN.NCPN.", "NCPNPNCPNP", "NCPP.NCPP.", "NCPPPNCPPP", "NN...NN...", "NNC..NNC..", "NNCC.NNCC.",
     "NNCCPNNCCP", "NNCN.NNCN.", "NNCNPNNCNP", "NNCP.NNCP.", "NNCPPNNCPP", "NNN..NNN..", "NNNC.NNNC.",
     "NNNCPNNNCP", "NNNN.NNNN.", "NNNNPNNNNP", "NNNP.NNNP.", "NNNPPNNNPP", "NNP..NNP..", "NNPN.NNPN.",
     "NNPNPNNPNP", "NNPP.NNPP.", "NNPPPNNPPP", "PC...PC...", "PCC..PCC..", "PCCC.PCCC.", "PCCCPPCCCP",
     "PCCN.PCCN.", "PCCNPPCCNP", "PCCP.PCCP.", "PCCPPPCCPP", "PCN..PCN..", "PCNC.PCNC.", "PCNCPPCNCP",
     "PCNN.PCNN.", "PCNNPPCNNP", "PCNP.PCNP.", "PCNPPPCNPP", "PCP..PCP..", "PCPN.PCPN.", "PCPNPPCPNP",
     "PCPP.PCPP.", "PCPPPPCPPP", "PN...PN...", "PNC..PNC..", "PNCC.PNCC.", "PNCCPPNCCP", "PNCN.PNCN.",
     "PNCNPPNCNP", "PNCP.PNCP.", "PNCPPPNCPP", "PNN..PNN..", "PNNC.PNNC.", "PNNCPPNNCP", "PNNN.PNNN.",
     "PNNNPPNNNP", "PNNP.PNNP.", "PNNPPPNNPP", "PNP..PNP..", "PNPN.PNPN.", "PNPNPPNPNP", "PNPP.PNPP.",
     "PNPPPPNPPP"]
    ["..NCCCCNCC", "..NCNCCNCN", "..NNCCCNNC", "..NNNCCNNN", "..NPNCCNPN", "N.NCCNCNCC", "N.NCNNCNCN",
     "N.NNCNCNNC", "N.NNNNCNNN", "N.NPNNCNPN", "P.NCCPCNCC", "P.NCNPCNCN", "P.NNCPCNNC", "P.NNNPCNNN",
     "P.NPNPCNPN"],
  packet ".NN.N" ".NN.N" false
    ["CCCN.CCCNC", "CCNN.CCNNC", "CNCN.CNCNC", "CNN..CNN.C", "CNNN.CNNNC", "NCCN.NCCNC", "NCNN.NCNNC",
     "NN...NN..C", "NNCN.NNCNC", "NNN..NNN.C", "NNNN.NNNNC", "PCCN.PCCNC", "PCNN.PCNNC", "PN...PN..C",
     "PNCN.PNCNC", "PNN..PNN.C", "PNNN.PNNNC"]
    ["N.CCCN.CCC", "N.CNCN.CNC", "PPCCCPPCCC", "PPCNCPPCNC", "PPNCCPPNCC", "PPNNCPPNNC", "PPPCCPPPCC",
     "PPPNCPPPNC", "PPPPCPPPPC"],
  packet ".NN.N" ".NN.N" false
    ["CCN..CCNCC", "CN...CNCCC", "NCN..NCNCC", "PCN..PCNCC"]
    ["N.CCCN.CCC", "PPCCCPPCCC", "PPNCCPPNCC", "PPPCCPPPCC"],
  packet ".NN.N" ".NN.N" true
    ["CC...CC...", "CCC..CCC..", "CCCC.CCCC.", "CCCCPCCCCP", "CCCN.CCCN.", "CCCNPCCCNP", "CCCP.CCCP.",
     "CCCPPCCCPP", "CCN..CCN..", "CCNC.CCNC.", "CCNCPCCNCP", "CCNN.CCNN.", "CCNNPCCNNP", "CCNP.CCNP.",
     "CCNPPCCNPP", "CCP..CCP..", "CCPN.CCPN.", "CCPNPCCPNP", "CCPP.CCPP.", "CCPPPCCPPP", "CN...CN...",
     "CNC..CNC..", "CNCC.CNCC.", "CNCCPCNCCP", "CNCN.CNCN.", "CNCNPCNCNP", "CNCP.CNCP.", "CNCPPCNCPP",
     "CNN..CNN..", "CNNC.CNNC.", "CNNCPCNNCP", "CNNN.CNNN.", "CNNNPCNNNP", "CNNP.CNNP.", "CNNPPCNNPP",
     "CNP..CNP..", "CNPN.CNPN.", "CNPNPCNPNP", "CNPP.CNPP.", "CNPPPCNPPP", "NC...NC...", "NCC..NCC..",
     "NCCC.NCCC.", "NCCCPNCCCP", "NCCN.NCCN.", "NCCNPNCCNP", "NCCP.NCCP.", "NCCPPNCCPP", "NCN..NCN..",
     "NCNC.NCNC.", "NCNCPNCNCP", "NCNN.NCNN.", "NCNNPNCNNP", "NCNP.NCNP.", "NCNPPNCNPP", "NCP..NCP..",
     "NCPN.NCPN.", "NCPNPNCPNP", "NCPP.NCPP.", "NCPPPNCPPP", "NN...NN...", "NNC..NNC..", "NNCC.NNCC.",
     "NNCCPNNCCP", "NNCN.NNCN.", "NNCNPNNCNP", "NNCP.NNCP.", "NNCPPNNCPP", "NNN..NNN..", "NNNC.NNNC.",
     "NNNCPNNNCP", "NNNN.NNNN.", "NNNNPNNNNP", "NNNP.NNNP.", "NNNPPNNNPP", "NNP..NNP..", "NNPN.NNPN.",
     "NNPNPNNPNP", "NNPP.NNPP.", "NNPPPNNPPP", "PC...PC...", "PCC..PCC..", "PCCC.PCCC.", "PCCCPPCCCP",
     "PCCN.PCCN.", "PCCNPPCCNP", "PCCP.PCCP.", "PCCPPPCCPP", "PCN..PCN..", "PCNC.PCNC.", "PCNCPPCNCP",
     "PCNN.PCNN.", "PCNNPPCNNP", "PCNP.PCNP.", "PCNPPPCNPP", "PCP..PCP..", "PCPN.PCPN.", "PCPNPPCPNP",
     "PCPP.PCPP.", "PCPPPPCPPP", "PN...PN...", "PNC..PNC..", "PNCC.PNCC.", "PNCCPPNCCP", "PNCN.PNCN.",
     "PNCNPPNCNP", "PNCP.PNCP.", "PNCPPPNCPP", "PNN..PNN..", "PNNC.PNNC.", "PNNCPPNNCP", "PNNN.PNNN.",
     "PNNNPPNNNP", "PNNP.PNNP.", "PNNPPPNNPP", "PNP..PNP..", "PNPN.PNPN.", "PNPNPPNPNP", "PNPP.PNPP.",
     "PNPPPPNPPP"]
    ["..NCCCCNCC", "..NNCCCNNC", "N.NCCNCNCC", "N.NNCNCNNC", "P.NCCPCNCC", "P.NNCPCNNC"],
  packet ".NN.N" ".NNCN" false
    ["CCN..CCNC.", "CN...CNCC.", "NCN..NCNC.", "PCN..PCNC."]
    ["N.CNCN.CNC", "PPCNCPPCNC", "PPNNCPPNNC", "PPPNCPPPNC", "PPPPCPPPPC"],
  packet ".NP.N" ".NP.N" false
    ["CCCN.CCCNC", "CCN..CCNCC", "CCNN.CCNNC", "CN...CNCCC", "CNCN.CNCNC", "CNN..CNN.C", "CNNN.CNNNC",
     "NCCN.NCCNC", "NCN..NCNCC", "NCNN.NCNNC", "NN...NN..C", "NNCN.NNCNC", "NNN..NNN.C", "NNNN.NNNNC",
     "PCCN.PCCNC", "PCN..PCNCC", "PCNN.PCNNC", "PN...PN..C", "PNCN.PNCNC", "PNN..PNN.C", "PNNN.PNNNC"]
    ["PPCCCPPCCC", "PPCNCPPCNC", "PPNCCPPNCC", "PPNNCPPNNC", "PPPCCPPPCC", "PPPNCPPPNC", "PPPPCPPPPC"],
  packet "C.N.N" "C.N.N" false
    ["CCCN.CCCNC", "CCN..CCNCC", "CCNN.CCNNC", "CNCN.CNCNC", "CNN..CNN.C", "CNNN.CNNNC", "NCCN.NCCNC",
     "NCN..NCNCC", "NCNN.NCNNC", "NNCN.NNCNC", "NNN..NNN.C", "NNNN.NNNNC", "PCCN.PCCNC", "PCN..PCNCC",
     "PCNN.PCNNC", "PNCN.PNCNC", "PNN..PNN.C", "PNNN.PNNNC", "PPCN.PPCNC", "PPN..PPN.C", "PPNN.PPNNC"]
    ["PPPCCPPPCC", "PPPNCPPPNC", "PPPPCPPPPC"],
  packet "N.C.N" "N.C.N" false
    ["CCCN.CCCNC", "CCN..CCNCC", "CCNN.CCNNC", "CNCN.CNCNC", "CNN..CNN.C", "CNNN.CNNNC", "NCCN.NCCNC",
     "NCN..NCNCC", "NCNN.NCNNC", "NNCN.NNCNC", "NNN..NNN.C", "NNNN.NNNNC", "PCCN.PCCNC", "PCN..PCNCC",
     "PCNN.PCNNC", "PNCN.PNCNC", "PNN..PNN.C", "PNNN.PNNNC", "PPCN.PPCNC", "PPN..PPN.C", "PPNN.PPNNC"]
    ["PPPCCPPPCC", "PPPNCPPPNC", "PPPPCPPPPC"],
  packet "N.N.N" "N.N.N" false
    ["CCN..CCNCC", "NCN..NCNCC", "PCN..PCNCC"]
    ["PPPCCPPPCC"],
  packet "N.N.N" "N.N.N" false
    ["CCCN.CCCNC", "CCNN.CCNNC", "CNCN.CNCNC", "CNN..CNN.C", "CNNN.CNNNC", "NCCN.NCCNC", "NCNN.NCNNC",
     "NNCN.NNCNC", "NNN..NNN.C", "NNNN.NNNNC", "PCCN.PCCNC", "PCNN.PCNNC", "PNCN.PNCNC", "PNN..PNN.C",
     "PNNN.PNNNC", "PPCN.PPCNC", "PPN..PPN.C", "PPNN.PPNNC"]
    ["PPPCCPPPCC", "PPPNCPPPNC", "PPPPCPPPPC"],
  packet "N.N.N" "N.NCN" false
    ["CCN..CCNC.", "NCN..NCNC.", "PCN..PCNC."]
    ["PPPNCPPPNC", "PPPPCPPPPC"],
  packet "P.N.N" "P.N.N" false
    ["CCN..CCNCC", "NCN..NCNCC", "PCN..PCNCC"]
    ["PPPCCPPPCC"],
  packet "P.N.N" "P.N.N" false
    ["CCCN.CCCNC", "CCNN.CCNNC", "CNCN.CNCNC", "CNN..CNN.C", "CNNN.CNNNC", "NCCN.NCCNC", "NCNN.NCNNC",
     "NNCN.NNCNC", "NNN..NNN.C", "NNNN.NNNNC", "PCCN.PCCNC", "PCNN.PCNNC", "PNCN.PNCNC", "PNN..PNN.C",
     "PNNN.PNNNC", "PPCN.PPCNC", "PPN..PPN.C", "PPNN.PPNNC"]
    ["PPPCCPPPCC", "PPPNCPPPNC", "PPPPCPPPPC"],
  packet "P.N.N" "P.NCN" false
    ["CCN..CCNC.", "NCN..NCNC.", "PCN..PCNC."]
    ["PPPNCPPPNC", "PPPPCPPPPC"]
]
-- END GENERATED STATIC RELEASE RECTANGLES

private abbrev MidProfile := (releaseBatch% SixFiveCandidateEquiv Profile65)
private abbrev NormProfile := (releaseBatch% SixFiveCandidateCount Interface65)

private def normLeft (p : MidProfile) (w : BatchWord) : Option NormProfile :=
  (releaseBatch% SixFiveCandidateEquiv flankProfile65) p.1 p.2.1 p.2.2.1 w

private def normRight (p : MidProfile) (w : BatchWord) : Option NormProfile :=
  (releaseBatch% SixFiveCandidateEquiv flankProfile65) p.2.1 p.1 p.2.2.1 w

private def normPair (p : MidProfile) (a b : Option NormProfile) : Bool :=
  a.any fun l => b.any fun r => (releaseBatch% SixFiveCandidateCount checkInterface65) (l ++ p.2.2.2 ++ r)

private theorem normPair_eq (p : MidProfile) (l r : BatchWord) :
    normPair p (normLeft p l) (normRight p r) = (releaseBatch% SixFiveCandidateEquiv acceptsProfiles65) p l r := by
  obtain ⟨a,b,solid,mid⟩ := p
  releaseBatchUnfold SixFiveCandidateEquiv acceptsProfiles65
  unfold normLeft normRight normPair
  dsimp only [Prod.fst,Prod.snd]
  cases hl : (releaseBatch% SixFiveCandidateEquiv flankProfile65) a b solid l <;>
    cases hr : (releaseBatch% SixFiveCandidateEquiv flankProfile65) b a solid r <;>
      simp_all only [Option.any_none,Option.any_some]

private def checkRectNorm (m : BatchWord) (ls rs : List BatchWord) : Bool :=
  bidirectionalFailMiddle65.contains m && ls.all admissibleCol65 && rs.all admissibleCol65 &&
  ((releaseBatch% SixFiveCandidateCount middleProfile65) m).any fun p =>
    batchCross (ls.map (normLeft p)) (rs.map (normRight p)) (normPair p)

private theorem checkRectNorm_sound {m : BatchWord} {ls rs : List BatchWord} (hit : checkRectNorm m ls rs = true)
    {l r : BatchWord} (hl : l ∈ ls) (hr : r ∈ rs) : (l,m,r) ∈ interfaceCandidates65 := by
  obtain ⟨h,profiles⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨h,validR⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨validM,validL⟩ := Bool.and_eq_true_iff.mp h
  have hL := List.contains_iff_mem.mpr ((mem_admissibleColumns65 l).mpr (List.all_eq_true.mp validL l hl))
  have hR := List.contains_iff_mem.mpr ((mem_admissibleColumns65 r).mpr (List.all_eq_true.mp validR r hr))
  obtain ⟨p,hp,hchecks⟩ := (releaseBatch% SixFiveFactorAppend checkedOption65) profiles
  have pass := (normPair_eq p l r).symm.trans (batchCross_hit hchecks
    (List.mem_map.mpr ⟨l,hl,rfl⟩) (List.mem_map.mpr ⟨r,hr,rfl⟩))
  apply (mem_interfaceCandidates65 l m r).mpr
  simp only [interfaceCandidate65,hL,hR,validM,Bool.true_and,hp,Option.any_some,pass]

private def rowThreeKeys : List HalfKey65 :=
  rowThreeMiddleWords65.flatMap fun m => rowThreeLeftWords65.flatMap fun l =>
    rowThreeRightWords65.map fun r => (l,m,r)

private def rowThreeHit (k : HalfKey65) : Bool :=
  rowThreeMiddleWords65.contains k.2.1 && rowThreeLeftWords65.contains k.1 && rowThreeRightWords65.contains k.2.2

private theorem rowThreeHit_iff (k : HalfKey65) : rowThreeHit k = true ↔ k ∈ rowThreeKeys := by
  obtain ⟨l,m,r⟩ := k
  simp only [rowThreeHit,rowThreeKeys,List.contains_iff_mem,Bool.and_eq_true,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hm,hl⟩,hr⟩
    exact ⟨m,hm,l,hl,r,hr,rfl,rfl,rfl⟩
  · rintro ⟨_,hm,_,hl,_,hr,rfl,rfl,rfl⟩
    exact ⟨⟨hm,hl⟩,hr⟩

private abbrev appendLeft := (releaseBatch% SixFiveBatchAppend batchLeftAppend)
private abbrev appendRight := (releaseBatch% SixFiveBatchAppend batchRightAppend)
private abbrev forbidView := (releaseBatch% SixFiveBatchAppend forbiddenView)
private abbrev forbidPair := (releaseBatch% SixFiveBatchAppend forbiddenPair)
private abbrev appendPair := (releaseBatch% SixFiveBatchAppend batchAppendPair)

private theorem topAppend_off (l m r : BatchWord)
    (off : (releaseBatch% SixFiveBatchAppend batchAppendMiddle) m = false ∨ wordAt r 4 ≠ .N) :
    batchTopAppend65 (l,m,r) = false := by
  change appendPair m (appendLeft l m) (appendRight m r) = false
  rcases off with off | off
  · have leftOff : appendLeft l m = none := by
      unfold appendLeft
      releaseBatchUnfold SixFiveBatchAppend batchLeftAppend
      simp [off]
    rw [leftOff]
    rfl
  · have rightOff : appendRight m r = none := by
      unfold appendRight
      releaseBatchUnfold SixFiveBatchAppend batchRightAppend
      split
      · rename_i ready
        have top := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ready).1).1).2
        exact (off (beq_iff_eq.mp top)).elim
      · rfl
    rw [rightOff]
    cases appendLeft l m <;> rfl

-- These release rectangles miss the top strip by its middle word or its right top cell.
private def checkRectDisjoint (p : ReleaseRect) : Bool :=
  let m := p.middle
  let ls := p.left.map fun (target,_) => (forbidView m target,rowThreeLeftWords65.contains target)
  let rs := p.right.map fun (target,_) => (forbidView m target,rowThreeRightWords65.contains target)
  (!(releaseBatch% SixFiveBatchAppend batchAppendMiddle) m || p.right.all (fun r => wordAt r.1 4 != .N)) &&
    batchCross ls rs fun l r =>
      !(forbidPair m l.1 r.1 || (rowThreeMiddleWords65.contains m && l.2 && r.2))

private theorem checkRectDisjoint_sound {p : ReleaseRect} (hit : checkRectDisjoint p = true)
    {l r : BatchFlank} (hl : l ∈ p.left) (hr : r ∈ p.right) :
    batchAppendOrForbidden65 (p.key l r) = false ∧ rowThreeHit (p.key l r) = false := by
  obtain ⟨top,cross⟩ := Bool.and_eq_true_iff.mp hit
  have append : batchTopAppend65 (p.key l r) = false := by
    apply topAppend_off
    rcases Bool.or_eq_true_iff.mp top with middle | right
    · exact .inl (by simpa only [Bool.not_eq_true'] using middle)
    · exact .inr (bne_iff_ne.mp (List.all_eq_true.mp right r hr))
  have off := batchCross_hit cross (List.mem_map_of_mem hl) (List.mem_map_of_mem hr)
  have base : (!(fastForbidden65 l.1 p.middle r.1 || rowThreeHit (p.key l r))) = true := by
    unfold rowThreeHit ReleaseRect.key
    rw [← (releaseBatch% SixFiveBatchAppend forbiddenView_pair)]
    exact off
  obtain ⟨forbid,row⟩ := Bool.or_eq_false_iff.mp (by simpa only [Bool.not_eq_true'] using base)
  exact ⟨Bool.or_eq_false_iff.mpr ⟨append,forbid⟩,row⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem releaseRects_static : releaseRects65.all checkRectStatic = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem releaseRects_normalized :
    releaseRects65.all (fun p => checkRectNorm p.middle (p.left.map Prod.fst) (p.right.map Prod.fst)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem releaseRects_disjoint : releaseRects65.all checkRectDisjoint = true := by decide +kernel

private theorem releaseRect_facts {p : ReleaseRect} (listed : p ∈ releaseRects65) :
    checkStaticReleaseBatch65 p.firstSeam p.recipes = true ∧
    (∀ l ∈ p.left, ∀ r ∈ p.right, p.key l r ∈ interfaceCandidates65 ∧
      batchAppendOrForbidden65 (p.key l r) = false ∧ rowThreeHit (p.key l r) = false) := by
  have static := List.all_eq_true.mp releaseRects_static p listed
  have normalized := List.all_eq_true.mp releaseRects_normalized p listed
  have disjoint := List.all_eq_true.mp releaseRects_disjoint p listed
  exact ⟨checkRectStatic_sound static,fun l hl r hr =>
    ⟨checkRectNorm_sound normalized (List.mem_map_of_mem hl) (List.mem_map_of_mem hr),
      checkRectDisjoint_sound disjoint hl hr⟩⟩

private def staticKeys : List HalfKey65 := releaseRects65.flatMap fun p => p.recipes.map Prod.fst

/-- The checked no-motion release table, indexed by target middle and flank words. -/
def batchStaticRelease65 (k : HalfKey65) : Bool :=
  releaseRects65.any fun p => p.middle == k.2.1 &&
    p.left.any (fun l => l.1 == k.1) && p.right.any (fun r => r.1 == k.2.2)

private theorem staticKeys_mem (k : HalfKey65) :
    k ∈ staticKeys ↔ ∃ p ∈ releaseRects65, ∃ l ∈ p.left, ∃ r ∈ p.right, p.key l r = k := by
  simp only [staticKeys,List.mem_flatMap,List.mem_map,ReleaseRect.mem_recipes]
  constructor
  · rintro ⟨p,hp,recipe,⟨l,hl,r,hr,rfl⟩,eq⟩
    exact ⟨p,hp,l,hl,r,hr,eq⟩
  · rintro ⟨p,hp,l,hl,r,hr,eq⟩
    exact ⟨p,hp,_,⟨l,hl,r,hr,rfl⟩,eq⟩

private theorem staticRelease_iff (k : HalfKey65) : batchStaticRelease65 k = true ↔ k ∈ staticKeys := by
  rw [staticKeys_mem]
  obtain ⟨a,m,c⟩ := k
  simp only [batchStaticRelease65,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,ReleaseRect.key,Prod.mk.injEq]
  constructor
  · rintro ⟨p,hp,⟨hm,l,hl,ha⟩,r,hr,hc⟩
    exact ⟨p,hp,l,hl,r,hr,ha,hm,hc⟩
  · rintro ⟨p,hp,l,hl,r,hr,ha,hm,hc⟩
    exact ⟨p,hp,⟨hm,l,hl,ha⟩,r,hr,hc⟩

/-- The release batches carry their own normalized-domain proof. -/
theorem batchStaticRelease65_resolved (k : HalfKey65) (hit : batchStaticRelease65 k = true) : HalfKeyResolved65 k := by
  obtain ⟨p,hp,l,hl,r,hr,rfl⟩ := (staticKeys_mem k).mp ((staticRelease_iff k).mp hit)
  have ⟨checked,valid⟩ := releaseRect_facts hp
  exact staticReleaseBatch_resolved65 (p.mem_recipes.mpr ⟨l,hl,r,hr,rfl⟩) (valid l hl r hr).1 checked

/-- The first three certificate batches used by the half-key coverage proof. -/
def batchStageOne65 (k : HalfKey65) : Bool :=
  batchAppendOrForbidden65 k || rowThreeHit k || batchStaticRelease65 k

theorem batchStageOne65_resolved (k : HalfKey65) (normalized : k ∈ interfaceCandidates65)
    (hit : batchStageOne65 k = true) : HalfKeyResolved65 k := by
  rcases Bool.or_eq_true_iff.mp hit with earlier | static
  · rcases Bool.or_eq_true_iff.mp earlier with first | row
    · exact batchAppendOrForbidden65_resolved k first
    · obtain ⟨l,m,r⟩ := k
      have ⟨left,right⟩ := Bool.and_eq_true_iff.mp row
      have ⟨middle,left⟩ := Bool.and_eq_true_iff.mp left
      exact rowThreeBatches_resolved65 (List.contains_iff_mem.mp left) (List.contains_iff_mem.mp middle)
        (List.contains_iff_mem.mp right) normalized
  · exact batchStaticRelease65_resolved k static

theorem halfKeyCoverage65_of_batchStageOne
    (remaining : ∀ k ∈ interfaceCandidates65, batchStageOne65 k = false → HalfKeyResolved65 k) : HalfKeyCoverage65 := by
  intro k normalized
  cases hit : batchStageOne65 k with
  | false => exact remaining k normalized hit
  | true => exact batchStageOne65_resolved k normalized hit

set_option maxRecDepth 12000 in
private theorem rowThree_domain_checked :
    rowThreeMiddleWords65.all (fun m => checkRectNorm m rowThreeLeftWords65 rowThreeRightWords65 &&
      !((releaseBatch% SixFiveBatchAppend batchAppendMiddle) m) &&
      !((releaseBatch% SixFiveBatchAppend forbiddenMiddle) m)) = true := by
  decide +kernel

private theorem rowThree_domain {k : HalfKey65} (member : k ∈ rowThreeKeys) :
    k ∈ interfaceCandidates65 ∧ batchAppendOrForbidden65 k = false := by
  obtain ⟨l,m,r⟩ := k
  have ⟨lm,rc⟩ := Bool.and_eq_true_iff.mp ((rowThreeHit_iff (l,m,r)).mpr member)
  have ⟨mc,lc⟩ := Bool.and_eq_true_iff.mp lm
  have checked := List.all_eq_true.mp rowThree_domain_checked m (List.contains_iff_mem.mp mc)
  obtain ⟨check,offForbid⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨norm,offAppend⟩ := Bool.and_eq_true_iff.mp check
  refine ⟨checkRectNorm_sound norm (List.contains_iff_mem.mp lc) (List.contains_iff_mem.mp rc),?_⟩
  have aOff : (releaseBatch% SixFiveBatchAppend batchAppendMiddle) m = false := by
    simpa only [Bool.not_eq_true'] using offAppend
  have fOff : (releaseBatch% SixFiveBatchAppend forbiddenMiddle) m = false := by
    simpa only [Bool.not_eq_true'] using offForbid
  have app := topAppend_off l m r (.inl aOff)
  have forb : fastForbidden65 l m r = false := by
    rw [← (releaseBatch% SixFiveBatchAppend forbiddenPair_eq)]
    releaseBatchUnfold SixFiveBatchAppend forbiddenPair
    exact Bool.or_eq_false_iff.mpr ⟨(releaseBatch% SixFiveBatchAppend forbiddenOrder_off) _ _ _ fOff,
      (releaseBatch% SixFiveBatchAppend forbiddenOrder_off) _ _ _ fOff⟩
  exact Bool.or_eq_false_iff.mpr ⟨app,forb⟩

private theorem nodup_flat_by {xs : List α} {f : α → List β} {tag : β → α}
    (nodup : xs.Nodup) (blocks : ∀ a ∈ xs, (f a).Nodup)
    (runs : ∀ a ∈ xs, ∀ b ∈ f a, tag b = a) : (xs.flatMap f).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨blocks,?_⟩
  have step : ∀ a b, a ≠ b →
      (∀ x ∈ f a, tag x = a) → (∀ y ∈ f b, tag y = b) → ∀ x ∈ f a, ∀ y ∈ f b, x ≠ y := by
    intro a b different ha hb x hx y hy eq
    exact different ((ha x hx).symm.trans ((congrArg tag eq).trans (hb y hy)))
  induction xs with
  | nil => exact .nil
  | cons a tail ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp nodup
    apply List.pairwise_cons.mpr
    refine ⟨fun b hb => step a b (fun h => ha (h.symm ▸ hb)) (runs a (by simp)) (runs b (by simp [hb])),?_⟩
    exact ih ht (fun b hb => blocks b (by simp [hb])) (fun b hb => runs b (by simp [hb]))

private theorem rowThree_nodup : rowThreeKeys.Nodup := by
  obtain ⟨_,_,_,mN,lN,rN⟩ := rowThreeBatches_size65
  unfold rowThreeKeys
  apply nodup_flat_by (tag := fun k : HalfKey65 => k.2.1) mN
  · intro m _
    apply nodup_flat_by (tag := fun k : HalfKey65 => k.1) lN
    · intro l _
      exact List.pairwise_map.mpr (rN.imp (fun h eq => h (congrArg (fun k : HalfKey65 => k.2.2) eq)))
    · intro l _ k hk
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp hk
      rfl
  · intro m _ k hk
    obtain ⟨l,_,hr⟩ := List.mem_flatMap.mp hk
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hr
    rfl

private theorem rowThree_length : rowThreeKeys.length = 4914 := by
  obtain ⟨m,l,r,_⟩ := rowThreeBatches_size65
  simp [rowThreeKeys,List.length_flatMap,List.map_const',l,m,r]

private def flankSeparate (ls rs : List BatchFlank) : Bool :=
  !(ls.any fun l => (rs.map Prod.fst).contains l.1)

private def rectSeparate (a b : ReleaseRect) : Bool :=
  a.middle != b.middle || flankSeparate a.left b.left || flankSeparate a.right b.right

private theorem flankSeparate_ne {ls rs : List BatchFlank} (checked : flankSeparate ls rs = true)
    {l r : BatchFlank} (hl : l ∈ ls) (hr : r ∈ rs) : l.1 ≠ r.1 := by
  intro same
  have hit : (ls.any fun l => (rs.map Prod.fst).contains l.1) = true :=
    List.any_eq_true.mpr ⟨l,hl,List.contains_iff_mem.mpr (List.mem_map.mpr ⟨r,hr,same.symm⟩)⟩
  change (!(ls.any fun l => (rs.map Prod.fst).contains l.1)) = true at checked
  rw [hit] at checked
  contradiction

set_option maxRecDepth 12000 in
private theorem staticTable_distinct :
    (∀ p ∈ releaseRects65, (p.left.map Prod.fst).Nodup ∧ (p.right.map Prod.fst).Nodup) ∧
    releaseRects65.Pairwise (fun a b => rectSeparate a b = true) := by
  have each : releaseRects65.all (fun p => decide ((p.left.map Prod.fst).Nodup ∧ (p.right.map Prod.fst).Nodup)) = true := by
    decide +kernel
  refine ⟨fun p hp => of_decide_eq_true (List.all_eq_true.mp each p hp),?_⟩
  decide +kernel

private theorem rectKeyForm (p : ReleaseRect) :
    p.recipes.map Prod.fst = (p.left.map Prod.fst).flatMap fun l =>
      (p.right.map Prod.fst).map fun r => (l,p.middle,r) := by
  simp [ReleaseRect.recipes,ReleaseRect.key,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]

private theorem staticKeys_nodup : staticKeys.Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,staticTable_distinct.2.imp ?_⟩
  · intro p present
    have ⟨left,right⟩ := staticTable_distinct.1 p present
    rw [rectKeyForm]
    apply nodup_flat_by (tag := fun k : HalfKey65 => k.1) left
    · intro l _
      exact List.pairwise_map.mpr (right.imp (fun h eq => h (congrArg (fun k : HalfKey65 => k.2.2) eq)))
    · intro l _ k hk
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp hk
      rfl
  · intro a b separated x hx y hy eq
    obtain ⟨ar,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨br,hb,rfl⟩ := List.mem_map.mp hy
    obtain ⟨l,hl,r,hr,rfl⟩ := a.mem_recipes.mp ha
    obtain ⟨l',hl',r',hr',rfl⟩ := b.mem_recipes.mp hb
    rcases Bool.or_eq_true_iff.mp separated with midOrLeft | apart
    · rcases Bool.or_eq_true_iff.mp midOrLeft with mid | apart
      · exact (bne_iff_ne.mp mid) (congrArg (fun k : HalfKey65 => k.2.1) eq)
      · exact flankSeparate_ne apart hl hl' (congrArg (fun k : HalfKey65 => k.1) eq)
    · exact flankSeparate_ne apart hr hr' (congrArg (fun k : HalfKey65 => k.2.2) eq)

private theorem rectSize (p : ReleaseRect) : p.recipes.length = p.left.length * p.right.length := by
  simp [ReleaseRect.recipes,List.length_flatMap,List.map_const',List.sum_replicate_nat]

private theorem staticTable_count : staticKeys.length = 5595 := by
  simp only [staticKeys,List.length_flatMap,List.length_map,rectSize]
  decide +kernel

private theorem staticKeys_domain {k : HalfKey65} (member : k ∈ staticKeys) :
    k ∈ interfaceCandidates65 ∧ batchAppendOrForbidden65 k = false ∧ rowThreeHit k = false := by
  obtain ⟨p,hp,l,hl,r,hr,rfl⟩ := (staticKeys_mem k).mp member
  exact (releaseRect_facts hp).2 l hl r hr

theorem batchStaticRelease65_count : (interfaceCandidates65.filter batchStaticRelease65).length = 5595 := by
  have perm : List.Perm (interfaceCandidates65.filter batchStaticRelease65) staticKeys :=
    (List.perm_ext_iff_of_nodup (interfaceCandidates65_nodup.filter _) staticKeys_nodup).mpr fun k => by
      rw [List.mem_filter,staticRelease_iff]
      exact ⟨And.right,fun present => ⟨(staticKeys_domain present).1,present⟩⟩
  exact perm.length_eq.trans staticTable_count

private def coveredStageOne : List HalfKey65 :=
  (interfaceCandidates65.filter batchAppendOrForbidden65) ++ (rowThreeKeys ++ staticKeys)

private theorem coveredStageOne_nodup : coveredStageOne.Nodup := by
  unfold coveredStageOne
  rw [List.nodup_append,List.nodup_append]
  refine ⟨interfaceCandidates65_nodup.filter _,⟨rowThree_nodup,staticKeys_nodup,?_⟩,?_⟩
  · intro kr hr ks hs eq
    subst ks
    have yes := (rowThreeHit_iff kr).mpr hr
    exact Bool.noConfusion (yes.symm.trans (staticKeys_domain hs).2.2)
  · intro a ha b hb eq
    subst b
    have yes := (List.mem_filter.mp ha).2
    rcases List.mem_append.mp hb with row | static
    · exact Bool.noConfusion (yes.symm.trans (rowThree_domain row).2)
    · exact Bool.noConfusion (yes.symm.trans (staticKeys_domain static).2.1)

theorem batchStageOne65_count : (interfaceCandidates65.filter batchStageOne65).length = 36865 := by
  have perm : List.Perm (interfaceCandidates65.filter batchStageOne65) coveredStageOne :=
    (List.perm_ext_iff_of_nodup (interfaceCandidates65_nodup.filter _) coveredStageOne_nodup).mpr fun k => by
      simp only [coveredStageOne,List.mem_append,List.mem_filter,batchStageOne65,Bool.or_eq_true,rowThreeHit_iff,staticRelease_iff]
      constructor
      · rintro ⟨norm,(earlier | row) | static⟩
        · exact .inl ⟨norm,earlier⟩
        · exact .inr (.inl row)
        · exact .inr (.inr static)
      · rintro (⟨norm,earlier⟩ | row | static)
        · exact ⟨norm,.inl (.inl earlier)⟩
        · exact ⟨(rowThree_domain row).1,.inl (.inr row)⟩
        · exact ⟨(staticKeys_domain static).1,.inr static⟩
  rw [perm.length_eq,coveredStageOne,List.length_append,List.length_append,
    batchAppendOrForbidden65_count_eq_26356,rowThree_length,staticTable_count]

theorem batchStageOne65_remaining_count :
    (interfaceCandidates65.filter fun k => !batchStageOne65 k).length = 32879 := by
  have total := (releaseBatch% SixFiveBatchAppend partition_count) batchStageOne65 interfaceCandidates65
  rw [batchStageOne65_count,interfaceCandidates65_length] at total
  omega

end TMAM
