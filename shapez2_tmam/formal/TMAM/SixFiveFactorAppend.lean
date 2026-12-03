import TMAM.SixFiveCertPilot

namespace TMAM

local macro "factorCount%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.SixFiveCandidateCount 0 |>.str "TMAM") name.getId.toString)
local macro "factorExact%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.SixFiveCandidateExact 0 |>.str "TMAM") name.getId.toString)
local macro "factorPilot%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.SixFiveCertPilot 0 |>.str "TMAM") name.getId.toString)
local macro "factorDecider%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.SixFiveHalfDecider 0 |>.str "TMAM") name.getId.toString)
local macro "factorBridge%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.SixFiveHalfBridge 0 |>.str "TMAM") name.getId.toString)

private def forbiddenRowsTest65 (x : Skeleton sixFive) (l r : Fin 6) : Bool :=
  let middle : Fin 6 := 1
  decide (x 0 middle = .empty ∧ x 1 middle = .N ∧ (x 1 l = .N ∨ x 1 l = .C) ∧
    (x 1 l = .N → x 0 l ≠ .empty) ∧ x 1 r = .P ∧
    ((x 2 middle = .empty ∧ x 3 middle = .C ∧ ¬ (x 3 l = .N ∨ x 3 l = .C) ∧
      (x 4 middle = .C → ¬ (x 4 l = .N ∨ x 4 l = .C)) ∧
      ((x 3 r = .C ∧ ∀ z : Fin 5, z.val < 3 → x z r ≠ .empty) ∨
        x 4 middle = .C ∧ x 4 r = .C ∧ ∀ z : Fin 5, z.val < 4 → x z r ≠ .empty) ∧
      (x 1 l = .C ∨ x 2 l = .C ∨ x 2 r = .N ∨ x 2 r = .C)) ∨
    (x 2 middle = .N ∧ x 3 middle = .empty ∧ x 4 middle = .C ∧ ¬ (x 4 l = .N ∨ x 4 l = .C) ∧
      (x 4 r = .C ∧ ∀ z : Fin 5, z.val < 4 → x z r ≠ .empty) ∧ (x 3 r = .N ∨ x 3 r = .C) ∧
      (x 1 l = .C ∨ x 2 l = .C ∨ x 2 r = .N ∨ x 2 r = .C)) ∨
    (x 2 middle = .empty ∧ x 3 middle = .empty ∧ x 4 middle = .C ∧ ¬ (x 4 l = .N ∨ x 4 l = .C) ∧
      (x 4 r = .C ∧ ∀ z : Fin 5, z.val < 4 → x z r ≠ .empty) ∧
      (x 2 r = .N ∨ x 2 r = .C) ∧ (x 3 r = .N ∨ x 3 r = .C) ∧ (x 1 l = .C ∨ x 2 l = .C))))

private theorem forbiddenRowsTest65_iff (x : Skeleton sixFive) (l r : Fin 6)
    (flanks : ∀ q : Fin 6, ringAdjacent (n := 6) 1 q = true ↔ q = l ∨ q = r) :
    forbiddenRowsTest65 x l r = true ↔ ForbiddenThreeRowWindow65 x l 1 r := by
  constructor
  · intro hit
    obtain ⟨ground,low,left,foot,right,rows⟩ := of_decide_eq_true hit
    exact ⟨flanks,ground,low,left,foot,right,rows⟩
  · intro win
    exact decide_eq_true ⟨win.ground,win.low,win.leftLow,win.leftFoot,win.rightPin,win.rows⟩

/-- The two orders of the local three-column obstruction, with no physics evaluation. -/
def fastForbidden65 (a b c : List Role) : Bool :=
  let x := gridOfKey65 (a,b,c)
  forbiddenRowsTest65 x 0 2 || forbiddenRowsTest65 x 2 0

theorem fastForbidden65_iff (a b c : List Role) :
    fastForbidden65 a b c = true ↔
      ForbiddenThreeRowWindow65 (gridOfKey65 (a,b,c)) 0 1 2 ∨
      ForbiddenThreeRowWindow65 (gridOfKey65 (a,b,c)) 2 1 0 :=
  Bool.or_eq_true_iff.trans (or_congr (forbiddenRowsTest65_iff _ _ _ (by decide))
    (forbiddenRowsTest65_iff _ _ _ (by decide)))

theorem fastForbidden65_sound {a b c : List Role} (hit : fastForbidden65 a b c = true) :
    HalfKeyResolved65 (a,b,c) := by
  refine .inr (.inl ?_)
  rcases Bool.or_eq_true_iff.mp hit with direct | reverse
  · exact ⟨0,1,2,(forbiddenRowsTest65_iff _ _ _ (by decide)).mp direct⟩
  · exact ⟨2,1,0,(forbiddenRowsTest65_iff _ _ _ (by decide)).mp reverse⟩

/-- On a standard three-column grid a forbidden window must use its central column. -/
theorem fastForbidden65_iff_forbidden (a b c : List Role) :
    fastForbidden65 a b c = true ↔ ForbiddenThreeRow65 (gridOfKey65 (a,b,c)) := by
  constructor
  · intro hit
    rcases (fastForbidden65_iff a b c).mp hit with direct | reverse
    · exact ⟨0,1,2,direct⟩
    · exact ⟨2,1,0,reverse⟩
  · rintro ⟨l,m,r,win⟩
    let h := gridOfKey65 (a,b,c)
    have occupied (q : Fin 6) (live : h 1 q ≠ .empty) : q = 0 ∨ q = 1 ∨ q = 2 := by
      rcases (factorDecider% halfColumns65) q with rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
      all_goals exact (live rfl).elim
    have liveLeft : h 1 l ≠ .empty := by
      rcases win.leftLow with normal | crystal
      · rw [show h 1 l = .N from normal]; decide
      · rw [show h 1 l = .C from crystal]; decide
    have liveRight : h 1 r ≠ .empty := by rw [show h 1 r = .P from win.rightPin]; decide
    rcases occupied m (by rw [show h 1 m = .N from win.low]; decide) with rfl | rfl | rfl
    · rcases (win.flanks 5).mp (by decide) with hl | hr
      · exact (liveLeft (hl ▸ (rfl : h 1 5 = .empty))).elim
      · exact (liveRight (hr ▸ (rfl : h 1 5 = .empty))).elim
    · apply (fastForbidden65_iff a b c).mpr
      rcases (win.flanks 0).mp (by decide) with hl | hr <;>
        rcases (win.flanks 2).mp (by decide) with hl' | hr'
      · exact (show (0 : Fin 6) ≠ 2 by decide) (hl.trans hl'.symm) |>.elim
      · exact .inl (hl.symm ▸ hr'.symm ▸ win)
      · exact .inr (hl'.symm ▸ hr.symm ▸ win)
      · exact (show (0 : Fin 6) ≠ 2 by decide) (hr.trans hr'.symm) |>.elim
    · rcases (win.flanks 3).mp (by decide) with hl | hr
      · exact (liveLeft (hl ▸ (rfl : h 1 3 = .empty))).elim
      · exact (liveRight (hr ▸ (rfl : h 1 3 = .empty))).elim

/-- The visible contact runs and their external support references. -/
abbrev AppendSummary65 := List (List Nat × Option (List Nat))

/-- Only the distinct signatures cross the Cartesian product. -/
abbrev AppendSignature65 := AppendSummary65 × AppendSummary65

private abbrev trim65 := (factorPilot% trimWord65)
private abbrev cuts65 := (factorPilot% pilotCuts65)
private abbrev summary65 := (factorExact% summary65)
private abbrev linkCheck65 := (factorCount% checkInterface65)

private def blankWord65 : List Role := [.empty,.empty,.empty,.empty,.empty]

private def leftProjection65 (a b : List Role) : HalfKey65 := (a,b,blankWord65)
private def rightProjection65 (b c : List Role) : HalfKey65 := (blankWord65,b,c)

/-- Left column contacts depend on the middle, never on the right column. -/
def leftAppendSignature65 (a b : List Role) : Option AppendSignature65 := do
  let top ← summary65 (leftProjection65 a b) 0
  let lower ← summary65 (leftProjection65 a (trim65 b)) 0
  pure (top,lower)

/-- Right column contacts depend on the middle, never on the left column. -/
def rightAppendSignature65 (b c : List Role) : Option AppendSignature65 := do
  let top ← summary65 (rightProjection65 b c) 2
  let lower ← summary65 (rightProjection65 (trim65 b) (trim65 c)) 2
  pure (top,lower)

private def checkAppendContacts65 (b : List Role) (left right : List AppendSignature65) : Bool :=
  match summary65 (blankWord65,b,blankWord65) 1, summary65 (blankWord65,trim65 b,blankWord65) 1 with
  | some middle, some lower =>
    left.all fun l => right.all fun r =>
      linkCheck65 (l.1 ++ middle ++ r.1) && linkCheck65 (l.2 ++ lower ++ r.2)
  | _, _ => false

private def appendWords65 (key : HalfKey65) : Bool :=
  let pref := (factorPilot% pilotPrefixKey65) key
  (factorPilot% wordsAdmissible65) key && (factorPilot% wordsAdmissible65) pref

/-- Local tests on one partial grid. In particular, rule A, height clipping and reading
    the trimmed words are checked once per column, before pairing signatures. -/
def checkAppendSide65 (key : HalfKey65) : Bool :=
  let h := gridOfKey65 key
  let pref := prefixGrid h cuts65
  (((appendWords65 key && (factorDecider% halfRules65) h) && (factorDecider% halfRules65) pref) &&
    (factorDecider% prefixHeightsCheck65) h cuts65) &&
    sameGrid pref (gridOfKey65 ((factorPilot% pilotPrefixKey65) key))

private theorem lift_column_test65 (a b c : List Role) (f : (Fin 5 → Role) → Fin 6 → Bool)
    (left : (List.finRange 6).all (fun q => f (fun z => gridOfKey65 (a,b,blankWord65) z q) q) = true)
    (right : (List.finRange 6).all (fun q => f (fun z => gridOfKey65 (blankWord65,b,c) z q) q) = true) :
    (List.finRange 6).all (fun q => f (fun z => gridOfKey65 (a,b,c) z q) q) = true := by
  apply List.all_eq_true.mpr
  intro q mem
  have hl := List.all_eq_true.mp left q mem
  have hr := List.all_eq_true.mp right q mem
  rcases (factorDecider% halfColumns65) q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact hl | exact hr

private theorem prefixEq_of_sides65 {a b c : List Role}
    (left : sameGrid (prefixGrid (gridOfKey65 (a,b,blankWord65)) cuts65)
      (gridOfKey65 ((factorPilot% pilotPrefixKey65) (a,b,blankWord65))) = true)
    (right : sameGrid (prefixGrid (gridOfKey65 (blankWord65,b,c)) cuts65)
      (gridOfKey65 ((factorPilot% pilotPrefixKey65) (blankWord65,b,c))) = true) :
    sameGrid (prefixGrid (gridOfKey65 (a,b,c)) cuts65)
      (gridOfKey65 ((factorPilot% pilotPrefixKey65) (a,b,c))) = true := by
  apply (sameGrid_iff _ _).mpr
  funext z q
  have hl := congrFun (congrFun ((sameGrid_iff _ _).mp left) z) q
  have hr := congrFun (congrFun ((sameGrid_iff _ _).mp right) z) q
  rcases (factorDecider% halfColumns65) q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact hl | exact hr

private theorem sideChecks_combine65 {a b c : List Role}
    (left : checkAppendSide65 (a,b,blankWord65) = true) (right : checkAppendSide65 (blankWord65,b,c) = true) :
    checkAppendSide65 (a,b,c) = true := by
  unfold checkAppendSide65 at left right ⊢
  obtain ⟨l,le⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨r,re⟩ := Bool.and_eq_true_iff.mp right
  obtain ⟨l,lh⟩ := Bool.and_eq_true_iff.mp l
  obtain ⟨r,rh⟩ := Bool.and_eq_true_iff.mp r
  obtain ⟨l,lp⟩ := Bool.and_eq_true_iff.mp l
  obtain ⟨r,rp⟩ := Bool.and_eq_true_iff.mp r
  obtain ⟨lw,la⟩ := Bool.and_eq_true_iff.mp l
  obtain ⟨rightWords,ra⟩ := Bool.and_eq_true_iff.mp r
  unfold appendWords65 at lw rightWords
  obtain ⟨lw,lt⟩ := Bool.and_eq_true_iff.mp lw
  obtain ⟨rwTop,rt⟩ := Bool.and_eq_true_iff.mp rightWords
  have choose {l b r l' r' : List Role} (left : (factorPilot% wordsAdmissible65) (l,b,r') = true)
      (right : (factorPilot% wordsAdmissible65) (l',b,r) = true) :
      (factorPilot% wordsAdmissible65) (l,b,r) = true :=
    Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp left).1,(Bool.and_eq_true_iff.mp right).2⟩
  have words : appendWords65 (a,b,c) = true :=
    Bool.and_eq_true_iff.mpr ⟨choose lw rwTop,choose lt rt⟩
  have target : (factorDecider% halfRules65) (gridOfKey65 (a,b,c)) = true :=
    lift_column_test65 a b c (fun col _ => admissible ((List.finRange 5).map col)) la ra
  have pref : (factorDecider% halfRules65) (prefixGrid (gridOfKey65 (a,b,c)) cuts65) = true :=
    lift_column_test65 a b c (fun col q => admissible ((List.finRange 5).map fun (z : Fin 5) =>
      if z.val < cuts65 q then col z else .empty)) lp rp
  have height : (factorDecider% prefixHeightsCheck65) (gridOfKey65 (a,b,c)) cuts65 = true := by
    apply List.all_eq_true.mpr
    intro q member
    have l := List.all_eq_true.mp lh q member
    have r := List.all_eq_true.mp rh q member
    rcases (factorDecider% halfColumns65) q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact l | exact r
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨words,target⟩,pref⟩,height⟩,prefixEq_of_sides65 le re⟩

private theorem option_pair65 {α β : Type} {u : Option α} {v : Option β} {pair : α × β}
    (hit : (do let x ← u; let y ← v; pure (x,y)) = some pair) :
    u = some pair.1 ∧ v = some pair.2 := by
  cases pair
  cases u <;> cases v <;> simp_all

private theorem checkedOption65 {α : Type} {value : Option α} {test : α → Bool}
    (hit : value.any test = true) : ∃ x, value = some x ∧ test x = true := by
  cases value with
  | none => contradiction
  | some x => exact ⟨x,rfl,hit⟩

private theorem appendContacts_checks65 {a b c : List Role} {left right : List AppendSignature65}
    {l r : AppendSignature65} (leftSig : leftAppendSignature65 a b = some l)
    (rightSig : rightAppendSignature65 b c = some r) (leftMem : l ∈ left) (rightMem : r ∈ right)
    (checks : checkAppendContacts65 b left right = true) :
    ((factorExact% interfaceSummaries65) (a,b,c)) = true ∧
      ((factorExact% interfaceSummaries65) ((factorPilot% pilotPrefixKey65) (a,b,c))) = true := by
  have ⟨leftTop,leftLower⟩ := option_pair65 leftSig
  have ⟨rightTop,rightLower⟩ := option_pair65 rightSig
  cases hm : summary65 (blankWord65,b,blankWord65) 1 with
  | none => simp [checkAppendContacts65,hm] at checks
  | some m =>
    cases hp : summary65 (blankWord65,trim65 b,blankWord65) 1 with
    | none => simp [checkAppendContacts65,hm,hp] at checks
    | some p =>
      have both : (left.all fun l => right.all fun r =>
          linkCheck65 (l.1 ++ m ++ r.1) && linkCheck65 (l.2 ++ p ++ r.2)) = true := by
        simpa [checkAppendContacts65,hm,hp] using checks
      have ⟨top,lower⟩ := Bool.and_eq_true_iff.mp
        (List.all_eq_true.mp (List.all_eq_true.mp both l leftMem) r rightMem)
      constructor
      · change (match summary65 (a,b,blankWord65) 0, summary65 (blankWord65,b,blankWord65) 1, summary65 (blankWord65,b,c) 2 with
          | some l, some m, some r => linkCheck65 (l ++ m ++ r) | _,_,_ => false) = true
        rw [show summary65 (a,b,blankWord65) 0 = some l.1 from leftTop,hm,
          show summary65 (blankWord65,b,c) 2 = some r.1 from rightTop]
        exact top
      · change (match summary65 (a,trim65 b,blankWord65) 0, summary65 (blankWord65,trim65 b,blankWord65) 1,
            summary65 (blankWord65,trim65 b,trim65 c) 2 with
          | some l, some m, some r => linkCheck65 (l ++ m ++ r) | _,_,_ => false) = true
        rw [show summary65 (a,trim65 b,blankWord65) 0 = some l.2 from leftLower,hp,
          show summary65 (blankWord65,trim65 b,trim65 c) 2 = some r.2 from rightLower]
        exact lower

private def appendLeftReady65 (a b : List Role) (profiles : List AppendSignature65) : Bool :=
  let key := leftProjection65 a b
  let pref := prefixGrid (gridOfKey65 key) cuts65
  checkAppendSide65 key && hasMaterial pref && peelsRight65 pref &&
    (leftAppendSignature65 a b).any profiles.contains

private def appendRightReady65 (b c : List Role) (profiles : List AppendSignature65) : Bool :=
  let key := rightProjection65 b c
  checkAppendSide65 key && (factorPilot% checkPilotBand65) (gridOfKey65 key) &&
    (rightAppendSignature65 b c).any profiles.contains

/-- For the two-cell top-band plan, the work is one scan of each flank and a
    cross-check of the supplied signature classes. No grid is settled here. -/
def checkFactorAppend65 (middle : List Role) (left right : List (List Role))
    (leftProfiles rightProfiles : List AppendSignature65) : Bool :=
  left.all (fun a => appendLeftReady65 a middle leftProfiles) &&
    right.all (fun c => appendRightReady65 middle c rightProfiles) &&
    checkAppendContacts65 middle leftProfiles rightProfiles

private theorem factorAppend_check65 {b a c : List Role} {left right : List (List Role)}
    {leftProfiles rightProfiles : List AppendSignature65}
    (checked : checkFactorAppend65 b left right leftProfiles rightProfiles = true)
    (ha : a ∈ left) (hc : c ∈ right) : checkPilotAppend65 (a,b,c) = true := by
  obtain ⟨checked,contacts⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨lefts,rights⟩ := Bool.and_eq_true_iff.mp checked
  have la := List.all_eq_true.mp lefts a ha
  have rc := List.all_eq_true.mp rights c hc
  unfold appendLeftReady65 at la
  unfold appendRightReady65 at rc
  obtain ⟨la,lprof⟩ := Bool.and_eq_true_iff.mp la
  obtain ⟨la,lp⟩ := Bool.and_eq_true_iff.mp la
  obtain ⟨la,liveLeft⟩ := Bool.and_eq_true_iff.mp la
  obtain ⟨rc,rprof⟩ := Bool.and_eq_true_iff.mp rc
  obtain ⟨rc,band⟩ := Bool.and_eq_true_iff.mp rc
  obtain ⟨l,ls,lin⟩ := checkedOption65 lprof
  obtain ⟨r,rs,rin⟩ := checkedOption65 rprof
  have ⟨tops,lowers⟩ := appendContacts_checks65 ls rs (List.contains_iff_mem.mp lin)
    (List.contains_iff_mem.mp rin) contacts
  let key : HalfKey65 := (a,b,c)
  let h := gridOfKey65 key
  let pref := prefixGrid h cuts65
  have live : hasMaterial pref = true := by
    obtain ⟨z,q,hq⟩ := (hasMaterial_iff _).mp liveLeft
    apply (hasMaterial_iff _).mpr
    rcases (factorDecider% halfColumns65) q with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨z,0,hq⟩
    · exact ⟨z,1,hq⟩
    · have blank : prefixGrid (gridOfKey65 (a,b,blankWord65)) cuts65 z 2 = .empty := by
        have blankRow : ∀ row : Fin 5, (factorCount% word65) blankWord65 row = .empty := by decide
        change (if z.val < 4 then (factorCount% word65) blankWord65 z else Role.empty) = .empty
        simp [blankRow z]
      exact (hq blank).elim
    · exact ⟨z,3,hq⟩
    · exact ⟨z,4,hq⟩
    · exact ⟨z,5,hq⟩
  have peel : peels65 pref = true := Bool.or_eq_true_iff.mpr (Or.inr lp)
  have diff : (!sameGrid pref h) = true := by
    cases eq : sameGrid pref h
    · rfl
    · have clash := congrFun (congrFun ((sameGrid_iff _ _).mp eq) 4) 1
      have n : h 4 1 = .N := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp band).1).1
      change .empty = h 4 1 at clash
      simp [n] at clash
  obtain ⟨checks,eq⟩ := Bool.and_eq_true_iff.mp (sideChecks_combine65 la rc)
  obtain ⟨checks,heights⟩ := Bool.and_eq_true_iff.mp checks
  obtain ⟨checks,prefA⟩ := Bool.and_eq_true_iff.mp checks
  obtain ⟨checks,rules⟩ := Bool.and_eq_true_iff.mp checks
  obtain ⟨words,lowerWords⟩ := Bool.and_eq_true_iff.mp checks
  have valid : checkPilotAppend65 key = true := by
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rules,Bool.and_eq_true_iff.mpr ⟨words,tops⟩⟩,
        Bool.and_eq_true_iff.mpr ⟨eq,Bool.and_eq_true_iff.mpr ⟨lowerWords,lowers⟩⟩⟩,
      Bool.and_eq_true_iff.mpr ⟨heights,Bool.and_eq_true_iff.mpr ⟨live,diff⟩⟩⟩,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨prefA,peel⟩,band⟩⟩
  exact valid

/-- Every pair from the two checked flank lists has an explicit append certificate. -/
theorem factorAppend_resolved65 {b a c : List Role} {left right : List (List Role)}
    {leftProfiles rightProfiles : List AppendSignature65}
    (checked : checkFactorAppend65 b left right leftProfiles rightProfiles = true)
    (ha : a ∈ left) (hc : c ∈ right) : HalfKeyResolved65 (a,b,c) :=
  (halfCert65_of_checkPilotAppend65 (factorAppend_check65 checked ha hc)).elim halfKeyResolved65_of_cert

private def factWords65 (words : List String) : List (List Role) :=
  words.filterMap fun word => (factorPilot% readWord65) word.toList

/-- All 108 normalized left flanks of the pilot rectangle. -/
def pilotFactorLeft65 : List (List Role) := factWords65
  ["NNN..", "NNNN.", "NNNNP", "NNNP.", "NNNPP", "NNNC.", "NNNCP", "NNC..", "NNCN.",
   "NNCNP", "NNCP.", "NNCPP", "NNCC.", "NNCCP", "NPN..", "NPNN.", "NPNNP", "NPNP.",
   "NPNPP", "NCN..", "NCNN.", "NCNNP", "NCNP.", "NCNPP", "NCNC.", "NCNCP", "NCC..",
   "NCCN.", "NCCNP", "NCCP.", "NCCPP", "NCCC.", "NCCCP", "PNN..", "PNNN.", "PNNNP",
   "PNNP.", "PNNPP", "PNNC.", "PNNCP", "PNC..", "PNCN.", "PNCNP", "PNCP.", "PNCPP",
   "PNCC.", "PNCCP", "PPN..", "PPNN.", "PPNNP", "PPNP.", "PPNPP", "PPNC.", "PPNCP",
   "PPC..", "PPCN.", "PPCNP", "PPCP.", "PPCPP", "PPCC.", "PPCCP", "PCN..", "PCNN.",
   "PCNNP", "PCNP.", "PCNPP", "PCNC.", "PCNCP", "PCC..", "PCCN.", "PCCNP", "PCCP.",
   "PCCPP", "PCCC.", "PCCCP", "CNN..", "CNNN.", "CNNNP", "CNNP.", "CNNPP", "CNNC.",
   "CNNCP", "CNC..", "CNCN.", "CNCNP", "CNCP.", "CNCPP", "CNCC.", "CNCCP", "CPN..",
   "CPNN.", "CPNNP", "CPNP.", "CPNPP", "CCN..", "CCNN.", "CCNNP", "CCNP.", "CCNPP",
   "CCNC.", "CCNCP", "CCC..", "CCCN.", "CCCNP", "CCCP.", "CCCPP", "CCCC.", "CCCCP"]

/-- The 19 normalized right flanks ending in ordinary material. -/
def pilotFactorRight65 : List (List Role) := factWords65
  ["NNPNN", "NNPPN", "NPPNN", "NPPPN", "NCPNN", "NCPPN", "PNPNN", "PNPPN", "PPPNN", "PPPPN",
   "PPPCN", "PCPNN", "PCPPN", "CNPNN", "CNPPN", "CPPNN", "CPPPN", "CCPNN", "CCPPN"]

private def pilotFactorLeftProfiles65 : List AppendSignature65 :=
  (leftAppendSignature65 [.N,.N,.N,.empty,.empty] pilotMiddle65).toList

private def pilotFactorRightProfiles65 : List AppendSignature65 :=
  (rightAppendSignature65 pilotMiddle65 [.N,.N,.P,.N,.N]).toList

private theorem pilotFactor_checked65 : checkFactorAppend65 pilotMiddle65 pilotFactorLeft65 pilotFactorRight65
    pilotFactorLeftProfiles65 pilotFactorRightProfiles65 = true := by
  decide +kernel

private theorem pilotFactor_orientation65 :
    (pilotFactorLeft65.all fun a => (factorCount% only65) pilotMiddle65 a 2 4) = true ∧
    (pilotFactorRight65.all fun c => (factorCount% only65) pilotMiddle65 c 4 2) = true := by
  decide +kernel

/-- The checked product consists of exactly 108 distinct left and 19 distinct right words. -/
theorem pilotFactor_size65 : pilotFactorLeft65.length = 108 ∧ pilotFactorRight65.length = 19 ∧
    pilotFactorLeft65.Nodup ∧ pilotFactorRight65.Nodup := by
  decide +kernel

theorem pilotFactor_append65 {a c : List Role} (ha : a ∈ pilotFactorLeft65) (hc : c ∈ pilotFactorRight65) :
    (a,pilotMiddle65,c) ∈ interfaceCandidates65 ∧ HalfKeyResolved65 (a,pilotMiddle65,c) := by
  have factor := factorAppend_check65 pilotFactor_checked65 ha hc
  have fixed := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp factor).1).1).1).2
  have left := List.all_eq_true.mp pilotFactor_orientation65.1 a ha
  have right := List.all_eq_true.mp pilotFactor_orientation65.2 c hc
  have ordered : (factorPilot% checkPilotOrientation65) (a,pilotMiddle65,c) = true :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨beq_self_eq_true _,left⟩,right⟩
  exact ⟨(factorPilot% pilot_member_of_checks65) ordered fixed,
    (halfCert65_of_checkPilotAppend65 factor).elim halfKeyResolved65_of_cert⟩

/-- All pilot append pairs share one left and one right signature. -/
theorem pilotFactor_signature_size65 : pilotFactorLeftProfiles65.length = 1 ∧
    pilotFactorRightProfiles65.length = 1 := by
  decide +kernel

/-- The two peel decisions on a clipped half use disjoint flank pairs. -/
theorem factorPeels_prefix65 (a b c : List Role) (l m r : Nat) :
    let cut := (factorDecider% cutVector65) l m r
    peels65 (prefixGrid (gridOfKey65 (a,b,c)) cut) =
      (peelsLeft65 (prefixGrid (gridOfKey65 (blankWord65,b,c)) cut) ||
        peelsRight65 (prefixGrid (gridOfKey65 (a,b,blankWord65)) cut)) := by
  rfl

/-- A columnwise sufficient condition for append support. The top-band batch
    uses the weaker group condition to allow its middle cell to hang from the right. -/
theorem appendableDelta_of_column_support65 {pref target : Skeleton sixFive} (prefixed : ColumnPrefix pref target)
    (support : ∀ p, deltaRaw pref target p ≠ .empty →
      p.z = 0 ∨ Grid.raw .empty target {p with z := p.z - 1} ≠ .empty) :
    AppendableDelta pref target := by
  refine ⟨prefixed,columnPrefix_delta_crystal_free prefixed,fun g member => ?_⟩
  obtain ⟨p,occupied,eq⟩ := components_seed _ _ member
  exact ⟨p,eq.symm ▸ component_contains_seed _ _ occupied,support p ((occupied_iff _ _ _).mp occupied).2⟩

/-- Arbitrary crystal-preserving column heights with a peelable prefix and a supported
    delta give a certificate for the existing decider. Both stability hypotheses
    can be proved using the compressed column summaries. -/
theorem factorAppend_resolved_of_delta65 (key : HalfKey65) (l m r : Nat)
    (bounds : l < 6 ∧ m < 6 ∧ r < 6)
    (left : let cut := (factorDecider% cutVector65) l m r
      peelsLeft65 (prefixGrid (gridOfKey65 (blankWord65,key.2.1,key.2.2)) cut) = true ∨
      peelsRight65 (prefixGrid (gridOfKey65 (key.1,key.2.1,blankWord65)) cut) = true)
    (rules : A (gridOfKey65 key)) (stable : Stable (gridOfKey65 key))
    (prepared : let h := gridOfKey65 key
      let cut := (factorDecider% cutVector65) l m r
      let pref := prefixGrid h cut
      A pref ∧ Stable pref ∧ NonemptyGrid spatial pref ∧ pref ≠ h ∧
        (∀ q, crystalCut h q ≤ cut q) ∧ AppendableDelta pref h) : HalfKeyResolved65 key := by
  let h := gridOfKey65 key
  let cut := (factorDecider% cutVector65) l m r
  let pref := prefixGrid h cut
  let blank := (factorDecider% ordinaryPillar65) 0
  obtain ⟨prefA,steady,live,distinct,crystals,delta⟩ := prepared
  have clip : (factorDecider% prefixHeightsCheck65) h cut = true := by
    apply List.all_eq_true.mpr
    intro q _
    have ⟨hl,hm,hr⟩ := bounds
    have fits : cut q ≤ 5 := by
      rcases (factorDecider% halfColumns65) q with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Nat.le_of_lt_succ hl
      · exact Nat.le_of_lt_succ hm
      · exact Nat.le_of_lt_succ hr
      all_goals exact Nat.zero_le 5
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true fits,decide_eq_true (crystals q)⟩
  have peel : peels65 pref = true := by
    obtain ⟨a,b,c⟩ := key
    exact Bool.or_eq_true_iff.mpr left
  have difference : (!sameGrid pref h) = true := by
    cases eq : sameGrid pref h
    · rfl
    · exact (distinct ((sameGrid_iff _ _).mp eq)).elim
  have base : (factorBridge% checkBaseHint65) pref .peel = true :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨(hasMaterial_iff _).mpr live,((factorDecider% halfRules65_iff) _).mpr prefA⟩,
      ((factorDecider% halfStable65_iff) _).mpr steady⟩,peel⟩
  have targetScaffold : scaffold65 h blank blank = h := by
    funext z q
    rcases (factorDecider% halfColumns65) q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have prefixScaffold : scaffold65 pref blank blank = pref := by
    funext z q
    rcases (factorDecider% halfColumns65) q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have scaffoldCut : (factorDecider% scaffoldCuts65) cut 0 0 = cut := by
    funext q
    rcases (factorDecider% halfColumns65) q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have finish : (factorDecider% appendFinish65) h cut 0 0 0 0 = true := by
    have support := (additionsSupported_iff delta.1).mpr delta
    change (0 ≤ 0 && 0 ≤ 0 && (factorDecider% prefixHeightsCheck65) (scaffold65 h blank blank)
      ((factorDecider% scaffoldCuts65) cut 0 0) && additionsSupported (scaffold65 pref blank blank)
      (scaffold65 h blank blank)) = true
    rw [targetScaffold,prefixScaffold,scaffoldCut,clip,support]
    rfl
  have before : (factorDecider% halfStable65) (scaffold65 pref blank blank) = true := by
    rw [prefixScaffold]
    exact ((factorDecider% halfStable65_iff) _).mpr steady
  have valid : checkHalfConstructHint65 h (.append l m r 0 0 0 0 (.base .peel)) = true := by
    have ⟨hl,hm,hr⟩ := bounds
    have indices : ([l,m,r,0,0,0,0].all fun n => n < 6) = true := by simp [hl,hm,hr]
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨((factorDecider% halfRules65_iff) _).mpr rules,((factorDecider% halfStable65_iff) _).mpr stable⟩,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨indices,clip⟩,
          Bool.and_eq_true_iff.mpr ⟨(hasMaterial_iff _).mpr live,difference⟩⟩,before⟩,base⟩,finish⟩⟩
  exact halfKeyResolved65_of_cert (.construct _ valid)

theorem pilotFastForbidden65_false (a c : List Role) : fastForbidden65 a pilotMiddle65 c = false := by
  cases result : fastForbidden65 a pilotMiddle65 c
  · rfl
  · rcases (fastForbidden65_iff a pilotMiddle65 c).mp result with hit | hit
    all_goals have impossible : (Role.empty : Role) = .N := hit.low
    all_goals contradiction

private def forbiddenPilotMiddle65 : List Role := [.empty,.N,.empty,.empty,.C]

private def forbiddenLeftReady65 (a : List Role) : Bool :=
  let x := gridOfKey65 (a,forbiddenPilotMiddle65,blankWord65)
  decide ((x 1 0 = .N ∨ x 1 0 = .C) ∧ (x 1 0 = .N → x 0 0 ≠ .empty) ∧
    ¬ (x 4 0 = .N ∨ x 4 0 = .C) ∧ (x 1 0 = .C ∨ x 2 0 = .C))

private def forbiddenRightReady65 (c : List Role) : Bool :=
  let x := gridOfKey65 (blankWord65,forbiddenPilotMiddle65,c)
  decide (x 1 2 = .P ∧ (x 4 2 = .C ∧ ∀ z : Fin 5, z.val < 4 → x z 2 ≠ .empty) ∧
    (x 2 2 = .N ∨ x 2 2 = .C) ∧ (x 3 2 = .N ∨ x 3 2 = .C))

/-- The upper-row obstruction for this middle word is checked separately on each flank. -/
theorem fastForbidden65_of_flanks {a c : List Role}
    (left : forbiddenLeftReady65 a = true) (right : forbiddenRightReady65 c = true) :
    fastForbidden65 a forbiddenPilotMiddle65 c = true := by
  obtain ⟨low,foot,clear,crystal⟩ := of_decide_eq_true left
  obtain ⟨pin,packed,two,three⟩ := of_decide_eq_true right
  refine (fastForbidden65_iff _ _ _).mpr (.inl ⟨by decide,rfl,rfl,low,foot,pin,?_⟩)
  exact .inr (.inr ⟨rfl,rfl,rfl,clear,packed,two,three,crystal⟩)

def forbiddenFactorLeft65 : List (List Role) := factWords65
  ["NNC..", "NNCN.", "NNCNP", "NNCP.", "NNCPP", "NNCC.", "NNCCP", "NC...", "NCN..",
   "NCNN.", "NCNNP", "NCNP.", "NCNPP", "NCNC.", "NCNCP", "NCP..", "NCPN.", "NCPNP",
   "NCPP.", "NCPPP", "NCC..", "NCCN.", "NCCNP", "NCCP.", "NCCPP", "NCCC.", "NCCCP",
   "PNC..", "PNCN.", "PNCNP", "PNCP.", "PNCPP", "PNCC.", "PNCCP", "PC...", "PCN..",
   "PCNN.", "PCNNP", "PCNP.", "PCNPP", "PCNC.", "PCNCP", "PCP..", "PCPN.", "PCPNP",
   "PCPP.", "PCPPP", "PCC..", "PCCN.", "PCCNP", "PCCP.", "PCCPP", "PCCC.", "PCCCP",
   "CNC..", "CNCN.", "CNCNP", "CNCP.", "CNCPP", "CNCC.", "CNCCP", "CC...", "CCN..",
   "CCNN.", "CCNNP", "CCNP.", "CCNPP", "CCNC.", "CCNCP", "CCP..", "CCPN.", "CCPNP",
   "CCPP.", "CCPPP", "CCC..", "CCCN.", "CCCNP", "CCCP.", "CCCPP", "CCCC.", "CCCCP"]

def forbiddenFactorRight65 : List (List Role) := factWords65 ["PPNNC", "PPNCC", "PPCNC", "PPCCC"]

private theorem forbiddenFactor_checked65 :
    forbiddenFactorLeft65.all forbiddenLeftReady65 = true ∧
    forbiddenFactorRight65.all forbiddenRightReady65 = true := by
  decide +kernel

theorem forbiddenFactor_size65 : forbiddenFactorLeft65.length = 81 ∧ forbiddenFactorRight65.length = 4 ∧
    forbiddenFactorLeft65.Nodup ∧ forbiddenFactorRight65.Nodup := by
  decide +kernel

theorem forbiddenFactor_resolved65 {a c : List Role}
    (ha : a ∈ forbiddenFactorLeft65) (hc : c ∈ forbiddenFactorRight65) :
    HalfKeyResolved65 (a,forbiddenPilotMiddle65,c) :=
  fastForbidden65_sound (fastForbidden65_of_flanks
    (List.all_eq_true.mp forbiddenFactor_checked65.1 a ha) (List.all_eq_true.mp forbiddenFactor_checked65.2 c hc))

end TMAM
