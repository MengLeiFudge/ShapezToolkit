import TMAM.SixFiveFactorAppend

namespace TMAM

local macro "batchFactor%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.SixFiveFactorAppend 0 |>.str "TMAM" |>.str name.getId.toString)
local macro "batchCount%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.SixFiveCandidateCount 0 |>.str "TMAM" |>.str name.getId.toString)
local macro "batchEquiv%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.SixFiveCandidateEquiv 0 |>.str "TMAM" |>.str name.getId.toString)

local macro "batchUnfold" mod:ident n:ident : tactic => do
  let id := Lean.mkIdent (Lean.Name.num (Lean.Name.str `_private.TMAM mod.getId.toString) 0 |>.str "TMAM" |>.str n.getId.toString)
  `(tactic| unfold $id)

local macro "batchDecider%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.SixFiveHalfDecider 0 |>.str "TMAM" |>.str name.getId.toString)
local macro "batchPilot%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.SixFiveCertPilot 0 |>.str "TMAM" |>.str name.getId.toString)

private abbrev batchWord := (batchCount% word65)
private abbrev batchTrim := (batchPilot% trimWord65)
private abbrev batchCuts := (batchPilot% pilotCuts65)
private abbrev batchBlank := (batchFactor% blankWord65)

private theorem batchLevels (z : Fin 5) : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 :=
  (by decide : ∀ z : Fin 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4) z

private theorem batchFiveWord (w : List Role) (len : w.length = 5) :
    ∃ a b c d e, w = [a,b,c,d,e] := by
  match w with
  | [a,b,c,d,e] => exact ⟨a,b,c,d,e,rfl⟩
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp at len

private theorem batchWord_roundtrip (w : List Role) (len : w.length = 5) :
    (List.finRange 5).map (batchWord w) = w := by
  obtain ⟨a,b,c,d,e,rfl⟩ := batchFiveWord w len
  rfl

private theorem batchWord_trim (w : List Role) (len : w.length = 5) (z : Fin 5) :
    (if z.val < 4 then batchWord w z else .empty) = batchWord (batchTrim w) z := by
  obtain ⟨a,b,c,d,e,rfl⟩ := batchFiveWord w len
  rcases batchLevels z with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem batchWord_rules {a m r : List Role} (words : (batchPilot% wordsAdmissible65) (a,m,r) = true) :
    (batchDecider% halfRules65) (gridOfKey65 (a,m,r)) = true := by
  have ⟨am,hr⟩ := Bool.and_eq_true_iff.mp words
  have ⟨ha,hm⟩ := Bool.and_eq_true_iff.mp am
  have rule (w : List Role) (hw : admissibleCol65 w = true) :
      admissible ((List.finRange 5).map (batchWord w)) = true := by
    obtain ⟨len,ok⟩ := (admissibleCol65_iff w).mp hw
    exact (congrArg admissible (batchWord_roundtrip w len)).trans ok
  apply List.all_eq_true.mpr
  intro q _
  rcases (batchDecider% halfColumns65) q with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rule a ha
  · exact rule m hm
  · exact rule r hr
  all_goals exact (by decide : admissible [.empty,.empty,.empty,.empty,.empty] = true)

-- In a top strip, admissibility is a word test and only row four can clip a crystal.
private def batchWords (a m r : List Role) : Bool :=
  (batchFactor% appendWords65) (a,m,r) && batchWord m 4 != .C && batchWord r 4 != .C

private theorem batchWords_side {a m r : List Role} (hit : batchWords a m r = true) :
    checkAppendSide65 (a,m,r) = true := by
  obtain ⟨low,noR⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨both,noM⟩ := Bool.and_eq_true_iff.mp low
  obtain ⟨top,trimmed⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨amp,hr⟩ := Bool.and_eq_true_iff.mp top
  have hm := (Bool.and_eq_true_iff.mp amp).2
  let h := gridOfKey65 (a,m,r)
  let pref := gridOfKey65 (a,batchTrim m,batchTrim r)
  have prefixEq : prefixGrid h batchCuts = pref := by
    funext z q
    rcases (batchDecider% halfColumns65) q with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ite_eq_left z.isLt
    · exact batchWord_trim m ((admissibleCol65_iff m).mp hm).1 z
    · exact batchWord_trim r ((admissibleCol65_iff r).mp hr).1 z
    all_goals rfl
  have clipped : (batchDecider% prefixHeightsCheck65) h batchCuts = true := by
    apply List.all_eq_true.mpr
    intro q _
    have short (z : Fin 5) (hne : z ≠ 4) : z.val < 4 := by
      have hlt := z.isLt
      by_cases h : z.val < 4
      · exact h
      · exact (hne (Fin.ext (by omega))).elim
    have bound : batchCuts q ≤ 5 := by
      rcases (batchDecider% halfColumns65) q with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true bound,decide_eq_true ((crystalCut_le_iff h q _).mpr ?_)⟩
    intro z c
    rcases (batchDecider% halfColumns65) q with rfl | rfl | rfl | rfl | rfl | rfl
    · exact z.isLt
    · exact short z fun e => (bne_iff_ne.mp noM) (e ▸ c)
    · exact short z fun e => (bne_iff_ne.mp noR) (e ▸ c)
    all_goals contradiction
  have prefRules : (batchDecider% halfRules65) (prefixGrid h batchCuts) = true := by
    rw [prefixEq]
    exact batchWord_rules trimmed
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨both,batchWord_rules top⟩,prefRules⟩,clipped⟩,
    (sameGrid_iff _ _).mpr prefixEq⟩

private def batchLeftReady (a m : List Role) : Bool :=
  let pref := prefixGrid (gridOfKey65 (a,m,batchBlank)) batchCuts
  batchWords a m batchBlank && hasMaterial pref && peelsRight65 pref


private def batchAppendMiddle (m : List Role) : Bool :=
  batchWord m 4 == .N && ((batchCount% gaps65) m).getLast? == some 4

private def batchLeftAppend (a m : List Role) : Option AppendSignature65 :=
  if batchAppendMiddle m then
    if batchLeftReady a m then leftAppendSignature65 a m else none
  else none

private def batchRightAppend (m r : List Role) : Option AppendSignature65 :=
  if batchAppendMiddle m && batchWord r 4 == .N && batchWord r 3 != .empty && batchWords batchBlank m r then
    rightAppendSignature65 m r
  else none

private def batchAppendPair (m : List Role) (l r : Option AppendSignature65) : Bool :=
  l.any fun a => r.any fun c => (batchFactor% checkAppendContacts65) m [a] [c]

/-- A row-four strip passes the factorized append certificate on its two flanks. -/
def batchTopAppend65 (k : HalfKey65) : Bool :=
  batchAppendPair k.2.1 (batchLeftAppend k.1 k.2.1) (batchRightAppend k.2.1 k.2.2)

/-- The flank checks and their contact check are sufficient for the append certificate. -/
theorem batchTopAppend65_resolved (k : HalfKey65) (hit : batchTopAppend65 k = true) : HalfKeyResolved65 k := by
  obtain ⟨a,m,r⟩ := k
  change (batchLeftAppend a m).any (fun l => (batchRightAppend m r).any
    fun c => (batchFactor% checkAppendContacts65) m [l] [c]) = true at hit
  obtain ⟨l,hleft,rest⟩ := (batchFactor% checkedOption65) hit
  obtain ⟨c,hright,contacts⟩ := (batchFactor% checkedOption65) rest
  have left : (batchFactor% appendLeftReady65) a m [l] = true := by
    unfold batchLeftAppend at hleft
    split at hleft
    · split at hleft
      · rename_i ready
        have ⟨ready,peel⟩ := Bool.and_eq_true_iff.mp ready
        have ⟨words,live⟩ := Bool.and_eq_true_iff.mp ready
        batchUnfold SixFiveFactorAppend appendLeftReady65
        change (checkAppendSide65 (a,m,batchBlank) && hasMaterial (prefixGrid (gridOfKey65 (a,m,batchBlank)) batchCuts) &&
          peelsRight65 (prefixGrid (gridOfKey65 (a,m,batchBlank)) batchCuts) &&
          (leftAppendSignature65 a m).any [l].contains) = true
        simp only [batchWords_side words,live,peel,hleft,Option.any_some,List.contains_cons,beq_self_eq_true,
          Bool.true_or,Bool.true_and]
      · contradiction
    · contradiction
  have right : (batchFactor% appendRightReady65) m r [c] = true := by
    unfold batchRightAppend at hright
    split at hright
    · rename_i ready
      have ⟨pre,words⟩ := Bool.and_eq_true_iff.mp ready
      have ⟨pre,foot⟩ := Bool.and_eq_true_iff.mp pre
      have ⟨mid,top⟩ := Bool.and_eq_true_iff.mp pre
      have midTop := (Bool.and_eq_true_iff.mp mid).1
      batchUnfold SixFiveFactorAppend appendRightReady65
      have band : (batchPilot% checkPilotBand65) (gridOfKey65 (batchBlank,m,r)) = true :=
        Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨midTop,top⟩,foot⟩
      change (checkAppendSide65 (batchBlank,m,r) && (batchPilot% checkPilotBand65) (gridOfKey65 (batchBlank,m,r)) &&
        (rightAppendSignature65 m r).any [c].contains) = true
      simp only [batchWords_side words,band,hright,Option.any_some,List.contains_cons,beq_self_eq_true,
        Bool.true_or,Bool.true_and]
    · contradiction
  apply factorAppend_resolved65 (left := [a]) (right := [r]) (leftProfiles := [l]) (rightProfiles := [c])
  · simpa only [checkFactorAppend65,List.all_cons,List.all_nil,Bool.and_true,left,right,Bool.true_and] using contacts
  · simp
  · simp

/-- The row-four append and the three forbidden windows, with the latter tested in both orders. -/
def batchAppendOrForbidden65 (k : HalfKey65) : Bool :=
  batchTopAppend65 k || fastForbidden65 k.1 k.2.1 k.2.2

/-- Soundness holds independently of the candidate-domain check. -/
theorem batchAppendOrForbidden65_resolved (k : HalfKey65) (hit : batchAppendOrForbidden65 k = true) :
    HalfKeyResolved65 k := by
  rcases Bool.or_eq_true_iff.mp hit with append | forbidden
  · exact batchTopAppend65_resolved k append
  · obtain ⟨a,m,r⟩ := k
    exact fastForbidden65_sound forbidden

/-- Record exactly the flank tests used in any of the forbidden rows. -/
private structure ForbiddenSide where
  low : Bool
  foot : Bool
  pin : Bool
  two : Bool
  three : Bool
  four : Bool
  crystal : Bool
  packThree : Bool
  packFour : Bool
  deriving BEq, ReflBEq, LawfulBEq

private def forbiddenSide (w : Fin 5 → Role) : ForbiddenSide :=
  ⟨decide (w 1 = .N ∨ w 1 = .C), decide (w 1 = .N → w 0 ≠ .empty), decide (w 1 = .P),
   decide (w 2 = .N ∨ w 2 = .C), decide (w 3 = .N ∨ w 3 = .C), decide (w 4 = .N ∨ w 4 = .C),
   decide (w 1 = .C ∨ w 2 = .C),
   decide (w 3 = .C ∧ ∀ z : Fin 5, z.val < 3 → w z ≠ .empty),
   decide (w 4 = .C ∧ ∀ z : Fin 5, z.val < 4 → w z ≠ .empty)⟩

private def forbiddenOrder (w : Fin 5 → Role) (l r : ForbiddenSide) : Bool :=
  decide (w 0 = .empty) && decide (w 1 = .N) && l.low && l.foot && r.pin &&
    ((decide (w 2 = .empty) && decide (w 3 = .C) && !l.three &&
      (!decide (w 4 = .C) || !l.four) &&
      (r.packThree || (decide (w 4 = .C) && r.packFour)) && (l.crystal || r.two)) ||
     (decide (w 2 = .N) && decide (w 3 = .empty) && decide (w 4 = .C) && !l.four &&
      r.packFour && r.three && (l.crystal || r.two)) ||
     (decide (w 2 = .empty) && decide (w 3 = .empty) && decide (w 4 = .C) && !l.four &&
      r.packFour && r.two && r.three && l.crystal))


private def forbiddenPair (m : List Role) (l r : ForbiddenSide) : Bool :=
  forbiddenOrder (batchWord m) l r || forbiddenOrder (batchWord m) r l

private theorem batchNegOr {p q : Prop} [Decidable p] : (¬p ∨ q) ↔ (p → q) := by
  constructor
  · intro h hp
    exact h.resolve_left (fun hn => hn hp)
  · intro h
    by_cases hp : p
    · exact .inr (h hp)
    · exact .inl hp

private theorem forbiddenOrder_eq (x : Skeleton sixFive) (l r : Fin 6) :
    forbiddenOrder (fun z => x z 1) (forbiddenSide fun z => x z l) (forbiddenSide fun z => x z r) =
    (batchFactor% forbiddenRowsTest65) x l r := by
  apply Bool.eq_iff_iff.mpr
  batchUnfold SixFiveFactorAppend forbiddenRowsTest65
  simp only [forbiddenOrder,forbiddenSide,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_true_eq,decide_eq_false_iff_not,and_assoc,or_assoc,batchNegOr]

private theorem forbiddenPair_eq (a m r : List Role) :
    forbiddenPair m (forbiddenSide (batchWord a)) (forbiddenSide (batchWord r)) = fastForbidden65 a m r := by
  exact congr (congrArg (· || ·) (forbiddenOrder_eq (gridOfKey65 (a,m,r)) 0 2))
    (forbiddenOrder_eq (gridOfKey65 (a,m,r)) 2 0)

private def forbiddenMiddle (m : List Role) : Bool :=
  let w := batchWord m
  decide (w 0 = .empty) && decide (w 1 = .N) &&
    (decide (w 3 = .C) || decide (w 4 = .C))

private theorem forbiddenOrder_off (m : List Role) (l r : ForbiddenSide) (off : forbiddenMiddle m = false) :
    forbiddenOrder (batchWord m) l r = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  have mid : forbiddenMiddle m = true := by
    simp only [forbiddenOrder,Bool.and_eq_true,Bool.or_eq_true] at hit
    simp only [forbiddenMiddle,Bool.and_eq_true,Bool.or_eq_true]
    grind
  exact Bool.noConfusion (mid.symm.trans off)

private def forbiddenView (m w : List Role) : ForbiddenSide :=
  if forbiddenMiddle m then forbiddenSide (batchWord w) else
    ⟨false,false,false,false,false,false,false,false,false⟩

private theorem forbiddenView_pair (a m r : List Role) :
    forbiddenPair m (forbiddenView m a) (forbiddenView m r) = fastForbidden65 a m r := by
  rw [← forbiddenPair_eq]
  cases off : forbiddenMiddle m with
  | false => simp [forbiddenPair,forbiddenOrder_off _ _ _ off]
  | true => simp [forbiddenView,off]

private structure BatchSide where
  contacts : (batchCount% Interface65)
  append : Option AppendSignature65
  forbidden : ForbiddenSide
  deriving BEq, ReflBEq, LawfulBEq

private abbrev BatchMiddle := (batchEquiv% Profile65)

private def batchLeft (m : List Role) (p : BatchMiddle) (w : List Role) : Option BatchSide := do
  let link ← (batchEquiv% flankProfile65) p.1 p.2.1 p.2.2.1 w
  pure ⟨link,batchLeftAppend w m,forbiddenView m w⟩

private def batchRight (m : List Role) (p : BatchMiddle) (w : List Role) : Option BatchSide := do
  let link ← (batchEquiv% flankProfile65) p.2.1 p.1 p.2.2.1 w
  pure ⟨link,batchRightAppend m w,forbiddenView m w⟩

private inductive BatchMode where
  | append | forbidden | union

private def BatchMode.select (mode : BatchMode) (append forbidden : Bool) : Bool :=
  match mode with
  | .append => append
  | .forbidden => forbidden
  | .union => append || forbidden

private def batchTest (mode : BatchMode) (m : List Role) (p : BatchMiddle) (l r : BatchSide) : Bool :=
  mode.select (batchAppendPair m l.append r.append) (forbiddenPair m l.forbidden r.forbidden) &&
    (batchCount% checkInterface65) (l.contacts ++ p.2.2.2 ++ r.contacts)

private theorem batchTest_eq (mode : BatchMode) (m : List Role) (p : BatchMiddle) (l r : List Role) :
    ((batchLeft m p l).any fun a => (batchRight m p r).any (batchTest mode m p a)) =
    ((batchEquiv% acceptsProfiles65) p l r &&
      mode.select (batchTopAppend65 (l,m,r)) (fastForbidden65 l m r)) := by
  obtain ⟨a,b,solid,middle⟩ := p
  batchUnfold SixFiveCandidateEquiv acceptsProfiles65
  cases hl : (batchEquiv% flankProfile65) a b solid l <;>
    cases hr : (batchEquiv% flankProfile65) b a solid r <;>
    simp [batchLeft,batchRight,hl,hr,batchTest,batchTopAppend65,forbiddenView_pair,Bool.and_comm]

private def batchWeights {α β : Type} [BEq β] (words : List α) (view : α → Option β) : List (β × Nat) :=
  (words.filterMap view).foldr (batchCount% addWeight65) []

-- Counting the weighted signatures is equivalent to counting the original words.
private theorem batchWeights_sum {α β : Type} [BEq β] [LawfulBEq β]
    (words : List α) (view : α → Option β) (score : β → Nat) :
    ((batchWeights words view).map fun (a,n) => n * score a).sum =
      (words.map fun w => ((view w).map score).getD 0).sum := by
  rw [batchWeights,(batchEquiv% foldWeights_sum),(batchEquiv% sum_filterMap_map)]

private def batchScore (mode : BatchMode) (m : List Role) (p : BatchMiddle)
    (ls rs : List (BatchSide × Nat)) : Nat :=
  (ls.map fun (a,n) => n * (rs.map fun (b,s) => s * (if batchTest mode m p a b then 1 else 0)).sum).sum

private theorem batchScore_eq (mode : BatchMode) (m : List Role) (p : BatchMiddle) :
    batchScore mode m p (batchWeights admissibleColumns65 (batchLeft m p))
      (batchWeights admissibleColumns65 (batchRight m p)) =
    (admissibleColumns65.map fun l => (admissibleColumns65.filter fun r =>
      (batchEquiv% acceptsProfiles65) p l r &&
        mode.select (batchTopAppend65 (l,m,r)) (fastForbidden65 l m r)).length).sum := by
  unfold batchScore
  rw [batchWeights_sum admissibleColumns65 (batchLeft m p)
    (fun a => ((batchWeights admissibleColumns65 (batchRight m p)).map fun (b,s) =>
      s * (if batchTest mode m p a b then 1 else 0)).sum)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro l _
  rw [(batchEquiv% length_filter_sum)]
  simp only [← batchTest_eq]
  cases hl : batchLeft m p l with
  | none =>
    simp only [Option.map_none,Option.getD_none,Option.any_none,Bool.false_eq_true, ↓reduceIte]
    induction admissibleColumns65 with
    | nil => rfl
    | cons _ _ ih => simpa using ih
  | some a =>
    simp only [Option.map_some,Option.getD_some,Option.any_some]
    rw [batchWeights_sum admissibleColumns65 (batchRight m p)
      (fun b => if batchTest mode m p a b then 1 else 0)]
    apply congrArg List.sum
    apply List.map_congr_left
    intro r _
    cases hr : batchRight m p r <;> rfl

private def batchModeTest (mode : BatchMode) (key : HalfKey65) : Bool :=
  mode.select (batchTopAppend65 key) (fastForbidden65 key.1 key.2.1 key.2.2)

private theorem batchMode_off (mode : BatchMode) (l m r : List Role)
    (noAppend : batchAppendMiddle m = false) (noForbidden : forbiddenMiddle m = false) :
    batchModeTest mode (l,m,r) = false := by
  have app : batchTopAppend65 (l,m,r) = false := by
    simp [batchTopAppend65,batchAppendPair,batchLeftAppend,noAppend]
  have forb : fastForbidden65 l m r = false := by
    rw [← forbiddenPair_eq]
    simp [forbiddenPair,forbiddenOrder_off _ _ _ noForbidden]
  cases mode <;> simp [batchModeTest,BatchMode.select,app,forb]

private theorem filterFamily_length (mode : BatchMode) (m : List Role) (p : BatchMiddle) :
    ((admissibleColumns65.flatMap fun l =>
      (admissibleColumns65.filter ((batchEquiv% acceptsProfiles65) p l)).map fun r => (l,m,r)).filter
        (batchModeTest mode)).length =
    (admissibleColumns65.map fun l => (admissibleColumns65.filter fun r =>
      (batchEquiv% acceptsProfiles65) p l r && batchModeTest mode (l,m,r)).length).sum := by
  simp only [List.filter_flatMap,List.length_flatMap,List.filter_map,List.length_map,List.filter_filter,
    Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro l _
  simp only [Bool.and_comm]

-- Force the bucket spines before pairing signatures so kernel reduction shares the flank scans.
private def batchWithBuckets (k : List (α × β) → γ) : List (α × β) → γ
  | [] => k []
  | (key,n) :: tail => batchWithBuckets (fun ready => k ((key,n) :: ready)) tail

private theorem batchWithBuckets_eq (k : List (α × β) → γ) (xs : List (α × β)) :
    batchWithBuckets k xs = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons entry tail ih => cases entry; exact ih _

private def batchFamilyCounts (m : List Role) : Nat × Nat × Nat :=
  if batchAppendMiddle m || forbiddenMiddle m then
    match (batchCount% middleProfile65) m with
    | none => (0,0,0)
    | some p =>
      batchWithBuckets (fun ls => batchWithBuckets (fun rs =>
        (batchScore .append m p ls rs,batchScore .forbidden m p ls rs,batchScore .union m p ls rs))
          (batchWeights admissibleColumns65 (batchRight m p)))
        (batchWeights admissibleColumns65 (batchLeft m p))
  else (0,0,0)

private def batchCounts : Nat × Nat × Nat :=
  (bidirectionalFailMiddle65.map batchFamilyCounts).foldr (fun (a,b,c) (x,y,z) => (a+x,b+y,c+z)) (0,0,0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem batchCounts_value : batchCounts = (21780,4576,26356) := by decide +kernel

private def BatchMode.project (mode : BatchMode) (n : Nat × Nat × Nat) : Nat :=
  match mode with
  | .append => n.1
  | .forbidden => n.2.1
  | .union => n.2.2

private theorem countProjection (mode : BatchMode) (ns : List (Nat × Nat × Nat)) :
    mode.project (ns.foldr (fun (a,b,c) (x,y,z) => (a+x,b+y,c+z)) (0,0,0)) =
    (ns.map mode.project).sum := by
  induction ns with
  | nil => cases mode <;> rfl
  | cons x xs ih =>
    simp only [List.foldr_cons,List.map_cons,List.sum_cons,← ih]
    cases mode <;> rfl

private theorem batchCounts_exact (mode : BatchMode) :
    (interfaceCandidates65.filter (batchModeTest mode)).length = mode.project batchCounts := by
  rw [batchCounts,countProjection]
  simp only [interfaceCandidates65,List.filter_flatMap,List.length_flatMap,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m _
  cases h : (batchCount% middleProfile65) m with
  | none => cases mode <;> simp [batchFamilyCounts,h,BatchMode.project]
  | some p =>
    by_cases enabled : (batchAppendMiddle m || forbiddenMiddle m) = true
    · simp only [filterFamily_length,batchFamilyCounts,enabled,ite_true,h,batchWithBuckets_eq]
      have eq := (batchScore_eq mode m p).symm
      cases mode <;> exact eq
    · have ⟨noAppend,noForbidden⟩ := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr enabled)
      have rejected : ((admissibleColumns65.flatMap fun l =>
        (admissibleColumns65.filter ((batchEquiv% acceptsProfiles65) p l)).map fun r => (l,m,r)).filter
          (batchModeTest mode)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro key member
        obtain ⟨l,_,hl⟩ := List.mem_flatMap.mp member
        obtain ⟨r,_,rfl⟩ := List.mem_map.mp hl
        simp [batchMode_off mode l m r noAppend noForbidden]
      rw [rejected,batchFamilyCounts,ite_eq_right enabled]
      cases mode <;> rfl

/-- The normalized domain contains exactly 21,780 checked row-four append keys. -/
theorem batchTopAppend65_count_eq_21780 :
    (interfaceCandidates65.filter batchTopAppend65).length = 21780 := by
  exact (batchCounts_exact .append).trans (congrArg (BatchMode.project .append) batchCounts_value)

/-- The normalized domain contains exactly 4,576 keys with a forbidden window. -/
theorem batchForbidden65_count_eq_4576 :
    (interfaceCandidates65.filter fun k => fastForbidden65 k.1 k.2.1 k.2.2).length = 4576 := by
  exact (batchCounts_exact .forbidden).trans (congrArg (BatchMode.project .forbidden) batchCounts_value)

/-- The combined predicate covers exactly 26,356 distinct normalized keys. -/
theorem batchAppendOrForbidden65_count_eq_26356 :
    (interfaceCandidates65.filter batchAppendOrForbidden65).length = 26356 := by
  exact (batchCounts_exact .union).trans (congrArg (BatchMode.project .union) batchCounts_value)

/-- A final coverage proof only needs certificates for keys that miss both tests. -/
theorem halfKeyCoverage65_of_batchAppendOrForbidden
    (remaining : ∀ k ∈ interfaceCandidates65,
      batchAppendOrForbidden65 k = false → HalfKeyResolved65 k) :
    HalfKeyCoverage65 := by
  intro k present
  cases hit : batchAppendOrForbidden65 k with
  | false => exact remaining k present hit
  | true => exact batchAppendOrForbidden65_resolved k hit

private theorem partition_count {α : Type} (test : α → Bool) (xs : List α) :
    (xs.filter test).length + (xs.filter fun x => !test x).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : test x <;> simp [h] <;> omega

/-- The certificate batches still needed for full coverage have 43,388 distinct keys. -/
theorem batchAppendOrForbidden65_remaining_eq_43388 :
    (interfaceCandidates65.filter fun k => !batchAppendOrForbidden65 k).length = 43388 := by
  have total := partition_count batchAppendOrForbidden65 interfaceCandidates65
  rw [batchAppendOrForbidden65_count_eq_26356,interfaceCandidates65_length] at total
  omega

end TMAM
