import TMAM.SixFiveThreePinClose
import TMAM.SixFiveSolver

namespace TMAM
noncomputable section
open scoped Classical

local macro "lastPin%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.SixFivePinReplay 0 |>.str "TMAM" |>.str n.getId.toString)
local macro "lastShift%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.SixFiveShift 0 |>.str "TMAM" |>.str n.getId.toString)
local macro "lastBound%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.SixFiveThreePinBound 0 |>.str "TMAM" |>.str n.getId.toString)
local macro "lastLift%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.SixFivePrelift 0 |>.str "TMAM" |>.str n.getId.toString)

private theorem lastRead (x : Skeleton sixFive) (z : Fin 5) (q : Fin 6) :
    Grid.raw .empty x ⟨z.val,q⟩ = x z q := dite_eq_left z.isLt

private theorem lastNoncrystal {x : Skeleton sixFive} {z : Fin 5} {q : Fin 6}
    (ordinary : x z q ≠ .C) : ¬ pinDeletes x ⟨z.val,q⟩ := by
  intro h
  exact ordinary ((lastRead x z q).symm.trans ((lastLift% prelift_deleted_role) h))

/-- This part of the second pin's input lies in the retained band but lands on an empty floor. -/
def SixFiveSecondFloorFall (second : Skeleton sixFive) (q : Fin 6) : Prop :=
  ((⟨0,q⟩ : Site 6),⟨3,q⟩) ∈ settlement (pinInput spatial second) 5 []

private theorem lastTailRules {r first second : Skeleton sixFive} (root : SixFiveRoot r)
    (before : StackAppend r first) (between : StackAppend (pin spatial first) second) : A first ∧ A second :=
  ⟨((lastShift% shiftTailRules) (.zero before) root.stableInv.2.1).1,
    ((lastShift% shiftTailRules) (.step (.zero before) between) root.stableInv.2.1).1⟩

private theorem lastRawFixed {r first second : Skeleton sixFive} (root : SixFiveRoot r)
    (before : StackAppend r first) (between : StackAppend (pin spatial first) second) :
    let a := pinInput spatial second
    (∀ p ∈ occupied a 5, p.z < 3 → p ∈ (stationaryGroups (adhesionGroups a 5)).flatten) ∧
      (∀ q, a ⟨3,q⟩ = .C → a ⟨2,q⟩ ≠ .empty) :=
  (lastBound% fixed_second_band65) (.step (.zero before) between) (lastTailRules root before between).2
    (pinInput spatial second) (fun _ _ => rfl)

private theorem lastNoLowerInput {r first second : Skeleton sixFive} (root : SixFiveRoot r)
    (before : StackAppend r first) (between : StackAppend (pin spatial first) second)
    {q : Fin 6} (fall : SixFiveSecondFloorFall second q) {z : Nat} (low : z < 3) :
    pinInput spatial second ⟨z,q⟩ = .empty := by
  apply Classical.byContradiction
  intro live
  let a := pinInput spatial second
  have stays := (lastShift% fixedAt_pair) ((lastRawFixed root before between).1 ⟨z,q⟩
    ((occupied_iff _ _ _).mpr ⟨by change z < 5; omega,live⟩) low)
  have order := settlement_ordered a 5 [] _ stays _ fall rfl low
  change z < 0 at order
  omega

/-- A retained-band floor arrival is a normal cell from row two in a column with both low cells empty. -/
theorem sixFive_secondFloorFall_source {r first second : Skeleton sixFive} (root : SixFiveRoot r)
    (before : StackAppend r first) (between : StackAppend (pin spatial first) second)
    {q : Fin 6} (fall : SixFiveSecondFloorFall second q) :
    second 0 q = .empty ∧ second 1 q = .empty ∧ second 2 q = .N := by
  have ground := lastNoLowerInput root before between fall (show 0 < 3 by decide)
  rw [(lastPin% replay_pinInput_floor)] at ground
  have hole : second 0 q = .empty := by
    split at ground
    · assumption
    · contradiction
  have noCrystal : second 1 q ≠ .C := fun c =>
    (lastLift% prelift_rowOne_foot) second (lastTailRules root before between).2 q ((lastRead second 1 q).trans c)
      ((lastRead second 0 q).trans hole)
  have one := lastNoLowerInput root before between fall (show 2 < 3 by decide)
  have kept1 := (lastLift% prelift_input_keeps) second 1 q (by decide) (lastNoncrystal noCrystal)
  have blankOne := (lastRead second 1 q).symm.trans (kept1.symm.trans one)
  let a := pinInput spatial second
  have live := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source a 5 fall)).2
  have notCrystal : a ⟨3,q⟩ ≠ .C := by
    intro crystal
    have same := congrArg Site.z (settlement_crystal_fixed a 5 [] fall crystal)
    contradiction
  have original : a ⟨3,q⟩ = second 2 q := by
    have step := (lastPin% replay_pinInput_lift) second 2 q (by decide)
    have same := step.trans (show _ = second 2 q from by
      split
      · rename_i deleted
        exact (live (step.trans (ite_eq_left deleted))).elim
      · exact lastRead second 2 q)
    exact same
  have notPin : second 2 q ≠ .P := by
    intro h
    let raw := Grid.raw .empty second
    have supported := ((admissible_iff_column_rules second).mp (lastTailRules root before between).2).1
    have p : (⟨2,q⟩ : Site 6) ∈ occupied raw 5 := (occupied_iff _ _ _).mpr
      ⟨show 2 < 5 by decide,fun e => Role.noConfusion (h.symm.trans ((lastRead second 2 q).symm.trans e))⟩
    have stop := List.all_eq_true.mp supported _ p
    change (raw ⟨2,q⟩ != .P || (2 : Nat) == 0 || raw ⟨1,q⟩ != .empty) = true at stop
    simp [show raw ⟨2,q⟩ = .P from (lastRead second 2 q).trans h,
      show raw ⟨1,q⟩ = .empty from (lastRead second 1 q).trans blankOne] at stop
  refine ⟨hole,blankOne,?_⟩
  cases h : second 2 q with
  | empty => exact (live (original.trans h)).elim
  | N => rfl
  | C => exact (notCrystal (original.trans h)).elim
  | P => exact (notPin h).elim

private theorem lastSrcN {second : Skeleton sixFive} {q : Fin 6} (normal : second 2 q = .N) :
    pinInput spatial second ⟨3,q⟩ = .N :=
  ((lastLift% prelift_input_keeps) second 2 q (by decide) (lastNoncrystal (fun h => Role.noConfusion (normal.symm.trans h)))).trans
    ((lastRead second 2 q).trans normal)

/-- A row-two normal still present when the column first acquires a floor cell must be its source. -/
theorem sixFive_secondFloorFall_iff {r first second third : Skeleton sixFive} (root : SixFiveRoot r)
    (before : StackAppend r first) (between : StackAppend (pin spatial first) second)
    (after : StackAppend (pin spatial second) third) (q : Fin 6) :
    SixFiveSecondFloorFall second q ↔
      second 0 q = .empty ∧ second 2 q = .N ∧ third 0 q ≠ .empty := by
  let a := pinInput spatial second
  have pref := stackAppend_columnPrefix (sixFive_pin_K_of_A second (lastTailRules root before between).2) after
  constructor
  · intro moved
    have data := sixFive_secondFloorFall_source root before between moved
    have pinN : Grid.raw .empty (pin spatial second) ⟨0,q⟩ = .N :=
      (collapse_read_origin sixFive a 5 moved (show 0 < 5 by decide)).2.trans (lastSrcN data.2.2)
    have keep := columnPrefix_keeps pref ⟨0,q⟩ (fun h => Role.noConfusion (pinN.symm.trans h))
    exact ⟨data.1,data.2.2,fun h => Role.noConfusion (pinN.symm.trans (keep.symm.trans ((lastRead third 0 q).trans h)))⟩
  · rintro ⟨gap,normal,arrives⟩
    have a3 : a ⟨3,q⟩ = .N :=
      ((lastLift% prelift_input_keeps) second 2 q (by decide) (lastNoncrystal (fun h => Role.noConfusion (normal.symm.trans h)))).trans
        ((lastRead second 2 q).trans normal)
    have live : (⟨3,q⟩ : Site 6) ∈ occupied a 5 :=
      (occupied_iff _ _ _).mpr ⟨show 3 < 5 by decide,fun h => Role.noConfusion (a3.symm.trans h)⟩
    obtain ⟨d,placed⟩ := settlement_noncrystal_origin a 5 [] live (fun h => Role.noConfusion (a3.symm.trans h))
      (fun _ h => (List.not_mem_nil h).elim)
    have fit : d.z < 5 := Nat.lt_of_le_of_lt (settlement_nonascending a 5 [] placed) (by decide : 3 < 5)
    have col : d.q = q := settlement_column a 5 [] placed
    have existsFloor : pin spatial second 0 q ≠ .empty := by
      obtain ⟨cut,_,reads,_⟩ := pref q
      have nonempty : pin spatial second ⟨d.z,fit⟩ q ≠ .empty := by
        rw [← col]
        have value := (lastRead (pin spatial second) ⟨d.z,fit⟩ d.q).symm.trans
          ((collapse_read_origin sixFive a 5 placed fit).2.trans a3)
        exact fun h => Role.noConfusion (value.symm.trans h)
      have inCut : d.z < cut := by
        by_cases h : d.z < cut
        · exact h
        · exact (nonempty ((reads _).trans (ite_eq_right h))).elim
      exact fun h => arrives ((ite_eq_left (show (0 : Fin 5).val < cut by change 0 < cut; omega)).symm.trans ((reads 0).symm.trans h))
    obtain ⟨s,source⟩ := (lastShift% shiftFloorOrigin65) a q existsFloor
    have sCol : q = s.q := settlement_column a 5 [] source
    have sLive := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source a 5 source)).2
    have sLow : 3 ≤ s.z := by
      by_cases h : s.z < 3
      · have fixed := (lastShift% fixedAt_pair) ((lastRawFixed root before between).1 s
          (settlement_preserves_occupied_source a 5 source) h)
        have row : 0 = s.z := congrArg Site.z (settlement_unique_destination a 5 [] source fixed)
        have eq : s = ⟨0,q⟩ := by cases s; exact Site.mk.injEq .. |>.mpr ⟨row.symm,sCol.symm⟩
        have floor : a ⟨0,q⟩ = .empty := ((lastPin% replay_pinInput_floor) second q).trans (ite_eq_left gap)
        exact (sLive (eq.symm ▸ floor)).elim
      · omega
    have sExact : s.z = 3 := by
      by_cases h : 3 < s.z
      · have order := settlement_ordered a 5 [] _ placed _ source sCol h
        change d.z < 0 at order
        omega
      · omega
    have eq : s = ⟨3,q⟩ := by cases s; exact Site.mk.injEq .. |>.mpr ⟨sExact,sCol.symm⟩
    change ((⟨0,q⟩ : Site 6),⟨3,q⟩) ∈ settlement a 5 []
    rwa [eq] at source

private theorem lastFloorKeeps {D T : Skeleton sixFive} (pref : ColumnPrefix D T) {q : Fin 6}
    (live : D 0 q ≠ .empty) : T 0 q ≠ .empty := by
  have raw : Grid.raw .empty D ⟨0,q⟩ ≠ .empty := fun h => live ((lastRead D 0 q).symm.trans h)
  have keep := columnPrefix_keeps pref ⟨0,q⟩ raw
  exact fun h => raw (keep.symm.trans ((lastRead T 0 q).trans h))

private theorem lastColumnFloor {x : Skeleton sixFive} {q : Fin 6}
    (needle : pinInput spatial x ⟨0,q⟩ = .P) : pin spatial x 0 q ≠ .empty := by
  let a := pinInput spatial x
  have present : (⟨0,q⟩ : Site 6) ∈ occupied a 5 :=
    (occupied_iff _ _ _).mpr ⟨show 0 < 5 by decide,fun h => Role.noConfusion (needle.symm.trans h)⟩
  have fixed := (lastShift% fixedAt_pair) ((lastShift% fixedAt_ground) present rfl)
  have value := (collapse_read_origin sixFive a 5 fixed (show 0 < 5 by decide)).2.trans needle
  exact fun h => Role.noConfusion (value.symm.trans ((lastRead _ 0 q).trans h))

private theorem lastCannotTouchCrystal {r first second : Skeleton sixFive} (root : SixFiveRoot r)
    (before : StackAppend r first) (between : StackAppend (pin spatial first) second)
    {p q : Fin 6} (fall : SixFiveSecondFloorFall second p) (near : ringAdjacent p q = true) :
    pinInput spatial second ⟨3,q⟩ ≠ .C := by
  intro c
  let a := pinInput spatial second
  have fixed := lastRawFixed root before between
  have base : (⟨2,q⟩ : Site 6) ∈ occupied a 5 :=
    (occupied_iff _ _ _).mpr ⟨show 2 < 5 by decide,fixed.2 q c⟩
  have crystal : (⟨3,q⟩ : Site 6) ∈ occupied a 5 :=
    (occupied_iff _ _ _).mpr ⟨show 3 < 5 by decide,fun h => Role.noConfusion (c.symm.trans h)⟩
  have stay := stationary_cell_above a 5 2 q (fixed.1 _ base (show 2 < 3 by decide)) crystal
  have n := lastSrcN (sixFive_secondFloorFall_source root before between fall).2.2
  have bonded : connected a ⟨3,p⟩ ⟨3,q⟩ = true := by
    change connected (pinInput spatial second) ⟨3,p⟩ ⟨3,q⟩ = true
    simp [connected,n,c,near]
  have held := (lastShift% fixedAt_pair) ((lastShift% fixedAt_neighbor) stay
    (settlement_preserves_occupied_source _ _ fall) bonded)
  have level := congrArg Site.z (settlement_unique_destination a 5 [] fall held)
  contradiction

/-- With two low deletions, the only retained-band cell that can require delayed floor feed is in column three. -/
theorem sixFive_secondFloorFall_column {r x first second third : Skeleton sixFive}
    (root : SixFiveRoot r) (trace : SixFiveThreeTrace r x first second third) (anchor : x 4 0 = .C)
    (early : SixFiveLowSlot first 1) (late : SixFiveLowSlot second 2) {q : Fin 6}
    (fall : SixFiveSecondFloorFall second q) : q = 3 := by
  obtain ⟨e,earlyHit⟩ := (sixFive_lowSlot_iff_row first 1 (by decide)).mp early
  obtain ⟨l,lateHit⟩ := (sixFive_lowSlot_iff_row second 2 (by decide)).mp late
  have a := (lastBound% threePinAnchor65) trace 0 anchor
  have rules := lastTailRules root trace.before trace.between
  have two : SixFiveTwoTrace r (pin spatial second) first second := ⟨trace.before,trace.between,.refl⟩
  have g := sixFive_twoTrace_double_slot_geometry two rules.1 a.2.2.2.2.1 earlyHit lateHit
  have pref := stackAppend_columnPrefix (sixFive_pin_K_of_A first rules.1) trace.between
  have skipE := lastFloorKeeps pref (lastColumnFloor g.earlyFoot)
  have skipL := lastFloorKeeps pref (lastColumnFloor g.tower.1)
  have skip0 : second 0 0 ≠ .empty := lastFloorKeeps pref (lastColumnFloor g.anchor.1)
  have skipQ : second 0 q = .empty := (sixFive_secondFloorFall_source root trace.before trace.between fall).1
  have p2 : pinInput spatial second ⟨3,0⟩ = .C := by
    obtain ⟨_,value,safe⟩ := pin_crystal_origin_unbroken second ⟨3,0⟩ (show 3 < 5 by decide)
      ((lastRead (pin spatial second) 3 0).trans a.2.2.2.2.1)
    exact ((lastLift% prelift_input_keeps) second 2 0 (by decide) (fun ⟨g,hg,hp⟩ => safe g hg hp)).trans value
  have near0 : ringAdjacent q 0 ≠ true := fun near => (lastCannotTouchCrystal root trace.before trace.between fall near) p2
  have all : ∀ q : Fin 6, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by decide
  rcases all q with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (skip0 skipQ).elim
  · exact (near0 (by decide)).elim
  · rcases g.columns with ⟨rfl,_⟩ | ⟨_,rfl⟩
    · exact (skipE skipQ).elim
    · exact (skipL skipQ).elim
  · rfl
  · rcases g.columns with ⟨_,rfl⟩ | ⟨rfl,_⟩
    · exact (skipL skipQ).elim
    · exact (skipE skipQ).elim
  · exact (near0 (by decide)).elim

private def lastFresh (second third : Skeleton sixFive) (q : Fin 6) : Prop :=
  second 0 q = .empty ∧ third 0 q ≠ .empty

private instance (second third : Skeleton sixFive) (q : Fin 6) : Decidable (lastFresh second third q) :=
  inferInstanceAs (Decidable (_ ∧ _))

private instance (second : Skeleton sixFive) (q : Fin 6) : Decidable (SixFiveSecondFloorFall second q) :=
  inferInstanceAs (Decidable (_ ∈ _))

private theorem lastFreshLow {r first second third : Skeleton sixFive} (root : SixFiveRoot r)
    (before : StackAppend r first) (between : StackAppend (pin spatial first) second)
    (after : StackAppend (pin spatial second) third) {q : Fin 6} (fresh : lastFresh second third q) :
    second 1 q = .empty ∧ (second 2 q = .empty ∨ SixFiveSecondFloorFall second q) := by
  let a := pinInput spatial second
  let raw := Grid.raw .empty second
  have rule := (lastTailRules root before between).2
  have floor : a ⟨0,q⟩ = .empty := ((lastPin% replay_pinInput_floor) second q).trans (ite_eq_left fresh.1)
  have one : a ⟨1,q⟩ = .empty := ((lastLift% prelift_input_keeps) second 0 q (by decide)
    (lastNoncrystal (fun h => Role.noConfusion (fresh.1.symm.trans h)))).trans ((lastRead _ 0 q).trans fresh.1)
  have two : a ⟨2,q⟩ = .empty := by
    apply Classical.byContradiction
    intro live
    have occ : (⟨2,q⟩ : Site 6) ∈ occupied a 5 := (occupied_iff _ _ _).mpr ⟨show 2 < 5 by decide,live⟩
    have stay := (lastShift% fixedAt_pair) ((lastRawFixed root before between).1 _ occ (show 2 < 3 by decide))
    have nonempty : pin spatial second 2 q ≠ .empty := fun h => live
      (((collapse_read_origin sixFive a 5 stay (show 2 < 5 by decide)).2).symm.trans ((lastRead _ 2 q).trans h))
    obtain ⟨cut,_,read,_⟩ := stackAppend_columnPrefix (sixFive_pin_K_of_A second rule) after q
    have keep : 2 < cut := by
      by_cases h : (2 : Nat) < cut
      · exact h
      · exact (nonempty ((read 2).trans (ite_eq_right h))).elim
    have occupiedGround : pin spatial second 0 q ≠ .empty := fun h => fresh.2
      ((ite_eq_left (show (0 : Fin 5).val < cut by change 0 < cut; omega)).symm.trans ((read 0).symm.trans h))
    obtain ⟨s,placed⟩ := (lastShift% shiftFloorOrigin65) a q occupiedGround
    have col : q = s.q := settlement_column a 5 [] placed
    have sLive := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source a 5 placed)).2
    have low : 2 ≤ s.z := by
      obtain ⟨row,k⟩ := s
      change q = k at col
      subst k
      cases row with
      | zero => exact (sLive floor).elim
      | succ row =>
        cases row with
        | zero => exact (sLive one).elim
        | succ row => exact Nat.le_add_left 2 row
    by_cases same : s.z = 2
    · have eq : s = ⟨2,q⟩ := by cases s; exact Site.mk.injEq .. |>.mpr ⟨same,col.symm⟩
      rw [eq] at placed
      have h := congrArg Site.z (settlement_unique_destination a 5 [] placed stay)
      contradiction
    · have h := settlement_ordered a 5 [] _ stay _ placed col (show 2 < s.z by omega)
      change 2 < 0 at h
      omega
  have c1 : second 1 q ≠ .C := fun h => (lastLift% prelift_rowOne_foot) second rule q ((lastRead _ 1 q).trans h)
    ((lastRead _ 0 q).trans fresh.1)
  have b1 := (lastRead second 1 q).symm.trans
    (((lastLift% prelift_input_keeps) second 1 q (by decide) (lastNoncrystal c1)).symm.trans two)
  refine ⟨b1,?_⟩
  cases h : second 2 q with
  | empty => exact .inl rfl
  | N => exact .inr ((sixFive_secondFloorFall_iff root before between after q).mpr ⟨fresh.1,h,fresh.2⟩)
  | P =>
    have supported := ((admissible_iff_column_rules second).mp rule).1
    have present : (⟨2,q⟩ : Site 6) ∈ occupied raw 5 := (occupied_iff _ _ _).mpr
      ⟨show 2 < 5 by decide,fun e => Role.noConfusion (h.symm.trans ((lastRead _ 2 q).symm.trans e))⟩
    have stop := List.all_eq_true.mp supported _ present
    change (raw ⟨2,q⟩ != .P || (2 : Nat) == 0 || raw ⟨1,q⟩ != .empty) = true at stop
    simp [show raw ⟨2,q⟩ = .P from (lastRead second 2 q).trans h,
      show raw ⟨1,q⟩ = .empty from (lastRead second 1 q).trans b1] at stop
  | C =>
    obtain ⟨z,lt,live,_⟩ := ((admissible_iff_column_rules second).mp rule).2.2.1
      2 (by decide) q ((lastRead _ 2 q).trans h) (by decide) ((lastRead _ 1 q).trans b1)
    have rows : z = 0 ∨ z = 1 := by omega
    rcases rows with rfl | rfl
    · exact (Role.noConfusion (live.symm.trans ((lastRead _ 0 q).trans fresh.1)))
    · exact (Role.noConfusion (live.symm.trans ((lastRead _ 1 q).trans b1)))

/-- Trim the retained-band cells that must instead be fed at the floor before the second pin. -/
def sixFive_prunedSecondReplayInput (second : Skeleton sixFive) : Skeleton sixFive := fun z q =>
  if z.val = 3 ∧ SixFiveSecondFloorFall second q then .empty else sixFive_raisedSecondReplayInput second z q

/-- Insert each newly occupied floor cell immediately before the actual second pin. -/
def sixFive_preparedSecondReplayInput (second third : Skeleton sixFive) : Skeleton sixFive := fun z q =>
  if z.val = 0 ∧ lastFresh second third q then third 0 q else sixFive_prunedSecondReplayInput second z q

private theorem lastPrunedEmptyColumn {r first second third : Skeleton sixFive} (root : SixFiveRoot r)
    (before : StackAppend r first) (between : StackAppend (pin spatial first) second)
    (after : StackAppend (pin spatial second) third) {q : Fin 6} (fresh : lastFresh second third q)
    (z : Fin 5) : sixFive_prunedSecondReplayInput second z q = .empty := by
  have ⟨one,two⟩ := lastFreshLow root before between after fresh
  have notCrystal : second 2 q ≠ .C := by
    rcases two with e | h
    · exact fun c => Role.noConfusion (c.symm.trans e)
    · exact fun c => Role.noConfusion (c.symm.trans (sixFive_secondFloorFall_source root before between h).2.2)
  have rows : ∀ z : Fin 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
  rcases rows z with rfl | rfl | rfl | rfl | rfl
  · change pinInput spatial second ⟨0,q⟩ = .empty
    exact ((lastPin% replay_pinInput_floor) second q).trans (ite_eq_left fresh.1)
  · exact fresh.1
  · exact one
  · rcases two with h | h
    · change (if (3 : Nat) = 3 ∧ SixFiveSecondFloorFall second q then .empty else second 2 q) = .empty
      rw [h]; split <;> rfl
    · exact ite_eq_left ⟨rfl,h⟩
  · change (if 4 ≤ (if pinDeletes second ⟨2,q⟩ then 4 else 0 : Nat) then Role.C else .empty) = .empty
    have safe : ¬ pinDeletes second ⟨2,q⟩ := lastNoncrystal notCrystal
    rw [ite_eq_right safe]
    rfl

/-- Once the one-pin prefix reaches the pruned input, every delayed ground cell is legal stack feed. -/
theorem sixFive_secondReplay_floor_append {r first second third : Skeleton sixFive} (root : SixFiveRoot r)
    (before : StackAppend r first) (between : StackAppend (pin spatial first) second)
    (after : StackAppend (pin spatial second) third) :
    AppendableDelta (sixFive_prunedSecondReplayInput second) (sixFive_preparedSecondReplayInput second third) := by
  let P := sixFive_prunedSecondReplayInput second
  let T := sixFive_preparedSecondReplayInput second third
  have freshNoCrystal (q : Fin 6) : third 0 q ≠ .C := fun h => by
    have count := tailForm_pin_le_crystal (.step (.step (.zero before) between) after) 0 q h
    contradiction
  have pref : ColumnPrefix P T := by
    intro q
    by_cases h : lastFresh second third q
    · have empty := lastPrunedEmptyColumn root before between after h
      refine ⟨0,by decide,fun z => (empty z).trans (ite_eq_right (Nat.not_lt_zero _)).symm,?_⟩
      intro z c
      change (if z.val = 0 ∧ lastFresh second third q then third 0 q else P z q) = .C at c
      split at c
      · exact (freshNoCrystal q c).elim
      · exact (Role.noConfusion ((empty z).symm.trans c))
    · refine ⟨5,by decide,fun z => ?_,fun z _ => z.isLt⟩
      rw [ite_eq_left z.isLt]
      exact (ite_eq_right (fun hit => h hit.2)).symm
  have reads (p : Site 6) (nz : p.z ≠ 0) : deltaRaw P T p = .empty := by
    have same : Grid.raw .empty T p = Grid.raw .empty P p := by
      by_cases fit : p.z < 5
      · rw [lastRead T ⟨p.z,fit⟩ p.q,lastRead P ⟨p.z,fit⟩ p.q]
        exact ite_eq_right (fun h => nz h.1)
      · simp only [Grid.raw,fit,dite_false]
    simp [deltaRaw,same]
  refine ⟨pref,columnPrefix_delta_crystal_free pref,?_⟩
  · intro g hg
    obtain ⟨p,mem⟩ := adhesionGroup_has_site _ _ hg
    have live := ((occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ hg mem)).2
    exact ⟨p,mem,.inl (Classical.byContradiction (fun no => live (reads p no)))⟩

private theorem lastSameRowOrigin {raw : Raw 6 Role} {p q d : Site 6}
    (placed : (d,p) ∈ settlement raw 5 []) (same : q.z = p.z) (live : q ∈ occupied raw 5)
    (edge : connected raw q p = true) (ordinary : raw p ≠ .C) (other : raw q ≠ .C) :
    (⟨d.z,q.q⟩,q) ∈ settlement raw 5 [] := by
  have present := settlement_preserves_occupied_source raw 5 placed
  by_cases fixed : p ∈ (stationaryGroups (adhesionGroups raw 5)).flatten
  · have eq := settlement_unique_destination raw 5 [] placed ((lastShift% fixedAt_pair) fixed)
    have dEq : (⟨d.z,q.q⟩ : Site 6) = q := by
      cases q
      exact Site.mk.injEq .. |>.mpr ⟨(congrArg Site.z eq).trans same.symm,rfl⟩
    rw [dEq]
    exact (lastShift% fixedAt_pair) ((lastShift% fixedAt_neighbor) fixed live edge)
  · have noFixed : ¬ q ∈ (stationaryGroups (adhesionGroups raw 5)).flatten := fun h => fixed
      ((lastShift% fixedAt_neighbor) h present ((connected_symmetric raw q p).symm.trans edge))
    obtain ⟨g,hg,hp⟩ := (lastShift% moving_row_has_block) raw 5 present fixed ordinary
    exact (lastShift% moving_row_common_dest) hg hp placed q ((lastShift% moving_row_neighbor) hg hp same live noFixed other edge)

private theorem lastFirstNormal (first : Skeleton sixFive) (q : Fin 6) (h : first 1 q = .N) :
    pinInput spatial first ⟨2,q⟩ = .N :=
  ((lastLift% prelift_input_keeps) first 1 q (by decide) (lastNoncrystal (fun e => Role.noConfusion (h.symm.trans e)))).trans
    ((lastRead first 1 q).trans h)

private theorem lastFirstOrigin {r first second : Skeleton sixFive} (root : SixFiveRoot r)
    (before : StackAppend r first) (between : StackAppend (pin spatial first) second)
    {q : Fin 6} (fall : SixFiveSecondFloorFall second q) (normal : first 1 q = .N) :
    ((⟨2,q⟩ : Site 6),⟨2,q⟩) ∈ settlement (pinInput spatial first) 5 [] := by
  let a := pinInput spatial first
  have n := lastFirstNormal first q normal
  have live : (⟨2,q⟩ : Site 6) ∈ occupied a 5 :=
    (occupied_iff _ _ _).mpr ⟨show 2 < 5 by decide,fun h => Role.noConfusion (n.symm.trans h)⟩
  obtain ⟨d,pair⟩ := settlement_noncrystal_origin a 5 [] live (fun h => Role.noConfusion (n.symm.trans h))
    (fun _ h => (List.not_mem_nil h).elim)
  have cap : d.z ≤ 2 := settlement_nonascending a 5 [] pair
  have col : d.q = q := settlement_column a 5 [] pair
  have fit : d.z < 5 := by omega
  have material := (collapse_read_origin sixFive a 5 pair fit).2.trans n
  have pref := stackAppend_columnPrefix (sixFive_pin_K_of_A first (lastTailRules root before between).1) between
  have same := columnPrefix_keeps pref d (fun h => Role.noConfusion (material.symm.trans h))
  have inSecond : second ⟨d.z,fit⟩ d.q = .N := (lastRead second ⟨d.z,fit⟩ d.q).symm.trans (same.trans material)
  have data := sixFive_secondFloorFall_source root before between fall
  have level : d.z = 2 := by
    have rows : d.z = 0 ∨ d.z = 1 ∨ d.z = 2 := by omega
    rcases rows with h | h | h
    · have eq : (⟨d.z,fit⟩ : Fin 5) = 0 := Fin.ext h
      rw [eq,col,data.1] at inSecond
      contradiction
    · have eq : (⟨d.z,fit⟩ : Fin 5) = 1 := Fin.ext h
      rw [eq,col,data.2.1] at inSecond
      contradiction
    · exact h
  have eq : d = ⟨2,q⟩ := by cases d; exact Site.mk.injEq .. |>.mpr ⟨level,col⟩
  change ((⟨2,q⟩ : Site 6),⟨2,q⟩) ∈ settlement a 5 []
  rwa [eq] at pair

private theorem lastSecondFallNeighbor {second : Skeleton sixFive} {p q : Fin 6}
    (fall : SixFiveSecondFloorFall second p) (source : second 2 p = .N) (near : ringAdjacent p q = true)
    (normal : second 2 q = .N) : SixFiveSecondFloorFall second q := by
  let a := pinInput spatial second
  have nP := lastSrcN source
  have nQ := lastSrcN normal
  have live : (⟨3,q⟩ : Site 6) ∈ occupied a 5 :=
    (occupied_iff _ _ _).mpr ⟨show 3 < 5 by decide,fun h => Role.noConfusion (nQ.symm.trans h)⟩
  have bond : connected a ⟨3,q⟩ ⟨3,p⟩ = true := by
    rw [connected_symmetric a]
    change connected (pinInput spatial second) ⟨3,p⟩ ⟨3,q⟩ = true
    simp [connected,nP,nQ,near]
  exact sixFive_moving_row_connected_origin (q := ⟨3,q⟩) fall (show 0 < 3 by decide) rfl live bond
    (fun h => Role.noConfusion (nQ.symm.trans h))

private theorem lastFirstNormalNeighbor {r first second : Skeleton sixFive} (root : SixFiveRoot r)
    (before : StackAppend r first) (between : StackAppend (pin spatial first) second) {p q : Fin 6}
    (fall : SixFiveSecondFloorFall second p) (source : first 1 p = .N) (near : ringAdjacent p q = true)
    (normal : first 1 q = .N) : SixFiveSecondFloorFall second q := by
  let a := pinInput spatial first
  have nP := lastFirstNormal first p source
  have nQ := lastFirstNormal first q normal
  have live : (⟨2,q⟩ : Site 6) ∈ occupied a 5 :=
    (occupied_iff _ _ _).mpr ⟨show 2 < 5 by decide,fun h => Role.noConfusion (nQ.symm.trans h)⟩
  have bond : connected a ⟨2,q⟩ ⟨2,p⟩ = true := by
    rw [connected_symmetric a]
    change connected (pinInput spatial first) ⟨2,p⟩ ⟨2,q⟩ = true
    simp [connected,nP,nQ,near]
  have placed := lastSameRowOrigin (q := ⟨2,q⟩) (lastFirstOrigin root before between fall source) rfl live bond
    (fun h => Role.noConfusion (nP.symm.trans h)) (fun h => Role.noConfusion (nQ.symm.trans h))
  have material := (collapse_read_origin sixFive a 5 placed (show 2 < 5 by decide)).2.trans nQ
  have pref := stackAppend_columnPrefix (sixFive_pin_K_of_A first (lastTailRules root before between).1) between
  have keep := columnPrefix_keeps pref ⟨2,q⟩ (fun h => Role.noConfusion (material.symm.trans h))
  exact lastSecondFallNeighbor fall (sixFive_secondFloorFall_source root before between fall).2.2 near
    ((lastRead second 2 q).symm.trans (keep.trans material))

/-- Mark the row-one normal cells that first reach an empty floor at either of the two retained pins. -/
def sixFiveLastDrop (first second : Skeleton sixFive) (q : Fin 6) : Bool :=
  decide (sixFiveDropMoving first second q = true ∨ SixFiveSecondFloorFall second q ∧ first 1 q = .N)

private theorem lastDropNormal {first second : Skeleton sixFive} {q : Fin 6}
    (hit : sixFiveLastDrop first second q = true) : first 1 q = .N := by
  rcases (of_decide_eq_true hit : sixFiveDropMoving first second q = true ∨ SixFiveSecondFloorFall second q ∧ first 1 q = .N) with h | h
  · exact (of_decide_eq_true h : first 0 q = .empty ∧ first 1 q = .N ∧ second 0 q ≠ .empty).2.1
  · exact h.2

/-- The combined two-stage mask removes whole horizontal components of row-one normal cells. -/
theorem sixFive_lastDrop_closed {r first second : Skeleton sixFive} (root : SixFiveRoot r)
    (before : StackAppend r first) (between : StackAppend (pin spatial first) second) {p q : Fin 6}
    (hit : sixFiveLastDrop first second p = true) (near : ringAdjacent p q = true) (normal : first 1 q = .N) :
    sixFiveLastDrop first second q = true := by
  rcases (of_decide_eq_true hit : sixFiveDropMoving first second p = true ∨ SixFiveSecondFloorFall second p ∧ first 1 p = .N) with h | h
  · exact decide_eq_true (.inl ((sixFive_dropMoving_horizontal between (lastTailRules root before between).1 h q near).1 normal))
  · exact decide_eq_true (.inr ⟨lastFirstNormalNeighbor root before between h.1 h.2 near normal,normal⟩)

local macro "lastClean%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.SixFiveCleanSlot 0 |>.str "TMAM" |>.str n.getId.toString)

private def lastTower (first second : Skeleton sixFive) (q : Fin 6) : Nat :=
  if pinDeletes first ⟨1,q⟩ then 4 else if pinDeletes second ⟨2,q⟩ then 3 else 0

/-- Prepare the root for the two retained pins with both floor-arrival masks applied. -/
def sixFive_lastReplayStart (old first second : Skeleton sixFive) : Skeleton sixFive :=
  (lastClean% pruneClean65) (preliftGrid65 old (first 0) ((lastClean% cleanArrival) first second) (lastTower first second))
    (sixFiveLastDrop first second)

private theorem lastTowerFoot {first second : Skeleton sixFive} (chain : StackAppend (pin spatial first) second)
    (q : Fin 6) (height : 3 ≤ lastTower first second q) : first 1 q = .C := by
  by_cases e : pinDeletes first ⟨1,q⟩
  · exact (lastRead first 1 q).symm.trans ((lastLift% prelift_deleted_role) e)
  · have l : pinDeletes second ⟨2,q⟩ := by
      by_cases h : pinDeletes second ⟨2,q⟩
      · exact h
      · simp [lastTower,e,h] at height
    have high := (lastRead second 2 q).symm.trans ((lastLift% prelift_deleted_role) l)
    have fromFirst := stackAppend_crystal_source chain 2 q high
    obtain ⟨_,material,_⟩ := pin_crystal_origin_unbroken first ⟨2,q⟩ (show 2 < 5 by decide) ((lastRead _ 2 q).trans fromFirst)
    exact (lastRead first 1 q).symm.trans material

/-- The two delayed floor-arrival masks preserve a legal seam and the root's anchor crystal. -/
theorem sixFive_threeTrace_last_root {r x first second third : Skeleton sixFive}
    (root : SixFiveRoot r) (trace : SixFiveThreeTrace r x first second third) (anchor : x 4 0 = .C) :
    SixFiveRoot (sixFive_lastReplayStart r first second) := by
  let x' := sixFive_lastReplayStart r first second
  let base := first 0
  let arrival := (lastClean% cleanArrival) first second
  let tower := lastTower first second
  let drop := sixFiveLastDrop first second
  have anchorLow := ((lastBound% threePinAnchor65) trace 0 anchor).1
  have append := ((sixFive_stackAppend_iff_appendable _ _ root.stableInv).mp trace.before).1
  have kept (z : Fin 5) (q : Fin 6) (live : r z q ≠ .empty) : first z q = r z q :=
    (lastRead first z q).symm.trans ((columnPrefix_keeps append ⟨z.val,q⟩
      (fun h => live ((lastRead r z q).symm.trans h))).trans (lastRead r z q))
  have baseLive (q : Fin 6) (live : r 0 q ≠ .empty) : base q ≠ .empty := fun h => live ((kept 0 q live).symm.trans h)
  have towers (q : Fin 6) (high : 3 ≤ tower q) : r 1 q = .C := by
    have hit := lastTowerFoot trace.between q high
    obtain ⟨cut,_,reads,req⟩ := append q
    exact (reads 1).trans ((ite_eq_left (req 1 hit)).trans hit)
  have keepC (q : Fin 6) (hit : r 1 q = .C) : drop q = false := by
    cases flag : drop q
    · rfl
    · exact Role.noConfusion ((lastDropNormal flag).symm.trans ((kept 1 q
        (fun h => Role.noConfusion (hit.symm.trans h))).trans hit))
  have closed (q w : Fin 6) (left : r 1 q = .N) (right : r 1 w = .N) (near : ringAdjacent q w = true)
      (keeps : drop q = false) : drop w = false := by
    cases flag : drop w
    · rfl
    · have rev : ringAdjacent w q = true := by simpa only [ringAdjacent,Bool.or_comm] using near
      have hit := sixFive_lastDrop_closed root trace.before trace.between flag rev
        ((kept 1 q (fun h => Role.noConfusion (left.symm.trans h))).trans left)
      exact Bool.noConfusion (keeps.symm.trans hit)
  have good := root.stableInv.2.1
  have arrives := (lastClean% cleanArrival_noC) trace.between
  have steady : Stable x' := ((lastClean% cleanPrunedRaised) r base arrival tower drop good root.stableInv.1
    arrives baseLive towers keepC closed).2.1
  obtain ⟨k,seam⟩ := sixFiveRoot_stable_seam root
  have turn (n : Nat) : rotate x' n = (lastClean% pruneClean65)
      (preliftGrid65 (rotate r n) (fun q => base (unturnCol (c := sixFive) q n)) (fun q => arrival (unturnCol (c := sixFive) q n))
        (fun q => tower (unturnCol (c := sixFive) q n))) (fun q => drop (unturnCol (c := sixFive) q n)) := by
    change (lastClean% pruneClean65) (rotate (preliftGrid65 r base arrival tower) n) _ = _
    rw [(lastLift% prelift_rotate65)]
    rfl
  have rotatedFront (n : Nat) (s : Stable (stripMask (rotate r n) .front)) :
      A (stripMask (rotate x' n) .front) ∧ Stable (stripMask (rotate x' n) .front) ∧
        peels65 (stripMask (rotate x' n) .front) = true := by
    rw [turn]
    apply (lastClean% cleanFrontPruned) _ _ _ _ _ (fun q => good (unturnCol (c := sixFive) q n)) s
      (fun q => arrives (unturnCol (c := sixFive) q n)) (fun q => baseLive (unturnCol (c := sixFive) q n))
      (fun q => towers (unturnCol (c := sixFive) q n)) (fun q => keepC (unturnCol (c := sixFive) q n))
    intro q w left right near hold
    have adj := rotate_adjacency (unturnCol (c := sixFive) q n) (unturnCol (c := sixFive) w n) n
    rw [turn_unturn,turn_unturn,near] at adj
    exact closed _ _ left right adj.symm hold
  have front := rotatedFront k (seam .front)
  have back := rotatedFront (k+3) (by
    rw [← (lastLift% prelift_rotate_add),(lastLift% prelift_swap_mask65)]
    exact stable_rotate65 _ 3 (seam .back))
  rw [← (lastLift% prelift_rotate_add),(lastLift% prelift_swap_mask65)] at back
  have live : NonemptyGrid spatial (rotate x' k) := ⟨2,turnCol (c := sixFive) 0 k,by
    change x' 2 (unturnCol (turnCol 0 k) k) ≠ .empty
    rw [unturn_turn]
    change (if (2 : Nat) = 2 ∧ drop 0 = true then Role.empty else r 1 0) ≠ .empty
    simp [keepC 0 anchorLow,anchorLow]⟩
  have rebuilt := sixFive_root_of_peeling_seam (rotate x' k) hasCornerDonors65 live (stable_rotate65 _ _ steady) front back
  change SixFiveRoot x'
  rw [← rotate_cancel x' k]
  exact rebuilt.rotate (6 - k % 6)

/-- Before the first pin, the original stack setup survives pruning of both delayed floor groups. -/
theorem sixFive_threeTrace_last_setup {r x first second third : Skeleton sixFive}
    (root : SixFiveRoot r) (trace : SixFiveThreeTrace r x first second third) (anchor : x 4 0 = .C) :
    StackAppend (sixFive_lastReplayStart r first second) (sixFive_lastReplayStart first first second) := by
  let drop := sixFiveLastDrop first second
  let a := preliftGrid65 r (first 0) ((lastClean% cleanArrival) first second) (lastTower first second)
  let b := preliftGrid65 first (first 0) ((lastClean% cleanArrival) first second) (lastTower first second)
  let lo := sixFive_lastReplayStart r first second
  let hi := sixFive_lastReplayStart first first second
  have append := (sixFive_stackAppend_iff_appendable _ _ root.stableInv).mp trace.before
  have raised : AppendableDelta a b := (lastClean% raisedAppend65) append _ _ (lastTowerFoot trace.between)
  have same (z : Fin 5) (q : Fin 6) (other : z.val ≠ 2) : a z q = b z q := by
    have rows : ∀ z : Fin 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
    rcases rows z with rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact (other rfl).elim
  have pref : ColumnPrefix lo hi := by
    intro q
    cases flag : drop q
    · have left (z : Fin 5) : lo z q = a z q := ite_eq_right (fun hit => Bool.noConfusion (flag.symm.trans hit.2))
      have right (z : Fin 5) : hi z q = b z q := ite_eq_right (fun hit => Bool.noConfusion (flag.symm.trans hit.2))
      obtain ⟨cut,fit,reads,crystals⟩ := raised.1 q
      exact ⟨cut,fit,fun z => by rw [left,right]; exact reads z,fun z h => crystals z ((right z).symm.trans h)⟩
    · refine ⟨5,by decide,fun z => ?_,fun z _ => z.isLt⟩
      rw [ite_eq_left z.isLt]
      by_cases row : z.val = 2
      · exact (ite_eq_left ⟨row,flag⟩).trans (ite_eq_left ⟨row,flag⟩).symm
      · exact (ite_eq_right (fun h => row h.1)).trans ((same z q row).trans (ite_eq_right (fun h => row h.1)).symm)
  have band (p : Site 6) (live : deltaRaw a b p ≠ .empty) : p.z = 2 := by
    by_cases eq : p.z = 2
    · exact eq
    · have reads : Grid.raw .empty a p = Grid.raw .empty b p := by
        by_cases fit : p.z < 5
        · exact (lastRead a ⟨p.z,fit⟩ p.q).trans ((same _ p.q eq).trans (lastRead b ⟨p.z,fit⟩ p.q).symm)
        · simp [Grid.raw,fit]
      exact (live (by simp [deltaRaw,reads])).elim
  have pruned : AppendableDelta lo hi := by
    refine sixFive_prune_band_append raised pref drop band ?_ (fun _ => rfl) ?_
    · intro p
      have ra : Grid.raw .empty lo p = _ := (lastClean% cleanPruneRead) a drop p
      have rb : Grid.raw .empty hi p = _ := (lastClean% cleanPruneRead) b drop p
      by_cases row : p.z = 2
      · cases flag : drop p.q <;> simp [deltaRaw,ra,rb,row,flag]
      · have blank : deltaRaw a b p = .empty := Classical.byContradiction (fun h => row (band p h))
        have eq : deltaRaw lo hi p = deltaRaw a b p := by simp [deltaRaw,ra,rb,row]
        rw [eq,blank]; split <;> rfl
    · intro p q edge kept
      by_cases marked : drop q.q = true
      · have pLive : deltaRaw a b p ≠ .empty := fun h => by simp [connected,h] at edge
        have qLive : deltaRaw a b q ≠ .empty := fun h => by simp [connected,h] at edge
        have rowP := band p pLive
        have rowQ := band q qLive
        have notCrystal := raised.2.1 p
        have info : ((deltaRaw a b p != .P) && (deltaRaw a b q != .P) && ringAdjacent p.q q.q) = true := by
          simpa [connected,pLive,qLive,notCrystal,rowP,rowQ] using edge
        have noPin := bne_iff_ne.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp info).1).1
        have normal : deltaRaw a b p = .N := by
          cases h : deltaRaw a b p with
          | empty => exact (pLive h).elim
          | N => rfl
          | C => exact (notCrystal h).elim
          | P => exact (noPin h).elim
        have position : p = ⟨2,p.q⟩ := by cases p; exact Site.mk.injEq .. |>.mpr ⟨rowP,rfl⟩
        have value : deltaRaw a b p = Grid.raw .empty b p :=
          ite_eq_left (Classical.byContradiction (fun h => pLive (ite_eq_right h)))
        have old : first 1 p.q = .N := ((congrArg (Grid.raw .empty b) position).symm.trans value.symm).trans normal
        have near : ringAdjacent q.q p.q = true := by simpa only [ringAdjacent,Bool.or_comm] using (Bool.and_eq_true_iff.mp info).2
        have moved := sixFive_lastDrop_closed root trace.before trace.between marked near old
        exact Bool.noConfusion (kept.symm.trans moved)
      · exact Bool.eq_false_iff.mpr marked
  exact (sixFive_stackAppend_iff_appendable _ _ (sixFive_threeTrace_last_root root trace anchor).stableInv).mpr pruned

private theorem lastFusionCongr {a b : Raw 6 Role} (same : ∀ p, a p = .C ↔ b p = .C) :
    pinBroken sixFive a = pinBroken sixFive b := by
  have mask : ((sites 6 5).filter fun p => a p == .C) = (sites 6 5).filter fun p => b p == .C := by
    apply List.filter_congr
    intro p _
    by_cases h : a p = .C
    · simp only [h,(same p).mp h,beq_self_eq_true]
    · simp only [beq_eq_false_iff_ne.mpr h,beq_eq_false_iff_ne.mpr (fun e => h ((same p).mpr e))]
  have bond : fused a = fused b := by
    funext p q
    by_cases pC : a p = .C
    · by_cases qC : a q = .C
      · simp [fused,connected,pC,qC,(same p).mp pC,(same q).mp qC]
      · have bq : b q ≠ .C := fun h => qC ((same q).mpr h)
        simp [fused,beq_eq_false_iff_ne.mpr qC,beq_eq_false_iff_ne.mpr bq]
    · have bp : b p ≠ .C := fun h => pC ((same p).mpr h)
      simp [fused,beq_eq_false_iff_ne.mpr pC,beq_eq_false_iff_ne.mpr bp]
  simp only [pinBroken,fusionGroups]
  change List.filter _ _ = List.filter _ _
  rw [mask,bond]

/-- Preparing the new floor cells and pruning the old normal cell preserves the second pin's crystal deletions. -/
theorem sixFive_preparedSecondReplay_deletes {r first second third : Skeleton sixFive} (root : SixFiveRoot r)
    (before : StackAppend r first) (between : StackAppend (pin spatial first) second)
    (after : StackAppend (pin spatial second) third) (p : Site 6) :
    pinDeletes (sixFive_preparedSecondReplayInput second third) p ↔ pinDeletes (sixFive_raisedSecondReplayInput second) p := by
  let w := sixFive_raisedSecondReplayInput second
  let t := sixFive_preparedSecondReplayInput second third
  have same (z : Fin 5) (q : Fin 6) : t z q = .C ↔ w z q = .C := by
    change (if z.val = 0 ∧ lastFresh second third q then third 0 q else
      if z.val = 3 ∧ SixFiveSecondFloorFall second q then .empty else w z q) = .C ↔ _
    split
    · rename_i prep
      have old : w z q = .empty := by
        have zero : z = 0 := Fin.ext prep.1
        rw [zero]
        change pinInput spatial second ⟨0,q⟩ = .empty
        exact ((lastPin% replay_pinInput_floor) second q).trans (ite_eq_left prep.2.1)
      have no : third 0 q ≠ .C := fun h => by
        have count := tailForm_pin_le_crystal (.step (.step (.zero before) between) after) 0 q h
        contradiction
      simp [old,no]
    · split
      · rename_i drop
        have row : z = 3 := Fin.ext drop.1
        have h := (sixFive_secondFloorFall_source root before between drop.2).2.2
        have n : w z q = .N := by rw [row]; exact h
        simp [n]
      · exact Iff.rfl
  have broken := lastFusionCongr (a := Grid.raw .empty t) (b := Grid.raw .empty w) (fun s => by
    by_cases fit : s.z < 5
    · rw [lastRead t ⟨s.z,fit⟩ s.q,lastRead w ⟨s.z,fit⟩ s.q]
      exact same _ _
    · simp [Grid.raw,fit])
  change pinDeletes t p ↔ pinDeletes w p
  unfold pinDeletes
  rw [broken]

/-- A prepared column has a bottom pin exactly when the original third pin would have supplied one. -/
theorem sixFive_preparedSecondReplay_floor {r first second third : Skeleton sixFive} (root : SixFiveRoot r)
    (before : StackAppend r first) (between : StackAppend (pin spatial first) second)
    (after : StackAppend (pin spatial second) third) (q : Fin 6) :
    pinInput spatial (sixFive_preparedSecondReplayInput second third) ⟨0,q⟩ = pinInput spatial third ⟨0,q⟩ := by
  rw [(lastPin% replay_pinInput_floor),(lastPin% replay_pinInput_floor)]
  change (if (if (0 : Nat) = 0 ∧ lastFresh second third q then third 0 q else pinInput spatial second ⟨0,q⟩) = .empty then Role.empty else .P) = _
  simp only [true_and]
  by_cases fresh : lastFresh second third q
  · rw [ite_eq_left fresh]
  · rw [ite_eq_right fresh,(lastPin% replay_pinInput_floor)]
    by_cases gap : second 0 q = .empty
    · have blank : third 0 q = .empty := Classical.byContradiction (fun h => fresh ⟨gap,h⟩)
      rw [ite_eq_left gap,ite_eq_left blank]
      rfl
    · have pin : pinInput spatial second ⟨0,q⟩ = .P := ((lastPin% replay_pinInput_floor) second q).trans (ite_eq_right gap)
      have pref := stackAppend_columnPrefix (sixFive_pin_K_of_A second (lastTailRules root before between).2) after
      rw [ite_eq_right gap,ite_eq_right (lastFloorKeeps pref (lastColumnFloor pin))]
      rfl

/-- Above the new floor, the raw second pin copies the retained band with the late floor source omitted. -/
theorem sixFive_preparedSecondReplay_band {r first second third : Skeleton sixFive} (root : SixFiveRoot r)
    (before : StackAppend r first) (between : StackAppend (pin spatial first) second)
    (after : StackAppend (pin spatial second) third) (row : Nat) (pos : 0 < row) (fit : row < 4) (q : Fin 6) :
    pinInput spatial (sixFive_preparedSecondReplayInput second third) ⟨row+1,q⟩ =
      if row = 3 ∧ SixFiveSecondFloorFall second q then .empty else pinInput spatial second ⟨row,q⟩ := by
  let w := sixFive_raisedSecondReplayInput second
  let t := sixFive_preparedSecondReplayInput second third
  have del := sixFive_preparedSecondReplay_deletes root before between after ⟨row,q⟩
  have raw : Grid.raw .empty t ⟨row,q⟩ =
      if row = 3 ∧ SixFiveSecondFloorFall second q then .empty else Grid.raw .empty w ⟨row,q⟩ := by
    have h : row < 5 := by omega
    rw [lastRead t ⟨row,h⟩ q,lastRead w ⟨row,h⟩ q]
    exact ite_eq_right (fun h => (Nat.ne_of_gt pos) h.1)
  have lift := sixFive_raisedSecondReplay_pinInput second row fit q
  rw [(lastClean% cleanPinShift) t row q fit,del,raw]
  by_cases drop : row = 3 ∧ SixFiveSecondFloorFall second q
  · rw [ite_eq_left drop,ite_eq_left drop]
    split <;> rfl
  · rw [ite_eq_right drop,ite_eq_right drop,← lift]
    exact ((lastClean% cleanPinShift) w row q fit).symm

/-- The delayed floor feed appears in row one on the next pin, alongside the existing bottom pins. -/
theorem sixFive_preparedSecondReplay_firstRow {r first second third : Skeleton sixFive} (root : SixFiveRoot r)
    (before : StackAppend r first) (between : StackAppend (pin spatial first) second)
    (after : StackAppend (pin spatial second) third) (q : Fin 6) :
    pinInput spatial (sixFive_preparedSecondReplayInput second third) ⟨1,q⟩ =
      if lastFresh second third q then third 0 q else pinInput spatial second ⟨0,q⟩ := by
  let t := sixFive_preparedSecondReplayInput second third
  have safe : ¬ pinDeletes t ⟨0,q⟩ := by
    intro h
    have old := (sixFive_preparedSecondReplay_deletes root before between after ⟨0,q⟩).mp h
    have c := (lastLift% prelift_deleted_role) old
    change pinInput spatial second ⟨0,q⟩ = .C at c
    rw [(lastPin% replay_pinInput_floor)] at c
    split at c <;> contradiction
  refine ((lastLift% prelift_input_keeps) t 0 q (by decide) safe).trans ?_
  change (if (0 : Nat) = 0 ∧ lastFresh second third q then third 0 q else pinInput spatial second ⟨0,q⟩) = _
  simp only [true_and]

/-- The first lifted input with only the original first-pin floor arrivals removed. -/
def sixFive_firstReplayBeforeLatePrune (first second : Skeleton sixFive) : Skeleton sixFive :=
  (lastClean% pruneClean65) (preliftGrid65 first (first 0) ((lastClean% cleanArrival) first second) (lastTower first second))
    (sixFiveDropMoving first second)

/-- The additional pruning for the last-clean case only removes the delayed row-three ordinary source
from the first pin's raw input. In particular both first-pin inputs delete the same crystals. -/
theorem sixFive_firstReplay_late_prune (first second : Skeleton sixFive) (row : Nat) (fit : row < 4) (q : Fin 6) :
    pinInput spatial (sixFive_lastReplayStart first first second) ⟨row+1,q⟩ =
      if row = 2 ∧ SixFiveSecondFloorFall second q ∧ first 1 q = .N then .empty
      else pinInput spatial (sixFive_firstReplayBeforeLatePrune first second) ⟨row+1,q⟩ := by
  let orig := sixFive_firstReplayBeforeLatePrune first second
  let new := sixFive_lastReplayStart first first second
  let late (q : Fin 6) := SixFiveSecondFloorFall second q ∧ first 1 q = .N
  let base := preliftGrid65 first (first 0) ((lastClean% cleanArrival) first second) (lastTower first second)
  have values (z : Fin 5) (q : Fin 6) : new z q = if z.val = 2 ∧ late q then .empty else orig z q := by
    change (if z.val = 2 ∧ sixFiveLastDrop first second q = true then Role.empty else base z q) =
      if z.val = 2 ∧ late q then .empty else if z.val = 2 ∧ sixFiveDropMoving first second q = true then .empty else base z q
    by_cases level : z.val = 2
    · by_cases delay : late q
      · have flag : sixFiveLastDrop first second q = true := decide_eq_true (.inr delay)
        rw [ite_eq_left ⟨level,flag⟩,ite_eq_left ⟨level,delay⟩]
      · cases flag : sixFiveDropMoving first second q
        · have keep : sixFiveLastDrop first second q ≠ true := fun h =>
            (of_decide_eq_true h : sixFiveDropMoving first second q = true ∨ late q).elim
              (fun eq => Bool.noConfusion (flag.symm.trans eq)) delay
          simp [level,delay,keep]
        · have both : sixFiveLastDrop first second q = true := decide_eq_true (.inl flag)
          simp [level,delay,both]
    · simp [level]
  have broken := lastFusionCongr (a := Grid.raw .empty new) (b := Grid.raw .empty orig) (fun p => by
    by_cases h : p.z < 5
    · rw [lastRead new ⟨p.z,h⟩ p.q,lastRead orig ⟨p.z,h⟩ p.q,values]
      split
      · rename_i drop
        have z : (⟨p.z,h⟩ : Fin 5) = 2 := Fin.ext drop.1
        rw [z]
        have prev : orig 2 p.q ≠ .C := by
          change (if (2 : Nat) = 2 ∧ sixFiveDropMoving first second p.q = true then Role.empty else first 1 p.q) ≠ .C
          rw [drop.2.2]
          split <;> decide
        simp [prev]
      · exact Iff.rfl
    · simp [Grid.raw,h])
  have rowFit : row < 5 := by omega
  have raw := (lastRead new ⟨row,rowFit⟩ q).trans (values ⟨row,rowFit⟩ q)
  rw [(lastRead orig ⟨row,rowFit⟩ q).symm] at raw
  rw [(lastPin% replay_pinInput_lift) new row q fit,(lastPin% replay_pinInput_lift) orig row q fit,broken,raw]
  by_cases h : row = 2 ∧ late q
  · rw [ite_eq_left h,ite_eq_left h]
    split <;> rfl
  · rw [ite_eq_right h,ite_eq_right h]

/-- The two settlement append certificates around the prepared second pin suffice to replay the last-clean case. -/
theorem sixFive_threeTrace_lastReplay_of_appends {r x first second third : Skeleton sixFive}
    (root : SixFiveRoot r) (trace : SixFiveThreeTrace r x first second third) (anchor : x 4 0 = .C)
    (firstAppend : AppendableDelta (pin spatial (sixFive_lastReplayStart first first second))
      (sixFive_prunedSecondReplayInput second))
    (secondAppend : AppendableDelta (pin spatial (sixFive_preparedSecondReplayInput second third))
      (fun z q => pinInput spatial third ⟨z.val,q⟩)) :
    ∃ start, SixFiveRoot start ∧ TailForm start (fun z q => pinInput spatial third ⟨z.val,q⟩) 2 := by
  let start := sixFive_lastReplayStart r first second
  let first' := sixFive_lastReplayStart first first second
  let second' := sixFive_preparedSecondReplayInput second third
  have valid : SixFiveRoot start := sixFive_threeTrace_last_root root trace anchor
  have setup : StackAppend start first' := sixFive_threeTrace_last_setup root trace anchor
  have firstRules := (sixFive_stackAppend_preserves_stableInv valid.stableInv setup).2.1
  have middle := appendableDelta_trans firstAppend (sixFive_secondReplay_floor_append root trace.before trace.between trace.middle)
  have replay : TailForm start second' 1 := .step (.zero setup)
    ((stackAppend_iff_appendable _ _ (sixFive_pin_K_of_A first' firstRules)).mpr middle)
  have secondRules := ((lastShift% shiftTailRules) replay valid.stableInv.2.1).1
  exact ⟨start,valid,.step replay ((stackAppend_iff_appendable _ _ (sixFive_pin_K_of_A second' secondRules)).mpr secondAppend)⟩

end
end TMAM
