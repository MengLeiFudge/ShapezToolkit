import TMAM.SixFiveShift
import TMAM.SixFivePinReplay
namespace TMAM
noncomputable section
open scoped Classical

set_option backward.isDefEq.respectTransparency true

local macro "lift65%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.SixFivePrelift 0 |>.str "TMAM" |>.str n.getId.toString)
local macro "replay65%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.SixFivePinReplay 0 |>.str "TMAM" |>.str n.getId.toString)

private theorem cleanRead (x : Skeleton sixFive) (z : Fin 5) (q : Fin 6) :
    Grid.raw .empty x ⟨z.val,q⟩ = x z q := dite_eq_left z.isLt
private theorem cleanPinShift (x : Skeleton sixFive) (z : Nat) (q : Fin 6) (fit : z < 4) :
    pinInput spatial x ⟨z+1,q⟩ =
      if pinDeletes x ⟨z,q⟩ then .empty else Grid.raw .empty x ⟨z,q⟩ := by
  by_cases h : pinDeletes x ⟨z,q⟩
  · exact ((lift65% prelift_input_deleted) x z q fit h).trans (ite_eq_left h).symm
  · exact ((lift65% prelift_input_keeps) x z q fit h).trans (ite_eq_right h).symm
private theorem cleanPinSource (x : Skeleton sixFive) (s : Site 6) (hi : 5 ≤ s.z) :
    pinInput spatial x s = .empty := (replay65% replay_pin_above_cap) x s hi
private theorem cleanCrystalSurvives (x : Skeleton sixFive) (z : Nat) (q : Fin 6)
    (fit : z+1 < 5) (crystal : Grid.raw .empty x ⟨z,q⟩ = .C) (kept : ¬ pinDeletes x ⟨z,q⟩)
    (fixed : ⟨z+1,q⟩ ∈ (stationaryGroups (adhesionGroups (pinInput spatial x) 5)).flatten) :
    Grid.raw .empty (pin spatial x) ⟨z+1,q⟩ = .C :=
  ((lift65% prelift_at_fixed) (pinInput spatial x) ⟨z+1,q⟩ fit fixed).trans
    (((lift65% prelift_input_keeps) x z q (by omega) kept).trans crystal)

private theorem cleanTowerAgreement {a b : Skeleton sixFive} (cap : Nat) (room : cap < 4)
    (eq : ∀ p : Site 6, p.z ≤ cap → Grid.raw .empty a p = Grid.raw .empty b p)
    (bridge : ∀ q, Grid.raw .empty a ⟨cap,q⟩ = .C → Grid.raw .empty a ⟨cap+1,q⟩ = .C →
      pinDeletes b ⟨cap,q⟩) (p : Site 6) (low : p.z ≤ cap) (deleted : pinDeletes a p) : pinDeletes b p := by
  let raw := Grid.raw .empty a
  obtain ⟨g,hg,hp⟩ := deleted
  obtain ⟨h,trigger⟩ := List.mem_filter.mp hg
  obtain ⟨t,ht,top⟩ := List.any_eq_true.mp trigger
  have level : t.z = 4 := beq_iff_eq.mp top
  have path := (replay65% replay_fusion_path) raw h hp ht
  clear hp ht
  unfold ConnectedIn at path
  induction path with
  | seed _ hit => have := congrArg Site.z (of_decide_eq_true hit); omega
  | @step u v hu edge rest ih =>
    obtain ⟨fit,cu⟩ := (replay65% replay_crystal_domain) hu
    have cv := ((replay65% replay_crystal_domain) (reaches_domain rest)).2
    by_cases below : v.z ≤ cap
    · have bond : fused (Grid.raw .empty b) u v = true := by
        simpa only [fused,connected,← eq u low,← eq v below] using edge
      exact (replay65% replay_deletes_along) fit bond (ih below)
    · obtain ⟨up,col⟩ := (replay65% replay_fused_up) edge (by omega)
      have uRow : u.z = cap := by omega
      have vRow : v.z = cap+1 := by omega
      have atU : u = ⟨cap,u.q⟩ := by cases u; rw [Site.mk.injEq]; exact ⟨uRow,rfl⟩
      have atV : v = ⟨cap+1,u.q⟩ := by cases v; rw [Site.mk.injEq]; exact ⟨vRow,col⟩
      rw [atU] at cu ⊢
      rw [atV] at cv
      exact bridge u.q cu cv

private theorem cleanTowerTopDeleted {a : Skeleton sixFive} (q : Fin 6)
    (c3 : Grid.raw .empty a ⟨3,q⟩ = .C) (c4 : Grid.raw .empty a ⟨4,q⟩ = .C) :
    pinDeletes a ⟨3,q⟩ :=
  (replay65% replay_deletes_along) (show 3 < 5 by decide)
    ((replay65% replay_fused_vertical) _ 3 q c3 c4) ((replay65% replay_top_deleted) q c4)

private theorem liveRaised65 (r : Skeleton sixFive) (base arrival : Fin 6 → Role)
    (tower : Fin 6 → Nat) (anchor : r 1 0 = .C) :
    NonemptyGrid spatial (preliftGrid65 r base arrival tower) :=
  ⟨2,0,fun h => Role.noConfusion (anchor.symm.trans h)⟩
private theorem raisedAppend65 {r first : Skeleton sixFive} (append : AppendableDelta r first)
    (arrival : Fin 6 → Role) (tower : Fin 6 → Nat) (foot : ∀ q, 3 ≤ tower q → first 1 q = .C) :
    AppendableDelta (preliftGrid65 r (first 0) arrival tower) (preliftGrid65 first (first 0) arrival tower) := by
  have eq (a : Skeleton sixFive) : preliftGrid a (first 0) arrival (fun _ => false) tower =
      preliftGrid65 a (first 0) arrival tower := by
    funext z q
    have rows : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
    rcases rows z with rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [← eq r, ← eq first]
  exact appendableDelta_prelift append (by decide) arrival tower foot

private structure CleanTraceFacts (r x first second : Skeleton sixFive) : Prop where
  firstC : first 1 0 = .C
  rootC : r 1 0 = .C
  firstInv : SixFiveStableInv first
  secondRules : A second
  firstAppend : AppendableDelta r first
  between : AppendableDelta (pin spatial first) second
  last : AppendableDelta (pin spatial second) x
private theorem cleanTraceFacts {r x first second : Skeleton sixFive}
    (root : SixFiveRoot r) (trace : SixFiveTwoTrace r x first second) (top : x 3 0 = .C) :
    CleanTraceFacts r x first second := by
  obtain ⟨anchor,carry,_,_⟩ := (lift65% prelift_twoTrace_top_crystal) trace 0 top
  have first := stackAppend_preserves_spatialMake root.made_and_inv.1 trace.before
  have good := spatialMake_implies_A _ first
  have pinMade := MakeWith.unary .pin first (show NonemptyGrid spatial (pin spatial _) from
    ⟨2,0,fun h => Role.noConfusion (carry.symm.trans h)⟩)
  have rules := spatialMake_implies_A _ (stackAppend_preserves_spatialMake pinMade trace.between)
  exact ⟨anchor, stackAppend_crystal_source trace.before 1 0 anchor,
    sixFive_stackAppend_preserves_stableInv root.stableInv trace.before, rules,
    (sixFive_stackAppend_iff_appendable _ _ root.stableInv).mp trace.before,
    (stackAppend_iff_appendable _ _ (sixFive_pin_K_of_A _ good)).mp trace.between,
    (stackAppend_iff_appendable _ _ (sixFive_pin_K_of_A _ rules)).mp trace.after⟩

local macro "bound65%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.PinBoundFourFive 0 |>.str "TMAM" |>.str n.getId.toString)

private theorem cleanBridgeDeleted {r x first second : Skeleton sixFive} (trace : SixFiveTwoTrace r x first second)
    (h : CleanTraceFacts r x first second) (noTop : ∀ q, x 4 q ≠ .C) (q : Fin 6)
    (lo : Grid.raw .empty second ⟨2,q⟩ = .C) (hi : Grid.raw .empty second ⟨3,q⟩ = .C) :
    pinDeletes second ⟨2,q⟩ := by
  apply Classical.byContradiction
  intro kept
  have tail : TailForm r second 1 := .step (.zero trace.before) trace.between
  have fixed := (bound65% pin_low_crystal_stationary_in) tail h.secondRules (2 : Fin 5) q
    (by decide) ((cleanRead second 2 q).symm.trans lo) (by decide) kept (pinInput spatial second) (fun _ _ => rfl) 3 (by decide)
  have safe : ¬ pinDeletes second ⟨3,q⟩ := fun deleted => kept
    ((replay65% replay_deletes_along) (show 2 < 5 by decide)
      (by simp [fused,connected,lo,hi]) deleted)
  have cell := ((lift65% prelift_input_keeps) second 3 q (by decide) safe).trans hi
  have fixedTop := (lift65% prelift_above_fixed) (pinInput spatial second) 3 q (by decide) fixed
    (fun blank => Role.noConfusion (cell.symm.trans blank))
  have crystal := cleanCrystalSurvives second 3 q (by decide) hi safe fixedTop
  have keptTop := columnPrefix_keeps h.last.1 ⟨4,q⟩ (fun blank => Role.noConfusion (crystal.symm.trans blank))
  exact noTop q ((cleanRead x 4 q).symm.trans (keptTop.trans crystal))

private def cleanTowers (mark : Fin 6 → Prop) (x : Skeleton sixFive) : Skeleton sixFive :=
  fun z q => if z.val < 3 then x z q else if mark q then .C else .empty
private theorem cleanTowers_read (mark : Fin 6 → Prop) (x : Skeleton sixFive) (p : Site 6) (fit : p.z < 5) :
    Grid.raw .empty (cleanTowers mark x) p =
      if p.z < 3 then Grid.raw .empty x p else if mark p.q then .C else .empty := by
  simp [Grid.raw,cleanTowers,fit]

private theorem cleanTowers_append (mark : Fin 6 → Prop) {a b : Skeleton sixFive} (append : AppendableDelta a b)
    (foot : ∀ q, mark q → b 2 q = .C) : AppendableDelta (cleanTowers mark a) (cleanTowers mark b) := by
  let d := cleanTowers mark a
  let t := cleanTowers mark b
  let d0 := prefixGrid a (fun _ => 3)
  let t0 := prefixGrid b (fun _ => 3)
  have clipped : AppendableDelta d0 t0 := appendableDelta_truncate append 3
  have pref : ColumnPrefix d t := by
    intro q
    by_cases marked : mark q
    · obtain ⟨cut,_,reads,crystal⟩ := append.1 q
      have bound : 2 < cut := crystal 2 (foot q marked)
      refine ⟨5,by decide,fun z => ?_,fun z _ => z.isLt⟩
      by_cases low : z.val < 3
      · have eq := (reads z).trans (ite_eq_left (show z.val < cut by omega))
        simpa [d,t,cleanTowers,low,z.isLt] using eq
      · simp [d,t,cleanTowers,low,marked,z.isLt]
    · simpa [d,t,d0,t0,cleanTowers,prefixGrid,marked] using clipped.1 q
  have delta : deltaRaw d t = deltaRaw d0 t0 := by
    funext p
    by_cases fit : p.z < 5
    · by_cases low : p.z < 3
      · simp [deltaRaw,d,t,d0,t0,Grid.raw,prefixGrid,cleanTowers,fit,low]
      · by_cases h : mark p.q <;> simp [deltaRaw,d,t,d0,t0,Grid.raw,prefixGrid,cleanTowers,fit,low,h]
    · simp [deltaRaw,Grid.raw,fit]
  refine ⟨pref,columnPrefix_delta_crystal_free pref,?_⟩
  intro g hg
  rw [delta] at hg
  obtain ⟨p,hp,ground|under⟩ := clipped.2.2 g hg
  · exact ⟨p,hp,Or.inl ground⟩
  · have fit := ((occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ hg hp)).1
    have fit5 : p.z < 5 := fit
    have bound : p.z-1 < 5 := by omega
    have low : p.z-1 < 3 := by
      by_cases h : p.z-1 < 3
      · exact h
      · exact (under (by simp [t0,Grid.raw,prefixGrid,bound,h])).elim
    exact ⟨p,hp,Or.inr (by simpa [t,t0,Grid.raw,prefixGrid,cleanTowers,bound,low] using under)⟩

private theorem cleanTowers_pin_append {r x first second : Skeleton sixFive} (trace : SixFiveTwoTrace r x first second)
    (h : CleanTraceFacts r x first second) (noTop : ∀ q, x 4 q ≠ .C) :
    AppendableDelta (pin spatial (cleanTowers (fun q => pinDeletes second ⟨2,q⟩) second)) (pin spatial second) := by
  let mark := fun q => pinDeletes second ⟨2,q⟩
  let y := cleanTowers mark second
  have rawEq (p : Site 6) (low : p.z ≤ 2) : Grid.raw .empty y p = Grid.raw .empty second p :=
    (cleanTowers_read mark second p (by omega)).trans (ite_eq_left (by omega))
  have trigger (q : Fin 6) (row : Nat) (low : 3 ≤ row) (fit : row < 5) :
      Grid.raw .empty y ⟨row,q⟩ = if mark q then .C else .empty :=
    (cleanTowers_read mark second ⟨row,q⟩ fit).trans (ite_eq_right (by change ¬ row < 3; omega))
  have killed (q : Fin 6) (hit : mark q) : pinDeletes y ⟨3,q⟩ :=
    cleanTowerTopDeleted q ((trigger q 3 (by decide) (by decide)).trans (ite_eq_left hit))
      ((trigger q 4 (by decide) (by decide)).trans (ite_eq_left hit))
  have agrees (p : Site 6) (low : p.z ≤ 2) : pinDeletes y p ↔ pinDeletes second p := by
    constructor
    · apply cleanTowerAgreement 2 (by decide) rawEq _ p low
      intro q _ hi
      rw [trigger q 3 (by decide) (by decide)] at hi
      split at hi
      · assumption
      · contradiction
    · apply cleanTowerAgreement 2 (by decide) (fun v hv => (rawEq v hv).symm) _ p low
      intro q lo hi
      have hit := cleanBridgeDeleted trace h noTop q lo hi
      exact (replay65% replay_deletes_along) (show 2 < 5 by decide)
        (by simp [fused,connected,rawEq ⟨2,q⟩ (show 2 ≤ 2 by decide),lo,
          trigger q 3 (by decide) (by decide),show mark q from hit])
        (killed q hit)
  apply (replay65% replay_from_low_input) (pinInput spatial y) (pinInput spatial second)
  · rintro ⟨z,q⟩ low
    cases z with
    | zero => rfl
    | succ z =>
      have cap : z ≤ 2 := by change z+1 < 4 at low; omega
      rw [cleanPinShift _ _ _ (by omega),cleanPinShift _ _ _ (by omega),agrees ⟨z,q⟩ cap,rawEq ⟨z,q⟩ cap]
  · rintro ⟨z,q⟩ high
    change 4 ≤ z at high
    by_cases top : z = 4
    · subst z
      rw [cleanPinShift y 3 q (by decide),trigger q 3 (by decide) (by decide)]
      by_cases hit : mark q
      · rw [ite_eq_left (killed q hit)]
      · rw [ite_eq_right hit]; split <;> rfl
    · exact cleanPinSource y ⟨z,q⟩ (by change 5 ≤ z; omega)
  · intro p q low high
    cases bond : connected (pinInput spatial second) p q
    · rfl
    · have facts := bond
      simp only [connected,Bool.or_eq_true_iff,Bool.and_eq_true_iff,beq_iff_eq] at facts
      rcases facts with ⟨⟨⟨pc,qc⟩,col⟩,up|down⟩ | ⟨⟨_,same⟩,_⟩
      · have p3 : p.z = 3 := by omega
        have q4 : q.z = 4 := by omega
        have pEq : p = ⟨3,p.q⟩ := by cases p; rw [Site.mk.injEq]; exact ⟨p3,rfl⟩
        have qEq : q = ⟨4,p.q⟩ := by cases q; rw [Site.mk.injEq]; exact ⟨q4,col.symm⟩
        rw [pEq,cleanPinShift second 2 _ (by decide)] at pc
        rw [qEq,cleanPinShift second 3 _ (by decide)] at qc
        split at pc
        · contradiction
        · rename_i kept
          split at qc
          · contradiction
          · exact (kept (cleanBridgeDeleted trace h noTop _ pc qc)).elim
      · omega
      · omega
  · intro q crystal
    have raw : Grid.raw .empty (pin spatial second) ⟨4,q⟩ = .C := (cleanRead _ 4 q).trans crystal
    have eq := columnPrefix_keeps h.last.1 ⟨4,q⟩ (fun blank => Role.noConfusion (raw.symm.trans blank))
    exact noTop q ((cleanRead x 4 q).symm.trans (eq.trans raw))

/-- Absorb a deletion-free first slot into a raised root and replay the second slot with its triggers. -/
theorem sixFive_skip_clean_first {r x first second : Skeleton sixFive} (trace : SixFiveTwoTrace r x first second)
    (root : SixFiveRoot r) (anchor : x 3 0 = .C) (noTop : ∀ q, x 4 q ≠ .C)
    (clean : ¬ SixFiveLowSlot first 1) : ∃ r', SixFiveRoot r' ∧ SpatialMake r' ∧ TailForm r' x 1 := by
  let mark := fun q => pinDeletes second ⟨2,q⟩
  let tower : Fin 6 → Nat := fun q => if mark q then 4 else 0
  let z := preliftGrid65 r (first 0) (fun _ => .empty) tower
  let w := preliftGrid65 first (first 0) (fun _ => .empty) tower
  let input := pinInput spatial first
  let d : Skeleton sixFive := fun z q => input ⟨z.val,q⟩
  have h := cleanTraceFacts root trace anchor
  have foot (q : Fin 6) (hit : mark q) : second 2 q = .C :=
    (cleanRead second 2 q).symm.trans ((lift65% prelift_deleted_role) hit)
  have carries (q : Fin 6) (large : 3 ≤ tower q) : first 1 q = .C := by
    have marked : mark q := by by_cases h : mark q <;> simp [tower,h] at large ⊢
    have hit := stackAppend_crystal_source trace.between 2 q (foot q marked)
    exact (cleanRead first 1 q).symm.trans
      (pin_crystal_origin_unbroken first ⟨2,q⟩ (show 2 < 5 by decide) ((cleanRead _ 2 q).trans hit)).2.1
  have floor (q : Fin 6) (live : r 0 q ≠ .empty) : first 0 q ≠ .empty := by
    have old : Grid.raw .empty r ⟨0,q⟩ ≠ .empty := fun blank => live ((cleanRead r 0 q).symm.trans blank)
    have kept := columnPrefix_keeps h.firstAppend.1 ⟨0,q⟩ old
    exact fun blank => old (kept.symm.trans ((cleanRead first 0 q).trans blank))
  obtain ⟨raised,built⟩ := sixFive_prelift_root root (first 0) (fun _ => .empty) tower hasCornerDonors65
    (fun _ => by decide) floor
    (fun q high => stackAppend_crystal_source trace.before 1 q (carries q high)) (liveRaised65 r _ _ _ h.rootC)
  have cleanReadShift (row : Nat) (low : row ≤ 1) (q : Fin 6) :
      input ⟨row+1,q⟩ = Grid.raw .empty first ⟨row,q⟩ :=
    (lift65% prelift_input_keeps) first row q (by omega) (fun hit => clean ⟨⟨row,q⟩,hit,low⟩)
  have eq : w = cleanTowers mark d := by
    funext i q
    have rows : ∀ j : Fin 5, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by decide
    rcases rows i with rfl | rfl | rfl | rfl | rfl
    · change (if first 0 q = .empty then Role.empty else .P) = (if first 0 q != .empty then .P else .empty)
      by_cases h : first 0 q = .empty <;> simp [h]
    · exact (cleanReadShift 0 (by decide) q).symm
    · exact (cleanReadShift 1 (by decide) q).symm
    · change (if 3 ≤ tower q then Role.C else .empty) = (if mark q then .C else .empty)
      by_cases h : mark q <;> simp [tower,h]
    · change (if 4 ≤ tower q then Role.C else .empty) = (if mark q then .C else .empty)
      by_cases h : mark q <;> simp [tower,h]
  have arrivals := sixFive_pin_low_arrivals (.zero trace.before) root.made_and_inv.1 h.firstInv.1 (i := 0) (by decide) clean
  have trim := appendableDelta_trans arrivals (appendableDelta_truncate h.between 3)
  have raisedTrim := cleanTowers_append mark trim (show ∀ q, mark q → prefixGrid second (fun _ => 3) 2 q = .C from foot)
  have trimEq (a : Skeleton sixFive) : cleanTowers mark (prefixGrid a (fun _ => 3)) = cleanTowers mark a := by
    funext z q
    by_cases low : z.val < 3 <;> simp [cleanTowers,prefixGrid,low]
  rw [trimEq,trimEq,← eq] at raisedTrim
  have step := appendableDelta_trans (raisedAppend65 h.firstAppend (fun _ => .empty) tower carries) raisedTrim
  have before := (sixFive_stackAppend_iff_appendable _ _ raised.stableInv).mpr step
  have startMade := stackAppend_preserves_spatialMake built before
  have right := appendableDelta_trans (cleanTowers_pin_append trace h noTop) h.last
  exact ⟨z,raised,built,.step (.zero before)
    ((stackAppend_iff_appendable _ _ (sixFive_pin_K_of_A _ (spatialMake_implies_A _ startMade))).mpr right)⟩

private def cleanArrival (first second : Skeleton sixFive) (q : Fin 6) : Role :=
  if first 0 q = .empty then second 0 q else .empty
private def cleanFirstTower (first : Skeleton sixFive) (q : Fin 6) : Nat :=
  if pinDeletes first ⟨1,q⟩ then 4 else 0
private def pruneClean65 (a : Skeleton sixFive) (drop : Fin 6 → Bool) : Skeleton sixFive :=
  fun z q => if z.val = 2 ∧ drop q = true then .empty else a z q
private def cleanSecondStart (r first second : Skeleton sixFive) : Skeleton sixFive :=
  pruneClean65 (preliftGrid65 r (first 0) (cleanArrival first second) (cleanFirstTower first))
    (sixFiveDropMoving first second)

private theorem cleanMarked {first second : Skeleton sixFive} {q : Fin 6}
    (h : sixFiveDropMoving first second q = true) : first 0 q = .empty ∧ first 1 q = .N ∧ second 0 q ≠ .empty :=
  of_decide_eq_true h
private theorem cleanTowerMarked (first : Skeleton sixFive) (q : Fin 6) :
    3 ≤ cleanFirstTower first q ↔ pinDeletes first ⟨1,q⟩ := by
  by_cases h : pinDeletes first ⟨1,q⟩ <;> simp [cleanFirstTower,h]

private theorem cleanArrival_noC {first second : Skeleton sixFive} (between : StackAppend (pin spatial first) second)
    (q : Fin 6) : cleanArrival first second q ≠ .C := by
  by_cases h : first 0 q = .empty
  · intro hit
    have crystal := stackAppend_crystal_source between 0 q ((show cleanArrival first second q = second 0 q from ite_eq_left h).symm.trans hit)
    exact (Nat.lt_irrefl 0) (pin_crystal_origin first ⟨0,q⟩ (show 0 < 5 by decide)
      ((cleanRead _ 0 q).trans crystal)).1
  · simp [cleanArrival,h]

private theorem cleanPruneRead (a : Skeleton sixFive) (drop : Fin 6 → Bool) (p : Site 6) :
    Grid.raw .empty (pruneClean65 a drop) p =
      if p.z = 2 ∧ drop p.q = true then .empty else Grid.raw .empty a p := by
  by_cases fit : p.z < 5
  · simp [pruneClean65,Grid.raw,fit]
  · have notTwo : p.z ≠ 2 := by omega
    simp [Grid.raw,fit,notTwo]

private theorem cleanLiftFoot {a : Skeleton sixFive} (rules : A a) (q : Fin 6)
    (role : a 1 q = .P ∨ a 1 q = .C) : a 0 q ≠ .empty := by
  rcases role with needle | crystal
  · exact (supportedPins_iff _ _).mp ((admissible_iff_column_rules a).mp rules).1
      0 (by decide) q ((cleanRead a 1 q).trans needle) (by decide)
  · exact (lift65% prelift_rowOne_foot) a rules q ((cleanRead a 1 q).trans crystal)

private def cleanUp (p : Site 6) : Site 6 := {p with z := p.z+1}
private def cleanDown (p : Site 6) : Site 6 := {p with z := p.z-1}

private theorem fuseTranslate65 (a b : Raw 6 Role) (p q : Site 6)
    (pC : b (cleanUp p) = .C ↔ a p = .C) (qC : b (cleanUp q) = .C ↔ a q = .C) :
    fused b (cleanUp p) (cleanUp q) = fused a p q := by
  have shift (i j : Nat) : (i+1 == j+1) = (i == j) := Bool.eq_iff_iff.mpr (by simp [beq_iff_eq])
  have shape (raw : Raw 6 Role) (s t : Site 6) : fused raw s t = true ↔
      raw s = .C ∧ raw t = .C ∧ ((s.q == t.q && (s.z+1 == t.z || t.z+1 == s.z)) ||
        (s.z == t.z && ringAdjacent s.q t.q)) = true := by
    by_cases hs : raw s = .C <;> by_cases ht : raw t = .C <;> simp [fused,connected,hs,ht]
  apply Bool.eq_iff_iff.mpr
  rw [shape,shape,pC,qC]
  simp only [cleanUp,shift]

private theorem cleanShiftDeletions {first second : Skeleton sixFive}
    (between : StackAppend (pin spatial first) second) (p : Site 6) (low : p.z ≤ 1) :
    pinDeletes (cleanSecondStart first first second) (cleanUp p) ↔ pinDeletes first p := by
  let y := cleanSecondStart first first second
  let a := Grid.raw .empty first
  let b := Grid.raw .empty y
  have floor (q : Fin 6) : b ⟨0,q⟩ ≠ .C := by
    change (if first 0 q = .empty then cleanArrival first second q else Role.P) ≠ .C
    split
    · exact cleanArrival_noC between q
    · decide
  have rowOne (q : Fin 6) : b ⟨1,q⟩ = a ⟨0,q⟩ := rfl
  have rowTwo (q : Fin 6) : b ⟨2,q⟩ = if sixFiveDropMoving first second q then .empty else a ⟨1,q⟩ := by
    change (if 2 = (2 : Nat) ∧ sixFiveDropMoving first second q = true then Role.empty else first 1 q) = _
    simp only [true_and]
    rfl
  have cEq (p : Site 6) (lo : p.z ≤ 1) : b (cleanUp p) = .C ↔ a p = .C := by
    obtain ⟨z,q⟩ := p
    have rows : z = 0 ∨ z = 1 := by change z ≤ 1 at lo; omega
    rcases rows with rfl | rfl
    · exact Iff.rfl
    · change b ⟨2,q⟩ = .C ↔ a ⟨1,q⟩ = .C
      rw [rowTwo]
      cases d : sixFiveDropMoving first second q
      · simp
      · have old : a ⟨1,q⟩ = .N := (cleanMarked d).2.1
        simp [old]
  have towerRead (row : Nat) (q : Fin 6) (r : row = 3 ∨ row = 4) :
      b ⟨row,q⟩ = if pinDeletes first ⟨1,q⟩ then .C else .empty := by
    rcases r with rfl | rfl <;> by_cases h : pinDeletes first ⟨1,q⟩ <;> simp [b,y,cleanSecondStart,pruneClean65,
      preliftGrid65,cleanFirstTower,Grid.raw,h]
  have triggered (q : Fin 6) (deleted : pinDeletes first ⟨1,q⟩) : pinDeletes y ⟨2,q⟩ := by
    have c3 := (towerRead 3 q (Or.inl rfl)).trans (ite_eq_left deleted)
    have c4 := (towerRead 4 q (Or.inr rfl)).trans (ite_eq_left deleted)
    have c2 := (cEq ⟨1,q⟩ (show 1 ≤ 1 by decide)).mpr ((lift65% prelift_deleted_role) deleted)
    exact (replay65% replay_deletes_along) (show 2 < 5 by decide)
      ((replay65% replay_fused_vertical) b 2 q c2 c3) (cleanTowerTopDeleted q c3 c4)
  constructor
  · have transfer (s : Site 6) (pos : 0 < s.z) (lo : s.z ≤ 2) (del : pinDeletes y s) : pinDeletes first (cleanDown s) := by
      obtain ⟨g,hg,hs⟩ := del
      obtain ⟨group,top⟩ := List.mem_filter.mp hg
      obtain ⟨t,ht,endAt⟩ := List.any_eq_true.mp top
      have level : t.z = 4 := beq_iff_eq.mp endAt
      have path := (replay65% replay_fusion_path) b group hs ht
      clear hs ht
      unfold ConnectedIn at path
      induction path with
      | seed _ stop => have := congrArg Site.z (of_decide_eq_true stop); omega
      | @step u v hu edge rest ih =>
        have cv := ((replay65% replay_crystal_domain) (reaches_domain rest)).2
        have vPos : 0 < v.z := by
          by_cases h : v.z = 0
          · have eq : v = ⟨0,v.q⟩ := by cases v; rw [Site.mk.injEq]; exact ⟨h,rfl⟩
            exact (floor v.q (eq ▸ cv)).elim
          · omega
        by_cases vLow : v.z ≤ 2
        · have upU : cleanUp (cleanDown u) = u := by
            have h : u.z-1+1 = u.z := by omega
            cases u; rw [Site.mk.injEq]; exact ⟨h,rfl⟩
          have upV : cleanUp (cleanDown v) = v := by
            have h : v.z-1+1 = v.z := by omega
            cases v; rw [Site.mk.injEq]; exact ⟨h,rfl⟩
          have link := fuseTranslate65 a b (cleanDown u) (cleanDown v)
            (cEq _ (by change u.z-1 ≤ 1; omega)) (cEq _ (by change v.z-1 ≤ 1; omega))
          rw [upU,upV,edge] at link
          exact (replay65% replay_deletes_along) (show (cleanDown u).z < 5 by change u.z-1 < 5; omega)
            link.symm (ih vPos vLow)
        · obtain ⟨up,col⟩ := (replay65% replay_fused_up) edge (by omega)
          have uRow : u.z = 2 := by omega
          have vRow : v.z = 3 := by omega
          have down : u.z-1 = 1 := by omega
          have uEq : cleanDown u = ⟨1,u.q⟩ := by cases u; rw [Site.mk.injEq]; exact ⟨down,rfl⟩
          have vEq : v = ⟨3,u.q⟩ := by cases v; rw [Site.mk.injEq]; exact ⟨vRow,col⟩
          rw [vEq,towerRead 3 u.q (Or.inl rfl)] at cv
          rw [uEq]
          split at cv
          · assumption
          · contradiction
    intro del
    have downUp : cleanDown (cleanUp p) = p := by cases p; simp [cleanDown,cleanUp]
    exact downUp ▸ transfer (cleanUp p) (by change 0 < p.z+1; omega) (by change p.z+1 ≤ 2; omega) del
  · rintro ⟨g,hg,hp⟩
    obtain ⟨group,top⟩ := List.mem_filter.mp hg
    obtain ⟨t,ht,endAt⟩ := List.any_eq_true.mp top
    have level : t.z = 4 := beq_iff_eq.mp endAt
    have path := (replay65% replay_fusion_path) a group hp ht
    clear ht
    unfold ConnectedIn at path
    induction path with
    | seed _ stop => have := congrArg Site.z (of_decide_eq_true stop); omega
    | @step u v hu edge rest ih =>
      by_cases vLow : v.z ≤ 1
      · have link := fuseTranslate65 a b u v (cEq u low) (cEq v vLow)
        rw [edge] at link
        exact (replay65% replay_deletes_along) (show (cleanUp u).z < 5 by change u.z+1 < 5; omega) link
          (ih vLow (fusionGroups_closed_at_edge a 5 group hp ((replay65% replay_crystal_domain) (reaches_domain rest)).1
            (fused_symmetric a u v ▸ edge)))
      · obtain ⟨up,_⟩ := (replay65% replay_fused_up) edge (by omega)
        have row : u.z = 1 := by omega
        have eq : u = ⟨1,u.q⟩ := by cases u; rw [Site.mk.injEq]; exact ⟨row,rfl⟩
        have del : pinDeletes first u := ⟨g,hg,hp⟩
        rw [eq] at del ⊢
        exact triggered u.q del

local macro "shift65%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.SixFiveShift 0 |>.str "TMAM" |>.str n.getId.toString)

private theorem cleanSecondGround {first second : Skeleton sixFive} (pref : ColumnPrefix (pin spatial first) second)
    (q : Fin 6) (live : pin spatial first 0 q ≠ .empty) : second 0 q = pin spatial first 0 q := by
  have raw : Grid.raw .empty (pin spatial first) ⟨0,q⟩ ≠ .empty := fun h => live ((cleanRead _ 0 q).symm.trans h)
  exact (cleanRead second 0 q).symm.trans ((columnPrefix_keeps pref ⟨0,q⟩ raw).trans (cleanRead _ 0 q))
private theorem cleanGroundPin {first second : Skeleton sixFive} (pref : ColumnPrefix (pin spatial first) second)
    (rules : A first) (q : Fin 6) (live : first 0 q ≠ .empty) : second 0 q = .P := by
  have needle : pin spatial first 0 q = .P := (pin_ground_pin_iff_of_A first rules q).mpr live
  exact (cleanSecondGround pref q (fun blank => Role.noConfusion (needle.symm.trans blank))).trans needle
private theorem cleanFloor {first second : Skeleton sixFive} (pref : ColumnPrefix (pin spatial first) second)
    (rules : A first) (q : Fin 6) : cleanSecondStart first first second 0 q = second 0 q := by
  change (if first 0 q = .empty then cleanArrival first second q else Role.P) = second 0 q
  by_cases h : first 0 q = .empty
  · simp [cleanArrival,h]
  · exact (ite_eq_right h).trans (cleanGroundPin pref rules q h).symm

private theorem cleanSecondInput {first second : Skeleton sixFive} (chain : StackAppend (pin spatial first) second)
    (rules : A first) (q : Fin 6) :
    let a := pinInput spatial first
    let b := pinInput spatial (cleanSecondStart first first second)
    b ⟨0,q⟩ = pinInput spatial second ⟨0,q⟩ ∧ b ⟨1,q⟩ = second 0 q ∧ b ⟨2,q⟩ = a ⟨1,q⟩ ∧
    b ⟨3,q⟩ = (if !sixFiveDropMoving first second q then a ⟨2,q⟩ else .empty) ∧ b ⟨4,q⟩ = .empty := by
  let y := cleanSecondStart first first second
  have floor := cleanFloor (stackAppend_columnPrefix (sixFive_pin_K_of_A first rules) chain) rules q
  have one : Grid.raw .empty y ⟨1,q⟩ = Grid.raw .empty first ⟨0,q⟩ := rfl
  have two : Grid.raw .empty y ⟨2,q⟩ = if !sixFiveDropMoving first second q then Grid.raw .empty first ⟨1,q⟩ else .empty := by
    change (if (2 : Nat) = 2 ∧ sixFiveDropMoving first second q = true then Role.empty else first 1 q) = _
    cases sixFiveDropMoving first second q <;> simp <;> rfl
  have safe : ¬ pinDeletes y ⟨0,q⟩ := by
    intro deleted
    have c := (cleanRead y 0 q).symm.trans ((lift65% prelift_deleted_role) deleted)
    change (if first 0 q = .empty then cleanArrival first second q else Role.P) = .C at c
    split at c
    · exact cleanArrival_noC chain q c
    · contradiction
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [(lift65% prelift_pinInput_floor),(lift65% prelift_pinInput_floor),floor]
  · exact ((lift65% prelift_input_keeps) y 0 q (by decide) safe).trans ((cleanRead y 0 q).trans floor)
  · rw [cleanPinShift y 1 q (by decide),cleanPinShift first 0 q (by decide),one,
      show pinDeletes y ⟨1,q⟩ ↔ pinDeletes first ⟨0,q⟩ from cleanShiftDeletions chain ⟨0,q⟩ (show 0 ≤ 1 by decide)]
  · rw [cleanPinShift y 2 q (by decide),cleanPinShift first 1 q (by decide),two,
      show pinDeletes y ⟨2,q⟩ ↔ pinDeletes first ⟨1,q⟩ from cleanShiftDeletions chain ⟨1,q⟩ (show 1 ≤ 1 by decide)]
    cases sixFiveDropMoving first second q <;> simp
  · rw [cleanPinShift y 3 q (by decide)]
    have at3 : Grid.raw .empty y ⟨3,q⟩ = if pinDeletes first ⟨1,q⟩ then .C else .empty := by
      change (if 3 ≤ cleanFirstTower first q then Role.C else .empty) = _
      by_cases h : pinDeletes first ⟨1,q⟩ <;> simp [cleanFirstTower,h]
    have at4 : Grid.raw .empty y ⟨4,q⟩ = if pinDeletes first ⟨1,q⟩ then .C else .empty := by
      change (if 4 ≤ cleanFirstTower first q then Role.C else .empty) = _
      by_cases h : pinDeletes first ⟨1,q⟩ <;> simp [cleanFirstTower,h]
    by_cases h : pinDeletes first ⟨1,q⟩
    · rw [ite_eq_left (cleanTowerTopDeleted q (at3.trans (ite_eq_left h)) (at4.trans (ite_eq_left h)))]
    · rw [at3,ite_eq_right h]; split <;> rfl

private def cleanFixed (a : Raw 6 Role) (p : Site 6) : Prop :=
  p ∈ (stationaryGroups (adhesionGroups a 5)).flatten
private theorem cleanFixedPair {a : Raw 6 Role} {p : Site 6} (hf : cleanFixed a p) :
    (p,p) ∈ settlement a 5 [] := by
  obtain ⟨g,hg,hp⟩ := List.mem_flatten.mp hf
  exact settlement_keeps_fixed a 5 [] hg hp

private theorem cleanOldLive {first : Skeleton sixFive} {z : Nat} {q : Fin 6} (fit : z < 4)
    (live : pinInput spatial first ⟨z+1,q⟩ ≠ .empty) : Grid.raw .empty first ⟨z,q⟩ ≠ .empty := by
  rw [cleanPinShift first z q fit] at live
  split at live
  · contradiction
  · exact live

private theorem cleanOldLowFixed (first : Skeleton sixFive) (p : Site 6) (low : p.z < 2)
    (live : pinInput spatial first p ≠ .empty) : cleanFixed (pinInput spatial first) p := by
  obtain ⟨row,q⟩ := p
  have rows : row = 0 ∨ row = 1 := by change row < 2 at low; omega
  rcases rows with rfl | rfl
  · exact (lift65% prelift_ground_fixed) _ q live
  · have old : first 0 q ≠ .empty := cleanOldLive (by decide : 0 < 4) live
    have ground := (lift65% prelift_ground_fixed) (pinInput spatial first) q (by
      rw [(replay65% replay_pinInput_floor),ite_eq_right old]; decide)
    exact (lift65% prelift_above_fixed) _ 0 q (by decide) ground live

private theorem cleanOldCbase (first : Skeleton sixFive) (rules : A first) (q : Fin 6)
    (crystal : pinInput spatial first ⟨2,q⟩ = .C) : pinInput spatial first ⟨1,q⟩ ≠ .empty := by
  rw [cleanPinShift first 1 q (by decide)] at crystal
  split at crystal
  · contradiction
  · rename_i kept
    exact fun blank => (cleanLiftFoot rules q (Or.inr ((cleanRead first 1 q).symm.trans crystal)))
      ((cleanRead first 0 q).symm.trans (((lift65% prelift_input_keeps) first 0 q (by decide)
        ((lift65% prelift_lift_below_crystal) first q kept crystal)).symm.trans blank))

private theorem cleanNewLowFixed {first second : Skeleton sixFive} (pref : ColumnPrefix (pin spatial first) second)
    (rules : A first) (b : Raw 6 Role)
    (reads : ∀ q, b ⟨0,q⟩ = pinInput spatial second ⟨0,q⟩ ∧ b ⟨1,q⟩ = second 0 q ∧
      b ⟨2,q⟩ = pinInput spatial first ⟨1,q⟩) (p : Site 6) (low : p.z < 3) (live : b p ≠ .empty) : cleanFixed b p := by
  obtain ⟨row,q⟩ := p
  have rows : row = 0 ∨ row = 1 ∨ row = 2 := by change row < 3 at low; omega
  have firstTwo (present : second 0 q ≠ .empty) : cleanFixed b ⟨1,q⟩ := by
    have fixed := (lift65% prelift_ground_fixed) b q (by rw [(reads q).1,(replay65% replay_pinInput_floor),ite_eq_right present]; decide)
    exact (lift65% prelift_above_fixed) b 0 q (by decide) fixed (fun h => present ((reads q).2.1.symm.trans h))
  rcases rows with rfl | rfl | rfl
  · exact (lift65% prelift_ground_fixed) b q live
  · exact firstTwo (fun h => live ((reads q).2.1.trans h))
  · have old : first 0 q ≠ .empty := cleanOldLive (by decide : 0 < 4) (fun h => live ((reads q).2.2.trans h))
    have needle := cleanGroundPin pref rules q old
    exact (lift65% prelift_above_fixed) b 1 q (by decide) (firstTwo (fun h => Role.noConfusion (needle.symm.trans h))) live

private theorem cleanOldNoFloor {first second : Skeleton sixFive}
    (chain : StackAppend (pin spatial first) second) (rules : A first) {q : Fin 6} {d : Site 6}
    (pair : (d,⟨2,q⟩) ∈ settlement (pinInput spatial first) 5 []) :
    (!sixFiveDropMoving first second q) = true ↔ 0 < d.z := by
  let a := pinInput spatial first
  have pref := stackAppend_columnPrefix (sixFive_pin_K_of_A first rules) chain
  have column : d.q = q := settlement_column a 5 [] pair
  cases flag : sixFiveDropMoving first second q
  · simp only [Bool.not_false, true_iff]
    apply Nat.pos_of_ne_zero
    intro zero
    have eq : d = ⟨0,q⟩ := by cases d; rw [Site.mk.injEq]; exact ⟨zero,column⟩
    have floorPair : ((⟨0,q⟩ : Site 6),⟨2,q⟩) ∈ settlement a 5 [] := eq ▸ pair
    have gap : first 0 q = .empty := by
      apply Classical.byContradiction
      intro live
      have at0 := (lift65% prelift_ground_fixed) a q (by change pinInput spatial first ⟨0,q⟩ ≠ .empty; rw [(replay65% replay_pinInput_floor),ite_eq_right live]; decide)
      exact Nat.noConfusion (congrArg Site.z (settlement_unique_origin a 5 [] floorPair (cleanFixedPair at0)))
    have old : first 1 q ≠ .empty := cleanOldLive (by decide : 1 < 4)
      ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source a 5 floorPair)).2
    have normal : first 1 q = .N := by
      cases h : first 1 q with
      | empty => exact (old h).elim
      | N => rfl
      | C => exact (cleanLiftFoot rules q (Or.inr h) gap).elim
      | P => exact (cleanLiftFoot rules q (Or.inl h) gap).elim
    have liveRaw := ((occupied_iff _ _ _).mp (collapse_read_origin sixFive a 5 floorPair (show 0 < 5 by decide)).1).2
    have live := columnPrefix_keeps pref ⟨0,q⟩ liveRaw
    have marked : sixFiveDropMoving first second q = true := decide_eq_true ⟨gap,normal,fun h =>
      liveRaw (live.symm.trans ((cleanRead second 0 q).trans h))⟩
    exact Bool.noConfusion (flag.symm.trans marked)
  · obtain ⟨gap,normal,arrives⟩ := cleanMarked flag
    have atFloor := (shift65% shift_ground_origin) pref q gap normal arrives
    have zero := congrArg Site.z (settlement_unique_destination a 5 [] pair atFloor)
    change d.z = 0 at zero
    simp [zero]

private theorem cleanTopClosed {first second : Skeleton sixFive} (chain : StackAppend (pin spatial first) second)
    (rules : A first) (q w : Fin 6) (kept : (!sixFiveDropMoving first second q) = true)
    (edge : connected (pinInput spatial first) ⟨2,q⟩ ⟨2,w⟩ = true) : (!sixFiveDropMoving first second w) = true := by
  by_cases marked : sixFiveDropMoving first second w = true
  · let a := pinInput spatial first
    have wN := (shift65% moving_input_N) first w (cleanMarked marked).2.1
    change connected a ⟨2,q⟩ ⟨2,w⟩ = true at edge
    have facts : (a ⟨2,q⟩ != .empty && a ⟨2,q⟩ != .P && ringAdjacent q w) = true := by
      simpa [connected,show a ⟨2,w⟩ = .N from wN] using edge
    have near : ringAdjacent w q = true := by
      simpa only [ringAdjacent,Bool.or_comm] using (Bool.and_eq_true_iff.mp facts).2
    have closed := sixFive_dropMoving_horizontal chain rules marked q near
    change (pinInput spatial first ⟨1+1,q⟩ != .empty && pinInput spatial first ⟨1+1,q⟩ != .P &&
      ringAdjacent q w) = true at facts
    rw [cleanPinShift first 1 q (by decide)] at facts
    split at facts
    · contradiction
    · rename_i safe
      have raw : Grid.raw .empty first ⟨1,q⟩ = first 1 q := cleanRead first 1 q
      rw [raw] at facts
      cases role : first 1 q with
      | empty => simp [role] at facts
      | P => simp [role] at facts
      | N => simp [closed.1 role] at kept
      | C => exact (safe (closed.2 role)).elim
  · simp [Bool.eq_false_iff.mpr marked]

private theorem cleanTopOrigin (a : Raw 6 Role) (p : Site 6) (pos : 0 < p.z) (cap : p.z < 5)
    (live : a p ≠ .empty) (fixed : ∀ s, s.z < p.z → a s ≠ .empty → cleanFixed a s)
    (foot : a p = .C → a ⟨p.z-1,p.q⟩ ≠ .empty) : ∃ d, (d,p) ∈ settlement a 5 [] := by
  have occ := (occupied_iff a 5 p).mpr ⟨cap,live⟩
  by_cases crystal : a p = .C
  · have under := fixed ⟨p.z-1,p.q⟩ (by change p.z-1 < p.z; omega) (foot crystal)
    have eq : (⟨p.z-1+1,p.q⟩ : Site 6) = p := by
      have row : p.z-1+1 = p.z := by omega
      cases p; rw [Site.mk.injEq]; exact ⟨row,rfl⟩
    exact ⟨p,cleanFixedPair (eq ▸ stationary_cell_above a 5 _ _ under (eq.symm ▸ occ))⟩
  · exact settlement_noncrystal_origin a 5 [] occ crystal (fun _ h => (List.not_mem_nil h).elim)

private theorem cleanTopLifts {first second : Skeleton sixFive} (chain : StackAppend (pin spatial first) second)
    (rules : A first) {b : Raw 6 Role}
    (read : ∀ q, b ⟨0,q⟩ = pinInput spatial second ⟨0,q⟩ ∧ b ⟨1,q⟩ = second 0 q ∧
      b ⟨2,q⟩ = pinInput spatial first ⟨1,q⟩ ∧
      b ⟨3,q⟩ = (if !sixFiveDropMoving first second q then pinInput spatial first ⟨2,q⟩ else .empty))
    {d e : Site 6} {q : Fin 6} (kept : (!sixFiveDropMoving first second q) = true)
    (old : (d,⟨2,q⟩) ∈ settlement (pinInput spatial first) 5 [])
    (new : (e,⟨3,q⟩) ∈ settlement b 5 []) : e = cleanUp d := by
  let a := pinInput spatial first
  have pref := stackAppend_columnPrefix (sixFive_pin_K_of_A first rules) chain
  have copy := fun w => (read w).2.2.2
  have paths := fun w => sixFive_shift_top_paths (show 2+1 < 5 by decide) copy (cleanTopClosed chain rules) q w kept
  refine sixFive_shift_top_landing old new (by decide) ((cleanOldNoFloor chain rules old).mp kept)
    (fun p hp lo => cleanOldLowFixed first p lo ((occupied_iff _ _ _).mp hp).2)
    (fun p hp lo => cleanNewLowFixed pref rules b (fun q => ⟨(read q).1,(read q).2.1,(read q).2.2.1⟩) p lo
      ((occupied_iff _ _ _).mp hp).2) (cleanOldCbase first rules) ?_ paths ?_
  · intro w crystal
    rw [copy w] at crystal
    split at crystal
    · exact fun h => cleanOldCbase first rules w crystal ((read w).2.2.1.symm.trans h)
    · contradiction
  · intro w path z under
    have rows : z = 0 ∨ z = 1 := by omega
    rcases rows with rfl | rfl
    · have live : a ⟨2,w⟩ ≠ .empty := ((occupied_iff _ _ _).mp (List.mem_filter.mp (reaches_domain
        (connectedIn_symm (fun s t edge => connected_symmetric a s t ▸ edge) path))).1).2
      have keeps : (!sixFiveDropMoving first second w) = true := by
        have moved := (paths w).mp path
        have nz := ((occupied_iff _ _ _).mp (List.mem_filter.mp (reaches_domain
          (connectedIn_symm (fun s t edge => connected_symmetric b s t ▸ edge) moved))).1).2
        by_cases flag : (!sixFiveDropMoving first second w) = true
        · exact flag
        · exact (nz ((copy w).trans (ite_eq_right flag))).elim
      rw [(read w).2.1,(replay65% replay_pinInput_floor)]
      by_cases gap : first 0 w = .empty
      · have oldLive : first 1 w ≠ .empty := cleanOldLive (by decide : 1 < 4) live
        have normal : first 1 w = .N := by
          cases h : first 1 w with
          | empty => exact (oldLive h).elim
          | N => rfl
          | C => exact (cleanLiftFoot rules w (Or.inr h) gap).elim
          | P => exact (cleanLiftFoot rules w (Or.inl h) gap).elim
        have noArrival : second 0 w = .empty := Classical.byContradiction (fun present => by
          have marked : sixFiveDropMoving first second w = true := decide_eq_true ⟨gap,normal,present⟩
          simp [marked] at keeps)
        simp [gap,noArrival]
      · simp [gap,cleanGroundPin pref rules w gap]
    · rw [(read w).2.2.1]

private def cleanLowPairs (a : Raw 6 Role) : List (Site 6 × Site 6) :=
  (settlement a 5 []).filter (fun entry => entry.2.z ≤ 2)
private def cleanLowGrid (a : Raw 6 Role) : Skeleton sixFive :=
  fun z q => select .empty a (cleanLowPairs a) ⟨z.val,q⟩
private theorem cleanLowRead {a : Raw 6 Role} {d s : Site 6} (pair : (d,s) ∈ settlement a 5 [])
    (low : s.z ≤ 2) : select .empty a (cleanLowPairs a) d = a s := by
  have member : (d,s) ∈ cleanLowPairs a := List.mem_filter.mpr ⟨pair,decide_eq_true low⟩
  unfold select
  split
  · rename_i missing
    exact ((List.find?_eq_none.mp missing) _ member (by simp)).elim
  · rename_i entry found
    have dest : entry.1 = d := by simpa using List.find?_some found
    have read : (d,entry.2) ∈ settlement a 5 [] := by
      rw [← dest]
      exact (List.mem_filter.mp (List.mem_of_find?_eq_some found)).1
    rw [settlement_unique_origin a 5 [] read pair]

private theorem cleanNewCollapse {first second : Skeleton sixFive}
    (chain : StackAppend (pin spatial first) second) (rules : A first) :
    pin spatial (cleanSecondStart first first second) =
      raiseWithFloor (cleanLowGrid (pinInput spatial first)) (fun q => pinInput spatial second ⟨0,q⟩) (second 0) := by
  let a := pinInput spatial first
  let y := cleanSecondStart first first second
  let b := pinInput spatial y
  let pref := stackAppend_columnPrefix (sixFive_pin_K_of_A first rules) chain
  have data (q : Fin 6) :
      b ⟨0,q⟩ = pinInput spatial second ⟨0,q⟩ ∧ b ⟨1,q⟩ = second 0 q ∧ b ⟨2,q⟩ = a ⟨1,q⟩ ∧
      b ⟨3,q⟩ = (if !sixFiveDropMoving first second q then a ⟨2,q⟩ else .empty) ∧ b ⟨4,q⟩ = .empty :=
    cleanSecondInput chain rules q
  have lowNew (s : Site 6) (low : s.z < 3) (live : b s ≠ .empty) : cleanFixed b s :=
    cleanNewLowFixed pref rules b (fun q => ⟨(data q).1,(data q).2.1,(data q).2.2.1⟩) s low live
  have sourceNew {e s : Site 6} (pair : (e,s) ∈ settlement b 5 []) : s.z < 4 := by
    have ⟨fit,live⟩ := (occupied_iff _ _ _).mp (settlement_preserves_occupied_source b 5 pair)
    by_cases h : s.z < 4
    · exact h
    · have row : s.z = 4 := by omega
      have eq : s = ⟨4,s.q⟩ := by cases s; rw [Site.mk.injEq]; exact ⟨row,rfl⟩
      exact (live ((congrArg b eq).trans (data s.q).2.2.2.2)).elim
  have copy (q : Fin 6) (keep : (!sixFiveDropMoving first second q) = true) : b ⟨3,q⟩ = a ⟨2,q⟩ :=
    (data q).2.2.2.1.trans (ite_eq_left keep)
  have pairOld (q : Fin 6) (live : a ⟨2,q⟩ ≠ .empty) : ∃ d, (d,⟨2,q⟩) ∈ settlement a 5 [] :=
    cleanTopOrigin a ⟨2,q⟩ (show 0 < 2 by decide) (show 2 < 5 by decide) live (cleanOldLowFixed first) (cleanOldCbase first rules q)
  have pairNew (q : Fin 6) (keep : (!sixFiveDropMoving first second q) = true) (live : a ⟨2,q⟩ ≠ .empty) :
      ∃ e, (e,⟨3,q⟩) ∈ settlement b 5 [] :=
    cleanTopOrigin b ⟨3,q⟩ (show 0 < 3 by decide) (show 3 < 5 by decide) (fun h => live ((copy q keep).symm.trans h)) lowNew
      (fun c h => cleanOldCbase first rules q ((copy q keep).symm.trans c) ((data q).2.2.1.symm.trans h))
  have lift (q : Fin 6) (keep : (!sixFiveDropMoving first second q) = true) {d e : Site 6}
      (old : (d,⟨2,q⟩) ∈ settlement a 5 []) (new : (e,⟨3,q⟩) ∈ settlement b 5 []) : e = cleanUp d :=
    cleanTopLifts chain rules (fun q => ⟨(data q).1,(data q).2.1,(data q).2.2.1,(data q).2.2.2.1⟩) keep old new
  have back {e : Site 6} (q : Fin 6) (new : (e,⟨3,q⟩) ∈ settlement b 5 []) :
      ∃ d, (d,⟨2,q⟩) ∈ settlement a 5 [] ∧ e = cleanUp d ∧ 0 < d.z ∧ b ⟨3,q⟩ = a ⟨2,q⟩ := by
    have live := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source b 5 new)).2
    have keep : (!sixFiveDropMoving first second q) = true := by
      by_cases h : (!sixFiveDropMoving first second q) = true
      · exact h
      · exact (live ((data q).2.2.2.1.trans (ite_eq_right h))).elim
    obtain ⟨d,old⟩ := pairOld q (fun blank => live ((copy q keep).trans blank))
    exact ⟨d,old,lift q keep old new,(cleanOldNoFloor chain rules old).mp keep,copy q keep⟩
  have oldLow (s : Site 6) (low : s.z < 2) (live : a s ≠ .empty) : cleanFixed a s := cleanOldLowFixed first s low live
  have oldFloor (q : Fin 6) {d : Site 6} (old : (d,⟨2,q⟩) ∈ settlement a 5 []) :
      0 < d.z → (!sixFiveDropMoving first second q) = true := (cleanOldNoFloor chain rules old).mpr
  change collapse sixFive .empty id b 5 [] =
    raiseWithFloor (cleanLowGrid a) (fun q => pinInput spatial second ⟨0,q⟩) (second 0)
  clear_value a b
  have lowRead (q : Fin 6) (j : Nat) (low : j < 2) :
      select .empty b (settlement b 5 []) ⟨j,q⟩ = b ⟨j,q⟩ := by
    apply oneSlotEq (b := b ⟨j,q⟩)
    · intro live
      obtain ⟨s,pair,value⟩ := select_origin Role.empty b (settlement b 5 []) (p := ⟨j,q⟩) live
      by_cases under : s.z < 3
      · have fixed := lowNew s under ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source b 5 pair)).2
        exact value.trans (congrArg b (settlement_unique_destination b 5 [] pair (cleanFixedPair fixed))).symm
      · have row : s.z = 3 := by have := sourceNew pair; omega
        have eq : s = ⟨3,s.q⟩ := by cases s; rw [Site.mk.injEq]; exact ⟨row,rfl⟩
        rw [eq] at pair
        obtain ⟨d,_,dest,pos,_⟩ := back _ pair
        have level : j = d.z+1 := congrArg Site.z dest
        omega
    · intro live
      exact select_settlement_source .empty id b 5 [] (cleanFixedPair (lowNew ⟨j,q⟩ (by change j < 3; omega) live))
  have upperRead (d : Site 6) (pos : 0 < d.z) :
      select .empty b (settlement b 5 []) (cleanUp d) = select .empty a (cleanLowPairs a) d := by
    apply oneSlotEq
    · intro live
      obtain ⟨s,pair,value⟩ := select_origin Role.empty b (settlement b 5 []) (p := cleanUp d) live
      have lower : d.z+1 ≤ s.z := settlement_nonascending b 5 [] pair
      have col : s.q = d.q := (settlement_column b 5 [] pair).symm
      have rows : s.z = 2 ∨ s.z = 3 := by have := sourceNew pair; omega
      rcases rows with row | row
      · have eq : s = ⟨2,d.q⟩ := by cases s; rw [Site.mk.injEq]; exact ⟨row,col⟩
        have oldLive : a ⟨1,d.q⟩ ≠ .empty := fun h => live
          (value.trans ((congrArg b eq).trans ((data d.q).2.2.1.trans h)))
        have level : d.z = 1 := by omega
        have atD : d = ⟨1,d.q⟩ := by cases d; rw [Site.mk.injEq]; exact ⟨level,rfl⟩
        have old := cleanFixedPair (oldLow ⟨1,d.q⟩ (show 1 < 2 by decide) oldLive)
        exact value.trans ((congrArg b eq).trans ((data d.q).2.2.1.trans
          ((cleanLowRead (show (d,⟨1,d.q⟩) ∈ settlement a 5 [] by rw [atD]; exact old) (show 1 ≤ 2 by decide)).symm)))
      · have eq : s = ⟨3,s.q⟩ := by cases s; rw [Site.mk.injEq]; exact ⟨row,rfl⟩
        rw [eq] at pair value
        obtain ⟨t,origin,dest,_,read⟩ := back _ pair
        have same : d = t := by
          have levels : d.z+1 = t.z+1 := congrArg Site.z dest
          have cols : (cleanUp d).q = (cleanUp t).q := congrArg Site.q dest
          cases d; cases t; rw [Site.mk.injEq]; exact ⟨Nat.add_right_cancel levels,cols⟩
        have moved : (d,⟨2,s.q⟩) ∈ settlement a 5 [] := by rw [same]; exact origin
        exact value.trans (read.trans (cleanLowRead moved (show 2 ≤ 2 by decide)).symm)
    · intro live
      obtain ⟨s,mem,value⟩ := select_origin Role.empty a (cleanLowPairs a) (p := d) live
      obtain ⟨pair,cap⟩ := List.mem_filter.mp mem
      have low : s.z ≤ 2 := of_decide_eq_true cap
      have above := settlement_nonascending a 5 [] pair
      have col : s.q = d.q := (settlement_column a 5 [] pair).symm
      have rows : s.z = 1 ∨ s.z = 2 := by omega
      rcases rows with row | row
      · have eq : s = ⟨1,d.q⟩ := by cases s; rw [Site.mk.injEq]; exact ⟨row,col⟩
        have atD : cleanUp d = ⟨2,d.q⟩ := by
          have z : d.z+1 = 2 := by omega
          cases d; rw [Site.mk.injEq]; exact ⟨z,rfl⟩
        have visible : b ⟨2,d.q⟩ ≠ .empty := fun h => live
          (value.trans ((congrArg a eq).trans ((data d.q).2.2.1.symm.trans h)))
        rw [atD]
        have read : select .empty b (settlement b 5 []) ⟨2,d.q⟩ = b ⟨2,d.q⟩ :=
          select_settlement_source .empty id b 5 [] (cleanFixedPair (lowNew _ (show 2 < 3 by decide) visible))
        exact read.trans ((data d.q).2.2.1.trans ((congrArg a eq).symm.trans value.symm))
      · have eq : s = ⟨2,s.q⟩ := by cases s; rw [Site.mk.injEq]; exact ⟨row,rfl⟩
        rw [eq] at pair value
        have keep := oldFloor s.q pair pos
        obtain ⟨e,new⟩ := pairNew s.q keep (fun h => live (value.trans h))
        have moved := lift s.q keep pair new
        have read := select_settlement_source .empty id b 5 [] (dest := e) (src := ⟨3,s.q⟩) new
        exact (congrArg (select .empty b (settlement b 5 [])) moved.symm).trans
          (read.trans ((copy s.q keep).trans value.symm))
  funext z q
  obtain ⟨j,fit⟩ := z
  match j with
  | 0 => exact (lowRead q 0 (by decide)).trans (data q).1
  | 1 => exact (lowRead q 1 (by decide)).trans (data q).2.1
  | j+2 =>
    change select .empty b (settlement b 5 []) ⟨j+2,q⟩ = select .empty a (cleanLowPairs a) ⟨j+1,q⟩
    exact upperRead ⟨j+1,q⟩ (by change 0 < j+1; omega)
where
  oneSlotEq {a b : Role} (forward : a ≠ .empty → a = b) (back : b ≠ .empty → a = b) : a = b := by
    by_cases h : a = .empty
    · by_cases eq : b = .empty
      · exact h.trans eq.symm
      · exact back eq
    · exact forward h

private theorem cleanLowAppend (a : Raw 6 Role) :
    AppendableDelta (cleanLowGrid a) (prefixGrid (collapse sixFive .empty id a 5 []) (fun _ => 3)) := by
  let D := cleanLowGrid a
  let full := collapse sixFive .empty id a 5 []
  let T := prefixGrid full (fun _ => 3)
  let view := deltaRaw D T
  have readD (p : Site 6) (fit : p.z < 5) : Grid.raw .empty D p = select .empty a (cleanLowPairs a) p := by
    cases p; exact dite_eq_left fit
  have readT (p : Site 6) (lo : p.z < 3) : Grid.raw .empty T p = Grid.raw .empty full p := by
    have fit : p.z < 5 := by omega
    simp [T,prefixGrid,Grid.raw,fit,lo]
  have below (p : Site 6) (live : Grid.raw .empty T p ≠ .empty) : p.z < 3 := by
    by_cases h : p.z < 3
    · exact h
    · exact (live (by by_cases fit : p.z < 5 <;> simp [T,prefixGrid,Grid.raw,fit,h])).elim
  have sourceD (p : Site 6) (fit : p.z < 5) (live : Grid.raw .empty D p ≠ .empty) :
      ∃ s, (p,s) ∈ settlement a 5 [] ∧ s.z ≤ 2 ∧ Grid.raw .empty D p = a s := by
    obtain ⟨s,mem,value⟩ := select_origin Role.empty a (cleanLowPairs a) (p := p) (fun h => live ((readD p fit).trans h))
    exact ⟨s,(List.mem_filter.mp mem).1,of_decide_eq_true (List.mem_filter.mp mem).2,(readD p fit).trans value⟩
  have sourceT (p : Site 6) (fit : p.z < 5) (live : Grid.raw .empty T p ≠ .empty) :
      ∃ s, (p,s) ∈ settlement a 5 [] ∧ Grid.raw .empty T p = a s := by
    have read := readT p (below p live)
    have occ := (occupied_iff (Grid.raw .empty full) 5 p).mpr ⟨fit,fun h => live (read.trans h)⟩
    obtain ⟨s,pair⟩ := collapse_has_origin sixFive a 5 (d := p) occ
    exact ⟨s,pair,read.trans (collapse_read_origin sixFive a 5 pair fit).2⟩
  have readOld {p s : Site 6} (fit : p.z < 5) (pair : (p,s) ∈ settlement a 5 []) (low : s.z ≤ 2) :
      Grid.raw .empty D p = a s := (readD p fit).trans (cleanLowRead pair low)
  have pref : ColumnPrefix D T := by
    apply (replay65% columnPrefix_of_arrivals)
    · intro z q live
      obtain ⟨s,pair,lo,read⟩ := sourceD ⟨z.val,q⟩ z.isLt (fun h => live ((cleanRead D z q).symm.trans h))
      have bound : z.val ≤ s.z := settlement_nonascending a 5 [] pair
      exact (cleanRead T z q).symm.trans ((readT ⟨z.val,q⟩ (show z.val < 3 by omega)).trans
        ((collapse_read_origin sixFive a 5 pair z.isLt).2.trans (read.symm.trans (cleanRead D z q))))
    · intro z q crystal vacant
      have target := (cleanRead T z q).trans crystal
      have live : Grid.raw .empty T ⟨z.val,q⟩ ≠ .empty := fun h => Role.noConfusion (target.symm.trans h)
      obtain ⟨s,pair,value⟩ := sourceT ⟨z.val,q⟩ z.isLt live
      have hit := value.symm.trans target
      have same := settlement_crystal_fixed a 5 [] pair hit
      have low : s.z ≤ 2 := by rw [← same]; exact Nat.le_of_lt_succ (below _ live)
      exact Role.noConfusion (vacant.symm.trans ((cleanRead D z q).symm.trans ((readOld z.isLt pair low).trans hit)))
    · intro z w q vacant live prior
      obtain ⟨s,pair,value⟩ := sourceT ⟨z.val,q⟩ z.isLt (fun h => live ((cleanRead T z q).symm.trans h))
      obtain ⟨t,old,lo,_⟩ := sourceD ⟨w.val,q⟩ w.isLt (fun h => prior ((cleanRead D w q).symm.trans h))
      have high : 2 < s.z := by
        by_cases low : s.z ≤ 2
        · exact (live ((cleanRead T z q).symm.trans (value.trans
            ((readOld z.isLt pair low).symm.trans ((cleanRead D z q).trans vacant))))).elim
        · omega
      have oldCol : q = t.q := settlement_column a 5 [] (dest := ⟨w.val,q⟩) old
      have newCol : q = s.q := settlement_column a 5 [] (dest := ⟨z.val,q⟩) pair
      exact settlement_ordered a 5 [] _ old _ pair (oldCol.symm.trans newCol) (show t.z < s.z by omega)
  refine ⟨pref,columnPrefix_delta_crystal_free pref,?_⟩
  intro g hg
  obtain ⟨p,hp⟩ := adhesionGroup_has_site view 5 hg
  by_cases ground : p.z = 0
  · exact ⟨p,hp,Or.inl ground⟩
  obtain ⟨fit,live⟩ := (occupied_iff _ _ _).mp (adhesionGroups_occupied view 5 hg hp)
  have empty : Grid.raw .empty D p = .empty := Classical.byContradiction (fun h => live (ite_eq_right h))
  have liveT : Grid.raw .empty T p ≠ .empty := fun h => live ((ite_eq_left empty).trans h)
  obtain ⟨s,pair,value⟩ := sourceT p fit liveT
  have high : 2 < s.z := by
    by_cases low : s.z ≤ 2
    · exact (liveT (value.trans ((readOld fit pair low).symm.trans empty))).elim
    · omega
  obtain ⟨u,v,path,⟨t,under⟩,same,col,row⟩ := sixFive_landed_block_support pair (Nat.pos_of_ne_zero ground)
    (by have low := below p liveT; omega) fit (view := view) (by
      intro d j placed height origin
      have low : d.z < 3 := height.symm ▸ below p liveT
      have dFit : d.z < 5 := by omega
      have emptyD : Grid.raw .empty D d = .empty := Classical.byContradiction (fun h => by
          obtain ⟨s',old,lo,_⟩ := sourceD d dFit h
          have same := congrArg Site.z (settlement_unique_origin a 5 [] old placed)
          omega)
      exact (ite_eq_left emptyD).trans ((readT d low).trans (collapse_read_origin sixFive a 5 placed dFit).2))
  have stop : ({u with z := u.z-1} : Site 6) = v := by
    have level : u.z-1 = v.z := by omega
    cases u; cases v; rw [Site.mk.injEq]; exact ⟨level,col⟩
  have member := adhesionGroups_closed view 5 hg hp
    (connectedIn_symm (fun a b edge => connected_symmetric view a b ▸ edge) path)
  have vLow : v.z < 3 := by have := below p liveT; omega
  refine ⟨u,member,Or.inr ?_⟩
  rw [stop,readT v vLow]
  exact ((occupied_iff _ _ _).mp (collapse_read_origin sixFive a 5 under (show v.z < 5 by omega)).1).2

private theorem cleanPrunedSetup {r first second : Skeleton sixFive} (chain : StackAppend (pin spatial first) second)
    (rules : A first) (append : AppendableDelta r first) :
    AppendableDelta (cleanSecondStart r first second) (cleanSecondStart first first second) := by
  let drop := sixFiveDropMoving first second
  let a := preliftGrid65 r (first 0) (cleanArrival first second) (cleanFirstTower first)
  let b := preliftGrid65 first (first 0) (cleanArrival first second) (cleanFirstTower first)
  let A := pruneClean65 a drop
  let B := pruneClean65 b drop
  have raises : AppendableDelta a b := raisedAppend65 append _ _ (fun q tall =>
    (cleanRead first 1 q).symm.trans ((lift65% prelift_deleted_role) ((cleanTowerMarked first q).mp tall)))
  have same (z : Fin 5) (q : Fin 6) (other : z.val ≠ 2) : a z q = b z q := by
    have rows : ∀ z : Fin 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
    rcases rows z with rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact (other rfl).elim
  have pref : ColumnPrefix A B := by
    intro q
    cases flag : drop q
    · simpa [A,B,pruneClean65,flag] using raises.1 q
    · refine ⟨5,by decide,fun z => ?_,fun z _ => z.isLt⟩
      rw [ite_eq_left z.isLt]
      by_cases eq : z.val = 2
      · simp [A,B,pruneClean65,eq,flag]
      · simpa [A,B,pruneClean65,eq] using same z q eq
  have band (p : Site 6) (live : deltaRaw a b p ≠ .empty) : p.z = 2 := by
    by_cases eq : p.z = 2
    · exact eq
    · have reads : Grid.raw .empty a p = Grid.raw .empty b p := by
        by_cases fit : p.z < 5
        · simpa only [Grid.raw,dite_eq_left fit] using same ⟨p.z,fit⟩ p.q eq
        · simp [Grid.raw,fit]
      exact (live (by simp [deltaRaw,reads])).elim
  refine sixFive_prune_band_append raises pref drop band ?_ (fun _ => rfl) ?_
  · intro p
    have readA := cleanPruneRead a drop p
    have readB := cleanPruneRead b drop p
    change deltaRaw A B p = if drop p.q then .empty else deltaRaw a b p
    change Grid.raw .empty A p = _ at readA
    change Grid.raw .empty B p = _ at readB
    by_cases eq : p.z = 2
    · cases flag : drop p.q <;> simp [deltaRaw,readA,readB,eq,flag]
    · have blank : deltaRaw a b p = .empty := Classical.byContradiction (fun h => eq (band p h))
      have same : deltaRaw A B p = deltaRaw a b p := by simp [deltaRaw,readA,readB,eq]
      rw [same,blank]; split <;> rfl
  · intro p q edge kept
    by_cases marked : drop q.q = true
    · have pLive : deltaRaw a b p ≠ .empty := fun h => by simp [connected,h] at edge
      have qLive : deltaRaw a b q ≠ .empty := fun h => by simp [connected,h] at edge
      have rowP := band p pLive
      have rowQ := band q qLive
      have info : ((((deltaRaw a b p != .empty && deltaRaw a b q != .empty) && deltaRaw a b p != .P) &&
          deltaRaw a b q != .P) && ringAdjacent p.q q.q) = true := by simpa [connected,rowP,rowQ] using edge
      have noPin := bne_iff_ne.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp info).1).1).2
      have normal : deltaRaw a b p = .N := by
        have nc := raises.2.1 p
        cases h : deltaRaw a b p with
        | empty => exact (pLive h).elim
        | N => rfl
        | C => exact (nc h).elim
        | P => exact (noPin h).elim
      have atP : p = ⟨2,p.q⟩ := by cases p; rw [Site.mk.injEq]; exact ⟨rowP,rfl⟩
      have value : deltaRaw a b p = Grid.raw .empty b p :=
        ite_eq_left (Classical.byContradiction (fun h => pLive (ite_eq_right h)))
      have old : first 1 p.q = .N := ((congrArg (Grid.raw .empty b) atP).symm.trans value.symm).trans normal
      have near : ringAdjacent q.q p.q = true := by simpa only [ringAdjacent,Bool.or_comm] using (Bool.and_eq_true_iff.mp info).2
      have hit : drop p.q = true := (sixFive_dropMoving_horizontal chain rules marked p.q near).1 old
      exact Bool.noConfusion (kept.symm.trans hit)
    · exact Bool.eq_false_iff.mpr marked

private theorem cleanPrunedRaised (old : Skeleton sixFive) (base arrival : Fin 6 → Role) (tower : Fin 6 → Nat)
    (drop : Fin 6 → Bool) (rules : A old) (stable : Stable old) (arrives : ∀ q, arrival q ≠ .C)
    (floor : ∀ q, old 0 q ≠ .empty → base q ≠ .empty) (towers : ∀ q, 3 ≤ tower q → old 1 q = .C)
    (keepC : ∀ q, old 1 q = .C → drop q = false)
    (closed : ∀ q w, old 1 q = .N → old 1 w = .N → ringAdjacent q w = true → drop q = false → drop w = false) :
    let b := pruneClean65 (preliftGrid65 old base arrival tower) drop
    A b ∧ Stable b ∧ peels65 b = true := by
  let a := preliftGrid65 old base arrival tower
  let b := pruneClean65 a drop
  have grounded := sixFive_prelift_grounded old base arrival tower rules stable arrives floor towers
  have peel := (sixFive_prelift_half old base arrival tower rules stable arrives floor towers).2.2
  have stop (q : Fin 6) (gone : drop q = true) : tower q < 3 :=
    Nat.lt_of_not_ge (fun high => Bool.noConfusion (gone.symm.trans (keepC q (towers q high))))
  have rows : ∀ z : Fin 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
  have pref : ColumnPrefix b a := by
    intro q
    cases flag : drop q
    · simpa [b,pruneClean65,flag] using columnPrefix_refl a q
    · have short := stop q flag
      have h3 : ¬ 3 ≤ tower q := by omega
      have h4 : ¬ 4 ≤ tower q := by omega
      refine ⟨2,by decide,?_ ,?_⟩
      · intro z
        rcases rows z with rfl | rfl | rfl | rfl | rfl
        · rfl
        · rfl
        · change (if (2 : Nat) = 2 ∧ drop q = true then Role.empty else old 1 q) = .empty
          simp [flag]
        · change (if 3 ≤ tower q then Role.C else .empty) = .empty
          exact ite_eq_right h3
        · change (if 4 ≤ tower q then Role.C else .empty) = .empty
          exact ite_eq_right h4
      · intro z live
        rcases rows z with rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · exact Bool.noConfusion ((keepC q live).symm.trans flag)
        · change (if 3 ≤ tower q then Role.C else .empty) = .C at live
          simp [h3] at live
        · change (if 4 ≤ tower q then Role.C else .empty) = .C at live
          simp [h4] at live
  have kept (q : Fin 6) (live : b 2 q ≠ .empty) : b 2 q = old 1 q := by
    change (if 2 = (2 : Nat) ∧ drop q = true then Role.empty else old 1 q) = _
    split
    · exact (live (ite_eq_left ‹_›)).elim
    · rfl
  have foot (q : Fin 6) (role : b 2 q = .P ∨ b 2 q = .C) : b 1 q ≠ .empty := by
    have live : b 2 q ≠ .empty := fun h => role.elim (fun e => Role.noConfusion (e.symm.trans h))
      (fun e => Role.noConfusion (e.symm.trans h))
    exact floor q (cleanLiftFoot rules q (by rwa [kept q live] at role))
  have towerLive (q : Fin 6) (row : Nat) (live : (if row ≤ tower q then Role.C else .empty) ≠ .empty) :
      row ≤ tower q := Classical.byContradiction (fun h => live (ite_eq_right h))
  have h3 (q : Fin 6) (live : b 3 q ≠ .empty) : b 2 q = .C := by
    have crystal := towers q (towerLive q 3 live)
    change (if 2 = (2 : Nat) ∧ drop q = true then Role.empty else old 1 q) = .C
    simp [keepC q crystal,crystal]
  have h4 (q : Fin 6) (live : b 4 q ≠ .empty) : b 3 q ≠ .empty := by
    have high := towerLive q 4 live
    change (if 3 ≤ tower q then Role.C else .empty) ≠ .empty
    simp [show 3 ≤ tower q by omega]
  have baseStop (q : Fin 6) (live : base q ≠ .empty) : (if base q = .empty then arrival q else .P) ≠ .empty := by
    rw [ite_eq_right live]; decide
  obtain ⟨g,p⟩ := sixFive_prune_raised_grounded (grounded_controllable _ grounded.2) drop (cleanPruneRead _ _)
    baseStop foot h3 h4 keepC closed peel
  exact ⟨columnPrefix_preserves_A grounded.1 pref,grounded_stable _ g,p⟩

private theorem cleanFrontPruned (old : Skeleton sixFive) (base arrival : Fin 6 → Role) (tower : Fin 6 → Nat)
    (drop : Fin 6 → Bool) (rules : A old) (stable : Stable (stripMask old .front)) (arrives : ∀ q, arrival q ≠ .C)
    (floor : ∀ q, old 0 q ≠ .empty → base q ≠ .empty) (towers : ∀ q, 3 ≤ tower q → old 1 q = .C)
    (keepC : ∀ q, old 1 q = .C → drop q = false)
    (closed : ∀ q w, old 1 q = .N → old 1 w = .N → ringAdjacent q w = true → drop q = false → drop w = false) :
    let b := stripMask (pruneClean65 (preliftGrid65 old base arrival tower) drop) .front
    A b ∧ Stable b ∧ peels65 b = true := by
  have eq : stripMask (pruneClean65 (preliftGrid65 old base arrival tower) drop) .front =
      pruneClean65 (stripMask (preliftGrid65 old base arrival tower) .front) drop := by
    funext z q
    cases h : Side.front.keeps q <;> simp [stripMask,pruneClean65,h]
  dsimp only
  rw [eq,(lift65% prelift_mask65)]
  apply cleanPrunedRaised _ _ _ _ drop ((lift65% prelift_A_mask) old rules .front) stable
  · intro q; cases h : Side.front.keeps q <;> simp [arrives]
  · intro q; cases h : Side.front.keeps q <;> simp [stripMask,h] <;> exact floor q
  · intro q; cases h : Side.front.keeps q <;> simp [stripMask,h] <;> exact towers q
  · intro q; cases h : Side.front.keeps q <;> simp [stripMask,h] <;> exact keepC q
  · intro q w; cases h : Side.front.keeps q <;> cases hw : Side.front.keeps w <;> simp [stripMask,h,hw] <;> exact closed q w

private theorem cleanRebuildPruned {r first second : Skeleton sixFive} (root : SixFiveRoot r)
    (chain : StackAppend (pin spatial first) second) (append : ColumnPrefix r first) (rules : A first) (anchor : r 1 0 = .C) :
    SixFiveRoot (cleanSecondStart r first second) := by
  let x := cleanSecondStart r first second
  let base := first 0
  let arrival := cleanArrival first second
  let tower := cleanFirstTower first
  let drop := sixFiveDropMoving first second
  have kept (z : Fin 5) (q : Fin 6) (live : r z q ≠ .empty) : first z q = r z q := by
    exact (cleanRead first z q).symm.trans ((columnPrefix_keeps append ⟨z.val,q⟩
      (fun h => live ((cleanRead r z q).symm.trans h))).trans (cleanRead r z q))
  have baseLive (q : Fin 6) (live : r 0 q ≠ .empty) : base q ≠ .empty := fun blank => live ((kept 0 q live).symm.trans blank)
  have towers (q : Fin 6) (high : 3 ≤ tower q) : r 1 q = .C := by
    have hit := (cleanRead first 1 q).symm.trans ((lift65% prelift_deleted_role) ((cleanTowerMarked first q).mp high))
    obtain ⟨cut,_,reads,req⟩ := append q
    exact (reads 1).trans ((ite_eq_left (req 1 hit)).trans hit)
  have keepC (q : Fin 6) (hit : r 1 q = .C) : drop q = false := by
    cases flag : drop q
    · rfl
    · exact Role.noConfusion ((cleanMarked flag).2.1.symm.trans ((kept 1 q
        (fun h => Role.noConfusion (hit.symm.trans h))).trans hit))
  have closed (q w : Fin 6) (left : r 1 q = .N) (right : r 1 w = .N) (near : ringAdjacent q w = true)
      (keeps : drop q = false) : drop w = false := by
    cases flag : drop w
    · rfl
    · have rev : ringAdjacent w q = true := by simpa only [ringAdjacent,Bool.or_comm] using near
      have hit := (sixFive_dropMoving_horizontal chain rules flag q rev).1
      exact Bool.noConfusion (keeps.symm.trans (hit ((kept 1 q (fun h => Role.noConfusion (left.symm.trans h))).trans left)))
  have good := root.stableInv.2.1
  have stable := (cleanPrunedRaised r base arrival tower drop good root.stableInv.1
    (cleanArrival_noC chain) baseLive towers keepC closed).2.1
  obtain ⟨k,seam⟩ := sixFiveRoot_stable_seam root
  have rotatePrune (turns : Nat) : rotate x turns = pruneClean65
      (preliftGrid65 (rotate r turns) (fun q => base (unturnCol (c := sixFive) q turns)) (fun q => arrival (unturnCol (c := sixFive) q turns))
        (fun q => tower (unturnCol (c := sixFive) q turns))) (fun q => drop (unturnCol (c := sixFive) q turns)) := by
    have eq : rotate x turns = pruneClean65 (rotate (preliftGrid65 r base arrival tower) turns)
        (fun q => drop (unturnCol (c := sixFive) q turns)) := rfl
    rw [eq,(lift65% prelift_rotate65)]
  have rotatedFront (turns : Nat) (s : Stable (stripMask (rotate r turns) .front)) :
      A (stripMask (rotate x turns) .front) ∧ Stable (stripMask (rotate x turns) .front) ∧
        peels65 (stripMask (rotate x turns) .front) = true := by
    rw [rotatePrune]
    apply cleanFrontPruned _ _ _ _ _ (fun q => good (unturnCol (c := sixFive) q turns)) s
      (fun q => cleanArrival_noC chain (unturnCol (c := sixFive) q turns)) (fun q => baseLive (unturnCol (c := sixFive) q turns))
      (fun q => towers (unturnCol (c := sixFive) q turns)) (fun q => keepC (unturnCol (c := sixFive) q turns))
    intro q w left right near hold
    have adj := rotate_adjacency (unturnCol (c := sixFive) q turns) (unturnCol (c := sixFive) w turns) turns
    rw [turn_unturn,turn_unturn,near] at adj
    exact closed _ _ left right adj.symm hold
  have backEq := (lift65% prelift_swap_mask65) (rotate r k)
  have front := rotatedFront k (seam .front)
  have back := rotatedFront (k+3) (by
    rw [← (lift65% prelift_rotate_add),backEq]
    exact stable_rotate65 _ 3 (seam .back))
  rw [← (lift65% prelift_rotate_add),(lift65% prelift_swap_mask65)] at back
  have live : NonemptyGrid spatial (rotate x k) := ⟨2,turnCol (c := sixFive) 0 k,by
    change x 2 (unturnCol (turnCol 0 k) k) ≠ .empty
    rw [unturn_turn]
    change (if (2 : Nat) = 2 ∧ drop 0 = true then Role.empty else r 1 0) ≠ .empty
    simp [keepC 0 anchor,anchor]⟩
  have rebuilt := sixFive_root_of_peeling_seam (rotate x k) hasCornerDonors65 live (stable_rotate65 _ _ stable) front back
  have result := SixFiveRoot.rotate rebuilt (6 - k % 6)
  change SixFiveRoot x
  rw [← rotate_cancel x k]
  exact result

/-- Replay a clean second slot by pruning the first-stage floor arrivals and raising the retained band. -/
theorem sixFive_skip_clean_second {r x first second : Skeleton sixFive} (trace : SixFiveTwoTrace r x first second)
    (root : SixFiveRoot r) (anchor : x 3 0 = .C) (noTop : ∀ q, x 4 q ≠ .C)
    (clean : ¬ SixFiveLowSlot second 2) : ∃ r', SixFiveRoot r' ∧ SpatialMake r' ∧ TailForm r' x 1 := by
  let z := cleanSecondStart r first second
  let y := cleanSecondStart first first second
  have h := cleanTraceFacts root trace anchor
  have rebuilt : SixFiveRoot z := cleanRebuildPruned root trace.between h.firstAppend.1 h.firstInv.2.1 h.rootC
  have setup : StackAppend z y := (sixFive_stackAppend_iff_appendable _ _ rebuilt.stableInv).mpr
    (cleanPrunedSetup trace.between h.firstInv.2.1 h.firstAppend)
  have secondK := stackAppend_preserves_K (sixFive_pin_K_of_A first h.firstInv.2.1) trace.between
  have lower := appendableDelta_trans (cleanLowAppend (pinInput spatial first)) (appendableDelta_truncate h.between 3)
  have raised := appendableDelta_raiseWithFloor lower (fun q => pinInput spatial second ⟨0,q⟩)
  have exactLow : raiseWithFloor (prefixGrid second (fun _ => 3)) (fun q => pinInput spatial second ⟨0,q⟩) (second 0) =
      prefixGrid (fun z q => pinInput spatial second ⟨z.val,q⟩) (fun _ => 4) := by
    funext z q
    have rows : ∀ z : Fin 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
    have read (row : Nat) (low : row ≤ 2) := (lift65% prelift_input_keeps) second row q (by omega)
      (fun hit => clean ⟨⟨row,q⟩,hit,low⟩)
    rcases rows z with rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact (read 0 (by decide)).symm
    · exact (read 1 (by decide)).symm
    · exact (read 2 (by decide)).symm
    · rfl
  change AppendableDelta (raiseWithFloor (cleanLowGrid (pinInput spatial first))
    (fun q => pinInput spatial second ⟨0,q⟩) (second 0)) _ at raised
  rw [← cleanNewCollapse trace.between h.firstInv.2.1] at raised
  change AppendableDelta (pin spatial y) (raiseWithFloor (prefixGrid second (fun _ => 3))
    (fun q => pinInput spatial second ⟨0,q⟩) (second 0)) at raised
  rw [exactLow] at raised
  have arrivals := sixFive_pin_low_arrivals (.step (.zero trace.before) trace.between) root.made_and_inv.1
    (controllable_stable second secondK) (i := 1) (by decide) clean
  have high := appendableDelta_above_crystals (pin spatial second) (sixFive_pin_K_of_A _ h.secondRules) 4
    (by decide) (by
      intro z q hit
      have fit : z.val < 5 := z.isLt
      by_cases lo : z.val < 4
      · exact lo
      · have row : z = 4 := Fin.ext (by change z.val = 4; omega)
        subst z
        have crystal := (cleanRead _ 4 q).trans hit
        have kept := columnPrefix_keeps h.last.1 ⟨4,q⟩ (fun h => Role.noConfusion (crystal.symm.trans h))
        exact (noTop q ((cleanRead x 4 q).symm.trans (kept.trans crystal))).elim)
  have output := appendableDelta_trans raised (appendableDelta_trans arrivals (appendableDelta_trans high h.last))
  have yMade := stackAppend_preserves_spatialMake rebuilt.made_and_inv.1 setup
  have replay := (stackAppend_iff_appendable _ _ (sixFive_pin_K_of_A y (spatialMake_implies_A y yMade))).mpr output
  exact ⟨z,rebuilt,rebuilt.made_and_inv.1,.step (.zero setup) replay⟩

/-- Either clean low slot can be absorbed into a stable root. -/
theorem sixFive_cleanSlot_reduce : SixFiveCleanSlotReduce := by
  intro r x first second trace root anchor noTop clean
  obtain ⟨start,valid,made,tail⟩ := clean.elim
    (sixFive_skip_clean_first trace root anchor noTop) (sixFive_skip_clean_second trace root anchor noTop)
  exact ⟨start,1,valid,made,tail,Nat.le_refl _⟩

end
end TMAM
