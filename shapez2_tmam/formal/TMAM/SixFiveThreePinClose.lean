import TMAM.SixFiveThreePinBound
import TMAM.SixFiveCleanSlot

namespace TMAM
noncomputable section
open scoped Classical

local macro "cleanClose%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.SixFiveCleanSlot 0 |>.str "TMAM" |>.str n.getId.toString)
local macro "preliftClose%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.SixFivePrelift 0 |>.str "TMAM" |>.str n.getId.toString)
local macro "boundClose%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.SixFiveThreePinBound 0 |>.str "TMAM" |>.str n.getId.toString)
local macro "shiftClose%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.SixFiveShift 0 |>.str "TMAM" |>.str n.getId.toString)
local macro "towerClose%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.SixFivePinReplay 0 |>.str "TMAM" |>.str n.getId.toString)

private theorem closeRead (x : Skeleton sixFive) (z : Fin 5) (q : Fin 6) :
    Grid.raw .empty x ⟨z.val,q⟩ = x z q := dite_eq_left z.isLt

private theorem closeSecondPrefix (second : Skeleton sixFive) (clean : ¬ SixFiveLowSlot second 2) :
    raiseWithFloor (prefixGrid second (fun _ => 3)) (fun q => pinInput spatial second ⟨0,q⟩) (second 0) =
      prefixGrid (fun z q => pinInput spatial second ⟨z.val,q⟩) (fun _ => 4) := by
  funext z q
  have rows : ∀ z : Fin 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
  have read (row : Nat) (low : row ≤ 2) := (preliftClose% prelift_input_keeps) second row q (by omega)
    (fun hit => clean ⟨⟨row,q⟩,hit,low⟩)
  rcases rows z with rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact (read 0 (by decide)).symm
  · exact (read 1 (by decide)).symm
  · exact (read 2 (by decide)).symm
  · rfl

private abbrev CloseFrame := (boundClose% framed65)

private theorem closePrunedRoot {r first second : Skeleton sixFive} (root : SixFiveRoot r)
    (chain : StackAppend (pin spatial first) second) (append : ColumnPrefix r first) (rules : A first)
    (anchor : r 1 0 = .C) (tower : Fin 6 → Nat) (foot : ∀ q, 3 ≤ tower q → first 1 q = .C) :
    SixFiveRoot (CloseFrame ((cleanClose% cleanSecondStart) r first second) 3 tower) := by
  let base := first 0
  let arrival := (cleanClose% cleanArrival) first second
  let drop := sixFiveDropMoving first second
  let z := (cleanClose% pruneClean65) (preliftGrid65 r base arrival tower) drop
  have out : CloseFrame ((cleanClose% cleanSecondStart) r first second) 3 tower = z := by
    funext row q
    have rows : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
    rcases rows row with rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [out]
  have kept (row : Fin 5) (q : Fin 6) (live : r row q ≠ .empty) : first row q = r row q := by
    exact (closeRead first row q).symm.trans ((columnPrefix_keeps append ⟨row.val,q⟩
      (fun h => live ((closeRead r row q).symm.trans h))).trans (closeRead r row q))
  have baseLive (q : Fin 6) (live : r 0 q ≠ .empty) : base q ≠ .empty := fun blank => live ((kept 0 q live).symm.trans blank)
  have towers (q : Fin 6) (high : 3 ≤ tower q) : r 1 q = .C := by
    have hit := foot q high
    obtain ⟨cut,_,reads,req⟩ := append q
    exact (reads 1).trans ((ite_eq_left (req 1 hit)).trans hit)
  have keepC (q : Fin 6) (hit : r 1 q = .C) : drop q = false := by
    cases flag : drop q
    · rfl
    · exact Role.noConfusion (((cleanClose% cleanMarked) flag).2.1.symm.trans ((kept 1 q
        (fun h => Role.noConfusion (hit.symm.trans h))).trans hit))
  have closed (q w : Fin 6) (left : r 1 q = .N) (right : r 1 w = .N) (near : ringAdjacent q w = true)
      (keeps : drop q = false) : drop w = false := by
    cases flag : drop w
    · rfl
    · have rev : ringAdjacent w q = true := by simpa only [ringAdjacent,Bool.or_comm] using near
      have hit := (sixFive_dropMoving_horizontal chain rules flag q rev).1
      exact Bool.noConfusion (keeps.symm.trans (hit ((kept 1 q (fun h => Role.noConfusion (left.symm.trans h))).trans left)))
  have good := root.stableInv.2.1
  have arrives := (cleanClose% cleanArrival_noC) chain
  have stable := ((cleanClose% cleanPrunedRaised) r base arrival tower drop good root.stableInv.1
    arrives baseLive towers keepC closed).2.1
  obtain ⟨k,seam⟩ := sixFiveRoot_stable_seam root
  have rotatePrune (turns : Nat) : rotate z turns = (cleanClose% pruneClean65)
      (preliftGrid65 (rotate r turns) (fun q => base (unturnCol (c := sixFive) q turns)) (fun q => arrival (unturnCol (c := sixFive) q turns))
        (fun q => tower (unturnCol (c := sixFive) q turns))) (fun q => drop (unturnCol (c := sixFive) q turns)) := by
    change (cleanClose% pruneClean65) (rotate (preliftGrid65 r base arrival tower) turns) _ = _
    rw [(preliftClose% prelift_rotate65)]
    rfl
  have rotatedFront (turns : Nat) (s : Stable (stripMask (rotate r turns) .front)) :
      A (stripMask (rotate z turns) .front) ∧ Stable (stripMask (rotate z turns) .front) ∧
        peels65 (stripMask (rotate z turns) .front) = true := by
    rw [rotatePrune]
    apply (cleanClose% cleanFrontPruned) _ _ _ _ _ (fun q => good (unturnCol (c := sixFive) q turns)) s
      (fun q => arrives (unturnCol (c := sixFive) q turns)) (fun q => baseLive (unturnCol (c := sixFive) q turns))
      (fun q => towers (unturnCol (c := sixFive) q turns)) (fun q => keepC (unturnCol (c := sixFive) q turns))
    intro q w left right near hold
    have adj := rotate_adjacency (unturnCol (c := sixFive) q turns) (unturnCol (c := sixFive) w turns) turns
    rw [turn_unturn,turn_unturn,near] at adj
    exact closed _ _ left right adj.symm hold
  have backEq := (preliftClose% prelift_swap_mask65) (rotate r k)
  have front := rotatedFront k (seam .front)
  have back := rotatedFront (k+3) (by
    rw [← (preliftClose% prelift_rotate_add),backEq]
    exact stable_rotate65 _ 3 (seam .back))
  rw [← (preliftClose% prelift_rotate_add),(preliftClose% prelift_swap_mask65)] at back
  have live : NonemptyGrid spatial (rotate z k) := ⟨2,turnCol (c := sixFive) 0 k,by
    change z 2 (unturnCol (turnCol 0 k) k) ≠ .empty
    rw [unturn_turn]
    change (if (2 : Nat) = 2 ∧ drop 0 = true then Role.empty else r 1 0) ≠ .empty
    simp [keepC 0 anchor,anchor]⟩
  have rebuilt := sixFive_root_of_peeling_seam (rotate z k) hasCornerDonors65 live (stable_rotate65 _ _ stable) front back
  rw [← rotate_cancel z k]
  exact rebuilt.rotate (6 - k % 6)

private abbrev CloseMarked := (boundClose% lastTower65)

private theorem closeMarkOrigins {r x first second third : Skeleton sixFive}
    (trace : SixFiveThreeTrace r x first second third) {q : Fin 6} (mark : CloseMarked third q) :
    second 2 q = .C ∧ ¬ pinDeletes second ⟨2,q⟩ ∧ first 1 q = .C ∧ ¬ pinDeletes first ⟨1,q⟩ := by
  have c := (closeRead third 3 q).symm.trans ((preliftClose% prelift_deleted_role) mark)
  have past := stackAppend_crystal_source trace.middle 3 q c
  obtain ⟨_,material,kept⟩ := pin_crystal_origin_unbroken second ⟨3,q⟩ (show 3 < 5 by decide) ((closeRead _ 3 q).trans past)
  have role := (closeRead second 2 q).symm.trans material
  have older := stackAppend_crystal_source trace.between 2 q role
  obtain ⟨_,olderMaterial,olderKept⟩ := pin_crystal_origin_unbroken first ⟨2,q⟩ (show 2 < 5 by decide) ((closeRead _ 2 q).trans older)
  exact ⟨role,fun ⟨g,hg,hp⟩ => kept g hg hp,(closeRead first 1 q).symm.trans olderMaterial,fun ⟨g,hg,hp⟩ => olderKept g hg hp⟩

private theorem closeFrameLowInput {a : Skeleton sixFive} {tower : Fin 6 → Nat}
    (tall : ∀ q, 4 ≤ tower q ↔ pinDeletes a ⟨2,q⟩) (foot : ∀ q, 3 ≤ tower q → a 2 q = .C) :
    ∀ (p : Site 6), p.z < 4 → pinInput spatial (CloseFrame a 3 tower) p = pinInput spatial a p := by
  let w := CloseFrame a 3 tower
  rintro ⟨row,q⟩ lo
  cases row with
  | zero => rfl
  | succ row =>
    have low : row < 3 := by change row+1 < 4 at lo; omega
    have band : (⟨row,q⟩ : Site 6).z < 3 := low
    have eq : Grid.raw .empty w ⟨row,q⟩ = Grid.raw .empty a ⟨row,q⟩ := by
      rw [closeRead w ⟨row,by omega⟩ q,closeRead a ⟨row,by omega⟩ q]
      exact ite_eq_left low
    have same := (boundClose% middle_tower_agreement65) tall foot band
    rw [(cleanClose% cleanPinShift) w row q (by omega),(cleanClose% cleanPinShift) a row q (by omega),same,eq]

private theorem closeFrameTopInput {a : Skeleton sixFive} {tower : Fin 6 → Nat} {mark : Fin 6 → Prop}
    (tall : ∀ q, 4 ≤ tower q ↔ pinDeletes a ⟨2,q⟩) (foot : ∀ q, 3 ≤ tower q → a 2 q = .C)
    (height : ∀ q, 3 ≤ tower q ↔ pinDeletes a ⟨2,q⟩ ∨ mark q)
    (keep : ∀ q, mark q → ¬ pinDeletes a ⟨2,q⟩) (q : Fin 6) :
    pinInput spatial (CloseFrame a 3 tower) ⟨4,q⟩ = if mark q then .C else .empty := by
  let w := CloseFrame a 3 tower
  have row3 : Grid.raw .empty w ⟨3,q⟩ = if 3 ≤ tower q then .C else .empty := rfl
  have row4 : Grid.raw .empty w ⟨4,q⟩ = if 4 ≤ tower q then .C else .empty := rfl
  rw [(cleanClose% cleanPinShift) w 3 q (by decide)]
  by_cases deleted : pinDeletes a ⟨2,q⟩
  · have three := row3.trans (ite_eq_left ((height q).mpr (.inl deleted)))
    have four := row4.trans (ite_eq_left ((tall q).mpr deleted))
    rw [ite_eq_left ((cleanClose% cleanTowerTopDeleted) q three four),ite_eq_right (fun m => keep q m deleted)]
  · by_cases marked : mark q
    · have three := row3.trans (ite_eq_left ((height q).mpr (.inr marked)))
      have sz : 3 ≤ tower q := (height q).mpr (.inr marked)
      have two : Grid.raw .empty w ⟨2,q⟩ = .C := (closeRead w 2 q).trans (foot q sz)
      have safe : ¬ pinDeletes w ⟨3,q⟩ := fun hit => deleted
        (((boundClose% middle_tower_agreement65) tall foot (show (⟨2,q⟩ : Site 6).z < 3 from by change 2 < 3; decide)).mp
          ((towerClose% replay_deletes_along) (show 2 < 5 by decide) ((towerClose% replay_fused_vertical) _ 2 q two three) hit))
      rw [ite_eq_right safe,three,ite_eq_left marked]
    · rw [row3,ite_eq_right (fun h => ((height q).mp h).elim deleted marked),ite_eq_right marked]
      split <;> rfl

private theorem closeCollapsePrefix {a b : Raw 6 Role}
    (reads : ∀ p : Site 6, p.z < 4 → a p = b p)
    (same : ∀ {d s : Site 6}, s.z < 4 → ((d,s) ∈ settlement a 5 [] ↔ (d,s) ∈ settlement b 5 []))
    (stationary : ∀ (p : Site 6), p.z = 4 → a p ≠ .empty → p ∈ (boundClose% Fixed65) a)
    (empty : ∀ q, b ⟨4,q⟩ = .empty) :
    prefixGrid (collapse sixFive .empty id a 5 []) (fun _ => 4) =
      prefixGrid (collapse sixFive .empty id b 5 []) (fun _ => 4) := by
  funext z q
  by_cases lo : z.val < 4
  · simp only [prefixGrid,ite_eq_left lo]
    change select .empty a (settlement a 5 []) ⟨z.val,q⟩ = select .empty b (settlement b 5 []) ⟨z.val,q⟩
    apply (show ∀ {u v : Role}, (u ≠ .empty → u = v) → (v ≠ .empty → u = v) → u = v from by
      intro u v one two
      by_cases h : u = .empty
      · by_cases e : v = .empty
        · exact h.trans e.symm
        · exact two e
      · exact one h)
    · intro nonempty
      obtain ⟨s,pair,material⟩ := select_origin .empty a (settlement a 5 []) nonempty
      have ⟨fit,live⟩ := (occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ pair)
      have small : s.z < 4 := by
        apply Classical.byContradiction
        intro atTop
        have row : s.z = 4 := by omega
        have eq := settlement_unique_destination a 5 [] pair ((boundClose% fixed_pair65) (stationary s row live))
        have zRow := congrArg Site.z eq
        change z.val = s.z at zRow
        omega
      exact material.trans ((reads s small).trans (select_settlement_source .empty id b 5 [] ((same small).mp pair)).symm)
    · intro nonempty
      obtain ⟨s,pair,material⟩ := select_origin .empty b (settlement b 5 []) nonempty
      have ⟨fit,live⟩ := (occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ pair)
      have small : s.z < 4 := by
        apply Classical.byContradiction
        intro atTop
        have row : s.z = 4 := by omega
        have eq : s = ⟨4,s.q⟩ := by cases s; exact Site.mk.injEq .. |>.mpr ⟨row,rfl⟩
        exact live (eq.symm ▸ empty s.q)
      exact (select_settlement_source .empty id a 5 [] ((same small).mpr pair)).trans ((reads s small).trans material.symm)
  · simp only [prefixGrid,ite_eq_right lo]

private def closeRaised (second : Skeleton sixFive) (mark : Fin 6 → Prop) : Skeleton sixFive :=
  CloseFrame (raiseWithFloor (prefixGrid second (fun _ => 3)) (fun q => pinInput spatial second ⟨0,q⟩) (second 0))
    4 (fun q => if mark q then 4 else 0)

private theorem closeRaisedReplay {r first second : Skeleton sixFive}
    (root : SixFiveRoot r) (before : StackAppend r first) (betweenPins : StackAppend (pin spatial first) second)
    (anchor : pin spatial second 3 0 = .C) (mark : Fin 6 → Prop)
    (origins : ∀ q, mark q → first 1 q = .C ∧ ¬ pinDeletes first ⟨1,q⟩ ∧ second 2 q = .C) :
    ∃ r', SixFiveRoot r' ∧ TailForm r' (closeRaised second mark) 1 := by
  let z := (cleanClose% cleanSecondStart) r first second
  let y := (cleanClose% cleanSecondStart) first first second
  let tower : Fin 6 → Nat := fun q => if pinDeletes first ⟨1,q⟩ then 4 else if mark q then 3 else 0
  let high : Fin 6 → Nat := fun q => if mark q then 4 else 0
  let a := pinInput spatial (CloseFrame y 3 tower)
  let b := pinInput spatial y
  have two : SixFiveTwoTrace r (pin spatial second) first second := ⟨before,betweenPins,.refl⟩
  obtain ⟨_,rootC,firstInv,_,firstAppend,between,_⟩ := (cleanClose% cleanTraceFacts) root two anchor
  have firstPrune : AppendableDelta z y := (cleanClose% cleanPrunedSetup) betweenPins firstInv.2.1 firstAppend
  have deletion (q : Fin 6) : pinDeletes y ⟨2,q⟩ ↔ pinDeletes first ⟨1,q⟩ :=
    (cleanClose% cleanShiftDeletions) betweenPins ⟨1,q⟩ (show 1 ≤ 1 by decide)
  have tall (q : Fin 6) : 4 ≤ tower q ↔ pinDeletes y ⟨2,q⟩ := by
    rw [deletion]
    by_cases h : pinDeletes first ⟨1,q⟩ <;> by_cases m : mark q <;> simp [tower,h,m]
  have height (q : Fin 6) : 3 ≤ tower q ↔ pinDeletes y ⟨2,q⟩ ∨ mark q := by
    rw [deletion]
    by_cases h : pinDeletes first ⟨1,q⟩ <;> by_cases m : mark q <;> simp [tower,h,m]
  have kept (q : Fin 6) (m : mark q) : ¬ pinDeletes y ⟨2,q⟩ := fun hit => (origins q m).2.1 ((deletion q).mp hit)
  have foot (q : Fin 6) (h : 3 ≤ tower q) : first 1 q = .C := by
    rcases (height q).mp h with old | m
    · exact (closeRead first 1 q).symm.trans ((preliftClose% prelift_deleted_role) ((deletion q).mp old))
    · exact (origins q m).1
  have yFoot (q : Fin 6) (h : 3 ≤ tower q) : y 2 q = .C := by
    have c := foot q h
    have stays : sixFiveDropMoving first second q = false := by
      cases flag : sixFiveDropMoving first second q
      · rfl
      · exact Role.noConfusion (((cleanClose% cleanMarked) flag).2.1.symm.trans c)
    change (if (2 : Nat) = 2 ∧ sixFiveDropMoving first second q = true then Role.empty else first 1 q) = .C
    simp [stays,c]
  have start := closePrunedRoot root betweenPins firstAppend.1 firstInv.2.1 rootC tower foot
  have setup : StackAppend (CloseFrame z 3 tower) (CloseFrame y 3 tower) :=
    (sixFive_stackAppend_iff_appendable _ _ start.stableInv).mpr
      ((boundClose% frame_append65) 3 tower firstPrune (fun q h => ⟨2,rfl,yFoot q h⟩))
  have low := closeFrameLowInput tall yFoot
  have top := closeFrameTopInput tall yFoot height kept
  have data := (cleanClose% cleanSecondInput) betweenPins firstInv.2.1
  have pref := stackAppend_columnPrefix (sixFive_pin_K_of_A first firstInv.2.1) betweenPins
  have fixedB (p : Site 6) (mem : p ∈ occupied b 5) (lo : p.z < 3) : p ∈ (boundClose% Fixed65) b :=
    (cleanClose% cleanNewLowFixed) pref firstInv.2.1 b (fun q => ⟨(data q).1,(data q).2.1,(data q).2.2.1⟩) p lo
      ((occupied_iff _ _ _).mp mem).2
  have fixedA (p : Site 6) (mem : p ∈ occupied a 5) (lo : p.z < 3) : p ∈ (boundClose% Fixed65) a :=
    (cleanClose% cleanNewLowFixed) pref firstInv.2.1 a (fun q =>
      ⟨(low ⟨0,q⟩ (show 0 < 4 by decide)).trans (data q).1,(low ⟨1,q⟩ (show 1 < 4 by decide)).trans (data q).2.1,
        (low ⟨2,q⟩ (show 2 < 4 by decide)).trans (data q).2.2.1⟩) p lo ((occupied_iff _ _ _).mp mem).2
  have baseB (q : Fin 6) (h : b ⟨3,q⟩ = .C) : b ⟨2,q⟩ ≠ .empty := by
    have old : pinInput spatial first ⟨2,q⟩ = .C := by
      have result := ((data q).2.2.2.1).symm.trans h
      split at result
      · exact result
      · contradiction
    exact fun blank => (cleanClose% cleanOldCbase) first firstInv.2.1 q old ((data q).2.2.1.symm.trans blank)
  have baseA (q : Fin 6) (h : a ⟨3,q⟩ = .C) : a ⟨2,q⟩ ≠ .empty :=
    fun blank => baseB q ((low ⟨3,q⟩ (show 3 < 4 by decide)).symm.trans h) ((low ⟨2,q⟩ (show 2 < 4 by decide)).symm.trans blank)
  have pairs {d s : Site 6} (lo : s.z < 4) : (d,s) ∈ settlement a 5 [] ↔ (d,s) ∈ settlement b 5 [] :=
    ⟨(boundClose% low_landing_agrees65) low fixedA fixedB baseA baseB lo,
      (boundClose% low_landing_agrees65) (fun p h => (low p h).symm) fixedB fixedA baseB baseA lo⟩
  have above (p : Site 6) (row : p.z = 4) (live : a p ≠ .empty) : p ∈ (boundClose% Fixed65) a := by
    have eq : p = ⟨4,p.q⟩ := by cases p; exact Site.mk.injEq .. |>.mpr ⟨row,rfl⟩
    have m : mark p.q := by
      by_cases h : mark p.q
      · exact h
      · exact (live (eq.symm ▸ ((top p.q).trans (ite_eq_right h)))).elim
    have info := origins p.q m
    have crystal : pinInput spatial first ⟨2,p.q⟩ = .C :=
      ((preliftClose% prelift_input_keeps) first 1 p.q (by decide) info.2.1).trans ((closeRead first 1 p.q).trans info.1)
    have keep : (!sixFiveDropMoving first second p.q) = true := by
      cases flag : sixFiveDropMoving first second p.q
      · rfl
      · exact Role.noConfusion (((cleanClose% cleanMarked) flag).2.1.symm.trans info.1)
    have c3 := (low ⟨3,p.q⟩ (show 3 < 4 by decide)).trans ((data p.q).2.2.2.1.trans ((ite_eq_left keep).trans crystal))
    have f2 := fixedA ⟨2,p.q⟩ ((occupied_iff _ _ _).mpr ⟨show 2 < 5 by decide,baseA p.q c3⟩) (show 2 < 3 by decide)
    have f3 := stationary_cell_above a 5 2 p.q f2 ((occupied_iff _ _ _).mpr ⟨show 3 < 5 by decide,fun h => Role.noConfusion (c3.symm.trans h)⟩)
    exact eq.symm ▸ stationary_cell_above a 5 3 p.q f3 ((occupied_iff _ _ _).mpr ⟨show 4 < 5 by decide,eq ▸ live⟩)
  have clipped := closeCollapsePrefix low @pairs above (fun q => (data q).2.2.2.2)
  have pinFrame : pin spatial (CloseFrame y 3 tower) = CloseFrame (pin spatial y) 4 high := by
    funext z q
    by_cases lo : z.val < 4
    · have e := congrFun (congrFun clipped z) q
      change pin spatial (CloseFrame y 3 tower) z q = (if z.val < 4 then pin spatial y z q else _)
      have left : prefixGrid (pin spatial (CloseFrame y 3 tower)) (fun _ => 4) z q = pin spatial (CloseFrame y 3 tower) z q := ite_eq_left lo
      have right : prefixGrid (pin spatial y) (fun _ => 4) z q = pin spatial y z q := ite_eq_left lo
      exact left.symm.trans (e.trans (right.trans (ite_eq_left lo).symm))
    · have fit : z.val < 5 := z.isLt
      have row : z = 4 := Fin.ext (by change z.val = 4; omega)
      subst z
      have eq : pin spatial (CloseFrame y 3 tower) 4 q = a ⟨4,q⟩ := by
        by_cases present : a ⟨4,q⟩ ≠ .empty
        · exact (closeRead (pin spatial (CloseFrame y 3 tower)) 4 q).symm.trans
            (collapse_read_origin sixFive a 5 ((boundClose% fixed_pair65) (above ⟨4,q⟩ rfl present)) (show 4 < 5 by decide)).2
        · have blank : pin spatial (CloseFrame y 3 tower) 4 q = .empty := by
            apply Classical.byContradiction
            intro h
            obtain ⟨s,pair⟩ := collapse_has_origin sixFive a 5 ((occupied_iff _ _ _).mpr
              ⟨show 4 < 5 by decide,fun e => h ((closeRead _ 4 q).symm.trans e)⟩)
            have ⟨inside,material⟩ := (occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ pair)
            have lower : 4 ≤ s.z := settlement_nonascending _ _ _ pair
            have col : q = s.q := settlement_column _ _ _ pair
            have level : s.z = 4 := by omega
            have read : s = ⟨4,q⟩ := by cases s; exact Site.mk.injEq .. |>.mpr ⟨level,col.symm⟩
            exact present (read ▸ material)
          exact blank.trans (Classical.not_not.mp present).symm
      rw [eq,show a ⟨4,q⟩ = _ from top q]
      change _ = (if 4 ≤ high q then Role.C else .empty)
      by_cases h : mark q <;> simp [high,h]
  have lower := appendableDelta_trans ((cleanClose% cleanLowAppend) (pinInput spatial first)) (appendableDelta_truncate between 3)
  have raised := appendableDelta_raiseWithFloor lower (fun q => pinInput spatial second ⟨0,q⟩)
  change AppendableDelta (raiseWithFloor ((cleanClose% cleanLowGrid) (pinInput spatial first))
    (fun q => pinInput spatial second ⟨0,q⟩) (second 0))
    (raiseWithFloor (prefixGrid second (fun _ => 3)) (fun q => pinInput spatial second ⟨0,q⟩) (second 0)) at raised
  rw [← (cleanClose% cleanNewCollapse) betweenPins firstInv.2.1] at raised
  have framed := (boundClose% frame_append65) 4 high raised (by
    intro q h
    have m : mark q := by by_cases flag : mark q <;> simp [high,flag] at h ⊢
    exact ⟨3,rfl,(origins q m).2.2⟩)
  change AppendableDelta (CloseFrame (pin spatial y) 4 high) (closeRaised second mark) at framed
  rw [← pinFrame] at framed
  have ready := sixFive_stackAppend_preserves_stableInv start.stableInv setup
  exact ⟨_,start,.step (.zero setup) ((stackAppend_iff_appendable _ _ (sixFive_pin_K_of_A _ ready.2.1)).mpr framed)⟩

/-- Absorb a clean middle slot, retaining the row-three triggers needed by the last slot. -/
theorem sixFive_threeTrace_middleReplay {r x first second third : Skeleton sixFive}
    (root : SixFiveRoot r) (trace : SixFiveThreeTrace r x first second third) (anchor : x 4 0 = .C)
    (clean : ¬ SixFiveLowSlot second 2) :
    ∃ r', SixFiveRoot r' ∧ TailForm r' (sixFive_middleReplayInput second third) 1 := by
  have atThree := (boundClose% threePinAnchor65) trace 0 anchor
  obtain ⟨start,valid,replay⟩ := closeRaisedReplay root trace.before trace.between atThree.2.2.2.2.1 (CloseMarked third)
    (fun q mark => let h := closeMarkOrigins trace mark; ⟨h.2.2.1,h.2.2.2,h.1⟩)
  have same : closeRaised second (CloseMarked third) = sixFive_middleReplayInput second third := by
    unfold closeRaised
    rw [closeSecondPrefix second clean]
    funext z q
    by_cases lo : z.val < 4
    · exact (ite_eq_left lo).trans ((ite_eq_left lo).trans (ite_eq_left lo).symm)
    · exact (ite_eq_right lo).trans (ite_eq_right lo).symm
  exact ⟨start,valid,same ▸ replay⟩

/-- The lifted second input retains exactly the triggers for the second low deletion. -/
def sixFive_raisedSecondReplayInput (second : Skeleton sixFive) : Skeleton sixFive :=
  closeRaised second (fun q => pinDeletes second ⟨2,q⟩)

/-- Replay the first pin while scheduling the second deletion at the original second slot. -/
theorem sixFive_threeTrace_raisedSecondReplay {r x first second third : Skeleton sixFive}
    (root : SixFiveRoot r) (trace : SixFiveThreeTrace r x first second third) (anchor : x 4 0 = .C) :
    ∃ r', SixFiveRoot r' ∧ TailForm r' (sixFive_raisedSecondReplayInput second) 1 := by
  have atThree := (boundClose% threePinAnchor65) trace 0 anchor
  apply closeRaisedReplay root trace.before trace.between atThree.2.2.2.2.1
  intro q mark
  have c := (closeRead second 2 q).symm.trans ((preliftClose% prelift_deleted_role) mark)
  have past := stackAppend_crystal_source trace.between 2 q c
  obtain ⟨_,material,kept⟩ := pin_crystal_origin_unbroken first ⟨2,q⟩ (show 2 < 5 by decide) ((closeRead _ 2 q).trans past)
  exact ⟨(closeRead first 1 q).symm.trans material,fun ⟨g,hg,hp⟩ => kept g hg hp,c⟩

private abbrev closeUp := (cleanClose% cleanUp)
private abbrev closeDown := (cleanClose% cleanDown)

private theorem closeRaisedRead (second : Skeleton sixFive) (p : Site 6) (low : p.z < 3) :
    Grid.raw .empty (sixFive_raisedSecondReplayInput second) (closeUp p) = Grid.raw .empty second p := by
  obtain ⟨z,q⟩ := p
  have fit : z < 5 := by change z < 3 at low; omega
  have up : z+1 < 5 := by change z < 3 at low; omega
  rw [show closeUp ⟨z,q⟩ = ⟨z+1,q⟩ from rfl,closeRead _ ⟨z+1,up⟩ q,closeRead _ ⟨z,fit⟩ q]
  have cap : z+1 < 4 := by change z < 3 at low; omega
  change (if z+1 < 4 then raiseWithFloor (prefixGrid second (fun _ => 3))
    (fun q => pinInput spatial second ⟨0,q⟩) (second 0) ⟨z+1,up⟩ q else _) = _
  rw [ite_eq_left cap]
  cases z with
  | zero => rfl
  | succ z => exact ite_eq_left low

/-- The raised second input deletes exactly the translated crystal cells in the retained three rows. -/
theorem sixFive_raisedSecondReplay_deletes {second : Skeleton sixFive} (p : Site 6) (low : p.z < 3) :
    pinDeletes (sixFive_raisedSecondReplayInput second) ⟨p.z+1,p.q⟩ ↔ pinDeletes second p := by
  change pinDeletes (sixFive_raisedSecondReplayInput second) (closeUp p) ↔ pinDeletes second p
  let w := sixFive_raisedSecondReplayInput second
  let a := Grid.raw .empty second
  let b := Grid.raw .empty w
  have floor (q : Fin 6) : b ⟨0,q⟩ ≠ .C := by
    change pinInput spatial second ⟨0,q⟩ ≠ .C
    rw [(preliftClose% prelift_pinInput_floor)]
    split <;> decide
  have cEq (s : Site 6) (lo : s.z < 3) : b (closeUp s) = .C ↔ a s = .C := by
    rw [show b (closeUp s) = a s from closeRaisedRead second s lo]
  have cap (q : Fin 6) : b ⟨4,q⟩ = if pinDeletes second ⟨2,q⟩ then .C else .empty := by
    change (if 4 ≤ (if pinDeletes second ⟨2,q⟩ then 4 else 0 : Nat) then Role.C else .empty) = _
    by_cases h : pinDeletes second ⟨2,q⟩ <;> simp [h]
  have triggered (q : Fin 6) (d : pinDeletes second ⟨2,q⟩) : pinDeletes w ⟨3,q⟩ := by
    have c3 := (cEq ⟨2,q⟩ (show 2 < 3 by decide)).mpr ((preliftClose% prelift_deleted_role) d)
    have c4 := (cap q).trans (ite_eq_left d)
    exact (cleanClose% cleanTowerTopDeleted) q c3 c4
  constructor
  · have transfer (s : Site 6) (pos : 0 < s.z) (lo : s.z < 4) (del : pinDeletes w s) : pinDeletes second (closeDown s) := by
      obtain ⟨g,hg,hs⟩ := del
      obtain ⟨group,top⟩ := List.mem_filter.mp hg
      obtain ⟨t,ht,endAt⟩ := List.any_eq_true.mp top
      have level : t.z = 4 := beq_iff_eq.mp endAt
      have path := (towerClose% replay_fusion_path) b group hs ht
      clear hs ht
      unfold ConnectedIn at path
      induction path with
      | seed _ stop => have h := congrArg Site.z (of_decide_eq_true stop); omega
      | @step u v hu edge rest ih =>
        have cv := ((towerClose% replay_crystal_domain) (reaches_domain rest)).2
        have vPos : 0 < v.z := by
          by_cases h : v.z = 0
          · have eq : v = ⟨0,v.q⟩ := by cases v; exact Site.mk.injEq .. |>.mpr ⟨h,rfl⟩
            exact (floor v.q (eq ▸ cv)).elim
          · omega
        by_cases vLow : v.z < 4
        · have upU : closeUp (closeDown u) = u := by
            have h : u.z-1+1 = u.z := by omega
            cases u; exact Site.mk.injEq .. |>.mpr ⟨h,rfl⟩
          have upV : closeUp (closeDown v) = v := by
            have h : v.z-1+1 = v.z := by omega
            cases v; exact Site.mk.injEq .. |>.mpr ⟨h,rfl⟩
          have link := (cleanClose% fuseTranslate65) a b (closeDown u) (closeDown v)
            (cEq _ (by change u.z-1 < 3; omega)) (cEq _ (by change v.z-1 < 3; omega))
          change fused b (closeUp (closeDown u)) (closeUp (closeDown v)) = _ at link
          rw [upU,upV,edge] at link
          exact (towerClose% replay_deletes_along) (show (closeDown u).z < 5 by change u.z-1 < 5; omega)
            link.symm (ih vPos vLow)
        · obtain ⟨up,col⟩ := (towerClose% replay_fused_up) edge (by omega)
          have uRow : u.z-1 = 2 := by omega
          have vRow : v.z = 4 := by omega
          have uEq : closeDown u = ⟨2,u.q⟩ := by cases u; exact Site.mk.injEq .. |>.mpr ⟨uRow,rfl⟩
          have vEq : v = ⟨4,u.q⟩ := by cases v; exact Site.mk.injEq .. |>.mpr ⟨vRow,col⟩
          have value := (cap u.q).symm.trans (vEq ▸ cv)
          rw [uEq]
          split at value
          · assumption
          · contradiction
    intro del
    have downUp : closeDown (closeUp p) = p := by
      obtain ⟨j,q⟩ := p
      exact Site.mk.injEq .. |>.mpr ⟨by change j + 1 - 1 = j; omega,rfl⟩
    exact downUp ▸ transfer (closeUp p) (by change 0 < p.z+1; omega) (by change p.z+1 < 4; omega) del
  · rintro ⟨g,hg,hp⟩
    obtain ⟨group,top⟩ := List.mem_filter.mp hg
    obtain ⟨t,ht,endAt⟩ := List.any_eq_true.mp top
    have level : t.z = 4 := beq_iff_eq.mp endAt
    have path := (towerClose% replay_fusion_path) a group hp ht
    clear ht
    unfold ConnectedIn at path
    induction path with
    | seed _ stop => have h := congrArg Site.z (of_decide_eq_true stop); omega
    | @step u v hu edge rest ih =>
      by_cases vLow : v.z < 3
      · have link := (cleanClose% fuseTranslate65) a b u v (cEq u low) (cEq v vLow)
        rw [edge] at link
        exact (towerClose% replay_deletes_along) (show (closeUp u).z < 5 by change u.z+1 < 5; omega) link
          (ih vLow (fusionGroups_closed_at_edge a 5 group hp ((towerClose% replay_crystal_domain) (reaches_domain rest)).1
            (fused_symmetric a u v ▸ edge)))
      · obtain ⟨up,_⟩ := (towerClose% replay_fused_up) edge (by omega)
        have row : u.z = 2 := by omega
        have eq : u = ⟨2,u.q⟩ := by cases u; exact Site.mk.injEq .. |>.mpr ⟨row,rfl⟩
        exact eq.symm ▸ triggered u.q (eq ▸ (show pinDeletes second u from ⟨g,hg,hp⟩))

/-- Before the second settlement, the retained source band is translated up by one. -/
theorem sixFive_raisedSecondReplay_pinInput (second : Skeleton sixFive) (row : Nat) (lo : row < 4) (q : Fin 6) :
    pinInput spatial (sixFive_raisedSecondReplayInput second) ⟨row+1,q⟩ = pinInput spatial second ⟨row,q⟩ := by
  let w := sixFive_raisedSecondReplayInput second
  cases row with
  | zero =>
    have safe : ¬ pinDeletes w ⟨0,q⟩ := by
      intro h
      have c := (preliftClose% prelift_deleted_role) h
      change pinInput spatial second ⟨0,q⟩ = .C at c
      rw [(preliftClose% prelift_pinInput_floor)] at c
      split at c <;> contradiction
    exact (preliftClose% prelift_input_keeps) w 0 q (by decide) safe
  | succ row =>
    have band : row < 3 := by omega
    have eq := closeRaisedRead second ⟨row,q⟩ band
    have yes := sixFive_raisedSecondReplay_deletes (second := second) ⟨row,q⟩ band
    change pinDeletes w ⟨row+1,q⟩ ↔ pinDeletes second ⟨row,q⟩ at yes
    change Grid.raw .empty w ⟨row+1,q⟩ = Grid.raw .empty second ⟨row,q⟩ at eq
    rw [(cleanClose% cleanPinShift) w (row+1) q lo,(cleanClose% cleanPinShift) second row q (by omega),yes,eq]

/-- The raised second input supplies an extra bottom pin precisely in already occupied columns. -/
theorem sixFive_raisedSecondReplay_floor (second : Skeleton sixFive) (q : Fin 6) :
    pinInput spatial (sixFive_raisedSecondReplayInput second) ⟨0,q⟩ = pinInput spatial second ⟨0,q⟩ := by
  rw [(preliftClose% prelift_pinInput_floor)]
  change (if pinInput spatial second ⟨0,q⟩ = .empty then Role.empty else .P) = _
  rw [(preliftClose% prelift_pinInput_floor)]
  split <;> decide

/-- An append certificate after the raised second pin supplies the only remaining replay field. -/
theorem sixFive_threePin_replays_of_last_append
    (last : ∀ {r x first second third : Skeleton sixFive},
      SixFiveRoot r → SixFiveThreeTrace r x first second third → x 4 0 = .C →
      SixFiveLowSlot first 1 → SixFiveLowSlot second 2 → ¬ SixFiveLowSlot third 3 →
      AppendableDelta (pin spatial (sixFive_raisedSecondReplayInput second)) (fun z q => pinInput spatial third ⟨z.val,q⟩)) :
    SixFiveThreePinReplays := by
  constructor
  · intro r x first second third root trace anchor _ clean
    exact sixFive_threeTrace_middleReplay root trace anchor clean
  · intro r x first second third root trace anchor early middle clean
    obtain ⟨start,valid,replay⟩ := sixFive_threeTrace_raisedSecondReplay root trace anchor
    have validInput := ((shiftClose% shiftTailRules) replay valid.stableInv.2.1).1
    have append := (stackAppend_iff_appendable _ _ (sixFive_pin_K_of_A _ validInput)).mpr
      (last root trace anchor early middle clean)
    exact ⟨start,valid,.step replay append⟩

end
end TMAM
