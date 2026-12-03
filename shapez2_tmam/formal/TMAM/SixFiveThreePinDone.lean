import TMAM.SixFiveThreePinLast

namespace TMAM
open scoped Classical
set_option backward.isDefEq.respectTransparency true

local macro "doneClean%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.SixFiveCleanSlot 0 |>.str "TMAM" |>.str n.getId.toString)
local macro "doneLast%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.SixFiveThreePinLast 0 |>.str "TMAM" |>.str n.getId.toString)
local macro "doneBound%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.SixFiveThreePinBound 0 |>.str "TMAM" |>.str n.getId.toString)
local macro "doneCore%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.PinBoundFourFive 0 |>.str "TMAM" |>.str n.getId.toString)
local macro "doneShift%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.SixFiveShift 0 |>.str "TMAM" |>.str n.getId.toString)
local macro "doneClock%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.TailNormal 0 |>.str "TMAM" |>.str n.getId.toString)
local macro "doneClockSix%" n:ident : term => do
  let name := Lean.mkIdent (Lean.Name.num `_private.TMAM.TailNormal 0 |>.str "TMAM" |>.str n.getId.toString)
  `(@$name sixFive)
local macro "doneLift%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.SixFivePrelift 0 |>.str "TMAM" |>.str n.getId.toString)

private theorem doneRead (x : Skeleton sixFive) (z : Fin 5) (q : Fin 6) :
    Grid.raw .empty x ⟨z.val,q⟩ = x z q := dite_eq_left z.isLt

private def doneLowPairs (a : Raw 6 Role) (cap : Nat) : List (Site 6 × Site 6) :=
  (settlement a 5 []).filter (fun entry => entry.2.z < cap)

private def doneLowGrid (a : Raw 6 Role) (cap : Nat) : Skeleton sixFive :=
  fun z q => select .empty a (doneLowPairs a cap) ⟨z.val,q⟩

private theorem doneLowRead {a : Raw 6 Role} {d s : Site 6} {cap : Nat}
    (pair : (d,s) ∈ settlement a 5 []) (low : s.z < cap) : select .empty a (doneLowPairs a cap) d = a s := by
  have member : (d,s) ∈ doneLowPairs a cap := List.mem_filter.mpr ⟨pair,decide_eq_true low⟩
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

/-- High sources that land in the retained band can be supplied by ordinary stack appends. -/
theorem sixFive_append_arrivals_above_source_band (a : Raw 6 Role) (cap : Nat) (fits : cap ≤ 5) :
    AppendableDelta (doneLowGrid a cap) (prefixGrid (collapse sixFive .empty id a 5 []) (fun _ => cap)) := by
  let D := doneLowGrid a cap
  let full := collapse sixFive .empty id a 5 []
  let T := prefixGrid full (fun _ => cap)
  let view := deltaRaw D T
  have readD (p : Site 6) (fit : p.z < 5) : Grid.raw .empty D p = select .empty a (doneLowPairs a cap) p := by
    cases p; exact dite_eq_left fit
  have readT (p : Site 6) (lo : p.z < cap) : Grid.raw .empty T p = Grid.raw .empty full p := by
    have fit : p.z < 5 := by omega
    simp [T,prefixGrid,Grid.raw,fit,lo]
  have below (p : Site 6) (live : Grid.raw .empty T p ≠ .empty) : p.z < cap := by
    by_cases h : p.z < cap
    · exact h
    · exact (live (by by_cases fit : p.z < 5 <;> simp [T,prefixGrid,Grid.raw,fit,h])).elim
  have sourceD (p : Site 6) (fit : p.z < 5) (live : Grid.raw .empty D p ≠ .empty) :
      ∃ s, (p,s) ∈ settlement a 5 [] ∧ s.z < cap ∧ Grid.raw .empty D p = a s := by
    obtain ⟨s,mem,value⟩ := select_origin Role.empty a (doneLowPairs a cap) (p := p) (fun h => live ((readD p fit).trans h))
    exact ⟨s,(List.mem_filter.mp mem).1,of_decide_eq_true (List.mem_filter.mp mem).2,(readD p fit).trans value⟩
  have sourceT (p : Site 6) (fit : p.z < 5) (live : Grid.raw .empty T p ≠ .empty) :
      ∃ s, (p,s) ∈ settlement a 5 [] ∧ Grid.raw .empty T p = a s := by
    have read := readT p (below p live)
    have occ := (occupied_iff (Grid.raw .empty full) 5 p).mpr ⟨fit,fun h => live (read.trans h)⟩
    obtain ⟨s,pair⟩ := collapse_has_origin sixFive a 5 (d := p) occ
    exact ⟨s,pair,read.trans (collapse_read_origin sixFive a 5 pair fit).2⟩
  have readOld {p s : Site 6} (fit : p.z < 5) (pair : (p,s) ∈ settlement a 5 []) (low : s.z < cap) :
      Grid.raw .empty D p = a s := (readD p fit).trans (doneLowRead pair low)
  have pref : ColumnPrefix D T := by
    apply (doneCore% columnPrefix_of_arrivals)
    · intro z q live
      obtain ⟨s,pair,lo,read⟩ := sourceD ⟨z.val,q⟩ z.isLt (fun h => live ((doneRead D z q).symm.trans h))
      have bound : z.val ≤ s.z := settlement_nonascending a 5 [] pair
      exact (doneRead T z q).symm.trans ((readT ⟨z.val,q⟩ (show z.val < cap by omega)).trans
        ((collapse_read_origin sixFive a 5 pair z.isLt).2.trans (read.symm.trans (doneRead D z q))))
    · intro z q crystal vacant
      have target := (doneRead T z q).trans crystal
      have live : Grid.raw .empty T ⟨z.val,q⟩ ≠ .empty := fun h => Role.noConfusion (target.symm.trans h)
      obtain ⟨s,pair,value⟩ := sourceT ⟨z.val,q⟩ z.isLt live
      have hit := value.symm.trans target
      have same := settlement_crystal_fixed a 5 [] pair hit
      have low : s.z < cap := by rw [← same]; exact below _ live
      exact Role.noConfusion (vacant.symm.trans ((doneRead D z q).symm.trans ((readOld z.isLt pair low).trans hit)))
    · intro z w q vacant live prior
      obtain ⟨s,pair,value⟩ := sourceT ⟨z.val,q⟩ z.isLt (fun h => live ((doneRead T z q).symm.trans h))
      obtain ⟨t,old,lo,_⟩ := sourceD ⟨w.val,q⟩ w.isLt (fun h => prior ((doneRead D w q).symm.trans h))
      have high : cap ≤ s.z := by
        by_cases low : s.z < cap
        · exact (live ((doneRead T z q).symm.trans (value.trans
            ((readOld z.isLt pair low).symm.trans ((doneRead D z q).trans vacant))))).elim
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
  have high : cap ≤ s.z := by
    by_cases low : s.z < cap
    · exact (liveT (value.trans ((readOld fit pair low).symm.trans empty))).elim
    · omega
  obtain ⟨u,v,path,⟨t,under⟩,same,col,row⟩ := sixFive_landed_block_support pair (Nat.pos_of_ne_zero ground)
    (by have low := below p liveT; omega) fit (view := view) (by
      intro d j placed height origin
      have low : d.z < cap := height.symm ▸ below p liveT
      have dFit : d.z < 5 := by omega
      have emptyD : Grid.raw .empty D d = .empty := Classical.byContradiction (fun h => by
          obtain ⟨s',old,lo,_⟩ := sourceD d dFit h
          have eq := congrArg Site.z (settlement_unique_origin a 5 [] old placed)
          omega)
      exact (ite_eq_left emptyD).trans ((readT d low).trans (collapse_read_origin sixFive a 5 placed dFit).2))
  have stop : ({u with z := u.z-1} : Site 6) = v := by
    have level : u.z-1 = v.z := by omega
    cases u; cases v; exact Site.mk.injEq .. |>.mpr ⟨level,col⟩
  have member := adhesionGroups_closed view 5 hg hp
    (connectedIn_symm (fun a b edge => connected_symmetric view a b ▸ edge) path)
  have vLow : v.z < cap := by have := below p liveT; omega
  refine ⟨u,member,Or.inr ?_⟩
  rw [stop,readT v vLow]
  exact ((occupied_iff _ _ _).mp (collapse_read_origin sixFive a 5 under (show v.z < 5 by omega)).1).2

private abbrev DoneFixed (a : Raw 6 Role) (p : Site 6) : Prop :=
  p ∈ (stationaryGroups (adhesionGroups a 5)).flatten

private def doneUp (p : Site 6) : Site 6 := ⟨p.z+1,p.q⟩

private theorem doneLiftFixed {a b : Raw 6 Role}
    (onGround : G ((doneClock% clockView) a 2 : Skeleton sixFive))
    (shift : ∀ p : Site 6, p.z < 3 → a p ≠ .empty → b (doneUp p) = a p)
    (floor : ∀ q, a ⟨0,q⟩ ≠ .empty → b ⟨0,q⟩ ≠ .empty)
    {p : Site 6} (low : p.z < 3) (live : a p ≠ .empty) (ordinary : a p ≠ .C) : DoneFixed b (doneUp p) := by
  let clock : Skeleton sixFive := (doneClock% clockView) a 2
  let raw := Grid.raw .empty clock
  have old : p ∈ occupied raw 5 := ((doneClockSix% clockView_live) a 2 (show 2 < 5 by decide) p).mpr
    ⟨show p.z ≤ 2 by omega,ordinary,live⟩
  have route := grounded_walk_in clock onGround raw 5 (fun _ h => ⟨h,rfl⟩) old
  have copied (s : Site 6) (h : s ∈ occupied raw 5) : doneUp s ∈ occupied b 5 ∧ b (doneUp s) = raw s := by
    obtain ⟨under,notC,nonempty⟩ := ((doneClockSix% clockView_live) a 2 (show 2 < 5 by decide) s).mp h
    have eq := shift s (by omega) nonempty
    exact ⟨(occupied_iff _ _ _).mpr ⟨by change s.z+1 < 5; omega,fun zero => nonempty (eq.symm.trans zero)⟩,
      eq.trans ((doneClockSix% clockView_value) a 2 (show 2 < 5 by decide) s under notC).symm⟩
  have target := reaches_map (occupied raw 5) (occupied b 5) (supportWalk raw) (supportWalk b)
    (·.z == 0) (·.z == 0) doneUp (fun s hs => (copied s hs).1) (by
      intro u hu v hv edge
      unfold supportWalk connected lowerStep at edge ⊢
      rw [(copied u hu).2,(copied v hv).2]
      simpa only [doneUp,Bool.and_eq_true_iff,Bool.or_eq_true_iff,beq_iff_eq,Nat.add_right_cancel_iff] using edge) (by
      intro s hs seed
      have z : s.z = 0 := beq_iff_eq.mp seed
      have eq : s = ⟨0,s.q⟩ := by cases s; exact Site.mk.injEq .. |>.mpr ⟨z,rfl⟩
      have nonempty := ((doneClockSix% clockView_live) a 2 (show 2 < 5 by decide) s).mp hs |>.2.2
      have foot : (⟨0,s.q⟩ : Site 6) ∈ occupied b 5 := (occupied_iff _ _ _).mpr
        ⟨show 0 < 5 by decide,floor s.q (eq ▸ nonempty)⟩
      exact .step (copied s hs).1 (Bool.or_eq_true_iff.mpr (Or.inr (by simp [lowerStep,doneUp,z]))) (.seed foot rfl)) route
  obtain ⟨g,hg,mem⟩ := adhesionGroups_cover b 5 (copied p old).1
  have groundPath := group_reaches_of_walk b 5 (·.z == 0) target hg mem
  exact List.mem_flatten.mpr ⟨g,supportReach_ground_stationary _ ((reach_iff _ _ _ _).mpr groundPath),mem⟩

private theorem doneSecondFixed {r first second third : Skeleton sixFive} (root : SixFiveRoot r)
    (before : StackAppend r first) (between : StackAppend (pin spatial first) second)
    (after : StackAppend (pin spatial second) third) :
    let b := pinInput spatial (sixFive_preparedSecondReplayInput second third)
    ∀ p ∈ occupied b 5, p.z < 4 → DoneFixed b p := by
  let a := pinInput spatial second
  let b := pinInput spatial (sixFive_preparedSecondReplayInput second third)
  have tail : TailForm r second 1 := .step (.zero before) between
  have sourceGround : G ((doneClock% clockView) a 2 : Skeleton sixFive) :=
    (doneClock% pinInput_clock_grounded) second 1 (show 1+1 < 5 by decide)
      (pin_clock_prefix_grounded tail (by decide))
  have floor (q : Fin 6) (live : a ⟨0,q⟩ ≠ .empty) : b ⟨0,q⟩ ≠ .empty := by
    rw [show b ⟨0,q⟩ = pinInput spatial third ⟨0,q⟩ from sixFive_preparedSecondReplay_floor root before between after q]
    have old : second 0 q ≠ .empty := fun h => live (((doneLift% prelift_pinInput_floor) second q).trans (ite_eq_left h))
    have needle : a ⟨0,q⟩ = .P := ((doneLift% prelift_pinInput_floor) second q).trans (ite_eq_right old)
    have keep := (doneLast% lastFloorKeeps) (stackAppend_columnPrefix
      (sixFive_pin_K_of_A second ((doneLast% lastTailRules) root before between).2) after) ((doneLast% lastColumnFloor) needle)
    exact fun h => Role.noConfusion ((ite_eq_right keep : (if third 0 q = .empty then Role.empty else .P) = .P).symm.trans
      (((doneLift% prelift_pinInput_floor) third q).symm.trans h))
  have band (z : Nat) (pos : 0 < z) (lo : z < 3) (q : Fin 6) : b ⟨z+1,q⟩ = a ⟨z,q⟩ := by
    have read := sixFive_preparedSecondReplay_band root before between after z pos (by omega) q
    exact read.trans (ite_eq_right (fun h => by have := h.1; omega))
  have one (q : Fin 6) (live : a ⟨0,q⟩ ≠ .empty) : b ⟨1,q⟩ = a ⟨0,q⟩ := by
    have read := sixFive_preparedSecondReplay_firstRow root before between after q
    exact read.trans (ite_eq_right (fun h => live (((doneLift% prelift_pinInput_floor) second q).trans (ite_eq_left h.1))))
  have copy (p : Site 6) (lo : p.z < 3) (live : a p ≠ .empty) : b (doneUp p) = a p := by
    obtain ⟨z,q⟩ := p
    cases z with
    | zero => exact one q live
    | succ z => exact band (z+1) (by omega) lo q
  have floorLive (q : Fin 6) (live : b ⟨1,q⟩ ≠ .empty) : b ⟨0,q⟩ ≠ .empty := by
    have read := sixFive_preparedSecondReplay_firstRow root before between after q
    split at read
    · rename_i fresh
      have pin := (sixFive_preparedSecondReplay_floor root before between after q).trans
        (((doneLift% prelift_pinInput_floor) third q).trans (ite_eq_right fresh.2))
      exact fun h => Role.noConfusion (pin.symm.trans h)
    · exact floor q (fun h => live (read.trans h))
  change ∀ p ∈ occupied b 5, p.z < 4 → DoneFixed b p
  intro p mem low
  have live := ((occupied_iff _ _ _).mp mem).2
  obtain ⟨z,q⟩ := p
  have rows : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by change z < 4 at low; omega
  rcases rows with rfl | rfl | rfl | rfl
  · exact (doneShift% fixedAt_ground) mem rfl
  · have bottom : (⟨0,q⟩ : Site 6) ∈ occupied b 5 := (occupied_iff _ _ _).mpr ⟨show 0 < 5 by decide,floorLive q live⟩
    exact stationary_cell_above b 5 0 q ((doneShift% fixedAt_ground) bottom rfl) mem
  · have noC : a ⟨1,q⟩ ≠ .C := by
      have support : second 0 q ≠ .C := fun c => Nat.not_succ_le_zero 0 (tailForm_pin_le_crystal tail 0 q c)
      have value := ((doneLift% prelift_input_keeps) second 0 q (by decide) ((doneLast% lastNoncrystal) support)).trans (doneRead second 0 q)
      exact fun c => support (value.symm.trans c)
    exact doneLiftFixed sourceGround copy floor (show 1 < 3 by decide)
      (fun h => live ((band 1 (by decide) (by decide) q).trans h)) noC
  · by_cases crystal : a ⟨2,q⟩ = .C
    · have read := (doneClean% cleanPinShift) second 1 q (by decide)
      have retained : ¬ pinDeletes second ⟨1,q⟩ := fun h => Role.noConfusion (crystal.symm.trans (read.trans (ite_eq_left h)))
      have c := (doneRead second 1 q).symm.trans (((doneLift% prelift_input_keeps) second 1 q (by decide) retained).symm.trans crystal)
      have cert := (doneCore% pin_low_crystal_stationary_in) tail ((doneLast% lastTailRules) root before between).2
        1 q (by decide) c (by decide) retained a (fun _ _ => rfl)
      have live1 : a ⟨1,q⟩ ≠ .empty := by
        obtain ⟨g,hg,hm⟩ := List.mem_flatten.mp (cert 1 (by decide))
        exact ((occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ (stationaryGroups_subset _ hg) hm)).2
      have n1 : a ⟨1,q⟩ ≠ .C := by
        intro h
        have e := (doneClean% cleanPinShift) second 0 q (by decide)
        by_cases del : pinDeletes second ⟨0,q⟩
        · exact Role.noConfusion (h.symm.trans (e.trans (ite_eq_left del)))
        · have c0 := (doneRead second 0 q).symm.trans ((e.trans (ite_eq_right del)).symm.trans h)
          exact Nat.not_succ_le_zero 0 (tailForm_pin_le_crystal tail 0 q c0)
      exact stationary_cell_above b 5 2 q (doneLiftFixed sourceGround copy floor (show 1 < 3 by decide) live1 n1) mem
    · exact doneLiftFixed sourceGround copy floor (show 2 < 3 by decide)
        (fun h => live ((band 2 (by decide) (by decide) q).trans h)) crystal

private noncomputable def doneKeep (second : Skeleton sixFive) (q : Fin 6) : Bool := by
  classical
  exact decide (¬ SixFiveSecondFloorFall second q)

private theorem doneSourceValue {second : Skeleton sixFive} {q : Fin 6}
    (live : pinInput spatial second ⟨3,q⟩ ≠ .empty) : pinInput spatial second ⟨3,q⟩ = second 2 q := by
  have e := (doneClean% cleanPinShift) second 2 q (by decide)
  by_cases safe : pinDeletes second ⟨2,q⟩
  · exact (live (e.trans (ite_eq_left safe))).elim
  · exact e.trans ((ite_eq_right safe).trans (doneRead second 2 q))

private theorem doneSecondTopLifts {r first second third : Skeleton sixFive} (root : SixFiveRoot r)
    (before : StackAppend r first) (between : StackAppend (pin spatial first) second)
    (after : StackAppend (pin spatial second) third) {q : Fin 6} {d e : Site 6}
    (keep : doneKeep second q = true)
    (old : (d,⟨3,q⟩) ∈ settlement (pinInput spatial second) 5 [])
    (new : (e,⟨4,q⟩) ∈ settlement (pinInput spatial (sixFive_preparedSecondReplayInput second third)) 5 []) :
    e = doneUp d := by
  classical
  let a := pinInput spatial second
  let b := pinInput spatial (sixFive_preparedSecondReplayInput second third)
  have low := (doneLast% lastRawFixed) root before between
  have shifted (w : Fin 6) (z : Nat) (pos : 0 < z) (h : z < 3) : b ⟨z+1,w⟩ = a ⟨z,w⟩ := by
    exact (sixFive_preparedSecondReplay_band root before between after z pos (by omega) w).trans
      (ite_eq_right (fun bad => by have := bad.1; omega))
  have copy (w : Fin 6) : b ⟨4,w⟩ = if doneKeep second w then a ⟨3,w⟩ else .empty := by
    have e := sixFive_preparedSecondReplay_band root before between after 3 (by decide) (by decide) w
    by_cases fall : SixFiveSecondFloorFall second w <;> simpa [doneKeep,fall] using e
  have foot (w : Fin 6) (hit : b ⟨4,w⟩ = .C) : b ⟨3,w⟩ ≠ .empty := by
    rw [copy] at hit
    split at hit
    · exact fun h => low.2 w hit ((shifted w 2 (by decide) (by decide)).symm.trans h)
    · exact Role.noConfusion hit
  have closed (v w : Fin 6) (kept : doneKeep second v = true) (edge : connected a ⟨3,v⟩ ⟨3,w⟩ = true) :
      doneKeep second w = true := by
    apply decide_eq_true
    intro fall
    have n := (doneLast% lastSrcN) (sixFive_secondFloorFall_source root before between fall).2.2
    have live : a ⟨3,v⟩ ≠ .empty := fun h => by
      change connected (pinInput spatial second) ⟨3,v⟩ ⟨3,w⟩ = true at edge
      simp [connected,show pinInput spatial second ⟨3,v⟩ = .empty from h] at edge
    have near : ringAdjacent w v = true := by
      have rev := (connected_symmetric a ⟨3,v⟩ ⟨3,w⟩).symm.trans edge
      have info : ((a ⟨3,v⟩ != .empty) && (a ⟨3,v⟩ != .P) && ringAdjacent w v) = true := by
        simpa [connected,show a ⟨3,w⟩ = .N from n] using rev
      exact (Bool.and_eq_true_iff.mp info).2
    have src : a ⟨3,v⟩ = second 2 v := doneSourceValue live
    have notPin : a ⟨3,v⟩ ≠ .P := fun h => by
      simp [connected,show a ⟨3,w⟩ = .N from n,h] at edge
    have notCrystal := (doneLast% lastCannotTouchCrystal) root before between fall near
    have normal : a ⟨3,v⟩ = .N := by
      cases h : a ⟨3,v⟩ with
      | empty => exact (live h).elim
      | N => rfl
      | P => exact (notPin h).elim
      | C => exact (notCrystal h).elim
    exact (of_decide_eq_true kept : ¬ SixFiveSecondFloorFall second v)
      ((doneLast% lastSecondFallNeighbor) fall (sixFive_secondFloorFall_source root before between fall).2.2 near (src.symm.trans normal))
  have paths w := sixFive_shift_top_paths (row := 3) (show 3+1 < 5 by decide) copy closed q w keep
  have positive : 0 < d.z := by
    by_cases bottom : d.z = 0
    · have eq : d = ⟨0,q⟩ := by cases d; exact Site.mk.injEq .. |>.mpr ⟨bottom,settlement_column a 5 [] old⟩
      exact ((of_decide_eq_true keep : ¬ SixFiveSecondFloorFall second q) (show (⟨0,q⟩,⟨3,q⟩) ∈ settlement a 5 [] from eq ▸ old)).elim
    · omega
  have lift := sixFive_shift_top_landing old new (show 0 < 3 by decide) positive low.1
    (doneSecondFixed root before between after) low.2 foot paths (by
      intro w path z under
      change b ⟨z+1,w⟩ ≠ .empty ↔ a ⟨z,w⟩ ≠ .empty
      cases z with
      | succ z => rw [shifted w (z+1) (by omega) under]
      | zero =>
        have member := reaches_domain (connectedIn_symm (fun u v h => connected_symmetric a u v ▸ h) path)
        have alive := ((occupied_iff _ _ _).mp (List.mem_filter.mp member).1).2
        have newer := (paths w).mp path
        have newMem := reaches_domain (connectedIn_symm (fun u v h => connected_symmetric b u v ▸ h) newer)
        have newLive := ((occupied_iff _ _ _).mp (List.mem_filter.mp newMem).1).2
        have keepW : doneKeep second w = true := by
          cases flag : doneKeep second w
          · exact (newLive ((copy w).trans (ite_eq_right (fun h => Bool.noConfusion (flag.symm.trans h))))).elim
          · rfl
        have noFresh : ¬ (doneLast% lastFresh) second third w := by
          intro fresh
          rcases ((doneLast% lastFreshLow) root before between after fresh).2 with h | h
          · exact alive ((doneSourceValue alive).trans h)
          · exact (of_decide_eq_true keepW : ¬ SixFiveSecondFloorFall second w) h
        have cell := (sixFive_preparedSecondReplay_firstRow root before between after w).trans (ite_eq_right noFresh)
        rw [show b ⟨0+1,w⟩ = a ⟨0,w⟩ from cell])
  exact lift

private theorem doneCollapseFromPairs {a b : Raw 6 Role} {cap : Nat} {floor arrival : Fin 6 → Role}
    (floorRead : ∀ q, b ⟨0,q⟩ = floor q) (firstRead : ∀ q, b ⟨1,q⟩ = arrival q)
    (fixed : ∀ s ∈ occupied b 5, s.z < 2 → DoneFixed b s)
    (forward : ∀ {d s}, (d,s) ∈ settlement a 5 [] → 0 < d.z → s.z < cap →
      (doneUp d,doneUp s) ∈ settlement b 5 [] ∧ b (doneUp s) = a s)
    (back : ∀ {e t}, (e,t) ∈ settlement b 5 [] → 2 ≤ t.z →
      ∃ d s, (d,s) ∈ settlement a 5 [] ∧ 0 < d.z ∧ s.z < cap ∧ e = doneUp d ∧ t = doneUp s ∧ b t = a s) :
    collapse sixFive .empty id b 5 [] = raiseWithFloor (doneLowGrid a cap) floor arrival := by
  have low (d : Site 6) (h : d.z < 2) : select .empty b (settlement b 5 []) d = b d := by
    apply eqOfLive
    · intro live
      obtain ⟨s,pair,value⟩ := select_origin .empty b (settlement b 5 []) (p := d) live
      by_cases under : s.z < 2
      · have eq := settlement_unique_destination b 5 [] pair
          ((doneShift% fixedAt_pair) (fixed s (settlement_preserves_occupied_source b 5 pair) under))
        exact value.trans (congrArg b eq).symm
      · obtain ⟨d',_,_,pos,_,eq,_,_⟩ := back pair (by omega)
        have levels := congrArg Site.z eq
        change d.z = d'.z+1 at levels
        omega
    · intro live
      exact select_settlement_source .empty id b 5 [] ((doneShift% fixedAt_pair) (fixed d
        ((occupied_iff _ _ _).mpr ⟨by omega,live⟩) h))
  have upper (d : Site 6) (pos : 0 < d.z) :
      select .empty b (settlement b 5 []) (doneUp d) = select .empty a (doneLowPairs a cap) d := by
    apply eqOfLive
    · intro live
      obtain ⟨s,pair,value⟩ := select_origin .empty b (settlement b 5 []) (p := doneUp d) live
      have under : 2 ≤ s.z := by have h := settlement_nonascending b 5 [] pair; change d.z+1 ≤ s.z at h; omega
      obtain ⟨d',t,old,_,fit,eq,_,role⟩ := back pair under
      have level : d.z+1 = d'.z+1 := congrArg Site.z eq
      have col : (doneUp d).q = (doneUp d').q := congrArg Site.q eq
      have same : d = d' := by cases d; cases d'; exact Site.mk.injEq .. |>.mpr ⟨Nat.add_right_cancel level,col⟩
      exact value.trans (role.trans ((congrArg (select .empty a (doneLowPairs a cap)) same).trans (doneLowRead old fit)).symm)
    · intro live
      obtain ⟨s,pair,value⟩ := select_origin .empty a (doneLowPairs a cap) live
      obtain ⟨origin,fit⟩ := List.mem_filter.mp pair
      have h := forward origin pos (of_decide_eq_true fit)
      exact (select_settlement_source .empty id b 5 [] h.1).trans (h.2.trans value.symm)
  funext height q
  obtain ⟨z,fit⟩ := height
  match z with
  | 0 =>
    change select .empty b (settlement b 5 []) ⟨0,q⟩ = floor q
    exact (low ⟨0,q⟩ (show 0 < 2 by decide)).trans (floorRead q)
  | 1 =>
    change select .empty b (settlement b 5 []) ⟨1,q⟩ = arrival q
    exact (low ⟨1,q⟩ (show 1 < 2 by decide)).trans (firstRead q)
  | z+2 =>
    change select .empty b (settlement b 5 []) (doneUp ⟨z+1,q⟩) = select .empty a (doneLowPairs a cap) ⟨z+1,q⟩
    exact upper ⟨z+1,q⟩ (show 0 < z+1 by omega)
where
  eqOfLive {a b : Role} (one : a ≠ .empty → a = b) (two : b ≠ .empty → a = b) : a = b := by
    by_cases ha : a = .empty
    · by_cases hb : b = .empty
      · exact ha.trans hb.symm
      · exact two hb
    · exact one ha

private theorem doneSecondCollapse {r first second third : Skeleton sixFive} (root : SixFiveRoot r)
    (before : StackAppend r first) (between : StackAppend (pin spatial first) second)
    (after : StackAppend (pin spatial second) third) :
    pin spatial (sixFive_preparedSecondReplayInput second third) =
      raiseWithFloor (doneLowGrid (pinInput spatial second) 4) (fun q => pinInput spatial third ⟨0,q⟩) (third 0) := by
  classical
  let a := pinInput spatial second
  let b := pinInput spatial (sixFive_preparedSecondReplayInput second third)
  have fixedA := (doneLast% lastRawFixed) root before between
  have fixedB := doneSecondFixed root before between after
  have read1 (q : Fin 6) : b ⟨1,q⟩ = third 0 q := by
    have e := sixFive_preparedSecondReplay_firstRow root before between after q
    by_cases fresh : (doneLast% lastFresh) second third q
    · exact e.trans (ite_eq_left fresh)
    · rw [ite_eq_right fresh] at e
      by_cases gap : second 0 q = .empty
      · have blank : third 0 q = .empty := Classical.byContradiction (fun h => fresh ⟨gap,h⟩)
        exact e.trans (((doneLift% prelift_pinInput_floor) second q).trans ((ite_eq_left gap).trans blank.symm))
      · have pin := ((doneLift% prelift_pinInput_floor) second q).trans (ite_eq_right gap)
        have f := (doneLast% lastColumnFloor) pin
        have live : (⟨0,q⟩ : Site 6) ∈ occupied a 5 := (occupied_iff _ _ _).mpr
          ⟨show 0 < 5 by decide,fun h => Role.noConfusion (pin.symm.trans h)⟩
        have pair := (doneShift% fixedAt_pair) ((doneShift% fixedAt_ground) live rfl)
        have keep := columnPrefix_keeps (stackAppend_columnPrefix (sixFive_pin_K_of_A second
          ((doneLast% lastTailRules) root before between).2) after) ⟨0,q⟩ (fun h => f ((doneRead _ 0 q).symm.trans h))
        exact e.trans (((collapse_read_origin sixFive a 5 pair (show 0 < 5 by decide)).2).symm.trans (keep.symm.trans (doneRead third 0 q)))
  have middle (q : Fin 6) (z : Nat) (pos : 0 < z) (lo : z < 3) : b ⟨z+1,q⟩ = a ⟨z,q⟩ :=
    (sixFive_preparedSecondReplay_band root before between after z pos (by omega) q).trans
      (ite_eq_right (fun h => by have := h.1; omega))
  have top (q : Fin 6) : b ⟨4,q⟩ = if doneKeep second q then a ⟨3,q⟩ else .empty := by
    have h := sixFive_preparedSecondReplay_band root before between after 3 (by decide) (by decide) q
    by_cases drop : SixFiveSecondFloorFall second q <;> simpa [doneKeep,drop] using h
  have oldTop (q : Fin 6) (live : a ⟨3,q⟩ ≠ .empty) : ∃ d, (d,⟨3,q⟩) ∈ settlement a 5 [] :=
    (doneClean% cleanTopOrigin) a ⟨3,q⟩ (show 0 < 3 by decide) (show 3 < 5 by decide) live
      (fun p lo h => fixedA.1 p ((occupied_iff _ _ _).mpr ⟨by change p.z < 3 at lo; omega,h⟩) lo) (fixedA.2 q)
  have newTop (q : Fin 6) (keep : doneKeep second q = true) (live : a ⟨3,q⟩ ≠ .empty) :
      ∃ e, (e,⟨4,q⟩) ∈ settlement b 5 [] := by
    have copy := (top q).trans (ite_eq_left keep)
    exact (doneClean% cleanTopOrigin) b ⟨4,q⟩ (show 0 < 4 by decide) (show 4 < 5 by decide)
      (fun h => live (copy.symm.trans h)) (fun p lo h => fixedB p ((occupied_iff _ _ _).mpr ⟨by change p.z < 4 at lo; omega,h⟩) lo)
      (fun c h => fixedA.2 q (copy.symm.trans c) ((middle q 2 (by decide) (by decide)).symm.trans h))
  change collapse sixFive .empty id b 5 [] = _
  refine doneCollapseFromPairs (sixFive_preparedSecondReplay_floor root before between after) read1
    (fun p hp low => fixedB p hp (by omega)) ?_ ?_
  · intro d s pair pos fit
    have bound := settlement_nonascending a 5 [] pair
    have sPos : 0 < s.z := by omega
    have live := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ pair)).2
    by_cases under : s.z < 3
    · have eq := settlement_unique_destination a 5 [] pair
        ((doneShift% fixedAt_pair) (fixedA.1 _ (settlement_preserves_occupied_source _ _ pair) under))
      have read : b (doneUp s) = a s := by cases s; exact middle _ _ sPos under
      have mem : doneUp s ∈ occupied b 5 := (occupied_iff _ _ _).mpr
        ⟨by change s.z+1 < 5; omega,fun h => live (read.symm.trans h)⟩
      exact ⟨eq.symm ▸ (doneShift% fixedAt_pair) (fixedB _ mem (by change s.z+1 < 4; omega)),read⟩
    · have level : s.z = 3 := by omega
      have eq : s = ⟨3,s.q⟩ := by cases s; exact Site.mk.injEq .. |>.mpr ⟨level,rfl⟩
      rw [eq] at pair live
      have keep : doneKeep second s.q = true := by
        apply decide_eq_true
        intro fall
        have same : d.z = 0 := congrArg Site.z (settlement_unique_destination a 5 [] pair fall)
        omega
      obtain ⟨e,new⟩ := newTop s.q keep live
      have same := doneSecondTopLifts root before between after keep pair new
      refine ⟨?_,?_⟩
      · rw [eq,← same]; exact new
      · rw [eq]; exact (top s.q).trans (ite_eq_left keep)
  · intro e t pair under
    obtain ⟨fit,live⟩ := (occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ pair)
    by_cases firstRows : t.z < 4
    · let s : Site 6 := ⟨t.z-1,t.q⟩
      have eq : doneUp s = t := by
        have level : t.z-1+1 = t.z := by omega
        cases t
        exact Site.mk.injEq .. |>.mpr ⟨level,rfl⟩
      have read : b t = a s := by rw [← eq]; exact middle _ _ (by change 0 < t.z-1; omega) (by change t.z-1 < 3; omega)
      have mem : s ∈ occupied a 5 := (occupied_iff _ _ _).mpr ⟨by change t.z-1 < 5; omega,read ▸ live⟩
      exact ⟨s,s,(doneShift% fixedAt_pair) (fixedA.1 s mem (by change t.z-1 < 3; omega)),
        by change 0 < t.z-1; omega,by change t.z-1 < 4; omega,
        (settlement_unique_destination b 5 [] pair ((doneShift% fixedAt_pair)
          (fixedB _ (settlement_preserves_occupied_source _ _ pair) firstRows))).trans eq.symm,eq.symm,read⟩
    · have z : t.z = 4 := by omega
      have eq : t = ⟨4,t.q⟩ := by cases t; exact Site.mk.injEq .. |>.mpr ⟨z,rfl⟩
      have keep : doneKeep second t.q = true := by
        cases flag : doneKeep second t.q
        · exact (live (eq.symm ▸ ((top t.q).trans (ite_eq_right (fun h => Bool.noConfusion (flag.symm.trans h)))))).elim
        · rfl
      have read : b t = a ⟨3,t.q⟩ := (congrArg b eq).trans ((top t.q).trans (ite_eq_left keep))
      obtain ⟨d,old⟩ := oldTop t.q (read ▸ live)
      have pos : 0 < d.z := by
        by_cases bot : d.z = 0
        · have same : d = ⟨0,t.q⟩ := by cases d; exact Site.mk.injEq .. |>.mpr ⟨bot,settlement_column a 5 [] old⟩
          exact ((of_decide_eq_true keep : ¬ SixFiveSecondFloorFall second t.q) (show (⟨0,t.q⟩,⟨3,t.q⟩) ∈ settlement a 5 [] from same ▸ old)).elim
        · omega
      exact ⟨d,⟨3,t.q⟩,old,pos,show 3 < 4 by decide,doneSecondTopLifts root before between after keep old (eq ▸ pair),eq,read⟩

/-- After preparing the delayed floor cells, the second pin can append all remaining ordinary arrivals. -/
theorem sixFive_threeTrace_last_secondAppend {r x first second third : Skeleton sixFive}
    (root : SixFiveRoot r) (trace : SixFiveThreeTrace r x first second third) (clean : ¬ SixFiveLowSlot third 3) :
    AppendableDelta (pin spatial (sixFive_preparedSecondReplayInput second third)) (fun z q => pinInput spatial third ⟨z.val,q⟩) := by
  have old := (stackAppend_iff_appendable _ _ (sixFive_pin_K_of_A second
    ((doneLast% lastTailRules) root trace.before trace.between).2)).mp trace.middle
  have lower := appendableDelta_trans (sixFive_append_arrivals_above_source_band (pinInput spatial second) 4 (by decide))
    (appendableDelta_truncate old 4)
  have append := appendableDelta_raiseWithFloor lower (fun q => pinInput spatial third ⟨0,q⟩)
  have eq : raiseWithFloor (prefixGrid third (fun _ => 4)) (fun q => pinInput spatial third ⟨0,q⟩) (third 0) =
      (fun z q => pinInput spatial third ⟨z.val,q⟩ : Skeleton sixFive) := by
    funext z q
    have rows : ∀ z : Fin 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
    have read (row : Nat) (low : row ≤ 3) := (doneLift% prelift_input_keeps) third row q (by omega)
      (fun hit => clean ⟨⟨row,q⟩,hit,low⟩)
    rcases rows z with rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact (read 0 (by decide)).symm
    · exact (read 1 (by decide)).symm
    · exact (read 2 (by decide)).symm
    · exact (read 3 (by decide)).symm
  change AppendableDelta (raiseWithFloor (doneLowGrid (pinInput spatial second) 4)
    (fun q => pinInput spatial third ⟨0,q⟩) (third 0))
    (raiseWithFloor (prefixGrid third (fun _ => 4)) (fun q => pinInput spatial third ⟨0,q⟩) (third 0)) at append
  rw [← doneSecondCollapse root trace.before trace.between trace.middle,eq] at append
  exact append

local macro "doneClose%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.SixFiveThreePinClose 0 |>.str "TMAM" |>.str n.getId.toString)

/-- Before settlement the pruned first pin has the translated ordinary band and the second pin's triggers. -/
theorem sixFive_threeTrace_last_firstRaw {first second : Skeleton sixFive}
    (chain : StackAppend (pin spatial first) second) (rules : A first) (q : Fin 6) :
    let a := pinInput spatial first
    let b := pinInput spatial (sixFive_lastReplayStart first first second)
    b ⟨0,q⟩ = pinInput spatial second ⟨0,q⟩ ∧ b ⟨1,q⟩ = second 0 q ∧ b ⟨2,q⟩ = a ⟨1,q⟩ ∧
      b ⟨3,q⟩ = (if sixFiveLastDrop first second q then .empty else a ⟨2,q⟩) ∧
      b ⟨4,q⟩ = (if pinDeletes second ⟨2,q⟩ then .C else .empty) := by
  classical
  let y := (doneClean% cleanSecondStart) first first second
  let tower := (doneLast% lastTower) first second
  let mark := fun q => pinDeletes second ⟨2,q⟩
  let original := sixFive_firstReplayBeforeLatePrune first second
  let t := sixFive_lastReplayStart first first second
  let b := pinInput spatial t
  have orig : original = (doneBound% framed65) y 3 tower := by
    funext z w
    have rows : ∀ z : Fin 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
    rcases rows z with rfl | rfl | rfl | rfl | rfl <;> rfl
  have delete (w : Fin 6) : pinDeletes y ⟨2,w⟩ ↔ pinDeletes first ⟨1,w⟩ :=
    (doneClean% cleanShiftDeletions) chain ⟨1,w⟩ (show 1 ≤ 1 by decide)
  have tall (w : Fin 6) : 4 ≤ tower w ↔ pinDeletes y ⟨2,w⟩ := by
    rw [delete]
    change (4 ≤ (if pinDeletes first ⟨1,w⟩ then 4 else if mark w then 3 else 0 : Nat)) ↔ _
    by_cases h : pinDeletes first ⟨1,w⟩ <;> by_cases keep : mark w <;> simp [h,keep]
  have height (w : Fin 6) : 3 ≤ tower w ↔ pinDeletes y ⟨2,w⟩ ∨ mark w := by
    rw [delete]
    change (3 ≤ (if pinDeletes first ⟨1,w⟩ then 4 else if mark w then 3 else 0 : Nat)) ↔ _
    by_cases h : pinDeletes first ⟨1,w⟩ <;> by_cases keep : mark w <;> simp [h,keep]
  have foot (w : Fin 6) (h : 3 ≤ tower w) : y 2 w = .C := by
    have c := (doneLast% lastTowerFoot) chain w h
    have no : sixFiveDropMoving first second w ≠ true := fun flag =>
      Role.noConfusion (((doneClean% cleanMarked) flag).2.1.symm.trans c)
    change (if (2 : Nat) = 2 ∧ sixFiveDropMoving first second w = true then Role.empty else first 1 w) = .C
    simp [no,c]
  have kept (w : Fin 6) (h : mark w) : ¬ pinDeletes y ⟨2,w⟩ := by
    have c := (doneRead second 2 w).symm.trans ((doneLift% prelift_deleted_role) h)
    have old := stackAppend_crystal_source chain 2 w c
    obtain ⟨_,_,safe⟩ := pin_crystal_origin_unbroken first ⟨2,w⟩ (show 2 < 5 by decide) ((doneRead _ 2 w).trans old)
    intro bad
    obtain ⟨g,hg,mem⟩ := (delete w).mp bad
    exact safe g hg mem
  have low (p : Site 6) (h : p.z < 4) : pinInput spatial original p = pinInput spatial y p := by
    rw [orig]
    exact (doneClose% closeFrameLowInput) tall foot p h
  have top : pinInput spatial original ⟨4,q⟩ = if mark q then .C else .empty := by
    rw [orig]
    exact (doneClose% closeFrameTopInput) tall foot height kept q
  have raw := (doneClean% cleanSecondInput) chain rules q
  have row1 := (sixFive_firstReplay_late_prune first second 0 (by decide) q).trans
    ((ite_eq_right (show ¬ ((0 : Nat) = 2 ∧ _) from fun h => Nat.noConfusion h.1)).trans ((low ⟨1,q⟩ (show 1 < 4 by decide)).trans raw.2.1))
  have row2 := (sixFive_firstReplay_late_prune first second 1 (by decide) q).trans
    ((ite_eq_right (show ¬ ((1 : Nat) = 2 ∧ _) from fun h => Nat.noConfusion (Nat.succ.inj h.1))).trans ((low ⟨2,q⟩ (show 2 < 4 by decide)).trans raw.2.2.1))
  have row3 : b ⟨3,q⟩ = if sixFiveLastDrop first second q then .empty else pinInput spatial first ⟨2,q⟩ := by
    rw [show b ⟨3,q⟩ = pinInput spatial t ⟨2+1,q⟩ from rfl,sixFive_firstReplay_late_prune first second 2 (by decide) q,
      low ⟨3,q⟩ (show 3 < 4 by decide),raw.2.2.2.1]
    by_cases late : SixFiveSecondFloorFall second q ∧ first 1 q = .N
    · have h : sixFiveLastDrop first second q = true := decide_eq_true (.inr late)
      simp [late,h]
    · cases h : sixFiveDropMoving first second q
      · have tag : sixFiveLastDrop first second q = false := decide_eq_false (fun h' : sixFiveDropMoving first second q = true ∨ _ => h'.elim
          (fun eq => Bool.noConfusion (h.symm.trans eq)) late)
        simp [late,tag]
      · have tag : sixFiveLastDrop first second q = true := decide_eq_true (.inl h)
        simp [late,tag]
  have row4 := (sixFive_firstReplay_late_prune first second 3 (by decide) q).trans
    ((ite_eq_right (show ¬ ((3 : Nat) = 2 ∧ _) from fun h => by have e := h.1; omega)).trans top)
  have floor : b ⟨0,q⟩ = pinInput spatial second ⟨0,q⟩ := by
    rw [show b ⟨0,q⟩ = pinInput spatial original ⟨0,q⟩ from rfl]
    exact (low ⟨0,q⟩ (show 0 < 4 by decide)).trans raw.1
  exact ⟨floor,row1,row2,row3,row4⟩

/-- The extra late-pruned normal source has at most one horizontal neighbor in the first pin's raw input. -/
theorem sixFive_threeTrace_last_firstLeaf {r x first second third : Skeleton sixFive}
    (root : SixFiveRoot r) (trace : SixFiveThreeTrace r x first second third) (anchor : x 4 0 = .C)
    (early : SixFiveLowSlot first 1) (late : SixFiveLowSlot second 2) {q : Fin 6}
    (lag : SixFiveSecondFloorFall second q) (normal : first 1 q = .N) :
    ∃ l : Fin 6, pinInput spatial first ⟨2,l⟩ = .C ∧
      ∀ w, connected (pinInput spatial first) ⟨2,q⟩ ⟨2,w⟩ = true → w = l := by
  obtain ⟨e,earlyHit⟩ := (sixFive_lowSlot_iff_row first 1 (by decide)).mp early
  obtain ⟨l,lateHit⟩ := (sixFive_lowSlot_iff_row second 2 (by decide)).mp late
  have atThree := (doneBound% threePinAnchor65) trace 0 anchor
  have two : SixFiveTwoTrace r (pin spatial second) first second := ⟨trace.before,trace.between,.refl⟩
  have facts := sixFive_twoTrace_double_slot_geometry two ((doneLast% lastTailRules) root trace.before trace.between).1
    atThree.2.2.2.2.1 earlyHit lateHit
  have zero := sixFive_secondFloorFall_column root trace anchor early late lag
  have atEarly := (doneLift% prelift_input_deleted) first 1 e (by decide) earlyHit
  have n := (doneLast% lastFirstNormal) first q normal
  refine ⟨l,facts.tower.2.2.1,?_⟩
  intro w edge
  have bond : (pinInput spatial first ⟨2,w⟩ != .empty && pinInput spatial first ⟨2,w⟩ != .P && ringAdjacent q w) = true := by
    simpa [connected,n] using edge
  have near := (Bool.and_eq_true_iff.mp bond).2
  rw [zero] at near
  have neighbors : ∀ w : Fin 6, ringAdjacent 3 w = true → w = 2 ∨ w = 4 := by decide
  have wLive := bne_iff_ne.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp bond).1).1
  rcases facts.columns with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (neighbors w near).resolve_left (fun h => wLive (h.symm ▸ atEarly))
  · exact (neighbors w near).resolve_right (fun h => wLive (h.symm ▸ atEarly))

/-- Deleting a source that has a single neighbor does not cut paths between retained sources. -/
theorem sixFive_reaches_after_leaf_prune {domain retained : List (Site 6)}
    {edge next : Site 6 → Site 6 → Bool} {keep : Site 6 → Prop} {lift : Site 6 → Site 6}
    (mem : ∀ p ∈ domain, keep p → lift p ∈ retained)
    (link : ∀ p ∈ domain, ∀ q ∈ domain, keep p → keep q → edge p q = true → next (lift p) (lift q) = true)
    (leaf : ∀ u v w, ¬ keep u → keep w → edge u v = true → edge w u = true → v = w)
    {u v : Site 6} (path : ConnectedIn domain edge u v) (start : keep u) (finish : keep v) :
    ConnectedIn retained next (lift u) (lift v) := by
  have liftPath {p : Site 6} (route : ConnectedIn domain edge p v) :
      (keep p → ConnectedIn retained next (lift p) (lift v)) ∧
      (¬ keep p → ∀ w, keep w → edge w p = true → ConnectedIn retained next (lift w) (lift v)) := by
    unfold ConnectedIn at route
    induction route with
    | @seed p present equal =>
      have eq : p = v := of_decide_eq_true equal
      refine ⟨fun keepP => .seed (mem p present keepP) (decide_eq_true (congrArg lift eq)),?_⟩
      exact fun no _ _ _ => (no (eq.symm ▸ finish)).elim
    | @step p q present bond rest ih =>
      constructor
      · intro keepP
        by_cases keepQ : keep q
        · exact .step (mem _ present keepP) (link p present q (reaches_domain rest) keepP keepQ bond) (ih.1 keepQ)
        · exact ih.2 keepQ p keepP bond
      · intro no w keepW wb
        have eq := leaf p q w no keepW bond wb
        exact eq ▸ ih.1 (eq.symm ▸ keepW)
  exact (liftPath path).1 start

/-- The clean-last two-pin replay now needs only the append certificate following the first pin. -/
theorem sixFive_threeTrace_lastReplay_of_firstAppend {r x first second third : Skeleton sixFive}
    (root : SixFiveRoot r) (trace : SixFiveThreeTrace r x first second third) (anchor : x 4 0 = .C)
    (clean : ¬ SixFiveLowSlot third 3)
    (firstAppend : AppendableDelta (pin spatial (sixFive_lastReplayStart first first second))
      (sixFive_prunedSecondReplayInput second)) :
    ∃ start, SixFiveRoot start ∧ TailForm start (fun z q => pinInput spatial third ⟨z.val,q⟩) 2 :=
  sixFive_threeTrace_lastReplay_of_appends root trace anchor firstAppend (sixFive_threeTrace_last_secondAppend root trace clean)

/-- If column three has no retained source falling to the floor, the clean-last replay is complete. -/
theorem sixFive_threeTrace_lastReplay_without_floor_fall {r x first second third : Skeleton sixFive}
    (root : SixFiveRoot r) (trace : SixFiveThreeTrace r x first second third) (anchor : x 4 0 = .C)
    (early : SixFiveLowSlot first 1) (late : SixFiveLowSlot second 2) (clean : ¬ SixFiveLowSlot third 3)
    (noFall : ¬ SixFiveSecondFloorFall second 3) :
    ∃ start, SixFiveRoot start ∧ TailForm start (fun z q => pinInput spatial third ⟨z.val,q⟩) 2 := by
  obtain ⟨start,valid,one⟩ := sixFive_threeTrace_raisedSecondReplay root trace anchor
  have no (q : Fin 6) : ¬ SixFiveSecondFloorFall second q := fun fall =>
    noFall (sixFive_secondFloorFall_column root trace anchor early late fall ▸ fall)
  have eq : sixFive_prunedSecondReplayInput second = sixFive_raisedSecondReplayInput second := by
    funext z q
    exact ite_eq_right (fun h => no q h.2)
  have append := sixFive_secondReplay_floor_append root trace.before trace.between trace.middle
  rw [eq] at append
  have controls := ((doneShift% shiftTailRules) one valid.stableInv.2.1).2 (by decide)
  have chain := (stackAppend_iff_appendable _ _ controls).mpr append
  have replay : TailForm start (sixFive_preparedSecondReplayInput second third) 1 := by
    cases one with
    | step previous after =>
      have appendRight {a b c : Skeleton sixFive} (ab : StackAppend a b) (bc : StackAppend b c) : StackAppend a c := by
        induction bc with
        | refl => exact ab
        | step _ feed live ih => exact .step ih feed live
      exact .step previous (appendRight after chain)
  have accepted := ((doneShift% shiftTailRules) replay valid.stableInv.2.1).1
  exact ⟨start,valid,.step replay ((stackAppend_iff_appendable _ _ (sixFive_pin_K_of_A _ accepted)).mpr
    (sixFive_threeTrace_last_secondAppend root trace clean))⟩

/-- The replay interface reduces to the first append in the case of a retained source falling in column three. -/
theorem sixFive_threePin_replays_of_floor_fall_append
    (firstAppend : ∀ {r x first second third : Skeleton sixFive},
      SixFiveRoot r → SixFiveThreeTrace r x first second third → x 4 0 = .C →
      SixFiveLowSlot first 1 → SixFiveLowSlot second 2 → ¬ SixFiveLowSlot third 3 →
      SixFiveSecondFloorFall second 3 →
      AppendableDelta (pin spatial (sixFive_lastReplayStart first first second)) (sixFive_prunedSecondReplayInput second)) :
    SixFiveThreePinReplays := by
  constructor
  · intro r x first second third root trace anchor _ clean
    exact sixFive_threeTrace_middleReplay root trace anchor clean
  · intro r x first second third root trace anchor early late clean
    by_cases fall : SixFiveSecondFloorFall second 3
    · exact sixFive_threeTrace_lastReplay_of_firstAppend root trace anchor clean
        (firstAppend root trace anchor early late clean fall)
    · exact sixFive_threeTrace_lastReplay_without_floor_fall root trace anchor early late clean fall

end TMAM
