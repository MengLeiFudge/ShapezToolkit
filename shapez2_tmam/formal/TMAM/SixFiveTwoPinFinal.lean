import TMAM.SixFiveThreePinDone

namespace TMAM
noncomputable section

open scoped Classical
set_option backward.isDefEq.respectTransparency true

local macro "finalClean%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.SixFiveCleanSlot 0 |>.str "TMAM" |>.str n.getId.toString)
local macro "finalLast%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.SixFiveThreePinLast 0 |>.str "TMAM" |>.str n.getId.toString)
local macro "finalDone%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.SixFiveThreePinDone 0 |>.str "TMAM" |>.str n.getId.toString)
local macro "finalBound%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.SixFiveThreePinBound 0 |>.str "TMAM" |>.str n.getId.toString)
local macro "finalShift%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.SixFiveShift 0 |>.str "TMAM" |>.str n.getId.toString)
local macro "finalLift%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.SixFivePrelift 0 |>.str "TMAM" |>.str n.getId.toString)
local macro "finalPin%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.SixFivePinReplay 0 |>.str "TMAM" |>.str n.getId.toString)

private theorem finalRead (x : Skeleton sixFive) (z : Fin 5) (q : Fin 6) :
    Grid.raw .empty x ⟨z.val,q⟩ = x z q := dite_eq_left z.isLt

private abbrev finalA (first : Skeleton sixFive) := pinInput spatial first
private abbrev finalB (first second : Skeleton sixFive) := pinInput spatial (sixFive_lastReplayStart first first second)
private abbrev finalUp := (finalDone% doneUp)
private abbrev FinalFixed := (finalDone% DoneFixed)
private abbrev finalKeep (first second : Skeleton sixFive) (q : Fin 6) := sixFiveLastDrop first second q = false

private theorem finalKeepEarly {first second : Skeleton sixFive} {q : Fin 6} (keep : finalKeep first second q) :
    (!sixFiveDropMoving first second q) = true := by
  cases h : sixFiveDropMoving first second q
  · rfl
  · exact Bool.noConfusion (keep.symm.trans (show sixFiveLastDrop first second q = true from decide_eq_true (.inl h)))

private theorem finalLate {first second : Skeleton sixFive} {q : Fin 6} (removed : ¬ finalKeep first second q)
    (early : (!sixFiveDropMoving first second q) = true) : SixFiveSecondFloorFall second q ∧ first 1 q = .N := by
  have h : sixFiveLastDrop first second q = true := by cases h : sixFiveLastDrop first second q; exact (removed h).elim; rfl
  exact (show sixFiveDropMoving first second q = true ∨ _ from of_decide_eq_true h).resolve_left (by
    intro e; simp [e] at early)

private theorem finalFirst0Blank {r first second : Skeleton sixFive} (root : SixFiveRoot r)
    (before : StackAppend r first) (between : StackAppend (pin spatial first) second) {q : Fin 6}
    (fall : SixFiveSecondFloorFall second q) : first 0 q = .empty := by
  have ground := (sixFive_secondFloorFall_source root before between fall).1
  apply Classical.byContradiction
  intro live
  have needle := ((finalLift% prelift_pinInput_floor) first q).trans (ite_eq_right live)
  have prefix' := stackAppend_columnPrefix (sixFive_pin_K_of_A first ((finalLast% lastTailRules) root before between).1) between
  exact ((finalLast% lastFloorKeeps) prefix' ((finalLast% lastColumnFloor) needle)) ground

private theorem finalLowerBlank {first : Skeleton sixFive} {q : Fin 6} (blank : first 0 q = .empty)
    (z : Nat) (low : z < 2) : finalA first ⟨z,q⟩ = .empty := by
  have rows : z = 0 ∨ z = 1 := by omega
  rcases rows with rfl | rfl
  · exact ((finalLift% prelift_pinInput_floor) first q).trans (ite_eq_left blank)
  · exact ((finalLift% prelift_input_keeps) first 0 q (by decide)
      ((finalLast% lastNoncrystal) (fun h => Role.noConfusion (blank.symm.trans h)))).trans ((finalRead first 0 q).trans blank)

private theorem finalSameLower {first second : Skeleton sixFive}
    (chain : StackAppend (pin spatial first) second) (rules : A first) {q : Fin 6}
    (keep : finalKeep first second q) (live : finalA first ⟨2,q⟩ ≠ .empty) (z : Nat) (low : z < 2) :
    finalB first second ⟨z+1,q⟩ ≠ .empty ↔ finalA first ⟨z,q⟩ ≠ .empty := by
  have data := sixFive_threeTrace_last_firstRaw chain rules q
  have prefix' := stackAppend_columnPrefix (sixFive_pin_K_of_A first rules) chain
  have rows : z = 0 ∨ z = 1 := by omega
  rcases rows with rfl | rfl
  · rw [show finalB first second ⟨0+1,q⟩ = second 0 q from data.2.1]
    change _ ↔ pinInput spatial first ⟨0,q⟩ ≠ .empty
    rw [(finalPin% replay_pinInput_floor)]
    by_cases blank : first 0 q = .empty
    · have has := (finalClean% cleanOldLive) (by decide : 1 < 4) live
      have n : first 1 q = .N := by
        cases e : first 1 q with
        | empty => exact (has e).elim
        | N => rfl
        | C => exact ((finalClean% cleanLiftFoot) rules q (.inr e) blank).elim
        | P => exact ((finalClean% cleanLiftFoot) rules q (.inl e) blank).elim
      have noArrival : second 0 q = .empty := by
        apply Classical.byContradiction
        intro present
        have old : sixFiveDropMoving first second q = true := decide_eq_true ⟨blank,n,present⟩
        exact Bool.noConfusion (keep.symm.trans (show sixFiveLastDrop first second q = true from decide_eq_true (.inl old)))
      simp only [noArrival,blank,ite_true]
    · rw [ite_eq_right blank,(finalClean% cleanGroundPin) prefix' rules q blank]
  · rw [show finalB first second ⟨1+1,q⟩ = finalA first ⟨1,q⟩ from data.2.2.1]

private theorem finalLateLeaf {r x first second third : Skeleton sixFive}
    (root : SixFiveRoot r) (trace : SixFiveThreeTrace r x first second third) (anchor : x 4 0 = .C)
    (early : SixFiveLowSlot first 1) (late : SixFiveLowSlot second 2)
    {u v w : Site 6} (uRow : u.z = 2) (vRow : v.z = 2) (wRow : w.z = 2)
    (removed : ¬ finalKeep first second u.q) (kept : finalKeep first second w.q)
    (uv : connected (finalA first) u v = true) (wu : connected (finalA first) w u = true) : v = w := by
  have uEq : u = ⟨2,u.q⟩ := by cases u; exact Site.mk.injEq .. |>.mpr ⟨uRow,rfl⟩
  have vEq : v = ⟨2,v.q⟩ := by cases v; exact Site.mk.injEq .. |>.mpr ⟨vRow,rfl⟩
  have wEq : w = ⟨2,w.q⟩ := by cases w; exact Site.mk.injEq .. |>.mpr ⟨wRow,rfl⟩
  have wu' := wEq ▸ uEq ▸ wu
  have uv' := uEq ▸ vEq ▸ uv
  have still := (finalClean% cleanTopClosed) trace.between ((finalLast% lastTailRules) root trace.before trace.between).1
    w.q u.q (finalKeepEarly kept) wu'
  obtain ⟨lag,n⟩ := finalLate removed still
  obtain ⟨l,_,only⟩ := sixFive_threeTrace_last_firstLeaf root trace anchor early late lag n
  have uw' := (connected_symmetric (finalA first) _ _).symm.trans wu'
  exact vEq.trans ((congrArg (fun k : Fin 6 => (⟨2,k⟩ : Site 6)) ((only _ uv').trans (only _ uw').symm)).trans wEq.symm)

-- Retained row-two sources and their landing sites both move up by one row.
private theorem finalTopShift {r x first second third : Skeleton sixFive}
    (root : SixFiveRoot r) (trace : SixFiveThreeTrace r x first second third) (anchor : x 4 0 = .C)
    (early : SixFiveLowSlot first 1) (late : SixFiveLowSlot second 2) {q : Fin 6} {d e : Site 6}
    (keep : finalKeep first second q) (old : (d,⟨2,q⟩) ∈ settlement (finalA first) 5 [])
    (new : (e,⟨3,q⟩) ∈ settlement (finalB first second) 5 []) : e = finalUp d := by
  let a := finalA first
  let b := finalB first second
  have rule := ((finalLast% lastTailRules) root trace.before trace.between).1
  have data := sixFive_threeTrace_last_firstRaw trace.between rule
  have pref := stackAppend_columnPrefix (sixFive_pin_K_of_A first rule) trace.between
  have copy (w : Fin 6) (h : finalKeep first second w) : b ⟨3,w⟩ = a ⟨2,w⟩ :=
    (data w).2.2.2.1.trans (ite_eq_right (fun bad => Bool.noConfusion (h.symm.trans bad)))
  have liveKept (w : Fin 6) (live : b ⟨3,w⟩ ≠ .empty) : finalKeep first second w := by
    apply Bool.eq_false_iff.mpr
    intro removed
    exact live ((data w).2.2.2.1.trans (ite_eq_left removed))
  have atRow {raw : Raw 6 Role} {row : Nat} {p : Site 6} (mem : p ∈ occupiedRow raw 5 row) : p.z = row :=
    beq_iff_eq.mp (List.mem_filter.mp mem).2
  have atSite {raw : Raw 6 Role} {row : Nat} {p : Site 6} (mem : p ∈ occupiedRow raw 5 row) : p = ⟨row,p.q⟩ := by
    have eq := atRow mem
    cases p; exact Site.mk.injEq .. |>.mpr ⟨eq,rfl⟩
  have go (w : Fin 6) (kept : finalKeep first second w)
      (path : ConnectedIn (occupiedRow a 5 2) (connected a) ⟨2,q⟩ ⟨2,w⟩) :
      ConnectedIn (occupiedRow b 5 3) (connected b) ⟨3,q⟩ ⟨3,w⟩ := by
    let edge' (u v : Site 6) := (u.z == 2) && (v.z == 2) && connected a u v
    have gated : ConnectedIn (occupiedRow a 5 2) edge' ⟨2,q⟩ ⟨2,w⟩ :=
      reaches_map _ _ _ _ _ _ id (fun _ h => h) (fun u hu v hv e => by simp [edge',atRow hu,atRow hv,e])
        (fun p hp h => .seed hp h) path
    apply sixFive_reaches_after_leaf_prune (keep := fun v => finalKeep first second v.q)
      (lift := finalUp) _ _ _ gated keep kept
    · intro p hp h
      rw [atSite hp]
      apply List.mem_filter.mpr
      refine ⟨(occupied_iff _ _ _).mpr ⟨show 3 < 5 by decide,?_⟩,rfl⟩
      change b ⟨3,p.q⟩ ≠ .empty
      rw [copy _ h,← atSite hp]
      exact ((occupied_iff _ _ _).mp (List.mem_filter.mp hp).1).2
    · intro p hp s hs kp ks gatedEdge
      have edge : connected a p s = true := (Bool.and_eq_true_iff.mp gatedEdge).2
      have atP := atSite hp
      have atS := atSite hs
      rw [atP,atS] at edge ⊢
      change connected b ⟨3,p.q⟩ ⟨3,s.q⟩ = true
      simpa [connected,copy p.q kp,copy s.q ks] using edge
    · intro u v w notKept keptW uv wu
      have uPart := (Bool.and_eq_true_iff.mp uv).1
      have wPart := (Bool.and_eq_true_iff.mp wu).1
      exact finalLateLeaf root trace anchor early late
        (beq_iff_eq.mp (Bool.and_eq_true_iff.mp uPart).1) (beq_iff_eq.mp (Bool.and_eq_true_iff.mp uPart).2)
        (beq_iff_eq.mp (Bool.and_eq_true_iff.mp wPart).1) notKept keptW (Bool.and_eq_true_iff.mp uv).2 (Bool.and_eq_true_iff.mp wu).2
  have back (w : Fin 6) (path : ConnectedIn (occupiedRow b 5 3) (connected b) ⟨3,q⟩ ⟨3,w⟩) :
      ConnectedIn (occupiedRow a 5 2) (connected a) ⟨2,q⟩ ⟨2,w⟩ := by
    apply (finalShift% transport_row_path) (show 2 < 5 by decide) (fun v => finalKeep first second v)
      (fun v hv => (copy v hv).symm) _ keep path
    intro u v hu edge
    apply liveKept v
    intro h
    simp [connected,h] at edge
  have oldLanding := sixFive_row_landing old (show 0 < 2 by decide)
    (fun p hp lo => (finalClean% cleanOldLowFixed) first p lo ((occupied_iff _ _ _).mp hp).2)
    ((finalClean% cleanOldCbase) first rule)
  have newLanding := sixFive_row_landing new (show 0 < 3 by decide)
    (fun p hp lo => (finalClean% cleanNewLowFixed) pref rule b (fun w => ⟨(data w).1,(data w).2.1,(data w).2.2.1⟩)
      p lo ((occupied_iff _ _ _).mp hp).2) (by
        intro w h
        have kept := liveKept w (fun empty => Role.noConfusion (h.symm.trans empty))
        exact fun empty => (finalClean% cleanOldCbase) first rule w ((copy w kept).symm.trans h) ((data w).2.2.1.symm.trans empty))
  have dPos := ((finalClean% cleanOldNoFloor) trace.between rule old).mp (finalKeepEarly keep)
  obtain ⟨s,path,blocker⟩ := oldLanding.2.resolve_left (Nat.ne_of_gt dPos)
  have sr := atSite (reaches_domain (connectedIn_symm (fun u v h => connected_symmetric a u v ▸ h) path))
  rw [sr] at path
  have capD : d.z ≤ 2 := settlement_nonascending a 5 [] old
  have sKeep : finalKeep first second s.q := by
    apply Classical.byContradiction
    intro removed
    have earlyKeep : (!sixFiveDropMoving first second s.q) = true := by
      have closed {p : Site 6} (path : ConnectedIn (occupiedRow a 5 2) (connected a) p ⟨2,q⟩) :
          (!sixFiveDropMoving first second p.q) = true := by
        unfold ConnectedIn at path
        induction path with
        | seed _ h => exact (of_decide_eq_true h).symm ▸ finalKeepEarly keep
        | @step u v hu uv rest ih =>
          have uEq := atSite hu
          have vEq := atSite (reaches_domain rest)
          rw [uEq,vEq,connected_symmetric a] at uv
          exact (finalClean% cleanTopClosed) trace.between rule _ _ ih uv
      exact closed (p := ⟨2,s.q⟩) (connectedIn_symm (fun u v h => connected_symmetric a u v ▸ h) path)
    have blank := finalFirst0Blank root trace.before trace.between (finalLate removed earlyKeep).1
    exact blocker (finalLowerBlank blank (d.z-1) (by omega))
  have sMem : (⟨2,s.q⟩ : Site 6) ∈ occupiedRow a 5 2 := reaches_domain
    (connectedIn_symm (fun u v h => connected_symmetric a u v ▸ h) path)
  have sLive := ((occupied_iff _ _ _).mp (List.mem_filter.mp sMem).1).2
  have lowB := newLanding.1 ⟨3,s.q⟩ (go s.q sKeep path) (d.z-1+1) (by change d.z-1+1 < 3; omega)
    ((finalSameLower trace.between rule sKeep sLive (d.z-1) (by omega)).mpr blocker)
  obtain ⟨t,tail,stop⟩ := newLanding.2.resolve_left (by omega)
  have tr := atSite (reaches_domain (connectedIn_symm (fun u v h => connected_symmetric b u v ▸ h) tail))
  rw [tr] at tail
  have tMem : (⟨3,t.q⟩ : Site 6) ∈ occupiedRow b 5 3 := reaches_domain
    (connectedIn_symm (fun u v h => connected_symmetric b u v ▸ h) tail)
  have tLive := ((occupied_iff _ _ _).mp (List.mem_filter.mp tMem).1).2
  have tKeep := liveKept t.q tLive
  have capE : e.z ≤ 3 := settlement_nonascending b 5 [] new
  have step : e.z-2+1 = e.z-1 := by omega
  have highA := oldLanding.1 ⟨2,t.q⟩ (back t.q tail) (e.z-2) (by change e.z-2 < 2; omega)
    (((finalSameLower trace.between rule tKeep (fun h => tLive ((copy t.q tKeep).trans h)) (e.z-2) (by omega))).mp (by rwa [step]))
  have levels : e.z = d.z+1 := by omega
  have cols := (settlement_column b 5 [] new).trans (settlement_column a 5 [] old).symm
  cases e; cases d; exact Site.mk.injEq .. |>.mpr ⟨levels,cols⟩

private theorem finalEqOfLive {a b : Role} (one : a ≠ .empty → a = b) (two : b ≠ .empty → a = b) : a = b := by
  by_cases ha : a = .empty
  · by_cases hb : b = .empty
    · exact ha.trans hb.symm
    · exact two hb
  · exact one ha

private def finalEraseColumn (x : Skeleton sixFive) : Skeleton sixFive := fun z q =>
  if q = 3 then .empty else x z q

private def finalHigh (second : Skeleton sixFive) (q : Fin 6) : Nat :=
  if pinDeletes second ⟨2,q⟩ then 4 else 0

private abbrev finalFrame := (finalBound% framed65)

private theorem finalRaisedBand (d : Skeleton sixFive) (ground arrival : Fin 6 → Role)
    (high : Fin 6 → Nat) (q : Fin 6) :
    let framed := finalFrame (raiseWithFloor d ground arrival) 4 high
    framed 2 q = d 1 q ∧ framed 3 q = d 2 q := by
  exact ⟨ite_eq_left (show 2 < 4 by decide),ite_eq_left (show 3 < 4 by decide)⟩

private theorem finalBlankColumn {r x first second third : Skeleton sixFive}
    (root : SixFiveRoot r) (trace : SixFiveThreeTrace r x first second third) (fall : SixFiveSecondFloorFall second 3)
    (s : Site 6) (col : s.q = 3) (fit : s.z < 5) : finalB first second s = .empty := by
  have blank := finalFirst0Blank root trace.before trace.between fall
  have ⟨floor,_,normal⟩ := sixFive_secondFloorFall_source root trace.before trace.between fall
  have rule := ((finalLast% lastTailRules) root trace.before trace.between).1
  have data := sixFive_threeTrace_last_firstRaw trace.between rule 3
  obtain ⟨z,q⟩ := s
  change q = 3 at col
  subst q
  have rows : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by change z < 5 at fit; omega
  rcases rows with rfl | rfl | rfl | rfl | rfl
  · exact data.1.trans (((finalLift% prelift_pinInput_floor) second 3).trans (ite_eq_left floor))
  · exact data.2.1.trans floor
  · exact data.2.2.1.trans (finalLowerBlank blank 1 (by decide))
  · cases h : first 1 3 with
    | empty =>
      have a := ((finalLift% prelift_input_keeps) first 1 3 (by decide)
        ((finalLast% lastNoncrystal) (fun c => Role.noConfusion (h.symm.trans c)))).trans ((finalRead first 1 3).trans h)
      exact data.2.2.2.1.trans (by split <;> first | rfl | exact a)
    | N => exact data.2.2.2.1.trans (ite_eq_left (show sixFiveLastDrop first second 3 = true from decide_eq_true (.inr ⟨fall,h⟩)))
    | C => exact ((finalClean% cleanLiftFoot) rule 3 (.inr h) blank).elim
    | P => exact ((finalClean% cleanLiftFoot) rule 3 (.inl h) blank).elim
  · exact data.2.2.2.2.trans (ite_eq_right ((finalLast% lastNoncrystal) (fun h => Role.noConfusion (normal.symm.trans h))))

-- Below the retained crystal tower, the replay settles to the raised low band with column three removed.
private theorem finalCollapse {r x first second third : Skeleton sixFive}
    (root : SixFiveRoot r) (trace : SixFiveThreeTrace r x first second third) (anchor : x 4 0 = .C)
    (early : SixFiveLowSlot first 1) (late : SixFiveLowSlot second 2) (fall : SixFiveSecondFloorFall second 3) :
    pin spatial (sixFive_lastReplayStart first first second) = finalEraseColumn
      (finalFrame (raiseWithFloor ((finalDone% doneLowGrid) (finalA first) 3)
        (fun q => pinInput spatial second ⟨0,q⟩) (second 0)) 4 (finalHigh second)) := by
  let a := finalA first
  let b := finalB first second
  let D := (finalDone% doneLowGrid) a 3
  let E := raiseWithFloor D (fun q => pinInput spatial second ⟨0,q⟩) (second 0)
  have rule := ((finalLast% lastTailRules) root trace.before trace.between).1
  have pref := stackAppend_columnPrefix (sixFive_pin_K_of_A first rule) trace.between
  have data := sixFive_threeTrace_last_firstRaw trace.between rule
  have fixedA (s : Site 6) (mem : s ∈ occupied a 5) (lo : s.z < 2) : FinalFixed a s :=
    (finalClean% cleanOldLowFixed) first s lo ((occupied_iff _ _ _).mp mem).2
  have fixedB (s : Site 6) (mem : s ∈ occupied b 5) (lo : s.z < 3) : FinalFixed b s :=
    (finalClean% cleanNewLowFixed) pref rule b (fun w => ⟨(data w).1,(data w).2.1,(data w).2.2.1⟩) s lo
      ((occupied_iff _ _ _).mp mem).2
  have copy (q : Fin 6) (keep : finalKeep first second q) : b ⟨3,q⟩ = a ⟨2,q⟩ :=
    (data q).2.2.2.1.trans (ite_eq_right (fun h => Bool.noConfusion (keep.symm.trans h)))
  have keepFromB (q : Fin 6) (nz : b ⟨3,q⟩ ≠ .empty) : finalKeep first second q :=
    Bool.eq_false_iff.mpr (fun h => nz ((data q).2.2.2.1.trans (ite_eq_left h)))
  have keepFromA {d : Site 6} {q : Fin 6} (col : q ≠ 3) (pos : 0 < d.z)
      (pair : (d,⟨2,q⟩) ∈ settlement a 5 []) : finalKeep first second q := by
    apply Bool.eq_false_iff.mpr
    intro h
    have firstKeep := ((finalClean% cleanOldNoFloor) trace.between rule pair).mpr pos
    have lag := finalLate (fun stop => Bool.noConfusion (stop.symm.trans h)) firstKeep
    exact col (sixFive_secondFloorFall_column root trace anchor early late lag.1)
  have foot (q : Fin 6) (c : b ⟨3,q⟩ = .C) : b ⟨2,q⟩ ≠ .empty := by
    have keep := keepFromB q (fun h => Role.noConfusion (c.symm.trans h))
    exact fun h => (finalClean% cleanOldCbase) first rule q ((copy q keep).symm.trans c) ((data q).2.2.1.symm.trans h)
  have topFixed (s : Site 6) (row : s.z = 4) (mem : s ∈ occupied b 5) : FinalFixed b s := by
    have eq : s = ⟨4,s.q⟩ := by cases s; exact Site.mk.injEq .. |>.mpr ⟨row,rfl⟩
    have live := ((occupied_iff _ _ _).mp mem).2
    have mark : pinDeletes second ⟨2,s.q⟩ := by
      apply Classical.byContradiction
      intro h
      exact live (eq.symm ▸ ((data s.q).2.2.2.2.trans (ite_eq_right h)))
    have origin := stackAppend_crystal_source trace.between 2 s.q
      ((finalRead second 2 s.q).symm.trans ((finalLift% prelift_deleted_role) mark))
    obtain ⟨_,material,safe⟩ := pin_crystal_origin_unbroken first ⟨2,s.q⟩ (show 2 < 5 by decide)
      ((finalRead _ 2 s.q).trans origin)
    have keep : finalKeep first second s.q := Bool.eq_false_iff.mpr (fun h => Role.noConfusion
      (((finalLast% lastDropNormal) h).symm.trans ((finalRead first 1 s.q).symm.trans material)))
    have middle := (copy s.q keep).trans (((finalLift% prelift_input_keeps) first 1 s.q (by decide)
      (fun ⟨g,hg,hp⟩ => safe g hg hp)).trans material)
    have f2 := fixedB ⟨2,s.q⟩ ((occupied_iff _ _ _).mpr ⟨show 2 < 5 by decide,foot s.q middle⟩) (show 2 < 3 by decide)
    have f3 := stationary_cell_above b 5 2 s.q f2 ((occupied_iff _ _ _).mpr
      ⟨show 3 < 5 by decide,fun h => Role.noConfusion (middle.symm.trans h)⟩)
    exact eq.symm ▸ stationary_cell_above b 5 3 s.q f3 (eq ▸ mem)
  have source3 (q : Fin 6) (live : b ⟨3,q⟩ ≠ .empty) : ∃ e, (e,⟨3,q⟩) ∈ settlement b 5 [] :=
    (finalClean% cleanTopOrigin) b ⟨3,q⟩ (show 0 < 3 by decide) (show 3 < 5 by decide) live
      (fun p h nz => fixedB p ((occupied_iff _ _ _).mpr ⟨by change p.z < 3 at h; omega,nz⟩) h) (foot q)
  have move {d s : Site 6} (pair : (d,s) ∈ settlement a 5 []) (pos : 0 < d.z) (fit : s.z < 3) (outside : d.q ≠ 3) :
      (finalUp d,finalUp s) ∈ settlement b 5 [] ∧ b (finalUp s) = a s := by
    have cap := settlement_nonascending a 5 [] pair
    have col := settlement_column a 5 [] pair
    have nz := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ pair)).2
    by_cases small : s.z < 2
    · have eq := settlement_unique_destination a 5 [] pair
        ((finalShift% fixedAt_pair) (fixedA _ (settlement_preserves_occupied_source _ _ pair) small))
      have row : s.z = 1 := by omega
      have site : s = ⟨1,s.q⟩ := by cases s; exact Site.mk.injEq .. |>.mpr ⟨row,rfl⟩
      have read : b (finalUp s) = a s := by rw [site]; exact (data s.q).2.2.1
      have mem : finalUp s ∈ occupied b 5 := (occupied_iff _ _ _).mpr
        ⟨by change s.z+1 < 5; omega,fun h => nz (read.symm.trans h)⟩
      exact ⟨eq.symm ▸ (finalShift% fixedAt_pair) (fixedB _ mem (by change s.z+1 < 3; omega)),read⟩
    · have row : s.z = 2 := by omega
      have site : s = ⟨2,s.q⟩ := by cases s; exact Site.mk.injEq .. |>.mpr ⟨row,rfl⟩
      rw [site] at pair nz
      have keep := keepFromA (fun h => outside (col.trans h)) pos pair
      obtain ⟨e,new⟩ := source3 s.q (fun h => nz ((copy s.q keep).symm.trans h))
      have same := finalTopShift root trace anchor early late keep pair new
      rw [site]
      exact ⟨same ▸ new,copy s.q keep⟩
  have back {e t : Site 6} (pair : (e,t) ∈ settlement b 5 []) (lo : 2 ≤ t.z) (hi : t.z < 4) :
      ∃ d s, (d,s) ∈ settlement a 5 [] ∧ 0 < d.z ∧ s.z < 3 ∧ e = finalUp d ∧ t = finalUp s ∧ b t = a s := by
    have nz := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ pair)).2
    by_cases row : t.z = 2
    · let s : Site 6 := ⟨1,t.q⟩
      have eq : t = finalUp s := by cases t; exact Site.mk.injEq .. |>.mpr ⟨row,rfl⟩
      have read : b t = a s := (congrArg b eq).trans (data t.q).2.2.1
      have old : s ∈ occupied a 5 := (occupied_iff _ _ _).mpr ⟨show 1 < 5 by decide,fun h => nz (read.trans h)⟩
      have pos := settlement_unique_destination b 5 [] pair
        ((finalShift% fixedAt_pair) (fixedB _ (settlement_preserves_occupied_source _ _ pair) (by omega)))
      exact ⟨s,s,(finalShift% fixedAt_pair) (fixedA _ old (show 1 < 2 by decide)),
        show 0 < 1 by decide,show 1 < 3 by decide,pos.trans eq,eq,read⟩
    · have level : t.z = 3 := by omega
      have eq : t = ⟨3,t.q⟩ := by cases t; exact Site.mk.injEq .. |>.mpr ⟨level,rfl⟩
      have keep := keepFromB t.q (fun h => nz (eq.symm ▸ h))
      have read := (congrArg b eq).trans (copy t.q keep)
      obtain ⟨d,old⟩ := (finalClean% cleanTopOrigin) a ⟨2,t.q⟩ (show 0 < 2 by decide) (show 2 < 5 by decide)
        (fun h => nz (read.trans h)) (fun p hp live => fixedA p ((occupied_iff _ _ _).mpr ⟨by change p.z < 2 at hp; omega,live⟩) hp)
        ((finalClean% cleanOldCbase) first rule t.q)
      exact ⟨d,⟨2,t.q⟩,old,((finalClean% cleanOldNoFloor) trace.between rule old).mp (finalKeepEarly keep),
        show 2 < 3 by decide,finalTopShift root trace anchor early late keep old (eq ▸ pair),eq,read⟩
  have selectLow (d : Site 6) (lo : d.z < 2) : select .empty b (settlement b 5 []) d = b d := by
    clear_value a b
    apply finalEqOfLive
    · intro nz
      obtain ⟨s,pair,value⟩ := select_origin .empty b (settlement b 5 []) (p := d) nz
      obtain ⟨fit,live⟩ := (occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ pair)
      by_cases h : s.z < 2
      · have same := settlement_unique_destination b 5 [] pair
          ((finalShift% fixedAt_pair) (fixedB _ (settlement_preserves_occupied_source _ _ pair) (by omega)))
        exact value.trans (congrArg b same).symm
      · by_cases hi : s.z < 4
        · obtain ⟨u,_,_,pos,_,eq,_,_⟩ := back pair (by omega) hi
          have row : d.z = u.z+1 := congrArg Site.z eq
          omega
        · have same := settlement_unique_destination b 5 [] pair
            ((finalShift% fixedAt_pair) (topFixed _ (by omega) (settlement_preserves_occupied_source _ _ pair)))
          have row := congrArg Site.z same
          omega
    · intro nz
      exact select_settlement_source .empty id b 5 [] ((finalShift% fixedAt_pair) (fixedB _
        ((occupied_iff _ _ _).mpr ⟨by omega,nz⟩) (by omega)))
  have selectUp (d : Site 6) (pos : 0 < d.z) (lo : d.z < 3) (col : d.q ≠ 3) :
      select .empty b (settlement b 5 []) (finalUp d) = select .empty a ((finalDone% doneLowPairs) a 3) d := by
    clear_value a b
    apply finalEqOfLive
    · intro nz
      obtain ⟨s,pair,value⟩ := select_origin .empty b (settlement b 5 []) (p := finalUp d) nz
      have cap := settlement_nonascending b 5 [] pair
      change d.z+1 ≤ s.z at cap
      have hi : s.z < 4 := by
        apply Classical.byContradiction
        intro h
        have mem := settlement_preserves_occupied_source b 5 pair
        have fit := ((occupied_iff _ _ _).mp mem).1
        have same := settlement_unique_destination b 5 [] pair ((finalShift% fixedAt_pair) (topFixed _ (by omega) mem))
        have row : d.z+1 = s.z := congrArg Site.z same
        omega
      obtain ⟨e,t,old,_,fit,eq,_,read⟩ := back pair (by omega) hi
      have level : d.z+1 = e.z+1 := congrArg Site.z eq
      have column : (finalUp d).q = (finalUp e).q := congrArg Site.q eq
      have same : d = e := by cases d; cases e; exact Site.mk.injEq .. |>.mpr ⟨Nat.add_right_cancel level,column⟩
      let low := select Role.empty a ((finalDone% doneLowPairs) a 3)
      have oldRead : low e = a t := (finalDone% doneLowRead) old fit
      calc
        _ = b s := value
        _ = a t := read
        _ = low e := oldRead.symm
        _ = low d := congrArg low same.symm
    · intro nz
      obtain ⟨s,mem,value⟩ := select_origin .empty a ((finalDone% doneLowPairs) a 3) (p := d) nz
      obtain ⟨old,fit⟩ := List.mem_filter.mp mem
      have h := move old pos (of_decide_eq_true fit) col
      exact (select_settlement_source .empty id b 5 [] h.1).trans (h.2.trans value.symm)
  have top (q : Fin 6) : select .empty b (settlement b 5 []) ⟨4,q⟩ = b ⟨4,q⟩ := by
    clear_value b
    apply finalEqOfLive
    · intro nonempty
      obtain ⟨s,pair,value⟩ := select_origin .empty b (settlement b 5 []) (p := ⟨4,q⟩) nonempty
      have ⟨fit,_⟩ := (occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ pair)
      have cap : 4 ≤ s.z := settlement_nonascending b 5 [] pair
      have row : s.z = 4 := by omega
      have eq : s = ⟨4,q⟩ := by cases s; exact Site.mk.injEq .. |>.mpr ⟨row,(settlement_column b 5 [] pair).symm⟩
      exact value.trans (congrArg b eq)
    · intro live
      have mem : (⟨4,q⟩ : Site 6) ∈ occupied b 5 := (occupied_iff _ _ _).mpr ⟨show 4 < 5 by decide,live⟩
      exact select_settlement_source .empty id b 5 [] ((finalShift% fixedAt_pair) (topFixed _ rfl mem))
  funext z q
  by_cases col : q = 3
  · change select .empty b (settlement b 5 []) ⟨z.val,q⟩ = (if q = 3 then .empty else _)
    rw [ite_eq_left col]
    apply Classical.byContradiction
    intro live
    have blank (s : Site 6) (hq : s.q = 3) (fit : s.z < 5) : b s = .empty := finalBlankColumn root trace fall s hq fit
    clear_value b
    obtain ⟨s,pair,value⟩ := select_origin .empty b (settlement b 5 []) (p := ⟨z.val,q⟩) live
    have ok := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ pair)).1
    exact live (value.trans (blank s ((settlement_column b 5 [] pair).symm.trans col) ok))
  · have rows : ∀ z : Fin 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
    change select .empty b (settlement b 5 []) ⟨z.val,q⟩ = (if q = 3 then .empty else finalFrame E 4 (finalHigh second) z q)
    rw [ite_eq_right col]
    have read0 : ∀ k, b ⟨0,k⟩ = finalFrame E 4 (finalHigh second) 0 k := fun k => (data k).1
    have read1 : ∀ k, b ⟨1,k⟩ = finalFrame E 4 (finalHigh second) 1 k := fun k => (data k).2.1
    have read4 : ∀ k, b ⟨4,k⟩ = finalFrame E 4 (finalHigh second) 4 k := by
      intro k
      refine (data k).2.2.2.2.trans ?_
      change (if pinDeletes second ⟨2,k⟩ then Role.C else .empty) = (if 4 ≤ finalHigh second k then .C else .empty)
      by_cases h : pinDeletes second ⟨2,k⟩ <;> simp [finalHigh,h]
    have read2 (k : Fin 6) : select .empty a ((finalDone% doneLowPairs) a 3) ⟨1,k⟩ = finalFrame E 4 (finalHigh second) 2 k :=
      (finalRaisedBand D _ _ (finalHigh second) k).1.symm
    have read3 (k : Fin 6) : select .empty a ((finalDone% doneLowPairs) a 3) ⟨2,k⟩ = finalFrame E 4 (finalHigh second) 3 k :=
      (finalRaisedBand D _ _ (finalHigh second) k).2.symm
    clear_value E a b
    rcases rows z with rfl | rfl | rfl | rfl | rfl
    · exact (selectLow ⟨0,q⟩ (show 0 < 2 by decide)).trans (read0 q)
    · exact (selectLow ⟨1,q⟩ (show 1 < 2 by decide)).trans (read1 q)
    · exact (selectUp ⟨1,q⟩ (show 0 < 1 by decide) (show 1 < 3 by decide) col).trans (read2 q)
    · exact (selectUp ⟨2,q⟩ (show 0 < 2 by decide) (show 2 < 3 by decide) col).trans (read3 q)
    · exact (top q).trans (read4 q)

-- Erasing an isolated column preserves the support paths of all retained append groups.
private theorem finalEraseAppend {a b : Skeleton sixFive} (append : AppendableDelta a b)
    (isolated : ∀ p q : Site 6, p.q = 3 → q.q ≠ 3 → connected (deltaRaw a b) p q ≠ true) :
    AppendableDelta (finalEraseColumn a) (finalEraseColumn b) := by
  let x := finalEraseColumn a
  let y := finalEraseColumn b
  let old := deltaRaw a b
  let new := deltaRaw x y
  have pref : ColumnPrefix x y := by
    intro q
    by_cases cut : q = 3
    · refine ⟨5,by decide,fun z => ?_,fun z _ => z.isLt⟩
      change (if q = 3 then Role.empty else a z q) = if z.val < 5 then (if q = 3 then .empty else b z q) else .empty
      simp only [cut,ite_true]
      split <;> rfl
    · obtain ⟨n,bound,read,crystals⟩ := append.1 q
      exact ⟨n,bound,fun z => by simpa [x,y,finalEraseColumn,cut] using read z,
        fun z live => crystals z (by simpa [y,finalEraseColumn,cut] using live)⟩
  have raw (d : Skeleton sixFive) (p : Site 6) : Grid.raw .empty (finalEraseColumn d) p =
      if p.q = 3 then .empty else Grid.raw .empty d p := by
    by_cases fit : p.z < 5
    · exact (finalRead _ ⟨p.z,fit⟩ p.q).trans (by rw [finalRead d ⟨p.z,fit⟩ p.q]; rfl)
    · simp only [Grid.raw,fit,dite_false]; split <;> rfl
  have delta (p : Site 6) : new p = if p.q = 3 then .empty else old p := by
    change deltaRaw x y p = _
    by_cases col : p.q = 3 <;> simp [deltaRaw,raw,col,x,y,old]
  refine ⟨pref,columnPrefix_delta_crystal_free pref,?_⟩
  intro g hg
  obtain ⟨p,hp⟩ := adhesionGroup_has_site new 5 hg
  have ⟨fit,live⟩ := (occupied_iff _ _ _).mp (adhesionGroups_occupied new 5 hg hp)
  have retained : p.q ≠ 3 := fun h => live ((delta p).trans (ite_eq_left h))
  have asOld : p ∈ occupied old 5 := (occupied_iff _ _ _).mpr
    ⟨fit,fun h => live ((delta p).trans ((ite_eq_right retained).trans h))⟩
  obtain ⟨G,hG,pG⟩ := adhesionGroups_cover old 5 asOld
  obtain ⟨v,hv,support⟩ := append.2.2 G hG
  have path := adhesionGroups_connectedIn old 5 hG hv pG
  have transport {u : Site 6} (path : ConnectedIn (occupied old 5) (connected old) u p) :
      u.q ≠ 3 ∧ ConnectedIn (occupied new 5) (connected new) u p := by
    have mem (u : Site 6) (hu : u ∈ occupied old 5) (keep : u.q ≠ 3) : u ∈ occupied new 5 := by
      obtain ⟨h,nz⟩ := (occupied_iff _ _ _).mp hu
      exact (occupied_iff _ _ _).mpr ⟨h,fun e => nz (((delta u).trans (ite_eq_right keep)).symm.trans e)⟩
    unfold ConnectedIn at path
    induction path with
    | @seed u h stop =>
      have keep : u.q ≠ 3 := (of_decide_eq_true stop).symm ▸ retained
      exact ⟨keep,.seed (mem u h keep) stop⟩
    | @step u w hu edge tail ih =>
      have keep : u.q ≠ 3 := fun h => isolated u w h ih.1 edge
      have same : connected new u w = connected old u w := by
        simp only [connected,(delta u).trans (ite_eq_right keep),(delta w).trans (ite_eq_right ih.1)]
      exact ⟨keep,.step (mem u hu keep) (same.symm ▸ edge) ih.2⟩
  obtain ⟨vKept,vPath⟩ := transport path
  refine ⟨v,adhesionGroups_closed new 5 hg hp vPath,support.imp id ?_⟩
  intro liveTarget h
  exact liveTarget (((raw b {v with z := v.z-1}).trans (ite_eq_right vKept)).symm.trans h)

/-- The first pin can append to the pruned second input even when the middle column has a delayed floor arrival. -/
theorem sixFive_threeTrace_last_firstAppend {r x first second third : Skeleton sixFive}
    (root : SixFiveRoot r) (trace : SixFiveThreeTrace r x first second third) (anchor : x 4 0 = .C)
    (early : SixFiveLowSlot first 1) (late : SixFiveLowSlot second 2) (fall : SixFiveSecondFloorFall second 3) :
    AppendableDelta (pin spatial (sixFive_lastReplayStart first first second)) (sixFive_prunedSecondReplayInput second) := by
  let A := finalFrame (raiseWithFloor ((finalDone% doneLowGrid) (finalA first) 3)
    (fun q => pinInput spatial second ⟨0,q⟩) (second 0)) 4 (finalHigh second)
  let B := sixFive_raisedSecondReplayInput second
  have rules := ((finalLast% lastTailRules) root trace.before trace.between).1
  have between := (stackAppend_iff_appendable _ _ (sixFive_pin_K_of_A first rules)).mp trace.between
  have lower := appendableDelta_trans (sixFive_append_arrivals_above_source_band (finalA first) 3 (by decide))
    (appendableDelta_truncate between 3)
  have lifted := appendableDelta_raiseWithFloor lower (fun q => pinInput spatial second ⟨0,q⟩)
  change AppendableDelta _ (raiseWithFloor (prefixGrid second (fun _ => 3)) (fun q => pinInput spatial second ⟨0,q⟩) (second 0)) at lifted
  have framed : AppendableDelta A B := (finalBound% frame_append65) 4 (finalHigh second) lifted (by
    intro q h
    have mark : pinDeletes second ⟨2,q⟩ := by
      by_cases del : pinDeletes second ⟨2,q⟩
      · exact del
      · simp [finalHigh,del] at h
    exact ⟨3,rfl,(finalRead second 2 q).symm.trans ((finalLift% prelift_deleted_role) mark)⟩)
  have info := sixFive_secondFloorFall_source root trace.before trace.between fall
  have raw3 (v : Site 6) (col : v.q = 3) (live : Grid.raw .empty B v ≠ .empty) : v.z = 3 := by
    have fit : v.z < 5 := by
      by_cases fits : v.z < 5
      · exact fits
      · exact (live (dite_eq_right fits)).elim
    obtain ⟨z,q⟩ := v
    change q = 3 at col
    subst q
    have casesRow : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by change z < 5 at fit; omega
    rcases casesRow with rfl | rfl | rfl | rfl | rfl
    · exact (live (((finalLift% prelift_pinInput_floor) second 3).trans (ite_eq_left info.1))).elim
    · exact (live info.1).elim
    · exact (live info.2.1).elim
    · rfl
    · have del : ¬ pinDeletes second ⟨2,3⟩ := (finalLast% lastNoncrystal) (fun h => Role.noConfusion (info.2.2.symm.trans h))
      change ¬ (if 4 ≤ (if pinDeletes second ⟨2,3⟩ then 4 else 0 : Nat) then Role.C else .empty) = .empty at live
      simp [del] at live
  have isolated (p q : Site 6) (inCol : p.q = 3) (outside : q.q ≠ 3) : connected (deltaRaw A B) p q ≠ true := by
    intro edge
    let delta := deltaRaw A B
    have pLive : delta p ≠ .empty := fun h => by simp [connected,show deltaRaw A B p = .empty from h] at edge
    have qLive : delta q ≠ .empty := fun h => by simp [connected,show deltaRaw A B q = .empty from h] at edge
    have pRead : delta p = Grid.raw .empty B p := ite_eq_left (Classical.byContradiction (fun h => pLive (ite_eq_right h)))
    have qRead : delta q = Grid.raw .empty B q := ite_eq_left (Classical.byContradiction (fun h => qLive (ite_eq_right h)))
    have pRow := raw3 p inCol (fun h => pLive (pRead.trans h))
    have shape : p = ⟨3,3⟩ := by cases p; exact Site.mk.injEq .. |>.mpr ⟨pRow,inCol⟩
    have pN : delta p = .N := pRead.trans ((congrArg (Grid.raw .empty B) shape).trans info.2.2)
    have edgeData : (delta q != .empty && delta q != .P && p.z == q.z && ringAdjacent p.q q.q) = true := by
      change connected delta p q = true at edge
      simpa [connected,pN] using edge
    have qRow : q.z = 3 := (beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp edgeData).1).2).symm.trans pRow
    have qN : delta q = .N := by
      cases h : delta q with
      | empty => exact (qLive h).elim
      | P => exact ((bne_iff_ne.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp edgeData).1).1).2) h).elim
      | C => exact (framed.2.1 q h).elim
      | N => rfl
    have qEq : q = ⟨3,q.q⟩ := by cases q; exact Site.mk.injEq .. |>.mpr ⟨qRow,rfl⟩
    have source : second 2 q.q = .N := ((congrArg (Grid.raw .empty B) qEq).symm.trans qRead.symm).trans qN
    have near := (Bool.and_eq_true_iff.mp edgeData).2
    rw [inCol] at near
    exact outside (sixFive_secondFloorFall_column root trace anchor early late
      ((finalLast% lastSecondFallNeighbor) fall info.2.2 near source))
  have pruned := finalEraseAppend framed isolated
  have eq : finalEraseColumn B = sixFive_prunedSecondReplayInput second := by
    funext z q
    by_cases col : q = 3
    · subst q
      have fresh := (sixFive_secondFloorFall_iff root trace.before trace.between trace.middle 3).mp fall
      exact ((finalLast% lastPrunedEmptyColumn) root trace.before trace.between trace.middle ⟨fresh.1,fresh.2.2⟩ z).symm
    · have no : ¬ SixFiveSecondFloorFall second q := fun h => col (sixFive_secondFloorFall_column root trace anchor early late h)
      exact (ite_eq_right col).trans (ite_eq_right (fun h => no h.2)).symm
  rw [eq] at pruned
  exact (finalCollapse root trace anchor early late fall).symm ▸ pruned

theorem sixFive_threePin_replays : SixFiveThreePinReplays :=
  sixFive_threePin_replays_of_floor_fall_append (fun root trace anchor early late _ fall =>
    sixFive_threeTrace_last_firstAppend root trace anchor early late fall)

theorem six_5l_tail_pin_le_two : SixFiveTwoPinBound :=
  six_5l_tail_pin_le_two_of_replays sixFive_threePin_replays

theorem six_5l_tail_pin_exact :
    SixFiveTwoPinBound ∧ (∃ r, SixFiveRoot r ∧ SpatialMake r ∧ TailForm r witness6q5l 2) ∧
      ∀ p < 2, ¬ ∃ r, SixFiveRoot r ∧ SpatialMake r ∧ TailForm r witness6q5l p :=
  six_5l_tail_pin_exact_of_replays sixFive_threePin_replays

theorem solveSixFive_iff_of_half {halfCheck : Skeleton sixFive → Bool}
    (halfCorrect : ∀ h, Half65 h → (halfCheck h = true ↔ SpatialMake h)) (x : Skeleton sixFive) :
    solveSixFive halfCheck x = true ↔ SpatialMake x :=
  solveSixFive_iff_of_twoPin_and_half six_5l_tail_pin_le_two halfCorrect x

theorem solveSixFive_make_iff_of_half {halfCheck : Skeleton sixFive → Bool}
    (halfCorrect : ∀ h, Half65 h → (halfCheck h = true ↔ SpatialMake h)) (x : Shape sixFive) :
    solveSixFive halfCheck (erase x) = true ↔ Make x :=
  solveSixFive_make_iff_of_twoPin_and_half six_5l_tail_pin_le_two halfCorrect x

end
end TMAM
