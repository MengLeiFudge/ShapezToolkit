import TMAM.SixFiveProjComplete

namespace TMAM

local macro "complete%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.str
    (Lean.Name.num `_private.TMAM.SixFiveProjComplete 0 |>.str "TMAM") name.getId.toString)

private def onCutBoundary65 (p : Site 6) : Bool := p.q == 0 || p.q == 2

private def cutMaskDomain65 (removed : List (Fin 5 × Fin 6)) : List (Site 6) :=
  removed.map fun (z,q) => ⟨z.val,q⟩

private def checkTightMask65 (prev : Skeleton sixFive) (removed : List (Fin 5 × Fin 6)) : Bool :=
  let raw := Grid.raw .empty prev
  let domain := cutMaskDomain65 removed
  let boundaryConnected := reach domain (fused raw) onCutBoundary65
  domain.all fun p => boundaryConnected.contains p && (complete% cutSites65).all fun (z,q) =>
    !fused raw p ⟨z.val,q⟩ || domain.contains ⟨z.val,q⟩

private def checkTightCut65 (prev next : Skeleton sixFive) : Bool :=
  ((complete% deleteChoices65) ((complete% cutMaskSites65) prev next)).any fun removed =>
    checkTightMask65 prev removed &&
      (complete% checkWindowEq65) (spatialF ((complete% maskedCutFeed65) prev removed)) next

private def checkCutStock65 (prev next : Fin 5 → Role) : Bool :=
  ((complete% rowsOf65) .N prev).length == ((complete% rowsOf65) .N next).length &&
  ((complete% rowsOf65) .P prev).length == ((complete% rowsOf65) .P next).length

private def tightCutColumn65 (next : Fin 5 → Role) : List Nat :=
  ((complete% originCodes65) 0 next).filter fun code => checkCutStock65 ((complete% unpackColumn65) code) next

private def tightCutCodes65 (next : Skeleton sixFive) : List ProjState65 :=
  ((complete% combineCodes65) (tightCutColumn65 (fun z => next z 0))
    (tightCutColumn65 (fun z => next z 1)) (tightCutColumn65 (fun z => next z 2))).filter
      fun code => checkTightCut65 (decodeProj65 code) next

/-- Reverse candidates. The cut branch deletes entire visible fusion components
    that reach a window boundary, then replays the settlement. -/
def projPredsTight65 (state : ProjState65) : List ProjState65 :=
  let next := decodeProj65 state
  encodeProj65 (mirror65 next) :: (complete% stackCodes65) next ++
    (if (complete% checkStableProj65) next then tightCutCodes65 next else []) ++
    (if (complete% pinFloorCheck65) next then (complete% originWindowCodes65) 1 next else [])

private theorem fused_column_step65 {raw : Raw 6 Role} {p q : Site 6} (edge : fused raw p q = true) :
    p.q = q.q ∨ ringAdjacent p.q q.q = true := by
  have bond := fused_connected raw p q edge
  rcases Bool.or_eq_true_iff.mp bond with vertical | horizontal
  · exact Or.inl (beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp vertical).1).2)
  · exact Or.inr (Bool.and_eq_true_iff.mp horizontal).2

private theorem boundary_of_crossing65 (p q : Fin 6) (inside : p.val < 3) (outside : ¬ q.val < 3)
    (edge : ringAdjacent p q = true) : onCutBoundary65 ⟨0,p⟩ = true :=
  (by decide +kernel : ∀ (p q : Fin 6), p.val < 3 → ¬ q.val < 3 → ringAdjacent p q = true →
    onCutBoundary65 ⟨0,p⟩ = true) p q inside outside edge

private theorem fusion_path65 (raw : Raw 6 Role) {g : Group 6} (hg : g ∈ fusionGroups raw 5)
    {p q : Site 6} (hp : p ∈ g) (hq : q ∈ g) : ConnectedIn g (fused raw) p q := by
  let domain := (sites 6 5).filter (fun s => raw s == .C)
  obtain ⟨seed,_,shape⟩ := components_seed domain (fused raw) hg
  have paths {u : Site 6} (hu : u ∈ g) : ConnectedIn domain (fused raw) u seed := by
    apply (reach_iff _ _ _ _).mp
    rw [shape] at hu
    exact hu
  have pq := connectedIn_trans (paths hp) (connectedIn_symm (fun a b e => fused_symmetric raw a b ▸ e) (paths hq))
  have restrict {a : Site 6} (path : ConnectedIn domain (fused raw) a q) : ConnectedIn g (fused raw) a q := by
    induction path with
    | @seed a _ same => exact .seed ((show a = q from of_decide_eq_true same) ▸ hq) same
    | @step a b live edge tail ih =>
      have atSeed := connectedIn_trans (.step live edge tail) (paths hq)
      have mem : a ∈ g := shape.symm ▸ (reach_iff _ _ _ _).mpr atSeed
      exact .step mem edge ih
  exact restrict pq

private theorem fusion_height65 {raw : Raw 6 Role} {g : Group 6} (hg : g ∈ fusionGroups raw 5)
    {p : Site 6} (hp : p ∈ g) : p.z < 5 := by
  have inDomain := components_subset ((sites 6 5).filter (fun s => raw s == .C)) (fused raw) hg hp
  have inSites := (List.mem_filter.mp inDomain).1
  simp only [sites,List.mem_flatMap,List.mem_map,List.mem_range] at inSites
  obtain ⟨z,hz,q,_,eq⟩ := inSites
  exact (congrArg Site.z eq) ▸ hz

private theorem cut_replay_tight65 (x : Skeleton sixFive) (start : Fin 6) (side : Side)
    (kept : ∀ q : Fin 6, q.val < 3 → side.keeps (turnCol (c := sixFive) q start.val) = true) :
    checkTightCut65 (proj3 x start) (proj3 (cut spatial x side) start) = true := by
  let raw := Grid.raw Role.empty x
  let input : Raw 6 Role := fun p => if side.keeps p.q then raw p else .empty
  let prepared := removeBroken input (fusionGroups raw 5)
  let shift := (complete% projectionRelabel65) start
  let back : Site 6 → Site 6 := fun p => ⟨p.z,shift.backward p.q⟩
  let feed : Skeleton sixFive := fun z q => prepared ⟨z.val,shift.forward q⟩
  let prev := proj3 x start
  let next := proj3 (cut spatial x side) start
  let rawPrev := Grid.raw Role.empty prev
  let deleted := ((complete% cutMaskSites65) prev next).filter fun (z,q) => feed z q == .empty
  let domain := cutMaskDomain65 deleted
  let visible := fun p : Site 6 => (back p).q.val < 3
  have round (p : Site 6) : shift.site (back p) = p := by
    cases p
    exact Site.mk.injEq .. |>.mpr ⟨rfl,shift.right _⟩
  have roundBack (p : Site 6) : back (shift.site p) = p := by
    cases p
    exact Site.mk.injEq .. |>.mpr ⟨rfl,shift.left _⟩
  have keepCol (p : Site 6) : side.keeps p.q = decide (visible p) := by
    have h := (complete% kept_window_iff65) side kept (back p).q
    change side.keeps (shift.site (back p)).q = decide (visible p) at h
    rwa [round] at h
  have actual : cut spatial x side = collapse sixFive .empty id prepared 5 :=
    collapse_spatial_prepared sixFive input 5 (fusionGroups raw 5)
  have aligned (p : Site 6) : prepared (shift.site p) = Grid.raw .empty feed p := by
    by_cases fit : p.z < 5
    · simp only [Grid.raw,dite_eq_left fit,feed,ColumnRelabel.site]
    · have none : input (shift.site p) = .empty := by simp [input,raw,Grid.raw,ColumnRelabel.site,fit]
      rcases removeBroken_eq_or_empty input (fusionGroups raw 5) (shift.site p) with same | gone
      · simpa [Grid.raw,fit] using same.trans none
      · simpa [Grid.raw,fit] using gone
  have result (z : Fin 5) (q : Fin 6) (hq : q.val < 3) : spatialF feed z q = next z q := by
    have step := collapse_relabel (c := sixFive) shift (Grid.raw .empty feed) prepared 5 aligned z q
    change collapse sixFive .empty id prepared 5 [] z (turnCol q start.val) = spatialF feed z q at step
    exact step.symm.trans ((congrFun (congrFun actual z) (turnCol q start.val)).symm.trans
      ((complete% proj3_read65) (cut spatial x side) start z hq).symm)
  have readVisible (p : Site 6) (fit : p.z < 5) (hv : visible p) : rawPrev (back p) = raw p := by
    have eq := (complete% proj3_read65) x start ⟨p.z,fit⟩ hv
    have col : shift.forward (back p).q = p.q := congrArg Site.q (round p)
    change prev ⟨p.z,fit⟩ (back p).q = x ⟨p.z,fit⟩ (shift.forward (back p).q) at eq
    change Grid.raw .empty prev (back p) = Grid.raw .empty x p
    simp only [Grid.raw,show (back p).z < 5 from fit,dite_eq_left fit]
    exact eq.trans (congrArg (x ⟨p.z,fit⟩) col)
  have inputRead (z : Fin 5) (q : Fin 6) : input ⟨z.val,shift.forward q⟩ = prev z q := by
    change input ⟨z.val,turnCol (c := sixFive) q start.val⟩ = prev z q
    have keep := (complete% kept_window_iff65) side kept q
    by_cases hq : q.val < 3
    · have yes := kept q hq
      simp only [input,yes,ite_true,raw,Grid.raw,dite_eq_left z.isLt]
      exact ((complete% proj3_read65) x start z hq).symm
    · have no := keep.trans (decide_eq_false hq)
      simp only [input,no,Bool.false_eq_true,ite_false]
      exact ((complete% proj3_blank65) x start z q (by omega)).symm
  have deletedSpec (z : Fin 5) (q : Fin 6) : (z,q) ∈ deleted ↔
      q.val < 3 ∧ prev z q = .C ∧ next z q ≠ .C ∧ feed z q = .empty := by
    change (z,q) ∈ ((complete% cutSites65).filter (fun (z,q) => prev z q == .C && next z q != .C)).filter
      (fun (z,q) => feed z q == .empty) ↔ _
    simp only [List.mem_filter,(complete% mem_cutSites65),Bool.and_eq_true,beq_iff_eq,bne_iff_ne,and_assoc]
  let broken := (fusionGroups raw 5).filter fun g => g.any fun p => input p == .empty
  have isBroken {p : Site 6} (visibleP : visible p) (crystal : raw p = .C)
      (gone : prepared p = .empty) : ∃ g ∈ broken, p ∈ g := by
    by_cases hit : broken.any (·.contains p) = true
    · obtain ⟨g,hg,hp⟩ := List.any_eq_true.mp hit
      exact ⟨g,hg,List.contains_iff_mem.mp hp⟩
    · have no := Bool.eq_false_iff.mpr hit
      have yes := (keepCol p).trans (decide_eq_true visibleP)
      change (if broken.any (·.contains p) then .empty else input p) = .empty at gone
      rw [ite_eq_right (by rw [no]; decide)] at gone
      simp [input,yes,crystal] at gone
  have markedDeleted {g : Group 6} (hg : g ∈ broken) {p : Site 6} (hp : p ∈ g) (hv : visible p) :
      back p ∈ domain := by
    have fusion := (List.mem_filter.mp hg).1
    have fit := fusion_height65 fusion hp
    let z : Fin 5 := ⟨p.z,fit⟩
    let q : Fin 6 := (back p).q
    have hq : q.val < 3 := hv
    have old : prev z q = .C := by
      have eq := readVisible p fit hv
      change Grid.raw .empty prev ⟨p.z,q⟩ = raw p at eq
      simpa only [Grid.raw,dite_eq_left fit] using eq.trans (fusionGroups_sites_crystal raw 5 fusion hp)
    have wiped : feed z q = .empty := by
      change prepared (shift.site (back p)) = .empty
      rw [round]
      change (if broken.any (·.contains p) then .empty else input p) = .empty
      have hit : broken.any (·.contains p) = true :=
        List.any_eq_true.mpr ⟨g,hg,(show g.contains p = true from List.contains_iff_mem.mpr hp)⟩
      exact ite_eq_left hit
    have missing : next z q ≠ .C := fun c => Role.noConfusion (wiped.symm.trans
      ((complete% settled_crystal_source65) feed z q ((result z q hq).trans c)))
    exact List.mem_map.mpr ⟨(z,q),(deletedSpec z q).mpr ⟨hq,old,missing,wiped⟩,by cases p; rfl⟩
  have fullGroup {z : Fin 5} {q : Fin 6} (member : (z,q) ∈ deleted) :
      ∃ g ∈ broken, shift.site ⟨z.val,q⟩ ∈ g := by
    obtain ⟨hq,old,_,gone⟩ := (deletedSpec z q).mp member
    have hv : visible (shift.site ⟨z.val,q⟩) := by change (back (shift.site ⟨z.val,q⟩)).q.val < 3; rwa [roundBack]
    have old' : rawPrev ⟨z.val,q⟩ = .C := by simpa [rawPrev,Grid.raw,z.isLt] using old
    have read := readVisible (shift.site ⟨z.val,q⟩) z.isLt hv
    rw [roundBack] at read
    exact isBroken hv (read.symm.trans old') gone
  have backEdge (p q : Site 6) (fp : p.z < 5) (fq : q.z < 5) (vp : visible p) (vq : visible q) :
      fused rawPrev (back p) (back q) = fused raw p q := by
    have eqP := readVisible p fp vp
    have eqQ := readVisible q fq vq
    have col : ((back p).q == (back q).q) = (p.q == q.q) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      exact ⟨fun e => (congrArg Site.q (round p)).symm.trans
        ((congrArg shift.forward e).trans (congrArg Site.q (round q))),congrArg shift.backward⟩
    have adj := shift.adjacent (back p).q (back q).q
    have pCol : shift.forward (back p).q = p.q := congrArg Site.q (round p)
    have qCol : shift.forward (back q).q = q.q := congrArg Site.q (round q)
    rw [pCol,qCol] at adj
    simp only [fused,connected,eqP,eqQ,col,← adj,back]
  have touch {g : Group 6} (hg : g ∈ broken) {p : Site 6} (hp : p ∈ g) (hv : visible p) :
      Reaches domain (fused rawPrev) onCutBoundary65 (back p) := by
    have fusion := (List.mem_filter.mp hg).1
    obtain ⟨out,hout,maskEmpty⟩ := List.any_eq_true.mp (List.mem_filter.mp hg).2
    have outside : ¬ visible out := by
      intro inside
      have yes := (keepCol out).trans (decide_eq_true inside)
      have impossible : Role.C = .empty := by
        simpa [input,yes,fusionGroups_sites_crystal raw 5 fusion hout] using beq_iff_eq.mp maskEmpty
      cases impossible
    have lift {u : Site 6} (path : ConnectedIn g (fused raw) u out) :
        visible u → Reaches domain (fused rawPrev) onCutBoundary65 (back u) := by
      induction path with
      | @seed u _ eq => exact fun vis => (outside ((show u = out from of_decide_eq_true eq) ▸ vis)).elim
      | @step u v hu edge rest ih =>
        intro inside
        by_cases hv : visible v
        · exact .step (markedDeleted hg hu inside)
            ((backEdge u v (fusion_height65 fusion hu) (fusion_height65 fusion (reaches_domain rest)) inside hv).trans edge) (ih hv)
        · have adj : ringAdjacent u.q v.q = true := (fused_column_step65 edge).resolve_left
            (fun same => hv (show (shift.backward v.q).val < 3 from same ▸ inside))
          have hadj := shift.adjacent (back u).q (back v).q
          have eU : shift.forward (back u).q = u.q := congrArg Site.q (round u)
          have eV : shift.forward (back v).q = v.q := congrArg Site.q (round v)
          rw [eU,eV,adj] at hadj
          exact .seed (markedDeleted hg hu inside)
            (boundary_of_crossing65 (back u).q (back v).q inside hv hadj.symm)
    exact lift (fusion_path65 raw fusion hp hout) hv
  have valid : checkTightMask65 prev deleted = true := by
    apply List.all_eq_true.mpr
    intro s hs
    obtain ⟨⟨z,q⟩,member,rfl⟩ := List.mem_map.mp hs
    obtain ⟨g,hg,occurs⟩ := fullGroup member
    have hq := ((deletedSpec z q).mp member).1
    have vis {w : Fin 5} {r : Fin 6} (hr : r.val < 3) : visible (shift.site ⟨w.val,r⟩) := by
      change (back (shift.site ⟨w.val,r⟩)).q.val < 3
      rwa [roundBack]
    have reaches := touch hg occurs (vis hq)
    rw [roundBack] at reaches
    refine Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr ((reach_iff _ _ _ _).mpr reaches),?_⟩
    apply List.all_eq_true.mpr
    rintro ⟨w,r⟩ sites
    have hr := ((complete% mem_cutSites65) w r).mp sites
    cases e : fused rawPrev ⟨z.val,q⟩ ⟨w.val,r⟩
    · change (!fused rawPrev ⟨z.val,q⟩ ⟨w.val,r⟩ || domain.contains ⟨w.val,r⟩) = true
      simp [e]
    · change (!fused rawPrev ⟨z.val,q⟩ ⟨w.val,r⟩ || domain.contains ⟨w.val,r⟩) = true
      have e' := backEdge (shift.site ⟨z.val,q⟩) (shift.site ⟨w.val,r⟩) z.isLt w.isLt (vis hq) (vis hr)
      rw [roundBack,roundBack,e] at e'
      have belongs := fusionGroups_closed_at_edge raw 5 (List.mem_filter.mp hg).1 occurs w.isLt
        (fused_symmetric raw _ _ ▸ e'.symm)
      have del := markedDeleted hg belongs (vis hr)
      rw [roundBack] at del
      simpa only [e,Bool.not_true,Bool.false_or] using List.contains_iff_mem.mpr del
  have restored : (complete% maskedCutFeed65) prev deleted = feed := by
    funext z q
    change (if deleted.contains (z,q) then .empty else prev z q) = feed z q
    by_cases hit : (z,q) ∈ deleted
    · rw [ite_eq_left (List.contains_iff_mem.mpr hit)]
      exact ((deletedSpec z q).mp hit).2.2.2.symm
    · rw [ite_eq_right (fun e => hit (List.contains_iff_mem.mp e))]
      rcases removeBroken_eq_or_empty input (fusionGroups raw 5) (⟨z.val,shift.forward q⟩ : Site 6) with same | gone
      · exact (same.trans (inputRead z q)).symm
      · change prev z q = _
        have vanished : feed z q = .empty := gone
        rw [vanished]
        by_cases hq : q.val < 3
        · by_cases old : prev z q = .C
          · have missing : next z q ≠ .C := fun c => Role.noConfusion (vanished.symm.trans
              ((complete% settled_crystal_source65) feed z q ((result z q hq).trans c)))
            exact (hit ((deletedSpec z q).mpr ⟨hq,old,missing,vanished⟩)).elim
          · have unaffected : feed z q = prev z q := by
              change removeBroken input (fusionGroups raw 5) ⟨z.val,shift.forward q⟩ = prev z q
              rw [removeBroken_eq_of_not_member]
              · exact inputRead z q
              · intro g hg mem
                have oldC := fusionGroups_sites_crystal raw 5 hg mem
                exact old (((complete% proj3_read65) x start z hq).trans
                  (by change Grid.raw .empty x ⟨z.val,turnCol (c := sixFive) q start.val⟩ = .C at oldC
                      simpa [Grid.raw,z.isLt] using oldC))
            exact unaffected.symm.trans vanished
        · exact (complete% proj3_blank65) x start z q (by omega)
  change checkTightCut65 prev next = true
  apply List.any_eq_true.mpr
  refine ⟨deleted,(complete% filter_deleteChoices65) _ _,Bool.and_eq_true_iff.mpr ⟨valid,?_⟩⟩
  rw [restored]
  apply List.all_eq_true.mpr
  rintro ⟨z,q⟩ mem
  exact beq_iff_eq.mpr (result z q (((complete% mem_cutSites65) z q).mp mem))

private theorem deleteChoices_sublist65 {α : Type} {xs ys : List α}
    (h : ys ∈ (complete% deleteChoices65) xs) : ys.Sublist xs := by
  induction xs generalizing ys with
  | nil =>
    change ys ∈ [[]] at h
    have eq : ys = [] := List.mem_singleton.mp h
    subst ys
    exact .slnil
  | cons a xs ih =>
    change ys ∈ (complete% deleteChoices65) xs ++ ((complete% deleteChoices65) xs).map (a::·) at h
    rcases List.mem_append.mp h with h | h
    · exact .cons _ (ih h)
    · obtain ⟨rest,hm,rfl⟩ := List.mem_map.mp h
      exact .cons_cons _ (ih hm)

private theorem replay_cut_stock65 {prev next : Skeleton sixFive} (replay : checkTightCut65 prev next = true)
    (q : Fin 6) (inside : q.val < 3) : checkCutStock65 (fun z => prev z q) (fun z => next z q) = true := by
  obtain ⟨removed,choices,passed⟩ := List.any_eq_true.mp replay
  let feed := (complete% maskedCutFeed65) prev removed
  have settled := (Bool.and_eq_true_iff.mp passed).2
  have sameResult : (fun z => spatialF feed z q) = (fun z => next z q) := by
    funext z
    exact beq_iff_eq.mp (List.all_eq_true.mp settled (z,q) (((complete% mem_cutSites65) z q).mpr inside))
  have count (r : Role) (nonempty : r ≠ .empty) (noncrystal : r ≠ .C) :
      ((complete% rowsOf65) r (fun z => prev z q)).length = ((complete% rowsOf65) r (fun z => next z q)).length := by
    have before : (complete% rowsOf65) r (fun z => prev z q) =
        (complete% rowsOf65) r (fun z => Grid.raw .empty feed ⟨z.val,q⟩) := by
      apply List.filter_congr
      intro z _
      change (prev z q == r) = (Grid.raw .empty feed ⟨z.val,q⟩ == r)
      have read : Grid.raw .empty feed ⟨z.val,q⟩ = feed z q := by simp [Grid.raw,z.isLt]
      rw [read]
      change (prev z q == r) = ((if removed.contains (z,q) then .empty else prev z q) == r)
      split
      · rename_i hit
        have elem : (z,q) ∈ (complete% cutMaskSites65) prev next :=
          (deleteChoices_sublist65 choices).subset (List.contains_iff_mem.mp hit)
        have marked : prev z q = .C := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp elem).2).1
        rw [marked]
        have neq₁ : (Role.C == r) = false := Bool.eq_false_iff.mpr (fun h => noncrystal (beq_iff_eq.mp h).symm)
        have neq₂ : (Role.empty == r) = false := Bool.eq_false_iff.mpr (fun h => nonempty (beq_iff_eq.mp h).symm)
        exact neq₁.trans neq₂.symm
      · rfl
    rw [before,← sameResult]
    simpa only [spatialF] using (complete% collapse_inventory65) (Grid.raw .empty feed) q
      (r := r) nonempty noncrystal
  exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (count .N (by decide) (by decide)),
    beq_iff_eq.mpr (count .P (by decide) (by decide))⟩

private theorem projStep_checkedTight65 {prev next : Skeleton sixFive} (edge : ProjStep65 prev next) :
    encodeProj65 prev ∈ projPredsTight65 (encodeProj65 next) := by
  cases edge with
  | mirror half eq =>
    have decoded : decodeProj65 (encodeProj65 next) = next :=
      (complete% decode_encode_blank65) next (eq ▸ (half65_mirror half).2)
    have mirror : mirror65 next = prev := by rw [eq,mirror65_twice]
    simp [projPredsTight65,decoded,mirror]
  | cut x start side previous output kept rules stable origins =>
    have decoded : decodeProj65 (encodeProj65 next) = next :=
      (complete% decode_encode_blank65) next (output ▸ (complete% proj3_blank65) (cut spatial x side) start)
    have check : (complete% checkStableProj65) (decodeProj65 (encodeProj65 next)) = true := by
      rw [decoded]
      change (let settled := spatialF next; (List.finRange 5).all fun z => (List.finRange 3).all fun q =>
        let col : Fin 6 := ⟨q.val,by omega⟩; settled z col == next z col) = true
      simp [show spatialF next = next from stable]
    have decPrev : decodeProj65 (encodeProj65 prev) = prev :=
      (complete% decode_encode_blank65) prev (previous ▸ (complete% proj3_blank65) x start)
    have replay : checkTightCut65 prev next = true := by
      rw [previous,output]
      exact cut_replay_tight65 x start side kept
    have col (q : Fin 6) (inside : q.val < 3) : (complete% packColumn65) (fun z => prev z q) ∈
        tightCutColumn65 (fun z => next z q) := by
      have readable : (complete% unpackColumn65) ((complete% packColumn65) (fun z => prev z q)) = (fun z => prev z q) :=
        funext ((complete% unpack_packColumn65) _)
      refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨?_,?_⟩,?_⟩
      · have eq : (fun z => prev z q) = (fun z => x z (turnCol q start.val)) := by
          funext z
          rw [previous,(complete% proj3_read65) _ _ _ inside]
        rw [eq]
        exact (complete% admissible_code65) rules _
      · change (true && (complete% checkOriginsColumn65) 0 _ _) = true
        rw [readable]
        exact (complete% origins_column_complete65) origins inside
      · change checkCutStock65 ((complete% unpackColumn65) _) _ = true
        rw [readable]
        exact replay_cut_stock65 replay q inside
    have member : encodeProj65 prev ∈ tightCutCodes65 (decodeProj65 (encodeProj65 next)) := by
      rw [decoded]
      refine List.mem_filter.mpr ⟨(complete% mem_combineCodes65) (col 0 (by decide))
        (col 1 (by decide)) (col 2 (by decide)),?_⟩
      change checkTightCut65 (decodeProj65 (encodeProj65 prev)) next = true
      rwa [decPrev]
    exact List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_append_right _ (by simpa only [check,ite_true] using member)))
  | stack stack =>
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ ((complete% stackCodes_complete65) stack)))
  | pin x start previous output rules floor origins =>
    have noC (q : Fin 6) (inside : q.val < 3) : decodeProj65 (encodeProj65 next) 0 q ≠ .C := by
      rw [decode_encodeProj65 next 0 q inside,output,(complete% proj3_read65) _ _ _ inside]
      exact (complete% pin_no_ground_crystal65) x _
    have check : (complete% pinFloorCheck65) (decodeProj65 (encodeProj65 next)) = true := by
      let h := decodeProj65 (encodeProj65 next)
      change (h 0 0 != .C && h 0 1 != .C && h 0 2 != .C) = true
      dsimp only [h]
      simp [noC 0 (by decide),noC 1 (by decide),noC 2 (by decide)]
    have stock (q : Fin 6) (inside : q.val < 3) :
        (complete% checkPinStock65) (fun z => prev z q) (fun z => next z q) = true := by
      have a : (fun z => prev z q) = (fun z => x z (turnCol q start.val)) := by
        funext z; rw [previous,(complete% proj3_read65) _ _ _ inside]
      have b : (fun z => next z q) = (fun z => pin spatial x z (turnCol q start.val)) := by
        funext z; rw [output,(complete% proj3_read65) _ _ _ inside]
      rw [a,b]
      exact (complete% pin_inventory65) x _
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (by simpa only [check,ite_true] using
      ((complete% originWindow_complete65) rules previous origins (fun _ q inside => ⟨floor q inside,stock q inside⟩))))

/-- Machine witnesses with the additional finite predecessor check. -/
def ProjStepTight65 (prev next : Skeleton sixFive) : Prop :=
  ProjStep65 prev next ∧ encodeProj65 prev ∈ projPredsTight65 (encodeProj65 next)

theorem projStepTight65_iff {prev next : Skeleton sixFive} : ProjStepTight65 prev next ↔ ProjStep65 prev next :=
  ⟨And.left,fun edge => ⟨edge,projStep_checkedTight65 edge⟩⟩

theorem projPredsTight65_complete {prev next : Skeleton sixFive} (edge : ProjStepTight65 prev next) :
    encodeProj65 prev ∈ projPredsTight65 (encodeProj65 next) := edge.2

/-- Reachability by tight reverse steps, starting from the same terminal classes. -/
inductive ProjReachableTight65 : Skeleton sixFive → Prop where
  | terminal : ProjTerminal65 h → ProjReachableTight65 h
  | step : ProjStepTight65 prev next → ProjReachableTight65 prev → ProjReachableTight65 next

theorem projReachableTight65_iff (h : Skeleton sixFive) : ProjReachableTight65 h ↔ ProjReachable65 h := by
  constructor
  · intro path
    induction path with
    | terminal final => exact .terminal final
    | step edge _ ih => exact .step edge.1 ih
  · intro path
    induction path with
    | terminal final => exact .terminal final
    | step edge _ ih => exact .step (projStepTight65_iff.mpr edge) ih

theorem spatialMake_projReachableTight65 (x : Skeleton sixFive) (made : SpatialMake x) (start : Fin 6) :
    ProjReachableTight65 (proj3 x start) :=
  (projReachableTight65_iff _).mpr (spatialMake_projReachable65 x made start)

theorem not_spatialMake_of_not_projReachableTight65 (x : Skeleton sixFive) (half : Half65 x)
    (unreach : ¬ ProjReachableTight65 x) : ¬ SpatialMake x :=
  not_spatialMake_of_not_projReachable65 x half (fun path => unreach ((projReachableTight65_iff _).mpr path))

theorem halfKeyResolved65_of_tightProjBarrier {key : HalfKey65}
    (unreach : ¬ ProjReachableTight65 (gridOfKey65 key)) : HalfKeyResolved65 key :=
  halfKeyResolved65_of_projBarrier ⟨fun path => unreach ((projReachableTight65_iff _).mpr path)⟩

/-- Verify all transitions with one balanced index, then check all queries. -/
def checkTightProjBarrierKeys65 (states : List ProjState65) (keys : List HalfKey65) : Bool :=
  let index := Std.TreeSet.ofList states
  states.all (fun state => !checkProjTerminal65 state && (projPredsTight65 state).all index.contains) &&
    keys.all (fun key => index.contains (encodeProj65 (gridOfKey65 key)))

theorem tightProjBarrier65_keys_of_check {states : List ProjState65} {keys : List HalfKey65}
    (checked : checkTightProjBarrierKeys65 states keys = true) :
    ∀ key ∈ keys, ¬ ProjReachableTight65 (gridOfKey65 key) ∧ HalfKeyResolved65 key := by
  intro key listed
  obtain ⟨closed,seeds⟩ := Bool.and_eq_true_iff.mp checked
  have seed := ((complete% treeContains65) states _).mp (List.all_eq_true.mp seeds key listed)
  have table : checkProjBarrierTable65 states checkProjTerminal65 projPredsTight65 = true := by
    apply List.all_eq_true.mpr
    intro state member
    obtain ⟨terminal,back⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp closed state member)
    refine Bool.and_eq_true_iff.mpr ⟨terminal,List.all_eq_true.mpr ?_⟩
    intro pred edge
    exact List.contains_iff_mem.mpr (((complete% treeContains65) states _).mp (List.all_eq_true.mp back pred edge))
  have barrier : ProjBarrier65 (gridOfKey65 key) := projBarrier65_of_checked_table
    encodeProj65 states checkProjTerminal65 projPredsTight65 seed table
    (fun _ => checkProjTerminal65_complete) (fun edge _ => projStep_checkedTight65 edge)
  exact ⟨fun path => barrier.blocks ((projReachableTight65_iff _).mp path),halfKeyResolved65_of_projBarrier barrier⟩

private def firstTightPilot65 : HalfKey65 :=
  ([.N,.N,.N,.C,.empty],pilotMiddle65,[.P,.P,.P,.N,.C])


private def pilotFrom65 : ProjState65 := 156516991
private def pilotTo65 : ProjState65 := 670318741

private theorem pilotColumnL65 : tightCutColumn65 (fun z => decodeProj65 pilotFrom65 z 0) = [639] := by
  decide +kernel

private theorem pilotColumnM65 : tightCutColumn65 (fun z => decodeProj65 pilotFrom65 z 1) =
    [320,272,400,322,274,330,282,410,362] := by
  decide +kernel

private theorem pilotColumnR65 : tightCutColumn65 (fun z => decodeProj65 pilotFrom65 z 2) = [149,661] := by
  decide +kernel

private theorem reflectedPilotColumnL65 : tightCutColumn65 (fun z => decodeProj65 pilotTo65 z 0) = [149,661] := by
  decide +kernel

private theorem reflectedPilotColumnM65 : tightCutColumn65 (fun z => decodeProj65 pilotTo65 z 1) =
    [320,272,400,322,274,330,282,410,362] := by
  decide +kernel

private theorem reflectedPilotColumnR65 : tightCutColumn65 (fun z => decodeProj65 pilotTo65 z 2) = [639] := by
  decide +kernel

private theorem pilotCutCodes65 : tightCutCodes65 (decodeProj65 pilotFrom65) = [pilotFrom65] := by
  unfold tightCutCodes65
  rw [pilotColumnL65,pilotColumnM65,pilotColumnR65]
  decide +kernel

private theorem reflectedPilotCutCodes65 : tightCutCodes65 (decodeProj65 pilotTo65) = [pilotTo65] := by
  unfold tightCutCodes65
  rw [reflectedPilotColumnL65,reflectedPilotColumnM65,reflectedPilotColumnR65]
  decide +kernel

private def firstTightStates65 : List ProjState65 := [pilotFrom65,pilotTo65]

private theorem pilot_pin_empty65 : (complete% originWindowCodes65) 1 (decodeProj65 pilotFrom65) = [] := by
  have empty : (complete% originCodes65) 1 (fun z => decodeProj65 pilotFrom65 z 2) = [] := by decide +kernel
  change (complete% combineCodes65) _ _ ((complete% originCodes65) 1 (fun z => decodeProj65 pilotFrom65 z 2)) = []
  rw [empty]
  apply List.flatMap_eq_nil_iff.mpr
  intro _ _
  apply List.flatMap_eq_nil_iff.mpr
  intro _ _
  rfl

private theorem reflectedPilot_pin_empty65 : (complete% originWindowCodes65) 1 (decodeProj65 pilotTo65) = [] := by
  have empty : (complete% originCodes65) 1 (fun z => decodeProj65 pilotTo65 z 0) = [] := by decide +kernel
  change (complete% combineCodes65) ((complete% originCodes65) 1 (fun z => decodeProj65 pilotTo65 z 0)) _ _ = []
  rw [empty]
  rfl

private theorem firstTightAt65 (s : ProjState65) (member : s ∈ firstTightStates65) :
    (!checkProjTerminal65 s && (projPredsTight65 s).all (Std.TreeSet.ofList firstTightStates65).contains) = true := by
  let accepts := (Std.TreeSet.ofList firstTightStates65).contains
  have forward : s = pilotFrom65 ∨ s = pilotTo65 := by simpa [firstTightStates65] using member
  rcases forward with rfl | rfl
  · have stable : (complete% checkStableProj65) (decodeProj65 pilotFrom65) = true := by decide +kernel
    have prefixCheck : ((complete% stackCodes65) (decodeProj65 pilotFrom65)).all accepts = true := by decide +kernel
    have terminal : checkProjTerminal65 pilotFrom65 = false := by decide +kernel
    have reflected : encodeProj65 (mirror65 (decodeProj65 pilotFrom65)) = pilotTo65 := by decide +kernel
    have left : accepts pilotFrom65 = true := by decide +kernel
    have right : accepts pilotTo65 = true := by decide +kernel
    change (!checkProjTerminal65 pilotFrom65 && _ ) = true
    simp only [projPredsTight65,terminal,Bool.not_false,Bool.true_and,ite_eq_left stable,pilotCutCodes65,
      pilot_pin_empty65,ite_self,List.append_nil,List.all_append,List.all_cons,List.all_nil,reflected]
    change (accepts pilotTo65 && ((complete% stackCodes65) (decodeProj65 pilotFrom65)).all accepts &&
      (accepts pilotFrom65 && true)) = true
    simp only [left,right,prefixCheck,Bool.and_self]
  · have stable : (complete% checkStableProj65) (decodeProj65 pilotTo65) = true := by decide +kernel
    have prefixCheck : ((complete% stackCodes65) (decodeProj65 pilotTo65)).all accepts = true := by decide +kernel
    have terminal : checkProjTerminal65 pilotTo65 = false := by decide +kernel
    have reflected : encodeProj65 (mirror65 (decodeProj65 pilotTo65)) = pilotFrom65 := by decide +kernel
    have left : accepts pilotFrom65 = true := by decide +kernel
    have right : accepts pilotTo65 = true := by decide +kernel
    change (!checkProjTerminal65 pilotTo65 && _ ) = true
    simp only [projPredsTight65,terminal,Bool.not_false,Bool.true_and,ite_eq_left stable,reflectedPilotCutCodes65,
      reflectedPilot_pin_empty65,ite_self,List.append_nil,List.all_append,List.all_cons,List.all_nil,reflected]
    change (accepts pilotFrom65 && ((complete% stackCodes65) (decodeProj65 pilotTo65)).all accepts &&
      (accepts pilotTo65 && true)) = true
    simp only [left,right,prefixCheck,Bool.and_self]

private theorem firstTightPilot_checked65 :
    checkTightProjBarrierKeys65 firstTightStates65 [firstTightPilot65] = true := by
  apply Bool.and_eq_true_iff.mpr
  exact ⟨List.all_eq_true.mpr firstTightAt65,by decide +kernel⟩

private theorem firstTightPilot_resolved65 :
    ¬ ProjReachableTight65 (gridOfKey65 firstTightPilot65) ∧ HalfKeyResolved65 firstTightPilot65 :=
  tightProjBarrier65_keys_of_check firstTightPilot_checked65 _ (by simp)

end TMAM
