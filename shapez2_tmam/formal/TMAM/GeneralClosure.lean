import TMAM.FourClosure
import TMAM.FourLayerClosure
import TMAM.RuleA
import TMAM.Support

namespace TMAM

set_option backward.isDefEq.respectTransparency true

variable {c : Config}

private def gridOfRaw (c : Config) (raw : Raw c.n Role) : Skeleton c := fun z q => raw ⟨z.val,q⟩

private theorem raw_gridOfRaw (raw : Raw c.n Role) (bounded : ∀ p, c.H ≤ p.z → raw p = .empty) :
    Grid.raw .empty (gridOfRaw c raw) = raw := by
  funext p
  by_cases fit : p.z < c.H
  · exact dite_eq_left fit
  · exact (dite_eq_right fit).trans (bounded p (Nat.le_of_not_gt fit)).symm

private def cutMask (x : Skeleton c) (side : Side) : Raw c.n Role :=
  fun p => if side.keeps p.q then Grid.raw .empty x p else .empty

private def cutFeed (x : Skeleton c) (side : Side) : Raw c.n Role :=
  removeBroken (cutMask x side) (fusionGroups (Grid.raw .empty x) c.H)

private theorem cutFeed_raw (x : Skeleton c) (side : Side) :
    Grid.raw .empty (gridOfRaw c (cutFeed x side)) = cutFeed x side := by
  apply raw_gridOfRaw
  intro p high
  have blank : cutMask x side p = .empty := by
    simp [cutMask,Grid.raw,Nat.not_lt_of_ge high]
  exact (removeBroken_eq_or_empty _ _ _).elim (·.trans blank) id

private theorem cut_eq_F_feed (x : Skeleton c) (side : Side) :
    cut spatial x side = spatialF (gridOfRaw c (cutFeed x side)) := by
  change collapse c .empty id (cutMask x side) c.H (fusionGroups (Grid.raw .empty x) c.H) = _
  rw [collapse_spatial_prepared,spatialF,cutFeed_raw]
  rfl

private theorem pinFeed_raw (x : Skeleton c) :
    Grid.raw .empty (gridOfRaw c (pinInput spatial x)) = pinInput spatial x := by
  apply raw_gridOfRaw
  intro p high
  obtain ⟨row,q⟩ := p
  cases row with
  | zero => exact (Nat.not_le_of_gt c.heightPositive high).elim
  | succ row =>
    have tooHigh : ¬ row < c.H - 1 := by change c.H ≤ row + 1 at high; omega
    simp [pinInput,spatial,tooHigh]

private theorem pin_eq_F_feed (x : Skeleton c) : pin spatial x = spatialF (gridOfRaw c (pinInput spatial x)) := by
  change collapse c .empty id (pinInput spatial x) c.H = _
  rw [spatialF,pinFeed_raw]

private theorem pinFeed_foot (x : Skeleton c) (q : Fin c.n)
    (crystal : pinInput spatial x ⟨1,q⟩ = .C) : pinInput spatial x ⟨0,q⟩ ≠ .empty := by
  let raw := Grid.raw Role.empty x
  change (if 0 < c.H - 1 && !(pinBroken c raw).any (·.contains ⟨0,q⟩) then raw ⟨0,q⟩ else .empty) = .C at crystal
  change (if raw ⟨0,q⟩ != .empty then Role.P else .empty) ≠ .empty
  split at crystal
  · simp [crystal]
  · exact Role.noConfusion crystal

private theorem cutFeed_foot (x : Skeleton c) (rules : A x) (side : Side) (q : Fin c.n)
    (fit : 1 < c.H) (crystal : cutFeed x side ⟨1,q⟩ = .C) : cutFeed x side ⟨0,q⟩ ≠ .empty := by
  let raw := Grid.raw Role.empty x
  let mask := cutMask x side
  let fusion := fusionGroups raw c.H
  let broken := fusion.filter fun g => g.any (fun p => mask p == .empty)
  have oldMask : mask ⟨1,q⟩ = .C := by
    have same := (removeBroken_eq_or_empty mask fusion ⟨1,q⟩).resolve_right (fun h => Role.noConfusion (crystal.symm.trans h))
    exact same.symm.trans crystal
  have keeps : side.keeps q = true := by
    cases kept : side.keeps q
    · simp [mask,cutMask,kept] at oldMask
    · rfl
  have old : raw ⟨1,q⟩ = .C := by simpa [mask,cutMask,keeps] using oldMask
  have occupied : raw ⟨0,q⟩ ≠ .empty := by
    intro gap
    obtain ⟨z,low,ordinary,_⟩ := ((admissible_iff_column_rules x).mp rules).2.2.1 1 fit q old (by decide) gap
    have zero : z = 0 := by omega
    subst z
    exact Role.noConfusion (gap.symm.trans ordinary)
  intro blank
  change (if broken.any (·.contains ⟨0,q⟩) then Role.empty else mask ⟨0,q⟩) = .empty at blank
  split at blank
  · rename_i removed
    obtain ⟨g,hg,member⟩ := List.any_eq_true.mp removed
    have fusedGroup : g ∈ fusionGroups raw c.H := (List.mem_filter.mp hg).1
    have bottom : (⟨0,q⟩ : Site c.n) ∈ g := by simpa using member
    have before := fusionGroups_sites_crystal raw c.H fusedGroup bottom
    have bond : fused raw ⟨1,q⟩ ⟨0,q⟩ = true := by simp [fused,connected,old,before]
    have above := fusionGroups_closed_at_edge raw c.H fusedGroup bottom fit bond
    have erased : broken.any (·.contains ⟨1,q⟩) = true :=
      List.any_eq_true.mpr ⟨g,hg,by simpa using above⟩
    change (if broken.any (·.contains ⟨1,q⟩) then Role.empty else mask ⟨1,q⟩) = .C at crystal
    rw [ite_eq_left erased] at crystal
    exact Role.noConfusion crystal
  · exact occupied (by simpa [mask,cutMask,keeps] using blank)

private theorem adjacent_of_two_columns {n : Nat} (two : n = 2) (q r : Fin n) (different : q ≠ r) :
    ringAdjacent q r = true := by
  subst n
  exact (show ∀ q r : Fin 2, q ≠ r → ringAdjacent q r = true by decide) q r different

/-- With two columns, the crossing of any closed support family gives two
    non-pin cells at the same height in different groups. -/
private theorem twoColumns_noTrap (x : Skeleton c) (two : c.n = 2) : NoSuspendedPinFreeCycle x := by
  let raw := Grid.raw Role.empty x
  change NoSupportTrap (adhesionGroups raw c.H) (fun g => touchesGround g || touchesPin raw g)
  intro trap nonempty maximal next
  apply Classical.byContradiction
  intro none
  obtain ⟨g,hg,h,hh,different,p,hp,q,lower,_,_,crystal,_⟩ :=
    cycle_crosses_support_layer raw c.H trap nonempty maximal next
  let a : Site c.n := ⟨p.z,q⟩
  have aLive := adhesionGroups_occupied raw c.H (maximal g hg) lower
  have pLive := adhesionGroups_occupied raw c.H (maximal h hh) hp
  have pNotPin : raw p ≠ .P := fun pin => none ⟨h,hh,Bool.or_eq_true_iff.mpr (Or.inr
    (List.any_eq_true.mpr ⟨p,hp,beq_iff_eq.mpr pin⟩))⟩
  have distinctCol : q ≠ p.q := by
    intro same
    have ap : a = p := by cases p; exact congrArg (Site.mk _) same
    exact different (adhesionGroups_eq_of_shared raw c.H (maximal g hg) (maximal h hh) lower (ap.symm ▸ hp))
  have neighbor := adjacent_of_two_columns two q p.q distinctCol
  have bond : connected raw a p = true := by
    have read : raw a = .C := crystal
    have present := ((occupied_iff _ _ _).mp pLive).2
    simp [connected,a,read,present,pNotPin,neighbor]
  have joined := adhesionGroups_closed raw c.H (maximal h hh) hp
    (.step aLive bond (.seed pLive (by simp)))
  exact different (adhesionGroups_eq_of_shared raw c.H (maximal g hg) (maximal h hh) lower joined)

/-- Above the ground, contacts between unreached fixed groups at height at most
    three all go from row two to row one. Two such contacts force a row-one
    crystal, which supplies a route to a fixed ground cell. -/
private theorem lowHeight_settlement_K (x : Skeleton c) (small : c.H ≤ 3)
    (foot : ∀ q, 1 < c.H → Grid.raw .empty x ⟨1,q⟩ = .C → Grid.raw .empty x ⟨0,q⟩ ≠ .empty) :
    K (spatialF x) := by
  let raw := Grid.raw Role.empty x
  let groups := adhesionGroups raw c.H
  let fixed := stationaryGroups groups
  let reaches := Reaches fixed supportEdge touchesGround
  have notFloor {g : Group c.n} (hg : g ∈ fixed) (miss : ¬ reaches g) {p : Site c.n} (hp : p ∈ g) :
      0 < p.z := by
    apply Nat.pos_of_ne_zero
    intro zero
    exact miss (.seed hg (List.any_eq_true.mpr ⟨p,hp,beq_iff_eq.mpr zero⟩))
  have contact {g : Group c.n} (hg : g ∈ fixed) (miss : ¬ reaches g) :
      ∃ h ∈ fixed, ¬ reaches h ∧ ∃ q : Fin c.n, (⟨2,q⟩ : Site c.n) ∈ g ∧ (⟨1,q⟩ : Site c.n) ∈ h := by
    rcases stationaryGroups_supported groups hg with floor | ⟨h,hh,apart,edge⟩
    · exact (miss (.seed hg floor)).elim
    have no : ¬ reaches h := fun path => miss (.step hg (Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr apart,edge⟩) path)
    obtain ⟨a,ha,link⟩ := List.any_eq_true.mp edge
    obtain ⟨b,hb,step⟩ := List.any_eq_true.mp link
    have aBound := ((occupied_iff _ _ _).mp (adhesionGroups_occupied raw c.H (stationaryGroups_subset groups hg) ha)).1
    have bPos := notFloor hh no hb
    have row := beq_iff_eq.mp (Bool.and_eq_true_iff.mp step).2
    have col := beq_iff_eq.mp (Bool.and_eq_true_iff.mp step).1
    have rowA : a.z = 2 := by omega
    have rowB : b.z = 1 := by omega
    have atA : a = ⟨2,b.q⟩ := by cases a; rw [Site.mk.injEq]; exact ⟨rowA,col⟩
    have atB : b = ⟨1,b.q⟩ := by cases b; rw [Site.mk.injEq]; exact ⟨rowB,rfl⟩
    exact ⟨h,hh,no,b.q,atA ▸ ha,atB ▸ hb⟩
  have paths : ∀ g ∈ fixed, reaches g := by
    intro g hg
    apply Classical.byContradiction
    intro miss
    obtain ⟨h,hh,no,u,_,hu⟩ := contact hg miss
    obtain ⟨j,hj,_,v,hv,_⟩ := contact hh no
    have maximal := stationaryGroups_subset groups hh
    obtain ⟨q,atOne,_,crystal,_⟩ := adhesionGroup_crosses_level raw c.H 1 maximal hu hv (Nat.le_refl 1) (by decide : 1 < 2)
    have fit : 1 < c.H := ((occupied_iff _ _ _).mp (adhesionGroups_occupied raw c.H maximal atOne)).1
    have base : (⟨0,q⟩ : Site c.n) ∈ occupied raw c.H := (occupied_iff _ _ _).mpr ⟨c.heightPositive,foot q fit crystal⟩
    obtain ⟨b,hb,hq⟩ := adhesionGroups_cover raw c.H base
    have ground : touchesGround b = true := List.any_eq_true.mpr ⟨_,hq,rfl⟩
    have fixedB := stationaryGroups_ground groups hb ground
    have apart : h ≠ b := fun eq => (Nat.lt_irrefl 0) (notFloor hh no (eq.symm ▸ hq))
    have edge : supportEdge h b = true := Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr apart,
      List.any_eq_true.mpr ⟨_,atOne,List.any_eq_true.mpr ⟨_,hq,by simp⟩⟩⟩
    exact no (.step hh edge (.seed fixedB ground))
  apply grounded_controllable
  apply grounded_of_walks
  intro p hp
  have liftPath (g : Group c.n) (path : reaches g) :
      Reaches fixed supportEdge (fun h => h.any (supportSeed raw false)) g := by
    induction path with
    | seed h seed => exact .seed h (by simpa [group_support_seed] using seed)
    | step h edge _ ih => exact .step h edge ih
  have walk := spatialF_walk_of_fixed_paths x false (fun g hg => liftPath g (paths g hg)) hp
  have seed : supportSeed (Grid.raw .empty (spatialF x)) false = (fun a => a.z == 0) := by
    funext a
    simp [supportSeed]
  rwa [seed] at walk

private theorem narrowCut_K (x : Skeleton c) (side : Side) (geometry : c.n = 2 ∨ c.H ≤ 3)
    (good : A x) : K (cut spatial x side) := by
  rw [cut_eq_F_feed]
  rcases geometry with two | small
  · exact (settlement_stable_of_no_cycle _ (twoColumns_noTrap _ two)).1
  · apply lowHeight_settlement_K _ small
    rw [cutFeed_raw]
    exact fun q fit crystal => cutFeed_foot x good side q fit crystal

private theorem narrowPin_K (x : Skeleton c) (geometry : c.n = 2 ∨ c.H ≤ 3) : K (pin spatial x) := by
  rw [pin_eq_F_feed]
  rcases geometry with two | small
  · exact (settlement_stable_of_no_cycle _ (twoColumns_noTrap _ two)).1
  · apply lowHeight_settlement_K _ small
    rw [pinFeed_raw]
    exact fun q _ crystal => pinFeed_foot x q crystal

private theorem mergeCut_K (left right : Skeleton c) (kf : K (cut spatial left .front)) (kb : K (cut spatial right .back)) :
    K (mergeHalves (cut spatial left .front) (cut spatial right .back)) := by
  let a := cut spatial left .front
  let b := cut spatial right .back
  let x := mergeHalves a b
  let after := Grid.raw Role.empty x
  let part (q : Fin c.n) := if Side.front.keeps q then a else b
  have controls (q : Fin c.n) : K (part q) := by
    cases side : Side.front.keeps q
    · simpa [part,side,b] using kb
    · simpa [part,side,a] using kf
  have value (p : Site c.n) : after p = Grid.raw .empty (part p.q) p := by
    cases keep : Side.front.keeps p.q <;> simp [after,x,Grid.raw,mergeHalves,part,keep]
  have stays (q : Fin c.n) (p : Site c.n) (live : p ∈ occupied (Grid.raw .empty (part q)) c.H) :
      p ∈ occupied after c.H ∧ after p = Grid.raw .empty (part q) p := by
    obtain ⟨fit,present⟩ := (occupied_iff _ _ _).mp live
    have cell : part q ⟨p.z,fit⟩ p.q ≠ .empty := fun h => present ((dite_eq_left fit).trans h)
    have agree : part p.q = part q := by
      cases src : Side.front.keeps p.q <;> cases dst : Side.front.keeps q
      · simp [part,src,dst]
      · exact (cell (by simpa [part,dst,a] using cut_spatial_confined left .front ⟨p.z,fit⟩ p.q src)).elim
      · have keep : p.q.val < c.n / 2 := of_decide_eq_true src
        have off : Side.back.keeps p.q = false := by simp [Side.keeps,Nat.not_le_of_gt keep]
        exact (cell (by simpa [part,dst,b] using cut_spatial_confined right .back ⟨p.z,fit⟩ p.q off)).elim
      · simp [part,src,dst]
    have same := (value p).trans (congrArg (fun y => Grid.raw .empty y p) agree)
    exact ⟨(occupied_iff _ _ _).mpr ⟨fit,same.symm ▸ present⟩,same⟩
  have inPart (p : Site c.n) (h : p ∈ occupied after c.H) : p ∈ occupied (Grid.raw .empty (part p.q)) c.H := by
    obtain ⟨fit,live⟩ := (occupied_iff _ _ _).mp h
    exact (occupied_iff _ _ _).mpr ⟨fit,value p ▸ live⟩
  apply controllable_of_walks x
  · apply List.all_eq_true.mpr
    intro p live
    have supported := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (controls p.q)).1 p (inPart p live)
    let lower := {p with z := p.z-1}
    change (after p != .P || p.z == 0 || after lower != .empty) = true
    have under : after lower = Grid.raw .empty (part p.q) lower := value lower
    rw [value p,under]
    exact supported
  · intro p live
    exact controllable_walk_in (part p.q) (controls p.q) after c.H (stays p.q) (inPart p live)

private theorem narrow_closure_K (geometry : c.n = 2 ∨ c.H ≤ 3) (x : Skeleton c) (made : SpatialMake x) : K x := by
  induction made with
  | @base x feed =>
    apply grounded_controllable
    apply crystal_free_make_grounded _ (.base feed)
    intro z q crystal
    rcases feed.2 z q with blank | ground
    · exact Role.noConfusion (crystal.symm.trans blank)
    · exact Role.noConfusion (crystal.symm.trans ground.2)
  | @unary x op previous _ ih =>
    cases op with
    | rotate k => exact controllable_rotate x k ih
    | paint _ => exact ih
    | cut side => exact narrowCut_K x side geometry (spatialMake_implies_A x previous)
    | pin => exact narrowPin_K x geometry
    | crystallize color => exact grounded_controllable _ (crystallize_grounded x color)
  | @binary left right op a b _ ih _ =>
    cases op with
    | stack => exact stack_preserves_K left right ih
    | swap side =>
      have la (s : Side) := narrowCut_K left s geometry (spatialMake_implies_A left a)
      have lb (s : Side) := narrowCut_K right s geometry (spatialMake_implies_A right b)
      cases side
      · exact mergeCut_K left right (la .front) (lb .back)
      · exact mergeCut_K right left (lb .front) (la .back)

/-- Rule A suffices for stability of half-cuts through height four. -/
theorem general_four_layer_cut_stable (small : c.H ≤ 4) (x : Skeleton c) (rules : A x) (side : Side) :
    Stable (cut spatial x side) := by
  by_cases four : c.H = 4
  · exact controllable_stable _ (four_cut_K_of_height x four rules side)
  · exact controllable_stable _ (narrowCut_K x side (Or.inr (by omega)) rules)

/-- Theory V, Theorem 1.1(1). For positive even width, either bound gives K closure. -/
theorem general_closure_K_of_le_four (even : c.n % 2 = 0) (small : c.n ≤ 4 ∨ c.H ≤ 4)
    (x : Skeleton c) (made : SpatialMake x) : K x := by
  rcases small with width | height
  · have positive := c.widthPositive
    have widths : c.n = 2 ∨ c.n = 4 := by omega
    exact widths.elim (fun two => narrow_closure_K (Or.inl two) x made) (fun four => four_closure_K four x made)
  · by_cases four : c.H = 4
    · exact four_layer_closure_K four x made
    · exact narrow_closure_K (Or.inr (by omega)) x made

private abbrev cutCounterConfig : Config := ⟨12,5,by decide,by decide⟩

/- The front half of the input, from top to bottom. The only back-half cell
   is ordinary at (0,7).

   z    q0 q1 q2 q3 q4 q5
   4     .  N  .  N  N  C
   3     C  .  N  N  .  C
   2     C  N  N  N  N  C
   1     .  .  .  .  .  .
   0     N  .  .  .  .  N

   The ordinary cell at (4,1) falls to (3,1) and joins the two fixed groups.
   The joined group has no stop in row 1. -/
private def cutCounterInput : Skeleton cutCounterConfig := fun z q =>
  match z.val, q.val with
  | 0, 0 | 0, 5 | 0, 7 => .N
  | 2, 0 | 2, 5 | 3, 0 | 3, 5 | 4, 5 => .C
  | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 3, 2 | 3, 3 | 4, 1 | 4, 3 | 4, 4 => .N
  | _, _ => .empty

private def cutCounterOutput : Skeleton cutCounterConfig := fun z q =>
  if 6 ≤ q.val ∨ (z = 4 ∧ q = 1) then .empty
  else if z = 3 ∧ q = 1 then .N
  else cutCounterInput z q

private theorem cutCounter_output : cut spatial cutCounterInput .front = cutCounterOutput := by
  have cells : ∀ (z : Fin 5) (q : Fin 12), cut spatial cutCounterInput .front z q = cutCounterOutput z q := by
    decide +kernel
  exact funext fun z => funext fun q => cells z q

/-- The five-layer statement with rule A alone is false. The input has an
    unsupported single-layer group, excluded by the paper's manufacturing premise. -/
theorem general_five_layer_cut_stable_counterexample :
    ∃ c : Config, c.n % 2 = 0 ∧ c.H = 5 ∧ ∃ x : Skeleton c, A x ∧ ¬ Stable (cut spatial x .front) := by
  refine ⟨cutCounterConfig,rfl,rfl,cutCounterInput,?_,?_⟩
  · change ∀ q : Fin 12, admissible ((List.finRange 5).map fun z => cutCounterInput z q) = true
    decide +kernel
  · rw [cutCounter_output]
    intro stable
    have crystal : cutCounterOutput 2 0 = .C := rfl
    have fallen : spatialF cutCounterOutput 2 0 ≠ .C := by decide +kernel
    exact fallen ((congrFun (congrFun stable 2) 0).trans crystal)

/-- The universal formulation using only rule A fails even with even width and height at least two. -/
theorem not_general_five_layer_cut_stable_of_A :
    ¬ (∀ (cfg : Config), cfg.n % 2 = 0 → 2 ≤ cfg.H → cfg.H ≤ 5 →
      ∀ (x : Skeleton cfg), A x → ∀ side, Stable (cut spatial x side)) := by
  intro claimed
  obtain ⟨cfg,even,height,x,rules,unstable⟩ := general_five_layer_cut_stable_counterexample
  exact unstable (claimed cfg even (by omega) (by omega) x rules .front)

end TMAM
