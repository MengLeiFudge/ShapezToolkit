import TMAM.TailNormal

/-! # 四层配置的支撑闭包 -/

namespace TMAM

variable {c : Config} {n : Nat}

/-- 低层组沿支撑边到达地面。与 `SixFourClosure` 中的同名结论一致，并对任意配置成立。 -/
private theorem low_group_reaches_ground (x : Skeleton c)
    (foot : ∀ q, (Grid.raw .empty x) ⟨1, q⟩ = .C → (Grid.raw .empty x) ⟨0, q⟩ ≠ .empty)
    {g : Group c.n} (fixed : g ∈ stationaryGroups (adhesionGroups (Grid.raw .empty x) c.H))
    {p : Site c.n} (member : p ∈ g) (low : p.z ≤ 1) :
    Reaches (adhesionGroups (Grid.raw .empty x) c.H) supportEdge touchesGround g := by
  let raw := Grid.raw Role.empty x
  let groups := adhesionGroups raw c.H
  have belongs : g ∈ groups := stationaryGroups_subset groups fixed
  by_cases ground : touchesGround g = true
  · exact .seed belongs ground
  have noGround (a : Site c.n) (ha : a ∈ g) : 0 < a.z := by
    apply Nat.pos_of_ne_zero
    intro zero
    exact ground (List.any_eq_true.mpr ⟨a, ha, by simp [zero]⟩)
  have fromFoot (a b : Site c.n) (ha : a ∈ g)
      (foot : b ∈ occupied raw c.H) (under : b.z = 0)
      (col : a.q = b.q) (above : a.z = b.z + 1) :
      Reaches groups supportEdge touchesGround g := by
    obtain ⟨h, hh, hb⟩ := adhesionGroups_cover raw c.H foot
    have apart : g ≠ h := by
      intro same
      exact (Nat.ne_of_gt (noGround b (same.symm ▸ hb))) under
    exact .step belongs (by
      rw [supportEdge, Bool.and_eq_true_iff]
      exact ⟨bne_iff_ne.mpr apart, List.any_eq_true.mpr ⟨a, ha,
        List.any_eq_true.mpr ⟨b, hb, by simp [col, above]⟩⟩⟩)
      (.seed hh (List.any_eq_true.mpr ⟨b, hb, by simp [under]⟩))
  by_cases tall : ∃ b ∈ g, 1 < b.z
  · obtain ⟨b, hb, high⟩ := tall
    obtain ⟨q, here, _, crystal, _⟩ := adhesionGroup_crosses_level raw c.H 1 belongs member hb low high
    have lives := foot q crystal
    exact fromFoot ⟨1, q⟩ ⟨0, q⟩ here ((occupied_iff _ _ _).mpr ⟨c.heightPositive, lives⟩) rfl rfl rfl
  · rcases stationaryGroups_supported groups fixed with grounded | ⟨h, hh, _, support⟩
    · exact False.elim (ground grounded)
    · obtain ⟨a, ha, contact⟩ := List.any_eq_true.mp support
      obtain ⟨b, hb, edge⟩ := List.any_eq_true.mp contact
      have eq := Bool.and_eq_true_iff.mp edge
      have one : a.z = 1 := by
        have pos := noGround a ha
        have le : a.z ≤ 1 := Nat.le_of_not_gt (fun h => tall ⟨a, ha, h⟩)
        omega
      have under := beq_iff_eq.mp eq.2
      exact fromFoot a b ha (adhesionGroups_occupied raw c.H (stationaryGroups_subset groups hh) hb)
        (by omega) (beq_iff_eq.mp eq.1) under

/-- 四层时组间唯一的支撑接触跨过第三、第二行。 -/
private theorem high_contact (g h : Group n) (edge : supportEdge g h = true)
    (highG : ∀ p ∈ g, 2 ≤ p.z ∧ p.z < 4) (highH : ∀ p ∈ h, 2 ≤ p.z ∧ p.z < 4) :
    ∃ q : Fin n, (⟨3, q⟩ : Site n) ∈ g ∧ (⟨2, q⟩ : Site n) ∈ h := by
  obtain ⟨a, ha, contact⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp edge).2
  obtain ⟨b, hb, link⟩ := List.any_eq_true.mp contact
  obtain ⟨col, row⟩ := Bool.and_eq_true_iff.mp link
  have ah := highG a ha
  have bh := highH b hb
  have step := beq_iff_eq.mp row
  have qa := beq_iff_eq.mp col
  have az : a.z = 3 := by omega
  have bz : b.z = 2 := by omega
  have aeq : a = ⟨3, a.q⟩ := by cases a; exact congrArg (fun z => Site.mk z _) az
  have beq : b = ⟨2, a.q⟩ := by
    cases b
    rw [Site.mk.injEq]
    exact ⟨bz, qa.symm⟩
  exact ⟨a.q, aeq ▸ ha, beq ▸ hb⟩

/-- A strictly descending rank for support contacts between groups confined to rows 2 and 3. -/
def HighSupportRank (raw : Raw n Role) (height : Nat) : Prop :=
  ∃ rank : Group n → Nat, ∀ g h,
    g ∈ adhesionGroups raw height → h ∈ adhesionGroups raw height →
    (∀ p ∈ g, 2 ≤ p.z) → (∀ p ∈ h, 2 ≤ p.z) → supportEdge g h = true → rank h < rank g

private theorem settle_four_grounded (x : Skeleton c) (four : c.H = 4)
    (foot : ∀ q, Grid.raw .empty x ⟨1, q⟩ = .C → Grid.raw .empty x ⟨0, q⟩ ≠ .empty)
    (geometry : (∀ q, Grid.raw .empty x ⟨2, q⟩ = .C →
      Grid.raw .empty x ⟨1, q⟩ ≠ .empty ∧ Grid.raw .empty x ⟨0, q⟩ ≠ .empty) ∨
      HighSupportRank (Grid.raw .empty x) c.H) :
    G (spatialF x) := by
  let raw := Grid.raw Role.empty x
  let groups := adhesionGroups raw c.H
  let fixed := stationaryGroups groups
  have group (g : Group c.n) (hg : g ∈ fixed) : g ∈ groups := stationaryGroups_subset groups hg
  have occ {g : Group c.n} (hg : g ∈ fixed) {p : Site c.n} (hp : p ∈ g) : p ∈ occupied raw c.H :=
    adhesionGroups_occupied raw c.H (group g hg) hp
  let Reached (g : Group c.n) := Reaches groups supportEdge touchesGround g
  have high {g : Group c.n} (hg : g ∈ fixed) (miss : ¬ Reached g) (p : Site c.n) (hp : p ∈ g) :
      2 ≤ p.z ∧ p.z < c.H := ⟨Nat.le_of_not_gt (fun h => miss
        (low_group_reaches_ground x foot hg hp (by omega))), ((occupied_iff _ _ _).mp (occ hg hp)).1⟩
  have next {g : Group c.n} (hg : g ∈ fixed) (miss : ¬ Reached g) :
      ∃ h ∈ fixed, ¬ Reached h ∧ supportEdge g h = true := by
    rcases stationaryGroups_supported groups hg with ground | ⟨h, hh, ne, link⟩
    · exact (miss (.seed (group g hg) ground)).elim
    · have edge : supportEdge g h = true := by simp [supportEdge, ne, link]
      exact ⟨h, hh, fun reached => miss (.step (group g hg) edge reached), edge⟩
  have sameOfFoot {g : Group c.n} (hg : g ∈ fixed) (miss : ¬ Reached g)
      (q : Fin c.n) (top : (⟨2, q⟩ : Site c.n) ∈ g)
      (live : raw ⟨1, q⟩ ≠ .empty ∧ raw ⟨0, q⟩ ≠ .empty) : False := by
    obtain ⟨h0, hh0, hp0⟩ := adhesionGroups_cover raw c.H ((occupied_iff _ _ _).mpr
      ⟨by change 0 < c.H; omega, live.2⟩ : (⟨0, q⟩ : Site c.n) ∈ occupied raw c.H)
    have f0 : (⟨0, q⟩ : Site c.n) ∈ fixed.flatten := List.mem_flatten.mpr
      ⟨h0, stationaryGroups_ground groups hh0 (List.any_eq_true.mpr ⟨_, hp0, rfl⟩), hp0⟩
    have f1 := stationary_cell_above raw c.H 0 q f0 ((occupied_iff _ _ _).mpr
      ⟨by change 1 < c.H; omega, live.1⟩)
    obtain ⟨h, hh, hp⟩ := List.mem_flatten.mp f1
    have ne : g ≠ h := by
      intro eq
      have impossible := (high hg miss ⟨1, q⟩ (eq.symm ▸ hp)).1
      exact Nat.not_succ_le_self 1 impossible
    have edge : supportEdge g h = true := Bool.and_eq_true_iff.mpr
      ⟨bne_iff_ne.mpr ne, List.any_eq_true.mpr ⟨_, top, List.any_eq_true.mpr ⟨_, hp, by simp⟩⟩⟩
    exact miss (.step (group g hg) edge (low_group_reaches_ground x foot hh hp (by change 1 ≤ 1; decide)))
  have routes : ∀ g ∈ fixed, Reached g := by
    intro g hg
    apply Classical.byContradiction
    intro miss
    have twoRows {group : Group c.n} (fixed : group ∈ fixed) (unreached : ¬ Reached group) :
        ∀ p ∈ group, 2 ≤ p.z ∧ p.z < 4 := by simpa only [four] using high fixed unreached
    rcases geometry with packed | ⟨rank,decreases⟩
    · obtain ⟨a, ha, ma, ga⟩ := next hg miss
      obtain ⟨b, hb, mb, ab⟩ := next ha ma
      obtain ⟨_, ak, _⟩ := high_contact a b ab (twoRows ha ma) (twoRows hb mb)
      obtain ⟨_, _, aj⟩ := high_contact g a ga (twoRows hg miss) (twoRows ha ma)
      obtain ⟨q, q2, _, qC, _⟩ := adhesionGroup_crosses_level raw c.H 2 (group a ha) aj ak
        (by simp) (by simp)
      exact sameOfFoot ha ma q q2 (packed q qC)
    · have excludes (r : Nat) : ∀ h ∈ fixed, ¬ Reached h → rank h = r → False := by
        induction r using Nat.strongRecOn with
        | ind r ih =>
          intro h hh bad eq
          obtain ⟨u,hu,no,path⟩ := next hh bad
          have drop := decreases h u (group h hh) (group u hu)
            (fun p hp => (high hh bad p hp).1) (fun p hp => (high hu no p hp).1) path
          exact ih (rank u) (eq ▸ drop) u hu no rfl
      exact excludes (rank g) g hg miss rfl
  apply grounded_of_walks
  intro p hp
  have path := spatialF_walk_of_fixed_paths x false (fun g hg => by
    have route := routes g hg
    clear hg
    induction route with
    | seed inside seed => exact .seed (stationaryGroups_ground groups inside seed) (by simpa [group_support_seed] using seed)
    | @step a b inside edge before ih =>
      exact .step (supportReach_ground_stationary groups ((reach_iff _ _ _ _).mpr (.step inside edge before))) edge ih) hp
  have seeds : supportSeed (Grid.raw .empty (spatialF x)) false = (fun a => a.z == 0) := by
    funext a
    simp [supportSeed]
  rwa [seeds] at path

private theorem rowOne_crystal_foot (x : Skeleton c) (four : c.H = 4) (good : A x) (q : Fin c.n)
    (crystal : Grid.raw .empty x ⟨1, q⟩ = .C) : Grid.raw .empty x ⟨0, q⟩ ≠ .empty := by
  intro blank
  obtain ⟨t, ht, material, _⟩ := ((admissible_iff_column_rules x).mp good).2.2.1
    1 (by omega) q crystal (by decide) blank
  have zero : t = 0 := by omega
  subst t
  rw [blank] at material
  cases material

private theorem raw_padded (raw : Raw c.n Role) (bounded : ∀ p, c.H ≤ p.z → raw p = .empty) :
    Grid.raw .empty (fun z q => raw ⟨z.val, q⟩ : Skeleton c) = raw := by
  funext p
  rcases p with ⟨z, q⟩
  by_cases hz : z < c.H
  · exact dite_eq_left hz
  · exact (dite_eq_right hz).trans (bounded _ (Nat.le_of_not_gt hz)).symm

private theorem lower_site_kept (raw : Raw n Role) (height : Nat) (one : 1 < height)
    (broken : List (Group n)) (subset : ∀ g ∈ broken, g ∈ fusionGroups raw height) (q : Fin n)
    (crystal : raw ⟨1, q⟩ = .C) (kept : (broken.any (·.contains ⟨1, q⟩)) = false) :
    (broken.any (·.contains ⟨0, q⟩)) = false := by
  cases claim : broken.any (·.contains ⟨0, q⟩)
  · rfl
  · obtain ⟨g, hg, hp⟩ := List.any_eq_true.mp claim
    have below : (⟨0, q⟩ : Site n) ∈ g := by simpa using hp
    have old := fusionGroups_sites_crystal raw height (subset g hg) below
    have edge : fused raw ⟨1, q⟩ ⟨0, q⟩ = true := by simp [fused, connected, crystal, old]
    have above := fusionGroups_closed_at_edge raw height (subset g hg) below one edge
    have gone := List.any_eq_true.mpr ⟨g, hg, (show g.contains (⟨1, q⟩ : Site n) = true from by simpa using above)⟩
    rw [kept] at gone
    cases gone

/-- 顶针输出在任意宽度的四层配置中属于支撑类 K。 -/
theorem four_pin_K_of_height (x : Skeleton c) (four : c.H = 4) (good : A x) : K (pin spatial x) := by
  let raw := Grid.raw Role.empty x
  let broken := pinBroken c raw
  let input := pinInput spatial x
  let y : Skeleton c := fun z q => input ⟨z.val, q⟩
  have padded : Grid.raw .empty y = input := raw_padded input (fun ⟨z,q⟩ high => by
    cases z with
    | zero => change c.H ≤ 0 at high; omega
    | succ z =>
      have cap : ¬ z < c.H - 1 := by change c.H ≤ z + 1 at high; omega
      simp [input, pinInput, spatial, cap])
  have asF : pin spatial x = spatialF y := by
    change collapse c .empty id input c.H = spatialF y
    rw [spatialF, padded]
  have floor (q : Fin c.n) (present : raw ⟨0, q⟩ ≠ .empty) : input ⟨0, q⟩ ≠ .empty := by
    change (if raw ⟨0, q⟩ != .empty then Role.P else .empty) ≠ .empty
    simp [present]
  have atLift (z : Nat) (q : Fin c.n) (small : z < c.H - 1) :
      input ⟨z+1,q⟩ = (if broken.any (·.contains ⟨z,q⟩) then .empty else raw ⟨z,q⟩) := by
    change (if z < c.H - 1 && !(broken.any (·.contains ⟨z, q⟩)) then raw ⟨z, q⟩ else .empty) = _
    cases hit : broken.any (·.contains ⟨z,q⟩) <;> simp only [small, decide_true, Bool.not_true,
      Bool.not_false, Bool.true_and, Bool.false_eq_true, ite_true, ite_false]
  rw [asF]
  apply grounded_controllable
  apply settle_four_grounded y four
  · rw [padded]
    intro q crystal
    apply floor
    intro blank
    rw [atLift 0 q (by omega), blank] at crystal
    split at crystal <;> cases crystal
  · left
    rw [padded]
    intro q crystal
    rw [atLift 1 q (by omega)] at crystal
    have kept : broken.any (·.contains ⟨1, q⟩) = false := by
      cases hit : broken.any (·.contains ⟨1, q⟩)
      · rfl
      · rw [ite_eq_left hit] at crystal
        cases crystal
    have old : raw ⟨1, q⟩ = .C := by simpa only [kept, Bool.false_eq_true, ite_false] using crystal
    have live := rowOne_crystal_foot x four good q old
    have bottomKept := lower_site_kept raw c.H (by omega) broken (fun g hg => (List.mem_filter.mp hg).1) q old kept
    refine ⟨?_, floor q live⟩
    rw [atLift 0 q (by omega), bottomKept]
    exact live

/-- Ranking the high support edges of the prepared half proves cut closure at height four. -/
theorem four_cut_K_of_high_rank (x : Skeleton c) (four : c.H = 4) (good : A x) (side : Side)
    (ranked : HighSupportRank (removeBroken
      (fun p => if side.keeps p.q then Grid.raw .empty x p else .empty)
      (fusionGroups (Grid.raw .empty x) c.H)) c.H) : K (cut spatial x side) := by
  let raw := Grid.raw Role.empty x
  let mask : Raw c.n Role := fun p => if side.keeps p.q then raw p else .empty
  let broken := (fusionGroups raw c.H).filter fun g => g.any fun p => mask p == .empty
  let live := removeBroken mask (fusionGroups raw c.H)
  let y : Skeleton c := fun z q => live ⟨z.val,q⟩
  have padded : Grid.raw .empty y = live := raw_padded live (fun p high => by
    have gone : mask p = .empty := by simp [mask, raw, Grid.raw, Nat.not_lt_of_ge high]
    exact (removeBroken_eq_or_empty _ _ _).elim (·.trans gone) id)
  have asF : cut spatial x side = spatialF y := by
    change collapse c .empty id mask c.H (fusionGroups raw c.H) = spatialF y
    rw [collapse_spatial_prepared, spatialF, padded]
  rw [asF]
  apply grounded_controllable
  apply settle_four_grounded y four
  · rw [padded]
    intro q crystal
    have atRow (z : Nat) : live ⟨z,q⟩ = (if broken.any (·.contains ⟨z,q⟩) then .empty else mask ⟨z,q⟩) := rfl
    have topKept : broken.any (·.contains ⟨1,q⟩) = false := by
      cases hit : broken.any (·.contains ⟨1,q⟩)
      · rfl
      · rw [atRow, ite_eq_left hit] at crystal
        cases crystal
    rw [atRow, ite_eq_right (by rw [topKept]; decide)] at crystal
    have column : side.keeps q = true := by
      cases eq : side.keeps q
      · simp [mask, eq] at crystal
      · rfl
    have before : raw ⟨1,q⟩ = .C := by simpa [mask, column] using crystal
    have bottomKept := lower_site_kept raw c.H (by omega) broken (fun g hg => (List.mem_filter.mp hg).1) q before topKept
    rw [atRow, ite_eq_right (by rw [bottomKept]; decide)]
    simpa [mask, column] using rowOne_crystal_foot x four good q before
  · right
    rw [padded]
    exact ranked

private def rowLink (raw : Raw n Role) (row j : Nat) : Prop :=
  ∃ a b : Fin n, a.val = j ∧ b.val = j+1 ∧ connected raw ⟨row,a⟩ ⟨row,b⟩ = true

-- In each overlap of two horizontal runs the vertical difference is constant.
-- A crystal bridge in that overlap forces the difference to vanish throughout it.
private inductive BridgeRun (raw : Raw n Role) : Nat → Prop
  | crystal (q : Fin n) (low : raw ⟨2,q⟩ = .C) (high : raw ⟨3,q⟩ = .C) : BridgeRun raw q.val
  | next {j : Nat} (low : rowLink raw 2 j) (high : rowLink raw 3 j) (old : BridgeRun raw j) : BridgeRun raw (j+1)
  | prev {j : Nat} (low : rowLink raw 2 j) (high : rowLink raw 3 j) (old : BridgeRun raw (j+1)) : BridgeRun raw j

private noncomputable def rowGap (raw : Raw n Role) (j : Nat) : Int :=
  if @decide (BridgeRun raw j) (Classical.propDecidable _) then 0 else 1

private theorem rowGap_of_run (raw : Raw n Role) (j : Nat) (bridge : BridgeRun raw j) : rowGap raw j = 0 := by
  classical
  unfold rowGap
  rw [decide_eq_true bridge]
  rfl

private theorem rowGap_of_no_run (raw : Raw n Role) (j : Nat) (bridge : ¬ BridgeRun raw j) : rowGap raw j = 1 := by
  classical
  unfold rowGap
  rw [decide_eq_false bridge]
  rfl

private theorem rowGap_same (raw : Raw n Role) (j : Nat) (low : rowLink raw 2 j) (high : rowLink raw 3 j) :
    rowGap raw (j+1) = rowGap raw j := by
  by_cases bridge : BridgeRun raw j
  · rw [rowGap_of_run raw j bridge, rowGap_of_run raw (j+1) (.next low high bridge)]
  · rw [rowGap_of_no_run raw j bridge, rowGap_of_no_run raw (j+1) (fun h => bridge (.prev low high h))]

private noncomputable def rowFloor (raw : Raw n Role) : Nat → Int
  | 0 => 0
  | j+1 => if @decide (rowLink raw 3 j) (Classical.propDecidable _) then
      rowFloor raw j + rowGap raw j - rowGap raw (j+1) else rowFloor raw j

private noncomputable def highSiteRank (raw : Raw n Role) (p : Site n) : Int :=
  rowFloor raw p.q.val + if p.z = 3 then rowGap raw p.q.val else 0

private theorem rowFloor_bound (raw : Raw n Role) (j : Nat) : -(j : Int) ≤ rowFloor raw j := by
  induction j with
  | zero => simp [rowFloor]
  | succ j ih =>
    have gapBounds (t : Nat) : 0 ≤ rowGap raw t ∧ rowGap raw t ≤ 1 := by
      unfold rowGap
      split <;> omega
    have a := gapBounds j
    have b := gapBounds (j+1)
    rw [rowFloor]
    split <;> omega

private theorem rowRank_link (raw : Raw n Role) (row : Nat) (a b : Fin n)
    (rowCases : row = 2 ∨ row = 3) (step : a.val+1 = b.val)
    (bond : connected raw ⟨row,a⟩ ⟨row,b⟩ = true) :
    highSiteRank raw ⟨row,a⟩ = highSiteRank raw ⟨row,b⟩ := by
  classical
  rcases rowCases with rfl | rfl
  · have low : rowLink raw 2 a.val := ⟨a,b,rfl,step.symm,bond⟩
    have eq : rowFloor raw (a.val+1) = rowFloor raw a.val := by
      by_cases high : rowLink raw 3 a.val
      · rw [rowFloor, decide_eq_true high, rowGap_same raw a.val low high]
        simp
      · rw [rowFloor, decide_eq_false high]; rfl
    simpa only [highSiteRank, show ¬(2 : Nat) = 3 by decide, ite_false, Int.add_zero, ← step] using eq.symm
  · have high : rowLink raw 3 a.val := ⟨a,b,rfl,step.symm,bond⟩
    simp only [highSiteRank, ite_true, ← step]
    rw [rowFloor, decide_eq_true high, ite_eq_left rfl]
    omega

private theorem edge_occupied (raw : Raw n Role) {height : Nat} {a b : Site n}
    (inHeight : a.z < height) (edge : connected raw a b = true) : a ∈ occupied raw height := by
  apply (occupied_iff _ _ _).mpr
  refine ⟨inHeight,?_⟩
  intro blank
  simp [connected, blank] at edge

private theorem group_across (raw : Raw n Role) {height : Nat} {g : Group n} {a b : Site n}
    (hg : g ∈ adhesionGroups raw height) (ha : a ∈ g) (bound : b.z < height)
    (edge : connected raw a b = true) : b ∈ g := by
  have reverse : connected raw b a = true := connected_symmetric raw a b ▸ edge
  exact adhesionGroups_closed raw height hg ha
    (.step (edge_occupied raw bound reverse) reverse (.seed (adhesionGroups_occupied raw height hg ha) (by simp)))

private theorem group_eq_of_bridgeRun (raw : Raw n Role) (g h : Group n)
    (hg : g ∈ adhesionGroups raw 4) (hh : h ∈ adhesionGroups raw 4)
    {j : Nat} (bridge : BridgeRun raw j) : ∀ q : Fin n, q.val = j →
    (⟨3,q⟩ : Site n) ∈ g → (⟨2,q⟩ : Site n) ∈ h → g = h := by
  induction bridge with
  | crystal q lo hi =>
    intro p pos top bot
    have same : p = q := Fin.ext pos
    subst p
    have edge : connected raw ⟨3,q⟩ ⟨2,q⟩ = true := by simp [connected, lo, hi]
    have inBoth := group_across raw hg top (by change 2 < 4; decide) edge
    exact adhesionGroups_eq_of_shared raw 4 hg hh inBoth bot
  | @next j lo hi _ ih =>
    intro q pos top bot
    obtain ⟨a,b,aj,bj,be⟩ := lo
    obtain ⟨u,v,uj,vj,te⟩ := hi
    have ua : u = a := Fin.ext (uj.trans aj.symm)
    have vq : v = q := Fin.ext (vj.trans pos.symm)
    have bq : b = q := Fin.ext (bj.trans pos.symm)
    subst u; subst v; subst b
    exact ih a aj
      (group_across raw hg top (by change 3 < 4; decide) (connected_symmetric raw _ _ ▸ te))
      (group_across raw hh bot (by change 2 < 4; decide) (connected_symmetric raw _ _ ▸ be))
  | @prev j lo hi _ ih =>
    intro q pos top bot
    obtain ⟨a,b,aj,bj,be⟩ := lo
    obtain ⟨u,v,uj,vj,te⟩ := hi
    have uq : u = q := Fin.ext (uj.trans pos.symm)
    have vb : v = b := Fin.ext (vj.trans bj.symm)
    have aq : a = q := Fin.ext (aj.trans pos.symm)
    subst u; subst v; subst a
    exact ih b bj (group_across raw hg top (by change 3 < 4; decide) te)
      (group_across raw hh bot (by change 2 < 4; decide) be)

private theorem linear_adjacent (side : Side) {a b : Fin n}
    (ka : side.keeps a = true) (kb : side.keeps b = true) (near : ringAdjacent a b = true) :
    a = b ∨ a.val+1 = b.val ∨ b.val+1 = a.val := by
  by_cases same : a = b
  · exact Or.inl same
  have nLarge : 2 ≤ n := by
    have ha := a.isLt
    have hb := b.isLt
    have diff : a.val ≠ b.val := fun eq => same (Fin.ext eq)
    omega
  have noWrap (p q : Fin n) (pKeep : side.keeps p = true) (qKeep : side.keeps q = true)
      (eq : (p.val + 1) % n = q.val) : p.val+1 = q.val := by
    have bound := p.isLt
    by_cases stays : p.val+1 < n
    · rwa [Nat.mod_eq_of_lt stays] at eq
    · have wrap : p.val+1 = n := by omega
      rw [wrap,Nat.mod_self] at eq
      cases side with
      | front =>
        have small : p.val < n/2 := of_decide_eq_true pKeep
        omega
      | back =>
        have small : n/2 ≤ q.val := of_decide_eq_true qKeep
        omega
  rcases Bool.or_eq_true_iff.mp near with forward | backward
  · exact Or.inr (Or.inl (noWrap a b ka kb (beq_iff_eq.mp forward)))
  · exact Or.inr (Or.inr (noWrap b a kb ka (beq_iff_eq.mp backward)))

private theorem highRank_on_edge (raw : Raw n Role) (side : Side) {a b : Site n}
    (confined : ∀ p, raw p ≠ .empty → side.keeps p.q = true)
    (ha : 2 ≤ a.z ∧ a.z < 4) (hb : 2 ≤ b.z ∧ b.z < 4)
    (edge : connected raw a b = true) : highSiteRank raw a = highSiteRank raw b := by
  have left := confined a ((occupied_iff _ _ _).mp (edge_occupied raw ha.2 edge)).2
  have reverse : connected raw b a = true := connected_symmetric raw a b ▸ edge
  have right := confined b ((occupied_iff _ _ _).mp (edge_occupied raw hb.2 reverse)).2
  obtain ⟨za,qa⟩ := a
  obtain ⟨zb,qb⟩ := b
  have rowsA : za = 2 ∨ za = 3 := by change 2 ≤ za ∧ za < 4 at ha; omega
  have rowsB : zb = 2 ∨ zb = 3 := by change 2 ≤ zb ∧ zb < 4 at hb; omega
  have geom := edge
  dsimp only [connected] at geom
  rcases Bool.or_eq_true_iff.mp geom with vertical | horizontal
  · obtain ⟨base,up⟩ := Bool.and_eq_true_iff.mp vertical
    obtain ⟨crys,col⟩ := Bool.and_eq_true_iff.mp base
    obtain ⟨ca,cb⟩ := Bool.and_eq_true_iff.mp crys
    have rowA := beq_iff_eq.mp ca
    have rowB := beq_iff_eq.mp cb
    have same : qa = qb := beq_iff_eq.mp col
    subst qb
    rcases rowsA with rfl | rfl <;> rcases rowsB with rfl | rfl
    · simp at up
    · have bridge := rowGap_of_run raw qa.val (.crystal qa rowA rowB)
      simp [highSiteRank,bridge]
    · have bridge := rowGap_of_run raw qa.val (.crystal qa rowB rowA)
      simp [highSiteRank,bridge]
    · simp at up
  · obtain ⟨base,near⟩ := Bool.and_eq_true_iff.mp horizontal
    have same : za = zb := beq_iff_eq.mp (Bool.and_eq_true_iff.mp base).2
    subst zb
    rcases linear_adjacent side left right near with eq | f | r
    · change qa = qb at eq
      subst qb
      rfl
    · exact rowRank_link raw za qa qb rowsA f edge
    · exact (rowRank_link raw za qb qa rowsA r reverse).symm

private theorem highRank_on_group (raw : Raw n Role) (side : Side)
    (confined : ∀ p, raw p ≠ .empty → side.keeps p.q = true) {g : Group n}
    (hg : g ∈ adhesionGroups raw 4) (high : ∀ p ∈ g, 2 ≤ p.z) {a b : Site n}
    (ha : a ∈ g) (hb : b ∈ g) : highSiteRank raw a = highSiteRank raw b := by
  have walk := adhesionGroups_connectedIn raw 4 hg ha hb
  have compare {p : Site n} (path : ConnectedIn (occupied raw 4) (connected raw) p b) :
      highSiteRank raw p = highSiteRank raw b := by
    induction path with
    | seed live eq => exact congrArg (highSiteRank raw) (of_decide_eq_true eq)
    | @step p q live edge after ih =>
      have hp := adhesionGroups_closed raw 4 hg hb (.step live edge after)
      have hq := adhesionGroups_closed raw 4 hg hb after
      exact (highRank_on_edge raw side confined
        ⟨high p hp, ((occupied_iff _ _ _).mp live).1⟩
        ⟨high q hq, ((occupied_iff _ _ _).mp (reaches_domain after)).1⟩ edge).trans ih
  exact compare walk

/-- The high groups in a true half admit a strict support rank at height four. -/
theorem highSupportRank_of_half (raw : Raw n Role) (side : Side)
    (confined : ∀ p, raw p ≠ .empty → side.keeps p.q = true) : HighSupportRank raw 4 := by
  classical
  let pick (g : Group n) (mem : g ∈ adhesionGroups raw 4) : Site n :=
    Classical.choose (adhesionGroup_has_site raw 4 mem)
  have picked (g : Group n) (mem : g ∈ adhesionGroups raw 4) : pick g mem ∈ g :=
    Classical.choose_spec (adhesionGroup_has_site raw 4 mem)
  let value (p : Site n) : Int := highSiteRank raw p + (n : Int)
  have bounded (p : Site n) : 0 ≤ value p := by
    have lower := rowFloor_bound raw p.q.val
    have cap := p.q.isLt
    unfold value highSiteRank rowGap
    split
    · split <;> omega
    · omega
  let rank (g : Group n) : Nat := if mem : g ∈ adhesionGroups raw 4 then (value (pick g mem)).toNat else 0
  refine ⟨rank,?_⟩
  intro g h hg hh highG highH edge
  have upper (p : Site n) (mem : p ∈ g) : 2 ≤ p.z ∧ p.z < 4 :=
    ⟨highG p mem,((occupied_iff _ _ _).mp (adhesionGroups_occupied raw 4 hg mem)).1⟩
  have lower (p : Site n) (mem : p ∈ h) : 2 ≤ p.z ∧ p.z < 4 :=
    ⟨highH p mem,((occupied_iff _ _ _).mp (adhesionGroups_occupied raw 4 hh mem)).1⟩
  obtain ⟨q,top,bot⟩ := high_contact g h edge upper lower
  have gap : rowGap raw q.val = 1 := by
    apply rowGap_of_no_run
    intro bridge
    exact (bne_iff_ne.mp (Bool.and_eq_true_iff.mp edge).1) (group_eq_of_bridgeRun raw g h hg hh bridge q rfl top bot)
  have ga := highRank_on_group raw side confined hg highG (picked g hg) top
  have hb := highRank_on_group raw side confined hh highH (picked h hh) bot
  have diff : value (pick h hh) < value (pick g hg) := by
    unfold value
    rw [ga,hb]
    simp [highSiteRank,gap]
    omega
  have bounds := bounded (pick h hh)
  have lt : (value (pick h hh)).toNat < (value (pick g hg)).toNat := by omega
  simpa only [rank, dite_eq_left hg, dite_eq_left hh] using lt

/-- A true half-cut at height four preserves the support class. -/
theorem four_cut_K_of_height (x : Skeleton c) (four : c.H = 4) (good : A x) (side : Side) :
    K (cut spatial x side) := by
  apply four_cut_K_of_high_rank x four good side
  rw [four]
  apply highSupportRank_of_half _ side
  intro p live
  cases kept : side.keeps p.q
  · have gone : (if side.keeps p.q then Grid.raw Role.empty x p else .empty) = .empty := by simp [kept]
    exact (live ((removeBroken_eq_or_empty _ _ _).elim (·.trans gone) id)).elim
  · rfl

private theorem swap_K_of_cuts (a b : Skeleton c) (outlet : Side)
    (leftK : ∀ side, K (cut spatial a side)) (rightK : ∀ side, K (cut spatial b side)) :
    K (swap spatial a b outlet) := by
  have merge (left right : Skeleton c) (kf : K (cut spatial left .front)) (kb : K (cut spatial right .back)) :
      K (mergeHalves (cut spatial left .front) (cut spatial right .back)) := by
    let first := cut spatial left .front
    let second := cut spatial right .back
    let output := mergeHalves first second
    let after := Grid.raw Role.empty output
    let part (q : Fin c.n) := if Side.front.keeps q then first else second
    have owned (q : Fin c.n) : K (part q) := by
      cases side : Side.front.keeps q
      · simpa only [part, side, Bool.false_eq_true, ite_false] using kb
      · simpa only [part, side, ite_true] using kf
    have value (p : Site c.n) : after p = Grid.raw .empty (part p.q) p := by
      cases front : Side.front.keeps p.q <;> simp [after, output, Grid.raw, mergeHalves, part, front]
    have survives (q : Fin c.n) (p : Site c.n) (live : p ∈ occupied (Grid.raw .empty (part q)) c.H) :
        p ∈ occupied after c.H ∧ after p = Grid.raw .empty (part q) p := by
      obtain ⟨within, rawLive⟩ := (occupied_iff _ _ _).mp live
      have material : part q ⟨p.z,within⟩ p.q ≠ .empty := by simpa only [Grid.raw, within, dite_true] using rawLive
      have agree : part p.q = part q := by
        cases current : Side.front.keeps p.q <;> cases picked : Side.front.keeps q
        · simp [part, current, picked]
        · have gone := cut_spatial_confined left .front ⟨p.z,within⟩ p.q current
          exact (material (by simpa [part, picked, first] using gone)).elim
        · have before : p.q.val < c.n / 2 := of_decide_eq_true current
          have back : Side.back.keeps p.q = false := by simp [Side.keeps, Nat.not_le_of_gt before]
          have gone := cut_spatial_confined right .back ⟨p.z,within⟩ p.q back
          exact (material (by simpa [part, picked, second] using gone)).elim
        · simp [part, current, picked]
      have same := (value p).trans (congrArg (fun x => Grid.raw .empty x p) agree)
      exact ⟨(occupied_iff _ _ _).mpr ⟨within,same.symm ▸ rawLive⟩,same⟩
    have membership (p : Site c.n) (present : p ∈ occupied after c.H) :
        p ∈ occupied (Grid.raw .empty (part p.q)) c.H := by
      obtain ⟨within,rawLive⟩ := (occupied_iff _ _ _).mp present
      exact (occupied_iff _ _ _).mpr ⟨within,value p ▸ rawLive⟩
    apply controllable_of_walks output
    · apply List.all_eq_true.mpr
      intro p present
      let raw := Grid.raw Role.empty (part p.q)
      let lower := {p with z := p.z - 1}
      have clean := List.all_eq_true.mp ((Bool.and_eq_true_iff.mp (owned p.q)).1) p (membership p present)
      have here : after p = raw p := value p
      have under : after lower = raw lower := value lower
      change (after p != .P || p.z == 0 || after lower != .empty) = true
      rw [here, under]
      exact clean
    · intro p present
      exact controllable_walk_in (part p.q) (owned p.q) after c.H (survives p.q) (membership p present)
  cases outlet with
  | front => exact merge a b (leftK .front) (rightK .back)
  | back => exact merge b a (rightK .front) (leftK .back)

/-- At height four, closure of half-cuts gives support closure for every manufacturing operation. -/
theorem four_layer_closure_K_of_cut (four : c.H = 4)
    (cutK : ∀ x : Skeleton c, A x → ∀ side, K (cut spatial x side))
    (x : Skeleton c) (made : SpatialMake x) : K x := by
  induction made with
  | @base x feed =>
    apply grounded_controllable
    apply crystal_free_make_grounded _ (.base feed)
    intro z q crystal
    rcases feed.2 z q with gone | ordinary
    · exact Role.noConfusion (crystal.symm.trans gone)
    · exact Role.noConfusion (crystal.symm.trans ordinary.2)
  | @unary x op before _ ih =>
    cases op with
    | cut side => exact cutK x (spatialMake_implies_A x before) side
    | pin => exact four_pin_K_of_height x four (spatialMake_implies_A x before)
    | crystallize color => exact grounded_controllable _ (crystallize_grounded x color)
    | paint _ => exact ih
    | rotate turns => exact controllable_rotate x turns ih
  | @binary a b op beforeA beforeB _ ih _ =>
    cases op with
    | stack => exact stack_preserves_K a b ih
    | swap side =>
      exact swap_K_of_cuts a b side (cutK a (spatialMake_implies_A a beforeA))
        (cutK b (spatialMake_implies_A b beforeB))

/-- Manufacturing preserves the support class at height four for every width. -/
theorem four_layer_closure_K (four : c.H = 4) (x : Skeleton c) (made : SpatialMake x) : K x :=
  four_layer_closure_K_of_cut four (fun grid good side => four_cut_K_of_height grid four good side) x made

end TMAM
