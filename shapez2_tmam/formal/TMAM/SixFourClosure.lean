import TMAM.TailNormal

namespace TMAM

/-- 六象限四层配置。 -/
abbrev sixFour : Config := ⟨6, 4, by decide, by decide⟩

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

/-- The only possible support contacts outside the ground component use rows 3 and 2. -/
private theorem high_contact (g h : Group 6) (edge : supportEdge g h = true)
    (highG : ∀ p ∈ g, 2 ≤ p.z ∧ p.z < 4) (highH : ∀ p ∈ h, 2 ≤ p.z ∧ p.z < 4) :
    ∃ q : Fin 6, (⟨3, q⟩ : Site 6) ∈ g ∧ (⟨2, q⟩ : Site 6) ∈ h := by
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

private theorem settle_four_grounded (x : Skeleton sixFour)
    (foot : ∀ q, Grid.raw .empty x ⟨1, q⟩ = .C → Grid.raw .empty x ⟨0, q⟩ ≠ .empty)
    (geometry : (∃ side : Side, ∀ p, Grid.raw .empty x p ≠ .empty → side.keeps p.q = true) ∨
      ∀ q, Grid.raw .empty x ⟨2, q⟩ = .C →
        Grid.raw .empty x ⟨1, q⟩ ≠ .empty ∧ Grid.raw .empty x ⟨0, q⟩ ≠ .empty) :
    G (spatialF x) := by
  let raw := Grid.raw Role.empty x
  let groups := adhesionGroups raw 4
  let fixed := stationaryGroups groups
  have group (g : Group 6) (hg : g ∈ fixed) : g ∈ groups := stationaryGroups_subset groups hg
  have occ {g : Group 6} (hg : g ∈ fixed) {p : Site 6} (hp : p ∈ g) : p ∈ occupied raw 4 :=
    adhesionGroups_occupied raw 4 (group g hg) hp
  have apart {g h : Group 6} (hg : g ∈ fixed) (hh : h ∈ fixed) (ne : g ≠ h) {p : Site 6}
      (hp : p ∈ g) (hq : p ∈ h) : False :=
    ne (adhesionGroups_eq_of_shared raw 4 (group g hg) (group h hh) hp hq)
  let Reached (g : Group 6) := Reaches groups supportEdge touchesGround g
  have high {g : Group 6} (hg : g ∈ fixed) (miss : ¬ Reached g) (p : Site 6) (hp : p ∈ g) :
      2 ≤ p.z ∧ p.z < 4 := ⟨Nat.le_of_not_gt (fun h => miss
        (low_group_reaches_ground x foot hg hp (by omega))), ((occupied_iff _ _ _).mp (occ hg hp)).1⟩
  have next {g : Group 6} (hg : g ∈ fixed) (miss : ¬ Reached g) :
      ∃ h ∈ fixed, ¬ Reached h ∧ supportEdge g h = true := by
    rcases stationaryGroups_supported groups hg with ground | ⟨h, hh, ne, link⟩
    · exact (miss (.seed (group g hg) ground)).elim
    · have edge : supportEdge g h = true := by simp [supportEdge, ne, link]
      exact ⟨h, hh, fun reached => miss (.step (group g hg) edge reached), edge⟩
  have sameOfFoot {g : Group 6} (hg : g ∈ fixed) (miss : ¬ Reached g)
      (q : Fin 6) (top : (⟨2, q⟩ : Site 6) ∈ g)
      (live : raw ⟨1, q⟩ ≠ .empty ∧ raw ⟨0, q⟩ ≠ .empty) : False := by
    obtain ⟨h0, hh0, hp0⟩ := adhesionGroups_cover raw 4 ((occupied_iff _ _ _).mpr
      ⟨by change 0 < 4; decide, live.2⟩ : (⟨0, q⟩ : Site 6) ∈ occupied raw 4)
    have f0 : (⟨0, q⟩ : Site 6) ∈ fixed.flatten := List.mem_flatten.mpr
      ⟨h0, stationaryGroups_ground groups hh0 (List.any_eq_true.mpr ⟨_, hp0, rfl⟩), hp0⟩
    have f1 := stationary_cell_above raw 4 0 q f0 ((occupied_iff _ _ _).mpr
      ⟨by change 1 < 4; decide, live.1⟩)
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
    obtain ⟨a, ha, ma, ga⟩ := next hg miss
    obtain ⟨b, hb, mb, ab⟩ := next ha ma
    obtain ⟨d, hd, md, bd⟩ := next hb mb
    obtain ⟨j, _, aj⟩ := high_contact g a ga (high hg miss) (high ha ma)
    obtain ⟨k, ak, bk⟩ := high_contact a b ab (high ha ma) (high hb mb)
    obtain ⟨l, bl, dl⟩ := high_contact b d bd (high hb mb) (high hd md)
    obtain ⟨q, q2, q3, qC, _⟩ := adhesionGroup_crosses_level raw 4 2 (group a ha) aj ak
      (by change 2 ≤ 2; decide) (by change 2 < 3; decide)
    rcases geometry with ⟨side, inside⟩ | packed
    · obtain ⟨r, r2, r3, _, _⟩ := adhesionGroup_crosses_level raw 4 2 (group b hb) bk bl
        (by change 2 ≤ 2; decide) (by change 2 < 3; decide)
      have ne : a ≠ b := bne_iff_ne.mp (Bool.and_eq_true_iff.mp ab).1
      have column {h : Group 6} (hh : h ∈ fixed) {z : Nat} {c : Fin 6} (hp : (⟨z, c⟩ : Site 6) ∈ h) :
          side.keeps c = true := inside _ ((occupied_iff _ _ _).mp (occ hh hp)).2
      have qr : q ≠ r := fun eq => apart ha hb ne q2 (eq.symm ▸ r2)
      have kq : k ≠ q := fun eq => apart ha hb ne q2 (eq ▸ bk)
      have kr : k ≠ r := fun eq => apart ha hb ne (eq ▸ ak) r3
      have lq : l ≠ q := fun eq => apart ha hb ne q3 (eq ▸ bl)
      have lr : l ≠ r := fun eq => apart hb hd (bne_iff_ne.mp (Bool.and_eq_true_iff.mp bd).1) r2 (eq ▸ dl)
      have unique (s : Side) : ∀ (a b c e : Fin 6),
          s.keeps a = true → s.keeps b = true → s.keeps c = true → s.keeps e = true →
          a ≠ b → c ≠ a → c ≠ b → e ≠ a → e ≠ b → c = e := by
        cases s <;> decide +kernel
      have eq := unique side q r k l (column ha q2) (column hb r2) (column ha ak) (column hb bl) qr kq kr lq lr
      exact apart ha hb ne ak (eq.symm ▸ bl)
    · exact sameOfFoot ha ma q q2 (packed q qC)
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

private theorem rowOne_crystal_foot (x : Skeleton sixFour) (good : A x) (q : Fin 6)
    (crystal : Grid.raw .empty x ⟨1, q⟩ = .C) : Grid.raw .empty x ⟨0, q⟩ ≠ .empty := by
  intro blank
  obtain ⟨t, ht, material, _⟩ := ((admissible_iff_column_rules x).mp good).2.2.1
    1 (by decide) q crystal (by decide) blank
  have zero : t = 0 := by omega
  subst t
  rw [blank] at material
  cases material

private theorem raw_four_eq (raw : Raw 6 Role) (bounded : ∀ p, 4 ≤ p.z → raw p = .empty) :
    Grid.raw .empty (fun z q => raw ⟨z.val, q⟩ : Skeleton sixFour) = raw := by
  funext p
  rcases p with ⟨z, q⟩
  by_cases hz : z < 4
  · exact dite_eq_left hz
  · exact (dite_eq_right hz).trans (bounded _ (Nat.le_of_not_gt hz)).symm

private theorem lower_site_kept (raw : Raw 6 Role) (broken : List (Group 6))
    (subset : ∀ g ∈ broken, g ∈ fusionGroups raw 4) (q : Fin 6)
    (crystal : raw ⟨1, q⟩ = .C) (kept : (broken.any (·.contains ⟨1, q⟩)) = false) :
    (broken.any (·.contains ⟨0, q⟩)) = false := by
  cases claim : broken.any (·.contains ⟨0, q⟩)
  · rfl
  · obtain ⟨g, hg, hp⟩ := List.any_eq_true.mp claim
    have below : (⟨0, q⟩ : Site 6) ∈ g := by simpa using hp
    have old := fusionGroups_sites_crystal raw 4 (subset g hg) below
    have edge : fused raw ⟨1, q⟩ ⟨0, q⟩ = true := by simp [fused, connected, crystal, old]
    have above := fusionGroups_closed_at_edge raw 4 (subset g hg) below (by change 1 < 4; decide) edge
    have gone := List.any_eq_true.mpr ⟨g, hg, (show g.contains (⟨1, q⟩ : Site 6) = true from by simpa using above)⟩
    rw [kept] at gone
    cases gone

/-- A six-quadrant cut of a rule-A input has grounded output. -/
theorem sixFour_cut_K (x : Skeleton sixFour) (good : A x) (side : Side) : K (cut spatial x side) := by
  let raw := Grid.raw Role.empty x
  let masked : Raw 6 Role := fun p => if side.keeps p.q then raw p else .empty
  let broken := (fusionGroups raw 4).filter fun g => g.any fun p => masked p == .empty
  let live := removeBroken masked (fusionGroups raw 4)
  let y : Skeleton sixFour := fun z q => live ⟨z.val, q⟩
  have padded : Grid.raw .empty y = live := raw_four_eq live (fun p high => by
    have gone : masked p = .empty := by simp [masked, raw, Grid.raw, Nat.not_lt_of_ge high]
    exact (removeBroken_eq_or_empty _ _ _).elim (·.trans gone) id)
  have asF : cut spatial x side = spatialF y := by
    change collapse sixFour .empty id masked 4 (fusionGroups raw 4) = spatialF y
    rw [collapse_spatial_prepared, spatialF, padded]
  rw [asF]
  apply grounded_controllable
  apply settle_four_grounded y
  · rw [padded]
    intro q crystal
    have atRow (z : Nat) : live ⟨z, q⟩ = (if broken.any (·.contains ⟨z, q⟩) then .empty else masked ⟨z, q⟩) := rfl
    have topKept : broken.any (·.contains ⟨1, q⟩) = false := by
      cases hit : broken.any (·.contains ⟨1, q⟩)
      · rfl
      · rw [atRow, ite_eq_left hit] at crystal
        cases crystal
    rw [atRow, ite_eq_right (by rw [topKept]; decide)] at crystal
    have column : side.keeps q = true := by
      cases eq : side.keeps q
      · simp [masked, eq] at crystal
      · rfl
    have before : raw ⟨1, q⟩ = .C := by simpa [masked, column] using crystal
    have bottomKept := lower_site_kept raw broken (fun g hg => (List.mem_filter.mp hg).1) q before topKept
    rw [atRow, ite_eq_right (by rw [bottomKept]; decide)]
    simpa [masked, column] using rowOne_crystal_foot x good q before
  · left
    refine ⟨side, fun p present => ?_⟩
    rw [padded] at present
    cases hs : side.keeps p.q
    · have gone : masked p = .empty := by simp [masked, hs]
      exact (present ((removeBroken_eq_or_empty _ _ _).elim (·.trans gone) id)).elim
    · rfl

/-- A six-quadrant pin lift of a rule-A input has grounded output. -/
theorem sixFour_pin_K (x : Skeleton sixFour) (good : A x) : K (pin spatial x) := by
  let raw := Grid.raw Role.empty x
  let broken := pinBroken sixFour raw
  let input := pinInput spatial x
  let y : Skeleton sixFour := fun z q => input ⟨z.val, q⟩
  have padded : Grid.raw .empty y = input := raw_four_eq input (fun ⟨z,q⟩ high => by
    cases z with
    | zero => change 4 ≤ 0 at high; omega
    | succ z =>
      have cap : ¬ z < 4 - 1 := by change 4 ≤ z + 1 at high; omega
      simp [input, pinInput, spatial, cap])
  have asF : pin spatial x = spatialF y := by
    change collapse sixFour .empty id input 4 = spatialF y
    rw [spatialF, padded]
  have floor (q : Fin 6) (present : raw ⟨0, q⟩ ≠ .empty) : input ⟨0, q⟩ ≠ .empty := by
    change (if raw ⟨0, q⟩ != .empty then Role.P else .empty) ≠ .empty
    simp [present]
  rw [asF]
  apply grounded_controllable
  apply settle_four_grounded y
  · rw [padded]
    intro q crystal
    apply floor
    intro gone
    change (if 0 < 3 && !(broken.any (·.contains ⟨0, q⟩)) then raw ⟨0, q⟩ else .empty) = .C at crystal
    simp [gone] at crystal
  · right
    rw [padded]
    intro q crystal
    change (if 1 < 3 && !(broken.any (·.contains ⟨1, q⟩)) then raw ⟨1, q⟩ else .empty) = .C at crystal
    have kept : broken.any (·.contains ⟨1, q⟩) = false := by
      cases hit : broken.any (·.contains ⟨1, q⟩)
      · rfl
      · rw [hit] at crystal
        cases crystal
    have old : raw ⟨1, q⟩ = .C := by
      rw [kept] at crystal
      exact crystal
    have live := rowOne_crystal_foot x good q old
    have bottomKept := lower_site_kept raw broken (fun g hg => (List.mem_filter.mp hg).1) q old kept
    refine ⟨?_, floor q live⟩
    change (if 0 < 3 && !(broken.any (·.contains ⟨0, q⟩)) then raw ⟨0, q⟩ else .empty) ≠ .empty
    rw [bottomKept]
    exact live

theorem sixFour_swap_K (a b : Skeleton sixFour) (goodA : A a) (goodB : A b) (outlet : Side) : K (swap spatial a b outlet) := by
  have merge (left right : Skeleton sixFour) (goodL : A left) (goodR : A right) : K (mergeHalves (cut spatial left .front) (cut spatial right .back)) := by
    let first := cut spatial left .front
    let second := cut spatial right .back
    let output := mergeHalves first second
    let after := Grid.raw Role.empty output
    let part (q : Fin 6) := if Side.front.keeps q then first else second
    have owned (q : Fin 6) : K (part q) := by
      cases side : Side.front.keeps q with
      | false => simpa [part, side, second] using sixFour_cut_K right goodR .back
      | true => simpa [part, side, first] using sixFour_cut_K left goodL .front
    have columnValue (p : Site 6) : after p = Grid.raw .empty (part p.q) p := by
      cases front : Side.front.keeps p.q <;> simp [after, output, Grid.raw, mergeHalves, part, front]
    have survival (q : Fin 6) (p : Site 6) (live : p ∈ occupied (Grid.raw .empty (part q)) 4) :
        p ∈ occupied after 4 ∧ after p = Grid.raw .empty (part q) p := by
      obtain ⟨within, value⟩ := (occupied_iff _ _ _).mp live
      have partLive : part q ⟨p.z, within⟩ p.q ≠ .empty := by simpa [Grid.raw, within] using value
      have agrees : part p.q = part q := by
        cases current : Side.front.keeps p.q <;> cases picked : Side.front.keeps q
        · simp [part, current, picked]
        · have gone := cut_spatial_confined left .front ⟨p.z, within⟩ p.q current
          exact False.elim (partLive (by simpa [part, picked, first] using gone))
        · have other : Side.back.keeps p.q = false := by
            have good : p.q.val < 6 / 2 := of_decide_eq_true current
            simp [Side.keeps, show ¬6 / 2 ≤ p.q.val by omega]
          have gone := cut_spatial_confined right .back ⟨p.z, within⟩ p.q other
          exact False.elim (partLive (by simpa [part, picked, second] using gone))
        · simp [part, current, picked]
      have same := (columnValue p).trans (congrArg (fun x => Grid.raw .empty x p) agrees)
      exact ⟨(occupied_iff _ _ _).mpr ⟨within, same.symm ▸ value⟩, same⟩
    have membership (p : Site 6) (present : p ∈ occupied after 4) :
        p ∈ occupied (Grid.raw .empty (part p.q)) 4 := by
      obtain ⟨within, value⟩ := (occupied_iff _ _ _).mp present
      exact (occupied_iff _ _ _).mpr ⟨within, columnValue p ▸ value⟩
    apply controllable_of_walks output
    · apply List.all_eq_true.mpr
      intro p present
      let raw := Grid.raw Role.empty (part p.q)
      let lower := {p with z := p.z - 1}
      have current := (Bool.and_eq_true_iff.mp (owned p.q)).1
      have clean := List.all_eq_true.mp current p (membership p present)
      have here : after p = raw p := columnValue p
      have under : after lower = raw lower := columnValue lower
      change (after p != .P || p.z == 0 || after lower != .empty) = true
      rw [here, under]
      exact clean
    · intro p present
      exact controllable_walk_in (part p.q) (owned p.q) after 4 (survival p.q) (membership p present)
  cases outlet with
  | front => exact merge a b goodA goodB
  | back => exact merge b a goodB goodA

/-- Manufacturing preserves the support class at six quadrants and four layers. -/
theorem six_four_closure_K (x : Skeleton sixFour) (made : SpatialMake x) : K x := by
  induction made with
  | @base x hb =>
    apply grounded_controllable
    apply crystal_free_make_grounded _ (.base hb)
    intro z q crystal
    rcases hb.2 z q with gone | ordinary
    · exact Role.noConfusion (crystal.symm.trans gone)
    · exact Role.noConfusion (crystal.symm.trans ordinary.2)
  | @unary x op before _ ih =>
    cases op with
    | cut side => exact sixFour_cut_K x (spatialMake_implies_A _ before) side
    | pin => exact sixFour_pin_K x (spatialMake_implies_A _ before)
    | crystallize color => exact grounded_controllable _ (crystallize_grounded x color)
    | paint _ => exact ih
    | rotate turns => exact controllable_rotate x turns ih
  | @binary a b op beforeA beforeB _ ih _ =>
    cases op with
    | stack => exact stack_preserves_K a b ih
    | swap side => exact sixFour_swap_K a b (spatialMake_implies_A _ beforeA) (spatialMake_implies_A _ beforeB) side

end TMAM
