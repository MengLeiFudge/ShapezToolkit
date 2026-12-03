import TMAM.GeneralZeroPin

namespace TMAM

variable {c : Config}

private def shifted (p : Site n) (k : Nat) : Site n := ⟨p.z + k, p.q⟩

private def liftForcedSite (p : Site n) : Site n := ⟨p.z + 1, p.q⟩

private theorem raw_crystal_bound (x : Skeleton c) (s : Site c.n)
    (hit : Grid.raw .empty x s = .C) : s.z < c.H := by
  by_cases inside : s.z < c.H
  · exact inside
  · simp [Grid.raw, inside] at hit

private theorem raw_stack_crystal_source {x y : Skeleton c} (chain : StackAppend x y)
    (s : Site c.n) (hit : Grid.raw .empty y s = .C) : Grid.raw .empty x s = .C := by
  have cap := raw_crystal_bound y s hit
  have value : y ⟨s.z, cap⟩ s.q = .C := by simpa [Grid.raw, cap] using hit
  simpa [Grid.raw, cap] using stackAppend_crystal_source chain ⟨s.z, cap⟩ s.q value

private theorem crystal_site_mem {x : Skeleton c} {s : Site c.n}
    (crystal : Grid.raw .empty x s = .C) : s ∈ (sites c.n c.H).filter (fun u => Grid.raw .empty x u == .C) := by
  have cap := raw_crystal_bound x s crystal
  rcases s with ⟨z, q⟩
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨z, List.mem_range.mpr cap,
    List.mem_map.mpr ⟨q, by simp, rfl⟩⟩, beq_iff_eq.mpr crystal⟩

private theorem raw_fusion_roles {raw : Raw n Role} {a b : Site n} (bond : fused raw b a = true) :
    raw b = .C ∧ raw a = .C := by
  have roles := (Bool.and_eq_true_iff.mp bond).1
  exact ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp roles).1, beq_iff_eq.mp (Bool.and_eq_true_iff.mp roles).2⟩

private theorem shifted_fusion {raw out : Raw n Role} {a b : Site n} {p : Nat}
    (bond : fused raw b a = true) (ca : out (shifted a p) = .C) (cb : out (shifted b p) = .C) :
    fused out (shifted b p) (shifted a p) = true := by
  obtain ⟨rb, ra⟩ := raw_fusion_roles bond
  simp only [fused, connected, ca, cb]
  simpa [fused, connected, shifted, ra, rb, Nat.add_right_cancel_iff, Nat.add_right_comm _ p 1] using bond

private theorem stack_preserves_bond (x upper : Skeleton c) {a b : Site c.n}
    (bond : fused (Grid.raw .empty x) b a = true)
    (kept : Grid.raw .empty (stack spatial x upper) a = .C) :
    Grid.raw .empty (stack spatial x upper) b = .C := by
  let input := stackInput spatial x upper
  let height := 2 * c.H + 1
  obtain ⟨rb, ra⟩ := raw_fusion_roles bond
  have aCap := raw_crystal_bound x a ra
  have bCap := raw_crystal_bound x b rb
  have reads (s : Site c.n) (cap : s.z < c.H) : input s = Grid.raw .empty x s := by
    exact ite_eq_left (by omega)
  have oldA : input a = .C := (reads a aCap).trans ra
  have oldB : input b = .C := (reads b bCap).trans rb
  have live : a ∈ occupied (Grid.raw .empty (stack spatial x upper)) c.H :=
    (occupied_iff _ _ _).mpr ⟨aCap, by simp [kept]⟩
  obtain ⟨src, origin⟩ := collapse_has_origin c input height live
  have material : input src = .C := (collapse_read_origin c input height origin aCap).2.symm.trans kept
  have eq := settlement_crystal_fixed input height [] origin material
  subst src
  obtain ⟨g, gFixed, inG⟩ := settlement_crystal_group_fixed input height origin oldA
  have bLive : b ∈ occupied input height :=
    (occupied_iff _ _ _).mpr ⟨by dsimp [height]; omega, by simp [oldB]⟩
  have aLive := adhesionGroups_occupied input height (stationaryGroups_subset _ gFixed) inG
  have edge : connected input b a = true := by
    have agree : fused input b a = true := by
      simpa only [fused, connected, reads a aCap, reads b bCap] using bond
    exact fused_connected input b a agree
  have inB := adhesionGroups_closed input height (stationaryGroups_subset _ gFixed) inG
    (.step bLive edge (.seed aLive (by simp)))
  have fixed := settlement_keeps_fixed input height [] gFixed inB
  exact (collapse_read_origin c input height fixed bCap).2.trans oldB

private theorem stack_append_preserves_bond {x y : Skeleton c} (chain : StackAppend x y) {a b : Site c.n}
    (bond : fused (Grid.raw .empty x) b a = true) (kept : Grid.raw .empty y a = .C) :
    Grid.raw .empty y b = .C := by
  induction chain with
  | refl => exact (raw_fusion_roles bond).1
  | @step mid upper prior _ _ ih =>
    have aBefore := raw_stack_crystal_source (.step .refl ‹SingleLayerFeed upper› (by assumption)) a kept
    have bBefore := ih aBefore
    have older : fused (Grid.raw .empty mid) b a = true := by
      simpa [shifted] using shifted_fusion (p := 0) bond aBefore bBefore
    exact stack_preserves_bond mid upper older kept

private theorem pin_preserves_bond (x : Skeleton c) {a b : Site c.n}
    (bond : fused (Grid.raw .empty x) b a = true) (kept : Grid.raw .empty (pin spatial x) (liftForcedSite a) = .C) :
    Grid.raw .empty (pin spatial x) (liftForcedSite b) = .C := by
  let raw := Grid.raw Role.empty x
  obtain ⟨rb, ra⟩ := raw_fusion_roles bond
  obtain ⟨g, hg, ha⟩ := components_cover ((sites c.n c.H).filter fun u => raw u == .C)
    (fused raw) (crystal_site_mem ra)
  have group : g ∈ fusionGroups raw c.H := hg
  have hb := fusionGroups_closed_at_edge raw c.H group ha (raw_crystal_bound x b rb) bond
  exact (pin_preserves_fusion_component x g group a ha (raw_crystal_bound _ _ kept) kept b hb).2

private theorem tail_preserves_bond {r x : Skeleton c} {p : Nat} (tail : TailForm r x p) {a b : Site c.n}
    (bond : fused (Grid.raw .empty r) b a = true)
    (kept : Grid.raw .empty x (shifted a p) = .C) : Grid.raw .empty x (shifted b p) = .C := by
  induction tail with
  | zero chain => simpa [shifted] using stack_append_preserves_bond chain bond (by simpa [shifted] using kept)
  | @step y p x previous chain ih =>
    have stepEq (s : Site c.n) : liftForcedSite (shifted s p) = shifted s (p + 1) := by simp [liftForcedSite, shifted, Nat.add_assoc]
    have after := raw_stack_crystal_source chain (shifted a (p + 1)) kept
    rw [← stepEq] at after
    have aBefore : Grid.raw .empty y (shifted a p) = .C := by
      simpa [liftForcedSite] using (pin_crystal_origin y _ (raw_crystal_bound _ _ after) after).2
    have bBefore := ih aBefore
    have next := pin_preserves_bond y (shifted_fusion bond aBefore bBefore) after
    rw [stepEq] at next
    exact stack_append_preserves_bond chain (shifted_fusion bond after next) kept

private theorem fusion_path_between {x : Skeleton c} {g : Group c.n} {a b : Site c.n}
    (hg : g ∈ fusionGroups (Grid.raw .empty x) c.H) (ha : a ∈ g) (hb : b ∈ g) :
    ConnectedIn ((sites c.n c.H).filter fun u => Grid.raw .empty x u == .C)
      (fused (Grid.raw .empty x)) a b := by
  let raw := Grid.raw Role.empty x
  let domain := (sites c.n c.H).filter fun u => raw u == .C
  obtain ⟨seed, _, eq⟩ := components_seed domain (fused raw) hg
  rw [eq] at ha hb
  have aPath : ConnectedIn domain (fused raw) a seed := (reach_iff _ _ _ _).mp ha
  have bPath : ConnectedIn domain (fused raw) b seed := (reach_iff _ _ _ _).mp hb
  exact connectedIn_trans aPath (connectedIn_symm (fun s t h => fused_symmetric raw s t ▸ h) bPath)

/-- If one crystal from a source fusion component survives, all its members survive. -/
theorem forced_fusion_survives {r x : Skeleton c} {p : Nat} (tail : TailForm r x p)
    {g : Group c.n} (group : g ∈ fusionGroups (Grid.raw .empty r) c.H) {a b : Site c.n}
    (ha : a ∈ g) (hb : b ∈ g) (kept : Grid.raw .empty x (shifted a p) = .C) :
    Grid.raw .empty x (shifted b p) = .C := by
  have path := fusion_path_between group hb ha
  clear hb
  induction path with
  | @seed s _ stop =>
    have same : s = a := of_decide_eq_true stop
    subst s
    exact kept
  | step _ edge _ recur => exact tail_preserves_bond tail edge recur

/-- A source fusion component with at least one member absent at the shifted target site. -/
def VanishingFusion (r x : Skeleton c) (p : Nat) (g : Group c.n) : Prop :=
  g ∈ fusionGroups (Grid.raw .empty r) c.H ∧ ∃ a ∈ g, Grid.raw .empty x (shifted a p) ≠ .C

private theorem vanishingFusion_excludes_retained {r x : Skeleton c} {p : Nat} (tail : TailForm r x p)
    {g : Group c.n} (gone : VanishingFusion r x p g) {a : Site c.n} (ha : a ∈ g) :
    Grid.raw .empty x (shifted a p) ≠ .C := by
  intro hit
  obtain ⟨b, hb, missing⟩ := gone.2
  exact missing (forced_fusion_survives tail gone.1 ha hb hit)

/-- Source coordinates of retained crystals, tested in the target after the uniform shift. -/
def ForcedRetained (x : Skeleton c) (p h : Nat) (q : Fin c.n) : Prop :=
  Grid.raw .empty x ⟨h + p, q⟩ = .C

/-- The sites available to an auxiliary component at source layer `h`. -/
def ForcedAvailable (x : Skeleton c) (p h : Nat) (q : Fin c.n) : Prop :=
  ¬ ForcedRetained x p h q ∧ (0 < h → ¬ ForcedRetained x p (h - 1) q) ∧
  ¬ ForcedRetained x p (h + 1) q ∧
  ∀ v, ringAdjacent q v = true → ¬ ForcedRetained x p h v

private theorem retained_origin {r x : Skeleton c} {p : Nat} (tail : TailForm r x p)
    {h : Nat} {q : Fin c.n} (kept : ForcedRetained x p h q) : Grid.raw .empty r ⟨h, q⟩ = .C := by
  have cap : h + p < c.H := raw_crystal_bound x ⟨h + p, q⟩ kept
  have atTarget : x ⟨h + p, cap⟩ q = .C := by simpa [ForcedRetained, Grid.raw, cap] using kept
  obtain ⟨a, rise, ca⟩ := general_tail_crystal_origin tail ⟨h + p, cap⟩ q atTarget
  have row : a.val = h := by change a.val + p = h + p at rise; omega
  have inside : h < c.H := by omega
  simpa [Grid.raw, inside, ← row] using ca

private theorem fusion_horizontal {raw : Raw n Role} {h : Nat} {q v : Fin n}
    (a : raw ⟨h, q⟩ = .C) (b : raw ⟨h, v⟩ = .C) (adj : ringAdjacent q v = true) :
    fused raw ⟨h, v⟩ ⟨h, q⟩ = true := by
  have adj' : ringAdjacent v q = true := by simpa [ringAdjacent, Bool.or_comm] using adj
  simp [fused, connected, a, b, adj']

private theorem fusion_vertical {raw : Raw n Role} {h k : Nat} {q : Fin n}
    (a : raw ⟨h, q⟩ = .C) (b : raw ⟨k, q⟩ = .C) (step : h + 1 = k ∨ k + 1 = h) :
    fused raw ⟨k, q⟩ ⟨h, q⟩ = true := by
  rcases step with eq | eq <;> simp [fused, connected, a, b, eq]

private theorem component_available {r x : Skeleton c} {p h : Nat} (tail : TailForm r x p)
    {g : Group c.n} (gone : VanishingFusion r x p g) {q : Fin c.n} (here : (⟨h, q⟩ : Site c.n) ∈ g) :
    ForcedAvailable x p h q := by
  let raw := Grid.raw Role.empty r
  have ha := fusionGroups_sites_crystal raw c.H gone.1 here
  have within {s : Site c.n} (role : raw s = .C) := raw_crystal_bound r s role
  have excludes {s : Site c.n} (kept : ForcedRetained x p s.z s.q) (edge : fused raw s ⟨h, q⟩ = true) : False := by
    have role := retained_origin tail kept
    have member := fusionGroups_closed_at_edge raw c.H gone.1 here (within role) edge
    exact vanishingFusion_excludes_retained tail gone member kept
  refine ⟨vanishingFusion_excludes_retained tail gone here, ?_, ?_, ?_⟩
  · intro positive hit
    have role := retained_origin tail hit
    exact excludes (s := ⟨h - 1, q⟩) hit (fusion_vertical ha role (Or.inr (by omega)))
  · intro hit
    exact excludes (s := ⟨h + 1, q⟩) hit (fusion_vertical ha (retained_origin tail hit) (Or.inl rfl))
  · intro v adj hit
    exact excludes (s := ⟨h, v⟩) hit (fusion_horizontal ha (retained_origin tail hit) adj)

private theorem fusion_components_disjoint {raw : Raw n Role} {cap : Nat} {g h : Group n}
    (hg : g ∈ fusionGroups raw cap) (hh : h ∈ fusionGroups raw cap)
    {s : Site n} (gs : s ∈ g) (hs : s ∈ h) : g = h := by
  obtain ⟨a, _, eqA⟩ := components_seed _ _ hg
  obtain ⟨b, _, eqB⟩ := components_seed _ _ hh
  subst g; subst h
  exact component_eq_of_shared _ _ (fun a b edge => fused_symmetric raw a b ▸ edge) gs hs

private theorem components_separate_at_layer {x : Skeleton c} {g k : Group c.n} {h : Nat} {u v : Fin c.n}
    (hg : g ∈ fusionGroups (Grid.raw .empty x) c.H) (hk : k ∈ fusionGroups (Grid.raw .empty x) c.H)
    (gMem : (⟨h, u⟩ : Site c.n) ∈ g) (kMem : (⟨h, v⟩ : Site c.n) ∈ k) (diff : g ≠ k) :
    u ≠ v ∧ ringAdjacent u v = false := by
  have miss : (⟨h, v⟩ : Site c.n) ∉ g := fun hit => diff (fusion_components_disjoint hg hk hit kMem)
  refine ⟨fun eq => miss (eq ▸ gMem), Bool.eq_false_iff.mpr ?_⟩
  intro adjacent
  have left := fusionGroups_sites_crystal _ _ hg gMem
  have right := fusionGroups_sites_crystal _ _ hk kMem
  exact miss (fusionGroups_closed_at_edge _ _ hg gMem (raw_crystal_bound x _ right)
    (fusion_horizontal left right adjacent))

/-- An indexed independent set of permitted sites in the circular layer. -/
def ForcedIndependent (allowed : Fin n → Prop) (select : Fin d → Fin n) : Prop :=
  (∀ i, allowed (select i)) ∧ ∀ i j, i ≠ j → select i ≠ select j ∧ ringAdjacent (select i) (select j) = false

private theorem independent_to_list {allowed : Fin n → Prop} {select : Fin d → Fin n}
    (valid : ForcedIndependent allowed select) : ((List.finRange d).map select).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact (List.nodup_finRange d).imp (fun ne eq => (valid.2 _ _ ne).1 eq)

/-- Maximum cardinality of an independent subset of the permitted circular layer. -/
noncomputable def forcedLayerCapacity (allowed : Fin n → Prop) : Nat := by
  classical
  exact ((List.range (n + 1)).filter fun d => decide (∃ pick : Fin d → Fin n, ForcedIndependent allowed pick)).max?.getD 0

private theorem forced_le_capacity {allowed : Fin n → Prop} {pick : Fin d → Fin n}
    (independent : ForcedIndependent allowed pick) : d ≤ forcedLayerCapacity allowed := by
  classical
  have le : ((List.finRange d).map pick).length ≤ (List.finRange n).length :=
    (independent_to_list independent).length_le_of_subset (fun s _ => List.mem_finRange s)
  have fits : d < n + 1 := by simpa using Nat.lt_succ_of_le (by simpa using le : d ≤ n)
  apply List.le_max?_getD_of_mem
  exact List.mem_filter.mpr ⟨List.mem_range.mpr fits, decide_eq_true ⟨pick, independent⟩⟩

/-- Theory VII, Theorem 4.3. One representative per vanishing component fits in the available layer. -/
theorem forced_layer_auxiliary_capacity {r x : Skeleton c} {p h d : Nat} (tail : TailForm r x p)
    (groups : Fin d → Group c.n) (gone : ∀ i, VanishingFusion r x p (groups i))
    (different : ∀ i j, i ≠ j → groups i ≠ groups j)
    (crosses : ∀ i, ∃ q : Fin c.n, (⟨h, q⟩ : Site c.n) ∈ groups i) :
    d ≤ forcedLayerCapacity (ForcedAvailable x p h) := by
  classical
  let choose (i : Fin d) := Classical.choose (crosses i)
  have mem (i : Fin d) : (⟨h, choose i⟩ : Site c.n) ∈ groups i := Classical.choose_spec (crosses i)
  apply forced_le_capacity (pick := choose)
  exact ⟨fun i => component_available tail (gone i) (mem i), fun i j ne =>
    components_separate_at_layer (gone i).1 (gone j).1 (mem i) (mem j) (different i j ne)⟩

local macro "boundsTail%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.TailNormal 0 |>.str "TMAM" |>.str name.getId.toString)

/-- The first `d` sites of the source column consist entirely of ground pins. -/
private def BottomPins (x : Skeleton c) (q : Fin c.n) (d : Nat) : Prop :=
  ∀ z < d, Grid.raw .empty x ⟨z, q⟩ = .P

/-- A ground pin prefix followed immediately by an ordinary cell. -/
def ForcedBottom (x : Skeleton c) (q : Fin c.n) (r : Nat) : Prop :=
  BottomPins x q r ∧ Grid.raw .empty x ⟨r, q⟩ = .N

/-- A recording column has its lowest surviving crystal at source-aligned layer two. -/
def ForcedRecord (x : Skeleton c) (p : Nat) (q : Fin c.n) (r : Nat) : Prop :=
  r < p ∧ ForcedBottom x q r ∧ ForcedRetained x p 2 q ∧
  (∀ z < p + 2, Grid.raw .empty x ⟨z, q⟩ ≠ .C)

private theorem packed_copy {x : Skeleton c} {input : Raw c.n Role} {spec : Nat → Role}
    (q : Fin c.n) (height d : Nat) (fits : c.H ≤ height) (cap : d ≤ c.H)
    (out : x = collapse c .empty id input height [])
    (read : ∀ z < d, input ⟨z, q⟩ = spec z)
    (roles : ∀ z < d, spec z = .P ∨ spec z = .N) :
    ∀ z < d, Grid.raw .empty x ⟨z, q⟩ = spec z := by
  intro z hz
  rw [out, ← read z hz]
  exact (boundsTail% collapse_keeps_packed_column) c input height d q cap fits
    (fun j hj => read j hj ▸ roles j hj) z hz

private theorem bottom_stack {x y : Skeleton c} (q : Fin c.n) (d : Nat) (cap : d ≤ c.H)
    {spec : Nat → Role} (read : ∀ z < d, Grid.raw .empty x ⟨z, q⟩ = spec z)
    (roles : ∀ z < d, spec z = .P ∨ spec z = .N) :
    ∀ z < d, Grid.raw .empty (stack spatial x y) ⟨z, q⟩ = spec z := by
  apply packed_copy q (2 * c.H + 1) d (by omega) cap rfl _ roles
  intro z hz
  have low : z < c.H + 1 := by omega
  rw [show stackInput spatial x y ⟨z, q⟩ = Grid.raw .empty x ⟨z, q⟩ from ite_eq_left low]
  exact read z hz

private theorem bottom_append {x y : Skeleton c} (chain : StackAppend x y) (q : Fin c.n)
    (d : Nat) (cap : d ≤ c.H) {spec : Nat → Role}
    (read : ∀ z < d, Grid.raw .empty x ⟨z, q⟩ = spec z)
    (roles : ∀ z < d, spec z = .P ∨ spec z = .N) :
    ∀ z < d, Grid.raw .empty y ⟨z, q⟩ = spec z := by
  induction chain with
  | refl => exact read
  | step _ _ _ ih => exact bottom_stack q d cap ih roles

private theorem bottom_pin {x : Skeleton c} (q : Fin c.n) (d : Nat) (cap : d + 1 ≤ c.H)
    {spec : Nat → Role} (ground : Grid.raw .empty x ⟨0, q⟩ ≠ .empty)
    (read : ∀ z < d, Grid.raw .empty x ⟨z, q⟩ = spec z)
    (roles : ∀ z < d, spec z = .P ∨ spec z = .N) :
    ∀ z < d + 1, Grid.raw .empty (pin spatial x) ⟨z, q⟩ =
      (if z = 0 then .P else spec (z - 1)) := by
  apply packed_copy q c.H (d + 1) (Nat.le_refl _) cap rfl
  · intro z hz
    cases z with
    | zero => simp [pinInput, spatial, ground]
    | succ z =>
      have before : z < d := by omega
      have notC : Grid.raw .empty x (⟨z, q⟩ : Site c.n) ≠ .C := by
        rw [read z before]
        rcases roles z before with needle | ordinary <;> simp [*]
      have within : (⟨z, q⟩ : Site c.n).z < c.H - 1 := by change z < c.H - 1; omega
      simpa using ((boundsTail% pinInput_keeps_noncrystal) x ⟨z, q⟩ within notC).trans (read z before)
  · intro z hz
    cases z with
    | zero => exact Or.inl rfl
    | succ z => simpa using roles z (show z < d by omega)

private theorem initial_floor_forces_pins {r x : Skeleton c} {p : Nat} (tail : TailForm r x p)
    (q : Fin c.n) (cap : p ≤ c.H) (live : Grid.raw .empty r ⟨0, q⟩ ≠ .empty) : BottomPins x q p := by
  have keepsFloor {a b : Skeleton c} (chain : StackAppend a b)
      (ground : Grid.raw .empty a ⟨0, q⟩ ≠ .empty) : Grid.raw .empty b ⟨0, q⟩ ≠ .empty := by
    induction chain with
    | refl => exact ground
    | @step mid upper prior feed _ ih =>
      have h : Grid.raw .empty mid ⟨0, q⟩ ≠ .empty := ih
      let input := stackInput spatial mid upper
      have same : input ⟨0, q⟩ = Grid.raw .empty mid ⟨0, q⟩ := rfl
      have present : (⟨0, q⟩ : Site c.n) ∈ occupied input (2 * c.H + 1) :=
        (occupied_iff _ _ _).mpr ⟨by change 0 < 2 * c.H + 1; omega, same ▸ h⟩
      obtain ⟨g, hg, hgSite⟩ := adhesionGroups_cover _ _ present
      have fixed : g ∈ stationaryGroups (adhesionGroups input (2 * c.H + 1)) := by
        apply stationaryGroups_greatest _ [g] (by simpa using hg) _ g (by simp)
        intro other mem
        have eq : other = g := by simpa using mem
        subst other
        exact Or.inl (List.any_eq_true.mpr ⟨⟨0, q⟩, hgSite, rfl⟩)
      have origin := (settlement_keeps_fixed input (2 * c.H + 1) [] fixed hgSite)
      exact ((collapse_read_origin c input _ origin c.heightPositive).2.trans same) ▸ h
  induction tail with
  | zero _ => intro z hz; omega
  | @step y k x prior chain ih =>
    have extracted : BottomPins y q k := ih (by omega)
    have yLive : Grid.raw .empty y ⟨0, q⟩ ≠ .empty := by
      by_cases base : k = 0
      · subst k
        cases prior with | zero first => exact keepsFloor first live
      · simp [extracted 0 (by omega)]
    have raised : BottomPins (pin spatial y) q (k + 1) := by
      intro z hz
      have eq := bottom_pin q k cap yLive extracted (fun _ _ => Or.inl rfl) z hz
      simpa using eq
    exact bottom_append chain q (k + 1) cap raised (fun _ _ => Or.inl rfl)

private theorem bottom_record_unique {x : Skeleton c} {q : Fin c.n} {r s : Nat}
    (first : ForcedBottom x q r) (second : ForcedBottom x q s) : r = s := by
  rcases Nat.lt_trichotomy r s with lt | eq | gt
  · have impossible := first.2.symm.trans (second.1 r lt)
    contradiction
  · exact eq
  · have impossible := second.2.symm.trans (first.1 s gt)
    contradiction

/-- If a route suffix begins with a grounded ordinary cell in the recording column,
its pin count is exactly the number of final ground pins beneath that cell. -/
theorem forced_ground_ordinary_clock {a x : Skeleton c} {q : Fin c.n} {k r : Nat}
    (suffix : TailForm a x k) (room : k < c.H) (floor : Grid.raw .empty a ⟨0, q⟩ = .N)
    (record : ForcedBottom x q r) : r = k := by
  have finalBottom : ForcedBottom x q k := by
    clear record
    induction suffix with
    | zero chain =>
      have atFloor := bottom_append chain q 1 c.heightPositive (spec := fun _ => .N)
        (fun z hz => by
          have hz0 : z = 0 := by omega
          simpa only [hz0] using floor) (fun _ _ => Or.inr rfl) 0 (by decide)
      exact ⟨fun _ hz => False.elim (Nat.not_lt_zero _ hz), atFloor⟩
    | @step y k x prior chain ih =>
      have old := ih (by omega)
      let spec (z : Nat) := if z < k then Role.P else Role.N
      have reads (z : Nat) (hz : z < k + 1) : Grid.raw .empty y ⟨z, q⟩ = spec z := by
        by_cases low : z < k
        · simpa [spec, low] using old.1 z low
        · have eq : z = k := by omega
          subst z
          simpa [spec] using old.2
      have live : Grid.raw .empty y ⟨0, q⟩ ≠ .empty := by
        rw [reads 0 (by omega)]
        by_cases pos : 0 < k <;> simp [spec, pos]
      have good (z : Nat) (_ : z < k + 1) : spec z = .P ∨ spec z = .N := by
        by_cases low : z < k <;> simp [spec, low]
      let lifted (z : Nat) := if z = 0 then Role.P else spec (z - 1)
      have raised := bottom_pin q (k + 1) (show k + 1 + 1 ≤ c.H by omega) live reads good
      have roles (z : Nat) (inside : z < k + 1 + 1) : lifted z = .P ∨ lifted z = .N := by
        cases z with
        | zero => exact Or.inl rfl
        | succ z => simpa [lifted] using good z (by omega)
      have new := bottom_append chain q (k + 1 + 1) (by omega) raised roles
      refine ⟨?_, ?_⟩
      · intro z hz
        rw [new z (by omega)]
        cases z with
        | zero => rfl
        | succ z => simp [spec, show z < k by omega]
      · simpa [lifted, spec] using new (k + 1) (by omega)
  exact bottom_record_unique record finalBottom

/-- Theory VII, Theorem 4.1, source column. A legal source has the prefix `. N C`. -/
theorem forced_record_source_prefix {r x : Skeleton c} {p s : Nat} {q : Fin c.n}
    (made : SpatialMake r) (tail : TailForm r x p) (record : ForcedRecord x p q s) :
    Grid.raw .empty r ⟨0, q⟩ = .empty ∧ Grid.raw .empty r ⟨1, q⟩ = .N ∧
    Grid.raw .empty r ⟨2, q⟩ = .C := by
  obtain ⟨less, bottom, retained, noLower⟩ := record
  have cap := raw_crystal_bound x ⟨2 + p, q⟩ retained
  have source := retained_origin tail retained
  have ground : Grid.raw .empty r ⟨0, q⟩ = .empty := by
    apply Classical.byContradiction
    intro live
    have pin := initial_floor_forces_pins tail q (by change 2 + p < c.H at cap; omega) live s less
    have impossible := bottom.2.symm.trans pin
    contradiction
  have noOneC : Grid.raw .empty r ⟨1, q⟩ ≠ .C := by
    intro crystal
    have kept := tail_preserves_bond tail (fusion_vertical source crystal (Or.inr rfl)) retained
    exact noLower (1 + p) (by omega) kept
  have foot := spatialMake_crystalFoot r made 2 (raw_crystal_bound r _ source) q source (by decide)
  refine ⟨ground, ?_, source⟩
  rcases foot with directly | needles | ⟨z, hz, material, _⟩
  · exact (noOneC directly).elim
  · have impossible := ground.symm.trans (needles 0 (by decide))
    contradiction
  · have pos : z ≠ 0 := by intro eq; subst z; rw [ground] at material; contradiction
    have eq : z = 1 := by omega
    exact eq ▸ material

/-- A recorded fusion component at the input to round `j`, before the pin acts. -/
def ForcedPinComponent (start stage : Skeleton c) (j : Nat) (source current : Group c.n) : Prop :=
  source ∈ fusionGroups (Grid.raw .empty start) c.H ∧
  current ∈ pinBroken c (Grid.raw .empty stage) ∧
  (∀ a ∈ source, shifted a (j - 1) ∈ current) ∧
  (∀ b ∈ current, ∃ a ∈ source, b = shifted a (j - 1))

private theorem edge_layers {raw : Raw n Role} {a b : Site n} (edge : fused raw a b = true) :
    (a.q = b.q ∧ (a.z + 1 = b.z ∨ b.z + 1 = a.z)) ∨ a.z = b.z := by
  have roles := raw_fusion_roles edge
  have adj : (a.q = b.q ∧ (a.z + 1 = b.z ∨ b.z + 1 = a.z)) ∨
      a.z = b.z ∧ ringAdjacent a.q b.q = true := by
    simpa [fused, connected, roles.1, roles.2] using edge
  exact adj.imp_right And.left

private theorem group_crosses_layer {r : Skeleton c} {g : Group c.n} {a b : Site c.n}
    (hg : g ∈ fusionGroups (Grid.raw .empty r) c.H) (ha : a ∈ g) (hb : b ∈ g)
    (h : Nat) (lo : a.z < h) (hi : h ≤ b.z) :
    ∃ q : Fin c.n, (⟨h, q⟩ : Site c.n) ∈ g ∧ (⟨h - 1, q⟩ : Site c.n) ∈ g := by
  let raw := Grid.raw Role.empty r
  let domain := (sites c.n c.H).filter fun u => raw u == .C
  have path := fusion_path_between hg ha hb
  have run {s : Site c.n} (path : ConnectedIn domain (fused raw) s b) (member : s ∈ g) (below : s.z < h) :
      ∃ q : Fin c.n, (⟨h, q⟩ : Site c.n) ∈ g ∧ (⟨h - 1, q⟩ : Site c.n) ∈ g := by
    induction path with
    | @seed s _ stop =>
      have eq : s = b := of_decide_eq_true stop
      rw [eq] at below
      omega
    | @step s t _ edge rest ih =>
      have tRole : raw t = .C := (raw_fusion_roles edge).2
      have tMem := fusionGroups_closed_at_edge raw c.H hg member (raw_crystal_bound r t tRole)
        (fused_symmetric raw s t ▸ edge)
      by_cases tLow : t.z < h
      · exact ih tMem tLow
      · obtain ⟨col, inc⟩ := (edge_layers edge).resolve_right (by omega)
        have rows : t.z = h ∧ s.z = h - 1 := by rcases inc with inc | inc <;> omega
        have tEq : t = ⟨h, t.q⟩ := by cases t; exact congrArg (fun z => Site.mk z _) rows.1
        have sEq : s = ⟨h - 1, t.q⟩ := by
          cases s
          simp only [Site.mk.injEq]
          exact ⟨rows.2, col⟩
        exact ⟨t.q, tEq ▸ tMem, sEq ▸ member⟩
  exact run path ha lo

/-- From a genuine top-triggered component with a source contact at row one, obtain the exact
source peak, a row-two representative, and a vertical crystal pair into the peak. -/
theorem forced_auxiliary_peak {start stage : Skeleton c} {j : Nat} {source current : Group c.n}
    (trigger : ForcedPinComponent start stage j source current) (positive : 0 < j)
    (room : j + 3 ≤ c.H) (contact : ∃ q : Fin c.n, (⟨1, q⟩ : Site c.n) ∈ source) :
    (∀ a ∈ source, a.z ≤ c.H - j) ∧
    (∃ q : Fin c.n, (⟨2, q⟩ : Site c.n) ∈ source) ∧
    ∃ q : Fin c.n, (⟨c.H - j, q⟩ : Site c.n) ∈ source ∧
      (⟨c.H - j - 1, q⟩ : Site c.n) ∈ source := by
  obtain ⟨src, broken, forward, backward⟩ := trigger
  obtain ⟨currentGroup, top⟩ := List.mem_filter.mp broken
  obtain ⟨b, hb, high⟩ := List.any_eq_true.mp top
  obtain ⟨a, ha, eq⟩ := backward b hb
  have topRow : b.z = c.H - 1 := beq_iff_eq.mp high
  have peak : a.z = c.H - j := by rw [eq] at topRow; change a.z + (j - 1) = c.H - 1 at topRow; omega
  obtain ⟨q, low⟩ := contact
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have role := fusionGroups_sites_crystal _ _ currentGroup (forward t ht)
    have bound := raw_crystal_bound stage (shifted t (j - 1)) role
    change t.z + (j - 1) < c.H at bound
    omega
  · obtain ⟨col, member, _⟩ := group_crosses_layer src low ha 2 (by change 1 < 2; decide) (by omega)
    exact ⟨col, member⟩
  · exact group_crosses_layer src low ha (c.H - j) (by change 1 < c.H - j; omega) (by omega)

private theorem next_injective (positive : 0 < n) :
    ∀ a b : Fin n, (⟨(a.val + 1) % n, Nat.mod_lt _ positive⟩ : Fin n) =
      ⟨(b.val + 1) % n, Nat.mod_lt _ positive⟩ → a = b := by
  intro a b eq
  have av := a.isLt
  have bv := b.isLt
  have same := congrArg Fin.val eq
  have value (q : Fin n) : (q.val + 1) % n = if q.val + 1 < n then q.val + 1 else 0 := by
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · rw [show q.val + 1 = n from by have := q.isLt; omega, Nat.mod_self]
  change (a.val + 1) % n = (b.val + 1) % n at same
  rw [value a, value b] at same
  apply Fin.ext
  split at same <;> split at same <;> omega

private theorem ring_packing {allowed : Fin n → Prop} {pick : Fin d → Fin n} (wide : 2 ≤ n)
    (independent : ForcedIndependent allowed pick) : 2 * d ≤ n := by
  let next (q : Fin n) : Fin n := ⟨(q.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  let left := (List.finRange d).map pick
  let right := left.map next
  have leftOk : left.Nodup := independent_to_list independent
  have rightOk : right.Nodup := by
    change List.Pairwise (· ≠ ·) (left.map next)
    rw [List.pairwise_map]
    exact leftOk.imp (fun apart eq => apart (next_injective (by omega) _ _ eq))
  have disjoint : ∀ a ∈ left, ∀ b ∈ right, a ≠ b := by
    intro a ah b bh same
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ah
    obtain ⟨v, vh, rfl⟩ := List.mem_map.mp bh
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp vh
    by_cases eq : i = j
    · subst j
      have v := congrArg Fin.val same
      change (pick i).val = ((pick i).val + 1) % n at v
      by_cases wrap : (pick i).val + 1 < n
      · rw [Nat.mod_eq_of_lt wrap] at v; omega
      · have endOfRing : (pick i).val + 1 = n := by have := (pick i).isLt; omega
        rw [endOfRing, Nat.mod_self] at v
        omega
    · have adj : ringAdjacent (pick i) (pick j) = true := by
        rw [same]
        simp [ringAdjacent, next]
      rw [(independent.2 i j eq).2] at adj
      contradiction
  have packed := (List.nodup_append.mpr ⟨leftOk, rightOk, disjoint⟩).length_le_of_subset
    (l₂ := List.finRange n) (fun s _ => List.mem_finRange s)
  simpa [left, right, Nat.two_mul] using packed

/-- A round's source component, with the first-row contact and the exact translated deletion. -/
structure ForcedRelease (start target : Skeleton c) (p j : Nat) (source : Group c.n) : Prop where
  positive : 0 < j
  beforeEnd : j ≤ p
  stage : ∃ stage current, TailForm start stage (j - 1) ∧
    TailForm (pin spatial stage) target (p - j) ∧ ForcedPinComponent start stage j source current
  contact : ∃ q : Fin c.n, (⟨1, q⟩ : Site c.n) ∈ source

private theorem released_fusion {r x : Skeleton c} {p j : Nat} {g : Group c.n}
    (release : ForcedRelease r x p j g) : VanishingFusion r x p g := by
  obtain ⟨stage, current, _, suffix, translated⟩ := release.stage
  obtain ⟨q, contact⟩ := release.contact
  refine ⟨translated.1, ⟨1, q⟩, contact, ?_⟩
  intro survives
  have cap := raw_crystal_bound x _ survives
  have fits : 1 + p < c.H := cap
  have atTarget : x ⟨1 + p, fits⟩ q = .C := by simpa [shifted, Grid.raw, fits] using survives
  obtain ⟨a, rise, kept⟩ := general_tail_crystal_origin suffix ⟨1 + p, fits⟩ q atTarget
  have aligned : a.val = 1 + j := by
    change a.val + (p - j) = 1 + p at rise
    have := release.beforeEnd
    omega
  have hit : Grid.raw .empty (pin spatial stage) ⟨a.val, q⟩ = .C := by simp [Grid.raw, a.isLt, kept]
  have old := (pin_crystal_origin_unbroken stage _ a.isLt hit).2.2 current translated.2.1
  apply old
  have hc := translated.2.2.1 _ contact
  have pos := release.positive
  have eq : (⟨a.val - 1, q⟩ : Site c.n) = shifted ⟨1, q⟩ (j - 1) := by
    simp only [shifted, Site.mk.injEq, and_true]
    omega
  exact eq ▸ hc

/-- In a certified release the input loses a fusion component with a vertical pair at the top. -/
theorem forced_release_is_D {r x : Skeleton c} {p j : Nat} {g : Group c.n}
    (release : ForcedRelease r x p j g) (room : p + 3 ≤ c.H) :
    ∃ stage current, TailForm r stage (j - 1) ∧ TailForm (pin spatial stage) x (p - j) ∧
      current ∈ pinBroken c (Grid.raw .empty stage) ∧ ∃ q : Fin c.n,
        (⟨c.H - 1, q⟩ : Site c.n) ∈ current ∧ (⟨c.H - 2, q⟩ : Site c.n) ∈ current := by
  obtain ⟨stage, current, prior, suffix, trigger⟩ := release.stage
  have positive := release.positive
  have below := release.beforeEnd
  obtain ⟨_, _, q, head, under⟩ := forced_auxiliary_peak trigger positive (by omega) release.contact
  have a := trigger.2.2.1 _ head
  have b := trigger.2.2.1 _ under
  exact ⟨stage, current, prior, suffix, trigger.2.1, q,
    by simpa [shifted, show c.H - j + (j - 1) = c.H - 1 by omega] using a,
    by simpa [shifted, show c.H - j - 1 + (j - 1) = c.H - 2 by omega] using b⟩

/-- The source peaks distinguish components deleted on different pin rounds. -/
theorem forced_releases_distinct {r x : Skeleton c} {p i j : Nat} {g h : Group c.n}
    (first : ForcedRelease r x p i g) (second : ForcedRelease r x p j h)
    (room : p + 3 ≤ c.H) (diff : i ≠ j) : g ≠ h := by
  intro same
  subst h
  obtain ⟨_, _, _, _, trigI⟩ := first.stage
  obtain ⟨_, _, _, _, trigJ⟩ := second.stage
  have isLe := first.beforeEnd
  have jsLe := second.beforeEnd
  obtain ⟨boundI, _, q, hi, _⟩ := forced_auxiliary_peak trigI first.positive (by omega) first.contact
  obtain ⟨boundJ, _, u, hj, _⟩ := forced_auxiliary_peak trigJ second.positive (by omega) second.contact
  have leIJ : c.H - i ≤ c.H - j := boundJ _ hi
  have leJI : c.H - j ≤ c.H - i := boundI _ hj
  omega

/-- The recording column is empty on the floor at every route split before its landing round. -/
theorem forced_record_floor_empty_before {a x : Skeleton c} {p j s : Nat} {q : Fin c.n}
    (suffix : TailForm a x (p - j)) (record : ForcedRecord x p q s) (early : j < p - s) :
    Grid.raw .empty a ⟨0, q⟩ = .empty := by
  apply Classical.byContradiction
  intro live
  have room : 2 + p < c.H := raw_crystal_bound x ⟨2 + p, q⟩ record.2.2.1
  have pin := initial_floor_forces_pins suffix q (by omega) live s (by omega)
  exact Role.noConfusion (record.2.1.2.symm.trans pin)

/-- A stack suffix from a controlled grid preserves the floor below any surviving crystal. -/
theorem forced_controlled_stack_preserves_floor {a x : Skeleton c} (stable : K a) (stack : StackAppend a x)
    (q : Fin c.n) (z : Fin c.H) (crystal : x z q = .C) :
    Grid.raw .empty a ⟨0, q⟩ = Grid.raw .empty x ⟨0, q⟩ := by
  obtain ⟨cut, _, exactPrefix, allCrystals⟩ := stackAppend_columnPrefix stable stack q
  have below : 0 < cut := Nat.lt_of_le_of_lt (Nat.zero_le z.val) (allCrystals z crystal)
  have atFloor := exactPrefix ⟨0, c.heightPositive⟩
  simpa [Grid.raw, c.heightPositive, below] using atFloor

/-- The landing round is determined by its suffix, once the pin output contains the ground cell. -/
theorem forced_release_round {r x : Skeleton c} {p j s : Nat} {g : Group c.n} {q : Fin c.n}
    (release : ForcedRelease r x p j g) (bottom : ForcedRecord x p q s)
    (ground : ∀ stage current, TailForm r stage (j - 1) →
      ForcedPinComponent r stage j g current → Grid.raw .empty (pin spatial stage) ⟨0, q⟩ = .N) :
    j = p - s := by
  obtain ⟨stage, current, prior, suffix, picked⟩ := release.stage
  have room := raw_crystal_bound x ⟨2 + p, q⟩ bottom.2.2.1
  have count := forced_ground_ordinary_clock suffix (by change 2 + p < c.H at room; omega)
    (ground stage current prior picked) bottom.2.1
  have := release.beforeEnd
  omega

/-- The packing conclusion of Theory VII, Theorem 4.2, from the physical release
certificates and separation of the recording columns. -/
theorem forced_record_width_of_releases {r x : Skeleton c} {p m : Nat} (tail : TailForm r x p)
    (wide : 2 ≤ c.n) (room : p + 3 ≤ c.H) (cols : Fin m → Fin c.n) (bottom : Fin m → Nat)
    (record : ∀ i, ForcedRecord x p (cols i) (bottom i))
    (distinct : ∀ i j, i ≠ j → bottom i ≠ bottom j)
    (separate : ∀ i j, i ≠ j → cols i ≠ cols j ∧ ringAdjacent (cols i) (cols j) = false)
    (source : Fin m → Group c.n) (release : ∀ i, ForcedRelease r x p (p - bottom i) (source i)) :
    4 * m ≤ c.n ∧ m ≤ forcedLayerCapacity (ForcedAvailable x p 2) := by
  classical
  have events (i j : Fin m) (ne : i ≠ j) : p - bottom i ≠ p - bottom j := by
    have bi := (record i).1
    have bj := (record j).1
    have diff := distinct i j ne
    omega
  have disjoint (i j : Fin m) (ne : i ≠ j) := forced_releases_distinct (release i) (release j) room (events i j ne)
  have gone (i : Fin m) := released_fusion (release i)
  have cross (i : Fin m) : ∃ q : Fin c.n, (⟨2, q⟩ : Site c.n) ∈ source i := by
    obtain ⟨_, _, _, _, trig⟩ := (release i).stage
    exact (forced_auxiliary_peak trig (release i).positive (by have := (release i).beforeEnd; omega) (release i).contact).2.1
  refine ⟨?_, forced_layer_auxiliary_capacity tail source gone disjoint cross⟩
  let aux (i : Fin m) := Classical.choose (cross i)
  have mem (i : Fin m) : (⟨2, aux i⟩ : Site c.n) ∈ source i := Classical.choose_spec (cross i)
  have permitted (i : Fin m) := component_available tail (gone i) (mem i)
  have mixed (i j : Fin m) : aux i ≠ cols j ∧ ringAdjacent (aux i) (cols j) = false := by
    have retained := (record j).2.2.1
    exact ⟨fun eq => (permitted i).1 (eq.symm ▸ retained),
      Bool.eq_false_iff.mpr (fun bond => (permitted i).2.2.2 _ bond retained)⟩
  have auxSep (i j : Fin m) (ne : i ≠ j) := components_separate_at_layer
    (gone i).1 (gone j).1 (mem i) (mem j) (disjoint i j ne)
  let selected : Fin (m + m) → Fin c.n := Fin.addCases (motive := fun _ => Fin c.n) cols aux
  have independent : ForcedIndependent (fun _ => True) selected := by
    refine ⟨fun _ => trivial, ?_⟩
    intro a b ne
    induction a using Fin.addCases <;> induction b using Fin.addCases <;>
      simp only [selected, Fin.addCases_left, Fin.addCases_right] at *
    · exact separate _ _ (fun eq => ne (congrArg (Fin.castAdd m) eq))
    · apply And.intro
      · exact (mixed _ _).1.symm
      · rename_i i j
        simpa [ringAdjacent, Bool.or_comm] using (mixed j i).2
    · exact mixed _ _
    · exact auxSep _ _ (fun eq => ne (congrArg (Fin.natAdd m) eq))
  have bound := ring_packing wide independent
  omega

/-- With one column, a singleton is independent in the distinct-vertex convention. -/
theorem forced_full_capacity_one : forcedLayerCapacity (n := 1) (fun _ => True) = 1 := by
  classical
  apply Nat.le_antisymm
  · unfold forcedLayerCapacity
    cases h : ((List.range (1 + 1)).filter fun d =>
        decide (∃ pick : Fin d → Fin 1, ForcedIndependent (fun _ => True) pick)).max? with
    | none => simp
    | some value =>
      have fit := List.mem_range.mp (List.mem_filter.mp (List.max?_mem h)).1
      simpa using (show value ≤ 1 by omega)
  · exact forced_le_capacity (pick := fun i : Fin 1 => i)
      ⟨fun _ => trivial, fun i j ne => (ne (Fin.ext (by have := i.isLt; have := j.isLt; omega))).elim⟩

/-- The full ring has capacity `⌊n/2⌋` once the ring has at least two vertices. -/
theorem forced_full_capacity {n : Nat} (wide : 2 ≤ n) :
    forcedLayerCapacity (n := n) (fun _ => True) = n / 2 := by
  classical
  apply Nat.le_antisymm
  · unfold forcedLayerCapacity
    cases h : ((List.range (n + 1)).filter fun d =>
        decide (∃ pick : Fin d → Fin n, ForcedIndependent (fun _ => True) pick)).max? with
    | none => simp
    | some d =>
      obtain ⟨pick, independent⟩ := of_decide_eq_true (List.mem_filter.mp (List.max?_mem h)).2
      have packed := ring_packing wide independent
      simpa using (show d ≤ n / 2 by omega)
  · let pick (i : Fin (n / 2)) : Fin n := ⟨2 * i.val, by have := i.isLt; omega⟩
    apply forced_le_capacity (pick := pick)
    refine ⟨fun _ => trivial, fun i j ne => ⟨?_, ?_⟩⟩
    · intro eq
      apply ne
      have same := congrArg Fin.val eq
      apply Fin.ext
      change 2 * i.val = 2 * j.val at same
      omega
    · have hi : 2 * i.val + 1 < n := by have := i.isLt; omega
      have hj : 2 * j.val + 1 < n := by have := j.isLt; omega
      simp only [ringAdjacent, pick, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, Bool.or_eq_false_iff,
        beq_eq_false_iff_ne]
      exact ⟨by omega, by omega⟩

end TMAM
