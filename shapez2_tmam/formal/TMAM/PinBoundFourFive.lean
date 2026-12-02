import TMAM.Solver4

namespace TMAM

private theorem fusion_path (raw : Raw n Role) (height : Nat) {g : Group n}
    (group : g ∈ fusionGroups raw height) {a b : Site n} (ha : a ∈ g) (hb : b ∈ g) :
    ConnectedIn ((sites n height).filter fun p => raw p == .C) (fused raw) a b := by
  let domain := (sites n height).filter fun p => raw p == .C
  obtain ⟨seed, _, identity⟩ := components_seed domain (fused raw) group
  subst g
  have ap : ConnectedIn domain (fused raw) a seed := (reach_iff _ _ _ _).mp ha
  have bp : ConnectedIn domain (fused raw) b seed := (reach_iff _ _ _ _).mp hb
  exact connectedIn_trans ap (connectedIn_symm (fun p q h => fused_symmetric raw p q ▸ h) bp)

private theorem broken_meets_row (x : Skeleton c) (row : Nat) {g : Group c.n}
    (broken : g ∈ pinBroken c (Grid.raw .empty x)) (below : ∃ p ∈ g, p.z ≤ row)
    (bound : row ≤ c.H - 1) : ∃ p ∈ g, p.z = row := by
  let raw := Grid.raw Role.empty x
  obtain ⟨group, reachesTop⟩ := List.mem_filter.mp broken
  obtain ⟨a, ha, alow⟩ := below
  obtain ⟨b, hb, btop⟩ := List.any_eq_true.mp reachesTop
  have blevel : b.z = c.H - 1 := by simpa using btop
  have path := fusion_path raw c.H group ha hb
  unfold ConnectedIn at path
  clear broken reachesTop hb btop
  induction path with
  | seed _ atB =>
    have level := congrArg Site.z (of_decide_eq_true atB)
    exact ⟨_, ha, by omega⟩
  | @step p q _ edge tail ih =>
    by_cases level : p.z = row
    · exact ⟨p, ha, level⟩
    have next : q.z ≤ row := by
      have bond := fused_connected raw p q edge
      simp only [connected, Bool.or_eq_true_iff, Bool.and_eq_true_iff, beq_iff_eq] at bond
      rcases bond with ⟨_, up | down⟩ | ⟨⟨_, same⟩, _⟩ <;> omega
    have valid : q.z < c.H := by
      obtain ⟨z, hz, inRow⟩ := List.mem_flatMap.mp (List.mem_filter.mp (reaches_domain tail)).1
      obtain ⟨_, _, atQ⟩ := List.mem_map.mp inRow
      exact congrArg Site.z atQ ▸ List.mem_range.mp hz
    exact ih (fusionGroups_closed_at_edge raw c.H group ha valid (fused_symmetric raw p q ▸ edge)) next

private theorem broken_band_boundary (x : Skeleton (FourConfig H positive)) (row : Nat)
    (room : row + 1 < H) (retained : Grid.raw .empty (pin spatial x) ⟨row + 1, 0⟩ = .C)
    {g : Group 4} (broken : g ∈ pinBroken _ (Grid.raw .empty x)) {p : Site 4} (hp : p ∈ g)
    (atRow : p.z = row) : p = ⟨row, 2⟩ := by
  let raw := Grid.raw Role.empty x
  obtain ⟨_, live, kept⟩ := pin_crystal_origin_unbroken x ⟨row + 1, 0⟩ room retained
  change raw ⟨row, 0⟩ = .C at live
  have outside : (⟨row, 0⟩ : Site 4) ∉ g := kept g broken
  have group := (List.mem_filter.mp broken).1
  rcases p with ⟨z, q⟩
  change z = row at atRow
  subst z
  have crystal := fusionGroups_sites_crystal raw H group hp
  have cols : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide +kernel
  rcases cols q with rfl | rfl | rfl | rfl
  · exact (outside hp).elim
  · exact (outside (fusionGroups_closed_at_edge raw H group hp (show row < H by omega)
      (by simp [fused, connected, live, crystal] <;> decide +kernel))).elim
  · rfl
  · exact (outside (fusionGroups_closed_at_edge raw H group hp (show row < H by omega)
      (by simp [fused, connected, live, crystal] <;> decide +kernel))).elim

/-- A low deletion beneath a retained crystal uses the opposite column at the retained row. -/
theorem four_pin_low_deletion_opposite (x : Skeleton (FourConfig H positive)) (row : Nat)
    (within : row + 1 < H) (retained : Grid.raw .empty (pin spatial x) ⟨row + 1, 0⟩ = .C)
    {g : Group 4} (broken : g ∈ pinBroken _ (Grid.raw .empty x)) (low : ∃ p ∈ g, p.z ≤ row) :
    (⟨row, 2⟩ : Site 4) ∈ g ∧ Grid.raw .empty (pin spatial x) ⟨row + 1, 2⟩ ≠ .C := by
  obtain ⟨p, member, level⟩ := broken_meets_row x row broken low (show row ≤ H - 1 by omega)
  have eq := broken_band_boundary x row within retained broken member level
  have opposite := eq ▸ member
  exact ⟨opposite, fun present =>
    (pin_crystal_origin_unbroken x ⟨row + 1, 2⟩ within present).2.2 g broken opposite⟩

def crystalBand (raw : Raw n Role) (row : Nat) : List (Site n) :=
  (occupied raw (row + 1)).filter fun p => raw p == .C

private theorem mem_crystalBand (raw : Raw n Role) (row : Nat) (p : Site n) :
    p ∈ crystalBand raw row ↔ p.z ≤ row ∧ raw p = .C := by
  rw [crystalBand, List.mem_filter, occupied_iff]
  constructor
  · rintro ⟨⟨bound, _⟩, value⟩
    exact ⟨Nat.le_of_lt_succ bound, beq_iff_eq.mp value⟩
  · rintro ⟨bound, rflRaw⟩
    exact ⟨⟨Nat.lt_succ_of_le bound, by simp [rflRaw]⟩, beq_iff_eq.mpr rflRaw⟩

def pinDeletes (x : Skeleton c) (p : Site c.n) : Prop :=
  ∃ g ∈ pinBroken c (Grid.raw .empty x), p ∈ g

private theorem pin_input_raise_of_unbroken (x : Skeleton c) (p : Site c.n)
    (room : p.z + 1 < c.H) (kept : ¬ pinDeletes x p) :
    pinInput spatial x {p with z := p.z + 1} = Grid.raw .empty x p := by
  let raw := Grid.raw Role.empty x
  have intact : ((pinBroken c raw).any (·.contains p)) = false := by
    cases hit : (pinBroken c raw).any (·.contains p) with
    | false => rfl
    | true =>
      obtain ⟨g, hg, member⟩ := List.any_eq_true.mp hit
      exact (kept ⟨g, hg, by simpa using member⟩).elim
  rcases p with ⟨z, q⟩
  change (if z < c.H - 1 && !(pinBroken c raw).any (·.contains ⟨z, q⟩) then raw ⟨z, q⟩ else .empty) = raw ⟨z, q⟩
  rw [intact]
  have below : z < c.H - 1 := by change z + 1 < c.H at room; omega
  simp [below]

private theorem pin_noncrystal_unbroken (x : Skeleton c) (p : Site c.n)
    (material : Grid.raw .empty x p ≠ .C) : ¬ pinDeletes x p := by
  rintro ⟨g, broken, member⟩
  exact material (fusionGroups_sites_crystal _ _ (List.mem_filter.mp broken).1 member)

private theorem fusion_closed_along_band (raw : Raw n Role) (height row : Nat) (room : row < height)
    {g : Group n} (group : g ∈ fusionGroups raw height) {p a : Site n}
    (path : ConnectedIn (crystalBand raw row) (fused raw) p a) (base : a ∈ g) : p ∈ g := by
  unfold ConnectedIn at path
  induction path with
  | seed _ eq => exact (of_decide_eq_true eq).symm ▸ base
  | @step p q live edge _ ih =>
    exact fusionGroups_closed_at_edge raw height group ih
      (Nat.lt_of_le_of_lt ((mem_crystalBand raw row p).mp live).1 room) edge

private theorem fused_layer_step (raw : Raw n Role) {a b : Site n} (edge : fused raw a b = true) :
    b.z ≤ a.z + 1 ∧ (a.z < b.z → a.q = b.q) := by
  have bond := fused_connected raw a b edge
  simp only [connected, Bool.or_eq_true_iff, Bool.and_eq_true_iff, beq_iff_eq] at bond
  rcases bond with ⟨⟨⟨_, _⟩, col⟩, up | down⟩ | ⟨⟨_, row⟩, _⟩
  · exact ⟨by omega, fun _ => col⟩
  · exact ⟨by omega, fun h => by omega⟩
  · exact ⟨by omega, fun h => by omega⟩

/-- With a retained crystal in column zero, the low deletion mask is its opposite crystal's low-band component. -/
theorem four_low_deletion_local (x : Skeleton (FourConfig H positive)) (row : Nat)
    (room : row + 1 < H) (retained : Grid.raw .empty (pin spatial x) ⟨row + 1, 0⟩ = .C)
    (deletes : ∃ a : Site 4, a.z ≤ row ∧ pinDeletes x a) (p : Site 4) (low : p.z ≤ row) :
    pinDeletes x p ↔ ConnectedIn (crystalBand (Grid.raw .empty x) row) (fused (Grid.raw .empty x)) p ⟨row, 2⟩ := by
  let raw := Grid.raw Role.empty x
  let anchor : Site 4 := ⟨row, 2⟩
  constructor
  · rintro ⟨g, broken, member⟩
    have group := (List.mem_filter.mp broken).1
    have anchorMem : anchor ∈ g := (four_pin_low_deletion_opposite x row room retained broken ⟨p, member, low⟩).1
    have path := fusion_path raw H group member anchorMem
    unfold ConnectedIn at path ⊢
    induction path with
    | @seed a _ eq =>
      have aligned : a = anchor := of_decide_eq_true eq
      subst a
      exact .seed ((mem_crystalBand raw row anchor).mpr ⟨Nat.le_refl _,
        fusionGroups_sites_crystal raw H group member⟩) eq
    | @step a b _ edge rest ih =>
      have inBand := (mem_crystalBand raw row a).mpr ⟨low, fusionGroups_sites_crystal raw H group member⟩
      by_cases atRow : a.z = row
      · exact .seed inBand (by simpa [anchor] using broken_band_boundary x row room retained broken member atRow)
      · have bLow : b.z ≤ row := by have := (fused_layer_step raw edge).1; omega
        have inHeight : b.z < H := by omega
        have bMem := fusionGroups_closed_at_edge raw H group member inHeight (fused_symmetric raw a b ▸ edge)
        exact .step inBand edge (ih bLow bMem)
  · intro path
    obtain ⟨a, aLow, g, broken, member⟩ := deletes
    have group := (List.mem_filter.mp broken).1
    have anchorMem : anchor ∈ g := (four_pin_low_deletion_opposite x row room retained broken ⟨a, member, aLow⟩).1
    exact ⟨g, broken, fusion_closed_along_band raw H row (show row < H by omega) group path anchorMem⟩

private theorem tower_breaks (w : Skeleton (FourConfig H positive)) (row : Nat)
    (room : row + 1 < H) (anchor : Grid.raw .empty w ⟨row, 2⟩ = .C)
    (tower : ∀ z q, row < z.val → w z q = if q = 2 then .C else .empty) :
    ∃ g ∈ pinBroken _ (Grid.raw .empty w), ∀ z, row ≤ z → z < H → (⟨z, 2⟩ : Site 4) ∈ g := by
  let raw := Grid.raw Role.empty w
  let full := (sites 4 H).filter fun p => raw p == .C
  have live : (⟨row, 2⟩ : Site 4) ∈ full := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_flatMap.mpr ⟨row, List.mem_range.mpr (show row < H by omega),
      List.mem_map.mpr ⟨2, by simp, rfl⟩⟩, beq_iff_eq.mpr anchor⟩
  obtain ⟨g, group, baseMem⟩ := components_cover full (fused raw) live
  have high (z : Nat) (inside : z < H) (above : row < z) : raw ⟨z, 2⟩ = .C := by
    simpa [raw, Grid.raw, inside] using tower ⟨z, inside⟩ 2 above
  have includes (z : Nat) (lo : row ≤ z) (hi : z < H) : (⟨z, 2⟩ : Site 4) ∈ g := by
    induction z with
    | zero =>
      have zero : row = 0 := by omega
      simpa [zero] using baseMem
    | succ z ih =>
      by_cases eq : row = z + 1
      · simpa [eq] using baseMem
      · have zlo : row ≤ z := by omega
        have current := high (z + 1) hi (by omega)
        have prior : raw ⟨z, 2⟩ = .C := by
          by_cases equal : z = row
          · simpa [equal] using anchor
          · exact high z (by omega) (by omega)
        exact fusionGroups_closed_at_edge raw H group (ih zlo (by omega)) hi
          (by simp [fused, connected, current, prior])
  have top := includes (H - 1) (by omega) (by omega)
  exact ⟨g, List.mem_filter.mpr ⟨group, List.any_eq_true.mpr ⟨⟨H - 1, 2⟩, top, by simp⟩⟩, includes⟩

private theorem tower_deletion_local (w : Skeleton (FourConfig H positive)) (row : Nat)
    (room : row + 1 < H) (anchor : Grid.raw .empty w ⟨row, 2⟩ = .C)
    (tower : ∀ z q, row < z.val → w z q = if q = 2 then .C else .empty)
    (p : Site 4) (low : p.z ≤ row) :
    pinDeletes w p ↔ ConnectedIn (crystalBand (Grid.raw .empty w) row) (fused (Grid.raw .empty w)) p ⟨row, 2⟩ := by
  let raw := Grid.raw Role.empty w
  let base : Site 4 := ⟨row, 2⟩
  have highRole (z : Nat) (inside : z < H) (above : row < z) (q : Fin 4) :
      raw ⟨z, q⟩ = if q = 2 then .C else .empty := by
    simpa [raw, Grid.raw, inside] using tower ⟨z, inside⟩ q above
  constructor
  · rintro ⟨g, broken, pMem⟩
    obtain ⟨group, top⟩ := List.mem_filter.mp broken
    obtain ⟨b, bMem, bLevel⟩ := List.any_eq_true.mp top
    have target : b.z = H - 1 := beq_iff_eq.mp bLevel
    have path := fusion_path raw H group pMem bMem
    unfold ConnectedIn at path ⊢
    induction path with
    | seed _ finish =>
      have eq := congrArg Site.z (of_decide_eq_true finish)
      omega
    | @step a v _ edge rest ih =>
      have member := (mem_crystalBand raw row a).mpr ⟨low, fusionGroups_sites_crystal raw H group pMem⟩
      have vLive := List.mem_filter.mp (reaches_domain rest)
      obtain ⟨z, hz, rowMem⟩ := List.mem_flatMap.mp vLive.1
      obtain ⟨q, _, same⟩ := List.mem_map.mp rowMem
      have inside : v.z < H := congrArg Site.z same ▸ List.mem_range.mp hz
      by_cases vLow : v.z ≤ row
      · have vMem := fusionGroups_closed_at_edge raw H group pMem inside (fused_symmetric raw a v ▸ edge)
        exact .step member edge (ih vLow vMem)
      · have level := (fused_layer_step raw edge).1
        have atRow : a.z = row := by omega
        have col := (fused_layer_step raw edge).2 (show a.z < v.z by omega)
        have role : raw v = .C := beq_iff_eq.mp vLive.2
        have vCol : v.q = 2 := by
          cases v with
          | mk zv qv =>
            have above : row < zv := Nat.lt_of_not_ge vLow
            rw [highRole zv inside above qv] at role
            split at role
            · assumption
            · contradiction
        have eq : a = base := by cases a; simp_all [base]
        exact .seed member (by simp [eq, base])
  · intro path
    obtain ⟨g, broken, includes⟩ := tower_breaks w row room anchor tower
    exact ⟨g, broken, fusion_closed_along_band raw H row (show row < H by omega)
      (List.mem_filter.mp broken).1 path (includes row (Nat.le_refl _) (by omega))⟩

private theorem crystalBand_transport (a b : Raw n Role) (row : Nat)
    (same : ∀ p, p.z ≤ row → a p = b p) {p q : Site n}
    (path : ConnectedIn (crystalBand a row) (fused a) p q) :
    ConnectedIn (crystalBand b row) (fused b) p q := by
  have keep (p : Site n) (live : p ∈ crystalBand a row) : p ∈ crystalBand b row := by
    obtain ⟨low, value⟩ := (mem_crystalBand a row p).mp live
    exact (mem_crystalBand b row p).mpr ⟨low, (same p low).symm.trans value⟩
  apply reaches_map _ _ _ _ _ _ id keep _ _ path
  · intro p hp q hq edge
    simpa only [id_eq, fused, connected, ← same p ((mem_crystalBand a row p).mp hp).1,
      ← same q ((mem_crystalBand a row q).mp hq).1] using edge
  · intro p hp finish
    exact .seed (keep p hp) finish

private theorem crystalBand_raise_iff (a b : Raw n Role) (row : Nat)
    (floor : ∀ q, b ⟨0, q⟩ ≠ .C) (reads : ∀ p : Site n, p.z ≤ row → b {p with z := p.z + 1} = a p)
    (p q : Site n) :
    ConnectedIn (crystalBand a row) (fused a) p q ↔
      ConnectedIn (crystalBand b (row + 1)) (fused b) {p with z := p.z + 1} {q with z := q.z + 1} := by
  let up (p : Site n) : Site n := {p with z := p.z + 1}
  let down (p : Site n) : Site n := {p with z := p.z - 1}
  have read (p : Site n) (low : p.z ≤ row) : b (up p) = a p := reads p low
  have lift (p : Site n) (mem : p ∈ crystalBand a row) : up p ∈ crystalBand b (row + 1) := by
    obtain ⟨low, crystal⟩ := (mem_crystalBand a row p).mp mem
    exact (mem_crystalBand b (row + 1) _).mpr ⟨Nat.succ_le_succ low, (read p low).trans crystal⟩
  have pos (p : Site n) (mem : p ∈ crystalBand b (row + 1)) : 0 < p.z := by
    apply Nat.pos_of_ne_zero
    intro zero
    have role := ((mem_crystalBand b (row + 1) p).mp mem).2
    cases p
    simp_all
  have undo (p : Site n) : down (up p) = p := by cases p; simp [down, up]
  have undo' (p : Site n) (mem : p ∈ crystalBand b (row + 1)) : up (down p) = p := by
    have nonzero := pos p mem
    rcases p with ⟨z, q⟩
    change 0 < z at nonzero
    cases z with
    | zero => cases nonzero
    | succ z => simp [up, down]
  have lower (p : Site n) (mem : p ∈ crystalBand b (row + 1)) : down p ∈ crystalBand a row := by
    obtain ⟨low, crystal⟩ := (mem_crystalBand b (row + 1) p).mp mem
    have earlier : (down p).z ≤ row := by change p.z - 1 ≤ row; omega
    have value := read (down p) earlier
    rw [undo' p mem] at value
    exact (mem_crystalBand a row _).mpr ⟨earlier, value.symm.trans crystal⟩
  have edges (p q : Site n) (hp : p.z ≤ row) (hq : q.z ≤ row) : fused b (up p) (up q) = fused a p q := by
    simp only [fused, connected, read p hp, read q hq]
    simp [up, ← Nat.succ_eq_add_one]
  constructor
  · intro path
    apply reaches_map _ _ _ _ _ _ up lift _ _ path
    · intro u hu v hv edge
      rwa [edges u v ((mem_crystalBand a row u).mp hu).1 ((mem_crystalBand a row v).mp hv).1]
    · intro u hu seed
      have eq : u = q := of_decide_eq_true seed
      exact .seed (lift u hu) (by subst u; exact decide_eq_true (show up q = _ from rfl))
  · intro path
    have back : ConnectedIn (crystalBand a row) (fused a) (down (up p)) q := by
      apply reaches_map _ _ _ _ _ _ down lower _ _ path
      · intro u hu v hv edge
        have ru := ((mem_crystalBand a row (down u)).mp (lower u hu)).1
        have rv := ((mem_crystalBand a row (down v)).mp (lower v hv)).1
        rwa [← edges (down u) (down v) ru rv, undo' u hu, undo' v hv]
      · intro u hu seed
        have eq : u = up q := of_decide_eq_true seed
        exact .seed (lower u hu) (by simp [eq, undo])
    rwa [undo] at back

/-- Shifting the low band up under a noncrystalline floor preserves the first deletion mask. -/
theorem four_prelift_tower_deletion {x w : Skeleton (FourConfig H positive)} (room : 3 < H)
    (retained : Grid.raw .empty (pin spatial x) ⟨2, 0⟩ = .C)
    (deletes : ∃ a : Site 4, a.z ≤ 1 ∧ pinDeletes x a)
    (floor : ∀ q, Grid.raw .empty w ⟨0, q⟩ ≠ .C)
    (reads : ∀ p : Site 4, p.z ≤ 1 → Grid.raw .empty w {p with z := p.z + 1} = Grid.raw .empty x p)
    (tower : ∀ z q, 2 < z.val → w z q = if q = 2 then .C else .empty)
    (p : Site 4) (low : p.z ≤ 1) : pinDeletes w {p with z := p.z + 1} ↔ pinDeletes x p := by
  obtain ⟨a, aLow, g, bad, member⟩ := deletes
  have base := (four_pin_low_deletion_opposite x 1 (show 2 < H by omega) retained bad ⟨a, member, aLow⟩).1
  have material := fusionGroups_sites_crystal _ H (List.mem_filter.mp bad).1 base
  have raised : Grid.raw .empty w ⟨2, 2⟩ = .C := (reads ⟨1, 2⟩ (show 1 ≤ 1 by decide)).trans material
  rw [tower_deletion_local w 2 room raised tower _ (Nat.succ_le_succ low),
    four_low_deletion_local x 1 (show 2 < H by omega) retained ⟨a, aLow, g, bad, member⟩ p low]
  exact (crystalBand_raise_iff _ _ 1 floor reads p ⟨1, 2⟩).symm

/-- The raised deleting slot feeds exactly the shifted original material on rows two and three. -/
theorem four_prelift_tower_pinInput {x w : Skeleton (FourConfig H positive)} (room : 3 < H)
    (retained : Grid.raw .empty (pin spatial x) ⟨2, 0⟩ = .C)
    (deletes : ∃ a : Site 4, a.z ≤ 1 ∧ pinDeletes x a)
    (floor : ∀ q, Grid.raw .empty w ⟨0, q⟩ ≠ .C)
    (reads : ∀ p : Site 4, p.z ≤ 1 → Grid.raw .empty w {p with z := p.z + 1} = Grid.raw .empty x p)
    (tower : ∀ z q, 2 < z.val → w z q = if q = 2 then .C else .empty)
    (z : Nat) (q : Fin 4) (low : z ≤ 1) :
    pinInput spatial w ⟨z + 2, q⟩ = pinInput spatial x ⟨z + 1, q⟩ := by
  have deletesSame := four_prelift_tower_deletion room retained deletes floor reads tower ⟨z, q⟩ low
  by_cases broken : pinDeletes x ⟨z, q⟩
  · obtain ⟨gx, badX, pX⟩ := broken
    obtain ⟨gw, badW, pW⟩ := deletesSame.mpr ⟨gx, badX, pX⟩
    have hitX : ((pinBroken (FourConfig H positive) (Grid.raw .empty x)).any (·.contains ⟨z, q⟩)) = true :=
      List.any_eq_true.mpr ⟨gx, badX, by simpa using pX⟩
    have hitW : ((pinBroken (FourConfig H positive) (Grid.raw .empty w)).any (·.contains ⟨z + 1, q⟩)) = true :=
      List.any_eq_true.mpr ⟨gw, badW, by simpa using pW⟩
    change (if z + 1 < H - 1 && !(pinBroken (FourConfig H positive) (Grid.raw .empty w)).any (·.contains ⟨z + 1, q⟩) then
        Grid.raw .empty w ⟨z + 1, q⟩ else .empty) =
      (if z < H - 1 && !(pinBroken (FourConfig H positive) (Grid.raw .empty x)).any (·.contains ⟨z, q⟩) then
        Grid.raw .empty x ⟨z, q⟩ else .empty)
    simp only [hitW, hitX, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
  · have keepsW : ¬ pinDeletes w ⟨z + 1, q⟩ := fun bad => broken (deletesSame.mp bad)
    rw [pin_input_raise_of_unbroken w ⟨z + 1, q⟩ (show z + 2 < H by omega) keepsW,
      pin_input_raise_of_unbroken x ⟨z, q⟩ (show z + 1 < H by omega) broken]
    exact reads ⟨z, q⟩ low

/-- Replacing the upper rows by the opposite crystal tower preserves the entire lifted low input. -/
theorem four_pin_tower_preserves_low_input (x w : Skeleton (FourConfig H positive)) (row : Nat)
    (room : row + 1 < H) (retained : Grid.raw .empty (pin spatial x) ⟨row + 1, 0⟩ = .C)
    (deletes : ∃ a : Site 4, a.z ≤ row ∧ pinDeletes x a)
    (same : ∀ p : Site 4, p.z ≤ row → Grid.raw .empty x p = Grid.raw .empty w p)
    (tower : ∀ z q, row < z.val → w z q = if q = 2 then .C else .empty) :
    ∀ p : Site 4, pinInput spatial w p = if p.z ≤ row + 1 then pinInput spatial x p else .empty := by
  let raw := Grid.raw Role.empty x
  let repl := Grid.raw Role.empty w
  obtain ⟨a, aLow, g, broken, member⟩ := deletes
  have condition : ∃ a : Site 4, a.z ≤ row ∧ pinDeletes x a := ⟨a, aLow, g, broken, member⟩
  have opposite := (four_pin_low_deletion_opposite x row room retained broken ⟨a, member, aLow⟩).1
  have crystal := fusionGroups_sites_crystal raw H (List.mem_filter.mp broken).1 opposite
  have replC : repl ⟨row, 2⟩ = .C := (same ⟨row, 2⟩ (Nat.le_refl _)).symm.trans crystal
  have mask (p : Site 4) (low : p.z ≤ row) : pinDeletes x p ↔ pinDeletes w p := by
    rw [four_low_deletion_local x row room retained condition p low, tower_deletion_local w row room replC tower p low]
    exact ⟨crystalBand_transport raw repl row same, crystalBand_transport repl raw row (fun p h => (same p h).symm)⟩
  have flags (p : Site 4) (low : p.z ≤ row) :
      (pinBroken _ raw).any (·.contains p) = (pinBroken _ repl).any (·.contains p) := by
    apply Bool.eq_iff_iff.mpr
    simpa [List.any_eq_true, pinDeletes, raw, repl] using mask p low
  obtain ⟨breaks, inBroken, inTower⟩ := tower_breaks w row room replC tower
  intro ⟨z, q⟩
  by_cases bound : z ≤ row + 1
  · rw [ite_eq_left (show (⟨z, q⟩ : Site 4).z ≤ row + 1 from bound)]
    symm
    cases z with
    | zero =>
      change (if raw ⟨0, q⟩ != .empty then Role.P else .empty) =
        (if repl ⟨0, q⟩ != .empty then Role.P else .empty)
      have value : raw ⟨0, q⟩ = repl ⟨0, q⟩ := same ⟨0, q⟩ (Nat.zero_le row)
      rw [value]
    | succ z =>
      have low : z ≤ row := by omega
      change (if z < H - 1 && !(pinBroken _ raw).any (·.contains ⟨z, q⟩) then raw ⟨z, q⟩ else .empty) =
        (if z < H - 1 && !(pinBroken _ repl).any (·.contains ⟨z, q⟩) then repl ⟨z, q⟩ else .empty)
      have value : raw ⟨z, q⟩ = repl ⟨z, q⟩ := same ⟨z, q⟩ low
      rw [flags ⟨z, q⟩ low, value]
  · rw [ite_eq_right (show ¬(⟨z, q⟩ : Site 4).z ≤ row + 1 from bound)]
    cases z with
    | zero => omega
    | succ z =>
      change (if z < H - 1 && !(pinBroken _ repl).any (·.contains ⟨z, q⟩) then repl ⟨z, q⟩ else .empty) = .empty
      by_cases fits : z < H - 1
      · by_cases col : q = 2
        · subst q
          have hit : (pinBroken _ repl).any (·.contains (⟨z, 2⟩ : Site 4)) = true :=
            List.any_eq_true.mpr ⟨breaks, inBroken, by simpa using inTower z (by omega) (by omega)⟩
          rw [hit]
          simp
        · have within : z < H := by omega
          have absent : repl ⟨z, q⟩ = .empty := by
            simpa [repl, Grid.raw, within, col] using tower ⟨z, within⟩ q (show row < z by omega)
          simp [absent]
      · simp [fits]

/-- At a low deletion slot, an ordinary cell on the top low row is held by the retained crystal. -/
theorem four_low_deletion_top_ordinary_fixed (x : Skeleton (FourConfig H positive)) (row : Nat)
    (room : row + 1 < H) (retained : Grid.raw .empty (pin spatial x) ⟨row + 1, 0⟩ = .C)
    (deletes : ∃ a : Site 4, a.z ≤ row ∧ pinDeletes x a) (q : Fin 4)
    (material : Grid.raw .empty x ⟨row, q⟩ = .N) :
    Grid.raw .empty (pin spatial x) ⟨row + 1, q⟩ = .N := by
  let c := FourConfig H positive
  let raw := Grid.raw Role.empty x
  let input := pinInput spatial x
  let anchor : Site 4 := ⟨row + 1, 0⟩
  let target : Site 4 := ⟨row + 1, q⟩
  obtain ⟨a, low, g, broken, member⟩ := deletes
  have oldC0 : raw ⟨row, 0⟩ = .C := (pin_crystal_origin_unbroken x anchor room retained).2.1
  have opposite := (four_pin_low_deletion_opposite x row room retained broken ⟨a, member, low⟩).1
  have oldC2 := fusionGroups_sites_crystal raw H (List.mem_filter.mp broken).1 opposite
  have neighbor : ringAdjacent (0 : Fin 4) q = true := by
    have choices : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide +kernel
    rcases choices q with rfl | rfl | rfl | rfl
    · have impossible : Role.N = .C := material.symm.trans oldC0
      contradiction
    · decide +kernel
    · have impossible : Role.N = .C := material.symm.trans oldC2
      contradiction
    · decide +kernel
  have notCrystal : raw ⟨row, q⟩ ≠ .C := by rw [show raw ⟨row, q⟩ = .N from material]; decide
  have targetN : input target = .N :=
    (pin_input_raise_of_unbroken x ⟨row, q⟩ room (pin_noncrystal_unbroken x _ notCrystal)).trans material
  have anchorLive : anchor ∈ occupied (Grid.raw .empty (pin spatial x)) H :=
    (occupied_iff _ _ _).mpr ⟨room, by rw [show Grid.raw .empty (pin spatial x) anchor = .C from retained]; decide⟩
  obtain ⟨src, pair⟩ := collapse_has_origin c input H anchorLive
  have sourceC : input src = .C := (collapse_read_origin c input H pair room).2.symm.trans retained
  have same := settlement_crystal_fixed input H [] pair sourceC
  subst src
  obtain ⟨group, fixed, anchorMem⟩ := settlement_crystal_group_fixed input H pair sourceC
  have targetLive : target ∈ occupied input H := (occupied_iff _ _ _).mpr ⟨room, by simp [targetN]⟩
  have bond : connected input target anchor = true := by
    rw [connected_symmetric input]
    simp [connected, sourceC, targetN, show anchor.z = target.z from rfl,
      show ringAdjacent anchor.q target.q = true from neighbor]
  have path : ConnectedIn (occupied input H) (connected input) target anchor :=
    .step targetLive bond (.seed (adhesionGroups_occupied _ _ (stationaryGroups_subset _ fixed) anchorMem) (by simp))
  have targetMem := adhesionGroups_closed input H (stationaryGroups_subset _ fixed) anchorMem path
  exact (collapse_read_origin c input H (settlement_keeps_fixed input H [] fixed targetMem) room).2.trans targetN

/-- With one vacant slot above a retained blocker, an unsupported pin descends exactly one row. -/
theorem settlement_pin_above_one_gap (c : Config) (raw : Raw c.n Role) (h : Nat) (q : Fin c.n)
    (room : h + 2 < c.H) (isPin : raw ⟨h + 2, q⟩ = .P) (gap : raw ⟨h + 1, q⟩ = .empty)
    (blocker : ((⟨h, q⟩ : Site c.n), ⟨h, q⟩) ∈ settlement raw c.H []) :
    ((⟨h + 1, q⟩ : Site c.n), ⟨h + 2, q⟩) ∈ settlement raw c.H [] := by
  let needle : Site c.n := ⟨h + 2, q⟩
  let out := Grid.raw Role.empty (collapse c .empty id raw c.H [])
  have present : needle ∈ occupied raw c.H := (occupied_iff _ _ _).mpr ⟨room, by simp [needle, isPin]⟩
  have unfixed : needle ∉ (stationaryGroups (adhesionGroups raw c.H)).flatten := by
    intro member
    obtain ⟨g, fixed, inGroup⟩ := List.mem_flatten.mp member
    have inGroups := stationaryGroups_subset _ fixed
    have singleton (p : Site c.n) (mem : p ∈ g) : p = needle :=
      (pin_connectedIn_eq raw _ isPin (adhesionGroups_connectedIn raw c.H inGroups inGroup mem)).symm
    rcases stationaryGroups_supported _ fixed with ground | ⟨g', fixed', _, supported⟩
    · obtain ⟨p, mem, ht⟩ := List.any_eq_true.mp ground
      have zero := beq_iff_eq.mp ht
      rw [singleton p mem] at zero
      change h + 2 = 0 at zero
      omega
    · obtain ⟨p, mem, stop⟩ := List.any_eq_true.mp supported
      obtain ⟨v, inOther, link⟩ := List.any_eq_true.mp stop
      have inRaw := adhesionGroups_occupied raw c.H (stationaryGroups_subset _ fixed') inOther
      rw [singleton p mem] at link
      have col : q = v.q := beq_iff_eq.mp (Bool.and_eq_true_iff.mp link).1
      have row : h + 2 = v.z + 1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp link).2
      have aligned : v = ⟨h + 1, q⟩ := by
        have atLevel : v.z = h + 1 := by omega
        cases v
        simp_all
      exact ((occupied_iff _ _ _).mp inRaw).2 (aligned ▸ gap)
  obtain ⟨d, placed⟩ := settlement_noncrystal_origin raw c.H [] present (by simp [needle, isPin]) (by simp)
  have col : d.q = q := settlement_column raw c.H [] placed
  have high : d.z ≤ h + 2 := settlement_nonascending _ _ _ placed
  have low : h < d.z := settlement_ordered raw c.H [] _ blocker _ placed rfl (show h < h + 2 by omega)
  by_cases land : d.z = h + 1
  · have equal : d = ⟨h + 1, q⟩ := by cases d; simp_all
    exact equal ▸ placed
  · have level : d.z = h + 2 := by omega
    have atNeedle : d = needle := by cases d; simp_all [needle]
    subst d
    obtain ⟨live, read⟩ := collapse_read_origin c raw c.H placed room
    have pinned : out needle = .P := read.trans isPin
    obtain ⟨u, v, path, vLive, supports, _⟩ := collapse_moved_support c raw c.H live (show 0 < h + 2 by omega) unfixed
    have eq := pin_connectedIn_eq out _ pinned path
    subst u
    have lateral : q = v.q := beq_iff_eq.mp (Bool.and_eq_true_iff.mp supports).1
    have row : h + 2 = v.z + 1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp supports).2
    obtain ⟨src, origin⟩ := collapse_has_origin c raw c.H vLive
    have sourceLive := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source raw c.H origin)).2
    have sameCol : src.q = q := (settlement_column raw c.H [] origin).symm.trans lateral.symm
    have ascending := settlement_nonascending raw c.H [] origin
    rcases Nat.lt_trichotomy src.z (h + 2) with earlier | equal | later
    · have originEq : src = ⟨h + 1, q⟩ := by
        have level : src.z = h + 1 := by omega
        cases src
        simp_all
      exact (sourceLive (originEq ▸ gap)).elim
    · have same : src = needle := by cases src; simp_all [needle]
      have unique := settlement_unique_destination raw c.H [] placed (same ▸ origin)
      have level := congrArg Site.z unique
      change h + 2 = v.z at level
      omega
    · have above : h + 2 < v.z := settlement_ordered raw c.H [] _ placed _ origin sameCol.symm later
      omega

theorem four_pin_tower_eq_low_collapse (x w : Skeleton (FourConfig H positive)) (row : Nat)
    (room : row + 1 < H) (retained : Grid.raw .empty (pin spatial x) ⟨row + 1, 0⟩ = .C)
    (deletes : ∃ a : Site 4, a.z ≤ row ∧ pinDeletes x a)
    (same : ∀ p : Site 4, p.z ≤ row → Grid.raw .empty x p = Grid.raw .empty w p)
    (tower : ∀ z q, row < z.val → w z q = if q = 2 then .C else .empty) :
    pin spatial w = collapse (FourConfig H positive) .empty id
      (fun p => if p.z ≤ row + 1 then pinInput spatial x p else .empty) H [] := by
  change collapse _ .empty id (pinInput spatial w) H [] = _
  rw [funext (four_pin_tower_preserves_low_input x w row room retained deletes same tower)]

/-- The inputs of a tail's pins, indexed in execution order and stored newest first. -/
inductive TailPinStages (r : Skeleton c) : Skeleton c → Nat → List (Nat × Skeleton c) → Prop where
  | zero : StackAppend r x → TailPinStages r x 0 []
  | step : TailPinStages r y k stages → StackAppend (pin spatial y) x →
      TailPinStages r x (k + 1) ((k, y) :: stages)

theorem tailForm_has_pin_stages {r x : Skeleton c} (tail : TailForm r x k) :
    ∃ stages, TailPinStages r x k stages := by
  induction tail with
  | zero append => exact ⟨[], .zero append⟩
  | step _ append ih =>
    obtain ⟨_, stages⟩ := ih
    exact ⟨_, .step stages append⟩

theorem crystalBand_at_pin_clock {r y : Skeleton c} (tail : TailForm r y i) (p : Site c.n)
    (low : p ∈ crystalBand (Grid.raw .empty y) (1 + i)) : p.z = i ∨ p.z = i + 1 := by
  obtain ⟨height, material⟩ := (mem_crystalBand _ _ p).mp low
  have inside : p.z < c.H := by
    by_cases bound : p.z < c.H
    · exact bound
    · simp [Grid.raw, bound] at material
  have role : y ⟨p.z, inside⟩ p.q = .C := by simpa [Grid.raw, inside] using material
  have earlier := tailForm_pin_le_crystal tail ⟨p.z, inside⟩ p.q role
  change i ≤ p.z at earlier
  omega

private theorem stage_index_lt {r x : Skeleton c} (trace : TailPinStages r x k stages)
    (entry : (i, y) ∈ stages) : i < k := by
  induction trace with
  | zero => simp at entry
  | step _ _ ih =>
    rcases List.mem_cons.mp entry with eq | earlier
    · have := congrArg Prod.fst eq
      omega
    · exact Nat.lt_succ_of_lt (ih earlier)

private theorem crystal_before_append {D T : Skeleton c} (chain : StackAppend D T)
    {z : Nat} (inside : z < c.H) (q : Fin c.n) (live : Grid.raw .empty T ⟨z, q⟩ = .C) :
    Grid.raw .empty D ⟨z, q⟩ = .C := by
  simpa [Grid.raw, inside] using stackAppend_crystal_source chain ⟨z, inside⟩ q
    (by simpa [Grid.raw, inside] using live)

private theorem crystal_before_pin {x : Skeleton c} (z : Nat) (q : Fin c.n) (inside : z + 1 < c.H)
    (live : Grid.raw .empty (pin spatial x) ⟨z + 1, q⟩ = .C) : Grid.raw .empty x ⟨z, q⟩ = .C :=
  (pin_crystal_origin_unbroken x _ inside live).2.1

private theorem stage_crystal_origin {r x : Skeleton c} (trace : TailPinStages r x k stages)
    (entry : (i, y) ∈ stages) (base : Nat) (q : Fin c.n) (inside : base + k < c.H)
    (live : Grid.raw .empty x ⟨base + k, q⟩ = .C) :
    Grid.raw .empty (pin spatial y) ⟨base + i + 1, q⟩ = .C := by
  induction trace with
  | zero => simp at entry
  | @step prev j stages next trace append ih =>
    have after := crystal_before_append append inside q live
    rw [Nat.add_succ] at after inside
    rcases List.mem_cons.mp entry with eq | earlier
    · cases eq
      exact after
    · exact ih earlier (by omega) (crystal_before_pin (base + j) q inside after)

private theorem earlier_stage_crystal {r x : Skeleton c} (trace : TailPinStages r x k stages)
    (earlier : (i, y) ∈ stages) (later : (j, z) ∈ stages) (order : i < j) (base : Nat) (q : Fin c.n)
    (inside : base + j < c.H) (live : Grid.raw .empty z ⟨base + j, q⟩ = .C) :
    Grid.raw .empty (pin spatial y) ⟨base + i + 1, q⟩ = .C := by
  induction trace with
  | zero => simp at later
  | @step prev slot stages next trace append ih =>
    have before : (i, y) ∈ stages := by
      rcases List.mem_cons.mp earlier with eq | member
      · have eqSlot := congrArg Prod.fst eq
        have := stage_index_lt (.step trace append) later
        change i = slot at eqSlot
        omega
      · exact member
    rcases List.mem_cons.mp later with eq | member
    · cases eq
      exact stage_crystal_origin trace before base q inside live
    · exact ih before member

def StageDeletesLow (entry : Nat × Skeleton c) : Prop :=
  ∃ g ∈ pinBroken c (Grid.raw .empty entry.2), ∃ p ∈ g, p.z ≤ 1 + entry.1

/-- A crystal retained from row 1 of column 0 permits at most one pin deletion through the aligned low rows. -/
theorem four_low_deletion_single_slot {x r : Skeleton (FourConfig H positive)}
    (trace : TailPinStages r x k stages) (inside : 1 + k < H)
    (anchor : Grid.raw .empty x ⟨1 + k, 0⟩ = .C)
    (first : (i, y) ∈ stages) (second : (j, z) ∈ stages)
    (lowFirst : StageDeletesLow (i, y)) (lowSecond : StageDeletesLow (j, z)) : i = j := by
  have exclude {a b : Nat} {u v : Skeleton (FourConfig H positive)}
      (one : (a, u) ∈ stages) (two : (b, v) ∈ stages) (order : a < b)
      (delOne : StageDeletesLow (a, u)) (delTwo : StageDeletesLow (b, v)) : False := by
    have ia := stage_index_lt trace one
    have ib := stage_index_lt trace two
    have ua := stage_crystal_origin trace one 1 0 inside anchor
    have vb := stage_crystal_origin trace two 1 0 inside anchor
    obtain ⟨_, groupA, lowA⟩ := delOne
    obtain ⟨_, groupB, lowB⟩ := delTwo
    have stopped := (four_pin_low_deletion_opposite u (1 + a) (by omega) ua groupA lowA).2
    have crossed := (four_pin_low_deletion_opposite v (1 + b) (by omega) vb groupB lowB).1
    have fg := (List.mem_filter.mp groupB).1
    have live := fusionGroups_sites_crystal _ _ fg crossed
    exact stopped (earlier_stage_crystal trace one two order 1 2 (show 1 + b < H by omega) live)
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact (exclude first second lt lowFirst lowSecond).elim
  · exact eq
  · exact (exclude second first gt lowSecond lowFirst).elim

private theorem stage_exists {r x : Skeleton c} (trace : TailPinStages r x k stages) (inside : i < k) :
    ∃ y, (i, y) ∈ stages := by
  induction trace with
  | zero => omega
  | @step prev slot stages next trace append ih =>
    by_cases same : i = slot
    · subst i
      exact ⟨prev, by simp⟩
    · obtain ⟨y, member⟩ := ih (by omega)
      exact ⟨y, List.mem_cons_of_mem _ member⟩

/-- One of the first two pins is free of low crystal deletions. -/
theorem four_low_deletion_free_slot {x r : Skeleton (FourConfig H positive)}
    (trace : TailPinStages r x k stages) (twoPins : 2 ≤ k) (inside : 1 + k < H)
    (anchor : Grid.raw .empty x ⟨1 + k, 0⟩ = .C) :
    ∃ i ≤ 1, ∃ y, (i, y) ∈ stages ∧ ¬ StageDeletesLow (i, y) := by
  obtain ⟨y, first⟩ := stage_exists trace (show 0 < k by omega)
  by_cases low : StageDeletesLow (0, y)
  · obtain ⟨z, second⟩ := stage_exists trace (show 1 < k by omega)
    exact ⟨1, by decide, z, second, fun other => by
      have impossible := four_low_deletion_single_slot trace inside anchor first second low other
      omega⟩
  · exact ⟨0, by decide, y, first, low⟩

/-- The low-source reduction starts either from a shorter tail or from a trace with a low-deletion-free slot. -/
theorem four_low_source_cases {x r : Skeleton (FourConfig H positive)}
    (made : SpatialMake r) (tail : TailForm r x (p + 1)) (positiveBudget : 1 ≤ p)
    (ceiling : ∀ z q, x z q = .C → z.val ≤ p + 2) :
    (∃ r' k, RootFamily r' ∧ SpatialMake r' ∧ TailForm r' x k ∧ k ≤ p) ∨
    ∃ turns stages, TailPinStages (rotate r turns) (rotate x turns) (p + 1) stages ∧
      ∃ i ≤ 1, ∃ y, (i, y) ∈ stages ∧ ¬ StageDeletesLow (i, y) := by
  by_cases low : ∀ z q, x z q = .C → z.val ≤ p + 1
  · obtain ⟨r', k, root, built, reduced, bound⟩ :=
      four_tailForm_bound_top rfl x (tailForm_preserves_spatialMake rfl made tail) (p + 1) low
    exact Or.inl ⟨r', k, root, built, reduced, by omega⟩
  · simp only [Classical.not_forall] at low
    obtain ⟨z, q, live, above⟩ := low
    have atTop : z.val = p + 2 := by have := ceiling z q live; omega
    have within : 1 + (p + 1) < H := by have := z.isLt; omega
    let turns := 4 - q.val
    have aligned : (⟨(0 + 4 - turns % 4) % 4, by omega⟩ : Fin 4) = q := by
      apply Fin.ext
      have := q.isLt
      dsimp [turns]
      omega
    have reads : rotate x turns z 0 = .C := by
      change x z ⟨(0 + 4 - turns % 4) % 4, _⟩ = .C
      rw [aligned]
      exact live
    obtain ⟨stages, trace⟩ := tailForm_has_pin_stages (tailForm_rotate rfl made tail turns)
    have anchor : Grid.raw .empty (rotate x turns) ⟨1 + (p + 1), 0⟩ = .C := by
      have level : 1 + (p + 1) = z.val := by omega
      simpa [Grid.raw, level, z.isLt] using reads
    exact Or.inr ⟨turns, stages, trace, four_low_deletion_free_slot trace (by omega) within anchor⟩

private def preliftCell (old : Skeleton c) (base arrival : Fin c.n → Role)
    (dropPin : Fin c.n → Bool) (towerTop : Fin c.n → Nat) (p : Site c.n) : Role :=
  match p.z with
  | 0 => if base p.q = .empty then arrival p.q else .P
  | 1 => base p.q
  | 2 => if dropPin p.q && Grid.raw .empty old ⟨1, p.q⟩ == .P then .empty else Grid.raw .empty old ⟨1, p.q⟩
  | h + 3 => if h + 3 ≤ towerTop p.q then .C else .empty

def preliftGrid (old : Skeleton c) (base arrival : Fin c.n → Role)
    (dropPin : Fin c.n → Bool) (towerTop : Fin c.n → Nat) : Skeleton c :=
  fun z q => preliftCell old base arrival dropPin towerTop ⟨z.val, q⟩

private theorem row_one_pin_or_crystal_has_floor (old : Skeleton c) (height : 1 < c.H) (good : A old)
    (q : Fin c.n) (material : Grid.raw .empty old ⟨1, q⟩ = .P ∨ Grid.raw .empty old ⟨1, q⟩ = .C) :
    Grid.raw .empty old ⟨0, q⟩ ≠ .empty := by
  have rules := (admissible_iff_column_rules old).mp good
  rcases material with pin | crystal
  · exact (supportedPins_iff _ _).mp rules.1 0 c.heightPositive q pin height
  · intro gap
    obtain ⟨t, ht, ordinary, _⟩ := rules.2.2.1 1 height q crystal (by decide) gap
    have eq : t = 0 := by omega
    rw [eq, gap] at ordinary
    contradiction

private theorem preliftGrounded (old : Skeleton c) (base arrival : Fin c.n → Role) (dropPin : Fin c.n → Bool)
    (towerTop : Fin c.n → Nat) (side : Side) (height : 2 < c.H)
    (controls : K (halfMask old side)) (good : A old)
    (baseKeeps : ∀ q, Grid.raw .empty old ⟨0, q⟩ ≠ .empty → base q ≠ .empty)
    (towerBase : ∀ q, 3 ≤ towerTop q → Grid.raw .empty old ⟨1, q⟩ = .C) :
    G (halfMask (preliftGrid old base arrival dropPin towerTop) side) := by
  let oldRaw := Grid.raw Role.empty old
  let before := Grid.raw Role.empty (halfMask old side)
  let out := Grid.raw Role.empty (halfMask (preliftGrid old base arrival dropPin towerTop) side)
  let dom := occupied out c.H
  let seed : Site c.n → Bool := (·.z == 0)
  have beforeRead (h : Nat) (q : Fin c.n) (inside : h < c.H) (kept : side.keeps q = true) :
      before ⟨h, q⟩ = oldRaw ⟨h, q⟩ := by simp [before, oldRaw, Grid.raw, inside, halfMask, kept]
  have read (h : Nat) (q : Fin c.n) (inside : h < c.H) (kept : side.keeps q = true) :
      out ⟨h, q⟩ = preliftCell old base arrival dropPin towerTop ⟨h, q⟩ := by
    simp [out, Grid.raw, inside, halfMask, kept, preliftGrid]
  have kept (p : Site c.n) (inside : p ∈ dom) : side.keeps p.q = true := by
    cases h : side.keeps p.q
    · obtain ⟨bound, live⟩ := (occupied_iff _ _ _).mp inside
      rcases p with ⟨z, q⟩
      exact (live (by simp [out, Grid.raw, bound, halfMask, h])).elim
    · rfl
  have beforeKept (p : Site c.n) (inside : p ∈ occupied before c.H) : side.keeps p.q = true := by
    cases h : side.keeps p.q
    · obtain ⟨bound, live⟩ := (occupied_iff _ _ _).mp inside
      rcases p with ⟨z, q⟩
      exact (live (by simp [before, Grid.raw, bound, halfMask, h])).elim
    · rfl
  have floorPath (q : Fin c.n) (within : side.keeps q = true) (baseLive : base q ≠ .empty) :
      Reaches dom (supportWalk out) seed ⟨1, q⟩ := by
    have bottom : out ⟨0, q⟩ = .P := by
      rw [read 0 q (by omega) within]
      simp [preliftCell, baseLive]
    have up : out ⟨1, q⟩ ≠ .empty := (read 1 q (by omega) within).symm ▸ baseLive
    have bottomLive : (⟨0, q⟩ : Site c.n) ∈ dom := (occupied_iff _ _ _).mpr ⟨c.heightPositive, by simp [bottom]⟩
    exact .step ((occupied_iff _ _ _).mpr ⟨show 1 < c.H by omega, up⟩) (by simp [supportWalk, lowerStep])
      (.seed bottomLive (by simp [seed]))
  have topRead (q : Fin c.n) (within : side.keeps q = true)
      (material : before ⟨1, q⟩ ≠ .P) : out ⟨2, q⟩ = before ⟨1, q⟩ := by
    have role := beforeRead 1 q (by omega) within
    have notPin : oldRaw ⟨1, q⟩ ≠ .P := fun atPin => material (role.trans atPin)
    rw [read 2 q height within]
    change (if dropPin q && oldRaw ⟨1, q⟩ == .P then Role.empty else oldRaw ⟨1, q⟩) = before ⟨1, q⟩
    rw [role]
    simp [notPin]
  have oldAt {p : Site c.n} (level : p.z = 1) : before ⟨1, p.q⟩ = before p := by
    rcases p with ⟨z, q⟩
    change z = 1 at level
    subst z
    rfl
  have liftOrdinary {p : Site c.n}
      (path : Reaches (occupied before c.H) (supportWalk before) (supportSeed before true) p)
      (level : p.z = 1) (material : before p = .N) : Reaches dom (supportWalk out) seed ⟨2, p.q⟩ := by
    induction path with
    | @seed p live origin => simp [supportSeed, level, material] at origin
    | @step a b aLive edge rest ih =>
      have qIn := beforeKept a aLive
      have rowRole := (oldAt level).trans material
      have lifted : out ⟨2, a.q⟩ = .N := (topRead a.q qIn (by simp [rowRole])).trans rowRole
      have liftedLive : (⟨2, a.q⟩ : Site c.n) ∈ dom := (occupied_iff _ _ _).mpr ⟨height, by simp [lifted]⟩
      by_cases own : base a.q = .empty
      · have bLive := reaches_domain rest
        have bIn := beforeKept b bLive
        rcases Bool.or_eq_true_iff.mp edge with horizontal | down
        · have details : (before b != .empty && before b != .P && a.z == b.z && ringAdjacent a.q b.q) = true := by
            simpa [connected, material] using horizontal
          have bOne : b.z = 1 := (beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp details).1).2).symm.trans level
          have keepBond := (Bool.and_eq_true_iff.mp details).2
          have next (r : Role) (rB : before b = r) (notPin : r ≠ .P) (nonempty : r ≠ .empty)
              (reach : Reaches dom (supportWalk out) seed ⟨2, b.q⟩) :
              Reaches dom (supportWalk out) seed ⟨2, a.q⟩ := by
            have oldValue := (oldAt bOne).trans rB
            have newValue : out ⟨2, b.q⟩ = r := (topRead b.q bIn (fun v => notPin (oldValue.symm.trans v))).trans oldValue
            exact .step liftedLive (by simp [supportWalk, connected, lifted, newValue, nonempty, notPin, keepBond]) reach
          cases role : before b with
          | empty => exact (((occupied_iff _ _ _).mp bLive).2 role).elim
          | P =>
            have notPin := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp details).1).1
            simp [role] at notPin
          | N => exact next .N role (by decide) (by decide) (ih bOne role)
          | C =>
            have oldC : oldRaw ⟨1, b.q⟩ = .C :=
              (beforeRead 1 b.q (by omega) bIn).symm.trans ((oldAt bOne).trans role)
            have grounded := floorPath b.q bIn (baseKeeps b.q
              (row_one_pin_or_crystal_has_floor old (by omega) good b.q (Or.inr oldC)))
            have outC := (topRead b.q bIn (by rw [beforeRead 1 b.q (by omega) bIn, oldC]; decide)).trans
              ((beforeRead 1 b.q (by omega) bIn).trans oldC)
            exact next .C role (by decide) (by decide)
              (.step ((occupied_iff _ _ _).mpr ⟨height, by simp [outC]⟩) (by simp [supportWalk, lowerStep]) grounded)
        · have same := beq_iff_eq.mp (Bool.and_eq_true_iff.mp down).1
          have bZero : b.z = 0 := by
            have := beq_iff_eq.mp (Bool.and_eq_true_iff.mp down).2
            omega
          have oldFloor : oldRaw ⟨0, a.q⟩ ≠ .empty := by
            rw [same, ← beforeRead 0 b.q c.heightPositive bIn]
            rcases b with ⟨z, q⟩
            change z = 0 at bZero
            subst z
            exact ((occupied_iff _ _ _).mp bLive).2
          exact (baseKeeps a.q oldFloor own).elim
      · exact .step liftedLive (by simp [supportWalk, lowerStep]) (floorPath a.q qIn own)
  apply grounded_of_walks
  have allRows (h : Nat) (q : Fin c.n) (live : (⟨h, q⟩ : Site c.n) ∈ dom) :
      Reaches dom (supportWalk out) seed ⟨h, q⟩ := by
    induction h using Nat.strongRecOn with
    | ind h ih =>
      have within := kept ⟨h, q⟩ live
      have height' : h < c.H := ((occupied_iff _ _ _).mp live).1
      have top := ((occupied_iff _ _ _).mp live).2
      cases h with
      | zero => exact .seed live (by simp [seed])
      | succ z =>
        have descend (lower : out ⟨z, q⟩ ≠ .empty) : Reaches dom (supportWalk out) seed ⟨z + 1, q⟩ :=
          .step live (by simp [supportWalk, lowerStep]) (ih z (Nat.lt_succ_self _)
            ((occupied_iff _ _ _).mpr ⟨Nat.lt_of_succ_lt height', lower⟩))
        cases z with
        | zero =>
          have baseLive : base q ≠ .empty := by simpa [read 1 q height' within, preliftCell] using top
          exact floorPath q within baseLive
        | succ z =>
          cases z with
          | zero =>
            by_cases baseLive : base q = .empty
            · have high := read 2 q height within
              have oldN : oldRaw ⟨1, q⟩ = .N := by
                cases role : oldRaw ⟨1, q⟩ with
                | empty =>
                  have absent : preliftCell old base arrival dropPin towerTop ⟨2, q⟩ = .empty := by
                    change (if dropPin q && oldRaw ⟨1, q⟩ == .P then Role.empty else oldRaw ⟨1, q⟩) = .empty
                    simp [role]
                  exact (top (high.trans absent)).elim
                | N => rfl
                | P => exact (baseKeeps q (row_one_pin_or_crystal_has_floor old (by omega) good q (Or.inl role)) baseLive).elim
                | C => exact (baseKeeps q (row_one_pin_or_crystal_has_floor old (by omega) good q (Or.inr role)) baseLive).elim
              have beforeN := (beforeRead 1 q (by omega) within).trans oldN
              have oldLive : (⟨1, q⟩ : Site c.n) ∈ occupied before c.H :=
                (occupied_iff _ _ _).mpr ⟨show 1 < c.H by omega, by simp [beforeN]⟩
              exact liftOrdinary (controllable_walk_in (halfMask old side) controls before c.H
                (fun _ hp => ⟨hp, rfl⟩) oldLive) rfl beforeN
            · exact floorPath q within baseLive |> fun oldPath => .step live (by simp [supportWalk, lowerStep]) oldPath
          | succ z =>
            have tower : z + 3 ≤ towerTop q := by
              have value := read (z + 3) q (by omega) within
              by_cases loft : z + 3 ≤ towerTop q
              · exact loft
              · exact (top (by simpa [preliftCell, loft] using value)).elim
            have under : out ⟨z + 2, q⟩ = .C := by
              cases z with
              | zero => rw [read 2 q height within]; simp [preliftCell, towerBase q tower]
              | succ z =>
                rw [read (z + 3) q (by omega) within]
                simp [preliftCell, show z + 3 ≤ towerTop q by omega]
            exact descend (by simp [under])
  rintro ⟨h, q⟩ live
  exact allRows h q live

private theorem preliftAccepted (old : Skeleton c) (base arrival : Fin c.n → Role) (dropPin : Fin c.n → Bool)
    (towerTop : Fin c.n → Nat) (height : 2 < c.H) (good : A old)
    (baseKeeps : ∀ q, Grid.raw .empty old ⟨0, q⟩ ≠ .empty → base q ≠ .empty)
    (towerBase : ∀ q, 3 ≤ towerTop q → Grid.raw .empty old ⟨1, q⟩ = .C) :
    A (preliftGrid old base arrival dropPin towerTop) := by
  let grid := preliftGrid old base arrival dropPin towerTop
  let raw := Grid.raw Role.empty grid
  let oldRaw := Grid.raw Role.empty old
  have read (z : Nat) (q : Fin c.n) (inside : z < c.H) : raw ⟨z, q⟩ = preliftCell old base arrival dropPin towerTop ⟨z, q⟩ := by
    simp [raw, grid, Grid.raw, inside, preliftGrid]
  have r0 (q : Fin c.n) : raw ⟨0, q⟩ = if base q = .empty then arrival q else .P :=
    read 0 q c.heightPositive
  have r1 (q : Fin c.n) : raw ⟨1, q⟩ = base q := read 1 q (by omega)
  have r2 (q : Fin c.n) : raw ⟨2, q⟩ = if dropPin q && oldRaw ⟨1, q⟩ == .P then .empty else oldRaw ⟨1, q⟩ :=
    read 2 q height
  have rHigh (z : Nat) (q : Fin c.n) (inside : z + 3 < c.H) :
      raw ⟨z + 3, q⟩ = if z + 3 ≤ towerTop q then .C else .empty := read (z + 3) q inside
  have floor (q : Fin c.n) (baseLive : base q ≠ .empty) : raw ⟨0, q⟩ = .P := by rw [r0]; simp [baseLive]
  have top_has_base (q : Fin c.n) (value : raw ⟨2, q⟩ = .P ∨ raw ⟨2, q⟩ = .C) : base q ≠ .empty := by
    have oldRole : oldRaw ⟨1, q⟩ = .P ∨ oldRaw ⟨1, q⟩ = .C := by
      rw [r2] at value
      split at value
      · rcases value with bad | bad <;> contradiction
      · exact value
    exact baseKeeps q (row_one_pin_or_crystal_has_floor old (by omega) good q oldRole)
  have tower (z : Nat) (q : Fin c.n) (fits : z + 3 < c.H) (material : raw ⟨z + 3, q⟩ = .C) :
      z + 3 ≤ towerTop q := by
    rw [rHigh z q fits] at material
    split at material
    · assumption
    · contradiction
  have topCrystal (q : Fin c.n) (h : 3 ≤ towerTop q) : raw ⟨2, q⟩ = .C := by
    have role : oldRaw ⟨1, q⟩ = .C := towerBase q h
    rw [r2, role]
    simp
  have packed (z : Nat) (q : Fin c.n) (fits : z < c.H) (material : raw ⟨z, q⟩ = .C) :
      ∀ h < z, raw ⟨h, q⟩ ≠ .empty := by
    intro h below
    cases z with
    | zero => omega
    | succ z =>
      cases z with
      | zero =>
        have live : base q ≠ .empty := by rw [← r1, material]; decide
        have eq : h = 0 := by omega
        rw [eq, floor q live]
        decide
      | succ z =>
        have c2 : raw ⟨2, q⟩ = .C := by
          cases z with
          | zero => exact material
          | succ z => exact topCrystal q (show 3 ≤ towerTop q from Nat.le_trans (by omega) (tower z q fits material))
        have live := top_has_base q (Or.inr c2)
        have c0 := floor q live
        rcases h with _ | h
        · simp [c0]
        · rcases h with _ | h
          · rwa [r1]
          · rcases h with _ | h
            · simp [c2]
            · have bound : h + 3 < c.H := by omega
              have high : h + 3 ≤ towerTop q := by
                cases z with
                | zero => omega
                | succ z => have := tower z q fits material; omega
              rw [rHigh h q bound, ite_eq_left high]
              decide
  apply (admissible_iff_column_rules grid).mpr
  refine ⟨(supportedPins_iff _ _).mpr ?_, ?_, ?_, ?_⟩
  · intro z _ q pin fits
    cases z with
    | zero =>
      change raw ⟨1, q⟩ = .P at pin
      change raw ⟨0, q⟩ ≠ .empty
      have live : base q ≠ .empty := by rw [← r1 q, pin]; decide
      simp [floor q live]
    | succ z =>
      cases z with
      | zero =>
        change raw ⟨1, q⟩ ≠ .empty
        rw [r1]
        exact top_has_base q (Or.inl pin)
      | succ z =>
        change raw ⟨z + 3, q⟩ = .P at pin
        rw [rHigh z q fits] at pin
        split at pin <;> contradiction
  · intro z fits q cRole y yLow pin t below
    cases y with
    | zero =>
      have eq : t = 0 := by omega
      rw [eq]
      exact pin
    | succ y =>
      cases y with
      | zero =>
        change raw ⟨1, q⟩ = .P at pin
        have live : base q ≠ .empty := by rw [← r1 q, pin]; decide
        have casesT : t = 0 ∨ t = 1 := by omega
        rcases casesT with rfl | rfl
        · exact floor q live
        · exact pin
      | succ y =>
        cases y with
        | zero =>
          obtain ⟨z', atZ⟩ : ∃ z', z = z' + 3 := ⟨z - 3, by omega⟩
          subst z
          have top := topCrystal q (Nat.le_trans (by omega) (tower z' q fits cRole))
          change raw ⟨2, q⟩ = .P at pin
          rw [top] at pin
          contradiction
        | succ y =>
          change raw ⟨y + 3, q⟩ = .P at pin
          rw [rHigh y q (by omega)] at pin
          split at pin <;> contradiction
  · intro z fits q crystal pos gap
    exact (packed z q fits crystal (z - 1) (by omega) gap).elim
  · intro q l u _ fits _ crystal ⟨z, _, below, gap⟩
    exact (packed u q fits crystal z below gap).elim

/-- A prelift from two stable old halves has a manufacturable zero-pin root certificate. -/
theorem four_prelift_zero_pin_tail (old : Skeleton (FourConfig H positive)) (base arrival : Fin 4 → Role)
    (dropPin : Fin 4 → Bool) (towerTop : Fin 4 → Nat) (height : 2 < H) (le5 : H ≤ 5)
    (front : Stable (halfMask old .front)) (back : Stable (halfMask old .back)) (good : A old)
    (baseKeeps : ∀ q, Grid.raw .empty old ⟨0, q⟩ ≠ .empty → base q ≠ .empty)
    (towerBase : ∀ q, 3 ≤ towerTop q → Grid.raw .empty old ⟨1, q⟩ = .C)
    (crystal : ∃ q, Grid.raw .empty old ⟨1, q⟩ = .C) :
    ∃ r, RootFamily r ∧ SpatialMake r ∧ StackAppend r (preliftGrid old base arrival dropPin towerTop) := by
  let grid := preliftGrid old base arrival dropPin towerTop
  have accepted : A grid := preliftAccepted old base arrival dropPin towerTop height good baseKeeps towerBase
  obtain ⟨q, crystal⟩ := crystal
  have keeps : grid ⟨2, height⟩ q = .C := by simp [grid, preliftGrid, preliftCell, crystal]
  have whole : prefixGrid grid (fun _ => H) = grid := by
    funext z q
    exact ite_eq_left z.isLt
  have sameRotation : rotate grid 0 = grid := by
    funext z q
    have inside : q.val < 4 := q.isLt
    exact congrArg (grid z) (Fin.ext (show (q.val + 4 - 0 % 4) % 4 = q.val by omega))
  have stable (side : Side) (supports : Stable (halfMask old side)) : Stable (halfMask grid side) := by
    have controls := four_confined_stable_K (halfMask old side) side supports (by intro z q off; simp [halfMask, off])
    exact grounded_stable _ (preliftGrounded old base arrival dropPin towerTop side height controls good baseKeeps towerBase)
  have delta : AppendableDelta grid grid := by
    have absent (p : Site 4) : deltaRaw grid grid p = .empty := by
      unfold deltaRaw
      split <;> simp_all
    refine ⟨columnPrefix_refl _, fun p => by rw [absent]; decide, ?_⟩
    intro g active
    obtain ⟨p, hp⟩ := adhesionGroup_has_site _ H active
    have live := ((occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ active hp)).2
    exact (live (absent p)).elim
  have feasible : ZeroPinSplitFeasible grid 0 (fun _ => H) := by
    change (∀ _ : Fin 4, H ≤ H) ∧ NonemptyGrid spatial (prefixGrid grid (fun _ => H)) ∧ _
    simp only [whole, sameRotation]
    exact ⟨fun _ => Nat.le_refl _, ⟨⟨2, height⟩, q, by change grid ⟨2, height⟩ q ≠ .empty; simp [keeps]⟩,
      columnPrefix_refl _, delta, stable .front front, stable .back back⟩
  obtain ⟨r, root, built, tail⟩ := (zeroPin_iff_splitFeasible_le5 grid le5 accepted ⟨⟨2, height⟩, q, keeps⟩).mpr
    ⟨0, by simp, _, feasible⟩
  cases tail with
  | zero append => exact ⟨r, root, built, append⟩

/-- Extract a stable split from the first tail stage and certify its prelifted start. -/
theorem four_prelift_first_stage {r y : Skeleton (FourConfig H positive)}
    (root : RootFamily r) (built : SpatialMake r) (initial : TailForm r y 0)
    (height : 2 < H) (le5 : H ≤ 5) (arrival : Fin 4 → Role) (dropPin : Fin 4 → Bool) (towerTop : Fin 4 → Nat)
    (crystal : ∃ q, Grid.raw .empty y ⟨1, q⟩ = .C)
    (towerBase : ∀ q, 3 ≤ towerTop q → Grid.raw .empty y ⟨1, q⟩ = .C) :
    ∃ start ∈ [0, 1], ∃ cut r', ZeroPinSplitFeasible y start cut ∧ RootFamily r' ∧ SpatialMake r' ∧
      StackAppend r' (preliftGrid (rotate (prefixGrid y cut) start)
        (fun q => y ⟨0, positive⟩ (unturnCol (c := FourConfig H positive) q start))
        (fun q => arrival (unturnCol (c := FourConfig H positive) q start))
        (fun q => dropPin (unturnCol (c := FourConfig H positive) q start))
        (fun q => towerTop (unturnCol (c := FourConfig H positive) q start))) := by
  let c := FourConfig H positive
  let level : Fin H := ⟨1, by omega⟩
  have h1 : 1 < H := level.isLt
  have good := spatialMake_implies_A y (tailForm_preserves_spatialMake rfl built initial)
  obtain ⟨q, material⟩ := crystal
  have live : y level q = .C := by simpa [Grid.raw, h1, level] using material
  obtain ⟨start, aligned, cut, feasible⟩ := (zeroPin_iff_splitFeasible_le5 y le5 good ⟨level, q, live⟩).mp
    ⟨r, root, built, initial⟩
  obtain ⟨bound, present, pref, append, front, back⟩ := feasible
  let old := rotate (prefixGrid y cut) start
  let shift := rotate y start
  let unturn (p : Fin 4) := unturnCol (c := c) p start
  have accepted : A old := fun p => columnPrefix_preserves_A good pref (unturn p)
  have prior : ColumnPrefix old shift := columnPrefix_rotate pref start
  have baseKeeps (p : Fin 4) (inside : Grid.raw .empty old ⟨0, p⟩ ≠ .empty) : y ⟨0, positive⟩ (unturn p) ≠ .empty := by
    have reads := columnPrefix_keeps prior ⟨0, p⟩ inside
    have value : Grid.raw .empty shift ⟨0, p⟩ = y ⟨0, positive⟩ (unturn p) := dite_eq_left positive
    exact fun zero => inside (reads.symm.trans (value.trans zero))
  have retain (p : Fin 4) (crystal : Grid.raw .empty y ⟨1, unturn p⟩ = .C) : Grid.raw .empty old ⟨1, p⟩ = .C := by
    have atShift : shift level p = .C := by
      change y level (unturn p) = .C
      simpa [Grid.raw, h1, level] using crystal
    obtain ⟨k, _, reads, retained⟩ := prior p
    have atOld := (reads level).trans ((ite_eq_left (retained level atShift)).trans atShift)
    simpa [Grid.raw, h1, level] using atOld
  let u := turnCol (c := c) q start
  have backToQ : unturn u = q := unturn_turn q start
  have rootCrystal : Grid.raw .empty old ⟨1, u⟩ = .C := retain u (by rwa [backToQ])
  obtain ⟨r', isRoot, made, prepared⟩ := four_prelift_zero_pin_tail old (fun p => y ⟨0, positive⟩ (unturn p))
    (fun p => arrival (unturn p)) (fun p => dropPin (unturn p)) (fun p => towerTop (unturn p)) height le5
    front back accepted baseKeeps (fun p ht => retain p (towerBase _ ht)) ⟨u, rootCrystal⟩
  exact ⟨start, aligned, cut, r', ⟨bound, present, pref, append, front, back⟩, isRoot, made, prepared⟩

/-- A prelift that retains a crystal deleted by the first pin cannot reach the next low band by stacking. -/
theorem prelift_deleted_crystal_blocks_append {old y next : Skeleton c} (height : 2 < c.H)
    (base arrival : Fin c.n → Role) (dropPin : Fin c.n → Bool) (towerTop : Fin c.n → Nat) (q : Fin c.n)
    (crystal : Grid.raw .empty old ⟨1, q⟩ = .C) (deleted : pinDeletes y ⟨1, q⟩)
    (nextPrefix : ColumnPrefix (pin spatial y) next)
    (controlled : K (preliftGrid old base arrival dropPin towerTop)) :
    ¬ StackAppend (preliftGrid old base arrival dropPin towerTop) (prefixGrid next (fun _ => 3)) := by
  intro chain
  have source : Grid.raw .empty (preliftGrid old base arrival dropPin towerTop) ⟨2, q⟩ = .C := by
    rw [show Grid.raw .empty (preliftGrid old base arrival dropPin towerTop) ⟨2, q⟩ =
      preliftGrid old base arrival dropPin towerTop ⟨2, height⟩ q from dite_eq_left height]
    simp [preliftGrid, preliftCell, crystal]
  have retained := columnPrefix_keeps (stackAppend_columnPrefix controlled chain) ⟨2, q⟩ (by simp [source])
  rw [source] at retained
  have nextCrystal : next ⟨2, height⟩ q = .C := by
    simpa [Grid.raw, height, prefixGrid] using retained
  obtain ⟨cut, _, reads, contains⟩ := nextPrefix q
  have pinCrystal : Grid.raw .empty (pin spatial y) ⟨2, q⟩ = .C := by
    have atFin := (reads ⟨2, height⟩).trans ((ite_eq_left (contains ⟨2, height⟩ nextCrystal)).trans nextCrystal)
    simpa [Grid.raw, height] using atFin
  obtain ⟨g, hg, site⟩ := deleted
  exact (pin_crystal_origin_unbroken y ⟨2, q⟩ height pinCrystal).2.2 g hg site

private theorem stage_same_index {r x y z : Skeleton c} (trace : TailPinStages r x k stages)
    (left : (i, y) ∈ stages) (right : (i, z) ∈ stages) : y = z := by
  induction trace with
  | zero => simp at left
  | step earlier _ ih =>
    rcases List.mem_cons.mp left with headLeft | tailLeft <;> rcases List.mem_cons.mp right with headRight | tailRight
    · exact congrArg Prod.snd (headLeft.trans headRight.symm)
    · have earlier := stage_index_lt earlier tailRight
      have head := congrArg Prod.fst headLeft
      simp at head
      omega
    · have earlier := stage_index_lt earlier tailLeft
      have head := congrArg Prod.fst headRight
      simp at head
      omega
    · exact ih tailLeft tailRight

/-- The initial low band contains the retained upright and, if needed, the opposite tower's crystal base. -/
theorem four_first_stage_prelift_crystals {r x y0 : Skeleton (FourConfig H positive)}
    (trace : TailPinStages r x k stages) (first : (0, y0) ∈ stages) (room : 1 + k < H)
    (anchor : Grid.raw .empty x ⟨1 + k, 0⟩ = .C) :
    Grid.raw .empty y0 ⟨1, 0⟩ = .C ∧
      ((∃ i y, (i, y) ∈ stages ∧ StageDeletesLow (i, y)) → Grid.raw .empty y0 ⟨1, 2⟩ = .C) := by
  have firstLT := stage_index_lt trace first
  have firstRoom : 2 < H := by omega
  have anchor0 : Grid.raw .empty (pin spatial y0) ⟨2, 0⟩ = .C :=
    stage_crystal_origin trace first 1 0 room anchor
  refine ⟨crystal_before_pin 1 0 firstRoom anchor0, ?_⟩
  rintro ⟨i, y, entry, g, broken, p, hp, low⟩
  have iLT := stage_index_lt trace entry
  have atPin : Grid.raw .empty (pin spatial y) ⟨1 + i + 1, 0⟩ = .C :=
    stage_crystal_origin trace entry 1 0 room anchor
  have near : 1 + i + 1 < H := by omega
  have opposite := (four_pin_low_deletion_opposite y (1 + i) near atPin broken ⟨p, hp, low⟩).1
  have live := fusionGroups_sites_crystal _ H (List.mem_filter.mp broken).1 opposite
  cases i with
  | zero => rw [stage_same_index trace first entry]; exact live
  | succ i =>
    have high : 1 + (i + 1) < H := by omega
    have previous : Grid.raw .empty (pin spatial y0) ⟨2, 2⟩ = .C :=
      earlier_stage_crystal trace first entry (Nat.succ_pos i) 1 2 high live
    exact crystal_before_pin 1 2 firstRoom previous

private def replaceColumn (x : Skeleton c) (q : Fin c.n) (col : Fin c.H → Role) : Skeleton c :=
  fun z p => if p = q then col z else x z p

/-- A common replacement column with no pending arrivals preserves the append certificate if it retains its supports. -/
theorem appendableDelta_replace_idle_column {D T : Skeleton c} (append : AppendableDelta D T)
    (q : Fin c.n) (col : Fin c.H → Role) (idle : ∀ z, D z q = T z q)
    (support : ∀ z, T z q ≠ .empty → col z ≠ .empty) :
    AppendableDelta (replaceColumn D q col) (replaceColumn T q col) := by
  obtain ⟨pref, noCrystal, supported⟩ := append
  have sameDelta : deltaRaw (replaceColumn D q col) (replaceColumn T q col) = deltaRaw D T := by
    funext p
    rcases p with ⟨z, r⟩
    by_cases height : z < c.H
    · by_cases same : r = q
      · subst r
        unfold deltaRaw
        simp only [Grid.raw, height, dite_true, replaceColumn, idle]
        by_cases new : col ⟨z, height⟩ = .empty <;>
          by_cases old : T ⟨z, height⟩ q = .empty <;> simp [new, old]
      · simp [deltaRaw, replaceColumn, Grid.raw, height, same]
    · simp [deltaRaw, Grid.raw, height]
  refine ⟨?_, ?_, ?_⟩
  · intro r
    by_cases same : r = q
    · refine ⟨c.H, Nat.le_refl _, ?_, fun z _ => z.isLt⟩
      intro z
      simp [replaceColumn, same, z.isLt]
    · simpa [replaceColumn, same] using pref r
  · rwa [sameDelta]
  · rw [sameDelta]
    intro g active
    obtain ⟨p, member, floor | base⟩ := supported g active
    · exact ⟨p, member, Or.inl floor⟩
    · refine ⟨p, member, Or.inr ?_⟩
      by_cases height : p.z - 1 < c.H
      · by_cases same : p.q = q
        · subst q
          exact by simpa [Grid.raw, replaceColumn, height] using
            support ⟨p.z - 1, height⟩ (by simpa [Grid.raw, height] using base)
        · simpa [Grid.raw, replaceColumn, height, same] using base
      · exact (base (by simp [Grid.raw, height])).elim

/-- Uniform truncation preserves appendability because a crystal-free added group lies in one row. -/
theorem appendableDelta_truncate {D T : Skeleton c} (append : AppendableDelta D T) (height : Nat) :
    AppendableDelta (prefixGrid D (fun _ => height)) (prefixGrid T (fun _ => height)) := by
  obtain ⟨pref, noC, supported⟩ := append
  let d := prefixGrid D (fun _ => height)
  let t := prefixGrid T (fun _ => height)
  let full := deltaRaw D T
  let low := deltaRaw d t
  have truncate (x : Skeleton c) (p : Site c.n) :
      Grid.raw .empty (prefixGrid x (fun _ => height)) p =
        if p.z < height then Grid.raw .empty x p else .empty := by
    by_cases bound : p.z < c.H <;> simp [Grid.raw, prefixGrid, bound]
  have readDelta (p : Site c.n) : low p = if p.z < height then full p else .empty := by
    change (if Grid.raw .empty d p = .empty then Grid.raw .empty t p else .empty) = _
    rw [truncate D p, truncate T p]
    by_cases bound : p.z < height <;> simp [bound, full, deltaRaw]
  refine ⟨?_, ?_, ?_⟩
  · intro q
    obtain ⟨cut, bound, reads, retains⟩ := pref q
    refine ⟨cut, bound, ?_, ?_⟩
    · intro z
      by_cases below : z.val < height <;> simp [prefixGrid, reads, below]
    · intro z crystal
      by_cases below : z.val < height
      · exact retains z (by simpa [prefixGrid, below] using crystal)
      · simp [prefixGrid, below] at crystal
  · intro p
    change low p ≠ .C
    by_cases below : p.z < height <;> simp [readDelta, below, full, noC]
  · intro g group
    obtain ⟨p, hp⟩ := adhesionGroup_has_site low c.H group
    obtain ⟨pInside, pLive⟩ := (occupied_iff _ _ _).mp (adhesionGroups_occupied low c.H group hp)
    have pBelow : p.z < height := by
      by_cases below : p.z < height
      · exact below
      · exact (pLive (by simp [readDelta, below])).elim
    have origin := (occupied_iff _ _ _).mpr ⟨pInside, by simpa [readDelta, pBelow] using pLive⟩
    obtain ⟨original, org, hpOrg⟩ := adhesionGroups_cover full c.H origin
    obtain ⟨a, ha, base⟩ := supported original org
    have path := adhesionGroups_connectedIn full c.H org ha hpOrg
    have lift (b : Site c.n) (walk : ConnectedIn (occupied full c.H) (connected full) b p) :
        b.z < height ∧ ConnectedIn (occupied low c.H) (connected low) b p := by
      induction walk with
      | @seed b live ends =>
        have equal := of_decide_eq_true ends
        subst b
        exact ⟨pBelow, .seed ((occupied_iff _ _ _).mpr ⟨pInside, pLive⟩) ends⟩
      | @step b next live edge rest ih =>
        have horizontal : full b != .empty && full next != .empty && full b != .P && full next != .P &&
            b.z == next.z && ringAdjacent b.q next.q = true := by
          simpa [connected, full, noC] using edge
        have same := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp horizontal).1).2
        have below : b.z < height := same.symm ▸ ih.1
        obtain ⟨inside, present⟩ := (occupied_iff _ _ _).mp live
        have inLow : b ∈ occupied low c.H := (occupied_iff _ _ _).mpr
          ⟨inside, by simpa [readDelta, below] using present⟩
        have lowEdge : connected low b next = true := by
          simpa only [connected, readDelta, ite_eq_left below, ite_eq_left ih.1] using edge
        exact ⟨below, .step inLow lowEdge ih.2⟩
    obtain ⟨aBelow, atLow⟩ := lift a path
    refine ⟨a, adhesionGroups_closed low c.H group hp atLow, ?_⟩
    rcases base with floor | under
    · exact Or.inl floor
    · have below : (a.z - 1) < height := by omega
      exact Or.inr (by simpa [truncate T {a with z := a.z - 1}, below] using under)

private theorem appendable_of_raised_delta {D T E U : Skeleton c} (append : AppendableDelta D T)
    (pref : ColumnPrefix E U) (bottom : Nat)
    (ground : ∀ q, deltaRaw E U ⟨0, q⟩ = .empty)
    (raised : ∀ p : Site c.n, p.z + 1 < c.H →
      deltaRaw E U {p with z := p.z + 1} = if bottom ≤ p.z then deltaRaw D T p else .empty)
    (floor : ∀ p : Site c.n, bottom ≤ p.z → p.z + 1 < c.H → deltaRaw D T p ≠ .empty →
      (p.z = 0 ∨ Grid.raw .empty T {p with z := p.z - 1} ≠ .empty) → Grid.raw .empty U p ≠ .empty) :
    AppendableDelta E U := by
  let old := deltaRaw D T
  let new := deltaRaw E U
  let lift (p : Site c.n) : Site c.n := {p with z := p.z + 1}
  refine ⟨pref, ?_, ?_⟩
  · rintro ⟨z, q⟩ crystal
    by_cases room : z < c.H
    · cases z with
      | zero => simp [ground] at crystal
      | succ z =>
        have value := raised ⟨z, q⟩ room
        change deltaRaw E U {z := (⟨z, q⟩ : Site c.n).z + 1, q := (⟨z, q⟩ : Site c.n).q} = .C at crystal
        rw [value] at crystal
        split at crystal
        · exact append.2.1 _ crystal
        · contradiction
    · simp [deltaRaw, Grid.raw, room] at crystal
  · intro group hg
    obtain ⟨⟨z, q⟩, hp⟩ := adhesionGroup_has_site new c.H hg
    obtain ⟨inside, live⟩ := (occupied_iff _ _ _).mp (adhesionGroups_occupied new c.H hg hp)
    cases z with
    | zero => exact (live (ground q)).elim
    | succ z =>
      let p : Site c.n := ⟨z, q⟩
      have room : p.z + 1 < c.H := inside
      have keep : bottom ≤ p.z := by
        by_cases keep : bottom ≤ p.z
        · exact keep
        · exact (live ((raised p room).trans (ite_eq_right keep))).elim
      have oldLive : old p ≠ .empty := by
        intro empty
        exact live ((raised p room).trans ((ite_eq_left keep).trans empty))
      obtain ⟨g, inOld, hpOld⟩ := adhesionGroups_cover old c.H
        ((occupied_iff _ _ _).mpr ⟨by omega, oldLive⟩)
      obtain ⟨a, ha, supported⟩ := append.2.2 g inOld
      have path := adhesionGroups_connectedIn old c.H inOld ha hpOld
      have translate (b : Site c.n) (path : ConnectedIn (occupied old c.H) (connected old) b p) :
          b.z = p.z ∧ ConnectedIn (occupied new c.H) (connected new) (lift b) (lift p) := by
        induction path with
        | @seed b mem ends =>
          have eq := of_decide_eq_true ends
          subst b
          exact ⟨rfl, .seed ((occupied_iff _ _ _).mpr ⟨inside, live⟩) (by simp)⟩
        | @step b d mem edge rest ih =>
          have horizontal : old b != .empty && old d != .empty && old b != .P && old d != .P &&
              b.z == d.z && ringAdjacent b.q d.q = true := by
            simpa [connected, old, append.2.1] using edge
          have same := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp horizontal).1).2
          have level := same.trans ih.1
          have rb : b.z + 1 < c.H := by omega
          have rd : d.z + 1 < c.H := by omega
          have vb := (raised b rb).trans (ite_eq_left (show bottom ≤ b.z by omega))
          have vd := (raised d rd).trans (ite_eq_left (show bottom ≤ d.z by omega))
          change new (lift b) = old b at vb
          change new (lift d) = old d at vd
          have atLift : lift b ∈ occupied new c.H := (occupied_iff _ _ _).mpr
            ⟨rb, by rw [vb]; exact ((occupied_iff _ _ _).mp mem).2⟩
          have bond : connected new (lift b) (lift d) = true := by
            have noC : old b ≠ .C := append.2.1 b
            simp only [connected, vb, vd]
            simpa [noC, lift, same] using horizontal
          exact ⟨level, .step atLift bond ih.2⟩
      obtain ⟨same, mapped⟩ := translate a path
      have mem := adhesionGroups_closed new c.H hg hp mapped
      have aLive := ((occupied_iff _ _ _).mp (adhesionGroups_occupied old c.H inOld ha)).2
      exact ⟨lift a, mem, Or.inr (floor a (by omega) (by omega) aLive supported)⟩

def raiseWithFloor (x : Skeleton c) (floor arrival : Fin c.n → Role) : Skeleton c := fun z q =>
  match z with
  | ⟨0, _⟩ => floor q
  | ⟨1, _⟩ => arrival q
  | ⟨v + 2, fits⟩ => x ⟨v + 1, Nat.lt_trans (Nat.lt_succ_self _) fits⟩ q

/-- Raising an append certificate with the target ground already in place preserves appendability. -/
theorem appendableDelta_raiseWithFloor {D T : Skeleton c} (append : AppendableDelta D T)
    (floor : Fin c.n → Role) :
    AppendableDelta (raiseWithFloor D floor (T ⟨0, c.heightPositive⟩))
      (raiseWithFloor T floor (T ⟨0, c.heightPositive⟩)) := by
  let E := raiseWithFloor D floor (T ⟨0, c.heightPositive⟩)
  let U := raiseWithFloor T floor (T ⟨0, c.heightPositive⟩)
  have pref : ColumnPrefix E U := by
    intro q
    obtain ⟨cut, bound, reads, retains⟩ := append.1 q
    let next := min c.H (max 2 (cut + 1))
    refine ⟨next, Nat.min_le_left _ _, ?_, ?_⟩
    · rintro ⟨z, fit⟩
      match z with
      | 0 => exact (ite_eq_left (show 0 < next by dsimp [next]; omega)).symm
      | 1 => exact (ite_eq_left (show 1 < next by dsimp [next]; omega)).symm
      | z + 2 =>
        have prior : z + 1 < c.H := by omega
        change D ⟨z + 1, prior⟩ q = (if z + 2 < next then T ⟨z + 1, prior⟩ q else .empty)
        have same : z + 2 < next ↔ z + 1 < cut := by dsimp [next]; omega
        rw [reads]
        change (if z + 1 < cut then T ⟨z + 1, prior⟩ q else .empty) =
          (if z + 2 < next then T ⟨z + 1, prior⟩ q else .empty)
        simp only [same]
    · rintro ⟨z, fit⟩ crystal
      match z with
      | 0 => exact show 0 < next by dsimp [next]; omega
      | 1 => exact show 1 < next by dsimp [next]; omega
      | z + 2 =>
        have prior : z + 1 < c.H := by omega
        have low := retains ⟨z + 1, prior⟩ crystal
        change z + 1 < cut at low
        change z + 2 < next
        dsimp [next]; omega
  apply appendable_of_raised_delta append pref 1
  · intro q
    simp [deltaRaw, Grid.raw, c.heightPositive, E, U, raiseWithFloor]
  · rintro ⟨z, q⟩ room
    change z + 1 < c.H at room
    cases z with
    | zero => simp [deltaRaw, Grid.raw, room, E, U, raiseWithFloor]
    | succ z =>
      have earlier : z + 1 < c.H := by omega
      simp [deltaRaw, Grid.raw, room, earlier, E, U, raiseWithFloor]
  · rintro ⟨z, q⟩ low room _ supported
    change 1 ≤ z at low
    change z + 1 < c.H at room
    have room' : z < c.H := by omega
    have support : Grid.raw .empty T ⟨z - 1, q⟩ ≠ .empty := by
      exact supported.resolve_left (show z ≠ 0 by omega)
    rcases z with _ | z
    · omega
    · cases z with
      | zero => simpa [Grid.raw, room', c.heightPositive, U, raiseWithFloor] using support
      | succ z =>
        have lower : z + 1 < c.H := by omega
        simpa [Grid.raw, room', lower, U, raiseWithFloor] using support

/-- With a common floor and tower, the missing parts of row one can be appended in row two. -/
theorem appendableDelta_prelift {D T : Skeleton c} (append : AppendableDelta D T) (height : 2 < c.H)
    (arrival : Fin c.n → Role) (tower : Fin c.n → Nat)
    (baseCrystal : ∀ q, 3 ≤ tower q → T ⟨1, by omega⟩ q = .C) :
    AppendableDelta
      (preliftGrid D (T ⟨0, c.heightPositive⟩) arrival (fun _ => false) tower)
      (preliftGrid T (T ⟨0, c.heightPositive⟩) arrival (fun _ => false) tower) := by
  let base := T ⟨0, c.heightPositive⟩
  let E := preliftGrid D base arrival (fun _ => false) tower
  let U := preliftGrid T base arrival (fun _ => false) tower
  let one : Fin c.H := ⟨1, by omega⟩
  have oneFits : 1 < c.H := one.isLt
  have first (q : Fin c.n) : E ⟨0, c.heightPositive⟩ q = U ⟨0, c.heightPositive⟩ q := rfl
  have second (q : Fin c.n) : E one q = base q ∧ U one q = base q := ⟨rfl, rfl⟩
  have third (q : Fin c.n) : E ⟨2, height⟩ q = D one q ∧ U ⟨2, height⟩ q = T one q := by
    simp [E, U, preliftGrid, preliftCell, Grid.raw, one, oneFits]
  have upper (z : Fin c.H) (q : Fin c.n) (above : 3 ≤ z.val) :
      E z q = (if z.val ≤ tower q then .C else .empty) ∧
      U z q = (if z.val ≤ tower q then .C else .empty) := by
    obtain ⟨h, hh⟩ : ∃ h, z.val = h + 3 := ⟨z.val - 3, by omega⟩
    simp [E, U, preliftGrid, preliftCell, hh]
  have pref : ColumnPrefix E U := by
    intro q
    obtain ⟨cut, _, reads, retains⟩ := append.1 q
    by_cases inside : 1 < cut
    · refine ⟨c.H, Nat.le_refl _, ?_, fun z _ => z.isLt⟩
      intro z
      rw [ite_eq_left z.isLt]
      rcases z with ⟨z, bound⟩
      match z with
      | 0 => exact first q
      | 1 => exact (second q).1.trans (second q).2.symm
      | 2 => exact (third q).1.trans (((reads one).trans (ite_eq_left inside)).trans (third q).2.symm)
      | z + 3 => exact (upper ⟨z + 3, bound⟩ q (by simp)).1.trans (upper ⟨z + 3, bound⟩ q (by simp)).2.symm
    · have noCrystal : T one q ≠ .C := fun crystal => inside (retains one crystal)
      have short : tower q < 3 := Nat.lt_of_not_ge fun high => noCrystal (baseCrystal q high)
      refine ⟨2, by omega, ?_, ?_⟩
      · rintro ⟨z, bound⟩
        match z with
        | 0 => exact (first q).trans (ite_eq_left (by decide : 0 < 2)).symm
        | 1 => exact ((second q).1.trans (second q).2.symm).trans (ite_eq_left (by decide : 1 < 2)).symm
        | 2 => exact ((third q).1.trans ((reads one).trans (ite_eq_right inside))).trans (ite_eq_right (by decide : ¬ 2 < 2)).symm
        | z + 3 =>
          exact ((upper ⟨z + 3, bound⟩ q (by simp)).1.trans
            (ite_eq_right (show ¬ z + 3 ≤ tower q by omega))).trans
            (ite_eq_right (show ¬ z + 3 < 2 by omega)).symm
      · rintro ⟨z, bound⟩ crystal
        match z with
        | 0 => exact (by decide : 0 < 2)
        | 1 => exact (by decide : 1 < 2)
        | 2 => exact (noCrystal ((third q).2.symm.trans crystal)).elim
        | z + 3 =>
          have empty := (upper ⟨z + 3, bound⟩ q (by simp)).2.trans
            (ite_eq_right (show ¬ z + 3 ≤ tower q by omega))
          rw [empty] at crystal
          contradiction
  have delta : AppendableDelta (prefixGrid D (fun _ => 2)) (prefixGrid T (fun _ => 2)) :=
    appendableDelta_truncate append 2
  apply appendable_of_raised_delta delta pref 1
  · intro q
    simp [deltaRaw, Grid.raw, c.heightPositive, first q]
  · rintro ⟨z, q⟩ room
    change z + 1 < c.H at room
    match z with
    | 0 =>
      have zero : deltaRaw E U ⟨1, q⟩ = .empty := by
        change (if Grid.raw .empty E ⟨1, q⟩ = .empty then Grid.raw .empty U ⟨1, q⟩ else .empty) = .empty
        rw [show Grid.raw .empty E ⟨1, q⟩ = E one q from dite_eq_left oneFits,
          show Grid.raw .empty U ⟨1, q⟩ = U one q from dite_eq_left oneFits]
        simp [second q]
      exact zero
    | 1 => simp [deltaRaw, Grid.raw, room, oneFits, prefixGrid, third q, one]
    | z + 2 =>
      have above : 3 ≤ (⟨z + 3, room⟩ : Fin c.H).val := by simp
      have below : z + 2 < c.H := by omega
      by_cases towerRoom : z + 3 ≤ tower q <;>
        simp [deltaRaw, Grid.raw, room, below, prefixGrid, upper ⟨z + 3, room⟩ q above, towerRoom,
          show ¬ z + 2 < 2 by omega]
  · rintro ⟨z, q⟩ low room live floor
    change 1 ≤ z at low
    change z + 1 < c.H at room
    have row : z = 1 := by
      by_cases below : z < 2
      · omega
      · have fit : z < c.H := by omega
        exact (live (by simp [deltaRaw, Grid.raw, fit, prefixGrid, below])).elim
    subst z
    have under : base q ≠ .empty := by simpa [base, Grid.raw, c.heightPositive, prefixGrid] using floor
    simpa [Grid.raw, oneFits, one, (second q).2] using under

private theorem prelift_rotate {x : Skeleton c} (base arrival : Fin c.n → Role)
    (drop : Fin c.n → Bool) (tower : Fin c.n → Nat) (k : Nat) :
    rotate (preliftGrid x base arrival drop tower) k =
      preliftGrid (rotate x k) (base ∘ fun q => unturnCol q k) (arrival ∘ fun q => unturnCol q k)
        (drop ∘ fun q => unturnCol q k) (tower ∘ fun q => unturnCol q k) := by
  funext z q
  have value : Grid.raw .empty (rotate x k) ⟨1, q⟩ = Grid.raw .empty x ⟨1, unturnCol q k⟩ := by
    by_cases room : 1 < c.H <;> simp only [Grid.raw, room, dite_true, dite_false] <;> rfl
  rcases z with ⟨z, hz⟩
  match z with
  | 0 => rfl
  | 1 => rfl
  | 2 =>
    change preliftCell x base arrival drop tower ⟨2, unturnCol q k⟩ =
      preliftCell (rotate x k) (base ∘ fun p => unturnCol p k) (arrival ∘ fun p => unturnCol p k)
        (drop ∘ fun p => unturnCol p k) (tower ∘ fun p => unturnCol p k) ⟨2, q⟩
    simp only [preliftCell, Function.comp_apply, value]
  | h + 3 => rfl

private theorem rotate_root_certificate (x : Skeleton (FourConfig H positive)) (root : RootFamily x)
    (k : Nat) : RootFamily (rotate x k) := by
  have comp (y : Skeleton (FourConfig H positive)) (a b : Nat) :
      rotate (rotate y a) b = rotate y (a + b) := by
    funext z q
    unfold rotate
    congr 1
    apply Fin.ext
    have bounded := q.isLt
    change q.val < 4 at bounded
    change (((q.val + 4 - b % 4) % 4) + 4 - a % 4) % 4 = (q.val + 4 - (a + b) % 4) % 4
    omega
  have nonempty (live : NonemptyGrid spatial x) : NonemptyGrid spatial (rotate x k) := by
    obtain ⟨z, q, used⟩ := live
    refine ⟨z, turnCol q k, ?_⟩
    change x z (unturnCol (turnCol q k) k) ≠ .empty
    rwa [unturn_turn]
  rcases root with base | tight | ⟨a, half, made⟩ | ⟨h1, h2, a, first, second, mh1, mh2, eq⟩
  · exact Or.inl ⟨nonempty base.1, fun z q => base.2 z (unturnCol q k)⟩
  · exact Or.inr (Or.inl ⟨nonempty tight.1, fun q => tight.2 (unturnCol q k)⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨4 - k % 4 + a, ?_, .unary (.rotate k) made (nonempty (made_nonempty made))⟩))
    rw [← comp, rotate_cancel]
    exact half
  · refine Or.inr (Or.inr (Or.inr ⟨h1, h2, a + k, first, second, mh1, mh2, ?_⟩))
    rw [eq, comp]

/-- The complete prelift, including the original row-one arrivals, has a zero-pin tail. -/
theorem four_prelift_full_first_stage {r y : Skeleton (FourConfig H positive)}
    (root : RootFamily r) (built : SpatialMake r) (initial : TailForm r y 0) (height : 2 < H) (le5 : H ≤ 5)
    (arrival : Fin 4 → Role) (tower : Fin 4 → Nat) (crystal : ∃ q, Grid.raw .empty y ⟨1, q⟩ = .C)
    (baseCrystal : ∀ q, 3 ≤ tower q → Grid.raw .empty y ⟨1, q⟩ = .C) :
    ∃ r', RootFamily r' ∧ SpatialMake r' ∧
      TailForm r' (preliftGrid y (y ⟨0, positive⟩) arrival (fun _ => false) tower) 0 := by
  obtain ⟨k, _, cut, newRoot, feasible, root', made', initial'⟩ :=
    four_prelift_first_stage root built initial height le5 arrival (fun _ => false) tower crystal baseCrystal
  let c := FourConfig H positive
  let first := preliftGrid (prefixGrid y cut) (y ⟨0, positive⟩) arrival (fun _ => false) tower
  have equiv := prelift_rotate (x := prefixGrid y cut) (y ⟨0, positive⟩) arrival (fun _ => false) tower k
  have chain : StackAppend newRoot (rotate first k) := by
    change StackAppend newRoot (rotate (preliftGrid (prefixGrid y cut) (y ⟨0, positive⟩) arrival (fun _ => false) tower) k)
    rw [equiv]
    exact initial'
  let inv := 4 - k % 4
  let aligned := rotate newRoot inv
  have controlled := four_closure_K rfl newRoot made'
  have prepared := stackAppend_rotate_of_K controlled chain inv
  rw [rotate_cancel] at prepared
  have liftBase (q : Fin 4) (tall : 3 ≤ tower q) : y ⟨1, show 1 < H by omega⟩ q = .C := by
    have one : 1 < H := by omega
    simpa [Grid.raw, one] using baseCrystal q tall
  have extra := appendableDelta_prelift feasible.2.2.2.1 height arrival tower liftBase
  have alignedMade : SpatialMake aligned := by
    refine .unary (.rotate inv) made' ?_
    obtain ⟨z, q, used⟩ := made_nonempty made'
    refine ⟨z, turnCol q inv, ?_⟩
    change newRoot z (unturnCol (turnCol q inv) inv) ≠ .empty
    rwa [unturn_turn]
  have alignedK := four_closure_K rfl aligned alignedMade
  refine ⟨aligned, rotate_root_certificate newRoot root' inv, alignedMade, .zero ?_⟩
  exact (stackAppend_iff_appendable _ _ alignedK).mpr
    (appendableDelta_trans ((stackAppend_iff_appendable _ _ alignedK).mp prepared) extra)

-- Everything above a uniform crystal-preserving cut can be put back by ordinary stacks.
theorem appendableDelta_above_crystals (T : Skeleton c) (controls : K T) (cut : Nat)
    (bounded : cut ≤ c.H) (retains : ∀ z q, T z q = .C → z.val < cut) :
    AppendableDelta (prefixGrid T (fun _ => cut)) T := by
  let D := prefixGrid T (fun _ => cut)
  let raw := Grid.raw Role.empty T
  let delta := deltaRaw D T
  have pref : ColumnPrefix D T := fun q => ⟨cut, bounded, fun _ => rfl, fun z => retains z q⟩
  have noC := columnPrefix_delta_crystal_free pref
  have reads (p : Site c.n) (inside : p.z < c.H) :
      delta p = if cut ≤ p.z then raw p else .empty := by
    by_cases hi : cut ≤ p.z
    · simp [delta, deltaRaw, D, prefixGrid, raw, Grid.raw, inside, hi, Nat.not_lt_of_ge hi]
    · by_cases value : T ⟨p.z, inside⟩ p.q = .empty <;>
        simp [delta, deltaRaw, D, prefixGrid, raw, Grid.raw, inside, hi, Nat.lt_of_not_ge hi, value]
  refine ⟨pref, noC, ?_⟩
  intro g hg
  obtain ⟨p, member⟩ := adhesionGroup_has_site delta c.H hg
  have pathFloor {p : Site c.n} (path : Reaches (occupied raw c.H) (supportWalk raw) (supportSeed raw true) p)
      (member : p ∈ g) : ∃ a ∈ g, a.z = 0 ∨ raw {a with z := a.z - 1} ≠ .empty := by
    induction path with
    | @seed a ha seed =>
      rcases Bool.or_eq_true_iff.mp seed with floor | pin
      · exact ⟨a, member, Or.inl (beq_iff_eq.mp floor)⟩
      · have r := beq_iff_eq.mp (Bool.and_eq_true_iff.mp pin).2
        have supported := List.all_eq_true.mp (Bool.and_eq_true_iff.mp controls).1 a ha
        change (raw a != .P || a.z == 0 || raw {a with z := a.z - 1} != .empty) = true at supported
        exact ⟨a, member, by simpa [r, Bool.or_eq_true_iff] using supported⟩
    | @step a b ha edge rest ih =>
      rcases Bool.or_eq_true_iff.mp edge with bond | below
      · have aInside := ((occupied_iff _ _ _).mp ha).1
        have aLive := ((occupied_iff _ _ _).mp (adhesionGroups_occupied delta c.H hg member)).2
        have aHigh : cut ≤ a.z := by
          by_cases high : cut ≤ a.z
          · exact high
          · exact (aLive (by rw [reads a aInside, ite_eq_right high])).elim
        have aNoC : raw a ≠ .C := by
          intro crystal
          have belowCut := retains ⟨a.z, aInside⟩ a.q (by simpa [raw, Grid.raw, aInside] using crystal)
          exact (Nat.not_lt_of_ge aHigh) belowCut
        have horizontal : raw a != .empty && raw b != .empty && raw a != .P && raw b != .P &&
            a.z == b.z && ringAdjacent a.q b.q = true := by
          simpa [connected, aNoC] using bond
        have flat := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp horizontal).1).2
        obtain ⟨bInside, bLive⟩ := (occupied_iff _ _ _).mp (reaches_domain rest)
        have aValue := (reads a aInside).trans (ite_eq_left aHigh)
        have bValue := (reads b bInside).trans (ite_eq_left (flat ▸ aHigh))
        have bOccupied : b ∈ occupied delta c.H := (occupied_iff _ _ _).mpr ⟨bInside, bValue.symm ▸ bLive⟩
        have adjacent : connected delta b a = true := by
          rw [connected_symmetric delta]
          simpa only [connected, aValue, bValue] using bond
        have reach : ConnectedIn (occupied delta c.H) (connected delta) b a :=
          .step bOccupied adjacent (.seed (adhesionGroups_occupied delta c.H hg member) (by simp))
        exact ih (adhesionGroups_closed delta c.H hg member reach)
      · have same := beq_iff_eq.mp (Bool.and_eq_true_iff.mp below).1
        have lower := beq_iff_eq.mp (Bool.and_eq_true_iff.mp below).2
        have level : b.z = a.z - 1 := by omega
        have eq : b = {a with z := a.z - 1} := by
          cases a
          cases b
          simp_all
        exact ⟨a, member, Or.inr (eq ▸ ((occupied_iff _ _ _).mp (reaches_domain rest)).2)⟩
  obtain ⟨inside, live⟩ := (occupied_iff _ _ _).mp (adhesionGroups_occupied delta c.H hg member)
  have targetLive : raw p ≠ .empty := by
    intro empty
    apply live
    rw [reads p inside, empty]
    split <;> rfl
  have atTarget := (occupied_iff _ _ _).mpr ⟨inside, targetLive⟩
  exact pathFloor (controllable_walk_in T controls raw c.H (fun _ h => ⟨h, rfl⟩) atTarget) member

/-- Completing a crystal-preserving replay prefix adds no pins to the tail. -/
theorem four_tail_replay_complete_prefix {r T : Skeleton (FourConfig H positive)} (built : SpatialMake r)
    (controls : K T) (cut : Nat) (bounded : cut ≤ H) (retains : ∀ z q, T z q = .C → z.val < cut)
    (replay : TailForm r (prefixGrid T (fun _ => cut)) j) : TailForm r T j := by
  have extension := appendableDelta_above_crystals T controls cut bounded retains
  have add {D : Skeleton (FourConfig H positive)} (fixed : K D)
      (before : StackAppend D (prefixGrid T (fun _ => cut))) : StackAppend D T :=
    (stackAppend_iff_appendable _ _ fixed).mpr
      (appendableDelta_trans ((stackAppend_iff_appendable _ _ fixed).mp before) extension)
  cases replay with
  | zero before => exact .zero (add (four_closure_K rfl r built) before)
  | step earlier before =>
    have made := tailForm_preserves_spatialMake rfl built earlier
    have pinMade : SpatialMake (pin spatial _) := .unary .pin made
      (pin_nonempty_of_K _ (four_closure_K rfl _ made) (made_nonempty made))
    exact .step earlier (add (four_closure_K rfl _ pinMade) before)

/-- A low crystal has a gapless column beneath it: a hole and its ordinary stop would cost two slots. -/
theorem tailForm_low_crystal_column_full {r y : Skeleton c} (tail : TailForm r y i) (good : A y)
    (z : Fin c.H) (q : Fin c.n) (low : z.val ≤ 1 + i) (crystal : y z q = .C) :
    ∀ t < z.val, Grid.raw .empty y ⟨t, q⟩ ≠ .empty := by
  let raw := Grid.raw Role.empty y
  intro hole below vacant
  have rules := (admissible_iff_column_rules y).mp good
  have target : raw ⟨z.val, q⟩ = .C := by simp [raw, Grid.raw, z.isLt, crystal]
  by_cases zero : i = 0
  · have atOne : z.val = 1 := by omega
    have holeZero : hole = 0 := by omega
    have ground : raw ⟨0, q⟩ = .empty := holeZero ▸ vacant
    have fits : 1 < c.H := atOne ▸ z.isLt
    have above : raw ⟨1, q⟩ = .C := atOne ▸ target
    obtain ⟨s, hs, ordinary, _⟩ := rules.2.2.1 1 fits q above (by decide) ground
    have eq : s = 0 := by omega
    change raw ⟨s, q⟩ = .N at ordinary
    rw [eq, ground] at ordinary
    contradiction
  have pinBound := tailForm_pin_le_column_cap tail z q crystal
  have found : ((List.range z.val).any (fun t => raw ⟨t, q⟩ == .empty)) = true :=
    List.any_eq_true.mpr ⟨hole, List.mem_range.mpr below, beq_iff_eq.mpr vacant⟩
  have extra : holeBelow y z q = 1 := by simp [holeBelow, raw, found]
  have count : ordinaryBelow y z q = 0 := by rw [extra] at pinBound; omega
  change ((List.range z.val).filter (fun t => raw ⟨t, q⟩ == .N)).length = 0 at count
  have noOrdinary (t : Nat) (lt : t < z.val) : raw ⟨t, q⟩ ≠ .N := by
    intro material
    have mem : t ∈ (List.range z.val).filter (fun s => raw ⟨s, q⟩ == .N) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr lt, beq_iff_eq.mpr material⟩
    rw [List.length_eq_zero_iff.mp count] at mem
    simp at mem
  have empties (t : Nat) (after : hole ≤ t) (within : t ≤ z.val) : raw ⟨t, q⟩ = .empty := by
    induction t with
    | zero =>
      have eq : hole = 0 := by omega
      exact eq ▸ vacant
    | succ t ih =>
      by_cases eq : hole = t + 1
      · exact eq ▸ vacant
      have preceding := ih (by omega) (by omega)
      have inside : t + 1 < c.H := by have := z.isLt; omega
      cases material : raw ⟨t + 1, q⟩ with
      | empty => rfl
      | N =>
        by_cases same : t + 1 = z.val
        · rw [← same, material] at target
          contradiction
        · exact (noOrdinary _ (by omega) material).elim
      | C =>
        obtain ⟨s, hs, stop, _⟩ := rules.2.2.1 (t + 1) inside q material (by omega) preceding
        exact (noOrdinary s (by omega) stop).elim
      | P =>
        have supported := (supportedPins_iff _ _).mp rules.1 t (Nat.lt_of_succ_lt inside) q material inside
        exact (supported preceding).elim
  rw [empties z.val (Nat.le_of_lt below) (Nat.le_refl _)] at target
  contradiction

private def stationarySite (raw : Raw n Role) (height : Nat) (p : Site n) : Prop :=
  p ∈ (stationaryGroups (adhesionGroups raw height)).flatten

private theorem stationary_pair {raw : Raw n Role} {height : Nat} {p : Site n}
    (fixed : stationarySite raw height p) : (p, p) ∈ settlement raw height [] := by
  obtain ⟨g, hg, hp⟩ := List.mem_flatten.mp fixed
  exact settlement_keeps_fixed raw height [] hg hp

private def liftSites (U : List (Site n)) : List (Site n) :=
  U.map (fun p => {p with z := p.z + 1}) ++
    (U.filter (fun p => p.z == 0)).map (fun p => ⟨0, p.q⟩)

private theorem lifted_stationary_in (y : Skeleton c) (U : List (Site c.n)) (cap : Nat)
    (closed : SupportClosed (Grid.raw .empty y) c.H U)
    (retained : ∀ p ∈ U, p.z < c.H - 1 ∧ ¬ pinDeletes y p)
    (bound : ∀ p ∈ U, p.z + 1 ≤ cap) (input : Raw c.n Role)
    (agreesLow : ∀ p, p.z ≤ cap → input p = pinInput spatial y p)
    {p : Site c.n} (mem : p ∈ liftSites U) : stationarySite input c.H p := by
  let original := pinInput spatial y
  have originalClosed : SupportClosed original c.H (liftSites U) :=
    (support_subset_lift_pin y U closed (fun p hp => ⟨(retained p hp).1,
      fun g hg hm => (retained p hp).2 ⟨g, hg, hm⟩⟩)).1
  have lives (s : Site c.n) (hs : s ∈ liftSites U) : s ∈ occupied input c.H ∧ input s = original s := by
    have within : s.z ≤ cap := by
      rcases List.mem_append.mp hs with up | bottom
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp up
        exact bound d hd
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp bottom
        exact Nat.zero_le _
    have eq := agreesLow s within
    obtain ⟨height, live⟩ := (occupied_iff _ _ _).mp (originalClosed.occupied s hs)
    exact ⟨(occupied_iff _ _ _).mpr ⟨height, fun zero => live (eq.symm.trans zero)⟩, eq⟩
  have after := support_subset_relabel original input c.H (liftSites U) originalClosed lives
  obtain ⟨g, hg, hp⟩ := adhesionGroups_cover input c.H (after.occupied p mem)
  have route := support_subset_stationary_reaches input c.H (liftSites U) after g hg ⟨p, mem, hp⟩
  exact List.mem_flatten.mpr ⟨g, reaches_domain route, hp⟩

private theorem pin_low_crystal_stationary_in {r y : Skeleton c} (tail : TailForm r y i) (good : A y)
    (z : Fin c.H) (q : Fin c.n) (low : z.val ≤ 1 + i) (crystal : y z q = .C)
    (room : z.val + 1 < c.H) (unbroken : ¬ pinDeletes y ⟨z.val, q⟩) (input : Raw c.n Role)
    (agreesLow : ∀ p, p.z ≤ z.val + 1 → input p = pinInput spatial y p) :
    ∀ h ≤ z.val + 1, stationarySite input c.H ⟨h, q⟩ := by
  let raw := Grid.raw Role.empty y
  let U : List (Site c.n) := (List.range (z.val + 1)).map (fun h => ⟨h, q⟩)
  have anchor : raw ⟨z.val, q⟩ = .C := by simp [raw, Grid.raw, z.isLt, crystal]
  have packed (h : Nat) (le : h ≤ z.val) : raw ⟨h, q⟩ ≠ .empty := by
    by_cases below : h < z.val
    · exact tailForm_low_crystal_column_full tail good z q low crystal h below
    · have eq : h = z.val := by omega
      rw [eq, anchor]
      decide
  have inU (h : Nat) (le : h ≤ z.val) : (⟨h, q⟩ : Site c.n) ∈ U :=
    List.mem_map.mpr ⟨h, List.mem_range.mpr (Nat.lt_succ_of_le le), rfl⟩
  have closed : SupportClosed raw c.H U := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨h, hit, rfl⟩ := List.mem_map.mp hp
      have le := Nat.le_of_lt_succ (List.mem_range.mp hit)
      exact (occupied_iff _ _ _).mpr ⟨show h < c.H by omega, packed h le⟩
    · have walk (h : Nat) (le : h ≤ z.val) : Reaches U (supportWalk raw) (supportSeed raw true) ⟨h, q⟩ := by
        induction h with
        | zero => exact .seed (inU 0 le) (by simp [supportSeed])
        | succ h ih =>
          exact .step (inU (h + 1) le) (by simp [supportWalk, lowerStep]) (ih (by omega))
      intro p hp
      obtain ⟨h, hit, rfl⟩ := List.mem_map.mp hp
      exact walk h (Nat.le_of_lt_succ (List.mem_range.mp hit))
    · intro p hp _ _
      obtain ⟨h, hit, rfl⟩ := List.mem_map.mp hp
      exact inU (h - 1) (by have := List.mem_range.mp hit; omega)
  have retained : ∀ p ∈ U, p.z < c.H - 1 ∧ ∀ g ∈ pinBroken c raw, p ∉ g := by
    intro p hp
    obtain ⟨h, bound, rfl⟩ := List.mem_map.mp hp
    have le := Nat.le_of_lt_succ (List.mem_range.mp bound)
    refine ⟨show h < c.H - 1 by omega, ?_⟩
    intro g broken member
    by_cases eq : h = z.val
    · exact unbroken ⟨g, broken, eq ▸ member⟩
    · have group := (List.mem_filter.mp broken).1
      have material := fusionGroups_sites_crystal raw c.H group member
      have fits : h < c.H := by omega
      have count := tailForm_pin_le_crystal tail ⟨h, fits⟩ q (by simpa [raw, Grid.raw, fits] using material)
      change i ≤ h at count
      have next : h + 1 = z.val := by omega
      have bond : fused raw ⟨z.val, q⟩ ⟨h, q⟩ = true := by
        simp [fused, connected, anchor, material, next]
      exact unbroken ⟨g, broken, fusionGroups_closed_at_edge raw c.H group member z.isLt bond⟩
  have fixed {p : Site c.n} (mem : p ∈ liftSites U) : stationarySite input c.H p :=
    lifted_stationary_in y U (z.val + 1) closed (fun s hs => ⟨(retained s hs).1,
      fun ⟨g, hg, hm⟩ => (retained s hs).2 g hg hm⟩) (by
      intro s hs
      obtain ⟨l, bound, rfl⟩ := List.mem_map.mp hs
      have := List.mem_range.mp bound
      change l + 1 ≤ z.val + 1
      omega) input agreesLow mem
  intro h le
  cases h with
  | zero => exact fixed (List.mem_append_right _ (List.mem_map.mpr
      ⟨⟨0, q⟩, List.mem_filter.mpr ⟨inU 0 (Nat.zero_le _), by simp⟩, rfl⟩))
  | succ h => exact fixed (List.mem_append_left _ (List.mem_map.mpr
      ⟨⟨h, q⟩, inU h (Nat.le_of_succ_le_succ le), rfl⟩))

/-- An unbroken low crystal and its packed column retain every lifted cell, even in a deletion slot. -/
theorem tailForm_pin_preserves_low_crystal_column {r y : Skeleton c} (tail : TailForm r y i) (good : A y)
    (z : Fin c.H) (q : Fin c.n) (low : z.val ≤ 1 + i) (crystal : y z q = .C)
    (room : z.val + 1 < c.H) (unbroken : ¬ pinDeletes y ⟨z.val, q⟩) :
    (∀ h ≤ z.val + 1, Grid.raw .empty (pin spatial y) ⟨h, q⟩ = pinInput spatial y ⟨h, q⟩) ∧
      Grid.raw .empty (pin spatial y) ⟨z.val + 1, q⟩ = .C := by
  have fixed := pin_low_crystal_stationary_in tail good z q low crystal room unbroken (pinInput spatial y) (fun _ _ => rfl)
  have values (h : Nat) (bound : h ≤ z.val + 1) :
      Grid.raw .empty (pin spatial y) ⟨h, q⟩ = pinInput spatial y ⟨h, q⟩ :=
    (collapse_read_origin c _ c.H (stationary_pair (fixed h bound)) (show h < c.H by omega)).2
  have material : Grid.raw .empty y ⟨z.val, q⟩ = .C := by simp [Grid.raw, z.isLt, crystal]
  exact ⟨values, (values _ (Nat.le_refl _)).trans ((pin_input_raise_of_unbroken y _ room unbroken).trans material)⟩

private theorem clock_raw (y : Skeleton c) (i : Nat) (p : Site c.n) :
    Grid.raw .empty (pinClockPrefix y i) p =
      if p.z < c.H ∧ p.z ≤ i ∧ Grid.raw .empty y p ≠ .C then Grid.raw .empty y p else .empty := by
  rcases p with ⟨z, q⟩
  by_cases within : z < c.H
  · have value : Grid.raw .empty (pinClockPrefix y i) ⟨z, q⟩ = pinClockPrefix y i ⟨z, within⟩ q :=
      dite_eq_left within
    rw [value]
    change (if z ≤ i && Grid.raw .empty y ⟨z, q⟩ != .C then Grid.raw .empty y ⟨z, q⟩ else .empty) = _
    simp [within]
  · simp [Grid.raw, within]

private theorem pin_clock_stationary_in {r y : Skeleton c} (tail : TailForm r y i) (room : i + 1 < c.H)
    (p : Site c.n) (low : p.z ≤ i) (present : Grid.raw .empty y p ≠ .empty)
    (nonCrystal : Grid.raw .empty y p ≠ .C) (input : Raw c.n Role)
    (agreesLow : ∀ s, s.z ≤ i + 1 → input s = pinInput spatial y s) :
    stationarySite input c.H {p with z := p.z + 1} := by
  let raw := Grid.raw Role.empty y
  let clock := pinClockPrefix y i
  let view := Grid.raw Role.empty clock
  let U := occupied view c.H
  have ground := pin_clock_prefix_grounded tail (by omega)
  have controls := grounded_controllable clock ground
  have read (s : Site c.n) (mem : s ∈ U) : s.z ≤ i ∧ raw s ≠ .C ∧ view s = raw s := by
    obtain ⟨_, live⟩ := (occupied_iff _ _ _).mp mem
    have value : view s = (if s.z < c.H ∧ s.z ≤ i ∧ raw s ≠ .C then raw s else .empty) := clock_raw y i s
    split at value
    · rename_i admissible
      exact ⟨admissible.2.1, admissible.2.2, value⟩
    · exact (live value).elim
  have closed : SupportClosed view c.H U := by
    refine ⟨fun _ h => h, fun s h => controllable_walk_in clock controls view c.H (fun _ m => ⟨m, rfl⟩) h, ?_⟩
    intro s mem pin positive
    obtain ⟨height, _⟩ := (occupied_iff _ _ _).mp mem
    have supported := List.all_eq_true.mp (Bool.and_eq_true_iff.mp controls).1 s mem
    change (view s != .P || s.z == 0 || view {s with z := s.z - 1} != .empty) = true at supported
    exact (occupied_iff _ _ _).mpr ⟨by change s.z - 1 < c.H; omega,
      by simpa [pin, Nat.ne_of_gt positive] using supported⟩
  have kept (s : Site c.n) (mem : s ∈ U) : s ∈ occupied raw c.H ∧ raw s = view s := by
    obtain ⟨bound, live⟩ := (occupied_iff _ _ _).mp mem
    have eq := (read s mem).2.2
    exact ⟨(occupied_iff _ _ _).mpr ⟨bound, eq ▸ live⟩, eq.symm⟩
  have original := support_subset_relabel view raw c.H U closed kept
  have intact : ∀ s ∈ U, s.z < c.H - 1 ∧ ∀ g ∈ pinBroken c raw, s ∉ g := by
    intro s member
    obtain ⟨level, noC, _⟩ := read s member
    exact ⟨by omega, fun g broken hit => pin_noncrystal_unbroken y s noC ⟨g, broken, hit⟩⟩
  have inView : p ∈ U := by
    have bound : p.z < c.H := by omega
    have eq : view p = raw p := (clock_raw y i p).trans (ite_eq_left ⟨bound, low, nonCrystal⟩)
    exact (occupied_iff _ _ _).mpr ⟨bound, eq.symm ▸ present⟩
  exact lifted_stationary_in y U (i + 1) original (fun s hs => ⟨(intact s hs).1,
      fun ⟨g, hg, hm⟩ => (intact s hs).2 g hg hm⟩)
    (fun s hs => Nat.succ_le_succ (read s hs).1) input agreesLow
    (List.mem_append_left _ (List.mem_map.mpr ⟨p, inView, rfl⟩))

/-- Noncrystal cells at or below the pin clock lift intact even when the pin deletes low crystals. -/
theorem tailForm_pin_clock_cells_fixed {r y : Skeleton c} (tail : TailForm r y i) (room : i + 1 < c.H)
    (p : Site c.n) (low : p.z ≤ i) (present : Grid.raw .empty y p ≠ .empty)
    (nonCrystal : Grid.raw .empty y p ≠ .C) :
    Grid.raw .empty (pin spatial y) {p with z := p.z + 1} = Grid.raw .empty y p := by
  have fixed := pin_clock_stationary_in tail room p low present nonCrystal (pinInput spatial y) (fun _ _ => rfl)
  have place := collapse_read_origin c _ c.H (stationary_pair fixed) (show p.z + 1 < c.H by omega)
  exact place.2.trans (pin_input_raise_of_unbroken y p (by omega) (pin_noncrystal_unbroken y p nonCrystal))

private theorem pin_raised_live {y : Skeleton c} (s : Site c.n)
    (live : pinInput spatial y {s with z := s.z + 1} ≠ .empty) :
    pinInput spatial y {s with z := s.z + 1} = Grid.raw .empty y s ∧ ¬ pinDeletes y s := by
  rcases s with ⟨z, q⟩
  let raw := Grid.raw Role.empty y
  change (if z < c.H - 1 && !(pinBroken c raw).any (·.contains ⟨z, q⟩) then raw ⟨z, q⟩ else .empty) ≠ .empty at live
  split at live
  · rename_i intact
    have kept := (Bool.and_eq_true_iff.mp intact).2
    refine ⟨?_, fun ⟨g, hg, hm⟩ => ?_⟩
    · change (if z < c.H - 1 && !(pinBroken c raw).any (·.contains ⟨z, q⟩) then raw ⟨z, q⟩ else .empty) = _
      exact ite_eq_left intact
    · have deleted : (pinBroken c raw).any (·.contains (⟨z, q⟩ : Site c.n)) = true :=
        List.any_eq_true.mpr ⟨g, hg, by simpa using hm⟩
      rw [deleted] at kept
      contradiction
  · exact (live rfl).elim

private theorem stationary_ground_site (raw : Raw n Role) (height : Nat) (q : Fin n)
    (room : 0 < height) (live : raw ⟨0, q⟩ ≠ .empty) : stationarySite raw height ⟨0, q⟩ := by
  obtain ⟨g, hg, hp⟩ := adhesionGroups_cover raw height ((occupied_iff _ _ _).mpr ⟨room, live⟩)
  exact List.mem_flatten.mpr ⟨g, stationaryGroups_ground _ hg (List.any_eq_true.mpr ⟨_, hp, by simp⟩), hp⟩

private theorem stationary_adjacent_cell (raw : Raw n Role) (height : Nat) {a b : Site n}
    (anchor : stationarySite raw height a) (live : b ∈ occupied raw height)
    (bond : connected raw b a = true) : stationarySite raw height b := by
  obtain ⟨g, fixed, ha⟩ := List.mem_flatten.mp anchor
  have group := stationaryGroups_subset _ fixed
  have path : ConnectedIn (occupied raw height) (connected raw) b a :=
    .step live bond (.seed (adhesionGroups_occupied raw height group ha) (by simp))
  exact List.mem_flatten.mpr ⟨g, fixed, adhesionGroups_closed raw height group ha path⟩

private def lowDeletionLanding (input : Raw n Role) (cap : Nat) (s : Site n) : Site n :=
  if s.z = cap ∧ input s = .P ∧ input {s with z := s.z - 1} = .empty then
    {s with z := s.z - 1} else s

private theorem pin_deletion_low_placements {r x : Skeleton (FourConfig H positive)}
    (built : SpatialMake r) (tail : TailForm r x i) (room : i + 2 < H)
    (retained : Grid.raw .empty (pin spatial x) ⟨i + 2, 0⟩ = .C)
    (deletes : ∃ a : Site 4, a.z ≤ i + 1 ∧ pinDeletes x a) (input : Raw 4 Role)
    (agreesLow : ∀ s, s.z ≤ i + 2 → input s = pinInput spatial x s) :
    ∀ s, s.z ≤ i + 2 → input s ≠ .empty →
      (lowDeletionLanding (pinInput spatial x) (i + 2) s, s) ∈ settlement input H [] ∧
        (stationarySite input H s ∨ input s = .P) := by
  let before := Grid.raw Role.empty x
  let pulse := pinInput spatial x
  have good := spatialMake_implies_A x (tailForm_preserves_spatialMake rfl built tail)
  have agrees (s : Site 4) (hs : s.z ≤ i + 1) : input s = pulse s := agreesLow s (by omega)
  have crystalFixed (z : Nat) (q : Fin 4) (low : z ≤ i + 1) (crystal : before ⟨z, q⟩ = .C)
      (kept : ¬ pinDeletes x ⟨z, q⟩) : ∀ h ≤ z + 1, stationarySite input H ⟨h, q⟩ := by
    have fits : z < H := by omega
    have live : x ⟨z, fits⟩ q = .C := by simpa [before, Grid.raw, fits] using crystal
    exact pin_low_crystal_stationary_in tail good ⟨z, fits⟩ q (show z ≤ 1 + i by omega) live
      (show z + 1 < H by omega) kept input (fun s hs => agreesLow s (by change s.z ≤ z + 1 at hs; omega))
  have lowerFixed (z : Nat) (q : Fin 4) (low : z ≤ i + 1) (live : input ⟨z, q⟩ ≠ .empty) :
      stationarySite input H ⟨z, q⟩ := by
    cases z with
    | zero => exact stationary_ground_site input H q (by omega) live
    | succ z =>
      have pulseLive : pulse ⟨z + 1, q⟩ ≠ .empty := by rwa [← agrees ⟨z + 1, q⟩ low]
      obtain ⟨role, kept⟩ := pin_raised_live (y := x) ⟨z, q⟩ pulseLive
      by_cases crystal : before ⟨z, q⟩ = .C
      · exact crystalFixed z q (by omega) crystal kept _ (Nat.le_refl _)
      · exact pin_clock_stationary_in tail (show i + 1 < H by omega) ⟨z, q⟩ (show z ≤ i by omega)
          (by rwa [← role]) crystal input agrees
  obtain ⟨_, c0, keep0⟩ := pin_crystal_origin_unbroken x ⟨i + 2, 0⟩ room retained
  have oldC0 : before ⟨i + 1, 0⟩ = .C := c0
  have kept0 : ¬ pinDeletes x ⟨i + 1, 0⟩ := fun ⟨g, hg, hp⟩ => keep0 g hg hp
  have upright : stationarySite input H ⟨i + 2, 0⟩ :=
    crystalFixed (i + 1) 0 (Nat.le_refl _) oldC0 kept0 _ (Nat.le_refl _)
  have inputC0 : input ⟨i + 2, 0⟩ = .C :=
    (agreesLow ⟨i + 2, 0⟩ (by simp)).trans ((pin_input_raise_of_unbroken x ⟨i + 1, 0⟩ room kept0).trans oldC0)
  obtain ⟨a, aLow, g, hg, ha⟩ := deletes
  have q2mem := (four_pin_low_deletion_opposite x (i + 1) room retained hg ⟨a, ha, aLow⟩).1
  have oldC2 := fusionGroups_sites_crystal before H (List.mem_filter.mp hg).1 q2mem
  intro ⟨z, q⟩ low live
  by_cases top : z = i + 2
  · subst z
    have same := agreesLow ⟨i + 2, q⟩ (by simp)
    have preLive : pulse ⟨i + 2, q⟩ ≠ .empty := fun empty => live (same.trans empty)
    obtain ⟨oldRole, kept⟩ := pin_raised_live (y := x) ⟨i + 1, q⟩ preLive
    have still := same.trans oldRole
    by_cases atPin : pulse ⟨i + 2, q⟩ = .P ∧ pulse ⟨i + 1, q⟩ = .empty
    · have oldPin := oldRole.symm.trans atPin.1
      have oldBase := (supportedPins_iff _ _).mp ((admissible_iff_column_rules x).mp good).1 i
        (show i < H by omega) q oldPin (show i + 1 < H by omega)
      have lost : pinDeletes x ⟨i, q⟩ := by
        apply Classical.byContradiction
        intro notLost
        exact oldBase ((pin_input_raise_of_unbroken x ⟨i, q⟩ (show i + 1 < H by omega) notLost).symm.trans atPin.2)
      obtain ⟨f, hf, hit⟩ := lost
      have oldCrystal := fusionGroups_sites_crystal before H (List.mem_filter.mp hf).1 hit
      have baseLive : input ⟨i, q⟩ ≠ .empty := by
        rw [agreesLow ⟨i, q⟩ (show i ≤ i + 2 from by omega)]
        cases i with
        | zero =>
          change (if before ⟨0, q⟩ != .empty then Role.P else .empty) ≠ .empty
          simp [oldCrystal]
        | succ j =>
          have fits : j + 1 < H := by omega
          have sourceCrystal : x ⟨j + 1, fits⟩ q = .C := by simpa [before, Grid.raw, fits] using oldCrystal
          have packed := tailForm_low_crystal_column_full tail good ⟨j + 1, fits⟩ q
            (show j + 1 ≤ 1 + (j + 1) by omega) sourceCrystal j (show j < j + 1 from Nat.lt_succ_self _)
          have notC : before ⟨j, q⟩ ≠ .C := by
            intro crys
            have bound : j < H := by omega
            have count := tailForm_pin_le_crystal tail ⟨j, bound⟩ q (by simpa [before, Grid.raw, bound] using crys)
            change j + 1 ≤ j at count
            omega
          rw [pin_input_raise_of_unbroken x ⟨j, q⟩ fits (pin_noncrystal_unbroken x _ notC)]
          exact packed
      have under := agrees ⟨i + 1, q⟩ (Nat.le_refl _)
      have drop := settlement_pin_above_one_gap (FourConfig H positive) input i q room (same.trans atPin.1)
        (under.trans atPin.2) (stationary_pair (lowerFixed i q (by omega) baseLive))
      exact ⟨by simpa [lowDeletionLanding, pulse, atPin] using drop, Or.inr (same.trans atPin.1)⟩
    · have fixed : stationarySite input H ⟨i + 2, q⟩ := by
        have present : (⟨i + 2, q⟩ : Site 4) ∈ occupied input H := (occupied_iff _ _ _).mpr ⟨room, live⟩
        cases material : pulse ⟨i + 2, q⟩ with
        | empty => exact (preLive material).elim
        | C => exact crystalFixed (i + 1) q (Nat.le_refl _) (oldRole.symm.trans material) kept _ (Nat.le_refl _)
        | P =>
          have below : input ⟨i + 1, q⟩ ≠ .empty := by
            intro zero
            exact atPin ⟨material, (agrees ⟨i + 1, q⟩ (Nat.le_refl _)).symm.trans zero⟩
          exact stationary_cell_above input H (i + 1) q (lowerFixed _ _ (Nat.le_refl _) below) present
        | N =>
          have neighbor : ringAdjacent (0 : Fin 4) q = true := by
            have choices : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide +kernel
            rcases choices q with rfl | rfl | rfl | rfl
            · have impossible : Role.N = .C := material.symm.trans (oldRole.trans oldC0)
              contradiction
            · decide +kernel
            · have impossible : Role.N = .C := material.symm.trans (oldRole.trans oldC2)
              contradiction
            · decide +kernel
          exact stationary_adjacent_cell input H upright present (by
            rw [connected_symmetric input]
            simp [connected, inputC0, same.trans material, neighbor])
      exact ⟨by simpa [lowDeletionLanding, pulse, atPin] using stationary_pair fixed, Or.inl fixed⟩
  · have below : z ≤ i + 1 := by change z ≤ i + 2 at low; omega
    have fixed := lowerFixed z q below live
    exact ⟨by simpa [lowDeletionLanding, top] using stationary_pair fixed, Or.inl fixed⟩

/-- In the deleting first slot, a newly occupied floor column has an empty old row one. -/
theorem four_first_deletion_new_floor {r y next : Skeleton (FourConfig H positive)}
    (built : SpatialMake r) (tail : TailForm r y 0) (room : 2 < H)
    (retained : Grid.raw .empty (pin spatial y) ⟨2, 0⟩ = .C)
    (deletes : ∃ a : Site 4, a.z ≤ 1 ∧ pinDeletes y a) (append : ColumnPrefix (pin spatial y) next)
    (q : Fin 4) (empty : Grid.raw .empty y ⟨0, q⟩ = .empty) :
    next ⟨0, positive⟩ q ≠ .C ∧
      (next ⟨0, positive⟩ q ≠ .empty → Grid.raw .empty y ⟨1, q⟩ = .empty) := by
  let c := FourConfig H positive
  let input := pinInput spatial y
  obtain ⟨cut, _, reads, crystals⟩ := append q
  refine ⟨?_, ?_⟩
  · intro crystal
    have pinCrystal : Grid.raw .empty (pin spatial y) ⟨0, q⟩ = .C := by
      rw [show Grid.raw .empty (pin spatial y) ⟨0, q⟩ = pin spatial y ⟨0, positive⟩ q from dite_eq_left positive]
      rw [reads, ite_eq_left (crystals _ crystal), crystal]
    exact Nat.not_lt_zero _ (pin_crystal_origin y ⟨0, q⟩ positive pinCrystal).1
  · intro new
    have good := spatialMake_implies_A y (tailForm_preserves_spatialMake rfl built tail)
    have normal : Grid.raw .empty y ⟨1, q⟩ ≠ .N := by
      intro material
      have live : input ⟨2, q⟩ = .N := by
        exact (pin_input_raise_of_unbroken y ⟨1, q⟩ room
          (pin_noncrystal_unbroken y _ (by simp [material]))).trans material
      have fixed := (pin_deletion_low_placements built tail room retained deletes input (fun _ _ => rfl)
        ⟨2, q⟩ (show 2 ≤ 0 + 2 by decide) (by rw [live]; decide)).1
      have self : (⟨2, q⟩, ⟨2, q⟩) ∈ settlement input H [] := by
        simpa [lowDeletionLanding, show pinInput spatial y ⟨2, q⟩ = .N from live] using fixed
      have above : Grid.raw .empty (pin spatial y) ⟨2, q⟩ ≠ .empty := by
        change Grid.raw .empty (collapse c .empty id input H) ⟨2, q⟩ ≠ .empty
        rw [(collapse_read_origin c input H self room).2, live]
        decide
      have keep : 2 < cut := by
        by_cases keep : 2 < cut
        · exact keep
        · exact (above (by simp [Grid.raw, room, reads, keep])).elim
      have atFloor : Grid.raw .empty (pin spatial y) ⟨0, q⟩ ≠ .empty := by
        simpa [Grid.raw, positive, reads, show 0 < cut by omega] using new
      obtain ⟨src, pair⟩ := collapse_has_origin c input H ((occupied_iff _ _ _).mpr ⟨positive, atFloor⟩)
      have col := (settlement_column input H [] pair).symm
      have srcLive := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source input H pair)).2
      have below : 2 ≤ src.z := by
        rcases src with ⟨z, p⟩
        change p = q at col
        subst p
        match z with
        | 0 => exact (srcLive (by simp [input, pinInput, spatial, empty])).elim
        | 1 => exact (srcLive (by
            change (if 0 < H - 1 && !(pinBroken c (Grid.raw .empty y)).any (·.contains ⟨0, q⟩) then
              Grid.raw .empty y ⟨0, q⟩ else .empty) = .empty
            rw [empty]; split <;> rfl)).elim
        | z + 2 => exact (show 2 ≤ z + 2 by omega)
      rcases Nat.eq_or_lt_of_le below with same | later
      · have equal : src = (⟨2, q⟩ : Site 4) := by cases src; simp_all
        cases equal
        have clash := settlement_unique_destination input H [] pair self
        cases clash
      · have clash := settlement_ordered input H [] (⟨2, q⟩, ⟨2, q⟩) self (⟨0, q⟩, src) pair col.symm later
        exact (by decide : ¬ 2 < 0) clash
    have noPinOrCrystal : Grid.raw .empty y ⟨1, q⟩ ≠ .P ∧ Grid.raw .empty y ⟨1, q⟩ ≠ .C := by
      constructor
      · exact fun pin => (row_one_pin_or_crystal_has_floor y (show 1 < H by omega) good q (Or.inl pin)) empty
      · exact fun crystal => (row_one_pin_or_crystal_has_floor y (show 1 < H by omega) good q (Or.inr crystal)) empty
    cases role : Grid.raw .empty y ⟨1, q⟩ <;> simp_all

/-- In a legal four-column tail the low band can obtain all its support without visiting higher layers. -/
theorem four_tail_low_support_closed {r y : Skeleton (FourConfig H positive)} (built : SpatialMake r)
    (tail : TailForm r y i) :
    SupportClosed (Grid.raw .empty y) H ((occupied (Grid.raw .empty y) H).filter fun p => p.z ≤ 1 + i) := by
  let raw := Grid.raw Role.empty y
  let U := (occupied raw H).filter fun p => p.z ≤ 1 + i
  have inside (p : Site 4) : p ∈ U ↔ p ∈ occupied raw H ∧ p.z ≤ 1 + i := by simp [U]
  have made := tailForm_preserves_spatialMake rfl built tail
  have controls := four_closure_K rfl y made
  have accepted := spatialMake_implies_A y made
  have pins := ((admissible_iff_column_rules y).mp accepted).1
  have columnPath (p : Site 4) (live : p ∈ U) (packed : ∀ t < p.z, raw ⟨t, p.q⟩ ≠ .empty) :
      Reaches U (supportWalk raw) (supportSeed raw true) p := by
    rcases p with ⟨z, q⟩
    induction z with
    | zero => exact .seed live (by simp [supportSeed])
    | succ z ih =>
      obtain ⟨high, low⟩ := (inside _).mp live
      have cap : z + 1 < H := ((occupied_iff _ _ _).mp high).1
      have below : (⟨z, q⟩ : Site 4) ∈ U := (inside _).mpr
        ⟨(occupied_iff _ _ _).mpr ⟨Nat.lt_of_succ_lt cap, packed z (Nat.lt_succ_self _)⟩,
          show z ≤ 1 + i from Nat.le_trans (Nat.le_succ z) low⟩
      exact .step live (by simp [supportWalk, lowerStep]) (ih below (fun t ht => packed t (Nat.lt_succ_of_lt ht)))
  have pull {p : Site 4} (path : Reaches (occupied raw H) (supportWalk raw) (supportSeed raw true) p)
      (low : p.z ≤ 1 + i) : Reaches U (supportWalk raw) (supportSeed raw true) p := by
    induction path with
    | seed live seed => exact .seed ((inside _).mpr ⟨live, low⟩) seed
    | @step a b live edge rest ih =>
      have member := (inside a).mpr ⟨live, low⟩
      by_cases stays : b.z ≤ 1 + i
      · exact .step member edge (ih stays)
      · have crystal : raw a = .C := by
          rcases Bool.or_eq_true_iff.mp edge with bonded | down
          · simp only [connected, Bool.or_eq_true_iff, Bool.and_eq_true_iff, beq_iff_eq] at bonded
            rcases bonded with ⟨⟨⟨ca, _⟩, _⟩, _⟩ | ⟨⟨_, row⟩, _⟩
            · exact ca
            · omega
          · have desc := beq_iff_eq.mp (Bool.and_eq_true_iff.mp down).2
            omega
        have bound : a.z < H := ((occupied_iff _ _ _).mp live).1
        exact columnPath a member (tailForm_low_crystal_column_full tail accepted ⟨a.z, bound⟩ a.q low
          (by cases a; simpa [raw, Grid.raw, bound] using crystal))
  refine ⟨fun p hp => ((inside p).mp hp).1, ?_, ?_⟩
  · intro p hp
    obtain ⟨live, low⟩ := (inside p).mp hp
    exact pull (controllable_walk_in y controls raw H (fun _ h => ⟨h, rfl⟩) live) low
  · intro p hp isPin pos
    obtain ⟨live, low⟩ := (inside p).mp hp
    have bound := ((occupied_iff _ _ _).mp live).1
    refine (inside _).mpr ⟨(occupied_iff _ _ _).mpr ⟨?_, ?_⟩, ?_⟩
    · change p.z - 1 < H; omega
    · rcases p with ⟨z, q⟩
      cases z with
      | zero => contradiction
      | succ z => exact (supportedPins_iff _ _).mp pins z (Nat.lt_of_succ_lt bound) q isPin bound
    · change p.z - 1 ≤ 1 + i; omega

/-- A deletion-free pin preserves a support-closed occupied low band, while vacancies may receive higher material. -/
theorem pin_closed_low_origins (y : Skeleton c) (i : Nat) (room : i + 2 < c.H)
    (closed : SupportClosed (Grid.raw .empty y) c.H
      ((occupied (Grid.raw .empty y) c.H).filter fun p => p.z ≤ 1 + i))
    (noDelete : ¬ StageDeletesLow (i, y)) :
    let input := pinInput spatial y
    let placed := settlement input c.H []
    K (prefixGrid (fun z q => input ⟨z.val, q⟩) (fun _ => i + 3) : Skeleton c) ∧
    (∀ p : Site c.n, p.z ≤ i + 2 → input p ≠ .empty →
      p ∈ (stationaryGroups (adhesionGroups input c.H)).flatten) ∧
    ∀ d : Site c.n, d.z ≤ i + 2 → input d = .empty → Grid.raw .empty (pin spatial y) d ≠ .empty →
      ∃ s : Site c.n, (d, s) ∈ placed ∧ s.q = d.q ∧ i + 2 < s.z ∧ input s ≠ .C ∧
        ∀ p : Site c.n, p.z ≤ i + 2 → p.q = d.q → input p ≠ .empty → p.z < d.z := by
  let raw := Grid.raw Role.empty y
  let input := pinInput spatial y
  let U := (occupied raw c.H).filter fun p => p.z ≤ 1 + i
  let lifted := U.map (fun p => {p with z := p.z + 1}) ++
    (U.filter (fun p => p.z == 0)).map (fun p => ⟨0, p.q⟩)
  have retained : ∀ p ∈ U, p.z < c.H - 1 ∧ ∀ f ∈ pinBroken c raw, p ∉ f := by
    intro p hp
    have below : p.z ≤ 1 + i := by simpa using (List.mem_filter.mp hp).2
    exact ⟨by omega, fun f hf hpf => noDelete ⟨f, hf, p, hpf, below⟩⟩
  have after : SupportClosed input c.H lifted := (support_subset_lift_pin y U closed retained).1
  have lowMem (p : Site c.n) (low : p.z ≤ i + 2) (live : input p ≠ .empty) : p ∈ lifted := by
    rcases p with ⟨z, q⟩
    cases z with
    | zero =>
      have oldLive : raw ⟨0, q⟩ ≠ .empty := by
        intro empty
        exact live (by simp [input, pinInput, spatial, empty, raw])
      have old : (⟨0, q⟩ : Site c.n) ∈ U := List.mem_filter.mpr
        ⟨(occupied_iff _ _ _).mpr ⟨c.heightPositive, oldLive⟩, by simp⟩
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨old, by simp⟩, rfl⟩)
    | succ z =>
      have oldLive : raw ⟨z, q⟩ ≠ .empty := by
        intro empty
        apply live
        change (if z < c.H - 1 && !(pinBroken c raw).any (·.contains ⟨z, q⟩) then raw ⟨z, q⟩ else .empty) = .empty
        rw [empty]
        split <;> rfl
      have below : z ≤ 1 + i := by change z + 1 ≤ i + 2 at low; omega
      have old : (⟨z, q⟩ : Site c.n) ∈ U := List.mem_filter.mpr
        ⟨(occupied_iff _ _ _).mpr ⟨by change z < c.H; omega, oldLive⟩, by simpa using below⟩
      exact List.mem_append_left _ (List.mem_map.mpr ⟨_, old, rfl⟩)
  let D : Skeleton c := prefixGrid (fun z q => input ⟨z.val, q⟩) (fun _ => i + 3)
  let view := Grid.raw Role.empty D
  have survives (p : Site c.n) (mem : p ∈ lifted) : p ∈ occupied view c.H ∧ view p = input p := by
    obtain ⟨within, live⟩ := (occupied_iff _ _ _).mp (after.occupied p mem)
    have low : p.z < i + 3 := by
      rcases List.mem_append.mp mem with lift | base
      · obtain ⟨s, old, rfl⟩ := List.mem_map.mp lift
        have bound : s.z ≤ 1 + i := by simpa using (List.mem_filter.mp old).2
        change s.z + 1 < i + 3
        omega
      · obtain ⟨s, _, rfl⟩ := List.mem_map.mp base
        simp
    have value : view p = input p := by simp [view, D, prefixGrid, Grid.raw, within, low]
    exact ⟨(occupied_iff _ _ _).mpr ⟨within, value.symm ▸ live⟩, value⟩
  have viewClosed := support_subset_relabel input view c.H lifted after survives
  have viewMem {p : Site c.n} (mem : p ∈ occupied view c.H) : p ∈ lifted := by
    obtain ⟨within, live⟩ := (occupied_iff _ _ _).mp mem
    by_cases low : p.z < i + 3
    · have value : view p = input p := by simp [view, D, prefixGrid, Grid.raw, within, low]
      exact lowMem p (by omega) (value ▸ live)
    · exact (live (by simp [view, D, prefixGrid, Grid.raw, within, low])).elim
  have bandK : K D := by
    apply controllable_of_walks
    · apply List.all_eq_true.mpr
      intro p live
      change (view p != .P || p.z == 0 || view {p with z := p.z - 1} != .empty) = true
      by_cases pin : view p = .P
      · by_cases ground : p.z = 0
        · simp [ground]
        · have base := viewClosed.pinBase p (viewMem live) pin (Nat.pos_of_ne_zero ground)
          have value := ((occupied_iff _ _ _).mp (viewClosed.occupied _ base)).2
          simp [value]
      · simp [pin]
    · intro p live
      apply reaches_map lifted (occupied view c.H) (supportWalk view) (supportWalk view)
        (supportSeed view true) (supportSeed view true) id viewClosed.occupied _ _
        (viewClosed.paths p (viewMem live))
      · exact fun _ _ _ _ edge => edge
      · exact fun a ha seed => .seed (viewClosed.occupied a ha) seed
  have stationarySites (p : Site c.n) (low : p.z ≤ i + 2) (live : input p ≠ .empty) :
      p ∈ (stationaryGroups (adhesionGroups input c.H)).flatten := by
    have member := lowMem p low live
    obtain ⟨g, hg, hp⟩ := adhesionGroups_cover input c.H (after.occupied p member)
    have stationary := reaches_domain (support_subset_stationary_reaches input c.H lifted after g hg ⟨p, member, hp⟩)
    exact List.mem_flatten.mpr ⟨g, stationary, hp⟩
  have fixed (p : Site c.n) (low : p.z ≤ i + 2) (live : input p ≠ .empty) :
      (p, p) ∈ settlement input c.H [] := by
    obtain ⟨g, hg, hp⟩ := List.mem_flatten.mp (stationarySites p low live)
    exact settlement_keeps_fixed input c.H [] hg hp
  refine ⟨bandK, stationarySites, ?_⟩
  intro d low vacant live
  have present : d ∈ occupied (Grid.raw .empty (pin spatial y)) c.H :=
    (occupied_iff _ _ _).mpr ⟨by omega, live⟩
  obtain ⟨s, pair⟩ := collapse_has_origin c input c.H present
  have sourceLive := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source input c.H pair)).2
  have col := (settlement_column input c.H [] pair).symm
  have high : i + 2 < s.z := by
    by_cases below : s.z ≤ i + 2
    · have same := settlement_unique_destination input c.H [] pair (fixed s below sourceLive)
      exact (sourceLive (same ▸ vacant)).elim
    · omega
  have noC : input s ≠ .C := fun crystal => sourceLive ((settlement_crystal_fixed input c.H [] pair crystal) ▸ vacant)
  refine ⟨s, pair, col, high, noC, ?_⟩
  intro p pLow pCol pLive
  exact settlement_ordered input c.H [] _ (fixed p pLow pLive) _ pair (pCol.trans col.symm) (show p.z < s.z by omega)

private theorem columnPrefix_of_arrivals {D T : Skeleton c}
    (keeps : ∀ z q, D z q ≠ .empty → T z q = D z q)
    (crystals : ∀ z q, T z q = .C → D z q ≠ .empty)
    (above : ∀ z w q, D z q = .empty → T z q ≠ .empty → D w q ≠ .empty → w.val < z.val) :
    ColumnPrefix D T := by
  intro q
  let rows := (List.finRange c.H).filter (fun z => D z q != .empty)
  have inRows (z : Fin c.H) (live : D z q ≠ .empty) : z.val ∈ rows.map Fin.val :=
    List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨by simp, by simpa using live⟩, rfl⟩
  cases highest : (rows.map Fin.val).max? with
  | none =>
    have empty (z : Fin c.H) : D z q = .empty := by
      by_cases live : D z q = .empty
      · exact live
      · have mem := inRows z live
        rw [List.max?_eq_none_iff.mp highest] at mem
        simp at mem
    exact ⟨0, Nat.zero_le _, fun z => by simp [empty z], fun z role => (crystals z q role (empty z)).elim⟩
  | some top =>
    obtain ⟨w, member, eq⟩ := List.mem_map.mp (List.max?_eq_some_iff.mp highest).1
    have wLive : D w q ≠ .empty := by simpa using (List.mem_filter.mp member).2
    have bound (z : Fin c.H) (live : D z q ≠ .empty) : z.val ≤ top :=
      (List.max?_eq_some_iff.mp highest).2 _ (inRows z live)
    refine ⟨top + 1, by rw [← eq]; exact w.isLt, ?_, fun z role => Nat.lt_succ_of_le (bound z (crystals z q role))⟩
    intro z
    by_cases live : D z q = .empty
    · by_cases low : z.val < top + 1
      · have empty : T z q = .empty := by
          by_cases material : T z q = .empty
          · exact material
          · have := above z w q live material wLive
            omega
        simp [live, low, empty]
      · simp [live, low]
    · simp [Nat.lt_succ_of_le (bound z live), keeps z q live]

private theorem appendable_from_low_settlement (c : Config) (input : Raw c.n Role) (cap : Nat)
    (room : cap < c.H) (land : Site c.n → Site c.n)
    (moves : ∀ s, s.z ≤ cap → input s ≠ .empty →
      (land s, s) ∈ settlement input c.H [] ∧
      (land s, s) ∈ settlement (fun p => if p.z ≤ cap then input p else .empty) c.H [] ∧
      (stationarySite input c.H s ∨ input s = .P)) :
    AppendableDelta
      (collapse c .empty id (fun p => if p.z ≤ cap then input p else .empty) c.H [])
      (prefixGrid (collapse c .empty id input c.H []) (fun _ => cap + 1)) := by
  let trim : Raw c.n Role := fun p => if p.z ≤ cap then input p else .empty
  let D := collapse c .empty id trim c.H []
  let out := collapse c .empty id input c.H []
  let T := prefixGrid out (fun _ => cap + 1)
  let delta := deltaRaw D T
  let view : Raw c.n Role := fun p => if Grid.raw .empty T p = .P then .P else delta p
  have readT (p : Site c.n) (low : p.z ≤ cap) : Grid.raw .empty T p = Grid.raw .empty out p := by
    have fits : p.z < c.H := by omega
    simp [T, prefixGrid, Grid.raw, fits, Nat.lt_succ_of_le low]
  have atLow (z : Fin c.H) (q : Fin c.n) (live : T z q ≠ .empty) : z.val ≤ cap := by
    by_cases low : z.val ≤ cap
    · exact low
    · exact (live (by simp [T, prefixGrid, Nat.not_lt_of_ge (show cap + 1 ≤ z.val by omega)])).elim
  have beforeOrigin {p : Site c.n} (hp : Grid.raw .empty D p ≠ .empty) (fits : p.z < c.H) :
      ∃ s, s.z ≤ cap ∧ (p, s) ∈ settlement input c.H [] ∧ Grid.raw .empty D p = input s := by
    obtain ⟨s, origin⟩ := collapse_has_origin c trim c.H ((occupied_iff _ _ _).mpr ⟨fits, hp⟩)
    have live := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ origin)).2
    have low : s.z ≤ cap := by
      by_cases below : s.z ≤ cap
      · exact below
      · exact (live (by simp [trim, below])).elim
    have same : trim s = input s := ite_eq_left low
    have route := moves s low (fun empty => live (same.trans empty))
    have equal := settlement_unique_destination trim c.H [] origin route.2.1
    exact ⟨s, low, equal.symm ▸ route.1, (collapse_read_origin c trim c.H origin fits).2.trans same⟩
  have arrival {d : Site c.n} (fits : d.z < c.H) (vacant : Grid.raw .empty D d = .empty)
      (live : Grid.raw .empty out d ≠ .empty) :
      ∃ s, cap < s.z ∧ (d, s) ∈ settlement input c.H [] := by
    obtain ⟨s, pair⟩ := collapse_has_origin c input c.H ((occupied_iff _ _ _).mpr ⟨fits, live⟩)
    have source := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ pair)).2
    have high : cap < s.z := by
      by_cases low : s.z ≤ cap
      · have route := moves s low source
        have equal := settlement_unique_destination input c.H [] pair route.1
        have copied : (d, s) ∈ settlement trim c.H [] := equal.symm ▸ route.2.1
        have role := (collapse_read_origin c trim c.H copied fits).2
        rw [vacant, show trim s = input s from ite_eq_left low] at role
        exact (source role.symm).elim
      · omega
    exact ⟨s, high, pair⟩
  have gridRead (x : Skeleton c) (z : Fin c.H) (q : Fin c.n) : Grid.raw .empty x ⟨z.val, q⟩ = x z q :=
    dite_eq_left z.isLt
  have pref : ColumnPrefix D T := by
    apply columnPrefix_of_arrivals
    · intro z q live
      let p : Site c.n := ⟨z.val, q⟩
      obtain ⟨s, low, pair, value⟩ := beforeOrigin (p := p) (by simpa only [p, gridRead] using live) z.isLt
      have pLow : p.z ≤ cap := Nat.le_trans (settlement_nonascending _ _ _ pair) low
      exact (gridRead T z q).symm.trans ((readT p pLow).trans
        ((collapse_read_origin c input c.H pair z.isLt).2.trans (value.symm.trans (gridRead D z q))))
    · intro z q crys empty
      let p : Site c.n := ⟨z.val, q⟩
      have low : p.z ≤ cap := atLow z q (by simp [crys])
      have role : Grid.raw .empty out p = .C := (readT p low).symm.trans ((gridRead T z q).trans crys)
      have outLive : Grid.raw .empty out p ≠ .empty := by rw [role]; decide
      obtain ⟨s, high, pair⟩ := arrival (d := p) z.isLt ((gridRead D z q).trans empty) outLive
      have fixed := settlement_crystal_fixed input c.H [] pair ((collapse_read_origin c input c.H pair z.isLt).2.symm.trans role)
      rw [← fixed] at high
      exact (Nat.not_lt_of_ge low high).elim
    · intro z w q empty live prior
      let p : Site c.n := ⟨z.val, q⟩
      let b : Site c.n := ⟨w.val, q⟩
      have pLow : p.z ≤ cap := atLow z q live
      have outLive : Grid.raw .empty out p ≠ .empty := by
        intro zero
        exact live ((gridRead T z q).symm.trans ((readT p pLow).trans zero))
      obtain ⟨s, high, pair⟩ := arrival z.isLt ((gridRead D z q).trans empty) outLive
      obtain ⟨t, low, fixed, _⟩ := beforeOrigin (p := b) (by simpa only [b, gridRead] using prior) w.isLt
      have fstCol : b.q = t.q := settlement_column input c.H [] fixed
      have sndCol : p.q = s.q := settlement_column input c.H [] pair
      have col : t.q = s.q := fstCol.symm.trans sndCol
      exact settlement_ordered input c.H [] _ fixed _ pair col (show t.z < s.z by omega)
  refine ⟨pref, columnPrefix_delta_crystal_free pref, ?_⟩
  intro g hg
  obtain ⟨d, hd⟩ := adhesionGroup_has_site delta c.H hg
  by_cases ground : d.z = 0
  · exact ⟨d, hd, Or.inl ground⟩
  obtain ⟨fits, live⟩ := (occupied_iff _ _ _).mp (adhesionGroups_occupied delta c.H hg hd)
  have tLive : Grid.raw .empty T d ≠ .empty := by
    intro zero
    exact live (by simp [delta, deltaRaw, zero])
  have low : d.z ≤ cap := by
    rcases d with ⟨z, q⟩
    exact atLow ⟨z, fits⟩ q (by simpa only [Grid.raw, dite_eq_left fits] using tLive)
  have beforeEmpty : Grid.raw .empty D d = .empty := by
    by_cases empty : Grid.raw .empty D d = .empty
    · exact empty
    · exact (live (by simp [delta, deltaRaw, empty])).elim
  have outLive : d ∈ occupied (Grid.raw .empty out) c.H :=
    (occupied_iff _ _ _).mpr ⟨fits, fun zero => tLive ((readT d low).trans zero)⟩
  have unfixed : ¬ stationarySite input c.H d := by
    intro fixed
    obtain ⟨s, high, pair⟩ := arrival fits beforeEmpty ((occupied_iff _ _ _).mp outLive).2
    have same := settlement_unique_origin input c.H [] pair (stationary_pair fixed)
    exact Nat.not_lt_of_ge low (same ▸ high)
  obtain ⟨u, v, path, vLive, stop, level⟩ := collapse_at_row_moved_support c input c.H view outLive
    (Nat.pos_of_ne_zero ground) unfixed (by
      intro a b pair atRow moving
      have cut : a.z ≤ cap := atRow.symm ▸ low
      by_cases empty : Grid.raw .empty D a = .empty
      · change view a = Grid.raw .empty out a
        by_cases pin : Grid.raw .empty out a = .P <;> simp [view, delta, deltaRaw, empty, readT a cut, pin]
      · have aFits : a.z < c.H := by omega
        obtain ⟨s, sLow, retained, _⟩ := beforeOrigin empty aFits
        have equal := settlement_unique_origin input c.H [] pair retained
        subst b
        have source := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ retained)).2
        have material := (moves s sLow source).2.2.resolve_left moving
        have outPin : Grid.raw .empty out a = .P := (collapse_read_origin c input c.H retained aFits).2.trans material
        change view a = Grid.raw .empty out a
        simp [view, readT a cut, outPin])
  have inside : u ∈ g := by
    by_cases atPin : view d = .P
    · exact (pin_connectedIn_eq view _ atPin path) ▸ hd
    · have visible (p : Site c.n) (nonPin : view p ≠ .P) : view p = delta p := by
        by_cases material : Grid.raw .empty T p = .P
        · exact (nonPin (by simp [view, material])).elim
        · simp [view, material]
      have transfer {p : Site c.n} (walk : ConnectedIn (occupied view c.H) (connected view) p u)
          (nonPin : view p ≠ .P) : ConnectedIn (occupied delta c.H) (connected delta) p u := by
        unfold ConnectedIn at walk ⊢
        have occupiedDelta (p : Site c.n) (live : p ∈ occupied view c.H) (nonPin : view p ≠ .P) :
            p ∈ occupied delta c.H := by
          obtain ⟨height, hv⟩ := (occupied_iff _ _ _).mp live
          exact (occupied_iff _ _ _).mpr ⟨height, fun empty => hv ((visible p nonPin).trans empty)⟩
        induction walk with
        | seed live seed => exact .seed (occupiedDelta _ live nonPin) seed
        | @step a b live edge tail ih =>
          have bNotPin : view b ≠ .P := by intro needle; simp [connected, needle] at edge
          have bond : connected delta a b = true := by
            simpa only [connected, visible a nonPin, visible b bNotPin] using edge
          exact .step (occupiedDelta _ live nonPin) bond (ih bNotPin)
      exact adhesionGroups_closed delta c.H hg hd
        (connectedIn_symm (fun a b h => connected_symmetric delta a b ▸ h) (transfer path atPin))
  have vLevel := beq_iff_eq.mp (Bool.and_eq_true_iff.mp stop).2
  have vCol := beq_iff_eq.mp (Bool.and_eq_true_iff.mp stop).1
  have below : ({u with z := u.z - 1} : Site c.n) = v := by
    have row : u.z - 1 = v.z := by omega
    cases u
    cases v
    simp_all
  exact ⟨u, inside, Or.inr (by rw [below, readT v (by omega)]; exact ((occupied_iff _ _ _).mp vLive).2)⟩

/-- The tower pulse's output is a crystal-preserving prefix of the original low output. -/
theorem four_pin_tower_low_appendable {r x : Skeleton (FourConfig H positive)} (built : SpatialMake r)
    (tail : TailForm r x i) (room : i + 2 < H)
    (retained : Grid.raw .empty (pin spatial x) ⟨i + 2, 0⟩ = .C)
    (deletes : ∃ a : Site 4, a.z ≤ i + 1 ∧ pinDeletes x a) (w : Skeleton (FourConfig H positive))
    (same : ∀ p : Site 4, p.z ≤ i + 1 → Grid.raw .empty x p = Grid.raw .empty w p)
    (tower : ∀ z q, i + 1 < z.val → w z q = if q = 2 then .C else .empty) :
    AppendableDelta (pin spatial w) (prefixGrid (pin spatial x) (fun _ => i + 3)) := by
  let input := pinInput spatial x
  let low : Raw 4 Role := fun p => if p.z ≤ i + 2 then input p else .empty
  rw [four_pin_tower_eq_low_collapse x w (i + 1) room retained deletes same tower]
  apply appendable_from_low_settlement (FourConfig H positive) input (i + 2) room (lowDeletionLanding input (i + 2))
  intro s bound live
  have original := pin_deletion_low_placements built tail room retained deletes input (fun _ _ => rfl) s bound live
  have agrees (p : Site 4) (inside : p.z ≤ i + 2) : low p = input p := ite_eq_left inside
  have projected := pin_deletion_low_placements built tail room retained deletes low agrees s bound (by rwa [agrees s bound])
  exact ⟨original.1, projected.1, original.2⟩

private theorem grounded_settlement_with_packed_crystals (c : Config) (input : Raw c.n Role)
    (onlyPins : ∀ p ∈ occupied input c.H, stationarySite input c.H p ∨ input p = .P)
    (packed : ∀ p ∈ occupied input c.H, input p = .C → ∀ h ≤ p.z, stationarySite input c.H ⟨h, p.q⟩) :
    G (collapse c .empty id input c.H []) := by
  let D := collapse c .empty id input c.H []
  let out := Grid.raw Role.empty D
  let seed : Site c.n → Bool := (·.z == 0)
  have stays (p : Site c.n) (fixed : stationarySite input c.H p) : p ∈ occupied out c.H ∧ out p = input p := by
    have pair := stationary_pair fixed
    have before := (occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ pair)
    exact collapse_read_origin c input c.H pair before.1
  have columnGround (q : Fin c.n) (z : Nat) (column : ∀ h ≤ z, stationarySite input c.H ⟨h, q⟩) :
      Reaches (occupied out c.H) (supportWalk out) seed ⟨z, q⟩ := by
    induction z with
    | zero => exact .seed (stays _ (column _ (Nat.le_refl _))).1 (by simp [seed])
    | succ h ih =>
      exact .step (stays _ (column _ (Nat.le_refl _))).1 (by simp [supportWalk, lowerStep])
        (ih (fun z hz => column z (Nat.le_trans hz (Nat.le_succ h))))
  have inGroup {g : Group c.n} (group : g ∈ adhesionGroups input c.H) {p q : Site c.n}
      (hp : p ∈ g) (hq : q ∈ g) : ConnectedIn g (connected input) p q := by
    have full := adhesionGroups_connectedIn input c.H group hp hq
    unfold ConnectedIn at full ⊢
    clear hp
    induction full with
    | seed _ atQ => exact .seed ((of_decide_eq_true atQ).symm ▸ hq) atQ
    | @step a b live bond rest ih =>
      have member := adhesionGroups_closed input c.H group hq (.step live bond rest)
      exact .step member bond ih
  have attach {g : Group c.n} (fixed : g ∈ stationaryGroups (adhesionGroups input c.H))
      {a b : Site c.n} (ha : a ∈ g) (hb : b ∈ g)
      (path : Reaches (occupied out c.H) (supportWalk out) seed b) :
      Reaches (occupied out c.H) (supportWalk out) seed a := by
    have value (p : Site c.n) (hp : p ∈ g) : p ∈ occupied out c.H ∧ out p = input p :=
      stays p (List.mem_flatten.mpr ⟨g, fixed, hp⟩)
    apply reaches_map g (occupied out c.H) (connected input) (supportWalk out)
      (fun p => decide (p = b)) seed id (fun p hp => (value p hp).1) _ _
      (inGroup (stationaryGroups_subset _ fixed) ha hb)
    · intro p hp q hq bond
      exact Bool.or_eq_true_iff.mpr (Or.inl (by simpa only [id_eq, connected, (value p hp).2, (value q hq).2] using bond))
    · intro p _ same
      exact (of_decide_eq_true same).symm ▸ path
  apply grounded_of_walks
  have allPaths (z : Nat) (d : Site c.n) (atZ : d.z = z) (live : d ∈ occupied out c.H) :
      Reaches (occupied out c.H) (supportWalk out) seed d := by
    induction z using Nat.strongRecOn generalizing d with
    | ind z ih =>
      by_cases ground : d.z = 0
      · exact .seed live (by simp [seed, ground])
      obtain ⟨s, pair⟩ := collapse_has_origin c input c.H live
      have source := settlement_preserves_occupied_source _ _ pair
      by_cases fixed : stationarySite input c.H s
      · have same := settlement_unique_destination input c.H [] pair (stationary_pair fixed)
        subst s
        obtain ⟨g, hg, dh⟩ := List.mem_flatten.mp fixed
        have group := stationaryGroups_subset _ hg
        by_cases hasCrystal : ∃ p ∈ g, input p = .C
        · obtain ⟨p, hp, role⟩ := hasCrystal
          have path := columnGround p.q p.z (packed p (adhesionGroups_occupied input c.H group hp) role)
          have same : (⟨p.z, p.q⟩ : Site c.n) = p := by cases p; rfl
          exact attach hg dh hp (same ▸ path)
        · rcases stationaryGroups_supported _ hg with grounded | ⟨other, otherFixed, _, supported⟩
          · obtain ⟨p, hp, level⟩ := List.any_eq_true.mp grounded
            exact attach hg dh hp (.seed (stays _ (List.mem_flatten.mpr ⟨g, hg, hp⟩)).1 level)
          · obtain ⟨a, ha, below⟩ := List.any_eq_true.mp supported
            obtain ⟨b, hb, support⟩ := List.any_eq_true.mp below
            have sameRow {p q : Site c.n} (path : ConnectedIn g (connected input) p q) : p.z = q.z := by
              unfold ConnectedIn at path
              induction path with
              | seed _ eq => exact congrArg Site.z (of_decide_eq_true eq)
              | @step p q hp edge _ previous =>
                have notC : input p ≠ .C := fun hc => hasCrystal ⟨p, hp, hc⟩
                simp [connected, notC] at edge
                exact edge.1.2.trans previous
            have flat := sameRow (inGroup group ha dh)
            have lower : b.z + 1 = a.z := (beq_iff_eq.mp (Bool.and_eq_true_iff.mp support).2).symm
            have aLive := (stays _ (List.mem_flatten.mpr ⟨g, hg, ha⟩)).1
            have bLive := (stays _ (List.mem_flatten.mpr ⟨other, otherFixed, hb⟩)).1
            exact attach hg dh ha (.step aLive (Bool.or_eq_true_iff.mpr (Or.inr support))
              (ih b.z (by omega) b rfl bLive))
      · have isPin := (onlyPins s source).resolve_left fixed
        have height := ((occupied_iff _ _ _).mp live).1
        have material : out d = .P := (collapse_read_origin c input c.H pair height).2.trans isPin
        have unfixed : ¬ stationarySite input c.H d := by
          intro destFixed
          have same := settlement_unique_origin input c.H [] pair (stationary_pair destFixed)
          exact fixed (same.symm ▸ destFixed)
        obtain ⟨a, b, path, bLive, lower, _⟩ := collapse_moved_support c input c.H live (Nat.pos_of_ne_zero ground) unfixed
        have eq := pin_connectedIn_eq out _ material path
        subst a
        have atRow := beq_iff_eq.mp (Bool.and_eq_true_iff.mp lower).2
        exact .step live (Bool.or_eq_true_iff.mpr (Or.inr lower)) (ih b.z (by omega) b rfl bLive)
  exact fun p hp => allPaths p.z p rfl hp

theorem four_pin_tower_low_stackAppend {r x : Skeleton (FourConfig H positive)} (built : SpatialMake r)
    (tail : TailForm r x i) (room : i + 2 < H)
    (retained : Grid.raw .empty (pin spatial x) ⟨i + 2, 0⟩ = .C)
    (deletes : ∃ a : Site 4, a.z ≤ i + 1 ∧ pinDeletes x a) (w : Skeleton (FourConfig H positive))
    (same : ∀ p : Site 4, p.z ≤ i + 1 → Grid.raw .empty x p = Grid.raw .empty w p)
    (tower : ∀ z q, i + 1 < z.val → w z q = if q = 2 then .C else .empty) :
    StackAppend (pin spatial w) (prefixGrid (pin spatial x) (fun _ => i + 3)) := by
  have ground : G (pin spatial w) := by
    rw [four_pin_tower_eq_low_collapse x w (i + 1) room retained deletes same tower]
    let input : Raw 4 Role := fun p => if p.z ≤ i + 2 then pinInput spatial x p else .empty
    have agrees (p : Site 4) (below : p.z ≤ i + 2) : input p = pinInput spatial x p := ite_eq_left below
    have low (p : Site 4) (live : input p ≠ .empty) : p.z ≤ i + 2 := by
      by_cases below : p.z ≤ i + 2
      · exact below
      · exact (live (ite_eq_right below)).elim
    apply grounded_settlement_with_packed_crystals (FourConfig H positive) input
    · intro p hp
      have live := ((occupied_iff _ _ _).mp hp).2
      exact (pin_deletion_low_placements built tail room retained deletes input agrees p (low p live) live).2
    · intro ⟨z, q⟩ hp role
      have bound := low ⟨z, q⟩ (by simp [role])
      cases z with
      | zero =>
        have impossible := (agrees ⟨0, q⟩ bound).symm.trans role
        change (if Grid.raw .empty x ⟨0, q⟩ != .empty then Role.P else .empty) = .C at impossible
        split at impossible <;> contradiction
      | succ z =>
        have output : pinInput spatial x ⟨z + 1, q⟩ = .C := (agrees ⟨z + 1, q⟩ bound).symm.trans role
        obtain ⟨reads, kept⟩ := pin_raised_live (y := x) ⟨z, q⟩ (by simp [output])
        have within : z < H := by change z + 1 ≤ i + 2 at bound; omega
        have value : x ⟨z, within⟩ q = .C := by simpa [Grid.raw, within] using reads.symm.trans output
        have good := spatialMake_implies_A x (tailForm_preserves_spatialMake rfl built tail)
        change z + 1 ≤ i + 2 at bound
        exact pin_low_crystal_stationary_in tail good ⟨z, within⟩ q (show z ≤ 1 + i by omega) value
          (show z + 1 < H by omega) kept input (fun p hp => agrees p (by change p.z ≤ z + 1 at hp; omega))
  exact (stackAppend_iff_appendable _ _ (grounded_controllable _ ground)).mpr
    (four_pin_tower_low_appendable built tail room retained deletes w same tower)

/-- The arrivals made during a deletion-free pin can be restored by ordinary stacks on its lifted low band. -/
theorem pin_low_arrivals_appendable {r y : Skeleton (FourConfig H positive)} (built : SpatialMake r)
    (tail : TailForm r y i) (room : i + 2 < H) (noDelete : ¬ StageDeletesLow (i, y)) :
    AppendableDelta
      (prefixGrid (fun z q => pinInput spatial y ⟨z.val, q⟩) (fun _ => i + 3))
      (prefixGrid (pin spatial y) (fun _ => i + 3)) := by
  let c := FourConfig H positive
  let input := pinInput spatial y
  let out := Grid.raw Role.empty (pin spatial y)
  let D := prefixGrid (c := c) (fun z q => input ⟨z.val, q⟩) (fun _ => i + 3)
  let T := prefixGrid (pin spatial y) (fun _ => i + 3)
  let delta := deltaRaw D T
  let fixed := (stationaryGroups (adhesionGroups input H)).flatten
  obtain ⟨_, stationary, arrival⟩ := pin_closed_low_origins y i room (four_tail_low_support_closed built tail) noDelete
  have inputRead (p : Site 4) (low : p.z ≤ i + 2) : Grid.raw .empty D p = input p := by
    have within : p.z < H := by omega
    have cap : p.z < i + 3 := by omega
    simp [D, c, prefixGrid, Grid.raw, within, cap]
  have outputRead (p : Site 4) (low : p.z ≤ i + 2) : Grid.raw .empty T p = out p := by
    have within : p.z < H := by omega
    have cap : p.z < i + 3 := by omega
    simp [T, prefixGrid, Grid.raw, out, within, cap]
  have fixedPair (p : Site 4) (hp : p ∈ fixed) : (p, p) ∈ settlement input H [] := by
    obtain ⟨g, hg, hp⟩ := List.mem_flatten.mp hp
    exact settlement_keeps_fixed input H [] hg hp
  have atLow (z : Fin H) (q : Fin 4) (live : T z q ≠ .empty) : z.val ≤ i + 2 := by
    by_cases cap : z.val < i + 3
    · omega
    · exact (live (by simp [T, prefixGrid, cap])).elim
  have lowData (z : Fin H) (q : Fin 4) (low : z.val ≤ i + 2) :
      D z q = input ⟨z.val, q⟩ ∧ T z q = out ⟨z.val, q⟩ := by
    exact ⟨by simpa only [Grid.raw, c, dite_eq_left z.isLt] using inputRead ⟨z.val, q⟩ low,
      by simpa only [Grid.raw, dite_eq_left z.isLt] using outputRead ⟨z.val, q⟩ low⟩
  have pref : ColumnPrefix D T := by
    apply columnPrefix_of_arrivals
    · intro z q live
      have low : z.val ≤ i + 2 := by
        by_cases cap : z.val < i + 3
        · omega
        · exact (live (by simp [D, prefixGrid, cap])).elim
      obtain ⟨first, second⟩ := lowData z q low
      have inputLive : input ⟨z.val, q⟩ ≠ .empty := by rwa [← first]
      have pos := stationary ⟨z.val, q⟩ low inputLive
      exact second.trans ((collapse_read_origin c input H (fixedPair _ pos) z.isLt).2.trans first.symm)
    · intro z q crystal empty
      have low := atLow z q (by simp [crystal])
      obtain ⟨first, second⟩ := lowData z q low
      have inputEmpty : input ⟨z.val, q⟩ = .empty := by rwa [← first]
      have outLive : out ⟨z.val, q⟩ ≠ .empty := by rw [← second, crystal]; decide
      obtain ⟨s, pair, _, _, noC, _⟩ := arrival ⟨z.val, q⟩ low inputEmpty outLive
      exact noC ((collapse_read_origin c input H pair z.isLt).2.symm.trans (second.symm.trans crystal))
    · intro z w q empty live prior
      have low := atLow z q live
      have wLow : w.val ≤ i + 2 := by
        by_cases cap : w.val < i + 3
        · omega
        · exact (prior (by simp [D, prefixGrid, cap])).elim
      obtain ⟨first, second⟩ := lowData z q low
      have inputEmpty : input ⟨z.val, q⟩ = .empty := by rwa [← first]
      have outLive : out ⟨z.val, q⟩ ≠ .empty := by rwa [← second]
      have priorLive : input ⟨w.val, q⟩ ≠ .empty := by rwa [← (lowData w q wLow).1]
      obtain ⟨_, _, _, _, _, above⟩ := arrival ⟨z.val, q⟩ low inputEmpty outLive
      exact above ⟨w.val, q⟩ wLow rfl priorLive
  refine ⟨pref, columnPrefix_delta_crystal_free pref, ?_⟩
  intro g hg
  obtain ⟨d, hd⟩ := adhesionGroup_has_site delta H hg
  by_cases ground : d.z = 0
  · exact ⟨d, hd, Or.inl ground⟩
  obtain ⟨within, material⟩ := (occupied_iff _ _ _).mp (adhesionGroups_occupied delta H hg hd)
  have dLow : d.z ≤ i + 2 := by
    by_cases cap : d.z < i + 3
    · omega
    · have absent : Grid.raw .empty T d = .empty := by simp [T, prefixGrid, Grid.raw, within, cap]
      exact (material (by simp [delta, deltaRaw, absent])).elim
  have empty : input d = .empty := by
    by_cases empty : input d = .empty
    · exact empty
    · exact (material (by simp [delta, deltaRaw, inputRead d dLow, empty])).elim
  have dLive : d ∈ occupied out H := (occupied_iff _ _ _).mpr
    ⟨within, by simpa [delta, deltaRaw, inputRead d dLow, outputRead d dLow, empty] using material⟩
  have unfixed : d ∉ fixed := fun present =>
    ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source input H (fixedPair d present))).2 empty
  obtain ⟨u, v, path, vLive, stop, level⟩ := collapse_at_row_moved_support c input H delta dLive
    (Nat.pos_of_ne_zero ground) unfixed (by
      intro a b pair same moving
      have low : a.z ≤ i + 2 := same.symm ▸ dLow
      have vacant : input a = .empty := by
        by_cases empty : input a = .empty
        · exact empty
        · have stays := stationary a low empty
          have eq := settlement_unique_origin input H [] pair (fixedPair a stays)
          exact (moving (eq.symm ▸ stays)).elim
      simp [delta, deltaRaw, inputRead a low, outputRead a low, vacant]
      rfl)
  have inGroup := adhesionGroups_closed delta H hg hd
    (connectedIn_symm (fun a b h => connected_symmetric delta a b ▸ h) path)
  have vLevel := beq_iff_eq.mp (Bool.and_eq_true_iff.mp stop).2
  have sameCol := beq_iff_eq.mp (Bool.and_eq_true_iff.mp stop).1
  have same : ({u with z := u.z - 1} : Site 4) = v := by
    have row : u.z - 1 = v.z := by omega
    cases u
    cases v
    simp_all
  exact ⟨u, inGroup, Or.inr (by rw [same, outputRead v (by omega)]; exact ((occupied_iff _ _ _).mp vLive).2)⟩

theorem pin_low_arrivals_stackAppend {r y : Skeleton (FourConfig H positive)} (built : SpatialMake r)
    (tail : TailForm r y i) (room : i + 2 < H) (noDelete : ¬ StageDeletesLow (i, y)) :
    StackAppend
      (prefixGrid (fun z q => pinInput spatial y ⟨z.val, q⟩) (fun _ => i + 3))
      (prefixGrid (pin spatial y) (fun _ => i + 3)) :=
  (stackAppend_iff_appendable _ _
    (pin_closed_low_origins y i room (four_tail_low_support_closed built tail) noDelete).1).mpr
    (pin_low_arrivals_appendable built tail room noDelete)

/-- On a controlled grid below the top layer, pin only raises sites and inserts ground pins. -/
theorem pin_eq_input_below_top (x : Skeleton c) (controls : K x) (height : 3 ≤ c.H)
    (top : ∀ p ∈ occupied (Grid.raw .empty x) c.H, p.z < c.H - 1) :
    pin spatial x = fun z q => pinInput spatial x ⟨z.val, q⟩ := by
  let raw := Grid.raw Role.empty x
  let i := c.H - 3
  let input := pinInput spatial x
  have room : i + 2 < c.H := by dsimp [i]; omega
  have full : (occupied raw c.H).filter (fun p => p.z ≤ 1 + i) = occupied raw c.H := by
    apply List.filter_eq_self.mpr
    intro p mem
    apply decide_eq_true
    have below := top p mem
    dsimp [i]
    omega
  have closed : SupportClosed raw c.H (occupied raw c.H) := by
    refine ⟨fun _ h => h, ?_, ?_⟩
    · exact fun p mem => controllable_walk_in x controls raw c.H (fun _ h => ⟨h, rfl⟩) mem
    · intro p mem material positive
      have bound := (occupied_iff _ _ _).mp mem
      have supports := List.all_eq_true.mp (Bool.and_eq_true_iff.mp controls).1 p mem
      change (raw p != .P || p.z == 0 || raw {p with z := p.z - 1} != .empty) = true at supports
      have lower : p.z - 1 < c.H := Nat.lt_of_le_of_lt (Nat.sub_le _ _) bound.1
      exact (occupied_iff _ _ _).mpr ⟨lower, by simpa [material, Nat.ne_of_gt positive] using supports⟩
  have clean : ¬ StageDeletesLow (i, x) := by
    rintro ⟨g, bad, a, ha, low⟩
    obtain ⟨p, inside, level⟩ := List.any_eq_true.mp (List.mem_filter.mp bad).2
    have atTop := beq_iff_eq.mp level
    have crystal := fusionGroups_sites_crystal raw c.H (List.mem_filter.mp bad).1 inside
    have occupied : p ∈ TMAM.occupied raw c.H := (occupied_iff _ _ _).mpr ⟨by omega, by simp [crystal]⟩
    exact (Nat.ne_of_lt (top p occupied)) atTop
  have fixed := (pin_closed_low_origins x i room (by rw [full]; exact closed) clean).2.1
  change collapse c .empty id input c.H = _
  apply collapse_eq_raw_when_all_fixed c .empty id input c.H (Nat.le_refl _) (fun _ => Iff.rfl)
  intro g group
  obtain ⟨p, here⟩ := adhesionGroup_has_site input c.H group
  obtain ⟨fits, live⟩ := (occupied_iff _ _ _).mp (adhesionGroups_occupied input c.H group here)
  have low : p.z ≤ i + 2 := by dsimp [i]; omega
  obtain ⟨h, stationary, there⟩ := List.mem_flatten.mp (fixed p low live)
  exact (adhesionGroups_eq_of_shared input c.H group (stationaryGroups_subset _ stationary) here there).symm ▸ stationary

/-- A low prefix with no deletion needs one pin and stacking to recover the full pin's low output. -/
theorem pin_prefix_low_arrivals_stackAppend {r y : Skeleton (FourConfig H positive)} (built : SpatialMake r)
    (tail : TailForm r y i) (room : i + 2 < H) (noDelete : ¬ StageDeletesLow (i, y)) :
    StackAppend (pin spatial (prefixGrid y (fun _ => i + 2))) (prefixGrid (pin spatial y) (fun _ => i + 3)) := by
  let w := prefixGrid y (fun _ => i + 2)
  let raw := Grid.raw Role.empty y
  let view := Grid.raw Role.empty w
  let U := (occupied raw H).filter fun p => p.z ≤ 1 + i
  have viewRead (p : Site 4) : view p = if p.z < i + 2 then raw p else .empty := by
    by_cases bound : p.z < H <;> simp [view, w, raw, prefixGrid, Grid.raw, bound]
  have closed : SupportClosed view H U := by
    apply support_subset_relabel raw view H U (four_tail_low_support_closed built tail)
    intro p hp
    obtain ⟨bound, live⟩ := (occupied_iff _ _ _).mp (List.mem_filter.mp hp).1
    have low : p.z ≤ 1 + i := by simpa using (List.mem_filter.mp hp).2
    have reads := (viewRead p).trans (ite_eq_left (show p.z < i + 2 by omega))
    exact ⟨(occupied_iff _ _ _).mpr ⟨bound, reads ▸ live⟩, reads⟩
  have lowBand : (occupied view H).filter (fun p => p.z ≤ 1 + i) = U := by
    simp only [U, occupied, List.filter_filter]
    congr 1
    funext p
    rw [viewRead]
    by_cases low : p.z < i + 2
    · simp [low]
    · have above : ¬ p.z ≤ 1 + i := by omega
      simp [low, above]
  have noBreak : pinBroken (FourConfig H positive) view = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro g hit
    obtain ⟨p, member, top⟩ := List.any_eq_true.mp (List.mem_filter.mp hit).2
    have level := beq_iff_eq.mp top
    have high : ¬ p.z < i + 2 := by change p.z = H - 1 at level; omega
    have crystal := fusionGroups_sites_crystal view H (List.mem_filter.mp hit).1 member
    simp [viewRead, high] at crystal
  have wNoDelete : ¬ StageDeletesLow (i, w) := by
    rintro ⟨g, hit, p, member, low⟩
    change g ∈ pinBroken (FourConfig H positive) view at hit
    simp [noBreak] at hit
  have fixed := (pin_closed_low_origins w i room (by rw [lowBand]; exact closed) wNoDelete).2.1
  have noTower (p : Site 4) (high : i + 2 < p.z) : pinInput spatial w p = .empty := by
    rcases p with ⟨z, q⟩
    cases z with
    | zero => cases high
    | succ z =>
      have above : ¬ z < i + 2 := by change i + 2 < z + 1 at high; omega
      have empty := (viewRead ⟨z, q⟩).trans (ite_eq_right above)
      change (if z < H - 1 && !(pinBroken (FourConfig H positive) view).any (·.contains ⟨z, q⟩) then
        view ⟨z, q⟩ else .empty) = .empty
      rw [empty]
      split <;> rfl
  have allFixed : ∀ p ∈ occupied (pinInput spatial w) H,
      p ∈ (stationaryGroups (adhesionGroups (pinInput spatial w) H)).flatten := by
    intro p hp
    have live := ((occupied_iff _ _ _).mp hp).2
    exact fixed p (Nat.le_of_not_gt fun h => live (noTower p h)) live
  have exactRaw := collapse_eq_raw_when_all_fixed (FourConfig H positive) .empty id (pinInput spatial w) H
    (Nat.le_refl H) (fun _ => Iff.rfl) (by
      intro g hg
      obtain ⟨p, hp⟩ := adhesionGroup_has_site (pinInput spatial w) H hg
      obtain ⟨j, fixedGroup, hj⟩ := List.mem_flatten.mp
        (allFixed p (adhesionGroups_occupied (pinInput spatial w) H hg hp))
      have equal := adhesionGroups_eq_of_shared (pinInput spatial w) H hg
        (stationaryGroups_subset _ fixedGroup) hp hj
      exact equal.symm ▸ fixedGroup)
  have sameLow (p : Site 4) (low : p.z ≤ i + 2) : pinInput spatial w p = pinInput spatial y p := by
    rcases p with ⟨z, q⟩
    cases z with
    | zero =>
      change (if view ⟨0, q⟩ != .empty then Role.P else .empty) = if raw ⟨0, q⟩ != .empty then .P else .empty
      have ground : view ⟨0, q⟩ = raw ⟨0, q⟩ := (viewRead ⟨0, q⟩).trans (ite_eq_left (by simp))
      rw [ground]
    | succ z =>
      have kept : z ≤ 1 + i := by change z + 1 ≤ i + 2 at low; omega
      have inside : z + 1 < H := by change z + 1 ≤ i + 2 at low; omega
      have intact : ¬ pinDeletes y ⟨z, q⟩ := by
        rintro ⟨g, hit, member⟩
        exact noDelete ⟨g, hit, ⟨z, q⟩, member, kept⟩
      have wIntact : ¬ pinDeletes w ⟨z, q⟩ := by
        rintro ⟨g, hit, member⟩
        exact wNoDelete ⟨g, hit, ⟨z, q⟩, member, kept⟩
      rw [pin_input_raise_of_unbroken w ⟨z, q⟩ inside wIntact,
        pin_input_raise_of_unbroken y ⟨z, q⟩ inside intact]
      exact (viewRead ⟨z, q⟩).trans (ite_eq_left (show z < i + 2 by omega))
  have reads : pin spatial w = prefixGrid (fun z q => pinInput spatial y ⟨z.val, q⟩) (fun _ => i + 3) := by
    funext z q
    change collapse (FourConfig H positive) .empty id (pinInput spatial w) H [] z q = _
    rw [exactRaw]
    by_cases low : z.val < i + 3
    · exact (sameLow ⟨z.val, q⟩ (show z.val ≤ i + 2 by omega)).trans (ite_eq_left low).symm
    · exact (noTower ⟨z.val, q⟩ (show i + 2 < z.val by omega)).trans (ite_eq_right low).symm
  rw [reads]
  exact pin_low_arrivals_stackAppend built tail room noDelete

private theorem replay_pin_then_truncated_stack {r' y next w : Skeleton (FourConfig H positive)}
    (oldMade : SpatialMake y) (made' : SpatialMake r') (replay : TailForm r' w j)
    (low : StackAppend (pin spatial w) (prefixGrid (pin spatial y) (fun _ => height)))
    (nextStage : StackAppend (pin spatial y) next) : TailForm r' (prefixGrid next (fun _ => height)) (j + 1) := by
  have replayMade := tailForm_preserves_spatialMake rfl made' replay
  have liftMade (x : Skeleton (FourConfig H positive)) (built : SpatialMake x) : SpatialMake (pin spatial x) :=
    .unary .pin built (pin_nonempty_of_K x (four_closure_K rfl x built) (made_nonempty built))
  have originalK := four_closure_K rfl _ (liftMade y oldMade)
  have initialK := four_closure_K rfl _ (liftMade _ replayMade)
  have placed := (stackAppend_iff_appendable _ _ initialK).mp low
  have following := appendableDelta_truncate ((stackAppend_iff_appendable _ _ originalK).mp nextStage) height
  exact .step replay ((stackAppend_iff_appendable _ _ initialK).mpr (appendableDelta_trans placed following))

/-- Replay one actual pin and its following stack segment on the truncated low band. -/
theorem four_tail_replay_no_delete_step {r r' y next : Skeleton (FourConfig H positive)}
    (made : SpatialMake r) (made' : SpatialMake r') (tail : TailForm r y i)
    (room : i + 2 < H) (noDelete : ¬ StageDeletesLow (i, y))
    (replay : TailForm r' (prefixGrid y (fun _ => i + 2)) j) (nextStage : StackAppend (pin spatial y) next) :
    TailForm r' (prefixGrid next (fun _ => i + 3)) (j + 1) := by
  exact replay_pin_then_truncated_stack (tailForm_preserves_spatialMake rfl made tail) made' replay
    (pin_prefix_low_arrivals_stackAppend made tail room noDelete) nextStage

/-- Replay a deleting pin with its opposite tower and recover the following truncated stack segment. -/
theorem four_tail_replay_delete_step {r r' y next w : Skeleton (FourConfig H positive)}
    (made : SpatialMake r) (made' : SpatialMake r') (tail : TailForm r y i)
    (room : i + 2 < H) (retained : Grid.raw .empty (pin spatial y) ⟨i + 2, 0⟩ = .C)
    (deletes : ∃ a : Site 4, a.z ≤ i + 1 ∧ pinDeletes y a)
    (same : ∀ p : Site 4, p.z ≤ i + 1 → Grid.raw .empty y p = Grid.raw .empty w p)
    (tower : ∀ z q, i + 1 < z.val → w z q = if q = 2 then .C else .empty)
    (replay : TailForm r' w j) (nextStage : StackAppend (pin spatial y) next) :
    TailForm r' (prefixGrid next (fun _ => i + 3)) (j + 1) := by
  exact replay_pin_then_truncated_stack (tailForm_preserves_spatialMake rfl made tail) made' replay
    (four_pin_tower_low_stackAppend made tail room retained deletes w same tower) nextStage

private theorem tail_of_pin_stages {r y : Skeleton c} (trace : TailPinStages r y i stages) : TailForm r y i := by
  induction trace with
  | zero chain => exact .zero chain
  | step _ chain ih => exact .step ih chain

/-- An indexed no-deletion slot carries an ordinary-stack certificate for its low arrivals. -/
theorem pin_stage_low_arrivals_stackAppend {r x y : Skeleton (FourConfig H positive)}
    (built : SpatialMake r) (trace : TailPinStages r x k stages) (entry : (i, y) ∈ stages)
    (room : i + 2 < H) (noDelete : ¬ StageDeletesLow (i, y)) :
    StackAppend
      (prefixGrid (fun z q => pinInput spatial y ⟨z.val, q⟩) (fun _ => i + 3))
      (prefixGrid (pin spatial y) (fun _ => i + 3)) := by
  have before : TailForm r y i := by
    induction trace with
    | zero => simp at entry
    | step trace _ ih =>
      rcases List.mem_cons.mp entry with eq | prev
      · cases eq
        exact tail_of_pin_stages trace
      · exact ih prev
  exact pin_low_arrivals_stackAppend built before room noDelete

private theorem prelift_eq_pin_input_no_deletion (y : Skeleton (FourConfig H positive)) (height : 2 < H)
    (noDelete : ¬ StageDeletesLow (0, y)) :
    preliftGrid y (y ⟨0, positive⟩) (fun _ => .empty) (fun _ => false) (fun _ => 0) =
      prefixGrid (fun z q => pinInput spatial y ⟨z.val, q⟩) (fun _ => 3) := by
  have raises (z : Nat) (low : z ≤ 1) (q : Fin 4) :
      pinInput spatial y ⟨z + 1, q⟩ = Grid.raw .empty y ⟨z, q⟩ := by
    have keeps : ¬ pinDeletes y ⟨z, q⟩ := by
      rintro ⟨g, broken, member⟩
      exact noDelete ⟨g, broken, ⟨z, q⟩, member, low⟩
    exact pin_input_raise_of_unbroken y ⟨z, q⟩ (show z + 1 < H by omega) keeps
  funext z q
  rcases z with ⟨z, bound⟩
  match z with
  | 0 =>
    simp [preliftGrid, preliftCell, prefixGrid, pinInput, spatial, Grid.raw, positive]
  | 1 =>
    simp [preliftGrid, preliftCell, prefixGrid, raises 0 (by decide) q, Grid.raw, positive]
  | 2 =>
    simp [preliftGrid, preliftCell, prefixGrid, raises 1 (by decide) q]
  | z + 3 =>
    simp [preliftGrid, preliftCell, prefixGrid, show ¬ z + 3 < 3 by omega, show ¬ z + 3 ≤ 0 by omega]

def withOppositeTower (x : Skeleton (FourConfig H positive)) (cut top : Nat) : Skeleton (FourConfig H positive) :=
  fun z q => if z.val < cut then x z q else if q = 2 ∧ z.val ≤ top then .C else .empty

/-- A tower above a filled low column can be carried through an append of the low band. -/
theorem appendableDelta_withOppositeTower {D T : Skeleton (FourConfig H positive)} (cut top : Nat)
    (append : AppendableDelta (prefixGrid D (fun _ => cut)) (prefixGrid T (fun _ => cut)))
    (full : ∀ z, z.val < cut → D z 2 ≠ .empty) :
    AppendableDelta (withOppositeTower D cut top) (withOppositeTower T cut top) := by
  let lowD := prefixGrid D (fun _ => cut)
  let lowT := prefixGrid T (fun _ => cut)
  have idle (z : Fin H) : lowD z 2 = lowT z 2 := by
    by_cases below : z.val < cut
    · have live : Grid.raw .empty lowD ⟨z.val, 2⟩ ≠ .empty := by
        change ¬ (if h : z.val < H then lowD ⟨z.val, h⟩ 2 else .empty) = .empty
        simpa [z.isLt, lowD, prefixGrid, below] using full z below
      have same := columnPrefix_keeps append.1 ⟨z.val, 2⟩ live
      simpa [Grid.raw, z.isLt] using same.symm
    · simp [lowD, lowT, prefixGrid, below]
  let column (z : Fin H) := withOppositeTower D cut top z 2
  have keeps (z : Fin H) (live : lowT z 2 ≠ .empty) : column z ≠ .empty := by
    by_cases below : z.val < cut
    · simpa [column, withOppositeTower, below] using full z below
    · exact (live (by simp [lowT, prefixGrid, below])).elim
  have a : replaceColumn lowD 2 column = withOppositeTower D cut top := by
    funext z q
    by_cases aligned : q = 2
    · subst q; rfl
    · simp [replaceColumn, aligned, lowD, prefixGrid, withOppositeTower]
  have b : replaceColumn lowT 2 column = withOppositeTower T cut top := by
    funext z q
    by_cases aligned : q = 2
    · subst q
      by_cases below : z.val < cut
      · simpa [replaceColumn, column, withOppositeTower, lowD, lowT, prefixGrid, below] using idle z
      · simp [replaceColumn, column, withOppositeTower, below]
    · simp [replaceColumn, aligned, lowT, prefixGrid, withOppositeTower]
  rw [← a, ← b]
  exact appendableDelta_replace_idle_column append 2 column idle keeps

/-- A clean first pin can be skipped while preparing an opposite-column tower for a later deletion. -/
theorem four_skip_clean_first_with_tower {r y next : Skeleton (FourConfig H positive)}
    (root : RootFamily r) (built : SpatialMake r) (tail : TailForm r y 0) (room : 2 < H) (le5 : H ≤ 5)
    (noDelete : ¬ StageDeletesLow (0, y)) (chain : StackAppend (pin spatial y) next)
    (baseC : Grid.raw .empty y ⟨1, 2⟩ = .C) (top : Nat) :
    ∃ r', RootFamily r' ∧ SpatialMake r' ∧ TailForm r' (withOppositeTower next 3 top) 0 := by
  let input : Skeleton (FourConfig H positive) := fun z q => pinInput spatial y ⟨z.val, q⟩
  let tower (q : Fin 4) := if q = 2 then top else 0
  have made := tailForm_preserves_spatialMake rfl built tail
  have good := spatialMake_implies_A y made
  have floor := row_one_pin_or_crystal_has_floor y (show 1 < H by omega) good 2 (Or.inr baseC)
  have filled (z : Fin H) (short : z.val < 3) : input z 2 ≠ .empty := by
    have firstFloor : input ⟨0, positive⟩ 2 = .P := by
      change (if Grid.raw .empty y ⟨0, 2⟩ != .empty then Role.P else .empty) = .P
      simp [floor]
    have raised (z : Nat) (hz : z ≤ 1) : pinInput spatial y ⟨z + 1, 2⟩ = Grid.raw .empty y ⟨z, 2⟩ := by
      apply pin_input_raise_of_unbroken y ⟨z, 2⟩ (show z + 1 < H by omega)
      rintro ⟨f, bad, member⟩
      exact noDelete ⟨f, bad, ⟨z, 2⟩, member, hz⟩
    rcases z with ⟨z, bound⟩
    match z with
    | 0 => rw [firstFloor]; decide
    | 1 => exact fun empty => floor ((raised 0 (by decide)).symm.trans empty)
    | 2 => change pinInput spatial y ⟨2, 2⟩ ≠ .empty; rw [raised 1 (by decide), baseC]; decide
    | z + 3 => exact (Nat.not_lt_of_ge (show 3 ≤ z + 3 by omega) short).elim
  obtain ⟨r', root', built', prep⟩ := four_prelift_full_first_stage root built tail room le5
    (fun _ => .empty) tower ⟨2, baseC⟩ (by
      intro q high
      by_cases same : q = 2
      · exact same.symm ▸ baseC
      · simp [tower, same] at high)
  have geometry : preliftGrid y (y ⟨0, positive⟩) (fun _ => .empty) (fun _ => false) tower =
      withOppositeTower input 3 top := by
    have low := prelift_eq_pin_input_no_deletion y room noDelete
    funext z q
    rcases z with ⟨z, bound⟩
    match z with
    | 0 => exact congrFun (congrFun low ⟨0, bound⟩) q
    | 1 => exact congrFun (congrFun low ⟨1, bound⟩) q
    | 2 => exact congrFun (congrFun low ⟨2, bound⟩) q
    | z + 3 =>
      by_cases same : q = 2 <;> simp [preliftGrid, preliftCell, tower, withOppositeTower, same,
        show ¬ z + 3 < 3 by omega, show ¬ z + 3 ≤ 0 by omega]
  rw [geometry] at prep
  have pinMade : SpatialMake (pin spatial y) := .unary .pin made
    (pin_nonempty_of_K y (four_closure_K rfl y made) (made_nonempty made))
  have extras := appendableDelta_truncate ((stackAppend_iff_appendable _ _ (four_closure_K rfl _ pinMade)).mp chain) 3
  have arrives := pin_low_arrivals_appendable built tail room noDelete
  have framed := appendableDelta_withOppositeTower 3 top (appendableDelta_trans arrives extras) filled
  cases prep with
  | zero prep =>
    have controls := four_closure_K rfl r' built'
    exact ⟨r', root', built', .zero ((stackAppend_iff_appendable _ _ controls).mpr
      (appendableDelta_trans ((stackAppend_iff_appendable _ _ controls).mp prep) framed))⟩

private theorem replay_skipping_first_without_low_deletion {r x : Skeleton (FourConfig H positive)}
    (root : RootFamily r) (built : SpatialMake r) (le5 : H ≤ 5)
    (trace : TailPinStages r x k stages) (count : 0 < k) (room : 1 + k < H)
    (anchor : Grid.raw .empty x ⟨1 + k, 0⟩ = .C)
    (noDelete : ∀ entry ∈ stages, ¬ StageDeletesLow entry) :
    ∃ r', RootFamily r' ∧ SpatialMake r' ∧ TailForm r' (prefixGrid x (fun _ => k + 2)) (k - 1) := by
  induction trace with
  | zero => cases count
  | @step y n stages x trace next ih =>
    have rRoom : n + 2 < H := by omega
    have tail := tail_of_pin_stages trace
    have previous : Grid.raw .empty (pin spatial y) ⟨n + 2, 0⟩ = .C := by
      apply crystal_before_append next (show n + 2 < H by omega)
      have level : n + 2 = 1 + (n + 1) := by omega
      simpa only [level] using anchor
    have source := crystal_before_pin (n + 1) 0 rRoom previous
    have clean := noDelete (n, y) (by simp)
    cases n with
    | zero =>
      have h2 : 2 < H := rRoom
      obtain ⟨r', root', built', prep⟩ := four_prelift_full_first_stage root built tail h2 le5
        (fun _ => .empty) (fun _ => 0) ⟨0, source⟩ (by intros; omega)
      rw [prelift_eq_pin_input_no_deletion y h2 clean] at prep
      cases prep with
      | zero start =>
        have oldMade := tailForm_preserves_spatialMake rfl built tail
        have oldPin : SpatialMake (pin spatial y) := .unary .pin oldMade
          (pin_nonempty_of_K y (four_closure_K rfl y oldMade) (made_nonempty oldMade))
        have dk := four_closure_K rfl r' built'
        have extra := appendableDelta_truncate ((stackAppend_iff_appendable _ _ (four_closure_K rfl _ oldPin)).mp next) 3
        have arrivals := pin_low_arrivals_appendable built tail h2 clean
        exact ⟨r', root', built', .zero ((stackAppend_iff_appendable _ _ dk).mpr
          (appendableDelta_trans ((stackAppend_iff_appendable _ _ dk).mp start) (appendableDelta_trans arrivals extra)))⟩
    | succ n =>
      obtain ⟨r', root', built', replay⟩ := ih (Nat.succ_pos n) (by omega)
        (by simpa only [Nat.add_comm] using source) (fun e mem => noDelete e (List.mem_cons_of_mem _ mem))
      have step := four_tail_replay_no_delete_step built built' tail rRoom clean replay next
      have countEq : (n + 1 - 1) + 1 = n + 1 + 1 - 1 := by omega
      rw [countEq] at step
      exact ⟨r', root', built', step⟩

/-- If no pin deletes low crystals, replay can omit the first slot and recover the full target. -/
theorem four_low_source_reduce_without_low_deletion {r x : Skeleton (FourConfig H positive)}
    (root : RootFamily r) (built : SpatialMake r) (le5 : H ≤ 5)
    (trace : TailPinStages r x k stages) (count : 0 < k) (room : 1 + k < H)
    (anchor : Grid.raw .empty x ⟨1 + k, 0⟩ = .C) (ceiling : ∀ z q, x z q = .C → z.val ≤ 1 + k)
    (noDelete : ∀ entry ∈ stages, ¬ StageDeletesLow entry) :
    ∃ r', RootFamily r' ∧ SpatialMake r' ∧ TailForm r' x (k - 1) := by
  obtain ⟨r', root', made', replay⟩ := replay_skipping_first_without_low_deletion root built le5 trace count room anchor noDelete
  have made := tailForm_preserves_spatialMake rfl built (tail_of_pin_stages trace)
  exact ⟨r', root', made', four_tail_replay_complete_prefix made' (four_closure_K rfl x made) (k + 2)
    (by omega) (fun z q crystal => Nat.lt_of_le_of_lt (ceiling z q crystal) (by omega)) replay⟩

private theorem replay_skipping_first_with_second_slot_deletion {r x : Skeleton (FourConfig H positive)}
    (root : RootFamily r) (built : SpatialMake r) (le5 : H ≤ 5)
    (trace : TailPinStages r x k stages) (count : 2 ≤ k) (room : 1 + k < H)
    (anchor : Grid.raw .empty x ⟨1 + k, 0⟩ = .C)
    (deletes : ∃ y, (1, y) ∈ stages ∧ StageDeletesLow (1, y)) :
    ∃ r', RootFamily r' ∧ SpatialMake r' ∧ TailForm r' (prefixGrid x (fun _ => k + 2)) (k - 1) := by
  induction trace with
  | zero => cases count
  | @step y n stages x trace chain ih =>
    have hRoom : n + 2 < H := by omega
    have previous : Grid.raw .empty (pin spatial y) ⟨n + 2, 0⟩ = .C := by
      apply crystal_before_append chain (show n + 2 < H by omega)
      have level : n + 2 = 1 + (n + 1) := by omega
      simpa only [level] using anchor
    have old := tail_of_pin_stages trace
    by_cases second : n = 1
    · subst n
      obtain ⟨z, hz, breaks⟩ := deletes
      have here : (1, y) ∈ (1, y) :: stages := by simp
      have active : StageDeletesLow (1, y) := stage_same_index (.step trace chain) hz here ▸ breaks
      cases trace with
      | @step y0 slot initialStages y trace firstStack =>
        cases trace with
        | zero start =>
          let complete : TailPinStages r x 2 [(1, y), (0, y0)] := .step (.step (.zero start) firstStack) chain
          have first : (0, y0) ∈ [(1, y), (0, y0)] := by simp
          have second : (1, y) ∈ [(1, y), (0, y0)] := by simp
          have clean : ¬ StageDeletesLow (0, y0) := by
            intro broken
            exact (by decide : ¬ 0 = 1) (four_low_deletion_single_slot complete room anchor first second broken active)
          have base := (four_first_stage_prelift_crystals complete first room anchor).2 ⟨1, y, second, active⟩
          obtain ⟨r', root', built', ready⟩ := four_skip_clean_first_with_tower root built (.zero start)
            (show 2 < H by omega) le5 clean firstStack base (H - 1)
          let w := withOppositeTower y 3 (H - 1)
          have low (p : Site 4) (below : p.z ≤ 1 + 1) : Grid.raw .empty y p = Grid.raw .empty w p := by
            by_cases bound : p.z < H
            · simp [w, Grid.raw, bound, withOppositeTower, show p.z < 3 by omega]
            · simp [Grid.raw, bound]
          have high (t : Fin H) (q : Fin 4) (above : 1 + 1 < t.val) : w t q = if q = 2 then .C else .empty := by
            have bound := t.isLt
            by_cases same : q = 2 <;> simp [w, withOppositeTower, same, show ¬ t.val < 3 by omega,
              show t.val ≤ H - 1 by omega]
          obtain ⟨g, hg, a, ha, below⟩ := active
          have actual := four_tail_replay_delete_step built built' (.step (.zero start) firstStack) hRoom previous
            ⟨a, below, g, hg, ha⟩ low high ready chain
          exact ⟨r', root', built', actual⟩
    · have lower : 2 ≤ n := by omega
      obtain ⟨z, hz, breaks⟩ := deletes
      have earlier : (1, z) ∈ stages := by
        rcases List.mem_cons.mp hz with head | tail
        · have eq := congrArg Prod.fst head
          exact (second eq.symm).elim
        · exact tail
      have clean : ¬ StageDeletesLow (n, y) := by
        intro deletion
        exact second (four_low_deletion_single_slot (.step trace chain) room anchor (by simp) hz deletion breaks)
      have source : Grid.raw .empty y ⟨1 + n, 0⟩ = .C := by
        simpa [Nat.add_comm] using crystal_before_pin (n + 1) 0 hRoom previous
      obtain ⟨r', root', built', ready⟩ := ih lower (by omega) source ⟨z, earlier, breaks⟩
      have actual := four_tail_replay_no_delete_step built built' old hRoom clean ready chain
      have amount : n - 1 + 1 = n + 1 - 1 := by omega
      rw [amount] at actual
      exact ⟨r', root', built', actual⟩

/-- A unique low deletion in slot one is compatible with skipping the clean first pin. -/
theorem four_low_source_reduce_second_slot_deletion {r x : Skeleton (FourConfig H positive)}
    (root : RootFamily r) (built : SpatialMake r) (le5 : H ≤ 5)
    (trace : TailPinStages r x k stages) (count : 2 ≤ k) (room : 1 + k < H)
    (anchor : Grid.raw .empty x ⟨1 + k, 0⟩ = .C) (ceiling : ∀ z q, x z q = .C → z.val ≤ 1 + k)
    (deletes : ∃ y, (1, y) ∈ stages ∧ StageDeletesLow (1, y)) :
    ∃ r', RootFamily r' ∧ SpatialMake r' ∧ TailForm r' x (k - 1) := by
  obtain ⟨r', root', made', replay⟩ :=
    replay_skipping_first_with_second_slot_deletion root built le5 trace count room anchor deletes
  have made := tailForm_preserves_spatialMake rfl built (tail_of_pin_stages trace)
  exact ⟨r', root', made', four_tail_replay_complete_prefix made' (four_closure_K rfl x made) (k + 2)
    (by omega) (fun z q crystal => Nat.lt_of_le_of_lt (ceiling z q crystal) (by omega)) replay⟩

private theorem five_layer_replay_raise_tower {r r' y next : Skeleton (FourConfig 5 (by decide))}
    (built : SpatialMake r) (built' : SpatialMake r') (old : TailForm r y 1)
    (clean : ¬ StageDeletesLow (1, y)) (base : y 2 2 = .C)
    (replay : TailForm r' (withOppositeTower y 3 3) 0) (stacked : StackAppend (pin spatial y) next) :
    TailForm r' (withOppositeTower next 4 4) 1 := by
  let w := withOppositeTower y 3 3
  let input : Skeleton (FourConfig 5 (by decide)) := fun z q => pinInput spatial y ⟨z.val, q⟩
  have wMade := tailForm_preserves_spatialMake rfl built' replay
  have wK := four_closure_K rfl w wMade
  have top (p : Site 4) (mem : p ∈ occupied (Grid.raw .empty w) 5) : p.z < 5 - 1 := by
    obtain ⟨fits, live⟩ := (occupied_iff _ _ _).mp mem
    by_cases short : p.z < 4
    · exact short
    · exact (live (by simp [Grid.raw, w, withOppositeTower, fits, show ¬ p.z < 3 by omega, show ¬ p.z ≤ 3 by omega])).elim
  have noDelete (p : Site 4) : ¬ pinDeletes w p := by
    rintro ⟨g, bad, member⟩
    obtain ⟨s, hs, atTop⟩ := List.any_eq_true.mp (List.mem_filter.mp bad).2
    have level : s.z = 4 := beq_iff_eq.mp atTop
    have crystal := fusionGroups_sites_crystal _ 5 (List.mem_filter.mp bad).1 hs
    have live : s ∈ occupied (Grid.raw .empty w) 5 := (occupied_iff _ _ _).mpr ⟨by omega, by simp [crystal]⟩
    exact (Nat.ne_of_lt (top s live)) level
  have lowAgreement (s : Site 4) (below : s.z < 3) : Grid.raw .empty w s = Grid.raw .empty y s := by
    have room : s.z < 5 := by omega
    simp [Grid.raw, w, withOppositeTower, room, below]
  have reads : pin spatial w = withOppositeTower input 4 4 := by
    rw [pin_eq_input_below_top w wK (by decide) top]
    funext z q
    rcases z with ⟨z, fits⟩
    match z with
    | 0 =>
      have ground := lowAgreement ⟨0, q⟩ (show 0 < 3 by decide)
      change (if Grid.raw .empty w ⟨0, q⟩ != .empty then Role.P else .empty) =
        if Grid.raw .empty y ⟨0, q⟩ != .empty then .P else .empty
      rw [ground]
    | z + 1 =>
      change z + 1 < 5 at fits
      have wRead := pin_input_raise_of_unbroken w ⟨z, q⟩ fits (noDelete _)
      change pinInput spatial w ⟨z + 1, q⟩ = withOppositeTower input 4 4 ⟨z + 1, fits⟩ q
      rw [wRead]
      by_cases short : z < 3
      · have yKeeps : ¬ pinDeletes y ⟨z, q⟩ := by
          rintro ⟨g, bad, mem⟩
          exact clean ⟨g, bad, ⟨z, q⟩, mem, by change z ≤ 1 + 1; omega⟩
        have yRead := pin_input_raise_of_unbroken y ⟨z, q⟩ fits yKeeps
        simpa [withOppositeTower, input, show z + 1 < 4 by omega, lowAgreement ⟨z, q⟩ short] using yRead.symm
      · have exactRow : z = 3 := by omega
        subst z
        rw [show Grid.raw .empty w ⟨3, q⟩ = w ⟨3, by decide⟩ q from dite_eq_left (by decide : 3 < 5)]
        change (if (3 : Nat) < 3 then y 3 q else if q = 2 ∧ (3 : Nat) ≤ 3 then .C else .empty) =
          if (4 : Nat) < 4 then input 4 q else if q = 2 ∧ (4 : Nat) ≤ 4 then .C else .empty
        simp
  have builtY := tailForm_preserves_spatialMake rfl built old
  have good := spatialMake_implies_A y builtY
  have packed (z : Fin 5) (below : z.val ≤ 2) : y z 2 ≠ .empty := by
    rcases Nat.eq_or_lt_of_le below with same | lower
    · have eq : z = 2 := Fin.ext same
      simp [eq, base]
    · have proper := z.isLt
      change z.val < 5 at proper
      simpa [Grid.raw, proper] using tailForm_low_crystal_column_full old good 2 2 (by decide) base z lower
  have inputFull (z : Fin 5) (below : z.val < 4) : input z 2 ≠ .empty := by
    rcases z with ⟨z, fit⟩
    match z with
    | 0 =>
      have low := packed 0 (by decide)
      change (if Grid.raw .empty y ⟨0, 2⟩ != .empty then Role.P else .empty) ≠ .empty
      simp [Grid.raw, low]
    | h + 1 =>
      have lower : h ≤ 2 := by change h + 1 < 4 at below; omega
      have hfit : h < 5 := by omega
      have keep : ¬ pinDeletes y ⟨h, 2⟩ := by
        rintro ⟨g, bad, member⟩
        exact clean ⟨g, bad, ⟨h, 2⟩, member, lower⟩
      change pinInput spatial y ⟨h + 1, 2⟩ ≠ .empty
      rw [pin_input_raise_of_unbroken y ⟨h, 2⟩ fit keep]
      simpa [Grid.raw, hfit] using packed ⟨h, hfit⟩ lower
  have pinMade (q : Skeleton (FourConfig 5 (by decide))) (m : SpatialMake q) : SpatialMake (pin spatial q) :=
    .unary .pin m (pin_nonempty_of_K q (four_closure_K rfl q m) (made_nonempty m))
  have plus := appendableDelta_truncate ((stackAppend_iff_appendable _ _ (four_closure_K rfl _ (pinMade y builtY))).mp stacked) 4
  have arrival := pin_low_arrivals_appendable built old (show 1 + 2 < 5 by decide) clean
  have framed := appendableDelta_withOppositeTower 4 4 (appendableDelta_trans arrival plus) inputFull
  rw [← reads] at framed
  exact .step replay ((stackAppend_iff_appendable _ _ (four_closure_K rfl _ (pinMade w wMade))).mpr framed)

/-- In five layers, a low deletion in slot two can be replayed after raising the prepared tower once. -/
theorem four_low_source_reduce_third_slot_deletion {r x : Skeleton (FourConfig 5 (by decide))}
    (root : RootFamily r) (built : SpatialMake r) (trace : TailPinStages r x 3 stages)
    (anchor : Grid.raw .empty x ⟨4, 0⟩ = .C) (deletes : ∃ y, (2, y) ∈ stages ∧ StageDeletesLow (2, y)) :
    ∃ r', RootFamily r' ∧ SpatialMake r' ∧ TailForm r' x 2 := by
  cases trace with
  | @step y2 i s2 x tr2 step2 =>
    cases tr2 with
    | @step y1 j s1 y2 tr1 step1 =>
      cases tr1 with
      | @step y0 l s0 y1 tr0 step0 =>
        cases tr0 with
        | zero start =>
          let complete : TailPinStages r x 3 [(2, y2), (1, y1), (0, y0)] :=
            .step (.step (.step (.zero start) step0) step1) step2
          have first : (0, y0) ∈ [(2, y2), (1, y1), (0, y0)] := by simp
          have second : (1, y1) ∈ [(2, y2), (1, y1), (0, y0)] := by simp
          have third : (2, y2) ∈ [(2, y2), (1, y1), (0, y0)] := by simp
          obtain ⟨z, member, active⟩ := deletes
          have real : StageDeletesLow (2, y2) := stage_same_index complete member third ▸ active
          have no0 : ¬ StageDeletesLow (0, y0) := by
            intro bad
            exact (by decide : ¬ 0 = 2) (four_low_deletion_single_slot complete (by decide) anchor first third bad real)
          have no1 : ¬ StageDeletesLow (1, y1) := by
            intro bad
            exact (by decide : ¬ 1 = 2) (four_low_deletion_single_slot complete (by decide) anchor second third bad real)
          have base0 := (four_first_stage_prelift_crystals complete first (by decide) anchor).2 ⟨2, y2, third, real⟩
          obtain ⟨r', root', made', replay⟩ := four_skip_clean_first_with_tower root built (.zero start)
            (by decide) (by decide) no0 step0 base0 3
          have kept := stage_crystal_origin complete third 1 0 (by decide) anchor
          obtain ⟨g, bad, a, ha, below⟩ := real
          have meets := (four_pin_low_deletion_opposite y2 3 (by decide) kept bad ⟨a, ha, below⟩).1
          have attached := fusionGroups_sites_crystal _ 5 (List.mem_filter.mp bad).1 meets
          have live := earlier_stage_crystal complete second third (by decide) 1 2 (by decide) attached
          have base1 : y1 2 2 = .C := by
            exact crystal_before_pin 2 2 (by decide) live
          have up := five_layer_replay_raise_tower built made' (.step (.zero start) step0) no1 base1 replay step1
          let w := withOppositeTower y2 4 4
          have same (p : Site 4) (bound : p.z ≤ 2 + 1) : Grid.raw .empty y2 p = Grid.raw .empty w p := by
            have fits : p.z < 5 := by omega
            simp [Grid.raw, w, withOppositeTower, fits, show p.z < 4 by omega]
          have tower (row : Fin 5) (q : Fin 4) (high : 2 + 1 < row.val) : w row q = if q = 2 then .C else .empty := by
            have top : row.val ≤ 4 := Nat.le_of_lt_succ row.isLt
            by_cases same : q = 2 <;> simp [w, withOppositeTower, same, top, show ¬ row.val < 4 by omega]
          have result := four_tail_replay_delete_step built made' (.step (.step (.zero start) step0) step1)
            (by decide) kept ⟨a, below, g, bad, ha⟩ same tower up step2
          have all : prefixGrid x (fun _ => 5) = x := by
            funext z q
            exact ite_eq_left z.isLt
          rw [all] at result
          exact ⟨r', root', made', result⟩

/-- A deletion-free first slot can be skipped in every aligned four- or five-layer low-source tail. -/
theorem four_low_source_reduce_of_clean_first {r x : Skeleton (FourConfig H positive)}
    (root : RootFamily r) (built : SpatialMake r) (le5 : H ≤ 5)
    (trace : TailPinStages r x k stages) (count : 0 < k) (room : 1 + k < H)
    (anchor : Grid.raw .empty x ⟨1 + k, 0⟩ = .C) (ceiling : ∀ z q, x z q = .C → z.val ≤ 1 + k)
    (clean : ∀ y, (0, y) ∈ stages → ¬ StageDeletesLow (0, y)) :
    ∃ r', RootFamily r' ∧ SpatialMake r' ∧ TailForm r' x (k - 1) := by
  by_cases active : ∃ i y, (i, y) ∈ stages ∧ StageDeletesLow (i, y)
  · obtain ⟨i, y, entry, deletion⟩ := active
    have slot := stage_index_lt trace entry
    have positiveSlot : 0 < i := by
      by_cases eq : i = 0
      · subst i; exact (clean y entry deletion).elim
      · omega
    have casesSlot : i = 1 ∨ i = 2 := by omega
    rcases casesSlot with rfl | rfl
    · exact four_low_source_reduce_second_slot_deletion root built le5 trace (by omega) room anchor ceiling ⟨y, entry, deletion⟩
    · have tall : H = 5 := by omega
      have ticks : k = 3 := by omega
      subst H k
      exact four_low_source_reduce_third_slot_deletion root built trace anchor ⟨y, entry, deletion⟩
  · apply four_low_source_reduce_without_low_deletion root built le5 trace count room anchor ceiling
    rintro ⟨i, y⟩ entry deleted
    exact active ⟨i, y, entry, deleted⟩

/-- A shifted first-slot output can skip the next clean slot by appending its arrivals. -/
private theorem shifted_low_collapse (c : Config) (room : 3 < c.H) {u v : Raw c.n Role}
    (oldCap : ∀ p, 2 < p.z → u p = .empty) (newCap : ∀ p, 3 < p.z → v p = .empty)
    (shift : ∀ z q, 1 ≤ z → z ≤ 2 → v ⟨z + 1, q⟩ = u ⟨z, q⟩)
    (floor : ∀ q, v ⟨1, q⟩ ≠ .empty → v ⟨0, q⟩ ≠ .empty)
    (base : ∀ q, u ⟨0, q⟩ ≠ .empty → v ⟨1, q⟩ ≠ .empty)
    (rowOne : ∀ q, u ⟨1, q⟩ ≠ .empty → u ⟨0, q⟩ ≠ .empty)
    (pinBase : ∀ q, u ⟨2, q⟩ = .P → u ⟨0, q⟩ ≠ .empty)
    (crystalBase : ∀ q, u ⟨2, q⟩ = .C → u ⟨1, q⟩ ≠ .empty)
    (ordinary : ∀ q, u ⟨2, q⟩ = .N → stationarySite v c.H ⟨3, q⟩)
    (oldPlaced : ∀ s, s.z ≤ 2 → u s ≠ .empty → (lowDeletionLanding u 2 s, s) ∈ settlement u c.H []) :
    collapse c .empty id v c.H =
      raiseWithFloor (collapse c .empty id u c.H) (fun q => v ⟨0, q⟩) (fun q => v ⟨1, q⟩) := by
  let U := Grid.raw .empty (collapse c .empty id u c.H [])
  let V := Grid.raw .empty (collapse c .empty id v c.H [])
  let up (p : Site c.n) : Site c.n := {p with z := p.z + 1}
  let land (p : Site c.n) := lowDeletionLanding u 2 p
  have occupiedAt {p : Site c.n} (bound : p.z < c.H) (live : v p ≠ .empty) : p ∈ occupied v c.H :=
    (occupied_iff _ _ _).mpr ⟨bound, live⟩
  have ground (q : Fin c.n) (live : v ⟨0, q⟩ ≠ .empty) : stationarySite v c.H ⟨0, q⟩ :=
    stationary_ground_site v c.H q (by omega) live
  have first (q : Fin c.n) (live : v ⟨1, q⟩ ≠ .empty) : stationarySite v c.H ⟨1, q⟩ :=
    stationary_cell_above v c.H 0 q (ground q (floor q live)) (occupiedAt (show 1 < c.H by omega) live)
  have second (q : Fin c.n) (live : u ⟨1, q⟩ ≠ .empty) : stationarySite v c.H ⟨2, q⟩ := by
    have value := shift 1 q (by decide) (by decide)
    exact stationary_cell_above v c.H 1 q (first q (base q (rowOne q live)))
      (occupiedAt (show 2 < c.H by omega) (by rwa [value]))
  have band (p : Site c.n) (lo : 1 ≤ p.z) (hi : p.z ≤ 2) (live : u p ≠ .empty) :
      (up (land p), up p) ∈ settlement v c.H [] := by
    rcases p with ⟨z, q⟩
    change 1 ≤ z at lo
    change z ≤ 2 at hi
    have choices : z = 1 ∨ z = 2 := by omega
    rcases choices with rfl | rfl
    · simpa [up, land, lowDeletionLanding] using stationary_pair (second q live)
    · have value := shift 2 q (by decide) (by decide)
      by_cases gap : u ⟨2, q⟩ = .P ∧ u ⟨1, q⟩ = .empty
      · have falls := settlement_pin_above_one_gap c v 1 q room (value.trans gap.1)
          ((shift 1 q (by decide) (by decide)).trans gap.2) (stationary_pair (first q (base q (pinBase q gap.1))))
        simpa [up, land, lowDeletionLanding, gap] using falls
      · have fixed : stationarySite v c.H ⟨3, q⟩ := by
          have atTop : (⟨3, q⟩ : Site c.n) ∈ occupied v c.H := occupiedAt room (by rwa [value])
          cases material : u ⟨2, q⟩ with
          | empty => exact (live material).elim
          | N => exact ordinary q material
          | C => exact stationary_cell_above v c.H 2 q (second q (crystalBase q material)) atTop
          | P => exact stationary_cell_above v c.H 2 q (second q (fun empty => gap ⟨material, empty⟩)) atTop
        simpa [up, land, lowDeletionLanding, gap] using stationary_pair fixed
  have rule (p : Site c.n) (lo : 1 ≤ p.z) (hi : p.z ≤ 2) : 1 ≤ (land p).z ∧ (land p).z ≤ 2 := by
    dsimp [land, lowDeletionLanding]
    split
    · rename_i gap; have eq := gap.1; change 1 ≤ p.z - 1 ∧ p.z - 1 ≤ 2; omega
    · exact ⟨lo, hi⟩
  have fromUpper (p : Site c.n) (lo : 2 ≤ p.z) (hi : p.z ≤ 3) (live : v p ≠ .empty) :
      ∃ s, p = up s ∧ 1 ≤ s.z ∧ s.z ≤ 2 ∧ u s ≠ .empty := by
    rcases p with ⟨z, q⟩
    change 2 ≤ z at lo
    change z ≤ 3 at hi
    have under : 1 ≤ z - 1 := by omega
    have cap : z - 1 ≤ 2 := by omega
    have same : z - 1 + 1 = z := by omega
    refine ⟨⟨z - 1, q⟩, ?_, under, cap, ?_⟩
    · simp [up, same]
    · have reads := shift (z - 1) q under cap
      rw [same] at reads
      exact fun blank => live (reads.trans blank)
  have fixedFloor (z : Nat) (q : Fin c.n) (small : z ≤ 1) : V ⟨z, q⟩ = v ⟨z, q⟩ := by
    have bound : z < c.H := by omega
    by_cases live : v ⟨z, q⟩ ≠ .empty
    · have pair : (⟨z,q⟩, ⟨z,q⟩) ∈ settlement v c.H [] := by
        have rows : z = 0 ∨ z = 1 := by omega
        rcases rows with rfl | rfl
        · exact stationary_pair (ground q live)
        · exact stationary_pair (first q live)
      exact (collapse_read_origin c v c.H pair bound).2
    · have blank : v ⟨z, q⟩ = .empty := by simpa using live
      rw [blank]
      apply Classical.byContradiction
      intro present
      obtain ⟨p, hp⟩ := collapse_has_origin c v c.H ((occupied_iff _ _ _).mpr ⟨bound, present⟩)
      have pLive := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source v c.H hp)).2
      have below : p.z ≤ 3 := Nat.le_of_not_gt fun h => pLive (newCap p h)
      by_cases lower : p.z < 2
      · rcases p with ⟨h,j⟩
        have rows : h = 0 ∨ h = 1 := by change h < 2 at lower; omega
        have stays : (⟨h,j⟩, ⟨h,j⟩) ∈ settlement v c.H [] := by
          rcases rows with rfl | rfl
          · exact stationary_pair (ground j pLive)
          · exact stationary_pair (first j pLive)
        have same := settlement_unique_destination v c.H [] hp stays
        exact pLive (same ▸ blank)
      · obtain ⟨s, rfl, lo, hi, sLive⟩ := fromUpper p (Nat.le_of_not_gt lower) below pLive
        have same := settlement_unique_destination v c.H [] hp (band s lo hi sLive)
        have level := congrArg Site.z same
        have limit := (rule s lo hi).1
        change z = (land s).z + 1 at level
        omega
  have above (p : Site c.n) (lo : 1 ≤ p.z) (roomP : p.z + 1 < c.H) : V (up p) = U p := by
    by_cases live : U p ≠ .empty
    · have under : p.z < c.H := by omega
      obtain ⟨s, hp⟩ := collapse_has_origin c u c.H ((occupied_iff _ _ _).mpr ⟨under, live⟩)
      have sLive := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source u c.H hp)).2
      have hi : s.z ≤ 2 := Nat.le_of_not_gt fun h => sLive (oldCap s h)
      have lower : 1 ≤ s.z := Nat.le_trans lo (settlement_nonascending u c.H [] hp)
      have dest := settlement_unique_destination u c.H [] hp (oldPlaced s hi sLive)
      change p = land s at dest
      have shifted : (up p, up s) ∈ settlement v c.H [] := by rw [dest]; exact band s lower hi sLive
      have value := (collapse_read_origin c v c.H shifted roomP).2
      exact value.trans ((shift s.z s.q lower hi).trans (collapse_read_origin c u c.H hp under).2.symm)
    · have blank : U p = .empty := by simpa using live
      rw [blank]
      apply Classical.byContradiction
      intro present
      obtain ⟨t, ht⟩ := collapse_has_origin c v c.H ((occupied_iff _ _ _).mpr ⟨roomP, present⟩)
      have tLive := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source v c.H ht)).2
      have hi : t.z ≤ 3 := Nat.le_of_not_gt fun h => tLive (newCap t h)
      have lower : 2 ≤ t.z := Nat.le_trans (show 2 ≤ (up p).z by change 2 ≤ p.z + 1; omega)
        (settlement_nonascending v c.H [] ht)
      obtain ⟨s, rfl, a, b, sLive⟩ := fromUpper t lower hi tLive
      have dest := settlement_unique_destination v c.H [] ht (band s a b sLive)
      have same : p = land s := by
        have zEq := congrArg Site.z dest
        have qEq := congrArg Site.q dest
        have z : p.z = (land s).z := Nat.add_right_cancel zEq
        have q : p.q = (land s).q := qEq
        calc
          p = ⟨p.z, p.q⟩ := rfl
          _ = ⟨(land s).z, (land s).q⟩ := by rw [z, q]
          _ = land s := rfl
      have origin : (p, s) ∈ settlement u c.H [] := by rw [same]; exact oldPlaced s b sLive
      have read := (collapse_read_origin c u c.H origin (show p.z < c.H by omega)).2
      exact sLive (read.symm.trans blank)
  funext z q
  rcases z with ⟨z, fits⟩
  match z with
  | 0 => simpa [V, Grid.raw, fits, raiseWithFloor] using fixedFloor 0 q (by decide)
  | 1 => simpa [V, Grid.raw, fits, raiseWithFloor] using fixedFloor 1 q (by decide)
  | z + 2 =>
    have under : z + 1 < c.H := by omega
    simpa [V, U, up, Grid.raw, fits, under, raiseWithFloor] using above ⟨z + 1, q⟩ (show 1 ≤ z + 1 by omega) fits

theorem four_replay_skip_clean_second {r r' y1 y2 w D : Skeleton (FourConfig H positive)}
    (built : SpatialMake r) (built' : SpatialMake r') (old : TailForm r y1 1) (room : 3 < H)
    (clean : ¬ StageDeletesLow (1, y1)) (next : StackAppend (pin spatial y1) y2) (start : TailForm r' w 0)
    (beforeLift : AppendableDelta D (prefixGrid y1 (fun _ => 3)))
    (settled : pin spatial w = raiseWithFloor D (fun q => pinInput spatial y1 ⟨0, q⟩) (y1 ⟨0, positive⟩)) :
    TailForm r' (prefixGrid y2 (fun _ => 4)) 1 := by
  let ground := fun q => pinInput spatial y1 ⟨0, q⟩
  have agrees : raiseWithFloor (prefixGrid y1 (fun _ => 3)) ground (y1 ⟨0, positive⟩) =
      prefixGrid (fun z q => pinInput spatial y1 ⟨z.val, q⟩) (fun _ => 4) := by
    have read (z : Nat) (q : Fin 4) (low : z ≤ 2) : pinInput spatial y1 ⟨z + 1, q⟩ = Grid.raw .empty y1 ⟨z, q⟩ := by
      apply pin_input_raise_of_unbroken y1 ⟨z, q⟩ (show z + 1 < H by omega)
      rintro ⟨g, bad, member⟩
      exact clean ⟨g, bad, ⟨z, q⟩, member, low⟩
    funext z q
    rcases z with ⟨z, fits⟩
    match z with
    | 0 => rfl
    | 1 => simp [raiseWithFloor, prefixGrid, read 0 q (by decide), Grid.raw, positive]
    | n + 2 =>
      have within : n + 1 < H := by change n + 2 < H at fits; omega
      by_cases lower : n + 2 < 4
      · have source := read (n + 1) q (show n + 1 ≤ 2 by omega)
        simpa [raiseWithFloor, prefixGrid, lower, Grid.raw, within, show n + 1 < 3 by omega] using source.symm
      · simp [raiseWithFloor, prefixGrid, lower, show ¬ n + 1 < 3 by omega]
  have raised := appendableDelta_raiseWithFloor beforeLift ground
  have arrival : AppendableDelta (pin spatial w) (prefixGrid (pin spatial y1) (fun _ => 4)) := by
    change AppendableDelta (raiseWithFloor D ground (y1 ⟨0, positive⟩))
      (raiseWithFloor (prefixGrid y1 (fun _ => 3)) ground (y1 ⟨0, positive⟩)) at raised
    rw [agrees, ← settled] at raised
    exact appendableDelta_trans raised (pin_low_arrivals_appendable built old room clean)
  have ready := tailForm_preserves_spatialMake rfl built' start
  have pinReady : SpatialMake (pin spatial w) := .unary .pin ready
    (pin_nonempty_of_K w (four_closure_K rfl w ready) (made_nonempty ready))
  exact replay_pin_then_truncated_stack (tailForm_preserves_spatialMake rfl built old) built' start
    ((stackAppend_iff_appendable _ _ (four_closure_K rfl _ pinReady)).mpr arrival) next

/-- The prelifted first pin settles as the raised output of the original trigger tower. -/
theorem four_prelift_deleting_first {r y y1 : Skeleton (FourConfig H positive)}
    (root : RootFamily r) (built : SpatialMake r) (tail : TailForm r y 0) (room : 3 < H) (le5 : H ≤ 5)
    (retained : Grid.raw .empty (pin spatial y) ⟨2, 0⟩ = .C)
    (deletes : ∃ a : Site 4, a.z ≤ 1 ∧ pinDeletes y a) (next : StackAppend (pin spatial y) y1) :
    let w0 := withOppositeTower y 2 (H - 1)
    ∃ r' w, RootFamily r' ∧ SpatialMake r' ∧ TailForm r' w 0 ∧
      AppendableDelta (pin spatial w0) (prefixGrid y1 (fun _ => 3)) ∧
      pin spatial w = raiseWithFloor (pin spatial w0) (fun q => pinInput spatial y1 ⟨0, q⟩) (y1 ⟨0, positive⟩) := by
  let c := FourConfig H positive
  let raw := Grid.raw Role.empty y
  let old := pinInput spatial y
  let u : Raw 4 Role := fun p => if p.z ≤ 2 then old p else .empty
  let yfloor := y1 ⟨0, positive⟩
  let base := y ⟨0, positive⟩
  let arrival (q : Fin 4) := if base q = .empty then yfloor q else .empty
  let tower (q : Fin 4) := if q = 2 then H - 1 else 0
  let w := preliftGrid y base arrival (fun _ => false) tower
  let v := pinInput spatial w
  let D := collapse c .empty id u H []
  have h2 : 2 < H := by omega
  have h1 : 1 < H := by omega
  have made := tailForm_preserves_spatialMake rfl built tail
  have good := spatialMake_implies_A y made
  have pinMade : SpatialMake (pin spatial y) := .unary .pin made
    (pin_nonempty_of_K y (four_closure_K rfl y made) (made_nonempty made))
  have pinK := four_closure_K rfl _ pinMade
  have pref := stackAppend_columnPrefix pinK next
  obtain ⟨_, keep0, safe0⟩ := pin_crystal_origin_unbroken y ⟨2, 0⟩ h2 retained
  obtain ⟨a, aLow, g, broken, member⟩ := deletes
  have delete2 := (four_pin_low_deletion_opposite y 1 h2 retained broken ⟨a, member, aLow⟩).1
  have crystal2 := fusionGroups_sites_crystal raw H (List.mem_filter.mp broken).1 delete2
  have active : ∃ a : Site 4, a.z ≤ 1 ∧ pinDeletes y a := ⟨a, aLow, g, broken, member⟩
  have baseTower (q : Fin 4) (tall : 3 ≤ tower q) : raw ⟨1,q⟩ = .C := by
    by_cases same : q = 2
    · subst q; exact crystal2
    · simp [tower, same] at tall
  obtain ⟨r', root', built', started⟩ := four_prelift_full_first_stage root built tail h2 le5 arrival tower ⟨0, keep0⟩ baseTower
  have groundOld (q : Fin 4) (live : base q ≠ .empty) : yfloor q = .P := by
    have pinGround := (pin_ground_pin_iff_of_A y good q).mpr live
    have oldGround : Grid.raw .empty (pin spatial y) ⟨0, q⟩ = .P := (dite_eq_left positive).trans pinGround
    have carried := columnPrefix_keeps pref ⟨0, q⟩ (by simp [oldGround])
    exact (dite_eq_left positive).symm.trans (carried.trans oldGround)
  have wFloor (q : Fin 4) : w ⟨0, positive⟩ q = yfloor q := by
    by_cases empty : base q = .empty
    · simp [w, preliftGrid, preliftCell, arrival, empty]
    · simpa [w, preliftGrid, preliftCell, empty] using (groundOld q empty).symm
  have noCrystalFloor (q : Fin 4) : Grid.raw .empty w ⟨0,q⟩ ≠ .C := by
    rw [show Grid.raw .empty w ⟨0,q⟩ = w ⟨0,positive⟩ q from dite_eq_left positive, wFloor]
    by_cases empty : base q = .empty
    · exact (four_first_deletion_new_floor built tail h2 retained active pref q ((dite_eq_left positive).trans empty)).1
    · simp [groundOld q empty]
  have wLow (p : Site 4) (low : p.z ≤ 1) : Grid.raw .empty w {p with z := p.z + 1} = raw p := by
    rcases p with ⟨z,q⟩
    have range : z + 1 < H := by change z ≤ 1 at low; omega
    rw [show Grid.raw .empty w ⟨z + 1,q⟩ = w ⟨z + 1,range⟩ q from dite_eq_left range]
    have rows : z = 0 ∨ z = 1 := by change z ≤ 1 at low; omega
    rcases rows with rfl | rfl
    · simp [w, preliftGrid, preliftCell, raw, base, Grid.raw, positive]
    · simp [w, preliftGrid, preliftCell, raw]
  have wTower (z : Fin H) (q : Fin 4) (high : 2 < z.val) : w z q = if q = 2 then .C else .empty := by
    have cap : z.val ≤ H - 1 := by have := z.isLt; omega
    obtain ⟨n, eq⟩ : ∃ n, z.val = n + 3 := ⟨z.val - 3, by omega⟩
    by_cases aligned : q = 2 <;> simp [w, preliftGrid, preliftCell, tower, eq, aligned, eq ▸ cap]
  have v0 (q : Fin 4) : v ⟨0,q⟩ = pinInput spatial y1 ⟨0,q⟩ := by
    change (if Grid.raw .empty w ⟨0,q⟩ != .empty then Role.P else .empty) =
      if Grid.raw .empty y1 ⟨0,q⟩ != .empty then .P else .empty
    rw [show Grid.raw .empty w ⟨0,q⟩ = w ⟨0,positive⟩ q from dite_eq_left positive, wFloor,
      show Grid.raw .empty y1 ⟨0,q⟩ = yfloor q from dite_eq_left positive]
  have v1 (q : Fin 4) : v ⟨1,q⟩ = yfloor q := by
    exact (pin_input_raise_of_unbroken w ⟨0,q⟩ h1 (pin_noncrystal_unbroken w _ (noCrystalFloor q))).trans
      ((dite_eq_left positive).trans (wFloor q))
  have vCap (p : Site 4) (high : 3 < p.z) : v p = .empty := by
    rcases p with ⟨z,q⟩
    cases z with
    | zero => cases high
    | succ z =>
      change 3 < z + 1 at high
      by_cases fits : z < H - 1
      · have bound : z < H := by omega
        have role : Grid.raw .empty w ⟨z,q⟩ = if q = 2 then .C else .empty :=
          (dite_eq_left bound).trans (wTower ⟨z,bound⟩ q (show 2 < z by omega))
        have anchor : Grid.raw .empty w ⟨2,2⟩ = .C := (wLow ⟨1,2⟩ (show 1 ≤ 1 by decide)).trans crystal2
        have remove (eq : q = 2) : ((pinBroken c (Grid.raw .empty w)).any (·.contains ⟨z,q⟩)) = true := by
          subst q
          obtain ⟨j, hj, everything⟩ := tower_breaks w 2 room anchor wTower
          exact List.any_eq_true.mpr ⟨j, hj, by simpa using everything z (show 2 ≤ z by omega) bound⟩
        change (if z < H - 1 && !(pinBroken c (Grid.raw .empty w)).any (·.contains ⟨z,q⟩) then
          Grid.raw .empty w ⟨z,q⟩ else .empty) = .empty
        by_cases eq : q = 2
        · simp only [remove eq, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
        · simp [role, eq]
      · change (if z < H - 1 && !(pinBroken c (Grid.raw .empty w)).any (·.contains ⟨z,q⟩) then
          Grid.raw .empty w ⟨z,q⟩ else .empty) = .empty
        simp [fits]
  have shifts (z : Nat) (q : Fin 4) (lo : 1 ≤ z) (hi : z ≤ 2) : v ⟨z + 1,q⟩ = u ⟨z,q⟩ := by
    have lifted := four_prelift_tower_pinInput room retained active noCrystalFloor wLow wTower (z - 1) q (by omega)
    simpa [u, hi, show z - 1 + 2 = z + 1 by omega, show z - 1 + 1 = z by omega] using lifted
  have needsGround (q : Fin 4) : u ⟨0,q⟩ ≠ .empty ↔ base q ≠ .empty := by
    change (if Grid.raw .empty y ⟨0,q⟩ != .empty then Role.P else .empty) ≠ .empty ↔ _
    simp [Grid.raw, positive, base]
  have rowOne (q : Fin 4) (live : u ⟨1,q⟩ ≠ .empty) : u ⟨0,q⟩ ≠ .empty := by
    have pulse : old ⟨1,q⟩ ≠ .empty := live
    have role := (pin_raised_live (y := y) ⟨0,q⟩ pulse).1
    exact (needsGround q).mpr (fun empty => pulse (role.trans ((dite_eq_left positive).trans empty)))
  have pinBase (q : Fin 4) (material : u ⟨2,q⟩ = .P) : u ⟨0,q⟩ ≠ .empty := by
    have pulse : old ⟨2,q⟩ ≠ .empty := by change old ⟨2,q⟩ = .P at material; simp [material]
    have role := (pin_raised_live (y := y) ⟨1,q⟩ pulse).1
    have orig := role.symm.trans material
    have floor := row_one_pin_or_crystal_has_floor y h1 good q (Or.inl orig)
    exact (needsGround q).mpr (fun empty => floor ((dite_eq_left positive).trans empty))
  have crystalBase (q : Fin 4) (material : u ⟨2,q⟩ = .C) : u ⟨1,q⟩ ≠ .empty := by
    have pulse : old ⟨2,q⟩ ≠ .empty := by change old ⟨2,q⟩ = .C at material; simp [material]
    obtain ⟨role, kept⟩ := pin_raised_live (y := y) ⟨1,q⟩ pulse
    have orig : y ⟨1,h1⟩ q = .C := (dite_eq_left h1).symm.trans (role.symm.trans material)
    have fixed := pin_low_crystal_stationary_in tail good ⟨1,h1⟩ q (show 1 ≤ 1 + 0 by decide) orig h2 kept u
      (fun p hp => ite_eq_left hp) 1 (show 1 ≤ 2 by decide)
    obtain ⟨j, hj, hm⟩ := List.mem_flatten.mp fixed
    exact ((occupied_iff _ _ _).mp (adhesionGroups_occupied u H (stationaryGroups_subset _ hj) hm)).2
  have vFloor (q : Fin 4) (live : v ⟨1,q⟩ ≠ .empty) : v ⟨0,q⟩ ≠ .empty := by
    rw [v1] at live
    rw [v0]
    change (if Grid.raw .empty y1 ⟨0,q⟩ != .empty then Role.P else .empty) ≠ .empty
    simp [Grid.raw, positive, yfloor, live]
  have vBase (q : Fin 4) (live : u ⟨0,q⟩ ≠ .empty) : v ⟨1,q⟩ ≠ .empty := by
    rw [v1, groundOld q ((needsGround q).mp live)]
    decide
  have anchor : u ⟨2,0⟩ = .C := (pin_input_raise_of_unbroken y ⟨1,0⟩ h2
    (fun ⟨j,hj,hm⟩ => safe0 j hj hm)).trans keep0
  have anchorFixed : stationarySite v H ⟨3,0⟩ := by
    have oneLive := crystalBase 0 anchor
    have bottom := vBase 0 (rowOne 0 oneLive)
    have ground := stationary_ground_site v H 0 positive (vFloor 0 bottom)
    have first := stationary_cell_above v H 0 0 ground ((occupied_iff _ _ _).mpr ⟨h1,bottom⟩)
    have second := stationary_cell_above v H 1 0 first ((occupied_iff _ _ _).mpr
      ⟨h2, by rw [shifts 1 0 (by decide) (by decide)]; exact oneLive⟩)
    exact stationary_cell_above v H 2 0 second ((occupied_iff _ _ _).mpr
      ⟨room, by rw [shifts 2 0 (by decide) (by decide),anchor]; decide⟩)
  have ordin (q : Fin 4) (role : u ⟨2,q⟩ = .N) : stationarySite v H ⟨3,q⟩ := by
    have choices : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide +kernel
    have adjacency : ringAdjacent (0 : Fin 4) q = true := by
      rcases choices q with rfl | rfl | rfl | rfl
      · exact False.elim (Role.noConfusion (anchor.symm.trans role))
      · decide +kernel
      · have pulse : old ⟨2,2⟩ ≠ .empty := by change old ⟨2,2⟩ = .N at role; simp [role]
        exact ((pin_raised_live (y := y) ⟨1,2⟩ pulse).2 ⟨g, broken, delete2⟩).elim
      · decide +kernel
    have value := (shifts 2 q (by decide) (by decide)).trans role
    exact stationary_adjacent_cell v H anchorFixed ((occupied_iff _ _ _).mpr ⟨room, by simp [value]⟩) (by
      rw [connected_symmetric v]
      simp [connected, (shifts 2 0 (by decide) (by decide)).trans anchor, value, adjacency])
  have uCap (p : Site 4) (high : 2 < p.z) : u p = .empty := ite_eq_right (Nat.not_le_of_gt high)
  have uReads (p : Site 4) (low : p.z ≤ 2) : u p = old p := ite_eq_left low
  have placements (p : Site 4) (low : p.z ≤ 2) (live : u p ≠ .empty) :
      (lowDeletionLanding u 2 p, p) ∈ settlement u H [] := by
    have pairs := (pin_deletion_low_placements built tail h2 retained active u uReads p low live).1
    have below : (p.z - 1) ≤ 2 := by omega
    simpa only [lowDeletionLanding, uReads p low, uReads {p with z := p.z - 1} below] using pairs
  have settled := shifted_low_collapse c room uCap vCap shifts vFloor vBase rowOne pinBase crystalBase ordin placements
  have final : pin spatial w = raiseWithFloor D (fun q => pinInput spatial y1 ⟨0,q⟩) yfloor := by
    change collapse c .empty id v H [] = _
    rw [settled, show (fun q => v ⟨0,q⟩) = _ from funext v0, show (fun q => v ⟨1,q⟩) = yfloor from funext v1]
  let w0 := withOppositeTower y 2 (H - 1)
  have agree (p : Site 4) (low : p.z ≤ 1) : Grid.raw .empty y p = Grid.raw .empty w0 p := by
    have fits : p.z < H := by omega
    simp [w0, withOppositeTower, Grid.raw, fits, show p.z < 2 by omega]
  have full (z : Fin H) (q : Fin 4) (high : 1 < z.val) : w0 z q = if q = 2 then .C else .empty := by
    have cap : z.val ≤ H - 1 := by have := z.isLt; omega
    by_cases aligned : q = 2 <;> simp [w0, withOppositeTower, aligned, cap, show ¬ z.val < 2 by omega]
  have extra := four_pin_tower_low_appendable built tail h2 retained active w0 agree full
  have lowCollapse : pin spatial w0 = D := four_pin_tower_eq_low_collapse y w0 1 h2 retained active agree full
  have later := appendableDelta_truncate ((stackAppend_iff_appendable _ _ pinK).mp next) 3
  refine ⟨r', w, root', built', started, appendableDelta_trans extra later, ?_⟩
  change pin spatial w = raiseWithFloor (pin spatial w0) _ _
  rwa [lowCollapse]

private theorem replay_skipping_second_with_first_deletion {r x : Skeleton (FourConfig H positive)}
    (root : RootFamily r) (built : SpatialMake r) (le5 : H ≤ 5)
    (trace : TailPinStages r x k stages) (count : 2 ≤ k) (room : 1 + k < H)
    (anchor : Grid.raw .empty x ⟨1 + k, 0⟩ = .C)
    (deletes : ∃ y, (0, y) ∈ stages ∧ StageDeletesLow (0, y)) :
    ∃ r', RootFamily r' ∧ SpatialMake r' ∧ TailForm r' (prefixGrid x (fun _ => k + 2)) (k - 1) := by
  induction trace with
  | zero => cases count
  | @step y n stages x trace chain ih =>
    have hRoom : n + 2 < H := by omega
    have old := tail_of_pin_stages trace
    have previous : Grid.raw .empty (pin spatial y) ⟨n + 2, 0⟩ = .C := by
      apply crystal_before_append chain hRoom
      have level : n + 2 = 1 + (n + 1) := by omega
      simpa only [level] using anchor
    obtain ⟨z, entry, active⟩ := deletes
    have before : (0,z) ∈ stages := by
      rcases List.mem_cons.mp entry with head | earlier
      · have eq := congrArg Prod.fst head; simp at eq; omega
      · exact earlier
    have noDelete : ¬ StageDeletesLow (n,y) := by
      intro lost
      have eq := four_low_deletion_single_slot (.step trace chain) room anchor entry (by simp) active lost
      omega
    by_cases first : n = 1
    · subst n
      cases trace with
      | @step y0 m s y prior firstStack =>
        cases prior with
        | zero start =>
          have exactStage : z = y0 := stage_same_index (.step (.zero start) firstStack) before (by simp)
          subst z
          let full : TailPinStages r x 2 [(1,y), (0,y0)] := .step (.step (.zero start) firstStack) chain
          have saved := stage_crystal_origin full (show (0,y0) ∈ [(1,y), (0,y0)] by simp) 1 0 room anchor
          obtain ⟨g, hg, p, hp, low⟩ := active
          obtain ⟨r', w, root', built', prep, append, settled⟩ := four_prelift_deleting_first root built
            (.zero start) hRoom le5 saved ⟨p, low, g, hg, hp⟩ firstStack
          exact ⟨r', root', built', four_replay_skip_clean_second built built' old hRoom noDelete chain prep append settled⟩
    · have source : Grid.raw .empty y ⟨1 + n,0⟩ = .C := by
        simpa [Nat.add_comm] using crystal_before_pin (n + 1) 0 hRoom previous
      obtain ⟨r', root', built', replay⟩ := ih (by omega) (by omega) source ⟨z, before, active⟩
      have step := four_tail_replay_no_delete_step built built' old hRoom noDelete replay chain
      have amount : n - 1 + 1 = n + 1 - 1 := by omega
      rw [amount] at step
      exact ⟨r', root', built', step⟩

/-- Skipping a clean slot, rather than its deleting predecessor, saves one pin in a low-source tail. -/
theorem four_low_source_reduce_pin {r x : Skeleton (FourConfig H positive)}
    (le5 : H ≤ 5) (budget : 1 ≤ p) (root : RootFamily r) (made : SpatialMake r)
    (tail : TailForm r x (p + 1)) (ceiling : ∀ z q, x z q = .C → z.val ≤ p + 2) :
    ∃ r' k, RootFamily r' ∧ SpatialMake r' ∧ TailForm r' x k ∧ k ≤ p := by
  by_cases lower : ∀ z q, x z q = .C → z.val ≤ p + 1
  · obtain ⟨r', k, root', made', replay, bound⟩ :=
      four_tailForm_bound_top rfl x (tailForm_preserves_spatialMake rfl made tail) (p + 1) lower
    exact ⟨r', k, root', made', replay, by omega⟩
  simp only [Classical.not_forall] at lower
  obtain ⟨z, q, live, above⟩ := lower
  have atTop : z.val = p + 2 := by have := ceiling z q live; omega
  have inside : 1 + (p + 1) < H := by have := z.isLt; omega
  let turns := 4 - q.val
  have aligned : (⟨(0 + 4 - turns % 4) % 4, by omega⟩ : Fin 4) = q := by
    apply Fin.ext
    have := q.isLt
    dsimp [turns]
    omega
  let X := rotate x turns
  let R := rotate r turns
  have anchor : Grid.raw .empty X ⟨1 + (p + 1), 0⟩ = .C := by
    have cell : X z 0 = .C := by
      change x z ⟨(0 + 4 - turns % 4) % 4, _⟩ = .C
      rwa [aligned]
    have level : 1 + (p + 1) = z.val := by omega
    simpa [Grid.raw, level, z.isLt] using cell
  have cap (z : Fin H) (q : Fin 4) (live : X z q = .C) : z.val ≤ 1 + (p + 1) := by
    have := ceiling z (unturnCol (c := FourConfig H positive) q turns) live
    omega
  have rMade : SpatialMake R := by
    refine .unary (.rotate turns) made ?_
    obtain ⟨z, q, used⟩ := made_nonempty made
    refine ⟨z, turnCol q turns, ?_⟩
    change r z (unturnCol (turnCol q turns) turns) ≠ .empty
    rwa [unturn_turn]
  have rRoot : RootFamily R := rotate_root_certificate r root turns
  have traceTail : TailForm R X (p + 1) := tailForm_rotate rfl made tail turns
  obtain ⟨stages, trace⟩ := tailForm_has_pin_stages traceTail
  have reduced : ∃ r', RootFamily r' ∧ SpatialMake r' ∧ TailForm r' X p := by
    by_cases clean : ∀ y, (0,y) ∈ stages → ¬ StageDeletesLow (0,y)
    · simpa using four_low_source_reduce_of_clean_first rRoot rMade le5 trace (by omega) inside anchor cap clean
    · obtain ⟨y, fails⟩ := Classical.not_forall.mp clean
      have entry : (0,y) ∈ stages := Classical.byContradiction fun absent => fails (fun h => (absent h).elim)
      have deletion : StageDeletesLow (0,y) := Classical.byContradiction fun intact => fails (fun _ => intact)
      obtain ⟨r', root', made', replay⟩ := replay_skipping_second_with_first_deletion rRoot rMade le5 trace
        (by omega) inside anchor ⟨y, entry, deletion⟩
      have complete := four_tail_replay_complete_prefix made'
        (four_closure_K rfl X (tailForm_preserves_spatialMake rfl rMade traceTail)) (p + 1 + 2)
        (by omega) (fun z q c => Nat.lt_of_le_of_lt (cap z q c) (by omega)) replay
      exact ⟨r', root', made', by simpa using complete⟩
  obtain ⟨r', root', made', replay⟩ := reduced
  let inv := 4 - turns % 4
  have across := tailForm_rotate rfl made' replay inv
  change TailForm (rotate r' inv) (rotate (rotate x turns) inv) p at across
  rw [rotate_cancel] at across
  refine ⟨rotate r' inv, p, rotate_root_certificate r' root' inv, ?_, across, Nat.le_refl _⟩
  refine .unary (.rotate inv) made' ?_
  obtain ⟨z, q, used⟩ := made_nonempty made'
  refine ⟨z, turnCol q inv, ?_⟩
  change r' z (unturnCol (turnCol q inv) inv) ≠ .empty
  rwa [unturn_turn]

private def arrivalFront : Skeleton (FourConfig 4 (by decide)) := fun z q =>
  match z.val, q.val with
  | 0, 0 => .N
  | 1, 0 => .C
  | _, _ => .empty

private def arrivalBack : Skeleton (FourConfig 4 (by decide)) := fun z q =>
  match z.val, q.val with
  | 0, 0 | 1, 0 | 2, 1 => .N
  | 2, 0 | 3, 0 => .C
  | _, _ => .empty

set_option maxRecDepth 16384 in
/-- A real two-pin tail can import a high ordinary cell during a slot with no low crystal deletion. -/
theorem four_low_delete_free_slot_can_receive_high_ordinary :
    ∃ (r x : Skeleton (FourConfig 4 (by decide))), RootFamily r ∧ SpatialMake r ∧ TailForm r x 2 ∧
      x 3 0 = .C ∧ ¬ StageDeletesLow (0, r) ∧
      pinInput spatial r ⟨0, 3⟩ = .empty ∧ pinInput spatial r ⟨3, 3⟩ = .N ∧
      Grid.raw .empty (pin spatial r) ⟨0, 3⟩ = .N ∧ x 0 3 = .P ∧ x 1 3 = .N := by
  have hf : StandardHalf arrivalFront := ⟨⟨0, 0, by decide +kernel⟩, by decide +kernel⟩
  have hb : StandardHalf arrivalBack := ⟨⟨0, 0, by decide +kernel⟩, by decide +kernel⟩
  have mf := (four_half_make_iff_4l arrivalFront hf).mpr ⟨by
    funext z q
    exact (show ∀ (z : Fin 4) (q : Fin 4), spatialF arrivalFront z q = arrivalFront z q by decide +kernel) z q,
    by unfold A; decide +kernel⟩
  have mb := (four_half_make_iff_4l arrivalBack hb).mpr ⟨by
    funext z q
    exact (show ∀ (z : Fin 4) (q : Fin 4), spatialF arrivalBack z q = arrivalBack z q by decide +kernel) z q,
    by unfold A; decide +kernel⟩
  let rear := rotate arrivalBack 2
  let r := swap spatial arrivalFront rear .front
  have rearMade : SpatialMake rear := .unary (.rotate 2) mb ⟨0, 2, by decide +kernel⟩
  have live : NonemptyGrid spatial r := ⟨0, 0, by decide +kernel⟩
  refine ⟨r, pin spatial (pin spatial r), four_swap_rootFamily _ _ mf rearMade .front live,
    .binary (.swap .front) mf rearMade live, .step (.step (.zero .refl) .refl) .refl,
    by decide +kernel, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩
  have high : ((pinBroken _ (Grid.raw .empty r)).all fun g => g.all fun p => decide (1 < p.z)) = true := by
    decide +kernel
  rintro ⟨g, hg, p, hp, low⟩
  have above := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp high g hg) p hp)
  exact (Nat.not_lt_of_ge low) above

private def lowDeletionFront : Skeleton (FourConfig 4 (by decide)) := fun z q =>
  if z.val = 1 ∧ q.val = 1 then .N else arrivalFront z q

private def lowDeletionBack : Skeleton (FourConfig 4 (by decide)) := fun z q =>
  if q.val = 0 then .C else if z.val = 1 ∧ q.val = 1 then .N else .empty

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
/-- The first pin can delete the opposite crystal and reach a low band that requires a pin. -/
theorem four_first_pin_can_delete_prelift_base :
    ∃ r : Skeleton (FourConfig 4 (by decide)), RootFamily r ∧ SpatialMake r ∧
      TailForm r (pin spatial (pin spatial r)) 2 ∧
      Grid.raw .empty r ⟨1, 2⟩ = .C ∧ pinDeletes r ⟨1, 2⟩ ∧
      ¬ StageDeletesLow (1, pin spatial r) ∧ (pin spatial (pin spatial r)) 3 0 = .C ∧
      ¬ (∃ root, RootFamily root ∧ SpatialMake root ∧
        TailForm root (prefixGrid (pin spatial r) (fun _ => 3)) 0) := by
  have hf : StandardHalf lowDeletionFront := ⟨⟨0, 0, by decide +kernel⟩, by decide +kernel⟩
  have hb : StandardHalf lowDeletionBack := ⟨⟨0, 0, by decide +kernel⟩, by decide +kernel⟩
  have mf := (four_half_make_iff_4l lowDeletionFront hf).mpr ⟨by
    funext z q
    exact (show ∀ (z : Fin 4) (q : Fin 4),
      spatialF lowDeletionFront z q = lowDeletionFront z q by decide +kernel) z q,
    by unfold A; decide +kernel⟩
  have mb := (four_half_make_iff_4l lowDeletionBack hb).mpr ⟨by
    funext z q
    exact (show ∀ (z : Fin 4) (q : Fin 4), spatialF lowDeletionBack z q = lowDeletionBack z q by decide +kernel) z q,
    by unfold A; decide +kernel⟩
  let rear := rotate lowDeletionBack 2
  let r := swap spatial lowDeletionFront rear .front
  have rearMade : SpatialMake rear := .unary (.rotate 2) mb ⟨0, 2, by decide +kernel⟩
  have live : NonemptyGrid spatial r := ⟨0, 0, by decide +kernel⟩
  have firstPin : pin spatial r = witness4l := by
    funext z q
    exact (show ∀ (z : Fin 4) (q : Fin 4), pin spatial r z q = witness4l z q by decide +kernel) z q
  refine ⟨r, four_swap_rootFamily _ _ mf rearMade .front live, .binary (.swap .front) mf rearMade live,
    .step (.step (.zero .refl) .refl) .refl, by decide +kernel, ?_, ?_, ?_, ?_⟩
  · have hit : ((pinBroken _ (Grid.raw .empty r)).any fun g => g.contains ⟨1, 2⟩) = true := by
      decide +kernel
    obtain ⟨g, member, site⟩ := List.any_eq_true.mp hit
    exact ⟨g, member, by simpa using site⟩
  · rw [firstPin]
    have noBreak : pinBroken _ (Grid.raw .empty witness4l) = [] := by decide +kernel
    simp only [StageDeletesLow, noBreak, List.not_mem_nil, false_and, exists_false, not_false_eq_true]
  · rw [firstPin]
    decide +kernel
  · rw [firstPin]
    have low : prefixGrid witness4l (fun _ => 3) = witness4l := by
      funext z q
      exact (show ∀ (z : Fin 4) (q : Fin 4), prefixGrid witness4l (fun _ => 3) z q = witness4l z q by
        decide +kernel) z q
    rw [low]
    exact witness4l_no_zero_pin

private def witnessFront : Skeleton (FourConfig 5 (by decide)) := fun z q =>
  match z.val, q.val with
  | 0, 1 | 1, 0 => .N
  | 1, 1 | 2, 0 => .C
  | _, _ => .empty

private def witnessBack : Skeleton (FourConfig 5 (by decide)) := fun z q =>
  match z.val, q.val with
  | 0, 0 | 2, 1 | 4, 1 => .N
  | 2, 0 | 3, 0 | 4, 0 => .C
  | 3, 1 => .P
  | _, _ => .empty

set_option maxRecDepth 16384 in
/-- The five-layer witness has a two-pin tail from a complementary swap root. -/
theorem witness5l_two_pin_tail : ∃ r, RootFamily r ∧ SpatialMake r ∧ TailForm r witness5l 2 := by
  have hf : StandardHalf witnessFront := ⟨⟨0, 1, by decide +kernel⟩, by decide +kernel⟩
  have hb : StandardHalf witnessBack := ⟨⟨0, 0, by decide +kernel⟩, by decide +kernel⟩
  have mf := (four_half_make_iff_5l witnessFront hf).mpr ⟨by
    funext z q
    exact (show ∀ (z : Fin 5) (q : Fin 4), spatialF witnessFront z q = witnessFront z q by decide +kernel) z q,
    by unfold A; decide +kernel⟩
  have mb := (four_half_make_iff_5l witnessBack hb).mpr ⟨by
    funext z q
    exact (show ∀ (z : Fin 5) (q : Fin 4), spatialF witnessBack z q = witnessBack z q by decide +kernel) z q,
    by unfold A; decide +kernel⟩
  let r := swap spatial witnessFront (rotate witnessBack 2) .front
  have rotateZero : rotate r 0 = r := by
    funext z q
    have inside : q.val < 4 := q.isLt
    have col : ((q.val + 4 - 0 % 4) % 4) = q.val := by omega
    exact congrArg (r z) (Fin.ext col)
  have mr : SpatialMake r := .binary (.swap .front) mf
    (.unary (.rotate 2) mb ⟨0, 2, by decide +kernel⟩) ⟨0, 1, by decide +kernel⟩
  have result : pin spatial (pin spatial r) = witness5l := by
    funext z q
    exact (show ∀ (z : Fin 5) (q : Fin 4), pin spatial (pin spatial r) z q = witness5l z q by decide +kernel) z q
  refine ⟨r, Or.inr (Or.inr (Or.inr ⟨_, _, 0, hf, hb, mf, mb, rotateZero.symm⟩)), mr, ?_⟩
  rw [← result]
  exact .step (.step (.zero .refl) .refl) .refl

/-- The four-layer witness has a one-pin tail and excludes zero pins. -/
theorem witness4l_minimum_one :
    (∃ r, RootFamily r ∧ SpatialMake r ∧ TailForm r witness4l 1) ∧
    ¬ (∃ r, RootFamily r ∧ SpatialMake r ∧ TailForm r witness4l 0) := by
  have top : ∀ z q, witness4l z q = .C → z.val ≤ 2 := by decide +kernel
  obtain ⟨r, k, root, built, tail, bound⟩ := four_tailForm_bound_top rfl witness4l witness4l_make 2 top
  refine ⟨?_, witness4l_no_zero_pin⟩
  have atLeast : k ≠ 0 := fun eq => witness4l_no_zero_pin ⟨r, root, built, eq ▸ tail⟩
  have eq : k = 1 := by omega
  exact ⟨r, root, built, eq ▸ tail⟩

/-- The five-layer witness excludes every tail of fewer than two pins. -/
theorem witness5l_minimum_two :
    (∃ r, RootFamily r ∧ SpatialMake r ∧ TailForm r witness5l 2) ∧
    ∀ k < 2, ¬ (∃ r, RootFamily r ∧ SpatialMake r ∧ TailForm r witness5l k) := by
  refine ⟨witness5l_two_pin_tail, ?_⟩
  intro k small
  have eq : k = 0 ∨ k = 1 := by omega
  rcases eq with rfl | rfl
  · exact witness5l_no_zero_pin
  · exact witness5l_no_one_pin

private def crystalRows (x : Skeleton (FourConfig H positive)) : List Nat :=
  ((List.finRange H).filter fun z => (List.finRange 4).any fun q => x z q == .C).map Fin.val

/-- The crystal-height cap in `solver4.py`, including its four- and five-layer shortcuts. -/
def pinBoundFourFive (x : Skeleton (FourConfig H positive)) : Nat :=
  let rows := crystalRows x
  let depth := min (rows.min?.getD 0) (rows.max?.getD 0 - 1)
  if H = 4 ∨ H = 5 then min depth (if rows.contains 4 then 2 else 1) else depth

def solveFourFast (x : Skeleton (FourConfig H positive)) : Bool :=
  solveTail x (pinBoundFourFive x)

private theorem solveTail_certifies (le5 : H ≤ 5) (x : Skeleton (FourConfig H positive)) (fuel : Nat)
    (solved : solveTail x fuel = true) :
    ∃ r k, RootFamily r ∧ SpatialMake r ∧ TailForm r x k ∧ k ≤ fuel := by
  have zeroFinishes (x : Skeleton (FourConfig H positive)) (controls : K x) (good : A x)
      (zero : solveZeroPin x = true) : ∃ r, RootFamily r ∧ SpatialMake r ∧ TailForm r x 0 := by
    obtain ⟨live, test⟩ := Bool.and_eq_true_iff.mp zero
    cases crystal : hasCell x .C
    · have free : ∀ z q, x z q ≠ .C := by
        intro z q eq
        have impossible := (hasCell_iff x .C).mpr ⟨z, q, eq⟩
        rw [crystal] at impossible
        contradiction
      have made := (crystal_free_spatialMake_iff x free).mpr
        ⟨controllable_stable x controls, (hasMaterial_iff x).mp live⟩
      obtain ⟨r, k, root, built, tail, bound⟩ := four_tailForm_bound_top rfl x made 0
        (fun z q eq => (free z q eq).elim)
      have eq : k = 0 := by omega
      exact ⟨r, root, built, eq ▸ tail⟩
    · have feasible : ((minimalStart x 0).isSome || (minimalStart x 1).isSome) = true := by
        simpa [crystal] using test
      exact (zeroPin_iff_minimalStart_le5 x le5 good ((hasCell_iff x .C).mp crystal)).mpr
        (Bool.or_eq_true_iff.mp feasible)
  induction fuel generalizing x with
  | zero =>
    simp only [solveTail, Bool.and_eq_true] at solved
    obtain ⟨⟨controls, good⟩, zero⟩ := solved
    change ((List.finRange 4).all fun q => admissible ((List.finRange H).map fun z => x z q)) = true at good
    obtain ⟨r, root, built, tail⟩ := zeroFinishes x controls (by simpa [A, List.all_eq_true] using good) zero
    exact ⟨r, 0, root, built, tail, by decide⟩
  | succ fuel ih =>
    simp only [solveTail, Bool.and_eq_true] at solved
    obtain ⟨⟨controls, good⟩, search⟩ := solved
    change ((List.finRange 4).all fun q => admissible ((List.finRange H).map fun z => x z q)) = true at good
    rcases Bool.or_eq_true_iff.mp search with zero | next
    · obtain ⟨r, root, built, tail⟩ := zeroFinishes x controls (by simpa [A, List.all_eq_true] using good) zero
      exact ⟨r, 0, root, built, tail, Nat.zero_le _⟩
    · obtain ⟨p, stackMem, tested⟩ := List.any_eq_true.mp next
      obtain ⟨y, pinMem, sub⟩ := List.any_eq_true.mp tested
      obtain ⟨_, fixed, append⟩ := (mem_stackPreds_iff p x).mp stackMem
      obtain ⟨r, k, root, built, before, bound⟩ := ih y sub
      have chain := (stackAppend_iff_appendable p x fixed).mpr append
      rw [← (mem_pinPreds_sound pinMem).2] at chain
      exact ⟨r, k + 1, root, built, .step before chain, Nat.succ_le_succ bound⟩

private theorem solveTail_accepts (le5 : H ≤ 5) {r x : Skeleton (FourConfig H positive)}
    (root : RootFamily r) (built : SpatialMake r) (tail : TailForm r x k) (bound : k ≤ fuel) :
    solveTail x fuel = true := by
  induction tail generalizing fuel with
  | @zero x chain =>
    have made := stackAppend_preserves_spatialMake built chain
    have controls : controllable x = true := four_closure_K rfl x made
    have good : ∀ q, admissible ((List.finRange H).map (fun z => x z q)) = true := spatialMake_implies_A x made
    have accepted : solveZeroPin x = true := by
      apply Bool.and_eq_true_iff.mpr
      refine ⟨(hasMaterial_iff x).mpr (made_nonempty made), ?_⟩
      cases crystal : hasCell x .C
      · simp
      · have feasible := (zeroPin_iff_minimalStart_le5 x le5 good ((hasCell_iff x .C).mp crystal)).mp
          ⟨r, root, built, .zero chain⟩
        simpa using Bool.or_eq_true_iff.mpr feasible
    have checked : ((List.finRange 4).all fun q => admissible ((List.finRange H).map fun z => x z q)) = true :=
      List.all_eq_true.mpr fun q _ => good q
    cases fuel with
    | zero =>
      simp only [solveTail, Bool.and_eq_true]
      exact ⟨⟨controls, checked⟩, accepted⟩
    | succ fuel =>
      simp only [solveTail, Bool.and_eq_true]
      exact ⟨⟨controls, checked⟩, Bool.or_eq_true_iff.mpr (Or.inl accepted)⟩
  | @step y pins x before chain ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have my := tailForm_preserves_spatialMake rfl built before
      have mp : SpatialMake (pin spatial y) := .unary .pin my
        (pin_nonempty_of_K y (four_closure_K rfl y my) (made_nonempty my))
      have mx := stackAppend_preserves_spatialMake mp chain
      have pk := four_closure_K rfl _ mp
      have controls : controllable x = true := four_closure_K rfl x mx
      have good : ∀ q, admissible ((List.finRange H).map (fun z => x z q)) = true := spatialMake_implies_A x mx
      have stackMem := (mem_stackPreds_iff (pin spatial y) x).mpr
        ⟨made_nonempty mp, pk, (stackAppend_iff_appendable _ _ pk).mp chain⟩
      have found : ((stackPreds x).any fun p => (pinPreds p).any fun y => solveTail y fuel) = true :=
        List.any_eq_true.mpr ⟨_, stackMem, List.any_eq_true.mpr ⟨y, mem_pinPreds_complete my rfl, ih (by omega)⟩⟩
      have checked : ((List.finRange 4).all fun q => admissible ((List.finRange H).map fun z => x z q)) = true :=
        List.all_eq_true.mpr fun q _ => good q
      simp only [solveTail, Bool.and_eq_true]
      exact ⟨⟨controls, checked⟩, Bool.or_eq_true_iff.mpr (Or.inr found)⟩

/-- A fast search succeeds exactly when there is a tail within its crystal-height budget. -/
theorem solveFourFast_iff_bounded_tail_le5 (le5 : H ≤ 5) (x : Skeleton (FourConfig H positive)) :
    solveFourFast x = true ↔ ∃ r k, RootFamily r ∧ SpatialMake r ∧ TailForm r x k ∧ k ≤ pinBoundFourFive x := by
  refine ⟨solveTail_certifies le5 x _, ?_⟩
  rintro ⟨_, _, root, built, tail, bound⟩
  exact solveTail_accepts le5 root built tail bound

theorem solveFourFast_sound_le5 (le5 : H ≤ 5) (x : Skeleton (FourConfig H positive))
    (solved : solveFourFast x = true) : SpatialMake x := by
  obtain ⟨_, _, _, built, tail, _⟩ := (solveFourFast_iff_bounded_tail_le5 le5 x).mp solved
  exact tailForm_preserves_spatialMake rfl built tail

private theorem four_short_tail_of_ceiling {x : Skeleton (FourConfig H positive)} (le5 : H ≤ 5)
    (made : SpatialMake x) (p : Nat) (budget : 1 ≤ p) (ceiling : ∀ z q, x z q = .C → z.val ≤ p + 2) :
    ∃ r k, RootFamily r ∧ SpatialMake r ∧ TailForm r x k ∧ k ≤ p := by
  obtain ⟨r, k, root, built, tail, count⟩ := four_tailForm_bound_top rfl x made (p + 2) ceiling
  by_cases small : k ≤ p
  · exact ⟨r, k, root, built, tail, small⟩
  · have more : k = p + 1 := by omega
    rw [more] at tail
    exact four_low_source_reduce_pin le5 budget root built tail ceiling

/-- Every manufacturable four-layer target needs at most one tail pin. -/
theorem four_4l_tail_pin_le_one (x : Skeleton (FourConfig 4 (by decide))) (made : SpatialMake x) :
    ∃ r k, RootFamily r ∧ SpatialMake r ∧ TailForm r x k ∧ k ≤ 1 :=
  four_short_tail_of_ceiling (by decide) made 1 (by decide) (fun z _ _ => Nat.le_of_lt_succ z.isLt)

theorem four_4l_tail_pin_exact :
    (∀ x : Skeleton (FourConfig 4 (by decide)), SpatialMake x →
      ∃ r k, RootFamily r ∧ SpatialMake r ∧ TailForm r x k ∧ k ≤ 1) ∧
    (∃ r, RootFamily r ∧ SpatialMake r ∧ TailForm r witness4l 1) ∧
    ¬ (∃ r, RootFamily r ∧ SpatialMake r ∧ TailForm r witness4l 0) :=
  ⟨four_4l_tail_pin_le_one, witness4l_minimum_one⟩

/-- Every manufacturable five-layer target needs at most two tail pins. -/
theorem four_5l_tail_pin_le_two (x : Skeleton (FourConfig 5 (by decide))) (made : SpatialMake x) :
    ∃ r k, RootFamily r ∧ SpatialMake r ∧ TailForm r x k ∧ k ≤ 2 :=
  four_short_tail_of_ceiling (by decide) made 2 (by decide) (fun z _ _ => Nat.le_of_lt_succ z.isLt)

theorem four_5l_no_top_crystal_le_one (x : Skeleton (FourConfig 5 (by decide)))
    (noTop : ∀ q, x ⟨4, by decide⟩ q ≠ .C) (made : SpatialMake x) :
    ∃ r k, RootFamily r ∧ SpatialMake r ∧ TailForm r x k ∧ k ≤ 1 := by
  apply four_short_tail_of_ceiling (by decide) made 1 (by decide)
  intro z q live
  by_cases high : z.val = 4
  · exact (noTop q ((show z = ⟨4, by decide⟩ from Fin.ext high) ▸ live)).elim
  · have bound : z.val < 5 := z.isLt
    omega

theorem four_5l_tail_pin_exact :
    (∀ x : Skeleton (FourConfig 5 (by decide)), SpatialMake x →
      ∃ r k, RootFamily r ∧ SpatialMake r ∧ TailForm r x k ∧ k ≤ 2) ∧
    (∀ x : Skeleton (FourConfig 5 (by decide)), (∀ q, x ⟨4, by decide⟩ q ≠ .C) → SpatialMake x →
      ∃ r k, RootFamily r ∧ SpatialMake r ∧ TailForm r x k ∧ k ≤ 1) ∧
    (∃ r, RootFamily r ∧ SpatialMake r ∧ TailForm r witness5l 2) ∧
    ∀ k < 2, ¬ (∃ r, RootFamily r ∧ SpatialMake r ∧ TailForm r witness5l k) :=
  ⟨four_5l_tail_pin_le_two, four_5l_no_top_crystal_le_one, witness5l_minimum_two⟩

private theorem mem_crystalRows (x : Skeleton (FourConfig H positive)) (h : Nat) :
    h ∈ crystalRows x ↔ ∃ z q, z.val = h ∧ x z q = .C := by
  constructor
  · intro member
    obtain ⟨z, hz, eq⟩ := List.mem_map.mp member
    obtain ⟨q, _, material⟩ := List.any_eq_true.mp (List.mem_filter.mp hz).2
    exact ⟨z, q, eq, beq_iff_eq.mp material⟩
  · rintro ⟨z, q, rfl, material⟩
    exact List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨by simp, List.any_eq_true.mpr ⟨q, by simp,
      beq_iff_eq.mpr material⟩⟩, rfl⟩

private theorem solveFourFast_complete_small (x : Skeleton (FourConfig H positive)) (height : H = 4 ∨ H = 5)
    (made : SpatialMake x)
    (limited : ∃ r k, RootFamily r ∧ SpatialMake r ∧ TailForm r x k ∧ k ≤ (if (crystalRows x).contains 4 then 2 else 1)) :
    solveFourFast x = true := by
  let rows := crystalRows x
  let high := rows.max?.getD 0
  let hard := if rows.contains 4 then 2 else 1
  have le5 : H ≤ 5 := by omega
  have ceiling (z : Fin H) (q : Fin 4) (hit : x z q = .C) : z.val ≤ high :=
    List.le_max?_getD_of_mem ((mem_crystalRows x _).mpr ⟨z, q, rfl, hit⟩)
  obtain ⟨r, k, root, built, tail, bound⟩ :
      ∃ r k, RootFamily r ∧ SpatialMake r ∧ TailForm r x k ∧ k ≤ high - 1 ∧ k ≤ hard := by
    rcases Nat.le_total (high - 1) hard with tight | loose
    · obtain ⟨r,k,root,built,tail,low⟩ := four_tailForm_bound_top rfl x made high ceiling
      exact ⟨r,k,root,built,tail,low,Nat.le_trans low tight⟩
    · obtain ⟨r,k,root,built,tail,low⟩ := limited
      exact ⟨r,k,root,built,tail,Nat.le_trans low loose,low⟩
  have bottom : k ≤ rows.min?.getD 0 := by
    cases found : rows.min? with
    | none =>
      have empty := List.min?_eq_none_iff.mp found
      have zero : high = 0 := by simp [high, empty]
      simpa [zero] using bound.1
    | some row =>
      obtain ⟨z,q,eq,crystal⟩ := (mem_crystalRows x row).mp (List.min?_mem found)
      exact eq ▸ tailForm_pin_le_crystal tail z q crystal
  have enough : k ≤ pinBoundFourFive x := by
    unfold pinBoundFourFive
    rw [ite_eq_left height]
    exact Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨bottom, bound.1⟩, bound.2⟩
  exact (solveFourFast_iff_bounded_tail_le5 le5 x).mpr ⟨r,k,root,built,tail,enough⟩

theorem solveFourFast_iff_spatialMake_4l (x : Skeleton (FourConfig 4 (by decide))) :
    solveFourFast x = true ↔ SpatialMake x := by
  refine ⟨solveFourFast_sound_le5 (by decide) x, ?_⟩
  intro made
  apply solveFourFast_complete_small x (Or.inl rfl) made
  obtain ⟨r,k,root,built,tail,bound⟩ := four_4l_tail_pin_le_one x made
  exact ⟨r,k,root,built,tail,Nat.le_trans bound (by split <;> decide)⟩

theorem solveFourFast_iff_spatialMake_5l (x : Skeleton (FourConfig 5 (by decide))) :
    solveFourFast x = true ↔ SpatialMake x := by
  refine ⟨solveFourFast_sound_le5 (by decide) x, ?_⟩
  intro made
  apply solveFourFast_complete_small x (Or.inr rfl) made
  by_cases high : 4 ∈ crystalRows x
  · simpa [high] using four_5l_tail_pin_le_two x made
  · have noTop (q : Fin 4) (crystal : x ⟨4, by decide⟩ q = .C) : False := by
      exact high ((mem_crystalRows x 4).mpr ⟨⟨4, by decide⟩,q,rfl,crystal⟩)
    simpa [high] using four_5l_no_top_crystal_le_one x noTop made

end TMAM
