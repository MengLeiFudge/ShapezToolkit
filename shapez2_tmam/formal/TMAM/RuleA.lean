import TMAM.Support

namespace TMAM

private structure ColumnScan where
  pinPrefix : Bool := true
  outsidePin : Bool := false
  previous : Role := .empty
  nearest : Role := .empty
  lastCrystal : Bool := false
  afterCrystalOccupied : Bool := false
  ordinarySinceCrystal : Nat := 0
  gap : Bool := false
  atGround : Bool := true

private def advanceColumn (state : ColumnScan) (cell : Role) : ColumnScan :=
  let next : ColumnScan := { state with
    previous := cell
    nearest := if cell == .empty then state.nearest else cell
    afterCrystalOccupied := if state.previous == .C then cell != .empty else state.afterCrystalOccupied
    atGround := false }
  match cell with
  | .empty => { next with pinPrefix := false, gap := true }
  | .N => { next with pinPrefix := false, ordinarySinceCrystal := state.ordinarySinceCrystal + 1 }
  | .P => { next with outsidePin := state.outsidePin || !state.pinPrefix }
  | .C => { next with pinPrefix := false, lastCrystal := true, ordinarySinceCrystal := 0, gap := false }

private def acceptsColumn (state : ColumnScan) (cell : Role) : Bool :=
  match cell with
  | .empty | .N => true
  | .P => state.atGround || state.previous != .empty
  | .C =>
    !state.outsidePin && (state.atGround || state.previous != .empty || state.nearest == .N) &&
      (!state.lastCrystal || !state.gap || (state.ordinarySinceCrystal ≥ 2 && state.afterCrystalOccupied))

private def scanColumn (state : ColumnScan) (column : List Role) : Bool :=
  match column with
  | [] => true
  | cell :: rest => acceptsColumn state cell && scanColumn (advanceColumn state cell) rest

def admissible (column : List Role) : Bool := scanColumn {} column

def A (x : Skeleton c) : Prop :=
  ∀ q, admissible ((List.finRange c.H).map fun z => x z q) = true

theorem unsupported_pin : admissible [.empty, .P] = false := by decide +kernel

theorem crystal_pin_crystal : admissible [.C, .P, .C] = false := by decide +kernel

theorem crystal_over_empty_column : admissible [.empty, .C] = false := by decide +kernel

theorem gapped_crystals : admissible [.C, .empty, .N, .C] = false := by decide +kernel

def fourByThree : Config := ⟨4, 3, by decide, by decide⟩

def cpc : Skeleton fourByThree := fun z q =>
  if q.val == 0 then (if z.val == 1 then .P else .C) else .empty

theorem cpc_grounded : G cpc := by
  unfold G
  decide +kernel

theorem cpc_not_A : ¬ A cpc := by
  intro good
  have column := good ⟨0, by decide⟩
  change admissible [.C, .P, .C] = true at column
  rw [crystal_pin_crystal] at column
  contradiction

/-- A pin below a crystal must belong to a consecutive pin prefix from the ground. -/
def PinPrefix (raw : Raw n Role) (cap : Nat) : Prop :=
  ∀ z < cap, ∀ q : Fin n, raw ⟨z, q⟩ = .C →
    ∀ y < z, raw ⟨y, q⟩ = .P → ∀ t ≤ y, raw ⟨t, q⟩ = .P

def Q (x : Skeleton c) : Prop := PinPrefix (Grid.raw .empty x) c.H

theorem ground_pins_fixed (raw : Raw n Role) (height : Nat) (q : Fin n) (z : Nat)
    (inside : z < height) (pins : ∀ t ≤ z, raw ⟨t, q⟩ = .P) :
    (⟨z, q⟩ : Site n) ∈ (stationaryGroups (adhesionGroups raw height)).flatten := by
  let groups := adhesionGroups raw height
  induction z with
  | zero =>
    have atPin : raw ⟨0, q⟩ = .P := pins 0 (Nat.le_refl _)
    have live : (⟨0, q⟩ : Site n) ∈ occupied raw height := (occupied_iff _ _ _).mpr ⟨inside, by simp [atPin]⟩
    obtain ⟨g, hg, hp⟩ := adhesionGroups_cover _ _ live
    exact List.mem_flatten.mpr ⟨g, stationaryGroups_ground groups hg (List.any_eq_true.mpr ⟨_, hp, rfl⟩), hp⟩
  | succ z previous =>
    have atPin : raw ⟨z + 1, q⟩ = .P := pins _ (Nat.le_refl _)
    have live : (⟨z + 1, q⟩ : Site n) ∈ occupied raw height := (occupied_iff _ _ _).mpr ⟨inside, by simp [atPin]⟩
    obtain ⟨g, hg, hp⟩ := adhesionGroups_cover _ _ live
    obtain ⟨h, hh, hq⟩ := List.mem_flatten.mp (previous (by omega) (fun t le => pins t (by omega)))
    have apart : g ≠ h := by
      intro same
      have eq := pin_connectedIn_eq raw _ atPin (adhesionGroups_connectedIn raw height hg hp (same.symm ▸ hq))
      have level := congrArg Site.z eq
      simp at level
    refine List.mem_flatten.mpr ⟨g, stationaryGroups_greatest groups (g :: stationaryGroups groups) ?_ ?_ _ (by simp), hp⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | fixed
      · exact hg
      · exact stationaryGroups_subset groups fixed
    · intro a ha
      rcases List.mem_cons.mp ha with same | fixed
      · subst a
        exact Or.inr ⟨h, List.mem_cons_of_mem _ hh, apart, List.any_eq_true.mpr
          ⟨_, hp, List.any_eq_true.mpr ⟨_, hq, by simp⟩⟩⟩
      · rcases stationaryGroups_supported groups fixed with ground | ⟨b, hb, different, edge⟩
        · exact Or.inl ground
        · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, different, edge⟩

theorem collapse_preserves_Q (c : Config) (raw : Raw c.n Role) (height : Nat) (cap : c.H ≤ height)
    (before : PinPrefix raw c.H) : Q (collapse c .empty id raw height) := by
  let after := Grid.raw Role.empty (collapse c .empty id raw height)
  intro z hz q isCrystal y hy isPin t ht
  have sourceAt (k : Nat) (hk : k < c.H) (h : after ⟨k, q⟩ ≠ .empty) :
      ∃ s, ((⟨k, q⟩ : Site c.n), s) ∈ settlement raw height [] :=
    collapse_has_origin c raw height ((occupied_iff _ _ _).mpr ⟨hk, h⟩)
  have yBound : y < c.H := by omega
  change after ⟨z, q⟩ = .C at isCrystal
  change after ⟨y, q⟩ = .P at isPin
  obtain ⟨a, aOrigin⟩ := sourceAt z hz (by simp [isCrystal])
  obtain ⟨b, bOrigin⟩ := sourceAt y yBound (by simp [isPin])
  have aValue := (collapse_read_origin c raw height aOrigin hz).2
  have bValue := (collapse_read_origin c raw height bOrigin yBound).2
  have aCrystal : raw a = .C := aValue.symm.trans isCrystal
  have bPin : raw b = .P := bValue.symm.trans isPin
  have same := settlement_crystal_fixed raw height [] aOrigin aCrystal
  subst a
  have col : b.q = q := (settlement_column raw height [] bOrigin).symm
  have bBelow : b.z < z := by
    rcases Nat.lt_trichotomy b.z z with below | equal | greater
    · exact below
    · have eq : b = (⟨z, q⟩ : Site c.n) := by
        cases b
        exact (congrArg (fun k => Site.mk k _) equal).trans (congrArg (Site.mk _) col)
      rw [eq, aCrystal] at bPin
      contradiction
    · have impossible := settlement_ordered raw height [] _ aOrigin _ bOrigin col.symm greater
      change z < y at impossible
      omega
  have rawBelongs : raw ⟨b.z, q⟩ = .P := by
    have eq : b = (⟨b.z, q⟩ : Site c.n) := by cases b; exact congrArg (Site.mk _) col
    exact eq ▸ bPin
  have bPins := before z hz q aCrystal b.z bBelow rawBelongs
  have heightB : y ≤ b.z := settlement_nonascending raw height [] bOrigin
  have pins : ∀ s ≤ t, raw ⟨s, q⟩ = .P := fun s hs => bPins s (by omega)
  have tBound : t < c.H := by omega
  obtain ⟨g, hg, hp⟩ := List.mem_flatten.mp (ground_pins_fixed raw height q t (by omega) pins)
  have reads := (collapse_read_origin c raw height (settlement_keeps_fixed raw height [] hg hp) tBound).2
  exact reads.trans (pins t (Nat.le_refl _))

theorem cut_preserves_Q (x : Skeleton c) (before : Q x) (side : Side) : Q (cut spatial x side) := by
  let raw := Grid.raw Role.empty x
  let fusion := fusionGroups raw c.H
  let kept : Raw c.n Role := fun p => if side.keeps p.q then raw p else .empty
  let live := removeBroken kept fusion
  have cooked : cut spatial x side = collapse c .empty id live c.H := collapse_spatial_prepared c kept c.H fusion
  rw [cooked]
  apply collapse_preserves_Q c live c.H (Nat.le_refl _)
  intro z hz q crystal y hy pin t ht
  have source : kept ⟨z, q⟩ = .C := by
    rcases removeBroken_eq_or_empty kept fusion ⟨z, q⟩ with same | gone
    · exact same.symm.trans crystal
    · exact False.elim (Role.noConfusion (gone.symm.trans crystal))
  have retained : side.keeps q = true := by
    cases h : side.keeps q with
    | false => simp [kept, h] at source
    | true => rfl
  have c0 : raw ⟨z, q⟩ = .C := by simpa [kept, retained] using source
  have p0 : raw ⟨y, q⟩ = .P := by
    rcases removeBroken_eq_or_empty kept fusion ⟨y, q⟩ with same | gone
    · simpa [kept, retained] using same.symm.trans pin
    · exact False.elim (Role.noConfusion (gone.symm.trans pin))
  have ground : raw ⟨t, q⟩ = .P := before z hz q c0 y hy p0 t ht
  have unaffected := removeBroken_eq_of_not_member kept fusion ⟨t, q⟩ (fun g hg includes =>
    Role.noConfusion (ground.symm.trans (fusionGroups_sites_crystal raw c.H hg includes)))
  exact unaffected.trans (by simp [kept, retained, ground])

theorem stack_preserves_Q (x y : Skeleton c) (before : Q x) : Q (stack spatial x y) := by
  apply collapse_preserves_Q c (stackInput spatial x y) (2 * c.H + 1) (by omega)
  intro z hz q crystal p hp pin t ht
  have atLower (k : Nat) (hk : k < c.H) : stackInput spatial x y ⟨k, q⟩ = Grid.raw .empty x ⟨k, q⟩ := by
    have hr : k < c.H + 1 := by omega
    simp [stackInput, spatial, hr]
  rw [atLower z hz] at crystal
  rw [atLower p (by omega)] at pin
  rw [atLower t (by omega)]
  exact before z hz q crystal p hp pin t ht

theorem pinInput_preserves_pinPrefix (x : Skeleton c) (before : Q x) :
    PinPrefix (pinInput spatial x) c.H := by
  let raw := Grid.raw Role.empty x
  let feed := pinInput spatial x
  let broken := pinBroken c raw
  have base (q : Fin c.n) : feed ⟨0, q⟩ = if raw ⟨0, q⟩ != .empty then .P else .empty := rfl
  have shifted (z : Nat) (q : Fin c.n) : feed ⟨z + 1, q⟩ =
      if z < c.H - 1 && !broken.any (·.contains ⟨z, q⟩) then raw ⟨z, q⟩ else .empty := rfl
  have kept (z : Nat) (q : Fin c.n) (present : feed ⟨z + 1, q⟩ ≠ .empty) :
      feed ⟨z + 1, q⟩ = raw ⟨z, q⟩ := by
    rw [shifted] at present ⊢
    split at present
    · rename_i nonempty
      rw [ite_eq_left nonempty]
    · contradiction
  have noPinDeleted (z : Nat) (q : Fin c.n) (pin : raw ⟨z, q⟩ = .P) :
      (broken.any (·.contains ⟨z, q⟩)) = false := by
    cases found : broken.any (·.contains ⟨z, q⟩) with
    | false => rfl
    | true =>
      obtain ⟨g, hg, includes⟩ := List.any_eq_true.mp found
      have fused := (List.mem_filter.mp hg).1
      have crystal := fusionGroups_sites_crystal raw c.H fused (by simpa using includes)
      exact False.elim (Role.noConfusion (pin.symm.trans crystal))
  intro z hz q crystal y hy pin t ht
  change feed ⟨z, q⟩ = .C at crystal
  change feed ⟨y, q⟩ = .P at pin
  change feed ⟨t, q⟩ = .P
  cases z with
  | zero => rw [base] at crystal; split at crystal <;> contradiction
  | succ z =>
    have oldCrystal : raw ⟨z, q⟩ = .C := (kept z q (by simp [crystal])).symm.trans crystal
    cases y with
    | zero =>
      have t0 : t = 0 := by omega
      simpa [t0] using pin
    | succ y =>
      have oldPin : raw ⟨y, q⟩ = .P := (kept y q (by simp [pin])).symm.trans pin
      have ground := before z (by omega) q oldCrystal y (by omega) oldPin
      cases t with
      | zero =>
        rw [base]
        have bottom : raw ⟨0, q⟩ = .P := ground 0 (Nat.zero_le _)
        simp [bottom]
      | succ t =>
        have material : raw ⟨t, q⟩ = .P := ground t (by omega)
        have within : t < c.H - 1 := by omega
        rw [shifted t q, noPinDeleted t q material]
        simp [within, material]

theorem pin_preserves_Q (x : Skeleton c) (before : Q x) : Q (pin spatial x) :=
  collapse_preserves_Q c (pinInput spatial x) c.H (Nat.le_refl _) (pinInput_preserves_pinPrefix x before)

theorem crystallize_spatial_no_pin (x : Skeleton c) (color : Color) (z : Fin c.H) (q : Fin c.n) :
    crystallize spatial color x z q ≠ .P := by
  intro remains
  by_cases pin : x z q = .P
  · let raw := Grid.raw Role.empty x
    have present : (⟨z.val, q⟩ : Site c.n) ∈ occupied raw c.H :=
      (occupied_iff _ _ _).mpr ⟨z.isLt, by simp [raw, Grid.raw, z.isLt, pin]⟩
    have top : ((occupied raw c.H).any (fun p => z.val ≤ p.z)) = true :=
      List.any_eq_true.mpr ⟨⟨z.val, q⟩, present, by simp⟩
    change (if (occupied raw c.H).any (fun p => z.val ≤ p.z) && (x z q == .empty || x z q == .P)
      then .C else x z q) = .P at remains
    rw [top, pin] at remains
    contradiction
  · change (if ((occupied (Grid.raw .empty x) c.H).any (fun p => z.val ≤ p.z)) &&
      (x z q == .empty || x z q == .P) then .C else x z q) = .P at remains
    split at remains
    · contradiction
    · exact pin remains

theorem spatialMake_Q (x : Skeleton c) (made : SpatialMake x) : Q x := by
  induction made with
  | @base x base =>
    intro z hz q crystal
    have value : x ⟨z, hz⟩ q = .C := by simpa [Grid.raw, hz] using crystal
    rcases base.2 ⟨z, hz⟩ q with gone | ordinary
    · exact False.elim (Role.noConfusion (value.symm.trans gone))
    · exact False.elim (Role.noConfusion (value.symm.trans ordinary.2))
  | @unary x op _ _ ih =>
    cases op with
    | paint _ => exact ih
    | rotate turns =>
      intro z hz q crystal y hy pin t ht
      simp only [Unary.apply] at crystal pin ⊢
      have atRotate (j : Nat) : Grid.raw .empty (rotate x turns) ⟨j, q⟩ =
          Grid.raw .empty x ⟨j, unturnCol q turns⟩ := by simp [Grid.raw, rotate, unturnCol]
      rw [atRotate] at crystal pin ⊢
      exact ih z hz _ crystal y hy pin t ht
    | cut side => exact cut_preserves_Q x ih side
    | pin => exact pin_preserves_Q x ih
    | crystallize color =>
      intro z hz q crystal y hy pin
      have yBound : y < c.H := by omega
      have live : crystallize spatial color x ⟨y, yBound⟩ q = .P := by simpa [Grid.raw, yBound, Unary.apply] using pin
      exact False.elim (crystallize_spatial_no_pin x color _ q live)
  | @binary x y op _ _ _ ihX ihY =>
    cases op with
    | stack => exact stack_preserves_Q x y ihX
    | swap side =>
      have combine {a b : Skeleton c} (qa : Q a) (qb : Q b) : Q (mergeHalves a b) := by
        intro z hz q crystal p hp pin t ht
        cases keep : Side.front.keeps q with
        | true =>
          have same (j : Nat) : Grid.raw .empty (mergeHalves a b) ⟨j, q⟩ = Grid.raw .empty a ⟨j, q⟩ := by
            simp [Grid.raw, mergeHalves, keep]
          rw [same] at crystal pin ⊢
          exact qa z hz q crystal p hp pin t ht
        | false =>
          have same (j : Nat) : Grid.raw .empty (mergeHalves a b) ⟨j, q⟩ = Grid.raw .empty b ⟨j, q⟩ := by
            simp [Grid.raw, mergeHalves, keep]
          rw [same] at crystal pin ⊢
          exact qb z hz q crystal p hp pin t ht
      cases side with
      | front => exact combine (cut_preserves_Q x ihX .front) (cut_preserves_Q y ihY .back)
      | back => exact combine (cut_preserves_Q y ihY .front) (cut_preserves_Q x ihX .back)

theorem make_Q (x : Shape c) (made : Make x) : Q (erase x) :=
  spatialMake_Q _ (make_erase x made)

theorem cpc_not_make : ¬ SpatialMake cpc := by
  intro made
  have ground := spatialMake_Q cpc made 2 (by decide) ⟨0, by decide⟩ (by decide +kernel)
    1 (by decide) (by decide +kernel) 0 (by decide)
  cases ground

theorem supportedPins_iff (raw : Raw n Role) (height : Nat) : supportedPins raw height = true ↔
    ∀ z < height, ∀ q : Fin n, raw ⟨z + 1, q⟩ = .P → z + 1 < height → raw ⟨z, q⟩ ≠ .empty := by
  constructor
  · intro supported z _ q pin hz
    have present : (⟨z + 1, q⟩ : Site n) ∈ occupied raw height := (occupied_iff _ _ _).mpr ⟨hz, by simp [pin]⟩
    have value := List.all_eq_true.mp supported _ present
    change (raw ⟨z + 1, q⟩ != .P || z + 1 == 0 || raw ⟨z + 1 - 1, q⟩ != .empty) = true at value
    simpa [pin] using value
  · intro condition
    apply List.all_eq_true.mpr
    intro p present
    obtain ⟨z, q⟩ := p
    cases z with
    | zero => simp
    | succ z =>
      change (raw ⟨z + 1, q⟩ != .P || z + 1 == 0 || raw ⟨z + 1 - 1, q⟩ != .empty) = true
      by_cases pin : raw ⟨z + 1, q⟩ = .P
      · have within := ((occupied_iff _ _ _).mp present).1
        have live := condition z (by change z + 1 < height at within; omega) q pin within
        simp [pin, live]
      · simp [pin]

theorem cut_supports_pins (x : Skeleton c) (side : Side) :
    supportedPins (Grid.raw .empty (cut spatial x side)) c.H = true := by
  let raw := Grid.raw Role.empty x
  let kept : Raw c.n Role := fun p => if side.keeps p.q then raw p else .empty
  have settled : cut spatial x side = collapse c .empty id kept c.H (fusionGroups raw c.H) := rfl
  rw [settled, collapse_spatial_prepared]
  exact collapse_supported_pins c _ _

theorem spatialMake_supportedPins (x : Skeleton c) (made : SpatialMake x) :
    supportedPins (Grid.raw .empty x) c.H = true := by
  induction made with
  | @base grid base =>
    apply (supportedPins_iff _ _).mpr
    intro z _ q pin within
    have value : grid ⟨z + 1, within⟩ q = .P := by simpa [Grid.raw, within] using pin
    rcases base.2 ⟨z + 1, within⟩ q with gone | solid
    · exact False.elim (Role.noConfusion (value.symm.trans gone))
    · exact False.elim (Role.noConfusion (value.symm.trans solid.2))
  | @unary grid op _ _ ih =>
    cases op with
    | cut side => exact cut_supports_pins grid side
    | pin => exact collapse_supported_pins c (pinInput spatial grid) c.H
    | paint _ => exact ih
    | rotate turns =>
      apply (supportedPins_iff _ _).mpr
      intro z hz q pin within
      simp only [Unary.apply] at pin ⊢
      have same (k : Nat) : Grid.raw .empty (rotate grid turns) ⟨k, q⟩ =
          Grid.raw .empty grid ⟨k, unturnCol q turns⟩ := by simp [Grid.raw, rotate, unturnCol]
      rw [same] at pin ⊢
      exact (supportedPins_iff _ _).mp ih z hz _ pin within
    | crystallize color =>
      apply (supportedPins_iff _ _).mpr
      intro z _ q pin within
      have value : crystallize spatial color grid ⟨z + 1, within⟩ q = .P := by
        simpa [Grid.raw, within, Unary.apply] using pin
      exact False.elim (crystallize_spatial_no_pin grid color _ q value)
  | @binary a b op _ _ _ _ _ =>
    cases op with
    | stack => exact collapse_supported_pins c (stackInput spatial a b) (2 * c.H + 1)
    | swap outlet =>
      have combine (a b : Skeleton c) :
          supportedPins (Grid.raw .empty (mergeHalves (cut spatial a .front) (cut spatial b .back))) c.H = true := by
        apply (supportedPins_iff _ _).mpr
        intro z hz q pin within
        cases keep : Side.front.keeps q with
        | true =>
          have same (k : Nat) : Grid.raw .empty (mergeHalves (cut spatial a .front) (cut spatial b .back)) ⟨k, q⟩ =
              Grid.raw .empty (cut spatial a .front) ⟨k, q⟩ := by simp [Grid.raw, mergeHalves, keep]
          rw [same] at pin ⊢
          exact (supportedPins_iff _ _).mp (cut_supports_pins a .front) z hz q pin within
        | false =>
          have same (k : Nat) : Grid.raw .empty (mergeHalves (cut spatial a .front) (cut spatial b .back)) ⟨k, q⟩ =
              Grid.raw .empty (cut spatial b .back) ⟨k, q⟩ := by simp [Grid.raw, mergeHalves, keep]
          rw [same] at pin ⊢
          exact (supportedPins_iff _ _).mp (cut_supports_pins b .back) z hz q pin within
      cases outlet with
      | front => exact combine a b
      | back => exact combine b a

/-- A non-ground crystal has an adjacent crystal, a complete pin prefix, or a nearest ordinary cell below. -/
def CrystalFoot (raw : Raw n Role) (cap : Nat) : Prop :=
  ∀ z < cap, ∀ q : Fin n, raw ⟨z, q⟩ = .C → 0 < z →
    raw ⟨z - 1, q⟩ = .C ∨ (∀ t < z, raw ⟨t, q⟩ = .P) ∨
      ∃ t < z, raw ⟨t, q⟩ = .N ∧ ∀ s, t < s → s < z → raw ⟨s, q⟩ = .empty

theorem collapse_preserves_crystalFoot (c : Config) (raw : Raw c.n Role) (height : Nat)
    (cap : c.H ≤ height) (before : CrystalFoot raw c.H) :
    CrystalFoot (Grid.raw .empty (collapse c .empty id raw height)) c.H := by
  let after := Grid.raw Role.empty (collapse c .empty id raw height)
  intro z hz q crystal positive
  change after ⟨z, q⟩ = .C at crystal
  have live : (⟨z, q⟩ : Site c.n) ∈ occupied after c.H :=
    (occupied_iff _ _ _).mpr ⟨hz, by simp [crystal]⟩
  obtain ⟨source, fromC⟩ := collapse_has_origin c raw height live
  have crystalSrc := ((collapse_read_origin c raw height fromC hz).2).symm.trans crystal
  have same := settlement_crystal_fixed raw height [] fromC crystalSrc
  subst source
  rcases before z hz q crystalSrc positive with near | pins | ⟨t, ht, ordinary, gap⟩
  · apply Or.inl
    let p : Site c.n := ⟨z - 1, q⟩
    have within : p.z < c.H := by dsimp [p]; omega
    obtain ⟨g, hg, hp⟩ := settlement_crystal_group_fixed raw height fromC crystalSrc
    have live : p ∈ occupied raw height := (occupied_iff _ _ _).mpr ⟨by omega, by simp [p, near]⟩
    have up : p.z + 1 = z := by dsimp [p]; omega
    have link : connected raw p ⟨z, q⟩ = true := by simp [connected, p, near, crystalSrc, up]
    have original := stationaryGroups_subset (adhesionGroups raw height) hg
    have active := adhesionGroups_occupied raw height original hp
    have inG := adhesionGroups_closed raw height original hp (.step live link (.seed active (by simp)))
    exact (collapse_read_origin c raw height (settlement_keeps_fixed _ _ [] hg inG) within).2.trans near
  · apply Or.inr; apply Or.inl
    intro t ht
    have within : t < c.H := by omega
    obtain ⟨g, hg, hp⟩ := List.mem_flatten.mp (ground_pins_fixed raw height q t (by omega) (fun s hs => pins s (by omega)))
    exact (collapse_read_origin c raw height (settlement_keeps_fixed _ _ [] hg hp) within).2.trans (pins t ht)
  · apply Or.inr; apply Or.inr
    let p : Site c.n := ⟨t, q⟩
    have live : p ∈ occupied raw height := (occupied_iff _ _ _).mpr ⟨by dsimp [p]; omega, by simp [p, ordinary]⟩
    obtain ⟨d, placed⟩ := settlement_noncrystal_origin raw height [] live (by simp [p, ordinary]) (by simp)
    have down : d.z ≤ t := settlement_nonascending raw height [] placed
    have col : d.q = q := settlement_column raw height [] placed
    have within : d.z < c.H := by omega
    have dRole := (collapse_read_origin c raw height placed within).2.trans ordinary
    have dEq : (⟨d.z, q⟩ : Site c.n) = d := by cases d; exact congrArg (Site.mk _) col.symm
    refine ⟨d.z, by omega, dEq.symm ▸ dRole, ?_⟩
    intro s higher lower
    by_cases occupied : after ⟨s, q⟩ = .empty
    · exact occupied
    have bounded : s < c.H := by omega
    obtain ⟨old, source⟩ := collapse_has_origin c raw height ((occupied_iff _ _ _).mpr ⟨bounded, occupied⟩)
    have pBelow : t < old.z := settlement_reflects_column_order raw height [] placed source col higher
    have pAbove : old.z < z := settlement_reflects_column_order raw height [] source fromC rfl lower
    have oldCol : old.q = q := (settlement_column raw height [] source).symm
    have role : raw old = .empty := by
      have eq : old = (⟨old.z, q⟩ : Site c.n) := by cases old; exact congrArg (Site.mk _) oldCol
      exact eq.symm ▸ gap old.z pBelow pAbove
    exact False.elim (occupied ((collapse_read_origin c raw height source bounded).2.trans role))

theorem cut_preserves_crystalFoot (x : Skeleton c) (side : Side)
    (before : CrystalFoot (Grid.raw .empty x) c.H) : CrystalFoot (Grid.raw .empty (cut spatial x side)) c.H := by
  let raw := Grid.raw Role.empty x
  let fusion := fusionGroups raw c.H
  let kept : Raw c.n Role := fun p => if side.keeps p.q then raw p else .empty
  let live := removeBroken kept fusion
  have operation : cut spatial x side = collapse c .empty id live c.H := collapse_spatial_prepared c kept c.H fusion
  rw [operation]
  apply collapse_preserves_crystalFoot c live c.H (Nat.le_refl _)
  intro z hz q crystal pos
  change live ⟨z, q⟩ = .C at crystal
  have crystalKept : kept ⟨z, q⟩ = .C := by
    have nonempty : removeBroken kept fusion ⟨z, q⟩ ≠ .empty := by
      change live ⟨z, q⟩ ≠ .empty
      simp [crystal]
    exact ((removeBroken_eq_or_empty kept fusion ⟨z, q⟩).resolve_right nonempty).symm.trans crystal
  have retained : side.keeps q = true := by
    cases h : side.keeps q with
    | false => simp [kept, h] at crystalKept
    | true => rfl
  have top : raw ⟨z, q⟩ = .C := by simpa [kept, retained] using crystalKept
  have unchanged (t : Nat) (notCrystal : raw ⟨t, q⟩ ≠ .C) : live ⟨t, q⟩ = raw ⟨t, q⟩ := by
    have intact := removeBroken_eq_of_not_member kept fusion ⟨t, q⟩ (fun g hg hp =>
      notCrystal (fusionGroups_sites_crystal raw c.H hg hp))
    exact intact.trans (by simp [kept, retained])
  change CrystalFoot raw c.H at before
  rcases before z hz q top pos with near | pins | ⟨t, ht, ordinary, gap⟩
  · apply Or.inl
    have step : z - 1 + 1 = z := by omega
    have bond : fused raw ⟨z, q⟩ ⟨z - 1, q⟩ = true := by simp [fused, connected, near, top, step]
    unfold live removeBroken
    split
    · rename_i erased
      obtain ⟨g, hg, includes⟩ := List.any_eq_true.mp erased
      have common := fusionGroups_closed_at_edge raw c.H (List.mem_filter.mp hg).1
        (by simpa using includes) hz bond
      have removesTop : live ⟨z, q⟩ = .empty := by
        unfold live removeBroken
        rw [ite_eq_left (List.any_eq_true.mpr ⟨g, hg, by simpa using common⟩)]
      exact False.elim (Role.noConfusion (removesTop.symm.trans crystal))
    · simpa [kept, retained] using near
  · exact Or.inr (Or.inl (fun t ht => (unchanged t (by simp [pins t ht])).trans (pins t ht)))
  · exact Or.inr (Or.inr ⟨t, ht, (unchanged t (by simp [ordinary])).trans ordinary,
      fun p tp pz => (unchanged p (by simp [gap p tp pz])).trans (gap p tp pz)⟩)

theorem stack_preserves_crystalFoot (x y : Skeleton c)
    (before : CrystalFoot (Grid.raw .empty x) c.H) :
    CrystalFoot (Grid.raw .empty (stack spatial x y)) c.H := by
  apply collapse_preserves_crystalFoot c (stackInput spatial x y) (2 * c.H + 1) (by omega)
  intro z hz q crystal positive
  have lower (t : Nat) (ht : t < c.H) :
      stackInput spatial x y ⟨t, q⟩ = Grid.raw .empty x ⟨t, q⟩ := by
    have within : t < c.H + 1 := by omega
    simp [stackInput, spatial, within]
  rw [lower z hz] at crystal
  rcases before z hz q crystal positive with near | pins | ⟨t, ht, ordinary, gap⟩
  · exact Or.inl ((lower _ (by omega)).trans near)
  · exact Or.inr (Or.inl fun t ht => (lower t (by omega)).trans (pins t ht))
  · exact Or.inr (Or.inr ⟨t, ht, (lower _ (by omega)).trans ordinary,
      fun s ts sz => (lower _ (by omega)).trans (gap s ts sz)⟩)

theorem pin_preserves_crystalFoot (x : Skeleton c) (before : CrystalFoot (Grid.raw .empty x) c.H) :
    CrystalFoot (Grid.raw .empty (pin spatial x)) c.H := by
  let raw := Grid.raw Role.empty x
  let feed := pinInput spatial x
  let broken := pinBroken c raw
  apply collapse_preserves_crystalFoot c feed c.H (Nat.le_refl _)
  change CrystalFoot raw c.H at before
  intro z hz q crystal positive
  have base : feed ⟨0, q⟩ = if raw ⟨0, q⟩ != .empty then .P else .empty := rfl
  have shifted (t : Nat) : feed ⟨t + 1, q⟩ =
      if t < c.H - 1 && !broken.any (·.contains ⟨t, q⟩) then raw ⟨t, q⟩ else .empty := rfl
  have intact (t : Nat) (notC : raw ⟨t, q⟩ ≠ .C) :
      (broken.any (·.contains ⟨t, q⟩)) = false := by
    cases found : broken.any (·.contains ⟨t, q⟩) with
    | false => rfl
    | true =>
      obtain ⟨g, hg, member⟩ := List.any_eq_true.mp found
      exact False.elim (notC (fusionGroups_sites_crystal raw c.H (List.mem_filter.mp hg).1
        (by simpa using member)))
  have shiftedNonC (t : Nat) (within : t < c.H - 1) (notC : raw ⟨t, q⟩ ≠ .C) :
      feed ⟨t + 1, q⟩ = raw ⟨t, q⟩ := by
    rw [shifted, intact t notC]
    simp [within]
  cases z with
  | zero => omega
  | succ z =>
    rw [shifted] at crystal
    have kept : (broken.any (·.contains ⟨z, q⟩)) = false := by
      cases found : broken.any (·.contains ⟨z, q⟩) with
      | false => rfl
      | true => rw [found] at crystal; simp at crystal
    rw [kept] at crystal
    have oldC : raw ⟨z, q⟩ = .C := by simpa [show z < c.H - 1 by omega] using crystal
    cases z with
    | zero =>
      refine Or.inr (Or.inl fun t ht => ?_)
      obtain rfl : t = 0 := by omega
      simp [base, oldC]
    | succ z =>
      rcases before (z + 1) (by omega) q oldC (by omega) with near | pins | ⟨t, ht, ordinary, gap⟩
      · apply Or.inl
        change raw ⟨z, q⟩ = .C at near
        have bond : fused raw ⟨z + 1, q⟩ ⟨z, q⟩ = true := by simp [fused, connected, oldC, near]
        have survives : (broken.any (·.contains ⟨z, q⟩)) = false := by
          cases found : broken.any (·.contains ⟨z, q⟩) with
          | false => rfl
          | true =>
            obtain ⟨g, hg, member⟩ := List.any_eq_true.mp found
            have together := fusionGroups_closed_at_edge raw c.H (List.mem_filter.mp hg).1
              (by simpa using member) (by change z + 1 < c.H; omega) bond
            have erased : (broken.any (·.contains ⟨z + 1, q⟩)) = true :=
              List.any_eq_true.mpr ⟨g, hg, by simpa using together⟩
            rw [kept] at erased
            contradiction
        change feed ⟨z + 1, q⟩ = .C
        rw [shifted, survives]
        simp [near, show z < c.H - 1 by omega]
      · apply Or.inr; apply Or.inl
        intro t ht
        cases t with
        | zero => simp [base, pins 0 (by omega)]
        | succ t =>
          have p := pins t (by omega)
          exact (shiftedNonC t (by omega) (by simp [p])).trans p
      · apply Or.inr; apply Or.inr
        refine ⟨t + 1, by omega, (shiftedNonC t (by omega) (by simp [ordinary])).trans ordinary, ?_⟩
        intro s ts sz
        cases s with
        | zero => omega
        | succ s =>
          have empty := gap s (by omega) (by omega)
          exact (shiftedNonC s (by omega) (by simp [empty])).trans empty

theorem crystallize_crystalFoot (x : Skeleton c) (color : Color) :
    CrystalFoot (Grid.raw .empty (crystallize spatial color x)) c.H := by
  let raw := Grid.raw Role.empty x
  let atHeight (t : Nat) := (occupied raw c.H).any (fun p => t ≤ p.z)
  have result (t : Nat) (ht : t < c.H) (q : Fin c.n) :
      Grid.raw .empty (crystallize spatial color x) ⟨t, q⟩ =
        if atHeight t && (x ⟨t, ht⟩ q == .empty || x ⟨t, ht⟩ q == .P) then .C else x ⟨t, ht⟩ q := by
    simp only [Grid.raw, dite_eq_left ht, crystallize, spatial]
    rfl
  intro z hz q crystal positive
  rw [result z hz] at crystal
  have high : atHeight z = true := by
    split at crystal
    · rename_i fills
      cases h : atHeight z with
      | false => rw [h] at fills; contradiction
      | true => rfl
    · have hasCrystal : raw ⟨z, q⟩ = .C := by simpa [raw, Grid.raw, hz] using crystal
      have live : (⟨z, q⟩ : Site c.n) ∈ occupied raw c.H := (occupied_iff _ _ _).mpr ⟨hz, by simp [hasCrystal]⟩
      exact List.any_eq_true.mpr ⟨_, live, by simp⟩
  obtain ⟨p, hp, level⟩ := List.any_eq_true.mp high
  have below : z - 1 < c.H := by omega
  have filled : atHeight (z - 1) = true := List.any_eq_true.mpr ⟨p, hp, by simp at level ⊢; omega⟩
  rcases value : x ⟨z - 1, below⟩ q with _ | _ | _ | _
  · exact Or.inl (by rw [result _ below, filled, value]; rfl)
  · exact Or.inr (Or.inr ⟨z - 1, by omega, by rw [result _ below, filled, value]; rfl, by omega⟩)
  · exact Or.inl (by rw [result _ below, filled, value]; rfl)
  · exact Or.inl (by rw [result _ below, filled, value]; rfl)

theorem spatialMake_crystalFoot (x : Skeleton c) (made : SpatialMake x) :
    CrystalFoot (Grid.raw .empty x) c.H := by
  induction made with
  | @base grid base =>
    intro z hz q crystal _
    have value : grid ⟨z, hz⟩ q = .C := by simpa [Grid.raw, hz] using crystal
    rcases base.2 ⟨z, hz⟩ q with gone | ordinary
    · exact False.elim (Role.noConfusion (value.symm.trans gone))
    · exact False.elim (Role.noConfusion (value.symm.trans ordinary.2))
  | @unary grid op _ _ ih =>
    cases op with
    | cut side => exact cut_preserves_crystalFoot grid side ih
    | pin => exact pin_preserves_crystalFoot grid ih
    | crystallize color => exact crystallize_crystalFoot grid color
    | paint _ => exact ih
    | rotate turns =>
      intro z hz q crystal positive
      simp only [Unary.apply] at crystal ⊢
      have same (t : Nat) : Grid.raw .empty (rotate grid turns) ⟨t, q⟩ =
          Grid.raw .empty grid ⟨t, unturnCol q turns⟩ := by simp [Grid.raw, rotate, unturnCol]
      simpa only [same] using ih z hz (unturnCol q turns) (same z ▸ crystal) positive
  | @binary x y op _ _ _ ihX ihY =>
    cases op with
    | stack => exact stack_preserves_crystalFoot x y ihX
    | swap side =>
      have combine (a b : Skeleton c) (ha : CrystalFoot (Grid.raw .empty a) c.H)
          (hb : CrystalFoot (Grid.raw .empty b) c.H) :
          CrystalFoot (Grid.raw .empty (mergeHalves a b)) c.H := by
        intro z hz q crystal positive
        cases keep : Side.front.keeps q with
        | true =>
          have same (t : Nat) : Grid.raw .empty (mergeHalves a b) ⟨t, q⟩ = Grid.raw .empty a ⟨t, q⟩ := by
            simp [Grid.raw, mergeHalves, keep]
          simpa only [same] using ha z hz q (same z ▸ crystal) positive
        | false =>
          have same (t : Nat) : Grid.raw .empty (mergeHalves a b) ⟨t, q⟩ = Grid.raw .empty b ⟨t, q⟩ := by
            simp [Grid.raw, mergeHalves, keep]
          simpa only [same] using hb z hz q (same z ▸ crystal) positive
      cases side with
      | front => exact combine _ _ (cut_preserves_crystalFoot x .front ihX) (cut_preserves_crystalFoot y .back ihY)
      | back => exact combine _ _ (cut_preserves_crystalFoot y .front ihY) (cut_preserves_crystalFoot x .back ihX)

theorem collapse_occupied_above_retained_crystal (c : Config) (raw : Raw c.n Role)
    (height z : Nat) (q : Fin c.n) (cap : c.H ≤ height) (within : z + 1 < c.H)
    (crystal : Grid.raw .empty (collapse c .empty id raw height) ⟨z, q⟩ = .C)
    (above : raw ⟨z + 1, q⟩ ≠ .empty) :
    Grid.raw .empty (collapse c .empty id raw height) ⟨z + 1, q⟩ = raw ⟨z + 1, q⟩ := by
  let result := Grid.raw Role.empty (collapse c .empty id raw height)
  change result ⟨z, q⟩ = .C at crystal
  have lower : (⟨z, q⟩ : Site c.n) ∈ occupied result c.H :=
    (occupied_iff _ _ _).mpr ⟨by change z < c.H; omega, by simp [crystal]⟩
  obtain ⟨src, source⟩ := collapse_has_origin c raw height lower
  have role := (collapse_read_origin c raw height source (by change z < c.H; omega)).2.symm.trans crystal
  have same := settlement_crystal_fixed raw height [] source role
  subst src
  obtain ⟨g, fixed, member⟩ := settlement_crystal_group_fixed raw height source role
  have live : (⟨z + 1, q⟩ : Site c.n) ∈ occupied raw height :=
    (occupied_iff _ _ _).mpr ⟨by change z + 1 < height; omega, above⟩
  obtain ⟨h, fixedAbove, aboveMember⟩ := List.mem_flatten.mp
    (stationary_cell_above raw height z q (List.mem_flatten.mpr ⟨g, fixed, member⟩) live)
  exact (collapse_read_origin c raw height
    (settlement_keeps_fixed raw height [] fixedAbove aboveMember) within).2

/-- Ordinary separators between two retained crystals survive in the same order. -/
theorem collapse_preserves_crystal_separators (c : Config) (raw : Raw c.n Role)
    (height l a b u : Nat) (q : Fin c.n) (cap : c.H ≤ height)
    (below : l < a) (ordered : a < b) (above : b < u) (within : u < c.H)
    (ordinaryA : raw ⟨a, q⟩ = .N) (ordinaryB : raw ⟨b, q⟩ = .N)
    (crystalL : Grid.raw .empty (collapse c .empty id raw height) ⟨l, q⟩ = .C)
    (crystalU : Grid.raw .empty (collapse c .empty id raw height) ⟨u, q⟩ = .C) :
    ∃ s t, l < s ∧ s < t ∧ t < u ∧
      Grid.raw .empty (collapse c .empty id raw height) ⟨s, q⟩ = .N ∧
      Grid.raw .empty (collapse c .empty id raw height) ⟨t, q⟩ = .N := by
  let result := Grid.raw Role.empty (collapse c .empty id raw height)
  have crystalOrigin (z : Nat) (row : z < c.H) (role : result ⟨z, q⟩ = .C) :
      (⟨z, q⟩, ⟨z, q⟩) ∈ settlement raw height [] := by
    have live : (⟨z, q⟩ : Site c.n) ∈ occupied result c.H :=
      (occupied_iff _ _ _).mpr ⟨row, by simp [role]⟩
    obtain ⟨source, fromC⟩ := collapse_has_origin c raw height live
    have material := (collapse_read_origin c raw height fromC row).2.symm.trans role
    have same := settlement_crystal_fixed raw height [] fromC material
    simpa only [← same] using fromC
  have ordinaryOrigin (z : Nat) (bound : z < height) (role : raw ⟨z, q⟩ = .N) :
      ∃ d, (d, ⟨z, q⟩) ∈ settlement raw height [] := by
    have live : (⟨z, q⟩ : Site c.n) ∈ occupied raw height :=
      (occupied_iff _ _ _).mpr ⟨bound, by simp [role]⟩
    exact settlement_noncrystal_origin raw height [] live (by simp [role]) (by simp)
  obtain ⟨s, hs⟩ := ordinaryOrigin a (by omega) ordinaryA
  obtain ⟨t, ht⟩ := ordinaryOrigin b (by omega) ordinaryB
  have lower := settlement_ordered raw height [] _ (crystalOrigin l (by omega) crystalL) _ hs rfl below
  have between := settlement_ordered raw height [] _ hs _ ht rfl ordered
  have upper := settlement_ordered raw height [] _ ht _ (crystalOrigin u within crystalU) rfl above
  change l < s.z at lower
  change s.z < t.z at between
  change t.z < u at upper
  have sCol : s.q = q := settlement_column raw height [] hs
  have tCol : t.q = q := settlement_column raw height [] ht
  refine ⟨s.z, t.z, lower, between, upper, ?_, ?_⟩
  · have role := (collapse_read_origin c raw height hs (by omega)).2.trans ordinaryA
    obtain ⟨sz, sq⟩ := s
    cases sCol
    exact role
  · have role := (collapse_read_origin c raw height ht (by omega)).2.trans ordinaryB
    obtain ⟨tz, tq⟩ := t
    cases tCol
    exact role

/-- The separator requirement, stated for every pair of crystals in a column. -/
def CrystalBridge (raw : Raw n Role) (cap : Nat) : Prop :=
  ∀ (q : Fin n) (l u : Nat), l < u → u < cap → raw ⟨l, q⟩ = .C → raw ⟨u, q⟩ = .C →
    (∃ k, l < k ∧ k < u ∧ raw ⟨k, q⟩ = .empty) →
    raw ⟨l + 1, q⟩ ≠ .empty ∧
      ∃ a b, l < a ∧ a < b ∧ b < u ∧ raw ⟨a, q⟩ = .N ∧ raw ⟨b, q⟩ = .N

/-- Crystals and ordinary separators can be tracked independently inside a retained interval. -/
private theorem bridge_transfer (raw out : Raw n Role) (cap : Nat)
    (old : CrystalBridge raw cap) (pinPrefix : PinPrefix raw cap)
    (origin : ∀ q z, z < cap → out ⟨z, q⟩ = .C → raw ⟨z, q⟩ = .C)
    (adjacent : ∀ q a b, a < cap → b < cap → (a + 1 = b ∨ b + 1 = a) →
      raw ⟨a, q⟩ = .C → out ⟨b, q⟩ = .C → out ⟨a, q⟩ = .C)
    (fixedOrdinary : ∀ q z, z + 1 < cap → out ⟨z, q⟩ = .C → raw ⟨z + 1, q⟩ = .N →
      out ⟨z + 1, q⟩ = .N)
    (separators : ∀ q l a b u, l < a → a < b → b < u → u < cap →
      raw ⟨a, q⟩ = .N → raw ⟨b, q⟩ = .N → out ⟨l, q⟩ = .C → out ⟨u, q⟩ = .C →
      ∃ s t, l < s ∧ s < t ∧ t < u ∧ out ⟨s, q⟩ = .N ∧ out ⟨t, q⟩ = .N) :
    CrystalBridge out cap := by
  intro q l u ordered bound low high ⟨k, lk, ku, gap⟩
  have lowOld := origin q l (by omega) low
  have highOld := origin q u bound high
  have noPin (p : Nat) (lp : l < p) (pu : p < u) : raw ⟨p, q⟩ ≠ .P := by
    intro pin
    have needle := pinPrefix u bound q highOld p pu pin l (by omega)
    rw [lowOld] at needle
    contradiction
  suffices raw ⟨l + 1, q⟩ ≠ .empty ∧
        ∃ a b, l < a ∧ a < b ∧ b < u ∧ raw ⟨a, q⟩ = .N ∧ raw ⟨b, q⟩ = .N by
    obtain ⟨near, a, b, la, ab, bu, na, nb⟩ := this
    refine ⟨?_, separators q l a b u la ab bu bound na nb low high⟩
    cases value : raw ⟨l + 1, q⟩ with
    | empty => contradiction
    | P => exact False.elim (noPin (l + 1) (by omega) (by omega) value)
    | N => simp [fixedOrdinary q l (by omega) low value]
    | C => simp [adjacent q (l + 1) l (by omega) (by omega) (Or.inr rfl) value low]
  by_cases oldGap : ∃ p, l < p ∧ p < u ∧ raw ⟨p, q⟩ = .empty
  · exact old q l u ordered bound lowOld highOld oldGap
  have onlyNonempty (p : Nat) (lp : l < p) (pu : p < u) : raw ⟨p, q⟩ ≠ .empty := by
    exact fun gone => oldGap ⟨p, lp, pu, gone⟩
  refine ⟨onlyNonempty (l + 1) (by omega) (by omega), ?_⟩
  apply Classical.byContradiction
  intro noPair
  have uniqueN (a b : Nat) (la : l < a) (au : a < u) (lb : l < b) (bu : b < u)
      (ha : raw ⟨a, q⟩ = .N) (hb : raw ⟨b, q⟩ = .N) : a = b := by
    rcases Nat.lt_trichotomy a b with ab | eq | ba
    · exact False.elim (noPair ⟨a, b, la, ab, bu, ha, hb⟩)
    · exact eq
    · exact False.elim (noPair ⟨b, a, lb, ba, au, hb, ha⟩)
  have isC (p : Nat) (lp : l < p) (pu : p < u) (notN : raw ⟨p, q⟩ ≠ .N) : raw ⟨p, q⟩ = .C := by
    cases value : raw ⟨p, q⟩ with
    | empty => exact False.elim (onlyNonempty p lp pu value)
    | N => exact False.elim (notN value)
    | C => rfl
    | P => exact False.elim (noPin p lp pu value)
  have up (j : Nat) (lj : l ≤ j) (ju : j < u)
      (run : ∀ p, l < p → p ≤ j → raw ⟨p, q⟩ = .C) : out ⟨j, q⟩ = .C := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases eq : j = l
      · simpa [eq] using low
      · exact adjacent q j (j - 1) (by omega) (by omega) (Or.inr (by omega)) (run j (by omega) (by omega))
          (ih (j - 1) (by omega) (by omega) (by omega) (fun p lp pj => run p lp (by omega)))
  have down (j : Nat) (lj : l < j) (ju : j ≤ u)
      (run : ∀ p, j ≤ p → p < u → raw ⟨p, q⟩ = .C) : out ⟨j, q⟩ = .C := by
    have visits (d : Nat) : ∀ s, u - s = d → l < s → s ≤ u →
        (∀ p, s ≤ p → p < u → raw ⟨p, q⟩ = .C) → out ⟨s, q⟩ = .C := by
      induction d with
      | zero =>
        intro s diff _ su _
        obtain rfl : s = u := by omega
        exact high
      | succ d ih =>
        intro s diff ls su column
        exact adjacent q s (s + 1) (by omega) (by omega) (Or.inl rfl) (column s (by omega) (by omega))
          (ih (s + 1) (by omega) (by omega) (by omega) (fun p sp pu => column p (by omega) pu))
    exact visits (u - j) j rfl lj ju run
  by_cases needle : raw ⟨k, q⟩ = .N
  · have retained := up (k - 1) (by omega) (by omega) (fun p lp pk =>
      isC p lp (by omega) (fun n => by have := uniqueN p k lp (by omega) lk ku n needle; omega))
    have step : k - 1 + 1 = k := by omega
    have fixed := fixedOrdinary q (k - 1) (by omega) retained (by simpa [step] using needle)
    rw [step, gap] at fixed
    contradiction
  by_cases existsLeft : ∃ p, l < p ∧ p ≤ k ∧ raw ⟨p, q⟩ = .N
  · obtain ⟨a, la, ak, ordinary⟩ := existsLeft
    have result := down k lk (by omega) (fun p kp pu => isC p (by omega) pu (fun n => by
      have eq := uniqueN a p la (by omega) (by omega) pu ordinary n
      obtain rfl : p = k := by omega
      exact needle n))
    rw [gap] at result
    contradiction
  · have result := up k (by omega) ku (fun p lp pk =>
      isC p lp (by omega) (fun n => existsLeft ⟨p, lp, pk, n⟩))
    rw [gap] at result
    contradiction

theorem collapse_preserves_crystalBridge (c : Config) (raw : Raw c.n Role) (height : Nat)
    (cap : c.H ≤ height) (before : CrystalBridge raw c.H) (pins : PinPrefix raw c.H) :
    CrystalBridge (Grid.raw .empty (collapse c .empty id raw height)) c.H := by
  let out := Grid.raw Role.empty (collapse c .empty id raw height)
  have source (z : Nat) (q : Fin c.n) (hz : z < c.H) (crystal : out ⟨z, q⟩ = .C) :
      raw ⟨z, q⟩ = .C ∧ (⟨z, q⟩, ⟨z, q⟩) ∈ settlement raw height [] := by
    have live : (⟨z, q⟩ : Site c.n) ∈ occupied out c.H := (occupied_iff _ _ _).mpr ⟨hz, by simp [crystal]⟩
    obtain ⟨src, placed⟩ := collapse_has_origin c raw height live
    have material := (collapse_read_origin c raw height placed hz).2.symm.trans crystal
    have eq := settlement_crystal_fixed raw height [] placed material
    subst src
    exact ⟨material, placed⟩
  apply bridge_transfer raw out c.H before pins (fun q z hz h => (source z q hz h).1)
  · intro q a b ha hb adjacent rawA outB
    obtain ⟨material, placed⟩ := source b q hb outB
    obtain ⟨g, hg, member⟩ := settlement_crystal_group_fixed raw height placed material
    have live : (⟨a, q⟩ : Site c.n) ∈ occupied raw height := (occupied_iff _ _ _).mpr ⟨by change a < height; omega, by simp [rawA]⟩
    have bond : connected raw ⟨a, q⟩ ⟨b, q⟩ = true := by
      rcases adjacent with forward | backward
      · simp [connected, rawA, material, forward]
      · simp [connected, rawA, material, backward]
    have belongs := adhesionGroups_closed raw height (stationaryGroups_subset _ hg) member
      (.step live bond (.seed (adhesionGroups_occupied _ _ (stationaryGroups_subset _ hg) member) (by simp)))
    exact (collapse_read_origin c raw height (settlement_keeps_fixed raw height [] hg belongs) ha).2.trans rawA
  · intro q z hz crystal material
    exact (collapse_occupied_above_retained_crystal c raw height z q cap hz crystal (by simp [material])).trans material
  · intro q l a b u la ab bu hu nA nB cL cU
    exact collapse_preserves_crystal_separators c raw height l a b u q cap la ab bu hu nA nB cL cU

private def maskFusion (raw : Raw n Role) (keep : Fin n → Bool) (removed : List (Group n)) : Raw n Role :=
  fun p => if keep p.q && !removed.any (·.contains p) then raw p else .empty

private theorem maskFusion_preserves_bridge (raw : Raw n Role) (cap : Nat)
    (keep : Fin n → Bool) (removed : List (Group n))
    (subset : ∀ g ∈ removed, g ∈ fusionGroups raw cap)
    (before : CrystalBridge raw cap) (pins : PinPrefix raw cap) :
    CrystalBridge (maskFusion raw keep removed) cap := by
  let out := maskFusion raw keep removed
  have survives {p : Site n} (crystal : out p = .C) :
      keep p.q = true ∧ (removed.any (·.contains p)) = false ∧ raw p = .C := by
    change (if keep p.q && !removed.any (·.contains p) then raw p else .empty) = .C at crystal
    cases k : keep p.q with
    | false => rw [k] at crystal; contradiction
    | true =>
      cases d : removed.any (·.contains p) with
      | true => rw [k, d] at crystal; contradiction
      | false => rw [k, d] at crystal; exact ⟨rfl, rfl, crystal⟩
  have intact (q : Fin n) (t : Nat) (col : keep q = true) (notC : raw ⟨t, q⟩ ≠ .C) :
      out ⟨t, q⟩ = raw ⟨t, q⟩ := by
    change (if keep q && !removed.any (·.contains ⟨t, q⟩) then raw ⟨t, q⟩ else .empty) = _
    rw [col]
    cases d : removed.any (·.contains ⟨t, q⟩) with
    | false => rfl
    | true =>
      obtain ⟨g, hg, includes⟩ := List.any_eq_true.mp d
      exact False.elim (notC (fusionGroups_sites_crystal raw cap (subset g hg) (by simpa using includes)))
  apply bridge_transfer raw out cap before pins (fun _ _ _ h => (survives h).2.2)
  · intro q a b ha hb adjacent crystal outB
    obtain ⟨col, intactB, crystalB⟩ := survives outB
    have bond : fused raw ⟨b, q⟩ ⟨a, q⟩ = true := by
      rcases adjacent with forward | backward
      · simp [fused, connected, crystal, crystalB, forward]
      · simp [fused, connected, crystal, crystalB, backward]
    have intactA : (removed.any (·.contains ⟨a, q⟩)) = false := by
      cases d : removed.any (·.contains ⟨a, q⟩) with
      | false => rfl
      | true =>
        obtain ⟨g, hg, includes⟩ := List.any_eq_true.mp d
        have together := fusionGroups_closed_at_edge raw cap (subset g hg) (by simpa using includes) hb bond
        have erased := List.any_eq_true.mpr (⟨g, hg, by simpa using together⟩ :
          ∃ h ∈ removed, h.contains (⟨b, q⟩ : Site n) = true)
        rw [intactB] at erased
        contradiction
    change (if keep q && !removed.any (·.contains ⟨a, q⟩) then raw ⟨a, q⟩ else .empty) = .C
    rw [col, intactA]
    exact crystal
  · intro q z _ crystal material
    exact (intact q (z + 1) (survives crystal).1 (by simp [material])).trans material
  · intro q l a b u la ab bu _ nA nB cL _
    exact ⟨a, b, la, ab, bu, (intact q a (survives cL).1 (by simp [nA])).trans nA,
      (intact q b (survives cL).1 (by simp [nB])).trans nB⟩

theorem pin_preserves_crystalBridge (x : Skeleton c)
    (before : CrystalBridge (Grid.raw .empty x) c.H) (pins : Q x) :
    CrystalBridge (Grid.raw .empty (pin spatial x)) c.H := by
  let raw := Grid.raw Role.empty x
  let removed := pinBroken c raw
  let live := maskFusion raw (fun _ => true) removed
  let input := pinInput spatial x
  have prev : CrystalBridge live c.H :=
    maskFusion_preserves_bridge raw c.H _ removed (fun _ h => (List.mem_filter.mp h).1) before pins
  apply collapse_preserves_crystalBridge c input c.H (Nat.le_refl _) _ (pinInput_preserves_pinPrefix x pins)
  have value (q : Fin c.n) (t : Nat) (within : t + 1 < c.H) : input ⟨t + 1, q⟩ = live ⟨t, q⟩ := by
    have less : t < c.H - 1 := by omega
    change (if t < c.H - 1 && !removed.any (·.contains ⟨t, q⟩) then raw ⟨t, q⟩ else .empty) =
      (if true && !removed.any (·.contains ⟨t, q⟩) then raw ⟨t, q⟩ else .empty)
    simp only [less, decide_true]
  intro q l u lu bound crystalL crystalU ⟨k, lk, ku, gap⟩
  cases l with
  | zero =>
    change (if raw ⟨0, q⟩ != .empty then Role.P else .empty) = .C at crystalL
    split at crystalL <;> contradiction
  | succ l =>
    obtain ⟨u, rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [value q _ (by omega)] at crystalL gap
    rw [value q _ bound] at crystalU
    obtain ⟨near, a, b, la, ab, bu, na, nb⟩ := prev q l u (by omega) (by omega) crystalL crystalU
      ⟨k, by omega, by omega, gap⟩
    rw [value q _ (by omega)]
    exact ⟨near, a + 1, b + 1, by omega, by omega, by omega,
      (value q a (by omega)).trans na, (value q b (by omega)).trans nb⟩

theorem cut_preserves_crystalBridge (x : Skeleton c) (side : Side)
    (before : CrystalBridge (Grid.raw .empty x) c.H) (pins : Q x) :
    CrystalBridge (Grid.raw .empty (cut spatial x side)) c.H := by
  let raw := Grid.raw Role.empty x
  let fusion := fusionGroups raw c.H
  let kept : Raw c.n Role := fun p => if side.keeps p.q then raw p else .empty
  let erased := fusion.filter fun g => g.any fun p => kept p == .empty
  let live := maskFusion raw side.keeps erased
  have ready : cut spatial x side = collapse c .empty id live c.H := by
    change collapse c .empty id kept c.H fusion = _
    rw [collapse_spatial_prepared]
    congr 1
    funext p
    unfold live maskFusion removeBroken
    change (if erased.any (·.contains p) then .empty else kept p) = _
    cases h : side.keeps p.q <;> cases d : erased.any (·.contains p) <;> simp [kept, h]
  rw [ready]
  apply collapse_preserves_crystalBridge c live c.H (Nat.le_refl _)
  · exact maskFusion_preserves_bridge raw c.H _ erased (fun _ h => (List.mem_filter.mp h).1) before pins
  · intro z hz q crystal p hp pin t ht
    have read (k : Nat) (ne : live ⟨k, q⟩ ≠ .empty) : side.keeps q = true ∧ raw ⟨k, q⟩ = live ⟨k, q⟩ := by
      change (if side.keeps q && !erased.any (·.contains ⟨k, q⟩) then raw ⟨k, q⟩ else .empty) ≠ .empty at ne
      cases sideH : side.keeps q with
      | false => rw [sideH] at ne; contradiction
      | true =>
        refine ⟨rfl, ?_⟩
        change raw ⟨k, q⟩ = if side.keeps q && !erased.any (·.contains ⟨k, q⟩) then raw ⟨k, q⟩ else .empty
        cases d : erased.any (·.contains ⟨k, q⟩)
        · rw [sideH]; rfl
        · rw [sideH, d] at ne; contradiction
    obtain ⟨sideH, cEq⟩ := read z (by simp [crystal])
    obtain ⟨_, pEq⟩ := read p (by simp [pin])
    have ground : raw ⟨t, q⟩ = .P := pins z hz q (cEq.trans crystal) p hp (pEq.trans pin) t ht
    have noDelete : (erased.any (·.contains ⟨t, q⟩)) = false := by
      cases d : erased.any (·.contains ⟨t, q⟩)
      · rfl
      · obtain ⟨g, hg, includes⟩ := List.any_eq_true.mp d
        have wrong := fusionGroups_sites_crystal raw c.H (List.mem_filter.mp hg).1 (by simpa using includes)
        rw [ground] at wrong
        contradiction
    change (if side.keeps q && !erased.any (·.contains ⟨t, q⟩) then raw ⟨t, q⟩ else .empty) = .P
    rw [sideH, noDelete]
    exact ground

theorem stack_preserves_crystalBridge (x y : Skeleton c)
    (before : CrystalBridge (Grid.raw .empty x) c.H) (pins : Q x) :
    CrystalBridge (Grid.raw .empty (stack spatial x y)) c.H := by
  have lower (q : Fin c.n) (t : Nat) (ht : t < c.H) :
      stackInput spatial x y ⟨t, q⟩ = Grid.raw .empty x ⟨t, q⟩ := by
    have within : t < c.H + 1 := by omega
    simp [stackInput, spatial, within]
  apply collapse_preserves_crystalBridge c (stackInput spatial x y) (2 * c.H + 1) (by omega)
  · intro q l u lu hu cL cU ⟨k, lk, ku, gap⟩
    rw [lower q l (by omega)] at cL
    rw [lower q u hu] at cU
    rw [lower q k (by omega)] at gap
    obtain ⟨near, a, b, la, ab, bu, nA, nB⟩ := before q l u lu hu cL cU ⟨k, lk, ku, gap⟩
    rw [lower q _ (by omega)]
    exact ⟨near, a, b, la, ab, bu, (lower q a (by omega)).trans nA, (lower q b (by omega)).trans nB⟩
  · intro z hz q crystal p hp pin t ht
    rw [lower q z hz] at crystal
    rw [lower q p (by omega)] at pin
    rw [lower q t (by omega)]
    exact pins z hz q crystal p hp pin t ht

private theorem crystallize_crystalBridge (x : Skeleton c) (color : Color) :
    CrystalBridge (Grid.raw .empty (crystallize spatial color x)) c.H := by
  let raw := Grid.raw Role.empty x
  let atHeight (t : Nat) := (occupied raw c.H).any (fun p => t ≤ p.z)
  have result (t : Nat) (ht : t < c.H) (q : Fin c.n) :
      Grid.raw .empty (crystallize spatial color x) ⟨t, q⟩ =
        if atHeight t && (x ⟨t, ht⟩ q == .empty || x ⟨t, ht⟩ q == .P) then .C else x ⟨t, ht⟩ q := by
    simp only [Grid.raw, dite_eq_left ht, crystallize, spatial]
    rfl
  intro q l u lu hu cL cU ⟨k, lk, ku, gap⟩
  rw [result u hu] at cU
  have high : atHeight u = true := by
    split at cU
    · rename_i fills
      cases h : atHeight u with
      | false => rw [h] at fills; contradiction
      | true => rfl
    · have hasCrystal : raw ⟨u, q⟩ = .C := by simpa [raw, Grid.raw, hu] using cU
      have live : (⟨u, q⟩ : Site c.n) ∈ occupied raw c.H := (occupied_iff _ _ _).mpr ⟨hu, by simp [hasCrystal]⟩
      exact List.any_eq_true.mpr ⟨_, live, by simp⟩
  obtain ⟨p, hp, level⟩ := List.any_eq_true.mp high
  have hk : k < c.H := by omega
  have filled : atHeight k = true := List.any_eq_true.mpr ⟨p, hp, by simp at level ⊢; omega⟩
  rw [result k hk, filled] at gap
  cases value : x ⟨k, hk⟩ q <;> rw [value] at gap <;> contradiction

theorem spatialMake_crystalBridge (x : Skeleton c) (made : SpatialMake x) :
    CrystalBridge (Grid.raw .empty x) c.H := by
  induction made with
  | @base grid base =>
    intro q l u lu hu _ cU
    have value : grid ⟨u, hu⟩ q = .C := by simpa [Grid.raw, hu] using cU
    rcases base.2 ⟨u, hu⟩ q with gone | ordinary
    · exact False.elim (Role.noConfusion (value.symm.trans gone))
    · exact False.elim (Role.noConfusion (value.symm.trans ordinary.2))
  | @unary grid op fromGrid _ ih =>
    cases op with
    | cut side => exact cut_preserves_crystalBridge grid side ih (spatialMake_Q grid fromGrid)
    | pin => exact pin_preserves_crystalBridge grid ih (spatialMake_Q grid fromGrid)
    | crystallize color => exact crystallize_crystalBridge grid color
    | paint _ => exact ih
    | rotate turns =>
      change CrystalBridge (Grid.raw .empty (rotate grid turns)) c.H
      intro q
      have same (t : Nat) : Grid.raw .empty (rotate grid turns) ⟨t, q⟩ =
          Grid.raw .empty grid ⟨t, unturnCol q turns⟩ := by simp [Grid.raw, rotate, unturnCol]
      simpa only [same] using ih (unturnCol q turns)
  | @binary x y op fromX fromY _ ihX ihY =>
    cases op with
    | stack => exact stack_preserves_crystalBridge x y ihX (spatialMake_Q x fromX)
    | swap side =>
      have combine (a b : Skeleton c) (ha : CrystalBridge (Grid.raw .empty a) c.H)
          (hb : CrystalBridge (Grid.raw .empty b) c.H) :
          CrystalBridge (Grid.raw .empty (mergeHalves a b)) c.H := by
        intro q
        cases keep : Side.front.keeps q with
        | true =>
          have same (t : Nat) : Grid.raw .empty (mergeHalves a b) ⟨t, q⟩ = Grid.raw .empty a ⟨t, q⟩ := by
            simp [Grid.raw, mergeHalves, keep]
          simpa only [same] using ha q
        | false =>
          have same (t : Nat) : Grid.raw .empty (mergeHalves a b) ⟨t, q⟩ = Grid.raw .empty b ⟨t, q⟩ := by
            simp [Grid.raw, mergeHalves, keep]
          simpa only [same] using hb q
      have pinsX := spatialMake_Q x fromX
      have pinsY := spatialMake_Q y fromY
      cases side with
      | front =>
        exact combine _ _ (cut_preserves_crystalBridge x .front ihX pinsX) (cut_preserves_crystalBridge y .back ihY pinsY)
      | back =>
        exact combine _ _ (cut_preserves_crystalBridge y .front ihY pinsY) (cut_preserves_crystalBridge x .back ihX pinsX)

private def LastCrystal (col : Nat → Role) (i l : Nat) : Prop :=
  l < i ∧ col l = .C ∧ ∀ t, l < t → t < i → col t ≠ .C

private def HasGap (col : Nat → Role) (l i : Nat) : Prop :=
  ∃ k, l < k ∧ k < i ∧ col k = .empty

private def HasOrdinary (col : Nat → Role) (l i : Nat) : Prop :=
  ∃ a, l < a ∧ a < i ∧ col a = .N

private def HasSeparators (col : Nat → Role) (l i : Nat) : Prop :=
  ∃ a b, l < a ∧ a < b ∧ b < i ∧ col a = .N ∧ col b = .N

private def AllPins (col : Nat → Role) (i : Nat) : Prop := ∀ t < i, col t = .P

private def OutsidePin (col : Nat → Role) (i : Nat) : Prop :=
  ∃ t, t < i ∧ col t = .P ∧ ¬AllPins col t

private def NearestOrdinary (col : Nat → Role) (i : Nat) : Prop :=
  ∃ t, t < i ∧ col t = .N ∧ ∀ k, t < k → k < i → col k = .empty

private structure ColumnState (col : Nat → Role) (i : Nat) (s : ColumnScan) : Prop where
  ground : s.atGround = true ↔ i = 0
  prev : 0 < i → s.previous = col (i - 1)
  pinPrefix : s.pinPrefix = true ↔ AllPins col i
  outside : s.outsidePin = true ↔ OutsidePin col i
  nearest : s.nearest = .N ↔ NearestOrdinary col i
  crystal : s.lastCrystal = true ↔ ∃ t, LastCrystal col i t
  interval : ∀ l, LastCrystal col i l →
    (s.gap = true ↔ HasGap col l i) ∧
    (0 < s.ordinarySinceCrystal ↔ HasOrdinary col l i) ∧
    (2 ≤ s.ordinarySinceCrystal ↔ HasSeparators col l i) ∧
    (l + 1 < i → (s.afterCrystalOccupied = true ↔ col (l + 1) ≠ .empty))

private theorem emptyColumnState (col : Nat → Role) : ColumnState col 0 {} := by
  constructor <;> simp [AllPins, OutsidePin, NearestOrdinary, LastCrystal]

private theorem advanceColumnState (col : Nat → Role) (i : Nat) (s : ColumnScan)
    (ok : ColumnState col i s) : ColumnState col (i + 1) (advanceColumn s (col i)) := by
  generalize value : col i = cell
  have allPins : AllPins col (i + 1) ↔ AllPins col i ∧ cell = .P := by
    constructor
    · exact fun h => ⟨fun t ht => h t (by omega), value ▸ h i (by omega)⟩
    · rintro ⟨pins, pin⟩ t ht
      by_cases eq : t = i
      · simpa [eq, value] using pin
      · exact pins t (by omega)
  have outside : OutsidePin col (i + 1) ↔ OutsidePin col i ∨ (cell = .P ∧ ¬ AllPins col i) := by
    constructor
    · rintro ⟨t, ht, pin, notPrefix⟩
      by_cases eq : t = i
      · subst t; exact Or.inr ⟨value ▸ pin, notPrefix⟩
      · exact Or.inl ⟨t, by omega, pin, notPrefix⟩
    · rintro (⟨t, ht, pin, notPrefix⟩ | ⟨pin, notPrefix⟩)
      · exact ⟨t, by omega, pin, notPrefix⟩
      · exact ⟨i, by omega, value.trans pin, notPrefix⟩
  have nearest : NearestOrdinary col (i + 1) ↔
      cell = .N ∨ (cell = .empty ∧ NearestOrdinary col i) := by
    constructor
    · rintro ⟨t, ht, role, gaps⟩
      by_cases eq : t = i
      · subst t; exact Or.inl (value ▸ role)
      · exact Or.inr ⟨value ▸ gaps i (by omega) (by omega), t, by omega, role, fun k tk ki => gaps k tk (by omega)⟩
    · rintro (role | ⟨gap, t, ht, role, gaps⟩)
      · exact ⟨i, by omega, value.trans role, by omega⟩
      · refine ⟨t, by omega, role, fun k tk ki => ?_⟩
        by_cases eq : k = i
        · simpa [eq, value] using gap
        · exact gaps k tk (by omega)
  have latest (l : Nat) : LastCrystal col (i + 1) l ↔
      (l = i ∧ cell = .C) ∨ (cell ≠ .C ∧ LastCrystal col i l) := by
    constructor
    · rintro ⟨bound, crystal, later⟩
      by_cases eq : l = i
      · subst l; exact Or.inl ⟨rfl, value ▸ crystal⟩
      · exact Or.inr ⟨fun h => later i (by omega) (by omega) (value.trans h),
          by omega, crystal, fun t lt ti => later t lt (by omega)⟩
    · rintro (⟨rfl, crystal⟩ | ⟨notC, bound, crystal, later⟩)
      · exact ⟨by omega, value.trans crystal, by omega⟩
      · refine ⟨by omega, crystal, fun t lt ti h => ?_⟩
        by_cases eq : t = i
        · subst t; exact notC (value ▸ h)
        · exact later t lt (by omega) h
  have found : (∃ t, LastCrystal col (i + 1) t) ↔ cell = .C ∨ ∃ t, LastCrystal col i t := by
    constructor
    · rintro ⟨l, h⟩
      rcases (latest l).mp h with ⟨_, crystal⟩ | ⟨_, last⟩
      · exact Or.inl crystal
      · exact Or.inr ⟨l, last⟩
    · rintro (crystal | ⟨l, last⟩)
      · exact ⟨i, (latest i).mpr (Or.inl ⟨rfl, crystal⟩)⟩
      · by_cases crystal : cell = .C
        · exact ⟨i, (latest i).mpr (Or.inl ⟨rfl, crystal⟩)⟩
        · exact ⟨l, (latest l).mpr (Or.inr ⟨crystal, last⟩)⟩
  have gap (l : Nat) (li : l < i) : HasGap col l (i + 1) ↔ cell = .empty ∨ HasGap col l i := by
    unfold HasGap
    grind
  have ordinary (l : Nat) (li : l < i) : HasOrdinary col l (i + 1) ↔ cell = .N ∨ HasOrdinary col l i := by
    unfold HasOrdinary
    grind
  have two (l : Nat) (li : l < i) : HasSeparators col l (i + 1) ↔
      (cell = .N ∧ HasOrdinary col l i) ∨ HasSeparators col l i := by
    constructor
    · rintro ⟨a, b, la, ab, bi, nA, nB⟩
      by_cases eq : b = i
      · exact Or.inl ⟨value.symm.trans (eq ▸ nB), a, la, by omega, nA⟩
      · exact Or.inr ⟨a, b, la, ab, by omega, nA, nB⟩
    · rintro (⟨nI, a, la, ai, nA⟩ | ⟨a, b, la, ab, bi, nA, nB⟩)
      · exact ⟨a, i, la, ai, by omega, nA, value.trans nI⟩
      · exact ⟨a, b, la, ab, by omega, nA, nB⟩
  constructor
  · cases cell <;> simp [advanceColumn]
  · intro _; cases cell <;> simp [advanceColumn, value]
  · rw [allPins, ← ok.pinPrefix]; cases cell <;> simp [advanceColumn]
  · rw [outside, ← ok.outside, ← ok.pinPrefix]
    cases cell <;> simp [advanceColumn, Bool.not_eq_true]
  · rw [nearest, ← ok.nearest]; cases cell <;> simp [advanceColumn]
  · rw [found, ← ok.crystal]; cases cell <;> simp [advanceColumn]
  · intro l h
    rcases (latest l).mp h with ⟨rfl, rfl⟩ | ⟨notC, last⟩
    · have noGap : ¬ HasGap col l (l + 1) := by rintro ⟨k, h, b, _⟩; omega
      have noN : ¬ HasOrdinary col l (l + 1) := by rintro ⟨k, h, b, _⟩; omega
      have noPair : ¬ HasSeparators col l (l + 1) := by rintro ⟨a, b, ha, hab, hb, _, _⟩; omega
      simp [advanceColumn, noGap, noN, noPair]
    have ⟨oldGap, one, pair, occupied⟩ := ok.interval l last
    rw [gap l last.1, ordinary l last.1, two l last.1, ← oldGap, ← one, ← pair]
    have after : l + 1 < i + 1 →
        ((if s.previous == .C then cell != .empty else s.afterCrystalOccupied) = true ↔ col (l + 1) ≠ .empty) := by
      intro bound
      have prev := ok.prev (by have := last.1; omega)
      by_cases immediately : l + 1 = i
      · have lastIndex : i - 1 = l := by omega
        simp [prev, lastIndex, last.2.1, immediately, value]
      · have below : l + 1 < i := by omega
        have neq := last.2.2 (i - 1) (by omega) (by omega)
        simp [prev, neq, occupied below]
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases cell <;> simp_all [advanceColumn]
    · cases cell <;> simp_all [advanceColumn]
    · cases cell <;> simp_all [advanceColumn]
      rw [← one, ← pair]
      omega
    · cases cell <;> simp_all [advanceColumn]

private def columnAccepts (col : Nat → Role) (i : Nat) : Prop :=
  (col i = .P → i = 0 ∨ col (i - 1) ≠ .empty) ∧
  (col i = .C → (∀ t < i, col t = .P → AllPins col t) ∧
    (i = 0 ∨ col (i - 1) ≠ .empty ∨ NearestOrdinary col i) ∧
    (∀ l, LastCrystal col i l → HasGap col l i → col (l + 1) ≠ .empty ∧ HasSeparators col l i))

private theorem acceptsColumn_iff (col : Nat → Role) (i : Nat) (s : ColumnScan)
    (ok : ColumnState col i s) : acceptsColumn s (col i) = true ↔ columnAccepts col i := by
  have previous : (s.atGround || s.previous != .empty) = true ↔ i = 0 ∨ col (i - 1) ≠ .empty := by
    simp only [Bool.or_eq_true_iff, ok.ground, bne_iff_ne]
    by_cases bottom : i = 0
    · simp [bottom]
    · rw [ok.prev (Nat.pos_of_ne_zero bottom)]
  have foot : (s.atGround || s.previous != .empty || s.nearest == .N) = true ↔
      i = 0 ∨ col (i - 1) ≠ .empty ∨ NearestOrdinary col i := by
    rw [Bool.or_eq_true_iff, previous, beq_iff_eq, ok.nearest, or_assoc]
  have pins : (!s.outsidePin) = true ↔ ∀ t < i, col t = .P → AllPins col t := by
    cases h : s.outsidePin
    · have noOutside : ¬OutsidePin col i := fun existsPin => by have := ok.outside.mpr existsPin; simp [h] at this
      refine ⟨fun _ t ht pin => ?_, fun _ => rfl⟩
      exact Classical.byContradiction (fun failed => noOutside ⟨t, ht, pin, failed⟩)
    · have witnessed : OutsidePin col i := ok.outside.mp h
      obtain ⟨t, ht, pin, failed⟩ := witnessed
      exact ⟨fun h => by contradiction, fun h => False.elim (failed (h t ht pin))⟩
  have bridge : (!s.lastCrystal || !s.gap || (s.ordinarySinceCrystal ≥ 2 && s.afterCrystalOccupied)) = true ↔
      ∀ l, LastCrystal col i l → HasGap col l i → col (l + 1) ≠ .empty ∧ HasSeparators col l i := by
    constructor
    · intro accepted l last gap
      have crystal := ok.crystal.mpr ⟨l, last⟩
      have ⟨hasGap, _, pair, above⟩ := ok.interval l last
      obtain ⟨k, lk, ki, _⟩ := (show HasGap col l i from gap)
      have check : 2 ≤ s.ordinarySinceCrystal ∧ s.afterCrystalOccupied = true := by
        simpa [crystal, hasGap.mpr gap] using accepted
      exact ⟨(above (by omega)).mp check.2, pair.mp check.1⟩
    · intro holds
      by_cases found : s.lastCrystal = true
      · obtain ⟨l, last⟩ := ok.crystal.mp found
        obtain ⟨hasGap, _, pair, above⟩ := ok.interval l last
        by_cases gap : HasGap col l i
        · obtain ⟨k, lk, ki, _⟩ := (show HasGap col l i from gap)
          obtain ⟨near, two⟩ := holds l last gap
          simp [found, hasGap.mpr gap, pair.mpr two, (above (by omega)).mpr near]
        · have h : s.gap = false := by cases v : s.gap <;> simp_all
          simp [found, h]
      · cases h : s.lastCrystal <;> simp_all
  cases role : col i <;> simp [acceptsColumn, columnAccepts, role, previous, foot, pins, bridge, and_assoc]

private theorem scanColumn_iff (col : Nat → Role) (i len : Nat) (s : ColumnScan) (ok : ColumnState col i s) :
    scanColumn s ((List.range' i len).map col) = true ↔ ∀ k, i ≤ k → k < i + len → columnAccepts col k := by
  induction len generalizing i s with
  | zero => simp [scanColumn]; intro k lo hi; omega
  | succ len ih =>
    rw [List.range'_succ, List.map_cons, scanColumn, Bool.and_eq_true_iff, acceptsColumn_iff col i s ok]
    rw [ih (i + 1) _ (advanceColumnState col i s ok)]
    constructor
    · rintro ⟨head, tail⟩ k lower upper
      by_cases eq : k = i
      · simpa [eq] using head
      · exact tail k (by omega) (by omega)
    · intro accepts
      exact ⟨accepts i (by omega) (by omega), fun k lo hi => accepts k (by omega) (by omega)⟩

private theorem successive_bridge (col : Nat → Role) (cap : Nat)
    (successive : ∀ i < cap, col i = .C → ∀ l, LastCrystal col i l → HasGap col l i →
      col (l + 1) ≠ .empty ∧ HasSeparators col l i) :
    ∀ l i, l < i → i < cap → col l = .C → col i = .C → HasGap col l i →
      col (l + 1) ≠ .empty ∧ HasSeparators col l i := by
  have prove (d : Nat) : ∀ l i, i - l = d → l < i → i < cap → col l = .C → col i = .C →
      HasGap col l i → col (l + 1) ≠ .empty ∧ HasSeparators col l i := by
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro l i diff li inCap low high gap
      by_cases last : LastCrystal col i l
      · exact successive i inCap high l last gap
      have splits : ∃ m, l < m ∧ m < i ∧ col m = .C := by
        apply Classical.byContradiction
        intro none
        exact last ⟨li, low, fun m lm mi h => none ⟨m, lm, mi, h⟩⟩
      obtain ⟨m, lm, mi, middle⟩ := splits
      have left := ih (m - l) (by omega) l m rfl lm (by omega) low middle
      have right := ih (i - m) (by omega) m i rfl mi inCap middle high
      obtain ⟨k, lk, ki, gone⟩ := gap
      by_cases km : k < m
      · obtain ⟨near, a, b, la, ab, bm, nA, nB⟩ := left ⟨k, lk, km, gone⟩
        exact ⟨near, a, b, la, ab, by omega, nA, nB⟩
      have mk : m < k := by
        apply Nat.lt_of_le_of_ne (by omega)
        intro eq; rw [← eq, middle] at gone; contradiction
      obtain ⟨_, a, b, ma, ab, bi, nA, nB⟩ := right ⟨k, mk, ki, gone⟩
      refine ⟨?_, a, b, by omega, ab, bi, nA, nB⟩
      intro firstEmpty
      by_cases eq : l + 1 = m
      · rw [eq, middle] at firstEmpty; contradiction
      exact (left ⟨l + 1, by omega, by omega, firstEmpty⟩).1 firstEmpty
  exact fun l i => prove (i - l) l i rfl

/-- If a crystal has empty space immediately below it, its nearest lower occupied cell is ordinary. -/
def CrystalLowerStop (raw : Raw n Role) (cap : Nat) : Prop :=
  ∀ z < cap, ∀ q : Fin n, raw ⟨z, q⟩ = .C → 0 < z → raw ⟨z - 1, q⟩ = .empty →
    ∃ t < z, raw ⟨t, q⟩ = .N ∧ ∀ s, t < s → s < z → raw ⟨s, q⟩ = .empty

theorem admissible_iff_column_rules (x : Skeleton c) : A x ↔
    supportedPins (Grid.raw .empty x) c.H = true ∧ Q x ∧
      CrystalLowerStop (Grid.raw .empty x) c.H ∧ CrystalBridge (Grid.raw .empty x) c.H := by
  let raw := Grid.raw Role.empty x
  let col (q : Fin c.n) (t : Nat) := raw ⟨t, q⟩
  have asRange (q : Fin c.n) : ((List.finRange c.H).map fun z => x z q) = (List.range' 0 c.H).map (col q) := by
    apply List.ext_getElem
    · simp
    · intro t left right
      simp only [List.length_map, List.length_finRange] at left
      simp [col, raw, Grid.raw, left]
  have byColumn : A x ↔ ∀ q z, z < c.H → columnAccepts (col q) z := by
    unfold A
    constructor
    · intro scans q z bound
      have good := scans q
      rw [asRange q] at good
      exact (scanColumn_iff (col q) 0 c.H {} (emptyColumnState _)).mp good z (by omega) (by omega)
    · intro good q
      rw [asRange q]
      exact (scanColumn_iff (col q) 0 c.H {} (emptyColumnState _)).mpr (fun z _ bound => good q z (by omega))
  rw [byColumn, supportedPins_iff]
  constructor
  · intro accepted
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z _ q pin bound
      rcases (accepted q (z + 1) bound).1 pin with zero | blocked
      · omega
      · exact blocked
    · intro z hz q crystal t ht pin y hy
      have pref := ((accepted q z hz).2 crystal).1 t ht pin
      rcases Nat.eq_or_lt_of_le hy with eq | below
      · simpa [eq] using pin
      · exact pref y below
    · intro z hz q crystal pos gap
      rcases ((accepted q z hz).2 crystal).2.1 with zero | near | support
      · omega
      · exact False.elim (near gap)
      · exact support
    · intro q
      exact successive_bridge (col q) c.H (fun i hi crystal => ((accepted q i hi).2 crystal).2.2)
  · rintro ⟨needles, pinPrefix, lowerStop, bridge⟩ q z bound
    refine ⟨?_, ?_⟩
    · intro pin
      by_cases zero : z = 0
      · exact Or.inl zero
      · obtain ⟨pred, rfl⟩ : ∃ t, z = t + 1 := ⟨z - 1, by omega⟩
        exact Or.inr (needles pred (by omega) q pin bound)
    · intro crystal
      refine ⟨fun t ht pin y hy => pinPrefix z bound q crystal t ht pin y (by omega), ?_, ?_⟩
      · by_cases zero : z = 0
        · exact Or.inl zero
        by_cases gap : col q (z - 1) = .empty
        · exact Or.inr (Or.inr (lowerStop z bound q crystal (by omega) gap))
        · exact Or.inr (Or.inl gap)
      · intro l last gap
        exact bridge q l z last.1 bound last.2.1 crystal gap

theorem spatialMake_implies_A (x : Skeleton c) (made : SpatialMake x) : A x := by
  apply (admissible_iff_column_rules x).mpr
  refine ⟨spatialMake_supportedPins x made, spatialMake_Q x made, ?_, spatialMake_crystalBridge x made⟩
  intro z hz q crystal pos gap
  rcases spatialMake_crystalFoot x made z hz q crystal pos with near | pins | ordinary
  · rw [gap] at near; contradiction
  · have pin := pins (z - 1) (by omega)
    rw [gap] at pin; contradiction
  · exact ordinary

theorem make_implies_A (x : Shape c) (made : Make x) : A (erase x) :=
  spatialMake_implies_A _ (make_erase x made)

end TMAM
