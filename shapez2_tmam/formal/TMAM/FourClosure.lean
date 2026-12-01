import TMAM.RuleA

namespace TMAM

private theorem frontHalfAdjacent :
    ∀ a b : Fin 4, a ≠ b → Side.front.keeps a = true → Side.front.keeps b = true →
      ringAdjacent a b = true := by
  decide +kernel

private theorem backHalfAdjacent :
    ∀ a b : Fin 4, a ≠ b → Side.back.keeps a = true → Side.back.keeps b = true →
      ringAdjacent a b = true := by
  decide +kernel

/-- The same-layer non-pin cells of one four-quadrant half belong to one adhesion group. -/
theorem four_half_row_connected (x : Raw 4 Role) (side : Side) (z : Nat) (a b : Fin 4)
    (different : a ≠ b) (inHalfA : side.keeps a = true) (inHalfB : side.keeps b = true)
    (liveA : x ⟨z, a⟩ ≠ .empty) (liveB : x ⟨z, b⟩ ≠ .empty)
    (notPinA : x ⟨z, a⟩ ≠ .P) (notPinB : x ⟨z, b⟩ ≠ .P) :
    connected x ⟨z, a⟩ ⟨z, b⟩ = true := by
  have adjacent : ringAdjacent a b = true := by
    cases side with
    | front => exact frontHalfAdjacent a b different inHalfA inHalfB
    | back => exact backHalfAdjacent a b different inHalfA inHalfB
  simp [connected, adjacent, liveA, liveB, notPinA, notPinB]

/-- Opposite columns cover all other columns by horizontal adjacency. -/
theorem four_opposite_cover :
    ∀ a b q : Fin 4, (a.val + 2) % 4 = b.val → q ≠ a → q ≠ b →
      ringAdjacent q a = true ∧ ringAdjacent q b = true := by
  decide +kernel

/-- A suspended ring can use a second crystal spine to reach a pin.
    Raising the shape removes that spine while preserving the ring. -/
def fourPinCounterexample : Skeleton ⟨4, 7, by decide, by decide⟩ := fun z q =>
  match z.val, q.val with
  | 0, 3 => .N
  | 1, 0 | 2, 0 | 3, 0 | 4, 0 | 5, 0 | 5, 2 | 6, 2 => .C
  | 1, 1 | 1, 2 | 2, 2 | 3, 1 | 3, 2 | 5, 1 => .N
  | 4, 2 => .P
  | _, _ => .empty

theorem four_pin_K_counterexample : K fourPinCounterexample ∧ ¬ K (pin spatial fourPinCounterexample) := by
  unfold K
  decide +kernel

theorem four_pin_counterexample_not_make : ¬ SpatialMake fourPinCounterexample := by
  intro made
  have foot := spatialMake_crystalFoot _ made 1 (by decide) ⟨0, by decide⟩ (by decide +kernel) (by decide)
  rcases foot with near | pins | ⟨t, ht, ordinary, _⟩
  · change Role.empty = Role.C at near
    contradiction
  · have bottom := pins 0 (by decide)
    change Role.empty = Role.P at bottom
    contradiction
  · obtain rfl : t = 0 := by omega
    change Role.empty = Role.N at ordinary
    contradiction

private theorem four_nonadjacent_opposite :
    ∀ a b : Fin 4, a ≠ b → ringAdjacent a b = false → (a.val + 2) % 4 = b.val := by
  decide +kernel

private theorem four_opposite_not_adjacent :
    ∀ a b : Fin 4, (a.val + 2) % 4 = b.val → ringAdjacent a b = false := by
  decide +kernel

private theorem four_not_self_adjacent : ∀ a : Fin 4, ringAdjacent a a = false := by
  decide +kernel

def FourFusionBarrier (raw : Raw 4 Role) (g : Group 4) (level : Nat) : Prop :=
  (∃ a b d : Fin 4, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
    (⟨level, a⟩ : Site 4) ∈ g ∧ (⟨level, b⟩ : Site 4) ∈ g ∧ (⟨level, d⟩ : Site 4) ∈ g) ∨
  (∃ a b : Fin 4, (a.val + 2) % 4 = b.val ∧
    (⟨level, a⟩ : Site 4) ∈ g ∧ (⟨level, b⟩ : Site 4) ∈ g ∧ raw ⟨level, a⟩ = .C ∧ raw ⟨level, b⟩ = .C)

theorem cycle_crosses_support_layer (raw : Raw n Role) (height : Nat) (ring : List (Group n))
    (nonempty : ring ≠ []) (maximal : ∀ g ∈ ring, g ∈ adhesionGroups raw height)
    (cycle : ∀ g ∈ ring, ∃ h ∈ ring, supportEdge g h = true) :
    ∃ g ∈ ring, ∃ h ∈ ring, g ≠ h ∧ ∃ v ∈ h, ∃ r : Fin n,
      (⟨v.z, r⟩ : Site n) ∈ g ∧ (⟨v.z + 1, r⟩ : Site n) ∈ g ∧ (⟨v.z + 1, v.q⟩ : Site n) ∈ g ∧
      raw ⟨v.z, r⟩ = .C ∧ raw ⟨v.z + 1, r⟩ = .C := by
  let levels := ring.flatten.map Site.z
  have hasLevel : levels ≠ [] := by
    obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil ring nonempty
    obtain ⟨p, hp⟩ := adhesionGroup_has_site raw height (maximal g hg)
    have pLayer : p.z ∈ levels := List.mem_map.mpr ⟨p, List.mem_flatten.mpr ⟨g, hg, hp⟩, rfl⟩
    intro blank
    rw [blank] at pLayer
    simp at pLayer
  have minimum := List.min?_eq_some_min hasLevel
  obtain ⟨p, hp, minP⟩ := List.mem_map.mp (List.min?_mem minimum)
  obtain ⟨g, hg, inG⟩ := List.mem_flatten.mp hp
  have least (s : Site n) {h : Group n} (hh : h ∈ ring) (inH : s ∈ h) : p.z ≤ s.z := by
    rw [minP]
    exact (List.min?_eq_some_iff.mp minimum).2 _ (List.mem_map.mpr ⟨s, List.mem_flatten.mpr ⟨h, hh, inH⟩, rfl⟩)
  obtain ⟨h, hh, edge⟩ := cycle g hg
  obtain ⟨different, contact⟩ := Bool.and_eq_true_iff.mp edge
  have apart : g ≠ h := by simpa using different
  obtain ⟨u, hu, inner⟩ := List.any_eq_true.mp contact
  obtain ⟨v, hv, lower⟩ := List.any_eq_true.mp inner
  have col : u.q = v.q := beq_iff_eq.mp (Bool.and_eq_true_iff.mp lower).1
  have uz : u.z = v.z + 1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp lower).2
  let layer := v.z + 1
  have uEq : (⟨layer, v.q⟩ : Site n) = u := by
    cases u
    exact (congrArg (fun z => Site.mk z _) uz.symm).trans (congrArg (Site.mk _) col.symm)
  have atU : (⟨layer, v.q⟩ : Site n) ∈ g := uEq.symm ▸ hu
  obtain ⟨r, acrossLow, acrossHigh, lowCrystal, highCrystal⟩ :=
    adhesionGroup_crosses_level raw height v.z (maximal g hg) inG hu (least v hh hv) (by omega)
  exact ⟨g, hg, h, hh, apart, v, hv, r, acrossLow, acrossHigh, atU, lowCrystal, highCrystal⟩

theorem four_ring_fusion_barrier (raw : Raw 4 Role) (height : Nat) (ring : List (Group 4))
    (nonempty : ring ≠ []) (maximal : ∀ g ∈ ring, g ∈ adhesionGroups raw height)
    (nonpin : ∀ g ∈ ring, ∀ p ∈ g, raw p ≠ .P)
    (cycle : ∀ g ∈ ring, ∃ h ∈ ring, supportEdge g h = true) :
    ∃ g ∈ ring, ∃ level < height, FourFusionBarrier raw g level ∧
      (∃ q, (⟨level, q⟩ : Site 4) ∈ g ∧ raw ⟨level, q⟩ = .C) ∧
      ∀ q, (⟨level, q⟩ : Site 4) ∉ g →
        ∃ r, (⟨level, r⟩ : Site 4) ∈ g ∧ raw ⟨level, r⟩ = .C ∧ ringAdjacent q r = true := by
  obtain ⟨g, hg, h, hh, apart, v, hv, r, acrossLow, acrossHigh, atU, lowCrystal, highCrystal⟩ :=
    cycle_crosses_support_layer raw height ring nonempty maximal cycle
  let layer := v.z + 1
  have rDiff : v.q ≠ r := by
    intro equal
    have same : (⟨v.z, r⟩ : Site 4) = v := by cases v; exact congrArg (Site.mk _) equal.symm
    exact apart (adhesionGroups_eq_of_shared raw height (maximal g hg) (maximal h hh) (same ▸ acrossLow) hv)
  have rFar : ringAdjacent v.q r = false := by
    cases adjacent : ringAdjacent v.q r with
    | false => rfl
    | true =>
      let s : Site 4 := ⟨v.z, r⟩
      have nz := (occupied_iff raw height v).mp (adhesionGroups_occupied raw height (maximal h hh) hv) |>.2
      have noPin := nonpin h hh v hv
      have bond : connected raw v s = true := by
        have same : v = (⟨v.z, v.q⟩ : Site 4) := by cases v; rfl
        conv => lhs; arg 2; rw [same]
        simp [connected, s, lowCrystal, nz, noPin, adjacent]
      have src := adhesionGroups_occupied raw height (maximal h hh) hv
      have dst := adhesionGroups_occupied raw height (maximal g hg) acrossLow
      have inside := adhesionGroups_closed raw height (maximal g hg) acrossLow
        (.step src bond (.seed dst (by simp [s])))
      exact False.elim (apart (adhesionGroups_eq_of_shared raw height (maximal g hg) (maximal h hh) inside hv))
  have opposite := four_nonadjacent_opposite v.q r rDiff rFar
  have belowCap : layer < height := (occupied_iff _ _ _).mp
    (adhesionGroups_occupied _ _ (maximal g hg) acrossHigh) |>.1
  refine ⟨g, hg, layer, belowCap, ?_, ⟨r, acrossHigh, highCrystal⟩, ?_⟩
  · by_cases isCrystal : raw ⟨layer, v.q⟩ = .C
    · exact Or.inr ⟨v.q, r, opposite, atU, acrossHigh, isCrystal, highCrystal⟩
    · apply Or.inl
      change raw ⟨v.z + 1, v.q⟩ ≠ .C at isCrystal
      have path := adhesionGroups_connectedIn raw height (maximal g hg) atU acrossHigh
      cases path with
      | seed _ eq =>
        exact False.elim (rDiff (congrArg Site.q (of_decide_eq_true eq)))
      | @step _ next start bond rest =>
        have inside := adhesionGroups_closed raw height (maximal g hg) atU
          (.step (reaches_domain rest) (connected_symmetric raw _ _ ▸ bond) (.seed start (by simp)))
        have sameLayer : layer = next.z := by
          simp [connected, isCrystal] at bond
          exact bond.1.2
        have adjacency : ringAdjacent v.q next.q = true := by
          simp [connected, isCrystal] at bond
          exact bond.2
        have nextEq : (⟨layer, next.q⟩ : Site 4) = next := by cases next; exact congrArg (fun z => Site.mk z _) sameLayer
        have left : v.q ≠ next.q := fun eq => by simp [← eq, four_not_self_adjacent] at adjacency
        have right : r ≠ next.q := fun eq => by simp [← eq, rFar] at adjacency
        exact ⟨v.q, r, next.q, rDiff, left, right, atU, acrossHigh, nextEq.symm ▸ inside⟩
  · intro q outside
    have qa : q ≠ v.q := fun eq => outside (eq.symm ▸ atU)
    have qb : q ≠ r := fun eq => outside (eq.symm ▸ acrossHigh)
    exact ⟨r, acrossHigh, highCrystal, (four_opposite_cover v.q r q opposite qa qb).2⟩

theorem four_half_no_suspended_cycle (raw : Raw 4 Role) (height : Nat) (side : Side)
    (confined : ∀ p, side.keeps p.q = false → raw p = .empty) :
    NoSupportTrap (adhesionGroups raw height) (fun g => touchesGround g || touchesPin raw g) := by
  intro ring nonempty groups cycle
  by_cases seed : ∃ g ∈ ring, (touchesGround g || touchesPin raw g) = true
  · exact seed
  apply False.elim
  obtain ⟨g, hg, h, hh, apart, v, hv, r, acrossLow, _, _, crystal, _⟩ :=
    cycle_crosses_support_layer raw height ring nonempty groups cycle
  let s : Site 4 := ⟨v.z, r⟩
  have src := adhesionGroups_occupied raw height (groups h hh) hv
  have dst := adhesionGroups_occupied raw height (groups g hg) acrossLow
  have vLive := ((occupied_iff _ _ _).mp src).2
  have sLive : raw s ≠ .empty := ((occupied_iff _ _ _).mp dst).2
  have kept (p : Site 4) (nonempty : raw p ≠ .empty) : side.keeps p.q = true := by
    cases state : side.keeps p.q with
    | true => rfl
    | false => exact False.elim (nonempty (confined p state))
  have nonpin : raw v ≠ .P := fun eq => seed ⟨h, hh, Bool.or_eq_true_iff.mpr
    (Or.inr (List.any_eq_true.mpr ⟨v, hv, by simp [eq]⟩))⟩
  have asSite : (⟨v.z, v.q⟩ : Site 4) = v := by cases v; rfl
  by_cases same : v.q = r
  · have eq : s = v := by simp [s, ← same, asSite]
    exact apart (adhesionGroups_eq_of_shared raw height (groups g hg) (groups h hh) (eq ▸ acrossLow) hv)
  · have link : connected raw v s = true := by
      have hBond := four_half_row_connected raw side v.z v.q r same (kept v vLive) (kept s sLive)
        (asSite.symm ▸ vLive) sLive (asSite.symm ▸ nonpin) (by simp [crystal])
      exact asSite ▸ hBond
    have inside := adhesionGroups_closed raw height (groups g hg) acrossLow
      (.step src link (.seed dst (by simp [s])))
    exact apart (adhesionGroups_eq_of_shared raw height (groups g hg) (groups h hh) inside hv)

theorem four_cut_K (x : Skeleton c) (four : c.n = 4) (side : Side) : K (cut spatial x side) := by
  rcases c with ⟨n, H, npos, hpos⟩
  change n = 4 at four
  subst n
  let raw := Grid.raw Role.empty x
  let fusion := fusionGroups raw H
  let kept : Raw 4 Role := fun p => if side.keeps p.q then raw p else .empty
  let live := removeBroken kept fusion
  let prepared : Skeleton ⟨4, H, npos, hpos⟩ := fun z q => live ⟨z.val, q⟩
  have padded : Grid.raw .empty prepared = live := by
    funext p
    by_cases inside : p.z < H
    · rcases p with ⟨z, q⟩
      simp [Grid.raw, prepared, inside]
    · have value : kept p = .empty := by simp [kept, raw, Grid.raw, inside]
      have removed : live p = .empty := (removeBroken_eq_or_empty kept fusion p).elim (·.trans value) id
      exact (dite_eq_right inside).trans removed.symm
  have asF : cut spatial x side = spatialF prepared := by
    change collapse _ .empty id kept H fusion = spatialF prepared
    rw [collapse_spatial_prepared, spatialF, padded]
  have input : NoSuspendedPinFreeCycle prepared := by
    unfold NoSuspendedPinFreeCycle
    rw [padded]
    apply four_half_no_suspended_cycle live H side
    intro p outside
    have blank : kept p = .empty := by simp [kept, outside]
    exact (removeBroken_eq_or_empty kept fusion p).elim (·.trans blank) id
  rw [asF]
  exact (settlement_stable_of_no_cycle prepared input).1

theorem four_swap_K (a b : Skeleton c) (four : c.n = 4) (outlet : Side) : K (swap spatial a b outlet) := by
  have merge (left right : Skeleton c) : K (mergeHalves (cut spatial left .front) (cut spatial right .back)) := by
    let first := cut spatial left .front
    let second := cut spatial right .back
    let output := mergeHalves first second
    let after := Grid.raw Role.empty output
    let part (q : Fin c.n) := if Side.front.keeps q then first else second
    have owned (q : Fin c.n) : K (part q) := by
      cases side : Side.front.keeps q with
      | false => simpa [part, side, second] using four_cut_K right four .back
      | true => simpa [part, side, first] using four_cut_K left four .front
    have columnValue (p : Site c.n) : after p = Grid.raw .empty (part p.q) p := by
      cases front : Side.front.keeps p.q <;> simp [after, output, Grid.raw, mergeHalves, part, front]
    have survival (q : Fin c.n) (p : Site c.n) (live : p ∈ occupied (Grid.raw .empty (part q)) c.H) :
        p ∈ occupied after c.H ∧ after p = Grid.raw .empty (part q) p := by
      obtain ⟨within, value⟩ := (occupied_iff _ _ _).mp live
      have partLive : part q ⟨p.z, within⟩ p.q ≠ .empty := by simpa [Grid.raw, within] using value
      have agrees : part p.q = part q := by
        cases current : Side.front.keeps p.q <;> cases picked : Side.front.keeps q
        · simp [part, current, picked]
        · have gone := cut_spatial_confined left .front ⟨p.z, within⟩ p.q current
          exact False.elim (partLive (by simpa [part, picked, first] using gone))
        · have other : Side.back.keeps p.q = false := by
            have good : p.q.val < c.n / 2 := of_decide_eq_true current
            simp [Side.keeps, show ¬c.n / 2 ≤ p.q.val by omega]
          have gone := cut_spatial_confined right .back ⟨p.z, within⟩ p.q other
          exact False.elim (partLive (by simpa [part, picked, second] using gone))
        · simp [part, current, picked]
      have same := (columnValue p).trans (congrArg (fun x => Grid.raw .empty x p) agrees)
      exact ⟨(occupied_iff _ _ _).mpr ⟨within, same.symm ▸ value⟩, same⟩
    have membership (p : Site c.n) (present : p ∈ occupied after c.H) :
        p ∈ occupied (Grid.raw .empty (part p.q)) c.H := by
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
      exact controllable_walk_in (part p.q) (owned p.q) after c.H (survival p.q) (membership p present)
  cases outlet with
  | front => exact merge a b
  | back => exact merge b a

private theorem crystallize_solid_columns (x : Skeleton c) (color : Color) (z : Fin c.H) (q : Fin c.n)
    (_positive : 0 < z.val) (present : crystallize spatial color x z q ≠ .empty) :
    crystallize spatial color x ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ q ≠ .empty := by
  let raw := Grid.raw Role.empty x
  let atHeight (t : Nat) := (occupied raw c.H).any (fun p => t ≤ p.z)
  have result (t : Fin c.H) (q : Fin c.n) :
      crystallize spatial color x t q =
        if atHeight t.val && (x t q == .empty || x t q == .P) then .C else x t q := rfl
  rw [result] at present
  have high : atHeight z.val = true := by
    split at present
    · rename_i fills
      cases h : atHeight z.val with
      | false => rw [h] at fills; contradiction
      | true => rfl
    · have live : (⟨z.val, q⟩ : Site c.n) ∈ occupied raw c.H :=
        (occupied_iff _ _ _).mpr ⟨z.isLt, by simpa [raw, Grid.raw, z.isLt] using present⟩
      exact List.any_eq_true.mpr ⟨_, live, by simp⟩
  obtain ⟨p, hp, level⟩ := List.any_eq_true.mp high
  have filled : atHeight (z.val - 1) = true :=
    List.any_eq_true.mpr ⟨p, hp, by simp at level ⊢; omega⟩
  rw [result, filled]
  cases x ⟨z.val - 1, _⟩ q <;> decide

theorem crystallize_grounded (x : Skeleton c) (color : Color) : G (crystallize spatial color x) :=
  solid_columns_grounded _ (crystallize_solid_columns x color)

/-- The manufactured-input pin case is the remaining premise of the four-column induction. -/
theorem four_closure_K_of_pin (four : c.n = 4)
    (pinCase : ∀ x : Skeleton c, SpatialMake x → K x → K (pin spatial x))
    (x : Skeleton c) (made : SpatialMake x) : K x := by
  induction made with
  | @base grid base =>
    apply grounded_controllable
    apply crystal_free_make_grounded _ (.base base)
    intro z q crystal
    rcases base.2 z q with gone | ordinary
    · exact Role.noConfusion (crystal.symm.trans gone)
    · exact Role.noConfusion (crystal.symm.trans ordinary.2)
  | @unary grid op made _ ih =>
    cases op with
    | rotate turns => exact controllable_rotate grid turns ih
    | paint _ => exact ih
    | cut side => exact four_cut_K grid four side
    | crystallize color => exact grounded_controllable _ (crystallize_grounded grid color)
    | pin => exact pinCase grid made ih
  | @binary x y op _ _ _ ihX _ =>
    cases op with
    | stack => exact stack_preserves_K x y ihX
    | swap side => exact four_swap_K x y four side

private theorem fusion_connected (raw : Raw n Role) (height : Nat) {g : Group n}
    (group : g ∈ fusionGroups raw height) {a b : Site n} (ha : a ∈ g) (hb : b ∈ g) :
    ConnectedIn ((sites n height).filter fun p => raw p == .C) (fused raw) a b := by
  let cells := (sites n height).filter fun p => raw p == .C
  obtain ⟨seed, _, identity⟩ := components_seed cells (fused raw) group
  subst g
  have start : ConnectedIn cells (fused raw) a seed := (reach_iff _ _ _ _).mp ha
  have finish : ConnectedIn cells (fused raw) b seed := (reach_iff _ _ _ _).mp hb
  exact connectedIn_trans start (connectedIn_symm (fun p q h => fused_symmetric raw p q ▸ h) finish)

private theorem fusion_meets_layer (raw : Raw n Role) (height row : Nat) {g : Group n}
    (group : g ∈ fusionGroups raw height) {a b : Site n} (ha : a ∈ g) (hb : b ∈ g)
    (below : a.z ≤ row) (above : row ≤ b.z) : ∃ p ∈ g, p.z = row := by
  have path := fusion_connected raw height group ha hb
  unfold ConnectedIn at path
  clear hb
  induction path with
  | seed _ atB =>
    have level := congrArg Site.z (of_decide_eq_true atB)
    exact ⟨_, ha, by omega⟩
  | @step p q inside edge tail ih =>
    by_cases eq : p.z = row
    · exact ⟨p, ha, eq⟩
    have next : q.z ≤ row := by
      have bond := (Bool.and_eq_true_iff.mp edge).2
      simp only [connected, Bool.or_eq_true_iff, Bool.and_eq_true_iff, beq_iff_eq] at bond
      rcases bond with ⟨_, up | down⟩ | ⟨⟨_, same⟩, _⟩ <;> omega
    have valid : q.z < height := by
      have site := (List.mem_filter.mp (reaches_domain tail)).1
      obtain ⟨z, zi, rowMem⟩ := List.mem_flatMap.mp site
      obtain ⟨k, _, same⟩ := List.mem_map.mp rowMem
      have atZ : z = q.z := congrArg Site.z same
      exact atZ ▸ List.mem_range.mp zi
    exact ih (fusionGroups_closed_at_edge raw height group ha valid (fused_symmetric raw p q ▸ edge)) next

/-- A surviving barrier row blocks top-triggered crystal removal from reaching that row or lower rows. -/
theorem pin_barrier_blocks_deletion (c : Config) (raw : Raw c.n Role) (row : Nat) (g : Group c.n)
    (rowBelowTop : row < c.H - 1)
    (survives : ∀ p ∈ g, p.z = row → ∀ f ∈ pinBroken c raw, p ∉ f)
    (covers : ∀ q : Fin c.n, (⟨row, q⟩ : Site c.n) ∉ g →
      ∃ a : Fin c.n, (⟨row, a⟩ : Site c.n) ∈ g ∧ raw ⟨row, a⟩ = .C ∧ ringAdjacent q a = true)
    (p : Site c.n) (below : p.z ≤ row) : ∀ f ∈ pinBroken c raw, p ∉ f := by
  intro f broken member
  obtain ⟨fusion, top⟩ := List.mem_filter.mp broken
  obtain ⟨b, hb, topLevel⟩ := List.any_eq_true.mp top
  have level : b.z = c.H - 1 := by simpa using topLevel
  obtain ⟨r, hr, atRow⟩ := fusion_meets_layer raw c.H row fusion member hb below (by omega)
  rcases r with ⟨z, q⟩
  change z = row at atRow
  subst z
  by_cases hit : (⟨row, q⟩ : Site c.n) ∈ g
  · exact survives _ hit rfl f broken hr
  obtain ⟨a, ha, crystal, adjacent⟩ := covers q hit
  have deleted := fusionGroups_sites_crystal raw c.H fusion hr
  have adjacency : ringAdjacent a q = true := by
    simp only [ringAdjacent] at adjacent ⊢
    simpa only [Bool.or_comm] using adjacent
  have bond : fused raw ⟨row, a⟩ ⟨row, q⟩ = true := by simp [fused, connected, crystal, deleted, adjacency]
  exact survives _ ha rfl f broken (fusionGroups_closed_at_edge raw c.H fusion hr (by change row < c.H; omega) bond)

theorem four_pin_bad_barrier {H : Nat} {heightPositive : 0 < H}
    (x : Skeleton ⟨4, H, by decide, heightPositive⟩) (fails : ¬ K (pin spatial x)) :
    let raw := Grid.raw Role.empty x
    let input := pinInput spatial x
    ∃ g ∈ stationaryGroups (adhesionGroups input H), ∃ row < H, 0 < row ∧ FourFusionBarrier input g row ∧
      ¬ Reaches (stationaryGroups (adhesionGroups input H)) supportEdge
        (fun h => touchesGround h || touchesPin input h) g ∧
      (∃ q, (⟨row, q⟩ : Site 4) ∈ g ∧ input ⟨row, q⟩ = .C) ∧
      ∀ p : Site 4, p.z < row → ∀ f : Group 4, f ∈ pinBroken (⟨4, H, by decide, heightPositive⟩ : Config) raw → p ∉ f := by
  let c : Config := ⟨4, H, by decide, heightPositive⟩
  let raw := Grid.raw Role.empty x
  let input := pinInput spatial x
  let groups := adhesionGroups input H
  let seed := fun h => touchesGround h || touchesPin input h
  let approached := supportReach (stationaryGroups groups) seed
  let bad := (stationaryGroups groups).filter fun g => !decide (g ∈ approached)
  have inBad (g : Group 4) : g ∈ bad ↔ g ∈ stationaryGroups groups ∧ g ∉ approached := by simp [bad]
  have named (q : Fin 4) (z : Nat) (pos : 0 < z) (live : input ⟨z, q⟩ ≠ .empty) :
      input ⟨z, q⟩ = raw ⟨z - 1, q⟩ ∧ ∀ f ∈ pinBroken c raw, (⟨z - 1, q⟩ : Site 4) ∉ f := by
    cases z with
    | zero => omega
    | succ z =>
      change (if z < H - 1 && !(pinBroken c raw).any (·.contains ⟨z, q⟩) then raw ⟨z, q⟩ else .empty) ≠ .empty at live
      split at live
      · rename_i passed
        have intact : ((pinBroken c raw).any (·.contains ⟨z, q⟩)) = false := by
          cases erase : (pinBroken c raw).any (·.contains ⟨z, q⟩) with
          | false => rfl
          | true => rw [erase] at passed; simp at passed
        constructor
        · change (if z < H - 1 && !(pinBroken c raw).any (·.contains ⟨z, q⟩) then raw ⟨z, q⟩ else .empty) = _
          rw [ite_eq_left passed]; rfl
        · intro f hf member
          have erased : (pinBroken c raw).any (·.contains ⟨z, q⟩) = true := List.any_eq_true.mpr ⟨f, hf, by simpa using member⟩
          rw [intact] at erased; contradiction
      · contradiction
  have badPresent : bad ≠ [] := by
    intro none
    let y : Skeleton c := fun z q => input ⟨z.val, q⟩
    have bounded : Grid.raw .empty y = input := by
      funext p
      by_cases within : p.z < H
      · have hit : p.z < c.H := within
        simp [Grid.raw, y, hit]
        cases p; rfl
      · have missed : ¬p.z < c.H := within
        have outside : H ≤ p.z := by omega
        rcases p with ⟨z, q⟩
        change H ≤ z at outside
        cases z with
        | zero => omega
        | succ z =>
          have above : ¬ z < H - 1 := by omega
          simp [Grid.raw, missed, input, pinInput, above, spatial]
    have output : pin spatial x = spatialF y := by unfold spatialF; rw [bounded]; rfl
    apply fails
    rw [output]
    apply controllable_of_walks _ (spatialF_supported_pins y)
    intro p live
    apply spatialF_walk_of_fixed_paths y true _ live
    rw [bounded]
    intro g hg
    have reached : g ∈ approached := by
      apply Classical.byContradiction
      intro absent
      have inEmpty := (inBad g).mpr ⟨hg, absent⟩
      simp [none] at inEmpty
    have path := (reach_iff (stationaryGroups groups) supportEdge seed g).mp reached
    simpa only [group_support_seed, Bool.true_and] using path
  have inGroups (g : Group 4) (hg : g ∈ bad) : g ∈ groups := stationaryGroups_subset _ ((inBad g).mp hg).1
  have nonSeed (g : Group 4) (hg : g ∈ bad) : seed g ≠ true := fun yes =>
    (inBad g).mp hg |>.2 ((reach_iff (stationaryGroups groups) supportEdge seed g).mpr
      (.seed ((inBad g).mp hg).1 yes))
  have successor (g : Group 4) (hg : g ∈ bad) : ∃ b ∈ bad, supportEdge g b = true := by
    obtain ⟨fixed, miss⟩ := (inBad g).mp hg
    rcases stationaryGroups_supported _ fixed with ground | ⟨b, hb, apart, edge⟩
    · exact False.elim (nonSeed g hg (by simp [seed, ground]))
    · have link : supportEdge g b = true := by simp [supportEdge, apart, edge]
      exact ⟨b, (inBad b).mpr ⟨hb, fun hit => miss ((reach_iff _ _ _ _).mpr
        (.step fixed link ((reach_iff _ _ _ _).mp hit)))⟩, link⟩
  obtain ⟨g, hg, row, bound, barrier, crystal, covers⟩ := four_ring_fusion_barrier input H bad badPresent inGroups
    (fun g hg p hp pin => nonSeed g hg (Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨p, hp, by simp [pin]⟩)))) successor
  obtain ⟨q, member, role⟩ := crystal
  have pos : 0 < row := by
    apply Nat.pos_of_ne_zero
    intro zero
    exact nonSeed g hg (Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr ⟨_, member, by simp [zero]⟩)))
  refine ⟨g, ((inBad g).mp hg).1, row, bound, pos, barrier, fun route => (inBad g).mp hg |>.2
    ((reach_iff _ _ _ _).mpr route), ⟨q, member, role⟩, ?_⟩
  let original := g.map fun s => {s with z := s.z - 1}
  have mapRow (q : Fin 4) : (⟨row - 1, q⟩ : Site 4) ∈ original ↔ (⟨row, q⟩ : Site 4) ∈ g := by
    constructor
    · intro hit
      obtain ⟨s, hs, eq⟩ := List.mem_map.mp hit
      have high := congrArg Site.z eq
      have col := congrArg Site.q eq
      obtain ⟨z, a⟩ := s
      change z - 1 = row - 1 at high
      change a = q at col
      have notGround : z ≠ 0 := fun zero => nonSeed g hg (Bool.or_eq_true_iff.mpr
        (Or.inl (List.any_eq_true.mpr ⟨_, hs, by simp [zero]⟩)))
      have step : z = row := by omega
      subst z; subst a; exact hs
    · intro hit
      exact List.mem_map.mpr ⟨_, hit, rfl⟩
  intro p below
  refine pin_barrier_blocks_deletion c raw (row - 1) original (by change row - 1 < H - 1; omega) ?_ ?_ p (by omega)
  · intro p hp atRow
    obtain ⟨k, a⟩ := p
    change k = row - 1 at atRow
    subst k
    have atInput := (mapRow a).mp hp
    have live := (occupied_iff _ _ _).mp (adhesionGroups_occupied input H (inGroups g hg) atInput) |>.2
    exact (named a row pos live).2
  · intro a outside
    obtain ⟨b, hb, cRole, adjacent⟩ := covers a (fun hit => outside ((mapRow a).mpr hit))
    exact ⟨b, (mapRow b).mpr hb, ((named b row pos (by simp [cRole])).1).symm.trans cRole, adjacent⟩

/-- Operations at which the support history can restart with one- or two-column pieces. -/
inductive SupportRoot : Skeleton c → Prop where
  | base : Base spatial x → SupportRoot x
  | cut : SupportRoot (cut spatial x side)
  | swap : SupportRoot (swap spatial x y side)
  | crystallize : SupportRoot (crystallize spatial color x)

/-- The tail follows the lower stack input and tracks physical shifts and rotations. -/
inductive SupportTail : Skeleton c → Skeleton c → Prop where
  | root : SupportTail x x
  | stack : SupportTail x y → SupportTail x (stack spatial y upper)
  | pin : SupportTail x y → SupportTail x (pin spatial y)
  | rotate : SupportTail x y → SupportTail x (rotate y turns)

theorem supportRoot_four_K {c : Config} {x : Skeleton c} (four : c.n = 4) (root : SupportRoot x) : K x := by
  cases root with
  | base hb =>
    apply grounded_controllable
    apply crystal_free_make_grounded _ (.base hb)
    intro z q crystal
    rcases hb.2 z q with gone | ordinary
    · exact Role.noConfusion (crystal.symm.trans gone)
    · exact Role.noConfusion (crystal.symm.trans ordinary.2)
  | cut => exact four_cut_K _ four _
  | swap => exact four_swap_K _ _ four _
  | crystallize => exact grounded_controllable _ (crystallize_grounded _ _)

theorem spatialMake_supportTail (x : Skeleton c) (made : SpatialMake x) :
    ∃ r : Skeleton c, SpatialMake r ∧ SupportRoot r ∧ SupportTail r x := by
  induction made with
  | @base grid base => exact ⟨grid, .base base, .base base, .root⟩
  | @unary grid op legal used ih =>
    cases op with
    | paint _ => exact ih
    | cut side => exact ⟨cut spatial grid side, .unary (.cut side) legal used, .cut, .root⟩
    | crystallize color => exact ⟨crystallize spatial color grid, .unary (.crystallize color) legal used, .crystallize, .root⟩
    | rotate turns =>
      obtain ⟨r, madeRoot, root, tail⟩ := ih
      exact ⟨r, madeRoot, root, .rotate tail⟩
    | pin =>
      obtain ⟨r, madeRoot, root, tail⟩ := ih
      exact ⟨r, madeRoot, root, .pin tail⟩
  | @binary a b op legalA legalB used ih _ =>
    cases op with
    | stack =>
      obtain ⟨r, madeRoot, root, tail⟩ := ih
      exact ⟨r, madeRoot, root, .stack tail⟩
    | swap side => exact ⟨swap spatial a b side, .binary (.swap side) legalA legalB used, .swap, .root⟩

theorem pin_crystal_origin (x : Skeleton c) (p : Site c.n) (inside : p.z < c.H)
    (crystal : Grid.raw .empty (pin spatial x) p = .C) :
    0 < p.z ∧ Grid.raw .empty x {p with z := p.z - 1} = .C := by
  let raw := Grid.raw Role.empty x
  let input := pinInput spatial x
  let output := Grid.raw Role.empty (collapse c .empty id input c.H)
  change output p = .C at crystal
  have live : p ∈ occupied output c.H := (occupied_iff _ _ _).mpr ⟨inside, by simp [crystal]⟩
  obtain ⟨src, placed⟩ := collapse_has_origin c input c.H live
  have material := (collapse_read_origin c input c.H placed inside).2.symm.trans crystal
  have same := settlement_crystal_fixed input c.H [] placed material
  subst src
  rcases p with ⟨z, q⟩
  cases z with
  | zero =>
    change (if raw ⟨0, q⟩ != .empty then Role.P else .empty) = .C at material
    split at material <;> contradiction
  | succ z =>
    change (if z < c.H - 1 && !(pinBroken c raw).any (·.contains ⟨z, q⟩) then raw ⟨z, q⟩ else .empty) = .C at material
    split at material
    · exact ⟨by simp, material⟩
    · contradiction

/-- Every tail shares a uniform height shift and rotation for all surviving crystals. -/
theorem supportTail_crystal_origin {r x : Skeleton c} (tail : SupportTail r x) :
    ∃ lifts turns : Nat, ∀ (z : Fin c.H) (q : Fin c.n), x z q = .C →
      lifts ≤ z.val ∧ r ⟨z.val - lifts, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ (unturnCol q turns) = .C := by
  induction tail with
  | root => exact ⟨0, 0, fun z q crystal => ⟨by omega, by simpa [unturnCol, Nat.mod_eq_of_lt q.isLt] using crystal⟩⟩
  | @stack y upper trace ih =>
    obtain ⟨lifts, turns, old⟩ := ih
    refine ⟨lifts, turns, fun z q crystal => old z q ?_⟩
    have value := stack_crystal_from_lower spatial (by decide) y upper z q crystal
    exact value.symm.trans crystal
  | @pin y trace ih =>
    obtain ⟨lifts, turns, old⟩ := ih
    refine ⟨lifts + 1, turns, fun z q role => ?_⟩
    have source := pin_crystal_origin y ⟨z.val, q⟩ z.isLt (by simp [Grid.raw, z.isLt, role])
    have lower : z.val - 1 < c.H := Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt
    have value : y ⟨z.val - 1, lower⟩ q = .C := by simpa [Grid.raw, lower] using source.2
    have pulled := old ⟨z.val - 1, lower⟩ q value
    have shifted : lifts ≤ z.val - 1 := pulled.1
    have raised : 0 < z.val := source.1
    refine ⟨by omega, ?_⟩
    have same : z.val - 1 - lifts = z.val - (lifts + 1) := by omega
    simpa only [same] using pulled.2
  | @rotate y turns trace ih =>
    obtain ⟨lifts, oldTurns, old⟩ := ih
    refine ⟨lifts, oldTurns + turns, fun z q role => ?_⟩
    change y z (unturnCol q turns) = .C at role
    obtain ⟨under, p⟩ := old z (unturnCol q turns) role
    refine ⟨under, ?_⟩
    have same : unturnCol (unturnCol q turns) oldTurns = unturnCol q (oldTurns + turns) := by
      apply turnCol_injective (oldTurns + turns)
      calc
        _ = turnCol (turnCol (unturnCol (unturnCol q turns) oldTurns) oldTurns) turns := turnCol_add _ _ _
        _ = q := by simp only [turn_unturn]
        _ = _ := (turn_unturn _ _).symm
    simpa only [same] using p

/-- If the entire old shape survives the lift, the new bottom pins extend all support paths. -/
theorem pin_preserves_K_of_full_lift (x : Skeleton c) (controlled : K x)
    (survives : ∀ p ∈ occupied (Grid.raw .empty x) c.H, p.z + 1 < c.H ∧
      pinInput spatial x {p with z := p.z + 1} = Grid.raw .empty x p) : K (pin spatial x) := by
  let raw := Grid.raw Role.empty x
  let input := pinInput spatial x
  let y : Skeleton c := fun z q => input ⟨z.val, q⟩
  have bounded : Grid.raw .empty y = input := by
    funext p
    rcases p with ⟨z, q⟩
    by_cases within : z < c.H
    · simp [Grid.raw, y, within]
    · cases z with
      | zero => exact False.elim (within c.heightPositive)
      | succ z =>
        have above : ¬ z < c.H - 1 := by omega
        have notInside : ¬ (⟨z + 1, q⟩ : Site c.n).z < c.H := within
        simp [Grid.raw, notInside, input, pinInput, above, spatial]
  have result : pin spatial x = spatialF y := by unfold spatialF; rw [bounded]; rfl
  rw [result]
  suffices K y by rw [controllable_stable y this]; exact this
  apply controllable_of_walks y
  · rw [bounded]
    apply (supportedPins_iff _ _).mpr
    intro z row q newPin within
    have oldSite : (⟨z, q⟩ : Site c.n) ∈ occupied raw c.H := by
      refine (occupied_iff _ _ _).mpr ⟨row, ?_⟩
      change (if z < c.H - 1 && !(pinBroken c raw).any (·.contains ⟨z, q⟩) then raw ⟨z, q⟩ else .empty) = .P at newPin
      split at newPin
      · simp [newPin]
      · contradiction
    have prev := survives _ oldSite
    have material : raw ⟨z, q⟩ = .P := prev.2.symm.trans newPin
    cases z with
    | zero =>
      have ground : input ⟨0, q⟩ = .P := by
        change (if raw ⟨0, q⟩ != .empty then Role.P else .empty) = .P
        simp [material]
      simp [ground]
    | succ z =>
      have low := (supportedPins_iff raw c.H).mp (Bool.and_eq_true_iff.mp controlled).1 z (by omega) q material row
      have occupiedLow : (⟨z, q⟩ : Site c.n) ∈ occupied raw c.H := (occupied_iff _ _ _).mpr ⟨by change z < c.H; omega, low⟩
      have value : input ⟨z + 1, q⟩ = raw ⟨z, q⟩ := (survives _ occupiedLow).2
      rwa [value]
  · rw [bounded]
    let lift (p : Site c.n) : Site c.n := {p with z := p.z + 1}
    have lifted (p : Site c.n) (hp : p ∈ occupied raw c.H) : lift p ∈ occupied input c.H := by
      obtain ⟨bound, same⟩ := survives p hp
      have value : input (lift p) = raw p := same
      exact (occupied_iff _ _ _).mpr ⟨bound, fun gone => ((occupied_iff _ _ _).mp hp).2 (value.symm.trans gone)⟩
    have lower (p : Site c.n) (hp : p ∈ occupied raw c.H) (z0 : p.z = 0) :
        (⟨0, p.q⟩ : Site c.n) ∈ occupied input c.H := by
      obtain ⟨z, q⟩ := p
      change z = 0 at z0
      subst z
      have live := ((occupied_iff _ _ _).mp hp).2
      refine (occupied_iff _ _ _).mpr ⟨c.heightPositive, ?_⟩
      change (if raw ⟨0, q⟩ != .empty then Role.P else .empty) ≠ .empty
      simp [live]
    intro p hp
    rcases p with ⟨z, q⟩
    cases z with
    | zero => exact .seed hp (by simp [supportSeed])
    | succ z =>
      let old : Site c.n := ⟨z, q⟩
      have takes : old ∈ occupied raw c.H := by
        obtain ⟨within, live⟩ := (occupied_iff _ _ _).mp hp
        change z + 1 < c.H at within
        refine (occupied_iff _ _ _).mpr ⟨by change z < c.H; omega, ?_⟩
        change (if z < c.H - 1 && !(pinBroken c raw).any (·.contains ⟨z, q⟩) then raw ⟨z, q⟩ else .empty) ≠ .empty at live
        split at live
        · exact live
        · contradiction
      change Reaches (occupied input c.H) (supportWalk input) (supportSeed input true) (lift old)
      apply reaches_map (occupied raw c.H) (occupied input c.H) (supportWalk raw) (supportWalk input)
        (supportSeed raw true) (supportSeed input true) lift lifted _ _
        (controllable_walk_in x controlled raw c.H (fun p hp => ⟨hp, rfl⟩) takes)
      · intro a ha b hb edge
        have shiftedA : input (lift a) = raw a := (survives a ha).2
        have shiftedB : input (lift b) = raw b := (survives b hb).2
        simpa [supportWalk, connected, lowerStep, shiftedA, shiftedB, lift, Nat.add_right_cancel_iff] using edge
      · intro a ha seed
        by_cases atGround : a.z = 0
        · have walk : supportWalk input (lift a) ⟨0, a.q⟩ = true := by simp [supportWalk, lowerStep, lift, atGround]
          exact .step (lifted a ha) walk (.seed (lower a ha atGround) (by simp [supportSeed]))
        · have needle : raw a = .P := by simpa [supportSeed, atGround] using seed
          have newPin : input (lift a) = .P := (survives a ha).2.trans needle
          exact .seed (lifted a ha) (by simp [supportSeed, newPin])

private theorem four_pair_cover : ∀ a b q : Fin 4, a ≠ b → q ≠ a → q ≠ b →
    ringAdjacent q a = true ∨ ringAdjacent q b = true := by decide +kernel

/-- Two surviving crystals on a four-column row give the barrier independently of the other cells. -/
theorem four_pin_pair_protects_lower {H : Nat} {positive : 0 < H} (raw : Raw 4 Role) (row : Nat)
    (underTop : row < H - 1) (a b : Fin 4) (distinct : a ≠ b)
    (crystalA : raw ⟨row, a⟩ = .C) (crystalB : raw ⟨row, b⟩ = .C)
    (retained : ∀ g : Group 4, g ∈ pinBroken (⟨4, H, by decide, positive⟩ : Config) raw →
      (⟨row, a⟩ : Site 4) ∉ g ∧ (⟨row, b⟩ : Site 4) ∉ g)
    (p : Site 4) (below : p.z ≤ row) :
    ∀ g : Group 4, g ∈ pinBroken (⟨4, H, by decide, positive⟩ : Config) raw → p ∉ g := by
  let c : Config := ⟨4, H, by decide, positive⟩
  let pair : Group 4 := [⟨row, a⟩, ⟨row, b⟩]
  refine pin_barrier_blocks_deletion c raw row pair underTop ?_ ?_ p below
  · intro site hs _ f hf
    have keys := retained f hf
    simp only [pair, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact keys.1
    · exact keys.2
  · intro q outside
    have neitherA : q ≠ a := fun eq => outside (by simp [pair, eq])
    have neitherB : q ≠ b := fun eq => outside (by simp [pair, eq])
    rcases four_pair_cover a b q distinct neitherA neitherB with left | right
    · exact ⟨a, by simp [pair], crystalA, left⟩
    · exact ⟨b, by simp [pair], crystalB, right⟩

/-- A row without a vertical crystal bond separates every support route starting below it from higher levels. -/
theorem support_reaches_below_crystal_cap (raw : Raw n Role) (height row : Nat) (seed : Group n → Bool)
    (noVertical : ∀ q : Fin n, raw ⟨row, q⟩ = .C → raw ⟨row + 1, q⟩ ≠ .C)
    {g : Group n} (path : Reaches (adhesionGroups raw height) supportEdge seed g)
    {p : Site n} (hp : p ∈ g) (below : p.z ≤ row) :
    Reaches ((adhesionGroups raw height).filter fun h => h.all fun s => s.z ≤ row) supportEdge seed g := by
  let groups := adhesionGroups raw height
  let bounded := groups.filter fun h => h.all fun s => s.z ≤ row
  have contained (g : Group n) (hg : g ∈ groups) (p : Site n) (hp : p ∈ g) (below : p.z ≤ row) :
      g ∈ bounded := by
    apply List.mem_filter.mpr
    refine ⟨hg, List.all_eq_true.mpr fun s hs => ?_⟩
    apply decide_eq_true
    apply Nat.le_of_not_gt
    intro above
    obtain ⟨q, _, _, cLow, cHigh⟩ := adhesionGroup_crosses_level raw height row hg hp hs below above
    exact noVertical q cLow cHigh
  induction path generalizing p with
  | seed hg selected => exact .seed (contained _ hg p hp below) selected
  | @step g h hg link tail ih =>
    have safe := contained g hg p hp below
    have blocked := (Bool.and_eq_true_iff.mp link).2
    obtain ⟨u, hu, contacts⟩ := List.any_eq_true.mp blocked
    obtain ⟨v, hv, step⟩ := List.any_eq_true.mp contacts
    have belowU : u.z ≤ row := of_decide_eq_true (List.all_eq_true.mp (List.mem_filter.mp safe).2 _ hu)
    have drops : u.z = v.z + 1 := by simpa [lowerStep] using (Bool.and_eq_true_iff.mp step).2
    exact .step safe link (ih hv (by omega))

theorem support_reaches_below_unique_crystal (raw : Raw n Role) (height row : Nat) (seed : Group n → Bool)
    (q : Fin n) (unique : ∀ a : Fin n, raw ⟨row, a⟩ = .C → a = q)
    (atTop : raw ⟨row + 1, q⟩ ≠ .C) {g : Group n}
    (path : Reaches (adhesionGroups raw height) supportEdge seed g)
    (member : (⟨row, q⟩ : Site n) ∈ g) :
    Reaches ((adhesionGroups raw height).filter fun h => h.all fun s => s.z ≤ row) supportEdge seed g := by
  apply support_reaches_below_crystal_cap raw height row seed _ path member (Nat.le_refl _)
  intro a crystal
  rw [unique a crystal]
  exact atTop

theorem support_subset_preserve_stack (x y : Skeleton c) (U : List (Site c.n))
    (closed : SupportClosed (Grid.raw .empty x) c.H U) :
    SupportClosed (Grid.raw .empty (stack spatial x y)) c.H U ∧
      ∀ p ∈ U, Grid.raw .empty (stack spatial x y) p = Grid.raw .empty x p := by
  let input := stackInput spatial x y
  have bounded (p : Site c.n) (hp : p ∈ U) : p.z < c.H :=
    ((occupied_iff _ _ _).mp (closed.occupied p hp)).1
  have transferred : SupportClosed input (2 * c.H + 1) U := by
    apply support_subset_relabel _ _ _ _ closed
    intro p hp
    have h := bounded p hp
    have low : p.z < c.H + 1 := by omega
    have value : input p = Grid.raw .empty x p := by simp [input, stackInput, low, spatial]
    have live := ((occupied_iff _ _ _).mp (closed.occupied p hp)).2
    exact ⟨(occupied_iff _ _ _).mpr ⟨by omega, fun e => live (value.symm.trans e)⟩, value⟩
  obtain ⟨new, values⟩ := collapse_preserves_support_subset c input (2 * c.H + 1) U transferred bounded
  refine ⟨new, fun p hp => (values p hp).trans ?_⟩
  have low : p.z < c.H + 1 := by have := bounded p hp; omega
  simp [input, stackInput, low, spatial]

private def liftSupport (U : List (Site n)) : List (Site n) :=
  U.map (fun p => {p with z := p.z + 1}) ++
    (U.filter (fun p => p.z == 0)).map (fun p => ⟨0, p.q⟩)

theorem support_subset_lift_pin (x : Skeleton c) (U : List (Site c.n))
    (closed : SupportClosed (Grid.raw .empty x) c.H U)
    (retained : ∀ p ∈ U, p.z < c.H - 1 ∧ ∀ f ∈ pinBroken c (Grid.raw .empty x), p ∉ f) :
    SupportClosed (pinInput spatial x) c.H (liftSupport U) ∧
    SupportClosed (Grid.raw .empty (pin spatial x)) c.H (liftSupport U) ∧
      ∀ p ∈ liftSupport U, Grid.raw .empty (pin spatial x) p = pinInput spatial x p := by
  let raw := Grid.raw Role.empty x
  let input := pinInput spatial x
  let new := liftSupport U
  let up (p : Site c.n) : Site c.n := {p with z := p.z + 1}
  let foot (p : Site c.n) : Site c.n := ⟨0, p.q⟩
  have upMem (p : Site c.n) (hp : p ∈ U) : up p ∈ new :=
    List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have footMem (p : Site c.n) (hp : p ∈ U) (hz : p.z = 0) : foot p ∈ new :=
    List.mem_append_right _ (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simp [hz]⟩, rfl⟩)
  have value (p : Site c.n) (hp : p ∈ U) : input (up p) = raw p := by
    obtain ⟨bound, noBreak⟩ := retained p hp
    have kept : ((pinBroken c raw).any (·.contains p)) = false := by
      cases hit : (pinBroken c raw).any (·.contains p) with
      | false => rfl
      | true =>
        obtain ⟨f, hf, member⟩ := List.any_eq_true.mp hit
        exact False.elim (noBreak f hf (by simpa using member))
    cases p with
    | mk z q =>
      change (if z < c.H - 1 && !(pinBroken c raw).any (·.contains ⟨z, q⟩) then raw ⟨z, q⟩ else .empty) = _
      rw [kept]
      exact ite_eq_left (by simpa using bound)
  have footValue (p : Site c.n) (hp : p ∈ U) (zero : p.z = 0) : input (foot p) = .P := by
    have live : raw p ≠ .empty := ((occupied_iff _ _ _).mp (closed.occupied p hp)).2
    have eq : foot p = p := by cases p; cases zero; rfl
    change (if raw (foot p) != .empty then Role.P else .empty) = .P
    simp [eq, live]
  have splitMem (p : Site c.n) (hp : p ∈ new) :
      (∃ s ∈ U, up s = p) ∨ (∃ s ∈ U, s.z = 0 ∧ foot s = p) := by
    rcases List.mem_append.mp hp with lifted | bottom
    · exact Or.inl (List.mem_map.mp lifted)
    · obtain ⟨s, hs, eq⟩ := List.mem_map.mp bottom
      exact Or.inr ⟨s, (List.mem_filter.mp hs).1, by simpa using (List.mem_filter.mp hs).2, eq⟩
  have present (p : Site c.n) (hp : p ∈ new) : p ∈ occupied input c.H := by
    rcases splitMem p hp with ⟨s, hs, rfl⟩ | ⟨s, hs, zero, rfl⟩
    · have low := (retained s hs).1
      refine (occupied_iff _ _ _).mpr ⟨by change s.z + 1 < c.H; omega, ?_⟩
      exact fun e => ((occupied_iff _ _ _).mp (closed.occupied s hs)).2 ((value s hs).symm.trans e)
    · exact (occupied_iff _ _ _).mpr ⟨c.heightPositive, by simp [footValue s hs zero]⟩
  have inputClosed : SupportClosed input c.H new := by
    refine ⟨present, ?_, ?_⟩
    · intro p hp
      rcases splitMem p hp with ⟨s, hs, rfl⟩ | ⟨s, hs, zero, rfl⟩
      · apply reaches_map U new (supportWalk raw) (supportWalk input) (supportSeed raw true)
          (supportSeed input true) up upMem _ _ (closed.paths s hs)
        · intro a ha b hb edge
          simpa [supportWalk, connected, lowerStep, value a ha, value b hb, up, Nat.add_right_cancel_iff] using edge
        · intro a ha seed
          by_cases zero : a.z = 0
          · exact .step (upMem a ha) (by simp [supportWalk, lowerStep, up, foot, zero])
              (.seed (footMem a ha zero) (by simp [supportSeed, foot]))
          · have needle : raw a = .P := by simpa [supportSeed, zero] using seed
            exact .seed (upMem a ha) (by simp [supportSeed, value a ha, needle])
      · exact .seed (footMem s hs zero) (by simp [supportSeed, foot])
    · intro p hp needle positive
      rcases splitMem p hp with ⟨s, hs, rfl⟩ | ⟨s, hs, zero, rfl⟩
      · by_cases ground : s.z = 0
        · have same : ({up s with z := (up s).z - 1} : Site c.n) = foot s := by simp [up, foot, ground]
          rw [same]
          exact footMem s hs ground
        · have below := closed.pinBase s hs ((value s hs).symm.trans needle) (by omega)
          have same : up {s with z := s.z - 1} = {up s with z := (up s).z - 1} := by
            have level : s.z - 1 + 1 = s.z := by omega
            simp [up, level]
          rw [← same]
          exact upMem _ below
      · change 0 < 0 at positive; omega
  exact ⟨inputClosed, collapse_preserves_support_subset c input c.H new inputClosed
    (fun p hp => ((occupied_iff _ _ _).mp (present p hp)).1)⟩

theorem support_subset_below_cap (x : Skeleton c) (controls : K x) (row : Nat)
    (noVertical : ∀ q : Fin c.n, Grid.raw .empty x ⟨row, q⟩ = .C →
      Grid.raw .empty x ⟨row + 1, q⟩ ≠ .C) :
    SupportClosed (Grid.raw .empty x) c.H
      ((occupied (Grid.raw .empty x) c.H).filter fun p => p.z ≤ row) := by
  let raw := Grid.raw Role.empty x
  let U := (occupied raw c.H).filter fun p => p.z ≤ row
  have inside (p : Site c.n) : p ∈ U ↔ p ∈ occupied raw c.H ∧ p.z ≤ row := by simp [U]
  refine ⟨fun p hp => ((inside p).mp hp).1, ?_, ?_⟩
  · intro p hp
    have pull {p : Site c.n} (path : Reaches (occupied raw c.H) (supportWalk raw) (supportSeed raw true) p)
        (below : p.z ≤ row) : Reaches U (supportWalk raw) (supportSeed raw true) p := by
      induction path with
      | seed live seed => exact .seed ((inside _).mpr ⟨live, below⟩) seed
      | @step a b live edge tail ih =>
        have bBelow : b.z ≤ row := by
          rcases Bool.or_eq_true_iff.mp edge with bond | down
          · simp only [connected, Bool.or_eq_true_iff, Bool.and_eq_true_iff, beq_iff_eq] at bond
            rcases bond with ⟨⟨⟨cA, cB⟩, eq⟩, up | low⟩ | ⟨⟨_, equal⟩, _⟩
            · by_cases boundary : a.z = row
              · have next : b.z = row + 1 := by omega
                have ca : raw ⟨row, a.q⟩ = .C := by cases a; cases boundary; exact cA
                have cb : raw ⟨row + 1, a.q⟩ = .C := by cases b; cases next; cases eq; exact cB
                exact False.elim (noVertical a.q ca cb)
              · omega
            · omega
            · omega
          · have desc := beq_iff_eq.mp ((Bool.and_eq_true_iff.mp down).2)
            omega
        exact .step ((inside a).mpr ⟨live, below⟩) edge (ih bBelow)
    obtain ⟨live, level⟩ := (inside p).mp hp
    exact pull (controllable_walk_in x controls raw c.H (fun p h => ⟨h, rfl⟩) live) level
  · intro p hp needle positive
    obtain ⟨live, level⟩ := (inside p).mp hp
    have within := ((occupied_iff _ _ _).mp live).1
    have support := List.all_eq_true.mp (Bool.and_eq_true_iff.mp controls).1 _ live
    have notEmpty : raw {p with z := p.z - 1} ≠ .empty := by
      change (raw p != .P || p.z == 0 || raw {p with z := p.z - 1} != .empty) = true at support
      change raw p = .P at needle
      simpa [needle, Nat.ne_of_gt positive] using support
    exact (inside _).mpr ⟨(occupied_iff _ _ _).mpr ⟨by change p.z - 1 < c.H; omega, notEmpty⟩,
      by change p.z - 1 ≤ row; omega⟩

theorem support_subset_preserve_rotate (x : Skeleton c) (turns : Nat) (U : List (Site c.n))
    (closed : SupportClosed (Grid.raw .empty x) c.H U) :
    SupportClosed (Grid.raw .empty (rotate x turns)) c.H (U.map (fun p => {p with q := turnCol p.q turns})) := by
  let raw := Grid.raw Role.empty x
  let out := Grid.raw Role.empty (rotate x turns)
  let move (p : Site c.n) : Site c.n := {p with q := turnCol p.q turns}
  have value (p : Site c.n) : out (move p) = raw p := by
    change (if h : p.z < c.H then x ⟨p.z, h⟩ (unturnCol (turnCol p.q turns) turns) else .empty) = raw p
    rw [unturn_turn]
    rfl
  have moved (p : Site c.n) (hp : p ∈ U) : move p ∈ U.map move := List.mem_map.mpr ⟨p, hp, rfl⟩
  have sameCol (a b : Site c.n) : ((move a).q == (move b).q) = (a.q == b.q) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact ⟨turnCol_injective turns, fun eq => congrArg (fun q => turnCol q turns) eq⟩
  constructor
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨bound, live⟩ := (occupied_iff _ _ _).mp (closed.occupied q hq)
    exact (occupied_iff _ _ _).mpr ⟨bound, fun gone => live ((value q).symm.trans gone)⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    apply reaches_map U (U.map move) (supportWalk raw) (supportWalk out) (supportSeed raw true)
      (supportSeed out true) move moved _ _ (closed.paths q hq)
    · intro a _ b _ edge
      have adjacent : ringAdjacent (move a).q (move b).q = ringAdjacent a.q b.q := rotate_adjacency _ _ _
      simpa only [supportWalk, connected, lowerStep, value, sameCol, adjacent] using edge
    · intro a ha seed
      exact .seed (moved a ha) (by simpa only [supportSeed, value] using seed)
  · intro p hp needle above
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact moved _ (closed.pinBase q hq ((value q).symm.trans needle) above)

private def raiseSite (p : Site n) : Site n := {p with z := p.z + 1}

theorem pin_crystal_origin_unbroken (x : Skeleton c) (p : Site c.n) (inside : p.z < c.H)
    (crystal : Grid.raw .empty (pin spatial x) p = .C) :
    let src := {p with z := p.z - 1}
    0 < p.z ∧ Grid.raw .empty x src = .C ∧ ∀ f ∈ pinBroken c (Grid.raw .empty x), src ∉ f := by
  let raw := Grid.raw Role.empty x
  let input := pinInput spatial x
  let out := Grid.raw Role.empty (collapse c .empty id input c.H)
  change out p = .C at crystal
  have live : p ∈ occupied out c.H := (occupied_iff _ _ _).mpr ⟨inside, by simp [crystal]⟩
  obtain ⟨src, placed⟩ := collapse_has_origin c input c.H live
  have role := (collapse_read_origin c input c.H placed inside).2.symm.trans crystal
  have same := settlement_crystal_fixed input c.H [] placed role
  subst src
  rcases p with ⟨z, q⟩
  cases z with
  | zero =>
    change (if raw ⟨0, q⟩ != .empty then Role.P else .empty) = .C at role
    split at role <;> contradiction
  | succ z =>
    change (if z < c.H - 1 && !(pinBroken c raw).any (·.contains ⟨z, q⟩) then raw ⟨z, q⟩ else .empty) = .C at role
    split at role
    · rename_i kept
      refine ⟨by simp, role, fun f hf member => ?_⟩
      have removed : (pinBroken c raw).any (·.contains ⟨z, q⟩) = true := List.any_eq_true.mpr ⟨f, hf, by simpa using member⟩
      rw [removed] at kept
      simp at kept
    · contradiction

private theorem fusion_sites_bound (raw : Raw n Role) (height : Nat) {f : Group n}
    (hf : f ∈ fusionGroups raw height) {p : Site n} (member : p ∈ f) : p.z < height := by
  have site := (List.mem_filter.mp (components_subset _ _ hf member)).1
  obtain ⟨z, hz, row⟩ := List.mem_flatMap.mp site
  obtain ⟨q, _, same⟩ := List.mem_map.mp row
  exact (congrArg Site.z same) ▸ List.mem_range.mp hz

private theorem fusion_equal_of_shared (raw : Raw n Role) (height : Nat) {g f : Group n}
    (hg : g ∈ fusionGroups raw height) (hf : f ∈ fusionGroups raw height) {p : Site n}
    (a : p ∈ g) (b : p ∈ f) : g = f := by
  obtain ⟨_, _, rfl⟩ := components_seed _ _ hg
  obtain ⟨_, _, rfl⟩ := components_seed _ _ hf
  exact component_eq_of_shared _ _ (fun s t edge => fused_symmetric raw s t ▸ edge) a b

theorem pin_preserves_fusion_component (x : Skeleton c) (f : Group c.n)
    (component : f ∈ fusionGroups (Grid.raw .empty x) c.H) (a : Site c.n) (ha : a ∈ f)
    (inside : a.z + 1 < c.H) (crystal : Grid.raw .empty (pin spatial x) (raiseSite a) = .C) :
    ∀ p ∈ f, p.z + 1 < c.H ∧ Grid.raw .empty (pin spatial x) (raiseSite p) = .C := by
  let raw := Grid.raw Role.empty x
  let input := pinInput spatial x
  let out := Grid.raw Role.empty (pin spatial x)
  have anchor := (pin_crystal_origin_unbroken x (raiseSite a) inside crystal).2.2
  have unchanged (p : Site c.n) (hp : p ∈ f) : p.z + 1 < c.H ∧ input (raiseSite p) = .C := by
    have noTop : p.z ≠ c.H - 1 := by
      intro top
      have removed : f ∈ pinBroken c raw := List.mem_filter.mpr
        ⟨component, List.any_eq_true.mpr ⟨p, hp, by simp [top]⟩⟩
      exact anchor f removed (by simpa [raiseSite] using ha)
    have pBound := fusion_sites_bound raw c.H component hp
    have undamaged : ((pinBroken c raw).any (·.contains p)) = false := by
      cases found : (pinBroken c raw).any (·.contains p) with
      | false => rfl
      | true =>
        obtain ⟨g, hg, member⟩ := List.any_eq_true.mp found
        have same := fusion_equal_of_shared raw c.H component (List.mem_filter.mp hg).1 hp (by simpa using member)
        exact False.elim (anchor f (same ▸ hg) (by simpa [raiseSite] using ha))
    refine ⟨by omega, ?_⟩
    have role := fusionGroups_sites_crystal raw c.H component hp
    have low : p.z < c.H - 1 := by omega
    rcases p with ⟨z, q⟩
    change (if z < c.H - 1 && !(pinBroken c raw).any (·.contains ⟨z, q⟩) then raw ⟨z, q⟩ else .empty) = .C
    rw [undamaged]
    simpa [low] using role
  have aLive : raiseSite a ∈ occupied out c.H := (occupied_iff _ _ _).mpr ⟨inside, by simp [out, crystal]⟩
  obtain ⟨src, placed⟩ := collapse_has_origin c input c.H aLive
  have material := (collapse_read_origin c input c.H placed inside).2.symm.trans crystal
  have stable := settlement_crystal_fixed input c.H [] placed material
  subst src
  obtain ⟨g, hg, aIn⟩ := settlement_crystal_group_fixed input c.H placed material
  intro p hp
  have transferred : ConnectedIn (occupied input c.H) (connected input) (raiseSite p) (raiseSite a) := by
    let cells := (sites c.n c.H).filter fun s => raw s == .C
    have onPath := fusion_connected raw c.H component hp ha
    have stays {s : Site c.n} (walk : ConnectedIn cells (fused raw) s a) (hs : s ∈ f) :
        ConnectedIn (occupied input c.H) (connected input) (raiseSite s) (raiseSite a) := by
      have live (p : Site c.n) (hp : p ∈ f) : raiseSite p ∈ occupied input c.H :=
        (occupied_iff _ _ _).mpr ⟨(unchanged p hp).1, by simp [(unchanged p hp).2]⟩
      induction walk with
      | seed _ eq =>
        have same := of_decide_eq_true eq
        rw [same]
        exact .seed (live a ha) (by simp)
      | @step u v _ edge tail ih =>
        have valid : v.z < c.H := by
          have member := (List.mem_filter.mp (reaches_domain tail)).1
          obtain ⟨z, hz, row⟩ := List.mem_flatMap.mp member
          obtain ⟨_, _, eq⟩ := List.mem_map.mp row
          exact (congrArg Site.z eq) ▸ List.mem_range.mp hz
        have hv := fusionGroups_closed_at_edge raw c.H component hs valid (fused_symmetric raw u v ▸ edge)
        have bond := (Bool.and_eq_true_iff.mp edge).2
        have lifted : connected input (raiseSite u) (raiseSite v) = true := by
          have roleU := fusionGroups_sites_crystal raw c.H component hs
          have roleV := fusionGroups_sites_crystal raw c.H component hv
          simp only [connected, (unchanged u hs).2, (unchanged v hv).2]
          simpa [connected, raiseSite, roleU, roleV, Nat.add_right_cancel_iff] using bond
        exact .step (live u hs) lifted (ih hv)
    exact stays onPath hp
  have member := adhesionGroups_closed input c.H (stationaryGroups_subset _ hg) aIn transferred
  obtain ⟨bound, value⟩ := unchanged p hp
  exact ⟨bound, (collapse_read_origin c input c.H (settlement_keeps_fixed input c.H [] hg member) bound).2.trans value⟩

/-- Only the crystal run above the barrier is needed to construct a capped support certificate. -/
theorem four_bad_barrier_has_double_above {H : Nat} {positive : 0 < H}
    (x : Skeleton ⟨4, H, by decide, positive⟩) (controls : K x)
    (fails : ¬ K (pin spatial x)) :
    let c : Config := ⟨4, H, by decide, positive⟩
    let raw := Grid.raw Role.empty x
    let input := pinInput spatial x
    let fixed := stationaryGroups (adhesionGroups input H)
    ∃ g ∈ fixed, ∃ row, 0 < row ∧ row < H ∧ FourFusionBarrier input g row ∧
      ¬ Reaches fixed supportEdge (fun h => touchesGround h || touchesPin input h) g ∧
      (∃ q, (⟨row, q⟩ : Site 4) ∈ g ∧ input ⟨row, q⟩ = .C) ∧
      (∀ p : Site 4, p.z < row → ∀ f : Group 4, f ∈ pinBroken c raw → p ∉ f) ∧
      ∃ z, row - 1 ≤ z ∧ z < H ∧ ∃ a b : Fin 4, a ≠ b ∧ raw ⟨z, a⟩ = .C ∧ raw ⟨z, b⟩ = .C := by
  let c : Config := ⟨4, H, by decide, positive⟩
  let raw := Grid.raw Role.empty x
  let input := pinInput spatial x
  let groups := adhesionGroups input H
  obtain ⟨g, fixed, row, rowBound, positiveRow, barrier, noPath, ⟨q, hq, crystal⟩, noDelete⟩ := four_pin_bad_barrier x fails
  refine ⟨g, fixed, row, positiveRow, rowBound, barrier, noPath, ⟨q, hq, crystal⟩, noDelete, ?_⟩
  let first := row - 1
  have firstBelow : first < H := by dsimp [first]; omega
  have nextRow : first + 1 = row := by dsimp [first]; omega
  have placed := settlement_keeps_fixed input H [] fixed hq
  have outputCrystal := (collapse_read_origin c input H placed rowBound).2.trans crystal
  have origin := pin_crystal_origin_unbroken x ⟨row, q⟩ rowBound outputCrystal
  have lowCrystal : raw ⟨first, q⟩ = .C := origin.2.1
  apply Classical.byContradiction
  intro noDouble
  have sole (z : Nat) (above : first ≤ z) (within : z < H) (a b : Fin 4)
      (ca : raw ⟨z, a⟩ = .C) (cb : raw ⟨z, b⟩ = .C) : a = b := by
    apply Classical.byContradiction
    intro apart
    exact noDouble ⟨z, above, within, a, b, apart, ca, cb⟩
  have run (d : Nat) : ∀ t, H - t = d → t < H → raw ⟨t, q⟩ = .C →
      ∃ b < H, t ≤ b ∧ raw ⟨b + 1, q⟩ ≠ .C ∧ ∀ z, t ≤ z → z ≤ b → raw ⟨z, q⟩ = .C := by
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro t distance bound atT
      by_cases above : raw ⟨t + 1, q⟩ = .C
      · have nextBound : t + 1 < H := by
          apply Classical.byContradiction
          intro past
          have empty : raw ⟨t + 1, q⟩ = .empty := by simp [raw, Grid.raw, past]
          rw [empty] at above
          contradiction
        obtain ⟨b, hb, tb, stop, all⟩ := ih (H - (t + 1)) (by omega) (t + 1) rfl nextBound above
        refine ⟨b, hb, by omega, stop, fun z tz zb => ?_⟩
        by_cases eq : z = t
        · simpa [eq] using atT
        · exact all z (by omega) zb
      · refine ⟨t, bound, Nat.le_refl _, above, fun z lo hi => ?_⟩
        obtain rfl : z = t := by omega
        exact atT
  obtain ⟨b, hb, fb, cap, all⟩ := run (H - first) first rfl firstBelow lowCrystal
  have crystalDomain : (⟨first, q⟩ : Site 4) ∈ (sites 4 H).filter (fun s => raw s == .C) := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_flatMap.mpr ⟨first, List.mem_range.mpr firstBelow, List.mem_map.mpr ⟨q, by simp, rfl⟩⟩, by simp [lowCrystal]⟩
  obtain ⟨f, hf, hFirst⟩ := components_cover _ (fused raw) crystalDomain
  have belongs (z : Nat) (lo : first ≤ z) (hi : z ≤ b) : (⟨z, q⟩ : Site 4) ∈ f := by
    induction z using Nat.strongRecOn with
    | ind z ih =>
      by_cases eq : z = first
      · simpa [eq] using hFirst
      · have previous := ih (z - 1) (by omega) (by omega) (by omega)
        have step : z - 1 + 1 = z := by omega
        have bond : fused raw ⟨z, q⟩ ⟨z - 1, q⟩ = true := by
          simp [fused, connected, all z lo hi, all (z - 1) (by omega) (by omega), step]
        exact fusionGroups_closed_at_edge raw H hf previous (by change z < H; omega) bond
  have topBelow : b < H - 1 := by
    apply Classical.byContradiction
    intro past
    have eq : b = H - 1 := by omega
    have removed : f ∈ pinBroken c raw := List.mem_filter.mpr
      ⟨hf, List.any_eq_true.mpr ⟨⟨b, q⟩, belongs b fb (Nat.le_refl _), by simp [eq, c]⟩⟩
    exact origin.2.2 f removed hFirst
  let U := (occupied raw H).filter fun p => p.z ≤ b
  have UClosed : SupportClosed raw H U := by
    apply support_subset_below_cap x controls b
    intro a material
    have eq := sole b fb hb a q material (all b fb (Nat.le_refl _))
    rwa [eq]
  have retained (p : Site 4) (hp : p ∈ U) : p.z < H - 1 ∧ ∀ f ∈ pinBroken c raw, p ∉ f := by
    have bound : p.z ≤ b := of_decide_eq_true (List.mem_filter.mp hp).2
    refine ⟨by omega, fun h broken member => ?_⟩
    by_cases below : p.z < row
    · exact noDelete p below h broken member
    have role := fusionGroups_sites_crystal raw H (List.mem_filter.mp broken).1 member
    have containing : p ∈ f := by
      obtain ⟨z, a⟩ := p
      change raw ⟨z, a⟩ = .C at role
      have zLow : first ≤ z := by change z ≤ b at bound; change ¬ z < row at below; omega
      have zHigh : z ≤ b := bound
      have atQ := sole z zLow (by omega) a q role (all z zLow zHigh)
      subst a
      exact belongs z zLow zHigh
    have same := fusion_equal_of_shared raw H hf (List.mem_filter.mp broken).1 containing member
    exact origin.2.2 f (same ▸ broken) hFirst
  have inU : (⟨first, q⟩ : Site 4) ∈ U := List.mem_filter.mpr
    ⟨(occupied_iff _ _ _).mpr ⟨firstBelow, by simp [lowCrystal]⟩, by simpa using fb⟩
  have lifted : (⟨row, q⟩ : Site 4) ∈ liftSupport U := List.mem_append_left _
    (List.mem_map.mpr ⟨⟨first, q⟩, inU, by simp [nextRow]⟩)
  have inputClosed := (support_subset_lift_pin x U UClosed retained).1
  have contradictionPath := support_subset_stationary_reaches input H (liftSupport U) inputClosed g
    (stationaryGroups_subset groups fixed) ⟨⟨row, q⟩, lifted, hq⟩
  exact noPath contradictionPath

/-- A manufacturing tail whose intermediate shapes have already been proved controllable. -/
inductive KTail : Skeleton c → Skeleton c → Nat → Nat → Prop where
  | root : K x → KTail x x 0 0
  | stack : KTail r y lifts turns → K (stack spatial y upper) → KTail r (stack spatial y upper) lifts turns
  | pin : KTail r y lifts turns → K (pin spatial y) → KTail r (pin spatial y) (lifts + 1) turns
  | rotate : KTail r y lifts turns → K (rotate y k) → KTail r (rotate y k) lifts (turns + k)

theorem kTail_controllable {r x : Skeleton c} (tail : KTail r x lifts turns) : K x := by
  cases tail <;> assumption

theorem kTail_crystal_origin {r x : Skeleton c} (tail : KTail r x lifts turns)
    (p : Site c.n) (hp : p.z < c.H) (crystal : Grid.raw .empty x p = .C) :
    lifts ≤ p.z ∧ Grid.raw .empty r ⟨p.z - lifts, unturnCol p.q turns⟩ = .C := by
  induction tail generalizing p with
  | root _ =>
    rcases p with ⟨z, q⟩
    exact ⟨Nat.zero_le _, by simpa [unturnCol, Nat.mod_eq_of_lt q.isLt] using crystal⟩
  | @stack y lifts turns upper trace good ih =>
    rcases p with ⟨z, q⟩
    have out : stack spatial y upper ⟨z, hp⟩ q = .C := by simpa [Grid.raw, hp] using crystal
    have value := stack_crystal_from_lower spatial (by decide) y upper ⟨z, hp⟩ q out
    exact ih ⟨z, q⟩ hp (by simp [Grid.raw, hp, ← value, out])
  | @pin y lifts turns trace good ih =>
    obtain ⟨positive, origin, _⟩ := pin_crystal_origin_unbroken y p hp crystal
    have next : p.z - 1 < c.H := by omega
    obtain ⟨liftsBelow, value⟩ := ih {p with z := p.z - 1} next origin
    change lifts ≤ p.z - 1 at liftsBelow
    refine ⟨by omega, ?_⟩
    have eq : p.z - 1 - lifts = p.z - (lifts + 1) := by omega
    simpa only [eq] using value
  | @rotate y lifts turns k trace good ih =>
    let src : Site c.n := {p with q := unturnCol p.q k}
    have inside : src.z < c.H := hp
    have role : Grid.raw .empty y src = .C := by
      rw [Grid.raw, dite_eq_left inside]
      rw [Grid.raw, dite_eq_left hp] at crystal
      exact crystal
    obtain ⟨below, value⟩ := ih src hp role
    refine ⟨below, ?_⟩
    have same : unturnCol (unturnCol p.q k) turns = unturnCol p.q (turns + k) := by
      apply turnCol_injective (turns + k)
      calc
        _ = turnCol (turnCol (unturnCol (unturnCol p.q k) turns) turns) k := turnCol_add _ _ _
        _ = p.q := by simp only [turn_unturn]
        _ = _ := (turn_unturn _ _).symm
    change Grid.raw .empty r ⟨p.z - lifts, unturnCol (unturnCol p.q k) turns⟩ = .C at value
    simpa only [same] using value

private def crystalSites (raw : Raw n Role) (H : Nat) : List (Site n) :=
  (sites n H).filter fun p => raw p == .C

private theorem mem_crystalSites (raw : Raw n Role) (H : Nat) (p : Site n) :
    p ∈ crystalSites raw H ↔ p.z < H ∧ raw p = .C := by
  unfold crystalSites
  constructor
  · intro hp
    obtain ⟨present, role⟩ := List.mem_filter.mp hp
    obtain ⟨z, hz, row⟩ := List.mem_flatMap.mp present
    obtain ⟨q, _, eq⟩ := List.mem_map.mp row
    exact ⟨(congrArg Site.z eq) ▸ List.mem_range.mp hz, beq_iff_eq.mp role⟩
  · rintro ⟨bound, role⟩
    rcases p with ⟨z, q⟩
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨z, List.mem_range.mpr bound,
      List.mem_map.mpr ⟨q, by simp, rfl⟩⟩, beq_iff_eq.mpr role⟩

private def tailSite {c : Config} (lifts turns : Nat) (p : Site c.n) : Site c.n :=
  ⟨p.z + lifts, turnCol p.q turns⟩

private theorem fusion_map {raw out : Raw n Role} {H : Nat} (move : Site n → Site n)
    (moves : ∀ p ∈ crystalSites raw H, move p ∈ crystalSites out H)
    (edges : ∀ p ∈ crystalSites raw H, ∀ q ∈ crystalSites raw H, fused raw p q = true → fused out (move p) (move q) = true)
    {a b : Site n} (path : ConnectedIn (crystalSites raw H) (fused raw) a b) :
    ConnectedIn (crystalSites out H) (fused out) (move a) (move b) := by
  exact reaches_map _ _ _ _ _ _ move moves edges (fun p hp accept => by
    have same := of_decide_eq_true accept
    subst p
    exact .seed (moves b hp) (by simp)) path

theorem fusion_survives_kTail {r x : Skeleton c} (tail : KTail r x lifts turns)
    (a b : Site c.n) (path : ConnectedIn (crystalSites (Grid.raw .empty r) c.H) (fused (Grid.raw .empty r)) b a)
    (crystal : Grid.raw .empty x (tailSite lifts turns a) = .C) :
    ConnectedIn (crystalSites (Grid.raw .empty x) c.H) (fused (Grid.raw .empty x))
      (tailSite lifts turns b) (tailSite lifts turns a) := by
  have rawBound (z : Skeleton c) (p : Site c.n) (hc : Grid.raw .empty z p = .C) : p.z < c.H := by
    by_cases low : p.z < c.H
    · exact low
    · simp [Grid.raw, low] at hc
  have zero (q : Fin c.n) : turnCol q 0 = q := by simp [turnCol, Nat.mod_eq_of_lt q.isLt]
  induction tail with
  | root _ => simpa [tailSite, zero] using path
  | @stack y lifts turns upper trace good ih =>
    let before := Grid.raw Role.empty y
    let after := Grid.raw Role.empty (stack spatial y upper)
    let U := (occupied before c.H).filter fun p => p.z ≤ c.H
    have closed : SupportClosed before c.H U := by
      apply support_subset_below_cap y (kTail_controllable trace) c.H
      intro q top
      simp [Grid.raw] at top
    have values := (support_subset_preserve_stack y upper U closed).2
    have roles (p : Site c.n) (hp : p ∈ crystalSites before c.H) : after p = before p := by
      obtain ⟨bound, role⟩ := (mem_crystalSites before c.H p).mp hp
      exact values p (List.mem_filter.mpr ⟨(occupied_iff _ _ _).mpr ⟨bound, by simp [role]⟩, by simpa using Nat.le_of_lt bound⟩)
    have origin : before (tailSite lifts turns a) = .C := by
      let p := tailSite lifts turns a
      have inside := rawBound _ p crystal
      have out : stack spatial y upper ⟨p.z, inside⟩ p.q = .C := by
        change after p = .C at crystal
        simpa only [after, Grid.raw, dite_eq_left inside] using crystal
      have old := (stack_crystal_from_lower spatial (by decide) y upper ⟨p.z, inside⟩ p.q out).symm.trans out
      change before p = .C
      simpa only [before, Grid.raw, dite_eq_left inside] using old
    apply fusion_map id _ _ (ih origin)
    · intro p hp
      obtain ⟨bound, role⟩ := (mem_crystalSites before c.H p).mp hp
      exact (mem_crystalSites after c.H p).mpr ⟨bound, (roles p hp).trans role⟩
    · intro p hp q hq edge
      change fused after p q = true
      change fused before p q = true at edge
      simpa only [fused, connected, roles p hp, roles q hq] using edge
  | @pin y lifts turns trace good ih =>
    let before := Grid.raw Role.empty y
    let after := Grid.raw Role.empty (pin spatial y)
    have eq (p : Site c.n) : raiseSite (tailSite lifts turns p) = tailSite (lifts + 1) turns p := by
      simp [raiseSite, tailSite, Nat.add_assoc]
    rw [← eq a] at crystal
    have aBound := rawBound _ (raiseSite (tailSite lifts turns a)) crystal
    have previous : before (tailSite lifts turns a) = .C := by
      simpa [raiseSite] using (pin_crystal_origin_unbroken y _ aBound crystal).2.1
    have old := ih previous
    let u := tailSite lifts turns a
    have uLive : u ∈ crystalSites before c.H := (mem_crystalSites _ _ _).mpr ⟨rawBound _ _ previous, previous⟩
    obtain ⟨f, hf, hU⟩ := components_cover _ (fused before) uLive
    have preserves := pin_preserves_fusion_component y f hf u hU aBound crystal
    have stays {p : Site c.n} (route : ConnectedIn (crystalSites before c.H) (fused before) p u) :
        ConnectedIn (crystalSites after c.H) (fused after) (raiseSite p) (raiseSite u) := by
      induction route with
      | @seed p present same =>
        have equal := of_decide_eq_true same
        rw [equal]
        exact .seed ((mem_crystalSites _ _ _).mpr (preserves u hU)) (by simp)
      | @step p q present edge rest recurse =>
        have pIn : p ∈ f := by
          have towards : ConnectedIn (crystalSites before c.H) (fused before) p u := .step present edge rest
          obtain ⟨s, _, same⟩ := components_seed _ _ hf
          have tail : ConnectedIn (crystalSites before c.H) (fused before) u s := by
            subst f
            exact (reach_iff _ _ _ _).mp hU
          have joined := connectedIn_trans towards tail
          subst f
          exact (reach_iff _ _ _ _).mpr joined
        have qIn := fusionGroups_closed_at_edge before c.H hf pIn ((mem_crystalSites _ _ _).mp (reaches_domain rest)).1
          (fused_symmetric before p q ▸ edge)
        have pC := (mem_crystalSites _ _ _).mp present |>.2
        have qC := (mem_crystalSites _ _ _).mp (reaches_domain rest) |>.2
        have bond : fused after (raiseSite p) (raiseSite q) = true := by
          have pAfter : after (raiseSite p) = .C := (preserves p pIn).2
          have qAfter : after (raiseSite q) = .C := (preserves q qIn).2
          simp only [fused, connected, pAfter, qAfter]
          simpa [fused, connected, raiseSite, pC, qC, Nat.add_right_cancel_iff] using edge
        exact .step ((mem_crystalSites _ _ _).mpr (preserves p pIn)) bond recurse
    rw [← eq b, ← eq a]
    exact stays old
  | @rotate y lifts turns k trace good ih =>
    let before := Grid.raw Role.empty y
    let after := Grid.raw Role.empty (rotate y k)
    let move (p : Site c.n) : Site c.n := {p with q := turnCol p.q k}
    have eq (p : Site c.n) : move (tailSite lifts turns p) = tailSite lifts (turns + k) p := by
      simp [move, tailSite, turnCol_add]
    have value (p : Site c.n) : after (move p) = before p := by
      change (if h : p.z < c.H then y ⟨p.z, h⟩ (unturnCol (turnCol p.q k) k) else .empty) = before p
      rw [unturn_turn]
      rfl
    have previous : before (tailSite lifts turns a) = .C := by
      rw [← value, eq]
      exact crystal
    rw [← eq b, ← eq a]
    apply fusion_map move _ _ (ih previous)
    · intro p hp
      obtain ⟨bound, role⟩ := (mem_crystalSites _ _ _).mp hp
      exact (mem_crystalSites _ _ _).mpr ⟨bound, (value p).trans role⟩
    · intro p _ q _ edge
      have adjacent : ringAdjacent (move p).q (move q).q = ringAdjacent p.q q.q := rotate_adjacency _ _ _
      have equal : ((move p).q == (move q).q) = (p.q == q.q) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq]
        exact ⟨turnCol_injective k, fun eq => congrArg (fun a => turnCol a k) eq⟩
      change fused after (move p) (move q) = true
      change fused before p q = true at edge
      simpa only [fused, connected, value, adjacent, equal] using edge

/-- A certificate needs a height bound and fusion provenance for its high crystals. -/
structure CrystalSupportCertificate (raw : Raw n Role) (H : Nat)
    (anchor peak : Site n) (floor : Nat) (U : List (Site n)) : Prop where
  closed : SupportClosed raw H U
  anchorMem : anchor ∈ U
  peakPath : ConnectedIn (crystalSites raw H) (fused raw) peak anchor
  bounded : ∀ p ∈ U, p.z ≤ peak.z
  highPath : ∀ p ∈ U, floor ≤ p.z → raw p = .C → ConnectedIn (crystalSites raw H) (fused raw) p anchor

theorem pin_protects_crystal_support (x : Skeleton c) (anchor peak : Site c.n) (floor : Nat)
    (U : List (Site c.n)) (cert : CrystalSupportCertificate (Grid.raw .empty x) c.H anchor peak floor U)
    (anchorBound : anchor.z + 1 < c.H) (surviving : Grid.raw .empty (pin spatial x) (raiseSite anchor) = .C)
    (lowerUnbroken : ∀ p : Site c.n, p.z < floor → ∀ f ∈ pinBroken c (Grid.raw .empty x), p ∉ f) :
    ∀ p ∈ U, p.z < c.H - 1 ∧ ∀ f ∈ pinBroken c (Grid.raw .empty x), p ∉ f := by
  let raw := Grid.raw Role.empty x
  have crystalAnchor : anchor ∈ crystalSites raw c.H := by
    apply reaches_domain
    exact connectedIn_symm (fun a b edge => fused_symmetric raw a b ▸ edge) cert.peakPath
  obtain ⟨f, hf, ha⟩ := components_cover _ (fused raw) crystalAnchor
  have notBroken : ∀ g ∈ pinBroken c raw, anchor ∉ g := by
    have old := (pin_crystal_origin_unbroken x (raiseSite anchor) anchorBound surviving).2.2
    simpa [raiseSite] using old
  have belongs {p : Site c.n} (route : ConnectedIn (crystalSites raw c.H) (fused raw) p anchor) : p ∈ f := by
    obtain ⟨s, _, eq⟩ := components_seed _ _ hf
    subst f
    have inside : ConnectedIn (crystalSites raw c.H) (fused raw) anchor s := (reach_iff _ _ _ _).mp ha
    exact (reach_iff _ _ _ _).mpr (connectedIn_trans route inside)
  have peakBound := (pin_preserves_fusion_component x f hf anchor ha anchorBound surviving peak (belongs cert.peakPath)).1
  intro p hp
  have below := cert.bounded p hp
  refine ⟨by omega, ?_⟩
  by_cases low : p.z < floor
  · exact lowerUnbroken p low
  · intro g hg member
    have inside := (List.mem_filter.mp hg).1
    have crystal := fusionGroups_sites_crystal raw c.H inside member
    have same := fusion_equal_of_shared raw c.H hf inside (belongs (cert.highPath p hp (by omega) crystal)) member
    exact notBroken g hg (same ▸ ha)

private theorem transport_crystal_support {raw out : Raw n Role} {H : Nat} {a b : Site n} {floor : Nat}
    {U W : List (Site n)} (cert : CrystalSupportCertificate raw H a b floor U)
    (move : Site n → Site n) (heightChange : Nat)
    (height : ∀ p, (move p).z = p.z + heightChange)
    (closed : SupportClosed out H W) (contains : ∀ p ∈ U, move p ∈ W)
    (origin : ∀ p ∈ W, (∃ q ∈ U, move q = p ∧ out p = raw q) ∨ (p.z = 0 ∧ out p = .P))
    (fusedPath : ∀ p, ConnectedIn (crystalSites raw H) (fused raw) p a →
      ConnectedIn (crystalSites out H) (fused out) (move p) (move a)) :
    CrystalSupportCertificate out H (move a) (move b) (floor + heightChange) W := by
  refine ⟨closed, contains a cert.anchorMem, fusedPath b cert.peakPath, ?_, ?_⟩
  · intro p hp
    rcases origin p hp with ⟨q, hq, rfl, _⟩ | ⟨zero, _⟩
    · rw [height, height]
      exact Nat.add_le_add_right (cert.bounded q hq) _
    · omega
  · intro p hp above crystal
    rcases origin p hp with ⟨q, hq, rfl, material⟩ | ⟨_, needle⟩
    · have qAbove : floor ≤ q.z := by rw [height] at above; omega
      exact fusedPath q (cert.highPath q hq qAbove (material.symm.trans crystal))
    · rw [needle] at crystal
      contradiction

private theorem crystal_support_after_pin (x : Skeleton c) (anchor peak : Site c.n) (floor : Nat)
    (U : List (Site c.n)) (cert : CrystalSupportCertificate (Grid.raw .empty x) c.H anchor peak floor U)
    (before : K x) (after : K (pin spatial x))
    (anchorBound : anchor.z + 1 < c.H) (surviving : Grid.raw .empty (pin spatial x) (raiseSite anchor) = .C)
    (lowerUnbroken : ∀ p : Site c.n, p.z < floor → ∀ f ∈ pinBroken c (Grid.raw .empty x), p ∉ f) :
    CrystalSupportCertificate (Grid.raw .empty (pin spatial x)) c.H (raiseSite anchor) (raiseSite peak)
      (floor + 1) (liftSupport U) := by
  let raw := Grid.raw Role.empty x
  let out := Grid.raw Role.empty (pin spatial x)
  have retained := pin_protects_crystal_support x anchor peak floor U cert anchorBound surviving lowerUnbroken
  obtain ⟨_, closed, same⟩ := support_subset_lift_pin x U cert.closed retained
  apply transport_crystal_support cert raiseSite 1 (fun _ => rfl) closed
  · exact fun p hp => List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  · intro p hp
    rcases List.mem_append.mp hp with raised | feet
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp raised
      have original : pinInput spatial x (raiseSite q) = raw q := by
        obtain ⟨under, intact⟩ := retained q hq
        have noBreak : ((pinBroken c raw).any (·.contains q)) = false := by
          cases found : (pinBroken c raw).any (·.contains q) with
          | false => rfl
          | true =>
            obtain ⟨f, hf, member⟩ := List.any_eq_true.mp found
            exact False.elim (intact f hf (by simpa using member))
        cases q with
        | mk z q =>
          change (if z < c.H - 1 && !(pinBroken c raw).any (·.contains ⟨z, q⟩) then raw ⟨z, q⟩ else .empty) = _
          rw [noBreak]
          exact ite_eq_left (by simpa using under)
      exact Or.inl ⟨q, hq, rfl, (same _ hp).trans original⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp feet
      have zero : q.z = 0 := beq_iff_eq.mp (List.mem_filter.mp hq).2
      have atGround : (⟨0, q.q⟩ : Site c.n) = q := by cases q; cases zero; rfl
      have live : raw q ≠ .empty := ((occupied_iff _ _ _).mp (cert.closed.occupied q (List.mem_filter.mp hq).1)).2
      have groundRole : pinInput spatial x ⟨0, q.q⟩ = .P := by
        change (if raw ⟨0, q.q⟩ != .empty then Role.P else .empty) = .P
        simp [atGround, live]
      exact Or.inr ⟨rfl, (same _ hp).trans groundRole⟩
  · intro p path
    have move (q : Site c.n) : tailSite (0 + 1) 0 q = raiseSite q := by
      simp [tailSite, raiseSite, turnCol, Nat.mod_eq_of_lt q.q.isLt]
    have input := fusion_survives_kTail (.pin (.root before) after) anchor p path (by simpa only [move] using surviving)
    simpa only [move] using input

private def CrystalPairAbove (raw : Raw n Role) (H floor : Nat) : Prop :=
  ∃ z, floor ≤ z ∧ z < H ∧ ∃ a b : Fin n, a ≠ b ∧ raw ⟨z, a⟩ = .C ∧ raw ⟨z, b⟩ = .C

private theorem tailSite_zero {c : Config} (p : Site c.n) : tailSite 0 0 p = p := by
  cases p; simp [tailSite, turnCol, Nat.mod_eq_of_lt]

theorem kTail_propagate_cert_of_pair {H : Nat} {positive : 0 < H}
    {r x : Skeleton ⟨4, H, by decide, positive⟩} (tail : KTail r x lifts turns)
    (a b : Site 4) (floor : Nat) (U : List (Site 4))
    (cert : CrystalSupportCertificate (Grid.raw .empty r) H a b floor U)
    (anchorAlive : Grid.raw .empty x (tailSite lifts turns a) = .C)
    (pair : CrystalPairAbove (Grid.raw .empty x) H (floor + lifts)) :
    ∃ W, CrystalSupportCertificate (Grid.raw .empty x) H (tailSite lifts turns a) (tailSite lifts turns b) (floor + lifts) W := by
  induction tail with
  | root _ => exact ⟨U, by simpa only [tailSite_zero, Nat.add_zero] using cert⟩
  | @stack y lifts turns upper trace good ih =>
    have previous (p : Site 4) (role : Grid.raw .empty (stack spatial y upper) p = .C) : Grid.raw .empty y p = .C := by
      have step := kTail_crystal_origin (.stack (.root (kTail_controllable trace)) good) p
      have bound : p.z < H := by
        by_cases z : p.z < H
        · exact z
        · simp [Grid.raw, z] at role
      have old := (step bound role).2
      have same : (⟨p.z - 0, unturnCol (c := ⟨4, H, by decide, positive⟩) p.q 0⟩ : Site 4) = p := by
        cases p with
        | mk z q => simp [unturnCol, Nat.mod_eq_of_lt q.isLt]
      simpa only [same] using old
    obtain ⟨z, floorZ, zH, u, v, apart, hu, hv⟩ := pair
    obtain ⟨W, old⟩ := ih (previous _ anchorAlive) ⟨z, floorZ, zH, u, v, apart, previous _ hu, previous _ hv⟩
    obtain ⟨closed, values⟩ := support_subset_preserve_stack y upper W old.closed
    refine ⟨W, ?_⟩
    have new := transport_crystal_support old id 0 (fun _ => rfl) closed (fun _ hp => hp)
      (fun p hp => Or.inl ⟨p, hp, rfl, values p hp⟩) (fun p route => by
        have fused := fusion_survives_kTail (.stack (.root (kTail_controllable trace)) good)
          (tailSite lifts turns a) p route (by simpa only [tailSite_zero] using anchorAlive)
        simpa only [tailSite_zero, id_eq] using fused)
    simpa only [id_eq, Nat.add_zero] using new
  | @pin y lifts turns trace good ih =>
    have rise (p : Site 4) : raiseSite (tailSite (c := ⟨4, H, by decide, positive⟩) lifts turns p) = tailSite (c := ⟨4, H, by decide, positive⟩) (lifts + 1) turns p := by
      simp [raiseSite, tailSite, Nat.add_assoc]
    rw [← rise a] at anchorAlive
    have bound : (tailSite (c := ⟨4, H, by decide, positive⟩) lifts turns a).z + 1 < H := by
      by_cases z : (raiseSite (tailSite (c := ⟨4, H, by decide, positive⟩) lifts turns a)).z < H
      · exact z
      · simp [Grid.raw, z] at anchorAlive
    have oldAnchor : Grid.raw .empty y (tailSite lifts turns a) = .C := by
      simpa [raiseSite] using (pin_crystal_origin_unbroken y _ bound anchorAlive).2.1
    obtain ⟨z, floorZ, zH, u, v, apart, hU, hV⟩ := pair
    have backU := pin_crystal_origin_unbroken y ⟨z, u⟩ zH hU
    have backV := pin_crystal_origin_unbroken y ⟨z, v⟩ zH hV
    have predecessor : floor + lifts ≤ z - 1 := by omega
    obtain ⟨W, old⟩ := ih oldAnchor ⟨z - 1, predecessor, by omega, u, v, apart, backU.2.1, backV.2.1⟩
    have lowerUnbroken (p : Site 4) (low : p.z < floor + lifts) :
        ∀ f : Group 4, f ∈ pinBroken (⟨4, H, by decide, positive⟩ : Config) (Grid.raw .empty y) → p ∉ f := by
      apply four_pin_pair_protects_lower (Grid.raw .empty y) (z - 1) (by omega) u v apart backU.2.1 backV.2.1
      · exact fun f hf => ⟨backU.2.2 f hf, backV.2.2 f hf⟩
      · omega
    refine ⟨liftSupport W, ?_⟩
    have new := crystal_support_after_pin y _ _ (floor + lifts) W old (kTail_controllable trace) good bound anchorAlive lowerUnbroken
    simpa only [rise, Nat.add_assoc] using new
  | @rotate y lifts turns k trace good ih =>
    let raw := Grid.raw Role.empty y
    let out := Grid.raw Role.empty (rotate y k)
    let move (p : Site 4) : Site 4 := {p with q := turnCol (c := ⟨4, H, by decide, positive⟩) p.q k}
    have one (p : Site 4) : tailSite (c := ⟨4, H, by decide, positive⟩) 0 k p = move p := by cases p; simp [tailSite, move]
    have shifted (p : Site 4) : move (tailSite (c := ⟨4, H, by decide, positive⟩) lifts turns p) =
        tailSite (c := ⟨4, H, by decide, positive⟩) lifts (turns + k) p := by
      simp [move, tailSite, turnCol_add]
    have value (p : Site 4) : out (move p) = raw p := by
      change (if h : p.z < H then y ⟨p.z, h⟩ (unturnCol (turnCol p.q k) k) else .empty) = raw p
      rw [unturn_turn]
      rfl
    have oldAnchor : raw (tailSite lifts turns a) = .C := by
      rw [← value, shifted]
      exact anchorAlive
    obtain ⟨z, floorZ, zH, u, v, apart, hU, hV⟩ := pair
    have oldU : raw ⟨z, unturnCol u k⟩ = .C := by
      rw [← value]; simpa [move, turn_unturn] using hU
    have oldV : raw ⟨z, unturnCol v k⟩ = .C := by
      rw [← value]; simpa [move, turn_unturn] using hV
    have distinct : unturnCol u k ≠ unturnCol v k := by
      intro eq
      exact apart (by simpa only [turn_unturn] using congrArg (fun q => turnCol q k) eq)
    obtain ⟨W, old⟩ := ih oldAnchor ⟨z, floorZ, zH, _, _, distinct, oldU, oldV⟩
    refine ⟨W.map move, ?_⟩
    have new := transport_crystal_support old move 0 (fun _ => rfl) (support_subset_preserve_rotate y k W old.closed)
      (fun p hp => List.mem_map.mpr ⟨p, hp, rfl⟩) (fun p hp => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact Or.inl ⟨q, hq, rfl, value q⟩) (fun p route => by
        have fused := fusion_survives_kTail (.rotate (.root (kTail_controllable trace)) good)
          (tailSite lifts turns a) p route (by simpa only [Nat.zero_add, one, shifted] using anchorAlive)
        simpa only [Nat.zero_add, one] using fused)
    simpa only [Nat.add_zero, shifted] using new

def HasCrystalSupportCertificates (r : Skeleton c) : Prop :=
  ∀ a : Site c.n, Grid.raw .empty r a = .C →
    ∃ b floor U, floor ≤ a.z ∧ CrystalSupportCertificate (Grid.raw .empty r) c.H a b floor U

theorem four_kTail_pin_K_of_root_certificates {H : Nat} {positive : 0 < H}
    {r x : Skeleton ⟨4, H, by decide, positive⟩} (rootCertificates : HasCrystalSupportCertificates r)
    (tail : KTail r x lifts turns) : K (pin spatial x) := by
  let c : Config := ⟨4, H, by decide, positive⟩
  let raw := Grid.raw Role.empty x
  let input := pinInput spatial x
  let groups := adhesionGroups input H
  apply Classical.byContradiction
  intro fails
  obtain ⟨g, fixed, row, pos, bound, _, noPath, ⟨q, hq, cQ⟩, noDelete, z, above, zH, u, v, distinct, cU, cV⟩ :=
    four_bad_barrier_has_double_above x (kTail_controllable tail) fails
  have placed := settlement_keeps_fixed input H [] fixed hq
  have output := (collapse_read_origin c input H placed bound).2.trans cQ
  let p : Site 4 := ⟨row - 1, q⟩
  have pH : p.z < H := by simp [p]; omega
  have pCrystal : raw p = .C := (pin_crystal_origin_unbroken x ⟨row, q⟩ bound output).2.1
  let a : Site 4 := ⟨p.z - lifts, unturnCol (c := c) p.q turns⟩
  obtain ⟨liftsWithin, source⟩ := kTail_crystal_origin tail p pH pCrystal
  have shifted : tailSite (c := c) lifts turns a = p := by
    have level : p.z - lifts + lifts = p.z := by omega
    change (⟨p.z - lifts + lifts, turnCol (c := c) (unturnCol p.q turns) turns⟩ : Site 4) = p
    rw [turn_unturn, level]
  obtain ⟨b, floor, U, floorBound, rCert⟩ := rootCertificates a source
  have floorWithin : floor + lifts ≤ row - 1 := by
    change floor ≤ (row - 1) - lifts at floorBound
    change lifts ≤ row - 1 at liftsWithin
    omega
  obtain ⟨W, xCert⟩ := kTail_propagate_cert_of_pair tail a b floor U rCert (shifted.symm ▸ pCrystal)
    ⟨z, by omega, zH, u, v, distinct, cU, cV⟩
  rw [shifted] at xCert
  have raiseEq : raiseSite p = (⟨row, q⟩ : Site 4) := by
    have level : row - 1 + 1 = row := by omega
    simp [raiseSite, p, level]
  have newC : Grid.raw .empty (pin spatial x) (raiseSite p) = .C := raiseEq.symm ▸ output
  have intact := pin_protects_crystal_support x p _ _ W xCert (by change row - 1 + 1 < H; omega) newC
    (fun s lower f hf => noDelete s (by omega) f hf)
  have closed := (support_subset_lift_pin x W xCert.closed intact).1
  have member : (⟨row, q⟩ : Site 4) ∈ liftSupport W := List.mem_append_left _
    (List.mem_map.mpr ⟨p, xCert.anchorMem, raiseEq⟩)
  exact noPath (support_subset_stationary_reaches input H (liftSupport W) closed g
    (stationaryGroups_subset groups fixed) ⟨⟨row, q⟩, member, hq⟩)


/-- In a single column or two adjacent columns, a crystal group's height interval supplies a capped certificate. -/
theorem narrow_crystal_support_certificates (x : Skeleton c) (controls : K x)
    (adjacent : ∀ p q : Site c.n, p ∈ occupied (Grid.raw .empty x) c.H →
      q ∈ occupied (Grid.raw .empty x) c.H → p.z = q.z → p.q ≠ q.q → ringAdjacent p.q q.q = true) :
    HasCrystalSupportCertificates x := by
  let raw := Grid.raw Role.empty x
  let cells := crystalSites raw c.H
  have liveOfCrystal (p : Site c.n) (hp : p ∈ cells) : p ∈ occupied raw c.H := by
    obtain ⟨height, role⟩ := (mem_crystalSites raw c.H p).mp hp
    exact (occupied_iff _ _ _).mpr ⟨height, by simp [role]⟩
  have atSameRow (p q : Site c.n) (hp : p ∈ cells) (hq : q ∈ cells) (equal : p.z = q.z) :
      ConnectedIn cells (fused raw) p q := by
    by_cases col : p.q = q.q
    · have eq : p = q := by cases p; cases q; cases equal; cases col; rfl
      subst q
      exact .seed hp (by simp)
    · have bond := adjacent p q (liveOfCrystal p hp) (liveOfCrystal q hq) equal col
      have roleP := ((mem_crystalSites raw c.H p).mp hp).2
      have roleQ := ((mem_crystalSites raw c.H q).mp hq).2
      exact .step hp (by simp [fused, connected, roleP, roleQ, equal, bond]) (.seed hq (by simp))
  intro p crystal
  have within : p.z < c.H := by
    by_cases inside : p.z < c.H
    · exact inside
    · simp [Grid.raw, inside] at crystal
  have pCell : p ∈ cells := (mem_crystalSites raw c.H p).mpr ⟨within, crystal⟩
  obtain ⟨g, hg, hp⟩ := adhesionGroups_cover raw c.H (liveOfCrystal p pCell)
  have anyLevel : g.map Site.z ≠ [] := by
    intro gone
    have member : p.z ∈ g.map Site.z := List.mem_map.mpr ⟨p, hp, rfl⟩
    simp [gone] at member
  obtain ⟨lo, hlo⟩ : ∃ lo, (g.map Site.z).min? = some lo := by
    cases eq : (g.map Site.z).min? with
    | none => exact False.elim (anyLevel (List.min?_eq_none_iff.mp eq))
    | some lo => exact ⟨lo, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ hi, (g.map Site.z).max? = some hi := by
    cases eq : (g.map Site.z).max? with
    | none => exact False.elim (anyLevel (List.max?_eq_none_iff.mp eq))
    | some hi => exact ⟨hi, rfl⟩
  obtain ⟨u, hu, zu⟩ := List.mem_map.mp (List.min?_eq_some_iff.mp hlo).1
  obtain ⟨v, hv, zv⟩ := List.mem_map.mp (List.max?_eq_some_iff.mp hhi).1
  have low (s : Site c.n) (hs : s ∈ g) : lo ≤ s.z :=
    (List.min?_eq_some_iff.mp hlo).2 _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
  have high (s : Site c.n) (hs : s ∈ g) : s.z ≤ hi :=
    (List.max?_eq_some_iff.mp hhi).2 _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
  have hiWithin : hi < c.H := by
    rw [← zv]
    exact ((occupied_iff _ _ _).mp (adhesionGroups_occupied raw c.H hg hv)).1
  have rises (z : Nat) (loZ : lo ≤ z) (zHi : z < hi) :
      ∃ q : Fin c.n, (⟨z, q⟩ : Site c.n) ∈ g ∧ (⟨z + 1, q⟩ : Site c.n) ∈ g ∧
        raw ⟨z, q⟩ = .C ∧ raw ⟨z + 1, q⟩ = .C := by
    exact adhesionGroup_crosses_level raw c.H z hg hu hv (by omega) (by omega)
  have eachLayer (z : Nat) (loZ : lo ≤ z) (zHi : z ≤ hi) : ∃ s ∈ g, s.z = z ∧ raw s = .C := by
    by_cases below : z < hi
    · obtain ⟨q, atZ, _, cZ, _⟩ := rises z loZ below
      exact ⟨⟨z, q⟩, atZ, rfl, cZ⟩
    by_cases above : lo < z
    · obtain ⟨q, _, atZ, _, cZ⟩ := rises (z - 1) (by omega) (by omega)
      exact ⟨⟨z - 1 + 1, q⟩, atZ, by change z - 1 + 1 = z; omega, cZ⟩
    · exact ⟨p, hp, by have := low p hp; have := high p hp; omega, crystal⟩
  obtain ⟨cap, capG, capZ, capC⟩ := eachLayer hi (by have := low p hp; have := high p hp; omega) (Nat.le_refl _)
  obtain ⟨floor, floorG, floorZ, floorC⟩ := eachLayer lo (Nat.le_refl _) (by have := low p hp; have := high p hp; omega)
  have floorMem : floor ∈ cells := (mem_crystalSites raw c.H floor).mpr
    ⟨((occupied_iff _ _ _).mp (adhesionGroups_occupied raw c.H hg floorG)).1, floorC⟩
  have joined (z : Nat) : ∀ s ∈ cells, s.z = z → lo ≤ z → z ≤ hi → ConnectedIn cells (fused raw) s floor := by
    induction z using Nat.strongRecOn with
    | ind z ih =>
      intro s hs atZ loZ zHi
      by_cases bottom : z = lo
      · exact atSameRow s floor hs floorMem (by omega)
      · obtain ⟨q, _, _, cLow, cHigh⟩ := rises (z - 1) (by omega) (by omega)
        let lower : Site c.n := ⟨z - 1, q⟩
        let upper : Site c.n := ⟨z - 1 + 1, q⟩
        have lowerMem : lower ∈ cells := (mem_crystalSites _ _ _).mpr ⟨by change z - 1 < c.H; omega, cLow⟩
        have upperMem : upper ∈ cells := (mem_crystalSites _ _ _).mpr ⟨by change z - 1 + 1 < c.H; omega, cHigh⟩
        have vertical : fused raw upper lower = true := by simp [upper, lower, fused, connected, cLow, cHigh]
        exact connectedIn_trans (atSameRow s upper hs upperMem (by change s.z = z - 1 + 1; omega))
          (.step upperMem vertical (ih (z - 1) (by omega) lower lowerMem rfl (by omega) (by omega)))
  have toAnchor (s : Site c.n) (hs : s ∈ cells) (above : lo ≤ s.z) (below : s.z ≤ hi) :
      ConnectedIn cells (fused raw) s p :=
    connectedIn_trans (joined s.z s hs rfl above below)
      (connectedIn_symm (fun a b edge => fused_symmetric raw a b ▸ edge) (joined p.z p pCell rfl (low p hp) (high p hp)))
  have noVertical (q : Fin c.n) (role : raw ⟨hi, q⟩ = .C) : raw ⟨hi + 1, q⟩ ≠ .C := by
    intro above
    have bound : hi + 1 < c.H := by
      by_cases ok : hi + 1 < c.H
      · exact ok
      · have empty : raw ⟨hi + 1, q⟩ = .empty := by simp [raw, Grid.raw, ok]
        rw [empty] at above
        contradiction
    let here : Site c.n := ⟨hi, q⟩
    let next : Site c.n := ⟨hi + 1, q⟩
    have hereMem : here ∈ cells := (mem_crystalSites _ _ _).mpr ⟨hiWithin, role⟩
    have nextLive := liveOfCrystal next ((mem_crystalSites _ _ _).mpr ⟨bound, above⟩)
    have toP := toAnchor here hereMem (by change lo ≤ hi; have := low p hp; have := high p hp; omega) (Nat.le_refl _)
    have toG : ConnectedIn (occupied raw c.H) (connected raw) here p := by
      apply reaches_map cells (occupied raw c.H) (fused raw) (connected raw) _ _ id liveOfCrystal _ _ toP
      · exact fun _ _ _ _ edge => (Bool.and_eq_true_iff.mp edge).2
      · exact fun s hs seed => .seed (liveOfCrystal s hs) seed
    have hereG := adhesionGroups_closed raw c.H hg hp toG
    have vertical : connected raw next here = true := by simp [connected, here, next, role, above]
    have nextG := adhesionGroups_closed raw c.H hg hp (.step nextLive vertical toG)
    have impossible := high next nextG
    change hi + 1 ≤ hi at impossible
    omega
  let U := (occupied raw c.H).filter fun s => s.z ≤ hi
  have closed := support_subset_below_cap x controls hi noVertical
  refine ⟨cap, lo, U, low p hp, closed, ?_, ?_, ?_, ?_⟩
  · exact List.mem_filter.mpr ⟨liveOfCrystal p pCell, by simpa using high p hp⟩
  · exact toAnchor cap ((mem_crystalSites _ _ _).mpr ⟨by omega, capC⟩) (low cap capG) (high cap capG)
  · intro s hs
    have bound : s.z ≤ hi := of_decide_eq_true (List.mem_filter.mp hs).2
    omega
  · intro s hs above role
    have bound : s.z ≤ hi := of_decide_eq_true (List.mem_filter.mp hs).2
    have inside := ((occupied_iff _ _ _).mp (List.mem_filter.mp hs).1).1
    exact toAnchor s ((mem_crystalSites _ _ _).mpr ⟨inside, role⟩) above bound

private theorem fragment_crystal_support {x y : Skeleton c} (certs : HasCrystalSupportCertificates x)
    (keeps : ∀ p ∈ occupied (Grid.raw .empty x) c.H, Grid.raw .empty y p = Grid.raw .empty x p)
    (a : Site c.n) (crystal : Grid.raw .empty x a = .C) :
    ∃ b floor U, floor ≤ a.z ∧ CrystalSupportCertificate (Grid.raw .empty y) c.H a b floor U := by
  let raw := Grid.raw Role.empty x
  let out := Grid.raw Role.empty y
  obtain ⟨b, floor, U, low, cert⟩ := certs a crystal
  have survives (p : Site c.n) (live : p ∈ occupied raw c.H) : p ∈ occupied out c.H ∧ out p = raw p := by
    obtain ⟨bound, nonempty⟩ := (occupied_iff _ _ _).mp live
    have same : out p = raw p := keeps p live
    exact ⟨(occupied_iff _ _ _).mpr ⟨bound, fun h => nonempty (same.symm.trans h)⟩, same⟩
  have value (p : Site c.n) (hp : p ∈ crystalSites raw c.H) : out p = raw p := by
    obtain ⟨within, role⟩ := (mem_crystalSites _ _ _).mp hp
    exact keeps p ((occupied_iff _ _ _).mpr ⟨within, by change raw p ≠ .empty; simp [role]⟩)
  refine ⟨b, floor, U, low, ?_⟩
  have closed := support_subset_relabel raw out c.H U cert.closed (fun p hp => survives p (cert.closed.occupied p hp))
  have transferred := transport_crystal_support cert id 0 (fun _ => rfl) closed (fun _ h => h)
    (fun p hp => Or.inl ⟨p, hp, rfl, keeps p (cert.closed.occupied p hp)⟩) (fun p path => by
      apply fusion_map id _ _ path
      · intro p hp
        obtain ⟨within, role⟩ := (mem_crystalSites _ _ _).mp hp
        exact (mem_crystalSites out c.H p).mpr ⟨within, (value p hp).trans role⟩
      · intro p hp q hq edge
        change fused out p q = true
        change fused raw p q = true at edge
        simpa only [fused, connected, value p hp, value q hq] using edge)
  simpa only [id_eq, Nat.add_zero] using transferred

private theorem cut_crystal_support_certificates {H : Nat} {positive : 0 < H}
    (x : Skeleton ⟨4, H, by decide, positive⟩) (side : Side) :
    HasCrystalSupportCertificates (cut spatial x side) := by
  apply narrow_crystal_support_certificates _ (four_cut_K x rfl side)
  intro p q hp hq _ apart
  have keeps (s : Site 4) (live : s ∈ occupied (Grid.raw .empty (cut spatial x side)) H) : side.keeps s.q = true := by
    obtain ⟨bound, material⟩ := (occupied_iff _ _ _).mp live
    cases stays : side.keeps s.q with
    | true => rfl
    | false =>
      exact False.elim (material (by simpa [Grid.raw, bound] using cut_spatial_confined x side ⟨s.z, bound⟩ s.q stays))
  cases side with
  | front => exact frontHalfAdjacent p.q q.q apart (keeps p hp) (keeps q hq)
  | back => exact backHalfAdjacent p.q q.q apart (keeps p hp) (keeps q hq)

private theorem merge_cut_crystal_support_certificates {H : Nat} {positive : 0 < H}
    (x y : Skeleton ⟨4, H, by decide, positive⟩) :
    HasCrystalSupportCertificates (mergeHalves (cut spatial x .front) (cut spatial y .back)) := by
  let first := cut spatial x .front
  let second := cut spatial y .back
  let combined := mergeHalves first second
  have opposite : ∀ q : Fin 4, Side.back.keeps q = !Side.front.keeps q := by decide +kernel
  have preserves (p : Site 4) (r : Skeleton ⟨4, H, by decide, positive⟩)
      (same : ∀ z q, r z q ≠ .empty → combined z q = r z q)
      (live : p ∈ occupied (Grid.raw .empty r) H) : Grid.raw .empty combined p = Grid.raw .empty r p := by
    obtain ⟨bound, hh⟩ := (occupied_iff _ _ _).mp live
    simp only [Grid.raw, dite_eq_left bound] at hh ⊢
    exact same _ _ hh
  have keptFirst (p : Site 4) (live : p ∈ occupied (Grid.raw .empty first) H) :
      Grid.raw .empty combined p = Grid.raw .empty first p := by
    apply preserves p first _ live
    intro z q role
    cases keep : Side.front.keeps q with
    | true => simp [combined, mergeHalves, keep]
    | false => exact False.elim (role (cut_spatial_confined x .front z q keep))
  have keptSecond (p : Site 4) (live : p ∈ occupied (Grid.raw .empty second) H) :
      Grid.raw .empty combined p = Grid.raw .empty second p := by
    apply preserves p second _ live
    intro z q role
    cases keep : Side.front.keeps q with
    | false => simp [combined, mergeHalves, keep]
    | true => exact False.elim (role (cut_spatial_confined y .back z q (by simp [opposite, keep])))
  intro p material
  cases keep : Side.front.keeps p.q with
  | true =>
    apply fragment_crystal_support (cut_crystal_support_certificates x .front) keptFirst p
    simpa [combined, Grid.raw, mergeHalves, keep] using material
  | false =>
    apply fragment_crystal_support (cut_crystal_support_certificates y .back) keptSecond p
    simpa [combined, Grid.raw, mergeHalves, keep] using material

theorem supportRoot_fragment_cert {H : Nat} {positive : 0 < H}
    {x : Skeleton ⟨4, H, by decide, positive⟩} (root : SupportRoot x) : HasCrystalSupportCertificates x := by
  cases root with
  | @base x ground =>
    intro p crystal
    by_cases within : p.z < H
    · have role : x ⟨p.z, within⟩ p.q = .C := by simpa [Grid.raw, within] using crystal
      rcases ground.2 ⟨p.z, within⟩ p.q with gone | ordinary
      · exact False.elim (Role.noConfusion (role.symm.trans gone))
      · exact False.elim (Role.noConfusion (role.symm.trans ordinary.2))
    · simp [Grid.raw, within] at crystal
  | cut => exact cut_crystal_support_certificates _ _
  | @swap x y side =>
    cases side with
    | front => exact merge_cut_crystal_support_certificates x y
    | back => exact merge_cut_crystal_support_certificates y x
  | @crystallize color x =>
    let output := crystallize spatial color x
    intro a material
    let column : Skeleton ⟨4, H, by decide, positive⟩ := fun z q => if q = a.q then output z q else .empty
    have floor : G column := by
      apply solid_columns_grounded
      intro z q positive live
      by_cases same : q = a.q
      · have role : output z q ≠ .empty := by simpa [column, same] using live
        have supported := crystallize_solid_columns x color z q positive role
        simpa [column, same, output] using supported
      · exact False.elim (live (by simp [column, same]))
    have kept (p : Site 4) (live : p ∈ occupied (Grid.raw .empty column) H) :
        Grid.raw .empty output p = Grid.raw .empty column p := by
      obtain ⟨bound, role⟩ := (occupied_iff _ _ _).mp live
      by_cases same : p.q = a.q
      · simp [Grid.raw, column, bound, same]
      · exact False.elim (role (by simp [Grid.raw, column, bound, same]))
    have supports : HasCrystalSupportCertificates column := by
      apply narrow_crystal_support_certificates column (grounded_controllable column floor)
      intro p q pLive qLive _ apart
      have onColumn (p : Site 4) (live : p ∈ occupied (Grid.raw .empty column) H) : p.q = a.q := by
        obtain ⟨bound, role⟩ := (occupied_iff _ _ _).mp live
        by_cases h : p.q = a.q
        · exact h
        · exact False.elim (role (by simp [Grid.raw, column, bound, h]))
      exact False.elim (apart ((onColumn p pLive).trans (onColumn q qLive).symm))
    have anchor : Grid.raw .empty column a = .C := by simpa [Grid.raw, column, output] using material
    exact fragment_crystal_support supports kept a anchor

theorem four_kTail_pin_K {H : Nat} {positive : 0 < H}
    {r x : Skeleton ⟨4, H, by decide, positive⟩} (root : SupportRoot r)
    (tail : KTail r x lifts turns) : K (pin spatial x) :=
  four_kTail_pin_K_of_root_certificates (supportRoot_fragment_cert root) tail

theorem spatialMake_four_K_tail {H : Nat} {positive : 0 < H}
    (x : Skeleton ⟨4, H, by decide, positive⟩) (made : SpatialMake x) :
    ∃ r lifts turns, SupportRoot r ∧ KTail r x lifts turns := by
  induction made with
  | @base x hb =>
    exact ⟨x, 0, 0, .base hb, .root (supportRoot_four_K rfl (.base hb))⟩
  | @unary x op legal nonempty ih =>
    cases op with
    | cut side => exact ⟨cut spatial x side, 0, 0, .cut, .root (four_cut_K x rfl side)⟩
    | crystallize color => exact ⟨crystallize spatial color x, 0, 0, .crystallize,
        .root (grounded_controllable _ (crystallize_grounded x color))⟩
    | paint _ => exact ih
    | rotate k =>
      obtain ⟨r, lifts, turns, root, tail⟩ := ih
      exact ⟨r, lifts, turns + k, root, .rotate tail (controllable_rotate x k (kTail_controllable tail))⟩
    | pin =>
      obtain ⟨r, lifts, turns, root, tail⟩ := ih
      exact ⟨r, lifts + 1, turns, root, .pin tail (four_kTail_pin_K root tail)⟩
  | @binary x y op legalX legalY nonempty ihX ihY =>
    cases op with
    | stack =>
      obtain ⟨r, lifts, turns, root, tail⟩ := ihX
      exact ⟨r, lifts, turns, root, .stack tail (stack_preserves_K x y (kTail_controllable tail))⟩
    | swap side => exact ⟨swap spatial x y side, 0, 0, .swap, .root (four_swap_K x y rfl side)⟩

theorem four_closure_K {c : Config} (four : c.n = 4) (x : Skeleton c) (made : SpatialMake x) : K x := by
  rcases c with ⟨n, H, widthPositive, heightPositive⟩
  change n = 4 at four
  subst n
  obtain ⟨r, lifts, turns, root, tail⟩ := spatialMake_four_K_tail x made
  exact kTail_controllable tail

theorem make_four_K {c : Config} (four : c.n = 4) (x : Shape c) (made : Make x) : K (erase x) :=
  four_closure_K four (erase x) (make_erase x made)

end TMAM
