import TMAM.Erasure

namespace TMAM

def touchesPin (x : Raw n Role) (group : Group n) : Bool :=
  group.any fun p => x p == .P

def supportEdge (g h : Group n) : Bool := g != h && supports g h

def supportReach (groups : List (Group n)) (seed : Group n → Bool) : List (Group n) :=
  reach groups supportEdge seed

def supportedPins (x : Raw n Role) (height : Nat) : Bool :=
  (occupied x height).all fun p =>
    x p != .P || p.z == 0 || x { p with z := p.z - 1 } != .empty

def grounded (x : Skeleton c) : Bool :=
  let groups := adhesionGroups (Grid.raw .empty x) c.H
  (supportReach groups touchesGround).length == groups.length

def controllable (x : Skeleton c) : Bool :=
  let raw := Grid.raw .empty x
  let groups := adhesionGroups raw c.H
  supportedPins raw c.H &&
    ((supportReach groups fun g => touchesGround g || touchesPin raw g).length == groups.length)

def Stable (x : Skeleton c) : Prop := spatialF x = x

def G (x : Skeleton c) : Prop := grounded x = true

def K (x : Skeleton c) : Prop := controllable x = true

/-- Forbid a nonempty closed support set entirely outside the chosen seeds. -/
def NoSupportTrap (groups : List (Group n)) (seed : Group n → Bool) : Prop :=
  ∀ trap : List (Group n), trap ≠ [] → (∀ g ∈ trap, g ∈ groups) →
    (∀ g ∈ trap, ∃ h ∈ trap, supportEdge g h = true) → ∃ g ∈ trap, seed g = true

def NoSuspendedPinFreeCycle (x : Skeleton c) : Prop :=
  let raw := Grid.raw .empty x
  NoSupportTrap (adhesionGroups raw c.H) (fun g => touchesGround g || touchesPin raw g)

theorem supportReach_ground_stationary (groups : List (Group n)) {g : Group n}
    (reachable : g ∈ supportReach groups touchesGround) : g ∈ stationaryGroups groups := by
  have path := (reach_iff groups supportEdge touchesGround g).mp reachable
  clear reachable
  induction path with
  | seed inside ground => exact stationaryGroups_ground groups inside ground
  | @step a b inside contact _ previous =>
    apply stationaryGroups_greatest groups (a :: stationaryGroups groups) _ _ a (by simp)
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | old
      · exact inside
      · exact stationaryGroups_subset groups old
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | old
      · exact Or.inr ⟨b, List.mem_cons_of_mem _ previous, by simpa [supportEdge] using contact⟩
      · rcases stationaryGroups_supported groups old with ground | ⟨h, hh, different, edge⟩
        · exact Or.inl ground
        · exact Or.inr ⟨h, List.mem_cons_of_mem _ hh, different, edge⟩

theorem grounded_groups_stationary (x : Skeleton c) (onGround : G x) :
    let groups := adhesionGroups (Grid.raw .empty x) c.H
    ∀ g ∈ groups, g ∈ stationaryGroups groups := by
  let groups := adhesionGroups (Grid.raw .empty x) c.H
  have sub : List.Sublist (supportReach groups touchesGround) groups := reach_sublist _ _ _
  have length : (supportReach groups touchesGround).length = groups.length := by
    simpa [G, grounded, groups] using onGround
  change ∀ g ∈ groups, g ∈ stationaryGroups groups
  intro g mem
  have reachable : g ∈ supportReach groups touchesGround := by
    rw [sub.eq_of_length length]
    exact mem
  exact supportReach_ground_stationary groups reachable

theorem grounded_stable (x : Skeleton c) (onGround : G x) : Stable x :=
  spatialF_eq_when_all_fixed x (grounded_groups_stationary x onGround)

theorem stationary_reaches_of_no_trap (groups : List (Group n)) (seed : Group n → Bool)
    (groundSeed : ∀ g, touchesGround g = true → seed g = true)
    (noTrap : NoSupportTrap groups seed) {g : Group n} (fixed : g ∈ stationaryGroups groups) :
    Reaches groups supportEdge seed g := by
  let reached := supportReach groups seed
  let trap := (stationaryGroups groups).filter fun h => !decide (h ∈ reached)
  have inTrap (h : Group n) : h ∈ trap ↔ h ∈ stationaryGroups groups ∧ h ∉ reached := by
    simp [trap]
  apply (reach_iff groups supportEdge seed g).mp
  by_cases hit : g ∈ reached
  · exact hit
  · have member := (inTrap g).mpr ⟨fixed, hit⟩
    have nonempty : trap ≠ [] := fun h => by simp [h] at member
    have inside : ∀ h ∈ trap, h ∈ groups := fun h ht =>
      stationaryGroups_subset groups ((inTrap h).mp ht).1
    have closed : ∀ h ∈ trap, ∃ b ∈ trap, supportEdge h b = true := by
      intro h ht
      obtain ⟨static, miss⟩ := (inTrap h).mp ht
      rcases stationaryGroups_supported groups static with ground | ⟨b, hb, apart, contact⟩
      · exact False.elim (miss ((reach_iff groups supportEdge seed h).mpr
          (.seed (inside h ht) (groundSeed h ground))))
      · have edge : supportEdge h b = true := by simp [supportEdge, apart, contact]
        refine ⟨b, (inTrap b).mpr ⟨hb, ?_⟩, edge⟩
        intro path
        exact miss ((reach_iff groups supportEdge seed h).mpr
          (.step (inside h ht) edge ((reach_iff groups supportEdge seed b).mp path)))
    obtain ⟨h, ht, accepts⟩ := noTrap trap nonempty inside closed
    exact False.elim ((inTrap h).mp ht |>.2 ((reach_iff groups supportEdge seed h).mpr
      (.seed (inside h ht) accepts)))

theorem no_suspended_cycle_fixed_reaches (x : Skeleton c) (condition : NoSuspendedPinFreeCycle x) :
    let raw := Grid.raw .empty x
    let groups := adhesionGroups raw c.H
    ∀ g ∈ stationaryGroups groups,
      Reaches groups supportEdge (fun h => touchesGround h || touchesPin raw h) g := by
  dsimp
  intro g fixed
  exact stationary_reaches_of_no_trap _ _ (fun h ground => by simp [ground]) condition fixed

theorem crystal_free_stationary_reaches_ground (raw : Raw n Role) (height : Nat)
    (noCrystal : ∀ p ∈ occupied raw height, raw p ≠ .C) {g : Group n}
    (fixed : g ∈ stationaryGroups (adhesionGroups raw height)) :
    Reaches (adhesionGroups raw height) supportEdge touchesGround g := by
  let groups := adhesionGroups raw height
  have route (z : Nat) : ∀ g ∈ stationaryGroups groups, ∀ p ∈ g, p.z = z →
      Reaches groups supportEdge touchesGround g := by
    induction z using Nat.strongRecOn with
    | ind z previous =>
      intro g hg p hp atLayer
      have inside := stationaryGroups_subset groups hg
      rcases stationaryGroups_supported groups hg with ground | ⟨h, hh, apart, support⟩
      · exact .seed inside ground
      · obtain ⟨u, hu, below⟩ := List.any_eq_true.mp support
        obtain ⟨v, hv, _⟩ := List.any_eq_true.mp below
        have strict : v.z + 1 = p.z := supports_descends_single_layers
          (adhesionGroups_crystal_free_single_layer raw height noCrystal inside)
          (adhesionGroups_crystal_free_single_layer raw height noCrystal (stationaryGroups_subset groups hh))
          support p hp v hv
        exact .step inside (by simp [supportEdge, apart, support])
          (previous v.z (by omega) h hh v hv rfl)
  rcases stationaryGroups_supported groups fixed with ground | ⟨_, _, _, support⟩
  · exact .seed (stationaryGroups_subset groups fixed) ground
  · obtain ⟨p, hp, _⟩ := List.any_eq_true.mp support
    exact route p.z g fixed p hp rfl

theorem crystal_free_grounded_of_all_fixed (x : Skeleton c)
    (noCrystal : ∀ z q, x z q ≠ .C)
    (allFixed : ∀ g ∈ adhesionGroups (Grid.raw .empty x) c.H,
      g ∈ stationaryGroups (adhesionGroups (Grid.raw .empty x) c.H)) : G x := by
  let raw := Grid.raw Role.empty x
  let groups := adhesionGroups raw c.H
  have crystalFree (p : Site c.n) : raw p ≠ .C := by
    by_cases inside : p.z < c.H
    · simpa [raw, Grid.raw, inside] using noCrystal ⟨p.z, inside⟩ p.q
    · simp [raw, Grid.raw, inside]
  have reached : supportReach groups touchesGround = groups := by
    apply reach_eq_domain_of_all
    intro g hg
    exact crystal_free_stationary_reaches_ground raw c.H (fun p _ => crystalFree p) (allFixed g hg)
  change ((supportReach groups touchesGround).length == groups.length) = true
  simp [reached]

theorem crystal_free_stable_iff_grounded (x : Skeleton c) (noCrystal : ∀ z q, x z q ≠ .C) :
    Stable x ↔ G x :=
  ⟨fun stable => crystal_free_grounded_of_all_fixed x noCrystal
    (crystal_free_all_fixed_of_stable x stable noCrystal), grounded_stable x⟩

theorem pin_connectedIn_eq (raw : Raw n Role) (dom : Group n) {p q : Site n}
    (pin : raw p = .P) (path : ConnectedIn dom (connected raw) p q) : p = q := by
  cases path with
  | seed _ equal => exact of_decide_eq_true equal
  | step _ edge _ => simp [connected, pin] at edge

theorem stationary_reaches_within_fixed (groups : List (Group n)) (seed : Group n → Bool)
    (ground : ∀ g, touchesGround g = true → seed g = true) (condition : NoSupportTrap groups seed)
    {g : Group n} (fixed : g ∈ stationaryGroups groups) :
    Reaches (stationaryGroups groups) supportEdge seed g := by
  let static := stationaryGroups groups
  have allFixed : g ∈ stationaryGroups static :=
    stationaryGroups_greatest static static (fun _ h => h)
      (fun h hh => stationaryGroups_supported groups hh) g fixed
  apply stationary_reaches_of_no_trap static seed ground _ allFixed
  intro trap nonempty inside successors
  exact condition trap nonempty (fun h hh => stationaryGroups_subset groups (inside h hh)) successors

theorem group_reaches_of_walk (raw : Raw n Role) (height : Nat) (seed : Site n → Bool)
    {p : Site n} (path : Reaches (occupied raw height) (supportWalk raw) seed p)
    {g : Group n} (group : g ∈ adhesionGroups raw height) (inside : p ∈ g) :
    Reaches (adhesionGroups raw height) supportEdge (fun h => h.any seed) g := by
  induction path generalizing g with
  | seed _ accepted => exact .seed group (List.any_eq_true.mpr ⟨_, inside, accepted⟩)
  | @step a b aLive edge tail ih =>
    have bLive := reaches_domain tail
    by_cases same : b ∈ g
    · exact ih group same
    · rcases Bool.or_eq_true_iff.mp edge with bond | lower
      · have path : ConnectedIn (occupied raw height) (connected raw) b a :=
          .step bLive (connected_symmetric raw a b ▸ bond) (.seed aLive (by simp))
        exact False.elim (same (adhesionGroups_closed raw height group inside path))
      · obtain ⟨h, hg, hb⟩ := adhesionGroups_cover raw height bLive
        have different : g ≠ h := fun equal => same (equal.symm ▸ hb)
        have support : supports g h = true := List.any_eq_true.mpr
          ⟨a, inside, List.any_eq_true.mpr ⟨b, hb, lower⟩⟩
        exact .step group (by simp [supportEdge, different, support]) (ih hg hb)

theorem walk_of_group_connection (raw after : Raw n Role) (height cap : Nat) (seed : Site n → Bool)
    {g : Group n} (original : g ∈ adhesionGroups raw height)
    (survives : ∀ p ∈ g, p ∈ occupied after cap ∧ after p = raw p)
    {a b : Site n} (aIn : a ∈ g) (bIn : b ∈ g)
    (tail : Reaches (occupied after cap) (supportWalk after) seed b) :
    Reaches (occupied after cap) (supportWalk after) seed a := by
  have path := adhesionGroups_connectedIn raw height original aIn bIn
  unfold ConnectedIn at path
  clear bIn
  induction path with
  | seed _ accepted =>
    have equal := of_decide_eq_true accepted
    exact equal.symm ▸ tail
  | @step u v uLive edge rest ih =>
    have vLive := reaches_domain rest
    have back : ConnectedIn (occupied raw height) (connected raw) v u :=
      .step vLive (connected_symmetric raw u v ▸ edge) (.seed uLive (by simp))
    have vIn := adhesionGroups_closed raw height original aIn back
    have uRole : after u = raw u := (survives u aIn).2
    have vRole : after v = raw v := (survives v vIn).2
    have newBond : connected after u v = true := by
      simpa only [connected, uRole, vRole] using edge
    exact .step (survives u aIn).1 (Bool.or_eq_true_iff.mpr (Or.inl newBond)) (ih vIn)

def supportSeed (raw : Raw n Role) (withPin : Bool) (p : Site n) : Bool :=
  (p.z == 0) || (withPin && raw p == .P)

theorem walk_of_group_reaches (raw after : Raw n Role) (height cap : Nat) (withPin : Bool)
    (groups : List (Group n))
    (included : ∀ h ∈ groups, h ∈ adhesionGroups raw height)
    (survives : ∀ h ∈ groups, ∀ q ∈ h, q ∈ occupied after cap ∧ after q = raw q)
    {g : Group n} (path : Reaches groups supportEdge (fun h => h.any (supportSeed raw withPin)) g)
    {p : Site n} (inside : p ∈ g) :
    Reaches (occupied after cap) (supportWalk after) (supportSeed after withPin) p := by
  induction path generalizing p with
  | seed fixed accepted =>
    obtain ⟨a, ha, stop⟩ := List.any_eq_true.mp accepted
    have retained := survives _ fixed a ha
    have same : after a = raw a := retained.2
    exact walk_of_group_connection raw after height cap _ (included _ fixed) (survives _ fixed) inside ha
      (.seed retained.1 (by simpa only [supportSeed, same] using stop))
  | @step a b fixed edge previous ih =>
    have contact : supports a b = true := (Bool.and_eq_true_iff.mp edge).2
    obtain ⟨u, hu, vCandidates⟩ := List.any_eq_true.mp contact
    obtain ⟨v, hv, lower⟩ := List.any_eq_true.mp vCandidates
    have reachesLower := ih hv
    exact walk_of_group_connection raw after height cap _ (included _ fixed) (survives _ fixed) inside hu
      (.step (survives a fixed u hu).1 (Bool.or_eq_true_iff.mpr (Or.inr lower)) reachesLower)

theorem walk_of_fixed_group_reaches (x : Skeleton c) (withPin : Bool) {g : Group c.n}
    (path : Reaches (stationaryGroups (adhesionGroups (Grid.raw .empty x) c.H)) supportEdge
      (fun h => h.any (supportSeed (Grid.raw .empty x) withPin)) g)
    {p : Site c.n} (inside : p ∈ g) :
    Reaches (occupied (Grid.raw .empty (spatialF x)) c.H) (supportWalk (Grid.raw .empty (spatialF x)))
      (supportSeed (Grid.raw .empty (spatialF x)) withPin) p :=
  walk_of_group_reaches _ _ c.H c.H withPin _ (fun _ h => stationaryGroups_subset _ h)
    (fun h hh _ hq => spatialF_fixed_site x (List.mem_flatten.mpr ⟨h, hh, hq⟩)) path inside

theorem collapse_walk_of_fixed_paths (c : Config) (raw : Raw c.n Role) (height : Nat) (withPin : Bool)
    (paths : ∀ p ∈ (stationaryGroups (adhesionGroups raw height)).flatten, p.z < c.H →
      Reaches (occupied (Grid.raw .empty (collapse c .empty id raw height)) c.H)
        (supportWalk (Grid.raw .empty (collapse c .empty id raw height)))
        (supportSeed (Grid.raw .empty (collapse c .empty id raw height)) withPin) p)
    {p : Site c.n} (present : p ∈ occupied (Grid.raw .empty (collapse c .empty id raw height)) c.H) :
    Reaches (occupied (Grid.raw .empty (collapse c .empty id raw height)) c.H)
      (supportWalk (Grid.raw .empty (collapse c .empty id raw height)))
      (supportSeed (Grid.raw .empty (collapse c .empty id raw height)) withPin) p := by
  let after := Grid.raw Role.empty (collapse c .empty id raw height)
  let seed := supportSeed after withPin
  have route (z : Nat) : ∀ p ∈ occupied after c.H, p.z = z →
      Reaches (occupied after c.H) (supportWalk after) seed p := by
    induction z using Nat.strongRecOn with
    | ind z earlier =>
      intro p hp levelAt
      by_cases bottom : p.z = 0
      · exact .seed hp (by simp [seed, supportSeed, bottom])
      by_cases fixed : p ∈ (stationaryGroups (adhesionGroups raw height)).flatten
      · exact paths p fixed ((occupied_iff _ _ _).mp hp).1
      · obtain ⟨u, v, toU, hv, edge, level⟩ := collapse_moved_support c raw height hp
          (Nat.pos_of_ne_zero bottom) fixed
        have below : u.z = v.z + 1 := by simpa [lowerStep] using (Bool.and_eq_true_iff.mp edge).2
        have tail := earlier v.z (by omega) v hv rfl
        have arrives : u ∈ occupied after c.H := by
          exact reaches_domain (connectedIn_symm (fun a b h => connected_symmetric after a b ▸ h) toU)
        exact reaches_map (occupied after c.H) (occupied after c.H) (connected after) (supportWalk after)
          (fun a => decide (a = u)) seed id (fun _ h => h)
          (fun _ _ _ _ bond => Bool.or_eq_true_iff.mpr (Or.inl bond))
          (fun a _ accept => by
            have equal : a = u := of_decide_eq_true accept
            subst a
            exact .step arrives (Bool.or_eq_true_iff.mpr (Or.inr edge)) tail) toU
  exact route p.z p present rfl

theorem spatialF_walk_of_fixed_paths (x : Skeleton c) (withPin : Bool)
    (paths : ∀ g ∈ stationaryGroups (adhesionGroups (Grid.raw .empty x) c.H),
      Reaches (stationaryGroups (adhesionGroups (Grid.raw .empty x) c.H)) supportEdge
        (fun g => g.any (supportSeed (Grid.raw .empty x) withPin)) g) {p : Site c.n}
    (present : p ∈ occupied (Grid.raw .empty (spatialF x)) c.H) :
    Reaches (occupied (Grid.raw .empty (spatialF x)) c.H) (supportWalk (Grid.raw .empty (spatialF x)))
      (supportSeed (Grid.raw .empty (spatialF x)) withPin) p := by
  apply collapse_walk_of_fixed_paths c _ c.H withPin _ present
  intro q known _
  obtain ⟨g, hg, mem⟩ := List.mem_flatten.mp known
  exact walk_of_fixed_group_reaches x withPin (paths g hg) mem

theorem spatialF_walk_of_no_trap (x : Skeleton c) (withPin : Bool)
    (condition : NoSupportTrap (adhesionGroups (Grid.raw .empty x) c.H)
      (fun g => g.any (supportSeed (Grid.raw .empty x) withPin))) {p : Site c.n}
    (present : p ∈ occupied (Grid.raw .empty (spatialF x)) c.H) :
    Reaches (occupied (Grid.raw .empty (spatialF x)) c.H) (supportWalk (Grid.raw .empty (spatialF x)))
      (supportSeed (Grid.raw .empty (spatialF x)) withPin) p := by
  apply spatialF_walk_of_fixed_paths x withPin _ present
  intro g hg
  apply stationary_reaches_within_fixed _ _ _ condition hg
  intro h touches
  obtain ⟨q, hq, hz⟩ := List.any_eq_true.mp touches
  exact List.any_eq_true.mpr ⟨q, hq, by simp [supportSeed, hz]⟩

theorem collapse_supported_pins (c : Config) (raw : Raw c.n Role) (height : Nat) :
    supportedPins (Grid.raw .empty (collapse c .empty id raw height)) c.H = true := by
  let after := Grid.raw Role.empty (collapse c .empty id raw height)
  apply List.all_eq_true.mpr
  intro p hp
  by_cases pin : after p = .P
  · by_cases ground : p.z = 0
    · simp [after, pin, ground]
    have below : ∃ v ∈ occupied after c.H, lowerStep p v = true := by
      have within := ((occupied_iff _ _ _).mp hp).1
      by_cases fixed : p ∈ (stationaryGroups (adhesionGroups raw height)).flatten
      · obtain ⟨g, hg, inGroup⟩ := List.mem_flatten.mp fixed
        have oldPin : raw p = .P := (collapse_read_origin c raw height
          (settlement_keeps_fixed _ _ [] hg inGroup) within).2.symm.trans pin
        have singleton (u : Site c.n) (hu : u ∈ g) : p = u :=
          pin_connectedIn_eq raw _ oldPin (adhesionGroups_connectedIn raw height
            (stationaryGroups_subset _ hg) inGroup hu)
        rcases stationaryGroups_supported _ hg with onGround | ⟨h, hh, _, support⟩
        · obtain ⟨u, hu, hz⟩ := List.any_eq_true.mp onGround
          exact False.elim (ground (by simpa [singleton u hu] using hz))
        · obtain ⟨u, hu, inner⟩ := List.any_eq_true.mp support
          obtain ⟨v, hv, lower⟩ := List.any_eq_true.mp inner
          have edge : lowerStep p v = true := singleton u hu ▸ lower
          have directly : p.z = v.z + 1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp edge).2
          exact ⟨v, (collapse_read_origin c raw height (settlement_keeps_fixed _ _ [] hh hv) (by omega)).1, edge⟩
      · obtain ⟨u, v, path, hv, edge, _⟩ := collapse_moved_support c raw height hp (Nat.pos_of_ne_zero ground) fixed
        exact ⟨v, hv, (pin_connectedIn_eq after _ pin path) ▸ edge⟩
    obtain ⟨v, hv, edge⟩ := below
    have eq : v = {p with z := p.z - 1} := by
      obtain ⟨col, level⟩ := Bool.and_eq_true_iff.mp edge
      have hq : p.q = v.q := by simpa using col
      have hz : p.z = v.z + 1 := by simpa using level
      cases p
      cases v
      simp_all
    have present := (occupied_iff _ _ _).mp hv |>.2
    rw [eq] at present
    change (after p != .P || p.z == 0 || after {p with z := p.z - 1} != .empty) = true
    simp [pin, ground, present]
  · change (after p != .P || p.z == 0 || after {p with z := p.z - 1} != .empty) = true
    simp [pin]

theorem spatialF_supported_pins (x : Skeleton c) :
    supportedPins (Grid.raw .empty (spatialF x)) c.H = true :=
  collapse_supported_pins c (Grid.raw .empty x) c.H

theorem controllable_stable (x : Skeleton c) (condition : K x) : Stable x := by
  let raw := Grid.raw Role.empty x
  let groups := adhesionGroups raw c.H
  let seed := fun g => touchesGround g || touchesPin raw g
  obtain ⟨pins, complete⟩ := Bool.and_eq_true_iff.mp condition
  change ((reach groups supportEdge seed).length == groups.length) = true at complete
  have links : supportReach groups seed = groups := (reach_sublist groups supportEdge seed).eq_of_length
    (by simpa using complete)
  apply spatialF_eq_when_all_fixed x
  apply stationaryGroups_greatest groups groups (fun _ h => h)
  intro g hg
  have reachable : g ∈ supportReach groups seed := by rwa [links]
  have path := (reach_iff groups supportEdge seed g).mp reachable
  cases path with
  | step _ edge tail =>
    exact Or.inr ⟨_, reaches_domain tail, by simpa [supportEdge] using edge⟩
  | seed _ accepted =>
    rcases Bool.or_eq_true_iff.mp accepted with ground | hasPin
    · exact Or.inl ground
    · obtain ⟨p, hp, isPin⟩ := List.any_eq_true.mp hasPin
      have pRole : raw p = .P := by simpa using isPin
      by_cases ground : p.z = 0
      · exact Or.inl (List.any_eq_true.mpr ⟨p, hp, by simp [ground]⟩)
      let v : Site c.n := {p with z := p.z - 1}
      have present := adhesionGroups_occupied raw c.H hg hp
      have blocked : raw v ≠ .empty := by
        have below := List.all_eq_true.mp pins _ present
        change (raw p != .P || p.z == 0 || raw v != .empty) = true at below
        simpa [pRole, ground] using below
      have inSites := (occupied_iff raw c.H p).mp present |>.1
      have inHeight : v.z < c.H := by dsimp [v]; omega
      obtain ⟨h, hh, hv⟩ := adhesionGroups_cover raw c.H ((occupied_iff _ _ _).mpr ⟨inHeight, blocked⟩)
      have apart : g ≠ h := by
        intro equal
        have same := pin_connectedIn_eq raw _ pRole
          (adhesionGroups_connectedIn raw c.H hg hp (equal.symm ▸ hv))
        have hz := congrArg Site.z same
        dsimp [v] at hz
        omega
      exact Or.inr ⟨h, hh, apart, List.any_eq_true.mpr
        ⟨p, hp, List.any_eq_true.mpr ⟨v, hv, by simp [v]; omega⟩⟩⟩

theorem group_support_seed (raw : Raw n Role) (withPin : Bool) (g : Group n) :
    g.any (supportSeed raw withPin) = (touchesGround g || (withPin && touchesPin raw g)) := by
  induction g with
  | nil => cases withPin <;> rfl
  | cons p rest ih =>
    cases withPin <;> simp [List.any_cons, supportSeed, touchesGround, touchesPin,
      Bool.or_assoc, Bool.or_comm, Bool.or_left_comm] at ih ⊢ <;> grind

theorem settlement_stable_of_no_cycle (x : Skeleton c) (condition : NoSuspendedPinFreeCycle x) :
    K (spatialF x) ∧ Stable (spatialF x) := by
  let raw := Grid.raw Role.empty x
  let after := Grid.raw Role.empty (spatialF x)
  let groups := adhesionGroups after c.H
  have input : NoSupportTrap (adhesionGroups raw c.H) (fun g => g.any (supportSeed raw true)) := by
    change NoSupportTrap (adhesionGroups raw c.H) (fun g => touchesGround g || touchesPin raw g) at condition
    simpa only [group_support_seed, Bool.true_and] using condition
  have paths : ∀ g ∈ groups, Reaches groups supportEdge (fun g => touchesGround g || touchesPin after g) g := by
    intro g hg
    obtain ⟨p, hp⟩ := adhesionGroup_has_site after c.H hg
    have walk := spatialF_walk_of_no_trap x true input (adhesionGroups_occupied after c.H hg hp)
    simpa only [group_support_seed, Bool.true_and] using group_reaches_of_walk after c.H _ walk hg hp
  have reached := reach_eq_domain_of_all groups supportEdge _ paths
  have controls : K (spatialF x) := Bool.and_eq_true_iff.mpr
    ⟨spatialF_supported_pins x, by
      change ((reach groups supportEdge (fun g => touchesGround g || touchesPin after g)).length == groups.length) = true
      simp [reached]⟩
  exact ⟨controls, controllable_stable _ controls⟩

theorem settlement_grounded_of_no_cycle (x : Skeleton c)
    (condition : NoSupportTrap (adhesionGroups (Grid.raw .empty x) c.H) touchesGround) :
    G (spatialF x) := by
  let raw := Grid.raw Role.empty x
  let after := Grid.raw Role.empty (spatialF x)
  let groups := adhesionGroups after c.H
  have input : NoSupportTrap (adhesionGroups raw c.H) (fun g => g.any (supportSeed raw false)) := by
    simpa only [group_support_seed, Bool.false_and, Bool.or_false] using condition
  have paths : ∀ g ∈ groups, Reaches groups supportEdge touchesGround g := by
    intro g hg
    obtain ⟨p, hp⟩ := adhesionGroup_has_site after c.H hg
    have walk := spatialF_walk_of_no_trap x false input (adhesionGroups_occupied after c.H hg hp)
    simpa only [group_support_seed, Bool.false_and, Bool.or_false] using
      group_reaches_of_walk after c.H _ walk hg hp
  have reached := reach_eq_domain_of_all groups supportEdge touchesGround paths
  change ((supportReach groups touchesGround).length == groups.length) = true
  simp [supportReach, reached]

theorem crystal_free_collapse_grounded (c : Config) (raw : Raw c.n Role) (height : Nat)
    (gap : ∀ q, raw ⟨c.H, q⟩ = .empty)
    (noCrystal : ∀ z q, collapse c .empty id raw height [] z q ≠ .C) :
    G (collapse c .empty id raw height) := by
  let after := Grid.raw Role.empty (collapse c .empty id raw height)
  let fixed := stationaryGroups (adhesionGroups raw height)
  let low := fixed.filter (fun g => g.all (fun p => p.z < c.H))
  have members {g : Group c.n} (hg : g ∈ low) : g ∈ fixed ∧ ∀ p ∈ g, p.z < c.H := by
    simpa [low] using hg
  have inLow {g : Group c.n} (hg : g ∈ fixed) {p : Site c.n} (hp : p ∈ g) (within : p.z < c.H) :
      g ∈ low := by
    apply List.mem_filter.mpr
    refine ⟨hg, List.all_eq_true.mpr fun q hq => decide_eq_true ?_⟩
    exact (adhesionGroup_gap raw height c.H gap (stationaryGroups_subset _ hg) hp hq).mp within
  have survives (g : Group c.n) (hg : g ∈ low) (p : Site c.n) (hp : p ∈ g) :
      p ∈ occupied after c.H ∧ after p = raw p :=
    collapse_read_origin c raw height (settlement_keeps_fixed _ _ [] (members hg).1 hp)
      ((members hg).2 p hp)
  have row {g : Group c.n} (hg : g ∈ low) : ∀ p ∈ g, ∀ u ∈ g, p.z = u.z := by
    apply adhesionGroup_layer_of_no_crystal raw height (stationaryGroups_subset _ (members hg).1)
    intro p hp
    have within := (members hg).2 p hp
    rw [← (survives g hg p hp).2]
    change (if h : p.z < c.H then collapse c .empty id raw height [] ⟨p.z, h⟩ p.q else .empty) ≠ .C
    rw [dite_eq_left within]
    exact noCrystal ⟨p.z, within⟩ p.q
  have routes (z : Nat) : ∀ g ∈ low, ∀ p ∈ g, p.z = z →
      Reaches low supportEdge (fun h => h.any (supportSeed raw false)) g := by
    induction z using Nat.strongRecOn with
    | ind z earlier =>
      intro g hg p hp atLayer
      rcases stationaryGroups_supported _ (members hg).1 with ground | ⟨h, hh, apart, edge⟩
      · obtain ⟨q, hq, hz⟩ := List.any_eq_true.mp ground
        exact .seed hg (List.any_eq_true.mpr ⟨q, hq, by simp [supportSeed, hz]⟩)
      · obtain ⟨u, hu, inner⟩ := List.any_eq_true.mp edge
        obtain ⟨v, hv, lower⟩ := List.any_eq_true.mp inner
        have step : u.z = v.z + 1 := by simpa using (Bool.and_eq_true_iff.mp lower).2
        have same := row hg p hp u hu
        have under := (members hg).2 u hu
        exact .step hg (by simp [supportEdge, apart, edge])
          (earlier v.z (by omega) h (inLow hh hv (by omega)) v hv rfl)
  let groups := adhesionGroups after c.H
  have groundedPaths : ∀ g ∈ groups, Reaches groups supportEdge touchesGround g := by
    intro g hg
    obtain ⟨p, hp⟩ := adhesionGroup_has_site after c.H hg
    have live := adhesionGroups_occupied after c.H hg hp
    have walk := collapse_walk_of_fixed_paths c raw height false (fun q hq within => by
      obtain ⟨b, hb, mem⟩ := List.mem_flatten.mp hq
      have below := inLow hb mem within
      exact walk_of_group_reaches raw after height c.H false low
        (fun _ h => stationaryGroups_subset _ (members h).1) survives (routes q.z b below q mem rfl) mem) live
    simpa only [group_support_seed, Bool.false_and, Bool.or_false] using
      group_reaches_of_walk after c.H _ walk hg hp
  have reached := reach_eq_domain_of_all groups supportEdge touchesGround groundedPaths
  change ((supportReach groups touchesGround).length == groups.length) = true
  simp [supportReach, reached]

theorem crystal_free_spatialF_grounded (x : Skeleton c) (noCrystal : ∀ z q, spatialF x z q ≠ .C) :
    G (spatialF x) :=
  crystal_free_collapse_grounded c (Grid.raw .empty x) c.H (by intro q; simp [Grid.raw]) noCrystal

theorem crystal_free_stack_grounded (x y : Skeleton c)
    (noCrystal : ∀ z q, stack spatial x y z q ≠ .C) : G (stack spatial x y) :=
  crystal_free_collapse_grounded c (stackInput spatial x y) (2 * c.H + 1)
    (by intro q; simp [stackInput, Grid.raw, spatial]) noCrystal

theorem crystal_free_cut_grounded (x : Skeleton c) (side : Side)
    (noCrystal : ∀ z q, cut spatial x side z q ≠ .C) : G (cut spatial x side) := by
  let raw := Grid.raw Role.empty x
  let kept : Raw c.n Role := fun p => if side.keeps p.q then raw p else .empty
  have bound (p : Site c.n) (outside : c.H ≤ p.z) : kept p = .empty := by
    simp [kept, raw, Grid.raw, Nat.not_lt_of_ge outside]
  obtain ⟨input, eq⟩ := collapse_spatial_exists_F c kept (fusionGroups raw c.H) bound
  change collapse c .empty id kept c.H (fusionGroups raw c.H) = spatialF input at eq
  have same : cut spatial x side = spatialF input := eq
  rw [same] at noCrystal ⊢
  exact crystal_free_spatialF_grounded input noCrystal

theorem crystal_free_pin_grounded (x : Skeleton c)
    (noCrystal : ∀ z q, pin spatial x z q ≠ .C) : G (pin spatial x) := by
  have bound (p : Site c.n) (outside : c.H ≤ p.z) : pinInput spatial x p = .empty := by
    have pos := c.heightPositive
    rcases p with ⟨z, q⟩
    cases z with
    | zero => change c.H ≤ 0 at outside; omega
    | succ z =>
      have notUnder : ¬z < c.H - 1 := by change c.H ≤ z + 1 at outside; omega
      simp [pinInput, notUnder, spatial]
  obtain ⟨input, eq⟩ := collapse_spatial_exists_F c (pinInput spatial x) [] bound
  have same : pin spatial x = spatialF input := eq
  rw [same] at noCrystal ⊢
  exact crystal_free_spatialF_grounded input noCrystal

theorem grounded_of_walks (x : Skeleton c)
    (paths : ∀ p ∈ occupied (Grid.raw .empty x) c.H,
      Reaches (occupied (Grid.raw .empty x) c.H) (supportWalk (Grid.raw .empty x)) (·.z == 0) p) : G x := by
  let raw := Grid.raw Role.empty x
  let groups := adhesionGroups raw c.H
  have allPaths : ∀ g ∈ groups, Reaches groups supportEdge touchesGround g := by
    intro g hg
    obtain ⟨p, hp⟩ := adhesionGroup_has_site raw c.H hg
    exact group_reaches_of_walk raw c.H (·.z == 0) (paths p (adhesionGroups_occupied _ _ hg hp)) hg hp
  have reached := reach_eq_domain_of_all groups supportEdge touchesGround allPaths
  change ((reach groups supportEdge touchesGround).length == groups.length) = true
  simp [reached]

theorem grounded_walk_in (x : Skeleton c) (onGround : G x) (after : Raw c.n Role) (height : Nat)
    (survives : ∀ p ∈ occupied (Grid.raw .empty x) c.H, p ∈ occupied after height ∧ after p = Grid.raw .empty x p)
    {p : Site c.n} (live : p ∈ occupied (Grid.raw .empty x) c.H) :
    Reaches (occupied after height) (supportWalk after) (·.z == 0) p := by
  let raw := Grid.raw Role.empty x
  let groups := adhesionGroups raw c.H
  obtain ⟨g, hg, hm⟩ := adhesionGroups_cover raw c.H live
  have length : (reach groups supportEdge touchesGround).length = groups.length := by
    change ((reach groups supportEdge touchesGround).length == groups.length) = true at onGround
    simpa using onGround
  have covered := (reach_sublist groups supportEdge touchesGround).eq_of_length length
  have hit : g ∈ reach groups supportEdge touchesGround := by rwa [covered]
  have path := (reach_iff groups supportEdge touchesGround g).mp hit
  have toSeed : Reaches groups supportEdge (fun h => h.any (supportSeed raw false)) g := by
    simpa only [group_support_seed, Bool.false_and, Bool.or_false] using path
  have walk := walk_of_group_reaches raw after c.H height false groups (fun _ h => h)
    (fun h hh q hq => survives q (adhesionGroups_occupied _ _ hh hq)) toSeed hm
  change Reaches (occupied after height) (supportWalk after) (fun s => s.z == 0 || false && after s == .P) p at walk
  simpa only [Bool.false_and, Bool.or_false] using walk

theorem grounded_rotate (x : Skeleton c) (turns : Nat) (onGround : G x) : G (rotate x turns) := by
  let raw := Grid.raw Role.empty x
  let after := Grid.raw Role.empty (rotate x turns)
  let move (p : Site c.n) : Site c.n := {p with q := turnCol p.q turns}
  let undo (p : Site c.n) : Site c.n := {p with q := unturnCol p.q turns}
  have point (p : Site c.n) : after (move p) = raw p := by
    by_cases inside : p.z < c.H
    · change (if h : p.z < c.H then x ⟨p.z, h⟩ (unturnCol (turnCol p.q turns) turns) else .empty) = raw p
      simp [Grid.raw, raw, inside, unturn_turn]
    · simp [after, raw, move, Grid.raw, inside]
  have sameCol (a b : Site c.n) : ((move a).q == (move b).q) = (a.q == b.q) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact ⟨turnCol_injective turns, fun eq => congrArg (fun q => turnCol q turns) eq⟩
  have moves (p : Site c.n) (hp : p ∈ occupied raw c.H) : move p ∈ occupied after c.H := by
    obtain ⟨within, present⟩ := (occupied_iff _ _ _).mp hp
    exact (occupied_iff _ _ _).mpr ⟨within, point p ▸ present⟩
  apply grounded_of_walks
  intro p hp
  have back : move (undo p) = p := by cases p; simp [move, undo, turn_unturn]
  have old : undo p ∈ occupied raw c.H := by
    obtain ⟨within, present⟩ := (occupied_iff _ _ _).mp hp
    refine (occupied_iff _ _ _).mpr ⟨within, ?_⟩
    change after p ≠ .empty at present
    rw [← point (undo p), back]
    exact present
  have walk := grounded_walk_in x onGround raw c.H (fun a ha => ⟨ha, rfl⟩) old
  rw [← back]
  apply reaches_map (occupied raw c.H) (occupied after c.H) (supportWalk raw) (supportWalk after)
    (·.z == 0) (·.z == 0) move moves _ _ walk
  · intro a _ b _ edge
    have adjacent : ringAdjacent (move a).q (move b).q = ringAdjacent a.q b.q := rotate_adjacency _ _ _
    simpa only [supportWalk, connected, lowerStep, point, sameCol, adjacent] using edge
  · intro a ha seed
    exact .seed (moves a ha) seed

theorem crystal_free_swap_grounded (x y : Skeleton c) (outlet : Side)
    (noCrystal : ∀ z q, swap spatial x y outlet z q ≠ .C) : G (swap spatial x y outlet) := by
  have merge (a b : Skeleton c) (free : ∀ z q, mergeHalves (cut spatial a .front) (cut spatial b .back) z q ≠ .C) :
      G (mergeHalves (cut spatial a .front) (cut spatial b .back)) := by
    let first := cut spatial a .front
    let second := cut spatial b .back
    let after := Grid.raw Role.empty (mergeHalves first second)
    have opposite (q : Fin c.n) : Side.back.keeps q = !Side.front.keeps q := by
      by_cases h : q.val < c.n / 2
      · simp [Side.keeps, h, show ¬c.n / 2 ≤ q.val by omega]
      · simp [Side.keeps, h, show c.n / 2 ≤ q.val by omega]
    have keepFirst (z : Fin c.H) (q : Fin c.n) (occupied : first z q ≠ .empty) :
        mergeHalves first second z q = first z q := by
      cases h : Side.front.keeps q with
      | true => simp [mergeHalves, h]
      | false => exact False.elim (occupied (cut_spatial_confined a .front z q h))
    have keepSecond (z : Fin c.H) (q : Fin c.n) (occupied : second z q ≠ .empty) :
        mergeHalves first second z q = second z q := by
      cases h : Side.front.keeps q with
      | false => simp [mergeHalves, h]
      | true => exact False.elim (occupied (cut_spatial_confined b .back z q (by simp [opposite, h])))
    have transfer (part : Skeleton c) (agreement : ∀ z q, part z q ≠ .empty → mergeHalves first second z q = part z q)
        (onGround : G part) {p : Site c.n} (live : p ∈ occupied (Grid.raw .empty part) c.H) :
        Reaches (occupied after c.H) (supportWalk after) (·.z == 0) p := by
      apply grounded_walk_in part onGround after c.H _ live
      intro r hr
      obtain ⟨within, value⟩ := (occupied_iff _ _ _).mp hr
      have same : after r = Grid.raw .empty part r := by
        simp only [after, Grid.raw, within, dite_true] at value ⊢
        exact agreement _ _ value
      exact ⟨(occupied_iff _ _ _).mpr ⟨within, same ▸ value⟩, same⟩
    have groundedFirst : G first := crystal_free_cut_grounded a .front (fun z q equal =>
      free z q ((keepFirst z q (by change first z q = .C at equal; simp [equal])).trans equal))
    have groundedSecond : G second := crystal_free_cut_grounded b .back (fun z q equal =>
      free z q ((keepSecond z q (by change second z q = .C at equal; simp [equal])).trans equal))
    apply grounded_of_walks
    intro p hp
    obtain ⟨within, value⟩ := (occupied_iff _ _ _).mp hp
    cases side : Side.front.keeps p.q with
    | true =>
      apply transfer first keepFirst groundedFirst
      exact (occupied_iff _ _ _).mpr ⟨within, by simpa [after, Grid.raw, within, mergeHalves, side] using value⟩
    | false =>
      apply transfer second keepSecond groundedSecond
      exact (occupied_iff _ _ _).mpr ⟨within, by simpa [after, Grid.raw, within, mergeHalves, side] using value⟩
  cases outlet with
  | front => exact merge x y noCrystal
  | back => exact merge y x noCrystal

theorem crystal_free_make_grounded (x : Skeleton c) (made : SpatialMake x)
    (noCrystal : ∀ z q, x z q ≠ .C) : G x := by
  induction made with
  | @base grid base =>
    apply grounded_of_walks
    intro p hp
    obtain ⟨within, value⟩ := (occupied_iff _ _ _).mp hp
    rcases base.2 ⟨p.z, within⟩ p.q with absent | ground
    · exact False.elim (value (by simpa [spatial, Grid.raw, within] using absent))
    · exact .seed hp (beq_iff_eq.mpr ground.1)
  | @unary grid op _ _ ih =>
    cases op with
    | rotate turns =>
      apply grounded_rotate grid turns
      apply ih
      intro z q
      have h := noCrystal z (turnCol q turns)
      change grid z (unturnCol (turnCol q turns) turns) ≠ .C at h
      simpa only [unturn_turn] using h
    | cut side => exact crystal_free_cut_grounded grid side noCrystal
    | pin => exact crystal_free_pin_grounded grid noCrystal
    | paint _ => exact ih noCrystal
    | crystallize color =>
      have exactGrid : crystallize spatial color grid = grid := by
        funext z q
        have free := noCrystal z q
        change crystallize spatial color grid z q ≠ .C at free
        unfold crystallize at free ⊢
        dsimp only at free ⊢
        split at ⊢
        · rename_i filled
          exact False.elim (free (ite_eq_left filled))
        · rfl
      change G (crystallize spatial color grid)
      rw [exactGrid]
      exact ih (exactGrid ▸ noCrystal)
  | @binary a b op _ _ _ _ _ =>
    cases op with
    | stack => exact crystal_free_stack_grounded a b noCrystal
    | swap side => exact crystal_free_swap_grounded a b side noCrystal

def floorLayer (c : Config) (empty : α) (feed : Fin c.n → α) : Grid c α :=
  fun z q => if z.val = 0 then feed q else empty

def layerColumns (m : Materials α) (feed : Fin n → α) : List (Fin n) :=
  (List.finRange n).filter fun q => m.role (feed q) != .empty

def layerAdhesion (m : Materials α) (feed : Fin n → α) (a b : Fin n) : Bool :=
  (m.role (feed a) == .N) && (m.role (feed b) == .N) && ringAdjacent a b

theorem stack_layer_on_fixed_lower (m : Materials α) (emptyRole : ∀ a, m.role a = .empty ↔ a = m.empty)
    (lower : Grid c α) (target : Fin c.H) (feed : Fin c.n → α) (feedNoCrystal : ∀ q, m.role (feed q) ≠ .C)
    (lowerFixed : let raw := m.role ∘ stackInput m lower (floorLayer c m.empty feed)
      ∀ p ∈ occupied raw (2 * c.H + 1), p.z < c.H →
        p ∈ (stationaryGroups (adhesionGroups raw (2 * c.H + 1))).flatten)
    (clearance : ∀ z q, target.val ≤ z.val → feed q ≠ m.empty → lower z q = m.empty)
    (contact : target.val = 0 ∨ ∀ q ∈ layerColumns m feed,
      Reaches (layerColumns m feed) (layerAdhesion m feed)
        (fun q => m.role (lower ⟨target.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) target.isLt⟩ q) != .empty) q) :
    stack m lower (floorLayer c m.empty feed) =
      fun z q => if z = target ∧ m.role (feed q) ≠ .empty then feed q else lower z q := by
  let source := c.H + 1
  let height := 2 * c.H + 1
  let input := stackInput m lower (floorLayer c m.empty feed)
  let raw := m.role ∘ input
  let groups := adhesionGroups raw height
  let fixed := (stationaryGroups groups).flatten
  have eRole : m.role m.empty = .empty := (emptyRole _).2 rfl
  have gap (q : Fin c.n) : raw ⟨c.H, q⟩ = .empty := by
    simp [raw, input, stackInput, Grid.raw, eRole]
  have lowerAt (p : Site c.n) (h : p.z < c.H) : input p = lower ⟨p.z, h⟩ p.q := by
    have b : p.z < c.H + 1 := by omega
    simp [input, stackInput, Grid.raw, b, h]
  have atSource (q : Fin c.n) : input ⟨source, q⟩ = feed q := by
    simp [input, source, stackInput, Grid.raw, floorLayer, c.heightPositive]
  have inputAtSource (p : Site c.n) (h : p.z = source) : input p = feed p.q := by
    have equal : p = (⟨source, p.q⟩ : Site c.n) := by
      rcases p with ⟨z, q⟩
      exact congrArg (fun w => Site.mk w q) h
    rw [equal]
    exact atSource p.q
  have levels {p : Site c.n} (present : p ∈ occupied raw height) : p.z < c.H ∨ p.z = source := by
    by_cases h : p.z < c.H
    · exact Or.inl h
    by_cases yes : p.z = source
    · exact Or.inr yes
    have nonempty := (occupied_iff _ _ _).mp present |>.2
    by_cases inLower : p.z < c.H + 1
    · have zero : p.z = c.H := by omega
      exact False.elim (nonempty (by cases p; cases zero; exact gap _))
    · have notZero : p.z - (c.H + 1) ≠ 0 := by dsimp [source] at yes; omega
      exact False.elim (nonempty (by simp [raw, input, stackInput, inLower, Grid.raw, floorLayer, notZero, eRole]))
  have steady (p : Site c.n) : p ∈ fixed ↔ p ∈ occupied raw height ∧ p.z ≠ source := by
    constructor
    · intro fp
      obtain ⟨g, hg, hp⟩ := List.mem_flatten.mp fp
      have own := stationaryGroups_subset groups hg
      have alive := adhesionGroups_occupied raw height own hp
      refine ⟨alive, ?_⟩
      intro top
      have high (u : Site c.n) (hu : u ∈ g) : u.z = source := by
        have same := adhesionGroup_gap raw height c.H gap own hp hu
        rcases levels (adhesionGroups_occupied raw height own hu) with low | row
        · have alt := same.mpr low
          dsimp [source] at top; omega
        · exact row
      rcases stationaryGroups_supported groups hg with ground | ⟨b, hb, _, edge⟩
      · obtain ⟨u, hu, hz⟩ := List.any_eq_true.mp ground
        have z0 : u.z = 0 := by simpa using hz
        have tooHigh := high u hu
        dsimp [source] at tooHigh; omega
      · obtain ⟨u, hu, inner⟩ := List.any_eq_true.mp edge
        obtain ⟨v, hv, aligned⟩ := List.any_eq_true.mp inner
        have equal : v.z = c.H := by
          have level : u.z = v.z + 1 := by simpa using (Bool.and_eq_true_iff.mp aligned).2
          have tooHigh := high u hu
          dsimp [source] at tooHigh; omega
        have existsV := adhesionGroups_occupied raw height (stationaryGroups_subset groups hb) hv
        have notGap := (occupied_iff _ _ _).mp existsV |>.2
        exact notGap (by cases v; cases equal; exact gap _)
    · intro ⟨present, notTop⟩
      exact lowerFixed p present ((levels present).resolve_right notTop)
  have srcRow (p : Site c.n) : p ∈ occupiedRow raw height source ↔
      p.z = source ∧ feed p.q ≠ m.empty := by
    constructor
    · intro hp
      have atZ : p.z = source := by simpa using (List.mem_filter.mp hp).2
      have material := (occupied_iff _ _ _).mp (List.mem_filter.mp hp).1 |>.2
      refine ⟨atZ, ?_⟩
      change m.role (input p) ≠ .empty at material
      rw [inputAtSource p atZ] at material
      exact mt (emptyRole _).mpr material
    · intro ⟨row, present⟩
      have atH : p.z < height := by have := c.heightPositive; dsimp [source, height] at *; omega
      have material : raw p ≠ .empty := by
        change m.role (input p) ≠ .empty
        rw [inputAtSource p row]
        exact mt (emptyRole _).mp present
      exact List.mem_filter.mpr ⟨(occupied_iff _ _ _).mpr ⟨atH, material⟩, by simpa using row⟩
  have floorPaths : target.val = 0 ∨ ∀ p ∈ occupiedRow raw height source,
      Reaches (occupiedRow raw height source) (connected raw) (hasFloor fixed target.val source) p := by
    by_cases zero : target.val = 0
    · exact Or.inl zero
    have paths := contact.resolve_left zero
    apply Or.inr
    intro p hp
    have ⟨onTop, pLive⟩ := (srcRow p).mp hp
    have colLive : p.q ∈ layerColumns m feed := by simp [layerColumns, emptyRole, pLive]
    let loc := fun q : Fin c.n => (⟨source, q⟩ : Site c.n)
    have isLive (q : Fin c.n) (hq : q ∈ layerColumns m feed) : loc q ∈ occupiedRow raw height source := by
      apply (srcRow _).mpr
      exact ⟨rfl, by simpa [layerColumns, emptyRole] using hq⟩
    have newPath := reaches_map (layerColumns m feed) (occupiedRow raw height source) (layerAdhesion m feed)
      (connected raw) _ (hasFloor fixed target.val source) loc isLive
      (fun a _ b _ edge => by
        have values (q : Fin c.n) : raw (loc q) = m.role (feed q) := congrArg m.role (atSource q)
        simp only [layerAdhesion, Bool.and_eq_true_iff, beq_iff_eq] at edge
        have ⟨⟨ra, rb⟩, adjacent⟩ := edge
        simp [connected, values, ra, rb, loc, adjacent])
      (fun q hq seed => by
        let b : Site c.n := ⟨target.val - 1, q⟩
        have h : b.z < c.H := by dsimp [b]; have := target.isLt; omega
        have before : b.z < source := by dsimp [source]; omega
        have hz : b.z + 1 = target.val := by dsimp [b]; omega
        have present : raw b ≠ .empty := by
          change m.role (input b) ≠ .empty
          rw [lowerAt b h]
          simpa [b] using seed
        have inScope : b.z < height := by dsimp [height]; omega
        have immobile : b ∈ fixed := (steady b).mpr ⟨(occupied_iff _ _ _).mpr ⟨inScope, present⟩, by omega⟩
        have floor : hasFloor fixed target.val source (loc q) = true := List.any_eq_true.mpr
          ⟨b, immobile, by simp [loc, b, hz, before]⟩
        exact .seed (isLive q hq) floor) (paths p.q colLive)
    have sitesEq : loc p.q = p := by cases p; exact congrArg (fun z => Site.mk z _) onTop.symm
    exact sitesEq ▸ newPath
  have place {d s : Site c.n} : (d, s) ∈ settlement raw height [] ↔
      (d = s ∧ s ∈ occupied raw height ∧ s.z ≠ source) ∨
      (d = ⟨target.val, s.q⟩ ∧ s ∈ occupiedRow raw height source) := by
    apply settlement_place_row raw height source target.val steady _ _ floorPaths
    · intro p hp
      obtain ⟨eq, _⟩ := (srcRow p).mp hp
      change m.role (input p) ≠ .C
      rw [inputAtSource p eq]
      exact feedNoCrystal _
    · intro p hp b hb past col
      have within := (levels hb).resolve_right past
      by_cases higher : b.z < target.val
      · exact higher
      · have no := clearance ⟨b.z, within⟩ b.q (Nat.le_of_not_gt higher) (col.symm ▸ ((srcRow p).mp hp).2)
        have alive := (occupied_iff _ _ _).mp hb |>.2
        exact False.elim (alive (by change m.role (input b) = .empty; rw [lowerAt b within, no, eRole]))
  funext z q
  let d : Site c.n := ⟨z.val, q⟩
  have notSrc : d.z ≠ source := by have := z.isLt; dsimp [d, source]; omega
  have roleAt : input d = lower z q := lowerAt d z.isLt
  change select m.empty input (settlement raw height []) d = _
  by_cases inserted : z = target ∧ m.role (feed q) ≠ .empty
  · rw [ite_eq_left inserted]
    let s : Site c.n := ⟨source, q⟩
    have atDest : d = (⟨target.val, s.q⟩ : Site c.n) := by simp [d, s, inserted.1]
    exact (select_settlement_source m.empty m.role input height []
      (place.mpr (Or.inr ⟨atDest, (srcRow s).mpr ⟨rfl, mt (emptyRole _).mpr inserted.2⟩⟩))).trans (atSource q)
  rw [ite_eq_right inserted]
  by_cases lowerLive : m.role (lower z q) ≠ .empty
  · have live : d ∈ occupied raw height := by
      apply (occupied_iff _ _ _).mpr
      refine ⟨by have := z.isLt; dsimp [d, height]; omega, ?_⟩
      change m.role (input d) ≠ .empty
      rw [roleAt]
      exact lowerLive
    exact (select_settlement_source m.empty m.role input height []
      (place.mpr (Or.inl ⟨rfl, live, notSrc⟩))).trans roleAt
  · have gone : lower z q = m.empty := (emptyRole _).mp (Decidable.byContradiction lowerLive)
    rw [gone]
    by_cases output : select m.empty input (settlement raw height []) d = m.empty
    · exact output
    obtain ⟨s, origin, value⟩ := select_origin _ _ _ output
    rcases place.mp origin with ⟨eq, _, _⟩ | ⟨eq, feedLive⟩
    · rw [← eq, roleAt, gone] at value
      exact False.elim (output value)
    · have material := (srcRow s).mp feedLive |>.2
      have level := congrArg Site.z eq
      have col : q = s.q := congrArg Site.q eq
      have present : m.role (feed q) ≠ .empty := by
        rw [col]
        exact mt (emptyRole _).mp material
      exact False.elim (inserted ⟨Fin.ext level, present⟩)

theorem stack_layer_on_grounded (m : Materials α) (emptyRole : ∀ a, m.role a = .empty ↔ a = m.empty)
    (lower : Grid c α) (onGround : G (fun z q => m.role (lower z q)))
    (target : Fin c.H) (feed : Fin c.n → α) (feedNoCrystal : ∀ q, m.role (feed q) ≠ .C)
    (clearance : ∀ z q, target.val ≤ z.val → feed q ≠ m.empty → lower z q = m.empty)
    (contact : target.val = 0 ∨ ∀ q ∈ layerColumns m feed,
      Reaches (layerColumns m feed) (layerAdhesion m feed)
        (fun q => m.role (lower ⟨target.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) target.isLt⟩ q) != .empty) q) :
    stack m lower (floorLayer c m.empty feed) =
      fun z q => if z = target ∧ m.role (feed q) ≠ .empty then feed q else lower z q := by
  let raw := m.role ∘ stackInput m lower (floorLayer c m.empty feed)
  let below := Grid.raw Role.empty (fun z q => m.role (lower z q))
  let height := 2 * c.H + 1
  apply stack_layer_on_fixed_lower m emptyRole lower target feed feedNoCrystal _ clearance contact
  dsimp only
  intro p present low
  have same (s : Site c.n) (h : s.z < c.H) : raw s = below s := by
    have before : s.z < c.H + 1 := by omega
    simp [raw, below, stackInput, Grid.raw, before, h]
  have old : p ∈ occupied below c.H := by
    have nonempty := ((occupied_iff _ _ _).mp present).2
    change raw p ≠ .empty at nonempty
    exact (occupied_iff _ _ _).mpr ⟨low, (same p low) ▸ nonempty⟩
  have moves (s : Site c.n) (hs : s ∈ occupied below c.H) : s ∈ occupied raw height ∧ raw s = below s := by
    obtain ⟨within, live⟩ := (occupied_iff _ _ _).mp hs
    have h : s.z < height := by dsimp [height]; omega
    exact ⟨(occupied_iff _ _ _).mpr ⟨h, (same s within).symm ▸ live⟩, same s within⟩
  have path := grounded_walk_in (fun z q => m.role (lower z q)) onGround raw height moves old
  obtain ⟨g, hg, hp⟩ := adhesionGroups_cover raw height present
  have reaches := group_reaches_of_walk raw height (·.z == 0) path hg hp
  exact List.mem_flatten.mpr ⟨g, supportReach_ground_stationary _ ((reach_iff _ _ _ _).mpr reaches), hp⟩

theorem remove_top_group_grounded (x : Skeleton c) (onGround : G x)
    {g : Group c.n} (hg : g ∈ adhesionGroups (Grid.raw .empty x) c.H)
    (top : ∀ a ∈ occupied (Grid.raw .empty x) c.H, ∀ b ∈ g, a.z ≤ b.z) :
    G (fun z q => if g.contains ⟨z.val, q⟩ then .empty else x z q) := by
  let remaining : Skeleton c := fun z q => if g.contains ⟨z.val, q⟩ then .empty else x z q
  let raw := Grid.raw Role.empty x
  let after := Grid.raw Role.empty remaining
  have agree (p : Site c.n) (hp : p.z < c.H) (outside : p ∉ g) : after p = raw p := by
    simp [after, remaining, Grid.raw, hp, outside, raw]
  have projected (p : Site c.n) (hp : p ∈ occupied after c.H) : p ∈ occupied raw c.H ∧ p ∉ g := by
    obtain ⟨within, value⟩ := (occupied_iff _ _ _).mp hp
    have outside : p ∉ g := by
      intro inside
      exact value (by simp [after, Grid.raw, within, remaining, inside])
    exact ⟨(occupied_iff _ _ _).mpr ⟨within, agree p within outside ▸ value⟩, outside⟩
  have survives (p : Site c.n) (hp : p ∈ occupied raw c.H) (outside : p ∉ g) :
      p ∈ occupied after c.H := by
    obtain ⟨within, present⟩ := (occupied_iff _ _ _).mp hp
    exact (occupied_iff _ _ _).mpr ⟨within, (agree p within outside).symm ▸ present⟩
  apply grounded_of_walks remaining
  intro p hp
  obtain ⟨old, outside⟩ := projected p hp
  have walk := grounded_walk_in x onGround raw c.H (fun r hr => ⟨hr, rfl⟩) old
  clear hp old
  induction walk with
  | seed live accepted => exact .seed (survives _ live outside) accepted
  | @step a b aLive edge tail ih =>
    have bLive := reaches_domain tail
    have bOutside : b ∉ g := by
      intro inside
      rcases Bool.or_eq_true_iff.mp edge with bond | lower
      · exact outside (adhesionGroups_closed raw c.H hg inside (.step aLive bond (.seed bLive (by simp))))
      · have down : a.z = b.z + 1 := by simpa using (Bool.and_eq_true_iff.mp lower).2
        have height := top a aLive b inside
        omega
    have aRole := agree a ((occupied_iff _ _ _).mp aLive).1 outside
    have bRole := agree b ((occupied_iff _ _ _).mp bLive).1 bOutside
    have newEdge : supportWalk after a b = true := by
      simpa only [supportWalk, connected, aRole, bRole] using edge
    exact .step (survives a aLive outside) newEdge (ih bOutside)

theorem crystal_free_make_of_grounded (x : Skeleton c) (onGround : G x)
    (noCrystal : ∀ z q, x z q ≠ .C) (nonempty : NonemptyGrid spatial x) : SpatialMake x := by
  have construct (count : Nat) : ∀ x : Skeleton c, (occupied (Grid.raw .empty x) c.H).length = count →
      G x → (∀ z q, x z q ≠ .C) → NonemptyGrid spatial x → SpatialMake x := by
    induction count using Nat.strongRecOn with
    | ind count earlier =>
      intro x measured grounded free someCell
      let raw := Grid.raw Role.empty x
      let live := occupied raw c.H
      have hasCell (z : Fin c.H) (q : Fin c.n) (h : x z q ≠ .empty) : (⟨z.val, q⟩ : Site c.n) ∈ live :=
        (occupied_iff _ _ _).mpr ⟨z.isLt, by simpa [raw, Grid.raw, z.isLt] using h⟩
      have levels : (live.map Site.z) ≠ [] := by
        obtain ⟨z, q, h⟩ := someCell
        intro empty
        have here : z.val ∈ live.map Site.z := List.mem_map.mpr ⟨_, hasCell z q h, rfl⟩
        rw [empty] at here
        simp at here
      have max := List.max?_eq_some_max levels
      obtain ⟨p, hp, hmax⟩ := List.mem_map.mp (List.max?_mem max)
      have uniqueHeight (s : Site c.n) (hs : s ∈ live) : s.z ≤ p.z := by
        rw [hmax]
        exact (List.max?_eq_some_iff.mp max).2 _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
      let top : Fin c.H := ⟨p.z, ((occupied_iff _ _ _).mp hp).1⟩
      obtain ⟨g, hg, inG⟩ := adhesionGroups_cover raw c.H hp
      have available (s : Site c.n) (hs : s ∈ g) := adhesionGroups_occupied raw c.H hg hs
      have level (s : Site c.n) (hs : s ∈ g) : s.z = top.val := by
        apply adhesionGroup_layer_of_no_crystal raw c.H hg _ s hs p inG
        intro u hu
        have within := ((occupied_iff _ _ _).mp (available u hu)).1
        simpa [raw, Grid.raw, within] using free ⟨u.z, within⟩ u.q
      let remaining : Skeleton c := fun z q => if g.contains ⟨z.val, q⟩ then .empty else x z q
      let feed (q : Fin c.n) : Role := if g.contains ⟨top.val, q⟩ then x top q else .empty
      have nonemptyFeed (q : Fin c.n) : feed q ≠ .empty ↔ (⟨top.val, q⟩ : Site c.n) ∈ g := by
        constructor
        · intro present
          by_cases h : (⟨top.val, q⟩ : Site c.n) ∈ g
          · exact h
          · simp [feed, h] at present
        · intro hm
          have active := ((occupied_iff _ _ _).mp (available _ hm)).2
          simpa [feed, raw, Grid.raw, top.isLt, hm] using active
      have something : feed p.q ≠ .empty := (nonemptyFeed p.q).mpr (by exact inG)
      have remake : (fun z q => if z = top ∧ feed q ≠ .empty then feed q else remaining z q) = x := by
        funext z q
        by_cases inside : (⟨z.val, q⟩ : Site c.n) ∈ g
        · have atTop : z = top := Fin.ext (level _ inside)
          subst z
          have present := (nonemptyFeed q).mpr inside
          rw [ite_eq_left ⟨rfl, present⟩]
          simp [feed, inside]
        · have outside : ¬(z = top ∧ feed q ≠ .empty) := by
            rintro ⟨rfl, present⟩
            exact inside ((nonemptyFeed q).mp present)
          simp [remaining, inside, outside]
      have floorMade : SpatialMake (floorLayer c .empty feed) := by
        by_cases hasPin : ∃ q, feed q = .P
        · obtain ⟨q, pin⟩ := hasPin
          have qLive := (nonemptyFeed q).mp (by simp [pin])
          have oldPin : raw ⟨top.val, q⟩ = .P := by
            simpa [feed, qLive, raw, Grid.raw, top.isLt] using pin
          have singleton : feed = fun r => if r == q then .P else .empty := by
            funext r
            by_cases equal : r = q
            · simp [equal, pin]
            · by_cases rLive : (⟨top.val, r⟩ : Site c.n) ∈ g
              · have same := pin_connectedIn_eq raw _ oldPin (adhesionGroups_connectedIn raw c.H hg qLive rLive)
                exact False.elim (equal (congrArg Site.q same).symm)
              · simp [feed, rLive, equal]
          have same : floorLayer c .empty feed = erase (groundPins c (fun r => r == q)) := by
            rw [singleton]
            funext z r
            by_cases h : z.val = 0 <;> by_cases e : r = q <;> simp [floorLayer, erase, groundPins, h, e, Cell.role]
          rw [same]
          exact make_erase _ (groundPin_make c q)
        · apply MakeWith.base
          refine ⟨⟨⟨0, c.heightPositive⟩, p.q, by simpa [spatial, floorLayer] using something⟩, ?_⟩
          intro z q
          by_cases h : z.val = 0
          · by_cases live : feed q = .empty
            · exact Or.inl (by simp [spatial, floorLayer, h, live])
            · have k := (nonemptyFeed q).mp live
              have nc : feed q ≠ .C := by simpa [feed, k] using free top q
              have np : feed q ≠ .P := fun eq => hasPin ⟨q, eq⟩
              have normal : feed q = .N := by
                cases eq : feed q with
                | empty => exact False.elim (live eq)
                | N => rfl
                | C => exact False.elim (nc eq)
                | P => exact False.elim (np eq)
              exact Or.inr ⟨h, by simp [floorLayer, h, spatial, normal]⟩
          · exact Or.inl (by simp [h, floorLayer, spatial])
      have restGround : G remaining := remove_top_group_grounded x grounded hg
        (fun a ha b hb => by rw [level b hb]; exact uniqueHeight a ha)
      have layerContact : top.val = 0 ∨ ∀ q ∈ layerColumns spatial feed,
          Reaches (layerColumns spatial feed) (layerAdhesion spatial feed)
            (fun q => remaining ⟨top.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) top.isLt⟩ q != .empty) q := by
        by_cases zero : top.val = 0
        · exact Or.inl zero
        apply Or.inr
        have noGround : touchesGround g = false := by
          cases yes : touchesGround g with
          | false => rfl
          | true =>
            obtain ⟨u, hu, at0⟩ := List.any_eq_true.mp yes
            have same := level u hu
            exact False.elim (zero (same.symm.trans (by simpa using at0)))
        have fixed := grounded_groups_stationary x grounded g hg
        rcases stationaryGroups_supported _ fixed with invalid | ⟨h, hh, apart, contact⟩
        · simp [noGround] at invalid
        obtain ⟨u, hu, inner⟩ := List.any_eq_true.mp contact
        obtain ⟨v, hv, below⟩ := List.any_eq_true.mp inner
        have col : u.q = v.q := beq_iff_eq.mp (Bool.and_eq_true_iff.mp below).1
        have height : u.z = v.z + 1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp below).2
        have vHeight : v.z = top.val - 1 := by have := level u hu; omega
        have vOutside : v ∉ g := fun mem => by have := level v mem; omega
        have vLive := adhesionGroups_occupied raw c.H (stationaryGroups_subset _ hh) hv
        have vWithin := ((occupied_iff _ _ _).mp vLive).1
        have support : (remaining ⟨top.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) top.isLt⟩ u.q != .empty) = true := by
          cases v
          simp only [remaining, col, ← vHeight, List.contains_eq_mem, vOutside]
          simpa [raw, Grid.raw, vWithin] using (occupied_iff _ _ _).mp vLive |>.2
        have feedMem (a : Site c.n) (ha : a ∈ g) : a.q ∈ layerColumns spatial feed := by
          have source : (⟨top.val, a.q⟩ : Site c.n) = a := by cases a; exact congrArg (fun z => Site.mk z _) (level _ ha).symm
          have good := (nonemptyFeed a.q).mpr (source.symm ▸ ha)
          simpa [layerColumns, spatial] using good
        have feedValue (a : Site c.n) (ha : a ∈ g) : feed a.q = raw a := by
          have loc : (⟨top.val, a.q⟩ : Site c.n) = a := by cases a; exact congrArg (fun z => Site.mk z _) (level _ ha).symm
          have old := level a ha
          simp [feed, loc, ha, raw, Grid.raw, old]
        have traverse {a : Site c.n} (path : ConnectedIn live (connected raw) a u) (ha : a ∈ g) :
            Reaches (layerColumns spatial feed) (layerAdhesion spatial feed)
              (fun q => remaining ⟨top.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) top.isLt⟩ q != .empty) a.q := by
          unfold ConnectedIn at path
          induction path with
          | seed _ done =>
            have equal := of_decide_eq_true done
            have same : _ = u.q := congrArg Site.q equal
            exact .seed (feedMem _ ha) (same.symm ▸ support)
          | @step a b aLive edge tail ih =>
            have bLive := reaches_domain tail
            have back : ConnectedIn live (connected raw) b a :=
              .step bLive (connected_symmetric raw a b ▸ edge) (.seed aLive (by simp))
            have hb := adhesionGroups_closed raw c.H hg ha back
            have ra := feedValue a ha
            have rb := feedValue b hb
            have across : layerAdhesion spatial feed a.q b.q = true := by
              have ca : raw a ≠ .C := by
                have within := ((occupied_iff _ _ _).mp aLive).1
                simpa [raw, Grid.raw, within] using free ⟨a.z, within⟩ a.q
              have cb : raw b ≠ .C := by
                have within := ((occupied_iff _ _ _).mp bLive).1
                simpa [raw, Grid.raw, within] using free ⟨b.z, within⟩ b.q
              have na : raw a = .N := by
                cases h : raw a <;> simp [connected, h] at ca edge ⊢
              have nb : raw b = .N := by
                cases h : raw b <;> simp [connected, h] at cb edge ⊢
              have adj : ringAdjacent a.q b.q = true := by
                simp [connected, na, nb] at edge
                exact edge.2
              simp [layerAdhesion, spatial, ra, rb, na, nb, adj]
            exact .step (feedMem a ha) across (ih hb)
        intro q hq
        have ha : (⟨top.val, q⟩ : Site c.n) ∈ g := (nonemptyFeed q).mp (by simpa [layerColumns, spatial] using hq)
        exact traverse (adhesionGroups_connectedIn raw c.H hg ha hu) ha
      by_cases hasRest : NonemptyGrid spatial remaining
      · have sub : (occupied (Grid.raw .empty remaining) c.H).Sublist live := by
          have eq : occupied (Grid.raw .empty remaining) c.H = live.filter (fun a => !g.contains a) := by
            dsimp only [live, occupied]
            rw [List.filter_filter]
            apply List.filter_congr
            intro a atSites
            have within : a.z < c.H := by
              have inside := (occupied_iff (fun _ : Site c.n => .N) c.H a).mp (List.mem_filter.mpr ⟨atSites, by rfl⟩)
              exact inside.1
            simp [remaining, Grid.raw, within, raw]
            by_cases inside : a ∈ g <;> simp [inside]
          rw [eq]
          exact List.filter_sublist
        have less : (occupied (Grid.raw .empty remaining) c.H).length < count := by
          have bound := sub.length_le
          change live.length = count at measured
          have missed : p ∉ occupied (Grid.raw .empty remaining) c.H := by
            intro h
            have value := (occupied_iff _ _ _).mp h
            simp [remaining, Grid.raw, value.1, inG] at value
          by_cases short : (occupied (Grid.raw .empty remaining) c.H).length < count
          · exact short
          · have equal : (occupied (Grid.raw .empty remaining) c.H).length = live.length := by omega
            exact False.elim (missed (sub.eq_of_length equal ▸ hp))
        have previous := earlier _ less remaining rfl restGround (fun z q => by
          unfold remaining
          split <;> simp [free]) hasRest
        have placeEq : stack spatial remaining (floorLayer c .empty feed) = x := by
          refine (stack_layer_on_grounded spatial (fun _ => Iff.rfl) remaining restGround top feed ?_ ?_ layerContact).trans remake
          · intro q
            unfold feed
            split <;> simp [spatial, free]
          · intro z q atLeast hq
            by_cases equal : z = top
            · subst z; simp [remaining, spatial, (nonemptyFeed q).mp hq]
            · have strictly : top.val < z.val := by
                have ne : z.val ≠ top.val := fun eq => equal (Fin.ext eq)
                omega
              have gone : x z q = .empty := by
                by_cases live : x z q = .empty
                · exact live
                · have below := uniqueHeight _ (hasCell z q live)
                  change z.val ≤ top.val at below
                  omega
              simp [remaining, spatial, gone]
        rw [← placeEq]
        exact MakeWith.binary .stack previous floorMade (by
          change NonemptyGrid spatial (stack spatial remaining (floorLayer c .empty feed))
          rwa [placeEq])
      · have allEmpty : ∀ z q, remaining z q = .empty := by
          intro z q
          by_cases same : remaining z q = .empty
          · exact same
          · exact False.elim (hasRest ⟨z, q, same⟩)
        have zero : top.val = 0 := by
          rcases layerContact with zero | paths
          · exact zero
          · have path := paths p.q (by simpa [layerColumns, spatial] using something)
            have hasSeed {a : Fin c.n} (path : Reaches (layerColumns spatial feed) (layerAdhesion spatial feed)
                (fun q => remaining ⟨top.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) top.isLt⟩ q != .empty) a) : False := by
              induction path with
              | seed _ reached => simp [allEmpty] at reached
              | step _ _ _ ih => exact ih
            exact False.elim (hasSeed path)
        have same : floorLayer c .empty feed = x := by
          rw [← remake]
          funext z q
          have at0 : z.val = 0 ↔ z = top := ⟨fun eq => Fin.ext (eq.trans zero.symm), fun eq => eq.symm ▸ zero⟩
          by_cases present : feed q = .empty <;> simp [floorLayer, at0, allEmpty, present]
        exact same ▸ floorMade
  exact construct _ x rfl onGround noCrystal nonempty

theorem crystal_free_spatialMake_iff (x : Skeleton c) (noCrystal : ∀ z q, x z q ≠ .C) :
    SpatialMake x ↔ Stable x ∧ NonemptyGrid spatial x :=
  ⟨fun made => ⟨grounded_stable x (crystal_free_make_grounded x made noCrystal), made_nonempty made⟩,
    fun ⟨stable, nonempty⟩ => crystal_free_make_of_grounded x
      ((crystal_free_stable_iff_grounded x noCrystal).mp stable) noCrystal nonempty⟩

theorem solid_columns_grounded (x : Skeleton c)
    (solid : ∀ z q, z.val > 0 → x z q ≠ .empty →
      x ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ q ≠ .empty) : G x := by
  let raw := Grid.raw Role.empty x
  apply grounded_of_walks
  have paths (k : Nat) : ∀ p ∈ occupied raw c.H, p.z = k →
      Reaches (occupied raw c.H) (supportWalk raw) (·.z == 0) p := by
    induction k with
    | zero =>
      intro p hp zero
      exact .seed hp (beq_iff_eq.mpr zero)
    | succ k ih =>
      intro p hp succ
      obtain ⟨within, active⟩ := (occupied_iff _ _ _).mp hp
      let down : Site c.n := {p with z := p.z - 1}
      have under : down.z < c.H := by dsimp [down]; omega
      have value : x ⟨p.z, within⟩ p.q ≠ .empty := by simpa [raw, Grid.raw, within] using active
      have below : down ∈ occupied raw c.H := (occupied_iff _ _ _).mpr ⟨under, by
        simpa [raw, Grid.raw, under, down] using solid ⟨p.z, within⟩ p.q (show 0 < p.z by omega) value⟩
      have edge : supportWalk raw p down = true := Bool.or_eq_true_iff.mpr
        (Or.inr (by simp [lowerStep, down]; omega))
      exact .step hp edge (ih down below (by dsimp [down]; omega))
  intro p hp
  exact paths p.z p hp rfl

theorem controllable_of_walks (x : Skeleton c)
    (pins : supportedPins (Grid.raw .empty x) c.H = true)
    (walks : ∀ p ∈ occupied (Grid.raw .empty x) c.H,
      Reaches (occupied (Grid.raw .empty x) c.H) (supportWalk (Grid.raw .empty x))
        (supportSeed (Grid.raw .empty x) true) p) : K x := by
  let raw := Grid.raw Role.empty x
  let groups := adhesionGroups raw c.H
  let seed := fun g => touchesGround g || touchesPin raw g
  have paths : ∀ g ∈ groups, Reaches groups supportEdge seed g := by
    intro g hg
    obtain ⟨p, hp⟩ := adhesionGroup_has_site raw c.H hg
    have route := walks p (adhesionGroups_occupied _ _ hg hp)
    simpa only [group_support_seed, Bool.true_and] using group_reaches_of_walk raw c.H _ route hg hp
  have reached := reach_eq_domain_of_all groups supportEdge seed paths
  apply Bool.and_eq_true_iff.mpr
  refine ⟨pins, ?_⟩
  change ((reach groups supportEdge seed).length == groups.length) = true
  simp [reached]

theorem controllable_walk_in (x : Skeleton c) (controls : K x) (after : Raw c.n Role) (height : Nat)
    (survives : ∀ p ∈ occupied (Grid.raw .empty x) c.H, p ∈ occupied after height ∧ after p = Grid.raw .empty x p)
    {p : Site c.n} (live : p ∈ occupied (Grid.raw .empty x) c.H) :
    Reaches (occupied after height) (supportWalk after) (supportSeed after true) p := by
  let raw := Grid.raw Role.empty x
  let groups := adhesionGroups raw c.H
  let seed := fun g => touchesGround g || touchesPin raw g
  obtain ⟨g, hg, hm⟩ := adhesionGroups_cover raw c.H live
  have complete := (Bool.and_eq_true_iff.mp controls).2
  have length : (reach groups supportEdge seed).length = groups.length := by
    change ((reach groups supportEdge seed).length == groups.length) = true at complete
    simpa using complete
  have covered := (reach_sublist groups supportEdge seed).eq_of_length length
  have hit : g ∈ reach groups supportEdge seed := by rwa [covered]
  have path := (reach_iff groups supportEdge seed g).mp hit
  have toSeed : Reaches groups supportEdge (fun h => h.any (supportSeed raw true)) g := by
    simpa only [group_support_seed, Bool.true_and] using path
  exact walk_of_group_reaches raw after c.H height true groups (fun _ h => h)
    (fun h hh q hq => survives q (adhesionGroups_occupied _ _ hh hq)) toSeed hm

theorem grounded_controllable (x : Skeleton c) (grounded : G x) : K x := by
  let raw := Grid.raw Role.empty x
  have stable := grounded_stable x grounded
  apply controllable_of_walks
  · rw [← stable]
    exact spatialF_supported_pins x
  · intro p hp
    have path := grounded_walk_in x grounded raw c.H (fun q h => ⟨h, rfl⟩) hp
    clear hp
    induction path with
    | seed live ground => exact .seed live (Bool.or_eq_true_iff.mpr (Or.inl ground))
    | step live bond _ ih => exact .step live bond ih

/-- A controllable prefix supplies stationary support independently of any higher feed. -/
theorem collapse_preserves_controllable_prefix (x : Skeleton c) (condition : K x)
    (raw : Raw c.n Role) (height : Nat) (cap : c.H ≤ height)
    (same : ∀ p : Site c.n, p.z < c.H → raw p = Grid.raw .empty x p) :
    K (collapse c .empty id raw height) := by
  let before := Grid.raw Role.empty x
  let groups := adhesionGroups raw height
  let low := groups.filter fun g => g.any fun p => p.z < c.H
  have rawLive (p : Site c.n) (hp : p ∈ occupied before c.H) : p ∈ occupied raw height := by
    obtain ⟨row, present⟩ := (occupied_iff _ _ _).mp hp
    exact (occupied_iff _ _ _).mpr ⟨by omega, (same p row).symm ▸ present⟩
  have eligible (g : Group c.n) (hg : g ∈ groups) (p : Site c.n) (hp : p ∈ g) (row : p.z < c.H) :
      g ∈ low := List.mem_filter.mpr ⟨hg, List.any_eq_true.mpr ⟨p, hp, by simpa using row⟩⟩
  have stationary : ∀ g ∈ low, g ∈ stationaryGroups groups := by
    apply stationaryGroups_greatest groups low (fun _ h => (List.mem_filter.mp h).1)
    intro g inLow
    have group := (List.mem_filter.mp inLow).1
    let anchored := touchesGround g = true ∨
      ∃ h ∈ low, g ≠ h ∧ (g.any fun u => h.any fun v => lowerStep u v) = true
    have hasEdge {a b : Site c.n} (inA : a ∈ g) (liveB : b ∈ occupied before c.H)
        (edge : lowerStep a b = true) (outside : b ∉ g) : anchored := by
      obtain ⟨h, hh, hb⟩ := adhesionGroups_cover _ _ (rawLive b liveB)
      exact Or.inr ⟨h, eligible h hh b hb ((occupied_iff _ _ _).mp liveB).1,
        fun sameGroup => outside (sameGroup.symm ▸ hb),
        List.any_eq_true.mpr ⟨a, inA, List.any_eq_true.mpr ⟨b, hb, edge⟩⟩⟩
    have along {p : Site c.n} (route : Reaches (occupied before c.H) (supportWalk before)
        (supportSeed before true) p) (hp : p ∈ g) : anchored := by
      induction route with
      | @seed a live seed =>
        by_cases ground : a.z = 0
        · exact Or.inl (List.any_eq_true.mpr ⟨a, hp, by simp [ground]⟩)
        have aPin : before a = .P := by simpa [supportSeed, ground] using seed
        have under := (occupied_iff _ _ _).mp live |>.1
        let b : Site c.n := {a with z := a.z - 1}
        have support := List.all_eq_true.mp (Bool.and_eq_true_iff.mp condition).1 _ live
        change (before a != .P || a.z == 0 || before b != .empty) = true at support
        have bLive : b ∈ occupied before c.H :=
          (occupied_iff _ _ _).mpr ⟨by dsimp [b]; omega, by simpa [aPin, ground] using support⟩
        apply hasEdge hp bLive (by simp [lowerStep, b]; omega)
        intro inB
        have rawPin := (same a under).trans aPin
        have eq := pin_connectedIn_eq raw _ rawPin (adhesionGroups_connectedIn raw height group hp inB)
        have levels := congrArg Site.z eq
        dsimp [b] at levels
        omega
      | @step a b live edge tail ih =>
        have bLive := reaches_domain tail
        by_cases inB : b ∈ g
        · exact ih inB
        rcases Bool.or_eq_true_iff.mp edge with bond | down
        · have ra := same a ((occupied_iff _ _ _).mp live).1
          have rb := same b ((occupied_iff _ _ _).mp bLive).1
          have newBond : connected raw b a = true := by
            rw [connected_symmetric raw b a]
            simpa only [connected, ra, rb] using bond
          exact False.elim (inB (adhesionGroups_closed raw height group hp
            (.step (rawLive b bLive) newBond (.seed (rawLive a live) (by simp)))))
        · exact hasEdge hp bLive down inB
    obtain ⟨p, hp, row⟩ := List.any_eq_true.mp (List.mem_filter.mp inLow).2
    have within : p.z < c.H := by simpa using row
    have present := (occupied_iff _ _ _).mp (adhesionGroups_occupied raw height group hp) |>.2
    have old : p ∈ occupied before c.H := (occupied_iff _ _ _).mpr ⟨within, by
      change Grid.raw .empty x p ≠ .empty
      rwa [← same p within]⟩
    exact along (controllable_walk_in x condition before c.H (fun p hp => ⟨hp, rfl⟩) old) hp
  let result := collapse c Role.empty id raw height
  let after := Grid.raw Role.empty result
  have survives (p : Site c.n) (hp : p ∈ occupied before c.H) :
      p ∈ occupied after c.H ∧ after p = before p := by
    obtain ⟨g, hg, member⟩ := adhesionGroups_cover _ _ (rawLive p hp)
    have row := (occupied_iff _ _ _).mp hp |>.1
    have fixed := stationary g (eligible g hg p member row)
    obtain ⟨alive, value⟩ := collapse_read_origin c raw height
      (settlement_keeps_fixed _ _ [] fixed member) row
    exact ⟨alive, value.trans (same p row)⟩
  apply controllable_of_walks result (collapse_supported_pins c raw height)
  intro p hp
  exact collapse_walk_of_fixed_paths c raw height true (fun s fixed row => by
    obtain ⟨g, hg, member⟩ := List.mem_flatten.mp fixed
    have present := (occupied_iff _ _ _).mp (adhesionGroups_occupied raw height
      (stationaryGroups_subset groups hg) member) |>.2
    have old : s ∈ occupied before c.H := (occupied_iff _ _ _).mpr ⟨row, by
      change Grid.raw .empty x s ≠ .empty
      rwa [← same s row]⟩
    exact controllable_walk_in x condition after c.H survives old) hp

theorem stack_preserves_K (x y : Skeleton c) (condition : K x) : K (stack spatial x y) := by
  apply collapse_preserves_controllable_prefix x condition (stackInput spatial x y) (2 * c.H + 1) (by omega)
  intro p row
  have within : p.z < c.H + 1 := by omega
  simp [stackInput, spatial, within]

theorem controllable_rotate (x : Skeleton c) (turns : Nat) (controls : K x) : K (rotate x turns) := by
  let raw := Grid.raw Role.empty x
  let after := Grid.raw Role.empty (rotate x turns)
  let move (p : Site c.n) : Site c.n := {p with q := turnCol p.q turns}
  let undo (p : Site c.n) : Site c.n := {p with q := unturnCol p.q turns}
  have point (p : Site c.n) : after (move p) = raw p := by
    change (if h : p.z < c.H then x ⟨p.z, h⟩ (unturnCol (turnCol p.q turns) turns) else .empty) = raw p
    rw [unturn_turn]
    rfl
  have sameCol (a b : Site c.n) : ((move a).q == (move b).q) = (a.q == b.q) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact ⟨turnCol_injective turns, fun eq => congrArg (fun q => turnCol q turns) eq⟩
  have moves (p : Site c.n) (hp : p ∈ occupied raw c.H) : move p ∈ occupied after c.H := by
    obtain ⟨within, present⟩ := (occupied_iff _ _ _).mp hp
    exact (occupied_iff _ _ _).mpr ⟨within, point p ▸ present⟩
  have back (p : Site c.n) : move (undo p) = p := by cases p; simp [move, undo, turn_unturn]
  have old (p : Site c.n) (present : p ∈ occupied after c.H) : undo p ∈ occupied raw c.H := by
    obtain ⟨within, live⟩ := (occupied_iff _ _ _).mp present
    refine (occupied_iff _ _ _).mpr ⟨within, ?_⟩
    change after p ≠ .empty at live
    rw [← point (undo p), back]
    exact live
  apply controllable_of_walks
  · apply List.all_eq_true.mpr
    intro p hp
    have pinSupport := List.all_eq_true.mp (Bool.and_eq_true_iff.mp controls).1 _ (old p hp)
    change (after p != .P || p.z == 0 || after {p with z := p.z - 1} != .empty) = true
    rw [← back p, point]
    have below : ({move (undo p) with z := p.z - 1} : Site c.n) =
        move {undo p with z := (undo p).z - 1} := by cases p; rfl
    rw [below, point]
    exact pinSupport
  · intro p hp
    have path := controllable_walk_in x controls raw c.H (fun a ha => ⟨ha, rfl⟩) (old p hp)
    rw [← back p]
    apply reaches_map (occupied raw c.H) (occupied after c.H) (supportWalk raw) (supportWalk after)
      (supportSeed raw true) (supportSeed after true) move moves _ _ path
    · intro a _ b _ edge
      have adjacent : ringAdjacent (move a).q (move b).q = ringAdjacent a.q b.q := rotate_adjacency _ _ _
      simpa only [supportWalk, connected, lowerStep, point, sameCol, adjacent] using edge
    · intro a ha seed
      exact .seed (moves a ha) (by simpa only [supportSeed, point] using seed)

/-- A support certificate includes its occupied sites, paths to ground or pins, and the bases of its pins. -/
structure SupportClosed (raw : Raw n Role) (height : Nat) (sites : List (Site n)) : Prop where
  occupied : ∀ p ∈ sites, p ∈ TMAM.occupied raw height
  paths : ∀ p ∈ sites, Reaches sites (supportWalk raw) (supportSeed raw true) p
  pinBase : ∀ p ∈ sites, raw p = .P → 0 < p.z → {p with z := p.z - 1} ∈ sites

theorem support_subset_stationary_reaches (raw : Raw n Role) (height : Nat) (U : List (Site n))
    (closed : SupportClosed raw height U) :
    ∀ g ∈ adhesionGroups raw height, (∃ p ∈ U, p ∈ g) →
      Reaches (stationaryGroups (adhesionGroups raw height)) supportEdge
        (fun h => touchesGround h || touchesPin raw h) g := by
  let groups := adhesionGroups raw height
  let kept := groups.filter fun g => g.any fun p => decide (p ∈ U)
  have inside (g : Group n) : g ∈ kept ↔ g ∈ groups ∧ ∃ p ∈ U, p ∈ g := by
    simp only [kept, List.mem_filter, List.any_eq_true, decide_eq_true_eq]
    constructor <;> rintro ⟨hg, p, a, b⟩ <;> exact ⟨hg, p, b, a⟩
  have contact {g : Group n} (hg : g ∈ groups) {a b : Site n} (ha : a ∈ g) (hb : b ∈ U)
      (outside : b ∉ g) (step : lowerStep a b = true) :
      ∃ h ∈ kept, supportEdge g h = true := by
    obtain ⟨h, hh, member⟩ := adhesionGroups_cover raw height (closed.occupied b hb)
    have apart : g ≠ h := fun eq => outside (eq.symm ▸ member)
    have edge : supports g h = true := List.any_eq_true.mpr ⟨a, ha, List.any_eq_true.mpr ⟨b, member, step⟩⟩
    exact ⟨h, (inside h).mpr ⟨hh, b, hb, member⟩, by simp [supportEdge, apart, edge]⟩
  have follow {g : Group n} (hg : g ∈ groups) {a b : Site n} (ha : a ∈ g)
      (aLive : a ∈ U) (bLive : b ∈ U) (edge : supportWalk raw a b = true) (outside : b ∉ g) :
      lowerStep a b = true := by
    rcases Bool.or_eq_true_iff.mp edge with bond | down
    · exact False.elim (outside (adhesionGroups_closed raw height hg ha
        (.step (closed.occupied b bLive) (connected_symmetric raw a b ▸ bond)
          (.seed (closed.occupied a aLive) (by simp)))))
    · exact down
  have fixed : ∀ g ∈ kept, g ∈ stationaryGroups groups := by
    apply stationaryGroups_greatest groups kept (fun g hg => ((inside g).mp hg).1)
    intro g hg
    obtain ⟨inGroups, p, inU, inG⟩ := (inside g).mp hg
    have along {a : Site n} (path : Reaches U (supportWalk raw) (supportSeed raw true) a) (ha : a ∈ g) :
        touchesGround g = true ∨ ∃ h ∈ kept, g ≠ h ∧ supports g h = true := by
      have useEdge (h : Group n) (edge : supportEdge g h = true) : g ≠ h ∧ supports g h = true := by
        simpa [supportEdge] using edge
      induction path with
      | @seed a present reached =>
        by_cases ground : a.z = 0
        · exact Or.inl (List.any_eq_true.mpr ⟨a, ha, by simp [ground]⟩)
        have needle : raw a = .P := by simpa [supportSeed, ground] using reached
        let b : Site n := {a with z := a.z - 1}
        have hb := closed.pinBase a present needle (by omega)
        have outside : b ∉ g := by
          intro member
          have eq := pin_connectedIn_eq raw _ needle (adhesionGroups_connectedIn raw height inGroups ha member)
          have levels := congrArg Site.z eq
          dsimp [b] at levels
          omega
        obtain ⟨h, hh, edge⟩ := contact inGroups ha hb outside (by simp [lowerStep]; omega)
        exact Or.inr ⟨h, hh, useEdge h edge⟩
      | @step a b present edge tail ih =>
        by_cases same : b ∈ g
        · exact ih same
        obtain ⟨h, hh, supports⟩ := contact inGroups ha (reaches_domain tail) same
          (follow inGroups ha present (reaches_domain tail) edge same)
        exact Or.inr ⟨h, hh, useEdge h supports⟩
    exact along (closed.paths p inU) inG
  intro g hg witness
  obtain ⟨p, inU, inG⟩ := witness
  have along {p : Site n} (path : Reaches U (supportWalk raw) (supportSeed raw true) p) :
      ∀ g ∈ groups, p ∈ g → Reaches (stationaryGroups groups) supportEdge
        (fun h => touchesGround h || touchesPin raw h) g := by
    induction path with
    | @seed a present reached =>
      intro h hh member
      apply Reaches.seed (fixed h ((inside h).mpr ⟨hh, a, present, member⟩))
      have seed := List.any_eq_true.mpr (⟨a, member, reached⟩ : ∃ p ∈ h, supportSeed raw true p = true)
      simpa only [group_support_seed, Bool.true_and] using seed
    | @step a b present edge tail ih =>
      intro h hh member
      by_cases same : b ∈ h
      · exact ih h hh same
      have bLive := reaches_domain tail
      obtain ⟨j, hj, inJ⟩ := adhesionGroups_cover raw height (closed.occupied b bLive)
      have down := follow hh member present bLive edge same
      have apart : h ≠ j := fun eq => same (eq.symm ▸ inJ)
      have keep := fixed h ((inside h).mpr ⟨hh, a, present, member⟩)
      have contactEdge : supports h j = true := List.any_eq_true.mpr ⟨a, member, List.any_eq_true.mpr ⟨b, inJ, down⟩⟩
      exact .step keep (by simp [supportEdge, apart, contactEdge])
        (ih j hj inJ)
  exact along (closed.paths p inU) g hg inG

theorem support_subset_relabel (raw out : Raw n Role) (height : Nat) (U : List (Site n))
    (closed : SupportClosed raw height U)
    (survives : ∀ p ∈ U, p ∈ occupied out cap ∧ out p = raw p) : SupportClosed out cap U := by
  refine ⟨fun p hp => (survives p hp).1, ?_, ?_⟩
  · intro p hp
    apply reaches_map U U (supportWalk raw) (supportWalk out) (supportSeed raw true) (supportSeed out true)
      id (fun _ h => h) _ _ (closed.paths p hp)
    · intro a ha b hb edge
      simpa only [id_eq, supportWalk, connected, (survives a ha).2, (survives b hb).2] using edge
    · intro a ha seed
      exact .seed ha (by simpa only [id_eq, supportSeed, (survives a ha).2] using seed)
  · intro p hp pin positive
    exact closed.pinBase p hp ((survives p hp).2.symm.trans pin) positive

theorem collapse_preserves_support_subset (c : Config) (raw : Raw c.n Role) (height : Nat)
    (U : List (Site c.n)) (closed : SupportClosed raw height U) (bound : ∀ p ∈ U, p.z < c.H) :
    SupportClosed (Grid.raw .empty (collapse c .empty id raw height)) c.H U ∧
      ∀ p ∈ U, Grid.raw .empty (collapse c .empty id raw height) p = raw p := by
  have survives (p : Site c.n) (hp : p ∈ U) :
      p ∈ occupied (Grid.raw .empty (collapse c .empty id raw height)) c.H ∧
      Grid.raw .empty (collapse c .empty id raw height) p = raw p := by
    obtain ⟨g, hg, member⟩ := adhesionGroups_cover raw height (closed.occupied p hp)
    have path := support_subset_stationary_reaches raw height U closed g hg ⟨p, hp, member⟩
    exact collapse_read_origin c raw height (settlement_keeps_fixed raw height [] (reaches_domain path) member) (bound p hp)
  exact ⟨support_subset_relabel raw _ height U closed survives, fun p hp => (survives p hp).2⟩

end TMAM
