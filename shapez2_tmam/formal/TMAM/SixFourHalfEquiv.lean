import TMAM.SixFourHalf

/-!
# The three-column half criterion for six quadrants and four layers

The forbidden windows are local to three consecutive columns. Trace them back through
settlement, then through each manufacturing operation. The construction direction is in
`TMAM.SixFourHalf`.
-/

namespace TMAM

/-- An oriented forbidden window can occur at any three consecutive columns of a six-column grid. -/
structure ForbiddenWindow6 (x : Skeleton sixFour) (l m r : Fin 6) : Prop where
  flanks : ∀ q, ringAdjacent m q = true ↔ q = l ∨ q = r
  middleGround : x 0 m = .empty
  middleLow : x 1 m = .N
  middleGap : x 2 m = .empty
  leftGround : x 0 l ≠ .empty
  leftLow : x 1 l = .N ∨ x 1 l = .C
  leftTop : x 3 l = .empty ∨ x 3 l = .P
  rightFull : ∀ z : Fin 4, x z r ≠ .empty
  rightPin : x 1 r = .P
  rightTop : x 3 r = .N ∨ x 3 r = .C
  obstruction :
    (x 3 m = .C ∧ (x 1 l = .C ∨ x 2 l = .C ∨ x 2 r ≠ .P)) ∨
    (x 3 m = .N ∧ x 3 r = .C ∧ (x 1 l = .C ∨ x 2 l = .C) ∧ x 2 l ≠ .N)

/-- The boolean test is the window condition at the standard three columns. -/
theorem forbiddenWindow6_of_test (x : Skeleton sixFour) (test : sixFourForbidden x = true) :
    ForbiddenWindow6 x 0 1 2 := by
  obtain ⟨shape, bad⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨m0, m1, m2, _, l0, l1, l3, r0, r1, r2, r3⟩ := bilateralFailure6_window x shape
  refine ⟨by decide, m0, m1, m2, l0, l1, l3, ?_, r1, r3, ?_⟩
  · intro z
    have rows : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) z
    rcases rows with rfl | rfl | rfl | rfl
    · exact r0
    · rw [r1]; decide
    · exact r2
    · rcases r3 with h | h <;> rw [h] <;> decide
  · simpa only [Bool.and_eq_true_iff, Bool.or_eq_true_iff, beq_iff_eq, bne_iff_ne, and_assoc, or_assoc] using bad

private abbrev fixedIn (raw : Raw 6 Role) : Group 6 :=
  (stationaryGroups (adhesionGroups raw 4)).flatten

private abbrev settled (raw : Raw 6 Role) : Skeleton sixFour :=
  collapse sixFour .empty id raw 4 []

private theorem readAt (raw : Raw 6 Role) (z : Fin 4) (q : Fin 6) {src : Site 6}
    (pair : (⟨z.val, q⟩, src) ∈ settlement raw 4 []) : settled raw z q = raw src := by
  simpa [Grid.raw, z.isLt] using (collapse_read_origin sixFour raw 4 pair z.isLt).2

private theorem originAt (raw : Raw 6 Role) (z : Fin 4) (q : Fin 6)
    (live : settled raw z q ≠ .empty) :
    ∃ src : Site 6, (⟨z.val, q⟩, src) ∈ settlement raw 4 [] :=
  collapse_has_origin sixFour raw 4 ((occupied_iff _ _ _).mpr ⟨z.isLt, by simpa [Grid.raw, z.isLt] using live⟩)

private theorem fixedPair (raw : Raw 6 Role) {p : Site 6} (fixed : p ∈ fixedIn raw) :
    (p, p) ∈ settlement raw 4 [] := by
  obtain ⟨g, hg, hp⟩ := List.mem_flatten.mp fixed
  exact settlement_keeps_fixed raw 4 [] hg hp

private theorem groundFixed (raw : Raw 6 Role) (q : Fin 6) (live : raw ⟨0,q⟩ ≠ .empty) :
    (⟨0,q⟩ : Site 6) ∈ fixedIn raw := by
  obtain ⟨g, hg, hp⟩ := adhesionGroups_cover raw 4 ((occupied_iff _ _ _).mpr ⟨by change 0 < 4; decide, live⟩)
  exact List.mem_flatten.mpr ⟨g, stationaryGroups_ground _ hg (List.any_eq_true.mpr ⟨_, hp, rfl⟩), hp⟩

private theorem connectFixed (raw : Raw 6 Role) {a b : Site 6}
    (fixed : b ∈ fixedIn raw) (live : a ∈ occupied raw 4) (edge : connected raw a b = true) :
    a ∈ fixedIn raw := by
  obtain ⟨g, hg, hp⟩ := List.mem_flatten.mp fixed
  have group := stationaryGroups_subset _ hg
  have path : ConnectedIn (occupied raw 4) (connected raw) a b :=
    .step live edge (.seed (adhesionGroups_occupied raw 4 group hp) (by simp))
  exact List.mem_flatten.mpr ⟨g, hg, adhesionGroups_closed raw 4 group hp path⟩

private theorem crystalFixed (raw : Raw 6 Role) (z : Fin 4) (q : Fin 6)
    (crystal : settled raw z q = .C) : ⟨z.val, q⟩ ∈ fixedIn raw := by
  obtain ⟨s, pair⟩ := originAt raw z q (by rw [crystal]; decide)
  have role := (readAt raw z q pair).symm.trans crystal
  have same := settlement_crystal_fixed raw 4 [] pair role
  subst s
  exact List.mem_flatten.mpr (settlement_crystal_group_fixed raw 4 pair role)

private theorem fullFixed (raw : Raw 6 Role) (q : Fin 6) (full : ∀ z, settled raw z q ≠ .empty) :
    ∀ z : Fin 4, ⟨z.val,q⟩ ∈ fixedIn raw := by
  let read (z : Fin 4) := readAt raw z q (sixFour_full_column_origins raw q full z)
  have live (z : Fin 4) : (⟨z.val,q⟩ : Site 6) ∈ occupied raw 4 :=
    (occupied_iff _ _ _).mpr ⟨z.isLt, (read z) ▸ full z⟩
  have f0 := groundFixed raw q ((occupied_iff _ _ _).mp (live 0)).2
  have f1 := stationary_cell_above raw 4 0 q f0 (live 1)
  have f2 := stationary_cell_above raw 4 1 q f1 (live 2)
  have f3 := stationary_cell_above raw 4 2 q f2 (live 3)
  intro z
  have rows : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) z
  rcases rows with rfl | rfl | rfl | rfl
  · exact f0
  · exact f1
  · exact f2
  · exact f3

private theorem lowUnderCrystalFixed (raw : Raw 6 Role) (l : Fin 6)
    (ground : settled raw 0 l ≠ .empty) (low : settled raw 1 l ≠ .empty)
    (high : settled raw 2 l = .C) : (⟨1,l⟩ : Site 6) ∈ fixedIn raw := by
  obtain ⟨s0, p0⟩ := originAt raw 0 l ground
  obtain ⟨s1, p1⟩ := originAt raw 1 l low
  have p2 := fixedPair raw (crystalFixed raw 2 l high)
  have a : s0.z < s1.z := settlement_reflects_column_order raw 4 [] p0 p1 rfl (by change 0 < 1; decide)
  have b : s1.z < 2 := settlement_reflects_column_order raw 4 [] p1 p2 rfl (by change 1 < 2; decide)
  have z0 : s0.z = 0 := by omega
  have z1 : s1.z = 1 := by omega
  have q0 := (settlement_column raw 4 [] p0).symm
  have q1 := (settlement_column raw 4 [] p1).symm
  have e0 : s0 = ⟨0,l⟩ := by cases s0; simp_all
  have e1 : s1 = ⟨1,l⟩ := by cases s1; simp_all
  have a0 : raw ⟨0,l⟩ ≠ .empty := by rw [← e0, ← readAt raw 0 l p0]; exact ground
  have a1 : raw ⟨1,l⟩ ≠ .empty := by rw [← e1, ← readAt raw 1 l p1]; exact low
  exact stationary_cell_above raw 4 0 l (groundFixed raw l a0) ((occupied_iff _ _ _).mpr ⟨by change 1 < 4; decide, a1⟩)

private theorem noNeighborStep (raw : Raw 6 Role) (m : Fin 6) (z : Nat)
    (role : raw ⟨z,m⟩ ≠ .C)
    (blocked : ∀ q, ringAdjacent m q = true → raw ⟨z,q⟩ = .empty ∨ raw ⟨z,q⟩ = .P)
    (s : Site 6) : connected raw ⟨z,m⟩ s = false := by
  obtain ⟨k, q⟩ := s
  by_cases same : z = k
  · subst k
    cases neighbour : ringAdjacent m q
    · simp [connected, role, neighbour]
    · rcases blocked q neighbour with blank | pin
      · simp [connected, role, blank]
      · simp [connected, role, pin]
  · simp [connected, role, same]

private theorem noPathExcept {raw : Raw 6 Role} {dom : List (Site 6)} {a b : Site 6}
    (blocked : ∀ p, connected raw a p = false) (path : ConnectedIn dom (connected raw) a b) : a = b := by
  cases path with
  | seed _ ready => exact of_decide_eq_true ready
  | step _ edge _ => rw [blocked] at edge; contradiction

private theorem middleLowFixedWithLeft (raw : Raw 6 Role) (l m r : Fin 6)
    (bad : ForbiddenWindow6 (settled raw) l m r) (leftFixed : (⟨1,l⟩ : Site 6) ∈ fixedIn raw) :
    (⟨1,m⟩ : Site 6) ∈ fixedIn raw := by
  let view : Raw 6 Role := fun p => if p = ⟨1,l⟩ then .empty else Grid.raw .empty (settled raw) p
  have notLeft : m ≠ l := by
    intro eq
    have edge := (bad.flanks l).mpr (Or.inl rfl)
    rw [← eq] at edge
    rw [(by decide : ∀ q : Fin 6, ringAdjacent q q = false) m] at edge
    contradiction
  have live : (⟨1,m⟩ : Site 6) ∈ occupied (Grid.raw .empty (settled raw)) 4 :=
    (occupied_iff _ _ _).mpr ⟨by change 1 < 4; decide, by simp [Grid.raw, bad.middleLow]⟩
  apply Classical.byContradiction
  intro missing
  have keeps (a b : Site 6) (pair : (a,b) ∈ settlement raw 4 []) (_ : a.z = 1)
      (moving : b ∉ fixedIn raw) : view a = Grid.raw .empty (settled raw) a := by
    by_cases same : a = ⟨1,l⟩
    · subst a
      exact (moving (settlement_unique_origin raw 4 [] pair (fixedPair raw leftFixed) ▸ leftFixed)).elim
    · simp [view, same]
  obtain ⟨u, v, path, hv, below, _⟩ := collapse_at_row_moved_support sixFour raw 4 view live (by change 0 < 1; decide)
    missing keeps
  have role : view ⟨1,m⟩ ≠ .C := by simp [view, notLeft, Grid.raw, bad.middleLow]
  have sides (q : Fin 6) (edge : ringAdjacent m q = true) : view ⟨1,q⟩ = .empty ∨ view ⟨1,q⟩ = .P := by
    rcases (bad.flanks q).mp edge with h | h
    · rw [h]
      exact Or.inl (by simp [view])
    · rw [h]
      by_cases eq : r = l
      · exact Or.inl (by simp [view, eq])
      · exact Or.inr (by simp [view, eq, Grid.raw, bad.rightPin])
  have same := noPathExcept (noNeighborStep view m 1 role sides) path
  subst u
  have step : m = v.q ∧ 1 = v.z + 1 := by simpa [lowerStep] using below
  obtain ⟨col, height⟩ := step
  have eq : v = ⟨0,m⟩ := by
    cases v with
    | mk z q =>
      change m = q at col
      change 1 = z + 1 at height
      have zero : z = 0 := by omega
      subst z
      subst q
      rfl
  subst v
  exact ((occupied_iff _ _ _).mp hv).2 (by simp [Grid.raw, bad.middleGround])

/-- The low middle cell of a forbidden window has its origin at height one. -/
theorem forbiddenWindow6_middle_origin (raw : Raw 6 Role) (l m r : Fin 6)
    (bad : ForbiddenWindow6 (settled raw) l m r) :
    (⟨1,m⟩,⟨1,m⟩) ∈ settlement raw 4 [] := by
  have lowLive : settled raw 1 l ≠ .empty := by rcases bad.leftLow with h | h <;> rw [h] <;> decide
  have withLeft (h : settled raw 1 l = .C ∨ settled raw 2 l = .C) :=
    fixedPair raw (middleLowFixedWithLeft raw l m r bad (h.elim (crystalFixed raw 1 l)
      (lowUnderCrystalFixed raw l bad.leftGround lowLive)))
  rcases bad.obstruction with ⟨high, left | left | right⟩ | ⟨_, _, left, _⟩
  · exact withLeft (Or.inl left)
  · exact withLeft (Or.inr left)
  · obtain ⟨s, pair⟩ := originAt raw 1 m (by rw [bad.middleLow]; decide)
    have low := (readAt raw 1 m pair).symm.trans bad.middleLow
    have upper := fixedPair raw (crystalFixed raw 3 m high)
    have fromColumn := settlement_column raw 4 [] pair
    have under : s.z < 3 := settlement_reflects_column_order raw 4 [] pair upper rfl (by change 1 < 3; decide)
    have over : 1 ≤ s.z := settlement_nonascending raw 4 [] pair
    by_cases same : s.z = 1
    · have self : s = ⟨1,m⟩ := by cases s; simp_all
      subst s
      exact pair
    · have self : s = ⟨2,m⟩ := by
        have atTwo : s.z = 2 := by omega
        cases s
        simp_all
      subst s
      have rightAt := fullFixed raw r bad.rightFull 2
      have readRight := readAt raw 2 r (fixedPair raw rightAt)
      have edge : connected raw ⟨2,m⟩ ⟨2,r⟩ = true := by
        have live : raw ⟨2,r⟩ ≠ .empty := readRight ▸ bad.rightFull 2
        have nonPin : raw ⟨2,r⟩ ≠ .P := readRight ▸ right
        simp [connected, low, live, nonPin, (bad.flanks r).mpr (Or.inr rfl)]
      have sameDest := settlement_unique_destination raw 4 [] pair
        (fixedPair raw (connectFixed raw rightAt ((occupied_iff _ _ _).mpr ⟨by change 2 < 4; decide, by rw [low]; decide⟩) edge))
      cases sameDest
  · exact withLeft left

/-- A pin cannot create an oriented forbidden window, even with material outside it. -/
theorem forbiddenWindow6_no_pin (x : Skeleton sixFour) (l m r : Fin 6) :
    ¬ ForbiddenWindow6 (pin spatial x) l m r := by
  intro bad
  let raw := pinInput spatial x
  have low : raw ⟨1,m⟩ = .N :=
    (readAt raw 1 m (forbiddenWindow6_middle_origin raw l m r bad)).symm.trans bad.middleLow
  have ground : raw ⟨0,m⟩ = .empty := by
    by_cases blank : raw ⟨0,m⟩ = .empty
    · exact blank
    · exact False.elim (blank ((readAt raw 0 m (fixedPair raw (groundFixed raw m blank))).symm.trans bad.middleGround))
  have oldGround : x 0 m = .empty := by
    change (if Grid.raw Role.empty x ⟨0,m⟩ != .empty then .P else .empty) = Role.empty at ground
    cases h : x 0 m <;> simp_all [Grid.raw]
  have impossible : raw ⟨1,m⟩ = .empty := by
    change (if 0 < 3 && !((pinBroken sixFour (Grid.raw .empty x)).any (·.contains ⟨0,m⟩)) then
      Grid.raw Role.empty x ⟨0,m⟩ else .empty) = .empty
    simp [Grid.raw, oldGround]
  rw [impossible] at low
  exact Role.noConfusion low

/-- Ground-layer feeds cannot contain the suspended low middle cell. -/
theorem forbiddenWindow6_no_base (x : Skeleton sixFour) (l m r : Fin 6)
    (base : Base spatial x) : ¬ ForbiddenWindow6 x l m r := by
  intro bad
  rcases base.2 1 m with blank | ⟨ground, _⟩
  · exact Role.noConfusion (bad.middleLow.symm.trans blank)
  · exact (by decide : (1 : Fin 4).val ≠ 0) ground

/-- A crystallizer fills the floor wherever its input has material. -/
theorem forbiddenWindow6_no_crystallize (x : Skeleton sixFour) (color : Color) (l m r : Fin 6) :
    ¬ ForbiddenWindow6 (crystallize spatial color x) l m r := by
  intro bad
  have input : x 1 m = .N := by
    have low := bad.middleLow
    dsimp only [crystallize] at low
    split at low
    · exact Role.noConfusion low
    · exact low
  have live : (⟨1,m⟩ : Site 6) ∈ occupied (Grid.raw .empty x) 4 := by
    exact (occupied_iff _ _ _).mpr ⟨by change 1 < 4; decide, by simp [Grid.raw, input]⟩
  have hit : (occupied (Grid.raw .empty x) 4).any (fun p => (0 : Fin 4).val ≤ p.z) = true :=
    List.any_eq_true.mpr ⟨_, live, by simp⟩
  have ground := bad.middleGround
  simp only [crystallize, spatial, id_eq, hit, Bool.true_and] at ground
  cases h : x 0 m <;> simp_all

private theorem noLowerStep (raw : Raw 6 Role) (height : Nat) (p : Site 6)
    (blank : raw {p with z := p.z - 1} = .empty) {q : Site 6} (live : q ∈ occupied raw height) :
    lowerStep p q = false := by
  cases h : lowerStep p q
  · rfl
  · have step : p.q = q.q ∧ p.z = q.z + 1 := by simpa [lowerStep] using h
    have same : q = {p with z := p.z - 1} := by
      cases p with
      | mk z a =>
        cases q with
        | mk k b =>
          obtain ⟨rfl, level⟩ := step
          change z = k + 1 at level
          subst z
          rfl
    exact False.elim (((occupied_iff _ _ _).mp live).2 (same.symm ▸ blank))

private theorem noIsolatedSupport (x : Skeleton sixFour) (controls : K x) (p : Site 6)
    (fits : p.z < 4) (above : 0 < p.z)
    (role : Grid.raw .empty x p ≠ .empty) (nonPin : Grid.raw .empty x p ≠ .P)
    (noEdge : ∀ q, connected (Grid.raw .empty x) p q = false)
    (noStop : Grid.raw .empty x {p with z := p.z - 1} = .empty) : False := by
  have live := (occupied_iff (Grid.raw .empty x) 4 p).mpr ⟨fits,role⟩
  have route := controllable_walk_in x controls (Grid.raw .empty x) 4 (fun _ h => ⟨h,rfl⟩) live
  cases route with
  | seed _ h => simp [supportSeed, Nat.ne_of_gt above, nonPin] at h
  | step _ step rest =>
    rw [supportWalk, noEdge, noLowerStep _ _ _ noStop (reaches_domain rest)] at step
    contradiction

private theorem noIsolatedDelta (D T : Skeleton sixFour) (append : AppendableDelta D T)
    (p : Site 6) (fits : p.z < 4) (above : 0 < p.z) (live : deltaRaw D T p ≠ .empty)
    (noEdge : ∀ q, connected (deltaRaw D T) p q = false)
    (noStop : Grid.raw .empty T {p with z := p.z - 1} = .empty) : False := by
  let raw := deltaRaw D T
  obtain ⟨g, hg, hp⟩ := adhesionGroups_cover raw 4 ((occupied_iff _ _ _).mpr ⟨fits, live⟩)
  obtain ⟨q, hq, h⟩ := append.2.2 g hg
  have same := noPathExcept noEdge (adhesionGroups_connectedIn raw 4 hg hp hq)
  subst q
  exact h.elim (Nat.ne_of_gt above) (fun stop => stop noStop)

private theorem belowLivePrefix (D T : Skeleton sixFour) (pref : ColumnPrefix D T)
    (q : Fin 6) (z t : Fin 4) (below : z.val ≤ t.val) (live : D t q ≠ .empty) : D z q = T z q := by
  obtain ⟨cut,_,read,_⟩ := pref q
  have top : t.val < cut := by
    apply Classical.byContradiction
    intro endOfColumn
    exact live (by rw [read, ite_eq_right endOfColumn])
  rw [read, ite_eq_left (Nat.lt_of_le_of_lt below top)]

private theorem prefixCrystal (D T : Skeleton sixFour) (pref : ColumnPrefix D T)
    (q : Fin 6) (z : Fin 4) (crystal : T z q = .C) : D z q = .C := by
  obtain ⟨cut,_,read,all⟩ := pref q
  rw [read, ite_eq_left (all z crystal), crystal]

private theorem prefixRole (D T : Skeleton sixFour) (pref : ColumnPrefix D T)
    (z : Fin 4) (q : Fin 6) : D z q = .empty ∨ D z q = T z q := by
  obtain ⟨_,_,read,_⟩ := pref q
  rw [read]
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem deltaRead (D T : Skeleton sixFour) (z : Fin 4) (q : Fin 6) :
    deltaRaw D T ⟨z.val,q⟩ = if D z q = .empty then T z q else .empty := by
  simp [deltaRaw, Grid.raw, z.isLt]

private theorem topEdgeFree (x : Skeleton sixFour) (l m r : Fin 6)
    (flanks : ∀ q, ringAdjacent m q = true ↔ q = l ∨ q = r)
    (left : x 3 l = .empty ∨ x 3 l = .P) (gap : x 2 m = .empty) (blank : x 3 r = .empty)
    (p : Site 6) : connected (Grid.raw .empty x) ⟨3,m⟩ p = false := by
  let raw := Grid.raw Role.empty x
  obtain ⟨z,q⟩ := p
  have vert : (4 ≠ z ∧ z ≠ 2) ∨ raw ⟨z,q⟩ ≠ .C ∨ m ≠ q := by
    by_cases col : m = q
    · subst q
      by_cases a : z = 4
      · subst z; exact Or.inr (Or.inl (by simp [raw, Grid.raw]))
      · by_cases b : z = 2
        · subst z; exact Or.inr (Or.inl (by simp [raw, Grid.raw, gap]))
        · exact Or.inl ⟨Ne.symm a,b⟩
    · exact Or.inr (Or.inr col)
  have horiz : 3 ≠ z ∨ ringAdjacent m q = false ∨ raw ⟨z,q⟩ = .empty ∨ raw ⟨z,q⟩ = .P := by
    by_cases same : z = 3
    · subst z
      cases adjacent : ringAdjacent m q
      · exact Or.inr (Or.inl rfl)
      · rcases (flanks q).mp adjacent with toLeft | toRight
        · rw [toLeft]; exact Or.inr (Or.inr (by simpa [raw, Grid.raw] using left))
        · rw [toRight]; exact Or.inr (Or.inr (Or.inl (by simp [raw, Grid.raw, blank])))
    · exact Or.inl (Ne.symm same)
  have v : (raw ⟨3,m⟩ == .C && raw ⟨z,q⟩ == .C && m == q && (3+1 == z || z+1 == 3)) = false := by
    rcases vert with ⟨a,b⟩ | h | h
    · simp [a,b]
    · simp [h]
    · simp [h]
  change connected raw ⟨3,m⟩ ⟨z,q⟩ = false
  dsimp only [connected]
  change ((_ && _ && _ && (3+1 == z || z+1 == 3)) ||
    (_ && _ && _ && _ && (3 == z) && ringAdjacent m q)) = false
  rw [v, Bool.false_or]
  rcases horiz with h | h | h | h <;> simp [h]

private theorem crystalTopHasRight (D T : Skeleton sixFour) (l m r : Fin 6)
    (ctrl : K D) (pref : ColumnPrefix D T) (bad : ForbiddenWindow6 T l m r) (top : T 3 m = .C) :
    D 3 r ≠ .empty := by
  intro blank
  have left : D 3 l = .empty ∨ D 3 l = .P := by
    rcases prefixRole D T pref 3 l with caseEmpty | eq
    · exact Or.inl caseEmpty
    · rw [eq]; exact bad.leftTop
  have gap : D 2 m = .empty := (prefixRole D T pref 2 m).elim id (·.trans bad.middleGap)
  have role := prefixCrystal D T pref m 3 top
  exact noIsolatedSupport D ctrl ⟨3,m⟩ (by change 3 < 4; decide) (by change 0 < 3; decide)
    (by simp [Grid.raw, role]) (by simp [Grid.raw, role]) (topEdgeFree D l m r bad.flanks left gap blank)
    (by simp [Grid.raw, gap])

/-- A stack with a controllable lower input inherits a forbidden window from that input. -/
theorem forbiddenWindow6_stack_lower (D U : Skeleton sixFour) (ctrl : K D) (l m r : Fin 6)
    (bad : ForbiddenWindow6 (stack spatial D U) l m r) : ForbiddenWindow6 D l m r := by
  let T := stack spatial D U
  change ForbiddenWindow6 T l m r at bad
  have append := appendableDelta_stack D U ctrl
  have pref : ColumnPrefix D T := append.1
  have emptyBack (z : Fin 4) (q : Fin 6) (h : T z q = .empty) : D z q = .empty :=
    (prefixRole D T pref z q).elim id (·.trans h)
  have topR : D 3 r ≠ .empty := by
    rcases bad.rightTop with h | h
    · rcases bad.obstruction with ⟨mTop, _⟩ | ⟨_, rTop, _⟩
      · exact crystalTopHasRight D T l m r ctrl pref bad mTop
      · exact Role.noConfusion (h.symm.trans rTop)
    · rw [prefixCrystal D T pref r 3 h]; decide
  have rEq (z : Fin 4) : D z r = T z r := belowLivePrefix D T pref r z 3 (by have h := z.isLt; change z.val ≤ 3; omega) topR
  have annex (z : Fin 4) (role : T z m = .N) (positive : 0 < z.val) (fits : z.val < 4)
      (left : deltaRaw D T ⟨z.val,l⟩ = .empty ∨ deltaRaw D T ⟨z.val,l⟩ = .P)
      (stop : Grid.raw .empty T ⟨z.val - 1,m⟩ = .empty) : D z m = .N := by
    rcases prefixRole D T pref z m with blank | eq
    · have haveN : deltaRaw D T ⟨z.val,m⟩ = .N := by rw [deltaRead, blank, ite_eq_left rfl, role]
      have noOther (q : Fin 6) (edge : ringAdjacent m q = true) :
          deltaRaw D T ⟨z.val,q⟩ = .empty ∨ deltaRaw D T ⟨z.val,q⟩ = .P := by
        rcases (bad.flanks q).mp edge with h | h
        · rwa [h]
        · rw [h]; exact Or.inl (by rw [deltaRead, rEq z, ite_eq_right (bad.rightFull z)])
      exact (noIsolatedDelta D T append ⟨z.val,m⟩ fits positive (by rw [haveN]; decide)
        (noNeighborStep (deltaRaw D T) m z.val (by rw [haveN]; decide) noOther) stop).elim
    · exact eq.trans role
  have hasLeft : D 1 l ≠ .empty := by
    rcases bad.obstruction with ⟨mid, _⟩ | ⟨_, _, h | h, _⟩
    · intro leftMissing
      have readLow := belowLivePrefix D T pref m 1 3 (by decide) (by rw [prefixCrystal D T pref m 3 mid]; decide)
      let raw := Grid.raw Role.empty D
      have m1 : raw ⟨1,m⟩ = .N := by simpa [raw, Grid.raw, readLow] using bad.middleLow
      have sides (q : Fin 6) (edge : ringAdjacent m q = true) : raw ⟨1,q⟩ = .empty ∨ raw ⟨1,q⟩ = .P := by
        rcases (bad.flanks q).mp edge with h | h
        · rw [h]; exact Or.inl (by simp [raw, Grid.raw, leftMissing])
        · rw [h]; exact Or.inr (by simp [raw, Grid.raw, rEq 1, bad.rightPin])
      have m0 := emptyBack 0 m bad.middleGround
      exact noIsolatedSupport D ctrl ⟨1,m⟩ (by change 1 < 4; decide) (by change 0 < 1; decide)
        (by change raw ⟨1,m⟩ ≠ .empty; rw [m1]; decide) (by change raw ⟨1,m⟩ ≠ .P; rw [m1]; decide)
        (noNeighborStep raw m 1 (by rw [m1]; decide) sides) (by simp [Grid.raw, m0])
    · rw [prefixCrystal D T pref l 1 h]; decide
    · rw [belowLivePrefix D T pref l 1 2 (by decide) (by rw [prefixCrystal D T pref l 2 h]; decide)]
      rcases bad.leftLow with h | h <;> rw [h] <;> decide
  have lEq (z : Fin 4) (h : z.val ≤ 1) : D z l = T z l := belowLivePrefix D T pref l z 1 h hasLeft
  have deltaLeft : deltaRaw D T ⟨1,l⟩ = .empty := by
    change deltaRaw D T ⟨(1 : Fin 4).val,l⟩ = .empty
    rw [deltaRead, ite_eq_right hasLeft]
  have low : D 1 m = .N := annex 1 bad.middleLow (by decide) (by decide) (Or.inl deltaLeft) (by simp [Grid.raw, bad.middleGround])
  refine ⟨bad.flanks, emptyBack 0 m bad.middleGround, low, emptyBack 2 m bad.middleGap, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lEq 0 (by decide)]; exact bad.leftGround
  · rw [lEq 1 (by decide)]; exact bad.leftLow
  · exact (prefixRole D T pref 3 l).elim Or.inl (fun eq => eq.symm ▸ bad.leftTop)
  · intro z; rw [rEq z]; exact bad.rightFull z
  · rw [rEq 1]; exact bad.rightPin
  · rw [rEq 3]; exact bad.rightTop
  · have leftCrystal : T 1 l = .C ∨ T 2 l = .C → D 1 l = .C ∨ D 2 l = .C :=
      fun h => h.imp (prefixCrystal D T pref l 1) (prefixCrystal D T pref l 2)
    rcases bad.obstruction with ⟨mid, h | h | h⟩ | ⟨mid, rt, h, notNormal⟩
    · exact Or.inl ⟨prefixCrystal D T pref m 3 mid, Or.inl (prefixCrystal D T pref l 1 h)⟩
    · exact Or.inl ⟨prefixCrystal D T pref m 3 mid, Or.inr (Or.inl (prefixCrystal D T pref l 2 h))⟩
    · exact Or.inl ⟨prefixCrystal D T pref m 3 mid, Or.inr (Or.inr (rEq 2 ▸ h))⟩
    · have lTop : deltaRaw D T ⟨(3 : Fin 4).val,l⟩ = .empty ∨ deltaRaw D T ⟨(3 : Fin 4).val,l⟩ = .P := by
        rw [deltaRead]; split
        · exact bad.leftTop
        · exact Or.inl rfl
      exact Or.inr ⟨annex 3 mid (by decide) (by decide) lTop (by change T 2 m = .empty; exact bad.middleGap),
        prefixCrystal D T pref r 3 rt, leftCrystal h, (prefixRole D T pref 2 l).elim
          (fun blank => by rw [blank]; decide) (fun same => same ▸ notNormal)⟩

private theorem blankGround (raw : Raw 6 Role) (q : Fin 6) (h : settled raw 0 q = .empty) : raw ⟨0,q⟩ = .empty := by
  by_cases blank : raw ⟨0,q⟩ = .empty
  · exact blank
  · exact False.elim (blank ((readAt raw 0 q (fixedPair raw (groundFixed raw q blank))).symm.trans h))

private theorem leftGroundOfLowOrigin (raw : Raw 6 Role) (l : Fin 6)
    (ground : settled raw 0 l ≠ .empty) (pair : (⟨1,l⟩,⟨1,l⟩) ∈ settlement raw 4 []) :
    settled raw 0 l = raw ⟨0,l⟩ := by
  obtain ⟨s, groundOrigin⟩ := originAt raw 0 l ground
  have before : s.z < 1 := settlement_reflects_column_order raw 4 [] groundOrigin pair rfl (by change 0 < 1; decide)
  have atZero : s.z = 0 := by omega
  have col := settlement_column raw 4 [] groundOrigin
  have same : s = ⟨0,l⟩ := by cases s; simp_all
  subst s
  exact readAt raw 0 l groundOrigin

private theorem leftNeighborOfLow (raw : Raw 6 Role) (l m r : Fin 6)
    (bad : ForbiddenWindow6 (settled raw) l m r) (source : raw ⟨1,m⟩ = .N)
    (pin : raw ⟨1,r⟩ = .P) {q : Site 6} (edge : connected raw ⟨1,m⟩ q = true) : q = ⟨1,l⟩ := by
  cases q with
  | mk z col =>
    have h : raw ⟨z,col⟩ ≠ .empty ∧ raw ⟨z,col⟩ ≠ .P ∧ 1 = z ∧ ringAdjacent m col = true := by
      simpa [connected, source, Bool.and_eq_true, and_assoc] using edge
    obtain ⟨_, nonPin, height, near⟩ := h
    subst z
    rcases (bad.flanks col).mp near with left | right
    · rw [left]
    · exact (nonPin ((congrArg (fun k => raw ⟨1,k⟩) right).trans pin)).elim

private theorem occupiedLowerOfSupport (raw : Raw 6 Role) (p v : Site 6)
    (ground : raw {p with z := p.z - 1} = .empty) (edge : p.q = v.q ∧ p.z = v.z + 1)
    (live : v ∈ occupied raw 4) : False := by
  have h := noLowerStep raw 4 p ground live
  have yes : lowerStep p v = true := by simp [lowerStep, edge.1, edge.2]
  rw [yes] at h
  contradiction

local macro "physics%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.Physics 0 |>.str "TMAM") n.getId.toString)

private theorem leftLowFixed (raw : Raw 6 Role) (l m r : Fin 6)
    (bad : ForbiddenWindow6 (settled raw) l m r) : (⟨1,l⟩ : Site 6) ∈ fixedIn raw := by
  let p : Site 6 := ⟨1,m⟩
  have origin : (p,p) ∈ settlement raw 4 [] := forbiddenWindow6_middle_origin raw l m r bad
  have middle : raw p = .N := (readAt raw 1 m origin).symm.trans bad.middleLow
  have right : raw ⟨1,r⟩ = .P := (readAt raw 1 r (sixFour_full_column_origins raw r bad.rightFull 1)).symm.trans bad.rightPin
  have neighbor {q : Site 6} (edge : connected raw p q = true) : q = ⟨1,l⟩ :=
    leftNeighborOfLow raw l m r bad middle right edge
  let fixed := fixedIn raw
  let blocks := (physics% movingLayers) raw 4 fixed
  change (p,p) ∈ fixed.map (fun t => (t,t)) ++ blocks.foldl ((physics% land) fixed) [] at origin
  rcases List.mem_append.mp origin with still | moving
  · obtain ⟨w, hp, same⟩ := List.mem_map.mp still
    have wEq : w = p := congrArg Prod.fst same
    subst w
    obtain ⟨g, hg, pMem⟩ := List.mem_flatten.mp hp
    by_cases left : (⟨1,l⟩ : Site 6) ∈ g
    · exact List.mem_flatten.mpr ⟨g,hg,left⟩
    have singleton (u : Site 6) (hu : u ∈ g) : p = u := by
      have path := adhesionGroups_connectedIn raw 4 (stationaryGroups_subset _ hg) pMem hu
      cases path with
      | seed _ yes => exact of_decide_eq_true yes
      | step _ edge rest =>
        have first := neighbor edge
        have inG := adhesionGroups_closed raw 4 (stationaryGroups_subset _ hg) pMem
          (.step (reaches_domain rest) (connected_symmetric raw _ _ ▸ edge) (.seed (adhesionGroups_occupied raw 4 (stationaryGroups_subset _ hg) pMem) (by simp)))
        exact False.elim (left (first ▸ inG))
    rcases stationaryGroups_supported _ hg with ground | ⟨h, hh, _, stop⟩
    · obtain ⟨u,hu,atZero⟩ := List.any_eq_true.mp ground
      have same := singleton u hu
      subst u
      simp [p] at atZero
    · obtain ⟨u,hu,step⟩ := List.any_eq_true.mp stop
      obtain ⟨v,hv,below⟩ := List.any_eq_true.mp step
      have same := singleton u hu
      subst u
      have low : p.q = v.q ∧ p.z = v.z + 1 := by simpa using below
      exact False.elim (occupiedLowerOfSupport raw p v (blankGround raw m bad.middleGround) low
        (adhesionGroups_occupied raw 4 (stationaryGroups_subset _ hh) hv))
  · rcases lands_support fixed blocks [] moving (by change 0 < 1; decide) with none | supported
    · simp at none
    obtain ⟨g, hg, hm, placed, u, hu, v, col, height, blocker⟩ := supported
    have path := movingLayers_path raw 4 fixed hg hm hu
    cases path with
    | seed _ done =>
      have same : p = u := of_decide_eq_true done
      subst u
      have vEq : v = ⟨0,m⟩ := by
        cases v with
        | mk z q =>
          change m = q at col
          change z + 1 = 1 at height
          have h : z = 0 := by omega
          subst q
          subst z
          rfl
      subst v
      obtain ⟨s, landed⟩ : ∃ s, (⟨0,m⟩,s) ∈ settlement raw 4 [] := by
        rcases blocker with hf | ⟨s,hs⟩
        · exact ⟨_, fixedPair raw hf⟩
        · exact ⟨s, List.mem_append_right _ hs⟩
      have present := (collapse_read_origin sixFour raw 4 landed (by change 0 < 4; decide)).1
      exact False.elim (((occupied_iff _ _ _).mp present).2 (by simp [Grid.raw, bad.middleGround]))
    | step _ edge rest =>
      have first := neighbor edge
      have h := reaches_domain rest
      rw [first] at h
      have leftPair : (⟨1,l⟩,⟨1,l⟩) ∈ settlement raw 4 [] := List.mem_append_right _ (placed _ h)
      have leftGround := leftGroundOfLowOrigin raw l bad.leftGround leftPair
      exact stationary_cell_above raw 4 0 l (groundFixed raw l (leftGround ▸ bad.leftGround))
        (settlement_preserves_occupied_source raw 4 leftPair)

/-- The left column of a forbidden output has its two lowest origins at their original heights. -/
theorem forbiddenWindow6_left_low_origins (raw : Raw 6 Role) (l m r : Fin 6)
    (bad : ForbiddenWindow6 (settled raw) l m r) :
    settled raw 0 l = raw ⟨0,l⟩ ∧ settled raw 1 l = raw ⟨1,l⟩ := by
  have pair := fixedPair raw (leftLowFixed raw l m r bad)
  exact ⟨leftGroundOfLowOrigin raw l bad.leftGround pair, readAt raw 1 l pair⟩

private def cutMaskRaw (x : Skeleton sixFour) (side : Side) : Raw 6 Role := fun p =>
  if side.keeps p.q then Grid.raw .empty x p else .empty

private def cutRaw (x : Skeleton sixFour) (side : Side) : Raw 6 Role :=
  removeBroken (cutMaskRaw x side) (fusionGroups (Grid.raw .empty x) 4)

private theorem cutRaw_settles (x : Skeleton sixFour) (side : Side) :
    cut spatial x side = settled (cutRaw x side) :=
  collapse_spatial_prepared sixFour _ 4 _

private theorem cutRaw_agrees (x : Skeleton sixFour) (side : Side) (p : Site 6)
    (live : cutRaw x side p ≠ .empty) : cutRaw x side p = Grid.raw .empty x p := by
  rcases removeBroken_eq_or_empty (cutMaskRaw x side) (fusionGroups (Grid.raw .empty x) 4) p with kept | erased
  · unfold cutRaw
    rw [kept]
    unfold cutMaskRaw
    split
    · rfl
    · exact (live (kept.trans (by simp [cutMaskRaw, *]))).elim
  · exact (live erased).elim

private theorem cutRaw_noncrystal (x : Skeleton sixFour) (side : Side) (p : Site 6)
    (kept : side.keeps p.q = true) (noCrystal : Grid.raw .empty x p ≠ .C) :
    cutRaw x side p = Grid.raw .empty x p := by
  unfold cutRaw
  rw [removeBroken_eq_of_not_member]
  · simp [cutMaskRaw, kept]
  · intro g hg hp
    exact noCrystal (fusionGroups_sites_crystal _ _ hg hp)

private theorem fusedShape (raw : Raw 6 Role) (a b : Site 6) (h : fused raw a b = true) :
    raw b = .C ∧ ((a.q = b.q ∧ (a.z + 1 = b.z ∨ b.z + 1 = a.z)) ∨
      (a.z = b.z ∧ ringAdjacent a.q b.q = true)) := by
  have bC : raw b = .C := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  have edge := fused_connected raw a b h
  unfold connected at edge
  dsimp at edge
  rcases Bool.or_eq_true_iff.mp edge with vertical | horizontal
  · have h := Bool.and_eq_true_iff.mp vertical
    exact ⟨bC, Or.inl ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp h.1).2,
      (Bool.or_eq_true_iff.mp h.2).imp beq_iff_eq.mp beq_iff_eq.mp⟩⟩
  · have h := Bool.and_eq_true_iff.mp horizontal
    exact ⟨bC, Or.inr ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp h.1).2, h.2⟩⟩

private theorem cutRaw_of_fused_survivor (x : Skeleton sixFour) (side : Side) (a b : Site 6)
    (fits : b.z < 4) (keep : side.keeps a.q = true) (bond : fused (Grid.raw .empty x) a b = true)
    (survives : cutRaw x side b ≠ .empty) : cutRaw x side a = Grid.raw .empty x a := by
  let orig := Grid.raw Role.empty x
  let broken := (fusionGroups orig 4).filter (fun g => g.any (fun p => cutMaskRaw x side p == .empty))
  change (if broken.any (·.contains a) then .empty else cutMaskRaw x side a) = orig a
  cases erased : broken.any (·.contains a)
  · simp [cutMaskRaw, keep, orig]
  · obtain ⟨g,hg,ha⟩ := List.any_eq_true.mp erased
    have hb := fusionGroups_closed_at_edge orig 4 (List.mem_filter.mp hg).1
      (show a ∈ g from by simpa using ha) fits (fused_symmetric _ _ _ ▸ bond)
    have erasedB : broken.any (·.contains b) = true := List.any_eq_true.mpr ⟨g,hg,by simpa using hb⟩
    have noB : cutRaw x side b = .empty := by
      change (if broken.any (·.contains b) then .empty else cutMaskRaw x side b) = .empty
      rw [erasedB]; rfl
    exact (survives noB).elim

private theorem cutRaw_of_surviving_neighbors (x : Skeleton sixFour) (side : Side) (p : Site 6)
    (keep : side.keeps p.q = true) (live : Grid.raw .empty x p ≠ .empty)
    (neighbors : ∀ q, q.z < 4 → fused (Grid.raw .empty x) p q = true → cutRaw x side q ≠ .empty) :
    cutRaw x side p = Grid.raw .empty x p := by
  let orig := Grid.raw Role.empty x
  let dom := (sites 6 4).filter (fun a => orig a == .C)
  let broken := (fusionGroups orig 4).filter (fun g => g.any (fun q => cutMaskRaw x side q == .empty))
  change (if broken.any (·.contains p) then .empty else cutMaskRaw x side p) = orig p
  cases erased : broken.any (·.contains p)
  · simp [cutMaskRaw, keep, orig]
  · obtain ⟨g,hg,hp⟩ := List.any_eq_true.mp erased
    obtain ⟨q,hq,empty⟩ := List.any_eq_true.mp (List.mem_filter.mp hg).2
    have notSame : q ≠ p := by
      intro eq
      subst q
      exact live (by simpa [cutMaskRaw, keep] using empty)
    obtain ⟨seed,_,shape⟩ := components_seed dom (fused orig) (List.mem_filter.mp hg).1
    have pp : p ∈ g := by simpa using hp
    have toP : ConnectedIn dom (fused orig) p seed := (reach_iff _ _ _ _).mp (by rw [shape] at pp; exact pp)
    have toQ : ConnectedIn dom (fused orig) q seed := (reach_iff _ _ _ _).mp (by rw [shape] at hq; exact hq)
    have path := connectedIn_trans toP (connectedIn_symm (fun a b h => fused_symmetric orig a b ▸ h) toQ)
    cases path with
    | seed _ done => exact (notSame (of_decide_eq_true done).symm).elim
    | @step _ v _ bond rest =>
      have hit : v ∈ g := by
        have toSeed := connectedIn_trans rest toQ
        rw [shape]
        exact (reach_iff _ _ _ _).mpr toSeed
      have removed : broken.any (·.contains v) = true := List.any_eq_true.mpr ⟨g,hg,by simpa using hit⟩
      have virt : v ∈ dom := reaches_domain rest
      have vFit : v.z < 4 := by
        have inSites := (List.mem_filter.mp virt).1
        obtain ⟨z,hz,h⟩ := List.mem_flatMap.mp inSites
        obtain ⟨col,_,eq⟩ := List.mem_map.mp h
        cases eq
        exact List.mem_range.mp hz
      exact (neighbors v vFit bond (by
        change (if broken.any (·.contains v) then .empty else cutMaskRaw x side v) = .empty
        rw [removed]; rfl)).elim

private theorem cutRaw_middleGap (raw : Raw 6 Role) (l m r : Fin 6)
    (bad : ForbiddenWindow6 (settled raw) l m r) : raw ⟨2,m⟩ = .empty := by
  have middle := forbiddenWindow6_middle_origin raw l m r bad
  by_cases blank : raw ⟨2,m⟩ = .empty
  · exact blank
  · have live : (⟨2,m⟩ : Site 6) ∈ occupied raw 4 := (occupied_iff _ _ _).mpr ⟨by change 2 < 4; decide, blank⟩
    by_cases crystal : raw ⟨2,m⟩ = .C
    · have left := leftLowFixed raw l m r bad
      have m1 : raw ⟨1,m⟩ = .N := (readAt raw 1 m middle).symm.trans bad.middleLow
      have l1 : raw ⟨1,l⟩ = .N ∨ raw ⟨1,l⟩ = .C := (readAt raw 1 l (fixedPair raw left)) ▸ bad.leftLow
      have bond : connected raw ⟨1,m⟩ ⟨1,l⟩ = true := by
        rcases l1 with h | h <;> simp [connected, m1, h, (bad.flanks l).mpr (Or.inl rfl)]
      have fixed := connectFixed raw left (settlement_preserves_occupied_source raw 4 middle) bond
      have atTwo := fixedPair raw (stationary_cell_above raw 4 1 m fixed live)
      exact False.elim (blank ((readAt raw 2 m atTwo).symm.trans bad.middleGap))
    · obtain ⟨d, fromTwo⟩ := settlement_noncrystal_origin raw 4 [] live crystal (by simp)
      have above : 1 < d.z := settlement_ordered raw 4 [] _ middle _ fromTwo rfl (by change 1 < 2; decide)
      have below : d.z ≤ 2 := settlement_nonascending raw 4 [] fromTwo
      have col := settlement_column raw 4 [] fromTwo
      have e : d = ⟨2,m⟩ := by
        have h : d.z = 2 := by omega
        cases d
        simp_all
      subst d
      exact False.elim (blank ((readAt raw 2 m fromTwo).symm.trans bad.middleGap))

private theorem topRead (raw : Raw 6 Role) (q : Fin 6) (live : settled raw 3 q ≠ .empty) :
    settled raw 3 q = raw ⟨3,q⟩ := by
  obtain ⟨p, pair⟩ := originAt raw 3 q live
  have source := (occupied_iff _ _ _).mp (settlement_preserves_occupied_source raw 4 pair)
  have below : 3 ≤ p.z := settlement_nonascending raw 4 [] pair
  have z : p.z = 3 := by omega
  have qEq := settlement_column raw 4 [] pair
  have e : p = ⟨3,q⟩ := by cases p; simp_all
  subst p
  exact readAt raw 3 q pair

private theorem lowStopBeforeCrystal (x : Skeleton sixFour) (good : A x) (q : Fin 6)
    (low : x 1 q = .C) (high : x 3 q = .C) : x 2 q = .N ∨ x 2 q = .C := by
  let raw := Grid.raw Role.empty x
  have rc1 : raw ⟨1,q⟩ = .C := by simpa [raw, Grid.raw] using low
  have rc3 : raw ⟨3,q⟩ = .C := by simpa [raw, Grid.raw] using high
  have rules := (admissible_iff_column_rules x).mp good
  cases h : x 2 q
  · have blank : raw ⟨3 - 1,q⟩ = .empty := by simpa [raw, Grid.raw] using h
    obtain ⟨t,ht,_,gap⟩ := rules.2.2.1 3 (by decide) q rc3 (by decide) blank
    by_cases here : t = 2
    · subst t
      have hs : raw ⟨2,q⟩ = .N := by assumption
      rw [blank] at hs
      exact Role.noConfusion hs
    · by_cases here : t = 1
      · subst t
        have hs : raw ⟨1,q⟩ = .N := by assumption
        rw [rc1] at hs
        exact Role.noConfusion hs
      · have h := gap 1 (by omega) (by decide)
        change raw ⟨1,q⟩ = .empty at h
        rw [rc1] at h
        exact Role.noConfusion h
  · exact Or.inl rfl
  · exact Or.inr rfl
  · have pin : raw ⟨2,q⟩ = .P := by simpa [raw, Grid.raw] using h
    have hit := rules.2.1 3 (by decide) q rc3 2 (by decide) pin 1 (by decide)
    change raw ⟨1,q⟩ = .P at hit
    rw [rc1] at hit
    exact Role.noConfusion hit

/-- A cut cannot create a new forbidden window from an admissible input. -/
theorem forbiddenWindow6_cut_input (x : Skeleton sixFour) (good : A x) (side : Side) (l m r : Fin 6)
    (bad : ForbiddenWindow6 (cut spatial x side) l m r) : ForbiddenWindow6 x l m r := by
  let raw := cutRaw x side
  let w := settled raw
  have eq : cut spatial x side = w := cutRaw_settles x side
  have lKeep : side.keeps l = true := by
    cases h : side.keeps l
    · exact (bad.leftGround (cut_spatial_confined x side 0 l h)).elim
    · rfl
  have mKeep : side.keeps m = true := by
    cases h : side.keeps m
    · exact Role.noConfusion (bad.middleLow.symm.trans (cut_spatial_confined x side 1 m h))
    · rfl
  rw [eq] at bad
  let orig := Grid.raw Role.empty x
  have origRead (z : Nat) (q : Fin 6) (h : z < 4) : orig ⟨z,q⟩ = x ⟨z,h⟩ q := by simp [orig, Grid.raw, h]
  have keepRead (z : Fin 4) (q : Fin 6) (role : w z q ≠ .empty) (read : w z q = raw ⟨z.val,q⟩) :
      x z q = w z q := by
    have live : raw ⟨z.val,q⟩ ≠ .empty := read ▸ role
    have same : raw ⟨z.val,q⟩ = orig ⟨z.val,q⟩ := cutRaw_agrees x side _ live
    exact ((origRead z.val q z.isLt).symm.trans same.symm).trans read.symm
  have rightRead (z : Fin 4) : w z r = raw ⟨z.val,r⟩ := readAt raw z r (sixFour_full_column_origins raw r bad.rightFull z)
  have rEq (z : Fin 4) : x z r = w z r := keepRead z r (bad.rightFull z) (rightRead z)
  obtain ⟨leftZero,leftOne⟩ := forbiddenWindow6_left_low_origins raw l m r bad
  have lowLeft : w 1 l ≠ .empty := by rcases bad.leftLow with h | h <;> rw [h] <;> decide
  have l0Eq := keepRead 0 l bad.leftGround leftZero
  have l1Eq := keepRead 1 l lowLeft leftOne
  have liveMidTop : w 3 m ≠ .empty := by
    rcases bad.obstruction with ⟨h,_⟩ | ⟨h,_⟩ <;> rw [h] <;> decide
  have midTop := topRead raw m liveMidTop
  have m3Eq := keepRead 3 m liveMidTop midTop
  have m1Eq := keepRead 1 m (by rw [bad.middleLow]; decide)
    (readAt raw 1 m (forbiddenWindow6_middle_origin raw l m r bad))
  have keepL2 (crys : w 2 l = .C) : x 2 l = .C ∧ raw ⟨2,l⟩ ≠ .empty := by
    have read := readAt raw 2 l (fixedPair raw (crystalFixed raw 2 l crys))
    have nonempty : w 2 l ≠ .empty := by rw [crys]; decide
    exact ⟨(keepRead 2 l nonempty read).trans crys, read ▸ nonempty⟩
  have fixedMTop : (⟨3,m⟩ : Site 6) ∈ fixedIn raw := by
    have rRole : raw ⟨3,r⟩ = .N ∨ raw ⟨3,r⟩ = .C := rightRead 3 ▸ bad.rightTop
    have mRole : raw ⟨3,m⟩ = .N ∨ raw ⟨3,m⟩ = .C := midTop ▸ (bad.obstruction.elim
      (fun h => Or.inr h.1) (fun h => Or.inl h.1))
    have edge : connected raw ⟨3,m⟩ ⟨3,r⟩ = true := by
      rcases rRole with rr | rr <;> rcases mRole with mm | mm <;>
        simp [connected, rr, mm, (bad.flanks r).mpr (Or.inr rfl)]
    exact connectFixed raw (fullFixed raw r bad.rightFull 3)
      ((occupied_iff _ _ _).mpr ⟨by change 3 < 4; decide, midTop ▸ liveMidTop⟩) edge
  have m0 : x 0 m = .empty := by
    have no0 := blankGround raw m bad.middleGround
    by_cases blank : x 0 m = .empty
    · exact blank
    · have live : orig ⟨0,m⟩ ≠ .empty := by rw [origRead 0 _ (by decide)]; exact blank
      have stays : raw ⟨0,m⟩ = orig ⟨0,m⟩ := by
        apply cutRaw_of_surviving_neighbors x side _ mKeep live
        intro p _ bond
        obtain ⟨c,loc⟩ := fusedShape orig ⟨0,m⟩ p bond
        rcases loc with ⟨col,high | low⟩ | ⟨row,near⟩
        · have self : p = ⟨1,m⟩ := by cases p; simp_all
          rw [self] at c
          have normal := (origRead 1 m (by decide)).trans (m1Eq.trans bad.middleLow)
          exact Role.noConfusion (normal.symm.trans c)
        · change p.z + 1 = 0 at low; omega
        · rcases (bad.flanks p.q).mp near with branch | branch
          · have self : p = ⟨0,l⟩ := by cases p; simp_all
            exact self.symm ▸ (show raw ⟨0,l⟩ ≠ .empty from leftZero ▸ bad.leftGround)
          · have self : p = ⟨0,r⟩ := by cases p; simp_all
            exact self.symm ▸ (show raw ⟨0,r⟩ ≠ .empty from rightRead 0 ▸ bad.rightFull 0)
      exact (live (stays.symm.trans no0)).elim
  have leftLowCrystalKeeps2 (l1 : w 1 l = .C) (l2 : x 2 l = .C) : raw ⟨2,l⟩ ≠ .empty := by
    have h1 : orig ⟨1,l⟩ = .C := (origRead 1 l (by decide)).trans (l1Eq.trans l1)
    have h2 : orig ⟨2,l⟩ = .C := (origRead 2 l (by decide)).trans l2
    have bond : fused orig ⟨2,l⟩ ⟨1,l⟩ = true := by simp [fused, connected, h1, h2]
    have stays := cutRaw_of_fused_survivor x side ⟨2,l⟩ ⟨1,l⟩ (by change 1 < 4; decide) lKeep bond (show raw ⟨1,l⟩ ≠ .empty from leftOne ▸ lowLeft)
    change raw ⟨2,l⟩ = orig ⟨2,l⟩ at stays
    rw [stays, h2]; decide
  have m2 : x 2 m = .empty := by
    have no2 := cutRaw_middleGap raw l m r bad
    by_cases blank : x 2 m = .empty
    · exact blank
    · have live : orig ⟨2,m⟩ ≠ .empty := by rw [origRead 2 _ (by decide)]; exact blank
      have stays : raw ⟨2,m⟩ = orig ⟨2,m⟩ := by
        rcases bad.obstruction with ⟨top,_⟩ | ⟨top,_,leftCrystal,_⟩
        · by_cases c : x 2 m = .C
          · have hi : orig ⟨3,m⟩ = .C := (origRead 3 m (by decide)).trans (m3Eq.trans top)
            have lo : orig ⟨2,m⟩ = .C := (origRead 2 m (by decide)).trans c
            exact cutRaw_of_fused_survivor x side ⟨2,m⟩ ⟨3,m⟩ (by change 3 < 4; decide) mKeep
              (show fused orig ⟨2,m⟩ ⟨3,m⟩ = true from by simp [fused, connected, hi, lo]) (show raw ⟨3,m⟩ ≠ .empty from midTop ▸ liveMidTop)
          · exact cutRaw_noncrystal x side ⟨2,m⟩ mKeep (show orig ⟨2,m⟩ ≠ .C from (origRead 2 m (by decide)).symm ▸ c)
        · apply cutRaw_of_surviving_neighbors x side _ mKeep live
          intro p _ bond
          obtain ⟨c,loc⟩ := fusedShape orig ⟨2,m⟩ p bond
          rcases loc with ⟨col,high | low⟩ | ⟨row,near⟩
          · have self : p = ⟨3,m⟩ := by cases p; simp_all
            rw [self] at c
            have normal := (origRead 3 m (by decide)).trans (m3Eq.trans top)
            exact Role.noConfusion (normal.symm.trans c)
          · have self : p = ⟨1,m⟩ := by
              have h : p.z = 1 := by change p.z + 1 = 2 at low; omega
              cases p; simp_all
            rw [self] at c
            have normal := (origRead 1 m (by decide)).trans (m1Eq.trans bad.middleLow)
            exact Role.noConfusion (normal.symm.trans c)
          · rcases (bad.flanks p.q).mp near with branch | branch
            · have self : p = ⟨2,l⟩ := by cases p; simp_all
              rw [self] at c ⊢
              rcases leftCrystal with l1 | l2
              · exact leftLowCrystalKeeps2 l1 ((origRead 2 l (by decide)).symm.trans c)
              · exact (keepL2 l2).2
            · have self : p = ⟨2,r⟩ := by cases p; simp_all
              exact self.symm ▸ (show raw ⟨2,r⟩ ≠ .empty from rightRead 2 ▸ bad.rightFull 2)
      exact (live (stays.symm.trans no2)).elim
  have left2notN (notNormal : w 2 l ≠ .N) : x 2 l ≠ .N := by
    intro n
    have input : orig ⟨2,l⟩ = .N := (origRead 2 l (by decide)).trans n
    have rawN : raw ⟨2,l⟩ = .N := (cutRaw_noncrystal x side ⟨2,l⟩ lKeep (show orig ⟨2,l⟩ ≠ .C from by rw [input]; decide)).trans input
    have fixed := stationary_cell_above raw 4 1 l (leftLowFixed raw l m r bad)
      ((occupied_iff _ _ _).mpr ⟨by change 2 < 4; decide, by rw [rawN]; decide⟩)
    exact notNormal ((readAt raw 2 l (fixedPair raw fixed)).trans rawN)
  have left3notNP (v : x 3 l = .N ∨ x 3 l = .C) (stays : raw ⟨3,l⟩ = orig ⟨3,l⟩) : False := by
    have readL : raw ⟨3,l⟩ = .N ∨ raw ⟨3,l⟩ = .C := by rw [stays, origRead 3 _ (by decide)]; exact v
    have readM : raw ⟨3,m⟩ = .N ∨ raw ⟨3,m⟩ = .C := midTop ▸ (bad.obstruction.elim
      (fun h => Or.inr h.1) (fun h => Or.inl h.1))
    have edge : connected raw ⟨3,l⟩ ⟨3,m⟩ = true := by
      rw [connected_symmetric]
      rcases readL with ll | ll <;> rcases readM with mm | mm <;>
        simp [connected, ll, mm, (bad.flanks l).mpr (Or.inl rfl)]
    have live : raw ⟨3,l⟩ ≠ .empty := by rcases readL with h | h <;> rw [h] <;> decide
    have f := connectFixed raw fixedMTop ((occupied_iff _ _ _).mpr ⟨by change 3 < 4; decide,live⟩) edge
    have read := readAt raw 3 l (fixedPair raw f)
    rcases bad.leftTop with h | h
    · exact live (read.symm.trans h)
    · rcases readL with g | g <;> exact Role.noConfusion (g.symm.trans (read.symm.trans h))
  have l3 : x 3 l = .empty ∨ x 3 l = .P := by
    cases h : x 3 l
    · exact Or.inl rfl
    · have role : orig ⟨3,l⟩ = .N := (origRead 3 l (by decide)).trans h
      exact (left3notNP (Or.inl h) (cutRaw_noncrystal x side ⟨3,l⟩ lKeep (show orig ⟨3,l⟩ ≠ .C from by rw [role]; decide))).elim
    · have role : orig ⟨3,l⟩ = .C := (origRead 3 l (by decide)).trans h
      rcases bad.obstruction with ⟨top,_⟩ | ⟨_,_,lower,notNormal⟩
      · have mRole : orig ⟨3,m⟩ = .C := (origRead 3 m (by decide)).trans (m3Eq.trans top)
        have bond : fused orig ⟨3,l⟩ ⟨3,m⟩ = true := by
          rw [fused_symmetric]
          simp [fused, connected, mRole, role, (bad.flanks l).mpr (Or.inl rfl)]
        exact (left3notNP (Or.inr h) (cutRaw_of_fused_survivor x side ⟨3,l⟩ ⟨3,m⟩
          (by change 3 < 4; decide) lKeep bond (show raw ⟨3,m⟩ ≠ .empty from midTop ▸ liveMidTop))).elim
      · have belowC : x 2 l = .C ∧ raw ⟨2,l⟩ ≠ .empty := by
          rcases lower with one | two
          · have roles := lowStopBeforeCrystal x good l (l1Eq.trans one) h
            have c := roles.resolve_left (left2notN notNormal)
            exact ⟨c,leftLowCrystalKeeps2 one c⟩
          · exact keepL2 two
        have twoRole : orig ⟨2,l⟩ = .C := (origRead 2 l (by decide)).trans belowC.1
        have bond : fused orig ⟨3,l⟩ ⟨2,l⟩ = true := by simp [fused, connected, role, twoRole]
        exact (left3notNP (Or.inr h) (cutRaw_of_fused_survivor x side ⟨3,l⟩ ⟨2,l⟩
          (by change 2 < 4; decide) lKeep bond belowC.2)).elim
    · exact Or.inr rfl
  refine ⟨bad.flanks,m0,m1Eq.trans bad.middleLow,m2,l0Eq ▸ bad.leftGround,l1Eq ▸ bad.leftLow,l3,
    fun z => rEq z ▸ bad.rightFull z,(rEq 1).trans bad.rightPin,rEq 3 ▸ bad.rightTop,?_⟩
  have crystalLeft : w 1 l = .C ∨ w 2 l = .C → x 1 l = .C ∨ x 2 l = .C :=
    fun h => h.imp (l1Eq.trans ·) (fun c => (keepL2 c).1)
  rcases bad.obstruction with ⟨top,one | two | r2⟩ | ⟨top,rt,left,notNormal⟩
  · exact Or.inl ⟨m3Eq.trans top,Or.inl (l1Eq.trans one)⟩
  · exact Or.inl ⟨m3Eq.trans top,Or.inr (Or.inl (keepL2 two).1)⟩
  · exact Or.inl ⟨m3Eq.trans top,Or.inr (Or.inr (rEq 2 ▸ r2))⟩
  · exact Or.inr ⟨m3Eq.trans top,(rEq 3).trans rt,crystalLeft left,left2notN notNormal⟩

private theorem sameWindow (x y : Skeleton sixFour) (l m r : Fin 6)
    (left : ∀ z, y z l = x z l) (middle : ∀ z, y z m = x z m) (right : ∀ z, y z r = x z r)
    (bad : ForbiddenWindow6 x l m r) : ForbiddenWindow6 y l m r := by
  refine ⟨bad.flanks, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [middle]; exact bad.middleGround
  · rw [middle]; exact bad.middleLow
  · rw [middle]; exact bad.middleGap
  · rw [left]; exact bad.leftGround
  · simp only [left]; exact bad.leftLow
  · simp only [left]; exact bad.leftTop
  · intro z; rw [right]; exact bad.rightFull z
  · rw [right]; exact bad.rightPin
  · simp only [right]; exact bad.rightTop
  · simp only [left,middle,right]; exact bad.obstruction

private theorem forbiddenWindow6_gather_in_half (x y : Skeleton sixFour) (side : Side) (l m r : Fin 6)
    (ctrl : K y) (confined : ∀ z q, side.keeps q = false → y z q = .empty)
    (copy : ∀ z q, side.keeps q = true → y z q = x z q) (midKept : side.keeps m = true)
    (bad : ForbiddenWindow6 x l m r) : ForbiddenWindow6 y l m r := by
  let raw := Grid.raw Role.empty y
  have atOne : y 1 m = .N := (copy 1 m midKept).trans bad.middleLow
  have atZero : y 0 m = .empty := (copy 0 m midKept).trans bad.middleGround
  have leftKept : side.keeps l = true := by
    cases omitted : side.keeps l
    · have leftBlank := confined 1 l omitted
      have neighbors (q : Fin 6) (near : ringAdjacent m q = true) : raw ⟨1,q⟩ = .empty ∨ raw ⟨1,q⟩ = .P := by
        rcases (bad.flanks q).mp near with h | h
        · rw [h]; exact Or.inl (by simp [raw, Grid.raw, leftBlank])
        · rw [h]
          cases keep : side.keeps r
          · exact Or.inl (by simp [raw, Grid.raw, confined 1 r keep])
          · exact Or.inr (by simp [raw, Grid.raw, copy 1 r keep, bad.rightPin])
      exact (noIsolatedSupport y ctrl ⟨1,m⟩ (by change 1 < 4; decide) (by change 0 < 1; decide)
        (by simp [Grid.raw, atOne]) (by simp [Grid.raw, atOne])
        (noNeighborStep raw m 1 (by simp [raw, Grid.raw, atOne]) neighbors) (by simp [Grid.raw, atZero])).elim
    · rfl
  have rightKept : side.keeps r = true := by
    cases omitted : side.keeps r
    · have leftTop : y 3 l = .empty ∨ y 3 l = .P := by rw [copy 3 l leftKept]; exact bad.leftTop
      have middleGap := (copy 2 m midKept).trans bad.middleGap
      have atThree : y 3 m = .N ∨ y 3 m = .C := by
        rw [copy 3 m midKept]
        exact bad.obstruction.elim (fun h => Or.inr h.1) (fun h => Or.inl h.1)
      have live : y 3 m ≠ .empty := by rcases atThree with h | h <;> rw [h] <;> decide
      have noPin : y 3 m ≠ .P := by rcases atThree with h | h <;> rw [h] <;> decide
      exact (noIsolatedSupport y ctrl ⟨3,m⟩ (by change 3 < 4; decide) (by change 0 < 3; decide)
        (by simpa [Grid.raw] using live) (by simpa [Grid.raw] using noPin)
        (topEdgeFree y l m r bad.flanks leftTop middleGap (confined 3 r omitted))
        (by simp [Grid.raw, middleGap])).elim
    · rfl
  exact sameWindow x y l m r (fun z => copy z l leftKept) (fun z => copy z m midKept) (fun z => copy z r rightKept) bad

private theorem sameSideOfCuts (x y : Skeleton sixFour) (goodX : A x) (goodY : A y) (l m r : Fin 6)
    (bad : ForbiddenWindow6 (mergeHalves (cut spatial x .front) (cut spatial y .back)) l m r) :
    ForbiddenWindow6 x l m r ∨ ForbiddenWindow6 y l m r := by
  let outer := mergeHalves (cut spatial x .front) (cut spatial y .back)
  have backKept (q : Fin 6) : Side.back.keeps q = !Side.front.keeps q := by
    exact (by decide : ∀ q : Fin 6, Side.back.keeps q = !Side.front.keeps q) q
  cases hm : Side.front.keeps m
  · have hmBack : Side.back.keeps m = true := by rw [backKept, hm]; rfl
    apply Or.inr
    apply forbiddenWindow6_cut_input y goodY .back l m r
    apply forbiddenWindow6_gather_in_half outer (cut spatial y .back) .back l m r
      (sixFour_cut_K y goodY .back) (cut_spatial_confined y .back) _ hmBack bad
    intro z q kept
    have dropped : Side.front.keeps q = false := by
      rw [backKept] at kept
      cases e : Side.front.keeps q
      · rfl
      · simp [e] at kept
    simp [outer, mergeHalves, dropped]
  · apply Or.inl
    apply forbiddenWindow6_cut_input x goodX .front l m r
    apply forbiddenWindow6_gather_in_half outer (cut spatial x .front) .front l m r
      (sixFour_cut_K x goodX .front) (cut_spatial_confined x .front) _ hm bad
    intro z q kept
    simp [outer, mergeHalves, kept]

/-- An exchange can inherit a forbidden window only from one of its inputs. -/
theorem forbiddenWindow6_swap_input (x y : Skeleton sixFour) (goodX : A x) (goodY : A y)
    (side : Side) (l m r : Fin 6) (bad : ForbiddenWindow6 (swap spatial x y side) l m r) :
    ForbiddenWindow6 x l m r ∨ ForbiddenWindow6 y l m r := by
  cases side with
  | front => exact sameSideOfCuts x y goodX goodY l m r bad
  | back => exact (sameSideOfCuts y x goodY goodX l m r bad).symm

private theorem forbiddenWindow6_rotate_input (x : Skeleton sixFour) (turns : Nat) (l m r : Fin 6)
    (bad : ForbiddenWindow6 (rotate x turns) l m r) :
    ForbiddenWindow6 x (unturnCol (c := sixFour) l turns) (unturnCol (c := sixFour) m turns)
      (unturnCol (c := sixFour) r turns) := by
  let back (q : Fin 6) := unturnCol (c := sixFour) q turns
  have eq (z : Fin 4) (q : Fin 6) : rotate x turns z q = x z (back q) := rfl
  refine ⟨?_, (eq 0 m) ▸ bad.middleGround, (eq 1 m) ▸ bad.middleLow, (eq 2 m) ▸ bad.middleGap,
    (eq 0 l) ▸ bad.leftGround, ?_, ?_, fun z => (eq z r) ▸ bad.rightFull z, (eq 1 r) ▸ bad.rightPin, ?_, ?_⟩
  · intro q
    let p := turnCol (c := sixFour) q turns
    have toQ : back p = q := unturn_turn (c := sixFour) q turns
    have rel := rotate_adjacency (c := sixFour) (back m) q turns
    change ringAdjacent (turnCol (unturnCol (c := sixFour) m turns) turns) p = ringAdjacent (back m) q at rel
    rw [turn_unturn] at rel
    rw [← rel, bad.flanks p]
    constructor
    · intro h
      exact h.imp (fun e => toQ.symm.trans (congrArg back e)) (fun e => toQ.symm.trans (congrArg back e))
    · intro h
      have lift (a : Fin 6) (e : q = back a) : p = a := by
        have f := congrArg (fun b => turnCol (c := sixFour) b turns) e
        change p = turnCol (unturnCol (c := sixFour) a turns) turns at f
        simpa only [turn_unturn] using f
      exact h.imp (lift l) (lift r)
  · simpa only [eq] using bad.leftLow
  · simpa only [eq] using bad.leftTop
  · simpa only [eq] using bad.rightTop
  · simpa only [eq] using bad.obstruction

/-- The manufacturing tree excludes both forbidden windows at every orientation. -/
theorem spatialMake_avoids_forbiddenWindow6 (x : Skeleton sixFour) (made : SpatialMake x) :
    ∀ l m r, ¬ ForbiddenWindow6 x l m r := by
  induction made with
  | @base x feed =>
    exact fun l m r => forbiddenWindow6_no_base x l m r feed
  | @unary x op before _ ih =>
    intro l m r bad
    cases op with
    | rotate turns => exact ih _ _ _ (forbiddenWindow6_rotate_input x turns l m r bad)
    | cut side => exact ih l m r (forbiddenWindow6_cut_input x (spatialMake_implies_A _ before) side l m r bad)
    | pin => exact forbiddenWindow6_no_pin x l m r bad
    | crystallize color => exact forbiddenWindow6_no_crystallize x color l m r bad
    | paint _ => exact ih l m r bad
  | @binary a b op beforeA beforeB _ ihA ihB =>
    intro l m r bad
    cases op with
    | stack => exact ihA l m r (forbiddenWindow6_stack_lower a b (six_four_closure_K _ beforeA) l m r bad)
    | swap side =>
      exact (forbiddenWindow6_swap_input a b (spatialMake_implies_A _ beforeA) (spatialMake_implies_A _ beforeB)
        side l m r bad).elim (ihA l m r) (ihB l m r)

/-- Neither forbidden form of a standard three-column half can be manufactured. -/
theorem sixFourForbidden_not_spatialMake (x : Skeleton sixFour) (_half : StandardHalf6 x)
    (test : sixFourForbidden x = true) : ¬ SpatialMake x := by
  intro made
  exact spatialMake_avoids_forbiddenWindow6 x made 0 1 2 (forbiddenWindow6_of_test x test)

/-- Theory III, Theorem 2.1 for spatial six-quadrant, four-layer halves. -/
theorem six_four_half_spatialMake_iff (x : Skeleton sixFour) (half : StandardHalf6 x) :
    SpatialMake x ↔ acceptsHalf6 x = true :=
  six_four_half_spatialMake_iff_of_forbidden sixFourForbidden_not_spatialMake x half

/-- The same half test decides manufacturing for every choice of labels. -/
theorem six_four_half_make_iff (x : Shape sixFour) (half : StandardHalf6 (erase x)) :
    Make x ↔ acceptsHalf6 (erase x) = true :=
  (make_iff_spatialMake x).trans (six_four_half_spatialMake_iff (erase x) half)

def decidableSpatialMake_six_four_half (x : Skeleton sixFour) (half : StandardHalf6 x) : Decidable (SpatialMake x) :=
  decidable_of_iff (acceptsHalf6 x = true) (six_four_half_spatialMake_iff x half).symm

def decidableMake_six_four_half (x : Shape sixFour) (half : StandardHalf6 (erase x)) : Decidable (Make x) :=
  decidable_of_iff (acceptsHalf6 (erase x) = true) (six_four_half_make_iff x half).symm

end TMAM
