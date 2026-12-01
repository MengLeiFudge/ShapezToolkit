import TMAM.HalfFourFive

namespace TMAM

abbrev FourConfig (H : Nat) (positive : 0 < H) : Config := ⟨4, H, by decide, positive⟩

def prefixGrid (T : Skeleton c) (cut : Fin c.n → Nat) : Skeleton c := fun z q =>
  if z.val < cut q then T z q else .empty

/-- One plus the highest crystal layer in this column, or zero. -/
def crystalCut (T : Skeleton c) (q : Fin c.n) : Nat :=
  ((List.finRange c.H).map (fun z => if T z q == .C then z.val + 1 else 0)).foldr max 0

private theorem foldr_max_le (xs : List Nat) (n : Nat) : xs.foldr max 0 ≤ n ↔ ∀ m ∈ xs, m ≤ n := by
  induction xs with
  | nil => simp
  | cons head tail ih => simp [Nat.max_le, ih]

theorem crystalCut_le_iff (T : Skeleton c) (q : Fin c.n) (cut : Nat) :
    crystalCut T q ≤ cut ↔ ∀ z, T z q = .C → z.val < cut := by
  unfold crystalCut
  rw [foldr_max_le]
  simp only [List.forall_mem_map, List.mem_finRange, true_implies]
  constructor
  · intro bound z material
    exact Nat.lt_of_succ_le (by simpa [material] using bound z)
  · intro keeps z
    by_cases eq : T z q = .C
    · simpa [eq] using Nat.succ_le_of_lt (keeps z eq)
    · simp [eq]

theorem prefixGrid_columnPrefix (T : Skeleton c) (cut : Fin c.n → Nat)
    (bounded : ∀ q, cut q ≤ c.H) (keeps : ∀ q, crystalCut T q ≤ cut q) :
    ColumnPrefix (prefixGrid T cut) T :=
  fun q => ⟨cut q, bounded q, fun _ => rfl, (crystalCut_le_iff T q (cut q)).mp (keeps q)⟩

theorem columnPrefix_exists_cut {D T : Skeleton c} (pref : ColumnPrefix D T) :
    ∃ cut : Fin c.n → Nat, (∀ q, cut q ≤ c.H) ∧ (∀ q, crystalCut T q ≤ cut q) ∧ D = prefixGrid T cut := by
  let cut := fun q => Classical.choose (pref q)
  have facts := fun q => Classical.choose_spec (pref q)
  exact ⟨cut, fun q => (facts q).1, fun q => (crystalCut_le_iff T q _).mpr (facts q).2.2,
    funext fun z => funext fun q => (facts q).2.1 z⟩

private theorem truncate_preserves_A {D T : Skeleton c} (accepted : A T)
    (pref : ∀ q, ∃ cut : Nat, ∀ z : Fin c.H, D z q = if z.val < cut then T z q else .empty) : A D := by
  obtain ⟨pins, groundPrefix, lowerStop, bridge⟩ := (admissible_iff_column_rules T).mp accepted
  let d := Grid.raw Role.empty D
  let t := Grid.raw Role.empty T
  have reads (q : Fin c.n) (z : Nat) (inside : z < c.H) (present : d ⟨z, q⟩ ≠ .empty) :
      ∀ y ≤ z, d ⟨y, q⟩ = t ⟨y, q⟩ := by
    obtain ⟨cut, cells⟩ := pref q
    have within : z < cut := by
      apply Classical.byContradiction
      intro past
      apply present
      simpa [d, Grid.raw, inside] using (cells ⟨z, inside⟩).trans (ite_eq_right past)
    intro y hy
    have clipped : y < c.H := by omega
    have kept : y < cut := by omega
    simpa [d, t, Grid.raw, clipped, kept] using cells ⟨y, clipped⟩
  have pinReads (q : Fin c.n) (z : Nat) (bound : z < c.H) (pin : d ⟨z, q⟩ = .P) :=
    reads q z bound (by simp [pin])
  have crystalReads (q : Fin c.n) (z : Nat) (bound : z < c.H) (crystal : d ⟨z, q⟩ = .C) :=
    reads q z bound (by simp [crystal])
  apply (admissible_iff_column_rules D).mpr
  refine ⟨(supportedPins_iff _ _).mpr ?_, ?_, ?_, ?_⟩
  · intro z _ q pin above
    have eq := pinReads q (z + 1) above pin
    change d ⟨z, q⟩ ≠ .empty
    rw [eq z (by omega)]
    exact (supportedPins_iff _ _).mp pins z (by omega) q ((eq _ (by omega)).symm.trans pin) above
  · intro z hz q crystal y hy pin k hk
    have eq := crystalReads q z hz crystal
    change d ⟨k, q⟩ = .P
    rw [eq k (by omega)]
    exact groundPrefix z hz q ((eq z (by omega)).symm.trans crystal) y hy ((eq y (by omega)).symm.trans pin) k hk
  · intro z hz q crystal pos vacant
    have eq := crystalReads q z hz crystal
    obtain ⟨a, below, support, clear⟩ := lowerStop z hz q ((eq z (by omega)).symm.trans crystal) pos
      ((eq (z - 1) (by omega)).symm.trans vacant)
    exact ⟨a, below, (eq a (by omega)).trans support, fun s hs sz => (eq s (by omega)).trans (clear s hs sz)⟩
  · intro q l u lu bound low high ⟨k, lk, ku, gap⟩
    have eq := crystalReads q u bound high
    obtain ⟨near, a, b, la, ab, bu, na, nb⟩ := bridge q l u lu bound ((eq l (by omega)).symm.trans low)
      ((eq u (by omega)).symm.trans high) ⟨k, lk, ku, (eq k (by omega)).symm.trans gap⟩
    exact ⟨by change d ⟨l + 1, q⟩ ≠ .empty; rwa [eq (l + 1) (by omega)], a, b, la, ab, bu, (eq a (by omega)).trans na, (eq b (by omega)).trans nb⟩

theorem columnPrefix_preserves_A {D T : Skeleton c} (accepted : A T) (pref : ColumnPrefix D T) : A D :=
  truncate_preserves_A accepted (fun q => by
    obtain ⟨cut, _, cells, _⟩ := pref q
    exact ⟨cut, cells⟩)

def halfMask (D : Skeleton c) (side : Side) : Skeleton c := fun z q =>
  if side.keeps q then D z q else .empty

def ZeroPinSplitFeasible (T : Skeleton (FourConfig H positive)) (start : Nat) (cut : Fin 4 → Nat) : Prop :=
  let D := prefixGrid T cut
  (∀ q, cut q ≤ H) ∧ NonemptyGrid spatial D ∧ ColumnPrefix D T ∧ AppendableDelta D T ∧
    Stable (halfMask (rotate D start) .front) ∧ Stable (halfMask (rotate D start) .back)

/-- A finite check of every cell of two spatial grids. -/
def sameGrid (a b : Skeleton c) : Bool :=
  (List.finRange c.H).all fun z => (List.finRange c.n).all fun q => a z q == b z q

theorem sameGrid_iff (a b : Skeleton c) : sameGrid a b = true ↔ a = b := by
  simp [sameGrid, List.all_eq_true, funext_iff]

def hasCell (x : Skeleton c) (role : Role) : Bool :=
  (List.finRange c.H).any fun z => (List.finRange c.n).any fun q => x z q == role

theorem hasCell_iff (x : Skeleton c) (role : Role) : hasCell x role = true ↔ ∃ z q, x z q = role := by
  simp [hasCell, List.any_eq_true]

def hasMaterial (x : Skeleton c) : Bool :=
  (List.finRange c.H).any fun z => (List.finRange c.n).any fun q => x z q != .empty

theorem hasMaterial_iff (x : Skeleton c) : hasMaterial x = true ↔ NonemptyGrid spatial x := by
  simp [hasMaterial, List.any_eq_true, NonemptyGrid, spatial]

/-- Check the support of every new single-layer block. -/
def additionsSupported (D T : Skeleton c) : Bool :=
  (adhesionGroups (deltaRaw D T) c.H).all fun g => g.any fun p =>
    p.z == 0 || Grid.raw .empty T {p with z := p.z - 1} != .empty

theorem additionsSupported_iff {D T : Skeleton c} (pref : ColumnPrefix D T) :
    additionsSupported D T = true ↔ AppendableDelta D T := by
  simp [additionsSupported, AppendableDelta, pref, columnPrefix_delta_crystal_free pref, List.all_eq_true,
    List.any_eq_true, Bool.or_eq_true]

/-- Enumerate the four independent cut heights. -/
def cutVectors (H : Nat) : List (Fin 4 → Nat) :=
  (List.range (H + 1)).flatMap fun a => (List.range (H + 1)).flatMap fun b =>
    (List.range (H + 1)).flatMap fun d => (List.range (H + 1)).map fun e =>
      fun q => match q.val with | 0 => a | 1 => b | 2 => d | _ => e

theorem mem_cutVectors_iff (cut : Fin 4 → Nat) : cut ∈ cutVectors H ↔ ∀ q, cut q ≤ H := by
  have columns : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide +kernel
  constructor
  · intro mem q
    obtain ⟨a, ha, b, hb, d, hd, e, he, rfl⟩ : ∃ a ∈ List.range (H+1), ∃ b ∈ List.range (H+1),
        ∃ d ∈ List.range (H+1), ∃ e ∈ List.range (H+1),
          (fun q : Fin 4 => match q.val with | 0 => a | 1 => b | 2 => d | _ => e) = cut := by
      simpa only [cutVectors, List.mem_flatMap, List.mem_map] using mem
    simp only [List.mem_range] at ha hb hd he
    rcases columns q with rfl | rfl | rfl | rfl
    · exact Nat.le_of_lt_succ ha
    · exact Nat.le_of_lt_succ hb
    · exact Nat.le_of_lt_succ hd
    · exact Nat.le_of_lt_succ he
  · intro bound
    simp only [cutVectors, List.mem_flatMap, List.mem_map, List.mem_range]
    refine ⟨cut 0, by have := bound 0; omega, cut 1, by have := bound 1; omega,
      cut 2, by have := bound 2; omega, cut 3, by have := bound 3; omega, funext ?_⟩
    intro q
    rcases columns q with rfl | rfl | rfl | rfl <;> rfl

private theorem mask_outside (x : Skeleton c) (side : Side) (z : Fin c.H) (q : Fin c.n)
    (off : side.keeps q = false) : halfMask x side z q = .empty := by simp [halfMask, off]

private theorem mask_confined (x : Skeleton c) (side : Side)
    (confined : ∀ z q, side.keeps q = false → x z q = .empty) : halfMask x side = x := by
  funext z q
  cases keep : side.keeps q <;> simp [halfMask, keep, confined z q]

private theorem mask_preserves_A (x : Skeleton c) (side : Side) (accepted : A x) : A (halfMask x side) := by
  apply truncate_preserves_A accepted
  intro q
  cases keep : side.keeps q
  · exact ⟨0, fun z => by simp [halfMask, keep]⟩
  · exact ⟨c.H, fun z => by simp [halfMask, keep, z.isLt]⟩

private theorem rotate_preserves_A (x : Skeleton c) (k : Nat) (accepted : A x) : A (rotate x k) :=
  fun q => accepted (unturnCol q k)

private theorem rotate_has_material (x : Skeleton c) (k : Nat) (live : NonemptyGrid spatial x) :
    NonemptyGrid spatial (rotate x k) := by
  obtain ⟨z, q, material⟩ := live
  refine ⟨z, turnCol q k, ?_⟩
  change spatial.role (x z (unturnCol (turnCol q k) k)) ≠ .empty
  rwa [unturn_turn]

private theorem rotate_makes (x : Skeleton c) (k : Nat) (made : SpatialMake x) : SpatialMake (rotate x k) :=
  .unary (.rotate k) made (rotate_has_material x k (made_nonempty made))

private theorem rotate_addition (x : Skeleton c) (a b : Nat) : rotate (rotate x a) b = rotate x (a + b) := by
  funext z q
  change x z (unturnCol (unturnCol q b) a) = x z (unturnCol q (a+b))
  congr 1
  apply turnCol_injective (a + b)
  rw [turnCol_add, turn_unturn, turn_unturn, turn_unturn]

private theorem rotate_mod_width (x : Skeleton c) (k : Nat) : rotate x (k % c.n) = rotate x k := by
  funext z q
  unfold rotate
  congr 1
  apply Fin.ext
  change (q.val + c.n - (k % c.n) % c.n) % c.n = (q.val + c.n - k % c.n) % c.n
  simp

private theorem mask_swap (a b : Skeleton (FourConfig H positive)) :
    halfMask (swap spatial a b .front) .front = cut spatial a .front ∧
    halfMask (swap spatial a b .front) .back = cut spatial b .back := by
  have opposite : ∀ q : Fin 4, Side.front.keeps q = !Side.back.keeps q := by decide +kernel
  constructor
  · funext z q
    cases keep : Side.front.keeps q with
    | true => simp [halfMask, swap, mergeHalves, keep]
    | false => rw [mask_outside _ _ _ _ keep]; exact (cut_spatial_confined a .front z q keep).symm
  · funext z q
    change (if Side.back.keeps q then (if Side.front.keeps q then cut spatial a .front z q
      else cut spatial b .back z q) else .empty) = cut spatial b .back z q
    rw [opposite q]
    cases keep : Side.back.keeps q with
    | true => rfl
    | false => exact (cut_spatial_confined b .back z q keep).symm

private theorem empty_stable (c : Config) : Stable (fun _ _ => .empty : Skeleton c) := by
  apply grounded_stable
  apply solid_columns_grounded
  intro z q _ live
  exact False.elim (live rfl)

private theorem tight_mask_stable (x : Skeleton c) (tight : TailNormal.Tight x) (side : Side) :
    Stable (halfMask x side) := by
  apply grounded_stable
  apply solid_columns_grounded
  intro z q above live
  cases keep : side.keeps q with
  | false => exact False.elim (live (mask_outside x side z q keep))
  | true =>
    obtain ⟨cut, _, cells⟩ := tight.2 q
    have below : z.val < cut := by
      by_cases bound : z.val < cut
      · exact bound
      · exact False.elim (live (by simp [halfMask, keep, (cells z).2 (by omega)]))
    have lower : z.val - 1 < cut := by omega
    rcases (cells ⟨z.val - 1, by omega⟩).1 lower with normal | crystal
    · simp [halfMask, keep, normal]
    · simp [halfMask, keep, crystal]

private theorem stable_rotate (x : Skeleton c) (k : Nat) (stable : Stable x) : Stable (rotate x k) := by
  have eq := collapse_rotate (Grid.raw .empty x) (Grid.raw .empty (rotate x k)) c.H k (by
    intro p
    simp only [Grid.raw]
    split
    · rename_i inside
      change x ⟨p.z, inside⟩ (unturnCol (turnCol p.q k) k) = _
      rw [unturn_turn]
    · rfl)
  change rotate (spatialF x) k = spatialF (rotate x k) at eq
  rw [stable] at eq
  exact eq.symm

private def oppositeSide : Side → Side
  | .front => .back
  | .back => .front

private theorem rotate_mask_two (x : Skeleton (FourConfig H positive)) (side : Side) :
    rotate (halfMask x side) 2 = halfMask (rotate x 2) (oppositeSide side) := by
  have opposite : ∀ q : Fin 4, side.keeps (unturnCol (c := FourConfig 1 (by decide)) q 2) = (oppositeSide side).keeps q := by
    cases side <;> decide +kernel
  funext z q
  exact congrArg (fun keep => if keep then rotate x 2 z q else .empty) (opposite q)

private theorem stable_split_small (x : Skeleton (FourConfig H positive)) (start : Nat)
    (first : Stable (halfMask (rotate x start) .front))
    (second : Stable (halfMask (rotate x start) .back)) :
    ∃ k ∈ [0, 1], Stable (halfMask (rotate x k) .front) ∧ Stable (halfMask (rotate x k) .back) := by
  let k := start % 4
  have reduced : rotate x k = rotate x start := rotate_mod_width x start
  have bounded : k < 4 := Nat.mod_lt _ (by decide)
  by_cases small : k < 2
  · exact ⟨k, by simp; omega, by rwa [reduced], by rwa [reduced]⟩
  · have eq : (k + 2) % 4 = k - 2 := by omega
    have turns : rotate (rotate x k) 2 = rotate x (k - 2) := by
      rw [rotate_addition, ← rotate_mod_width x (k + 2)]
      exact congrArg (rotate x) eq
    have f : Stable (rotate (halfMask (rotate x k) .front) 2) := stable_rotate _ _ (by rwa [reduced])
    have b : Stable (rotate (halfMask (rotate x k) .back) 2) := stable_rotate _ _ (by rwa [reduced])
    rw [rotate_mask_two, turns] at f b
    exact ⟨k - 2, by simp; omega, b, f⟩

private theorem root_has_stable_split (x : Skeleton (FourConfig H positive)) (root : RootFamily x)
    (crystal : ∃ z q, x z q = .C) :
    ∃ k ∈ [0, 1], Stable (halfMask (rotate x k) .front) ∧ Stable (halfMask (rotate x k) .back) := by
  rcases root with base | tight | ⟨k, half, made⟩ | ⟨a, b, k, _, _, _, _, eq⟩
  · obtain ⟨z, q, material⟩ := crystal
    rcases base.2 z q with empty | normal
    · exact False.elim (Role.noConfusion (material.symm.trans empty))
    · exact False.elim (Role.noConfusion (material.symm.trans normal.2))
  · have zero : rotate x 0 = x := by
      funext z q
      unfold rotate
      congr 1
      apply Fin.ext
      simp [Nat.mod_eq_of_lt q.isLt]
    exact ⟨0, by simp, by rw [zero]; exact tight_mask_stable x tight .front,
      by rw [zero]; exact tight_mask_stable x tight .back⟩
  · have front : ∀ q : Fin 4, Side.front.keeps q = false → 2 ≤ q.val := by decide +kernel
    have back : ∀ q : Fin 4, Side.back.keeps q = true → 2 ≤ q.val := by decide +kernel
    apply stable_split_small x k
    · rw [mask_confined _ _ (fun z q off => half.2 z q (front q off))]
      exact controllable_stable _ (controllable_rotate x k (four_closure_K rfl x made))
    · have blank : halfMask (rotate x k) .back = fun _ _ => .empty := by
        funext z q
        cases keep : Side.back.keeps q
        · exact mask_outside _ _ _ _ keep
        · simp [halfMask, keep, half.2 z q (back q keep)]
      rw [blank]
      exact empty_stable _
  · let b' := rotate b 2
    have aligned : rotate x (4 - k % 4) = swap spatial a b' .front := by
      rw [eq]
      exact rotate_cancel _ k
    apply stable_split_small x (4 - k % 4)
    · rw [aligned, (mask_swap a b').1]
      exact controllable_stable _ (four_cut_K a rfl .front)
    · rw [aligned, (mask_swap a b').2]
      exact controllable_stable _ (four_cut_K b' rfl .back)

private theorem cut_eq_if_confined_stable (x : Skeleton c) (side : Side) (stable : Stable x)
    (confined : ∀ z q, side.keeps q = false → x z q = .empty) : cut spatial x side = x := by
  let raw := Grid.raw Role.empty x
  let masked : Raw c.n Role := fun p => if side.keeps p.q then raw p else .empty
  have keep : masked = raw := by
    funext p
    by_cases within : p.z < c.H
    · cases hit : side.keeps p.q
      · simp [masked, hit, raw, Grid.raw, within, confined _ _ hit]
      · simp [masked, hit]
    · simp [masked, raw, Grid.raw, within]
  have intact : removeBroken raw (fusionGroups raw c.H) = raw := by
    funext p
    unfold removeBroken
    split
    · rename_i deleted
      obtain ⟨g, hg, _⟩ := List.any_eq_true.mp deleted
      obtain ⟨member, hit⟩ := List.mem_filter.mp hg
      obtain ⟨s, hs, vacant⟩ := List.any_eq_true.mp hit
      simp [fusionGroups_sites_crystal raw c.H member hs] at vacant
    · rfl
  calc
    cut spatial x side = collapse c .empty id (removeBroken masked (fusionGroups raw c.H)) c.H :=
      collapse_spatial_prepared c masked c.H (fusionGroups raw c.H)
    _ = spatialF x := by change collapse c .empty id _ c.H = collapse c .empty id raw c.H; rw [keep, intact]
    _ = x := stable

theorem four_confined_stable_K (x : Skeleton (FourConfig H positive)) (side : Side) (stable : Stable x)
    (confined : ∀ z q, side.keeps q = false → x z q = .empty) : K x := by
  rw [← cut_eq_if_confined_stable x side stable confined]
  exact four_cut_K x rfl side

private theorem make_front_mask (x : Skeleton (FourConfig H positive)) (le5 : H ≤ 5) (accepted : A x)
    (stable : Stable (halfMask x .front)) (live : NonemptyGrid spatial (halfMask x .front)) :
    SpatialMake (halfMask x .front) := by
  apply (four_half_make_iff_le5 rfl le5 _ ⟨live, ?_⟩).mpr ⟨stable, mask_preserves_A x .front accepted⟩
  intro z q off
  exact mask_outside x .front z q (by simp [Side.keeps, Nat.not_lt.mpr off])

private theorem make_back_mask (x : Skeleton (FourConfig H positive)) (le5 : H ≤ 5) (accepted : A x)
    (stable : Stable (halfMask x .back)) (live : NonemptyGrid spatial (halfMask x .back)) :
    SpatialMake (halfMask x .back) := by
  have rotated := stable_rotate _ 2 stable
  have loaded := rotate_has_material _ 2 live
  rw [rotate_mask_two] at rotated loaded
  have made := make_front_mask (rotate x 2) le5 (rotate_preserves_A x 2 accepted) rotated loaded
  have move := rotate_makes _ 2 made
  change SpatialMake (rotate (halfMask (rotate x 2) .front) 2) at move
  have eq : rotate (halfMask (rotate x 2) .front) 2 = halfMask x .back := by
    rw [rotate_mask_two]
    exact congrArg (fun y => halfMask y .back) (rotate_cancel x 2)
  rwa [eq] at move

private theorem root_of_stable_split (x : Skeleton (FourConfig H positive)) (le5 : H ≤ 5) (k : Nat)
    (accepted : A x) (live : NonemptyGrid spatial x)
    (front : Stable (halfMask (rotate x k) .front)) (back : Stable (halfMask (rotate x k) .back)) :
    RootFamily x ∧ SpatialMake x := by
  let aligned := rotate x k
  let a := halfMask aligned .front
  let b := halfMask aligned .back
  have complement : ∀ q : Fin 4, Side.front.keeps q = !Side.back.keeps q := by decide +kernel
  have recover : swap spatial a b .front = aligned := by
    change mergeHalves (cut spatial a .front) (cut spatial b .back) = aligned
    rw [cut_eq_if_confined_stable a .front front (mask_outside aligned .front),
      cut_eq_if_confined_stable b .back back (mask_outside aligned .back)]
    funext z q
    unfold mergeHalves
    change (if Side.front.keeps q then halfMask aligned .front z q else halfMask aligned .back z q) = _
    rw [complement q]
    cases side : Side.back.keeps q <;> simp [halfMask, side, complement q]
  have rotatedGood := rotate_preserves_A x k accepted
  have cancel : rotate aligned (4 - k % 4) = x := rotate_cancel x k
  have alignedLive := rotate_has_material x k live
  have vacant (s : Skeleton (FourConfig H positive)) (dead : ¬ NonemptyGrid spatial s) :
      ∀ z q, s z q = .empty := fun z q => Classical.byContradiction (fun ne => dead ⟨z,q,ne⟩)
  by_cases liveA : NonemptyGrid spatial a
  · have madeA := make_front_mask aligned le5 rotatedGood front liveA
    by_cases liveB : NonemptyGrid spatial b
    · have madeB := make_back_mask aligned le5 rotatedGood back liveB
      have joinLive : NonemptyGrid spatial (swap spatial a b .front) := recover.symm ▸ alignedLive
      have joinMade : SpatialMake (swap spatial a b .front) := .binary (.swap .front) madeA madeB joinLive
      have made := rotate_makes _ (4 - k % 4) joinMade
      rw [recover, cancel] at made
      have backFront : rotate b 2 = halfMask (rotate aligned 2) .front := rotate_mask_two _ .back
      have twice : rotate (rotate b 2) 2 = b := rotate_cancel b 2
      have standard (y : Skeleton (FourConfig H positive)) (loaded : NonemptyGrid spatial (halfMask y .front)) :
          StandardHalf (halfMask y .front) := ⟨loaded, fun z q off =>
            mask_outside y .front z q (by simp [Side.keeps, Nat.not_lt.mpr off])⟩
      have bHalf : StandardHalf (rotate b 2) := by
        rw [backFront]
        exact standard _ (backFront ▸ rotate_has_material b 2 liveB)
      refine ⟨Or.inr (Or.inr (Or.inr ⟨a, rotate b 2, 4 - k % 4, standard _ liveA, bHalf,
        madeA, rotate_makes b 2 madeB, ?_⟩)), made⟩
      rw [twice, recover, cancel]
    · have same : a = aligned := by
        funext z q
        change halfMask aligned .front z q = aligned z q
        cases keep : Side.front.keeps q
        · have other : Side.back.keeps q = true := by simpa [keep] using complement q
          simpa [b, halfMask, keep, other] using (vacant b liveB z q).symm
        · simp [halfMask, keep]
      have made := rotate_makes a (4 - k % 4) madeA
      rw [same, cancel] at made
      refine ⟨Or.inr (Or.inr (Or.inl ⟨k, ⟨alignedLive, ?_⟩, made⟩)), made⟩
      intro z q off
      change aligned z q = .empty
      rw [← same]
      exact mask_outside aligned .front z q (by simp [Side.keeps, Nat.not_lt.mpr off])
  · have same : b = aligned := by
      funext z q
      change halfMask aligned .back z q = aligned z q
      cases keep : Side.back.keeps q
      · have other : Side.front.keeps q = true := by simp [complement q, keep]
        simpa [a, halfMask, keep, other] using (vacant a liveA z q).symm
      · simp [halfMask, keep]
    have liveB : NonemptyGrid spatial b := by rw [same]; exact alignedLive
    have madeB := make_back_mask aligned le5 rotatedGood back liveB
    have made := rotate_makes b (4 - k % 4) madeB
    rw [same, cancel] at made
    have canonical : rotate x (k + 2) = halfMask (rotate aligned 2) .front := by
      rw [← rotate_addition]
      exact (congrArg (fun y => rotate y 2) same.symm).trans (rotate_mask_two aligned .back)
    refine ⟨Or.inr (Or.inr (Or.inl ⟨k + 2, ⟨rotate_has_material x _ live, ?_⟩, made⟩)), made⟩
    intro z q off
    rw [canonical]
    exact mask_outside _ .front z q (by simp [Side.keeps, Nat.not_lt.mpr off])

theorem zeroPin_iff_splitFeasible_le5 (T : Skeleton (FourConfig H positive)) (le5 : H ≤ 5)
    (accepted : A T) (crystal : ∃ z q, T z q = .C) :
    (∃ r, RootFamily r ∧ SpatialMake r ∧ TailForm r T 0) ↔
      ∃ start ∈ [0, 1], ∃ cut, ZeroPinSplitFeasible T start cut := by
  constructor
  · rintro ⟨r, root, made, tail⟩
    cases tail with
    | zero chain =>
      have pref := stackAppend_columnPrefix (four_closure_K rfl r made) chain
      have append := (stackAppend_iff_appendable r T (four_closure_K rfl r made)).mp chain
      obtain ⟨z,q,cell⟩ := crystal
      obtain ⟨h, _, reads, keeps⟩ := pref q
      have present : r z q = .C := by rw [reads z, ite_eq_left (keeps z cell), cell]
      obtain ⟨start, mode, f, b⟩ := root_has_stable_split r root ⟨z,q,present⟩
      obtain ⟨cut, bound, _, same⟩ := columnPrefix_exists_cut pref
      rw [same] at pref append f b made
      exact ⟨start, mode, cut, bound, made_nonempty made, pref, append, f, b⟩
  · rintro ⟨k, _, cut, _, live, pref, append, f, b⟩
    obtain ⟨root, made⟩ := root_of_stable_split (prefixGrid T cut) le5 k (columnPrefix_preserves_A accepted pref) live f b
    exact ⟨_, root, made, .zero ((stackAppend_iff_appendable _ _ (four_closure_K rfl _ made)).mpr append)⟩

def checkSplit (T : Skeleton (FourConfig H positive)) (start : Nat) (cut : Fin 4 → Nat) : Bool :=
  let D := prefixGrid T cut
  let aligned := rotate D start
  let f := halfMask aligned .front
  let b := halfMask aligned .back
  (List.finRange 4).all (fun q => crystalCut T q ≤ cut q) &&
    hasMaterial D && additionsSupported D T && sameGrid (spatialF f) f && sameGrid (spatialF b) b

theorem checkSplit_iff (T : Skeleton (FourConfig H positive)) (start : Nat) (cut : Fin 4 → Nat)
    (bounded : ∀ q, cut q ≤ H) : checkSplit T start cut = true ↔ ZeroPinSplitFeasible T start cut := by
  constructor
  · intro checked
    simp only [checkSplit, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      decide_eq_true_eq, sameGrid_iff, hasMaterial_iff] at checked
    obtain ⟨⟨⟨⟨keeps, live⟩, supported⟩, f⟩, b⟩ := checked
    have pref := prefixGrid_columnPrefix T cut bounded keeps
    exact ⟨bounded, live, pref, (additionsSupported_iff pref).mp supported, f, b⟩
  · rintro ⟨_, live, pref, append, f, b⟩
    have keeps (q : Fin 4) : crystalCut T q ≤ cut q := (crystalCut_le_iff T q _).mpr (by
      intro z cell
      obtain ⟨t, _, same, kept⟩ := pref q
      have retained := same z
      rw [ite_eq_left (kept z cell), cell] at retained
      apply Classical.byContradiction
      intro off
      have vacant : prefixGrid T cut z q = .empty := ite_eq_right off
      exact Role.noConfusion (vacant.symm.trans retained))
    simp only [checkSplit, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      decide_eq_true_eq, sameGrid_iff, hasMaterial_iff]
    exact ⟨⟨⟨⟨keeps, live⟩, (additionsSupported_iff pref).mpr append⟩, f⟩, b⟩

/-- A delta block without a target floor must already occur in every feasible extension. -/
theorem unanchored_delta_forced {T D E : Skeleton c}
    (retained : ∀ p, Grid.raw .empty D p ≠ .empty → Grid.raw .empty E p ≠ .empty)
    (feasible : AppendableDelta E T) {g : Group c.n}
    (block : g ∈ adhesionGroups (deltaRaw D T) c.H)
    (unsupported : ∀ p ∈ g, ¬ (p.z = 0 ∨ Grid.raw .empty T {p with z := p.z - 1} ≠ .empty))
    {p : Site c.n} (member : p ∈ g) : Grid.raw .empty E p ≠ .empty := by
  let a := deltaRaw D T
  let b := deltaRaw E T
  have inclusion (v : Site c.n) (bounded : v ∈ occupied b c.H) : a v = b v := by
    obtain ⟨_, live⟩ := (occupied_iff b c.H v).mp bounded
    have e : Grid.raw .empty E v = .empty := by
      apply Classical.byContradiction
      intro nonempty
      exact live (ite_eq_right nonempty)
    have d : Grid.raw .empty D v = .empty := by
      apply Classical.byContradiction
      intro nonempty
      exact retained v nonempty e
    simp [a, b, deltaRaw, e, d]
  have domain (v : Site c.n) (mem : v ∈ occupied b c.H) : v ∈ occupied a c.H := by
    obtain ⟨bound, live⟩ := (occupied_iff _ _ _).mp mem
    exact (occupied_iff _ _ _).mpr ⟨bound, by rw [inclusion v mem]; exact live⟩
  intro missing
  obtain ⟨bound, live⟩ := (occupied_iff a c.H p).mp (adhesionGroups_occupied _ _ block member)
  have target : Grid.raw .empty T p ≠ .empty := by
    intro vacant
    exact live (by simp [a, deltaRaw, vacant])
  have present : p ∈ occupied b c.H := (occupied_iff _ _ _).mpr ⟨bound, by simp [b, deltaRaw, missing, target]⟩
  obtain ⟨h, hg, hp⟩ := adhesionGroups_cover b c.H present
  obtain ⟨v, hv, support⟩ := feasible.2.2 h hg
  have path := adhesionGroups_connectedIn b c.H hg hv hp
  have lifted : ConnectedIn (occupied a c.H) (connected a) v p :=
    reaches_map (occupied b c.H) (occupied a c.H) (connected b) (connected a)
      (fun u => decide (u = p)) (fun u => decide (u = p)) id domain
      (fun u hu w hw edge => by simpa only [id, connected, inclusion u hu, inclusion w hw] using edge)
      (fun u hu seed => Reaches.seed (domain u hu) seed) path
  exact unsupported v (adhesionGroups_closed a c.H block member lifted) support

private def unsupportedAdditions (D T : Skeleton c) : List (Site c.n) :=
  ((adhesionGroups (deltaRaw D T) c.H).filter fun g =>
    !(g.any fun p => p.z == 0 || Grid.raw .empty T {p with z := p.z - 1} != .empty)).flatten

/-- Include the whole prefix through each newly forced site. -/
def raiseUnsupported (T : Skeleton c) (current : Fin c.n → Nat) (q : Fin c.n) : Nat :=
  max (current q) ((((unsupportedAdditions (prefixGrid T current) T).filter (·.q == q)).map
    (fun p => p.z + 1)).foldr max 0)

theorem raiseUnsupported_le_feasible (T : Skeleton c) (current next : Fin c.n → Nat)
    (monotone : ∀ q, current q ≤ next q) (feasible : AppendableDelta (prefixGrid T next) T) :
    ∀ q, raiseUnsupported T current q ≤ next q := by
  let D := prefixGrid T current
  let E := prefixGrid T next
  have inclusion (p : Site c.n) (present : Grid.raw .empty D p ≠ .empty) : Grid.raw .empty E p ≠ .empty := by
    by_cases localBound : p.z < c.H
    · have below : p.z < current p.q := by
        apply Classical.byContradiction
        intro past
        exact present (by simp [D, prefixGrid, Grid.raw, localBound, past])
      have retained := Nat.lt_of_lt_of_le below (monotone p.q)
      simpa [D, E, prefixGrid, Grid.raw, localBound, below, retained] using present
    · exact False.elim (present (by simp [Grid.raw, localBound]))
  intro q
  apply Nat.max_le.mpr ⟨monotone q, (foldr_max_le _ _).mpr ?_⟩
  intro z member
  obtain ⟨p, selected, rfl⟩ := List.mem_map.mp member
  obtain ⟨forced, atColumn⟩ := List.mem_filter.mp selected
  obtain ⟨g, hs, hp⟩ := List.mem_flatten.mp forced
  obtain ⟨group, lacks⟩ := List.mem_filter.mp hs
  have unsupported (s : Site c.n) (hs : s ∈ g) :
      ¬ (s.z = 0 ∨ Grid.raw .empty T {s with z := s.z - 1} ≠ .empty) := by
    intro anchor
    have hit : g.any (fun v => v.z == 0 || Grid.raw .empty T {v with z := v.z - 1} != .empty) = true :=
      List.any_eq_true.mpr ⟨s, hs, by rcases anchor with low | support <;> simp [*]⟩
    simp [hit] at lacks
  have present := unanchored_delta_forced inclusion feasible group unsupported hp
  have below : p.z < next p.q := by
    apply Classical.byContradiction
    intro past
    by_cases localBound : p.z < c.H
    · exact present (by simp [E, prefixGrid, Grid.raw, localBound, past])
    · exact present (by simp [Grid.raw, localBound])
  exact (beq_iff_eq.mp atColumn) ▸ Nat.succ_le_of_lt below

/-- Exact finite search over the two cuts, using forced delta blocks as a lower bound. -/
def scanZeroPin (T : Skeleton (FourConfig H positive)) : Bool :=
  let lower := raiseUnsupported T (crystalCut T)
  let candidates := (cutVectors H).filter fun cut => (List.finRange 4).all (fun q => lower q ≤ cut q)
  [0, 1].any fun start => candidates.any (checkSplit T start)

theorem scanZeroPin_iff (T : Skeleton (FourConfig H positive)) :
    scanZeroPin T = true ↔ ∃ start ∈ [0, 1], ∃ cut, ZeroPinSplitFeasible T start cut := by
  simp only [scanZeroPin, List.any_eq_true, List.mem_filter]
  constructor
  · rintro ⟨start, mem, cut, ⟨bound, _⟩, feasible⟩
    exact ⟨start, mem, cut, (checkSplit_iff _ _ _ ((mem_cutVectors_iff cut).mp bound)).mp feasible⟩
  · rintro ⟨start, mem, cut, feasible⟩
    have verified := (checkSplit_iff _ _ _ feasible.1).mpr feasible
    have checks := verified
    simp only [checkSplit, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      decide_eq_true_eq] at checks
    have keeps := checks.1.1.1.1
    have lower := raiseUnsupported_le_feasible T (crystalCut T) cut keeps feasible.2.2.2.1
    exact ⟨start, mem, cut, ⟨(mem_cutVectors_iff cut).mpr feasible.1,
      List.all_eq_true.mpr (fun q _ => decide_eq_true (lower q))⟩, verified⟩

private def maskedPrefix (T : Skeleton (FourConfig H positive)) (side : Side) (cut : Fin 4 → Nat) :=
  halfMask (prefixGrid T cut) side

private def clipHalf (T : Skeleton (FourConfig H positive)) (side : Side) (cut : Fin 4 → Nat) : Raw 4 Role :=
  Grid.raw .empty (maskedPrefix T side cut)

private theorem clip_reads (T : Skeleton (FourConfig H positive)) (side : Side) (cut : Fin 4 → Nat)
    (p : Site 4) : clipHalf T side cut p =
      if side.keeps p.q = true ∧ p.z < cut p.q then Grid.raw .empty T p else .empty := by
  have height : (FourConfig H positive).H = H := rfl
  by_cases within : p.z < H
  · have bound : p.z < (FourConfig H positive).H := within
    by_cases inHalf : side.keeps p.q = true <;> by_cases below : p.z < cut p.q <;>
      simp [clipHalf, maskedPrefix, halfMask, prefixGrid, Grid.raw, bound, inHalf, below]
  · have bound : ¬ p.z < (FourConfig H positive).H := within
    simp [clipHalf, Grid.raw, bound]

private theorem clip_occupied {T : Skeleton (FourConfig H positive)} {side : Side} {cut : Fin 4 → Nat}
    {p : Site 4} (live : p ∈ occupied (clipHalf T side cut) H) :
    side.keeps p.q = true ∧ p.z < cut p.q ∧ clipHalf T side cut p = Grid.raw .empty T p := by
  have hit := ((occupied_iff _ _ _).mp live).2
  rw [clip_reads] at hit
  split at hit
  · rename_i inside
    exact ⟨inside.1, inside.2, by rw [clip_reads, ite_eq_left inside]⟩
  · contradiction

private theorem clip_extends {T : Skeleton (FourConfig H positive)} {side : Side} {cut next : Fin 4 → Nat}
    (le : ∀ q, cut q ≤ next q) {p : Site 4} (live : p ∈ occupied (clipHalf T side cut) H) :
    p ∈ occupied (clipHalf T side next) H ∧ clipHalf T side next p = clipHalf T side cut p := by
  obtain ⟨keep, under, old⟩ := clip_occupied live
  obtain ⟨inside, nonempty⟩ := (occupied_iff _ _ _).mp live
  have reads : clipHalf T side next p = clipHalf T side cut p := by
    rw [old, clip_reads, ite_eq_left ⟨keep, Nat.lt_of_lt_of_le under (le _)⟩]
  exact ⟨(occupied_iff _ _ _).mpr ⟨inside, reads.symm ▸ nonempty⟩, reads⟩

private theorem clip_lower_agrees {T : Skeleton (FourConfig H positive)} {side : Side} {cut next : Fin 4 → Nat}
    (le : ∀ q, cut q ≤ next q) {a b : Site 4} (live : a ∈ occupied (clipHalf T side cut) H)
    (col : b.q = a.q) (below : b.z ≤ a.z) : clipHalf T side next b = clipHalf T side cut b := by
  obtain ⟨keep, under, _⟩ := clip_occupied live
  have kept : side.keeps b.q = true := col ▸ keep
  have lower : b.z < cut b.q := col ▸ Nat.lt_of_le_of_lt below under
  calc
    clipHalf T side next b = Grid.raw .empty T b := by
      rw [clip_reads, ite_eq_left ⟨kept, Nat.lt_of_lt_of_le lower (le b.q)⟩]
    _ = clipHalf T side cut b := by rw [clip_reads, ite_eq_left ⟨kept, lower⟩]

private def otherColumn (q : Fin 4) : Fin 4 :=
  match q.val with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2

private theorem otherColumn_ne : ∀ q : Fin 4, otherColumn q ≠ q := by decide +kernel
private theorem otherColumn_other : ∀ q : Fin 4, otherColumn (otherColumn q) = q := by decide +kernel
private theorem sameHalf_other (side : Side) : ∀ a b : Fin 4,
    side.keeps a = true → side.keeps b = true → a ≠ b → b = otherColumn a := by
  cases side <;> decide +kernel

private theorem bond_from_normal {raw : Raw 4 Role} {a b : Site 4}
    (normal : raw a = .N) (bond : connected raw a b = true) :
    a.z = b.z ∧ a.q ≠ b.q ∧ raw b ≠ .P := by
  simp [connected, normal, Bool.and_eq_true] at bond
  obtain ⟨⟨⟨_, noPin⟩, row⟩, adj⟩ := bond
  refine ⟨row, ?_, noPin⟩
  intro eq
  have noSelf : ∀ q : Fin 4, ringAdjacent q q = false := by decide +kernel
  rw [eq, noSelf] at adj
  contradiction

private theorem new_bond_normal {T : Skeleton (FourConfig H positive)} {side : Side} {cut next : Fin 4 → Nat}
    (crystals : ∀ q, crystalCut T q ≤ cut q) {a b : Site 4}
    (live : a ∈ occupied (clipHalf T side next) H) (missing : a ∉ occupied (clipHalf T side cut) H)
    (edge : connected (clipHalf T side next) a b = true) :
    clipHalf T side next a = .N ∧ cut a.q ≤ a.z := by
  obtain ⟨keep, _, reads⟩ := clip_occupied live
  obtain ⟨inside, nonempty⟩ := (occupied_iff _ _ _).mp live
  have outside : cut a.q ≤ a.z := by
    apply Nat.le_of_not_gt
    intro under
    apply missing
    exact (occupied_iff _ _ _).mpr ⟨inside, by rw [clip_reads, ite_eq_left ⟨keep, under⟩, ← reads]; exact nonempty⟩
  refine ⟨?_, outside⟩
  cases eq : clipHalf T side next a with
  | empty => exact False.elim (nonempty eq)
  | N => rfl
  | P => simp [connected, eq] at edge
  | C =>
    have cap : a.z < (FourConfig H positive).H := inside
    have crystal : T ⟨a.z, cap⟩ a.q = .C := by
      simpa only [Grid.raw, dite_eq_left cap] using reads.symm.trans eq
    have below := (crystalCut_le_iff _ _ _).mp (crystals a.q) ⟨a.z, cap⟩ crystal
    exact False.elim (Nat.not_lt_of_ge outside below)

private def hasGroupSupport (groups : List (Group 4)) (g : Group 4) : Bool :=
  touchesGround g || groups.any (fun h => g != h && supports g h)

private theorem groupSupport_iff (groups : List (Group 4)) (g : Group 4) :
    hasGroupSupport groups g = true ↔ touchesGround g = true ∨ ∃ h ∈ groups, g ≠ h ∧ supports g h = true := by
  simp [hasGroupSupport, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true]

private theorem stable_confined_group_support (x : Skeleton (FourConfig H positive)) (side : Side)
    (stable : Stable x) (confined : ∀ z q, side.keeps q = false → x z q = .empty) :
    ∀ g ∈ adhesionGroups (Grid.raw .empty x) H, hasGroupSupport (adhesionGroups (Grid.raw .empty x) H) g = true := by
  let raw := Grid.raw Role.empty x
  let groups := adhesionGroups raw H
  let seed := fun g => touchesGround g || touchesPin raw g
  have k := four_confined_stable_K x side stable confined
  obtain ⟨pins, complete⟩ := Bool.and_eq_true_iff.mp k
  change ((supportReach groups seed).length == groups.length) = true at complete
  have links : supportReach groups seed = groups := (reach_sublist groups supportEdge seed).eq_of_length
    (by simpa [supportReach] using complete)
  intro g hg
  apply (groupSupport_iff _ _).mpr
  have reachable : g ∈ supportReach groups seed := by rwa [links]
  have path := (reach_iff groups supportEdge seed g).mp reachable
  cases path with
  | step _ edge tail => exact Or.inr ⟨_, reaches_domain tail, by simpa [supportEdge] using edge⟩
  | seed _ accepted =>
    rcases Bool.or_eq_true_iff.mp accepted with ground | hasPin
    · exact Or.inl ground
    · obtain ⟨p, hp, isPin⟩ := List.any_eq_true.mp hasPin
      have pRole : raw p = .P := by simpa using isPin
      by_cases ground : p.z = 0
      · exact Or.inl (List.any_eq_true.mpr ⟨p, hp, by simp [ground]⟩)
      let v : Site 4 := {p with z := p.z - 1}
      have present := adhesionGroups_occupied raw H hg hp
      have blocked : raw v ≠ .empty := by
        have below := List.all_eq_true.mp pins _ present
        change (raw p != .P || p.z == 0 || raw v != .empty) = true at below
        simpa [pRole, ground] using below
      have inSites := (occupied_iff raw H p).mp present |>.1
      have inHeight : v.z < H := by dsimp [v]; omega
      obtain ⟨h, hh, hv⟩ := adhesionGroups_cover raw H ((occupied_iff _ _ _).mpr ⟨inHeight, blocked⟩)
      have apart : g ≠ h := by
        intro equal
        have same := pin_connectedIn_eq raw _ pRole (adhesionGroups_connectedIn raw H hg hp (equal.symm ▸ hv))
        have hz := congrArg Site.z same
        dsimp [v] at hz
        omega
      exact Or.inr ⟨h, hh, apart, List.any_eq_true.mpr
        ⟨p, hp, List.any_eq_true.mpr ⟨v, hv, by simp [v]; omega⟩⟩⟩

private def addedLeaf (T : Skeleton (FourConfig H positive)) (side : Side) (cut : Fin 4 → Nat)
    (g : Group 4) (p : Site 4) : Prop :=
  side.keeps p.q = true ∧ p.z < H ∧ cut p.q ≤ p.z ∧ Grid.raw .empty T p = .N ∧
    (⟨p.z, otherColumn p.q⟩ : Site 4) ∈ g ∧ clipHalf T side cut ⟨p.z, otherColumn p.q⟩ ≠ .P

private def lowerSite (p : Site 4) : Site 4 := {p with z := p.z - 1}

private def supportWitness (T : Skeleton (FourConfig H positive)) (side : Side) (cut : Fin 4 → Nat)
    (g : Group 4) (p : Site 4) : Prop :=
  addedLeaf T side cut g p ∧ (p.z = 0 ∨ (Grid.raw .empty T (lowerSite p) ≠ .empty ∧ lowerSite p ∉ g))

/-- An enlarged half-group contains the original group and ordinary leaves attached to it. -/
private theorem extension_leaves {T : Skeleton (FourConfig H positive)} {side : Side} {cut next : Fin 4 → Nat}
    (le : ∀ q, cut q ≤ next q) (crystals : ∀ q, crystalCut T q ≤ cut q)
    {g : Group 4} (group : g ∈ adhesionGroups (clipHalf T side cut) H) {p : Site 4} (hp : p ∈ g)
    {v : Site 4} (path : ConnectedIn (occupied (clipHalf T side next) H) (connected (clipHalf T side next)) v p) :
    v ∈ g ∨ addedLeaf T side cut g v := by
  let old := clipHalf T side cut
  let raw := clipHalf T side next
  unfold ConnectedIn at path
  induction path with
  | seed inside hit =>
    exact Or.inl (of_decide_eq_true hit ▸ hp)
  | @step a b ha bond tail ih =>
    have hb := reaches_domain tail
    rcases ih with member | leaf
    · have oldB := adhesionGroups_occupied old H group member
      have roleB := (clip_extends le oldB).2
      by_cases oldA : a ∈ occupied old H
      · have roleA := (clip_extends le oldA).2
        have original : connected old a b = true := by simpa only [connected, roleA, roleB] using bond
        exact Or.inl (adhesionGroups_closed old H group member (.step oldA original (.seed oldB (by simp))))
      · obtain ⟨normal, missing⟩ := new_bond_normal crystals ha oldA bond
        obtain ⟨row, different, noPin⟩ := bond_from_normal normal bond
        have partner := sameHalf_other side a.q b.q (clip_occupied ha).1 (clip_occupied hb).1 different
        have same : b = ⟨a.z, otherColumn a.q⟩ := by cases b; exact (Site.mk.injEq _ _ _ _).mpr ⟨row.symm, partner⟩
        exact Or.inr ⟨(clip_occupied ha).1, ((occupied_iff _ _ _).mp ha).1, missing,
          (clip_occupied ha).2.2.symm.trans normal, same ▸ member, same ▸ (fun eq => noPin (roleB.trans eq))⟩
    · obtain ⟨_, _, missing, normal, member, _⟩ := leaf
      have bRole : raw b = .N := (clip_occupied hb).2.2.trans normal
      obtain ⟨row, different, _⟩ := bond_from_normal bRole (connected_symmetric raw a b ▸ bond)
      have partner := sameHalf_other side b.q a.q (clip_occupied hb).1 (clip_occupied ha).1 different
      have same : a = ⟨b.z, otherColumn b.q⟩ := by cases a; exact (Site.mk.injEq _ _ _ _).mpr ⟨row.symm, partner⟩
      exact Or.inl (same.symm ▸ member)

private theorem old_group_in_extension {T : Skeleton (FourConfig H positive)} {side : Side} {cut next : Fin 4 → Nat}
    (le : ∀ q, cut q ≤ next q) {g G : Group 4} (oldGroup : g ∈ adhesionGroups (clipHalf T side cut) H)
    (newGroup : G ∈ adhesionGroups (clipHalf T side next) H) {a : Site 4} (oldA : a ∈ g) (newA : a ∈ G) :
    ∀ v ∈ g, v ∈ G := by
  let old := clipHalf T side cut
  let raw := clipHalf T side next
  intro v hv
  have path := adhesionGroups_connectedIn old H oldGroup hv oldA
  have lift : ConnectedIn (occupied raw H) (connected raw) v a :=
    reaches_map (occupied old H) (occupied raw H) (connected old) (connected raw)
      (fun p => decide (p = a)) (fun p => decide (p = a)) id (fun _ h => (clip_extends le h).1)
      (fun p hp q hq edge => by
        change connected raw p q = true
        have a : raw p = old p := (clip_extends le hp).2
        have b : raw q = old q := (clip_extends le hq).2
        simpa only [connected, a, b] using edge)
      (fun _ hm seed => .seed (clip_extends le hm).1 seed) path
  exact adhesionGroups_closed raw H newGroup newA lift

private theorem unsupported_group_witness {T : Skeleton (FourConfig H positive)} {side : Side} {cut next : Fin 4 → Nat}
    (le : ∀ q, cut q ≤ next q) (crystals : ∀ q, crystalCut T q ≤ cut q)
    (stable : Stable (maskedPrefix T side next)) {g : Group 4}
    (group : g ∈ adhesionGroups (clipHalf T side cut) H)
    (lacks : hasGroupSupport (adhesionGroups (clipHalf T side cut) H) g = false) :
    ∃ p, supportWitness T side cut g p ∧ p.z < next p.q := by
  let old := clipHalf T side cut
  let raw := clipHalf T side next
  obtain ⟨a, ha⟩ := adhesionGroup_has_site old H group
  have aLive := (clip_extends le (adhesionGroups_occupied old H group ha)).1
  obtain ⟨G, hG, inG⟩ := adhesionGroups_cover raw H aLive
  have includes := old_group_in_extension le group hG ha inG
  have expansion (p : Site 4) (hp : p ∈ G) : p ∈ g ∨ addedLeaf T side cut g p :=
    extension_leaves le crystals group ha (adhesionGroups_connectedIn raw H hG hp inG)
  have support := stable_confined_group_support (maskedPrefix T side next) side stable
    (mask_outside (prefixGrid T next) side) G hG
  rcases (groupSupport_iff _ _).mp support with ground | ⟨L, hL, distinct, blocks⟩
  · obtain ⟨p, hp, zero⟩ := List.any_eq_true.mp ground
    rcases expansion p hp with oldP | leaf
    · have hit : hasGroupSupport (adhesionGroups old H) g = true :=
        (groupSupport_iff _ _).mpr (Or.inl (List.any_eq_true.mpr ⟨p, oldP, zero⟩))
      exact False.elim (Bool.noConfusion (lacks.symm.trans hit))
    · exact ⟨p, ⟨leaf, Or.inl (beq_iff_eq.mp zero)⟩,
        (clip_occupied (adhesionGroups_occupied raw H hG hp)).2.1⟩
  · obtain ⟨p, hp, blocks⟩ := List.any_eq_true.mp blocks
    obtain ⟨v, hv, edge⟩ := List.any_eq_true.mp blocks
    obtain ⟨col, levels⟩ := Bool.and_eq_true_iff.mp edge
    have same : v = lowerSite p := by
      cases p with
      | mk pz pq =>
        cases v with
        | mk vz vq =>
          have zEq : pz = vz + 1 := beq_iff_eq.mp levels
          change (⟨vz,vq⟩ : Site 4) = ⟨pz-1,pq⟩
          exact (Site.mk.injEq _ _ _ _).mpr ⟨by omega, (beq_iff_eq.mp col).symm⟩
    have lowerLive := adhesionGroups_occupied raw H hL hv
    have outside : v ∉ G := fun shared => distinct (adhesionGroups_eq_of_shared raw H hG hL shared hv)
    rcases expansion p hp with oldP | leaf
    · have pLive := adhesionGroups_occupied old H group oldP
      have beneath : v.z ≤ p.z := by
        have zEq : p.z = v.z + 1 := beq_iff_eq.mp levels
        omega
      have reads := clip_lower_agrees le pLive (beq_iff_eq.mp col).symm beneath
      obtain ⟨bound, nonempty⟩ := (occupied_iff _ _ _).mp lowerLive
      obtain ⟨h, hh, onH⟩ := adhesionGroups_cover old H
        ((occupied_iff old H v).mpr ⟨bound, fun empty => nonempty (reads.trans empty)⟩)
      have apart : g ≠ h := fun eq => outside (includes v (eq.symm ▸ onH))
      have hit : hasGroupSupport (adhesionGroups old H) g = true := (groupSupport_iff _ _).mpr
        (Or.inr ⟨h, hh, apart, List.any_eq_true.mpr ⟨p, oldP, List.any_eq_true.mpr ⟨v, onH, edge⟩⟩⟩)
      exact False.elim (Bool.noConfusion (lacks.symm.trans hit))
    · have clear : Grid.raw .empty T v ≠ .empty := fun eq =>
        ((occupied_iff _ _ _).mp lowerLive).2 ((clip_occupied lowerLive).2.2.trans eq)
      exact ⟨p, ⟨leaf, Or.inr (same ▸ ⟨clear, fun mem => outside (includes v mem)⟩)⟩,
        (clip_occupied (adhesionGroups_occupied raw H hG hp)).2.1⟩

/-- A missing leaf has a lower cutoff than the occupied column it attaches to. -/
private theorem leaves_same_column {T : Skeleton (FourConfig H positive)} {side : Side} {cut : Fin 4 → Nat}
    {g : Group 4} (group : g ∈ adhesionGroups (clipHalf T side cut) H) {a b : Site 4}
    (ha : addedLeaf T side cut g a) (hb : addedLeaf T side cut g b) : a.q = b.q := by
  apply Classical.byContradiction
  intro ne
  have other := sameHalf_other side a.q b.q ha.1 hb.1 ne
  have opposite : otherColumn b.q = a.q := by rw [other, otherColumn_other]
  have earlier (p : Site 4) (hit : addedLeaf T side cut g p) : cut p.q < cut (otherColumn p.q) := by
    have partner := clip_occupied (adhesionGroups_occupied _ _ group hit.2.2.2.2.1)
    exact Nat.lt_of_le_of_lt hit.2.2.1 partner.2.1
  have left := earlier a ha
  have right := earlier b hb
  rw [← other] at left
  rw [opposite] at right
  omega

private def checkSupportWitness (T : Skeleton (FourConfig H positive)) (side : Side) (cut : Fin 4 → Nat)
    (g : Group 4) (p : Site 4) : Bool :=
  side.keeps p.q && p.z < H && cut p.q ≤ p.z && Grid.raw .empty T p == .N &&
    g.contains ⟨p.z, otherColumn p.q⟩ && clipHalf T side cut ⟨p.z, otherColumn p.q⟩ != .P &&
    (p.z == 0 || (Grid.raw .empty T (lowerSite p) != .empty && !g.contains (lowerSite p)))

private theorem checkSupportWitness_iff (T : Skeleton (FourConfig H positive)) (side : Side) (cut : Fin 4 → Nat)
    (g : Group 4) (p : Site 4) : checkSupportWitness T side cut g p = true ↔ supportWitness T side cut g p := by
  simp only [checkSupportWitness, supportWitness, addedLeaf, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq, bne_iff_ne, Bool.not_eq_true', List.contains_iff_mem, Bool.eq_false_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,h⟩
    exact ⟨⟨a,b,c,d,e,f⟩, h.imp_right fun ⟨n, x⟩ => ⟨n, fun mem => x (List.contains_iff_mem.mpr mem)⟩⟩
  · rintro ⟨⟨a,b,c,d,e,f⟩,h⟩
    exact ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,h.imp_right fun ⟨n,x⟩ => ⟨n, fun hit => x (List.contains_iff_mem.mp hit)⟩⟩

private def lowestSite : List (Site 4) → Option (Site 4)
  | [] => none
  | p :: rest =>
    match lowestSite rest with
    | none => some p
    | some q => some (if p.z ≤ q.z then p else q)

private theorem lowestSite_none {xs : List (Site 4)} (eq : lowestSite xs = none) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons p rest => cases tail : lowestSite rest <;> simp [lowestSite, tail] at eq

private theorem lowestSite_some {xs : List (Site 4)} {p : Site 4} (eq : lowestSite xs = some p) :
    p ∈ xs ∧ ∀ q ∈ xs, p.z ≤ q.z := by
  induction xs generalizing p with
  | nil => simp [lowestSite] at eq
  | cons a rest ih =>
    cases found : lowestSite rest with
    | none =>
      have empty := lowestSite_none found
      simp [lowestSite, found] at eq
      subst p
      simp [empty]
    | some b =>
      obtain ⟨member, lowest⟩ := ih found
      simp only [lowestSite, found, Option.some.injEq] at eq
      split at eq
      · rename_i ab
        subst p
        exact ⟨by simp, fun q h => (List.mem_cons.mp h).elim (fun e => e ▸ Nat.le_refl _) (fun h => Nat.le_trans ab (lowest q h))⟩
      · rename_i ba
        subst p
        exact ⟨List.mem_cons_of_mem _ member, fun q h => (List.mem_cons.mp h).elim
          (fun e => e ▸ Nat.le_of_lt (Nat.lt_of_not_ge ba)) (lowest q)⟩

private def supportCandidates (T : Skeleton (FourConfig H positive)) (side : Side) (cut : Fin 4 → Nat) (g : Group 4) :=
  (sites 4 H).filter (checkSupportWitness T side cut g)

private theorem mem_supportCandidates (T : Skeleton (FourConfig H positive)) (side : Side) (cut : Fin 4 → Nat)
    (g : Group 4) (p : Site 4) : p ∈ supportCandidates T side cut g ↔ supportWitness T side cut g p := by
  constructor
  · intro mem
    exact (checkSupportWitness_iff _ _ _ _ _).mp (List.mem_filter.mp mem).2
  · intro hit
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨p.z, List.mem_range.mpr hit.1.2.1,
      List.mem_map.mpr ⟨p.q, List.mem_finRange _, by cases p; rfl⟩⟩, (checkSupportWitness_iff _ _ _ _ _).mpr hit⟩

private def unsupportedGroup (T : Skeleton (FourConfig H positive)) (side : Side) (cut : Fin 4 → Nat) :=
  let groups := adhesionGroups (clipHalf T side cut) H
  groups.find? (fun g => !hasGroupSupport groups g)

private theorem no_unsupportedGroup_stable (T : Skeleton (FourConfig H positive)) (side : Side) (cut : Fin 4 → Nat)
    (found : unsupportedGroup T side cut = none) : Stable (maskedPrefix T side cut) := by
  apply spatialF_eq_when_all_fixed
  let groups := adhesionGroups (clipHalf T side cut) H
  apply stationaryGroups_greatest groups groups (fun _ h => h)
  intro g hg
  apply (groupSupport_iff _ _).mp
  have skip := List.find?_eq_none.mp found g hg
  cases h : hasGroupSupport groups g
  · change ¬ ((!hasGroupSupport groups g) = true) at skip
    simp [h] at skip
  · rfl


/-- Distinguish an impossible extension, a stable half, and a half requiring one more site. -/
private def halfStep (T : Skeleton (FourConfig H positive)) (side : Side) (cut : Fin 4 → Nat) : Option (Option (Site 4)) :=
  match unsupportedGroup T side cut with
  | none => some none
  | some g => (lowestSite (supportCandidates T side cut g)).map some

private theorem halfStep_none_needed (T : Skeleton (FourConfig H positive)) (side : Side) (cut next : Fin 4 → Nat)
    (crystals : ∀ q, crystalCut T q ≤ cut q) (below : ∀ q, cut q ≤ next q)
    (stable : Stable (maskedPrefix T side next)) : halfStep T side cut ≠ none := by
  unfold halfStep
  split
  · simp
  · rename_i g selected
    have lacking := List.find?_some selected
    have hg := List.mem_of_find?_eq_some selected
    have noFloor : hasGroupSupport (adhesionGroups (clipHalf T side cut) H) g = false := by simpa using lacking
    obtain ⟨p, hp, _⟩ := unsupported_group_witness below crystals stable hg noFloor
    have member := (mem_supportCandidates T side cut g p).mpr hp
    intro absent
    have empty : lowestSite (supportCandidates T side cut g) = none := by simpa using absent
    rw [lowestSite_none empty] at member
    simp at member

private theorem halfStep_stationary (T : Skeleton (FourConfig H positive)) (side : Side) (cut : Fin 4 → Nat)
    (done : halfStep T side cut = some none) : Stable (maskedPrefix T side cut) := by
  unfold halfStep at done
  split at done
  · apply no_unsupportedGroup_stable
    assumption
  · rename_i g _
    cases h : lowestSite (supportCandidates T side cut g) <;> simp [h] at done

private theorem halfStep_witness_spec (T : Skeleton (FourConfig H positive)) (side : Side) (cut : Fin 4 → Nat)
    (crystals : ∀ q, crystalCut T q ≤ cut q) (p : Site 4) (grew : halfStep T side cut = some (some p)) :
    cut p.q ≤ p.z ∧ p.z < H ∧ ∀ next, (∀ q, cut q ≤ next q) → Stable (maskedPrefix T side next) → p.z < next p.q := by
  unfold halfStep at grew
  split at grew
  · simp at grew
  · rename_i g selected
    cases h : lowestSite (supportCandidates T side cut g) with
    | none => simp [h] at grew
    | some v =>
      simp only [h, Option.map_some, Option.some.injEq] at grew
      subst v
      obtain ⟨member, least⟩ := lowestSite_some h
      have properties := (mem_supportCandidates T side cut g p).mp member
      refine ⟨properties.1.2.2.1, properties.1.2.1, ?_⟩
      intro next below stable
      have hg := List.mem_of_find?_eq_some selected
      have lacks : hasGroupSupport (adhesionGroups (clipHalf T side cut) H) g = false := by
        simpa using List.find?_some selected
      obtain ⟨q, support, reachable⟩ := unsupported_group_witness below crystals stable hg lacks
      have same := leaves_same_column hg properties.1 support.1
      rw [same]
      exact Nat.lt_of_le_of_lt (least q ((mem_supportCandidates T side cut g q).mpr support)) reachable


private theorem raiseUnsupported_bounded (T : Skeleton c) (cut : Fin c.n → Nat) (bound : ∀ q, cut q ≤ c.H) :
    ∀ q, raiseUnsupported T cut q ≤ c.H := by
  intro q
  apply Nat.max_le.mpr ⟨bound q, (foldr_max_le _ _).mpr ?_⟩
  intro z mem
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
  obtain ⟨g, hg, hp⟩ := List.mem_flatten.mp (List.mem_filter.mp hp).1
  have group := (List.mem_filter.mp hg).1
  exact Nat.succ_le_of_lt ((occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ group hp)).1

private theorem raiseUnsupported_cut_le (T : Skeleton c) (cut : Fin c.n → Nat) : ∀ q, cut q ≤ raiseUnsupported T cut q :=
  fun _ => Nat.le_max_left _ _

private theorem no_raise_additions_supported (T : Skeleton c) (cut : Fin c.n → Nat)
    (unchanged : ∀ q, raiseUnsupported T cut q ≤ cut q) : additionsSupported (prefixGrid T cut) T = true := by
  let D := prefixGrid T cut
  let groups := adhesionGroups (deltaRaw D T) c.H
  let anchor := fun p : Site c.n => p.z == 0 || Grid.raw .empty T {p with z := p.z - 1} != .empty
  apply List.all_eq_true.mpr
  intro g hg
  change g.any anchor = true
  cases hit : g.any anchor
  · obtain ⟨p, hp⟩ := adhesionGroup_has_site _ _ hg
    have live := adhesionGroups_occupied _ _ hg hp
    obtain ⟨inside, material⟩ := (occupied_iff _ _ _).mp live
    have outside : cut p.q ≤ p.z := by
      apply Nat.le_of_not_gt
      intro before
      have equal : Grid.raw .empty D p = Grid.raw .empty T p := by simp [D, Grid.raw, prefixGrid, inside, before]
      apply material
      change (if Grid.raw .empty D p = .empty then Grid.raw .empty T p else .empty) = .empty
      by_cases vacant : Grid.raw .empty D p = .empty <;> simp [vacant, ← equal]
    have listed : p ∈ unsupportedAdditions D T := List.mem_flatten.mpr
      ⟨g, List.mem_filter.mpr ⟨hg, by change (!g.any anchor) = true; simp [hit]⟩, hp⟩
    have included : p.z + 1 ∈ ((unsupportedAdditions D T).filter (·.q == p.q)).map (fun p => p.z + 1) :=
      List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨listed, by simp⟩, rfl⟩
    have upper : p.z + 1 ≤ cut p.q := (foldr_max_le _ _).mp
      (Nat.le_trans (Nat.le_max_right _ _) (unchanged p.q)) _ included
    omega
  · rfl

private def alignCut {H : Nat} {positive : 0 < H} (start : Nat) (cut : Fin 4 → Nat) : Fin 4 → Nat :=
  fun q => cut (unturnCol (c := FourConfig H positive) q start)

private def raiseAt (cut : Fin 4 → Nat) (q : Fin 4) (height : Nat) : Fin 4 → Nat :=
  fun r => if r = q then height else cut r

private def halfStepAligned (T : Skeleton (FourConfig H positive)) (start : Nat) (side : Side) (cut : Fin 4 → Nat) :=
  halfStep (rotate T start) side (alignCut (H := H) (positive := positive) start cut)

private theorem maskedPrefix_aligned (T : Skeleton (FourConfig H positive)) (start : Nat) (side : Side) (cut : Fin 4 → Nat) :
    maskedPrefix (rotate T start) side (alignCut (H := H) (positive := positive) start cut) =
      halfMask (rotate (prefixGrid T cut) start) side := rfl

/-- Apply a forced addition, a lowest missing half-support, or return the fixed cut. -/
def closeStep (T : Skeleton (FourConfig H positive)) (start : Nat) (cut : Fin 4 → Nat) : Option (Fin 4 → Nat) :=
  let raised := raiseUnsupported T cut
  if (List.finRange 4).any (fun q => cut q < raised q) then some raised else
  match halfStepAligned T start .front cut with
  | none => none
  | some (some p) => some (raiseAt cut (unturnCol (c := FourConfig H positive) p.q start) (p.z + 1))
  | some none =>
    match halfStepAligned T start .back cut with
    | none => none
    | some (some p) => some (raiseAt cut (unturnCol (c := FourConfig H positive) p.q start) (p.z + 1))
    | some none => some cut

private def cutWeight (cut : Fin 4 → Nat) : Nat := cut 0 + cut 1 + cut 2 + cut 3

private def CutValid (T : Skeleton (FourConfig H positive)) (cut : Fin 4 → Nat) : Prop :=
  ∀ q, crystalCut T q ≤ cut q ∧ cut q ≤ H

private def CutLE (cut next : Fin 4 → Nat) : Prop := ∀ q, cut q ≤ next q

private def Ready (T : Skeleton (FourConfig H positive)) (start : Nat) (cut : Fin 4 → Nat) : Prop :=
  AppendableDelta (prefixGrid T cut) T ∧
    Stable (halfMask (rotate (prefixGrid T cut) start) .front) ∧
    Stable (halfMask (rotate (prefixGrid T cut) start) .back)

private theorem four_column_cases : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide +kernel

private theorem cutWeight_lt {cut next : Fin 4 → Nat} (below : CutLE cut next) (q : Fin 4)
    (growth : cut q < next q) : cutWeight cut < cutWeight next := by
  have h0 := below 0
  have h1 := below 1
  have h2 := below 2
  have h3 := below 3
  unfold cutWeight
  rcases four_column_cases q with rfl | rfl | rfl | rfl <;> omega

private theorem cutWeight_bound (cut : Fin 4 → Nat) (bound : ∀ q, cut q ≤ H) : cutWeight cut ≤ 4 * H := by
  have h0 := bound 0
  have h1 := bound 1
  have h2 := bound 2
  have h3 := bound 3
  unfold cutWeight
  omega

private def StepValid (T : Skeleton (FourConfig H positive)) (start : Nat) (cut : Fin 4 → Nat)
    (result : Option (Fin 4 → Nat)) : Prop :=
  match result with
  | none => ∀ next, CutLE cut next → ZeroPinSplitFeasible T start next → False
  | some out => CutValid T out ∧ (out = cut ∧ Ready T start cut ∨ cutWeight cut < cutWeight out) ∧
      ∀ next, CutLE cut next → ZeroPinSplitFeasible T start next → CutLE out next


private theorem alignedStep_none (T : Skeleton (FourConfig H positive)) (start : Nat) (side : Side)
    (cut next : Fin 4 → Nat) (valid : CutValid T cut) (below : CutLE cut next)
    (stable : Stable (halfMask (rotate (prefixGrid T next) start) side)) :
    halfStepAligned T start side cut ≠ none := by
  apply halfStep_none_needed _ _ _ (alignCut (H := H) (positive := positive) start next)
  · exact fun q => (valid (unturnCol (c := FourConfig H positive) q start)).1
  · exact fun q => below (unturnCol (c := FourConfig H positive) q start)
  · rwa [maskedPrefix_aligned]

private theorem alignedStep_ready (T : Skeleton (FourConfig H positive)) (start : Nat) (side : Side)
    (cut : Fin 4 → Nat) (done : halfStepAligned T start side cut = some none) :
    Stable (halfMask (rotate (prefixGrid T cut) start) side) :=
  (maskedPrefix_aligned T start side cut) ▸ halfStep_stationary _ _ _ done

private theorem alignedStep_raise (T : Skeleton (FourConfig H positive)) (start : Nat) (side : Side)
    (cut : Fin 4 → Nat) (valid : CutValid T cut) (p : Site 4)
    (foundWitness : halfStepAligned T start side cut = some (some p)) :
    StepValid T start cut (some (raiseAt cut (unturnCol (c := FourConfig H positive) p.q start) (p.z + 1))) := by
  let q := unturnCol (c := FourConfig H positive) p.q start
  let raised := raiseAt cut q (p.z+1)
  obtain ⟨growth, height, must⟩ := halfStep_witness_spec (rotate T start) side (alignCut (H := H) (positive := positive) start cut)
    (fun r => (valid (unturnCol (c := FourConfig H positive) r start)).1) p foundWitness
  change cut q ≤ p.z at growth
  have monotone : CutLE cut raised := by
    intro r
    by_cases eq : r = q
    · subst r
      simpa [raised, raiseAt] using Nat.le_trans growth (Nat.le_succ p.z)
    · simp [raised, raiseAt, eq]
  have strict : cut q < raised q := by simpa [raised, raiseAt] using Nat.lt_succ_of_le growth
  have bounded : CutValid T raised := by
    intro r
    refine ⟨Nat.le_trans (valid r).1 (monotone r), ?_⟩
    by_cases eq : r = q
    · simp [raised, raiseAt, eq, Nat.succ_le_of_lt height]
    · simpa [raised, raiseAt, eq] using (valid r).2
  refine ⟨bounded, Or.inr (cutWeight_lt monotone q strict), ?_⟩
  intro next below feasible r
  change raised r ≤ next r
  by_cases eq : r = q
  · subst r
    have stable : Stable (maskedPrefix (rotate T start) side (alignCut (H := H) (positive := positive) start next)) := by
      rw [maskedPrefix_aligned]
      cases side
      · exact feasible.2.2.2.2.1
      · exact feasible.2.2.2.2.2
    have bound := must (alignCut (H := H) (positive := positive) start next)
      (fun r => below (unturnCol (c := FourConfig H positive) r start)) stable
    change p.z < next q at bound
    simpa [raised, raiseAt] using Nat.succ_le_of_lt bound
  · simpa [raised, raiseAt, eq] using below r

private theorem closeStep_valid (T : Skeleton (FourConfig H positive)) (start : Nat) (cut : Fin 4 → Nat)
    (valid : CutValid T cut) : StepValid T start cut (closeStep T start cut) := by
  unfold closeStep
  dsimp only
  split
  · rename_i grows
    obtain ⟨q, _, strict⟩ := List.any_eq_true.mp grows
    have below : CutLE cut (raiseUnsupported T cut) := raiseUnsupported_cut_le T cut
    have bound := raiseUnsupported_bounded T cut (fun q => (valid q).2)
    exact ⟨fun q => ⟨Nat.le_trans (valid q).1 (below q), bound q⟩,
      Or.inr (cutWeight_lt below q (of_decide_eq_true strict)),
      fun next le feasible => raiseUnsupported_le_feasible T cut next le feasible.2.2.2.1⟩
  · rename_i noGrowth
    have unchanged (q : Fin 4) : raiseUnsupported T cut q ≤ cut q := by
      apply Nat.le_of_not_gt
      intro increase
      exact noGrowth (List.any_eq_true.mpr ⟨q, List.mem_finRange _, decide_eq_true increase⟩)
    cases front : halfStepAligned T start .front cut with
    | none =>
      intro next lower feasible
      exact alignedStep_none T start .front cut next valid lower feasible.2.2.2.2.1 front
    | some found =>
      cases found with
      | some p => exact alignedStep_raise T start .front cut valid p front
      | none =>
        cases back : halfStepAligned T start .back cut with
        | none =>
          intro next lower feasible
          exact alignedStep_none T start .back cut next valid lower feasible.2.2.2.2.2 back
        | some found =>
          cases found with
          | some p => exact alignedStep_raise T start .back cut valid p back
          | none =>
            have pref := prefixGrid_columnPrefix T cut (fun q => (valid q).2) (fun q => (valid q).1)
            exact ⟨valid, Or.inl ⟨rfl, (additionsSupported_iff pref).mp (no_raise_additions_supported T cut unchanged),
              alignedStep_ready T start .front cut front, alignedStep_ready T start .back cut back⟩,
              fun _ le _ => le⟩


private def closeFuel (T : Skeleton (FourConfig H positive)) (start : Nat) :
    Nat → (Fin 4 → Nat) → Option (Fin 4 → Nat)
  | 0, _ => none
  | fuel + 1, cut =>
    match closeStep T start cut with
    | none => none
    | some next => if cutWeight cut < cutWeight next then closeFuel T start fuel next else some next

/-- Close the required crystal prefix under half-support and appendability at this seam. -/
def minimalStart (T : Skeleton (FourConfig H positive)) (start : Nat) : Option (Fin 4 → Nat) :=
  closeFuel T start (4 * H + 1) (crystalCut T)

private theorem crystalCut_valid (T : Skeleton (FourConfig H positive)) : CutValid T (crystalCut T) :=
  fun q => ⟨Nat.le_refl _, (crystalCut_le_iff T q _).mpr (fun z _ => z.isLt)⟩

private theorem closeFuel_sound (T : Skeleton (FourConfig H positive)) (start : Nat) (fuel : Nat)
    {cut out : Fin 4 → Nat} (valid : CutValid T cut) (computed : closeFuel T start fuel cut = some out) :
    CutValid T out ∧ Ready T start out := by
  induction fuel generalizing cut with
  | zero => simp [closeFuel] at computed
  | succ fuel ih =>
    rw [closeFuel] at computed
    have step := closeStep_valid T start cut valid
    cases hit : closeStep T start cut with
    | none => simp [hit] at computed
    | some next =>
      simp only [hit] at computed step
      by_cases grows : cutWeight cut < cutWeight next
      · rw [ite_eq_left grows] at computed
        exact ih step.1 computed
      · rw [ite_eq_right grows] at computed
        have eq := Option.some.inj computed
        subst out
        rcases step.2.1 with ⟨same, ready⟩ | growth
        · exact ⟨step.1, same.symm ▸ ready⟩
        · exact False.elim (grows growth)

private theorem closeFuel_complete (T : Skeleton (FourConfig H positive)) (start : Nat) (fuel : Nat)
    {cut next : Fin 4 → Nat} (valid : CutValid T cut) (below : CutLE cut next)
    (budget : 4 * H < fuel + cutWeight cut) (feasible : ZeroPinSplitFeasible T start next) :
    ∃ out, closeFuel T start fuel cut = some out ∧ CutLE out next := by
  induction fuel generalizing cut with
  | zero =>
    have max := cutWeight_bound cut (fun q => (valid q).2)
    omega
  | succ fuel ih =>
    rw [closeFuel]
    have step := closeStep_valid T start cut valid
    cases hit : closeStep T start cut with
    | none =>
      rw [hit] at step
      exact False.elim (step next below feasible)
    | some raised =>
      simp only [hit] at step ⊢
      have necessary := step.2.2 next below feasible
      by_cases grows : cutWeight cut < cutWeight raised
      · rw [ite_eq_left grows]
        exact ih step.1 necessary (by omega)
      · rw [ite_eq_right grows]
        exact ⟨raised, rfl, necessary⟩

theorem minimalStart_sound (T : Skeleton (FourConfig H positive)) (start : Nat) (_accepted : A T)
    (crystal : ∃ z q, T z q = .C) {cut : Fin 4 → Nat} (out : minimalStart T start = some cut) :
    ZeroPinSplitFeasible T start cut := by
  obtain ⟨valid, ready⟩ := closeFuel_sound T start _ (crystalCut_valid T) out
  have hBound := fun q => (valid q).2
  obtain ⟨z,q,material⟩ := crystal
  have keeps := (crystalCut_le_iff T q (cut q)).mp (valid q).1 z material
  have live : NonemptyGrid spatial (prefixGrid T cut) := ⟨z,q,by simp [spatial, prefixGrid, keeps, material]⟩
  exact ⟨hBound, live, ready.1.1, ready.1, ready.2⟩

theorem minimalStart_minimal (T : Skeleton (FourConfig H positive)) (start : Nat) (_accepted : A T)
    {cut : Fin 4 → Nat} (feasible : ZeroPinSplitFeasible T start cut) :
    ∃ out, minimalStart T start = some out ∧ ∀ q, out q ≤ cut q := by
  have checks := (checkSplit_iff T start cut feasible.1).mpr feasible
  simp only [checkSplit, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at checks
  exact closeFuel_complete T start (4 * H + 1) (crystalCut_valid T) checks.1.1.1.1 (by omega) feasible

theorem zeroPin_iff_minimalStart_le5 (T : Skeleton (FourConfig H positive)) (le5 : H ≤ 5)
    (accepted : A T) (crystal : ∃ z q, T z q = .C) :
    (∃ r, RootFamily r ∧ SpatialMake r ∧ TailForm r T 0) ↔
      (minimalStart T 0).isSome = true ∨ (minimalStart T 1).isSome = true := by
  rw [zeroPin_iff_splitFeasible_le5 T le5 accepted crystal]
  have perCut (start : Nat) : (∃ cut, ZeroPinSplitFeasible T start cut) ↔ (minimalStart T start).isSome = true := by
    constructor
    · rintro ⟨cut, feasible⟩
      obtain ⟨_, eq, _⟩ := minimalStart_minimal T start accepted feasible
      simp [eq]
    · intro found
      cases eq : minimalStart T start with
      | none => simp [eq] at found
      | some cut => exact ⟨cut, minimalStart_sound T start accepted crystal eq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨start, (rfl | rfl), cut, feasible⟩
    · exact Or.inl ((perCut 0).mp ⟨cut, feasible⟩)
    · exact Or.inr ((perCut 1).mp ⟨cut, feasible⟩)
  · rintro (left | right)
    · exact ⟨0, Or.inl rfl, (perCut 0).mpr left⟩
    · exact ⟨1, Or.inr rfl, (perCut 1).mpr right⟩

end TMAM
