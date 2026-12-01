import TMAM.StackInverse
import TMAM.ColorLift

namespace TMAM

def StandardHalf (x : Skeleton c) : Prop :=
  NonemptyGrid spatial x ∧ ∀ z (q : Fin c.n), 2 ≤ q.val → x z q = .empty

namespace TailNormal

/-- Each column is a ground-based prefix of ordinary cells and crystals. -/
def Tight (x : Skeleton c) : Prop :=
  NonemptyGrid spatial x ∧ ∀ q : Fin c.n, ∃ h ≤ c.H, ∀ z : Fin c.H,
    (z.val < h → x z q = .N ∨ x z q = .C) ∧ (h ≤ z.val → x z q = .empty)

end TailNormal

def RootFamily (x : Skeleton c) : Prop :=
  Base spatial x ∨ TailNormal.Tight x ∨
  (∃ k, StandardHalf (rotate x k) ∧ SpatialMake x) ∨
  (∃ h1 h2 k, StandardHalf h1 ∧ StandardHalf h2 ∧ SpatialMake h1 ∧ SpatialMake h2 ∧
    x = rotate (swap spatial h1 (rotate h2 2) .front) k)

inductive TailForm : Skeleton c → Skeleton c → Nat → Prop where
  | zero : StackAppend r x → TailForm r x 0
  | step : TailForm r y k → StackAppend (pin spatial y) x → TailForm r x (k + 1)

theorem stackAppend_crystal_source {D T : Skeleton c} (chain : StackAppend D T) (z : Fin c.H) (q : Fin c.n)
    (material : T z q = .C) : D z q = .C := by
  induction chain with
  | refl => exact material
  | @step y layer chain feed nonempty ih =>
    have old := stack_crystal_from_lower spatial (by decide) y layer z q material
    exact ih (old.symm.trans material)

theorem tailForm_pin_le_crystal {r x : Skeleton c} (tail : TailForm r x k) (z : Fin c.H) (q : Fin c.n)
    (crystal : x z q = .C) : k ≤ z.val := by
  induction tail generalizing z with
  | zero _ => exact Nat.zero_le _
  | @step y k x prior chain ih =>
    have after := stackAppend_crystal_source chain z q crystal
    have origin := pin_crystal_origin y ⟨z.val, q⟩ z.isLt (by simp [Grid.raw, z.isLt, after])
    have bound : z.val - 1 < c.H := Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt
    have old : y ⟨z.val - 1, bound⟩ q = .C := by simpa [Grid.raw, bound] using origin.2
    have depth := ih ⟨z.val - 1, bound⟩ old
    change k ≤ z.val - 1 at depth
    have positive : 0 < z.val := origin.1
    omega

theorem stackAppend_columnPrefix {D T : Skeleton c} (controls : K D) (chain : StackAppend D T) : ColumnPrefix D T := by
  induction chain with
  | refl => exact columnPrefix_refl _
  | step before _ _ ih =>
    exact columnPrefix_trans ih (columnPrefix_stack _ _ (stackAppend_preserves_K controls before))

theorem cut_idempotent_of_confined_K (h : Skeleton c) (side : Side) (controls : K h)
    (confined : ∀ z q, side.keeps q = false → h z q = .empty) : cut spatial h side = h := by
  let raw := Grid.raw Role.empty h
  let mask : Site c.n → Bool := fun p => side.keeps p.q
  let kept : Raw c.n Role := fun p => if mask p then raw p else .empty
  have keptEq : kept = raw := by
    funext p
    by_cases within : p.z < c.H
    · cases sideEq : side.keeps p.q with
      | true => simp [kept, mask, sideEq]
      | false => simp [kept, mask, sideEq, raw, Grid.raw, within, confined _ _ sideEq]
    · simp [kept, raw, Grid.raw, within]
  have unbroken : removeBroken raw (fusionGroups raw c.H) = raw := by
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
    cut spatial h side = collapse c .empty id (removeBroken kept (fusionGroups raw c.H)) c.H :=
      collapse_spatial_prepared c kept c.H (fusionGroups raw c.H)
    _ = spatialF h := by
      change collapse c .empty id (removeBroken kept (fusionGroups raw c.H)) c.H = collapse c .empty id raw c.H
      rw [keptEq, unbroken]
    _ = h := controllable_stable h controls

theorem swap_back_eq_front (m : Materials α) (x y : Grid c α) :
    swap m x y .back = swap m y x .front := rfl

private theorem nonempty_rotate (x : Skeleton c) (k : Nat) (live : NonemptyGrid spatial x) :
    NonemptyGrid spatial (rotate x k) := by
  obtain ⟨z, q, cell⟩ := live
  refine ⟨z, turnCol q k, ?_⟩
  change x z (unturnCol (turnCol q k) k) ≠ .empty
  rwa [unturn_turn]

private theorem vacant_of_not_nonempty (x : Skeleton c) (dead : ¬ NonemptyGrid spatial x) :
    ∀ z q, x z q = .empty := by
  intro z q
  apply Classical.byContradiction
  intro present
  exact dead ⟨z, q, present⟩

private theorem rotate_zero_four (x : Skeleton ⟨4, H, by decide, positive⟩) : rotate x 0 = x := by
  funext z q
  unfold rotate
  congr 1
  apply Fin.ext
  have bound : q.val < 4 := q.isLt
  change (q.val + 4 - 0 % 4) % 4 = q.val
  omega

private theorem rotate_two_sides (x : Skeleton ⟨4, H, by decide, positive⟩) (side : Side)
    (confined : ∀ z q, side.keeps q = false → x z q = .empty) :
    ∀ z q, side.keeps q = true → rotate x 2 z q = .empty := by
  intro z q keep
  apply confined
  have flips : ∀ p : Fin 4, side.keeps p = true →
      side.keeps (⟨(p.val + 4 - 2) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = false := by
    cases side <;> decide +kernel
  exact flips q keep

private theorem rotate_two_twice (x : Skeleton ⟨4, H, by decide, positive⟩) :
    rotate (rotate x 2) 2 = x := by
  have cancel := rotate_cancel x 2
  exact cancel

private theorem front_standard (x : Skeleton ⟨4, H, by decide, positive⟩)
    (made : NonemptyGrid spatial (cut spatial x .front)) : StandardHalf (cut spatial x .front) := by
  refine ⟨made, fun z q outside => cut_spatial_confined x .front z q ?_⟩
  simp [Side.keeps, Nat.not_lt_of_ge outside]

private theorem back_standard (x : Skeleton ⟨4, H, by decide, positive⟩)
    (made : NonemptyGrid spatial (cut spatial x .back)) : StandardHalf (rotate (cut spatial x .back) 2) := by
  refine ⟨nonempty_rotate _ 2 made, fun z q outside => rotate_two_sides _ .back
    (cut_spatial_confined x .back) z q ?_⟩
  simpa [Side.keeps] using outside

theorem four_swap_rootFamily {positive : 0 < H} (x y : Skeleton ⟨4, H, by decide, positive⟩)
    (leftMade : SpatialMake x) (rightMade : SpatialMake y) (side : Side)
    (live : NonemptyGrid spatial (swap spatial x y side)) : RootFamily (swap spatial x y side) := by
  suffices front : ∀ a b : Skeleton ⟨4, H, by decide, positive⟩, SpatialMake a → SpatialMake b →
      NonemptyGrid spatial (swap spatial a b .front) → RootFamily (swap spatial a b .front) by
    cases side with
    | front => exact front x y leftMade rightMade live
    | back => exact front y x rightMade leftMade live
  intro a b aMade bMade resultLive
  let first := cut spatial a .front
  let second := cut spatial b .back
  let out := swap spatial a b .front
  have outMade : SpatialMake out := .binary (.swap .front) aMade bMade resultLive
  have firstOff := cut_spatial_confined a .front
  have secondOff := cut_spatial_confined b .back
  by_cases firstLive : NonemptyGrid spatial first
  · by_cases secondLive : NonemptyGrid spatial second
    · have firstCut : cut spatial first .front = first :=
        cut_idempotent_of_confined_K first .front (four_cut_K a rfl .front) firstOff
      have secondCut : cut spatial second .back = second :=
        cut_idempotent_of_confined_K second .back (four_cut_K b rfl .back) secondOff
      refine Or.inr (Or.inr (Or.inr ⟨first, rotate second 2, 0, front_standard a firstLive,
        back_standard b secondLive, .unary (.cut .front) aMade firstLive,
        .unary (.rotate 2) (.unary (.cut .back) bMade secondLive) (nonempty_rotate _ _ secondLive), ?_⟩))
      rw [rotate_zero_four, rotate_two_twice]
      change out = mergeHalves (cut spatial first .front) (cut spatial second .back)
      rw [firstCut, secondCut]
      rfl
    · have exactFirst : out = first := by
        funext z q
        change (if Side.front.keeps q then first z q else second z q) = first z q
        cases h : Side.front.keeps q with
        | true => rfl
        | false => exact (vacant_of_not_nonempty second secondLive z q).trans (firstOff z q h).symm
      refine Or.inr (Or.inr (Or.inl ⟨0, ?_, outMade⟩))
      change StandardHalf (rotate out 0)
      rw [rotate_zero_four, exactFirst]
      exact front_standard a firstLive
  · have exactSecond : out = second := by
      funext z q
      change (if Side.front.keeps q then first z q else second z q) = second z q
      cases h : Side.front.keeps q with
      | false => rfl
      | true =>
        have flip : ∀ p : Fin 4, Side.front.keeps p = true → Side.back.keeps p = false := by decide +kernel
        have off := flip q h
        exact (vacant_of_not_nonempty first firstLive z q).trans (secondOff z q off).symm
    have secondLive : NonemptyGrid spatial second := exactSecond ▸ resultLive
    refine Or.inr (Or.inr (Or.inl ⟨2, ?_, outMade⟩))
    change StandardHalf (rotate out 2)
    rw [exactSecond]
    exact back_standard b secondLive

private theorem pin_input_nonempty_of_controls (x : Skeleton c) (controls : K x)
    (live : NonemptyGrid spatial x) :
    ∃ p ∈ occupied (pinInput spatial x) c.H, pinInput spatial x p = .P := by
  let raw := Grid.raw Role.empty x
  let present := occupied raw c.H
  let usable : Prop := ∃ p ∈ present, p.z = 0 ∨ (raw p = .P ∧ p.z < c.H - 1)
  have reaches (p : Site c.n) (inside : p ∈ present) :
      usable ∨ (raw p = .P ∧ p.z = c.H - 1) := by
    have path := controllable_walk_in x controls raw c.H (fun _ mem => ⟨mem, rfl⟩) inside
    clear inside
    induction path with
    | @seed p hp seed =>
      rcases Bool.or_eq_true_iff.mp seed with ground | needle
      · exact Or.inl ⟨p, hp, Or.inl (beq_iff_eq.mp ground)⟩
      · have role : raw p = .P := beq_iff_eq.mp (Bool.and_eq_true_iff.mp needle).2
        have cap := ((occupied_iff _ _ _).mp hp).1
        by_cases low : p.z < c.H - 1
        · exact Or.inl ⟨p, hp, Or.inr ⟨role, low⟩⟩
        · exact Or.inr ⟨role, by omega⟩
    | @step a b ha edge path ih =>
      rcases ih with good | ⟨needle, top⟩
      · exact Or.inl good
      · rcases Bool.or_eq_true_iff.mp edge with joined | lower
        · simp [connected, needle] at joined
        · have left := ((occupied_iff _ _ _).mp ha).1
          have directly : a.z = b.z + 1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp lower).2
          omega
  obtain ⟨z, q, material⟩ := live
  let p : Site c.n := ⟨z.val, q⟩
  have hp : p ∈ present := (occupied_iff _ _ _).mpr ⟨z.isLt, by simpa [p, raw, Grid.raw, z.isLt, spatial] using material⟩
  have good : usable := by
    rcases reaches p hp with good | ⟨needle, top⟩
    · exact good
    · by_cases ground : p.z = 0
      · exact ⟨p, hp, Or.inl ground⟩
      let lower : Site c.n := {p with z := p.z - 1}
      have cap := ((occupied_iff _ _ _).mp hp).1
      have below : p.z - 1 < c.H := by omega
      have shift : p.z - 1 + 1 = p.z := by omega
      have pinAt : raw ⟨p.z - 1 + 1, p.q⟩ = .P := by simpa only [shift] using needle
      have support : raw lower ≠ .empty := (supportedPins_iff raw c.H).mp
        (Bool.and_eq_true_iff.mp controls).1 _ below _ pinAt (shift ▸ cap)
      have lowLive : lower ∈ present := (occupied_iff _ _ _).mpr ⟨below, support⟩
      rcases reaches lower lowLive with got | ⟨_, sameLevel⟩
      · exact got
      · change p.z - 1 = c.H - 1 at sameLevel
        omega
  obtain ⟨⟨z, q⟩, hp, ground | ⟨needle, low⟩⟩ := good
  · change z = 0 at ground
    subst z
    have live := ((occupied_iff _ _ _).mp hp).2
    have value : pinInput spatial x ⟨0, q⟩ = .P := by
      change (if raw ⟨0, q⟩ != .empty then Role.P else .empty) = .P
      simp [live]
    exact ⟨⟨0, q⟩, (occupied_iff _ _ _).mpr ⟨c.heightPositive, by simp [value]⟩, value⟩
  · change z < c.H - 1 at low
    have intact : (pinBroken c raw).any (·.contains ⟨z, q⟩) = false := by
      cases hit : (pinBroken c raw).any (·.contains ⟨z, q⟩) with
      | false => rfl
      | true =>
        obtain ⟨g, hg, hp⟩ := List.any_eq_true.mp hit
        have hm : (⟨z, q⟩ : Site c.n) ∈ g := by simpa using hp
        have fused := fusionGroups_sites_crystal raw c.H (List.mem_filter.mp hg).1 hm
        exact False.elim (Role.noConfusion (needle.symm.trans fused))
    have value : pinInput spatial x ⟨z + 1, q⟩ = .P := by
      change (if z < c.H - 1 && !(pinBroken c raw).any (·.contains ⟨z, q⟩) then raw ⟨z, q⟩ else .empty) = .P
      rw [intact]
      simp [low, needle]
    exact ⟨⟨z + 1, q⟩, (occupied_iff _ _ _).mpr ⟨by change z + 1 < c.H; omega, by simp [value]⟩, value⟩

theorem pin_nonempty_of_K (x : Skeleton c) (controls : K x) (live : NonemptyGrid spatial x) :
    NonemptyGrid spatial (pin spatial x) := by
  let input := pinInput spatial x
  obtain ⟨p, hp, needle⟩ := pin_input_nonempty_of_controls x controls live
  have notCrystal : input p ≠ .C := by simp [input, needle]
  obtain ⟨dest, landed⟩ := settlement_noncrystal_origin input c.H [] hp notCrystal (by simp)
  have source := ((occupied_iff _ _ _).mp hp).1
  have target := Nat.lt_of_le_of_lt (settlement_nonascending input c.H [] landed) source
  have cell := (collapse_read_origin c input c.H landed target).2
  refine ⟨⟨dest.z, target⟩, dest.q, ?_⟩
  change pin spatial x ⟨dest.z, target⟩ dest.q ≠ .empty
  have value : pin spatial x ⟨dest.z, target⟩ dest.q = .P := by
    change collapse c .empty id input c.H [] ⟨dest.z, target⟩ dest.q = .P
    simpa only [Grid.raw, target, dite_true] using cell.trans needle
  rw [value]
  decide

theorem tailForm_preserves_spatialMake (four : c.n = 4) {r x : Skeleton c}
    (made : SpatialMake r) (tail : TailForm r x n) : SpatialMake x := by
  induction tail with
  | zero chain => exact stackAppend_preserves_spatialMake made chain
  | @step y k x prior chain ih =>
    have lifted : SpatialMake (pin spatial y) := .unary .pin ih
      (pin_nonempty_of_K y (four_closure_K four y ih) (made_nonempty ih))
    exact stackAppend_preserves_spatialMake lifted chain

private theorem rotate_comp_four (x : Skeleton ⟨4, H, by decide, positive⟩) (a b : Nat) :
    rotate (rotate x a) b = rotate x (a + b) := by
  funext z q
  unfold rotate
  congr 1
  apply Fin.ext
  have bound : q.val < 4 := q.isLt
  change (((q.val + 4 - b % 4) % 4) + 4 - a % 4) % 4 = (q.val + 4 - (a + b) % 4) % 4
  omega

private theorem rootFamily_rotate_four (x : Skeleton ⟨4, H, by decide, positive⟩) (root : RootFamily x)
    (k : Nat) : RootFamily (rotate x k) := by
  rcases root with base | tight | ⟨a, half, made⟩ | ⟨h1, h2, a, first, second, m1, m2, eq⟩
  · exact Or.inl ⟨nonempty_rotate x k base.1, fun z q => base.2 z (unturnCol q k)⟩
  · exact Or.inr (Or.inl ⟨nonempty_rotate x k tight.1, fun q => tight.2 (unturnCol q k)⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨4 - k % 4 + a, ?_, .unary (.rotate k) made
      (nonempty_rotate x k (made_nonempty made))⟩))
    rw [← rotate_comp_four, rotate_cancel]
    exact half
  · refine Or.inr (Or.inr (Or.inr ⟨h1, h2, a + k, first, second, m1, m2, ?_⟩))
    rw [eq, rotate_comp_four]

private theorem crystallize_tight (x : Skeleton c) (live : NonemptyGrid spatial x) (color : Color) :
    TailNormal.Tight (crystallize spatial color x) := by
  let label : Role → Cell
    | .empty => .empty
    | .N => .ordinary .rectangle .uncolored
    | .C => .crystal .uncolored
    | .P => .pin
  let input : Shape c := fun z q => label (x z q)
  have projection : erase input = x := by
    funext z q
    change (label (x z q)).role = x z q
    cases x z q <;> rfl
  have eq : erase (crystallize labeled color input) = crystallize spatial color x := by
    rw [erase_crystallize, projection]
  obtain ⟨top, rows⟩ := crystallize_lift_is_tight x live color _ eq
  refine ⟨?_, fun q => ⟨top.val + 1, top.isLt, fun z => ⟨?_, ?_⟩⟩⟩
  · let q := (⟨0, c.widthPositive⟩ : Fin c.n)
    refine ⟨top, q, ?_⟩
    change crystallize spatial color x top q ≠ .empty
    rw [← eq]
    change ((crystallize labeled color input) top q).role ≠ .empty
    rcases (rows top q).1 (by omega) with n | crystal
    · simp [n]
    · simp [crystal]
  · intro lower
    rw [← eq]
    exact (rows z q).1 (by omega)
  · intro higher
    rw [← eq]
    have vacant := (rows z q).2 (by omega)
    change ((crystallize labeled color input) z q).role = .empty
    rw [vacant]
    rfl

theorem tailForm_rotate_of_pin (four : c.n = 4)
    (commutes : ∀ (x : Skeleton c) k, rotate (pin spatial x) k = pin spatial (rotate x k))
    {r x : Skeleton c} (made : SpatialMake r) (tail : TailForm r x n) (k : Nat) :
    TailForm (rotate r k) (rotate x k) n := by
  induction tail with
  | zero chain => exact .zero (stackAppend_rotate_of_K (four_closure_K four r made) chain k)
  | @step y m x prior chain ih =>
    have old := tailForm_preserves_spatialMake four made prior
    have lifted : SpatialMake (pin spatial y) := .unary .pin old
      (pin_nonempty_of_K y (four_closure_K four y old) (made_nonempty old))
    have rotated := stackAppend_rotate_of_K (four_closure_K four _ lifted) chain k
    rw [commutes] at rotated
    exact .step ih rotated

private theorem stackAppend_trans {a b d : Skeleton c} (first : StackAppend a b) (second : StackAppend b d) :
    StackAppend a d := by
  induction second with
  | refl => exact first
  | step _ feed nonempty ih => exact .step ih feed nonempty

private theorem tailForm_append {r m x : Skeleton c} (tail : TailForm r m n) (extension : StackAppend m x) :
    TailForm r x n := by
  cases tail with
  | zero chain => exact .zero (stackAppend_trans chain extension)
  | step prior chain => exact .step prior (stackAppend_trans chain extension)

private theorem four_cut_rootFamily {positive : 0 < H} (x : Skeleton ⟨4, H, by decide, positive⟩)
    (made : SpatialMake x) (side : Side) (live : NonemptyGrid spatial (cut spatial x side)) :
    RootFamily (cut spatial x side) := by
  have outMade : SpatialMake (cut spatial x side) := .unary (.cut side) made live
  have half : ∃ k, StandardHalf (rotate (cut spatial x side) k) := by
    cases side with
    | front =>
      refine ⟨0, ?_⟩
      rw [rotate_zero_four]
      exact front_standard x live
    | back => exact ⟨2, back_standard x live⟩
  obtain ⟨k, canonical⟩ := half
  exact Or.inr (Or.inr (Or.inl ⟨k, canonical, outMade⟩))

theorem spatialMake_four_tailForm_of_rotate_pin (four : c.n = 4)
    (commutes : ∀ (x : Skeleton c) k, rotate (pin spatial x) k = pin spatial (rotate x k))
    (x : Skeleton c) : SpatialMake x ↔ ∃ r k, RootFamily r ∧ SpatialMake r ∧ TailForm r x k := by
  constructor
  · intro made
    cases c with
    | mk n H width height =>
      change n = 4 at four
      subst n
      induction made with
      | @base x base => exact ⟨x, 0, Or.inl base, .base base, .zero .refl⟩
      | @unary y op before used ih =>
        cases op with
        | paint _ => exact ih
        | crystallize color =>
          exact ⟨_, 0, Or.inr (Or.inl (crystallize_tight y (made_nonempty before) color)),
            .unary (.crystallize color) before used, .zero .refl⟩
        | cut side =>
          exact ⟨_, 0, four_cut_rootFamily y before side used, .unary (.cut side) before used, .zero .refl⟩
        | pin =>
          obtain ⟨r, k, root, madeRoot, tail⟩ := ih
          exact ⟨r, k + 1, root, madeRoot, .step tail .refl⟩
        | rotate turns =>
          obtain ⟨r, k, root, madeRoot, tail⟩ := ih
          exact ⟨rotate r turns, k, rootFamily_rotate_four r root turns,
            .unary (.rotate turns) madeRoot (nonempty_rotate r turns (made_nonempty madeRoot)),
            tailForm_rotate_of_pin rfl commutes madeRoot tail turns⟩
      | @binary a b op beforeA beforeB used ihA _ =>
        cases op with
        | swap s => exact ⟨_, 0, four_swap_rootFamily a b beforeA beforeB s used,
            .binary (.swap s) beforeA beforeB used, .zero .refl⟩
        | stack =>
          obtain ⟨r, k, root, madeRoot, tail⟩ := ihA
          have controls := four_closure_K rfl a beforeA
          have extension := (stackAppend_iff_appendable _ _ controls).mpr (appendableDelta_stack a b controls)
          exact ⟨r, k, root, madeRoot, tailForm_append tail extension⟩
  · rintro ⟨r, _, _, made, tail⟩
    exact tailForm_preserves_spatialMake four made tail

theorem tailForm_rotate (four : c.n = 4) {r x : Skeleton c}
    (made : SpatialMake r) (tail : TailForm r x n) (turns : Nat) :
    TailForm (rotate r turns) (rotate x turns) n :=
  tailForm_rotate_of_pin four rotate_pin made tail turns

theorem spatialMake_four_tailForm {c : Config} (four : c.n = 4) (x : Skeleton c) :
    SpatialMake x ↔ ∃ r k, RootFamily r ∧ SpatialMake r ∧ TailForm r x k :=
  spatialMake_four_tailForm_of_rotate_pin four rotate_pin x

def ex21 {H : Nat} (enough : 3 ≤ H) : Skeleton ⟨4, H, by decide, by omega⟩ := fun z q =>
  match z.val, q.val with
  | 0, 0 | 0, 2 | 1, 2 | 2, 1 | 2, 2 => .N
  | 2, 0 => .C
  | _, _ => .empty

theorem ex21_grounded {H : Nat} (enough : 3 ≤ H) : G (ex21 enough) := by
  let raw := Grid.raw Role.empty (ex21 enough)
  let q0 : Fin 4 := ⟨0, by decide⟩
  let q1 : Fin 4 := ⟨1, by decide⟩
  let q2 : Fin 4 := ⟨2, by decide⟩
  have h0 : 0 < H := by omega
  have h1 : 1 < H := by omega
  have h2 : 2 < H := by omega
  have n00 : raw ⟨0, q0⟩ = .N := by simp [raw, Grid.raw, ex21, q0, h0]
  have n02 : raw ⟨0, q2⟩ = .N := by simp [raw, Grid.raw, ex21, q2, h0]
  have n12 : raw ⟨1, q2⟩ = .N := by simp [raw, Grid.raw, ex21, q2, h1]
  have n22 : raw ⟨2, q2⟩ = .N := by simp [raw, Grid.raw, ex21, q2, h2]
  have n21 : raw ⟨2, q1⟩ = .N := by simp [raw, Grid.raw, ex21, q1, h2]
  have c20 : raw ⟨2, q0⟩ = .C := by simp [raw, Grid.raw, ex21, q0, h2]
  have live (p : Site 4) (within : p.z < H) (material : raw p ≠ .empty) : p ∈ occupied raw H :=
    (occupied_iff _ _ _).mpr ⟨within, material⟩
  let walk := Reaches (occupied raw H) (supportWalk raw) (fun p => p.z == 0)
  have ground0 : walk ⟨0, q0⟩ := .seed (live _ h0 (by simp [n00])) rfl
  have ground2 : walk ⟨0, q2⟩ := .seed (live _ h0 (by simp [n02])) rfl
  have row1 : walk ⟨1, q2⟩ := .step (live _ h1 (by simp [n12])) (by simp [supportWalk, lowerStep]) ground2
  have row2 : walk ⟨2, q2⟩ := .step (live _ h2 (by simp [n22])) (by simp [supportWalk, lowerStep]) row1
  have near : walk ⟨2, q1⟩ := .step (live _ h2 (by simp [n21]))
    (Bool.or_eq_true_iff.mpr (Or.inl (by
      have adjacent : ringAdjacent q1 q2 = true := by decide
      simp [connected, n21, n22, adjacent]))) row2
  have high : walk ⟨2, q0⟩ := .step (live _ h2 (by simp [c20]))
    (Bool.or_eq_true_iff.mpr (Or.inl (by
      have adjacent : ringAdjacent q0 q1 = true := by decide
      simp [connected, c20, n21, adjacent]))) near
  apply grounded_of_walks
  intro p hp
  obtain ⟨cap, nonempty⟩ := (occupied_iff _ _ _).mp hp
  obtain ⟨z, q⟩ := p
  have known : q = q0 ∨ q = q1 ∨ q = q2 ∨ q.val = 3 := by
    have qBound : q.val < 4 := q.isLt
    simp only [Fin.ext_iff, q0, q1, q2]
    omega
  change z < H at cap
  change raw ⟨z, q⟩ ≠ .empty at nonempty
  have material : ex21 enough ⟨z, cap⟩ q ≠ .empty := by simpa [raw, Grid.raw, cap] using nonempty
  cases z with
  | zero =>
    rcases known with rfl | rfl | rfl | h
    · exact ground0
    · simp [ex21, q1] at material
    · exact ground2
    · simp [ex21, h] at material
  | succ z =>
    cases z with
    | zero =>
      rcases known with rfl | rfl | rfl | h
      · simp [ex21, q0] at material
      · simp [ex21, q1] at material
      · exact row1
      · simp [ex21, h] at material
    | succ z =>
      cases z with
      | zero =>
        rcases known with rfl | rfl | rfl | h
        · exact high
        · exact near
        · exact row2
        · simp [ex21, h] at material
      | succ z => simp [ex21] at material

theorem ex21_in_K_and_A {H : Nat} (enough : 3 ≤ H) : K (ex21 enough) ∧ A (ex21 enough) := by
  let raw := Grid.raw Role.empty (ex21 enough)
  have crystalAt (z : Nat) (q : Fin 4) (bound : z < H) (role : raw ⟨z, q⟩ = .C) : z = 2 ∧ q.val = 0 := by
    have fromGrid : ex21 enough ⟨z, bound⟩ q = .C := by simpa [raw, Grid.raw, bound] using role
    unfold ex21 at fromGrid
    split at fromGrid <;> first | contradiction | simp_all
  have noPins (z : Nat) (q : Fin 4) : raw ⟨z, q⟩ ≠ .P := by
    by_cases bound : z < H
    · have value : raw ⟨z, q⟩ = ex21 enough ⟨z, bound⟩ q := by simp [raw, Grid.raw, bound]
      rw [value]
      unfold ex21
      split <;> decide
    · simp [raw, Grid.raw, bound]
  refine ⟨grounded_controllable _ (ex21_grounded enough), (admissible_iff_column_rules _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · apply (supportedPins_iff _ _).mpr
    intro z hz q pin
    exact False.elim (noPins _ _ pin)
  · intro z hz q crystal y before pin
    exact False.elim (noPins _ _ pin)
  · intro z hz q crystal positive vacant
    obtain ⟨rfl, zero⟩ := crystalAt z q hz crystal
    have low : 0 < H := by omega
    refine ⟨0, by decide, by simp [Grid.raw, low, ex21, zero], ?_⟩
    intro s above below
    obtain rfl : s = 1 := by omega
    exact vacant
  · intro q l u lu hu low high
    change u < H at hu
    have first := (crystalAt l q (by omega) low).1
    have second := (crystalAt u q hu high).1
    omega

private theorem pin_ground_of_occupied (x : Skeleton c) (q : Fin c.n)
    (live : x ⟨0, c.heightPositive⟩ q ≠ .empty) : pin spatial x ⟨0, c.heightPositive⟩ q = .P := by
  let input := pinInput spatial x
  let p : Site c.n := ⟨0, q⟩
  have needle : input p = .P := by
    simp [input, p, pinInput, spatial, Grid.raw, c.heightPositive, live]
  have present : p ∈ occupied input c.H := (occupied_iff _ _ _).mpr ⟨c.heightPositive, by simp [needle]⟩
  obtain ⟨d, origin⟩ := settlement_noncrystal_origin input c.H [] present (by simp [needle]) (by simp)
  have col := settlement_column input c.H [] origin
  have lev := settlement_nonascending input c.H [] origin
  have same : d = p := by
    cases d
    simp only [p, Site.mk.injEq] at col lev ⊢
    exact ⟨Nat.eq_zero_of_le_zero lev, col⟩
  subst d
  have value := (collapse_read_origin c input c.H origin (show p.z < c.H from c.heightPositive)).2.trans needle
  change collapse c .empty id input c.H [] ⟨0, c.heightPositive⟩ q = .P
  simpa only [Grid.raw, p, c.heightPositive, dite_true] using value

private theorem pin_ground_ordinary_excludes_level_two_crystal (x : Skeleton c)
    (enough : 2 < c.H) (q : Fin c.n) (ground : pin spatial x ⟨0, c.heightPositive⟩ q = .N) :
    pin spatial x ⟨2, enough⟩ q ≠ .C := by
  intro crystal
  let input := pinInput spatial x
  let out := Grid.raw Role.empty (pin spatial x)
  let a : Site c.n := ⟨0, q⟩
  let b : Site c.n := ⟨2, q⟩
  have low : out a = .N := by simp [out, a, Grid.raw, c.heightPositive, ground]
  have high : out b = .C := by simp [out, b, Grid.raw, enough, crystal]
  have aLive : a ∈ occupied out c.H := (occupied_iff _ _ _).mpr ⟨c.heightPositive, by simp [low]⟩
  have bLive : b ∈ occupied out c.H := (occupied_iff _ _ _).mpr ⟨enough, by simp [high]⟩
  obtain ⟨u, originA⟩ := collapse_has_origin c input c.H aLive
  obtain ⟨v, originB⟩ := collapse_has_origin c input c.H bLive
  have normal : input u = .N := (collapse_read_origin c input c.H originA c.heightPositive).2.symm.trans low
  have oldCrystal : input v = .C := (collapse_read_origin c input c.H originB enough).2.symm.trans high
  have same := settlement_crystal_fixed input c.H [] originB oldCrystal
  subst v
  have earlier := settlement_reflects_column_order input c.H [] originA originB rfl (by change 0 < 2; decide)
  have col : u.q = q := (settlement_column input c.H [] originA).symm
  obtain ⟨z, sourceCol⟩ := u
  change sourceCol = q at col
  subst sourceCol
  change z < 2 at earlier
  cases z with
  | zero =>
    change (if Grid.raw .empty x ⟨0, q⟩ != .empty then Role.P else .empty) = .N at normal
    split at normal <;> contradiction
  | succ z =>
    have zero : z = 0 := by omega
    subst z
    change (if 0 < c.H - 1 && !(pinBroken c (Grid.raw .empty x)).any (·.contains ⟨0, q⟩)
      then Grid.raw .empty x ⟨0, q⟩ else Role.empty) = .N at normal
    split at normal
    · have oldGround : x ⟨0, c.heightPositive⟩ q ≠ .empty := by
        have ordinary : x ⟨0, c.heightPositive⟩ q = .N := by
          simpa [Grid.raw, c.heightPositive] using normal
        simp [ordinary]
      exact Role.noConfusion (ground.symm.trans (pin_ground_of_occupied x q oldGround))
    · contradiction

theorem ex21_no_positive_tail {H : Nat} (enough : 3 ≤ H) {r : Skeleton ⟨4, H, by decide, by omega⟩}
    (made : SpatialMake r) (k : Nat) : ¬ TailForm r (ex21 enough) (k + 1) := by
  intro tail
  cases tail with
  | @step y m x prior chain =>
    have yMade := tailForm_preserves_spatialMake rfl made prior
    have pinned : SpatialMake (pin spatial y) := .unary .pin yMade
      (pin_nonempty_of_K y (four_closure_K rfl y yMade) (made_nonempty yMade))
    have pref := stackAppend_columnPrefix (four_closure_K rfl _ pinned) chain
    let q : Fin 4 := ⟨0, by decide⟩
    let z0 : Fin H := ⟨0, by omega⟩
    let z2 : Fin H := ⟨2, by omega⟩
    obtain ⟨cutoff, _, cells, retain⟩ := pref q
    have high : z2.val < cutoff := retain z2 (by rfl)
    have low : z0.val < cutoff := Nat.lt_trans (by change 0 < 2; decide) high
    have floor : pin spatial y z0 q = .N := by rw [cells, ite_eq_left low]; rfl
    have crystal : pin spatial y z2 q = .C := by rw [cells, ite_eq_left high]; rfl
    exact pin_ground_ordinary_excludes_level_two_crystal y z2.isLt q floor crystal

private inductive WitnessPlan where
  | seed (ordinary pins : Nat)
  | unary (op : Unary) (input : WitnessPlan)
  | binary (op : Binary) (lower upper : WitnessPlan)

private def groundFeed (c : Config) (ordinary pins : Nat) : Skeleton c := fun z q =>
  if z.val = 0 then
    if pins.testBit q.val then .P else if ordinary.testBit q.val then .N else .empty
  else .empty

private def checkOutput (x : Skeleton c) : Option (Skeleton c) :=
  if (List.finRange c.H).any (fun z => (List.finRange c.n).any (fun q => x z q != .empty)) then
    some x
  else none

private theorem checkOutput_nonempty {x y : Skeleton c} (valid : checkOutput x = some y) :
    x = y ∧ NonemptyGrid spatial x := by
  unfold checkOutput at valid
  split at valid
  · rename_i found
    obtain ⟨z, _, row⟩ := List.any_eq_true.mp found
    obtain ⟨q, _, material⟩ := List.any_eq_true.mp row
    exact ⟨Option.some.inj valid, z, q, by simpa [spatial] using material⟩
  · contradiction

private def WitnessPlan.run (c : Config) : WitnessPlan → Option (Skeleton c)
  | .seed ordinary pins => checkOutput (groundFeed c ordinary pins)
  | .unary op input => do
    let x ← input.run c
    checkOutput (op.apply spatial x)
  | .binary op lower upper => do
    let x ← lower.run c
    let y ← upper.run c
    checkOutput (op.apply spatial x y)

private theorem WitnessPlan.run_makes (c : Config) (plan : WitnessPlan) (x : Skeleton c)
    (result : plan.run c = some x) : SpatialMake x := by
  induction plan generalizing x with
  | seed ordinary pins =>
    obtain ⟨rfl, live⟩ := checkOutput_nonempty result
    apply crystal_free_make_of_grounded _ _ _ live
    · apply solid_columns_grounded
      intro z q pos present
      exact False.elim (present (by simp [groundFeed, Nat.ne_of_gt pos]))
    · intro z q
      unfold groundFeed
      split
      · split
        · decide
        · split <;> decide
      · decide
  | unary op input ih =>
    cases read : input.run c with
    | none => simp [WitnessPlan.run, read] at result
    | some y =>
      have checked : checkOutput (op.apply spatial y) = some x := by
        simpa [WitnessPlan.run, read] using result
      obtain ⟨eq, live⟩ := checkOutput_nonempty checked
      exact eq ▸ .unary op (ih y read) live
  | binary op lower upper leftIH rightIH =>
    cases left : lower.run c with
    | none => simp [WitnessPlan.run, left] at result
    | some y =>
      cases right : upper.run c with
      | none => simp [WitnessPlan.run, left, right] at result
      | some z =>
        have checked : checkOutput (op.apply spatial y z) = some x := by
          simpa [WitnessPlan.run, left, right] using result
        obtain ⟨eq, live⟩ := checkOutput_nonempty checked
        exact eq ▸ .binary op (leftIH y left) (rightIH z right) live

namespace WitnessPlan

private def rot (k : Nat) (p : WitnessPlan) := p.unary (.rotate k)
private def cutFront (p : WitnessPlan) := p.unary (.cut .front)
private def crystal (p : WitnessPlan) := p.unary (.crystallize .uncolored)
private def pin (p : WitnessPlan) := p.unary .pin
private def join (p q : WitnessPlan) := p.binary (.swap .front) q
private def stack (p q : WitnessPlan) := p.binary .stack q

private def load (base feed : WitnessPlan) : Nat → WitnessPlan
  | 0 => base
  | k + 1 => (load base feed k).stack feed

/-- Grow a crystal column in q0, with ordinary scaffold in q1. -/
private def crystalColumn (extra : Nat) : WitnessPlan :=
  ((seed 14 1).load (seed 14 1) extra).crystal |>.rot 1 |>.cutFront

/-- A pure crystal seed in q0, with its adjacent scaffold cut away. -/
private def singleCrystal : WitnessPlan :=
  ((seed 13 2).crystal.cutFront.rot 3).cutFront

private def fourFront : WitnessPlan :=
  let supported := (((seed 15 0).stack (seed 14 1)).crystal.rot 1).cutFront.rot 3
  let beam := (supported.load (seed 8 0) 2).rot 1
  let temporary := (((seed 2 0).stack (seed 3 0)).load (seed 2 0) 2).rot 2
  (beam.join temporary).rot 3 |>.cutFront

private def fourBack : WitnessPlan :=
  let alternating := (((seed 14 1).stack (seed 15 0)).load (seed 14 1) 2).crystal.cutFront
  let lowCrystal := ((seed 7 8).crystal.rot 2).cutFront.rot 3 |>.cutFront |>.rot 3
  let release := (alternating.join (lowCrystal.load (seed 8 0) 3)).cutFront.rot 2
  let brace := (((crystalColumn 2).rot 3).stack (seed 8 0)).rot 1
  (brace.join release).rot 3 |>.cutFront |>.rot 2

private def fiveFront : WitnessPlan :=
  let alternating := (((seed 14 1).stack (seed 15 0)).stack (seed 14 1)).crystal
  let brace := (((alternating.rot 1).cutFront.rot 3).load (seed 8 0) 2).rot 1
  let release := ((brace.join (((singleCrystal.rot 1).load (seed 2 0) 4).rot 1))).cutFront
  let cap := ((((seed 15 0).stack (seed 14 1)).crystal.cutFront).load (seed 2 0) 3).rot 2
  (release.join cap).rot 3 |>.cutFront

private def fiveBack : WitnessPlan :=
  let alternating := (((seed 14 1).stack (seed 15 0)).load (seed 14 1) 3).crystal
  let crystalColumn := ((alternating.rot 1).cutFront.rot 3).cutFront
  let brace := ((seed 8 0).stack (seed 0 8)).load (seed 8 0) 3
  let scaffold := (crystalColumn.join brace).rot 1
  let release := (scaffold.join (((singleCrystal.rot 1).load (seed 2 0) 4).rot 1)).cutFront
  let pinRing := ((seed 2 0).stack (seed 2 0)).stack (seed 3 0) |>.stack (seed 2 1) |>.stack (seed 3 0)
  (release.join (pinRing.rot 2)).rot 3 |>.cutFront |>.rot 2

end WitnessPlan

def witness4l : Skeleton ⟨4, 4, by decide, by decide⟩ := fun z q =>
  match z.val, q.val with
  | 0, 0 | 0, 2 => .P
  | 1, 0 | 2, 1 | 2, 3 => .N
  | 2, 0 => .C
  | _, _ => .empty

def witness5l : Skeleton ⟨4, 5, by decide, by decide⟩ := fun z q =>
  match z.val, q.val with
  | 0, 1 | 0, 2 | 1, 1 | 1, 2 => .P
  | 2, 1 | 2, 2 | 3, 0 | 4, 3 => .N
  | 3, 1 | 4, 0 => .C
  | _, _ => .empty

private theorem witnessPlan_matches (plan : WitnessPlan) (x : Skeleton c)
    (same : ∀ z q, ((plan.run c).map (fun grid => grid z q)) = some (x z q)) : SpatialMake x := by
  cases replay : plan.run c with
  | none =>
    have impossible := same ⟨0, c.heightPositive⟩ ⟨0, c.widthPositive⟩
    simp [replay] at impossible
  | some y =>
    have eq : y = x := by
      funext z q
      simpa [replay] using same z q
    exact eq ▸ plan.run_makes c y replay

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem witness4l_make : SpatialMake witness4l := by
  apply witnessPlan_matches ((WitnessPlan.fourFront.join WitnessPlan.fourBack).pin)
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem witness5l_make : SpatialMake witness5l := by
  apply witnessPlan_matches ((WitnessPlan.fiveFront.join WitnessPlan.fiveBack).pin.pin)
  decide +kernel

private def halfMask (x : Skeleton c) (side : Side) : Skeleton c := fun z q =>
  if side.keeps q then x z q else .empty

private theorem mask_eq_of_confined (x : Skeleton c) (side : Side)
    (confined : ∀ z q, side.keeps q = false → x z q = .empty) : halfMask x side = x := by
  funext z q
  unfold halfMask
  cases keep : side.keeps q with
  | true => rfl
  | false => exact (confined z q keep).symm

private theorem empty_K (c : Config) : K (fun _ _ : _ => Role.empty : Skeleton c) := by
  apply grounded_controllable
  apply solid_columns_grounded
  intro z q positive present
  exact False.elim (present rfl)

private theorem rootFamily_has_split {positive : 0 < H} (x : Skeleton ⟨4, H, by decide, positive⟩)
    (root : RootFamily x) (crystal : ∃ z q, x z q = .C) (notTight : ¬ TailNormal.Tight x) :
    ∃ k, K (halfMask (rotate x k) .front) ∧ K (halfMask (rotate x k) .back) := by
  rcases root with base | tight | ⟨k, half, made⟩ | ⟨a, b, k, _, _, _, _, eq⟩
  · obtain ⟨z, q, cell⟩ := crystal
    rcases base.2 z q with empty | ordinary
    · exact False.elim (Role.noConfusion (cell.symm.trans empty))
    · exact False.elim (Role.noConfusion (cell.symm.trans ordinary.2))
  · exact False.elim (notTight tight)
  · have outOfFront : ∀ q : Fin 4, Side.front.keeps q = false → 2 ≤ q.val := by decide +kernel
    have inBack : ∀ q : Fin 4, Side.back.keeps q = true → 2 ≤ q.val := by decide +kernel
    have front : halfMask (rotate x k) .front = rotate x k :=
      mask_eq_of_confined _ _ (fun z q off => half.2 z q (outOfFront q off))
    have back : halfMask (rotate x k) .back = fun _ _ => .empty := by
      funext z q
      unfold halfMask
      cases keep : Side.back.keeps q with
      | false => rfl
      | true => exact half.2 z q (inBack q keep)
    refine ⟨k, ?_, ?_⟩
    · rw [front]
      exact controllable_rotate x k (four_closure_K rfl x made)
    · rw [back]
      exact empty_K _
  · let other := rotate b 2
    let whole := swap spatial a other .front
    have aligned : rotate x (4 - k % 4) = whole := by
      rw [eq]
      exact rotate_cancel whole k
    have front : halfMask whole .front = cut spatial a .front := by
      funext z q
      unfold halfMask
      cases keep : Side.front.keeps q with
      | true =>
        simp only [ite_true, whole, swap, mergeHalves, keep]
      | false => exact (cut_spatial_confined a .front z q keep).symm
    have back : halfMask whole .back = cut spatial other .back := by
      have complement : ∀ q : Fin 4, Side.front.keeps q = !Side.back.keeps q := by decide +kernel
      funext z q
      change (if Side.back.keeps q then (if Side.front.keeps q then cut spatial a .front z q
        else cut spatial other .back z q) else .empty) = cut spatial other .back z q
      rw [complement q]
      cases keep : Side.back.keeps q with
      | true => rfl
      | false => exact (cut_spatial_confined other .back z q keep).symm
    refine ⟨4 - k % 4, ?_, ?_⟩
    · rw [aligned, front]
      exact four_cut_K a rfl .front
    · rw [aligned, back]
      exact four_cut_K other rfl .back

private def prefixAt (target : Skeleton ⟨4, H, by decide, positive⟩)
    (a b d e : Fin (H + 1)) : Skeleton ⟨4, H, by decide, positive⟩ := fun z q =>
  let cutoff := match q.val with | 0 => a | 1 => b | 2 => d | _ => e
  if z.val < cutoff.val then target z q else .empty

private theorem prefixAt_complete {positive : 0 < H} {r target : Skeleton ⟨4, H, by decide, positive⟩}
    (pref : ColumnPrefix r target) : ∃ a b d e, r = prefixAt target a b d e := by
  let q0 : Fin 4 := ⟨0, by decide⟩
  let q1 : Fin 4 := ⟨1, by decide⟩
  let q2 : Fin 4 := ⟨2, by decide⟩
  let q3 : Fin 4 := ⟨3, by decide⟩
  obtain ⟨a, ha, row0, _⟩ := pref q0
  obtain ⟨b, hb, row1, _⟩ := pref q1
  obtain ⟨d, hd, row2, _⟩ := pref q2
  obtain ⟨e, he, row3, _⟩ := pref q3
  refine ⟨⟨a, Nat.lt_succ_of_le ha⟩, ⟨b, Nat.lt_succ_of_le hb⟩,
    ⟨d, Nat.lt_succ_of_le hd⟩, ⟨e, Nat.lt_succ_of_le he⟩, ?_⟩
  funext z q
  have columns : ∀ q : Fin 4, q = q0 ∨ q = q1 ∨ q = q2 ∨ q = q3 := by decide +kernel
  rcases columns q with eq | eq | eq | eq <;> subst q
  · exact row0 z
  · exact row1 z
  · exact row2 z
  · exact row3 z

private def appendAndSplit (r target : Skeleton ⟨4, H, by decide, positive⟩) : Bool :=
  let cap := (⟨4, H, by decide, positive⟩ : Config).H
  let raw := Grid.raw Role.empty target
  let retained := (occupied raw cap).all fun s =>
    raw s != .C || Grid.raw Role.empty r s == .C
  let supported := (adhesionGroups (deltaRaw r target) cap).all fun g => g.any fun p =>
    p.z == 0 || raw {p with z := p.z - 1} != .empty
  let split := (List.range 4).any fun k =>
    controllable (halfMask (rotate r k) .front) && controllable (halfMask (rotate r k) .back)
  retained && supported && split

private theorem appendAndSplit_of_root {positive : 0 < H} {r target : Skeleton ⟨4, H, by decide, positive⟩}
    (append : AppendableDelta r target) (root : RootFamily r) (crystal : ∃ z q, r z q = .C)
    (needle : ∃ z q, r z q = .P) : appendAndSplit r target = true := by
  unfold appendAndSplit
  apply Bool.and_eq_true_iff.mpr
  refine ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · apply List.all_eq_true.mpr
    intro p hp
    by_cases material : Grid.raw Role.empty target p = .C
    · have live : Grid.raw Role.empty r p ≠ .empty := by
        intro vacant
        exact append.2.1 p (by simp [deltaRaw, vacant, material])
      have kept := columnPrefix_keeps append.1 p live
      simp [material, ← kept]
    · simp [material]
  · apply List.all_eq_true.mpr
    intro g hg
    obtain ⟨p, hp, supported⟩ := append.2.2 g hg
    exact List.any_eq_true.mpr ⟨p, hp, by rcases supported with zero | live <;> simp [*]⟩
  · have notTight : ¬ TailNormal.Tight r := by
      intro tight
      obtain ⟨z, q, cell⟩ := needle
      obtain ⟨cap, _, col⟩ := tight.2 q
      by_cases inside : z.val < cap
      · rcases (col z).1 inside with n | c
        · exact Role.noConfusion (cell.symm.trans n)
        · exact Role.noConfusion (cell.symm.trans c)
      · exact Role.noConfusion (cell.symm.trans ((col z).2 (Nat.le_of_not_gt inside)))
    obtain ⟨k, front, back⟩ := rootFamily_has_split r root crystal notTight
    have modded : rotate r (k % 4) = rotate r k := by
      funext z q
      unfold rotate
      congr 1
      apply Fin.ext
      change (q.val + 4 - (k % 4) % 4) % 4 = (q.val + 4 - k % 4) % 4
      simp
    exact List.any_eq_true.mpr ⟨k % 4, List.mem_range.mpr (Nat.mod_lt _ (by decide)),
      by rw [modded]; exact Bool.and_eq_true_iff.mpr ⟨front, back⟩⟩

private theorem zero_tail_excluded_by_scan {positive : 0 < H}
    (target : Skeleton ⟨4, H, by decide, positive⟩)
    (crystalZ pinZ : Fin H) (q : Fin 4) (higher : pinZ.val < crystalZ.val)
    (crystal : target crystalZ q = .C) (needle : target pinZ q = .P)
    (rejected : ∀ a b d e, appendAndSplit (prefixAt target a b d e) target = false) :
    ¬ ∃ r, RootFamily r ∧ SpatialMake r ∧ TailForm r target 0 := by
  rintro ⟨r, root, made, tail⟩
  cases tail with
  | zero chain =>
    have append := (stackAppend_iff_appendable r target (four_closure_K rfl r made)).mp chain
    obtain ⟨cut, _, cells, contains⟩ := append.1 q
    have retained := contains crystalZ crystal
    have rootCrystal : r crystalZ q = .C := by rw [cells, ite_eq_left retained, crystal]
    have rootNeedle : r pinZ q = .P := by rw [cells, ite_eq_left (Nat.lt_trans higher retained), needle]
    have accepted := appendAndSplit_of_root append root ⟨_, _, rootCrystal⟩ ⟨_, _, rootNeedle⟩
    obtain ⟨a, b, d, e, eq⟩ := prefixAt_complete append.1
    rw [eq, rejected] at accepted
    contradiction

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2500000 in
theorem witness4l_no_zero_pin : ¬ ∃ r, RootFamily r ∧ SpatialMake r ∧ TailForm r witness4l 0 := by
  apply zero_tail_excluded_by_scan witness4l ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
    (by decide) (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem witness5l_no_zero_pin : ¬ ∃ r, RootFamily r ∧ SpatialMake r ∧ TailForm r witness5l 0 := by
  apply zero_tail_excluded_by_scan witness5l ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
    (by decide) (by decide) (by decide)
  decide +kernel

private theorem no_control_above_empty_row (x : Skeleton c) (vacant : ∀ q, Grid.raw .empty x ⟨1, q⟩ = .empty)
    (noPins : ∀ p, Grid.raw .empty x p ≠ .P) {p : Site c.n}
    (high : 2 ≤ p.z) (live : p ∈ occupied (Grid.raw .empty x) c.H) : ¬ K x := by
  intro controls
  let raw := Grid.raw Role.empty x
  let domain := occupied raw c.H
  have path := controllable_walk_in x controls raw c.H (fun _ mem => ⟨mem, rfl⟩) live
  clear live
  induction path with
  | @seed a ha seed =>
    rcases Bool.or_eq_true_iff.mp seed with ground | pin
    · have zero : a.z = 0 := beq_iff_eq.mp ground
      omega
    · exact noPins a (beq_iff_eq.mp (Bool.and_eq_true_iff.mp pin).2)
  | @step a b ha edge next ih =>
    apply ih
    have step : a.z ≤ b.z + 1 := by
      rcases Bool.or_eq_true_iff.mp edge with h | h
      · simp only [connected, Bool.or_eq_true_iff, Bool.and_eq_true_iff, beq_iff_eq] at h
        rcases h with ⟨_, h | h⟩ | ⟨_, _⟩
        · omega
        · omega
        · omega
      · have down : a.z = b.z + 1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
        omega
    by_cases atGap : b.z = 1
    · have nonempty := ((occupied_iff _ _ _).mp (reaches_domain next)).2
      have eq : b = ⟨1, b.q⟩ := by cases b; simp_all
      exact False.elim (nonempty (eq ▸ vacant b.q))
    · omega

theorem ex21_no_zero_tail {H : Nat} (enough : 3 ≤ H) :
    ¬ ∃ r, RootFamily r ∧ SpatialMake r ∧ TailForm r (ex21 enough) 0 := by
  rintro ⟨r, root, made, tail⟩
  cases tail with
  | zero chain =>
    let c : Config := ⟨4, H, by decide, by omega⟩
    let z1 : Fin H := ⟨1, by omega⟩
    let z2 : Fin H := ⟨2, by omega⟩
    let q0 : Fin 4 := ⟨0, by decide⟩
    let q2 : Fin 4 := ⟨2, by decide⟩
    have pref := stackAppend_columnPrefix (four_closure_K rfl r made) chain
    obtain ⟨cutoff, _, cells, retain⟩ := pref q0
    have keeps := retain z2 (by rfl)
    have crystal : r z2 q0 = .C := by rw [cells, ite_eq_left keeps]; rfl
    have gap : r z1 q0 = .empty := by
      rw [cells, ite_eq_left (Nat.lt_trans (by change 1 < 2; decide) keeps)]
      rfl
    have notTight : ¬ TailNormal.Tight r := by
      intro tight
      obtain ⟨cap, _, col⟩ := tight.2 q0
      have below : z2.val < cap := by
        by_cases h : z2.val < cap
        · exact h
        · exact False.elim (Role.noConfusion (crystal.symm.trans ((col z2).2 (Nat.le_of_not_gt h))))
      rcases (col z1).1 (Nat.lt_trans (by change 1 < 2; decide) below) with n | crystal
      · exact Role.noConfusion (gap.symm.trans n)
      · exact Role.noConfusion (gap.symm.trans crystal)
    obtain ⟨k, left, right⟩ := rootFamily_has_split r root ⟨z2, q0, crystal⟩ notTight
    let first : Fin 4 := turnCol (c := c) q0 k
    let opposite : Fin 4 := turnCol (c := c) q2 k
    have separated : ∀ side : Side, side.keeps first = true → side.keeps opposite = false := by
      intro side kept
      have fourCases : ∀ (t : Fin 4) (s : Side),
          s.keeps (⟨t.val, t.isLt⟩ : Fin 4) = true →
          s.keeps (⟨(2 + t.val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = false := by
        intro t s
        cases s <;> revert t <;> decide +kernel
      have chosen := fourCases ⟨k % 4, Nat.mod_lt _ (by decide)⟩ side
      have firstEq : (⟨k % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = first := by
        apply Fin.ext
        change k % 4 = (0 + k % 4) % 4
        simp
      exact chosen (firstEq.symm ▸ kept)
    have bad (side : Side) (kept : side.keeps first = true) : ¬ K (halfMask (rotate r k) side) := by
      let mask := halfMask (rotate r k) side
      have atCrystal : mask z2 first = .C := by
        unfold mask halfMask
        rw [ite_eq_left kept]
        change r z2 (unturnCol (turnCol (c := c) q0 k) k) = .C
        rwa [unturn_turn]
      have rowEmpty (q : Fin 4) : mask z1 q = .empty := by
        unfold mask halfMask
        split
        · rename_i keep
          let original := unturnCol (c := c) q k
          have outside : original.val ≠ 2 := by
            intro eq
            have eqCol : original = q2 := Fin.ext eq
            have turn := congrArg (fun p => turnCol (c := c) p k) eqCol
            change turnCol (c := c) (unturnCol (c := c) q k) k = opposite at turn
            rw [turn_unturn] at turn
            rw [turn, separated side kept] at keep
            contradiction
          change r z1 original = .empty
          obtain ⟨_, _, row, _⟩ := pref original
          rw [row]
          have target : ex21 enough z1 original = .empty := by
            simp [ex21, z1]
            split <;> simp_all
          simp [target]
        · rfl
      have pins (p : Site 4) : Grid.raw .empty mask p ≠ .P := by
        by_cases inside : p.z < H
        · simp only [Grid.raw, inside, dite_true, mask, halfMask]
          split
          · change r ⟨p.z, inside⟩ (unturnCol (c := c) p.q k) ≠ .P
            obtain ⟨_, _, row, _⟩ := pref (unturnCol (c := c) p.q k)
            rw [row]
            split
            · unfold ex21
              split <;> decide
            · decide
          · decide
        · simp [Grid.raw, inside]
      have emptyRaw (q : Fin 4) : Grid.raw .empty mask ⟨1, q⟩ = .empty := by
        have bound : 1 < H := by omega
        simpa [Grid.raw, bound] using rowEmpty q
      let p : Site 4 := ⟨2, first⟩
      have bound : 2 < H := by omega
      have live : p ∈ occupied (Grid.raw .empty mask) H :=
        (occupied_iff _ _ _).mpr ⟨bound, by
          simp only [p, Grid.raw, bound, dite_true]
          change mask z2 first ≠ .empty
          rw [atCrystal]
          decide⟩
      exact no_control_above_empty_row mask emptyRaw pins (p := p) (Nat.le_refl 2) live
    cases keep : Side.front.keeps first with
    | true => exact bad .front keep left
    | false =>
      have complement : ∀ q : Fin 4, Side.front.keeps q = false → Side.back.keeps q = true := by decide +kernel
      exact bad .back (complement first keep) right

/-- Isolate the final Pin and move only the rotations in the Stack suffix. -/
theorem spatialMake_four_last_append {positive : 0 < H} (x : Skeleton ⟨4, H, by decide, positive⟩)
    (made : SpatialMake x) : ∃ r, SpatialMake r ∧ StackAppend r x ∧
      (RootFamily r ∨ ∃ y k, SpatialMake y ∧ r = rotate (pin spatial y) k) := by
  induction made with
  | @base x base => exact ⟨x, .base base, .refl, Or.inl (Or.inl base)⟩
  | @unary y op before used ih =>
    cases op with
    | paint _ => exact ih
    | crystallize color => exact ⟨_, .unary (.crystallize color) before used, .refl,
        Or.inl (Or.inr (Or.inl (crystallize_tight y (made_nonempty before) color)))⟩
    | cut side => exact ⟨_, .unary (.cut side) before used, .refl,
        Or.inl (four_cut_rootFamily y before side used)⟩
    | pin => exact ⟨_, .unary .pin before used, .refl, Or.inr ⟨y, 0, before, (rotate_zero_four _).symm⟩⟩
    | rotate turns =>
      obtain ⟨r, rMade, chain, root | ⟨start, k, startMade, eq⟩⟩ := ih
      · exact ⟨rotate r turns, .unary (.rotate turns) rMade (nonempty_rotate _ _ (made_nonempty rMade)),
          stackAppend_rotate_of_K (four_closure_K rfl r rMade) chain turns,
          Or.inl (rootFamily_rotate_four r root turns)⟩
      · exact ⟨rotate r turns, .unary (.rotate turns) rMade (nonempty_rotate _ _ (made_nonempty rMade)),
          stackAppend_rotate_of_K (four_closure_K rfl r rMade) chain turns,
          Or.inr ⟨start, k + turns, startMade, by rw [eq, rotate_comp_four]⟩⟩
  | @binary a b op beforeA beforeB used ihA _ =>
    cases op with
    | swap side => exact ⟨_, .binary (.swap side) beforeA beforeB used, .refl,
        Or.inl (four_swap_rootFamily a b beforeA beforeB side used)⟩
    | stack =>
      obtain ⟨r, rMade, chain, root⟩ := ihA
      have controls := four_closure_K rfl a beforeA
      have extension := (stackAppend_iff_appendable _ _ controls).mpr (appendableDelta_stack a b controls)
      exact ⟨r, rMade, stackAppend_trans chain extension, root⟩

theorem ex21_not_make {H : Nat} (enough : 3 ≤ H) : ¬ SpatialMake (ex21 enough) := by
  intro made
  obtain ⟨r, rMade, chain, root | ⟨y, k, _, eq⟩⟩ := spatialMake_four_last_append _ made
  · exact ex21_no_zero_tail enough ⟨r, root, rMade, .zero chain⟩
  · let c : Config := ⟨4, H, by decide, by omega⟩
    let q : Fin 4 := ⟨0, by decide⟩
    let z0 : Fin H := ⟨0, by omega⟩
    let z2 : Fin H := ⟨2, by omega⟩
    have pref := stackAppend_columnPrefix (four_closure_K rfl r rMade) chain
    obtain ⟨_, _, row, retain⟩ := pref q
    have kept := retain z2 (by rfl)
    have high : r z2 q = .C := by rw [row, ite_eq_left kept]; rfl
    have low : r z0 q = .N := by
      rw [row, ite_eq_left (Nat.lt_trans (by change 0 < 2; decide) kept)]
      rfl
    rw [eq] at low high
    exact pin_ground_ordinary_excludes_level_two_crystal y z2.isLt (unturnCol (c := c) q k) low high

theorem ex21_strict_gap {H : Nat} (enough : 3 ≤ H) :
    K (ex21 enough) ∧ A (ex21 enough) ∧ ¬ SpatialMake (ex21 enough) :=
  ⟨(ex21_in_K_and_A enough).1, (ex21_in_K_and_A enough).2, ex21_not_make enough⟩

-- Column capacity below a surviving crystal.

private def ordinaryLevels (raw : Raw n Role) (q : Fin n) (top : Nat) : List Nat :=
  (List.range top).filter (fun z => raw ⟨z, q⟩ == .N)

/-- Number of ordinary cells strictly below the selected crystal layer. -/
def ordinaryBelow (x : Skeleton c) (z : Fin c.H) (q : Fin c.n) : Nat :=
  (ordinaryLevels (Grid.raw .empty x) q z.val).length

/-- Charge one extra slot when the column has a hole below the selected crystal layer. -/
def holeBelow (x : Skeleton c) (z : Fin c.H) (q : Fin c.n) : Nat :=
  if (List.range z.val).any (fun t => Grid.raw .empty x ⟨t, q⟩ == .empty) then 1 else 0

private def NeedleOrOrdinary (r : Role) : Prop := r = .P ∨ r = .N

private theorem site_eq_of_coords {a b : Site n} (row : a.z = b.z) (col : a.q = b.q) : a = b := by
  cases a
  cases b
  simp only [Site.mk.injEq]
  exact ⟨row, col⟩

private theorem length_le_of_index_injection (a b : List Nat) (nodup : a.Nodup)
    (map : Nat → Nat) (image : ∀ t ∈ a, map t ∈ b)
    (injective : ∀ s ∈ a, ∀ t ∈ a, map s = map t → s = t) : a.length ≤ b.length := by
  have unique : (a.map map).Nodup := List.pairwise_map.mpr
    (nodup.imp_of_mem (fun hs ht ne same => ne (injective _ hs _ ht same)))
  simpa using unique.length_le_of_subset (show a.map map ⊆ b from fun _ hs => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
    exact image x hx)

private theorem collapse_ordinary_below_le (c : Config) (input : Raw c.n Role) (height : Nat)
    (z : Fin c.H) (q : Fin c.n) (crystal : collapse c .empty id input height [] z q = .C) :
    ordinaryBelow (collapse c .empty id input height []) z q ≤ (ordinaryLevels input q z.val).length := by
  classical
  let result := Grid.raw Role.empty (collapse c .empty id input height [])
  let levels := ordinaryLevels result q z.val
  let anchor : Site c.n := ⟨z.val, q⟩
  have hiLive : anchor ∈ occupied result c.H := (occupied_iff _ _ _).mpr ⟨z.isLt, by
    simp [result, anchor, Grid.raw, z.isLt, crystal]⟩
  obtain ⟨oldCrystal, anchorPair⟩ := collapse_has_origin c input height hiLive
  have originCrystal : input oldCrystal = .C := by
    rw [← (collapse_read_origin c input height anchorPair z.isLt).2]
    simp [anchor, Grid.raw, z.isLt, crystal]
  have stays := settlement_crystal_fixed input height [] anchorPair originCrystal
  subst oldCrystal
  have source (i : Nat) (hi : i ∈ levels) :
      ∃ s : Site c.n, (⟨i, q⟩, s) ∈ settlement input height [] ∧ s.q = q ∧ s.z < z.val ∧ input s = .N := by
    obtain ⟨low, ordinary⟩ := List.mem_filter.mp hi
    have below : i < z.val := List.mem_range.mp low
    have within := Nat.lt_trans below z.isLt
    have live : (⟨i, q⟩ : Site c.n) ∈ occupied result c.H := (occupied_iff _ _ _).mpr
      ⟨within, by have material : result ⟨i, q⟩ = .N := beq_iff_eq.mp ordinary; simp [material]⟩
    obtain ⟨s, pair⟩ := collapse_has_origin c input height live
    exact ⟨s, pair, (settlement_column _ _ _ pair).symm,
      settlement_reflects_column_order _ _ _ pair anchorPair rfl below,
      (collapse_read_origin c input height pair within).2.symm.trans (beq_iff_eq.mp ordinary)⟩
  let read (i : Nat) : Site c.n := if h : i ∈ levels then Classical.choose (source i h) else ⟨0, q⟩
  have readSpec (i : Nat) (hi : i ∈ levels) := by
    have info := Classical.choose_spec (source i hi)
    have eq : read i = Classical.choose (source i hi) := dite_eq_left hi
    exact eq.symm ▸ info
  apply length_le_of_index_injection levels (ordinaryLevels input q z.val)
    (List.nodup_range.filter _) (fun i => (read i).z)
  · intro i hi
    obtain ⟨_, col, low, n⟩ := readSpec i hi
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr low, beq_iff_eq.mpr ?_⟩
    have eq : read i = ⟨(read i).z, q⟩ := site_eq_of_coords rfl col
    exact eq ▸ n
  · intro a ha b hb same
    have one := (readSpec a ha).1
    have two := (readSpec b hb).1
    have cols := (readSpec a ha).2.1.trans (readSpec b hb).2.1.symm
    have eq : read a = read b := site_eq_of_coords same cols
    have dest := settlement_unique_destination input height [] one (eq.symm ▸ two)
    exact congrArg Site.z dest

private theorem collapse_keeps_packed_column (c : Config) (input : Raw c.n Role) (height top : Nat)
    (q : Fin c.n) (inside : top ≤ c.H) (fits : c.H ≤ height)
    (packed : ∀ i < top, NeedleOrOrdinary (input ⟨i, q⟩)) (i : Nat) (below : i < top) :
    Grid.raw .empty (collapse c .empty id input height []) ⟨i, q⟩ = input ⟨i, q⟩ := by
  have stationary (i : Nat) (below : i < top) :
      ((⟨i, q⟩ : Site c.n), ⟨i, q⟩) ∈ settlement input height [] := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      let p : Site c.n := ⟨i, q⟩
      have live : p ∈ occupied input height := (occupied_iff _ _ _).mpr ⟨by change i < height; omega, by
        rcases packed i below with role | role <;> simp [p, role]⟩
      have notCrystal : input p ≠ .C := by rcases packed i below with role | role <;> simp [p, role]
      obtain ⟨d, pair⟩ := settlement_noncrystal_origin input height [] live notCrystal (by simp)
      have col : d.q = q := settlement_column input height [] pair
      have atMost : d.z ≤ i := settlement_nonascending _ _ _ pair
      by_cases less : d.z < i
      · have fixed := ih d.z less (Nat.lt_trans less below)
        have eq : d = ⟨d.z, q⟩ := by cases d; simp_all
        have same := settlement_unique_origin input height [] (eq ▸ pair) fixed
        exact False.elim ((Nat.ne_of_lt less) (congrArg Site.z same).symm)
      · have eq : d = ⟨i, q⟩ := site_eq_of_coords (Nat.le_antisymm atMost (Nat.le_of_not_gt less)) col
        simpa only [eq, p] using pair
  exact (collapse_read_origin c input height (stationary i below) (by change i < c.H; omega)).2

private theorem stack_below_crystal (lower upper : Skeleton c) (z : Fin c.H) (q : Fin c.n)
    (crystal : stack spatial lower upper z q = .C) :
    ordinaryBelow (stack spatial lower upper) z q ≤ ordinaryBelow lower z q ∧
      ((∀ i < z.val, NeedleOrOrdinary (Grid.raw .empty lower ⟨i, q⟩)) →
        ∀ i < z.val, NeedleOrOrdinary (Grid.raw .empty (stack spatial lower upper) ⟨i, q⟩)) := by
  let input := stackInput spatial lower upper
  let height := 2 * c.H + 1
  have same (i : Nat) (below : i < z.val) : input ⟨i, q⟩ = Grid.raw .empty lower ⟨i, q⟩ := by
    have low : i < c.H + 1 := by have bound := z.isLt; omega
    exact ite_eq_left low
  have levels : ordinaryLevels input q z.val = ordinaryLevels (Grid.raw .empty lower) q z.val := by
    apply List.filter_congr
    intro i hi
    rw [same i (List.mem_range.mp hi)]
  refine ⟨?_, ?_⟩
  · have bound := collapse_ordinary_below_le c input height z q crystal
    rw [levels] at bound
    exact bound
  · intro packed i hi
    have value := collapse_keeps_packed_column c input height z.val q (Nat.le_of_lt z.isLt)
      (by dsimp [height]; omega) (fun j hj => by rw [same j hj]; exact packed j hj) i hi
    rw [same i hi] at value
    change NeedleOrOrdinary (Grid.raw .empty (collapse c .empty id input height []) ⟨i, q⟩)
    rw [value]
    exact packed i hi

private theorem stackAppend_below_crystal {r x : Skeleton c} (chain : StackAppend r x)
    (z : Fin c.H) (q : Fin c.n) (crystal : x z q = .C) :
    ordinaryBelow x z q ≤ ordinaryBelow r z q ∧
      ((∀ i < z.val, NeedleOrOrdinary (Grid.raw .empty r ⟨i, q⟩)) →
        ∀ i < z.val, NeedleOrOrdinary (Grid.raw .empty x ⟨i, q⟩)) := by
  induction chain with
  | refl => exact ⟨Nat.le_refl _, id⟩
  | @step lower upper before feed live ih =>
    have old : lower z q = .C := (stack_crystal_from_lower spatial (by decide) lower upper z q crystal).symm.trans crystal
    have prior := ih old
    have next := stack_below_crystal lower upper z q crystal
    exact ⟨Nat.le_trans next.1 prior.1, fun h => next.2 (prior.2 h)⟩

private theorem pinInput_keeps_noncrystal (x : Skeleton c) (p : Site c.n)
    (below : p.z < c.H - 1) (material : Grid.raw .empty x p ≠ .C) :
    pinInput spatial x {p with z := p.z + 1} = Grid.raw .empty x p := by
  let raw := Grid.raw Role.empty x
  have intact : (pinBroken c raw).any (·.contains p) = false := by
    cases hit : (pinBroken c raw).any (·.contains p) with
    | false => rfl
    | true =>
      obtain ⟨g, hg, hp⟩ := List.any_eq_true.mp hit
      exact False.elim (material (fusionGroups_sites_crystal raw c.H (List.mem_filter.mp hg).1 (by simpa using hp)))
  cases p with
  | mk z q =>
    change (if z < c.H - 1 && !(pinBroken c raw).any (·.contains ⟨z, q⟩) then
      raw ⟨z, q⟩ else .empty) = raw ⟨z, q⟩
    rw [intact]
    exact ite_eq_left (by simpa using below)

private theorem pin_below_crystal (x : Skeleton c) (z : Fin c.H) (q : Fin c.n)
    (crystal : pin spatial x z q = .C) :
    ∃ (old : Fin c.H), old.val + 1 = z.val ∧ x old q = .C ∧
      ordinaryBelow (pin spatial x) z q ≤ ordinaryBelow x old q ∧
      ((∀ i < old.val, NeedleOrOrdinary (Grid.raw .empty x ⟨i, q⟩)) →
        ∀ i < z.val, NeedleOrOrdinary (Grid.raw .empty (pin spatial x) ⟨i, q⟩)) := by
  let input := pinInput spatial x
  let raw := Grid.raw Role.empty x
  have atRole : Grid.raw Role.empty (pin spatial x) ⟨z.val, q⟩ = .C := by
    simp [Grid.raw, z.isLt, crystal]
  obtain ⟨nonzero, previous⟩ := pin_crystal_origin x ⟨z.val, q⟩ z.isLt atRole
  change 0 < z.val at nonzero
  let old : Fin c.H := ⟨z.val - 1, by have h := z.isLt; omega⟩
  have shift : old.val + 1 = z.val := by dsimp [old]; omega
  have oldCrystal : x old q = .C := by simpa [raw, Grid.raw, old.isLt, old] using previous
  refine ⟨old, shift, oldCrystal, ?_, ?_⟩
  · apply Nat.le_trans (collapse_ordinary_below_le c input c.H z q crystal)
    apply length_le_of_index_injection (ordinaryLevels input q z.val) (ordinaryLevels raw q old.val)
      (List.nodup_range.filter _) (fun i => i - 1)
    · intro i hi
      obtain ⟨low, role⟩ := List.mem_filter.mp hi
      have level : i < z.val := List.mem_range.mp low
      have n : input ⟨i, q⟩ = .N := beq_iff_eq.mp role
      cases i with
      | zero =>
        change (if raw ⟨0, q⟩ != .empty then Role.P else .empty) = .N at n
        split at n <;> contradiction
      | succ i =>
        change (if i < c.H - 1 && !(pinBroken c raw).any (·.contains ⟨i, q⟩) then
          raw ⟨i, q⟩ else .empty) = .N at n
        split at n
        · exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), beq_iff_eq.mpr n⟩
        · contradiction
    · have positive (i : Nat) (hi : i ∈ ordinaryLevels input q z.val) : 0 < i := by
        cases i with
        | succ i => exact Nat.succ_pos _
        | zero =>
          have n : input ⟨0, q⟩ = .N := beq_iff_eq.mp (List.mem_filter.mp hi).2
          change (if raw ⟨0, q⟩ != .empty then Role.P else .empty) = .N at n
          split at n <;> contradiction
      intro i hi j hj same
      have ip := positive i hi
      have jp := positive j hj
      omega
  · intro packed i hi
    have lowPacked : ∀ t < z.val, NeedleOrOrdinary (input ⟨t, q⟩) := by
      intro t ht
      cases t with
      | zero =>
        have live : raw ⟨0, q⟩ ≠ .empty := by
          by_cases ground : old.val = 0
          · have here : (⟨0, c.heightPositive⟩ : Fin c.H) = old := Fin.ext ground.symm
            simp [raw, Grid.raw, c.heightPositive, here, oldCrystal]
          · change Grid.raw .empty x ⟨0, q⟩ ≠ .empty
            rcases packed 0 (Nat.pos_of_ne_zero ground) with pin | ordinary
            · simp [pin]
            · simp [ordinary]
        left
        change (if raw ⟨0, q⟩ != .empty then Role.P else .empty) = .P
        simp [live]
      | succ t =>
        have earlier : t < old.val := by omega
        have safe : (⟨t, q⟩ : Site c.n).z < c.H - 1 := by
          change t < c.H - 1
          have bound := z.isLt
          omega
        have nonCrystal : raw ⟨t, q⟩ ≠ .C := by
          change Grid.raw .empty x ⟨t, q⟩ ≠ .C
          rcases packed t earlier with pin | ordinary
          · simp [pin]
          · simp [ordinary]
        change NeedleOrOrdinary (pinInput spatial x ({ (⟨t, q⟩ : Site c.n) with z := t + 1 }))
        rw [pinInput_keeps_noncrystal x _ safe nonCrystal]
        exact packed t earlier
    change NeedleOrOrdinary (Grid.raw .empty (collapse c .empty id input c.H []) ⟨i, q⟩)
    rw [collapse_keeps_packed_column c input c.H z.val q (Nat.le_of_lt z.isLt) (Nat.le_refl _) lowPacked i hi]
    exact lowPacked i hi

private theorem tailForm_column_resources {r x : Skeleton c} (tail : TailForm r x k)
    (z : Fin c.H) (q : Fin c.n) (crystal : x z q = .C) :
    k + ordinaryBelow x z q ≤ z.val ∧
      (k + ordinaryBelow x z q = z.val → ∀ i < z.val, NeedleOrOrdinary (Grid.raw .empty x ⟨i, q⟩)) := by
  induction tail generalizing z with
  | @zero result _ =>
    have cap : ordinaryBelow result z q ≤ z.val := by
      simpa [ordinaryBelow, ordinaryLevels] using List.length_filter_le
        (fun i => Grid.raw Role.empty result ⟨i, q⟩ == .N) (List.range z.val)
    refine ⟨by omega, ?_⟩
    intro eq i hi
    right
    apply beq_iff_eq.mp
    apply (List.length_filter_eq_length_iff.mp ?_) i (List.mem_range.mpr hi)
    simpa [ordinaryBelow, ordinaryLevels] using eq
  | @step y m x prior chain ih =>
    have lifted := stackAppend_crystal_source chain z q crystal
    obtain ⟨old, shift, oldCrystal, lePin, packedPin⟩ := pin_below_crystal y z q lifted
    have leStack := stackAppend_below_crystal chain z q crystal
    have oldBudget := ih old oldCrystal
    refine ⟨by omega, ?_⟩
    intro saturated
    have priorSaturated : m + ordinaryBelow y old q = old.val := by omega
    exact leStack.2 (packedPin (oldBudget.2 priorSaturated))

/-- The bound applies to every surviving crystal, in particular to the lowest in each column. -/
theorem tailForm_pin_le_column_cap {r x : Skeleton c} (tail : TailForm r x k)
    (z : Fin c.H) (q : Fin c.n) (crystal : x z q = .C) :
    k ≤ z.val - ordinaryBelow x z q - holeBelow x z q := by
  obtain ⟨bound, saturated⟩ := tailForm_column_resources tail z q crystal
  unfold holeBelow
  split
  · rename_i holes
    obtain ⟨t, ht, vacant⟩ := List.any_eq_true.mp holes
    have strict : k + ordinaryBelow x z q < z.val := by
      apply Nat.lt_of_le_of_ne bound
      intro equal
      rcases saturated equal t (List.mem_range.mp ht) with pin | ordinary
      · exact Role.noConfusion ((beq_iff_eq.mp vacant).symm.trans pin)
      · exact Role.noConfusion ((beq_iff_eq.mp vacant).symm.trans ordinary)
    omega
  · omega

-- Independent ground support through the layer indexed by the tail pin count.

private def clockView (raw : Raw c.n Role) (top : Nat) : Skeleton c := fun z q =>
  if z.val ≤ top && raw ⟨z.val, q⟩ != .C then raw ⟨z.val, q⟩ else .empty

/-- The ordinary and pin cells through the layer indexed by the number of tail pins. -/
def pinClockPrefix (x : Skeleton c) (top : Nat) : Skeleton c := clockView (Grid.raw .empty x) top

private theorem raw_clockView (raw : Raw c.n Role) (top : Nat) (within : top < c.H) (p : Site c.n) :
    Grid.raw .empty (clockView raw top : Skeleton c) p =
      if p.z ≤ top && raw p != .C then raw p else .empty := by
  by_cases low : p.z < c.H
  · simp [Grid.raw, low, clockView]
  · have above : ¬ p.z ≤ top := by omega
    simp [Grid.raw, low, above]

private theorem clockView_live (raw : Raw c.n Role) (top : Nat) (cap : top < c.H) (p : Site c.n) :
    p ∈ occupied (Grid.raw .empty (clockView raw top : Skeleton c)) c.H ↔
      p.z ≤ top ∧ raw p ≠ .C ∧ raw p ≠ .empty := by
  rw [occupied_iff, raw_clockView raw top cap]
  by_cases low : p.z ≤ top
  · have inside := Nat.lt_of_le_of_lt low cap
    by_cases noCrystal : raw p ≠ .C <;> simp [low, noCrystal, inside]
  · simp [low]

private theorem clockView_value (raw : Raw c.n Role) (top : Nat) (cap : top < c.H) (p : Site c.n)
    (low : p.z ≤ top) (noCrystal : raw p ≠ .C) :
    Grid.raw .empty (clockView raw top : Skeleton c) p = raw p := by
  rw [raw_clockView raw top cap]
  simp [low, noCrystal]

private theorem clockView_closed (raw : Raw c.n Role) (height top : Nat) (cap : top < c.H)
    (fits : c.H ≤ height) (ground : G (clockView raw top : Skeleton c)) :
    SupportClosed raw height (occupied (Grid.raw .empty (clockView raw top : Skeleton c)) c.H) := by
  let initial : Skeleton c := clockView raw top
  let view := Grid.raw Role.empty initial
  let U := occupied view c.H
  have agrees (p : Site c.n) (hp : p ∈ U) : view p = raw p := by
    obtain ⟨lower, notC, _⟩ := (clockView_live raw top cap p).mp hp
    exact clockView_value raw top cap p lower notC
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨inside, value⟩ := (occupied_iff _ _ _).mp hp
    exact (occupied_iff _ _ _).mpr ⟨Nat.lt_of_lt_of_le inside fits, fun h => value ((agrees p hp).trans h)⟩
  · intro p hp
    have path := grounded_walk_in initial ground view c.H (fun _ h => ⟨h, rfl⟩) hp
    apply reaches_map U U (supportWalk view) (supportWalk raw) (·.z == 0) (supportSeed raw true)
      id (fun _ h => h) _ _ path
    · intro a ha b hb step
      simpa only [id_eq, supportWalk, connected, ← agrees a ha, ← agrees b hb] using step
    · intro a ha seed
      exact .seed ha (Bool.or_eq_true_iff.mpr (Or.inl seed))
  · intro p hp needle positive
    have formula : supportedPins view c.H = true := by
      have stable := grounded_stable initial ground
      change spatialF initial = initial at stable
      change supportedPins (Grid.raw .empty initial) c.H = true
      rw [← stable]
      exact spatialF_supported_pins initial
    have check := List.all_eq_true.mp formula p hp
    have asPin : view p = .P := (agrees p hp).trans needle
    have below : view {p with z := p.z - 1} ≠ .empty := by
      simpa [asPin, Nat.ne_of_gt positive] using check
    exact (occupied_iff _ _ _).mpr ⟨Nat.lt_of_le_of_lt (Nat.sub_le _ _) ((occupied_iff _ _ _).mp hp).1, below⟩

private theorem collapse_clock_grounded (raw : Raw c.n Role) (height top : Nat) (cap : top < c.H)
    (fits : c.H ≤ height) (ground : G (clockView raw top : Skeleton c))
    (noLowerCrystal : ∀ z q, z.val < top → collapse c .empty id raw height [] z q ≠ .C) :
    G (pinClockPrefix (collapse c .empty id raw height []) top) := by
  let initial : Skeleton c := clockView raw top
  let old := Grid.raw Role.empty initial
  let U := occupied old c.H
  let after := Grid.raw Role.empty (collapse c .empty id raw height [])
  let output : Skeleton c := clockView after top
  let view := Grid.raw Role.empty output
  let fixed := (stationaryGroups (adhesionGroups raw height)).flatten
  have before := clockView_closed raw height top cap fits ground
  have survives (p : Site c.n) (hp : p ∈ U) : p ∈ occupied view c.H ∧ view p = old p := by
    obtain ⟨low, noC, live⟩ := (clockView_live raw top cap p).mp hp
    have lookup := (collapse_preserves_support_subset c raw height U before
      (fun p mem => ((occupied_iff _ _ _).mp mem).1)).2 p hp
    change after p = raw p at lookup
    refine ⟨(clockView_live after top cap p).mpr ⟨low, lookup ▸ noC, lookup ▸ live⟩, ?_⟩
    exact (clockView_value after top cap p low (lookup ▸ noC)).trans
      (lookup.trans (clockView_value raw top cap p low noC).symm)
  have pathAt (k : Nat) : ∀ p ∈ occupied view c.H, p.z = k →
      Reaches (occupied view c.H) (supportWalk view) (·.z == 0) p := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro p hp level
      obtain ⟨low, noC, live⟩ := (clockView_live after top cap p).mp hp
      by_cases zero : p.z = 0
      · exact .seed hp (by simp [zero])
      by_cases stationary : p ∈ fixed
      · obtain ⟨g, hg, inside⟩ := List.mem_flatten.mp stationary
        have value := (collapse_read_origin c raw height (settlement_keeps_fixed raw height [] hg inside)
          (Nat.lt_of_le_of_lt low cap)).2
        change after p = raw p at value
        exact grounded_walk_in initial ground view c.H survives
          ((clockView_live raw top cap p).mpr ⟨low, value.symm ▸ noC, value.symm ▸ live⟩)
      · have outputLive : p ∈ occupied after c.H := (occupied_iff _ _ _).mpr ⟨Nat.lt_of_le_of_lt low cap, live⟩
        obtain ⟨u, v, via, vLive, lower, sameRow⟩ := collapse_at_row_moved_support c raw height view outputLive
          (Nat.pos_of_ne_zero zero) stationary (fun a b pair row moved => by
            have inside : a.z < c.H := Nat.lt_of_le_of_lt (row ▸ low) cap
            have read := (collapse_read_origin c raw height pair inside).2
            have notC : after a ≠ .C := by
              intro crystal
              obtain ⟨g, hg, hb⟩ := settlement_crystal_group_fixed raw height pair (read ▸ crystal)
              exact moved (List.mem_flatten.mpr ⟨g, hg, hb⟩)
            exact clockView_value after top cap a (row ▸ low) notC)
        have vLower : v.z < p.z := by
          have directly := beq_iff_eq.mp (Bool.and_eq_true_iff.mp lower).2
          omega
        have vKept : v ∈ occupied view c.H := by
          obtain ⟨inside, nonempty⟩ := (occupied_iff _ _ _).mp vLive
          have nonCrystal : after v ≠ .C := by
            simp only [after, Grid.raw, inside, dite_true]
            exact noLowerCrystal _ _ (Nat.lt_of_lt_of_le vLower low)
          exact (clockView_live after top cap v).mpr ⟨Nat.le_of_lt (Nat.lt_of_lt_of_le vLower low), nonCrystal, nonempty⟩
        have path := ih v.z (level ▸ vLower) v vKept rfl
        apply reaches_map (occupied view c.H) (occupied view c.H) (connected view) (supportWalk view)
          _ (·.z == 0) id (fun _ h => h) (fun _ _ _ _ edge => Bool.or_eq_true_iff.mpr (Or.inl edge)) _ via
        intro a ha atTarget
        have eq : a = u := of_decide_eq_true atTarget
        subst a
        exact .step ha (Bool.or_eq_true_iff.mpr (Or.inr lower)) path
  exact grounded_of_walks output (fun p hp => pathAt p.z p hp rfl)

private theorem pinInput_clock_grounded (x : Skeleton c) (top : Nat) (cap : top + 1 < c.H)
    (ground : G (pinClockPrefix x top)) : G (clockView (pinInput spatial x) (top + 1)) := by
  let raw := Grid.raw Role.empty x
  let old := Grid.raw Role.empty (pinClockPrefix x top)
  let input := pinInput spatial x
  let output := Grid.raw Role.empty (clockView input (top + 1) : Skeleton c)
  let lift (p : Site c.n) : Site c.n := {p with z := p.z + 1}
  have oldCap : top < c.H := by omega
  have survives (p : Site c.n) (hp : p ∈ occupied old c.H) :
      lift p ∈ occupied output c.H ∧ output (lift p) = old p := by
    obtain ⟨low, noC, live⟩ := (clockView_live raw top oldCap p).mp hp
    have value := pinInput_keeps_noncrystal x p (by omega) noC
    change input (lift p) = raw p at value
    have zLow : (lift p).z ≤ top + 1 := Nat.succ_le_succ low
    have noNewC : input (lift p) ≠ .C := value ▸ noC
    exact ⟨(clockView_live input (top + 1) cap (lift p)).mpr ⟨zLow, noNewC, value ▸ live⟩,
      (clockView_value input (top + 1) cap (lift p) zLow noNewC).trans
        (value.trans (clockView_value raw top oldCap p low noC).symm)⟩
  apply grounded_of_walks
  intro p hp
  cases p with
  | mk z q =>
    cases z with
    | zero => exact .seed hp rfl
    | succ z =>
      let origin : Site c.n := ⟨z, q⟩
      obtain ⟨bound, notC, live⟩ := (clockView_live input (top + 1) cap (lift origin)).mp hp
      have same : input (lift origin) = raw origin := by
        change (if z < c.H - 1 && !(pinBroken c raw).any (·.contains origin) then raw origin else .empty) = raw origin
        split
        · rfl
        · exact False.elim (live (by
            change (if z < c.H - 1 && !(pinBroken c raw).any (·.contains origin) then raw origin else .empty) = .empty
            rename_i no
            rw [ite_eq_right no]))
      have oldLive : origin ∈ occupied old c.H := (clockView_live raw top oldCap origin).mpr
        ⟨Nat.le_of_succ_le_succ bound, same.symm ▸ notC, same.symm ▸ live⟩
      have path := grounded_walk_in (pinClockPrefix x top) ground old c.H (fun _ h => ⟨h, rfl⟩) oldLive
      apply reaches_map (occupied old c.H) (occupied output c.H) (supportWalk old) (supportWalk output)
        (·.z == 0) (·.z == 0) lift (fun p hp => (survives p hp).1) _ _ path
      · intro a ha b hb step
        have aValue := (survives a ha).2
        have bValue := (survives b hb).2
        unfold supportWalk connected lowerStep at step ⊢
        rw [aValue, bValue]
        simpa only [lift, Bool.and_eq_true_iff, Bool.or_eq_true_iff, beq_iff_eq, Nat.add_right_cancel_iff] using step
      · intro a ha seed
        have zero : a.z = 0 := beq_iff_eq.mp seed
        have live := ((clockView_live raw top oldCap a).mp ha).2.2
        have ground : a = ⟨0, a.q⟩ := site_eq_of_coords zero rfl
        have needle : input ⟨0, a.q⟩ = .P := by
          change (if raw ⟨0, a.q⟩ != .empty then Role.P else .empty) = .P
          have floorLive : raw ⟨0, a.q⟩ ≠ .empty := (congrArg raw ground) ▸ live
          simp [floorLive]
        have floor : (⟨0, a.q⟩ : Site c.n) ∈ occupied output c.H :=
          (clockView_live input (top + 1) cap _).mpr ⟨Nat.zero_le _, by simp [needle], by simp [needle]⟩
        exact .step (survives a ha).1 (Bool.or_eq_true_iff.mpr (Or.inr (by simp [lowerStep, lift, zero])))
          (.seed floor rfl)

private theorem stackAppend_clock_grounded {x y : Skeleton c} (append : StackAppend x y)
    (top : Nat) (cap : top < c.H) (ground : G (pinClockPrefix x top))
    (noLowerCrystal : ∀ z q, z.val < top → x z q ≠ .C) : G (pinClockPrefix y top) := by
  have chain : G (pinClockPrefix y top) ∧ ∀ z q, z.val < top → y z q ≠ .C := by
    induction append with
    | refl => exact ⟨ground, noLowerCrystal⟩
    | @step lower upper prev feed live ih =>
      let input := stackInput spatial lower upper
      have noCrystal (z : Fin c.H) (q : Fin c.n) (below : z.val < top) : stack spatial lower upper z q ≠ .C := by
        intro crystal
        have same := stack_crystal_from_lower spatial (by decide) lower upper z q crystal
        exact ih.2 z q below (same.symm.trans crystal)
      have clock : (clockView input top : Skeleton c) = pinClockPrefix lower top := by
        funext z q
        have value : input ⟨z.val, q⟩ = Grid.raw .empty lower ⟨z.val, q⟩ :=
          ite_eq_left (Nat.lt_succ_of_lt z.isLt)
        simp only [clockView, pinClockPrefix, value]
      exact ⟨collapse_clock_grounded input (2 * c.H + 1) top cap (by omega) (clock.symm ▸ ih.1) noCrystal, noCrystal⟩
  exact chain.1

theorem pin_clock_prefix_grounded {r x : Skeleton c} (tail : TailForm r x k) (cap : k < c.H) :
    G (pinClockPrefix x k) := by
  induction tail with
  | @zero x _ =>
    apply grounded_of_walks
    intro p hp
    have bottom : p.z = 0 := Nat.eq_zero_of_le_zero
      ((clockView_live (Grid.raw .empty x) 0 cap p).mp hp).1
    exact .seed hp (by simp [bottom])
  | @step y m x prior append ih =>
    have lower (z : Fin c.H) (q : Fin c.n) (below : z.val < m + 1) : pin spatial y z q ≠ .C := by
      intro crystal
      have count := tailForm_pin_le_crystal (TailForm.step prior .refl) z q crystal
      omega
    have lifted := pinInput_clock_grounded y m cap (ih (by omega))
    have after : G (pinClockPrefix (pin spatial y) (m + 1)) :=
      collapse_clock_grounded (pinInput spatial y) c.H (m + 1) cap (Nat.le_refl _) lifted lower
    exact stackAppend_clock_grounded append (m + 1) cap after lower

variable {c : Config}

-- Rebuild surviving ground-origin crystals as a complementary starting pair.

private def crystalSpines (mask : Fin c.n → Bool) (top : Nat) : Skeleton c := fun z q =>
  if mask q then
    if z.val < top then .P else if z.val = top then .C else .empty
  else .empty

private theorem spine_nonempty (mask : Fin c.n → Bool) (top : Fin c.H) (q : Fin c.n)
    (kept : mask q = true) : NonemptyGrid spatial (crystalSpines mask top.val) := by
  refine ⟨top, q, ?_⟩
  simp [crystalSpines, kept, spatial]

private theorem spine_solid (mask : Fin c.n → Bool) (top : Nat) (z : Fin c.H) (q : Fin c.n)
    (positive : z.val > 0) (live : crystalSpines mask top z q ≠ .empty) :
    crystalSpines mask top ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ q ≠ .empty := by
  by_cases kept : mask q = true
  · have within : z.val ≤ top := by
      apply Classical.byContradiction
      intro past
      have above : ¬ z.val < top := by omega
      have different : z.val ≠ top := by omega
      simp [crystalSpines, kept, above, different] at live
    have below : z.val - 1 < top := by omega
    simp [crystalSpines, kept, below]
  · simp [crystalSpines, kept] at live

private theorem pin_spines {mask : Fin c.n → Bool} {top : Nat} (cap : top + 1 < c.H) :
    pin spatial (crystalSpines mask top) = crystalSpines mask (top + 1) := by
  let x : Skeleton c := crystalSpines mask top
  let target : Skeleton c := crystalSpines mask (top + 1)
  let raw := Grid.raw Role.empty x
  have untouched (p : Site c.n) : (pinBroken c raw).any (·.contains p) = false := by
    cases result : (pinBroken c raw).any (·.contains p) with
    | false => rfl
    | true =>
      obtain ⟨g, hg, _⟩ := List.any_eq_true.mp result
      obtain ⟨group, reachesTop⟩ := List.mem_filter.mp hg
      obtain ⟨s, hs, level⟩ := List.any_eq_true.mp reachesTop
      have role := fusionGroups_sites_crystal raw c.H group hs
      have topLevel : s.z = c.H - 1 := beq_iff_eq.mp level
      have above : ¬ s.z < top := by omega
      have different : s.z ≠ top := by omega
      have inside : s.z < c.H := by omega
      simp [raw, Grid.raw, inside, x, crystalSpines, above, different] at role
  have inputEq : pinInput spatial x = Grid.raw .empty target := by
    funext p
    rcases p with ⟨z, q⟩
    cases z with
    | zero =>
      have zeroIn : 0 < c.H := c.heightPositive
      by_cases keep : mask q = true
      · have n : raw ⟨0, q⟩ ≠ .empty := by
          by_cases positive : 0 < top
          · simp [raw, Grid.raw, zeroIn, x, crystalSpines, keep, positive]
          · have zero : top = 0 := by omega
            simp [raw, Grid.raw, zeroIn, x, crystalSpines, keep, zero]
        change (if raw ⟨0, q⟩ != .empty then Role.P else .empty) = Grid.raw .empty target ⟨0, q⟩
        simp [n, Grid.raw, zeroIn, target, crystalSpines, keep]
      · simp [pinInput, spatial, Grid.raw, zeroIn, target, x, crystalSpines, keep]
    | succ z =>
      change (if z < c.H - 1 && !(pinBroken c raw).any (·.contains ⟨z, q⟩) then raw ⟨z, q⟩ else .empty) =
        Grid.raw .empty target ⟨z + 1, q⟩
      rw [untouched]
      by_cases inside : z + 1 < c.H
      · have low : z < c.H - 1 := by omega
        have prior : z < c.H := by omega
        simp [raw, Grid.raw, target, x, low, inside, prior, crystalSpines]
      · have high : ¬ z < c.H - 1 := by omega
        simp [Grid.raw, inside, high]
  change collapse c .empty id (pinInput spatial x) c.H [] = target
  rw [inputEq]
  exact grounded_stable target (solid_columns_grounded target (spine_solid mask (top + 1)))

private theorem make_spines {mask : Fin c.n → Bool} (top : Fin c.H)
    (ground : SpatialMake (crystalSpines mask 0)) (q : Fin c.n) (kept : mask q = true) :
    SpatialMake (crystalSpines mask top.val) := by
  have build (n : Nat) (cap : n < c.H) : SpatialMake (crystalSpines mask n) := by
    induction n with
    | zero => exact ground
    | succ n prior =>
      have made := prior (Nat.lt_trans (Nat.lt_succ_self _) cap)
      have polarized := pin_spines (mask := mask) (top := n) cap
      have live : NonemptyGrid spatial (pin spatial (crystalSpines mask n)) := by
        rw [polarized]
        exact spine_nonempty mask ⟨n + 1, cap⟩ q kept
      have next : SpatialMake (pin spatial (crystalSpines mask n)) := .unary .pin made live
      rwa [polarized] at next
  exact build top.val top.isLt

private theorem cut_mask_of_confined_crystals (x : Skeleton c) (side : Side)
    (solid : ∀ (z : Fin c.H) (q : Fin c.n), z.val > 0 → x z q ≠ .empty →
      x ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ q ≠ .empty)
    (keptCrystal : ∀ p, Grid.raw .empty x p = .C → side.keeps p.q = true) :
    cut spatial x side = halfMask x side := by
  let raw := Grid.raw Role.empty x
  let kept : Raw c.n Role := fun p => if side.keeps p.q then raw p else .empty
  have unbroken : removeBroken kept (fusionGroups raw c.H) = kept := by
    funext p
    unfold removeBroken
    split
    · rename_i deleted
      obtain ⟨g, hg, _⟩ := List.any_eq_true.mp deleted
      obtain ⟨group, bad⟩ := List.mem_filter.mp hg
      obtain ⟨s, hs, gone⟩ := List.any_eq_true.mp bad
      have material := fusionGroups_sites_crystal raw c.H group hs
      have retained := keptCrystal s material
      simp [kept, retained, material] at gone
    · rfl
  have inputEq : kept = Grid.raw .empty (halfMask x side) := by
    funext p
    by_cases within : p.z < c.H
    · simp [kept, raw, Grid.raw, within, halfMask]
    · simp [kept, raw, Grid.raw, within]
  have grounded : G (halfMask x side) := by
    apply solid_columns_grounded
    intro z q above live
    by_cases keep : side.keeps q = true
    · simpa [halfMask, keep] using solid z q above (by simpa [halfMask, keep] using live)
    · simp [halfMask, keep] at live
  calc
    cut spatial x side = collapse c .empty id (removeBroken kept (fusionGroups raw c.H)) c.H [] :=
      collapse_spatial_prepared c kept c.H (fusionGroups raw c.H)
    _ = spatialF (halfMask x side) := by
      rw [unbroken, inputEq]
      rfl
    _ = halfMask x side := grounded_stable _ grounded

private def groundShape (cells : Fin c.n → Role) : Skeleton c := fun z q =>
  if z.val = 0 then cells q else .empty

private theorem make_ground_dense (mask : Fin c.n → Bool) :
    SpatialMake (groundShape (fun q => if mask q then .C else .N)) := by
  let labeledSeed : Shape c := fun z q =>
    if z.val = 0 then if mask q then .crystal .red else .ordinary .rectangle .uncolored else .empty
  have made : Make labeledSeed := by
    apply tight_constructible
    refine ⟨⟨0, c.heightPositive⟩, fun z q => ⟨?_, ?_⟩⟩
    · intro zero
      have floor : z.val = 0 := Nat.eq_zero_of_le_zero zero
      cases marked : mask q <;> simp [labeledSeed, floor, marked, Cell.role]
    · intro raised
      have away : z.val ≠ 0 := Nat.ne_of_gt raised
      simp [labeledSeed, away]
  have shape : erase labeledSeed = groundShape (fun q => if mask q then .C else .N) := by
    funext z q
    change (labeledSeed z q).role = _
    by_cases floor : z.val = 0 <;> cases marked : mask q <;> simp [labeledSeed, groundShape, floor, marked, Cell.role]
  exact shape ▸ make_erase labeledSeed made

private theorem cut_ground_shape (cells : Fin c.n → Role) (side : Side)
    (keepsCrystals : ∀ q, cells q = .C → side.keeps q = true) :
    cut spatial (groundShape cells) side = groundShape (fun q => if side.keeps q then cells q else .empty) := by
  have cutEq := cut_mask_of_confined_crystals (groundShape cells) side
    (fun z q above live => False.elim (live (by simp [groundShape, Nat.ne_of_gt above]))) (by
      intro p material
      by_cases within : p.z < c.H
      · by_cases bottom : p.z = 0
        · exact keepsCrystals p.q (by simpa [Grid.raw, groundShape, within, bottom, c.heightPositive] using material)
        · simp [Grid.raw, groundShape, within, bottom] at material
      · simp [Grid.raw, within] at material)
  rw [cutEq]
  funext z q
  by_cases bottom : z.val = 0 <;> simp [halfMask, groundShape, bottom]

private theorem rotate_ground_shape (cells : Fin c.n → Role) (k : Nat) :
    rotate (groundShape cells) k = groundShape (fun q => cells (unturnCol q k)) := rfl

private theorem groundShape_live (cells : Fin c.n → Role) (q : Fin c.n) (cell : cells q ≠ .empty) :
    NonemptyGrid spatial (groundShape cells) := by
  exact ⟨⟨0, c.heightPositive⟩, q, by simpa [groundShape, spatial] using cell⟩

private theorem make_ground_front_seed {positive : 0 < H} (two : Bool) :
    SpatialMake (groundShape (c := ⟨4, H, by decide, positive⟩) (fun q =>
      if q.val == 0 || (two && q.val == 1) then .C else if q.val == 1 then .N else .empty)) := by
  let c : Config := ⟨4, H, by decide, positive⟩
  let mask := fun q : Fin 4 => q.val == 0 || (two && q.val == 1)
  let cells := fun q : Fin 4 => if mask q then Role.C else .N
  have dense := make_ground_dense (c := c) mask
  have keep (q : Fin 4) (crystal : cells q = .C) : Side.front.keeps q = true := by
    have tested : ∀ (two : Bool) (q : Fin 4),
        (if q.val == 0 || (two && q.val == 1) then Role.C else .N) = .C → Side.front.keeps q = true := by decide +kernel
    exact tested two q crystal
  have eq := cut_ground_shape (c := c) cells .front keep
  have result : NonemptyGrid spatial (cut spatial (groundShape (c := c) cells) .front) := by
    rw [eq]
    exact groundShape_live _ ⟨0, by change 0 < 4; decide⟩ (by simp [cells, mask, Side.keeps]; change 2 ≤ 4; decide)
  have built : SpatialMake (cut spatial (groundShape (c := c) cells) .front) := .unary (.cut .front) dense result
  rw [eq] at built
  have agree : ∀ (two : Bool) (q : Fin 4),
      (if Side.front.keeps q then (if q.val == 0 || (two && q.val == 1) then Role.C else .N) else .empty) =
        (if q.val == 0 || (two && q.val == 1) then .C else if q.val == 1 then .N else .empty) := by decide +kernel
  exact congrArg (groundShape (c := c)) (funext (agree two)) ▸ built

private def unitFour : Config := ⟨4, 1, by decide, by decide⟩

private theorem make_ground_single {positive : 0 < H} :
    SpatialMake (crystalSpines (c := ⟨4, H, by decide, positive⟩) (fun q => q.val == 0) 0) := by
  let c : Config := ⟨4, H, by decide, positive⟩
  let initial : Fin 4 → Role := fun q => if q.val == 0 then .C else if q.val == 1 then .N else .empty
  let moved : Fin 4 → Role := fun q => initial (unturnCol (c := c) q 3)
  have start : SpatialMake (groundShape (c := c) initial) := by
    simpa only [Bool.false_and, Bool.or_false] using make_ground_front_seed (positive := positive) false
  have built : SpatialMake (rotate (groundShape initial : Skeleton c) 3) :=
    .unary (.rotate 3) start (nonempty_rotate _ _ (made_nonempty start))
  rw [rotate_ground_shape] at built
  have keep : ∀ q : Fin 4, moved q = .C → Side.back.keeps q = true := by
    have verified : ∀ q : Fin 4,
        (if (unturnCol (c := unitFour) q 3).val == 0 then Role.C
         else if (unturnCol (c := unitFour) q 3).val == 1 then .N else .empty) = .C → Side.back.keeps q = true := by
      decide +kernel
    exact verified
  have eq := cut_ground_shape (c := c) moved .back keep
  have live : NonemptyGrid spatial (cut spatial (groundShape (c := c) moved) .back) := by
    rw [eq]
    refine groundShape_live _ ⟨3, by change 3 < 4; decide⟩ ?_
    have test : (if Side.back.keeps (⟨3, by decide⟩ : Fin 4) then
      (if (unturnCol (c := unitFour) ⟨3, by decide⟩ 3).val == 0 then Role.C
       else if (unturnCol (c := unitFour) ⟨3, by decide⟩ 3).val == 1 then .N else .empty) else .empty) ≠ .empty := by decide +kernel
    exact test
  have cutMade : SpatialMake (cut spatial (groundShape (c := c) moved) .back) := .unary (.cut .back) built live
  rw [eq] at cutMade
  have finish : SpatialMake (rotate (groundShape (c := c) (fun q => if Side.back.keeps q then moved q else .empty)) 1) :=
    .unary (.rotate 1) cutMade (nonempty_rotate _ _ (made_nonempty cutMade))
  rw [rotate_ground_shape] at finish
  have pattern : ∀ q : Fin 4,
      (if Side.back.keeps (unturnCol (c := c) q 1) then moved (unturnCol (c := c) q 1) else .empty) =
      (if q.val == 0 then Role.C else .empty) := by
    let col := fun q : Fin 4 => unturnCol (c := unitFour) (unturnCol (c := unitFour) q 1) 3
    have verified : ∀ q : Fin 4,
        (if Side.back.keeps (unturnCol (c := unitFour) q 1) then
          (if (col q).val == 0 then Role.C else if (col q).val == 1 then .N else .empty) else .empty) =
        (if q.val == 0 then .C else .empty) := by decide +kernel
    exact verified
  have target : groundShape (c := c) (fun q => if q.val == 0 then .C else .empty) =
      crystalSpines (fun q => q.val == 0) 0 := by
    funext z q
    by_cases keep : q.val = 0 <;> simp [groundShape, crystalSpines, keep] <;> split <;> rfl
  exact target ▸ (congrArg (groundShape (c := c)) (funext pattern) ▸ finish)

private theorem make_ground_pair {positive : 0 < H} :
    SpatialMake (crystalSpines (c := ⟨4, H, by decide, positive⟩) (Side.front.keeps) 0) := by
  let c : Config := ⟨4, H, by decide, positive⟩
  have start := make_ground_front_seed (positive := positive) true
  have agree : ∀ q : Fin 4,
      (if q.val == 0 || (true && q.val == 1) then Role.C else if q.val == 1 then .N else .empty) =
      (if Side.front.keeps q then Role.C else .empty) := by decide +kernel
  have shape : groundShape (c := c) (fun q => if q.val == 0 || (true && q.val == 1) then .C
      else if q.val == 1 then .N else .empty) = crystalSpines Side.front.keeps 0 := by
    funext z q
    by_cases bottom : z.val = 0
    · simpa only [groundShape, crystalSpines, bottom, dite_true, Nat.not_lt_zero, ite_true, ite_false] using agree q
    · simp [groundShape, crystalSpines, bottom]
  exact shape ▸ start

private theorem make_ground_one {positive : 0 < H} :
    SpatialMake (crystalSpines (c := ⟨4, H, by decide, positive⟩) (fun q => q.val == 1) 0) := by
  let c : Config := ⟨4, H, by decide, positive⟩
  let x : Skeleton c := crystalSpines (fun q => q.val == 0) 0
  have start : SpatialMake x := make_ground_single
  have moved : SpatialMake (rotate x 1) := .unary (.rotate 1) start (nonempty_rotate _ _ (made_nonempty start))
  have test : ∀ q : Fin 4, ((unturnCol (c := unitFour) q 1).val == 0) = (q.val == 1) := by decide +kernel
  have eq : rotate x 1 = crystalSpines (fun q => q.val == 1) 0 := by
    funext z q
    change crystalSpines (c := c) (fun r => r.val == 0) 0 z (unturnCol (c := c) q 1) = _
    have h : ((unturnCol (c := c) q 1).val == 0) = (q.val == 1) := test q
    simp only [crystalSpines, h]
  exact eq ▸ moved

private theorem make_front_spines {positive : 0 < H} (mask : Fin 4 → Bool) (top : Fin H)
    (confined : ∀ q, Side.front.keeps q = false → mask q = false)
    (nonempty : ∃ q, mask q = true) :
    SpatialMake (crystalSpines (c := ⟨4, H, by decide, positive⟩) mask top.val) := by
  obtain ⟨q, mark⟩ := nonempty
  apply make_spines (c := ⟨4, H, by decide, positive⟩) top _ q mark
  let a : Fin 4 := ⟨0, by decide⟩
  let b : Fin 4 := ⟨1, by decide⟩
  have columns : ∀ q : Fin 4, q = a ∨ q = b ∨ Side.front.keeps q = false := by decide +kernel
  cases m0 : mask a <;> cases m1 : mask b
  · rcases columns q with rfl | rfl | outside
    · rw [m0] at mark; contradiction
    · rw [m1] at mark; contradiction
    · rw [confined q outside] at mark; contradiction
  · have eq : mask = fun v => v.val == 1 := by
      funext v
      rcases columns v with rfl | rfl | outside
      · exact m0
      · exact m1
      · rw [confined v outside]
        have test : ∀ v : Fin 4, Side.front.keeps v = false → (v.val == 1) = false := by decide +kernel
        exact (test v outside).symm
    rw [eq]
    exact make_ground_one
  · have eq : mask = fun v => v.val == 0 := by
      funext v
      rcases columns v with rfl | rfl | outside
      · exact m0
      · exact m1
      · rw [confined v outside]
        have test : ∀ v : Fin 4, Side.front.keeps v = false → (v.val == 0) = false := by decide +kernel
        exact (test v outside).symm
    rw [eq]
    exact make_ground_single
  · have eq : mask = Side.front.keeps := by
      funext v
      rcases columns v with rfl | rfl | outside
      · exact m0
      · exact m1
      · exact (confined v outside).trans outside.symm
    rw [eq]
    exact make_ground_pair

private theorem make_back_spines {positive : 0 < H} (mask : Fin 4 → Bool) (top : Fin H)
    (confined : ∀ q, Side.back.keeps q = false → mask q = false) (nonempty : ∃ q, mask q = true) :
    SpatialMake (crystalSpines (c := ⟨4, H, by decide, positive⟩) mask top.val) := by
  let c : Config := ⟨4, H, by decide, positive⟩
  let moved := fun q => mask (unturnCol (c := c) q 2)
  have flip : ∀ q : Fin 4, Side.front.keeps q = false →
      Side.back.keeps (unturnCol (c := unitFour) q 2) = false := by decide +kernel
  have support : ∀ q, Side.front.keeps q = false → moved q = false := fun q outside => confined _ (flip q outside)
  obtain ⟨q, kept⟩ := nonempty
  have live : moved (turnCol (c := c) q 2) = true := by simp [moved, unturn_turn, kept]
  let x : Skeleton c := crystalSpines mask top.val
  have made : SpatialMake (rotate x 2) := make_front_spines (positive := positive) moved top support ⟨_, live⟩
  have finish : SpatialMake (rotate (rotate x 2) 2) := .unary (.rotate 2) made (nonempty_rotate _ _ (made_nonempty made))
  rwa [rotate_two_twice] at finish

private theorem root_spines {positive : 0 < H} (mask : Fin 4 → Bool) (top : Fin H)
    (nonempty : ∃ q, mask q = true) :
    let x := crystalSpines (c := ⟨4, H, by decide, positive⟩) mask top.val
    RootFamily x ∧ SpatialMake x := by
  intro x
  let c : Config := ⟨4, H, by decide, positive⟩
  let front := fun q => mask q && Side.front.keeps q
  let back := fun q => mask q && Side.back.keeps q
  have fConfinement (q : Fin 4) (off : Side.front.keeps q = false) : front q = false := by simp [front, off]
  have bConfinement (q : Fin 4) (off : Side.back.keeps q = false) : back q = false := by simp [back, off]
  have complement : ∀ q : Fin 4, Side.back.keeps q = !Side.front.keeps q := by decide +kernel
  have fIdentity (q : Fin 4) (kept : Side.front.keeps q = true) : front q = mask q := by simp [front, kept]
  have bIdentity (q : Fin 4) (kept : Side.front.keeps q = false) : back q = mask q := by simp [back, complement q, kept]
  by_cases fLive : ∃ q, front q = true
  · have aMade := make_front_spines (positive := positive) front top fConfinement fLive
    by_cases bLive : ∃ q, back q = true
    · have bMade := make_back_spines (positive := positive) back top bConfinement bLive
      let a : Skeleton c := crystalSpines front top.val
      let b : Skeleton c := crystalSpines back top.val
      have fa : cut spatial a .front = a := cut_idempotent_of_confined_K a .front (four_closure_K rfl a aMade)
        (fun z q off => by simp [a, crystalSpines, fConfinement q off])
      have fb : cut spatial b .back = b := cut_idempotent_of_confined_K b .back (four_closure_K rfl b bMade)
        (fun z q off => by simp [b, crystalSpines, bConfinement q off])
      have result : swap spatial a b .front = x := by
        change mergeHalves (cut spatial a .front) (cut spatial b .back) = _
        rw [fa, fb]
        funext z q
        cases h : Side.front.keeps q with
        | false => simp [mergeHalves, h, b, x, crystalSpines, bIdentity q h]
        | true => simp [mergeHalves, h, a, x, crystalSpines, fIdentity q h]
      obtain ⟨q, keeps⟩ := nonempty
      have live : NonemptyGrid spatial (swap spatial a b .front) := by
        rw [result]
        exact spine_nonempty (c := c) mask top q keeps
      rw [← result]
      exact ⟨four_swap_rootFamily a b aMade bMade .front live, .binary (.swap .front) aMade bMade live⟩
    · have eq : mask = front := by
        funext q
        cases mark : mask q with
        | false => simp [front, mark]
        | true =>
          cases keep : Side.front.keeps q with
          | true => simp [front, mark, keep]
          | false => exact False.elim (bLive ⟨q, by rw [bIdentity q keep, mark]⟩)
      have made : SpatialMake x := by unfold x; rw [eq]; exact aMade
      have inFront : StandardHalf x := ⟨made_nonempty made, fun z q out => by
        have keep : Side.front.keeps q = false := by simp [Side.keeps, Nat.not_lt_of_ge out]
        simp [x, crystalSpines, show mask q = false from (congrFun eq q).trans (fConfinement q keep)]⟩
      exact ⟨Or.inr (Or.inr (Or.inl ⟨0, by rw [rotate_zero_four]; exact inFront, made⟩)), made⟩
  · have eq : mask = back := by
      funext q
      cases mark : mask q with
      | false => simp [back, mark]
      | true =>
        cases keep : Side.front.keeps q with
        | false => rw [bIdentity q keep, mark]
        | true => exact False.elim (fLive ⟨q, by rw [fIdentity q keep, mark]⟩)
    obtain ⟨q, kept⟩ := nonempty
    have madeBack := make_back_spines (positive := positive) back top bConfinement ⟨q, (congrFun eq q) ▸ kept⟩
    have made : SpatialMake x := by unfold x; rw [eq]; exact madeBack
    have standard : StandardHalf (rotate x 2) := ⟨nonempty_rotate _ _ (made_nonempty made), fun z q outside => by
      have keptBack : Side.back.keeps q = true := by simpa [Side.keeps] using outside
      apply rotate_two_sides x .back (fun v r off => by
        simp [x, crystalSpines, show mask r = false from (congrFun eq r).trans (bConfinement r off)]) z q keptBack⟩
    exact ⟨Or.inr (Or.inr (Or.inl ⟨2, standard, made⟩)), made⟩

private theorem appendable_of_spine_prefix {r x : Skeleton c} (controls : K x) (pref : ColumnPrefix r x)
    (top : Fin c.H) (onlyRow : ∀ z q, x z q = .C → z = top)
    (grounded : G (pinClockPrefix x top.val))
    (noUpperOrdinary : ∀ p : Site c.n, 0 < p.z → Grid.raw .empty r p ≠ .N) : AppendableDelta r x := by
  let raw := Grid.raw Role.empty x
  let prior := Grid.raw Role.empty r
  let delta := deltaRaw r x
  have noC := columnPrefix_delta_crystal_free pref
  refine ⟨pref, noC, ?_⟩
  intro g hg
  obtain ⟨p, hp⟩ := adhesionGroup_has_site delta c.H hg
  by_cases floor : p.z = 0
  · exact ⟨p, hp, Or.inl floor⟩
  have row (q : Site c.n) (hq : q ∈ g) : q.z = p.z :=
    adhesionGroups_crystal_free_single_layer delta c.H (fun p _ => noC p) hg q hq p hp
  have source (p : Site c.n) (hp : p ∈ occupied delta c.H) : p ∈ occupied raw c.H ∧ delta p = raw p := by
    obtain ⟨cap, live⟩ := (occupied_iff _ _ _).mp hp
    have value : delta p = raw p := by
      change (if prior p = .empty then raw p else .empty) = _
      split
      · rfl
      · exact False.elim (live (ite_eq_right (by assumption)))
    exact ⟨(occupied_iff _ _ _).mpr ⟨cap, value ▸ live⟩, value⟩
  have walkFloor (view : Raw c.n Role)
      (relabel : ∀ p ∈ occupied view c.H, view p = raw p)
      (clear : ∀ a : Site c.n, a.z = p.z → view a ≠ .C) (withPin : Bool)
      {a : Site c.n} (path : Reaches (occupied view c.H) (supportWalk view) (supportSeed view withPin) a)
      (inside : a ∈ g) :
      ∃ p ∈ g, p.z = 0 ∨ raw {p with z := p.z - 1} ≠ .empty := by
    induction path with
    | @seed v hv seed =>
      rcases Bool.or_eq_true_iff.mp seed with bottom | pin
      · exact ⟨v, inside, Or.inl (beq_iff_eq.mp bottom)⟩
      · have atPin : raw v = .P := (relabel v hv).symm.trans (beq_iff_eq.mp (Bool.and_eq_true_iff.mp pin).2)
        have live := (source v (adhesionGroups_occupied delta c.H hg inside)).1
        have test := List.all_eq_true.mp (Bool.and_eq_true_iff.mp controls).1 v live
        change (raw v != .P || v.z == 0 || raw {v with z := v.z - 1} != .empty) = true at test
        have above : v.z ≠ 0 := by rw [row v inside]; exact floor
        exact ⟨v, inside, Or.inr (by simpa [atPin, above] using test)⟩
    | @step a b aa edge path ih =>
      have bb := reaches_domain path
      rcases Bool.or_eq_true_iff.mp edge with bonded | below
      · have aNo := clear a (row a inside)
        have flat : view a != .empty && view b != .empty && view a != .P && view b != .P &&
            a.z == b.z && ringAdjacent a.q b.q = true := by
          simpa [connected, aNo] using bonded
        have sameRow : a.z = b.z := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp flat).1).2
        have bNo := clear b (sameRow.symm.trans (row a inside))
        have bNonempty := ((occupied_iff _ _ _).mp bb).2
        have bNoPin : view b ≠ .P := by
          have data := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp flat).1).1
          simpa using (Bool.and_eq_true_iff.mp data).2
        have bOrd : view b = .N := by cases h : view b <;> simp_all
        have bRaw : raw b = .N := (relabel b bb).symm.trans bOrd
        have positive : 0 < b.z := by rw [← sameRow, row a inside]; omega
        obtain ⟨cap, _⟩ := (occupied_iff _ _ _).mp bb
        have empty : prior b = .empty := by
          by_cases zero : prior b = .empty
          · exact zero
          · exact False.elim (noUpperOrdinary b positive ((columnPrefix_keeps pref b zero).symm.trans bRaw))
        have bDelta : delta b = raw b := ite_eq_left empty
        have bLive : b ∈ occupied delta c.H := (occupied_iff _ _ _).mpr ⟨cap, by rw [bDelta, bRaw]; decide⟩
        have aDelta := (source a (adhesionGroups_occupied delta c.H hg inside)).2
        have connect : connected delta b a = true := by
          rw [connected_symmetric delta b a]
          simpa only [connected, aDelta, bDelta, ← relabel a aa, ← relabel b bb] using bonded
        have pathWithin : ConnectedIn (occupied delta c.H) (connected delta) b a :=
          .step bLive connect (.seed (adhesionGroups_occupied delta c.H hg inside) (by simp))
        exact ih (adhesionGroups_closed delta c.H hg inside pathWithin)
      · have aligned : a.q = b.q := beq_iff_eq.mp (Bool.and_eq_true_iff.mp below).1
        have single : a.z = b.z + 1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp below).2
        have eq : b = {a with z := a.z - 1} := site_eq_of_coords (by rw [single]; simp) aligned.symm
        have live := ((occupied_iff _ _ _).mp bb).2
        exact ⟨a, inside, Or.inr (eq ▸ ((relabel b bb) ▸ live))⟩
  have pLive := (source p (adhesionGroups_occupied delta c.H hg hp)).1
  have pRole : raw p ≠ .C := ((source p (adhesionGroups_occupied delta c.H hg hp)).2) ▸ noC p
  by_cases low : p.z ≤ top.val
  · let lowShape := pinClockPrefix x top.val
    let view := Grid.raw Role.empty lowShape
    have live : p ∈ occupied view c.H := (clockView_live raw top.val top.isLt p).mpr
      ⟨low, pRole, ((occupied_iff _ _ _).mp pLive).2⟩
    have path := grounded_walk_in lowShape grounded view c.H (fun _ h => ⟨h, rfl⟩) live
    have seed : supportSeed view false = (·.z == 0) := by funext s; simp [supportSeed]
    apply walkFloor view _ _ false (seed.symm ▸ path) hp
    · intro p hp
      obtain ⟨low, role, _⟩ := (clockView_live raw top.val top.isLt p).mp hp
      exact clockView_value raw top.val top.isLt p low role
    · intro v sameRow
      change Grid.raw .empty (clockView raw top.val : Skeleton c) v ≠ .C
      rw [raw_clockView raw top.val top.isLt]
      have under : v.z ≤ top.val := sameRow ▸ low
      by_cases mark : raw v = .C <;> simp [mark, under]
  · have path := controllable_walk_in x controls raw c.H (fun _ h => ⟨h, rfl⟩) pLive
    apply walkFloor raw (fun _ _ => rfl) _ true path hp
    intro p atRow material
    have within : p.z < c.H := by
      have pCap := ((occupied_iff _ _ _).mp pLive).1
      omega
    have marked : x ⟨p.z, within⟩ p.q = .C := by simpa [raw, Grid.raw, within] using material
    have equal := congrArg Fin.val (onlyRow ⟨p.z, within⟩ p.q marked)
    change p.z = top.val at equal
    exact low (by omega)

private theorem crystal_at_clock_has_needle_prefix {r x : Skeleton c} (tail : TailForm r x k)
    (z : Fin c.H) (q : Fin c.n) (atClock : z.val = k) (crystal : x z q = .C)
    (i : Nat) (below : i < z.val) : Grid.raw .empty x ⟨i, q⟩ = .P := by
  obtain ⟨bound, packed⟩ := tailForm_column_resources tail z q crystal
  have noOrdinary : ordinaryBelow x z q = 0 := by omega
  rcases packed (by omega) i below with needle | ordinary
  · exact needle
  · have member : i ∈ ordinaryLevels (Grid.raw .empty x) q z.val :=
      List.mem_filter.mpr ⟨List.mem_range.mpr below, beq_iff_eq.mpr ordinary⟩
    have empty := List.length_eq_zero_iff.mp noOrdinary
    rw [empty] at member
    contradiction

private theorem zeroTail_at_clock {positive : 0 < H} {start x : Skeleton ⟨4, H, by decide, positive⟩}
    (made : SpatialMake x) (tail : TailForm start x k) (cap : k < H)
    (onlyRow : ∀ z q, x z q = .C → z.val = k) (someCrystal : ∃ z q, x z q = .C) :
    ∃ r, RootFamily r ∧ SpatialMake r ∧ TailForm r x 0 := by
  let c : Config := ⟨4, H, by decide, positive⟩
  let top : Fin H := ⟨k, cap⟩
  let mask := fun q : Fin 4 => x top q == .C
  let r : Skeleton c := crystalSpines mask k
  have marked : ∃ q, mask q = true := by
    obtain ⟨z, q, hit⟩ := someCrystal
    have same : z = top := Fin.ext (onlyRow z q hit)
    exact ⟨q, beq_iff_eq.mpr (same ▸ hit)⟩
  obtain ⟨root, rMade⟩ := root_spines (positive := positive) mask top marked
  have pref : ColumnPrefix r x := by
    intro q
    by_cases keep : mask q = true
    · refine ⟨k + 1, by change k + 1 ≤ H; omega, ?_, ?_⟩
      · intro z
        by_cases lower : z.val < k
        · have low : z.val < k + 1 := by omega
          have value := crystal_at_clock_has_needle_prefix tail top q rfl (beq_iff_eq.mp keep) z.val lower
          have within : z.val < H := z.isLt
          have needle : x z q = .P := by simpa [Grid.raw, within] using value
          simp [r, crystalSpines, keep, lower, low, needle]
        · by_cases same : z.val = k
          · have eq : z = top := Fin.ext same
            subst z
            have value : x top q = .C := beq_iff_eq.mp keep
            simp [r, crystalSpines, keep, top, value]
          · have above : ¬ z.val < k + 1 := by omega
            simp [r, crystalSpines, keep, lower, same, above]
      · intro z crystal
        have same : z.val = k := onlyRow z q crystal
        omega
    · refine ⟨0, Nat.zero_le _, ?_, ?_⟩
      · intro z
        simp [r, crystalSpines, keep]
      · intro z hit
        have eq : z = top := Fin.ext (onlyRow z q hit)
        exact False.elim (keep (beq_iff_eq.mpr (eq ▸ hit)))
  have noOrdinary : ∀ (p : Site 4), 0 < p.z → Grid.raw .empty r p ≠ .N := by
    intro p _
    by_cases inside : p.z < c.H
    · simp only [Grid.raw, inside, dite_true, r, crystalSpines]
      split
      · split
        · decide
        · split <;> decide
      · decide
    · simp [Grid.raw, inside]
  have append := appendable_of_spine_prefix (four_closure_K rfl x made) pref top
    (fun z q hit => Fin.ext (onlyRow z q hit)) (pin_clock_prefix_grounded tail cap) noOrdinary
  exact ⟨r, root, rMade, .zero ((stackAppend_iff_appendable _ _ (four_closure_K rfl _ rMade)).mpr append)⟩

private theorem zeroTail_crystal_free {positive : 0 < H} (x : Skeleton ⟨4, H, by decide, positive⟩)
    (made : SpatialMake x) (noCrystal : ∀ z q, x z q ≠ .C) :
    ∃ r, RootFamily r ∧ SpatialMake r ∧ TailForm r x 0 := by
  let c : Config := ⟨4, H, by decide, positive⟩
  let raw := Grid.raw Role.empty x
  let floor : Fin H := ⟨0, positive⟩
  have grounded := crystal_free_make_grounded x made noCrystal
  obtain ⟨z, col, atSite⟩ := made_nonempty made
  have pLive : (⟨z.val, col⟩ : Site 4) ∈ occupied raw H :=
    (occupied_iff _ _ _).mpr ⟨z.isLt, by simpa [raw, Grid.raw, z.isLt, spatial] using atSite⟩
  have path := grounded_walk_in x grounded raw H (fun _ h => ⟨h, rfl⟩) pLive
  have extract (p : Site 4) (walk : Reaches (occupied raw H) (supportWalk raw) (·.z == 0) p) :
      ∃ q, x floor q ≠ .empty := by
    induction walk with
    | @seed p hp s =>
      have target : p.z = 0 := beq_iff_eq.mp s
      have empty := ((occupied_iff _ _ _).mp hp).2
      refine ⟨p.q, ?_⟩
      have same : p = ⟨0, p.q⟩ := site_eq_of_coords target rfl
      have present := same ▸ empty
      simpa [raw, Grid.raw, positive, floor] using present
    | step _ _ _ ih => exact ih
  obtain ⟨q, present⟩ := extract _ path
  let material := x floor q
  let r : Skeleton c := groundShape (fun p => if p = q then material else .empty)
  have live : NonemptyGrid spatial r := groundShape_live _ q (by simpa [material] using present)
  have rootAndMade : RootFamily r ∧ SpatialMake r := by
    cases role : material with
    | empty => exact False.elim (present role)
    | C => exact False.elim (noCrystal floor q role)
    | N =>
      have ore : Base spatial r := ⟨live, fun z p => by
        by_cases ground : z.val = 0 <;> by_cases atCol : p = q <;>
          simp [r, groundShape, spatial, role, ground, atCol]⟩
      exact ⟨Or.inl ore, .base ore⟩
    | P =>
      have seed := make_erase _ (groundPin_make c q)
      have eq : erase (groundPins c (fun p => p == q)) = r := by
        funext z p
        by_cases ground : z.val = 0 <;> by_cases there : p = q <;>
          simp [erase, groundPins, r, groundShape, Cell.role, role, ground, there]
      have built : SpatialMake r := eq ▸ seed
      have half : ∃ k, StandardHalf (rotate r k) := by
        by_cases first : q.val < 2
        · refine ⟨0, ?_⟩
          rw [rotate_zero_four]
          refine ⟨live, fun z p outside => ?_⟩
          have apart : p ≠ q := fun eq => by rw [eq] at outside; omega
          simp [r, groundShape, apart]
        · refine ⟨2, nonempty_rotate r 2 live, fun z p outside => ?_⟩
          have test : ∀ p : Fin 4, 2 ≤ p.val → Side.back.keeps p = true := by decide +kernel
          have kept : Side.back.keeps p = true := test p outside
          apply rotate_two_sides r .back (fun z p off => ?_) z p kept
          have apart : p ≠ q := by
            intro same
            subst p
            have yes : Side.back.keeps q = true := by simp [Side.keeps]; change 2 ≤ q.val; omega
            rw [yes] at off
            contradiction
          simp [r, groundShape, apart]
      obtain ⟨k, standard⟩ := half
      exact ⟨Or.inr (Or.inr (Or.inl ⟨k, standard, built⟩)), built⟩
  have pref : ColumnPrefix r x := by
    intro p
    by_cases keep : p = q
    · subst p
      refine ⟨1, by change 1 ≤ H; omega, ?_, ?_⟩
      · intro z
        by_cases lower : z.val < 1
        · have same : z = floor := Fin.ext (by change z.val = 0; omega)
          subst z
          simp [r, groundShape, floor, material]
        · have above : z.val ≠ 0 := by omega
          simp [r, groundShape, lower, above]
      · intro z hit
        exact False.elim (noCrystal z q hit)
    · refine ⟨0, Nat.zero_le _, ?_, ?_⟩
      · intro z
        simp [r, groundShape, keep]
      · intro z hit
        exact False.elim (noCrystal z p hit)
  have initial : G (pinClockPrefix x 0) := pin_clock_prefix_grounded (.zero (StackAppend.refl : StackAppend x x)) positive
  have upper : ∀ p : Site 4, 0 < p.z → Grid.raw .empty r p ≠ .N := by
    intro p above
    simp [Grid.raw, r, groundShape, Nat.ne_of_gt above]
  have append := appendable_of_spine_prefix (four_closure_K rfl x made) pref floor
    (fun z q hit => False.elim (noCrystal z q hit)) initial upper
  exact ⟨r, rootAndMade.1, rootAndMade.2,
    .zero ((stackAppend_iff_appendable _ _ (four_closure_K rfl _ rootAndMade.2)).mpr append)⟩

/-- The largest retained crystal layer bounds the number of tail pins after a new choice of root. -/
theorem four_tailForm_bound_top (four : c.n = 4) (x : Skeleton c) (made : SpatialMake x) (hTop : Nat)
    (ceiling : ∀ z q, x z q = .C → z.val ≤ hTop) :
    ∃ r k, RootFamily r ∧ SpatialMake r ∧ TailForm r x k ∧ k ≤ hTop - 1 := by
  cases c with
  | mk n H width positive =>
    change n = 4 at four
    subst n
    by_cases noCrystal : ∀ z q, x z q ≠ .C
    · obtain ⟨r, root, built, tail⟩ := zeroTail_crystal_free x made noCrystal
      exact ⟨r, 0, root, built, tail, Nat.zero_le _⟩
    · have live : ∃ z q, x z q = .C := by
        apply Classical.byContradiction
        intro none
        exact noCrystal (fun z q hit => none ⟨z, q, hit⟩)
      obtain ⟨start, k, root, built, tail⟩ := (spatialMake_four_tailForm rfl x).mp made
      by_cases good : k ≤ hTop - 1
      · exact ⟨start, k, root, built, tail, good⟩
      obtain ⟨z, q, hit⟩ := live
      have lower := tailForm_pin_le_crystal tail z q hit
      have upper := ceiling z q hit
      have eq : k = hTop := by omega
      have cap : k < H := Nat.lt_of_le_of_lt lower z.isLt
      have onlyRow (z : Fin H) (q : Fin 4) (hit : x z q = .C) : z.val = k := by
        have low := tailForm_pin_le_crystal tail z q hit
        have high := ceiling z q hit
        omega
      obtain ⟨r, root, built, zero⟩ := zeroTail_at_clock made tail cap onlyRow ⟨z, q, hit⟩
      exact ⟨r, 0, root, built, zero, Nat.zero_le _⟩

-- Compute the three depth bounds from the target skeleton.

private def crystalLocations (x : Skeleton c) : List (Fin c.H × Fin c.n) :=
  ((List.finRange c.H).flatMap fun z => (List.finRange c.n).map fun q => (z, q)).filter
    (fun p => x p.1 p.2 == .C)

private theorem crystalLocations_mem (x : Skeleton c) (p : Fin c.H × Fin c.n) :
    p ∈ crystalLocations x ↔ x p.1 p.2 = .C := by
  obtain ⟨z, q⟩ := p
  simp only [crystalLocations, List.mem_filter, beq_iff_eq]
  have all : (z, q) ∈ ((List.finRange c.H).flatMap fun z => (List.finRange c.n).map fun q => (z, q)) :=
    List.mem_flatMap.mpr ⟨z, by simp, List.mem_map.mpr ⟨q, by simp, rfl⟩⟩
  simp [all]

private def lowestCrystalLocations (x : Skeleton c) : List (Fin c.H × Fin c.n) :=
  (crystalLocations x).filter fun p => !(List.finRange c.H).any (fun z => z.val < p.1.val && x z p.2 == .C)

private def crystalHeights (x : Skeleton c) : List Nat := (crystalLocations x).map (·.1.val)

private def crystalColumnCaps (x : Skeleton c) : List Nat := (lowestCrystalLocations x).map fun p =>
  p.1.val - ordinaryBelow x p.1 p.2 - holeBelow x p.1 p.2

/-- Minimum of the lowest crystal height, the highest height minus one, and all column caps. -/
def tailDepthBound (x : Skeleton c) : Nat :=
  min ((crystalHeights x).min?.getD c.H)
    (min ((crystalHeights x).max?.getD 0 - 1) ((crystalColumnCaps x).min?.getD c.H))

private theorem le_getD_min {cells : List Nat} {lower base : Nat} (defaultLe : lower ≤ base)
    (all : ∀ v ∈ cells, lower ≤ v) : lower ≤ cells.min?.getD base := by
  cases eq : cells.min? with
  | none => exact defaultLe
  | some value => exact all value (List.min?_mem eq)

theorem four_tailForm_depth_bound (four : c.n = 4) (x : Skeleton c) (made : SpatialMake x) :
    ∃ r k, RootFamily r ∧ SpatialMake r ∧ TailForm r x k ∧ k ≤ tailDepthBound x := by
  let heights := crystalHeights x
  let high := heights.max?.getD 0
  have ceiling (z : Fin c.H) (q : Fin c.n) (material : x z q = .C) : z.val ≤ high :=
    List.le_max?_getD_of_mem (List.mem_map.mpr ⟨(z, q), (crystalLocations_mem x (z, q)).mpr material, rfl⟩)
  obtain ⟨r, k, root, built, tail, topBound⟩ := four_tailForm_bound_top four x made high ceiling
  have highBound : high ≤ c.H := by
    change heights.max?.getD 0 ≤ c.H
    cases eq : heights.max? with
    | none => simp
    | some value =>
      obtain ⟨p, _, hp⟩ := List.mem_map.mp (List.max?_mem eq)
      change value ≤ c.H
      rw [← hp]
      exact Nat.le_of_lt p.1.isLt
  have defaultLe : k ≤ c.H := by omega
  refine ⟨r, k, root, built, tail, Nat.le_min.mpr ⟨?_, Nat.le_min.mpr ⟨topBound, ?_⟩⟩⟩
  · apply le_getD_min defaultLe
    intro z hz
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
    exact tailForm_pin_le_crystal tail p.1 p.2 ((crystalLocations_mem x p).mp hp)
  · apply le_getD_min defaultLe
    intro budget hb
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
    exact tailForm_pin_le_column_cap tail p.1 p.2
      ((crystalLocations_mem x p).mp (List.mem_filter.mp hp).1)

end TMAM
