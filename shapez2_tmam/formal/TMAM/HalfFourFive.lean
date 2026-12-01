import TMAM.TailNormal

namespace TMAM

private abbrev Four (H : Nat) (positive : 0 < H) : Config := ⟨4, H, by decide, positive⟩
private abbrev unitFour : Config := Four 1 (by decide)

/-- The reflection across the middle of each native half. -/
def mirrorCol (q : Fin 4) : Fin 4 :=
  match q.val with
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨3, by decide⟩
  | _ => ⟨2, by decide⟩

def mirror4 (x : Skeleton (Four H positive)) : Skeleton (Four H positive) := fun z q =>
  x z (mirrorCol q)

private theorem mirror_twice : ∀ q, mirrorCol (mirrorCol q) = q := by decide +kernel

private theorem mirror_keeps (side : Side) : ∀ q : Fin 4, side.keeps (mirrorCol q) = side.keeps q := by
  cases side <;> decide +kernel

private def mirrorColumns : ColumnRelabel 4 where
  forward := mirrorCol
  backward := mirrorCol
  left := mirror_twice
  right := mirror_twice
  adjacent := by decide +kernel

private theorem mirrorRaw (x : Skeleton (Four H positive)) (p : Site 4) :
    Grid.raw .empty (mirror4 x) (mirrorColumns.site p) = Grid.raw .empty x p := by
  rcases p with ⟨z, q⟩
  by_cases inside : z < H
  · change (if h : z < H then mirror4 x ⟨z, h⟩ (mirrorCol q) else .empty) =
      (if h : z < H then x ⟨z, h⟩ q else .empty)
    simp only [dite_eq_left inside]
    change x ⟨z, inside⟩ (mirrorCol (mirrorCol q)) = x ⟨z, inside⟩ q
    rw [mirror_twice]
  · simp [ColumnRelabel.site, Grid.raw, inside]

private theorem mirror_collapse {H : Nat} {positive : 0 < H} (a b : Raw 4 Role) (height : Nat)
    (roles : ∀ p, b (mirrorColumns.site p) = a p) :
    mirror4 (collapse (Four H positive) .empty id a height []) = collapse (Four H positive) .empty id b height [] := by
  funext z q
  have placed := collapse_relabel mirrorColumns a b height roles z (mirrorCol q)
  change collapse (Four H positive) .empty id b height [] z (mirrorCol (mirrorCol q)) =
    collapse (Four H positive) .empty id a height [] z (mirrorCol q) at placed
  rw [mirror_twice] at placed
  exact placed.symm

private theorem mirror_rotate (x : Skeleton (Four H positive)) (k : Nat) :
    mirror4 (rotate x k) = rotate (mirror4 x) (4 - k % 4) := by
  have reverse : ∀ q t : Fin 4, unturnCol (c := unitFour) (mirrorCol q) t.val =
      mirrorCol (unturnCol (c := unitFour) q (4 - t.val)) := by decide +kernel
  funext z q
  change x z (unturnCol (c := Four H positive) (mirrorCol q) k) =
    x z (mirrorCol (unturnCol (c := Four H positive) q (4 - k % 4)))
  have same : unturnCol (c := Four H positive) (mirrorCol q) k =
      unturnCol (c := unitFour) (mirrorCol q) (k % 4) := by
    apply Fin.ext
    simp [unturnCol]
  rw [same]
  exact congrArg (x z) (reverse q ⟨k % 4, Nat.mod_lt _ (by decide)⟩)

private theorem mirror_cut (x : Skeleton (Four H positive)) (side : Side) :
    mirror4 (cut spatial x side) = cut spatial (mirror4 x) side := by
  let a := Grid.raw Role.empty x
  let b := Grid.raw Role.empty (mirror4 x)
  let lower : Raw 4 Role := fun p => if side.keeps p.q then a p else .empty
  let upper : Raw 4 Role := fun p => if side.keeps p.q then b p else .empty
  have roles (p : Site 4) : b (mirrorColumns.site p) = a p := mirrorRaw x p
  have masks (p : Site 4) : upper (mirrorColumns.site p) = lower p := by
    change (if side.keeps (mirrorCol p.q) then b (mirrorColumns.site p) else .empty) = _
    rw [mirror_keeps, roles]
  change mirror4 (collapse _ .empty id lower H (fusionGroups a H)) =
    collapse _ .empty id upper H (fusionGroups b H)
  calc
    _ = mirror4 (collapse (Four H positive) .empty id (removeBroken lower (fusionGroups a H)) H []) :=
      congrArg mirror4 (collapse_spatial_prepared (Four H positive) lower H (fusionGroups a H))
    _ = collapse (Four H positive) .empty id (removeBroken upper (fusionGroups b H)) H [] :=
      mirror_collapse _ _ H (removeBroken_relabel mirrorColumns a b lower upper H roles masks)
    _ = _ := (collapse_spatial_prepared (Four H positive) upper H (fusionGroups b H)).symm

private theorem mirror_swap (x y : Skeleton (Four H positive)) (side : Side) :
    mirror4 (swap spatial x y side) = swap spatial (mirror4 x) (mirror4 y) side := by
  have merge (a b : Skeleton (Four H positive)) : mirror4 (mergeHalves a b) = mergeHalves (mirror4 a) (mirror4 b) := by
    funext z q
    change (if Side.front.keeps (mirrorCol q) then a z (mirrorCol q) else b z (mirrorCol q)) = _
    rw [mirror_keeps]
    rfl
  cases side <;> simp only [swap, merge, mirror_cut]

private theorem mirror_stack (x y : Skeleton (Four H positive)) :
    mirror4 (stack spatial x y) = stack spatial (mirror4 x) (mirror4 y) := by
  apply mirror_collapse _ _ (2 * H + 1)
  intro p
  cases p with
  | mk z q =>
    by_cases lower : z < H + 1
    · have shifted : (mirrorColumns.site ⟨z, q⟩).z < H + 1 := lower
      simpa only [stackInput, lower, shifted, ite_true] using (show Grid.raw spatial.empty (mirror4 x) (mirrorColumns.site ⟨z, q⟩) = Grid.raw spatial.empty x ⟨z, q⟩ from mirrorRaw x ⟨z, q⟩)
    · have shifted : ¬ (mirrorColumns.site ⟨z, q⟩).z < H + 1 := lower
      simp only [stackInput, lower, shifted, ite_false]
      exact mirrorRaw y ⟨z - (H + 1), q⟩

private theorem mirror_pin (x : Skeleton (Four H positive)) :
    mirror4 (pin spatial x) = pin spatial (mirror4 x) := by
  let a := Grid.raw Role.empty x
  let b := Grid.raw Role.empty (mirror4 x)
  have roles (p : Site 4) : b (mirrorColumns.site p) = a p := mirrorRaw x p
  have broken (p : Site 4) :
      (pinBroken (Four H positive) b).any (·.contains (mirrorColumns.site p)) =
        (pinBroken (Four H positive) a).any (·.contains p) :=
    fusion_touches_relabel mirrorColumns a b H (H - 1) (mirrorRaw x) p
  apply mirror_collapse _ _ H
  rintro ⟨z, q⟩
  cases z with
  | zero =>
    change (if b (mirrorColumns.site ⟨0, q⟩) != .empty then Role.P else .empty) =
      (if a ⟨0, q⟩ != .empty then .P else .empty)
    rw [roles]
  | succ z =>
    change (if z < H - 1 && !(pinBroken (Four H positive) b).any (·.contains (mirrorColumns.site ⟨z, q⟩)) then
        b (mirrorColumns.site ⟨z, q⟩) else Role.empty) =
      (if z < H - 1 && !(pinBroken (Four H positive) a).any (·.contains ⟨z, q⟩) then a ⟨z, q⟩ else .empty)
    rw [broken, roles]

private theorem mirror_crystallize (x : Skeleton (Four H positive)) (color : Color) :
    mirror4 (crystallize spatial color x) = crystallize spatial color (mirror4 x) := by
  let a := Grid.raw Role.empty x
  let b := Grid.raw Role.empty (mirror4 x)
  funext z q
  have mirrorLive (p : Site 4) : mirrorColumns.site p ∈ occupied b H ↔ p ∈ occupied a H := by
    have roles : b (mirrorColumns.site p) = a p := mirrorRaw x p
    rw [occupied_iff, occupied_iff, roles]
    rfl
  have same : (occupied a H).any (fun p => z.val ≤ p.z) = (occupied b H).any (fun p => z.val ≤ p.z) := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · rintro hit
      obtain ⟨p, hp, high⟩ := List.any_eq_true.mp hit
      exact List.any_eq_true.mpr ⟨_, (mirrorLive p).mpr hp, high⟩
    · rintro hit
      obtain ⟨⟨h, p⟩, hp, high⟩ := List.any_eq_true.mp hit
      have reflected : mirrorColumns.site ⟨h, mirrorCol p⟩ = ⟨h, p⟩ := by
        change (⟨h, mirrorCol (mirrorCol p)⟩ : Site 4) = ⟨h, p⟩
        rw [mirror_twice]
      exact List.any_eq_true.mpr ⟨⟨h, mirrorCol p⟩, (mirrorLive _).mp (reflected.symm ▸ hp), high⟩
  change (if (occupied a H).any (fun p => z.val ≤ p.z) &&
      (x z (mirrorCol q) == .empty || x z (mirrorCol q) == .P) then Role.C else x z (mirrorCol q)) =
    (if (occupied b H).any (fun p => z.val ≤ p.z) &&
      (x z (mirrorCol q) == .empty || x z (mirrorCol q) == .P) then Role.C else x z (mirrorCol q))
  rw [same]

private theorem mirror_nonempty (x : Skeleton (Four H positive)) (live : NonemptyGrid spatial x) :
    NonemptyGrid spatial (mirror4 x) := by
  obtain ⟨z, q, cell⟩ := live
  refine ⟨z, mirrorCol q, ?_⟩
  change spatial.role (x z (mirrorCol (mirrorCol q))) ≠ .empty
  rwa [mirror_twice]

theorem spatialMake_mirror4 (x : Skeleton (Four H positive)) (made : SpatialMake x) : SpatialMake (mirror4 x) := by
  induction made with
  | @base x initial =>
    exact .base ⟨mirror_nonempty x initial.1, fun z q => initial.2 z (mirrorCol q)⟩
  | @unary x op before live ih =>
    have reflected := mirror_nonempty _ live
    cases op with
    | rotate k =>
      change NonemptyGrid spatial (mirror4 (rotate x k)) at reflected
      simp only [Unary.apply]
      rw [mirror_rotate] at reflected ⊢
      exact .unary (.rotate (4 - k % 4)) ih reflected
    | cut side =>
      change NonemptyGrid spatial (mirror4 (cut spatial x side)) at reflected
      simp only [Unary.apply]
      rw [mirror_cut] at reflected ⊢
      exact .unary (.cut side) ih reflected
    | pin =>
      change NonemptyGrid spatial (mirror4 (pin spatial x)) at reflected
      simp only [Unary.apply]
      rw [mirror_pin] at reflected ⊢
      exact .unary .pin ih reflected
    | crystallize color =>
      change NonemptyGrid spatial (mirror4 (crystallize spatial color x)) at reflected
      simp only [Unary.apply]
      rw [mirror_crystallize] at reflected ⊢
      exact .unary (.crystallize color) ih reflected
    | paint _ => exact ih
  | @binary x y op _ _ live first second =>
    have reflected := mirror_nonempty _ live
    cases op with
    | stack =>
      change NonemptyGrid spatial (mirror4 (stack spatial x y)) at reflected
      simp only [Binary.apply]
      rw [mirror_stack] at reflected ⊢
      exact .binary .stack first second reflected
    | swap side =>
      change NonemptyGrid spatial (mirror4 (swap spatial x y side)) at reflected
      simp only [Binary.apply]
      rw [mirror_swap] at reflected ⊢
      exact .binary (.swap side) first second reflected

private def q0 : Fin 4 := ⟨0, by decide⟩
private def q1 : Fin 4 := ⟨1, by decide⟩
private def q2 : Fin 4 := ⟨2, by decide⟩
private def q3 : Fin 4 := ⟨3, by decide⟩

private theorem four_columns : ∀ q : Fin 4, q = q0 ∨ q = q1 ∨ q = q2 ∨ q = q3 := by decide +kernel

private def quadRows {H : Nat} {positive : 0 < H} (a b c d : Fin H → Role) : Skeleton (Four H positive) := fun z q =>
  match q.val with
  | 0 => a z
  | 1 => b z
  | 2 => c z
  | _ => d z

/-- The main column is q0 and its ordinary/pin assistant is q3. -/
def corner4 {H : Nat} {positive : 0 < H} (main helper : Fin H → Role) : Skeleton (Four H positive) :=
  quadRows main (fun _ => .empty) (fun _ => .empty) helper

private theorem mirror_corner4 {H : Nat} {positive : 0 < H} (main helper : Fin H → Role) :
    mirror4 (corner4 (positive := positive) main helper) = quadRows (fun _ => .empty) main helper (fun _ => .empty) := by
  funext z q
  rcases four_columns q with rfl | rfl | rfl | rfl <;> rfl

private theorem rotate_one_rows {H : Nat} {positive : 0 < H} (a b c d : Fin H → Role) :
    rotate (quadRows (positive := positive) a b c d) 1 = quadRows d a b c := by
  funext z q
  rcases four_columns q with rfl | rfl | rfl | rfl <;>
    simp [rotate, quadRows, Four, q0, q1, q2, q3]
  rw [show ((↑(3 : Fin 4) + 3) % 4 : Nat) = 2 by decide]
  rfl

private theorem rotate_three_rows {H : Nat} {positive : 0 < H} (a b c d : Fin H → Role) :
    rotate (quadRows (positive := positive) a b c d) 3 = quadRows b c d a := by
  funext z q
  rcases four_columns q with rfl | rfl | rfl | rfl <;>
    simp [rotate, quadRows, Four, q0, q1, q2, q3]
  rw [show ((↑(3 : Fin 4) + 1) % 4 : Nat) = 0 by decide]
  rfl

private theorem rotate_nonempty_four (x : Skeleton (Four H positive)) (k : Nat) (live : NonemptyGrid spatial x) :
    NonemptyGrid spatial (rotate x k) := by
  obtain ⟨z, q, cell⟩ := live
  refine ⟨z, turnCol (c := Four H positive) q k, ?_⟩
  change spatial.role (x z (unturnCol (turnCol (c := Four H positive) q k) k)) ≠ .empty
  rwa [unturn_turn]

private theorem make_rotate_four (x : Skeleton (Four H positive)) (k : Nat) (made : SpatialMake x) :
    SpatialMake (rotate x k) := .unary (.rotate k) made (rotate_nonempty_four _ _ (made_nonempty made))

private theorem cut_front_without_crossing (x T : Skeleton (Four H positive)) (stable : Stable T)
    (mask : ∀ z q, (if Side.front.keeps q then x z q else .empty) = T z q)
    (crystals : ∀ z q, x z q = .C → Side.front.keeps q = true) : cut spatial x .front = T := by
  let raw := Grid.raw Role.empty x
  let kept : Raw 4 Role := fun p => if Side.front.keeps p.q then raw p else .empty
  have maskEq : kept = Grid.raw .empty T := by
    funext p
    by_cases inside : p.z < H
    · simpa [kept, raw, Grid.raw, inside] using mask ⟨p.z, inside⟩ p.q
    · simp [kept, raw, Grid.raw, inside]
  have allCrystals (p : Site 4) (role : raw p = .C) : Side.front.keeps p.q = true := by
    by_cases within : p.z < H
    · exact crystals ⟨p.z, within⟩ p.q (by simpa [raw, Grid.raw, within] using role)
    · simp [raw, Grid.raw, within] at role
  have intact : removeBroken kept (fusionGroups raw H) = kept := by
    funext p
    unfold removeBroken
    split
    · rename_i deleted
      obtain ⟨g, hg, _⟩ := List.any_eq_true.mp deleted
      obtain ⟨member, empty⟩ := List.mem_filter.mp hg
      obtain ⟨s, hs, vacant⟩ := List.any_eq_true.mp empty
      have role := fusionGroups_sites_crystal raw H member hs
      simp [kept, allCrystals s role, role] at vacant
    · rfl
  calc
    cut spatial x .front = collapse (Four H positive) .empty id (removeBroken kept (fusionGroups raw H)) H [] :=
      collapse_spatial_prepared (Four H positive) kept H (fusionGroups raw H)
    _ = spatialF T := congrArg (fun r => collapse (Four H positive) .empty id r H []) (intact.trans maskEq)
    _ = T := stable

private theorem front_flags : Side.front.keeps q0 = true ∧ Side.front.keeps q1 = true ∧
    Side.front.keeps q2 = false ∧ Side.front.keeps q3 = false := by decide +kernel

private theorem back_flags : Side.back.keeps q0 = false ∧ Side.back.keeps q1 = false ∧
    Side.back.keeps q2 = true ∧ Side.back.keeps q3 = true := by decide +kernel

private theorem finish_corners {H : Nat} {positive : 0 < H} (T : Skeleton (Four H positive))
    (half : StandardHalf T) (stable : Stable T) (a b : Fin H → Role)
    (aFree : ∀ z, a z ≠ .C) (bFree : ∀ z, b z ≠ .C)
    (made : SpatialMake (quadRows (positive := positive) (fun z => T z q0) (fun z => T z q1) a b)) : SpatialMake T := by
  let x := quadRows (positive := positive) (fun z => T z q0) (fun z => T z q1) a b
  have eq : cut spatial x .front = T := by
    apply cut_front_without_crossing x T stable
    · intro z q
      rcases four_columns q with rfl | rfl | rfl | rfl
      · exact ite_eq_left front_flags.1
      · exact ite_eq_left front_flags.2.1
      · simp only [front_flags.2.2.1, Bool.false_eq_true, ite_false]; exact (half.2 z q2 (by change 2 ≤ 2; decide)).symm
      · simp only [front_flags.2.2.2, Bool.false_eq_true, ite_false]; exact (half.2 z q3 (by change 2 ≤ 3; decide)).symm
    · intro z q hit
      rcases four_columns q with rfl | rfl | rfl | rfl
      · exact front_flags.1
      · exact front_flags.2.1
      · exact False.elim (aFree z hit)
      · exact False.elim (bFree z hit)
  have live : NonemptyGrid spatial (cut spatial x .front) := eq.symm ▸ half.1
  have result : SpatialMake (cut spatial x .front) := .unary (.cut .front) made live
  rwa [eq] at result

/-- Assemble outward-facing corners, then settle the target in the native front half. -/
theorem four_half_of_corners {H : Nat} {positive : 0 < H} (T : Skeleton (Four H positive))
    (half : StandardHalf T) (stable : Stable T)
    (first : (∃ z, T z q0 ≠ .empty) → ∃ u : Fin H → Role, (∀ z, u z ≠ .C) ∧
      SpatialMake (corner4 (positive := positive) (fun z => T z q0) u))
    (second : (∃ z, T z q1 ≠ .empty) → ∃ v : Fin H → Role, (∀ z, v z ≠ .C) ∧
      SpatialMake (mirror4 (corner4 (positive := positive) (fun z => T z q1) v))) : SpatialMake T := by
  let blank : Fin H → Role := fun _ => .empty
  by_cases aLive : ∃ z, T z q0 ≠ .empty
  · obtain ⟨a, aFree, aMade⟩ := first aLive
    by_cases bLive : ∃ z, T z q1 ≠ .empty
    · obtain ⟨b, bFree, bMade⟩ := second bLive
      let left := quadRows (positive := positive) a (fun z => T z q0) blank blank
      let right := quadRows (positive := positive) blank blank (fun z => T z q1) b
      have leftMade : SpatialMake left := by
        have move := make_rotate_four _ 1 aMade
        change SpatialMake (rotate (quadRows _ _ _ _) 1) at move
        rw [rotate_one_rows] at move
        exact move
      have rightMade : SpatialMake right := by
        rw [mirror_corner4] at bMade
        have move := make_rotate_four _ 1 bMade
        rw [rotate_one_rows] at move
        exact move
      have cutL : cut spatial left .front = left := cut_idempotent_of_confined_K _ _ (four_closure_K rfl _ leftMade) (by
        intro z q off
        rcases four_columns q with rfl | rfl | rfl | rfl
        · simp [front_flags.1] at off
        · simp [front_flags.2.1] at off
        · rfl
        · rfl)
      have cutR : cut spatial right .back = right := cut_idempotent_of_confined_K _ _ (four_closure_K rfl _ rightMade) (by
        intro z q off
        rcases four_columns q with rfl | rfl | rfl | rfl
        · rfl
        · rfl
        · simp [back_flags.2.2.1] at off
        · simp [back_flags.2.2.2] at off)
      have join : swap spatial left right .front = quadRows a (fun z => T z q0) (fun z => T z q1) b := by
        change mergeHalves (cut spatial left .front) (cut spatial right .back) = _
        rw [cutL, cutR]
        funext z q
        rcases four_columns q with rfl | rfl | rfl | rfl
        · exact ite_eq_left front_flags.1
        · exact ite_eq_left front_flags.2.1
        · simp only [mergeHalves, front_flags.2.2.1, Bool.false_eq_true, ite_false]; rfl
        · simp only [mergeHalves, front_flags.2.2.2, Bool.false_eq_true, ite_false]; rfl
      obtain ⟨z, hit⟩ := aLive
      have live : NonemptyGrid spatial (swap spatial left right .front) := by
        rw [join]
        exact ⟨z, q1, hit⟩
      have built := make_rotate_four _ 3 (.binary (.swap .front) leftMade rightMade live)
      change SpatialMake (rotate (swap spatial left right .front) 3) at built
      rw [join, rotate_three_rows] at built
      exact finish_corners T half stable b a bFree aFree built
    · have vacant : (fun z => T z q1) = blank := by
        funext z
        apply Classical.byContradiction
        intro hit
        exact bLive ⟨z, hit⟩
      apply finish_corners T half stable blank a (by intro z; decide) aFree
      rw [vacant]
      exact aMade
  · have bLive : ∃ z, T z q1 ≠ .empty := by
      obtain ⟨z, q, hit⟩ := half.1
      rcases four_columns q with rfl | rfl | rfl | rfl
      · exact False.elim (aLive ⟨z, hit⟩)
      · exact ⟨z, hit⟩
      · exact False.elim (hit (half.2 z q2 (by change 2 ≤ 2; decide)))
      · exact False.elim (hit (half.2 z q3 (by change 2 ≤ 3; decide)))
    obtain ⟨b, bFree, bMade⟩ := second bLive
    have vacant : (fun z => T z q0) = blank := by
      funext z
      apply Classical.byContradiction
      intro hit
      exact aLive ⟨z, hit⟩
    apply finish_corners T half stable b blank bFree (by intro z; decide)
    rw [vacant, ← mirror_corner4]
    exact bMade

private def readColumn (col : List Role) (z : Nat) : Role := col[z]?.getD .empty

/-- A crystal over an empty cell and the nearest occupied position below it. -/
private def gaps (col : List Role) : List (Nat × Nat) :=
  (List.range col.length).filterMap fun r =>
    if 0 < r && readColumn col r == .C && readColumn col (r - 1) == .empty then
      ((List.range r).reverse.find? (fun m => readColumn col m != .empty)).map (r, ·)
    else none

/-- The gap whose ordinary landing cell is above an empty cell. -/
private def suspendedGap (col : List Role) : Option (Nat × Nat) :=
  (gaps col).find? fun (_, m) => 0 < m && readColumn col (m - 1) == .empty

private def cornerHelper (col : List Role) : List Role :=
  (List.range col.length).map fun z =>
    match suspendedGap col with
    | some (r, m) => if z = 0 || (m < z && z < r) then .P else .N
    | none => if (gaps col).any (fun (r, _) => z + 1 == r) then .P else .N

namespace WitnessPlan

private def atWindow (start : Nat) (plan : WitnessPlan) : WitnessPlan :=
  .unary (.rotate start) (.unary (.cut .front) (.unary (.rotate ((4 - start) % 4)) plan))

private def joinAt (start : Nat) (left right : WitnessPlan) : WitnessPlan :=
  let turn := (4 - start) % 4
  .unary (.rotate start) (.binary (.swap .front) (.unary (.rotate turn) left) (.unary (.rotate turn) right))

private def feed (q : Nat) (cell : Role) (otherOrdinary : Nat := 0) : WitnessPlan :=
  .seed (if cell == .N then otherOrdinary + 2^q else otherOrdinary)
    (if cell == .P then 2^q else 0)

private def addFeeds (initial : WitnessPlan) (layers : List WitnessPlan) : WitnessPlan :=
  layers.foldl (fun lower layer => .binary .stack lower layer) initial

/-- Build a ground column by stacking N/P layers, then isolating a dense crystal core if needed. -/
private def solidColumn (q : Nat) (cells : List Role) : WitnessPlan :=
  let highest := ((List.range cells.length).reverse.find? (fun z => readColumn cells z == .C))
  match highest with
  | none => addFeeds (feed q (readColumn cells 0)) (cells.drop 1 |>.map (feed q ·))
  | some top =>
    let pinCount := (cells.takeWhile (· == .P)).length
    let scaffold := 15 - 2^q
    let core := (cells.take (top + 1)).drop pinCount |>.map fun cell =>
      feed q (if cell == .C then .P else cell) scaffold
    let compact := addFeeds (core.headD (.seed 15 0)) (core.drop 1)
    let crystal : WitnessPlan := .unary (.crystallize .uncolored) compact
    let isolated := (crystal.atWindow ((q + 3) % 4)).atWindow q
    let lifted := (List.range pinCount).foldl (fun p _ => .unary .pin p) isolated
    addFeeds lifted (cells.drop (top + 1) |>.map (feed q ·))

private def simpleCorner (col : List Role) : WitnessPlan :=
  let cap := col.length
  match (List.range cap).reverse.find? (fun z => readColumn col z == .C) with
  | none =>
    let layers := col.map (feed 0 · 8)
    addFeeds (layers.headD (.seed 8 0)) (layers.drop 1)
  | some top =>
    let raised := (gaps col).foldl (fun acc (r, m) => (acc.set (r - 1) .N).set m .empty) col
    let deleted := (List.range (top + 1)).filter (fun z => readColumn raised z == .empty)
    let main := (List.range (top + 1)).map fun z =>
      if deleted.contains z then .C else readColumn raised z
    let brace := solidColumn 3 ((cornerHelper col).take (top + 1))
    let prepared := joinAt 0 (solidColumn 0 main) brace
    let source := addFeeds prepared ((col.drop (top + 1)).map (feed 0 · 8))
    if deleted.isEmpty then source else
      let trigger := (List.range cap).map fun z => if deleted.contains z then .C else .N
      (joinAt 3 source (solidColumn 1 trigger)).atWindow 3

private def pinCorner (col : List Role) (r m : Nat) : WitnessPlan :=
  let cap := col.length
  let top := ((List.range cap).reverse.find? (fun z => readColumn col z == .C)).getD 0
  let main := (List.range top).map fun z =>
    if readColumn col (z + 1) == .C then .C
    else if z + 2 == r then .N
    else if z + 2 < r && readColumn col 0 == .P then .C
    else if z + 3 == r then readColumn col 0 else .empty
  let bottom := (main.takeWhile (· == .empty)).length
  let full := List.replicate bottom Role.C ++ main.drop bottom
  let plain := List.replicate cap Role.N
  let anchor := List.replicate (m - 1) Role.N ++ List.replicate (r - m - 1) Role.C ++ [.N]
  let retained := joinAt 0 (solidColumn 0 full) (solidColumn 3 plain)
  let temporary := List.replicate bottom Role.C ++ List.replicate (cap - bottom) Role.N
  let source := (joinAt 3 retained (solidColumn 1 temporary)).atWindow 3
  let released := (joinAt 3 source (solidColumn 1 plain)).atWindow 0
  let assembled := (joinAt 0 released (solidColumn 3 anchor)).atWindow 3
  let trigger := joinAt 0 (solidColumn 1 (List.replicate (r - 1) Role.P ++ [.N]))
    (solidColumn 2 (List.replicate cap Role.C))
  let lifted : WitnessPlan := .unary .pin (joinAt 3 assembled trigger)
  let layers := (List.range cap).drop (m + 1) |>.map fun z =>
    let main := if top < z then readColumn col z else .empty
    let brace : Role := if z < r then .P else .N
    .seed ((if main == .N then 1 else 0) + if brace == .N then 8 else 0)
      ((if main == .P then 1 else 0) + if brace == .P then 8 else 0)
  (addFeeds lifted layers).atWindow 3

private def corner (col : List Role) : WitnessPlan :=
  match suspendedGap col with
  | none => simpleCorner col
  | some (r, m) => pinCorner col r m

end WitnessPlan

private def columnOf (col : List Role) (z : Fin H) : Role := readColumn col z.val

private def cornerMatches (H : Nat) (positive : 0 < H) (col : List Role) : Bool :=
  let c := Four H positive
  let target := corner4 (positive := positive) (columnOf col) (columnOf (cornerHelper col))
  match (WitnessPlan.corner col).run c with
  | none => false
  | some result =>
    (List.finRange H).all (fun z => (List.finRange 4).all (fun q => result z q == target z q)) &&
    (List.finRange H).all (fun z => columnOf (cornerHelper col) z != .C)

private def roles : List Role := [.empty, .N, .C, .P]

private def columns : Nat → List (List Role)
  | 0 => [[]]
  | len + 1 => roles.flatMap fun role => (columns len).map (role :: ·)

private theorem mem_columns (col : List Role) : col ∈ columns col.length := by
  induction col with
  | nil => simp [columns]
  | cons role rest ih =>
    apply List.mem_flatMap.mpr
    exact ⟨role, by cases role <;> simp [roles], List.mem_map.mpr ⟨rest, ih, rfl⟩⟩

private def required (col : List Role) : Bool := admissible col && col.any (· != .empty)

private def validCorner (H : Nat) (positive : 0 < H) (col : List Role) : Bool :=
  !required col || cornerMatches H positive col

private theorem corner_from_check {H : Nat} {positive : 0 < H} {col : List Role}
    (verified : cornerMatches H positive col = true) :
    (∀ z : Fin H, columnOf (cornerHelper col) z ≠ .C) ∧
    SpatialMake (corner4 (positive := positive) (columnOf col) (columnOf (cornerHelper col))) := by
  unfold cornerMatches at verified
  cases replay : (WitnessPlan.corner col).run (Four H positive) with
  | none => simp [replay] at verified
  | some result =>
    simp only [replay] at verified
    obtain ⟨same, helper⟩ := Bool.and_eq_true_iff.mp verified
    refine ⟨fun z => ?_, witnessPlan_matches (WitnessPlan.corner col) _ (fun z q => ?_)⟩
    · simpa using List.all_eq_true.mp helper z (List.mem_finRange z)
    · have row := List.all_eq_true.mp same z (List.mem_finRange z)
      have cell := List.all_eq_true.mp row q (List.mem_finRange q)
      simp only [beq_iff_eq] at cell
      simp [replay, cell]

private theorem columnOf_finRange (col : Fin H → Role) :
    columnOf ((List.finRange H).map col) = col := by
  funext z
  simp [columnOf, readColumn, List.getElem_finRange]

/-- Two crystal gaps within five layers would violate the rule between successive crystals. -/
theorem four_admissible_gaps_le_one (col : List Role) (le5 : col.length ≤ 5)
    (good : admissible col = true) : (gaps col).length ≤ 1 := by
  let check := fun cells : List Role => !admissible cells || decide ((gaps cells).length ≤ 1)
  have covered (H : Nat) (bound : H ≤ 5) : (columns H).all check = true := by
    have heights : H = 0 ∨ H = 1 ∨ H = 2 ∨ H = 3 ∨ H = 4 ∨ H = 5 := by omega
    rcases heights with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have verified := List.all_eq_true.mp (covered col.length le5) col (mem_columns col)
  simpa [check, good] using verified

private theorem corners_checked_1 : (columns 1).all (validCorner 1 (by decide)) = true := by decide +kernel
private theorem corners_checked_2 : (columns 2).all (validCorner 2 (by decide)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem corners_checked_3 : (columns 3).all (validCorner 3 (by decide)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem corners_checked_4 : (columns 4).all (validCorner 4 (by decide)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
private theorem corners_checked_5 (role : Role) :
    ((columns 4).map (role :: ·)).all (validCorner 5 (by decide)) = true := by
  cases role <;> decide +kernel

private theorem corners_checked {H : Nat} (positive : 0 < H) (le5 : H ≤ 5) :
    (columns H).all (validCorner H positive) = true := by
  have heights : H = 1 ∨ H = 2 ∨ H = 3 ∨ H = 4 ∨ H = 5 := by omega
  rcases heights with rfl | rfl | rfl | rfl | rfl
  · exact corners_checked_1
  · exact corners_checked_2
  · exact corners_checked_3
  · exact corners_checked_4
  · change (roles.flatMap fun role => (columns 4).map (role :: ·)).all _ = true
    rw [List.all_flatMap]
    apply List.all_eq_true.mpr
    intro role _
    exact corners_checked_5 role

/-- The nearest occupied site below a crystal gap has an empty cell underneath. -/
def SuspendedLanding (col : List Role) : Prop := (suspendedGap col).isSome = true

private def suspendedColumns (H : Nat) : List (List Role) :=
  match H with
  | 4 => [[.empty, .N, .empty, .C]]
  | 5 => (roles.map fun last => [.empty, .N, .empty, .C, last]) ++
    [[.empty, .N, .empty, .empty, .C]] ++
    ([.empty, .N, .P].map fun first => [first, .empty, .N, .empty, .C])
  | _ => []

/-- Exact classification of admissible columns requiring a suspended landing. -/
theorem four_suspended_columns_le5 (H : Nat) (le5 : H ≤ 5) :
    ((columns H).filter (fun col => admissible col && (suspendedGap col).isSome)).Perm
      (suspendedColumns H) := by
  have heights : H = 0 ∨ H = 1 ∨ H = 2 ∨ H = 3 ∨ H = 4 ∨ H = 5 := by omega
  rcases heights with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem four_corner_make_le5 {H : Nat} {positive : 0 < H} (le5 : H ≤ 5) (col : Fin H → Role)
    (good : admissible ((List.finRange H).map col) = true) (live : ∃ z, col z ≠ .empty) :
    ∃ helper : Fin H → Role, (∀ z, helper z ≠ .C) ∧ SpatialMake (corner4 (positive := positive) col helper) := by
  let cells := (List.finRange H).map col
  have size : cells.length = H := by simp [cells]
  have member : cells ∈ columns H := size ▸ mem_columns cells
  have verified := List.all_eq_true.mp (corners_checked positive le5) cells member
  obtain ⟨z, present⟩ := live
  have nonempty : cells.any (· != .empty) = true := by
    apply List.any_eq_true.mpr
    exact ⟨col z, List.mem_map.mpr ⟨z, List.mem_finRange z, rfl⟩, by simpa using present⟩
  have verified : cornerMatches H positive cells = true := by
    simpa [validCorner, required, show admissible cells = true from good, nonempty] using verified
  have result := corner_from_check verified
  rw [show columnOf cells = col from columnOf_finRange col] at result
  exact ⟨_, result⟩

/-- Fill and remove auxiliary crystals when each gap lands on an existing support. -/
theorem four_simple_corner_make_le5 {H : Nat} {positive : 0 < H} (le5 : H ≤ 5) (col : Fin H → Role)
    (good : admissible ((List.finRange H).map col) = true) (live : ∃ z, col z ≠ .empty)
    (_simple : ¬ SuspendedLanding ((List.finRange H).map col)) :
    ∃ helper : Fin H → Role, (∀ z, helper z ≠ .C) ∧ SpatialMake (corner4 (positive := positive) col helper) :=
  four_corner_make_le5 le5 col good live

/-- Use a temporary crystal anchor and a pin to release a suspended landing. -/
theorem four_pin_corner_make_le5 {H : Nat} {positive : 0 < H} (le5 : H ≤ 5) (col : Fin H → Role)
    (good : admissible ((List.finRange H).map col) = true) (live : ∃ z, col z ≠ .empty)
    (_suspended : SuspendedLanding ((List.finRange H).map col)) :
    ∃ helper : Fin H → Role, (∀ z, helper z ≠ .C) ∧ SpatialMake (corner4 (positive := positive) col helper) :=
  four_corner_make_le5 le5 col good live

/-- Theory II, Theorems 1.2 and 2.2. The half occupies the native front two columns. -/
theorem four_half_make_iff_le5 {c : Config} (four : c.n = 4) (le5 : c.H ≤ 5)
    (T : Skeleton c) (half : StandardHalf T) : SpatialMake T ↔ Stable T ∧ A T := by
  constructor
  · intro made
    exact ⟨controllable_stable T (four_closure_K four T made), spatialMake_implies_A T made⟩
  · obtain ⟨n, H, width, height⟩ := c
    change n = 4 at four
    subst n
    rintro ⟨stable, columnsGood⟩
    apply four_half_of_corners T half stable
    · exact four_corner_make_le5 le5 (fun z => T z q0) (columnsGood q0)
    · intro live
      obtain ⟨helper, free, made⟩ := four_corner_make_le5 (positive := height) le5 (fun z => T z q1)
        (columnsGood q1) live
      exact ⟨helper, free, spatialMake_mirror4 _ made⟩

theorem four_half_make_iff_4l (T : Skeleton (Four 4 (by decide))) (half : StandardHalf T) :
    SpatialMake T ↔ Stable T ∧ A T := four_half_make_iff_le5 rfl (by decide) T half

theorem four_half_make_iff_5l (T : Skeleton (Four 5 (by decide))) (half : StandardHalf T) :
    SpatialMake T ↔ Stable T ∧ A T := four_half_make_iff_le5 rfl (by decide) T half

theorem make_four_half_iff_le5 {c : Config} (four : c.n = 4) (le5 : c.H ≤ 5)
    (T : Shape c) (half : StandardHalf (erase T)) : Make T ↔ Stable (erase T) ∧ A (erase T) :=
  (make_iff_spatialMake T).trans (four_half_make_iff_le5 four le5 _ half)

end TMAM
