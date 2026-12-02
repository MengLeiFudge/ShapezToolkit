import TMAM.SixFourClosure

/-!
# 六象限四层的半形判据核心（理论 III）

本文件把 [理论 III](../../docs/theory/zh/03-six-quadrants-4l.md) 的三列半形判据
（`n = 6`、`H = 4`，前半面为 `q0 q1 q2`）落成可复用的定义与结构结论：

* `sixFour`：六象限四层配置；
* `StandardHalf6`：前半面标准形（非空 + 后半面全空）；
* `acceptsHalf6`：整列规则 A + 静止判据 + 剥离或失败域双侧分支；
* `mirror6`：每半内部的列镜像，及其对规则 A、静止、非空与判据本身的对称性。

工程实现见 `corners.py :: CornerBuilder.supported_half` 与 `_four_layer_half`
（剥离、顶层双格补齐、顶助手末刀、低侧双格释放三条分支）。
-/

namespace TMAM

/-- 前半面标准形：整图非空，且 `q3 q4 q5` 全空。 -/
def StandardHalf6 (x : Skeleton sixFour) : Prop :=
  NonemptyGrid spatial x ∧ ∀ z q, 3 ≤ q.val → x z q = .empty

theorem standardHalf6_columns (x : Skeleton sixFour) (half : StandardHalf6 x) :
    (∀ z, x z ⟨3, by decide⟩ = .empty) ∧ (∀ z, x z ⟨4, by decide⟩ = .empty) ∧
      (∀ z, x z ⟨5, by decide⟩ = .empty) :=
  ⟨fun z => half.2 z _ (by decide), fun z => half.2 z _ (by decide),
    fun z => half.2 z _ (by decide)⟩

/-- 半形第 `q` 列的剖面。 -/
def columnProfile6 (x : Skeleton sixFour) (q : Fin 6) : Fin 4 → Role := fun z => x z q

/-- 半形全部六列的规则 A。 -/
def admissibleHalf6 (x : Skeleton sixFour) : Bool :=
  (List.finRange 6).all fun q => admissible ((List.finRange 4).map (columnProfile6 x q))

theorem admissibleHalf6_iff (x : Skeleton sixFour) : admissibleHalf6 x = true ↔ A x := by
  simp [admissibleHalf6, A, List.all_eq_true, List.mem_finRange]
  rfl

/-- 逐格比较两张网格。 -/
def sameGrid6 (x y : Skeleton sixFour) : Bool :=
  (List.finRange 4).all fun z => (List.finRange 6).all fun q => x z q == y z q

theorem sameGrid6_iff (x y : Skeleton sixFour) : sameGrid6 x y = true ↔ x = y := by
  simp [sameGrid6, List.all_eq_true, beq_iff_eq, funext_iff]

/-- 静止判据：空间结算不动。 -/
def stableB (x : Skeleton sixFour) : Bool := sameGrid6 (spatialF x) x

/-! ## 每半内部的列镜像 -/

/-- 前后半面各自的内部反射：`q0↔q2`、`q1` 不动、`q3↔q5`、`q4` 不动。 -/
def mirrorCol6 (q : Fin 6) : Fin 6 :=
  match q.val with
  | 0 => ⟨2, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨0, by decide⟩
  | 3 => ⟨5, by decide⟩
  | 4 => ⟨4, by decide⟩
  | _ => ⟨3, by decide⟩

def mirror6 (x : Skeleton sixFour) : Skeleton sixFour := fun z q => x z (mirrorCol6 q)

private theorem mirror_twice : ∀ q : Fin 6, mirrorCol6 (mirrorCol6 q) = q := by decide +kernel

private theorem mirror_keeps (side : Side) : ∀ q : Fin 6,
    side.keeps (mirrorCol6 q) = side.keeps q := by
  cases side <;> decide +kernel

private def mirrorColumns : ColumnRelabel 6 where
  forward := mirrorCol6
  backward := mirrorCol6
  left := mirror_twice
  right := mirror_twice
  adjacent := by decide +kernel

theorem mirror6_twice (x : Skeleton sixFour) : mirror6 (mirror6 x) = x := by
  funext z q
  change x z (mirrorCol6 (mirrorCol6 q)) = x z q
  rw [mirror_twice]

theorem mirror6_injective {x y : Skeleton sixFour} (h : mirror6 x = mirror6 y) : x = y := by
  funext z q
  have point := congrFun (congrFun h z) (mirrorCol6 q)
  simpa only [mirror6, mirror_twice] using point

private theorem mirrorRaw (x : Skeleton sixFour) (p : Site 6) :
    Grid.raw .empty (mirror6 x) (mirrorColumns.site p) = Grid.raw .empty x p := by
  rcases p with ⟨z, q⟩
  by_cases inside : z < 4
  · change (if h : z < 4 then mirror6 x ⟨z, h⟩ (mirrorCol6 q) else .empty) =
      (if h : z < 4 then x ⟨z, h⟩ q else .empty)
    simp only [dite_eq_left inside]
    change x ⟨z, inside⟩ (mirrorCol6 (mirrorCol6 q)) = x ⟨z, inside⟩ q
    rw [mirror_twice]
  · simp [ColumnRelabel.site, Grid.raw, inside]

private theorem mirror_collapse (a b : Raw 6 Role) (height : Nat)
    (roles : ∀ p, b (mirrorColumns.site p) = a p) :
    mirror6 (collapse sixFour .empty id a height []) =
      collapse sixFour .empty id b height [] := by
  funext z q
  have placed := collapse_relabel (c := sixFour) mirrorColumns a b height roles z (mirrorCol6 q)
  change collapse sixFour .empty id b height [] z (mirrorCol6 (mirrorCol6 q)) =
    collapse sixFour .empty id a height [] z (mirrorCol6 q) at placed
  rw [mirror_twice] at placed
  exact placed.symm

theorem spatialF_mirror (x : Skeleton sixFour) : spatialF (mirror6 x) = mirror6 (spatialF x) := by
  let a := Grid.raw Role.empty x
  let b := Grid.raw Role.empty (mirror6 x)
  have roles (p : Site 6) : b (mirrorColumns.site p) = a p := mirrorRaw x p
  exact (mirror_collapse a b 4 roles).symm

theorem stableB_mirror (x : Skeleton sixFour) : stableB (mirror6 x) = stableB x := by
  unfold stableB
  rw [spatialF_mirror]
  apply Bool.eq_iff_iff.mpr
  rw [sameGrid6_iff, sameGrid6_iff]
  exact ⟨fun e => mirror6_injective e, fun e => by rw [e]⟩

theorem admissibleHalf6_mirror (x : Skeleton sixFour) :
    admissibleHalf6 (mirror6 x) = admissibleHalf6 x := by
  apply Bool.eq_iff_iff.mpr
  rw [admissibleHalf6_iff, admissibleHalf6_iff]
  constructor
  · intro h q
    have hit := h (mirrorCol6 q)
    change admissible ((List.finRange 4).map (fun z => x z (mirrorCol6 (mirrorCol6 q)))) = true at hit
    simpa only [mirror_twice] using hit
  · intro h q
    exact h (mirrorCol6 q)

/-- The kept cells before applying gravity and fusion deletion at a native seam. -/
def sixCutMask (x : Skeleton sixFour) (side : Side) : Skeleton sixFour :=
  fun z q => if side.keeps q then x z q else .empty

/-- After removing q0, groups meeting q2 can use the outer pillar.
The lowest site of each remaining non-pin group in q1 needs a local stop. -/
def peelLeftPass (x : Skeleton sixFour) : Bool :=
  let raw := Grid.raw .empty (fun z q => if q = 1 ∨ q = 2 then x z q else .empty : Skeleton sixFour)
  (adhesionGroups raw 4).all fun g =>
    if g.all (fun p => p.q == 1 && raw p != .P) then
      let bottom := (g.map Site.z).min?.getD 0
      bottom == 0 || raw ⟨bottom - 1, 1⟩ != .empty
    else true

def peelRightPass (x : Skeleton sixFour) : Bool := peelLeftPass (mirror6 x)

def peelB (x : Skeleton sixFour) : Bool := peelLeftPass x || peelRightPass x

private def nonPin6 (r : Role) : Bool := r == .N || r == .C

/-- The oriented failure domain, with the low suspension held by q0. -/
def bilateralFailure6 (x : Skeleton sixFour) : Bool :=
  x 0 1 == .empty && x 1 1 == .N && x 2 1 == .empty && nonPin6 (x 3 1) &&
  x 0 0 != .empty && nonPin6 (x 1 0) && (x 3 0 == .empty || x 3 0 == .P) &&
  x 0 2 != .empty && x 1 2 == .P && x 2 2 != .empty && nonPin6 (x 3 2)

/-- The three constructive branches on the oriented failure domain. -/
def bilateralB (x : Skeleton sixFour) : Bool :=
  (x 3 1 == .N && x 3 2 == .N) ||
  (x 3 1 == .N && (x 2 0 == .N || (x 1 0 == .N && x 2 0 != .C))) ||
  (x 3 1 == .C && x 1 0 == .N && x 2 0 != .C && x 2 2 == .P)

/-- The two forbidden branches in the oriented failure domain. -/
def sixFourForbidden (x : Skeleton sixFour) : Bool := bilateralFailure6 x &&
  ((x 3 1 == .C && (x 1 0 == .C || x 2 0 == .C || x 2 2 != .P)) ||
   (x 3 1 == .N && x 3 2 == .C && (x 1 0 == .C || x 2 0 == .C) && x 2 0 != .N))

/-- On the oriented domain, the allowed branches and forbidden branches are complementary. -/
theorem sixFourForbidden_eq_not_bilateralB (x : Skeleton sixFour) (shape : bilateralFailure6 x = true) :
    sixFourForbidden x = !bilateralB x := by
  have casesOf (r : Role) : nonPin6 r = true → r = .N ∨ r = .C := by cases r <;> decide
  have facts := shape
  simp only [bilateralFailure6, Bool.and_eq_true_iff] at facts
  have l := casesOf (x 1 0) facts.1.1.1.1.1.2
  have m := casesOf (x 3 1) facts.1.1.1.1.1.1.1.2
  have r := casesOf (x 3 2) facts.2
  rcases l with lo | lo <;> rcases m with middle | middle <;> rcases r with hi | hi <;>
    cases l2 : x 2 0 <;> cases r2 : x 2 2 <;>
    simp only [sixFourForbidden,shape,bilateralB,lo,middle,hi,l2,r2] <;> decide

/-- The candidate scan checks the rule-A and stability prerequisites first. -/
def acceptsHalf6 (x : Skeleton sixFour) : Bool :=
  stableB x && admissibleHalf6 x && (peelB x ||
    ((bilateralFailure6 x && bilateralB x) || (bilateralFailure6 (mirror6 x) && bilateralB (mirror6 x))))

theorem acceptsHalf6_iff (x : Skeleton sixFour) :
    acceptsHalf6 x = true ↔ Stable x ∧ A x ∧
      (peelB x = true ∨ (bilateralFailure6 x && bilateralB x) = true ∨
        (bilateralFailure6 (mirror6 x) && bilateralB (mirror6 x)) = true) := by
  simp [acceptsHalf6, stableB, sameGrid6_iff, Stable, admissibleHalf6_iff, Bool.and_eq_true,
    Bool.or_eq_true, and_assoc]

theorem peelB_mirror (x : Skeleton sixFour) : peelB (mirror6 x) = peelB x := by
  unfold peelB peelRightPass
  rw [mirror6_twice]
  exact Bool.or_comm _ _

theorem nonempty_mirror (x : Skeleton sixFour) (live : NonemptyGrid spatial x) :
    NonemptyGrid spatial (mirror6 x) := by
  obtain ⟨z, q, cell⟩ := live
  refine ⟨z, mirrorCol6 q, ?_⟩
  change spatial.role (x z (mirrorCol6 (mirrorCol6 q))) ≠ .empty
  rwa [mirror_twice]

private theorem mirror_back : ∀ q : Fin 6, 3 ≤ q.val → 3 ≤ (mirrorCol6 q).val := by
  decide +kernel

theorem standardHalf6_mirror (x : Skeleton sixFour) (half : StandardHalf6 x) :
    StandardHalf6 (mirror6 x) := by
  obtain ⟨live, blank⟩ := half
  refine ⟨nonempty_mirror x live, ?_⟩
  intro z q hq
  change x z (mirrorCol6 q) = .empty
  exact blank z (mirrorCol6 q) (mirror_back q hq)

/-- 判据在每半内部镜像下不变：`acceptsHalf6` 的两个失败域方向已显式并列。 -/
theorem acceptsHalf6_mirror (x : Skeleton sixFour) :
    acceptsHalf6 (mirror6 x) = acceptsHalf6 x := by
  unfold acceptsHalf6
  rw [stableB_mirror, admissibleHalf6_mirror, peelB_mirror, mirror6_twice,
    Bool.or_comm (bilateralFailure6 (mirror6 x) && bilateralB (mirror6 x))]

private theorem mirror_rotate (x : Skeleton sixFour) (k : Nat) :
    mirror6 (rotate x k) = rotate (mirror6 x) (6 - k % 6) := by
  have reverse : ∀ q t : Fin 6, unturnCol (c := sixFour) (mirrorCol6 q) t.val =
      mirrorCol6 (unturnCol (c := sixFour) q (6 - t.val)) := by decide +kernel
  funext z q
  change x z (unturnCol (c := sixFour) (mirrorCol6 q) k) =
    x z (mirrorCol6 (unturnCol (c := sixFour) q (6 - k % 6)))
  have same : unturnCol (c := sixFour) (mirrorCol6 q) k =
      unturnCol (c := sixFour) (mirrorCol6 q) (k % 6) := by
    apply Fin.ext
    simp [unturnCol]
  rw [same]
  exact congrArg (x z) (reverse q ⟨k % 6, Nat.mod_lt _ (by decide)⟩)

private theorem mirror_cut (x : Skeleton sixFour) (side : Side) :
    mirror6 (cut spatial x side) = cut spatial (mirror6 x) side := by
  let a := Grid.raw Role.empty x
  let b := Grid.raw Role.empty (mirror6 x)
  let lower : Raw 6 Role := fun p => if side.keeps p.q then a p else .empty
  let upper : Raw 6 Role := fun p => if side.keeps p.q then b p else .empty
  have roles (p : Site 6) : b (mirrorColumns.site p) = a p := mirrorRaw x p
  have masks (p : Site 6) : upper (mirrorColumns.site p) = lower p := by
    change (if side.keeps (mirrorCol6 p.q) then b (mirrorColumns.site p) else .empty) = _
    rw [mirror_keeps, roles]
  change mirror6 (collapse _ .empty id lower 4 (fusionGroups a 4)) =
    collapse _ .empty id upper 4 (fusionGroups b 4)
  calc
    _ = mirror6 (collapse sixFour .empty id (removeBroken lower (fusionGroups a 4)) 4 []) :=
      congrArg mirror6 (collapse_spatial_prepared sixFour lower 4 (fusionGroups a 4))
    _ = collapse sixFour .empty id (removeBroken upper (fusionGroups b 4)) 4 [] :=
      mirror_collapse _ _ 4 (removeBroken_relabel mirrorColumns a b lower upper 4 roles masks)
    _ = _ := (collapse_spatial_prepared sixFour upper 4 (fusionGroups b 4)).symm

private theorem mirror_swap (x y : Skeleton sixFour) (side : Side) :
    mirror6 (swap spatial x y side) = swap spatial (mirror6 x) (mirror6 y) side := by
  have merge (a b : Skeleton sixFour) : mirror6 (mergeHalves a b) = mergeHalves (mirror6 a) (mirror6 b) := by
    funext z q
    change (if Side.front.keeps (mirrorCol6 q) then a z (mirrorCol6 q) else b z (mirrorCol6 q)) = _
    rw [mirror_keeps]
    rfl
  cases side <;> simp only [swap, merge, mirror_cut]

private theorem mirror_stack (x y : Skeleton sixFour) :
    mirror6 (stack spatial x y) = stack spatial (mirror6 x) (mirror6 y) := by
  apply mirror_collapse _ _ (2 * 4 + 1)
  intro p
  cases p with
  | mk z q =>
    by_cases lower : z < 4 + 1
    · have shifted : (mirrorColumns.site ⟨z, q⟩).z < 4 + 1 := lower
      simpa only [stackInput, lower, shifted, ite_true] using (show Grid.raw spatial.empty (mirror6 x) (mirrorColumns.site ⟨z, q⟩) = Grid.raw spatial.empty x ⟨z, q⟩ from mirrorRaw x ⟨z, q⟩)
    · have shifted : ¬ (mirrorColumns.site ⟨z, q⟩).z < 4 + 1 := lower
      simp only [stackInput, lower, shifted, ite_false]
      exact mirrorRaw y ⟨z - (4 + 1), q⟩

private theorem mirror_pin (x : Skeleton sixFour) :
    mirror6 (pin spatial x) = pin spatial (mirror6 x) := by
  let a := Grid.raw Role.empty x
  let b := Grid.raw Role.empty (mirror6 x)
  have roles (p : Site 6) : b (mirrorColumns.site p) = a p := mirrorRaw x p
  have broken (p : Site 6) :
      (pinBroken sixFour b).any (·.contains (mirrorColumns.site p)) =
        (pinBroken sixFour a).any (·.contains p) :=
    fusion_touches_relabel mirrorColumns a b 4 (4 - 1) (mirrorRaw x) p
  apply mirror_collapse _ _ 4
  rintro ⟨z, q⟩
  cases z with
  | zero =>
    change (if b (mirrorColumns.site ⟨0, q⟩) != .empty then Role.P else .empty) =
      (if a ⟨0, q⟩ != .empty then .P else .empty)
    rw [roles]
  | succ z =>
    change (if z < 4 - 1 && !(pinBroken sixFour b).any (·.contains (mirrorColumns.site ⟨z, q⟩)) then
        b (mirrorColumns.site ⟨z, q⟩) else Role.empty) =
      (if z < 4 - 1 && !(pinBroken sixFour a).any (·.contains ⟨z, q⟩) then a ⟨z, q⟩ else .empty)
    rw [broken, roles]

private theorem mirror_crystallize (x : Skeleton sixFour) (color : Color) :
    mirror6 (crystallize spatial color x) = crystallize spatial color (mirror6 x) := by
  let a := Grid.raw Role.empty x
  let b := Grid.raw Role.empty (mirror6 x)
  funext z q
  have mirrorLive (p : Site 6) : mirrorColumns.site p ∈ occupied b 4 ↔ p ∈ occupied a 4 := by
    have roles : b (mirrorColumns.site p) = a p := mirrorRaw x p
    rw [occupied_iff, occupied_iff, roles]
    rfl
  have same : (occupied a 4).any (fun p => z.val ≤ p.z) = (occupied b 4).any (fun p => z.val ≤ p.z) := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · rintro hit
      obtain ⟨p, hp, high⟩ := List.any_eq_true.mp hit
      exact List.any_eq_true.mpr ⟨_, (mirrorLive p).mpr hp, high⟩
    · rintro hit
      obtain ⟨⟨h, p⟩, hp, high⟩ := List.any_eq_true.mp hit
      have reflected : mirrorColumns.site ⟨h, mirrorCol6 p⟩ = ⟨h, p⟩ := by
        change (⟨h, mirrorCol6 (mirrorCol6 p)⟩ : Site 6) = ⟨h, p⟩
        rw [mirror_twice]
      exact List.any_eq_true.mpr ⟨⟨h, mirrorCol6 p⟩, (mirrorLive _).mp (reflected.symm ▸ hp), high⟩
  change (if (occupied a 4).any (fun p => z.val ≤ p.z) &&
      (x z (mirrorCol6 q) == .empty || x z (mirrorCol6 q) == .P) then Role.C else x z (mirrorCol6 q)) =
    (if (occupied b 4).any (fun p => z.val ≤ p.z) &&
      (x z (mirrorCol6 q) == .empty || x z (mirrorCol6 q) == .P) then Role.C else x z (mirrorCol6 q))
  rw [same]

theorem spatialMake_mirror6 (x : Skeleton sixFour) (made : SpatialMake x) : SpatialMake (mirror6 x) := by
  induction made with
  | @base x initial =>
    exact .base ⟨nonempty_mirror x initial.1, fun z q => initial.2 z (mirrorCol6 q)⟩
  | @unary x op before live ih =>
    have reflected := nonempty_mirror _ live
    cases op with
    | rotate k =>
      change NonemptyGrid spatial (mirror6 (rotate x k)) at reflected
      simp only [Unary.apply]
      rw [mirror_rotate] at reflected ⊢
      exact .unary (.rotate (6 - k % 6)) ih reflected
    | cut side =>
      change NonemptyGrid spatial (mirror6 (cut spatial x side)) at reflected
      simp only [Unary.apply]
      rw [mirror_cut] at reflected ⊢
      exact .unary (.cut side) ih reflected
    | pin =>
      change NonemptyGrid spatial (mirror6 (pin spatial x)) at reflected
      simp only [Unary.apply]
      rw [mirror_pin] at reflected ⊢
      exact .unary .pin ih reflected
    | crystallize color =>
      change NonemptyGrid spatial (mirror6 (crystallize spatial color x)) at reflected
      simp only [Unary.apply]
      rw [mirror_crystallize] at reflected ⊢
      exact .unary (.crystallize color) ih reflected
    | paint _ => exact ih
  | @binary x y op _ _ live first second =>
    have reflected := nonempty_mirror _ live
    cases op with
    | stack =>
      change NonemptyGrid spatial (mirror6 (stack spatial x y)) at reflected
      simp only [Binary.apply]
      rw [mirror_stack] at reflected ⊢
      exact .binary .stack first second reflected
    | swap side =>
      change NonemptyGrid spatial (mirror6 (swap spatial x y side)) at reflected
      simp only [Binary.apply]
      rw [mirror_swap] at reflected ⊢
      exact .binary (.swap side) first second reflected

/-- Without crystals, stability alone decides manufacturing of a nonempty half. -/
theorem sixFour_crystalFree_half_iff (x : Skeleton sixFour) (half : StandardHalf6 x)
    (noCrystal : ∀ z q, x z q ≠ .C) : SpatialMake x ↔ Stable x := by
  rw [crystal_free_spatialMake_iff x noCrystal]
  exact ⟨And.left, fun stable => ⟨stable, half.1⟩⟩

/-! ## 剥离失败与双向失败域的结构投影 -/

/-- 剥离分支成立即左右两个方向之一成立。 -/
theorem peelB_eq_true_iff (x : Skeleton sixFour) :
    peelB x = true ↔ peelLeftPass x = true ∨ peelRightPass x = true := by
  simp [peelB, Bool.or_eq_true]

/-- 剥离分支失败即左右两个方向同时失败。 -/
theorem peelB_eq_false_iff (x : Skeleton sixFour) :
    peelB x = false ↔ peelLeftPass x = false ∧ peelRightPass x = false := by
  simp [peelB, Bool.or_eq_false_iff]

/-- 剥离失败在两侧的分解：两个方向的支撑检查都没有通过。 -/
theorem peelB_failure (x : Skeleton sixFour) (failed : peelB x = false) :
    peelLeftPass x = false ∧ peelRightPass x = false :=
  (peelB_eq_false_iff x).mp failed

/-- 非钉角色只有普通格与晶体两种。 -/
private theorem nonPin6_true_cases (r : Role) : nonPin6 r = true → r = .N ∨ r = .C := by
  cases r <;> decide

/-- 剥离掩码在保留侧原样保留。 -/
theorem sixCutMask_keeps (x : Skeleton sixFour) (side : Side) {z : Fin 4} {q : Fin 6}
    (keep : side.keeps q = true) : sixCutMask x side z q = x z q := by
  simp [sixCutMask, keep]

/-- 剥离掩码在丢弃侧全部置空。 -/
theorem sixCutMask_blanks (x : Skeleton sixFour) (side : Side) {z : Fin 4} {q : Fin 6}
    (drop : side.keeps q = false) : sixCutMask x side z q = .empty := by
  simp [sixCutMask, drop]

/-- 双向失败域的结构投影：逐项展开为 11 个布尔条件。 -/
theorem bilateralFailure6_shape (x : Skeleton sixFour) :
    bilateralFailure6 x = true ↔
      (x 0 1 == .empty) = true ∧ (x 1 1 == .N) = true ∧ (x 2 1 == .empty) = true ∧
      (nonPin6 (x 3 1)) = true ∧ (x 0 0 != .empty) = true ∧ (nonPin6 (x 1 0)) = true ∧
      (x 3 0 == .empty || x 3 0 == .P) = true ∧ (x 0 2 != .empty) = true ∧
      (x 1 2 == .P) = true ∧ (x 2 2 != .empty) = true ∧ (nonPin6 (x 3 2)) = true := by
  simp [bilateralFailure6, and_assoc]

/-- 失败域在 `z3 q1` 上必然是普通格或晶体。 -/
theorem bilateralFailure6_middle (x : Skeleton sixFour) (shape : bilateralFailure6 x = true) :
    x 3 1 = .N ∨ x 3 1 = .C := by
  obtain ⟨-, -, -, middle, -⟩ := (bilateralFailure6_shape x).mp shape
  exact nonPin6_true_cases _ middle

/-- 失败域在 `z1 q0` 上必然是普通格或晶体。 -/
theorem bilateralFailure6_low (x : Skeleton sixFour) (shape : bilateralFailure6 x = true) :
    x 1 0 = .N ∨ x 1 0 = .C := by
  obtain ⟨-, -, -, -, -, low, -⟩ := (bilateralFailure6_shape x).mp shape
  exact nonPin6_true_cases _ low

/-- 失败域在 `z3 q2` 上必然是普通格或晶体。 -/
theorem bilateralFailure6_high (x : Skeleton sixFour) (shape : bilateralFailure6 x = true) :
    x 3 2 = .N ∨ x 3 2 = .C := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, high⟩ := (bilateralFailure6_shape x).mp shape
  exact nonPin6_true_cases _ high

/-- 失败域低侧悬挂为空位，中侧为中格，高侧待补。 -/
theorem bilateralFailure6_columns (x : Skeleton sixFour)
    (shape : bilateralFailure6 x = true) :
    x 0 1 = .empty ∧ x 1 1 = .N ∧ x 2 1 = .empty := by
  obtain ⟨left, middle, right, -⟩ := (bilateralFailure6_shape x).mp shape
  exact ⟨by simpa [beq_iff_eq] using left, by simpa [beq_iff_eq] using middle,
    by simpa [beq_iff_eq] using right⟩

private def peelLeftRaw (x : Skeleton sixFour) : Raw 6 Role :=
  Grid.raw .empty (fun z q => if q = 1 ∨ q = 2 then x z q else .empty : Skeleton sixFour)

/-- A failed left peel exhibits a middle-column non-pin group with a vacant foot. -/
theorem peelLeftPass_failure_group (x : Skeleton sixFour) (failed : peelLeftPass x = false) :
    let raw := peelLeftRaw x
    ∃ (g : Group 6) (p : Site 6), g ∈ adhesionGroups raw 4 ∧ p ∈ g ∧
      0 < p.z ∧ p.z < 4 ∧ (∀ v ∈ g, v.q = 1 ∧ raw v ≠ .P ∧ p.z ≤ v.z) ∧
      raw ⟨p.z-1,1⟩ = .empty := by
  let raw := peelLeftRaw x
  let passes (g : Group 6) : Bool :=
    if g.all (fun p => p.q == 1 && raw p != .P) then
      let bottom := (g.map Site.z).min?.getD 0
      bottom == 0 || raw ⟨bottom - 1, 1⟩ != .empty
    else true
  change (adhesionGroups raw 4).all passes = false at failed
  have existsFailed : ∃ g ∈ adhesionGroups raw 4, passes g = false := by
    apply Classical.byContradiction
    intro none
    have all : (adhesionGroups raw 4).all passes = true := by
      apply List.all_eq_true.mpr
      intro g member
      cases test : passes g
      · exact (none ⟨g,member,test⟩).elim
      · rfl
    rw [all] at failed
    cases failed
  obtain ⟨g,member,gFail⟩ := existsFailed
  unfold passes at gFail
  split at gFail
  next only =>
    obtain ⟨u,hu⟩ := adhesionGroup_has_site raw 4 member
    have levels : g.map Site.z ≠ [] := by
      intro nil
      have mem : u.z ∈ g.map Site.z := List.mem_map.mpr ⟨u,hu,rfl⟩
      rw [nil] at mem
      cases mem
    obtain ⟨p,hp,bottom⟩ := List.mem_map.mp (List.min?_mem (List.min?_eq_some_min levels))
    have minRow : (g.map Site.z).min? = some p.z := bottom.symm ▸ List.min?_eq_some_min levels
    simp only [minRow, Option.getD_some, Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at gFail
    refine ⟨g,p,member,hp,Nat.pos_of_ne_zero gFail.1,
      ((occupied_iff raw 4 p).mp (adhesionGroups_occupied raw 4 member hp)).1,?_,gFail.2⟩
    intro v hv
    have both := Bool.and_eq_true_iff.mp ((List.all_eq_true.mp only) v hv)
    exact ⟨beq_iff_eq.mp both.1,bne_iff_ne.mp both.2,
      (List.min?_eq_some_iff.mp minRow).2 v.z (List.mem_map.mpr ⟨v,hv,rfl⟩)⟩
  next => cases gFail

/-! ## 剥离失败的真实结构：中列的悬挂组 -/

/-- 掩码在 `q1` 列与整图一致。 -/
private theorem peelLeftRaw_one {x : Skeleton sixFour} {z : Nat} (h : z < 4) :
    peelLeftRaw x ⟨z, 1⟩ = x ⟨z, h⟩ 1 := by
  simp [peelLeftRaw, Grid.raw, h]

/-- 掩码在 `q2` 列与整图一致。 -/
private theorem peelLeftRaw_two {x : Skeleton sixFour} {z : Nat} (h : z < 4) :
    peelLeftRaw x ⟨z, 2⟩ = x ⟨z, h⟩ 2 := by
  simp [peelLeftRaw, Grid.raw, h]

/-- 剥离失败的真实结构：中列存在一个不含针、不着地的组，其底部下方为空位，
且该组所在各行的右列都不接线（横向邻接会把右列并入该组，与“全在 `q1`”冲突）。 -/
theorem peelLeftPass_failure_structure (x : Skeleton sixFour) (failed : peelLeftPass x = false) :
    ∃ (g : Group 6) (p : Site 6), g ∈ adhesionGroups (peelLeftRaw x) 4 ∧ p ∈ g ∧
      p.q = 1 ∧ p.z < 4 ∧ 0 < p.z ∧ peelLeftRaw x ⟨p.z - 1, 1⟩ = .empty ∧
      (∀ v ∈ g, v.q = 1 ∧ 0 < v.z ∧ p.z ≤ v.z ∧ peelLeftRaw x v ≠ .P ∧
        peelLeftRaw x v ≠ .empty ∧
        (peelLeftRaw x ⟨v.z, 2⟩ = .empty ∨ peelLeftRaw x ⟨v.z, 2⟩ = .P)) := by
  have base : ∃ (g : Group 6) (p : Site 6), g ∈ adhesionGroups (peelLeftRaw x) 4 ∧ p ∈ g ∧
      0 < p.z ∧ p.z < 4 ∧
      (∀ v ∈ g, v.q = 1 ∧ peelLeftRaw x v ≠ .P ∧ p.z ≤ v.z) ∧
      peelLeftRaw x ⟨p.z - 1, 1⟩ = .empty := peelLeftPass_failure_group x failed
  obtain ⟨g, p, member, hp, pos, fit, all, foot⟩ := base
  refine ⟨g, p, member, hp, (all p hp).1, fit, pos, foot, ?_⟩
  intro v hv
  obtain ⟨col, noPin, above⟩ := all v hv
  have vLive : v ∈ occupied (peelLeftRaw x) 4 := adhesionGroups_occupied _ _ member hv
  have vFit : v.z < 4 := ((occupied_iff _ _ _).mp vLive).1
  have vNotBlank : peelLeftRaw x v ≠ .empty := ((occupied_iff _ _ _).mp vLive).2
  refine ⟨col, by omega, above, noPin, vNotBlank, ?_⟩
  by_cases blank : peelLeftRaw x ⟨v.z, 2⟩ = .empty
  · exact Or.inl blank
  · by_cases pin : peelLeftRaw x ⟨v.z, 2⟩ = .P
    · exact Or.inr pin
    · exfalso
      have uLive : (⟨v.z, 2⟩ : Site 6) ∈ occupied (peelLeftRaw x) 4 :=
        (occupied_iff _ _ _).mpr ⟨vFit, blank⟩
      have link : connected (peelLeftRaw x) ⟨v.z, 2⟩ v = true := by
        have adj : ringAdjacent (2 : Fin 6) 1 = true := by decide
        simp [connected, col, adj, vNotBlank, noPin, pin, blank]
      have joined : (⟨v.z, 2⟩ : Site 6) ∈ g :=
        adhesionGroups_closed (peelLeftRaw x) 4 member hv
          (.step uLive link (.seed vLive (by simp)))
      have wrong : (2 : Fin 6) = 1 := (all _ joined).1
      exact absurd wrong (by decide)

/-- 剥离失败的现场层级形态：中列某格非针且有内容，其正下方为空位，同一行右列不接线。 -/
theorem peelLeftPass_failure_hangs (x : Skeleton sixFour) (failed : peelLeftPass x = false) :
    ∃ (z : Nat) (hz : z < 4), 0 < z ∧ x ⟨z, hz⟩ 1 ≠ .P ∧ x ⟨z, hz⟩ 1 ≠ .empty ∧
      x ⟨z - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hz⟩ 1 = .empty ∧
      (x ⟨z, hz⟩ 2 = .empty ∨ x ⟨z, hz⟩ 2 = .P) := by
  obtain ⟨g, ⟨pz, pq⟩, _, hp, col, fit, pos, foot, all⟩ :=
    peelLeftPass_failure_structure x failed
  subst col
  obtain ⟨-, -, -, noPin, noBlank, apart⟩ := all ⟨pz, 1⟩ hp
  have upperCell := peelLeftRaw_one (x := x) (z := pz) fit
  have rightCell := peelLeftRaw_two (x := x) (z := pz) fit
  have lowerFit : pz - 1 < 4 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) fit
  have footCell := peelLeftRaw_one (x := x) (z := pz - 1) lowerFit
  refine ⟨pz, fit, pos, upperCell ▸ noPin, upperCell ▸ noBlank, footCell ▸ foot, ?_⟩
  rcases apart with blank | pin
  · exact Or.inl (rightCell ▸ blank)
  · exact Or.inr (rightCell ▸ pin)

/-- A failed group based in row 1 is a single ordinary middle cell. -/
theorem peelLeftPass_row_one_singleton (x : Skeleton sixFour) (good : A x)
    (g : Group 6) (group : g ∈ adhesionGroups (peelLeftRaw x) 4)
    (mem : (⟨1, 1⟩ : Site 6) ∈ g) (foot : x 0 1 = .empty)
    (only : ∀ p ∈ g, p.q = 1 ∧ 1 ≤ p.z ∧ peelLeftRaw x p ≠ .P) :
    x 1 1 = .N ∧ ∀ p ∈ g, p = (⟨1, 1⟩ : Site 6) := by
  have blank : Grid.raw .empty x ⟨0, 1⟩ = .empty := foot
  have noCrystal : x 1 1 ≠ .C := by
    intro crystal
    obtain ⟨t, ht, ordinary, _⟩ := ((admissible_iff_column_rules x).mp good).2.2.1
      1 (by decide) 1 crystal (by decide) blank
    have zero : t = 0 := by omega
    subst t
    rw [blank] at ordinary
    cases ordinary
  have cell : peelLeftRaw x ⟨1, 1⟩ = x 1 1 := peelLeftRaw_one (by decide)
  have live := ((occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ group mem)).2
  have noPin := (only _ mem).2.2
  rw [cell] at live noPin
  have ordinary : x 1 1 = .N := by
    cases h : x 1 1 <;> simp_all
  refine ⟨ordinary, fun p hp => ?_⟩
  obtain ⟨col, low, _⟩ := only p hp
  have row : p.z = 1 := by
    by_cases high : 1 < p.z
    · obtain ⟨q, inside, _, crystal, _⟩ := adhesionGroup_crosses_level _ 4 1 group mem hp (by decide) high
      have eq := (only _ inside).1
      change q = 1 at eq
      subst q
      rw [cell, ordinary] at crystal
      cases crystal
    · omega
  cases p
  rw [Site.mk.injEq]
  exact ⟨row, col⟩

/-- The first bilateral construction only needs the prefix below the top `NN` pair. -/
def removeTopPair6 (x : Skeleton sixFour) : Skeleton sixFour := fun z q =>
  if z.val = 3 ∧ (q = 1 ∨ q = 2) then .empty else x z q

/-- In the first bilateral branch, the right column's second layer supplies the landing stop. -/
theorem sixFour_append_top_pair (x : Skeleton sixFour)
    (middle : x 3 1 = .N) (right : x 3 2 = .N) (stop : x 2 2 ≠ .empty) :
    AppendableDelta (removeTopPair6 x) x := by
  let d := removeTopPair6 x
  let raw := deltaRaw d x
  have changes (p : Site 6) : raw p =
      if p.z = 3 ∧ (p.q = 1 ∨ p.q = 2) then .N else .empty := by
    rcases p with ⟨z,q⟩
    by_cases inGrid : z < 4
    · by_cases row : z = 3
      · subst z
        rcases show q = 1 ∨ q = 2 ∨ (q ≠ 1 ∧ q ≠ 2) from by
          by_cases a : q = 1
          · exact Or.inl a
          by_cases b : q = 2
          · exact Or.inr (Or.inl b)
          · exact Or.inr (Or.inr ⟨a,b⟩)
          with rfl | rfl | ⟨a,b⟩
        · simpa [raw,d,deltaRaw,Grid.raw,removeTopPair6] using middle
        · simpa [raw,d,deltaRaw,Grid.raw,removeTopPair6] using right
        · simp [raw,d,deltaRaw,Grid.raw,removeTopPair6,a,b]
      · simp [raw,d,deltaRaw,Grid.raw,removeTopPair6,inGrid,row]
    · have row : z ≠ 3 := by omega
      simp [raw,d,deltaRaw,Grid.raw,inGrid,row]
  constructor
  · intro q
    by_cases active : q = 1 ∨ q = 2
    · refine ⟨3,by decide,?_,?_⟩
      · intro z
        have fit : z.val < 4 := z.isLt
        by_cases top : z.val = 3
        · simp [removeTopPair6,top,active]
        · have low : z.val < 3 := by omega
          simp [removeTopPair6,top,low]
      · intro z crystal
        have fit : z.val < 4 := z.isLt
        by_cases top : z.val = 3
        · have eq : z = 3 := Fin.ext top
          subst z
          rcases active with rfl | rfl
          · exact Role.noConfusion (middle.symm.trans crystal)
          · exact Role.noConfusion (right.symm.trans crystal)
        · omega
    · exact ⟨4,by decide,fun z => by simp [removeTopPair6,active,z.isLt],fun z _ => z.isLt⟩
  constructor
  · intro p
    change raw p ≠ .C
    rw [changes]
    split <;> decide
  · intro g member
    obtain ⟨p,hp⟩ := adhesionGroup_has_site raw 4 member
    have pLive := ((occupied_iff raw 4 p).mp (adhesionGroups_occupied raw 4 member hp)).2
    have row : p.z = 3 ∧ (p.q = 1 ∨ p.q = 2) := by
      apply Classical.byContradiction
      intro no
      exact pLive ((changes p).trans (ite_eq_right no))
    have q2 : (⟨3,2⟩ : Site 6) ∈ g := by
      rcases row.2 with q1 | q2
      · have leftCell : p = (⟨3,1⟩ : Site 6) := by cases p; simp_all
        have rightValue : raw ⟨3,2⟩ = .N := by rw [changes]; decide
        have leftValue : raw ⟨3,1⟩ = .N := by rw [changes]; decide
        have live : (⟨3,2⟩ : Site 6) ∈ occupied raw 4 :=
          (occupied_iff _ _ _).mpr ⟨by decide,by simp [rightValue]⟩
        have link : connected raw ⟨3,2⟩ ⟨3,1⟩ = true := by
          have adj : ringAdjacent (2 : Fin 6) 1 = true := by decide
          simp [connected,rightValue,leftValue,adj]
        exact adhesionGroups_closed raw 4 member (leftCell ▸ hp)
          (.step live link (.seed (adhesionGroups_occupied raw 4 member (leftCell ▸ hp)) (by simp)))
      · have eq : p = (⟨3,2⟩ : Site 6) := by cases p; simp_all
        exact eq ▸ hp
    exact ⟨⟨3,2⟩,q2,Or.inr (by simpa [Grid.raw] using stop)⟩

/-- The top pair can be restored once its peeled prefix is manufactured and controllable. -/
theorem sixFour_make_of_top_pair_prefix (x : Skeleton sixFour)
    (middle : x 3 1 = .N) (right : x 3 2 = .N) (stop : x 2 2 ≠ .empty)
    (made : SpatialMake (removeTopPair6 x)) (controls : K (removeTopPair6 x)) : SpatialMake x :=
  stackAppend_preserves_spatialMake made ((stackAppend_iff_appendable _ _ controls).mpr
    (sixFour_append_top_pair x middle right stop))

/-! ## 引理 2.1 的逐项几何内容与局部可靠性 -/

/-- 中列低格正下方的 `M0` 为空，故 `M1` 只能经 `L1` 取得支撑。 -/
theorem bilateralFailure6_middle_hangs (x : Skeleton sixFour) (shape : bilateralFailure6 x = true) :
    x 0 1 = .empty ∧ x 1 1 = .N ∧ x 2 1 = .empty ∧ (x 3 1 = .N ∨ x 3 1 = .C) := by
  obtain ⟨left, middle, right⟩ := bilateralFailure6_columns x shape
  exact ⟨left, middle, right, bilateralFailure6_middle x shape⟩

/-- 失败域左列底层非空：中列低格的接地通路只经过 `L0`。 -/
theorem bilateralFailure6_left_low_live (x : Skeleton sixFour) (shape : bilateralFailure6 x = true) :
    x 0 0 ≠ .empty := by
  obtain ⟨-, -, -, -, low, -⟩ := (bilateralFailure6_shape x).mp shape
  exact bne_iff_ne.mp low

/-- 失败域左列顶层只能是空位或针，否则它会把中列高格一并接走。 -/
theorem bilateralFailure6_left_top (x : Skeleton sixFour) (shape : bilateralFailure6 x = true) :
    x 3 0 = .empty ∨ x 3 0 = .P := by
  obtain ⟨-, -, -, -, -, -, top, -⟩ := (bilateralFailure6_shape x).mp shape
  rcases Bool.or_eq_true_iff.mp top with blank | pin
  · exact Or.inl (beq_iff_eq.mp blank)
  · exact Or.inr (beq_iff_eq.mp pin)

/-- 失败域窗口：`q0 q1 q2` 的 11 格骨架逐点展开为具体格值。 -/
theorem bilateralFailure6_window (x : Skeleton sixFour) (shape : bilateralFailure6 x = true) :
    x 0 1 = .empty ∧ x 1 1 = .N ∧ x 2 1 = .empty ∧
      (x 3 1 = .N ∨ x 3 1 = .C) ∧ x 0 0 ≠ .empty ∧ (x 1 0 = .N ∨ x 1 0 = .C) ∧
      (x 3 0 = .empty ∨ x 3 0 = .P) ∧ x 0 2 ≠ .empty ∧ x 1 2 = .P ∧ x 2 2 ≠ .empty ∧
      (x 3 2 = .N ∨ x 3 2 = .C) := by
  obtain ⟨lowBlank, middleCell, highBlank, middleTop, leftLow, leftMiddle, leftTop,
    rightLow, rightPin, rightHigh, rightTop⟩ := (bilateralFailure6_shape x).mp shape
  exact ⟨beq_iff_eq.mp lowBlank, beq_iff_eq.mp middleCell, beq_iff_eq.mp highBlank,
    nonPin6_true_cases _ middleTop, bne_iff_ne.mp leftLow, nonPin6_true_cases _ leftMiddle,
    (by
      rcases Bool.or_eq_true_iff.mp leftTop with blank | pin
      · exact Or.inl (beq_iff_eq.mp blank)
      · exact Or.inr (beq_iff_eq.mp pin)),
    bne_iff_ne.mp rightLow, beq_iff_eq.mp rightPin, bne_iff_ne.mp rightHigh,
    nonPin6_true_cases _ rightTop⟩

/-- 中列低格的四个格邻逐点确定：上下皆空位，左邻为占据格，右邻是针。 -/
theorem bilateralFailure6_middle_isolated (x : Skeleton sixFour)
    (shape : bilateralFailure6 x = true) :
    x 0 1 = .empty ∧ x 2 1 = .empty ∧ x 1 1 = .N ∧ x 1 2 = .P ∧ x 0 0 ≠ .empty := by
  obtain ⟨lowBlank, middleCell, highBlank, -, leftLow, -, -, -, rightPin, -, -⟩ :=
    bilateralFailure6_window x shape
  exact ⟨lowBlank, highBlank, middleCell, rightPin, leftLow⟩

/-- 失败域右列第 1 层是针：右列连续占满时 `R2` 由该针作下挡。 -/
theorem bilateralFailure6_right_pin (x : Skeleton sixFour) (shape : bilateralFailure6 x = true) :
    x 1 2 = .P := by
  obtain ⟨-, -, -, -, -, -, -, -, pin, -⟩ := (bilateralFailure6_shape x).mp shape
  exact beq_iff_eq.mp pin

/-- 失败域右列顶层非针：`M3` 所在组要经 `R3` 接地。 -/
theorem bilateralFailure6_high_live (x : Skeleton sixFour) (shape : bilateralFailure6 x = true) :
    x 2 2 ≠ .empty := by
  obtain ⟨-, -, -, -, -, -, -, -, -, high, -⟩ := (bilateralFailure6_shape x).mp shape
  exact bne_iff_ne.mp high

/-- 失败域右列四层连续占满。 -/
theorem bilateralFailure6_right_full (x : Skeleton sixFour) (shape : bilateralFailure6 x = true) :
    x 0 2 ≠ .empty ∧ x 1 2 = .P ∧ x 2 2 ≠ .empty ∧ x 3 2 ≠ .empty := by
  refine ⟨?_, bilateralFailure6_right_pin x shape, bilateralFailure6_high_live x shape, ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, low, -⟩ := (bilateralFailure6_shape x).mp shape
    exact bne_iff_ne.mp low
  · intro blank
    obtain ⟨-, -, -, -, -, -, -, -, -, -, high⟩ := (bilateralFailure6_shape x).mp shape
    rcases nonPin6_true_cases (x 3 2) high with ordinary | crystal
    · rw [ordinary] at blank
      exact Role.noConfusion blank
    · rw [crystal] at blank
      exact Role.noConfusion blank

private theorem mirrorCol6_two : mirrorCol6 (2 : Fin 6) = 0 := by decide

/-- 相反方向的失败域要求 `L1` 是针，与正向要求的非针格冲突。 -/
theorem bilateralFailure6_mirror_pin (x : Skeleton sixFour)
    (shape : bilateralFailure6 (mirror6 x) = true) : x 1 0 = .P := by
  obtain ⟨-, -, -, -, -, -, -, -, pin, -⟩ := (bilateralFailure6_shape (mirror6 x)).mp shape
  have eq := beq_iff_eq.mp pin
  simpa only [mirror6, mirrorCol6_two] using eq

/-- 两个方向的失败域互斥，`acceptsHalf6` 的两处失败域分支不会同时成立。 -/
theorem bilateralFailure6_mirror_disjoint (x : Skeleton sixFour) :
    (bilateralFailure6 x && bilateralFailure6 (mirror6 x)) = false := by
  cases here : bilateralFailure6 x
  · simp
  · cases there : bilateralFailure6 (mirror6 x)
    · simp
    · have pin := bilateralFailure6_mirror_pin x there
      rcases bilateralFailure6_low x here with ordinary | crystal
      · rw [ordinary] at pin
        cases pin
      · rw [crystal] at pin
        cases pin

/-- 失败域第 1 项：顶层双格可以从剥离前缀精确追加。 -/
theorem bilateralB_top_pair_append (x : Skeleton sixFour) (shape : bilateralFailure6 x = true)
    (middle : x 3 1 = .N) (right : x 3 2 = .N) : AppendableDelta (removeTopPair6 x) x :=
  sixFour_append_top_pair x middle right (bilateralFailure6_high_live x shape)

/-- 失败域第 1 项的可造性：从已制成的前缀堆入顶层双格。 -/
theorem bilateralB_top_pair_make (x : Skeleton sixFour) (shape : bilateralFailure6 x = true)
    (middle : x 3 1 = .N) (right : x 3 2 = .N)
    (made : SpatialMake (removeTopPair6 x)) : SpatialMake x :=
  sixFour_make_of_top_pair_prefix x middle right (bilateralFailure6_high_live x shape)
    made (six_four_closure_K _ made)

/-- A construction for left peeling transports to the right by reflection. -/
theorem peelRightPass_sound_of_left
    (left : ∀ x, StandardHalf6 x → Stable x → A x → peelLeftPass x = true → SpatialMake x)
    (x : Skeleton sixFour) (half : StandardHalf6 x) (stable : Stable x) (rules : A x)
    (pass : peelRightPass x = true) : SpatialMake x := by
  have reflectedStable : Stable (mirror6 x) := by
    unfold Stable at *
    rw [spatialF_mirror, stable]
  have reflectedRules : A (mirror6 x) := by
    apply (admissibleHalf6_iff (mirror6 x)).mp
    rw [admissibleHalf6_mirror]
    exact (admissibleHalf6_iff x).mpr rules
  have made := left (mirror6 x) (standardHalf6_mirror x half) reflectedStable reflectedRules pass
  simpa only [mirror6_twice] using spatialMake_mirror6 (mirror6 x) made

/-! ## 剥离失败导出的双侧悬挂几何 -/

private theorem mirrorCol6_one : mirrorCol6 (1 : Fin 6) = 1 := by decide

/-- 镜像后的中列仍是 `q1`，故 `q1` 列的格值在两张网格里一致。 -/
private theorem mirror6_col_one (x : Skeleton sixFour) {z : Nat} (h : z < 4) :
    mirror6 x ⟨z, h⟩ 1 = x ⟨z, h⟩ 1 := by
  change x ⟨z, h⟩ (mirrorCol6 1) = x ⟨z, h⟩ 1
  rw [mirrorCol6_one]

/-- 中列的同行右邻在镜像里变成左邻 `q0`。 -/
private theorem mirror6_col_two (x : Skeleton sixFour) {z : Nat} (h : z < 4) :
    mirror6 x ⟨z, h⟩ 2 = x ⟨z, h⟩ 0 := by
  change x ⟨z, h⟩ (mirrorCol6 2) = x ⟨z, h⟩ 0
  rw [mirrorCol6_two]

/-- 剥离失败在另一侧的同构形态：悬挂格仍在 `q1` 列，同行的接线空格由 `q2` 换成 `q0`。 -/
theorem peelRightPass_failure_hangs (x : Skeleton sixFour) (failed : peelRightPass x = false) :
    ∃ (z : Nat) (hz : z < 4), 0 < z ∧ x ⟨z, hz⟩ 1 ≠ .P ∧ x ⟨z, hz⟩ 1 ≠ .empty ∧
      x ⟨z - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hz⟩ 1 = .empty ∧
      (x ⟨z, hz⟩ 0 = .empty ∨ x ⟨z, hz⟩ 0 = .P) := by
  obtain ⟨z, hz, pos, noPin, noBlank, foot, apart⟩ :=
    peelLeftPass_failure_hangs (mirror6 x) failed
  have upper : x ⟨z, hz⟩ 1 = mirror6 x ⟨z, hz⟩ 1 := (mirror6_col_one x hz).symm
  have lower : x ⟨z - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hz⟩ 1 =
      mirror6 x ⟨z - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hz⟩ 1 :=
    (mirror6_col_one x (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hz)).symm
  have right : x ⟨z, hz⟩ 0 = mirror6 x ⟨z, hz⟩ 2 := (mirror6_col_two x hz).symm
  refine ⟨z, hz, pos, fun pin => noPin (upper.symm.trans pin),
    fun blank => noBlank (upper.symm.trans blank), lower.trans foot, ?_⟩
  rcases apart with blank | pin
  · exact Or.inl (right.trans blank)
  · exact Or.inr (right.trans pin)

/-- 双侧剥离失败在两个方向同时留下悬挂格：中列该格非针非空，正下方为空位，
同行的 `q2` 与 `q0` 邻格分别不接线。这是 `bilateralFailure6` 所断言的失败窗口的导出形态。 -/
theorem peelB_failure_hangs_both (x : Skeleton sixFour) (failed : peelB x = false) :
    (∃ (z : Nat) (hz : z < 4), 0 < z ∧ x ⟨z, hz⟩ 1 ≠ .P ∧ x ⟨z, hz⟩ 1 ≠ .empty ∧
      x ⟨z - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hz⟩ 1 = .empty ∧
      (x ⟨z, hz⟩ 2 = .empty ∨ x ⟨z, hz⟩ 2 = .P)) ∧
    (∃ (z : Nat) (hz : z < 4), 0 < z ∧ x ⟨z, hz⟩ 1 ≠ .P ∧ x ⟨z, hz⟩ 1 ≠ .empty ∧
      x ⟨z - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hz⟩ 1 = .empty ∧
      (x ⟨z, hz⟩ 0 = .empty ∨ x ⟨z, hz⟩ 0 = .P)) := by
  obtain ⟨left, right⟩ := peelB_failure x failed
  exact ⟨peelLeftPass_failure_hangs x left, peelRightPass_failure_hangs x right⟩

/-- 悬挂格在规则 A 下的下挡形态：它要么本身是普通格，要么是晶体但需要更下方的
普通格作下挡、且两者之间全空。`CrystalLowerStop` 只给出这个更远的普通格，
所以正下方为空位的第 1 层悬挂格必为普通格。 -/
theorem peelHang6_lower (x : Skeleton sixFour) (good : A x) {z : Nat} (hz : z < 4)
    (pos : 0 < z) (noPin : x ⟨z, hz⟩ 1 ≠ .P) (live : x ⟨z, hz⟩ 1 ≠ .empty)
    (foot : x ⟨z - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hz⟩ 1 = .empty) :
    x ⟨z, hz⟩ 1 = .N ∨
      ∃ (t : Nat) (ht : t < z), x ⟨t, Nat.lt_trans ht hz⟩ 1 = .N ∧
        ∀ (s : Nat) (_low : t < s) (high : s < z),
          x ⟨s, Nat.lt_trans high hz⟩ 1 = .empty := by
  have lift : ∀ (t' : Nat) (ht' : t' < z),
      x ⟨t', Nat.lt_trans ht' hz⟩ 1 = Grid.raw .empty x ⟨t', 1⟩ := by
    intro t' ht'
    simp [Grid.raw, Nat.lt_trans ht' hz]
  by_cases crystal : x ⟨z, hz⟩ 1 = .C
  · refine Or.inr ?_
    have rawCrystal : Grid.raw .empty x ⟨z, 1⟩ = .C := by
      simpa [Grid.raw, hz] using crystal
    have rawFoot : Grid.raw .empty x ⟨z - 1, 1⟩ = .empty := by
      simpa [Grid.raw, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hz] using foot
    obtain ⟨t, ht, ordinary, gap⟩ := ((admissible_iff_column_rules x).mp good).2.2.1
      z hz 1 rawCrystal pos rawFoot
    exact ⟨t, ht, (lift t ht).trans ordinary,
      fun s low high => (lift s high).trans (gap s low high)⟩
  · refine Or.inl ?_
    cases h : x ⟨z, hz⟩ 1 <;> simp_all

/-- The two outer columns in the construction are ordinary through the full height. -/
def withSidePillars6 (col : Fin 4 → Role) : Skeleton sixFour := fun z q =>
  if q = 1 then col z else if q = 0 ∨ q = 2 then .N else .empty

/-- With no crystals, the filled pillars support every ordinary cell in the middle column.
The pin condition supplies the remaining vertical support contacts. -/
theorem withSidePillars6_make_of_no_crystal (col : Fin 4 → Role)
    (good : admissible ((List.finRange 4).map col) = true) (noCrystal : ∀ z, col z ≠ .C) :
    SpatialMake (withSidePillars6 col) := by
  let x := withSidePillars6 col
  let raw := Grid.raw Role.empty x
  have cell (z : Nat) (hz : z < 4) (q : Fin 6) : raw ⟨z,q⟩ = x ⟨z,hz⟩ q := by
    simp [raw, Grid.raw, hz]
  have atPillar (z : Nat) (hz : z < 4) (q : Fin 6) (side : q = 0 ∨ q = 2) : raw ⟨z,q⟩ = .N := by
    rw [cell z hz]
    rcases side with rfl | rfl <;> rfl
  have middle (z : Nat) (hz : z < 4) : raw ⟨z,1⟩ = col ⟨z,hz⟩ := by
    rw [cell z hz]
    rfl
  have rules : A x := by
    intro q
    by_cases one : q = 1
    · subst q
      exact good
    · by_cases side : q = 0 ∨ q = 2
      · simpa [x, withSidePillars6, one, side] using
          (show admissible ((List.finRange 4).map (fun _ => Role.N)) = true by decide)
      · simpa [x, withSidePillars6, one, side] using
          (show admissible ((List.finRange 4).map (fun _ => Role.empty)) = true by decide)
  have pins := ((admissible_iff_column_rules x).mp rules).1
  have site (z : Nat) (hz : z < 4) (q : Fin 6) (live : raw ⟨z,q⟩ ≠ .empty) :
      (⟨z,q⟩ : Site 6) ∈ occupied raw 4 := (occupied_iff _ _ _).mpr ⟨hz, live⟩
  apply crystal_free_make_of_grounded x
  case noCrystal =>
    intro z q
    unfold x withSidePillars6
    split
    · exact noCrystal z
    · split <;> exact Role.noConfusion
  case onGround =>
    apply grounded_of_walks
    intro ⟨z,q⟩ present
    change (⟨z,q⟩ : Site 6) ∈ occupied raw 4 at present
    induction z using Nat.strongRecOn generalizing q with
    | ind z ih =>
      by_cases floor : z = 0
      · exact .seed present (by simp [floor])
      obtain ⟨hz, live⟩ := (occupied_iff _ _ _).mp present
      change z < 4 at hz
      have shift : z - 1 + 1 = z := by omega
      have lower (stop : raw ⟨z-1,q⟩ ≠ .empty) :
          Reaches (occupied raw 4) (supportWalk raw) (fun p => p.z == 0) ⟨z,q⟩ := by
        have below := site (z-1) (by change z - 1 < 4; omega) q stop
        exact .step present (by simp [supportWalk, lowerStep, shift]) (ih (z-1) (by omega) q below)
      by_cases one : q = 1
      · subst q
        by_cases needle : raw ⟨z,1⟩ = .P
        · have check := (List.all_eq_true.mp pins) _ present
          change (raw ⟨z,1⟩ != .P || z == 0 || raw ⟨z-1,1⟩ != .empty) = true at check
          exact lower (by simpa [needle, floor] using check)
        · have ordinary : raw ⟨z,1⟩ = .N := by
            rw [middle z hz] at needle live ⊢
            cases eq : col ⟨z,hz⟩ with
            | empty => exact (live eq).elim
            | N => rfl
            | C => exact (noCrystal ⟨z,hz⟩ eq).elim
            | P => exact (needle eq).elim
          have wall := atPillar z hz 0 (Or.inl rfl)
          have foot := atPillar (z-1) (by change z - 1 < 4; omega) 0 (Or.inl rfl)
          have here := site z hz 0 (by rw [wall]; decide)
          have down := site (z-1) (by change z - 1 < 4; omega) 0 (by rw [foot]; decide)
          have link : ringAdjacent (1 : Fin 6) 0 = true := by decide
          have horizontal : supportWalk raw ⟨z,1⟩ ⟨z,0⟩ = true := by
            simp [supportWalk, connected, ordinary, wall, link]
          exact .step present horizontal
            (.step here (by simp [supportWalk, lowerStep, shift]) (ih (z-1) (by omega) 0 down))
      · have side : q = 0 ∨ q = 2 := by
          by_cases edge : q = 0 ∨ q = 2
          · exact edge
          · exact (live (by rw [cell z hz]; simp [x, withSidePillars6, one, edge])).elim
        exact lower (by rw [atPillar (z-1) (by change z - 1 < 4; omega) q side]; decide)
  · exact ⟨0, 0, fun h => Role.noConfusion h⟩

/-- The half-cut is just mask and settlement when every crystal lies inside the window. -/
theorem sixFour_cut_stable_mask (x : Skeleton sixFour) (side : Side)
    (stay : ∀ p, Grid.raw .empty x p = .C → side.keeps p.q = true)
    (stable : Stable (sixCutMask x side)) : cut spatial x side = sixCutMask x side := by
  let raw := Grid.raw Role.empty x
  let mask : Raw 6 Role := fun p => if side.keeps p.q then raw p else .empty
  have masked : mask = Grid.raw .empty (sixCutMask x side) := by
    funext p
    by_cases within : p.z < 4 <;> simp [mask, raw, Grid.raw, sixCutMask, within]
  have unbroken : removeBroken mask (fusionGroups raw 4) = mask := by
    funext p
    unfold removeBroken
    split
    · rename_i deleted
      obtain ⟨g, hg, _⟩ := List.any_eq_true.mp deleted
      obtain ⟨group, outside⟩ := List.mem_filter.mp hg
      obtain ⟨s, hs, vacant⟩ := List.any_eq_true.mp outside
      have crystal := fusionGroups_sites_crystal raw 4 group hs
      have here := stay s crystal
      simp [mask, here, crystal] at vacant
    · rfl
  change collapse sixFour .empty id mask 4 (fusionGroups raw 4) = _
  rw [collapse_spatial_prepared, unbroken, masked]
  exact stable

/-- Complementary, already-made halves can be assembled without further motion. -/
theorem sixFour_make_merge_confined (a b : Skeleton sixFour)
    (makeA : SpatialMake a) (makeB : SpatialMake b)
    (front : ∀ z q, Side.front.keeps q = false → a z q = .empty)
    (back : ∀ z q, Side.back.keeps q = false → b z q = .empty) :
    SpatialMake (mergeHalves a b) := by
  have first := cut_idempotent_of_confined_K a .front (six_four_closure_K _ makeA) front
  have second := cut_idempotent_of_confined_K b .back (six_four_closure_K _ makeB) back
  have eq : swap spatial a b .front = mergeHalves a b := by
    change mergeHalves (cut spatial a .front) (cut spatial b .back) = _
    rw [first, second]
  have live : NonemptyGrid spatial (swap spatial a b .front) := by
    obtain ⟨z,q,hit⟩ := made_nonempty makeA
    have keeps : Side.front.keeps q = true := by
      cases keep : Side.front.keeps q
      · exact (hit (front z q keep)).elim
      · rfl
    refine ⟨z,q,?_⟩
    rw [eq]
    simpa [mergeHalves, keeps] using hit
  exact eq ▸ (.binary (.swap .front) makeA makeB live)

private theorem rotate_spatialMake6 (x : Skeleton sixFour) (turns : Nat) (made : SpatialMake x) :
    SpatialMake (rotate x turns) := by
  apply MakeWith.unary (.rotate turns) made
  obtain ⟨z,q,live⟩ := made_nonempty made
  refine ⟨z,turnCol q turns,?_⟩
  change x z (unturnCol (turnCol q turns) turns) ≠ .empty
  rwa [unturn_turn]

/-- Align an arbitrary half-plane seam, merge already-made confined inputs, and restore coordinates. -/
theorem sixFour_make_merge_at (a b : Skeleton sixFour) (start : Nat)
    (makeA : SpatialMake a) (makeB : SpatialMake b)
    (front : ∀ z q, Side.front.keeps q = false → rotate a (6 - start % 6) z q = .empty)
    (back : ∀ z q, Side.back.keeps q = false → rotate b (6 - start % 6) z q = .empty) :
    SpatialMake (rotate (mergeHalves (rotate a (6 - start % 6)) (rotate b (6 - start % 6))) start) :=
  rotate_spatialMake6 _ start (sixFour_make_merge_confined _ _
    (rotate_spatialMake6 _ _ makeA) (rotate_spatialMake6 _ _ makeB) front back)

/-- Cut at a rotated seam when all crystals are kept and the masked output is stable. -/
theorem sixFour_make_stable_window (x : Skeleton sixFour) (start : Nat) (made : SpatialMake x)
    (stay : ∀ p, Grid.raw .empty (rotate x (6 - start % 6)) p = .C → Side.front.keeps p.q = true)
    (stable : Stable (sixCutMask (rotate x (6 - start % 6)) .front))
    (live : NonemptyGrid spatial (sixCutMask (rotate x (6 - start % 6)) .front)) :
    SpatialMake (rotate (sixCutMask (rotate x (6 - start % 6)) .front) start) := by
  let aligned := rotate x (6 - start % 6)
  have eq := sixFour_cut_stable_mask aligned .front stay stable
  have cutLive : NonemptyGrid spatial (cut spatial aligned .front) := by
    rw [eq]
    exact live
  have result : SpatialMake (cut spatial aligned .front) :=
    .unary (.cut .front) (rotate_spatialMake6 _ _ made) cutLive
  exact rotate_spatialMake6 _ start (eq ▸ result)

/-- Two distinct hanging middle-column cells in four layers must use rows 1 and 3. -/
theorem peelHang6_distinct_rows (x : Skeleton sixFour) {a b : Nat}
    (aFit : a < 4) (bFit : b < 4) (aPos : 0 < a) (bPos : 0 < b) (different : a ≠ b)
    (aLive : Grid.raw .empty x ⟨a,1⟩ ≠ .empty) (bLive : Grid.raw .empty x ⟨b,1⟩ ≠ .empty)
    (aFoot : Grid.raw .empty x ⟨a-1,1⟩ = .empty) (bFoot : Grid.raw .empty x ⟨b-1,1⟩ = .empty) :
    (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) := by
  have ab : a + 1 ≠ b := by
    intro eq
    have row : b - 1 = a := by omega
    rw [row] at bFoot
    exact aLive bFoot
  have ba : b + 1 ≠ a := by
    intro eq
    have row : a - 1 = b := by omega
    rw [row] at aFoot
    exact bLive aFoot
  omega

end TMAM
