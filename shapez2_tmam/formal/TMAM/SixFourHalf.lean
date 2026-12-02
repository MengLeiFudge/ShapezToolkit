import TMAM.SixFourClosure
import TMAM.HalfFourArb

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

/-- The two pillars support ordinary and crystal cells horizontally, and each raised pin needs a cell below. -/
theorem withSidePillars6_grounded (col : Fin 4 → Role)
    (good : admissible ((List.finRange 4).map col) = true) : G (withSidePillars6 col) := by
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
      have below := site (z-1) (by omega) q stop
      exact .step present (by simp [supportWalk, lowerStep, shift]) (ih (z-1) (by omega) q below)
    by_cases one : q = 1
    · subst q
      by_cases needle : raw ⟨z,1⟩ = .P
      · have check := (List.all_eq_true.mp pins) _ present
        change (raw ⟨z,1⟩ != .P || z == 0 || raw ⟨z-1,1⟩ != .empty) = true at check
        exact lower (by simpa [needle, floor] using check)
      · have solid : raw ⟨z,1⟩ = .N ∨ raw ⟨z,1⟩ = .C := by
          cases eq : raw ⟨z,1⟩ with
          | empty => exact (live eq).elim
          | N => exact Or.inl rfl
          | C => exact Or.inr rfl
          | P => exact (needle eq).elim
        have wall := atPillar z hz 0 (Or.inl rfl)
        have foot := atPillar (z-1) (by omega) 0 (Or.inl rfl)
        have here := site z hz 0 (by rw [wall]; decide)
        have down := site (z-1) (by omega) 0 (by rw [foot]; decide)
        have link : ringAdjacent (1 : Fin 6) 0 = true := by decide
        have horizontal : supportWalk raw ⟨z,1⟩ ⟨z,0⟩ = true := by
          rcases solid with solid | solid <;> simp [supportWalk, connected, solid, wall, link]
        exact .step present horizontal
          (.step here (by simp [supportWalk, lowerStep, shift]) (ih (z-1) (by omega) 0 down))
    · have side : q = 0 ∨ q = 2 := by
        by_cases edge : q = 0 ∨ q = 2
        · exact edge
        · exact (live (by rw [cell z hz]; simp [x, withSidePillars6, one, edge])).elim
      exact lower (by rw [atPillar (z-1) (by omega) q side]; decide)

/-- In the crystal-free case the grounded scaffold can be built by stacking ordinary and pin layers. -/
theorem withSidePillars6_make_of_no_crystal (col : Fin 4 → Role)
    (good : admissible ((List.finRange 4).map col) = true) (noCrystal : ∀ z, col z ≠ .C) :
    SpatialMake (withSidePillars6 col) := by
  apply crystal_free_make_of_grounded _ (withSidePillars6_grounded col good)
  · intro z q
    unfold withSidePillars6
    split
    · exact noCrystal z
    · split <;> exact Role.noConfusion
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

/-! ## 单侧失败的参考间隙几何 -/

/-- 单侧剥离失败在规则 A 下的参考间隙几何：中列存在悬挂格，其正下方为参考间隙底端的空位，
同行右列不接线；该悬挂格本身是普通格，或由更下方的普通格隔着全空区段作下挡。 -/
theorem peelLeftPass_failure_reference_gap (x : Skeleton sixFour) (good : A x)
    (failed : peelLeftPass x = false) :
    ∃ (z : Nat) (hz : z < 4), 0 < z ∧ x ⟨z, hz⟩ 1 ≠ .empty ∧
      x ⟨z - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hz⟩ 1 = .empty ∧
      (x ⟨z, hz⟩ 2 = .empty ∨ x ⟨z, hz⟩ 2 = .P) ∧
      (x ⟨z, hz⟩ 1 = .N ∨
        ∃ (t : Nat) (ht : t < z), x ⟨t, Nat.lt_trans ht hz⟩ 1 = .N ∧
          ∀ (s : Nat) (_low : t < s) (high : s < z),
            x ⟨s, Nat.lt_trans high hz⟩ 1 = .empty) := by
  obtain ⟨z, hz, pos, noPin, live, foot, apart⟩ := peelLeftPass_failure_hangs x failed
  refine ⟨z, hz, pos, live, foot, apart, ?_⟩
  rcases peelHang6_lower x good hz pos noPin live foot with ordinary | ⟨t, ht, lower, gap⟩
  · exact Or.inl ordinary
  · exact Or.inr ⟨t, ht, lower, gap⟩

/-- 两条剥离分支都失败时，`acceptsHalf6` 的通过条件必落在某个方向的失败域分支上。 -/
theorem acceptsHalf6_bilateral_branch (x : Skeleton sixFour) (accepted : acceptsHalf6 x = true)
    (failed : peelB x = false) :
    (bilateralFailure6 x && bilateralB x) = true ∨
      (bilateralFailure6 (mirror6 x) && bilateralB (mirror6 x)) = true := by
  obtain ⟨-, -, branches⟩ := (acceptsHalf6_iff x).mp accepted
  rcases branches with pass | rest
  · rw [pass] at failed
    cases failed
  · exact rest

private theorem peelLeftRaw_keeps {x : Skeleton sixFour} (p : Site 6)
    (side : p.q = 1 ∨ p.q = 2) : peelLeftRaw x p = Grid.raw .empty x p := by
  cases p with
  | mk z q =>
    change q = 1 ∨ q = 2 at side
    unfold peelLeftRaw Grid.raw
    split <;> simp [side]

/-- A failed left peel of a stable grid has a non-pin contact in the removed column. -/
theorem peelLeft_group_has_contact (x : Skeleton sixFour) (stable : Stable x)
    {g : Group 6} {z : Nat} (hg : g ∈ adhesionGroups (peelLeftRaw x) 4)
    (base : (⟨z,1⟩ : Site 6) ∈ g) (pos : 0 < z)
    (bottom : peelLeftRaw x ⟨z-1,1⟩ = .empty)
    (only : ∀ v ∈ g, v.q = 1 ∧ z ≤ v.z) :
    ∃ v ∈ g, nonPin6 (Grid.raw .empty x ⟨v.z,0⟩) = true := by
  let raw := Grid.raw Role.empty x
  let masked := peelLeftRaw x
  let start : Site 6 := ⟨z,1⟩
  have survives (p : Site 6) (keep : p.q = 1 ∨ p.q = 2) : masked p = raw p := peelLeftRaw_keeps p keep
  have baseLive : start ∈ occupied raw 4 := by
    obtain ⟨bounded, live⟩ := (occupied_iff _ _ _).mp (adhesionGroups_occupied masked 4 hg base)
    exact (occupied_iff _ _ _).mpr ⟨bounded, by rwa [survives start (Or.inl rfl)] at live⟩
  obtain ⟨h, hh, startH⟩ := adhesionGroups_cover raw 4 baseLive
  apply Classical.byContradiction
  intro absent
  have extend (a b : Site 6) (aLive : a ∈ occupied raw 4) (bIn : b ∈ g)
      (edge : connected raw a b = true) : a ∈ g := by
    have bCol := (only b bIn).1
    have aCol : a.q = 1 ∨ a.q = 2 := by
      have near (q : Fin 6) : ringAdjacent q 1 = true → q = 0 ∨ q = 2 := by
        revert q
        decide +kernel
      have type := edge
      simp only [connected, Bool.or_eq_true_iff, Bool.and_eq_true_iff] at type
      rcases type with vertical | horizontal
      · exact Or.inl ((beq_iff_eq.mp vertical.1.2).trans bCol)
      · rcases near a.q (by simpa only [bCol] using horizontal.2) with left | right
        · have live := bne_iff_ne.mp horizontal.1.1.1.1.1
          have notPin := bne_iff_ne.mp horizontal.1.1.1.2
          have atRow := beq_iff_eq.mp horizontal.1.2
          have aeq : a = ⟨b.z,0⟩ := by
            cases a
            rw [Site.mk.injEq]
            exact ⟨atRow, left⟩
          have role : nonPin6 (raw a) = true := by
            cases mat : raw a with
            | empty => exact (live mat).elim
            | P => exact (notPin mat).elim
            | C | N => rfl
          exact (absent ⟨b, bIn, aeq ▸ role⟩).elim
        · exact Or.inr right
    have ha : a ∈ occupied masked 4 := by
      obtain ⟨fit, live⟩ := (occupied_iff _ _ _).mp aLive
      exact (occupied_iff _ _ _).mpr ⟨fit, by rwa [survives a aCol]⟩
    have bond : connected masked a b = true := by
      simpa only [connected, survives a aCol, survives b (Or.inl bCol)] using edge
    exact adhesionGroups_closed masked 4 hg bIn
      (.step ha bond (.seed (adhesionGroups_occupied masked 4 hg bIn) (by simp)))
  have included (p : Site 6) (hp : p ∈ h) : p ∈ g := by
    have path := adhesionGroups_connectedIn raw 4 hh hp startH
    unfold ConnectedIn at path
    clear hp
    induction path with
    | seed _ eq => exact (of_decide_eq_true eq).symm ▸ base
    | step live edge _ ih => exact extend _ _ live ih edge
  have fixed := stationaryGroups_of_stable x stable h hh
  rcases stationaryGroups_supported (adhesionGroups raw 4) fixed with ground | ⟨below, hb, ne, support⟩
  · obtain ⟨a, ha, low⟩ := List.any_eq_true.mp ground
    have level := beq_iff_eq.mp low
    have min := (only a (included a ha)).2
    omega
  · obtain ⟨a, ha, pair⟩ := List.any_eq_true.mp support
    obtain ⟨b, hbMem, called⟩ := List.any_eq_true.mp pair
    obtain ⟨same, above⟩ := Bool.and_eq_true_iff.mp called
    have row := beq_iff_eq.mp above
    obtain ⟨aCol, min⟩ := only a (included a ha)
    have col : b.q = 1 := (beq_iff_eq.mp same).symm.trans aCol
    by_cases eq : a.z = z
    · have blank : raw b = .empty := by
        have br : b.z = z - 1 := by omega
        have beq : b = ⟨z-1,1⟩ := by
          cases b
          rw [Site.mk.injEq]
          exact ⟨br, col⟩
        rw [beq]
        exact (survives _ (Or.inl rfl)).symm.trans bottom
      exact ((occupied_iff _ _ _).mp (adhesionGroups_occupied raw 4 (stationaryGroups_subset _ hb) hbMem)).2 blank
    · obtain ⟨q, foot, _, _, _⟩ := adhesionGroup_crosses_level raw 4 b.z hh startH ha
        (by change z ≤ b.z; omega) (by omega)
      have qCol : q = 1 := (only _ (included _ foot)).1
      subst q
      have beq : b = ⟨b.z,1⟩ := by cases b; rw [Site.mk.injEq]; exact ⟨rfl, col⟩
      exact ne (adhesionGroups_eq_of_shared raw 4 hh (stationaryGroups_subset _ hb) (beq.symm ▸ foot) hbMem)

private theorem mirror_peel_middle (x : Skeleton sixFour) (z : Nat) :
    peelLeftRaw (mirror6 x) ⟨z,1⟩ = peelLeftRaw x ⟨z,1⟩ := by
  by_cases hz : z < 4
  · rw [peelLeftRaw_one hz, peelLeftRaw_one hz, mirror6_col_one x hz]
  · simp [peelLeftRaw, Grid.raw, hz]

private theorem common_bottom_group_in_mirror (x : Skeleton sixFour) {g h : Group 6} {z : Nat}
    (hg : g ∈ adhesionGroups (peelLeftRaw x) 4)
    (hh : h ∈ adhesionGroups (peelLeftRaw (mirror6 x)) 4)
    (lowG : (⟨z,1⟩ : Site 6) ∈ g) (lowH : (⟨z,1⟩ : Site 6) ∈ h)
    (only : ∀ p ∈ g, p.q = 1 ∧ z ≤ p.z) : ∀ p ∈ g, p ∈ h := by
  let raw := peelLeftRaw x
  let reflected := peelLeftRaw (mirror6 x)
  have member (w : Nat) (low : z ≤ w) (hgW : (⟨w,1⟩ : Site 6) ∈ g) : (⟨w,1⟩ : Site 6) ∈ h := by
    induction w using Nat.strongRecOn with
    | ind w previous =>
      by_cases eq : w = z
      · subst w; exact lowH
      · have gap : w - 1 + 1 = w := by omega
        obtain ⟨q, before, _, foot, head⟩ := adhesionGroup_crosses_level raw 4 (w - 1) hg lowG hgW
          (by change z ≤ w - 1; omega) (by change w - 1 < w; omega)
        have col : q = 1 := (only _ before).1
        subst q
        have i := previous (w-1) (by omega) (by omega) before
        rw [gap] at head
        have foot' : reflected ⟨w-1,1⟩ = .C := (mirror_peel_middle x (w-1)).trans foot
        have head' : reflected ⟨w,1⟩ = .C := (mirror_peel_middle x w).trans head
        have fit : w < 4 := ((occupied_iff _ _ _).mp (adhesionGroups_occupied raw 4 hg hgW)).1
        have site : (⟨w,1⟩ : Site 6) ∈ occupied reflected 4 :=
          (occupied_iff _ _ _).mpr ⟨fit, by simp [head']⟩
        have bond : connected reflected ⟨w,1⟩ ⟨w-1,1⟩ = true := by simp [connected, foot', head', gap]
        exact adhesionGroups_closed reflected 4 hh i
          (.step site bond (.seed (adhesionGroups_occupied reflected 4 hh i) (by simp)))
  rintro ⟨w,q⟩ hp
  obtain ⟨col, min⟩ := only _ hp
  change q = 1 at col
  subst q
  exact member w min hp

/-- In a stable grid, the failures of the two peels have distinct bottom rows. -/
theorem peelB_failure_distinct_bottoms (x : Skeleton sixFour) (stable : Stable x)
    (failed : peelB x = false) :
    ∃ z w : Nat, ((z = 1 ∧ w = 3) ∨ (z = 3 ∧ w = 1)) ∧
      (∃ g ∈ adhesionGroups (peelLeftRaw x) 4, (⟨z,1⟩ : Site 6) ∈ g ∧
        peelLeftRaw x ⟨z-1,1⟩ = .empty ∧ ∀ p ∈ g, p.q = 1 ∧ z ≤ p.z ∧ peelLeftRaw x p ≠ .P) ∧
      (∃ h ∈ adhesionGroups (peelLeftRaw (mirror6 x)) 4, (⟨w,1⟩ : Site 6) ∈ h ∧
        peelLeftRaw (mirror6 x) ⟨w-1,1⟩ = .empty ∧ ∀ p ∈ h, p.q = 1 ∧ w ≤ p.z ∧ peelLeftRaw (mirror6 x) p ≠ .P) := by
  obtain ⟨left, right⟩ := peelB_failure x failed
  obtain ⟨g, ⟨z,q⟩, hg, lowG, colG, fitG, posG, footG, onlyG⟩ := peelLeftPass_failure_structure x left
  obtain ⟨h, ⟨w,r⟩, hh, lowH, colH, fitH, posH, footH, onlyH⟩ := peelLeftPass_failure_structure (mirror6 x) right
  change q = 1 at colG
  change r = 1 at colH
  subst q
  subst r
  have eachG (p : Site 6) (hp : p ∈ g) : p.q = 1 ∧ z ≤ p.z :=
    ⟨(onlyG p hp).1, (onlyG p hp).2.2.1⟩
  have eachH (p : Site 6) (hp : p ∈ h) : p.q = 1 ∧ w ≤ p.z :=
    ⟨(onlyH p hp).1, (onlyH p hp).2.2.1⟩
  have ne : z ≠ w := by
    intro same
    subst w
    obtain ⟨p,hp,contact⟩ := peelLeft_group_has_contact x stable hg lowG posG footG eachG
    have inH := common_bottom_group_in_mirror x hg hh lowG lowH eachG p hp
    have bound : p.z < 4 := ((occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ hh inH)).1
    have reads : peelLeftRaw (mirror6 x) ⟨p.z,2⟩ = Grid.raw .empty x ⟨p.z,0⟩ := by
      rw [peelLeftRaw_two bound, mirror6_col_two x bound]
      simp [Grid.raw, bound]
    have vacant := (onlyH p inH).2.2.2.2.2
    rw [reads] at vacant
    rcases vacant with empty | pin
    · rw [empty] at contact; cases contact
    · rw [pin] at contact; cases contact
  let raw := Grid.raw Role.empty x
  have raw_read (z : Nat) : peelLeftRaw x ⟨z,1⟩ = raw ⟨z,1⟩ := peelLeftRaw_keeps _ (Or.inl rfl)
  have mir_read (z : Nat) : peelLeftRaw (mirror6 x) ⟨z,1⟩ = raw ⟨z,1⟩ :=
    (mirror_peel_middle _ _).trans (raw_read _)
  have aliveG : raw ⟨z,1⟩ ≠ .empty := by rw [← raw_read]; exact (onlyG _ lowG).2.2.2.2.1
  have aliveH : raw ⟨w,1⟩ ≠ .empty := by rw [← mir_read]; exact (onlyH _ lowH).2.2.2.2.1
  exact ⟨z, w, peelHang6_distinct_rows x fitG fitH posG posH ne aliveG aliveH
    ((raw_read _).symm.trans footG) ((mir_read _).symm.trans footH),
    ⟨g,hg,lowG,footG,fun p hp => ⟨(eachG p hp).1, (eachG p hp).2, (onlyG p hp).2.2.2.1⟩⟩,
    ⟨h,hh,lowH,footH,fun p hp => ⟨(eachH p hp).1, (eachH p hp).2, (onlyH p hp).2.2.2.1⟩⟩⟩

private theorem half6_walk (x : Skeleton sixFour) (half : StandardHalf6 x) (stable : Stable x)
    (rules : A x) {p : Site 6} (present : p ∈ occupied (Grid.raw .empty x) 4) :
    Reaches (occupied (Grid.raw .empty x) 4) (supportWalk (Grid.raw .empty x))
      (supportSeed (Grid.raw .empty x) true) p := by
  have mask : sixCutMask x .front = x := by
    funext z q
    by_cases h : q.val < 3
    · simp [sixCutMask, Side.keeps, h]
    · simp [sixCutMask, Side.keeps, h, half.2 z q (by omega)]
  have keep (p : Site 6) (crystal : Grid.raw .empty x p = .C) : Side.front.keeps p.q = true := by
    cases p with
    | mk z q =>
      by_cases hz : z < 4
      · by_cases hq : q.val < 3
        · simp [Side.keeps, hq]
        · simp [Grid.raw, hz, half.2 ⟨z,hz⟩ q (by omega)] at crystal
      · simp [Grid.raw, hz] at crystal
  have step := sixFour_cut_K x rules .front
  rw [sixFour_cut_stable_mask x .front keep (by rwa [mask]), mask] at step
  exact controllable_walk_in x step _ 4 (fun _ h => ⟨h,rfl⟩) present

private theorem walk_trapped {raw : Raw 6 Role} (inside : Site 6 → Prop)
    (closed : ∀ p ∈ occupied raw 4, ∀ q ∈ occupied raw 4,
      supportWalk raw p q = true → inside p → inside q)
    (noSeed : ∀ p ∈ occupied raw 4, inside p → supportSeed raw true p ≠ true)
    {p : Site 6} (path : Reaches (occupied raw 4) (supportWalk raw) (supportSeed raw true) p)
    (inRegion : inside p) : False := by
  induction path with
  | seed live seed => exact noSeed _ live inRegion seed
  | step live edge tail ih => exact ih (closed _ live _ (reaches_domain tail) edge inRegion)

private theorem supportWalk_geometry (raw : Raw 6 Role) (a b : Site 6)
    (edge : supportWalk raw a b = true) :
    (a.q = b.q ∧ ((a.z + 1 = b.z ∧ raw a = .C) ∨ b.z + 1 = a.z)) ∨
      (a.z = b.z ∧ ringAdjacent a.q b.q = true ∧ raw a ≠ .P ∧ raw b ≠ .P) := by
  simp only [supportWalk, connected, lowerStep, Bool.or_eq_true_iff, Bool.and_eq_true_iff,
    beq_iff_eq, bne_iff_ne] at edge
  rcases edge with (vertical | horizontal) | down
  · exact Or.inl ⟨vertical.1.2, vertical.2.imp_left (fun h => ⟨h,vertical.1.1.1⟩)⟩
  · exact Or.inr ⟨horizontal.1.2, horizontal.2, horizontal.1.1.1.2, horizontal.1.1.2⟩
  · exact Or.inl ⟨down.1, Or.inr down.2.symm⟩

private theorem half6_no_back_cell (x : Skeleton sixFour) (half : StandardHalf6 x)
    (p : Site 6) (hp : p ∈ occupied (Grid.raw .empty x) 4) : p.q.val < 3 := by
  obtain ⟨fit,live⟩ := (occupied_iff _ _ _).mp hp
  apply Nat.lt_of_not_ge
  intro absent
  exact live (by simp [Grid.raw, fit, half.2 ⟨p.z,fit⟩ p.q absent])

private theorem upper_peel_has_stop (x : Skeleton sixFour) (half : StandardHalf6 x)
    (stable : Stable x) (rules : A x) (middleTop : x 3 1 ≠ .empty) (topNonPin : x 3 1 ≠ .P)
    (middleGap : x 2 1 = .empty) (leftTop : x 3 0 = .empty ∨ x 3 0 = .P)
    (rightTop : x 3 2 ≠ .P) (low : Nat) (bounds : low = 2 ∨ low = 3)
    (noStop : x ⟨low-1, by change low - 1 < 4; omega⟩ 2 = .empty) : False := by
  let raw := Grid.raw Role.empty x
  let region (p : Site 6) := low ≤ p.z ∧ (p.q = 1 ∨ p.q = 2)
  have height (p : Site 6) (hp : p ∈ occupied raw 4) : p.z < 4 := ((occupied_iff _ _ _).mp hp).1
  have live (p : Site 6) (hp : p ∈ occupied raw 4) : raw p ≠ .empty := ((occupied_iff _ _ _).mp hp).2
  have read (z : Fin 4) (q : Fin 6) : raw ⟨z.val,q⟩ = x z q := by simp [raw, Grid.raw, z.isLt]
  have gap : raw ⟨2,1⟩ = .empty := middleGap
  have left : raw ⟨3,0⟩ = .empty ∨ raw ⟨3,0⟩ = .P := leftTop
  have closed (a : Site 6) (ha : a ∈ occupied raw 4) (b : Site 6) (hb : b ∈ occupied raw 4)
      (edge : supportWalk raw a b = true) (ar : region a) : region b := by
    obtain ⟨az,ac⟩ := ar
    have af := height a ha
    have bf := height b hb
    rcases supportWalk_geometry raw a b edge with ⟨col, row⟩ | ⟨row, near, _, bn⟩
    · refine ⟨?_, col ▸ ac⟩
      apply Nat.le_of_not_gt
      intro below
      have step := row.imp_left And.left
      have br : b.z = low-1 := by omega
      rcases ac with middle | right
      · have ar3 : a.z = 3 := by
          have notTwo : a.z ≠ 2 := by
            intro eq
            have ap : a = ⟨2,1⟩ := by cases a; rw [Site.mk.injEq]; exact ⟨eq,middle⟩
            exact live a ha (ap ▸ gap)
          omega
        have bp : b = ⟨2,1⟩ := by
          have at2 : b.z = 2 := by omega
          cases b
          rw [Site.mk.injEq]
          exact ⟨at2,col.symm.trans middle⟩
        exact live b hb (bp ▸ gap)
      · have rq : b.q = 2 := col.symm.trans right
        have bp : b = ⟨low-1,2⟩ := by cases b; rw [Site.mk.injEq]; exact ⟨br,rq⟩
        have blank : raw ⟨low-1,2⟩ = .empty := (read ⟨low-1,by omega⟩ 2).trans noStop
        exact live b hb (bp ▸ blank)
    · refine ⟨by omega, ?_⟩
      have front := half6_no_back_cell x half b hb
      have neighbors : ∀ (p q : Fin 6), (p = 1 ∨ p = 2) → q.val < 3 →
          ringAdjacent p q = true → q = 0 ∨ q = 1 ∨ q = 2 := by decide +kernel
      rcases neighbors a.q b.q ac front near with outside | side
      · have middle : a.q = 1 := by
          have no : ringAdjacent (2 : Fin 6) (0 : Fin 6) = false := by decide
          rcases ac with left | right
          · exact left
          · rw [right, outside, no] at near; contradiction
        have ar3 : a.z = 3 := by
          have notTwo : a.z ≠ 2 := by
            intro eq
            have ap : a = ⟨2,1⟩ := by cases a; rw [Site.mk.injEq]; exact ⟨eq,middle⟩
            exact live a ha (ap ▸ gap)
          omega
        have b3 : b.z = 3 := row.symm.trans ar3
        have bp : b = ⟨3,0⟩ := by cases b; rw [Site.mk.injEq]; exact ⟨b3,outside⟩
        rcases left with empty | pin
        · exact (live b hb (bp ▸ empty)).elim
        · exact (bn (bp ▸ pin)).elim
      · exact side
  have forbidden (p : Site 6) (hp : p ∈ occupied raw 4) (pr : region p) : supportSeed raw true p ≠ true := by
    obtain ⟨pz,pq⟩ := pr
    have nz : p.z ≠ 0 := by omega
    have fit := height p hp
    intro seed
    have pin : raw p = .P := by simpa [supportSeed, nz] using seed
    rcases pq with mid | right
    · have at3 : p.z = 3 := by
        have notTwo : p.z ≠ 2 := by
          intro eq
          have pp : p = ⟨2,1⟩ := by cases p; rw [Site.mk.injEq]; exact ⟨eq,mid⟩
          exact live p hp (pp ▸ gap)
        omega
      have pp : p = ⟨3,1⟩ := by cases p; rw [Site.mk.injEq]; exact ⟨at3,mid⟩
      rw [pp] at pin
      exact topNonPin pin
    · have at3 : p.z ≠ 3 := by
        intro eq
        have pp : p = ⟨3,2⟩ := by cases p; rw [Site.mk.injEq]; exact ⟨eq,right⟩
        rw [pp] at pin
        exact rightTop pin
      have bz : p.z = low := by omega
      have pp : p = ⟨low,2⟩ := by cases p; rw [Site.mk.injEq]; exact ⟨bz,right⟩
      have blank : raw ⟨low-1,2⟩ = .empty := (read ⟨low-1,by omega⟩ 2).trans noStop
      have pins := (admissible_iff_column_rules x).mp rules |>.1
      have checked := List.all_eq_true.mp pins p hp
      change (raw p != .P || p.z == 0 || raw {p with z := p.z-1} != .empty) = true at checked
      rw [pp] at pin checked
      simp [pin, show low ≠ 0 by omega, blank] at checked
  have present : (⟨3,1⟩ : Site 6) ∈ occupied raw 4 :=
    (occupied_iff _ _ _).mpr ⟨by change 3 < 4; decide, middleTop⟩
  exact walk_trapped region closed forbidden (half6_walk x half stable rules present) ⟨by change low ≤ 3; omega, Or.inl rfl⟩

private theorem lower_peel_has_stop (x : Skeleton sixFour) (half : StandardHalf6 x)
    (stable : Stable x) (rules : A x) (middle : x 1 1 = .N) (gap : x 0 1 = .empty)
    (left : x 1 0 = .N ∨ x 1 0 = .C) (right : x 1 2 = .empty ∨ x 1 2 = .P) : x 0 0 ≠ .empty := by
  intro blank
  rcases left with ordinary | crystal
  · let raw := Grid.raw Role.empty x
    let region (p : Site 6) := p.z = 1 ∧ (p.q = 0 ∨ p.q = 1)
    have role (p : Site 6) (hp : region p) : raw p = .N := by
      obtain ⟨row,col⟩ := hp
      cases p with
      | mk z q =>
        change z = 1 at row
        subst z
        rcases col with left | mid
        · change q = 0 at left; subst q; exact ordinary
        · change q = 1 at mid; subst q; exact middle
    have closed (a : Site 6) (ha : a ∈ occupied raw 4) (b : Site 6) (hb : b ∈ occupied raw 4)
        (edge : supportWalk raw a b = true) (ar : region a) : region b := by
      have bl := ((occupied_iff _ _ _).mp hb).2
      rcases supportWalk_geometry raw a b edge with ⟨col, step⟩ | ⟨row, _, _, bn⟩
      · rcases step with ⟨_, c⟩ | down
        · rw [role a ar] at c
          cases c
        · have at0 : b.z = 0 := by have := ar.1; omega
          have whereB := col ▸ ar.2
          cases b with
          | mk z q =>
            change z = 0 at at0
            subst z
            rcases whereB with b0 | b1
            · change q = 0 at b0; subst q; exact (bl blank).elim
            · change q = 1 at b1; subst q; exact (bl gap).elim
      · have height : b.z = 1 := row.symm.trans ar.1
        refine ⟨height, ?_⟩
        have fin := half6_no_back_cell x half b hb
        have cols : ∀ q : Fin 6, q.val < 3 → q = 0 ∨ q = 1 ∨ q = 2 := by decide +kernel
        rcases cols b.q fin with b0 | b1 | b2
        · exact Or.inl b0
        · exact Or.inr b1
        · have bp : b = ⟨1,2⟩ := by cases b; rw [Site.mk.injEq]; exact ⟨height,b2⟩
          rw [bp] at bl bn
          rcases right with gone | pin
          · exact (bl gone).elim
          · exact (bn pin).elim
    have present : (⟨1,1⟩ : Site 6) ∈ occupied raw 4 :=
      (occupied_iff _ _ _).mpr ⟨by change 1 < 4; decide, fun h => Role.noConfusion (middle.symm.trans h)⟩
    exact walk_trapped region closed (fun a _ h => by simp [supportSeed,h.1,role a h])
      (half6_walk x half stable rules present) ⟨rfl,Or.inr rfl⟩
  · obtain ⟨t, ht, foot, _⟩ := ((admissible_iff_column_rules x).mp rules).2.2.1
      1 (by decide) 0 crystal (by decide) blank
    have zero : t = 0 := by omega
    subst t
    have impossible : x 0 0 = .N := foot
    rw [blank] at impossible
    cases impossible

private theorem peeled_neighbor_nonbond (x : Skeleton sixFour) {g : Group 6} {z : Nat}
    (hg : g ∈ adhesionGroups (peelLeftRaw x) 4) (base : (⟨z,1⟩ : Site 6) ∈ g)
    (only : ∀ p ∈ g, p.q = 1) (hz : z < 4) (nonPin : x ⟨z,hz⟩ 1 ≠ .P) :
    x ⟨z,hz⟩ 2 = .empty ∨ x ⟨z,hz⟩ 2 = .P := by
  let raw := peelLeftRaw x
  have present := adhesionGroups_occupied raw 4 hg base
  have live := ((occupied_iff _ _ _).mp present).2
  have normal : raw ⟨z,1⟩ ≠ .P := fun h => nonPin ((peelLeftRaw_one (x := x) hz).symm.trans h)
  by_cases empty : x ⟨z,hz⟩ 2 = .empty
  · exact Or.inl empty
  by_cases needle : x ⟨z,hz⟩ 2 = .P
  · exact Or.inr needle
  have other : raw ⟨z,2⟩ ≠ .empty := fun h => empty ((peelLeftRaw_two (x := x) hz).symm.trans h)
  have notNeedle : raw ⟨z,2⟩ ≠ .P := fun h => needle ((peelLeftRaw_two (x := x) hz).symm.trans h)
  have adjacent : ringAdjacent (2 : Fin 6) 1 = true := by decide
  have edge : connected raw ⟨z,2⟩ ⟨z,1⟩ = true := by simp [connected, adjacent, other, live, normal, notNeedle]
  have joined := adhesionGroups_closed raw 4 hg base
    (.step ((occupied_iff _ _ _).mpr ⟨hz,other⟩) edge (.seed present (by simp)))
  have impossible : (2 : Fin 6) = 1 := only _ joined
  exact (by decide : (2 : Fin 6) ≠ 1) impossible |>.elim

private theorem bilateral_oriented (x : Skeleton sixFour) (half : StandardHalf6 x)
    (stable : Stable x) (rules : A x)
    (low : ∃ g ∈ adhesionGroups (peelLeftRaw x) 4, (⟨1,1⟩ : Site 6) ∈ g ∧
      peelLeftRaw x ⟨1-1,1⟩ = .empty ∧ ∀ p ∈ g, p.q = 1 ∧ 1 ≤ p.z ∧ peelLeftRaw x p ≠ .P)
    (high : ∃ h ∈ adhesionGroups (peelLeftRaw (mirror6 x)) 4, (⟨3,1⟩ : Site 6) ∈ h ∧
      peelLeftRaw (mirror6 x) ⟨3-1,1⟩ = .empty ∧ ∀ p ∈ h, p.q = 1 ∧ 3 ≤ p.z ∧ peelLeftRaw (mirror6 x) p ≠ .P) : bilateralFailure6 x = true := by
  obtain ⟨g,hg,base,foot,all⟩ := low
  obtain ⟨h,hh,top,below,each⟩ := high
  have bottomBlank : x 0 1 = .empty := (peelLeftRaw_one (x := x) (z := 0) (by decide)).symm.trans foot
  have midBlank : x 2 1 = .empty := (peelLeftRaw_one (x := mirror6 x) (z := 2) (by decide)).symm.trans below
    |> fun eq => (mirror6_col_one x (by decide : 2 < 4)).symm.trans eq
  obtain ⟨midN,single⟩ := peelLeftPass_row_one_singleton x rules g hg base bottomBlank all
  have lowNonPin : x 1 1 ≠ .P := by rw [midN]; decide
  have rightLow := peeled_neighbor_nonbond x hg base (fun p hp => (all p hp).1) (by decide) lowNonPin
  obtain ⟨p,hp,contact⟩ := peelLeft_group_has_contact x stable hg base (by decide) foot
    (fun q hq => ⟨(all q hq).1, (all q hq).2.1⟩)
  have eq := single p hp
  rw [eq] at contact
  have lowSide : nonPin6 (x 1 0) = true := contact
  have leftBase := lower_peel_has_stop x half stable rules midN bottomBlank (nonPin6_true_cases _ lowSide) rightLow
  have topRole : peelLeftRaw (mirror6 x) ⟨3,1⟩ = x 3 1 :=
    (peelLeftRaw_one (x := mirror6 x) (by decide)).trans (mirror6_col_one x (by decide))
  have topLive := ((occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ hh top)).2
  have topNonPin := (each _ top).2.2
  rw [topRole] at topLive topNonPin
  have topNonPinMirror : mirror6 x 3 1 ≠ .P := fun e => topNonPin ((mirror6_col_one x (by decide)).symm.trans e)
  have leftTop := peeled_neighbor_nonbond (mirror6 x) hh top (fun p hp => (each p hp).1) (by decide) topNonPinMirror
  rw [mirror6_col_two x (by decide : 3 < 4)] at leftTop
  have mirrorStable : Stable (mirror6 x) := by
    unfold Stable at *
    rw [spatialF_mirror, stable]
  obtain ⟨s,hs,touch⟩ := peelLeft_group_has_contact (mirror6 x) mirrorStable hh top (by decide) below
    (fun q hq => ⟨(each q hq).1, (each q hq).2.1⟩)
  have fit : s.z < 4 := ((occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ hh hs)).1
  have atTop : s.z = 3 := by have := (each s hs).2.1; omega
  rw [atTop] at touch
  have rightHigh : nonPin6 (x 3 2) = true := by
    have read : Grid.raw .empty (mirror6 x) ⟨3,0⟩ = x 3 2 := by
      have flip : mirrorCol6 (0 : Fin 6) = 2 := by decide
      change mirror6 x 3 0 = _
      unfold mirror6
      rw [flip]
    rwa [read] at touch
  have rightNoPin : x 3 2 ≠ .P := by
    rcases nonPin6_true_cases _ rightHigh with n | c
    · rw [n]; decide
    · rw [c]; decide
  have rightPad : x 2 2 ≠ .empty := fun vacant =>
    upper_peel_has_stop x half stable rules topLive topNonPin midBlank leftTop rightNoPin 3 (Or.inr rfl) vacant
  have rightPin : x 1 2 = .P := rightLow.resolve_left (fun vacant =>
    upper_peel_has_stop x half stable rules topLive topNonPin midBlank leftTop rightNoPin 2 (Or.inl rfl) vacant)
  have rightBase : x 0 2 ≠ .empty := by
    have pins := (admissible_iff_column_rules x).mp rules |>.1
    have live : (⟨1,2⟩ : Site 6) ∈ occupied (Grid.raw .empty x) 4 := by
      refine (occupied_iff _ _ _).mpr ⟨by decide, ?_⟩
      change x 1 2 ≠ .empty
      rw [rightPin]
      decide
    have stopped := List.all_eq_true.mp pins _ live
    change (x 1 2 != .P || (1 : Nat) == 0 || x 0 2 != .empty) = true at stopped
    simpa [rightPin] using stopped
  have middleHigh : nonPin6 (x 3 1) = true := by
    cases role : x 3 1 with
    | empty => exact (topLive role).elim
    | P => exact (topNonPin role).elim
    | N | C => rfl
  have topLeft : (x 3 0 == .empty || x 3 0 == .P) = true :=
    Bool.or_eq_true_iff.mpr (leftTop.imp beq_iff_eq.mpr beq_iff_eq.mpr)
  simp [bilateralFailure6, bottomBlank, midN, midBlank, middleHigh, leftBase,
    lowSide, topLeft, rightBase, rightPin, rightPad, rightHigh]

/-- Bilateral peel failure implies the oriented four-layer failure pattern up to reflection. -/
theorem bilateral_failure_shape (x : Skeleton sixFour) (half : StandardHalf6 x)
    (stable : Stable x) (rules : A x) (failed : peelB x = false) :
    bilateralFailure6 x = true ∨ bilateralFailure6 (mirror6 x) = true := by
  obtain ⟨z,w,rows,low,high⟩ := peelB_failure_distinct_bottoms x stable failed
  rcases rows with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl (bilateral_oriented x half stable rules low high)
  · have steady : Stable (mirror6 x) := by
      unfold Stable at *
      rw [spatialF_mirror, stable]
    have good : A (mirror6 x) := (admissibleHalf6_iff _).mp (by
      rw [admissibleHalf6_mirror]
      exact (admissibleHalf6_iff _).mpr rules)
    exact Or.inr (bilateral_oriented (mirror6 x) (standardHalf6_mirror x half) steady good high
      (by simpa only [mirror6_twice] using low))

/-! ## Support after peeling the left column -/

private theorem peelLeftPass_group_stop (x : Skeleton sixFour) (pass : peelLeftPass x = true)
    {g : Group 6} (member : g ∈ adhesionGroups (peelLeftRaw x) 4)
    (middle : g.all (fun p => p.q == 1 && peelLeftRaw x p != .P) = true) :
    (g.map Site.z).min?.getD 0 = 0 ∨
      peelLeftRaw x ⟨(g.map Site.z).min?.getD 0 - 1, 1⟩ ≠ .empty := by
  have checked := List.all_eq_true.mp pass g member
  change (if g.all (fun p => p.q == 1 && peelLeftRaw x p != .P) then
    (g.map Site.z).min?.getD 0 == 0 || peelLeftRaw x ⟨(g.map Site.z).min?.getD 0 - 1, 1⟩ != .empty
    else true) = true at checked
  simpa [middle, Bool.or_eq_true] using checked

/-- Retain the middle and right columns, and add an ordinary pillar to the right. -/
def peelLeftPillar6 (x : Skeleton sixFour) : Skeleton sixFour := fun z q =>
  if q = 1 ∨ q = 2 then x z q else if q = 3 then .N else .empty

/-- Passing the left peel makes the remaining two columns ground-reachable with the right pillar. -/
theorem peelLeftPass_pillar_grounded (x : Skeleton sixFour) (rules : A x)
    (pass : peelLeftPass x = true) : G (peelLeftPillar6 x) := by
  let r := peelLeftRaw x
  let y := peelLeftPillar6 x
  let raw := Grid.raw Role.empty y
  let path (p : Site 6) := Reaches (occupied raw 4) (supportWalk raw) (fun p => p.z == 0) p
  have roles (p : Site 6) (side : p.q = 1 ∨ p.q = 2) : raw p = Grid.raw .empty x p := by
    rcases p with ⟨z,q⟩
    change q = 1 ∨ q = 2 at side
    by_cases fit : z < 4 <;> simp [raw, y, Grid.raw, fit, peelLeftPillar6, side]
  have agrees (p : Site 6) (side : p.q = 1 ∨ p.q = 2) : raw p = r p :=
    (roles p side).trans (peelLeftRaw_keeps p side).symm
  have pinStop (z : Nat) (q : Fin 6) (fit : z < 4) (pos : 0 < z)
      (side : q = 1 ∨ q = 2) (pin : raw ⟨z,q⟩ = .P) : raw ⟨z-1,q⟩ ≠ .empty := by
    have pins := ((admissible_iff_column_rules x).mp rules).1
    have role := (roles ⟨z,q⟩ side).symm.trans pin
    have present : (⟨z,q⟩ : Site 6) ∈ occupied (Grid.raw .empty x) 4 :=
      (occupied_iff _ _ _).mpr ⟨fit, by rw [role]; decide⟩
    have checked := List.all_eq_true.mp pins _ present
    change (Grid.raw Role.empty x ⟨z,q⟩ != .P || z == 0 ||
      Grid.raw Role.empty x ⟨z-1,q⟩ != .empty) = true at checked
    rw [roles ⟨z-1,q⟩ side]
    simpa [role, Nat.ne_of_gt pos] using checked
  have down (z : Nat) (q : Fin 6) (pos : 0 < z) (present : (⟨z,q⟩ : Site 6) ∈ occupied raw 4)
      (tail : path ⟨z-1,q⟩) : path ⟨z,q⟩ := by
    have step : z - 1 + 1 = z := by omega
    exact .step present (by simp [supportWalk, lowerStep, step]) tail
  have wall (z : Nat) (fit : z < 4) : raw ⟨z,3⟩ = .N := by
    simpa [raw, y, Grid.raw, fit] using (show peelLeftPillar6 x ⟨z,fit⟩ 3 = .N from rfl)
  have wallPath (z : Nat) (fit : z < 4) : path ⟨z,3⟩ := by
    have here : (⟨z,3⟩ : Site 6) ∈ occupied raw 4 := (occupied_iff _ _ _).mpr ⟨fit, by rw [wall z fit]; decide⟩
    induction z with
    | zero => exact .seed here rfl
    | succ z ih =>
      apply down (z + 1) 3 (by omega) here
      have below : z < 4 := by omega
      exact ih below ((occupied_iff _ _ _).mpr ⟨below, by rw [wall z below]; decide⟩)
  have rightPath (z : Nat) (here : (⟨z,2⟩ : Site 6) ∈ occupied raw 4) : path ⟨z,2⟩ := by
    induction z using Nat.strongRecOn with
    | ind z ih =>
      obtain ⟨fit, live⟩ := (occupied_iff _ _ _).mp here
      change z < 4 at fit
      by_cases floor : z = 0
      · exact .seed here (by simp [floor])
      by_cases needle : raw ⟨z,2⟩ = .P
      · exact down z 2 (by omega) here (ih (z-1) (by omega)
          ((occupied_iff _ _ _).mpr ⟨by change z - 1 < 4; omega, pinStop z 2 fit (by omega) (Or.inr rfl) needle⟩))
      · have adj : ringAdjacent (2 : Fin 6) 3 = true := by decide
        have bond : supportWalk raw ⟨z,2⟩ ⟨z,3⟩ = true := by
          simp [supportWalk, connected, wall z fit, live, needle, adj]
        exact .step here bond (wallPath z fit)
  have inPeel (p : Site 6) (mem : p ∈ occupied r 4) : p.q = 1 ∨ p.q = 2 := by
    rcases p with ⟨z,q⟩
    obtain ⟨fit, live⟩ := (occupied_iff _ _ _).mp mem
    change z < 4 at fit
    change q = 1 ∨ q = 2
    by_cases side : q = 1 ∨ q = 2
    · exact side
    · exact (live (by simp [r, peelLeftRaw, Grid.raw, fit, side])).elim
  have middlePath (z : Nat) (here : (⟨z,1⟩ : Site 6) ∈ occupied raw 4) : path ⟨z,1⟩ := by
    induction z using Nat.strongRecOn with
    | ind z ih =>
      obtain ⟨fit, live⟩ := (occupied_iff _ _ _).mp here
      change z < 4 at fit
      by_cases floor : z = 0
      · exact .seed here (by simp [floor])
      by_cases needle : raw ⟨z,1⟩ = .P
      · exact down z 1 (by omega) here (ih (z-1) (by omega)
          ((occupied_iff _ _ _).mpr ⟨by change z - 1 < 4; omega, pinStop z 1 fit (by omega) (Or.inl rfl) needle⟩))
      have fromPeel : (⟨z,1⟩ : Site 6) ∈ occupied r 4 :=
        (occupied_iff _ _ _).mpr ⟨fit, agrees ⟨z,1⟩ (Or.inl rfl) ▸ live⟩
      obtain ⟨g, hg, pIn⟩ := adhesionGroups_cover r 4 fromPeel
      have carry (v : Site 6) (hv : v ∈ g) : v ∈ occupied raw 4 ∧ raw v = r v := by
        have original := adhesionGroups_occupied r 4 hg hv
        have same := agrees v (inPeel v original)
        obtain ⟨bound, cell⟩ := (occupied_iff _ _ _).mp original
        exact ⟨(occupied_iff _ _ _).mpr ⟨bound, same.symm ▸ cell⟩, same⟩
      by_cases right : ∃ v ∈ g, v.q = 2
      · obtain ⟨⟨h,q⟩, vIn, qeq⟩ := right
        change q = 2 at qeq
        subst q
        exact walk_of_group_connection r raw 4 4 _ hg carry pIn vIn
          (rightPath h (carry _ vIn).1)
      have only (v : Site 6) (hv : v ∈ g) : v.q = 1 := by
        have side := inPeel v (adhesionGroups_occupied r 4 hg hv)
        exact side.resolve_right (fun qeq => right ⟨v,hv,qeq⟩)
      have nonPin (v : Site 6) (hv : v ∈ g) : r v ≠ .P := by
        intro role
        have eq := pin_connectedIn_eq r _ role (adhesionGroups_connectedIn r 4 hg hv pIn)
        exact needle ((agrees ⟨z,1⟩ (Or.inl rfl)).trans (eq ▸ role))
      have checked := peelLeftPass_group_stop x pass hg (List.all_eq_true.mpr fun v hv => by
        exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (only v hv), bne_iff_ne.mpr (nonPin v hv)⟩)
      have levels : g.map Site.z ≠ [] := by
        intro nil
        have : z ∈ g.map Site.z := List.mem_map.mpr ⟨⟨z,1⟩,pIn,rfl⟩
        simp [nil] at this
      obtain ⟨⟨h,q⟩,vIn,atMin⟩ := List.mem_map.mp (List.min?_mem (List.min?_eq_some_min levels))
      have qeq := only ⟨h,q⟩ vIn
      change q = 1 at qeq
      subst q
      change h = _ at atMin
      have minimum : (g.map Site.z).min? = some h := atMin.symm ▸ List.min?_eq_some_min levels
      have le : h ≤ z := (List.min?_eq_some_iff.mp minimum).2 z (List.mem_map.mpr ⟨⟨z,1⟩,pIn,rfl⟩)
      rw [minimum] at checked
      have bottom : path ⟨h,1⟩ := by
        rcases checked with onFloor | stop
        · exact .seed (carry _ vIn).1 (by simpa using onFloor)
        · change r ⟨h - 1,1⟩ ≠ .empty at stop
          by_cases zero : h = 0
          · exact .seed (carry _ vIn).1 (by simp [zero])
          have lower : (⟨h-1,1⟩ : Site 6) ∈ occupied raw 4 := (occupied_iff _ _ _).mpr
            ⟨by change h - 1 < 4; omega, (agrees ⟨h-1,1⟩ (Or.inl rfl)).symm ▸ stop⟩
          exact down h 1 (by omega) (carry _ vIn).1 (ih (h-1) (by omega) lower)
      exact walk_of_group_connection r raw 4 4 _ hg carry pIn vIn bottom
  apply grounded_of_walks
  rintro ⟨z,q⟩ mem
  by_cases mid : q = 1
  · subst q; exact middlePath z mem
  by_cases right : q = 2
  · subst q; exact rightPath z mem
  obtain ⟨fit, live⟩ := (occupied_iff _ _ _).mp mem
  by_cases helper : q = 3
  · subst q; exact wallPath z fit
  · exact (live (by simp [Grid.raw, fit, peelLeftPillar6, mid, right, helper])).elim

/-- The support test suffices for stability of the peeled half with the added pillar. -/
theorem peelLeftPass_pillar_stable (x : Skeleton sixFour) (rules : A x)
    (pass : peelLeftPass x = true) : Stable (peelLeftPillar6 x) :=
  grounded_stable _ (peelLeftPass_pillar_grounded x rules pass)

/-- Extend selected packed columns to the height cap with ordinary cells. -/
private theorem sixFour_extend_ordinary (d : Skeleton sixFour) (cutoff : Nat) (fits : cutoff ≤ 4)
    (extend : Fin 6 → Bool) (emptyTop : ∀ z q, extend q = true → cutoff ≤ z.val → d z q = .empty)
    (solid : ∀ z q, extend q = true → z.val < cutoff → d z q ≠ .empty) (made : SpatialMake d) :
    SpatialMake (fun z q => if extend q && decide (cutoff ≤ z.val) then .N else d z q) := by
  let t : Skeleton sixFour := fun z q => if extend q && decide (cutoff ≤ z.val) then .N else d z q
  have delta : AppendableDelta d t := by
    refine ⟨?_, ?_, ?_⟩
    · intro q
      cases h : extend q with
      | false => exact ⟨4, by decide, fun z => by simp [t,h,z.isLt], fun z _ => z.isLt⟩
      | true =>
        refine ⟨cutoff, fits, ?_, ?_⟩
        · intro z
          by_cases hz : z.val < cutoff
          · simp [t, h, hz, Nat.not_le.mpr hz]
          · simpa [hz] using emptyTop z q h (Nat.le_of_not_gt hz)
        · intro z hz
          by_cases low : z.val < cutoff
          · exact low
          · simp [t, h, Nat.le_of_not_gt low] at hz
    · rintro ⟨z,q⟩
      by_cases hz : z < 4
      · cases h : extend q with
        | false =>
          by_cases live : d ⟨z,hz⟩ q = .empty <;> simp [deltaRaw, Grid.raw, hz, t, h, live]
        | true =>
          by_cases below : z < cutoff
          · simp [deltaRaw, Grid.raw, hz, solid ⟨z,hz⟩ q h below]
          · simp [deltaRaw, Grid.raw, hz, t, h, Nat.le_of_not_gt below, emptyTop ⟨z,hz⟩ q h (Nat.le_of_not_gt below)]
      · simp [deltaRaw, Grid.raw, hz]
    · intro g hg
      obtain ⟨⟨z,q⟩,mem⟩ := adhesionGroup_has_site _ _ hg
      obtain ⟨hz, live⟩ := (occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ hg mem)
      change z < 4 at hz
      have active : extend q = true := by
        cases h : extend q with
        | true => rfl
        | false =>
          exfalso
          apply live
          by_cases empty : d ⟨z,hz⟩ q = .empty <;> simp [deltaRaw, Grid.raw, hz, t, h, empty]
      refine ⟨⟨z,q⟩,mem,?_⟩
      by_cases floor : z = 0
      · exact Or.inl floor
      · have bound : z - 1 < 4 := by omega
        refine Or.inr ?_
        change Grid.raw .empty t ⟨z - 1,q⟩ ≠ .empty
        by_cases below : z - 1 < cutoff
        · simpa [Grid.raw, bound, t, active, Nat.not_le.mpr below] using solid ⟨z-1,bound⟩ q active below
        · simp [Grid.raw, bound, t, active, Nat.le_of_not_gt below]
  exact stackAppend_preserves_spatialMake made
    ((stackAppend_iff_appendable d t (six_four_closure_K d made)).mpr delta)

/-- Build a tight N/C column with full ordinary pillars on both sides. -/
theorem withSidePillars6_make_of_tight (col : Fin 4 → Role) (height : Nat)
    (positive : 0 < height) (fits : height ≤ 4)
    (full : ∀ z, z.val < height → col z = .N ∨ col z = .C)
    (ends : ∀ z, height ≤ z.val → col z = .empty) : SpatialMake (withSidePillars6 col) := by
  let pattern (z : Fin 4) : Cell := if col z = .C then .crystal .red else .ordinary .circle .uncolored
  let source : Shape sixFour := fun z q =>
    if z.val < height then (if q = 1 then pattern z else .ordinary .circle .uncolored) else .empty
  have profile (z : Fin 4) (hz : z.val < height) : (pattern z).role = col z := by
    rcases full z hz with h | h <;> simp [pattern, h, Cell.role]
  have makeSource : SpatialMake (erase source) := make_erase _
    (make_tight_column (c := sixFour) pattern 1 height positive fits (fun z hz => by rw [profile z hz]; exact full z hz))
  let d := sixCutMask (erase source) .front
  have readD (z : Fin 4) (q : Fin 6) : d z q =
      if z.val < height then if Side.front.keeps q then (if q = 1 then col z else .N) else .empty else .empty := by
    by_cases hz : z.val < height
    · by_cases middle : q = 1
      · simpa [d, sixCutMask, erase, source, hz, middle] using
          (congrArg (fun r => if Side.front.keeps q then r else Role.empty) (profile z hz))
      · simp [d, sixCutMask, erase, source, hz, middle, Cell.role]
    · simp [d, sixCutMask, erase, source, hz, Cell.role]
  have steady : Stable d := grounded_stable _ (solid_columns_grounded d (by
    intro z q raised live
    rw [readD] at live ⊢
    by_cases hz : z.val < height
    · have below : z.val - 1 < height := by omega
      cases keep : Side.front.keeps q with
      | false => simp [hz, keep] at live
      | true =>
        by_cases middle : q = 1
        · rcases full ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ below with role | role <;>
            simp [below, middle, role]
        · simp [below, middle]
    · simp [hz] at live))
  have keepCrystals (p : Site 6) (crystal : Grid.raw .empty (erase source) p = .C) :
      Side.front.keeps p.q = true := by
    rcases p with ⟨z,q⟩
    by_cases fit : z < 4
    · by_cases middle : q = 1
      · subst q; rfl
      · by_cases hz : z < height <;> simp [Grid.raw, fit, erase, source, middle, hz, Cell.role] at crystal
    · simp [Grid.raw, fit] at crystal
  have eqCut : cut spatial (erase source) .front = d :=
    sixFour_cut_stable_mask (erase source) .front keepCrystals steady
  have liveD : NonemptyGrid spatial d := ⟨0, 0, by
    simp [readD, positive, spatial, show Side.front.keeps (0 : Fin 6) = true by decide]⟩
  have madeD : SpatialMake d := by
    rw [← eqCut] at liveD ⊢
    exact .unary (.cut .front) makeSource liveD
  let extend (q : Fin 6) : Bool := q == 0 || q == 2
  have window (q : Fin 6) : Side.front.keeps q = true ↔ q = 0 ∨ q = 1 ∨ q = 2 := by
    revert q; decide +kernel
  have padded := sixFour_extend_ordinary d height fits extend
    (fun z q _ hz => by simp [readD, Nat.not_lt.mpr hz]) (by
      intro z q side hz
      have endsQ : q = 0 ∨ q = 2 := by simpa [extend, Bool.or_eq_true] using side
      rcases endsQ with rfl | rfl <;> simp [readD, hz, show Side.front.keeps (0 : Fin 6) = true by decide,
        show Side.front.keeps (2 : Fin 6) = true by decide]) madeD
  suffices eq : withSidePillars6 col = (fun z q => if extend q && decide (height ≤ z.val) then .N else d z q) by
    rw [eq]
    exact padded
  funext z q
  simp only [readD, withSidePillars6]
  by_cases middle : q = 1
  · subst q
    by_cases hz : z.val < height
    · simp [extend, hz, show Side.front.keeps (1 : Fin 6) = true by decide]
    · simp [extend, hz, ends z (Nat.le_of_not_gt hz)]
  · by_cases side : q = 0 ∨ q = 2
    · rcases side with rfl | rfl <;> by_cases hz : z.val < height <;>
        simp [extend, hz, Nat.not_le.mpr, Nat.le_of_not_gt, show Side.front.keeps (0 : Fin 6) = true by decide,
          show Side.front.keeps (2 : Fin 6) = true by decide]
    · have lack : Side.front.keeps q = false := by
        cases keep : Side.front.keeps q
        · rfl
        · rcases (window q).mp keep with h | h | h
          · exact (side (Or.inl h)).elim
          · exact (middle h).elim
          · exact (side (Or.inr h)).elim
      simp [extend, Bool.or_eq_true, side, middle, lack]

private theorem sixCases (q : Fin 6) : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
  revert q
  decide +kernel

private theorem stable_rotate_six (x : Skeleton sixFour) (k : Nat) (stable : Stable x) :
    Stable (rotate x k) := by
  have eq := collapse_rotate (Grid.raw .empty x) (Grid.raw .empty (rotate x k)) 4 k (by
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

/-- A column at one end of the front half, with two ordinary columns on its right. -/
def withRightPillars6 (col : Fin 4 → Role) : Skeleton sixFour := fun z q =>
  if q = 0 then col z else if q = 1 ∨ q = 2 then .N else .empty

private def peelLeftAssembly6 (x : Skeleton sixFour) : Skeleton sixFour := fun z q =>
  if q = 1 ∨ q = 2 then x z q else .N

/-- Two complementary swaps and stable cuts reconstruct the left-peeled half from edge columns. -/
theorem peelLeftPass_sound_of_edge_columns (x : Skeleton sixFour)
    (half : StandardHalf6 x) (stable : Stable x) (rules : A x)
    (build : ∀ q : Fin 6, q.val < 3 → SpatialMake (withRightPillars6 (columnProfile6 x q)))
    (pass : peelLeftPass x = true) : SpatialMake x := by
  let a := rotate (mirror6 (withRightPillars6 (columnProfile6 x 1))) 5
  let b := rotate (withRightPillars6 (columnProfile6 x 2)) 2
  have aMade : SpatialMake a := rotate_spatialMake6 _ _ (spatialMake_mirror6 _ (build 1 (by decide)))
  have bMade : SpatialMake b := rotate_spatialMake6 _ _ (build 2 (by decide))
  have aSide : ∀ z q, Side.front.keeps q = false → rotate a 1 z q = .empty := by
    intro z q side
    rcases sixCases q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | contradiction | rfl
  have bSide : ∀ z q, Side.back.keeps q = false → rotate b 1 z q = .empty := by
    intro z q side
    rcases sixCases q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | contradiction | rfl
  have assembly : SpatialMake (peelLeftAssembly6 x) := by
    have eq : rotate (mergeHalves (rotate a 1) (rotate b 1)) 5 = peelLeftAssembly6 x := by
      funext z q
      rcases sixCases q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    exact eq ▸ sixFour_make_merge_at a b 5 aMade bMade aSide bSide
  have kept : ∀ p, Grid.raw .empty (rotate (peelLeftAssembly6 x) 5) p = .C →
      Side.front.keeps p.q = true := by
    rintro ⟨z,q⟩ crystal
    by_cases fit : z < 4
    · rw [show Grid.raw .empty (rotate (peelLeftAssembly6 x) 5) ⟨z,q⟩ =
          rotate (peelLeftAssembly6 x) 5 ⟨z,fit⟩ q by simp [Grid.raw, fit]] at crystal
      rcases sixCases q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact Role.noConfusion crystal
    · simp [Grid.raw, fit] at crystal
  have peeled : SpatialMake (peelLeftPillar6 x) := by
    have mask : sixCutMask (rotate (peelLeftAssembly6 x) 5) .front = rotate (peelLeftPillar6 x) 5 := by
      funext z q
      rcases sixCases q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have steady : Stable (sixCutMask (rotate (peelLeftAssembly6 x) 5) .front) := by
      rw [mask]
      exact stable_rotate_six _ _ (peelLeftPass_pillar_stable x rules pass)
    have live : NonemptyGrid spatial (sixCutMask (rotate (peelLeftAssembly6 x) 5) .front) :=
      ⟨0,2,fun h => Role.noConfusion h⟩
    have result := sixFour_make_stable_window (peelLeftAssembly6 x) 1 assembly kept steady live
    change SpatialMake (rotate (sixCutMask (rotate (peelLeftAssembly6 x) 5) .front) 1) at result
    rw [mask] at result
    have eq : rotate (rotate (peelLeftPillar6 x) 5) 1 = peelLeftPillar6 x := by
      funext z q
      rcases sixCases q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    exact eq ▸ result
  let other := rotate (mirror6 (withRightPillars6 (columnProfile6 x 0))) 4
  have otherMade : SpatialMake other := rotate_spatialMake6 _ _ (spatialMake_mirror6 _ (build 0 (by decide)))
  have peeledSide : ∀ z q, Side.front.keeps q = false → rotate (peelLeftPillar6 x) 5 z q = .empty := by
    intro z q side
    rcases sixCases q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | contradiction | rfl
  have otherSide : ∀ z q, Side.back.keeps q = false → rotate other 5 z q = .empty := by
    intro z q side
    rcases sixCases q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | contradiction | rfl
  let full := rotate (mergeHalves (rotate (peelLeftPillar6 x) 5) (rotate other 5)) 1
  have fullMade : SpatialMake full :=
    sixFour_make_merge_at (peelLeftPillar6 x) other 1 peeled otherMade peeledSide otherSide
  have finalMask : sixCutMask full .front = x := by
    funext z q
    by_cases outside : 3 ≤ q.val
    · have cut : Side.front.keeps q = false := by
        simp [Side.keeps, sixFour, Nat.not_lt.mpr outside]
      simp [sixCutMask, cut, half.2 z q outside]
    · rcases sixCases q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | contradiction | rfl
  have finalKept : ∀ p, Grid.raw .empty full p = .C → Side.front.keeps p.q = true := by
    rintro ⟨z,q⟩ crystal
    by_cases fit : z < 4
    · rw [show Grid.raw .empty full ⟨z,q⟩ = full ⟨z,fit⟩ q by simp [Grid.raw, fit]] at crystal
      rcases sixCases q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact Role.noConfusion crystal
    · simp [Grid.raw, fit] at crystal
  have equation : cut spatial full .front = x := by
    rw [sixFour_cut_stable_mask full .front finalKept (by rw [finalMask]; exact stable), finalMask]
  rw [← equation] at half ⊢
  exact .unary (.cut .front) fullMade half.1

/-- Moving the column to an edge only needs a stable trim and one ordinary extension. -/
theorem withRightPillars6_make_of_center (col : Fin 4 → Role)
    (rules : admissible ((List.finRange 4).map col) = true)
    (made : SpatialMake (withSidePillars6 col)) : SpatialMake (withRightPillars6 col) := by
  let solo : Skeleton sixFour := fun z q => if q = 2 then col z else .empty
  have a : A solo := by
    intro q
    by_cases main : q = 2
    · subst q; exact rules
    · have blank : admissible ((List.finRange 4).map (fun _ => Role.empty)) = true := by decide
      simpa [solo, main] using blank
  have pass : peelLeftPass solo = true := by
    apply List.all_eq_true.mpr
    intro g group
    change (if g.all (fun p => p.q == 1 && peelLeftRaw solo p != .P) then
      (g.map Site.z).min?.getD 0 == 0 || peelLeftRaw solo ⟨(g.map Site.z).min?.getD 0 - 1, 1⟩ != .empty
      else true) = true
    split
    · rename_i confined
      obtain ⟨p, mem⟩ := adhesionGroup_has_site _ _ group
      have one := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp confined p mem)).1
      rcases p with ⟨z,q⟩
      change q = 1 at one
      subst q
      obtain ⟨fit, live⟩ := (occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ group mem)
      change z < 4 at fit
      exact (live (by simp [solo, Grid.raw, fit])).elim
    · rfl
  let shifted := rotate (withSidePillars6 col) 5
  let trimmed := sixCutMask shifted .front
  have mask : trimmed = rotate (peelLeftPillar6 solo) 4 := by
    funext z q
    rcases sixCases q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have steady : Stable trimmed := by
    rw [mask]
    exact stable_rotate_six _ _ (peelLeftPass_pillar_stable solo a pass)
  have crystals : ∀ p, Grid.raw .empty shifted p = .C → Side.front.keeps p.q = true := by
    rintro ⟨z,q⟩ hit
    by_cases fit : z < 4
    · rw [show Grid.raw .empty shifted ⟨z,q⟩ = shifted ⟨z,fit⟩ q by simp [Grid.raw, fit]] at hit
      rcases sixCases q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact Role.noConfusion hit
    · simp [Grid.raw, fit] at hit
  have trimmedMade : SpatialMake trimmed := by
    have eq : cut spatial shifted .front = trimmed := sixFour_cut_stable_mask _ _ crystals steady
    rw [← eq]
    apply MakeWith.unary (.cut .front) (rotate_spatialMake6 _ 5 made)
    change NonemptyGrid spatial (cut spatial shifted .front)
    rw [eq]
    exact ⟨0,1,fun h => Role.noConfusion h⟩
  let extend (q : Fin 6) : Bool := q == 2
  have padded := sixFour_extend_ordinary trimmed 0 (by decide) extend (by
    intro z q side _
    have eq : q = 2 := beq_iff_eq.mp side
    subst q; rfl) (fun z _ _ h => (Nat.not_lt_zero z.val h).elim) trimmedMade
  have eq : withRightPillars6 col = (fun z q => if extend q && decide (0 ≤ z.val) then .N else trimmed z q) := by
    funext z q
    rcases sixCases q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [eq]
  exact padded

/-- Either successful peel reconstructs the half once its three supported columns can be made. -/
theorem peelB_sound_of_side_pillars (x : Skeleton sixFour) (half : StandardHalf6 x)
    (stable : Stable x) (rules : A x)
    (build : ∀ q : Fin 6, q.val < 3 → SpatialMake (withSidePillars6 (columnProfile6 x q)))
    (pass : peelB x = true) : SpatialMake x := by
  rcases Bool.or_eq_true_iff.mp pass with left | right
  · exact peelLeftPass_sound_of_edge_columns x half stable rules
      (fun q inside => withRightPillars6_make_of_center _ (rules q) (build q inside)) left
  · have good : A (mirror6 x) := (admissibleHalf6_iff _).mp (by
      rw [admissibleHalf6_mirror]
      exact (admissibleHalf6_iff _).mpr rules)
    have fixed : Stable (mirror6 x) := by
      unfold Stable at *
      rw [spatialF_mirror, stable]
    have front (q : Fin 6) (inside : q.val < 3) : (mirrorCol6 q).val < 3 := by
      rcases sixCases q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | contradiction | decide
    have reflected := peelLeftPass_sound_of_edge_columns (mirror6 x) (standardHalf6_mirror x half) fixed good
      (fun q inside => withRightPillars6_make_of_center _ (good q) (build (mirrorCol6 q) (front q inside))) right
    simpa only [mirror6_twice] using spatialMake_mirror6 _ reflected

/-! ## Packed cores with a ground-pin prefix -/

private def loneColumn6 (col : Fin 4 → Role) : Skeleton sixFour := fun z q =>
  if q = 1 then col z else .empty

private def Solid6 (x : Skeleton sixFour) : Prop :=
  ∀ (z : Fin 4) q, 0 < z.val → x z q ≠ .empty → x ⟨z.val - 1, by change _ < 4; omega⟩ q ≠ .empty

private theorem solid6_mask_rotate (x : Skeleton sixFour) (k : Nat) (solid : Solid6 x) :
    Solid6 (sixCutMask (rotate x k) .front) := by
  intro z q raised live
  by_cases keeps : Side.front.keeps q = true
  · simp only [sixCutMask, keeps, ite_true] at live ⊢
    exact solid z (unturnCol q k) raised live
  · exact (live (by simp [sixCutMask, keeps])).elim

private theorem loneColumn6_make_of_tight (col : Fin 4 → Role) (height : Nat)
    (positive : 0 < height) (fits : height ≤ 4)
    (core : ∀ z, z.val < height → col z = .N ∨ col z = .C)
    (above : ∀ z, height ≤ z.val → col z = .empty) : SpatialMake (loneColumn6 col) := by
  let x := withSidePillars6 col
  let y : Skeleton sixFour := fun z q => if q = 1 then col z else if q = 2 then .N else .empty
  have down (z : Fin 4) (live : col z ≠ .empty) : col ⟨z.val - 1, by omega⟩ ≠ .empty := by
    have lower : z.val < height := by
      by_cases below : z.val < height
      · exact below
      · exact (live (above z (by omega))).elim
    have below : z.val - 1 < height := by omega
    rcases core ⟨z.val-1, by omega⟩ below with role | role <;> simp [role]
  have solidX : Solid6 x := by
    intro z q _ live
    rcases sixCases q with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact down z live | exact Role.noConfusion | exact (live rfl).elim
  have solidY : Solid6 y := by
    intro z q _ live
    rcases sixCases q with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact down z live | exact Role.noConfusion | exact (live rfl).elim
  have firstWindow : sixCutMask (rotate x 5) .front = rotate y 5 := by
    funext z q
    rcases sixCases q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have secondWindow : sixCutMask (rotate y 1) .front = rotate (loneColumn6 col) 1 := by
    funext z q
    rcases sixCases q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have stayX (p : Site 6) (hit : Grid.raw .empty (rotate x 5) p = .C) : Side.front.keeps p.q = true := by
    rcases p with ⟨z,q⟩
    by_cases inside : z < 4
    · rw [show Grid.raw .empty (rotate x 5) ⟨z,q⟩ = rotate x 5 ⟨z,inside⟩ q by simp [Grid.raw, inside]] at hit
      rcases sixCases q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact Role.noConfusion hit
    · simp [Grid.raw, inside] at hit
  have stayY (p : Site 6) (hit : Grid.raw .empty (rotate y 1) p = .C) : Side.front.keeps p.q = true := by
    rcases p with ⟨z,q⟩
    by_cases inside : z < 4
    · rw [show Grid.raw .empty (rotate y 1) ⟨z,q⟩ = rotate y 1 ⟨z,inside⟩ q by simp [Grid.raw, inside]] at hit
      rcases sixCases q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact Role.noConfusion hit
    · simp [Grid.raw, inside] at hit
  have yMade : SpatialMake y := by
    have yEq : rotate (rotate y 5) 1 = y := by
      funext z q
      rcases sixCases q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have made := sixFour_make_stable_window x 1 (withSidePillars6_make_of_tight col height positive fits core above)
      stayX (grounded_stable _ (solid_columns_grounded _ (solid6_mask_rotate x 5 solidX)))
      ⟨0,1,fun h => Role.noConfusion h⟩
    change SpatialMake (rotate (sixCutMask (rotate x 5) .front) 1) at made
    rwa [firstWindow, yEq] at made
  have bottom : col 0 ≠ .empty := by
    rcases core 0 positive with role | role <;> simp [role]
  have made := sixFour_make_stable_window y 5 yMade stayY
    (grounded_stable _ (solid_columns_grounded _ (solid6_mask_rotate y 1 solidY)))
    ⟨0,2,bottom⟩
  change SpatialMake (rotate (sixCutMask (rotate y 1) .front) 5) at made
  have eq : rotate (rotate (loneColumn6 col) 1) 5 = loneColumn6 col := by
    funext z q
    rcases sixCases q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rwa [secondWindow, eq] at made

/-- Prepend ground pins, shifting the old column up within the four-layer cap. -/
def pinPrefix6 (col : Fin 4 → Role) (count : Nat) (z : Fin 4) : Role :=
  if z.val < count then .P else col ⟨z.val - count, by have := z.isLt; omega⟩

private theorem pin_loneColumn6 (col : Fin 4 → Role) (h : Nat)
    (pos : 0 < h) (room : h < 4) (packed : ∀ z, col z ≠ .empty ↔ z.val < h) :
    pin spatial (loneColumn6 col) = loneColumn6 (pinPrefix6 col 1) := by
  let x := loneColumn6 col
  let y := loneColumn6 (pinPrefix6 col 1)
  let raw := Grid.raw Role.empty x
  have top : ∀ q : Fin 6, x 3 q = .empty := by
    intro q
    have blank : col 3 = .empty := by
      by_cases live : col 3 = .empty
      · exact live
      · have below := (packed 3).mp live
        change 3 < h at below
        omega
    simp [x, loneColumn6, blank]
  have broken : pinBroken sixFour raw = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro g mem
    obtain ⟨p,hp,row⟩ := List.any_eq_true.mp (List.mem_filter.mp mem).2
    have atTop : p.z = 3 := beq_iff_eq.mp row
    have crystal := fusionGroups_sites_crystal raw 4 (List.mem_filter.mp mem).1 hp
    rcases p with ⟨z,q⟩
    change z = 3 at atTop
    subst z
    simp [raw, Grid.raw, top] at crystal
  have floor : col 0 ≠ .empty := (packed 0).mpr pos
  have input : pinInput spatial x = Grid.raw .empty y := by
    funext p
    rcases p with ⟨z,q⟩
    cases z with
    | zero =>
      by_cases middle : q = 1 <;> simp [x, y, loneColumn6, pinInput, Grid.raw, spatial, middle, floor, pinPrefix6]
    | succ z =>
      change (if z < 3 && !((pinBroken sixFour raw).any (·.contains ⟨z,q⟩)) then raw ⟨z,q⟩ else .empty) = _
      rw [broken]
      by_cases fits : z + 1 < 4
      · have below : z < 4 := by omega
        have beforeTop : z < 3 := by omega
        simp [Grid.raw, y, raw, x, fits, below, beforeTop, loneColumn6, pinPrefix6]
      · have past : ¬ z < 3 := by omega
        simp [Grid.raw, fits, past]
  have filled (z : Fin 4) : pinPrefix6 col 1 z ≠ .empty ↔ z.val < h + 1 := by
    by_cases base : z.val < 1
    · simp [pinPrefix6, base, show z.val < h + 1 by omega]
    · simp only [pinPrefix6, base, ite_false]
      rw [packed]
      change z.val - 1 < h ↔ z.val < h + 1
      omega
  change collapse sixFour .empty id (pinInput spatial x) 4 [] = y
  rw [input]
  apply grounded_stable _ (solid_columns_grounded y ?_)
  intro z q raised live
  by_cases middle : q = 1
  · subst q
    change pinPrefix6 col 1 z ≠ .empty at live
    change pinPrefix6 col 1 ⟨z.val - 1, _⟩ ≠ .empty
    have low := (filled z).mp live
    exact (filled _).mpr (by change z.val - 1 < h + 1; omega)
  · exact (live (by simp [y, loneColumn6, middle])).elim

private theorem loneColumn6_make_of_pin_prefix (col : Fin 4 → Role) (h count : Nat)
    (pos : 0 < h) (fits : h + count ≤ 4)
    (core : ∀ z, z.val < h → col z = .N ∨ col z = .C)
    (above : ∀ z, h ≤ z.val → col z = .empty) : SpatialMake (loneColumn6 (pinPrefix6 col count)) := by
  have packed (z : Fin 4) : col z ≠ .empty ↔ z.val < h := by
    constructor
    · intro live
      by_cases inside : z.val < h
      · exact inside
      · exact (live (above z (by omega))).elim
    · intro inside
      rcases core z inside with role | role <;> simp [role]
  induction count with
  | zero =>
    have eq : pinPrefix6 col 0 = col := by funext z; simp [pinPrefix6]
    rw [eq]
    exact loneColumn6_make_of_tight col h pos (by omega) core above
  | succ count ih =>
    have inputMade := ih (by omega)
    have filled (z : Fin 4) : pinPrefix6 col count z ≠ .empty ↔ z.val < h + count := by
      by_cases base : z.val < count
      · simp [pinPrefix6, base, show z.val < h + count by omega]
      · simp only [pinPrefix6, base, ite_false]
        rw [packed]
        change z.val - count < h ↔ z.val < h + count
        omega
    have once := pin_loneColumn6 (pinPrefix6 col count) (h + count) (by omega) (by omega) filled
    have twice : pinPrefix6 (pinPrefix6 col count) 1 = pinPrefix6 col (count + 1) := by
      funext z
      by_cases floor : z.val < 1
      · simp [pinPrefix6, floor, show z.val < count + 1 by omega]
      · by_cases low : z.val < count + 1
        · have below : z.val - 1 < count := by omega
          simp [pinPrefix6, floor, low, below]
        · have above' : ¬ z.val - 1 < count := by omega
          simp [pinPrefix6, floor, low, above', Nat.sub_sub, Nat.add_comm]
    rw [twice] at once
    rw [← once]
    apply MakeWith.unary .pin inputMade
    change NonemptyGrid spatial (pin spatial (loneColumn6 (pinPrefix6 col count)))
    rw [once]
    refine ⟨0,1,?_⟩
    simp [loneColumn6, spatial, pinPrefix6, show (0 : Nat) < count + 1 by omega]

/-- A tight `N/C` core can be raised over a ground-pin prefix and padded with ordinary pillars. -/
theorem withSidePillars6_make_of_pin_prefix (col : Fin 4 → Role) (height count : Nat)
    (positive : 0 < height) (fits : height + count ≤ 4)
    (core : ∀ z, z.val < height → col z = .N ∨ col z = .C)
    (above : ∀ z, height ≤ z.val → col z = .empty) :
    SpatialMake (withSidePillars6 (pinPrefix6 col count)) := by
  let d := loneColumn6 (pinPrefix6 col count)
  let extend (q : Fin 6) : Bool := q == 0 || q == 2
  have made := sixFour_extend_ordinary d 0 (by decide) extend (by
    intro z q side _
    have flank : q = 0 ∨ q = 2 := by simpa [extend, Bool.or_eq_true] using side
    rcases flank with rfl | rfl <;> rfl) (fun z _ _ h => (Nat.not_lt_zero z.val h).elim)
    (loneColumn6_make_of_pin_prefix col height count positive fits core above)
  have eq : withSidePillars6 (pinPrefix6 col count) =
      (fun z q => if extend q && decide (0 ≤ z.val) then .N else d z q) := by
    funext z q
    rcases sixCases q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rwa [eq]

private def leftPillar6 (col : Fin 4 → Role) : Skeleton sixFour := fun z q =>
  if q = 0 then .N else loneColumn6 col z q

private theorem leftPillar6_of_lone (col : Fin 4 → Role)
    (made : SpatialMake (loneColumn6 col)) : SpatialMake (leftPillar6 col) := by
  let extend (q : Fin 6) : Bool := q == 0
  have padded := sixFour_extend_ordinary (loneColumn6 col) 0 (by decide) extend (by
    intro z q side _
    have eq : q = 0 := beq_iff_eq.mp side
    subst q; rfl) (fun z _ _ impossible => (Nat.not_lt_zero z.val impossible).elim) made
  have eq : leftPillar6 col =
      (fun z q => if extend q && decide (0 ≤ z.val) then .N else loneColumn6 col z q) := by
    funext z q
    rcases sixCases q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rwa [eq]

private theorem withSidePillars6_extend_core (col : Fin 4 → Role) (cutoff : Nat) (fits : cutoff ≤ 4)
    (rules : admissible ((List.finRange 4).map col) = true)
    (crystals : ∀ z, col z = .C → z.val < cutoff)
    (made : SpatialMake (leftPillar6 fun z => if z.val < cutoff then col z else .empty)) :
    SpatialMake (withSidePillars6 col) := by
  let t := withSidePillars6 col
  let d := leftPillar6 fun z => if z.val < cutoff then col z else .empty
  let delta := deltaRaw d t
  let raw := Grid.raw Role.empty t
  have pref : ColumnPrefix d t := by
    intro q
    rcases sixCases q with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨4, by decide, fun z => by simp [z.isLt]; rfl, fun z _ => z.isLt⟩
    · exact ⟨cutoff, fits, fun _ => rfl, crystals⟩
    · exact ⟨0, by decide, fun z => by simp; rfl, fun _ h => Role.noConfusion h⟩
    all_goals exact ⟨4, by decide, fun z => by simp [z.isLt]; rfl, fun z _ => z.isLt⟩
  have noCrystal := columnPrefix_delta_crystal_free pref
  have right (z : Nat) (fit : z < 4) : delta ⟨z,2⟩ = .N := by
    change (if Grid.raw Role.empty d ⟨z,2⟩ = .empty then Grid.raw Role.empty t ⟨z,2⟩ else .empty) = .N
    simp only [Grid.raw, show z < sixFour.H from fit, dite_true]
    rfl
  have rightFoot (z : Nat) (fit : z < 4) : z = 0 ∨ raw ⟨z-1,2⟩ ≠ .empty := by
    by_cases atGround : z = 0
    · exact Or.inl atGround
    · have under : z - 1 < 4 := by omega
      exact Or.inr (by simp only [raw, Grid.raw, show z - 1 < sixFour.H from under, dite_true]; exact Role.noConfusion)
  have deltaStop : ∀ g ∈ adhesionGroups delta 4, ∃ p ∈ g, p.z = 0 ∨ raw {p with z := p.z - 1} ≠ .empty := by
    intro g group
    obtain ⟨⟨z,q⟩,mem⟩ := adhesionGroup_has_site delta 4 group
    have occupiedSource := adhesionGroups_occupied delta 4 group mem
    obtain ⟨fit,live⟩ := (occupied_iff _ _ _).mp occupiedSource
    change z < 4 at fit
    have absent (q : Fin 6) (other : q ≠ 1) (nonPillar : q ≠ 2) : delta ⟨z,q⟩ = .empty := by
      rcases sixCases q with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact (other rfl).elim | exact (nonPillar rfl).elim |
          simp only [delta,deltaRaw,Grid.raw,show z < sixFour.H from fit,dite_true]; rfl
    by_cases helper : q = 2
    · subst q; exact ⟨⟨z,2⟩,mem,rightFoot z fit⟩
    have middle : q = 1 := Classical.byContradiction fun neq => live (absent q neq helper)
    subst q
    by_cases needle : delta ⟨z,1⟩ = .P
    · refine ⟨⟨z,1⟩,mem,?_⟩
      by_cases floor : z = 0
      · exact Or.inl floor
      · have same : raw ⟨z,1⟩ = .P := by
          change (if Grid.raw Role.empty d ⟨z,1⟩ = .empty then raw ⟨z,1⟩ else .empty) = .P at needle
          split at needle
          · exact needle
          · cases needle
        have original : (⟨z,1⟩ : Site 6) ∈ occupied raw 4 :=
          (occupied_iff _ _ _).mpr ⟨fit, by rw [same]; decide⟩
        have all : A t := by
          intro q
          rcases sixCases q with rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact rules | exact (show admissible ((List.finRange 4).map fun _ => Role.N) = true by decide) |
              exact (show admissible ((List.finRange 4).map fun _ => Role.empty) = true by decide)
        have pins := ((admissible_iff_column_rules t).mp all).1
        have stop := List.all_eq_true.mp pins _ original
        change (raw ⟨z,1⟩ != .P || z == 0 || raw ⟨z-1,1⟩ != .empty) = true at stop
        exact Or.inr (by simpa [same, floor] using stop)
    · have role : delta ⟨z,1⟩ = .N := by
        cases h : delta ⟨z,1⟩
        · exact (live h).elim
        · rfl
        · exact (noCrystal _ h).elim
        · exact (needle h).elim
      have pillar : (⟨z,2⟩ : Site 6) ∈ occupied delta 4 := (occupied_iff _ _ _).mpr ⟨fit, by rw [right z fit]; decide⟩
      have adjacent : ringAdjacent (2 : Fin 6) 1 = true := by decide
      have edge : connected delta ⟨z,2⟩ ⟨z,1⟩ = true := by simp [connected, right z fit, role, adjacent]
      exact ⟨⟨z,2⟩, adhesionGroups_closed delta 4 group mem (.step pillar edge (.seed occupiedSource (by simp))),rightFoot z fit⟩
  exact stackAppend_preserves_spatialMake made
    ((stackAppend_iff_appendable d t (six_four_closure_K d made)).mpr ⟨pref,noCrystal,deltaStop⟩)

/-! ## Crystal releases for four-layer column cores -/

private def roleWord6 (a b c d : Role) (z : Fin 4) : Role :=
  match z.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

private theorem loneColumn6_make_of_np (col : Fin 4 → Role) (base : col 0 ≠ .empty)
    (valid : ∀ z, col z = .N ∨ col z = .P) : SpatialMake (loneColumn6 col) := by
  have solid : Solid6 (loneColumn6 col) := by
    intro z q _ live
    by_cases q1 : q = 1
    · subst q
      change col ⟨z.val-1,_⟩ ≠ .empty
      rcases valid ⟨z.val-1,by omega⟩ with role | role <;> rw [role] <;> decide
    · exact (live (by simp [loneColumn6, q1])).elim
  apply crystal_free_make_of_grounded (loneColumn6 col) (solid_columns_grounded (loneColumn6 col) solid)
  · intro z q
    by_cases q1 : q = 1
    · subst q
      rcases valid z with role | role <;> simp [loneColumn6, role]
    · simp [loneColumn6, q1]
  · exact ⟨0,1,base⟩

private def pairProfile6 (col next : Fin 4 → Role) : Skeleton sixFour := fun z q =>
  if q = 0 then col z else if q = 1 then next z else .empty

private theorem pairProfile6_make (col next : Fin 4 → Role)
    (madeCol : SpatialMake (loneColumn6 col)) (madeNext : SpatialMake (loneColumn6 next)) :
    SpatialMake (pairProfile6 col next) := by
  let a := loneColumn6 next
  let b := rotate (loneColumn6 col) 5
  have first : ∀ z q, Side.front.keeps q = false → rotate a 5 z q = .empty := by
    intro z q absent
    rcases sixCases q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | contradiction | rfl
  have second : ∀ z q, Side.back.keeps q = false → rotate b 5 z q = .empty := by
    intro z q absent
    rcases sixCases q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | contradiction | rfl
  have made := sixFour_make_merge_at a b 1 madeNext (rotate_spatialMake6 _ _ madeCol) first second
  have eq : rotate (mergeHalves (rotate a 5) (rotate b 5)) 1 = pairProfile6 col next := by
    funext z q
    rcases sixCases q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  exact eq ▸ made

private def gapReleaseSeed6 (main near trigger : Fin 4 → Role) : Skeleton sixFour :=
  mergeHalves (pairProfile6 main near) (rotate (pairProfile6 trigger trigger) 4)

private theorem gapReleaseSeed6_make (main near trigger : Fin 4 → Role)
    (madeMain : SpatialMake (loneColumn6 main)) (madeNear : SpatialMake (loneColumn6 near))
    (madeTrigger : SpatialMake (loneColumn6 trigger)) : SpatialMake (gapReleaseSeed6 main near trigger) := by
  apply sixFour_make_merge_confined _ _ (pairProfile6_make _ _ madeMain madeNear)
    (rotate_spatialMake6 _ 4 (pairProfile6_make _ _ madeTrigger madeTrigger))
  all_goals
    intro z q absent
    rcases sixCases q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | contradiction | rfl

private def releaseCut6 (x : Skeleton sixFour) : Skeleton sixFour :=
  rotate (cut spatial (rotate x 1) .front) 5

private theorem make_rotatedCut6 (x y : Skeleton sixFour) (before after : Nat)
    (made : SpatialMake x) (output : rotate (cut spatial (rotate x before) .front) after = y)
    (live : NonemptyGrid spatial y) : SpatialMake y := by
  subst y
  let inp := rotate x before
  let out := cut spatial inp .front
  obtain ⟨z,q,material⟩ := live
  have outLive : NonemptyGrid spatial out := ⟨z,unturnCol q after,material⟩
  have cutMade : SpatialMake out := .unary (.cut .front) (rotate_spatialMake6 x before made) outLive
  exact rotate_spatialMake6 out after cutMade

private theorem make_cutFront6 (x y : Skeleton sixFour) (made : SpatialMake x)
    (output : cut spatial x .front = y) (live : NonemptyGrid spatial y) : SpatialMake y := by
  subst y
  exact .unary (.cut .front) made live

private def releaseAddPillar6 (x : Skeleton sixFour) : Skeleton sixFour := fun z q =>
  if q = 5 then .N else x z q

private theorem releaseAddPillar6_make (x : Skeleton sixFour) (made : SpatialMake x)
    (absent : ∀ z, x z 5 = .empty) : SpatialMake (releaseAddPillar6 x) := by
  have padded := sixFour_extend_ordinary x 0 (by decide) (fun q => q == 5) (by
    intro z q h _; exact (beq_iff_eq.mp h) ▸ absent z)
    (fun z _ _ h => (Nat.not_lt_zero z.val h).elim) made
  have eq : (fun z q => if (q == (5 : Fin 6)) && decide (0 ≤ z.val) then .N else x z q) = releaseAddPillar6 x := by
    funext z q
    simp [releaseAddPillar6, beq_iff_eq]
  exact eq ▸ padded

private def releaseFinish6 (x : Skeleton sixFour) : Skeleton sixFour :=
  rotate (cut spatial (rotate (releaseAddPillar6 x) 2) .front) 5

private theorem gapReleaseCore6_make (main near trigger target temporary : Fin 4 → Role)
    (madeMain : SpatialMake (loneColumn6 main)) (madeNear : SpatialMake (loneColumn6 near))
    (madeTrigger : SpatialMake (loneColumn6 trigger))
    (floor : near 0 = .N)
    (cut1 : sameGrid6 (releaseCut6 (gapReleaseSeed6 main near trigger))
      (fun z q => if q = 5 then temporary z else pairProfile6 target near z q) = true)
    (cut2 : sameGrid6 (cut spatial (fun z q => if q = 5 then temporary z else pairProfile6 target near z q) .front)
      (pairProfile6 target near) = true)
    (cut3 : sameGrid6 (releaseFinish6 (pairProfile6 target near)) (leftPillar6 target) = true) :
    SpatialMake (leftPillar6 target) := by
  let liveShape : Skeleton sixFour := fun z q => if q = 5 then temporary z else pairProfile6 target near z q
  let pair := pairProfile6 target near
  have nearLive : near 0 ≠ .empty := fun noCell => Role.noConfusion (floor.symm.trans noCell)
  have read1 := (sameGrid6_iff (releaseCut6 (gapReleaseSeed6 main near trigger)) liveShape).mp cut1
  have first := make_rotatedCut6 _ liveShape 1 5
    (gapReleaseSeed6_make main near trigger madeMain madeNear madeTrigger) read1 ⟨0,1,nearLive⟩
  have read2 := (sameGrid6_iff (cut spatial liveShape .front) pair).mp cut2
  have second := make_cutFront6 liveShape pair first read2 ⟨0,1,nearLive⟩
  have third := releaseAddPillar6_make pair second (fun _ => rfl)
  have read3 := (sameGrid6_iff (releaseFinish6 pair) (leftPillar6 target)).mp cut3
  exact make_rotatedCut6 (releaseAddPillar6 pair) (leftPillar6 target) 2 5 third read3
    ⟨0,0,fun noCell => Role.noConfusion noCell⟩

private structure GapRelease6 where
  target : Fin 4 → Role
  tight : Fin 4 → Role
  height : Nat
  pins : Nat
  near : Fin 4 → Role
  trigger : Fin 4 → Role
  residue : Fin 4 → Role

/-- Only the crystal-bearing prefix is listed. The residue is the temporary column after the release cut. -/
private def gapReleases6 : List GapRelease6 :=
  let w := roleWord6
  let e := Role.empty
  let n := Role.N
  let p := Role.P
  let c := Role.C
  let ordinary := w n n n n
  let lowPin := w n p n n
  let highPin := w n n p n
  let groundTrigger := w c n n n
  let secondTrigger := w n c n n
  let gapOne := w n e n n
  let gapTwo := w n n e n
  let groundGap := w e n n n
  let ccNC := w c c n c
  let cNC := w c n c e
  let cNCC := w c n c c
  let ncNC := w n c n c
  [⟨w e e n c, ccNC, 4, 0, ordinary, secondTrigger, gapOne⟩,
   ⟨w e n e c, ccNC, 4, 0, highPin, secondTrigger, gapTwo⟩,
   ⟨w e n n c, w c n n c, 4, 0, ordinary, groundTrigger, groundGap⟩,
   ⟨w e n c e, cNC, 3, 0, ordinary, groundTrigger, groundGap⟩,
   ⟨w e n c c, cNCC, 4, 0, ordinary, groundTrigger, groundGap⟩,
   ⟨w n e e c, ccNC, 4, 0, highPin, w c c n n, w n e e n⟩,
   ⟨w n e n c, ncNC, 4, 0, ordinary, secondTrigger, gapOne⟩,
   ⟨w n e c e, cNC, 3, 0, lowPin, groundTrigger, gapOne⟩,
   ⟨w n e c c, cNCC, 4, 0, lowPin, groundTrigger, gapOne⟩,
   ⟨w n n e c, ncNC, 4, 0, highPin, secondTrigger, gapTwo⟩,
   ⟨w p e n c, cNC, 3, 1, ordinary, secondTrigger, gapOne⟩,
   ⟨w p n e c, cNC, 3, 1, highPin, secondTrigger, gapTwo⟩]

private theorem gapReleases6_make (recipe : GapRelease6) (listed : recipe ∈ gapReleases6) :
    SpatialMake (leftPillar6 recipe.target) := by
  simp only [gapReleases6, List.mem_cons, List.not_mem_nil, or_false] at listed
  refine gapReleaseCore6_make (pinPrefix6 recipe.tight recipe.pins) recipe.near recipe.trigger recipe.target recipe.residue
    (loneColumn6_make_of_pin_prefix recipe.tight recipe.height recipe.pins ?_ ?_ ?_ ?_)
    (loneColumn6_make_of_np recipe.near ?_ ?_)
    (loneColumn6_make_of_tight recipe.trigger 4 ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_
  all_goals
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private def crystalPrefixHeight6 (col : Fin 4 → Role) : Nat :=
  if col 3 = .C then 4 else if col 2 = .C then 3 else if col 1 = .C then 2 else if col 0 = .C then 1 else 0

private def leadingPins6 (col : Fin 4 → Role) : Nat :=
  if col 0 ≠ .P then 0 else if col 1 ≠ .P then 1 else if col 2 ≠ .P then 2 else 3

private def crystalPrefix6 (col : Fin 4 → Role) (z : Fin 4) : Role :=
  if z.val < crystalPrefixHeight6 col then col z else .empty

private def tightCore6 (col : Fin 4 → Role) (z : Fin 4) : Role :=
  if h : z.val + leadingPins6 col < 4 then crystalPrefix6 col ⟨z.val + leadingPins6 col,h⟩ else .empty

private abbrev PackedCore6 (col : Fin 4 → Role) : Prop :=
  let h := crystalPrefixHeight6 col - leadingPins6 col
  0 < h ∧ h + leadingPins6 col ≤ 4 ∧
  (∀ z, z.val < h → tightCore6 col z = .N ∨ tightCore6 col z = .C) ∧
  (∀ z, h ≤ z.val → tightCore6 col z = .empty) ∧
  (∀ z, pinPrefix6 (tightCore6 col) (leadingPins6 col) z = crystalPrefix6 col z)

private abbrev CrystalPrefixCases6 (col : Fin 4 → Role) : Prop :=
  (∀ z, col z ≠ .C) ∨ PackedCore6 col ∨
    (List.finRange 4).map (crystalPrefix6 col) ∈ (gapReleases6.map fun row => (List.finRange 4).map row.target)

private def roleCode6 (i : Fin 4) : Role :=
  roleWord6 .empty .N .P .C i

private theorem roleCode6_surj (r : Role) : ∃ i, roleCode6 i = r := by
  cases r
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨2,rfl⟩

private theorem fourCases6 : ∀ z : Fin 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide +kernel

-- The finite check involves just four roles. All manufacturing and settlement
-- in the open cases goes through the packed-core and release lemmas above.
private theorem crystalPrefixCases6 (col : Fin 4 → Role)
    (rules : admissible ((List.finRange 4).map col) = true) : CrystalPrefixCases6 col := by
  have small : ∀ a b c d : Fin 4,
      let col := roleWord6 (roleCode6 a) (roleCode6 b) (roleCode6 c) (roleCode6 d)
      admissible ((List.finRange 4).map col) = true → CrystalPrefixCases6 col := by decide +kernel
  obtain ⟨a,ha⟩ := roleCode6_surj (col 0)
  obtain ⟨b,hb⟩ := roleCode6_surj (col 1)
  obtain ⟨c,hc⟩ := roleCode6_surj (col 2)
  obtain ⟨d,hd⟩ := roleCode6_surj (col 3)
  have same : roleWord6 (roleCode6 a) (roleCode6 b) (roleCode6 c) (roleCode6 d) = col := by
    funext z
    rcases fourCases6 z with rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  have checked := small a b c d
  dsimp only at checked
  rw [same] at checked
  exact checked rules

/-- Every rule-A column at height four can be made with two full ordinary side pillars. -/
theorem withSidePillars6_make (col : Fin 4 → Role)
    (rules : admissible ((List.finRange 4).map col) = true) : SpatialMake (withSidePillars6 col) := by
  have extendCore (made : SpatialMake (leftPillar6 (crystalPrefix6 col))) : SpatialMake (withSidePillars6 col) := by
    apply withSidePillars6_extend_core col (crystalPrefixHeight6 col) _ rules _ made
    · unfold crystalPrefixHeight6
      split <;> try decide
      split <;> try decide
      split <;> try decide
      split <;> decide
    · intro z hz
      rcases fourCases6 z with rfl | rfl | rfl | rfl <;>
        by_cases h3 : col 3 = .C <;> by_cases h2 : col 2 = .C <;> by_cases h1 : col 1 = .C <;>
        simp [crystalPrefixHeight6, h3, h2, h1, hz] at * <;> omega
  rcases crystalPrefixCases6 col rules with noCrystal | packed | released
  · exact withSidePillars6_make_of_no_crystal col rules noCrystal
  · rcases packed with ⟨positive, fits, core, above, reads⟩
    have same : pinPrefix6 (tightCore6 col) (leadingPins6 col) = crystalPrefix6 col := funext reads
    have made := loneColumn6_make_of_pin_prefix _ _ _ positive fits core above
    rw [same] at made
    exact extendCore (leftPillar6_of_lone _ made)
  · obtain ⟨recipe, listed, reads⟩ := List.mem_map.mp released
    have same : recipe.target = crystalPrefix6 col := by
      funext z
      have eq := congrArg (fun cells : List Role => cells[z.val]?) reads
      rcases fourCases6 z with rfl | rfl | rfl | rfl <;> exact Option.some.inj eq
    exact extendCore (same ▸ gapReleases6_make recipe listed)

/-- A successful peel in either direction gives a manufacturing proof for the half. -/
theorem peelB_sound (x : Skeleton sixFour) (half : StandardHalf6 x)
    (stable : Stable x) (rules : A x) (pass : peelB x = true) : SpatialMake x :=
  peelB_sound_of_side_pillars x half stable rules (fun q _ => withSidePillars6_make _ (rules q)) pass

theorem peelLeftPass_sound (x : Skeleton sixFour) (half : StandardHalf6 x)
    (stable : Stable x) (rules : A x) (pass : peelLeftPass x = true) : SpatialMake x :=
  peelB_sound x half stable rules (Bool.or_eq_true_iff.mpr (Or.inl pass))

theorem peelRightPass_sound (x : Skeleton sixFour) (half : StandardHalf6 x)
    (stable : Stable x) (rules : A x) (pass : peelRightPass x = true) : SpatialMake x :=
  peelB_sound x half stable rules (Bool.or_eq_true_iff.mpr (Or.inr pass))

private theorem admissible_remove_top_ordinary6 (a b c : Role)
    (rules : admissible [a,b,c,.N] = true) : admissible [a,b,c,.empty] = true := by
  have small : ∀ i j k : Fin 4, admissible [roleCode6 i,roleCode6 j,roleCode6 k,.N] = true →
      admissible [roleCode6 i,roleCode6 j,roleCode6 k,.empty] = true := by decide +kernel
  obtain ⟨i,rfl⟩ := roleCode6_surj a
  obtain ⟨j,rfl⟩ := roleCode6_surj b
  obtain ⟨k,rfl⟩ := roleCode6_surj c
  exact small i j k rules

/-- On the first bilateral branch, removing the top ordinary pair leaves a right-peelable prefix. -/
theorem bilateralB_make_of_top_pair (x : Skeleton sixFour) (half : StandardHalf6 x)
    (rules : A x) (shape : bilateralFailure6 x = true) (middle : x 3 1 = .N) (right : x 3 2 = .N) :
    SpatialMake x := by
  let y := removeTopPair6 x
  obtain ⟨m0,m1,m2,_,l0,l1,l3,r0,r1,r2,_⟩ := bilateralFailure6_window x shape
  have left (z : Fin 4) : y z 0 = x z 0 := by simp [y, removeTopPair6]
  have rightRows (z : Fin 4) (low : z.val < 3) : y z 2 = x z 2 := by
    simp [y, removeTopPair6, show z.val ≠ 3 by omega]
  have midOnly (z : Fin 4) (live : y z 1 ≠ .empty) : z = 1 := by
    rcases fourCases6 z with rfl | rfl | rfl | rfl <;> first | rfl |
      exact (live (by simpa [y, removeTopPair6] using m0)).elim |
      exact (live (by simpa [y, removeTopPair6] using m2)).elim | exact (live rfl).elim
  have atMiddle : y 1 1 = .N := m1
  have pRules : A y := by
    intro q
    by_cases mid : q = 1
    · subst q
      change admissible [y 0 1, y 1 1, y 2 1, y 3 1] = true
      rw [show y 0 1 = .empty from m0, atMiddle, show y 2 1 = .empty from m2, show y 3 1 = .empty from rfl]
      decide
    · by_cases edge : q = 2
      · subst q
        have old := rules 2
        change admissible [x 0 2, x 1 2, x 2 2, x 3 2] = true at old
        rw [right] at old
        exact admissible_remove_top_ordinary6 _ _ _ old
      · simpa [y, removeTopPair6, mid, edge] using rules q
  have pHalf : StandardHalf6 y := by
    refine ⟨⟨0,0,l0⟩,?_⟩
    intro z q outside
    have other : ¬(q = 1 ∨ q = 2) := by
      intro small
      rcases small with rfl | rfl <;> contradiction
    simp [y, removeTopPair6, other, half.2 z q outside]
  have pass : peelRightPass y = true := by
    cases test : peelRightPass y
    · obtain ⟨z,hz,_,_,live,_,apart⟩ := peelRightPass_failure_hangs y test
      have eq := midOnly ⟨z,hz⟩ live
      rw [eq, left] at apart
      rcases l1 with h | h <;> simp [h] at apart
    · rfl
  let raw := Grid.raw Role.empty y
  have read (z : Nat) (fit : z < 4) (q : Fin 6) : raw ⟨z,q⟩ = y ⟨z,fit⟩ q := by
    simp [raw, Grid.raw, fit]
  have lower (z : Nat) (fit : z < 4) (pos : 0 < z) (q : Fin 6) (side : q ≠ 1)
      (live : raw ⟨z,q⟩ ≠ .empty) : raw ⟨z - 1,q⟩ ≠ .empty := by
    have under : z - 1 < 4 := by omega
    rw [read z fit] at live
    rw [read (z-1) under]
    rcases sixCases q with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [left] at live ⊢
      rcases fourCases6 ⟨z,fit⟩ with eq | eq | eq | eq
      · have := congrArg Fin.val eq; change z = 0 at this; omega
      · have := congrArg Fin.val eq; change z = 1 at this; subst z; exact l0
      · have := congrArg Fin.val eq; change z = 2 at this; subst z
        rcases l1 with role | role <;> change x 1 0 ≠ .empty <;> simp [role]
      · have := congrArg Fin.val eq; change z = 3 at this; subst z
        have pin := l3.resolve_left live
        have source : Grid.raw Role.empty x ⟨3,0⟩ = .P := by simpa [Grid.raw] using pin
        have there : (⟨3,0⟩ : Site 6) ∈ occupied (Grid.raw .empty x) 4 :=
          (occupied_iff _ _ _).mpr ⟨by decide, by rw [source]; decide⟩
        have valid := List.all_eq_true.mp ((admissible_iff_column_rules x).mp rules).1 _ there
        change (Grid.raw Role.empty x ⟨3,0⟩ != .P || false || Grid.raw Role.empty x ⟨2,0⟩ != .empty) = true at valid
        simpa [source, Grid.raw, pin] using valid
    · exact (side rfl).elim
    · have below : z < 3 := by
        by_cases low : z < 3
        · exact low
        · have eq : z = 3 := by omega
          subst z; exact (live rfl).elim
      rw [rightRows _ (by change z - 1 < 3; omega)]
      have range : z = 1 ∨ z = 2 := by omega
      rcases range with rfl | rfl
      · exact r0
      · change x 1 2 ≠ .empty; rw [r1]; decide
    all_goals exact (live (pHalf.2 _ _ (by decide))).elim
  have grounded : G y := by
    apply grounded_of_walks
    rintro ⟨z,q⟩ mem
    induction z using Nat.strongRecOn generalizing q with
    | ind z ih =>
      obtain ⟨fit, live⟩ := (occupied_iff _ _ _).mp mem
      change z < 4 at fit
      by_cases floor : z = 0
      · exact .seed mem (by simp [floor])
      by_cases mid : q = 1
      · subst q
        have here := midOnly ⟨z,fit⟩ (read z fit 1 ▸ live)
        have eq := congrArg Fin.val here
        change z = 1 at eq
        subst z
        have atLow : raw ⟨1,0⟩ = .N ∨ raw ⟨1,0⟩ = .C := by rw [read, left]; exact l1
        have atMid : raw ⟨1,1⟩ = .N := (read 1 (by decide) 1).trans atMiddle
        have p : (⟨1,0⟩ : Site 6) ∈ occupied raw 4 := (occupied_iff _ _ _).mpr ⟨by decide, by
          rcases atLow with role | role <;> rw [role] <;> decide⟩
        have adjacent : ringAdjacent (1 : Fin 6) 0 = true := by decide
        have edge : supportWalk raw ⟨1,1⟩ ⟨1,0⟩ = true := by
          rcases atLow with role | role <;> simp [supportWalk, connected, atMid, role, adjacent]
        have ground : (⟨0,0⟩ : Site 6) ∈ occupied raw 4 :=
          (occupied_iff _ _ _).mpr ⟨by decide, by rw [read 0 (by decide),left]; exact l0⟩
        exact .step mem edge (.step p (by simp [supportWalk, lowerStep]) (.seed ground rfl))
      · have stop := lower z fit (Nat.pos_of_ne_zero floor) q mid live
        have below : (⟨z-1,q⟩ : Site 6) ∈ occupied raw 4 := (occupied_iff _ _ _).mpr
          ⟨by change z - 1 < 4; omega,stop⟩
        have step : z - 1 + 1 = z := by omega
        exact .step mem (by simp [supportWalk, lowerStep, step]) (ih (z-1) (by omega) q below)
  exact bilateralB_top_pair_make x shape middle right (peelRightPass_sound y pHalf (grounded_stable _ grounded) pRules pass)

/-! ## The two bilateral releases -/

private def threeColumns6 (left middle right : Fin 4 → Role) : Skeleton sixFour := fun z q =>
  if q = 0 then left z else if q = 1 then middle z else if q = 2 then right z else .empty

private def releaseAssembly6 (helper left middle right : Fin 4 → Role) : Skeleton sixFour := fun z q =>
  if q = 0 then left z else if q = 1 then middle z else if q = 2 then right z else
  if q = 5 then helper z else .N

private theorem releaseAssembly6_make (helper left middle right : Fin 4 → Role)
    (floor : helper 0 ≠ .empty) (steady : stableB (threeColumns6 helper left middle) = true)
    (valid : admissibleHalf6 (threeColumns6 helper left middle) = true)
    (peel : peelB (threeColumns6 helper left middle) = true)
    (high : admissible ((List.finRange 4).map right) = true) :
    SpatialMake (releaseAssembly6 helper left middle right) := by
  let prep := threeColumns6 helper left middle
  have half : StandardHalf6 prep := by
    refine ⟨⟨0,0,floor⟩,?_⟩
    intro z q outside
    rcases sixCases q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | contradiction | rfl
  have first := peelB_sound prep half ((sameGrid6_iff _ _).mp steady) ((admissibleHalf6_iff _).mp valid) peel
  have second := withRightPillars6_make_of_center right high (withSidePillars6_make right high)
  let a := rotate prep 5
  let b := rotate (withRightPillars6 right) 2
  have front : ∀ z q, Side.front.keeps q = false → rotate a 1 z q = .empty := by
    intro z q skip
    rcases sixCases q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact Bool.noConfusion skip
  have back : ∀ z q, Side.back.keeps q = false → rotate b 1 z q = .empty := by
    intro z q skip
    rcases sixCases q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact Bool.noConfusion skip
  have eq : rotate (mergeHalves (rotate a 1) (rotate b 1)) 5 = releaseAssembly6 helper left middle right := by
    funext z q
    rcases sixCases q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  exact eq ▸ sixFour_make_merge_at a b 5 (rotate_spatialMake6 prep 5 first)
    (rotate_spatialMake6 _ 2 second) front back

private def topHelper6 : Fin 4 → Role := roleWord6 .N .N .N .C
private def middleProfile6 (top : Role) : Fin 4 → Role := roleWord6 .empty .N .empty top
private def topHelperLow6 (ground low : Role) (keep : Bool) (filled emptyTop : Role) : Fin 4 → Role :=
  roleWord6 ground low (if keep then .N else filled) emptyTop

private abbrev TopReleaseChecks6 (ground low stop : Role) (keep : Bool) : Prop :=
  let prep := threeColumns6 topHelper6 (topHelperLow6 ground low keep .C .C) (middleProfile6 .N)
  let right := roleWord6 .P .P stop .C
  stableB prep = true ∧ admissibleHalf6 prep = true ∧ peelB prep = true ∧
  sameGrid6 (cut spatial (releaseAssembly6 topHelper6 (topHelperLow6 ground low keep .C .C) (middleProfile6 .N) right) .front)
    (threeColumns6 (topHelperLow6 ground low keep .empty .empty) (middleProfile6 .N) right) = true

private theorem topReleaseChecks6 : ∀ g st : Fin 4, ∀ low keep : Fin 2,
    g ≠ 0 → st ≠ 0 → (low = 0 ∨ keep = 1) →
    TopReleaseChecks6 (roleCode6 g) (if low = 0 then .N else .C) (roleCode6 st) (keep == 1) := by
  decide +kernel

private def lowerPairLow6 (ground : Role) : Fin 4 → Role := roleWord6 ground .empty .N .empty
private def lowerPairMid6 : Fin 4 → Role := roleWord6 .empty .empty .N .C
private def lowerPairTarget6 (ground : Role) : Fin 4 → Role := roleWord6 ground .N .empty .empty

private abbrev LowerReleaseChecks6 (ground rightFloor rightTop : Role) : Prop :=
  let prep := threeColumns6 (fun _ => .N) (lowerPairLow6 ground) lowerPairMid6
  let right := roleWord6 rightFloor .P .P rightTop
  stableB prep = true ∧ admissibleHalf6 prep = true ∧ peelB prep = true ∧
  sameGrid6 (cut spatial (releaseAssembly6 (fun _ => .N) (lowerPairLow6 ground) lowerPairMid6 right) .front)
    (threeColumns6 (lowerPairTarget6 ground) (middleProfile6 .C) right) = true

private theorem lowerReleaseChecks6 : ∀ g r : Fin 4, ∀ top : Fin 2,
    g ≠ 0 → r ≠ 0 → LowerReleaseChecks6 (roleCode6 g) (roleCode6 r) (if top = 0 then .N else .C) := by
  decide +kernel

private def keepLowPrefix6 (x : Skeleton sixFour) (h : Nat) : Skeleton sixFour := fun z q =>
  if q = 0 ∧ h ≤ z.val then .empty else x z q

private theorem keepLowPrefix6_extend (x : Skeleton sixFour) (h : Nat) (fits : h ≤ 4)
    (noCrystal : ∀ z : Fin 4, h ≤ z.val → x z 0 ≠ .C)
    (stop : ∀ z : Fin 4, h ≤ z.val → x z 0 ≠ .empty →
      x ⟨z.val - 1, by change _ < 4; omega⟩ 0 ≠ .empty)
    (made : SpatialMake (keepLowPrefix6 x h)) : SpatialMake x := by
  let d := keepLowPrefix6 x h
  let delta := deltaRaw d x
  have columnPrefix : ColumnPrefix d x := by
    intro q
    by_cases low : q = 0
    · subst q
      refine ⟨h,fits,?_,?_⟩
      · intro z
        by_cases above : h ≤ z.val <;> simp [d, keepLowPrefix6, above, Nat.not_lt.mpr, Nat.lt_of_not_ge]
      · intro z cell
        by_cases above : h ≤ z.val
        · exact (noCrystal z above cell).elim
        · exact Nat.lt_of_not_ge above
    · exact ⟨4,by decide,fun z => by simp [d, keepLowPrefix6, low, z.isLt],fun z _ => z.isLt⟩
  have supported : ∀ g ∈ adhesionGroups delta 4, ∃ p ∈ g, p.z = 0 ∨
      Grid.raw .empty x {p with z := p.z - 1} ≠ .empty := by
    intro g group
    obtain ⟨⟨z,q⟩,pIn⟩ := adhesionGroup_has_site delta 4 group
    obtain ⟨fit,live⟩ := (occupied_iff _ _ _).mp (adhesionGroups_occupied delta 4 group pIn)
    change z < 4 at fit
    have source : q = 0 ∧ h ≤ z := by
      by_cases loc : q = 0 ∧ h ≤ z
      · exact loc
      · have eqRead : d ⟨z,fit⟩ q = x ⟨z,fit⟩ q := by simp [d, keepLowPrefix6, loc]
        have emptyDelta : delta ⟨z,q⟩ = .empty := by
          simp only [delta, deltaRaw, Grid.raw, show z < sixFour.H from fit, dite_true, eqRead]
          split <;> simp_all
        exact (live emptyDelta).elim
    obtain ⟨rfl,above⟩ := source
    have material : x ⟨z,fit⟩ 0 ≠ .empty := by
      intro empty
      exact live (by simp [delta, deltaRaw, Grid.raw, fit, empty])
    have fitsBelow : z - 1 < 4 := by omega
    exact ⟨⟨z,0⟩,pIn,Or.inr (by simpa [Grid.raw, fitsBelow] using stop ⟨z,fit⟩ above material)⟩
  exact stackAppend_preserves_spatialMake made ((stackAppend_iff_appendable d x
    (six_four_closure_K _ made)).mpr ⟨columnPrefix,columnPrefix_delta_crystal_free columnPrefix,supported⟩)

private theorem sixFour_pin_stop (x : Skeleton sixFour) (rules : A x) (z : Fin 4) (q : Fin 6)
    (positive : 0 < z.val) (pinCell : x z q = .P) : x ⟨z.val-1,by change _ < 4; omega⟩ q ≠ .empty := by
  let raw := Grid.raw Role.empty x
  have fit : z.val < 4 := z.isLt
  have readPin : raw ⟨z.val,q⟩ = .P := by simpa [raw, Grid.raw, fit] using pinCell
  have part : (⟨z.val,q⟩ : Site 6) ∈ occupied raw 4 := (occupied_iff _ _ _).mpr ⟨fit,by rw [readPin]; decide⟩
  have checked := List.all_eq_true.mp ((admissible_iff_column_rules x).mp rules).1 _ part
  change (raw ⟨z.val,q⟩ != .P || z.val == 0 || raw ⟨z.val-1,q⟩ != .empty) = true at checked
  have below : z.val - 1 < 4 := by omega
  simpa [readPin, show z.val ≠ 0 by omega, raw, Grid.raw, below] using checked

private theorem lowSuffix6_noCrystal (x : Skeleton sixFour) (shape : bilateralFailure6 x = true)
    (noC : x 2 0 ≠ .C) (z : Fin 4) (above : 2 ≤ z.val) : x z 0 ≠ .C := by
  rcases fourCases6 z with rfl | rfl | rfl | rfl
  · contradiction
  · contradiction
  · exact noC
  · rcases bilateralFailure6_left_top x shape with h | h <;> simp [h]

private theorem nonPinIndex6 (cell : Role) (role : cell = .N ∨ cell = .C) :
    ∃ i : Fin 2, (if i = 0 then Role.N else Role.C) = cell := by
  rcases role with rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩

private theorem roleCode6_positive {i : Fin 4} {cell : Role} (read : roleCode6 i = cell)
    (live : cell ≠ .empty) : i ≠ 0 := by
  intro zero
  subst i
  exact live read.symm

private theorem keepLowPrefix6_columns (x : Skeleton sixFour) (half : StandardHalf6 x) (h : Nat)
    (l m r : Fin 4 → Role) (readL : ∀ z, (keepLowPrefix6 x h) z 0 = l z)
    (readM : ∀ z, x z 1 = m z) (readR : ∀ z, x z 2 = r z) :
    keepLowPrefix6 x h = threeColumns6 l m r := by
  funext z q
  rcases sixCases q with rfl | rfl | rfl | rfl | rfl | rfl
  · exact readL z
  · exact readM z
  · exact readR z
  all_goals exact half.2 z _ (by decide)

/-- Removing the ordinary pillar lets the suspended `NN` pair land on the left ground cell. -/
theorem bilateralB_make_of_lower_pair (x : Skeleton sixFour) (half : StandardHalf6 x) (rules : A x)
    (shape : bilateralFailure6 x = true) (midTop : x 3 1 = .C) (leftOne : x 1 0 = .N)
    (leftTwo : x 2 0 ≠ .C) (rightTwo : x 2 2 = .P) : SpatialMake x := by
  obtain ⟨m0,m1,m2,_,l0,_,l3,r0,r1,_,r3⟩ := bilateralFailure6_window x shape
  obtain ⟨g,hg⟩ := roleCode6_surj (x 0 0)
  obtain ⟨r,hr⟩ := roleCode6_surj (x 0 2)
  obtain ⟨t,ht⟩ := nonPinIndex6 (x 3 2) r3
  have checked := lowerReleaseChecks6 g r t (roleCode6_positive hg l0) (roleCode6_positive hr r0)
  rw [hg,hr,ht] at checked
  obtain ⟨stable, valid, pass, result⟩ := checked
  let right := roleWord6 (x 0 2) .P .P (x 3 2)
  have readR (z : Fin 4) : x z 2 = right z := by
    rcases fourCases6 z with rfl | rfl | rfl | rfl
    · rfl
    · exact r1
    · exact rightTwo
    · rfl
  have goodRight : admissible ((List.finRange 4).map right) = true := by
    rw [← funext readR]
    exact rules 2
  let assembled := releaseAssembly6 (fun _ => .N) (lowerPairLow6 (x 0 0)) lowerPairMid6 right
  have start : SpatialMake assembled := releaseAssembly6_make _ _ _ _ (by decide) stable valid pass goodRight
  let core := threeColumns6 (lowerPairTarget6 (x 0 0)) (middleProfile6 .C) right
  have resultEq : cut spatial assembled .front = core := (sameGrid6_iff _ _).mp result
  have madeCore := make_cutFront6 assembled core start resultEq ⟨0,0,l0⟩
  have readL (z : Fin 4) : keepLowPrefix6 x 2 z 0 = lowerPairTarget6 (x 0 0) z := by
    rcases fourCases6 z with rfl | rfl | rfl | rfl
    · rfl
    · exact leftOne
    · rfl
    · rfl
  have readM (z : Fin 4) : x z 1 = middleProfile6 .C z := by
    rcases fourCases6 z with rfl | rfl | rfl | rfl
    · exact m0
    · exact m1
    · exact m2
    · exact midTop
  have eq : keepLowPrefix6 x 2 = core := keepLowPrefix6_columns x half 2 _ _ _ readL readM readR
  apply keepLowPrefix6_extend x 2 (by decide) (lowSuffix6_noCrystal x shape leftTwo) _ (eq.symm ▸ madeCore)
  intro z above live
  rcases fourCases6 z with rfl | rfl | rfl | rfl
  · change 2 ≤ 0 at above; omega
  · change 2 ≤ 1 at above; omega
  · change x 1 0 ≠ .empty
    rw [leftOne]
    decide
  · exact sixFour_pin_stop x rules 3 0 (by decide) (l3.resolve_left live)

private theorem right_floor_pin6 (x : Skeleton sixFour) (rules : A x)
    (rightOne : x 1 2 = .P) (rightTop : x 3 2 = .C) : x 0 2 = .P := by
  have pinPrefix := ((admissible_iff_column_rules x).mp rules).2.1
  have hit := pinPrefix 3 (by decide) 2 (by simpa [Grid.raw] using rightTop)
    1 (by decide) (by simpa [Grid.raw] using rightOne) 0 (by decide)
  simpa [Grid.raw] using hit

/-- A temporary fused top crystal supports the middle top cell until the right column is installed. -/
theorem bilateralB_make_of_top_helper (x : Skeleton sixFour) (half : StandardHalf6 x) (rules : A x)
    (shape : bilateralFailure6 x = true) (midTop : x 3 1 = .N)
    (low : x 2 0 = .N ∨ (x 1 0 = .N ∧ x 2 0 ≠ .C)) : SpatialMake x := by
  obtain ⟨m0,m1,m2,_,l0,l1,l3,_,r1,r2,r3⟩ := bilateralFailure6_window x shape
  rcases r3 with topN | topC
  · exact bilateralB_make_of_top_pair x half rules shape midTop topN
  have floor := right_floor_pin6 x rules r1 topC
  obtain ⟨g,hg⟩ := roleCode6_surj (x 0 0)
  obtain ⟨r,hr⟩ := roleCode6_surj (x 2 2)
  obtain ⟨t,ht⟩ := nonPinIndex6 (x 1 0) l1
  let k : Fin 2 := if x 2 0 = .N then 1 else 0
  let keep : Bool := k == 1
  have kept : keep = true ↔ x 2 0 = .N := by
    by_cases above : x 2 0 = .N <;> simp [keep,k,above]
  have allowed : t = 0 ∨ k = 1 := by
    rcases low with keepN | ⟨lowN,_⟩
    · exact Or.inr (by simp [k,keepN])
    · apply Or.inl
      by_cases index : t = 0
      · exact index
      · simp [index,lowN] at ht
  have checked := topReleaseChecks6 g r t k (roleCode6_positive hg l0) (roleCode6_positive hr r2) allowed
  rw [hg,hr,ht] at checked
  obtain ⟨stable, valid, pass, result⟩ := checked
  let right := roleWord6 .P .P (x 2 2) .C
  have readR (z : Fin 4) : x z 2 = right z := by
    rcases fourCases6 z with rfl | rfl | rfl | rfl
    · exact floor
    · exact r1
    · rfl
    · exact topC
  have goodRight : admissible ((List.finRange 4).map right) = true := by
    rw [← funext readR]
    exact rules 2
  let assembled := releaseAssembly6 topHelper6 (topHelperLow6 (x 0 0) (x 1 0) keep .C .C) (middleProfile6 .N) right
  have start : SpatialMake assembled := releaseAssembly6_make _ _ _ _ (by decide) stable valid pass goodRight
  let l := topHelperLow6 (x 0 0) (x 1 0) keep .empty .empty
  let core := threeColumns6 l (middleProfile6 .N) right
  have resultEq : cut spatial assembled .front = core := (sameGrid6_iff _ _).mp result
  have madeCore := make_cutFront6 assembled core start resultEq ⟨0,0,l0⟩
  let h : Nat := if keep then 3 else 2
  have h2 : 2 ≤ h := by unfold h; split <;> decide
  have h4 : h ≤ 4 := by unfold h; split <;> decide
  have readL (z : Fin 4) : keepLowPrefix6 x h z 0 = l z := by
    rcases fourCases6 z with rfl | rfl | rfl | rfl
    · simp [keepLowPrefix6, show ¬ h ≤ 0 by omega]; rfl
    · simp [keepLowPrefix6, show ¬ h ≤ 1 by omega]; rfl
    · cases status : keep
      · simp [h, status, keepLowPrefix6, l, topHelperLow6, roleWord6]
      · have live := kept.mp status
        simp [h, status, keepLowPrefix6, l, topHelperLow6, roleWord6, live]
    · have small : h ≤ 3 := by unfold h; split <;> decide
      unfold keepLowPrefix6
      rw [ite_eq_left ⟨rfl, (show h ≤ (3 : Fin 4).val from small)⟩]
      rfl
  have readM (z : Fin 4) : x z 1 = middleProfile6 .N z := by
    rcases fourCases6 z with rfl | rfl | rfl | rfl
    · exact m0
    · exact m1
    · exact m2
    · exact midTop
  have eq : keepLowPrefix6 x h = core := keepLowPrefix6_columns x half h _ _ _ readL readM readR
  have noC : x 2 0 ≠ .C := by
    rcases low with ordinary | ⟨_,noC⟩
    · simp [ordinary]
    · exact noC
  apply keepLowPrefix6_extend x h h4 (fun z above => lowSuffix6_noCrystal x shape noC z (by omega)) _
    (eq.symm ▸ madeCore)
  intro z above live
  have atLeast : 2 ≤ z.val := by omega
  rcases fourCases6 z with rfl | rfl | rfl | rfl
  · change 2 ≤ 0 at atLeast; omega
  · change 2 ≤ 1 at atLeast; omega
  · have pinCell : x 2 0 = .P := by
      cases cell : x 2 0
      · exact (live cell).elim
      · have status := kept.mpr cell
        simp [h,status] at above
      · exact (noC cell).elim
      · rfl
    exact sixFour_pin_stop x rules 2 0 (by decide) pinCell
  · exact sixFour_pin_stop x rules 3 0 (by decide) (l3.resolve_left live)

private theorem bilateralB_sound6 (x : Skeleton sixFour) (half : StandardHalf6 x) (rules : A x)
    (shape : bilateralFailure6 x = true) (allowed : bilateralB x = true) : SpatialMake x := by
  have options : (x 3 1 = .N ∧ x 3 2 = .N) ∨
      (x 3 1 = .N ∧ (x 2 0 = .N ∨ (x 1 0 = .N ∧ x 2 0 ≠ .C))) ∨
      (x 3 1 = .C ∧ x 1 0 = .N ∧ x 2 0 ≠ .C ∧ x 2 2 = .P) := by
    simpa [bilateralB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc, or_assoc] using allowed
  rcases options with ⟨m,r⟩ | ⟨m,l⟩ | ⟨m,l,lc,r⟩
  · exact bilateralB_make_of_top_pair x half rules shape m r
  · exact bilateralB_make_of_top_helper x half rules shape m l
  · exact bilateralB_make_of_lower_pair x half rules shape m l lc r

/-- A standard half accepted by the executable scan has a spatial manufacturing proof. -/
theorem six_four_half_sound (x : Skeleton sixFour) (half : StandardHalf6 x)
    (accepted : acceptsHalf6 x = true) : SpatialMake x := by
  obtain ⟨steady,rules,pass | forward | reflected⟩ := (acceptsHalf6_iff x).mp accepted
  · exact peelB_sound x half steady rules pass
  · obtain ⟨shape,allowed⟩ := Bool.and_eq_true_iff.mp forward
    exact bilateralB_sound6 x half rules shape allowed
  · obtain ⟨shape,allowed⟩ := Bool.and_eq_true_iff.mp reflected
    have valid : A (mirror6 x) := (admissibleHalf6_iff _).mp (by
      rw [admissibleHalf6_mirror]
      exact (admissibleHalf6_iff _).mpr rules)
    have made := bilateralB_sound6 (mirror6 x) (standardHalf6_mirror x half) valid shape allowed
    simpa only [mirror6_twice] using spatialMake_mirror6 (mirror6 x) made

/-! ## Necessary conditions and reverse settlement -/

/-- A saturated output column has all four origins at their output heights. -/
theorem sixFour_full_column_origins (raw : Raw 6 Role) (q : Fin 6)
    (full : ∀ z : Fin 4, collapse sixFour .empty id raw 4 [] z q ≠ .empty) :
    ∀ z : Fin 4, (⟨z.val,q⟩,⟨z.val,q⟩) ∈ settlement raw 4 [] := by
  have originAt (z : Fin 4) : ∃ s : Site 6, (⟨z.val,q⟩,s) ∈ settlement raw 4 [] := by
    have here : Grid.raw Role.empty (collapse sixFour .empty id raw 4 []) ⟨z.val,q⟩ ≠ .empty := by
      simpa [Grid.raw, z.isLt] using full z
    exact collapse_has_origin sixFour raw 4 ((occupied_iff _ _ _).mpr ⟨z.isLt,here⟩)
  obtain ⟨s0,p0⟩ := originAt 0
  obtain ⟨s1,p1⟩ := originAt 1
  obtain ⟨s2,p2⟩ := originAt 2
  obtain ⟨s3,p3⟩ := originAt 3
  have order01 : s0.z < s1.z := settlement_reflects_column_order raw 4 [] p0 p1 rfl (by change 0 < 1; decide)
  have order12 : s1.z < s2.z := settlement_reflects_column_order raw 4 [] p1 p2 rfl (by change 1 < 2; decide)
  have order23 : s2.z < s3.z := settlement_reflects_column_order raw 4 [] p2 p3 rfl (by change 2 < 3; decide)
  have cap : s3.z < 4 := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source raw 4 p3)).1
  have self (z : Fin 4) (s : Site 6) (pair : (⟨z.val,q⟩,s) ∈ settlement raw 4 []) (same : s.z = z.val) :
      (⟨z.val,q⟩,⟨z.val,q⟩) ∈ settlement raw 4 [] := by
    have col : q = s.q := settlement_column raw 4 [] pair
    have eq : s = ⟨z.val,q⟩ := by cases s; simp_all
    rwa [eq] at pair
  intro z
  rcases fourCases6 z with rfl | rfl | rfl | rfl
  · exact self 0 s0 p0 (by change s0.z = 0; omega)
  · exact self 1 s1 p1 (by change s1.z = 1; omega)
  · exact self 2 s2 p2 (by change s2.z = 2; omega)
  · exact self 3 s3 p3 (by change s3.z = 3; omega)

/-- A cut with a full output column preserves the input column cell for cell. -/
theorem sixFour_cut_keeps_full_column (x : Skeleton sixFour) (side : Side) (q : Fin 6)
    (full : ∀ z : Fin 4, cut spatial x side z q ≠ .empty) :
    ∀ z : Fin 4, cut spatial x side z q = x z q := by
  let original := Grid.raw Role.empty x
  let masked : Raw 6 Role := fun p => if side.keeps p.q then original p else .empty
  let prepared := removeBroken masked (fusionGroups original 4)
  have eq : cut spatial x side = collapse sixFour .empty id prepared 4 [] :=
    collapse_spatial_prepared sixFour masked 4 (fusionGroups original 4)
  have retained : side.keeps q = true := by
    cases keep : side.keeps q
    · exact (full 0 (cut_spatial_confined x side 0 q keep)).elim
    · rfl
  intro z
  have piece := sixFour_full_column_origins prepared q (by simpa only [← eq] using full) z
  have read := (collapse_read_origin sixFour prepared 4 piece z.isLt).2
  have role : cut spatial x side z q = prepared ⟨z.val,q⟩ := by
    rw [← eq] at read
    simpa [Grid.raw, z.isLt] using read
  rw [role]
  have live : prepared ⟨z.val,q⟩ ≠ .empty := role ▸ full z
  unfold prepared removeBroken at live ⊢
  split
  · rename_i deleted
    exact (live (ite_eq_left deleted)).elim
  · simp [masked, original, retained, Grid.raw, z.isLt]

/-- The reverse implication reduces to excluding the two forbidden forms from manufacture. -/
theorem six_four_half_spatialMake_iff_of_forbidden
    (exclude : ∀ y : Skeleton sixFour, StandardHalf6 y → sixFourForbidden y = true → ¬ SpatialMake y)
    (x : Skeleton sixFour) (half : StandardHalf6 x) : SpatialMake x ↔ acceptsHalf6 x = true := by
  refine ⟨?_,six_four_half_sound x half⟩
  intro made
  have steady := controllable_stable x (six_four_closure_K x made)
  have rules := spatialMake_implies_A x made
  apply (acceptsHalf6_iff x).mpr
  refine ⟨steady,rules,?_⟩
  cases peel : peelB x
  · have allowed (y : Skeleton sixFour) (confined : StandardHalf6 y) (constructed : SpatialMake y)
        (form : bilateralFailure6 y = true) : (bilateralFailure6 y && bilateralB y) = true := by
      have forbidden : sixFourForbidden y ≠ true := fun h => exclude y confined h constructed
      have branch : bilateralB y = true := by
        cases flag : bilateralB y
        · exact (forbidden (by rw [sixFourForbidden_eq_not_bilateralB y form, flag]; rfl)).elim
        · rfl
      exact Bool.and_eq_true_iff.mpr ⟨form,branch⟩
    rcases bilateral_failure_shape x half steady rules peel with direct | reflected
    · exact Or.inr (Or.inl (allowed x half made direct))
    · exact Or.inr (Or.inr (allowed (mirror6 x) (standardHalf6_mirror x half) (spatialMake_mirror6 x made) reflected))
  · exact Or.inl rfl

end TMAM
