import TMAM.SixFourHalf
import TMAM.Solver4

namespace TMAM

/-! ## Bounded tail depth -/

/-- Tail depth budget of a 6q target: the general crystal and column bound, capped at one pin. -/
def tailDepthBound6 (x : Skeleton sixFour) : Nat := min (tailDepthBound x) 1

theorem b6_le_one (x : Skeleton sixFour) : tailDepthBound6 x ≤ 1 := Nat.min_le_right _ _

theorem b6_le_tailDepthBound (x : Skeleton sixFour) : tailDepthBound6 x ≤ tailDepthBound x :=
  Nat.min_le_left _ _

theorem le_tailDepthBound6 {x : Skeleton sixFour} {k : Nat} (budget : k ≤ tailDepthBound x)
    (shallow : k ≤ 1) : k ≤ tailDepthBound6 x :=
  Nat.le_min.mpr ⟨budget, shallow⟩

/-- A target with no remaining pin depth has an empty budget as well. -/
theorem b6_eq_zero_of_budget_zero {x : Skeleton sixFour}
    (zero : tailDepthBound x = 0) : tailDepthBound6 x = 0 := by
  unfold tailDepthBound6
  rw [zero]
  rfl

/-- The target in Theory III's lower-bound example, in the paper's orientation. -/
def witness6q4l : Skeleton sixFour := fun z q =>
  match z.val, q.val with
  | 0, 0 | 0, 3 => .P
  | 1, 0 => .N
  | 2, 0 => .C
  | 2, 1 | 2, 2 | 2, 4 | 2, 5 => .N
  | _, _ => .empty

private def floor6 (columns : Fin 6 → Bool) : Skeleton sixFour :=
  fun z q => if z.val = 0 ∧ columns q = true then .N else .empty

private theorem floor6_make (columns : Fin 6 → Bool) (q : Fin 6) (kept : columns q = true) :
    SpatialMake (floor6 columns) := by
  apply MakeWith.base
  refine ⟨⟨0, q, by simp [floor6, spatial, kept]⟩, ?_⟩
  intro z p
  by_cases here : z.val = 0 ∧ columns p = true
  · exact Or.inr ⟨here.1, by simp [floor6, spatial, here]⟩
  · exact Or.inl (by change (if z.val = 0 ∧ columns p = true then Role.N else .empty) = .empty; rw [ite_eq_right here])

private def towerProfile (short : Bool) (z : Fin 4) : Cell :=
  if short && z.val == 0 then .ordinary .circle .uncolored else .crystal .red

private def tightSource (short : Bool) : Shape sixFour := fun z q =>
  if z.val < (if short then 2 else 4) then
    if q = 0 then towerProfile short z else .ordinary .circle .uncolored
  else .empty

private theorem tightSource_make (short : Bool) : Make (tightSource short) := by
  refine make_tight_column (c := sixFour) (towerProfile short) 0 (if short then 2 else 4) ?_ ?_ ?_
  · cases short <;> decide
  · cases short <;> decide
  · intro z _
    unfold towerProfile
    split <;> decide

private def towerFront (short : Bool) : Skeleton sixFour := cut spatial (erase (tightSource short)) .front
private def towerShifted (short : Bool) : Skeleton sixFour := rotate (towerFront short) 2
private def towerIsolated (short : Bool) : Skeleton sixFour := cut spatial (towerShifted short) .front
private def tower (short : Bool) : Skeleton sixFour := rotate (towerIsolated short) (if short then 4 else 1)

private theorem tower_make (short : Bool) : SpatialMake (tower short) := by
  have front : SpatialMake (towerFront short) :=
    .unary (.cut .front) (make_erase _ (tightSource_make short)) ⟨0,0,by cases short <;> decide +kernel⟩
  have shifted : SpatialMake (towerShifted short) :=
    .unary (.rotate 2) front ⟨0,2,by cases short <;> decide +kernel⟩
  have isolated : SpatialMake (towerIsolated short) :=
    .unary (.cut .front) shifted ⟨0,2,by cases short <;> decide +kernel⟩
  cases short
  · exact .unary (.rotate 1) isolated ⟨0,3,by decide +kernel⟩
  · exact .unary (.rotate 4) isolated ⟨0,0,by decide +kernel⟩

private def witnessLower (short : Bool) : Skeleton sixFour :=
  stack spatial (tower short) (floor6 (· == if short then 3 else 0))

private def witnessFeed (short : Bool) : Fin 6 → Bool :=
  if short then fun q => q == 1 || q == 2 || q == 3 else fun q => q == 4 || q == 5 || q == 0

private def witnessSide (short : Bool) : Skeleton sixFour := stack spatial (witnessLower short) (floor6 (witnessFeed short))

private theorem witnessSide_make (short : Bool) : SpatialMake (witnessSide short) := by
  cases short
  · exact .binary .stack
      (.binary .stack (tower_make false) (floor6_make _ 0 rfl) ⟨0,3,by decide +kernel⟩)
      (floor6_make _ 4 rfl) ⟨0,3,by decide +kernel⟩
  · exact .binary .stack
      (.binary .stack (tower_make true) (floor6_make _ 3 rfl) ⟨0,0,by decide +kernel⟩)
      (floor6_make _ 1 rfl) ⟨0,0,by decide +kernel⟩

private def witnessRoot : Skeleton sixFour := swap spatial (witnessSide true) (witnessSide false) .front

private theorem witnessRoot_make : SpatialMake witnessRoot :=
  .binary (.swap .front) (witnessSide_make true) (witnessSide_make false) ⟨0,0,by decide +kernel⟩

private theorem witness_pin_eq : pin spatial witnessRoot = witness6q4l := by
  funext z q
  exact (show ∀ (r : Fin 4) (s : Fin 6), pin spatial witnessRoot r s = witness6q4l r s by decide +kernel) z q

/-- The paper's target is manufactured by a complementary swap followed by one pin. -/
theorem witness6q4l_make : SpatialMake witness6q4l := by
  rw [← witness_pin_eq]
  exact .unary .pin witnessRoot_make ⟨0,0,by decide +kernel⟩

/-- The explicit witness has a tail with one pin and no trailing stacks. -/
theorem witness6q4l_one_pin : ∃ r, SpatialMake r ∧ TailForm r witness6q4l 1 := by
  refine ⟨witnessRoot,witnessRoot_make,.step (.zero .refl) ?_⟩
  rw [witness_pin_eq]
  exact .refl

/-- A root is stable on both masks of at least one native cut direction. -/
def StableSplit6 (x : Skeleton sixFour) : Prop :=
  ∃ k : Fin 6, Stable (sixCutMask (rotate x k.val) .front) ∧
    Stable (sixCutMask (rotate x k.val) .back)

private def witnessPrefix (keep : Bool) : Skeleton sixFour := fun z q =>
  if z.val = 0 ∧ q = 3 ∧ keep = false then .empty else witness6q4l z q

/-- Each appendable witness prefix retains the four suspended ordinary cells.
The optional ground pin in the other column is its only degree of freedom. -/
private theorem witness6q4l_appendable_prefix {x : Skeleton sixFour} (append : AppendableDelta x witness6q4l) :
    ∃ keep, x = witnessPrefix keep := by
  have ordinaryKept (q : Fin 6) (ord : witness6q4l 2 q = .N) : x 2 q = .N := by
    obtain ⟨cap,_,rows,_⟩ := append.1 q
    rw [rows, ord]
    split
    · rfl
    · rename_i past
      let raw := deltaRaw x witness6q4l
      let p : Site 6 := ⟨2,q⟩
      have original : raw p = .N := by
        have absent : x 2 q = .empty := by rw [rows, ite_eq_right past]
        simp [raw,deltaRaw,p,Grid.raw,absent,ord]
      have occupiedP : p ∈ occupied raw 4 := (occupied_iff _ _ _).mpr ⟨by change 2 < 4; decide, by simp [original]⟩
      obtain ⟨g,hg,pg⟩ := adhesionGroups_cover raw 4 occupiedP
      obtain ⟨u,ug,supported⟩ := append.2.2 g hg
      have line := adhesionGroup_layer_of_no_crystal raw 4 hg (fun v _ => append.2.1 v) u ug p pg
      have z2 : u.z = 2 := line
      have deltaLive := (occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ hg ug) |>.2
      have val : witness6q4l 2 u.q ≠ .empty ∧ witness6q4l 2 u.q ≠ .C := by
        have eq : (⟨2,u.q⟩ : Site 6) = u := by cases u; simp_all
        have live : raw ⟨2,u.q⟩ ≠ .empty := eq.symm ▸ deltaLive
        have noCrystal := append.2.1 ⟨2,u.q⟩
        by_cases miss : x 2 u.q = .empty
        · simpa [raw,deltaRaw,Grid.raw,miss] using And.intro live noCrystal
        · exact (live (by simp [raw,deltaRaw,Grid.raw,miss])).elim
      have ground : witness6q4l 1 u.q = .empty :=
        (show ∀ q : Fin 6, witness6q4l 2 q ≠ .empty → witness6q4l 2 q ≠ .C → witness6q4l 1 q = .empty by
          decide +kernel) _ val.1 val.2
      rcases supported with onFloor | below
      · omega
      · exact (below (by simpa [Grid.raw,z2] using ground)).elim
  have column0 (z : Fin 4) : x z 0 = witness6q4l z 0 := by
    obtain ⟨cap,_,rows,crystal⟩ := append.1 0
    have bound := crystal 2 (by decide)
    change 2 < cap at bound
    rw [rows]
    split
    · rfl
    · rename_i past
      have height : z.val < 4 := z.isLt
      have top : z = 3 := Fin.ext (by omega)
      subst z
      rfl
  have mask (z : Fin 4) (q : Fin 6) : x z q = witness6q4l z q ∨ x z q = .empty := by
    obtain ⟨cap,_,rows,_⟩ := append.1 q
    rw [rows]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have rest (z : Fin 4) (q : Fin 6) (notMain : q ≠ 0) (notPin : z ≠ 0 ∨ q ≠ 3) :
      x z q = witness6q4l z q := by
    have values := (show ∀ (a : Fin 4) (b : Fin 6), b ≠ 0 → (a ≠ 0 ∨ b ≠ 3) →
      witness6q4l a b = .empty ∨ (a = 2 ∧ witness6q4l a b = .N) by decide +kernel) z q notMain notPin
    rcases values with empty | ⟨rfl,normal⟩
    · exact (mask z q).elim id (fun e => e.trans empty.symm)
    · exact (ordinaryKept q normal).trans normal.symm
  refine ⟨x 0 3 == .P, ?_⟩
  funext z q
  by_cases pin : z = 0 ∧ q = 3
  · obtain ⟨rfl,rfl⟩ := pin
    rcases mask 0 3 with same | empty
    · have atPin : witness6q4l 0 3 = .P := by decide
      simp [same,atPin,witnessPrefix]
    · simp [empty,witnessPrefix]
  · have atRow : ¬ (z.val = 0 ∧ q = 3) := fun h => pin ⟨Fin.ext h.1,h.2⟩
    change x z q = (if z.val = 0 ∧ q = 3 ∧ (x 0 3 == .P) = false then .empty else witness6q4l z q)
    rw [ite_eq_right (fun h => atRow ⟨h.1,h.2.1⟩)]
    by_cases atMain : q = 0
    · subst q; exact column0 z
    · exact rest z q atMain (by by_cases hz : z = 0; exact Or.inr (fun hq => pin ⟨hz,hq⟩); exact Or.inl hz)

private def stableSplitTest6 (x : Skeleton sixFour) (k : Fin 6) : Bool :=
  stableB (sixCutMask (rotate x k.val) .front) && stableB (sixCutMask (rotate x k.val) .back)

/-- Neither appendable prefix of the one-pin example has two stable half masks. -/
theorem witness6q4l_no_appendable_stable_split (x : Skeleton sixFour) (append : AppendableDelta x witness6q4l) :
    ¬ StableSplit6 x := by
  obtain ⟨keep,rfl⟩ := witness6q4l_appendable_prefix append
  rintro ⟨k,left,right⟩
  have fails := (show ∀ (b : Bool) (a : Fin 6), stableSplitTest6 (witnessPrefix b) a = false by decide +kernel) keep k
  have passes : stableSplitTest6 (witnessPrefix keep) k = true :=
    Bool.and_eq_true_iff.mpr ⟨(sameGrid6_iff _ _).mpr left,(sameGrid6_iff _ _).mpr right⟩
  rw [passes] at fails
  cases fails

/-- No zero-pin tail from a controllable, stably split root reaches this target. -/
theorem witness6q4l_no_zero_pin : ¬ ∃ r, K r ∧ StableSplit6 r ∧ TailForm r witness6q4l 0 := by
  rintro ⟨r,control,split,tail⟩
  cases tail with
  | zero stacks =>
    exact witness6q4l_no_appendable_stable_split r
      ((stackAppend_iff_appendable r witness6q4l control).mp stacks) split

/-- The witness attains its depth budget among controllable, stably split roots. -/
theorem witness6q4l_minimum_pin :
    (∃ r, SpatialMake r ∧ K r ∧ StableSplit6 r ∧ TailForm r witness6q4l 1) ∧
      ¬ ∃ r, K r ∧ StableSplit6 r ∧ TailForm r witness6q4l 0 := by
  refine ⟨⟨witnessRoot,witnessRoot_make,?_,?_,.step (.zero .refl) ?_⟩,witness6q4l_no_zero_pin⟩
  · change controllable witnessRoot = true
    decide +kernel
  · exact ⟨0, (sameGrid6_iff _ _).mp (by decide +kernel), (sameGrid6_iff _ _).mp (by decide +kernel)⟩
  · rw [witness_pin_eq]
    exact .refl

theorem witness6q4l_depth_budget : tailDepthBound6 witness6q4l = 1 := by decide +kernel

/-! ## 四层几何支撑

四层顶针输出没有地面晶体。第二层的晶体必来自输入的地面晶体，因此同一列的地面格非空，
顶针输出在该列放下一枚地面针；低晶组由这枚触地针组直接支撑。取证依赖 `A` 的列规则，
与 `pinPreds6` 的顶针前驱筛选共用同一前提。 -/

/-- 顶针输出不会出现地面晶体。 -/
theorem pin_ground_crystal_false (x : Skeleton c) (q : Fin c.n) :
    pin spatial x ⟨0, c.heightPositive⟩ q ≠ .C := by
  intro crystal
  have raw : Grid.raw .empty (pin spatial x) ⟨0, q⟩ = .C := by
    simpa [Grid.raw, c.heightPositive] using crystal
  exact Nat.lt_irrefl 0 (pin_crystal_origin x ⟨0, q⟩ c.heightPositive raw).1

/-- 顶针输出第二层的晶体来自输入的地面晶体，故输入地面格为该晶体。 -/
theorem pin_second_row_crystal_origin (x : Skeleton c) (one : 1 < c.H) (q : Fin c.n)
    (crystal : pin spatial x ⟨1, one⟩ q = .C) :
    x ⟨0, c.heightPositive⟩ q = .C := by
  have raw : Grid.raw .empty (pin spatial x) ⟨1, q⟩ = .C := by
    simpa [Grid.raw, one] using crystal
  have under : Grid.raw .empty x ⟨0, q⟩ = .C := by
    have got := (pin_crystal_origin x ⟨1, q⟩ one raw).2
    simpa using got
  simpa [Grid.raw, c.heightPositive] using under

/-- 输入地面格在其顶针输出的同一列一定落成地面针。 -/
theorem pin_ground_pin_of_ground_live (x : Skeleton c) (good : A x) (q : Fin c.n)
    (live : x ⟨0, c.heightPositive⟩ q ≠ .empty) :
    pin spatial x ⟨0, c.heightPositive⟩ q = .P :=
  (pin_ground_pin_iff_of_A x good q).mpr live

/-- 第二层晶体在同一列的地面格是输入晶体，故输出地面格是同列地面针。 -/
theorem pin_second_row_crystal_ground_pin (x : Skeleton c) (good : A x) (one : 1 < c.H)
    (q : Fin c.n) (crystal : pin spatial x ⟨1, one⟩ q = .C) :
    pin spatial x ⟨0, c.heightPositive⟩ q = .P :=
  pin_ground_pin_of_ground_live x good q (by
    rw [pin_second_row_crystal_origin x one q crystal]
    simp)

/-- 第 2 层保留晶体的正下方仍有格，且同列地面是顶针。 -/
theorem pin_third_row_crystal_support (x : Skeleton sixFour) (good : A x) (q : Fin 6)
    (crystal : pin spatial x 2 q = .C) :
    pin spatial x 1 q ≠ .empty ∧ pin spatial x 0 q = .P := by
  let raw := Grid.raw Role.empty x
  let input := pinInput spatial x
  have out : Grid.raw .empty (pin spatial x) ⟨2, q⟩ = .C := crystal
  obtain ⟨_, old, unbroken⟩ := pin_crystal_origin_unbroken x ⟨2, q⟩ (by change 2 < 4; decide) out
  change raw ⟨1, q⟩ = .C at old
  change ∀ f ∈ pinBroken sixFour raw, (⟨1, q⟩ : Site 6) ∉ f at unbroken
  have live : raw ⟨0, q⟩ ≠ .empty := by
    intro vacant
    obtain ⟨t, low, ordinary, _⟩ := (admissible_iff_column_rules x).mp good |>.2.2.1
      1 (by decide) q old (by decide) vacant
    have zero : t = 0 := by omega
    subst t
    change raw ⟨0, q⟩ = .N at ordinary
    rw [vacant] at ordinary
    cases ordinary
  have notBroken : ∀ f ∈ pinBroken sixFour raw, (⟨0, q⟩ : Site 6) ∉ f := by
    intro f hf mem
    have fusion := (List.mem_filter.mp hf).1
    have floor := fusionGroups_sites_crystal raw 4 fusion mem
    have bond : fused raw ⟨1, q⟩ ⟨0, q⟩ = true := by
      simp [fused, connected, old, floor]
    exact unbroken f hf (fusionGroups_closed_at_edge raw 4 fusion mem (by change 1 < 4; decide) bond)
  have keep : (pinBroken sixFour raw).any (·.contains ⟨0, q⟩) = false := by
    cases h : (pinBroken sixFour raw).any (·.contains ⟨0, q⟩)
    · rfl
    · obtain ⟨f, hf, mem⟩ := List.any_eq_true.mp h
      exact False.elim (notBroken f hf (by simpa using mem))
  have input0 : input ⟨0, q⟩ = .P := by
    change (if raw ⟨0, q⟩ != .empty then Role.P else .empty) = .P
    simp [live]
  have input1 : input ⟨1, q⟩ = raw ⟨0, q⟩ := by
    change (if 0 < 4 - 1 && !(pinBroken sixFour raw).any (·.contains ⟨0, q⟩)
      then raw ⟨0, q⟩ else .empty) = _
    rw [keep]
    rfl
  have floorOcc : (⟨0, q⟩ : Site 6) ∈ occupied input 4 :=
    (occupied_iff _ _ _).mpr ⟨by change 0 < 4; decide, by simp [input0]⟩
  obtain ⟨g, hg, mem⟩ := adhesionGroups_cover input 4 floorOcc
  have touches : touchesGround g = true := List.any_eq_true.mpr ⟨_, mem, rfl⟩
  have floorFixed := List.mem_flatten.mpr ⟨g, stationaryGroups_ground _ hg touches, mem⟩
  have aboveOcc : (⟨1, q⟩ : Site 6) ∈ occupied input 4 :=
    (occupied_iff _ _ _).mpr ⟨by change 1 < 4; decide, input1 ▸ live⟩
  obtain ⟨h, fixed, site⟩ := List.mem_flatten.mp (stationary_cell_above input 4 0 q floorFixed aboveOcc)
  have placed := settlement_keeps_fixed input 4 [] fixed site
  have reads := (collapse_read_origin sixFour input 4 placed (by change 1 < 4; decide)).2
  change pin spatial x 1 q = input ⟨1, q⟩ at reads
  refine ⟨?_, pin_ground_pin_of_ground_live x good q live⟩
  rw [reads, input1]
  exact live

/-! ## Executable predecessors

尾巴逆推每步只去掉一次堆叠或一次顶针。堆叠前驱由逐列前缀高度索引，
顶针前驱的上料前态由地面行反像固定，因此两类前驱都不需要枚举整图网格。
顶针的整体逆推完备性依赖半形判据与保晶闭包，本文件不作该断言。 -/

/-- 六象限的前缀高度向量枚举，与 `cutVectors` 相同但覆盖全部六列。 -/
def cutVectors6 (H : Nat) : List (Fin 6 → Nat) :=
  (List.range (H + 1)).flatMap fun a => (List.range (H + 1)).flatMap fun b =>
    (List.range (H + 1)).flatMap fun c => (List.range (H + 1)).flatMap fun d =>
      (List.range (H + 1)).flatMap fun e => (List.range (H + 1)).map fun f =>
        fun q => match q.val with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f

theorem mem_cutVectors6_iff (cut : Fin 6 → Nat) : cut ∈ cutVectors6 H ↔ ∀ q, cut q ≤ H := by
  have columns : ∀ q : Fin 6,
      q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by decide +kernel
  constructor
  · intro mem q
    obtain ⟨a, ha, b, hb, c, hc, d, hd, e, he, f, hf, rfl⟩ :
        ∃ a ∈ List.range (H+1), ∃ b ∈ List.range (H+1), ∃ c ∈ List.range (H+1),
        ∃ d ∈ List.range (H+1), ∃ e ∈ List.range (H+1), ∃ f ∈ List.range (H+1),
          (fun q : Fin 6 => match q.val with
            | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f) = cut := by
      simpa only [cutVectors6, List.mem_flatMap, List.mem_map] using mem
    simp only [List.mem_range] at ha hb hc hd he hf
    rcases columns q with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.le_of_lt_succ ha
    · exact Nat.le_of_lt_succ hb
    · exact Nat.le_of_lt_succ hc
    · exact Nat.le_of_lt_succ hd
    · exact Nat.le_of_lt_succ he
    · exact Nat.le_of_lt_succ hf
  · intro bound
    simp only [cutVectors6, List.mem_flatMap, List.mem_map, List.mem_range]
    refine ⟨cut 0, by have := bound 0; omega, cut 1, by have := bound 1; omega,
      cut 2, by have := bound 2; omega, cut 3, by have := bound 3; omega,
      cut 4, by have := bound 4; omega, cut 5, by have := bound 5; omega, funext ?_⟩
    intro q
    rcases columns q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- 非空、可控且与目标相差可追加无晶差的下料前驱，按逐列前缀高度检索。 -/
def stackPreds6 (T : Skeleton sixFour) : List (Skeleton sixFour) :=
  ((cutVectors6 4).filterMap fun cut =>
    let D := prefixGrid T cut
    if (List.finRange 6).all (fun q => crystalCut T q ≤ cut q) && hasMaterial D &&
        controllable D && additionsSupported D T then some D else none)

theorem mem_stackPreds6_iff (D T : Skeleton sixFour) :
    D ∈ stackPreds6 T ↔ NonemptyGrid spatial D ∧ K D ∧ AppendableDelta D T := by
  constructor
  · intro mem
    obtain ⟨cut, hm, hit⟩ := List.mem_filterMap.mp mem
    have bound := (mem_cutVectors6_iff cut).mp hm
    dsimp only at hit
    split at hit
    · rename_i accepted
      injection hit with eq
      subst D
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq,
        hasMaterial_iff] at accepted
      obtain ⟨⟨⟨keeps, live⟩, controls⟩, supports⟩ := accepted
      have pref := prefixGrid_columnPrefix T cut bound keeps
      exact ⟨live, controls, (additionsSupported_iff pref).mp supports⟩
    · contradiction
  · rintro ⟨live, controls, append⟩
    obtain ⟨cut, bound, keeps, eq⟩ := columnPrefix_exists_cut append.1
    subst D
    apply List.mem_filterMap.mpr
    refine ⟨cut, (mem_cutVectors6_iff cut).mpr bound, ?_⟩
    have retained : (List.finRange 6).all (fun q => crystalCut T q ≤ cut q) = true := by
      simpa [List.all_eq_true] using keeps
    simp [retained, (hasMaterial_iff _).mpr live,
      show controllable (prefixGrid T cut) = true from controls,
      (additionsSupported_iff append.1).mpr append]

private def columnRoles : (n : Nat) → List (Fin n → Role)
  | 0 => [Fin.elim0]
  | n + 1 => [Role.empty, .N, .C, .P].flatMap fun head => (columnRoles n).map (Fin.cases head)

private theorem mem_columnRoles (col : Fin h → Role) : col ∈ columnRoles h := by
  induction h with
  | zero =>
    simp only [columnRoles, List.mem_singleton]
    funext z
    exact Fin.elim0 z
  | succ h ih =>
    apply List.mem_flatMap.mpr
    refine ⟨col 0, by cases col 0 <;> simp, List.mem_map.mpr ⟨fun z => col z.succ, ih _, ?_⟩⟩
    funext z
    refine Fin.cases ?_ (fun k => ?_) z
    · rfl
    · rfl

private def pinColumns6 (P : Skeleton sixFour) (q : Fin 6) : List (Fin 4 → Role) :=
  (columnRoles 4).filter fun col =>
    (P 0 q == .P) == (col 0 != .empty) &&
    admissible ((List.finRange 4).map col) &&
    (List.finRange 4).all fun z =>
      P z q != .C || (0 < z.val && col ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ == .C)

private def pinInputs6 (P : Skeleton sixFour) : List (Skeleton sixFour) :=
  (pinColumns6 P 0).flatMap fun a => (pinColumns6 P 1).flatMap fun b =>
    (pinColumns6 P 2).flatMap fun c => (pinColumns6 P 3).flatMap fun d =>
      (pinColumns6 P 4).flatMap fun e => (pinColumns6 P 5).map fun f =>
        fun z q => match q.val with | 0 => a z | 1 => b z | 2 => c z | 3 => d z | 4 => e z | _ => f z

def pinPreds6 (P : Skeleton sixFour) : List (Skeleton sixFour) :=
  if (List.finRange 6).any (fun q => P 0 q == .C) then [] else
    (pinInputs6 P).filter fun y => controllable y && sameGrid6 (pin spatial y) P

theorem mem_pinPreds6_sound {P y : Skeleton sixFour} (mem : y ∈ pinPreds6 P) :
    K y ∧ pin spatial y = P := by
  unfold pinPreds6 at mem
  split at mem
  · simp at mem
  · obtain ⟨_, check⟩ := List.mem_filter.mp mem
    exact ⟨(Bool.and_eq_true_iff.mp check).1, (sameGrid6_iff _ _).mp (Bool.and_eq_true_iff.mp check).2⟩

theorem mem_pinPreds6_complete {P y : Skeleton sixFour} (good : A y) (controls : K y)
    (eq : pin spatial y = P) : y ∈ pinPreds6 P := by
  subst P
  have noGroundCrystal : (List.finRange 6).any (fun q => pin spatial y 0 q == .C) = false := by
    cases hit : (List.finRange 6).any (fun q => pin spatial y 0 q == .C)
    · rfl
    · obtain ⟨q, _, crystal⟩ := List.any_eq_true.mp hit
      have raw : Grid.raw .empty (pin spatial y) ⟨0,q⟩ = .C := by
        simpa [Grid.raw, sixFour.heightPositive] using crystal
      have impossible := (pin_crystal_origin y ⟨0,q⟩ sixFour.heightPositive raw).1
      exact False.elim ((Nat.lt_irrefl 0) impossible)
  have every (q : Fin 6) : (fun z => y z q) ∈ pinColumns6 (pin spatial y) q := by
    apply List.mem_filter.mpr
    refine ⟨mem_columnRoles _, ?_⟩
    rw [Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨?_, good q⟩, ?_⟩
    · exact beq_iff_eq.mpr (Bool.eq_iff_iff.mpr (by
        simp only [beq_iff_eq, bne_iff_ne]
        exact pin_ground_pin_iff_of_A y good q))
    · apply List.all_eq_true.mpr
      intro z _
      by_cases material : pin spatial y z q = .C
      · have raw : Grid.raw .empty (pin spatial y) ⟨z.val,q⟩ = .C := by simpa [Grid.raw, z.isLt] using material
        obtain ⟨pos, reads⟩ := pin_crystal_origin y ⟨z.val,q⟩ z.isLt raw
        have within := Nat.lt_of_le_of_lt (Nat.sub_le z.val 1) z.isLt
        simp [material, show 0 < z.val from pos, Grid.raw, within] at reads ⊢
        exact reads
      · simp [material]
  simp only [pinPreds6, noGroundCrystal, Bool.false_eq_true, ite_false, List.mem_filter]
  refine ⟨?_, Bool.and_eq_true_iff.mpr ⟨controls, (sameGrid6_iff _ _).mpr rfl⟩⟩
  simp only [pinInputs6, List.mem_flatMap, List.mem_map]
  refine ⟨_, every 0, _, every 1, _, every 2, _, every 3, _, every 4, _, every 5, ?_⟩
  funext z q
  have cols : ∀ q : Fin 6, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by decide +kernel
  rcases cols q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The other half is rotated back to the same front orientation before recognition. -/
private def acceptsSplitHalf6 (x : Skeleton sixFour) : Bool := !hasMaterial x || acceptsHalf6 x

def rootCheck6 (x : Skeleton sixFour) : Bool := hasMaterial x &&
  ((!hasCell x .C && stableB x) || (List.range 3).any fun k =>
    let y := rotate x k
    acceptsSplitHalf6 (sixCutMask y .front) && acceptsSplitHalf6 (rotate (sixCutMask y .back) 3))

private theorem rotateMade6 (x : Skeleton sixFour) (turn : Nat) (made : SpatialMake x) :
    SpatialMake (rotate x turn) := by
  obtain ⟨z,q,hit⟩ := made_nonempty made
  apply MakeWith.unary (.rotate turn) made
  refine ⟨z,turnCol q turn,?_⟩
  change spatial.role (x z (unturnCol (turnCol q turn) turn)) ≠ .empty
  rwa [unturn_turn]

/-- Sound half recognition lets the root test assemble its two halves by a native swap. -/
theorem rootCheck6_sound_of_half
    (halfSound : ∀ x, StandardHalf6 x → acceptsHalf6 x = true → SpatialMake x)
    (x : Skeleton sixFour) (found : rootCheck6 x = true) : SpatialMake x := by
  obtain ⟨nonempty, route⟩ := Bool.and_eq_true_iff.mp found
  have live := (hasMaterial_iff x).mp nonempty
  rcases Bool.or_eq_true_iff.mp route with plain | seam
  · obtain ⟨no,steady⟩ := Bool.and_eq_true_iff.mp plain
    have noCrystal (z q) : x z q ≠ .C := by
      intro crystal
      have yes := (hasCell_iff x .C).mpr ⟨z,q,crystal⟩
      simp [yes] at no
    exact (crystal_free_spatialMake_iff x noCrystal).mpr ⟨(sameGrid6_iff _ _).mp steady,live⟩
  obtain ⟨k,_,ends⟩ := List.any_eq_true.mp seam
  let y := rotate x k
  let a := sixCutMask y .front
  let b := sixCutMask y .back
  let rear := rotate b 3
  have checks : acceptsSplitHalf6 a = true ∧ acceptsSplitHalf6 rear = true := Bool.and_eq_true_iff.mp ends
  have frontMask (z : Fin 4) (q : Fin 6) (side : 3 ≤ q.val) : a z q = .empty := by
    simp [a,sixCutMask,Side.keeps,show ¬ q.val < 3 by omega]
  have backMask (z : Fin 4) (q : Fin 6) (side : q.val < 3) : b z q = .empty := by
    simp [b,sixCutMask,Side.keeps,show ¬ 3 ≤ q.val by omega]
  have rearMask (z : Fin 4) (q : Fin 6) (side : 3 ≤ q.val) : rear z q = .empty := by
    change b z (unturnCol q 3) = .empty
    have flip : ∀ j : Fin 6, 3 ≤ j.val → (unturnCol (c := sixFour) j 3).val < 3 := by decide
    exact backMask _ _ (flip q side)
  have backAgain : rotate rear 3 = b := rotate_cancel b 3
  have assemble : mergeHalves a b = y := by
    funext z q
    by_cases side : q.val < 3
    · simp [a,mergeHalves,sixCutMask,Side.keeps,side]
    · simp [b,mergeHalves,sixCutMask,Side.keeps,side,Nat.le_of_not_lt side]
  have leaf (h : Skeleton sixFour) (mask : ∀ z q, 3 ≤ q.val → h z q = .empty)
      (checked : acceptsSplitHalf6 h = true) : (∀ z q, h z q = .empty) ∨ SpatialMake h := by
    cases known : hasMaterial h
    · left
      intro z q
      apply Classical.byContradiction
      intro nz
      have yes := (hasMaterial_iff h).mpr ⟨z,q,nz⟩
      simp [known] at yes
    · right
      apply halfSound h ⟨(hasMaterial_iff h).mp known,mask⟩
      simpa [acceptsSplitHalf6,known] using checked
  have yLive : NonemptyGrid spatial y := by
    obtain ⟨z,q,hit⟩ := live
    refine ⟨z,turnCol q k,?_⟩
    change spatial.role (x z (unturnCol (turnCol q k) k)) ≠ .empty
    rwa [unturn_turn]
  have yMade : SpatialMake y := by
    rcases leaf a frontMask checks.1 with aEmpty | aMade <;> rcases leaf rear rearMask checks.2 with rearEmpty | rearMade
    · obtain ⟨z,q,hit⟩ := yLive
      have bEmpty (z q) : b z q = .empty := by
        rw [← backAgain]
        exact rearEmpty z _
      rw [← assemble] at hit
      exact (hit (by change mergeHalves a b z q = .empty; simp [mergeHalves,aEmpty,bEmpty])).elim
    · have bMade : SpatialMake b := backAgain ▸ rotateMade6 _ 3 rearMade
      have eq : mergeHalves a b = b := by
        funext z q
        by_cases side : q.val < 3
        · simpa [mergeHalves,Side.keeps,side,aEmpty] using (backMask z q side).symm
        · simp [mergeHalves,Side.keeps,side]
      exact (eq.symm.trans assemble) ▸ bMade
    · have bEmpty (z q) : b z q = .empty := by rw [← backAgain]; exact rearEmpty z _
      have eq : mergeHalves a b = a := by
        funext z q
        by_cases side : q.val < 3
        · simp [mergeHalves,Side.keeps,side]
        · simpa [mergeHalves,Side.keeps,side,bEmpty] using (frontMask z q (Nat.le_of_not_lt side)).symm
      exact (eq.symm.trans assemble) ▸ aMade
    · have bMade : SpatialMake b := backAgain ▸ rotateMade6 _ 3 rearMade
      have ac : cut spatial a .front = a := cut_idempotent_of_confined_K _ _ (six_four_closure_K _ aMade)
        (fun z q eq => frontMask z q (by simpa [Side.keeps] using eq))
      have bc : cut spatial b .back = b := cut_idempotent_of_confined_K _ _ (six_four_closure_K _ bMade)
        (fun z q eq => backMask z q (by simpa [Side.keeps] using eq))
      have joined : swap spatial a b .front = y := by
        change mergeHalves (cut spatial a .front) (cut spatial b .back) = y
        rwa [ac,bc]
      have joinedLive : NonemptyGrid spatial (swap spatial a b .front) := by rwa [joined]
      exact joined ▸ (.binary (.swap .front) aMade bMade joinedLive)
  exact (rotate_cancel x k) ▸ rotateMade6 _ (6 - k % 6) yMade

/-- A successful root check supplies a manufacturing proof. -/
theorem rootCheck6_sound (x : Skeleton sixFour) (found : rootCheck6 x = true) : SpatialMake x :=
  rootCheck6_sound_of_half six_four_half_sound x found

/-- Each recursive edge removes a stack suffix and one pin. Root testing scans the three native seams. -/
private def solveTail6 (x : Skeleton sixFour) : Nat → Bool
  | 0 => (stackPreds6 x).any rootCheck6
  | fuel + 1 => (stackPreds6 x).any fun d => rootCheck6 d || (pinPreds6 d).any fun y => solveTail6 y fuel

/-- Catalogue-free bounded search on six quadrants and four layers. -/
def solveSixFour (x : Skeleton sixFour) : Bool := solveTail6 x (tailDepthBound6 x)

private theorem makeFromPred6 {d x : Skeleton sixFour} (member : d ∈ stackPreds6 x) (made : SpatialMake d) :
    SpatialMake x := by
  have facts := (mem_stackPreds6_iff d x).mp member
  exact stackAppend_preserves_spatialMake made ((stackAppend_iff_appendable d x facts.2.1).mpr facts.2.2)

/-- The search preserves reliability once the root recognizer is proved reliable. -/
theorem solveSixFour_sound_of_root (rootSound : ∀ x, rootCheck6 x = true → SpatialMake x)
    (x : Skeleton sixFour) (found : solveSixFour x = true) : SpatialMake x := by
  have sound (fuel : Nat) (x : Skeleton sixFour) (pass : solveTail6 x fuel = true) : SpatialMake x := by
    induction fuel generalizing x with
    | zero =>
      obtain ⟨d,member,root⟩ := List.any_eq_true.mp pass
      exact makeFromPred6 member (rootSound d root)
    | succ fuel ih =>
      obtain ⟨d,member,search⟩ := List.any_eq_true.mp pass
      apply makeFromPred6 member
      rcases Bool.or_eq_true_iff.mp search with root | edge
      · exact rootSound d root
      obtain ⟨y,previous,branch⟩ := List.any_eq_true.mp edge
      have pinEq := (mem_pinPreds6_sound previous).2
      have live := (mem_stackPreds6_iff d x).mp member |>.1
      rw [← pinEq] at live ⊢
      exact .unary .pin (ih y branch) live
  exact sound _ _ found

private theorem tailMade6 (closure : ∀ x : Skeleton sixFour, SpatialMake x → K x)
    {r x : Skeleton sixFour} {pins : Nat} (made : SpatialMake r) (tail : TailForm r x pins) : SpatialMake x := by
  induction tail with
  | zero chain => exact stackAppend_preserves_spatialMake made chain
  | step _ chain ih =>
    have live := pin_nonempty_of_K _ (closure _ ih) (made_nonempty ih)
    exact stackAppend_preserves_spatialMake (.unary .pin ih live) chain

/-- A bounded certified trace from a recognized root is found by the inverse search.
The closure premise supplies the controllable stack and pin predecessors. -/
theorem solveSixFour_complete_of_tail
    (closure : ∀ x : Skeleton sixFour, SpatialMake x → K x)
    {r x : Skeleton sixFour} {pins : Nat} (made : SpatialMake r) (root : rootCheck6 r = true)
    (tail : TailForm r x pins) (budget : pins ≤ tailDepthBound6 x) : solveSixFour x = true := by
  have complete (fuel : Nat) {x : Skeleton sixFour} {pins : Nat} (tail : TailForm r x pins)
      (bound : pins ≤ fuel) : solveTail6 x fuel = true := by
    induction tail generalizing fuel with
    | zero chain =>
      have controls := closure r made
      have append := (stackAppend_iff_appendable r _ controls).mp chain
      have member := (mem_stackPreds6_iff r _).mpr ⟨made_nonempty made, controls,append⟩
      cases fuel with
      | zero => exact List.any_eq_true.mpr ⟨r,member,root⟩
      | succ fuel => exact List.any_eq_true.mpr ⟨r,member,Bool.or_eq_true_iff.mpr (Or.inl root)⟩
    | @step y pins x before chain ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
        have ym := tailMade6 closure made before
        have yk := closure y ym
        have pl := pin_nonempty_of_K y yk (made_nonempty ym)
        have pk := closure _ (.unary .pin ym pl)
        have append := (stackAppend_iff_appendable _ _ pk).mp chain
        have member := (mem_stackPreds6_iff _ _).mpr ⟨pl,pk,append⟩
        have pred := mem_pinPreds6_complete (spatialMake_implies_A y ym) yk rfl
        exact List.any_eq_true.mpr ⟨_,member,Bool.or_eq_true_iff.mpr (Or.inr
          (List.any_eq_true.mpr ⟨y,pred,ih fuel (by omega)⟩))⟩
  exact complete _ tail budget

/-! ## 制造尾部标准形 -/

/-- 允许的尾部起点及其旋转。 -/
inductive SixFourRoot : Skeleton sixFour → Prop where
  | base : Base spatial x → SixFourRoot x
  | cut : SixFourRoot (cut spatial x side)
  | swap : SixFourRoot (swap spatial x y side)
  | crystallize : SixFourRoot (crystallize spatial color x)
  | rotate : SixFourRoot x → SixFourRoot (rotate x turns)

private theorem sixFour_tail_rotate (closure : ∀ x : Skeleton sixFour, SpatialMake x → K x)
    {r x : Skeleton sixFour} {pins : Nat} (made : SpatialMake r) (tail : TailForm r x pins)
    (turns : Nat) : TailForm (rotate r turns) (rotate x turns) pins := by
  induction tail with
  | zero chain => exact .zero (stackAppend_rotate_of_K (closure r made) chain turns)
  | @step y m x prior chain ih =>
    have before := tailMade6 closure made prior
    have lifted : SpatialMake (pin spatial y) :=
      .unary .pin before (pin_nonempty_of_K y (closure y before) (made_nonempty before))
    have rotated := stackAppend_rotate_of_K (closure _ lifted) chain turns
    rw [rotate_pin] at rotated
    exact .step ih rotated

private theorem appendChain6 {a b d : Skeleton sixFour} (first : StackAppend a b)
    (second : StackAppend b d) : StackAppend a d := by
  induction second with
  | refl => exact first
  | step _ feed live ih => exact .step ih feed live

/-- 在支撑闭包前提下，净旋转可移至起点，连续堆叠可分解为单层追加。 -/
theorem spatialMake_six_four_tailForm_of_closure
    (closure : ∀ x : Skeleton sixFour, SpatialMake x → K x) (x : Skeleton sixFour) :
    SpatialMake x ↔ ∃ r k, SixFourRoot r ∧ SpatialMake r ∧ TailForm r x k := by
  constructor
  · intro made
    induction made with
    | @base x feed => exact ⟨x, 0, .base feed, .base feed, .zero .refl⟩
    | @unary y op before used ih =>
      cases op with
      | paint _ => exact ih
      | crystallize color => exact ⟨_, 0, .crystallize, .unary (.crystallize color) before used, .zero .refl⟩
      | cut side => exact ⟨_, 0, .cut, .unary (.cut side) before used, .zero .refl⟩
      | pin =>
        obtain ⟨r, k, root, start, tail⟩ := ih
        exact ⟨r, k + 1, root, start, .step tail .refl⟩
      | rotate turns =>
        obtain ⟨r, k, root, start, tail⟩ := ih
        have rotatedLive : NonemptyGrid spatial (rotate r turns) := by
          obtain ⟨z, q, live⟩ := made_nonempty start
          refine ⟨z, turnCol q turns, ?_⟩
          change r z (unturnCol (turnCol q turns) turns) ≠ .empty
          rw [unturn_turn]
          exact live
        exact ⟨rotate r turns, k, .rotate root, .unary (.rotate turns) start rotatedLive,
          sixFour_tail_rotate closure start tail turns⟩
    | @binary a b op left right used ihLeft _ =>
      cases op with
      | swap side => exact ⟨_, 0, .swap, .binary (.swap side) left right used, .zero .refl⟩
      | stack =>
        obtain ⟨r, k, root, start, tail⟩ := ihLeft
        have controls := closure a left
        have append := (stackAppend_iff_appendable _ _ controls).mpr (appendableDelta_stack a b controls)
        refine ⟨r, k, root, start, ?_⟩
        cases tail with
        | zero chain => exact .zero (appendChain6 chain append)
        | step prior chain => exact .step prior (appendChain6 chain append)
  · rintro ⟨r, _, _, made, tail⟩
    exact tailMade6 closure made tail

/-- Six-quadrant manufacturing has a root followed by pins and single-layer additions. -/
theorem spatialMake_six_four_tailForm (x : Skeleton sixFour) :
    SpatialMake x ↔ ∃ r k, SixFourRoot r ∧ SpatialMake r ∧ TailForm r x k :=
  spatialMake_six_four_tailForm_of_closure six_four_closure_K x

/-- A ground crystal precludes a positive pin count in any manufacturing tail. -/
theorem sixFour_zero_tail_of_ground_crystal (x : Skeleton sixFour)
    (made : SpatialMake x) (q : Fin sixFour.n) (crystal : x 0 q = .C) :
    ∃ r, SixFourRoot r ∧ SpatialMake r ∧ StackAppend r x := by
  obtain ⟨r, k, root, source, tail⟩ := (spatialMake_six_four_tailForm x).mp made
  have bound := tailForm_pin_le_crystal tail 0 q crystal
  change k ≤ 0 at bound
  have zero : k = 0 := Nat.eq_zero_of_le_zero bound
  subst k
  cases tail with
  | zero chain => exact ⟨r, root, source, chain⟩

/-- A stationary group meeting row 0 or 1 of a rule-A grid can reach ground. -/
theorem stationary_group_low_reaches_ground (x : Skeleton c) (rules : A x)
    {g : Group c.n} (fixed : g ∈ stationaryGroups (adhesionGroups (Grid.raw .empty x) c.H))
    {p : Site c.n} (member : p ∈ g) (low : p.z ≤ 1) :
    Reaches (adhesionGroups (Grid.raw .empty x) c.H) supportEdge touchesGround g := by
  let raw := Grid.raw Role.empty x
  let groups := adhesionGroups raw c.H
  have belongs : g ∈ groups := stationaryGroups_subset groups fixed
  by_cases ground : touchesGround g = true
  · exact .seed belongs ground
  have noGround (a : Site c.n) (ha : a ∈ g) : 0 < a.z := by
    apply Nat.pos_of_ne_zero
    intro zero
    exact ground (List.any_eq_true.mpr ⟨a, ha, by simp [zero]⟩)
  have fromFoot (a b : Site c.n) (ha : a ∈ g)
      (foot : b ∈ occupied raw c.H) (under : b.z = 0)
      (col : a.q = b.q) (above : a.z = b.z + 1) :
      Reaches groups supportEdge touchesGround g := by
    obtain ⟨h, hh, hb⟩ := adhesionGroups_cover raw c.H foot
    have apart : g ≠ h := by
      intro same
      exact (Nat.ne_of_gt (noGround b (same.symm ▸ hb))) under
    exact .step belongs (by
      rw [supportEdge, Bool.and_eq_true_iff]
      exact ⟨bne_iff_ne.mpr apart, List.any_eq_true.mpr ⟨a, ha,
        List.any_eq_true.mpr ⟨b, hb, by simp [col, above]⟩⟩⟩)
      (.seed hh (List.any_eq_true.mpr ⟨b, hb, by simp [under]⟩))
  by_cases tall : ∃ b ∈ g, 1 < b.z
  · obtain ⟨b, hb, high⟩ := tall
    obtain ⟨q, here, _, crystal, _⟩ := adhesionGroup_crosses_level raw c.H 1 belongs member hb low high
    have inside : 1 < c.H := ((occupied_iff raw c.H _).mp (adhesionGroups_occupied raw c.H belongs here)).1
    have lives : raw ⟨0, q⟩ ≠ .empty := by
      intro blank
      obtain ⟨t, below, ordinary, _⟩ := ((admissible_iff_column_rules x).mp rules).2.2.1
        1 inside q crystal (by decide) blank
      have zero : t = 0 := by omega
      subst t
      change raw ⟨0, q⟩ = .N at ordinary
      rw [blank] at ordinary
      cases ordinary
    exact fromFoot ⟨1, q⟩ ⟨0, q⟩ here ((occupied_iff _ _ _).mpr ⟨c.heightPositive, lives⟩) rfl rfl rfl
  · rcases stationaryGroups_supported groups fixed with grounded | ⟨h, hh, _, support⟩
    · exact False.elim (ground grounded)
    · obtain ⟨a, ha, contact⟩ := List.any_eq_true.mp support
      obtain ⟨b, hb, edge⟩ := List.any_eq_true.mp contact
      have eq := Bool.and_eq_true_iff.mp edge
      have one : a.z = 1 := by
        have pos := noGround a ha
        have le : a.z ≤ 1 := Nat.le_of_not_gt (fun h => tall ⟨a, ha, h⟩)
        omega
      have under := beq_iff_eq.mp eq.2
      exact fromFoot a b ha (adhesionGroups_occupied raw c.H (stationaryGroups_subset groups hh) hb)
        (by omega) (beq_iff_eq.mp eq.1) under

/-- An ungrounded stationary group with an incoming and an outgoing ungrounded support
edge must cross the top two rows by a vertical crystal bond. -/
theorem sixFour_support_chain_bridge (x : Skeleton sixFour) (rules : A x)
    {upper g lower : Group 6}
    (fixed : ∀ h ∈ [upper, g, lower], h ∈ stationaryGroups (adhesionGroups (Grid.raw .empty x) 4))
    (miss : ∀ h ∈ [upper, g, lower],
      ¬ Reaches (adhesionGroups (Grid.raw .empty x) 4) supportEdge touchesGround h)
    (incoming : supports upper g = true) (outgoing : supports g lower = true) :
    ∃ q : Fin 6, (⟨2, q⟩ : Site 6) ∈ g ∧ (⟨3, q⟩ : Site 6) ∈ g ∧ x 2 q = .C ∧ x 3 q = .C := by
  let raw := Grid.raw Role.empty x
  let groups := adhesionGroups raw 4
  have height (h : Group 6) (inChain : h ∈ [upper, g, lower]) (p : Site 6) (mem : p ∈ h) :
      2 ≤ p.z ∧ p.z < 4 := by
    refine ⟨?_, ((occupied_iff _ _ _).mp (adhesionGroups_occupied raw 4
      (stationaryGroups_subset groups (fixed h inChain)) mem)).1⟩
    apply Nat.le_of_not_gt
    intro low
    exact miss h inChain (stationary_group_low_reaches_ground x rules (fixed h inChain) mem (by omega))
  obtain ⟨u, hu, uEdge⟩ := List.any_eq_true.mp incoming
  obtain ⟨a, ha, aEdge⟩ := List.any_eq_true.mp uEdge
  obtain ⟨b, hb, bEdge⟩ := List.any_eq_true.mp outgoing
  obtain ⟨l, hl, lEdge⟩ := List.any_eq_true.mp bEdge
  have uBound := height upper (by simp) u hu
  have aBound := height g (by simp) a ha
  have bBound := height g (by simp) b hb
  have lBound := height lower (by simp) l hl
  have uStep := beq_iff_eq.mp (Bool.and_eq_true_iff.mp aEdge).2
  have bStep := beq_iff_eq.mp (Bool.and_eq_true_iff.mp lEdge).2
  exact adhesionGroup_crosses_level raw 4 2 (stationaryGroups_subset groups (fixed g (by simp)))
    ha hb (by omega) (by omega)

private def overhang6 : Skeleton sixFour := fun z q =>
  if q.val = 0 && z.val ≤ 1 || q.val = 1 && z.val = 1 then .N else .empty

/-- 稳定图形的第 1 层可以有悬臂，接地路径经过同层邻格。 -/
theorem sixFour_stable_can_overhang :
    ∃ x : Skeleton sixFour, A x ∧ Stable x ∧ x 1 1 = .N ∧ x 0 1 = .empty := by
  refine ⟨overhang6, (admissibleHalf6_iff _).mp ?_, (sameGrid6_iff _ _).mp ?_, rfl, rfl⟩
  · decide +kernel
  · change stableB overhang6 = true
    decide +kernel

end TMAM
