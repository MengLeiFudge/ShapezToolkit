import TMAM.SixFourStripConstruction

namespace TMAM

@[reducible] def sixFive : Config := ⟨6, 5, by decide, by decide⟩

def Half65 (x : Skeleton sixFive) : Prop :=
  NonemptyGrid spatial x ∧ ∀ z q, 3 ≤ q.val → x z q = .empty

/-- Reflect each half around its middle column. -/
def mirror65 (x : Skeleton sixFive) : Skeleton sixFive := fun z q => x z (mirrorCol6 q)

private theorem reflectCol_twice : ∀ q : Fin 6, mirrorCol6 (mirrorCol6 q) = q := by decide +kernel

private theorem reflectCol_keeps (side : Side) : ∀ q : Fin 6, side.keeps (mirrorCol6 q) = side.keeps q := by
  cases side <;> decide +kernel

private def reflect65 : ColumnRelabel 6 where
  forward := mirrorCol6
  backward := mirrorCol6
  left := reflectCol_twice
  right := reflectCol_twice
  adjacent := by decide +kernel

theorem mirror65_twice (x : Skeleton sixFive) : mirror65 (mirror65 x) = x := by
  funext z q
  exact congrArg (x z) (reflectCol_twice q)

private theorem mirror65_nonempty {x : Skeleton sixFive} (live : NonemptyGrid spatial x) :
    NonemptyGrid spatial (mirror65 x) := by
  obtain ⟨z,q,cell⟩ := live
  refine ⟨z,mirrorCol6 q,?_⟩
  change x z (mirrorCol6 (mirrorCol6 q)) ≠ .empty
  rwa [reflectCol_twice]

theorem half65_mirror {x : Skeleton sixFive} (half : Half65 x) : Half65 (mirror65 x) := by
  refine ⟨mirror65_nonempty half.1,?_⟩
  intro z q outside
  have reflectsOutside : ∀ q : Fin 6, 3 ≤ q.val → 3 ≤ (mirrorCol6 q).val := by decide +kernel
  exact half.2 z _ (reflectsOutside q outside)

theorem A_mirror65 {x : Skeleton sixFive} (rules : A x) : A (mirror65 x) := fun q => rules (mirrorCol6 q)

private theorem reflect65_raw (x : Skeleton sixFive) (p : Site 6) :
    Grid.raw .empty (mirror65 x) (reflect65.site p) = Grid.raw .empty x p := by
  obtain ⟨z,q⟩ := p
  by_cases h : z < 5
  · change (if fit : z < 5 then x ⟨z,fit⟩ (mirrorCol6 (mirrorCol6 q)) else .empty) = _
    rw [reflectCol_twice]
    rfl
  · simp [Grid.raw,ColumnRelabel.site,h]

private theorem reflect65_collapse (a b : Raw 6 Role) (height : Nat)
    (roles : ∀ p, b (reflect65.site p) = a p) :
    mirror65 (collapse sixFive .empty id a height []) = collapse sixFive .empty id b height [] := by
  funext z q
  have placed := collapse_relabel (c := sixFive) reflect65 a b height roles z (mirrorCol6 q)
  change collapse sixFive .empty id b height [] z (mirrorCol6 (mirrorCol6 q)) =
    collapse sixFive .empty id a height [] z (mirrorCol6 q) at placed
  rw [reflectCol_twice] at placed
  exact placed.symm

theorem spatialF_mirror65 (x : Skeleton sixFive) : spatialF (mirror65 x) = mirror65 (spatialF x) :=
  (reflect65_collapse _ _ 5 (reflect65_raw x)).symm

theorem stable_mirror65 {x : Skeleton sixFive} (stable : Stable x) : Stable (mirror65 x) := by
  show spatialF (mirror65 x) = mirror65 x
  rw [spatialF_mirror65,stable]

theorem K_mirror65 {x : Skeleton sixFive} (controls : K x) : K (mirror65 x) := by
  let raw := Grid.raw .empty x
  let out := Grid.raw .empty (mirror65 x)
  let move := reflect65.site
  have read (p : Site 6) : out (move p) = raw p := reflect65_raw x p
  have level (p : Site 6) : (move p).z = p.z := rfl
  have twice (p : Site 6) : move (move p) = p := by
    cases p
    simp only [move,ColumnRelabel.site,reflect65,reflectCol_twice]
  have sameCol (a b : Site 6) : ((move a).q == (move b).q) = (a.q == b.q) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    refine ⟨fun equal => ?_, fun equal => congrArg mirrorCol6 equal⟩
    have h := congrArg mirrorCol6 equal
    change mirrorCol6 (mirrorCol6 a.q) = mirrorCol6 (mirrorCol6 b.q) at h
    simpa only [reflectCol_twice] using h
  have moves (p : Site 6) (live : p ∈ occupied raw 5) : move p ∈ occupied out 5 := by
    obtain ⟨within,material⟩ := (occupied_iff _ _ _).mp live
    exact (occupied_iff _ _ _).mpr ⟨within,read p ▸ material⟩
  have before (p : Site 6) (live : p ∈ occupied out 5) : move p ∈ occupied raw 5 := by
    obtain ⟨within,material⟩ := (occupied_iff _ _ _).mp live
    exact (occupied_iff _ _ _).mpr ⟨within,fun blank => material ((twice p) ▸ (read (move p)).trans blank)⟩
  apply controllable_of_walks
  · apply List.all_eq_true.mpr
    intro p hp
    have pinSupport := List.all_eq_true.mp (Bool.and_eq_true_iff.mp controls).1 _ (before p hp)
    change (out p != .P || p.z == 0 || out {p with z := p.z-1} != .empty) = true
    rw [← twice p,read,level,level]
    have below : ({move (move p) with z := p.z-1} : Site 6) =
        move {move p with z := (move p).z-1} := rfl
    rw [below,read]
    simpa only [level] using pinSupport
  · intro p hp
    have path := controllable_walk_in x controls raw 5 (fun u hu => ⟨hu,rfl⟩) (before p hp)
    rw [← twice p]
    apply reaches_map (occupied raw 5) (occupied out 5) (supportWalk raw) (supportWalk out)
      (supportSeed raw true) (supportSeed out true) move moves _ _ path
    · intro a _ b _ edge
      have adjacent : ringAdjacent (move a).q (move b).q = ringAdjacent a.q b.q := reflect65.adjacent _ _
      simpa only [supportWalk,connected,lowerStep,read,sameCol,adjacent,level] using edge
    · intro a ha seed
      exact .seed (moves a ha) (by simpa only [supportSeed,read,level] using seed)

private theorem reflect65_rotate (x : Skeleton sixFive) (k : Nat) :
    mirror65 (rotate x k) = rotate (mirror65 x) (6 - k % 6) := by
  have reflect : ∀ q t : Fin 6, unturnCol (c := sixFive) (mirrorCol6 q) t.val =
      mirrorCol6 (unturnCol (c := sixFive) q (6-t.val)) := by decide +kernel
  funext z q
  change x z (unturnCol (c := sixFive) (mirrorCol6 q) k) =
    x z (mirrorCol6 (unturnCol (c := sixFive) q (6-k % 6)))
  have same : unturnCol (c := sixFive) (mirrorCol6 q) k = unturnCol (c := sixFive) (mirrorCol6 q) (k % 6) := by
    apply Fin.ext
    simp [unturnCol,sixFive]
  rw [same]
  exact congrArg (x z) (reflect q ⟨k % 6,Nat.mod_lt _ (by decide)⟩)

private theorem reflect65_cut (x : Skeleton sixFive) (side : Side) :
    mirror65 (cut spatial x side) = cut spatial (mirror65 x) side := by
  let a := Grid.raw Role.empty x
  let b := Grid.raw Role.empty (mirror65 x)
  let lower : Raw 6 Role := fun p => if side.keeps p.q then a p else .empty
  let upper : Raw 6 Role := fun p => if side.keeps p.q then b p else .empty
  have masks (p : Site 6) : upper (reflect65.site p) = lower p := by
    change (if side.keeps (mirrorCol6 p.q) then b (reflect65.site p) else .empty) = _
    have read : b (reflect65.site p) = a p := reflect65_raw x p
    rw [reflectCol_keeps,read]
  change mirror65 (collapse _ .empty id lower 5 (fusionGroups a 5)) =
    collapse _ .empty id upper 5 (fusionGroups b 5)
  calc
    _ = mirror65 (collapse sixFive .empty id (removeBroken lower (fusionGroups a 5)) 5 []) :=
      congrArg mirror65 (collapse_spatial_prepared sixFive lower 5 (fusionGroups a 5))
    _ = collapse sixFive .empty id (removeBroken upper (fusionGroups b 5)) 5 [] :=
      reflect65_collapse _ _ 5 (removeBroken_relabel reflect65 a b lower upper 5 (reflect65_raw x) masks)
    _ = _ := (collapse_spatial_prepared sixFive upper 5 (fusionGroups b 5)).symm

private theorem reflect65_swap (x y : Skeleton sixFive) (side : Side) :
    mirror65 (swap spatial x y side) = swap spatial (mirror65 x) (mirror65 y) side := by
  have merge (a b : Skeleton sixFive) : mirror65 (mergeHalves a b) = mergeHalves (mirror65 a) (mirror65 b) := by
    funext z q
    change (if Side.front.keeps (mirrorCol6 q) then a z (mirrorCol6 q) else b z (mirrorCol6 q)) = _
    rw [reflectCol_keeps]
    rfl
  cases side <;> simp only [swap,merge,reflect65_cut]

private theorem reflect65_stack (x y : Skeleton sixFive) :
    mirror65 (stack spatial x y) = stack spatial (mirror65 x) (mirror65 y) := by
  apply reflect65_collapse _ _ (2 * 5 + 1)
  rintro ⟨z,q⟩
  by_cases h : z < 6
  · have shifted : (reflect65.site ⟨z,q⟩).z < 6 := h
    simpa only [stackInput,h,shifted,ite_true] using (show Grid.raw spatial.empty (mirror65 x)
      (reflect65.site ⟨z,q⟩) = Grid.raw spatial.empty x ⟨z,q⟩ from reflect65_raw x ⟨z,q⟩)
  · have shifted : ¬ (reflect65.site ⟨z,q⟩).z < 6 := h
    simp only [stackInput,h,shifted,ite_false]
    exact reflect65_raw y ⟨z-6,q⟩

private theorem reflect65_pin (x : Skeleton sixFive) : mirror65 (pin spatial x) = pin spatial (mirror65 x) := by
  let a := Grid.raw Role.empty x
  let b := Grid.raw Role.empty (mirror65 x)
  have read (p : Site 6) : b (reflect65.site p) = a p := reflect65_raw x p
  have broken (p : Site 6) : (pinBroken sixFive b).any (·.contains (reflect65.site p)) =
      (pinBroken sixFive a).any (·.contains p) :=
    fusion_touches_relabel reflect65 a b 5 (5-1) (reflect65_raw x) p
  apply reflect65_collapse _ _ 5
  rintro ⟨z,q⟩
  cases z with
  | zero =>
    change (if b (reflect65.site ⟨0,q⟩) != .empty then Role.P else .empty) =
      (if a ⟨0,q⟩ != .empty then .P else .empty)
    rw [read]
  | succ z =>
    change (if z < 5-1 && !(pinBroken sixFive b).any (·.contains (reflect65.site ⟨z,q⟩)) then
        b (reflect65.site ⟨z,q⟩) else Role.empty) =
      (if z < 5-1 && !(pinBroken sixFive a).any (·.contains ⟨z,q⟩) then a ⟨z,q⟩ else .empty)
    rw [broken,read]

private theorem reflect65_crystallize (x : Skeleton sixFive) (color : Color) :
    mirror65 (crystallize spatial color x) = crystallize spatial color (mirror65 x) := by
  let a := Grid.raw Role.empty x
  let b := Grid.raw Role.empty (mirror65 x)
  funext z q
  have live (p : Site 6) : reflect65.site p ∈ occupied b 5 ↔ p ∈ occupied a 5 := by
    have read : b (reflect65.site p) = a p := reflect65_raw x p
    rw [occupied_iff,occupied_iff,read]
    rfl
  have same : (occupied a 5).any (fun p => z.val ≤ p.z) = (occupied b 5).any (fun p => z.val ≤ p.z) := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · rintro hit
      obtain ⟨p,hp,high⟩ := List.any_eq_true.mp hit
      exact List.any_eq_true.mpr ⟨_,(live p).mpr hp,high⟩
    · rintro hit
      obtain ⟨⟨h,p⟩,hp,high⟩ := List.any_eq_true.mp hit
      have reflected : reflect65.site ⟨h,mirrorCol6 p⟩ = ⟨h,p⟩ := by
        change (⟨h,mirrorCol6 (mirrorCol6 p)⟩ : Site 6) = ⟨h,p⟩
        rw [reflectCol_twice]
      exact List.any_eq_true.mpr ⟨⟨h,mirrorCol6 p⟩,(live _).mp (reflected.symm ▸ hp),high⟩
  change (if (occupied a 5).any (fun p => z.val ≤ p.z) &&
      (x z (mirrorCol6 q) == .empty || x z (mirrorCol6 q) == .P) then Role.C else x z (mirrorCol6 q)) =
    (if (occupied b 5).any (fun p => z.val ≤ p.z) &&
      (x z (mirrorCol6 q) == .empty || x z (mirrorCol6 q) == .P) then Role.C else x z (mirrorCol6 q))
  rw [same]

theorem spatialMake_mirror65 {x : Skeleton sixFive} (made : SpatialMake x) : SpatialMake (mirror65 x) := by
  induction made with
  | @base x initial => exact .base ⟨mirror65_nonempty initial.1,fun z q => initial.2 z (mirrorCol6 q)⟩
  | @unary x op before live ih =>
    have reflected := mirror65_nonempty live
    cases op with
    | rotate k =>
      change NonemptyGrid spatial (mirror65 (rotate x k)) at reflected
      simp only [Unary.apply]
      rw [reflect65_rotate] at reflected ⊢
      exact MakeWith.unary (x := mirror65 x) (.rotate (6-k%6)) ih reflected
    | cut side =>
      change NonemptyGrid spatial (mirror65 (cut spatial x side)) at reflected
      simp only [Unary.apply]
      rw [reflect65_cut] at reflected ⊢
      exact MakeWith.unary (x := mirror65 x) (.cut side) ih reflected
    | pin =>
      change NonemptyGrid spatial (mirror65 (pin spatial x)) at reflected
      simp only [Unary.apply]
      rw [reflect65_pin] at reflected ⊢
      exact MakeWith.unary (x := mirror65 x) .pin ih reflected
    | crystallize color =>
      change NonemptyGrid spatial (mirror65 (crystallize spatial color x)) at reflected
      simp only [Unary.apply]
      rw [reflect65_crystallize] at reflected ⊢
      exact MakeWith.unary (x := mirror65 x) (.crystallize color) ih reflected
    | paint _ => exact ih
  | @binary x y op left right live first second =>
    have reflected := mirror65_nonempty live
    cases op with
    | stack =>
      change NonemptyGrid spatial (mirror65 (stack spatial x y)) at reflected
      simp only [Binary.apply]
      rw [reflect65_stack] at reflected ⊢
      exact MakeWith.binary (x := mirror65 x) (y := mirror65 y) .stack first second reflected
    | swap side =>
      change NonemptyGrid spatial (mirror65 (swap spatial x y side)) at reflected
      simp only [Binary.apply]
      rw [reflect65_swap] at reflected ⊢
      exact MakeWith.binary (x := mirror65 x) (y := mirror65 y) (.swap side) first second reflected

private def grid65 (rows : List String) : Skeleton sixFive := fun z q =>
  match ((rows[z.val]?.getD "").toList[q.val]?).getD '.' with
  | 'N' => .N
  | 'P' => .P
  | 'C' => .C
  | _ => .empty

/-- The suspended half from Theory IV, §2, in the left-spine orientation. -/
def witnessH3 : Skeleton sixFive := grid65 ["N.....", "......", "CNN...", "C.N...", "CNN..."]

/-- Exchanging two copies of the suspended half in the same orientation. -/
def witnessV3 : Skeleton sixFive := mergeHalves witnessH3 (rotate witnessH3 3)

private theorem grid65_eq {x y : Skeleton sixFive}
    (point : ∀ (z : Fin 5) (q : Fin 6), x z q = y z q) : x = y := by
  funext z q
  exact point z q

private theorem grid65_cut {x y : Skeleton sixFive} (made : SpatialMake x) (side : Side)
    (point : ∀ (z : Fin 5) (q : Fin 6), cut spatial x side z q = y z q)
    (live : hasMaterial y = true) : SpatialMake y := by
  have eq := grid65_eq point
  have sourceLive : NonemptyGrid spatial (cut spatial x side) := eq.symm ▸ (hasMaterial_iff y).mp live
  rw [← eq]
  exact MakeWith.unary (x := x) (.cut side) made sourceLive

private theorem grid65_swap {x y z : Skeleton sixFive} (a : SpatialMake x) (b : SpatialMake y) (side : Side)
    (point : ∀ (i : Fin 5) (q : Fin 6), swap spatial x y side i q = z i q)
    (live : hasMaterial z = true) : SpatialMake z := by
  have eq := grid65_eq point
  have sourceLive : NonemptyGrid spatial (swap spatial x y side) := eq.symm ▸ (hasMaterial_iff z).mp live
  rw [← eq]
  exact MakeWith.binary (x := x) (y := y) (.swap side) a b sourceLive

theorem stable_rotate65 (x : Skeleton sixFive) (k : Nat) (stable : Stable x) : Stable (rotate x k) := by
  have eq := collapse_rotate (Grid.raw .empty x) (Grid.raw .empty (rotate x k)) 5 k (by
    intro p
    simp only [Grid.raw]
    split
    · rename_i inside
      change x ⟨p.z,inside⟩ (unturnCol (turnCol p.q k) k) = _
      rw [unturn_turn]
    · rfl)
  change rotate (spatialF x) k = spatialF (rotate x k) at eq
  rw [stable] at eq
  exact eq.symm

private theorem grid65_rotate {x : Skeleton sixFive} (made : SpatialMake x) (turns : Nat) :
    SpatialMake (rotate x turns) := by
  apply MakeWith.unary (.rotate turns) made
  obtain ⟨z,q,live⟩ := made_nonempty made
  refine ⟨z,turnCol q turns,?_⟩
  change x z (unturnCol (turnCol q turns) turns) ≠ .empty
  rwa [unturn_turn]

private theorem grid65_crystal_free (x : Skeleton sixFive) (free : ∀ (z : Fin 5) (q : Fin 6), x z q ≠ .C)
    (fixed : ∀ (z : Fin 5) (q : Fin 6), spatialF x z q = x z q) (live : hasMaterial x = true) :
    SpatialMake x :=
  (crystal_free_spatialMake_iff x free).mpr ⟨grid65_eq fixed,(hasMaterial_iff x).mp live⟩

private def spineStock := grid65 ["NNNNNC", "NNNNNN", "NNNNNC", "NNNNNC", "NNNNNC"]
private def spineBack := grid65 ["...NNC", "...NNN", "...NNC", "...NNC", "...NNC"]
private def spineSingle := grid65 ["C.....", "N.....", "C.....", "C.....", "C....."]
private def groundStock := grid65 ["NNNNNC"]
private def groundBack := grid65 ["...NNC"]
private def groundSingle := grid65 ["C....."]
private def groundTrigger := grid65 ["CC....", "N.....", "C.....", "C.....", "C....."]
private def spinePillar := grid65 [".....N", ".....P", ".....N", ".....N", ".....N"]
private def spineRelease := grid65 ["CC...N", "N....P", "C....N", "C....N", "C....N"]
private def releasedSpine := grid65 ["....NN", "....P.", "....NC", "....NC", "....NC"]
private def stairH3 := grid65 ["...N..", "...N..", ".NNN..", "..N...", ".NN..."]
private def joinedH3 := grid65 ["N..N.N", "...N.P", "CNNN.N", "C.N..N", "CNN..N"]

private theorem releasedSpine_made : SpatialMake releasedSpine := by
  have dense : SpatialMake spineStock := strip_make_rectangular spineStock 4
    (by decide +kernel) (by decide +kernel)
  have back : SpatialMake spineBack := grid65_cut dense .back (by decide +kernel) (by decide)
  have spine : SpatialMake spineSingle :=
    grid65_cut (grid65_rotate back 1) .front (by decide +kernel) (by decide)
  have denseGround : SpatialMake groundStock := strip_make_rectangular groundStock 0
    (by decide +kernel) (by decide +kernel)
  have backGround : SpatialMake groundBack := grid65_cut denseGround .back (by decide +kernel) (by decide)
  have atGround : SpatialMake groundSingle :=
    grid65_cut (grid65_rotate backGround 1) .front (by decide +kernel) (by decide)
  have trigger : SpatialMake groundTrigger := by
    have shifted : SpatialMake (rotate groundTrigger 5) :=
      grid65_swap (grid65_rotate spine 5) atGround .back (by decide +kernel) (by decide)
    have restored : rotate (rotate groundTrigger 5) 1 = groundTrigger := grid65_eq (by decide +kernel)
    exact restored ▸ grid65_rotate shifted 1
  have pillar : SpatialMake spinePillar := grid65_crystal_free spinePillar
    (by decide +kernel) (by decide +kernel) (by decide)
  have ready : SpatialMake spineRelease := grid65_swap trigger pillar .front (by decide +kernel) (by decide)
  exact grid65_cut (grid65_rotate ready 5) .back (by decide +kernel) (by decide)

/-- The crystal spine and its ordinary/pin release column, ready to join the rest of a half. -/
def spineDonor65 : Skeleton sixFive := rotate releasedSpine 1

theorem spineDonor65_spec : Stable spineDonor65 ∧ SpatialMake spineDonor65 := by
  exact ⟨grounded_stable _ (by unfold G; decide +kernel),grid65_rotate releasedSpine_made 1⟩

private theorem witnessH3_made : SpatialMake witnessH3 := by
  have stair : SpatialMake stairH3 := grid65_crystal_free stairH3
    (by decide +kernel) (by decide +kernel) (by decide)
  have joined : SpatialMake (rotate joinedH3 5) := grid65_swap releasedSpine_made (grid65_rotate stair 5) .back
    (by decide +kernel) (by decide)
  have restored : rotate (rotate joinedH3 5) 1 = joinedH3 := grid65_eq (by decide +kernel)
  exact grid65_cut (restored ▸ grid65_rotate joined 1) .front (by decide +kernel) (by decide)

theorem witnessH3_spec : Half65 witnessH3 ∧ A witnessH3 ∧ Stable witnessH3 ∧ ¬ K witnessH3 ∧ SpatialMake witnessH3 := by
  refine ⟨⟨(hasMaterial_iff _).mp (by decide),?_⟩,?_,grid65_eq (by decide +kernel),?_,witnessH3_made⟩
  · decide +kernel
  · unfold A
    decide +kernel
  · unfold K
    decide +kernel

theorem witnessV3_spec : SpatialMake witnessV3 ∧ ¬ Stable witnessV3 ∧ ¬ K witnessV3 := by
  have made : SpatialMake witnessV3 := strip_make_merge_stable witnessH3 (rotate witnessH3 3) witnessH3_made
    (grid65_rotate witnessH3_made 3) witnessH3_spec.2.2.1
    (stable_rotate65 witnessH3 3 witnessH3_spec.2.2.1) (by decide +kernel) (by decide +kernel)
  have shifts : spatialF witnessV3 2 0 ≠ witnessV3 2 0 := by decide +kernel
  have unstable : ¬ Stable witnessV3 := fun h => shifts (congrFun (congrFun h 2) 0)
  exact ⟨made,unstable,fun k => unstable (controllable_stable witnessV3 k)⟩


end TMAM
