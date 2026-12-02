import TMAM.ColorLift
import TMAM.RuleA
import TMAM.FourClosure
import TMAM.StackInverse

namespace TMAM

@[local simp] private theorem fin4_three : (3 : Fin 4).val = 3 := rfl

private def columnRole (col : Fin H → Role) (z : Nat) : Role :=
  if h : z < H then col ⟨z, h⟩ else .empty

/-- The bottom resources D and the gap end conditions E of proof 02-11. -/
def supportedColumn (col : Fin H → Role) : Bool :=
  let atRow := columnRole col
  let crystal := fun z => atRow z == .C
  match (List.range H).find? crystal with
  | none => true
  | some bottom =>
    atRow 0 == .P || ((List.range bottom).filter (fun z => atRow z == .empty)).length ≥ 2 ||
      (List.range H).all fun z =>
        if 0 < z && crystal z && atRow (z - 1) == .empty then
          let previous := ((List.range z).reverse).find? crystal
          (z + 3 ≤ H && crystal (z + 1) && crystal (z + 2)) ||
            (previous.isNone && atRow 0 != .empty) ||
            (List.range (z - 1)).any fun r =>
              previous.all (· < r) && atRow r != .empty && atRow (r + 1) != .empty
        else true

/-- A profile in just one quadrant. -/
def columnGrid (positive : 0 < H) (col : Fin H → Role) (q : Fin 4) :
    Skeleton ⟨4, H, by decide, positive⟩ := fun z p => if p = q then col z else .empty

/-- Place the target in q0 and its helper in an adjacent quadrant. -/
def withHelper (positive : 0 < H) (col helper : Fin H → Role) (near : Fin 4) :
    Skeleton ⟨4, H, by decide, positive⟩ := fun z q =>
  if q = 0 then col z else if q = near then helper z else .empty

def withPillar (positive : 0 < H) (col : Fin H → Role) (near : Fin 4) :
    Skeleton ⟨4, H, by decide, positive⟩ := withHelper positive col (fun _ => .N) near

private def columnHalf (x : Skeleton c) (side : Side) : Skeleton c :=
  fun z q => if side.keeps q then x z q else .empty

private theorem cut_eq_settle_half (x : Skeleton c) (side : Side)
    (edge : ∀ a b, fused (Grid.raw .empty x) a b = true → side.keeps a.q = side.keeps b.q) :
    cut spatial x side = spatialF (columnHalf x side) := by
  let raw := Grid.raw Role.empty x
  let kept : Raw c.n Role := fun p => if side.keeps p.q then raw p else .empty
  let domain := (sites c.n c.H).filter fun p => raw p == .C
  have same {a b : Site c.n} (path : ConnectedIn domain (fused raw) a b) :
      side.keeps a.q = side.keeps b.q := by
    induction path with
    | seed _ ends => rw [of_decide_eq_true ends]
    | step _ link _ ih => exact (edge _ _ link).trans ih
  have intact : ∀ g ∈ fusionGroups raw c.H,
      (∀ p ∈ g, side.keeps p.q = true) ∨ (∀ p ∈ g, side.keeps p.q = false) := by
    intro g belongs
    obtain ⟨s, _, rfl⟩ := components_seed domain (fused raw) belongs
    cases hs : side.keeps s.q with
    | true => exact Or.inl fun p hp => (same ((reach_iff _ _ _ _).mp hp)).trans hs
    | false => exact Or.inr fun p hp => (same ((reach_iff _ _ _ _).mp hp)).trans hs
  have maskRaw : kept = Grid.raw .empty (columnHalf x side) := by
    funext p
    by_cases bound : p.z < c.H <;> simp [kept, raw, Grid.raw, columnHalf, bound]
  have remove := collapse_mask_of_separate_fusion c .empty id raw (fun p => side.keeps p.q) rfl intact
  change collapse c .empty id kept c.H (fusionGroups raw c.H) = _
  rw [show collapse c .empty id kept c.H (fusionGroups raw c.H) = collapse c .empty id kept c.H from remove, maskRaw]
  rfl

private theorem cut_of_stable_half (x : Skeleton c) (side : Side)
    (edge : ∀ a b, fused (Grid.raw .empty x) a b = true → side.keeps a.q = side.keeps b.q)
    (stable : Stable (columnHalf x side)) : cut spatial x side = columnHalf x side :=
  (cut_eq_settle_half x side edge).trans stable

private theorem cut_confined_column (x : Skeleton c) (side : Side) (stable : Stable x)
    (inside : ∀ z q, side.keeps q = false → x z q = .empty) : cut spatial x side = x := by
  have mask : columnHalf x side = x := by
    funext z q
    cases kept : side.keeps q <;> simp [columnHalf, kept, inside]
  rw [cut_eq_settle_half x side, mask]
  · exact stable
  · intro p q edge
    have material (s : Site c.n) (crystal : Grid.raw .empty x s = .C) : side.keeps s.q = true := by
      by_cases z : s.z < c.H
      · cases kept : side.keeps s.q
        · simp [Grid.raw, z, inside _ _ kept] at crystal
        · rfl
      · simp [Grid.raw, z] at crystal
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp edge).1
    exact (material p (beq_iff_eq.mp a)).trans (material q (beq_iff_eq.mp b)).symm

private theorem half_solid (x : Skeleton c) (side : Side)
    (solid : ∀ z q, 0 < z.val → x z q ≠ .empty →
      x ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ q ≠ .empty) :
    Stable (columnHalf x side) := by
  apply grounded_stable
  apply solid_columns_grounded
  intro z q above live
  cases kept : side.keeps q with
  | false => simp [columnHalf, kept] at live
  | true => simpa [columnHalf, kept] using solid z q above (by simpa [columnHalf, kept] using live)

private theorem column_rotate_made (x : Skeleton c) (made : SpatialMake x) (k : Nat) :
    SpatialMake (rotate x k) := by
  obtain ⟨z, q, live⟩ := made_nonempty made
  refine .unary (.rotate k) made ⟨z, turnCol q k, ?_⟩
  change x z (unturnCol (turnCol q k) k) ≠ .empty
  rwa [unturn_turn]

private theorem columnGrounded {positive : 0 < H} (col : Fin H → Role) (q : Fin 4)
    (solid : ∀ z, 0 < z.val → col z ≠ .empty →
      col ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ ≠ .empty) :
    G (columnGrid positive col q) := by
  apply solid_columns_grounded
  intro z p above live
  by_cases same : p = q
  · simpa [columnGrid, same] using solid z above (by simpa [columnGrid, same] using live)
  · simp [columnGrid, same] at live

/-- Any nonempty ground-based N/P column is manufacturable at its original coordinates. -/
theorem np_pillar_spatialMake {positive : 0 < H} (col : Fin H → Role) (q : Fin 4)
    (noCrystal : ∀ z, col z ≠ .C) (nonempty : ∃ z, col z ≠ .empty)
    (solid : ∀ z, 0 < z.val → col z ≠ .empty →
      col ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ ≠ .empty) :
    SpatialMake (columnGrid positive col q) := by
  apply (crystal_free_spatialMake_iff _ ?_).mpr
  · obtain ⟨z, live⟩ := nonempty
    exact ⟨grounded_stable _ (columnGrounded col q solid), ⟨z, q, by simpa [columnGrid, spatial] using live⟩⟩
  · intro z p
    by_cases same : p = q <;> simp [columnGrid, same, noCrystal]

private def roleLabel : Role → Cell
  | .empty => .empty
  | .N => .ordinary .rectangle .uncolored
  | .C => .crystal .uncolored
  | .P => .pin

private theorem roleLabel_role (r : Role) : (roleLabel r).role = r := by cases r <;> rfl

private theorem crystalInColumn_seam {x : Skeleton c} (q : Fin c.n) (side : Side)
    (isolated : ∀ (z : Fin c.H) p, x z p = .C → p = q) :
    ∀ a b, fused (Grid.raw .empty x) a b = true → side.keeps a.q = side.keeps b.q := by
  have locate (p : Site c.n) (crystal : Grid.raw .empty x p = .C) : p.q = q := by
    by_cases bound : p.z < c.H
    · exact isolated ⟨p.z, bound⟩ p.q (by simpa [Grid.raw, bound] using crystal)
    · simp [Grid.raw, bound] at crystal
  intro a b edge
  obtain ⟨roles, _⟩ := Bool.and_eq_true_iff.mp edge
  obtain ⟨first, second⟩ := Bool.and_eq_true_iff.mp roles
  rw [locate a (beq_iff_eq.mp first), locate b (beq_iff_eq.mp second)]

/-- The tight-column construction fills an ordinary frame and then removes it with two cuts. -/
theorem tight_column_spatialMake {positive : 0 < H} (col : Fin H → Role) (height : Nat)
    (nonempty : 0 < height) (fits : height ≤ H)
    (solid : ∀ z, z.val < height → col z = .N ∨ col z = .C)
    (top : ∀ z, height ≤ z.val → col z = .empty) : SpatialMake (columnGrid positive col 0) := by
  let c : Config := ⟨4, H, by decide, positive⟩
  let frame : Skeleton c := fun z q => if z.val < height then if q = 0 then col z else .N else .empty
  have frameMade : SpatialMake frame := by
    have made := make_tight_column (c := c) (fun z => roleLabel (col z)) 0 height nonempty fits (by
      intro z inside
      simpa [roleLabel_role] using solid z inside)
    let labeledFrame : Shape c := fun z q =>
      if z.val < height then if q = 0 then roleLabel (col z) else .ordinary .circle .uncolored else .empty
    have output := make_erase labeledFrame made
    have same : erase labeledFrame = frame := by
      funext z q
      by_cases below : z.val < height <;> by_cases main : q = (0 : Fin 4) <;>
        simp [labeledFrame, frame, erase, below, main, roleLabel_role] <;> rfl
    exact same ▸ output
  have frameSolid (z : Fin H) (q : Fin 4) (above : 0 < z.val) (live : frame z q ≠ .empty) :
      frame ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ q ≠ .empty := by
    have inTop : z.val < height := by by_cases p : z.val < height <;> simp_all [frame]
    have low : z.val - 1 < height := by omega
    by_cases same : q = 0
    · obtain h | h := solid ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ low <;>
        simp [frame, same, low, h]
    · simp [frame, same, low]
  have inFrame (z : Fin H) (q : Fin 4) (crystal : frame z q = .C) : q = 0 := by
    by_cases main : q = 0
    · exact main
    · by_cases below : z.val < height <;> simp [frame, main, below] at crystal
  let half := columnHalf frame .front
  have first : cut spatial frame .front = half := cut_of_stable_half frame .front
    (crystalInColumn_seam 0 .front inFrame) (half_solid frame .front frameSolid)
  have ground : col ⟨0, positive⟩ ≠ .empty := by
    obtain h | h := solid ⟨0, positive⟩ nonempty <;> simp [h]
  have halfMade : SpatialMake half := by
    rw [← first]
    refine .unary (.cut .front) frameMade ?_
    change NonemptyGrid spatial (cut spatial frame .front)
    rw [first]
    exact ⟨⟨0, positive⟩, 0, by
      change columnHalf frame .front ⟨0, positive⟩ 0 ≠ .empty
      simpa [columnHalf, Side.keeps, frame, c, nonempty] using ground⟩
  let shifted := rotate half 1
  have rotateSolid (z : Fin H) (q : Fin 4) (above : 0 < z.val) (live : shifted z q ≠ .empty) :
      shifted ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ q ≠ .empty := by
    let p : Fin 4 := unturnCol (c := c) q 1
    change columnHalf frame .front ⟨z.val - 1, _⟩ p ≠ .empty
    change columnHalf frame .front z p ≠ .empty at live
    cases kept : Side.front.keeps p with
    | false => simp [columnHalf, kept] at live
    | true => simpa [columnHalf, kept] using frameSolid z p above (by simpa [columnHalf, kept] using live)
  have shiftedCrystal (z : Fin H) (q : Fin 4) (crystal : shifted z q = .C) : q = 1 := by
    let p : Fin 4 := unturnCol (c := c) q 1
    change columnHalf frame .front z p = .C at crystal
    cases kept : Side.front.keeps p with
    | false => simp [columnHalf, kept] at crystal
    | true =>
      have atMain := inFrame z p (by simpa [columnHalf, kept] using crystal)
      have eq := congrArg (fun s => turnCol (c := c) s 1) atMain
      change turnCol (c := c) (unturnCol (c := c) q 1) 1 = (1 : Fin 4) at eq
      rwa [turn_unturn] at eq
  have second := cut_of_stable_half shifted .front (crystalInColumn_seam 1 .front shiftedCrystal)
    (half_solid shifted .front rotateSolid)
  have shape : columnHalf shifted .front = columnGrid positive col 1 := by
    funext z q
    have all : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide +kernel
    have casesQ := all q
    rcases casesQ with rfl | rfl | rfl | rfl
    · simp [columnHalf, shifted, rotate, half, columnGrid, Side.keeps, frame, c]
    · by_cases below : z.val < height
      · simp [columnHalf, shifted, rotate, half, columnGrid, Side.keeps, frame, c, below]
      · simpa [columnHalf, shifted, rotate, half, columnGrid, Side.keeps, frame, c, below] using
          (top z (Nat.le_of_not_gt below)).symm
    · simp [columnHalf, columnGrid, Side.keeps, c]
    · simp [columnHalf, columnGrid, Side.keeps, c]
  have oneMade : SpatialMake (columnGrid positive col 1) := by
    rw [← shape, ← second]
    refine .unary (.cut .front) (column_rotate_made half halfMade 1) ?_
    change NonemptyGrid spatial (cut spatial shifted .front)
    rw [second, shape]
    exact ⟨⟨0, positive⟩, 1, by simpa [columnGrid, spatial] using ground⟩
  have back : rotate (columnGrid positive col 1) 3 = columnGrid positive col 0 := by
    funext z q
    have all : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide +kernel
    have casesQ := all q
    rcases casesQ with rfl | rfl | rfl | rfl <;> simp [columnGrid, rotate]
  rw [← back]
  exact column_rotate_made _ oneMade 3

private theorem fin4_cases (q : Fin 4) : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
  (show ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 by decide +kernel) q

private theorem make_from_join {positive : 0 < H} (x y t : Skeleton ⟨4, H, by decide, positive⟩)
    (xm : SpatialMake x) (ym : SpatialMake y) (k : Nat)
    (front : ∀ z q, Side.front.keeps q = false → rotate x k z q = .empty)
    (back : ∀ z q, Side.back.keeps q = false → rotate y k z q = .empty)
    (reads : mergeHalves (rotate x k) (rotate y k) = rotate t k) : SpatialMake t := by
  have xrot := column_rotate_made x xm k
  have yrot := column_rotate_made y ym k
  have cutX := cut_confined_column (rotate x k) .front (controllable_stable _ (four_closure_K rfl _ xrot)) front
  have cutY := cut_confined_column (rotate y k) .back (controllable_stable _ (four_closure_K rfl _ yrot)) back
  have swapEq : swap spatial (rotate x k) (rotate y k) .front = rotate t k := by
    change mergeHalves (cut spatial (rotate x k) .front) (cut spatial (rotate y k) .back) = _
    rw [cutX, cutY, reads]
  have live : NonemptyGrid spatial (swap spatial (rotate x k) (rotate y k) .front) := by
    obtain ⟨z, q, material⟩ := made_nonempty xrot
    have hit : Side.front.keeps q = true := by
      cases h : Side.front.keeps q
      · exact (material (front z q h)).elim
      · rfl
    refine ⟨z, q, ?_⟩
    change mergeHalves (cut spatial (rotate x k) .front) (cut spatial (rotate y k) .back) z q ≠ .empty
    rw [cutX, cutY]
    simpa [mergeHalves, hit] using (show rotate x k z q ≠ .empty from material)
  have made : SpatialMake (rotate t k) := swapEq ▸ (.binary (.swap .front) xrot yrot live)
  have result := column_rotate_made _ made (4 - k % 4)
  rwa [rotate_cancel] at result

private theorem cut_rotated_settled_made {positive : 0 < H} (x y : Skeleton ⟨4, H, by decide, positive⟩)
    (made : SpatialMake x) (live : NonemptyGrid spatial y) (k : Nat)
    (target : spatialF (columnHalf (rotate x k) .front) = rotate y k)
    (crystals : ∀ z q, rotate x k z q = .C → Side.front.keeps q = true) : SpatialMake y := by
  have edge : ∀ a b, fused (Grid.raw .empty (rotate x k)) a b = true →
      Side.front.keeps a.q = Side.front.keeps b.q := by
    have keep (p : Site 4) (crystal : Grid.raw .empty (rotate x k) p = .C) : Side.front.keeps p.q = true := by
      by_cases bound : p.z < H
      · exact crystals ⟨p.z, bound⟩ p.q (by simpa [Grid.raw, bound] using crystal)
      · simp [Grid.raw, bound] at crystal
    intro a b link
    obtain ⟨first, second⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp link).1
    rw [keep a (beq_iff_eq.mp first), keep b (beq_iff_eq.mp second)]
  have result : cut spatial (rotate x k) .front = rotate y k :=
    (cut_eq_settle_half _ .front edge).trans target
  have present : NonemptyGrid spatial (rotate y k) := by
    obtain ⟨z,q,h⟩ := live
    refine ⟨z, turnCol q k, ?_⟩
    change y z (unturnCol (turnCol q k) k) ≠ .empty
    rwa [unturn_turn]
  have cutMade : SpatialMake (rotate y k) := by
    rw [← result]
    refine .unary (.cut .front) (column_rotate_made x made k) ?_
    change NonemptyGrid spatial (cut spatial (rotate x k) .front)
    rwa [result]
  have final := column_rotate_made _ cutMade (4 - k % 4)
  rwa [rotate_cancel] at final

private theorem cut_rotated_made {positive : 0 < H} (x y : Skeleton ⟨4, H, by decide, positive⟩)
    (made : SpatialMake x) (live : NonemptyGrid spatial y) (k : Nat) (stable : Stable (rotate y k))
    (target : columnHalf (rotate x k) .front = rotate y k)
    (crystals : ∀ z q, rotate x k z q = .C → Side.front.keeps q = true) : SpatialMake y :=
  cut_rotated_settled_made x y made live k ((congrArg spatialF target).trans stable) crystals

/-- Attach the new helper across the first seam, then cut away the original crystal-free helper. -/
theorem replace_helper_spatialMake {positive : 0 < H} (col old new : Fin H → Role) (near : Fin 4)
    (adjacent : near = 1 ∨ near = 3) (noCrystal : ∀ z, old z ≠ .C)
    (original : SpatialMake (withHelper positive col old near))
    (fresh : SpatialMake (columnGrid positive new (if near = 1 then 3 else 1)))
    (stable : Stable (rotate (withHelper positive col new (if near = 1 then 3 else 1)) (if near = 1 then 1 else 0))) :
    SpatialMake (withHelper positive col new (if near = 1 then 3 else 1)) := by
  let live (q : Fin 4) (different : q ≠ 0) (m : SpatialMake (columnGrid positive new q)) :
      NonemptyGrid spatial (withHelper positive col new q) := by
    obtain ⟨z,p,h⟩ := made_nonempty m
    by_cases same : p = q
    · subst p
      exact ⟨z,q,by simpa [withHelper, columnGrid, different] using h⟩
    · exact (h (by simp [columnGrid, same, spatial])).elim
  rcases adjacent with rfl | rfl
  · let a := withHelper positive col old 1
    let b := columnGrid positive new 3
    let t : Skeleton ⟨4,H,by decide,positive⟩ := fun z q => if q = 3 then new z else a z q
    let y := withHelper positive col new 3
    have joined : SpatialMake t := by
      apply make_from_join a b t original fresh 0
      · intro z q dropped; rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
          simp [a, rotate, withHelper, Side.keeps] at dropped ⊢
      · intro z q dropped; rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
          simp [b, rotate, columnGrid, Side.keeps] at dropped ⊢
      · funext z q; rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
          simp [a, b, t, rotate, mergeHalves, columnGrid, withHelper, Side.keeps]
    apply cut_rotated_made t y joined (live 3 (by decide) fresh) 1 stable
    · funext z q; rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
        simp [t, a, y, columnHalf, withHelper, rotate, Side.keeps]
    · intro z q crystal; rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
        simp [t, a, rotate, withHelper, Side.keeps, noCrystal] at crystal ⊢
  · let a := withHelper positive col old 3
    let b := columnGrid positive new 1
    let t : Skeleton ⟨4,H,by decide,positive⟩ := fun z q => if q = 1 then new z else a z q
    let y := withHelper positive col new 1
    have joined : SpatialMake t := by
      apply make_from_join a b t original fresh 1
      · intro z q dropped; rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
          simp [a, rotate, withHelper, Side.keeps] at dropped ⊢
      · intro z q dropped; rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
          simp [b, rotate, columnGrid, Side.keeps] at dropped ⊢
      · funext z q; rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
          simp [a, b, t, rotate, mergeHalves, columnGrid, withHelper, Side.keeps]
    apply cut_rotated_made t y joined (live 1 (by decide) fresh) 0 stable
    · funext z q; rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
        simp [t, a, y, columnHalf, withHelper, rotate, Side.keeps]
    · intro z q crystal; rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
        simp [t, a, rotate, withHelper, Side.keeps, noCrystal] at crystal ⊢

private theorem withHelper_grounded_of_slots {positive : 0 < H} (col helperCol : Fin H → Role) (near : Fin 4)
    (adjacent : near = 1 ∨ near = 3) (full : ∀ z, helperCol z ≠ .empty)
    (sideSupport : ∀ z, 0 < z.val → col z ≠ .empty → col z ≠ .P → helperCol z = .P →
      col ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ ≠ .empty)
    (pins : ∀ z, 0 < z.val → col z = .P →
      col ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ ≠ .empty) :
    G (withHelper positive col helperCol near) := by
  let x := withHelper positive col helperCol near
  let raw := Grid.raw Role.empty x
  have nonzero : near ≠ 0 := by rcases adjacent with rfl | rfl <;> decide
  have adjacent' : ringAdjacent (0 : Fin 4) near = true := by rcases adjacent with rfl | rfl <;> decide
  have post (h : Nat) (below : h < H) : raw ⟨h, near⟩ = helperCol ⟨h, below⟩ := by
    simp [raw, x, Grid.raw, below, withHelper, nonzero]
  have cutoff (h : Nat) (below : h < H) : raw ⟨h, 0⟩ = col ⟨h, below⟩ := by
    simp [raw, x, Grid.raw, below, withHelper]
  have pillarPath (h : Nat) (bound : h < H) :
      Reaches (occupied raw H) (supportWalk raw) (·.z == 0) ⟨h, near⟩ := by
    induction h with
    | zero => exact .seed ((occupied_iff _ _ _).mpr ⟨bound, by simpa [post 0 bound] using full ⟨0,bound⟩⟩) (by simp)
    | succ h ih =>
      have previous : h < H := by omega
      apply Reaches.step ((occupied_iff _ _ _).mpr ⟨bound, by simpa [post (h + 1) bound] using full ⟨h + 1,bound⟩⟩) _ (ih previous)
      exact Bool.or_eq_true_iff.mpr (Or.inr (by simp [lowerStep]))
  have mainPath (h : Nat) (bound : h < H) (live : raw ⟨h, 0⟩ ≠ .empty) :
      Reaches (occupied raw H) (supportWalk raw) (·.z == 0) ⟨h, 0⟩ := by
    induction h with
    | zero => exact .seed ((occupied_iff _ _ _).mpr ⟨bound, live⟩) (by simp)
    | succ h ih =>
      have site : (⟨h + 1, 0⟩ : Site 4) ∈ occupied raw H := (occupied_iff _ _ _).mpr ⟨bound, live⟩
      by_cases pin : raw ⟨h + 1, 0⟩ = .P
      · have under : h < H := by omega
        have hasSupport := pins ⟨h + 1, bound⟩ (by simp) ((cutoff _ bound).symm.trans pin)
        apply Reaches.step site _ (ih under (by simpa [cutoff h under] using hasSupport))
        exact Bool.or_eq_true_iff.mpr (Or.inr (by simp [lowerStep]))
      · by_cases slot : helperCol ⟨h + 1,bound⟩ = .P
        · have under : h < H := by omega
          have hasSupport := sideSupport ⟨h + 1,bound⟩ (by simp)
            (by simpa [cutoff (h + 1) bound] using live) (by simpa [cutoff (h + 1) bound] using pin) slot
          apply Reaches.step site _ (ih under (by simpa [cutoff h under] using hasSupport))
          exact Bool.or_eq_true_iff.mpr (Or.inr (by simp [lowerStep]))
        · apply Reaches.step site _ (pillarPath _ bound)
          exact Bool.or_eq_true_iff.mpr (Or.inl (by simp [connected, post (h + 1) bound, live, pin, adjacent', full, slot]))
  apply grounded_of_walks
  rintro ⟨z,q⟩ mem
  obtain ⟨bound, present⟩ := (occupied_iff _ _ _).mp mem
  by_cases main : q = 0
  · subst q; exact mainPath z bound present
  by_cases helper : q = near
  · subst q; exact pillarPath z bound
  · exact (present (by simp [Grid.raw, bound, withHelper, main, helper])).elim

private theorem withHelper_grounded {positive : 0 < H} (col helperCol : Fin H → Role) (near : Fin 4)
    (adjacent : near = 1 ∨ near = 3) (full : ∀ z, helperCol z ≠ .empty)
    (sideSupport : ∀ z, col z ≠ .empty → col z ≠ .P → helperCol z ≠ .P)
    (pins : ∀ z, 0 < z.val → col z = .P →
      col ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ ≠ .empty) :
    G (withHelper positive col helperCol near) :=
  withHelper_grounded_of_slots col helperCol near adjacent full
    (fun z _ live notPin slot => (sideSupport z live notPin slot).elim) pins

/-- A full ordinary pillar supports all ordinary and crystalline cells in the neighboring column. -/
theorem withPillar_grounded {positive : 0 < H} (col : Fin H → Role) (near : Fin 4)
    (adjacent : near = 1 ∨ near = 3)
    (pins : ∀ z, 0 < z.val → col z = .P →
      col ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ ≠ .empty) :
    G (withPillar positive col near) :=
  withHelper_grounded col (fun _ => .N) near adjacent (by simp) (by simp) pins

/-- With a full ordinary pillar, direct support of each elevated pin suffices in the crystal-free case. -/
theorem np_with_pillar_spatialMake {positive : 0 < H} (col : Fin H → Role) (near : Fin 4)
    (adjacent : near = 1 ∨ near = 3) (noCrystal : ∀ z, col z ≠ .C)
    (pins : ∀ z, 0 < z.val → col z = .P →
      col ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ ≠ .empty) :
    SpatialMake (withPillar positive col near) := by
  have nonzero : near ≠ 0 := by rcases adjacent with rfl | rfl <;> decide
  apply (crystal_free_spatialMake_iff _ ?_).mpr
  · exact ⟨grounded_stable _ (withPillar_grounded col near adjacent pins), ⟨⟨0, positive⟩, near, by
      simp [withPillar, withHelper, spatial, nonzero]⟩⟩
  · intro z q
    by_cases main : q = 0 <;> by_cases helper : q = near <;> simp [withPillar, withHelper, main, helper, nonzero, noCrystal]

def pinPrefixColumn (col : Fin H → Role) (count : Nat) (z : Fin H) : Role :=
  if z.val < count then .P else col ⟨z.val - count, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩

private theorem pin_solid_column {positive : 0 < H} (col : Fin H → Role)
    (ground : col ⟨0, positive⟩ ≠ .empty) (top : col ⟨H - 1, by omega⟩ = .empty)
    (solid : ∀ z, 0 < z.val → col z ≠ .empty →
      col ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ ≠ .empty) :
    pin spatial (columnGrid positive col 0) = columnGrid positive (pinPrefixColumn col 1) 0 := by
  let c : Config := ⟨4, H, by decide, positive⟩
  let x := columnGrid positive col 0
  let t := columnGrid positive (pinPrefixColumn col 1) 0
  let raw := Grid.raw Role.empty x
  have intact : pinBroken c raw = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro g broken
    obtain ⟨p, hp, level⟩ := List.any_eq_true.mp (List.mem_filter.mp broken).2
    have atTop : p.z = H - 1 := beq_iff_eq.mp level
    have value := fusionGroups_sites_crystal raw H (List.mem_filter.mp broken).1 hp
    rcases p with ⟨z,q⟩
    change z = H - 1 at atTop
    subst z
    have bound : H - 1 < H := by omega
    by_cases main : q = 0 <;> simp [raw, x, Grid.raw, bound, columnGrid, main, top] at value
  have input : pinInput spatial x = Grid.raw .empty t := by
    funext p
    rcases p with ⟨z,q⟩
    cases z with
    | zero =>
      by_cases main : q = 0 <;> simp [pinInput, x, t, spatial, Grid.raw, positive, columnGrid, main, ground, pinPrefixColumn]
    | succ z =>
      have bound : z < H - 1 ↔ z + 1 < H := by omega
      change (if z < H - 1 && !((pinBroken c raw).any (·.contains ⟨z,q⟩)) then raw ⟨z,q⟩ else .empty) = _
      rw [intact]
      by_cases fits : z + 1 < H
      · have below : z < H := by omega
        simp [bound.mpr fits, Grid.raw, t, raw, x, fits, below, columnGrid, pinPrefixColumn]
      · simp [bound, fits, Grid.raw]
  have solid' (z : Fin H) (above : 0 < z.val) (live : pinPrefixColumn col 1 z ≠ .empty) :
      pinPrefixColumn col 1 ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ ≠ .empty := by
    by_cases bottom : z.val = 1
    · simp [pinPrefixColumn, bottom]
    · have old : 0 < z.val - 1 := by omega
      have val : ¬ z.val < 1 := by omega
      have lower : ¬ z.val - 1 < 1 := by omega
      have prev := solid ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ old (by
        simpa [pinPrefixColumn, val] using live)
      simpa [pinPrefixColumn, lower] using prev
  change collapse c .empty id (pinInput spatial x) H [] = t
  rw [input]
  exact grounded_stable t (columnGrounded (pinPrefixColumn col 1) 0 solid')

/-- Add a ground-pin prefix to a nonempty tight N/C core within the height cap. -/
theorem pin_prefix_column_spatialMake {positive : 0 < H} (col : Fin H → Role) (height count : Nat)
    (nonempty : 0 < height) (fits : height + count ≤ H)
    (solid : ∀ z, z.val < height → col z = .N ∨ col z = .C)
    (top : ∀ z, height ≤ z.val → col z = .empty) : SpatialMake (columnGrid positive (pinPrefixColumn col count) 0) := by
  induction count with
  | zero =>
    have original : pinPrefixColumn col 0 = col := by
      funext z
      simp [pinPrefixColumn]
    rw [original]
    exact tight_column_spatialMake col height nonempty (by omega) solid top
  | succ count ih =>
    let old := pinPrefixColumn col count
    have made := ih (by omega)
    have ground : old ⟨0, positive⟩ ≠ .empty := by
      by_cases hasPin : 0 < count
      · simp [old, pinPrefixColumn, hasPin]
      · have zero : count = 0 := by omega
        rcases solid ⟨0, positive⟩ nonempty with h | h <;> simp [old, pinPrefixColumn, zero, h]
    have top' : old ⟨H - 1, by omega⟩ = .empty := by
      have above : ¬ H - 1 < count := by omega
      have empty := top ⟨H - 1 - count, by omega⟩ (by show height ≤ H - 1 - count; omega)
      simpa [old, pinPrefixColumn, above] using empty
    have solid' (z : Fin H) (above : 0 < z.val) (live : old z ≠ .empty) :
        old ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ ≠ .empty := by
      by_cases inPrefix : z.val - 1 < count
      · simp [old, pinPrefixColumn, inPrefix]
      · have within : z.val - 1 - count < height := by
          by_cases short : z.val - count < height
          · omega
          · have past : ¬z.val < count := by omega
            have empty := top ⟨z.val - count, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ (Nat.le_of_not_gt short)
            exact (live (by simpa [old, pinPrefixColumn, past] using empty)).elim
        rcases solid ⟨z.val - 1 - count, by have := z.isLt; omega⟩ within with h | h <;>
          simp [old, pinPrefixColumn, inPrefix, h]
    have eq : pinPrefixColumn old 1 = pinPrefixColumn col (count + 1) := by
      funext z
      by_cases floor : z.val < 1
      · have before : z.val < count + 1 := by omega
        simp [pinPrefixColumn, floor, before]
      · have before : z.val - 1 < count ↔ z.val < count + 1 := by omega
        simp [old, pinPrefixColumn, floor, before, Nat.sub_sub, Nat.add_comm 1 count]
    have result := pin_solid_column old ground top' solid'
    rw [eq] at result
    rw [← result]
    refine .unary .pin made ?_
    change NonemptyGrid spatial (pin spatial (columnGrid positive old 0))
    rw [result]
    exact ⟨⟨0, positive⟩, 0, by simp [spatial, columnGrid, pinPrefixColumn]⟩

/-- Restore the ordinary pillar and crystal-free suffix above the highest crystal. -/
theorem supported_tail_extend_spatialMake {positive : 0 < H} (col : Fin H → Role)
    (near : Fin 4) (cut : Nat) (fits : cut ≤ H) (adjacent : near = 1 ∨ near = 3)
    (crystals : ∀ z, col z = .C → z.val < cut)
    (pins : ∀ z, 0 < z.val → col z = .P →
      col ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ ≠ .empty)
    (made : SpatialMake (withHelper positive (fun z => if z.val < cut then col z else .empty)
      (fun z => if z.val < cut then .N else .empty) near)) :
    SpatialMake (withPillar positive col near) := by
  let x := withPillar positive col near
  let d := withHelper positive (fun z => if z.val < cut then col z else .empty)
    (fun z => if z.val < cut then .N else .empty) near
  let raw := Grid.raw Role.empty x
  let delta := deltaRaw d x
  have different : near ≠ 0 := by rcases adjacent with rfl | rfl <;> decide
  have neighbor : ringAdjacent near (0 : Fin 4) = true := by rcases adjacent with rfl | rfl <;> decide
  have row (z : Fin H) (q : Fin 4) : d z q = if z.val < cut then x z q else .empty := by
    by_cases below : z.val < cut <;> by_cases main : q = 0 <;> by_cases helper : q = near <;>
      simp [d, x, withPillar, withHelper, below, main, helper]
  have pref : ColumnPrefix d x := by
    intro q
    refine ⟨cut, fits, fun z => row z q, ?_⟩
    intro z eq
    by_cases main : q = 0
    · exact crystals z (by simpa [x, withPillar, withHelper, main] using eq)
    · by_cases helper : q = near <;> simp [x, withPillar, withHelper, main, helper, different] at eq
  have atDelta (p : Site 4) (bound : p.z < H) :
      delta p = if p.z < cut then .empty else raw p := by
    simp only [delta, deltaRaw, Grid.raw, dite_eq_left bound, row, raw]
    by_cases below : p.z < cut <;> simp [below]
  have pillar (h : Nat) (bound : h < H) : raw ⟨h, near⟩ = .N := by
    simp [raw, x, Grid.raw, withPillar, withHelper, bound, different]
  have pillarRest (h : Nat) (bound : h < H) :
      h = 0 ∨ raw { (⟨h, near⟩ : Site 4) with z := h - 1 } ≠ .empty := by
    by_cases ground : h = 0
    · exact Or.inl ground
    · exact Or.inr (by simp [pillar (h - 1) (by omega)])
  apply stackAppend_preserves_spatialMake made
  apply (stackAppend_iff_appendable d x (four_closure_K rfl d made)).mpr
  refine ⟨pref, columnPrefix_delta_crystal_free pref, ?_⟩
  intro g group
  obtain ⟨p, inGroup⟩ := adhesionGroup_has_site delta H group
  have mem := adhesionGroups_occupied delta H group inGroup
  obtain ⟨bound, live⟩ := (occupied_iff delta H p).mp mem
  have above : ¬ p.z < cut := by intro below; exact live (by simp [atDelta p bound, below])
  have same : delta p = raw p := by simp [atDelta p bound, above]
  rcases p with ⟨h, q⟩
  change h < H at bound
  change ¬ h < cut at above
  by_cases helper : q = near
  · subst q
    exact ⟨_, inGroup, pillarRest h bound⟩
  by_cases main : q = 0
  · subst q
    by_cases pin : delta ⟨h, 0⟩ = .P
    · refine ⟨_, inGroup, ?_⟩
      by_cases ground : h = 0
      · exact Or.inl ground
      · have lower : h - 1 < H := by omega
        have role : col ⟨h, bound⟩ = .P := by
          simpa [same, raw, x, Grid.raw, withPillar, withHelper, bound] using pin
        have hasSupport := pins ⟨h, bound⟩ (Nat.pos_of_ne_zero ground) role
        exact Or.inr (by simpa [raw, x, Grid.raw, withPillar, withHelper, lower] using hasSupport)
    · have nRole : delta ⟨h, 0⟩ = .N := by
        cases role : delta ⟨h, 0⟩
        · exact (live role).elim
        · rfl
        · exact (columnPrefix_delta_crystal_free pref _ role).elim
        · exact (pin role).elim
      have helperRole : delta ⟨h, near⟩ = .N := by
        simpa [atDelta ⟨h, near⟩ bound, above] using pillar h bound
      have helperMem : (⟨h, near⟩ : Site 4) ∈ occupied delta H :=
        (occupied_iff _ _ _).mpr ⟨bound, by simp [helperRole]⟩
      have edge : connected delta ⟨h, near⟩ ⟨h, 0⟩ = true := by
        simp [connected, helperRole, nRole, neighbor]
      exact ⟨_, adhesionGroups_closed delta H group inGroup (.step helperMem edge (.seed mem (by simp))),
        pillarRest h bound⟩
  · exact (live (by simp [same, raw, x, Grid.raw, withPillar, withHelper, bound, main, helper])).elim

-- A marked retained crystal is deleted exactly when its marked component crosses the seam.
private theorem cut_of_marked_crystals (x y : Skeleton c) (side : Side) (marked : Site c.n → Prop)
    [DecidablePred marked] (markedCrystal : ∀ p, marked p → Grid.raw .empty x p = .C)
    (invariant : ∀ a b, fused (Grid.raw .empty x) a b = true → (marked a ↔ marked b))
    (discarded : ∀ p, Grid.raw .empty x p = .C → side.keeps p.q = false → marked p)
    (crosses : ∀ p, p.z < c.H → Grid.raw .empty x p = .C → side.keeps p.q = true → marked p →
      ∃ b, b.z < c.H ∧ side.keeps b.q = false ∧ fused (Grid.raw .empty x) b p = true)
    (reads : ∀ p, Grid.raw .empty y p =
      if side.keeps p.q = true ∧ ¬ marked p then Grid.raw .empty x p else .empty)
    : cut spatial x side = spatialF y := by
  classical
  let raw := Grid.raw Role.empty x
  let kept : Raw c.n Role := fun p => if side.keeps p.q then raw p else .empty
  let domain := (sites c.n c.H).filter fun p => raw p == .C
  let groups := fusionGroups raw c.H
  have marks {a b : Site c.n} (path : ConnectedIn domain (fused raw) a b) : marked a ↔ marked b := by
    induction path with
    | seed _ ends => rw [of_decide_eq_true ends]
    | step _ edge _ ih => exact (invariant _ _ edge).trans ih
  have groupMark {g : Group c.n} (mem : g ∈ groups) {a b : Site c.n} (ha : a ∈ g) (hb : b ∈ g) :
      marked a ↔ marked b := by
    obtain ⟨s, _, rfl⟩ := components_seed domain (fused raw) mem
    exact (marks ((reach_iff _ _ _ _).mp ha)).trans (marks ((reach_iff _ _ _ _).mp hb)).symm
  have read : removeBroken kept groups = Grid.raw .empty y := by
    funext p
    rw [reads]
    by_cases side' : side.keeps p.q = true
    · by_cases mark : marked p
      · simp only [side', mark, not_true_eq_false, and_false, ite_false]
        by_cases crystal : raw p = .C
        · have bound : p.z < c.H := by
            apply Classical.byContradiction
            intro large
            simp [raw, Grid.raw, large] at crystal
          have dom : p ∈ domain := List.mem_filter.mpr ⟨by
            rcases p with ⟨z, q⟩
            exact List.mem_flatMap.mpr ⟨z, List.mem_range.mpr bound, List.mem_map.mpr ⟨q, by simp, rfl⟩⟩,
            by simp [crystal]⟩
          obtain ⟨g, group, pg⟩ := components_cover domain (fused raw) dom
          obtain ⟨b, below, dropped, edge⟩ := crosses p bound crystal side' mark
          have bg := fusionGroups_closed_at_edge raw c.H group pg below edge
          unfold removeBroken
          rw [ite_eq_left]
          apply List.any_eq_true.mpr
          exact ⟨g, List.mem_filter.mpr ⟨group, List.any_eq_true.mpr ⟨b, bg, by simp [kept, dropped]⟩⟩,
            List.contains_iff_mem.mpr pg⟩
        · exact (crystal (markedCrystal p mark)).elim
      · have notBroken : ¬ (groups.filter fun g => g.any fun s => kept s == .empty).any (·.contains p) = true := by
          intro broken
          obtain ⟨g, gs, pg⟩ := List.any_eq_true.mp broken
          obtain ⟨mem, bad⟩ := List.mem_filter.mp gs
          obtain ⟨b, bg, absent⟩ := List.any_eq_true.mp bad
          have bc := fusionGroups_sites_crystal raw c.H mem bg
          have notKept : side.keeps b.q = false := by
            cases h : side.keeps b.q
            · rfl
            · simp [kept, h, bc] at absent
          exact mark ((groupMark mem (List.contains_iff_mem.mp pg) bg).mpr (discarded b bc notKept))
        simp only [side', true_and, mark, not_false_eq_true, ite_true]
        exact (ite_eq_right notBroken).trans ((ite_eq_left side' : kept p = raw p))
    · have dropped : side.keeps p.q = false := by cases h : side.keeps p.q <;> simp_all
      rw [ite_eq_right (fun both => side' both.1)]
      rcases removeBroken_eq_or_empty kept groups p with eq | eq
      · simpa [kept, dropped] using eq
      · exact eq
  change collapse c .empty id kept c.H groups = spatialF y
  rw [collapse_spatial_prepared, read]
  rfl

private theorem tight_column_three {positive : 0 < H} (col : Fin H → Role)
    (solid : ∀ z, col z = .N ∨ col z = .C) : SpatialMake (columnGrid positive col 3) := by
  have made := tight_column_spatialMake (positive := positive) col H positive (Nat.le_refl _)
    (fun z _ => solid z) (fun z h => (Nat.not_le_of_gt z.isLt h).elim)
  have eq : rotate (columnGrid positive col 0) 3 = columnGrid positive col 3 := by
    funext z q
    rcases fin4_cases q with rfl | rfl | rfl | rfl <;> simp [rotate, columnGrid]
  rw [← eq]
  exact column_rotate_made _ made 3

private theorem add_ordinary_pillar {positive : 0 < H} (col : Fin H → Role)
    (made : SpatialMake (columnGrid positive col 0)) : SpatialMake (withPillar positive col 1) := by
  let post := columnGrid positive (fun _ => .N) 1
  have pm : SpatialMake post := np_pillar_spatialMake _ 1 (by simp) ⟨⟨0, positive⟩, by simp⟩ (by simp)
  apply make_from_join (columnGrid positive col 0) post (withPillar positive col 1) made pm 1
  · intro z q outside; rcases fin4_cases q with rfl | rfl | rfl | rfl <;> simp [rotate, columnGrid, Side.keeps] at outside ⊢
  · intro z q outside; rcases fin4_cases q with rfl | rfl | rfl | rfl <;> simp [post, rotate, columnGrid, Side.keeps] at outside ⊢
  · funext z q; rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
      simp [post, rotate, mergeHalves, columnGrid, withPillar, withHelper, Side.keeps]

-- Fill the holes, attach a tight far-side bridge, then delete all temporary crystal runs in one cut.
private theorem erase_column_holes {positive : 0 < H} (col filled : Fin H → Role) (height : Nat)
    (made : SpatialMake (columnGrid positive filled 0))
    (fill : ∀ z, filled z = if z.val < height ∧ col z = .empty then .C else col z)
    (separates : ∀ z, z + 1 < height →
      ¬ (columnRole col z = .C ∧ columnRole col (z + 1) = .empty) ∧
      ¬ (columnRole col z = .empty ∧ columnRole col (z + 1) = .C))
    (cap : ∀ z, height ≤ z.val → col z = .empty)
    (pins : ∀ z, 0 < z.val → col z = .P →
      col ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ ≠ .empty) :
    SpatialMake (withPillar positive col 1) := by
  classical
  let hole (z : Nat) := z < height ∧ columnRole col z = .empty
  let bridge (z : Fin H) : Role := if hole z.val then .C else .N
  let a := withPillar positive filled 1
  let b := columnGrid positive bridge 3
  let x : Skeleton ⟨4,H,by decide,positive⟩ := fun z q => if q = 3 then bridge z else a z q
  let y := withPillar positive col 1
  let raw := Grid.raw Role.empty x
  let marked (p : Site 4) := p.z < H ∧ hole p.z ∧ (p.q = 0 ∨ p.q = 3)
  have colRead (z : Nat) (bound : z < H) : columnRole col z = col ⟨z, bound⟩ := by simp [columnRole, bound]
  have filledRead (z : Nat) (bound : z < H) :
      filled ⟨z,bound⟩ = if hole z then .C else columnRole col z := by
    simpa [hole, colRead z bound] using fill ⟨z,bound⟩
  have shape (z : Nat) (bound : z < H) (q : Fin 4) :
      raw ⟨z,q⟩ = if q = 3 then bridge ⟨z,bound⟩ else if q = 0 then filled ⟨z,bound⟩ else
        if q = 1 then .N else .empty := by
    simp [raw, x, a, Grid.raw, bound, withPillar, withHelper]
  have cryst (p : Site 4) (h : raw p = .C) : p.z < H := by
    apply Classical.byContradiction
    intro large
    simp [raw, Grid.raw, large] at h
  have location (p : Site 4) (h : raw p = .C) : p.q = 0 ∨ p.q = 3 := by
    rcases p with ⟨z,q⟩
    have bound := cryst ⟨z,q⟩ h
    rcases fin4_cases q with rfl | rfl | rfl | rfl <;> simp [shape z bound] at h ⊢
  have bridgeMark (z : Nat) (h : raw ⟨z,3⟩ = .C) : hole z := by
    have bound := cryst ⟨z,3⟩ h
    simpa [shape z bound, bridge] using h
  have mainMaterial (z : Nat) (h : raw ⟨z,0⟩ = .C) (notHole : ¬ hole z) : columnRole col z = .C := by
    have bound := cryst ⟨z,0⟩ h
    simpa [shape z bound, filledRead z bound, notHole] using h
  have noMixed (z w : Nat) (step : z + 1 = w ∨ w + 1 = z) (hz : hole z)
      (hw : columnRole col w = .C) : False := by
    have wb : w < H := by
      apply Classical.byContradiction
      intro large
      simp [columnRole, large] at hw
    have wh : w < height := by
      apply Classical.byContradiction
      intro large
      exact (by simp : Role.empty ≠ .C) ((cap ⟨w,wb⟩ (Nat.le_of_not_gt large)).symm.trans ((colRead w wb).symm.trans hw))
    rcases step with rfl | eq
    · exact (separates z wh).2 ⟨hz.2, hw⟩
    · subst z; exact (separates w hz.1).1 ⟨hw, hz.2⟩
  have bonds (p r : Site 4) (edge : fused raw p r = true) : marked p ↔ marked r := by
    have ps : raw p = .C := by have := edge; simp [fused, Bool.and_eq_true] at this; exact this.1.1
    have rs : raw r = .C := by have := edge; simp [fused, Bool.and_eq_true] at this; exact this.1.2
    have same : p.z = r.z ∨ (p.q = r.q ∧ (p.z + 1 = r.z ∨ r.z + 1 = p.z)) := by
      have conn := fused_connected _ _ _ edge
      simp [connected, ps, rs, Bool.or_eq_true, Bool.and_eq_true] at conn
      rcases conn with ⟨same, steps⟩ | ⟨row, _⟩
      · exact Or.inr ⟨same, steps⟩
      · exact Or.inl row
    have pb := cryst p ps
    have rb := cryst r rs
    have pl := location p ps
    have rl := location r rs
    change (p.z < H ∧ hole p.z ∧ _) ↔ (r.z < H ∧ hole r.z ∧ _)
    simp only [pb, rb, pl, rl, and_true, true_and]
    rcases same with eq | ⟨colEq, steps⟩
    · rw [eq]
    · rcases p with ⟨z,q⟩; rcases r with ⟨w,q'⟩
      change q = q' at colEq
      subst q'
      rcases pl with q0 | q3
      · change q = 0 at q0
        subst q
        exact ⟨fun h => Classical.byContradiction (fun nh => noMixed z w steps h (mainMaterial w rs nh)),
          fun h => Classical.byContradiction (fun nh => noMixed w z steps.symm h (mainMaterial z ps nh))⟩
      · change q = 3 at q3
        subst q
        exact iff_of_true (bridgeMark z ps) (bridgeMark w rs)
  have bm : SpatialMake b := tight_column_three bridge (by intro z; unfold bridge; split <;> simp)
  have joined : SpatialMake x := by
    apply make_from_join a b x (add_ordinary_pillar filled made) bm 0
    · intro z q outside; rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
        simp [a, rotate, withPillar, withHelper, Side.keeps] at outside ⊢
    · intro z q outside; rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
        simp [b, rotate, columnGrid, Side.keeps] at outside ⊢
    · funext z q; rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
        simp [x, a, b, rotate, mergeHalves, columnGrid, withPillar, withHelper, Side.keeps]
  have result : cut spatial x .front = y := by
    refine (cut_of_marked_crystals x y .front marked ?_ ?_ ?_ ?_ ?_).trans
      (grounded_stable _ (withPillar_grounded col 1 (Or.inl rfl) pins))
    · rintro ⟨z,q⟩ ⟨bound, gap, main | far⟩
      · change q = 0 at main; subst q
        change raw ⟨z,0⟩ = .C
        simp [shape z bound, filledRead z bound, gap]
      · change q = 3 at far; subst q
        change raw ⟨z,3⟩ = .C
        simp [shape z bound, bridge, gap]
    · exact bonds
    · intro p h outside
      have bound := cryst p h
      rcases location p h with main | far
      · simp [main, Side.keeps] at outside
      · rcases p with ⟨z,q⟩; change q = 3 at far; subst q
        exact ⟨bound, bridgeMark z h, Or.inr rfl⟩
    · intro p bound h inside mark
      rcases location p h with main | far
      · rcases p with ⟨z,q⟩; change q = 0 at main; subst q
        refine ⟨⟨z,3⟩, bound, (show Side.front.keeps (3 : Fin 4) = false by decide +kernel), ?_⟩
        change fused raw ⟨z,3⟩ ⟨z,0⟩ = true
        change raw ⟨z,0⟩ = .C at h
        have farRole : raw ⟨z,3⟩ = .C := by simp [shape z bound, bridge, mark.2.1]
        simp [fused, connected, farRole, h, ringAdjacent]
      · simp [far, Side.keeps] at inside
    · rintro ⟨z,q⟩
      by_cases bound : z < H
      · change Grid.raw .empty y ⟨z,q⟩ = if Side.front.keeps q = true ∧ ¬ marked ⟨z,q⟩ then raw ⟨z,q⟩ else .empty
        rcases fin4_cases q with rfl | rfl | rfl | rfl
        · by_cases gap : hole z
          · have cell : col ⟨z,bound⟩ = .empty := (colRead z bound).symm.trans gap.2
            simp [y, withPillar, withHelper, Grid.raw, bound, marked, gap, cell]
          · simp [y, withPillar, withHelper, Grid.raw, bound, marked, gap, shape z bound,
              filledRead z bound, colRead z bound, Side.keeps]
        · simp [y, Grid.raw, bound, marked, withPillar, withHelper, shape z bound, Side.keeps]
        · simp [y, Grid.raw, bound, withPillar, withHelper, Side.keeps]
        · simp [y, Grid.raw, bound, withPillar, withHelper, Side.keeps]
      · split <;> simp [Grid.raw, bound]
  change SpatialMake y
  rw [← result]
  refine .unary (.cut .front) joined ?_
  change NonemptyGrid spatial (cut spatial x .front)
  rw [result]
  exact ⟨⟨0, positive⟩, 1, by simp [y, withPillar, withHelper, spatial]⟩

private theorem pin_prefix_end (col : Fin H → Role) (bound : Nat)
    (endPin : ∃ j ≤ bound, columnRole col j ≠ .P) :
    ∃ count ≤ bound, columnRole col count ≠ .P ∧ ∀ j < count, columnRole col j = .P := by
  induction bound with
  | zero =>
    obtain ⟨j, hj, role⟩ := endPin
    have eq : j = 0 := by omega
    subst j
    exact ⟨0, Nat.le_refl _, role, by simp⟩
  | succ k ih =>
    by_cases earlier : ∃ j ≤ k, columnRole col j ≠ .P
    · obtain ⟨count, fit, role, bottom⟩ := ih earlier
      exact ⟨count, by omega, role, bottom⟩
    · obtain ⟨j, hj, role⟩ := endPin
      have eq : j = k + 1 := by
        apply Classical.byContradiction
        intro notLast
        exact earlier ⟨j, by omega, role⟩
      subst j
      exact ⟨k + 1, Nat.le_refl _, role, fun t ht => Classical.byContradiction fun notPin =>
        earlier ⟨t, by omega, notPin⟩⟩

/-- Make a regular core with a full ordinary pillar: fill its holes, then cut off the marked bridge. -/
theorem regular_core_spatialMake {positive : 0 < H} (col : Fin H → Role)
    (admissibleColumn : A (columnGrid positive col 0))
    (highest : (∀ z, col z ≠ .C) ∨ ∃ top, col top = .C ∧ ∀ z, top.val < z.val → col z = .empty)
    (under : ∀ z, 0 < z.val → col z = .C →
      col ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ ≠ .empty) :
    SpatialMake (withPillar positive col 1) := by
  let a := columnGrid positive col 0
  obtain ⟨aPins, prefixPins, _, bridge⟩ := (admissible_iff_column_rules a).mp admissibleColumn
  have atMain (z : Nat) : Grid.raw .empty a ⟨z, 0⟩ = columnRole col z := by
    by_cases bound : z < H <;> simp [a, columnGrid, Grid.raw, columnRole, bound]
  have pins (z : Fin H) (above : 0 < z.val) (pin : col z = .P) :
      col ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ ≠ .empty := by
    have fit : z.val - 1 < H := Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt
    have eq : z.val - 1 + 1 = z.val := by omega
    have walk := (supportedPins_iff _ _).mp aPins (z.val - 1) fit 0
    rw [eq, atMain, atMain] at walk
    simpa [columnRole, fit] using walk (by simpa [columnRole, z.isLt] using pin) z.isLt
  rcases highest with noCrystal | ⟨top, crystal, emptyAbove⟩
  · exact np_with_pillar_spatialMake col 1 (Or.inl rfl) noCrystal pins
  · let height := top.val + 1
    have fits : height ≤ H := top.isLt
    have cap (z : Fin H) (above : height ≤ z.val) : col z = .empty := emptyAbove z (by omega)
    have topRole : columnRole col top.val = .C := by simpa [columnRole, top.isLt] using crystal
    obtain ⟨count, countBound, nonPin, bottom⟩ := pin_prefix_end col top.val ⟨top.val, Nat.le_refl _, by simp [topRole]⟩
    have noneAbove (z : Nat) (above : count ≤ z) (within : z < height) : columnRole col z ≠ .P := by
      intro pin
      have before : z < top.val := by
        apply Classical.byContradiction
        intro high
        have eq : z = top.val := by dsimp [height] at within; omega
        subst z; simp [topRole] at pin
      have atTop : Grid.raw .empty a ⟨top.val,0⟩ = .C := (atMain _).trans topRole
      exact nonPin ((atMain _).symm.trans
        (prefixPins top.val top.isLt 0 atTop z before ((atMain _).trans pin) count above))
    let filled (z : Fin H) := if z.val < height ∧ col z = .empty then Role.C else col z
    let core (z : Fin H) := if h : z.val + count < height then filled ⟨z.val + count, Nat.lt_of_lt_of_le h fits⟩ else .empty
    have filledMade : SpatialMake (columnGrid positive filled 0) := by
      have full (z : Fin H) (within : z.val < height - count) : core z = .N ∨ core z = .C := by
        have bound : z.val + count < height := by omega
        have cellBound := Nat.lt_of_lt_of_le bound fits
        have notPin := noneAbove (z.val + count) (by omega) bound
        cases cell : col ⟨z.val + count, cellBound⟩ with
        | empty => simp [core, filled, bound, cell]
        | N => simp [core, filled, bound, cell]
        | C => simp [core, filled, bound, cell]
        | P => exact (notPin (by simpa [columnRole, cellBound] using cell)).elim
      have coreMade := pin_prefix_column_spatialMake (positive := positive) core (height - count) count
        (by change 0 < top.val + 1 - count; omega) (by omega) full
        (fun z above => by simp [core, show ¬ z.val + count < height by omega])
      have eq : pinPrefixColumn core count = filled := by
        funext z
        by_cases before : z.val < count
        · have cell : col z = .P := by simpa [columnRole, z.isLt] using bottom z.val before
          simp [pinPrefixColumn, before, filled, cell]
        · have back : z.val - count + count = z.val := by omega
          by_cases within : z.val < height
          · simp [pinPrefixColumn, before, core, back, within]
          · simp [pinPrefixColumn, before, core, back, within, filled, cap z (Nat.le_of_not_gt within)]
      rwa [eq] at coreMade
    apply erase_column_holes col filled height filledMade (by intro z; rfl) _ cap pins
    intro z within
    have zBound : z < H := by omega
    have nextBound : z + 1 < H := by omega
    constructor
    · rintro ⟨lower, gap⟩
      have hi : z + 1 < top.val := by
        change z + 1 < top.val + 1 at within
        apply Classical.byContradiction
        intro notLower
        have eq : z + 1 = top.val := by omega
        rw [eq, topRole] at gap; contradiction
      exact (bridge 0 z top.val (by omega) top.isLt ((atMain _).trans lower)
        ((atMain _).trans topRole) ⟨z + 1, by omega, hi, (atMain _).trans gap⟩).1 ((atMain _).trans gap)
    · rintro ⟨gap, upper⟩
      have lowerEmpty : col ⟨z,zBound⟩ = .empty := by simpa [columnRole, zBound] using gap
      have upperCrystal : col ⟨z + 1,nextBound⟩ = .C := by simpa [columnRole, nextBound] using upper
      exact under ⟨z + 1,nextBound⟩ (by simp) upperCrystal (by simpa using lowerEmpty)

private theorem fixed_origin (raw : Raw n Role) (H : Nat) {p : Site n}
    (fixed : p ∈ (stationaryGroups (adhesionGroups raw H)).flatten) :
    (p, p) ∈ settlement raw H [] := by
  obtain ⟨g, hg, hp⟩ := List.mem_flatten.mp fixed
  exact settlement_keeps_fixed raw H [] hg hp

private theorem fixed_of_grounded_subset (x : Skeleton c) (base : Skeleton c) (onGround : G base)
    (agrees : ∀ p ∈ occupied (Grid.raw .empty base) c.H,
      Grid.raw .empty x p = Grid.raw .empty base p)
    {p : Site c.n} (inside : p ∈ occupied (Grid.raw .empty base) c.H) :
    p ∈ (stationaryGroups (adhesionGroups (Grid.raw .empty x) c.H)).flatten := by
  let raw := Grid.raw Role.empty x
  have survives (u : Site c.n) (present : u ∈ occupied (Grid.raw .empty base) c.H) :
      u ∈ occupied raw c.H ∧ raw u = Grid.raw .empty base u := by
    obtain ⟨bound, live⟩ := (occupied_iff _ _ _).mp present
    exact ⟨(occupied_iff _ _ _).mpr ⟨bound, fun h => live ((agrees _ present).symm.trans h)⟩, agrees _ present⟩
  obtain ⟨g, hg, pg⟩ := adhesionGroups_cover raw c.H (survives p inside).1
  have path := group_reaches_of_walk raw c.H (·.z == 0) (grounded_walk_in base onGround raw c.H survives inside) hg pg
  exact List.mem_flatten.mpr ⟨g, supportReach_ground_stationary _ ((reach_iff _ _ _ _).mpr path), pg⟩

-- When only one site is free to move, the previous-placement blocker case is stationary too.
private theorem ordinary_drop_origin (raw : Raw n Role) (H : Nat) (src : Site n) (d : Nat)
    (present : src ∈ occupied raw H) (ordinary : raw src = .N) (below : d < src.z)
    (empty : ∀ z, d ≤ z → z < src.z → raw ⟨z,src.q⟩ = .empty)
    (isolate : ∀ v ∈ occupied raw H, connected raw src v = false)
    (otherFixed : ∀ p ∈ occupied raw H, p ≠ src → p ∈ (stationaryGroups (adhesionGroups raw H)).flatten)
    (floor : d = 0 ∨ raw ⟨d - 1,src.q⟩ ≠ .empty) : (⟨d,src.q⟩, src) ∈ settlement raw H [] := by
  let fixed := (stationaryGroups (adhesionGroups raw H)).flatten
  have sourceBound := ((occupied_iff _ _ _).mp present).1
  have moving : src ∉ fixed := by
    intro stationary
    obtain ⟨g, stationary, inG⟩ := List.mem_flatten.mp stationary
    have hg := stationaryGroups_subset _ stationary
    have onlySource (p : Site n) (hp : p ∈ g) : p = src := by
      have path := adhesionGroups_connectedIn raw H hg inG hp
      cases path with
      | seed _ eq => exact (of_decide_eq_true eq).symm
      | step _ edge tail => rw [isolate _ (reaches_domain tail)] at edge; contradiction
    rcases stationaryGroups_supported _ stationary with ground | ⟨other, ho, _, support⟩
    · obtain ⟨p, hp, hp0⟩ := List.any_eq_true.mp ground
      rw [onlySource _ hp] at hp0
      have : src.z = 0 := beq_iff_eq.mp hp0
      omega
    · obtain ⟨p, hp, someSupport⟩ := List.any_eq_true.mp support
      rw [onlySource _ hp] at someSupport
      obtain ⟨v, hv, step⟩ := List.any_eq_true.mp someSupport
      obtain ⟨col, row⟩ := Bool.and_eq_true_iff.mp step
      have sameQ : v.q = src.q := (beq_iff_eq.mp col).symm
      have sameZ : v.z = src.z - 1 := by have h : src.z = v.z + 1 := beq_iff_eq.mp row; omega
      have live := (occupied_iff raw H v).mp (adhesionGroups_occupied raw H (stationaryGroups_subset _ ho) hv)
      have ev : v = ⟨v.z, src.q⟩ := by cases v; simp_all
      exact live.2 (ev.symm ▸ empty v.z (by omega) (by omega))
  obtain ⟨dest, hit⟩ := settlement_noncrystal_origin raw H [] present (by simp [ordinary]) (by simp)
  have col := settlement_column raw H [] hit
  have nonascending := settlement_nonascending raw H [] hit
  have destLower : d ≤ dest.z := by
    rcases floor with rfl | support
    · omega
    let v : Site n := ⟨d - 1, src.q⟩
    have live : v ∈ occupied raw H := (occupied_iff _ _ _).mpr ⟨by dsimp [v]; omega, support⟩
    have less : v.z < src.z := by dsimp [v]; omega
    have different : v ≠ src := by intro eq; have := congrArg Site.z eq; omega
    have p := fixed_origin raw H (otherFixed v live different)
    have order := settlement_ordered raw H [] (v, v) p (dest, src) hit rfl less
    change d - 1 < dest.z at order
    omega
  have destUpper : dest.z ≤ d := by
    by_cases pos : 0 < dest.z
    · have parts := hit
      change (dest, src) ∈ _ ++ _ at parts
      rcases List.mem_append.mp parts with stay | move
      · obtain ⟨v, hv, eq⟩ := List.mem_map.mp stay
        cases eq
        exact (moving hv).elim
      · rcases lands_support fixed _ [] move pos with none | ⟨g, hg, _, _, u, hu, v, sameQ, step, block⟩
        · simp at none
        obtain ⟨_, _, inBlock⟩ := movingLayers_member raw H fixed hg
        obtain ⟨uLive, uFree⟩ := List.mem_filter.mp (inBlock u hu).2
        have uMoving : u ∉ fixed := by simpa using (Bool.and_eq_true_iff.mp uFree).1
        have uSource : u = src := by
          apply Classical.byContradiction
          intro apart
          exact uMoving (otherFixed u uLive apart)
        rw [uSource] at sameQ
        have vLow : v.z < src.z := by omega
        have vLive : v ∈ occupied raw H := by
          rcases block with hv | ⟨origin, atFloor⟩
          · obtain ⟨f, hf, vf⟩ := List.mem_flatten.mp hv
            exact adhesionGroups_occupied raw H (stationaryGroups_subset _ hf) vf
          · have blockerPair : (v, origin) ∈ settlement raw H [] := List.mem_append_right _ atFloor
            have originLive := settlement_preserves_occupied_source raw H blockerPair
            have other : origin ≠ src := by
              intro eq; subst origin
              have := congrArg Site.z (settlement_unique_destination raw H [] blockerPair hit)
              omega
            exact (settlement_unique_destination raw H [] (fixed_origin raw H (otherFixed origin originLive other)) blockerPair) ▸ originLive
        have ev : v = ⟨v.z, src.q⟩ := by cases v; simp_all
        rw [ev] at vLive
        have noFloor := ((occupied_iff _ _ _).mp vLive).2
        by_cases above : d < dest.z
        · exact (noFloor (empty v.z (by omega) vLow)).elim
        · omega
    · omega
  have eq : dest = ⟨d,src.q⟩ := by
    cases dest with
    | mk z q =>
      change z ≤ d at destUpper
      change d ≤ z at destLower
      rw [Site.mk.injEq]
      exact ⟨Nat.le_antisymm destUpper destLower, col⟩
  simpa only [eq] using hit

private theorem spatialF_eq_of_placement (x y : Skeleton c)
    (forward : ∀ p ∈ occupied (Grid.raw .empty x) c.H, ∃ d,
      (d,p) ∈ settlement (Grid.raw .empty x) c.H [] ∧ Grid.raw .empty y d = Grid.raw .empty x p)
    (back : ∀ d ∈ occupied (Grid.raw .empty y) c.H, ∃ p,
      (d,p) ∈ settlement (Grid.raw .empty x) c.H [] ∧ Grid.raw .empty y d = Grid.raw .empty x p) :
    spatialF x = y := by
  funext z q
  let d : Site c.n := ⟨z.val,q⟩
  let a := Grid.raw Role.empty (spatialF x)
  let b := Grid.raw Role.empty y
  suffices eq : a d = b d by simpa [a, b, d, Grid.raw, z.isLt] using eq
  by_cases live : a d = .empty
  · rw [live]
    apply Eq.symm
    apply Classical.byContradiction
    intro target
    obtain ⟨p, pair, role⟩ := back d ((occupied_iff _ _ _).mpr ⟨z.isLt, target⟩)
    exact target (role.trans ((spatialF_read_origin x pair).2.symm.trans live))
  · obtain ⟨p, pair⟩ := collapse_has_origin c (Grid.raw .empty x) c.H
      ((occupied_iff _ _ _).mpr ⟨z.isLt, live⟩)
    obtain ⟨other, lands, role⟩ := forward p (settlement_preserves_occupied_source _ _ pair)
    rw [settlement_unique_destination _ _ _ lands pair] at role
    exact (spatialF_read_origin x pair).2.trans role.symm

private theorem spatialF_rotate (x : Skeleton c) (k : Nat) :
    spatialF (rotate x k) = rotate (spatialF x) k := by
  symm
  apply collapse_rotate
  rintro ⟨z,q⟩
  by_cases bound : z < c.H
  · simp only [Grid.raw, bound, dite_true]
    change x ⟨z,bound⟩ (unturnCol (turnCol q k) k) = x ⟨z,bound⟩ q
    rw [unturn_turn]
  · simp [Grid.raw, bound]

/-- Move the ordinary cell at `src` down into the empty site `dst`. -/
def dropColumn (col : Fin H → Role) (src dst : Nat) (z : Fin H) : Role :=
  if z.val = dst then .N else if z.val = src then .empty else col z

private theorem withPillar_pins {positive : 0 < H} (col : Fin H → Role)
    (made : SpatialMake (withPillar positive col 1)) :
    ∀ z, 0 < z.val → col z = .P →
      col ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ ≠ .empty := by
  intro z above pin
  have fit : z.val - 1 < H := Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt
  have eq : z.val - 1 + 1 = z.val := by omega
  have support := (supportedPins_iff _ _).mp (spatialMake_supportedPins _ made) (z.val - 1) fit 0
  rw [eq] at support
  have live := support (by simpa [Grid.raw, z.isLt, withPillar, withHelper] using pin) z.isLt
  simpa [Grid.raw, fit, withPillar, withHelper] using live

/-- A single pin slot releases one ordinary cell; every other cell stays at its original height. -/
theorem weak_drop_spatialMake {positive : 0 < H} (col : Fin H → Role) (s d : Fin H)
    (made : SpatialMake (withPillar positive col 1)) (drop : d.val < s.val) (source : col s = .N)
    (gap : ∀ z, d.val ≤ z.val → z.val < s.val → col z = .empty)
    (floor : d.val = 0 ∨ col ⟨d.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.isLt⟩ ≠ .empty)
    (noUpperPin : ∀ z, z.val = s.val + 1 → col z ≠ .P) :
    SpatialMake (withPillar positive (dropColumn col s.val d.val) 1) := by
  let slot (z : Fin H) : Role := if z.val = s.val then .P else .N
  let without (z : Fin H) : Role := if z.val = s.val then .empty else col z
  let target := dropColumn col s.val d.val
  let x := withHelper positive col slot 3
  let base := withHelper positive without slot 3
  let y := withHelper positive target slot 3
  let src : Site 4 := ⟨s.val,0⟩
  let dst : Site 4 := ⟨d.val,0⟩
  let raw := Grid.raw Role.empty x
  let old := Grid.raw Role.empty base
  let out := Grid.raw Role.empty y
  have groundLive (z : Fin H) : slot z ≠ .empty := by unfold slot; split <;> decide
  have support (z : Fin H) (above : 0 < z.val) (cell : col z = .P) :
      z.val - 1 ≠ s.val ∧ col ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ ≠ .empty := by
    refine ⟨?_, withPillar_pins col made z above cell⟩
    intro eq
    exact noUpperPin z (by omega) cell
  have keepPins (z : Fin H) (above : 0 < z.val) (cell : without z = .P) :
      without ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ ≠ .empty := by
    by_cases atSrc : z.val = s.val
    · simp [without, atSrc] at cell
    · obtain ⟨diff, live⟩ := support z above (by simpa [without, atSrc] using cell)
      simpa [without, diff] using live
  have targetPins (z : Fin H) (above : 0 < z.val) (cell : target z = .P) :
      target ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ ≠ .empty := by
    by_cases atDst : z.val = d.val
    · simp [target, dropColumn, atDst] at cell
    by_cases atSrc : z.val = s.val
    · simp only [target, dropColumn, ite_eq_right atDst, ite_eq_left atSrc] at cell
      contradiction
    simp only [target, dropColumn, ite_eq_right atDst, ite_eq_right atSrc] at cell
    obtain ⟨diff, live⟩ := support z above cell
    by_cases arrive : z.val - 1 = d.val <;> simp [target, dropColumn, arrive, diff, live]
  have baseGround := withHelper_grounded (positive := positive) without slot 3 (Or.inr rfl) groundLive (by
    intro z live _
    by_cases h : z.val = s.val <;> simp [slot, without, h] at live ⊢) keepPins
  have atMain (h : Nat) (bound : h < H) : raw ⟨h,0⟩ = col ⟨h,bound⟩ := by
    simp [raw, x, Grid.raw, bound, withHelper]
  have atSrc : raw src = .N := by simpa [src, atMain _ s.isLt] using source
  have anyRead (p : Site 4) (bound : p.z < H) : old p = if p = src then .empty else raw p := by
    rcases p with ⟨z,q⟩
    by_cases main : q = 0 <;> by_cases row : z = s.val <;>
      simp [old, base, raw, x, Grid.raw, bound, withHelper, without, src, main, row]
  have otherFixed (p : Site 4) (live : p ∈ occupied raw H) (diff : p ≠ src) :
      p ∈ (stationaryGroups (adhesionGroups raw H)).flatten := by
    refine fixed_of_grounded_subset x base baseGround ?_ ?_
    · intro u hu
      obtain ⟨bound, live⟩ := (occupied_iff _ _ _).mp hu
      change old u ≠ .empty at live
      change raw u = old u
      by_cases atSrc : u = src
      · exact (live (by rw [anyRead u bound, ite_eq_left atSrc])).elim
      · rw [anyRead u bound, ite_eq_right atSrc]
    · obtain ⟨bound, present⟩ := (occupied_iff _ _ _).mp live
      apply (occupied_iff old H p).mpr
      exact ⟨bound, by simpa [anyRead p bound, diff] using present⟩
  have isolated (p : Site 4) (live : p ∈ occupied raw H) : connected raw src p = false := by
    rcases p with ⟨z,q⟩
    obtain ⟨bound, live⟩ := (occupied_iff _ _ _).mp live
    rcases fin4_cases q with rfl | rfl | rfl | rfl
    · simp [connected, atSrc, src, ringAdjacent]
    · simp [raw, x, Grid.raw, withHelper, bound] at live
    · simp [raw, x, Grid.raw, withHelper, bound] at live
    · by_cases same : z = s.val
      · subst z; simp [connected, atSrc, src, raw, x, Grid.raw, withHelper, slot, s.isLt]
      · simp [connected, atSrc, src, Ne.symm same]
  have pushed : (dst,src) ∈ settlement raw H [] := by
    refine ordinary_drop_origin raw H src d.val ((occupied_iff _ _ _).mpr ⟨s.isLt, by simp [atSrc]⟩) atSrc drop
      ?_ isolated otherFixed ?_
    · intro z lower upper
      have fit : z < H := Nat.lt_trans upper s.isLt
      rw [atMain z fit]
      exact gap ⟨z,fit⟩ lower upper
    · rcases floor with ground | floor
      · exact Or.inl ground
      · have bound : d.val - 1 < H := Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.isLt
        exact Or.inr (by simpa [src, atMain _ bound] using floor)
  have readDst : out dst = .N := by simp [out, y, dst, Grid.raw, withHelper, target, dropColumn, d.isLt]
  have readSrc : out src = .empty := by
    simp [out, y, src, Grid.raw, withHelper, target, dropColumn, s.isLt, Nat.ne_of_gt drop]
  have emptyDst : raw dst = .empty := by
    simpa [dst, atMain _ d.isLt] using gap d (Nat.le_refl _) drop
  have unchanged (p : Site 4) (bound : p.z < H) (apart : p ≠ src) (away : p ≠ dst) : out p = raw p := by
    rcases p with ⟨z,q⟩
    by_cases main : q = 0
    · subst q
      have rowSrc : z ≠ s.val := by simpa [src] using apart
      have rowDst : z ≠ d.val := by simpa [dst] using away
      simp [out, y, raw, x, Grid.raw, bound, withHelper, target, dropColumn, rowSrc, rowDst]
    · simp [out, y, raw, x, Grid.raw, bound, withHelper, main]
  have settled : spatialF x = y := by
    apply spatialF_eq_of_placement x y
    · intro p live
      by_cases hit : p = src
      · subst p; exact ⟨dst, pushed, readDst.trans atSrc.symm⟩
      · have bound := ((occupied_iff _ _ _).mp live).1
        have apart : p ≠ dst := by intro eq; subst p; exact ((occupied_iff _ _ _).mp live).2 emptyDst
        exact ⟨p, fixed_origin raw H (otherFixed p live hit), unchanged p bound hit apart⟩
    · intro p live
      by_cases hit : p = dst
      · subst p; exact ⟨src, pushed, readDst.trans atSrc.symm⟩
      · obtain ⟨bound, material⟩ := (occupied_iff _ _ _).mp live
        have apart : p ≠ src := by intro eq; subst p; exact material readSrc
        have read := unchanged p bound apart hit
        have live' : p ∈ occupied raw H := (occupied_iff _ _ _).mpr ⟨bound, fun eq => material (read.trans eq)⟩
        exact ⟨p, fixed_origin raw H (otherFixed p live' apart), read⟩
  let a := withPillar positive col 1
  let b := columnGrid positive slot 3
  let joined : Skeleton ⟨4,H,by decide,positive⟩ := fun z q => if q = 3 then slot z else a z q
  have bm : SpatialMake b := np_pillar_spatialMake slot 3 (by intro z; unfold slot; split <;> decide)
    ⟨⟨0,positive⟩, groundLive _⟩ (fun z _ _ => groundLive _)
  have joinedMade : SpatialMake joined := by
    apply make_from_join a b joined made bm 0
    · intro z q outside; rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
        simp [a, rotate, withPillar, withHelper, Side.keeps] at outside ⊢
    · intro z q outside; rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
        simp [b, rotate, columnGrid, Side.keeps] at outside ⊢
    · funext z q; rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
        simp [joined, a, b, rotate, mergeHalves, columnGrid, withPillar, withHelper, Side.keeps]
  have cutMade : SpatialMake y := by
    refine cut_rotated_settled_made joined y joinedMade ⟨⟨0,positive⟩,3,?_⟩ 1 ?_ ?_
    · simpa [y, withHelper, spatial] using groundLive ⟨0,positive⟩
    · have half : columnHalf (rotate joined 1) .front = rotate x 1 := by
        funext z q; rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
          simp [joined, a, x, rotate, columnHalf, withPillar, withHelper, Side.keeps]
      rw [half, spatialF_rotate, settled]
    · intro z q crystal; rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
        simp [joined, a, rotate, withPillar, withHelper, Side.keeps] at crystal ⊢
  have ordinaryMade : SpatialMake (columnGrid positive (fun _ => .N) 1) :=
    np_pillar_spatialMake _ 1 (by simp) ⟨⟨0,positive⟩, by simp⟩ (by simp)
  exact replace_helper_spatialMake target slot (fun _ => .N) 3 (Or.inr rfl)
    (by intro z; unfold slot; split <;> decide) cutMade ordinaryMade
    (by
      have eq : rotate (withPillar positive target 1) 0 = withPillar positive target 1 := by
        funext z q
        unfold rotate
        have pos : q.val % 4 = q.val := Nat.mod_eq_of_lt q.isLt
        simp [pos]
      change Stable (rotate (withPillar positive target 1) 0)
      rw [eq]
      exact grounded_stable _ (withPillar_grounded target 1 (Or.inl rfl) targetPins))

/-- The upper three crystal sites and the neighboring ordinary–pin–ordinary ring. -/
def pinRingSites (t : Nat) : List (Site 4) :=
  [⟨t,0⟩, ⟨t + 1,0⟩, ⟨t + 2,0⟩, ⟨t,3⟩, ⟨t + 1,3⟩, ⟨t + 2,3⟩]

private theorem pin_ring_closed (raw : Raw 4 Role) (t : Nat) (fits : t + 2 < H)
    (c₀ : raw ⟨t,0⟩ = .C) (c₁ : raw ⟨t + 1,0⟩ = .C) (c₂ : raw ⟨t + 2,0⟩ = .C)
    (n₀ : raw ⟨t,3⟩ = .N) (pin₁ : raw ⟨t + 1,3⟩ = .P) (n₂ : raw ⟨t + 2,3⟩ = .N) :
    SupportClosed raw H (pinRingSites t) := by
  let S := pinRingSites t
  let seed := supportSeed raw true
  have main0 : (⟨t,0⟩ : Site 4) ∈ S := by simp [S, pinRingSites]
  have main1 : (⟨t + 1,0⟩ : Site 4) ∈ S := by simp [S, pinRingSites]
  have main2 : (⟨t + 2,0⟩ : Site 4) ∈ S := by simp [S, pinRingSites]
  have help0 : (⟨t,3⟩ : Site 4) ∈ S := by simp [S, pinRingSites]
  have help1 : (⟨t + 1,3⟩ : Site 4) ∈ S := by simp [S, pinRingSites]
  have help2 : (⟨t + 2,3⟩ : Site 4) ∈ S := by simp [S, pinRingSites]
  have atPin : Reaches S (supportWalk raw) seed ⟨t + 1,3⟩ := .seed help1 (by simp [seed, supportSeed, pin₁])
  have atHelperTop : Reaches S (supportWalk raw) seed ⟨t + 2,3⟩ :=
    .step help2 (Bool.or_eq_true_iff.mpr (Or.inr (by simp [lowerStep]))) atPin
  have atTop : Reaches S (supportWalk raw) seed ⟨t + 2,0⟩ :=
    .step main2 (Bool.or_eq_true_iff.mpr (Or.inl (by simp [connected, c₂, n₂, ringAdjacent]))) atHelperTop
  have atCenter : Reaches S (supportWalk raw) seed ⟨t + 1,0⟩ :=
    .step main1 (Bool.or_eq_true_iff.mpr (Or.inl (by simp [connected, c₁, c₂]))) atTop
  have atBottom : Reaches S (supportWalk raw) seed ⟨t,0⟩ :=
    .step main0 (Bool.or_eq_true_iff.mpr (Or.inl (by simp [connected, c₀, c₁]))) atCenter
  have atHelperBottom : Reaches S (supportWalk raw) seed ⟨t,3⟩ :=
    .step help0 (Bool.or_eq_true_iff.mpr (Or.inl (by simp [connected, c₀, n₀, ringAdjacent]))) atBottom
  have height (p : Site 4) (mem : p ∈ S) : p.z < H := by
    simp only [S, pinRingSites, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.lt_of_le_of_lt (by simp <;> omega) fits
  have closed : SupportClosed raw H S := by
    constructor
    · intro p mem
      refine (occupied_iff _ _ _).mpr ⟨height p mem, ?_⟩
      simp only [S, pinRingSites, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [c₀, c₁, c₂, n₀, pin₁, n₂]
    · intro p mem
      simp only [S, pinRingSites, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact atBottom
      · exact atCenter
      · exact atTop
      · exact atHelperBottom
      · exact atPin
      · exact atHelperTop
    · intro p mem role _
      simp only [S, pinRingSites, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> try simp [c₀, c₁, c₂, n₀, n₂] at role
      simpa using help0
  exact closed

/-- The six-cell ring stays put even if settlement starts with no material below it. -/
theorem pin_ring_fixed {positive : 0 < H} (raw : Raw 4 Role) (t : Nat) (fits : t + 2 < H)
    (c₀ : raw ⟨t,0⟩ = .C) (c₁ : raw ⟨t + 1,0⟩ = .C) (c₂ : raw ⟨t + 2,0⟩ = .C)
    (n₀ : raw ⟨t,3⟩ = .N) (pin₁ : raw ⟨t + 1,3⟩ = .P) (n₂ : raw ⟨t + 2,3⟩ = .N) :
    let c : Config := ⟨4,H,by decide,positive⟩
    ∀ p ∈ pinRingSites t, Grid.raw .empty (collapse c .empty id raw H) p = raw p := by
  have ring := pin_ring_closed raw t fits c₀ c₁ c₂ n₀ pin₁ n₂
  exact (collapse_preserves_support_subset ⟨4,H,by decide,positive⟩ raw H _ ring
    (fun p mem => ((occupied_iff _ _ _).mp (ring.occupied p mem)).1)).2

/-- A row schedule is exact when earlier placements clear it and each moving block has an anchor.
An anchor may itself have landed earlier. The anchor column can differ from the source column
when a direct adhesion edge joins the two moving cells. -/
theorem settlement_follows_row_schedule (raw : Raw n Role) (H : Nat) (rowAt : Nat → Nat)
    (ordinary : ∀ p ∈ occupied raw H,
      p ∉ (stationaryGroups (adhesionGroups raw H)).flatten → raw p ≠ .C)
    (clear : ∀ p ∈ occupied raw H, p ∉ (stationaryGroups (adhesionGroups raw H)).flatten →
      ∀ b ∈ occupied raw H, b.q = p.q → b.z < p.z →
        (if b ∈ (stationaryGroups (adhesionGroups raw H)).flatten then b.z else rowAt b.z) < rowAt p.z)
    (anchored : ∀ p ∈ occupied raw H, p ∉ (stationaryGroups (adhesionGroups raw H)).flatten →
      0 < rowAt p.z →
      ∃ u ∈ occupied raw H, u ∉ (stationaryGroups (adhesionGroups raw H)).flatten ∧ u.z = p.z ∧
        (u = p ∨ connected raw u p = true) ∧
        ∃ b ∈ occupied raw H, b.q = u.q ∧ b.z < u.z ∧
          (if b ∈ (stationaryGroups (adhesionGroups raw H)).flatten then b.z else rowAt b.z) + 1 = rowAt p.z)
    {p : Site n} (live : p ∈ occupied raw H) :
    (⟨if p ∈ (stationaryGroups (adhesionGroups raw H)).flatten then p.z else rowAt p.z, p.q⟩,p) ∈
      settlement raw H [] := by
  let fixed := (stationaryGroups (adhesionGroups raw H)).flatten
  let finalRow (b : Site n) := if b ∈ fixed then b.z else rowAt b.z
  change (⟨finalRow p,p.q⟩,p) ∈ settlement raw H []
  have fixedLive {p : Site n} (mem : p ∈ fixed) : p ∈ occupied raw H := by
    obtain ⟨g,hg,hp⟩ := List.mem_flatten.mp mem
    exact adhesionGroups_occupied _ _ (stationaryGroups_subset _ hg) hp
  have transfer (k : Nat) (p : Site n) (row : p.z = k) (present : p ∈ occupied raw H) :
      (⟨finalRow p,p.q⟩,p) ∈ settlement raw H [] := by
    induction k using Nat.strongRecOn generalizing p with
    | ind k ih =>
      by_cases stationary : p ∈ fixed
      · simpa [finalRow, stationary] using fixed_origin raw H stationary
      have lowerPair (b : Site n) (mem : b ∈ occupied raw H) (earlier : b.z < k) :
          (⟨finalRow b,b.q⟩,b) ∈ settlement raw H [] := ih b.z earlier b rfl mem
      have lateBound (s d : Site n) (same : s.z = k) (free : s ∉ fixed)
          (landed : (d,s) ∈ settlement raw H []) : d.z ≤ rowAt k := by
        by_cases positive : 0 < d.z
        · have split := landed
          change (d,s) ∈ _ ++ _ at split
          rcases List.mem_append.mp split with old | move
          · obtain ⟨v,hv,eq⟩ := List.mem_map.mp old
            cases eq
            exact (free hv).elim
          · rcases lands_support fixed _ [] move positive with impossible | ⟨g,hg,sg,puts,u,ug,b,align,level,floor⟩
            · simp at impossible
            obtain ⟨_,_,layer⟩ := movingLayers_member raw H fixed hg
            have rowU : u.z = k := (layer _ ug).1.trans ((layer _ sg).1.symm.trans same)
            obtain ⟨uLive,uTest⟩ := List.mem_filter.mp (layer _ ug).2
            have uFree : u ∉ fixed := by simpa using (Bool.and_eq_true_iff.mp uTest).1
            rcases floor with stable | ⟨origin,earlier⟩
            · have below : b.z < u.z := by
                have nonascending := settlement_nonascending raw H [] landed
                omega
              have room := clear u uLive uFree b (fixedLive stable) align.symm below
              dsimp [finalRow] at *
              simp only [show b ∈ (stationaryGroups (adhesionGroups raw H)).flatten from stable, ite_true, rowU] at room
              omega
            · have bPair : (b,origin) ∈ settlement raw H [] := List.mem_append_right _ earlier
              have uPair : (⟨d.z,u.q⟩,u) ∈ settlement raw H [] := List.mem_append_right _ (puts _ ug)
              have before := settlement_reflects_column_order raw H [] bPair uPair align.symm (by dsimp; omega)
              have originLive := settlement_preserves_occupied_source _ _ bPair
              have sameCol := (settlement_column _ _ _ bPair).symm.trans align.symm
              have room := clear u uLive uFree origin originLive sameCol before
              have eq := congrArg Site.z (settlement_unique_destination _ _ _ (lowerPair origin originLive (by omega)) bPair)
              change finalRow origin = b.z at eq
              change finalRow origin < rowAt u.z at room
              rw [rowU] at room
              omega
        · omega
      obtain ⟨dest,hit⟩ := settlement_noncrystal_origin raw H [] present (ordinary _ present stationary) (by simp)
      have upper := lateBound p dest row stationary hit
      have lower : rowAt k ≤ dest.z := by
        by_cases positive : 0 < rowAt k
        · obtain ⟨u,uLive,uFree,uRow,bond,b,bLive,bCol,bLow,anchor⟩ :=
            anchored p present stationary (by rwa [row])
          have aligned : u.z = k := uRow.trans row
          have bPair := lowerPair b bLive (by omega)
          obtain ⟨to,placed⟩ := settlement_noncrystal_origin raw H [] uLive (ordinary _ uLive uFree) (by simp)
          have high := lateBound u to aligned uFree placed
          have low := settlement_ordered raw H [] _ bPair _ placed bCol bLow
          change finalRow b < to.z at low
          change finalRow b + 1 = rowAt p.z at anchor
          rw [row] at anchor
          have exactRow : to.z = rowAt k := by omega
          rcases bond with rfl | link
          · have eq := congrArg Site.z (settlement_unique_destination raw H [] placed hit)
            omega
          have split := placed
          change (to,u) ∈ _ ++ _ at split
          rcases List.mem_append.mp split with past | move
          · obtain ⟨v,hv,eq⟩ := List.mem_map.mp past
            cases eq
            exact (uFree hv).elim
          · rcases lands_support fixed _ [] move (by omega) with impossible | ⟨g,hg,ug,puts,_⟩
            · simp at impossible
            obtain ⟨z,_,group⟩ := List.mem_flatMap.mp hg
            let band := ((occupied raw H).filter (fun v => !fixed.contains v && raw v != .C)).filter (·.z == z)
            have insideU := components_subset band (connected raw) group ug
            have rowZ : u.z = z := beq_iff_eq.mp (List.mem_filter.mp insideU).2
            have insideP : p ∈ band := List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨present,
              by simp [stationary, ordinary _ present stationary]⟩, by simp [← uRow, rowZ]⟩
            obtain ⟨seed,_,rfl⟩ := components_seed band (connected raw) group
            have path := (reach_iff _ _ _ _).mp ug
            have pg := (reach_iff _ _ _ _).mpr (.step insideP (connected_symmetric raw u p ▸ link) path)
            have also : (⟨to.z,p.q⟩,p) ∈ settlement raw H [] := List.mem_append_right _ (puts _ pg)
            have eq := congrArg Site.z (settlement_unique_destination _ _ _ also hit)
            change to.z = dest.z at eq
            omega
        · omega
      have eq : dest = ⟨finalRow p,p.q⟩ := by
        cases dest with
        | mk z q =>
          rw [Site.mk.injEq]
          exact ⟨by simp [finalRow, stationary, row]; exact Nat.le_antisymm upper lower, settlement_column _ _ _ hit⟩
      exact eq ▸ hit
  exact transfer p.z p rfl live

/-- The helper exposed by cutting the trigger, before gravity acts. -/
def ringReleasedHelper (s t : Nat) (z : Fin H) : Role :=
  if z.val + 1 = s then .empty else if z.val = t + 1 then .P else .N

/-- The main source and the section of helper below the retained ring. -/
def ringMovingSite (s t : Nat) (p : Site 4) : Prop :=
  (p.q = 0 ∧ p.z = s) ∨ (p.q = 3 ∧ s ≤ p.z ∧ p.z < t)

instance (s t : Nat) : DecidablePred (ringMovingSite s t) := fun p => by
  unfold ringMovingSite
  infer_instance

/-- Exact landing once the released helper section is the moving part of the input. -/
theorem ring_drop_placements_of_fixed {positive : 0 < H} (col : Fin H → Role) (s t : Nat)
    (above : 0 < s) (below : s < t) (fits : t + 2 < H)
    (source : col ⟨s, by omega⟩ = .N) (gap : col ⟨s - 1, by omega⟩ = .empty)
    (fixedSpec : let raw := Grid.raw .empty (withHelper positive col (ringReleasedHelper s t) 3)
      ∀ p ∈ occupied raw H, p ∈ (stationaryGroups (adhesionGroups raw H)).flatten ↔ ¬ ringMovingSite s t p) :
    let raw := Grid.raw .empty (withHelper positive col (ringReleasedHelper s t) 3)
    ∀ p ∈ occupied raw H, ∀ d : Site 4,
      d.z = (if ringMovingSite s t p then p.z - 1 else p.z) → d.q = p.q →
      (d,p) ∈ settlement raw H [] := by
  let raw := Grid.raw Role.empty (withHelper positive col (ringReleasedHelper s t) 3)
  let fixed := (stationaryGroups (adhesionGroups raw H)).flatten
  let active := ringMovingSite s t
  have main (z : Nat) (bound : z < H) : raw ⟨z,0⟩ = col ⟨z,bound⟩ := by
    simp [raw, Grid.raw, bound, withHelper]
  have assist (z : Nat) (bound : z < H) : raw ⟨z,3⟩ = ringReleasedHelper s t ⟨z,bound⟩ := by
    simp [raw, Grid.raw, bound, withHelper]
  have noGap (p : Site 4) (mem : p ∈ occupied raw H) (colEq : p.q = 0 ∨ p.q = 3) : p.z ≠ s - 1 := by
    rcases p with ⟨z,q⟩
    obtain ⟨bound, role⟩ := (occupied_iff _ _ _).mp mem
    intro eq
    change z = s - 1 at eq
    subst z
    rcases colEq with mainCol | sideCol
    · change q = 0 at mainCol; subst q; exact role ((main _ bound).trans gap)
    · change q = 3 at sideCol; subst q
      exact role (by rw [assist _ bound]; simp [ringReleasedHelper, Nat.sub_add_cancel (show 1 ≤ s by omega)])
  have movingN (p : Site 4) (moving : active p) : raw p = .N := by
    rcases p with ⟨z,q⟩
    rcases moving with ⟨eq,r⟩ | ⟨eq,lower,upper⟩
    · change q = 0 at eq; change z = s at r; subst q; subst z
      exact (main s (by omega)).trans source
    · change q = 3 at eq; subst q
      rw [assist z (by change z < t at upper; omega)]
      have h : z + 1 ≠ s := by change s ≤ z at lower; omega
      have cap : z ≠ t + 1 := by change z < t at upper; omega
      simp [ringReleasedHelper, h, cap]
  change ∀ p ∈ occupied raw H, ∀ d : Site 4,
    d.z = (if ringMovingSite s t p then p.z - 1 else p.z) → d.q = p.q → (d,p) ∈ settlement raw H []
  intro p live d row colEq
  have scheduled : (⟨if p ∈ fixed then p.z else p.z - 1,p.q⟩,p) ∈ settlement raw H [] := by
    apply settlement_follows_row_schedule raw H (· - 1) _ _ _ live
    · intro r hr free
      have act : active r := Classical.byContradiction fun no => free ((fixedSpec r hr).mpr no)
      simp [movingN r act]
    · intro r hr free b hb colEq belowRow
      have act : active r := Classical.byContradiction fun no => free ((fixedSpec r hr).mpr no)
      rcases act with ⟨q0,atS⟩ | ⟨q3,low,high⟩
      · have skip := noGap b hb (Or.inl (colEq.trans q0))
        split <;> omega
      · have skip := noGap b hb (Or.inr (colEq.trans q3))
        by_cases highB : s ≤ b.z
        · have move : active b := Or.inr ⟨colEq.trans q3, highB, by omega⟩
          have freeB : b ∉ fixed := fun stay => (fixedSpec b hb).mp stay move
          rw [ite_eq_right freeB]
          omega
        · split <;> omega
    · intro r hr free raised
      have act : active r := Classical.byContradiction fun no => free ((fixedSpec r hr).mpr no)
      have zBand : s ≤ r.z ∧ r.z < t := by rcases act with ⟨_,atS⟩ | ⟨_,lo,hi⟩ <;> omega
      let u : Site 4 := ⟨r.z,3⟩
      have moveU : active u := Or.inr ⟨rfl,zBand.1,zBand.2⟩
      have liveU : u ∈ occupied raw H := (occupied_iff _ _ _).mpr ⟨by dsimp [u]; omega, by simp [movingN u moveU]⟩
      refine ⟨u,liveU,fun stay => (fixedSpec u liveU).mp stay moveU,rfl,?_,?_⟩
      · rcases act with ⟨q0,atS⟩ | ⟨q3,_,_⟩
        · right
          have together : ringAdjacent u.q r.q = true := by
            rw [q0]
            exact (show ringAdjacent (3 : Fin 4) 0 = true by decide +kernel)
          simp [connected, movingN u moveU, movingN r (Or.inl ⟨q0,atS⟩), u, together]
        · left; cases r; simp_all [u]
      · let b : Site 4 := ⟨if r.z = s then r.z - 2 else r.z - 1,3⟩
        have bound : b.z < H := by dsimp [b]; split <;> omega
        have h : b.z + 1 ≠ s := by dsimp [b]; split <;> omega
        have cap : b.z ≠ t + 1 := by dsimp [b]; split <;> omega
        have liveB : b ∈ occupied raw H := (occupied_iff _ _ _).mpr ⟨bound, by
          change raw ⟨b.z,3⟩ ≠ .empty
          simp [assist _ bound, ringReleasedHelper, h, cap]⟩
        refine ⟨b,liveB,rfl,by dsimp [u,b]; split <;> omega,?_⟩
        by_cases first : r.z = s
        · have notMoving : ¬ active b := by
            simp [active, ringMovingSite, b, first]
            omega
          rw [ite_eq_left ((fixedSpec b liveB).mpr notMoving)]
          simp [b, first]
          omega
        · have movingB : active b := Or.inr ⟨rfl, by simp [b,first]; omega, by simp [b,first]; omega⟩
          rw [ite_eq_right (fun stay => (fixedSpec b liveB).mp stay movingB)]
          simp [b,first]
          omega
  have eq : d = ⟨if p ∈ fixed then p.z else p.z - 1,p.q⟩ := by
    cases d with
    | mk z q =>
      rw [Site.mk.injEq]
      refine ⟨?_, colEq⟩
      by_cases moving : active p
      · have free : p ∉ fixed := fun stay => (fixedSpec p live).mp stay moving
        simpa [active, moving, free] using row
      · have stay : p ∈ fixed := (fixedSpec p live).mpr moving
        simpa [active, moving, stay] using row
  exact eq.symm ▸ scheduled

/-- After the trigger is removed, the ring and the lower pillar fix every site except the active strip. -/
theorem ring_released_fixed_iff {positive : 0 < H} (col : Fin H → Role) (s t : Nat)
    (above : 0 < s) (below : s < t) (fits : t + 2 < H)
    (source : col ⟨s, by omega⟩ = .N) (gap : col ⟨s - 1, by omega⟩ = .empty)
    (corridor : ∀ z, s < z.val → z.val < t → col z = .empty)
    (cap0 : col ⟨t, by omega⟩ = .C) (cap1 : col ⟨t + 1, by omega⟩ = .C)
    (cap2 : col ⟨t + 2, fits⟩ = .C)
    (pins : ∀ z, 0 < z.val → col z = .P →
      col ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ ≠ .empty) :
    let raw := Grid.raw .empty (withHelper positive col (ringReleasedHelper s t) 3)
    ∀ p ∈ occupied raw H, p ∈ (stationaryGroups (adhesionGroups raw H)).flatten ↔ ¬ ringMovingSite s t p := by
  let raw := Grid.raw Role.empty (withHelper positive col (ringReleasedHelper s t) 3)
  let groups := adhesionGroups raw H
  let fixed := (stationaryGroups groups).flatten
  let active := ringMovingSite s t
  let keep := (occupied raw H).filter fun p => decide (¬ active p)
  let seed := supportSeed raw true
  have main (z : Nat) (bound : z < H) : raw ⟨z,0⟩ = col ⟨z,bound⟩ := by
    simp [raw, Grid.raw, bound, withHelper]
  have assist (z : Nat) (bound : z < H) : raw ⟨z,3⟩ = ringReleasedHelper s t ⟨z,bound⟩ := by
    simp [raw, Grid.raw, bound, withHelper]
  have sideN (z : Nat) (bound : z < H) (gap : z + 1 ≠ s) (pin : z ≠ t + 1) : raw ⟨z,3⟩ = .N := by
    simp [assist z bound, ringReleasedHelper, gap, pin]
  have sideLive (z : Nat) (bound : z < H) (gap : z + 1 ≠ s) : raw ⟨z,3⟩ ≠ .empty := by
    rw [assist z bound]
    by_cases pin : z = t + 1
    · subst z; simp [ringReleasedHelper, gap]
    · simp [ringReleasedHelper, gap, pin]
  have columns (p : Site 4) (mem : p ∈ occupied raw H) : p.q = 0 ∨ p.q = 3 := by
    rcases p with ⟨z,q⟩
    obtain ⟨bound, live⟩ := (occupied_iff _ _ _).mp mem
    rcases fin4_cases q with rfl | rfl | rfl | rfl <;> simp [raw, Grid.raw, bound, withHelper] at live ⊢
  have mainRow (z : Nat) (bound : z < H) (live : raw ⟨z,0⟩ ≠ .empty) : z + 1 < s ∨ z = s ∨ t ≤ z := by
    by_cases eq : z = s - 1
    · subst z; exact (live ((main _ bound).trans gap)).elim
    by_cases mid : s < z ∧ z < t
    · exact (live ((main _ bound).trans (corridor ⟨z,bound⟩ mid.1 mid.2))).elim
    · omega
  have mainAtS : raw ⟨s,0⟩ = .N := (main _ (by omega)).trans source
  have atRing : SupportClosed raw H (pinRingSites t) := by
    apply pin_ring_closed raw t fits ((main _ (by omega)).trans cap0) ((main _ (by omega)).trans cap1)
      ((main _ fits).trans cap2) (sideN _ (by omega) (by omega) (by omega)) _ (sideN _ fits (by omega) (by omega))
    simp [assist _ (show t + 1 < H by omega), ringReleasedHelper, show t + 1 + 1 ≠ s by omega]
  have keepMem (p : Site 4) : p ∈ keep ↔ p ∈ occupied raw H ∧ ¬ active p := by simp [keep]
  have ringInKeep (p : Site 4) (mem : p ∈ pinRingSites t) : p ∈ keep := by
    refine (keepMem p).mpr ⟨atRing.occupied p mem, ?_⟩
    simp only [pinRingSites, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [active, ringMovingSite] <;> omega
  have down (p : Site 4) (mem : p ∈ keep) (z : Nat) (atZ : p.z = z + 1)
      (path : Reaches keep (supportWalk raw) seed ⟨z,p.q⟩) : Reaches keep (supportWalk raw) seed p :=
    .step mem (Bool.or_eq_true_iff.mpr (Or.inr (by simp [lowerStep, atZ]))) path
  have sideMem (z : Nat) (bound : z < H) (range : z + 1 < s ∨ t ≤ z) : (⟨z,3⟩ : Site 4) ∈ keep := by
    refine (keepMem _).mpr ⟨(occupied_iff _ _ _).mpr ⟨bound, sideLive z bound (by omega)⟩, ?_⟩
    simp [active, ringMovingSite]; omega
  have sidePath (z : Nat) (bound : z < H) (range : z + 1 < s ∨ t ≤ z) :
      Reaches keep (supportWalk raw) seed ⟨z,3⟩ := by
    induction z with
    | zero => exact .seed (sideMem 0 bound range) (by simp [seed, supportSeed])
    | succ z ih =>
      by_cases base : z + 1 = t
      · rw [base]
        exact reaches_map _ _ _ _ _ _ id ringInKeep (fun _ _ _ _ b => b)
          (fun u hu b => .seed (ringInKeep u hu) b)
          (atRing.paths _ (by simp [pinRingSites]))
      · exact down _ (sideMem _ bound range) z rfl (ih (by omega) (by omega))
  have mainPath (z : Nat) (bound : z < H) (live : raw ⟨z,0⟩ ≠ .empty) (notSrc : z ≠ s) :
      Reaches keep (supportWalk raw) seed ⟨z,0⟩ := by
    have own : (⟨z,0⟩ : Site 4) ∈ keep :=
      (keepMem _).mpr ⟨(occupied_iff _ _ _).mpr ⟨bound,live⟩, by simp [active, ringMovingSite, notSrc]⟩
    induction z with
    | zero => exact .seed own (by simp [seed, supportSeed])
    | succ z ih =>
      have under : z < H := by omega
      by_cases pin : raw ⟨z + 1,0⟩ = .P
      · have pinRole := (main _ bound).symm.trans pin
        have support := pins ⟨z + 1,bound⟩ (by simp) pinRole
        have belowLive : raw ⟨z,0⟩ ≠ .empty := by simpa [main z under] using support
        have notSrc' : z ≠ s := by
          intro eq; subst z
          have room : s + 1 = t ∨ s + 1 < t := by omega
          rcases room with atT | mid
          · change col ⟨s + 1,bound⟩ = .P at pinRole
            have eq : (⟨s + 1,bound⟩ : Fin H) = ⟨t,by omega⟩ := Fin.ext atT
            rw [eq, cap0] at pinRole; contradiction
          · rw [corridor ⟨s + 1,bound⟩ (by simp) mid] at pinRole; contradiction
        exact down _ own z rfl (ih under belowLive notSrc' ((keepMem _).mpr
          ⟨(occupied_iff _ _ _).mpr ⟨under,belowLive⟩, by simp [active, ringMovingSite, notSrc']⟩))
      · by_cases topPin : z + 1 = t + 1
        · rw [topPin]
          exact reaches_map _ _ _ _ _ _ id ringInKeep (fun _ _ _ _ b => b)
            (fun u hu b => .seed (ringInKeep u hu) b)
            (atRing.paths _ (by simp [pinRingSites]))
        · have range : z + 1 + 1 < s ∨ t ≤ z + 1 := by
            rcases mainRow _ bound live with low | atS | high
            · exact Or.inl low
            · exact (notSrc atS).elim
            · exact Or.inr high
          have side := sideN (z + 1) bound (by omega) topPin
          exact .step own (Bool.or_eq_true_iff.mpr (Or.inl (by simp [connected, live, pin, side, ringAdjacent])))
            (sidePath _ bound range)
  have closed : SupportClosed raw H keep := by
    constructor
    · intro p mem; exact ((keepMem p).mp mem).1
    · intro p mem
      obtain ⟨live,notActive⟩ := (keepMem p).mp mem
      rcases p with ⟨z,q⟩
      obtain ⟨bound,part⟩ := (occupied_iff _ _ _).mp live
      rcases columns _ live with mainQ | sideQ
      · change q = 0 at mainQ; subst q
        exact mainPath z bound part (fun eq => notActive (Or.inl ⟨rfl,eq⟩))
      · change q = 3 at sideQ; subst q
        have notMid : ¬(s ≤ z ∧ z < t) := fun h => notActive (Or.inr ⟨rfl,h⟩)
        have notGap : z + 1 ≠ s := by intro eq; exact part (by simp [assist z bound, ringReleasedHelper, eq])
        exact sidePath z bound (by dsimp at bound; omega)
    · intro p mem pin aboveGround
      obtain ⟨live,notActive⟩ := (keepMem p).mp mem
      rcases p with ⟨z,q⟩
      obtain ⟨bound,part⟩ := (occupied_iff _ _ _).mp live
      have under : z - 1 < H := by change z < H at bound; omega
      rcases columns _ live with mainQ | sideQ
      · change q = 0 at mainQ; subst q
        obtain ⟨prior,eq⟩ : ∃ prior, z = prior + 1 := ⟨z - 1,by change 0 < z at aboveGround; omega⟩
        subst z
        have role := (main _ bound).symm.trans pin
        have support := pins ⟨prior + 1,bound⟩ (by simp) role
        have lowerLive : raw ⟨prior,0⟩ ≠ .empty := by simpa [main _ (show prior < H by omega)] using support
        have past : prior ≠ s := by
          intro eq; subst prior
          by_cases atT : s + 1 = t
          · have h : (⟨s + 1,bound⟩ : Fin H) = ⟨t,by omega⟩ := Fin.ext atT
            rw [h, cap0] at role; contradiction
          · rw [corridor ⟨s + 1,bound⟩ (by simp) (show s + 1 < t by omega)] at role; contradiction
        simpa using reaches_domain (mainPath prior (by omega) lowerLive past)
      · change q = 3 at sideQ; subst q
        have atPin : z = t + 1 := by
          by_cases hole : z + 1 = s <;> by_cases eq : z = t + 1 <;>
            simp [assist z bound, ringReleasedHelper, hole, eq] at pin ⊢
        subst z
        simpa using sideMem t (by omega) (Or.inr (Nat.le_refl _))
  have noActiveFixed (k : Nat) : ∀ p : Site 4, p.z = k → active p → p ∉ fixed := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro p atK move mem
      obtain ⟨g,stationary,inG⟩ := List.mem_flatten.mp mem
      have hg := stationaryGroups_subset groups stationary
      have activeRow (u : Site 4) (inGroup : u ∈ g) : active u ∧ u.z = k := by
        have path := adhesionGroups_connectedIn raw H hg inGroup inG
        clear inGroup
        induction path with
        | seed _ eq => rw [of_decide_eq_true eq]; exact ⟨move,atK⟩
        | @step u v uMem contact trail prior =>
          obtain ⟨vActive,vRow⟩ := prior
          have vN : raw v = .N := by
            rcases v with ⟨z,q⟩
            rcases vActive with ⟨q0,zs⟩ | ⟨q3,lo,hi⟩
            · change q = 0 at q0; change z = s at zs; subst q; subst z; exact mainAtS
            · change q = 3 at q3; subst q
              change s ≤ z at lo; change z < t at hi
              exact sideN z (by omega) (by omega) (by omega)
          have bonds := contact
          simp [connected, vN, Bool.and_eq_true] at bonds
          have same : u.z = v.z := bonds.1.2
          refine ⟨?_, same.trans vRow⟩
          rcases columns u uMem with q0 | q3
          · obtain ⟨bound,alive⟩ := (occupied_iff _ _ _).mp uMem
            rcases u with ⟨z,q⟩; change q = 0 at q0; subst q
            have range : s ≤ z ∧ z < t := by
              change z = v.z at same
              rcases vActive with ⟨_,row⟩ | ⟨_,lo,hi⟩ <;> omega
            rcases mainRow z bound alive with low | eq | high
            · omega
            · exact Or.inl ⟨rfl,eq⟩
            · omega
          · exact Or.inr ⟨q3, by rcases vActive with ⟨_,row⟩ | ⟨_,lo,hi⟩ <;> omega,
              by rcases vActive with ⟨_,row⟩ | ⟨_,lo,hi⟩ <;> omega⟩
      rcases stationaryGroups_supported groups stationary with ground | ⟨other,otherFixed,_,support⟩
      · obtain ⟨u,ug,zero⟩ := List.any_eq_true.mp ground
        have h : u.z = 0 := beq_iff_eq.mp zero
        rcases (activeRow u ug).1 with ⟨_,row⟩ | ⟨_,lo,_⟩ <;> omega
      · obtain ⟨u,ug,check⟩ := List.any_eq_true.mp support
        obtain ⟨v,vg,bond⟩ := List.any_eq_true.mp check
        have vLive := adhesionGroups_occupied raw H (stationaryGroups_subset _ otherFixed) vg
        obtain ⟨same,height⟩ := Bool.and_eq_true_iff.mp bond
        have eqCol : u.q = v.q := beq_iff_eq.mp same
        have eqRow : u.z = v.z + 1 := beq_iff_eq.mp height
        obtain ⟨uMove,uRow⟩ := activeRow u ug
        have vAbove : v.z < k := by omega
        have vMove : active v := by
          rcases v with ⟨z,q⟩
          rcases uMove with ⟨q0,atS⟩ | ⟨q3,lo,hi⟩
          · have loc : q = 0 := eqCol.symm.trans q0; subst q
            have row : z = s - 1 := by change u.z = z + 1 at eqRow; omega
            subst z
            have bound := ((occupied_iff _ _ _).mp vLive).1
            exact (((occupied_iff _ _ _).mp vLive).2 ((main _ bound).trans gap)).elim
          · have loc : q = 3 := eqCol.symm.trans q3; subst q
            by_cases before : s ≤ z
            · exact Or.inr ⟨rfl,before,by change u.z = z + 1 at eqRow; omega⟩
            · have row : z + 1 = s := by change u.z = z + 1 at eqRow; omega
              have bound := ((occupied_iff _ _ _).mp vLive).1
              exact (((occupied_iff _ _ _).mp vLive).2 (by simp [assist _ bound, ringReleasedHelper, row])).elim
        exact ih v.z vAbove v rfl vMove (List.mem_flatten.mpr ⟨other,otherFixed,vg⟩)
  change ∀ p ∈ occupied raw H, p ∈ fixed ↔ ¬ active p
  intro p live
  refine ⟨fun stay move => noActiveFixed p.z p rfl move stay, ?_⟩
  intro still
  obtain ⟨g,group,inside⟩ := adhesionGroups_cover raw H live
  have path := support_subset_stationary_reaches raw H keep closed g group ⟨p,(keepMem p).mpr ⟨live,still⟩,inside⟩
  exact List.mem_flatten.mpr ⟨g,reaches_domain path,inside⟩

/-- The helper after its active strip has descended; the gap is immediately below the ring. -/
def ringSettledHelper (t : Nat) (z : Fin H) : Role := ringReleasedHelper t t z

/-- A triggered ring moves exactly the isolated helper strip and its attached main cell. -/
theorem ring_drop_settlement {positive : 0 < H} (col : Fin H → Role) (s t : Nat)
    (above : 0 < s) (below : s < t) (fits : t + 2 < H)
    (source : col ⟨s, by omega⟩ = .N) (gap : col ⟨s - 1, by omega⟩ = .empty)
    (corridor : ∀ z, s < z.val → z.val < t → col z = .empty)
    (cap0 : col ⟨t, by omega⟩ = .C) (cap1 : col ⟨t + 1, by omega⟩ = .C)
    (cap2 : col ⟨t + 2, fits⟩ = .C)
    (pins : ∀ z, 0 < z.val → col z = .P →
      col ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ ≠ .empty) :
    spatialF (withHelper positive col (ringReleasedHelper s t) 3) =
      withHelper positive (dropColumn col s (s - 1)) (ringSettledHelper t) 3 := by
  let x := withHelper positive col (ringReleasedHelper s t) 3
  let y := withHelper positive (dropColumn col s (s - 1)) (ringSettledHelper t) 3
  let raw := Grid.raw Role.empty x
  let out := Grid.raw Role.empty y
  let active := ringMovingSite s t
  have placements := ring_drop_placements_of_fixed (positive := positive) col s t above below fits source gap
    (ring_released_fixed_iff (positive := positive) col s t above below fits source gap corridor cap0 cap1 cap2 pins)
  have origin (z h : Nat) (q : Fin 4) (mem : (⟨z,q⟩ : Site 4) ∈ occupied raw H)
      (row : h = if active ⟨z,q⟩ then z - 1 else z) : (⟨h,q⟩,⟨z,q⟩) ∈ settlement raw H [] :=
    placements _ mem _ row rfl
  have before0 (z : Nat) (bound : z < H) : raw ⟨z,0⟩ = col ⟨z,bound⟩ := by simp [raw, x, Grid.raw, bound, withHelper]
  have after0 (z : Nat) (bound : z < H) : out ⟨z,0⟩ = dropColumn col s (s - 1) ⟨z,bound⟩ := by
    simp [out, y, Grid.raw, bound, withHelper]
  have before3 (z : Nat) (bound : z < H) : raw ⟨z,3⟩ = ringReleasedHelper s t ⟨z,bound⟩ := by
    simp [raw, x, Grid.raw, bound, withHelper]
  have after3 (z : Nat) (bound : z < H) : out ⟨z,3⟩ = ringSettledHelper t ⟨z,bound⟩ := by
    simp [out, y, Grid.raw, bound, withHelper]
  have mainDrop : (⟨s-1,0⟩,⟨s,0⟩) ∈ settlement raw H [] ∧ out ⟨s-1,0⟩ = raw ⟨s,0⟩ := by
    have read : raw ⟨s,0⟩ = .N := (before0 _ (by omega)).trans source
    have mem : (⟨s,0⟩ : Site 4) ∈ occupied raw H := (occupied_iff _ _ _).mpr ⟨by change s < H; omega, by simp [read]⟩
    exact ⟨origin s (s-1) 0 mem (by simp [active, ringMovingSite]), by simp [after0 (s-1) (by omega), dropColumn, read]⟩
  have mainSame (z : Nat) (bound : z < H) (notSrc : z ≠ s) (notDst : z ≠ s - 1) : out ⟨z,0⟩ = raw ⟨z,0⟩ := by
    simp [after0 z bound, before0 z bound, dropColumn, notSrc, notDst]
  have sideDrop (z : Nat) (lo : s ≤ z) (hi : z < t) :
      (⟨z-1,3⟩,⟨z,3⟩) ∈ settlement raw H [] ∧ out ⟨z-1,3⟩ = raw ⟨z,3⟩ := by
    have read : raw ⟨z,3⟩ = .N := by simp [before3 z (by omega), ringReleasedHelper, show z + 1 ≠ s by omega, show z ≠ t + 1 by omega]
    have mem : (⟨z,3⟩ : Site 4) ∈ occupied raw H := (occupied_iff _ _ _).mpr ⟨by change z < H; omega, by simp [read]⟩
    exact ⟨origin z (z-1) 3 mem (by simp [active, ringMovingSite, lo, hi]), by
      simp [after3 (z-1) (by omega), ringSettledHelper, ringReleasedHelper,
        show z - 1 + 1 ≠ t by omega, show z - 1 ≠ t + 1 by omega, read]⟩
  have sideSame (z : Nat) (bound : z < H) (range : z + 1 < s ∨ t ≤ z) : out ⟨z,3⟩ = raw ⟨z,3⟩ := by
    simp [after3 z bound, before3 z bound, ringSettledHelper, ringReleasedHelper,
      show z + 1 ≠ s by omega, show z + 1 ≠ t by omega]
  apply spatialF_eq_of_placement x y
  · rintro ⟨z,q⟩ mem
    obtain ⟨bound,live⟩ := (occupied_iff raw H _).mp mem
    change z < H at bound
    rcases fin4_cases q with rfl | rfl | rfl | rfl
    · by_cases src : z = s
      · subst z; exact ⟨_, mainDrop⟩
      have notHole : z ≠ s - 1 := by
        intro eq; subst z; exact live ((before0 _ bound).trans gap)
      exact ⟨_,origin z z 0 mem (by simp [active, ringMovingSite, src]), mainSame z bound src notHole⟩
    · exact (live (by simp [raw, x, Grid.raw, bound, withHelper])).elim
    · exact (live (by simp [raw, x, Grid.raw, bound, withHelper])).elim
    · by_cases inStrip : s ≤ z ∧ z < t
      · exact ⟨_,sideDrop z inStrip.1 inStrip.2⟩
      have notHole : z + 1 ≠ s := by intro eq; exact live (by simp [before3 z bound, ringReleasedHelper, eq])
      exact ⟨_,origin z z 3 mem (by simp [active, ringMovingSite, inStrip]), sideSame z bound (by omega)⟩
  · rintro ⟨z,q⟩ mem
    obtain ⟨bound,live⟩ := (occupied_iff out H _).mp mem
    change z < H at bound
    rcases fin4_cases q with rfl | rfl | rfl | rfl
    · by_cases atDst : z = s - 1
      · subst z; exact ⟨_,mainDrop⟩
      have notSrc : z ≠ s := by
        intro eq; subst z
        exact live (by simp [after0 s bound, dropColumn, show s ≠ s - 1 by omega])
      have same := mainSame z bound notSrc atDst
      have old : (⟨z,0⟩ : Site 4) ∈ occupied raw H := (occupied_iff _ _ _).mpr ⟨bound, fun h => live (same.trans h)⟩
      exact ⟨_,origin z z 0 old (by simp [active, ringMovingSite, notSrc]), same⟩
    · exact (live (by simp [out, y, Grid.raw, bound, withHelper])).elim
    · exact (live (by simp [out, y, Grid.raw, bound, withHelper])).elim
    · by_cases inStrip : s ≤ z + 1 ∧ z + 1 < t
      · have landed := sideDrop (z + 1) inStrip.1 inStrip.2
        exact ⟨⟨z+1,3⟩, by simpa using landed⟩
      have notHole : z + 1 ≠ t := by
        intro eq; exact live (by simp [after3 z bound, ringSettledHelper, ringReleasedHelper, eq])
      have range : z + 1 < s ∨ t ≤ z := by omega
      have same := sideSame z bound range
      have old : (⟨z,3⟩ : Site 4) ∈ occupied raw H := (occupied_iff _ _ _).mpr ⟨bound, fun h => live (same.trans h)⟩
      have late : ¬(s ≤ z ∧ z < t) := by omega
      exact ⟨_,origin z z 3 old (by simp [active, ringMovingSite, late]), same⟩

private theorem full_column_extend {positive : 0 < H} (col : Fin H → Role) (cut : Nat)
    (fits : cut ≤ H) (full : ∀ z, col z ≠ .empty) (keeps : ∀ z, col z = .C → z.val < cut)
    (made : SpatialMake (columnGrid positive (fun z => if z.val < cut then col z else .empty) 0)) :
    SpatialMake (columnGrid positive col 0) := by
  let x := columnGrid positive col 0
  let d := columnGrid positive (fun z => if z.val < cut then col z else .empty) 0
  have pref : ColumnPrefix d x := by
    intro q
    refine ⟨cut,fits,?_,?_⟩
    · intro z; by_cases main : q = 0 <;> by_cases below : z.val < cut <;> simp [x,d,columnGrid,main,below]
    · intro z crystal; by_cases main : q = 0
      · exact keeps z (by simpa [x,columnGrid,main] using crystal)
      · simp [x,columnGrid,main] at crystal
  apply stackAppend_preserves_spatialMake made
  apply (stackAppend_iff_appendable d x (four_closure_K rfl d made)).mpr
  refine ⟨pref,columnPrefix_delta_crystal_free pref,?_⟩
  intro g group
  let delta := deltaRaw d x
  obtain ⟨p,inG⟩ := adhesionGroup_has_site delta H group
  obtain ⟨bound,live⟩ := (occupied_iff delta H p).mp (adhesionGroups_occupied delta H group inG)
  rcases p with ⟨z,q⟩
  have main : q = 0 := by
    by_cases main : q = 0
    · exact main
    · exact (live (by simp [delta,deltaRaw,d,x,Grid.raw,bound,columnGrid,main])).elim
  subst q
  refine ⟨_,inG,?_⟩
  by_cases ground : z = 0
  · exact Or.inl ground
  · have under : z - 1 < H := by change z < H at bound; omega
    exact Or.inr (by simpa [x,Grid.raw,under,columnGrid] using full ⟨z-1,under⟩)

private theorem column_grid_rotate_zero {positive : 0 < H} (col : Fin H → Role) (q : Fin 4) (k : Nat)
    (eq : turnCol (c := ⟨4,H,by decide,positive⟩) 0 k = q)
    (made : SpatialMake (columnGrid positive col 0)) : SpatialMake (columnGrid positive col q) := by
  have shape : rotate (columnGrid positive col 0) k = columnGrid positive col q := by
    funext z p
    have same : unturnCol (c := ⟨4,H,by decide,positive⟩) p k = 0 ↔ p = q := by
      constructor
      · intro h; rw [← eq, ← h, turn_unturn]
      · intro h; rw [h, ← eq, unturn_turn]
    change (if unturnCol (c := ⟨4,H,by decide,positive⟩) p k = 0 then col z else .empty) = _
    rw [show columnGrid positive col q z p = (if p = q then col z else .empty) from rfl]
    simp [same]
  exact shape ▸ column_rotate_made _ made k

private theorem rotate_zero_column {positive : 0 < H} (x : Skeleton ⟨4,H,by decide,positive⟩) : rotate x 0 = x := by
  funext z q
  unfold rotate
  have pos : q.val % 4 = q.val := Nat.mod_eq_of_lt q.isLt
  simp [pos]

private theorem ring_auxiliary_made {positive : 0 < H} (h t : Nat) (fits : t + 2 < H) (lower : h < t) :
    SpatialMake (columnGrid positive (fun z => if z.val = h then .C else if z.val = t + 1 then .P else .N) 3) := by
  let helper (z : Fin H) : Role := if z.val = h then .C else if z.val = t + 1 then .P else .N
  apply column_grid_rotate_zero helper 3 3 rfl
  apply full_column_extend helper (h + 1) (by omega)
  · intro z; unfold helper; split <;> (first | decide | split <;> decide)
  · intro z crystal; by_cases atH : z.val = h
    · omega
    · by_cases slot : z.val = t + 1
      · simp only [helper,ite_eq_right atH,ite_eq_left slot] at crystal; contradiction
      · simp [helper,atH,slot] at crystal
  · apply tight_column_spatialMake _ (h+1) (by omega) (by omega)
    · intro z hz
      have under : z.val < h + 1 := hz
      have notPin : z.val ≠ t + 1 := by omega
      by_cases atH : z.val = h <;> simp [helper,under,notPin,atH]
    · intro z upper
      have above : ¬ z.val < h + 1 := Nat.not_lt_of_ge upper
      simp [above]

/-- One ring cut moves the source down by one layer, even with more air below the destination. -/
theorem ring_drop_one_spatialMake {positive : 0 < H} (col : Fin H → Role) (s t : Nat)
    (above : 0 < s) (below : s < t) (fits : t + 2 < H)
    (source : col ⟨s, by omega⟩ = .N) (gap : col ⟨s - 1, by omega⟩ = .empty)
    (corridor : ∀ z, s < z.val → z.val < t → col z = .empty)
    (cap0 : col ⟨t, by omega⟩ = .C) (cap1 : col ⟨t + 1, by omega⟩ = .C)
    (cap2 : col ⟨t + 2, fits⟩ = .C) (made : SpatialMake (withPillar positive col 1)) :
    SpatialMake (withPillar positive (dropColumn col s (s - 1)) 1) := by
  let h := s - 1
  let helper (z : Fin H) : Role := if z.val = h then .C else if z.val = t + 1 then .P else .N
  let trigger (z : Fin H) : Role := if z.val = h then .C else .N
  let a := withHelper positive col helper 3
  let b := columnGrid positive trigger 2
  let joined : Skeleton ⟨4,H,by decide,positive⟩ := fun z q => if q = 2 then trigger z else a z q
  let release := withHelper positive col (ringReleasedHelper s t) 3
  let dst := dropColumn col s (s - 1)
  let landed := withHelper positive dst (ringSettledHelper t) 3
  have hlt : h < t := by dsimp [h]; omega
  have pins := withPillar_pins col made
  have helperMade : SpatialMake (columnGrid positive helper 3) := ring_auxiliary_made h t fits hlt
  have beforeGround : G a := by
    apply withHelper_grounded_of_slots col helper 3 (Or.inr rfl) _ _ pins
    · intro z; unfold helper; split <;> (first | decide | split <;> decide)
    · intro z _ _ _ slot
      have atT : z.val = t + 1 := by
        by_cases atH : z.val = h
        · simp [helper,atH] at slot
        · by_cases eq : z.val = t + 1
          · exact eq
          · simp [helper,atH,eq] at slot
      have eq : (⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ : Fin H) = ⟨t,by omega⟩ :=
        Fin.ext (show z.val - 1 = t by omega)
      rw [eq,cap0]; decide
  have aMade : SpatialMake a := replace_helper_spatialMake col (fun _ => .N) helper 1 (Or.inl rfl)
    (by simp) made helperMade (grounded_stable _ (grounded_rotate a 1 beforeGround))
  have bMade : SpatialMake b := by
    apply column_grid_rotate_zero trigger 2 2 rfl
    apply tight_column_spatialMake _ H positive (Nat.le_refl _)
    · intro z _; unfold trigger; split <;> simp
    · intro z bound; exact (Nat.not_le_of_gt z.isLt bound).elim
  have assembled : SpatialMake joined := by
    apply make_from_join a b joined aMade bMade 1
    · intro z q outside; rcases fin4_cases q with rfl | rfl | rfl | rfl <;> simp [a,rotate,withHelper,Side.keeps] at outside ⊢
    · intro z q outside; rcases fin4_cases q with rfl | rfl | rfl | rfl <;> simp [b,rotate,columnGrid,Side.keeps] at outside ⊢
    · funext z q; rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
        simp [a,b,joined,rotate,mergeHalves,withHelper,columnGrid,Side.keeps]
  let raw := Grid.raw Role.empty (rotate joined 1)
  let marked (p : Site 4) := p.z = h ∧ (p.q = 0 ∨ p.q = 3)
  have read0 (z : Nat) (bound : z < H) : raw ⟨z,0⟩ = helper ⟨z,bound⟩ := by simp [raw,Grid.raw,bound,joined,a,rotate,withHelper]
  have read1 (z : Nat) (bound : z < H) : raw ⟨z,1⟩ = col ⟨z,bound⟩ := by simp [raw,Grid.raw,bound,joined,a,rotate,withHelper]
  have read2 (z : Nat) (bound : z < H) : raw ⟨z,2⟩ = .empty := by simp [raw,Grid.raw,bound,joined,a,rotate,withHelper]
  have read3 (z : Nat) (bound : z < H) : raw ⟨z,3⟩ = trigger ⟨z,bound⟩ := by simp [raw,Grid.raw,bound,joined,rotate]
  have markedC (p : Site 4) (mem : marked p) : raw p = .C := by
    rcases p with ⟨z,q⟩
    rcases mem with ⟨row,col | col⟩
    · change z = h at row; change q = 0 at col; subst z; subst q; simp [read0 h (by omega), helper]
    · change z = h at row; change q = 3 at col; subst z; subst q; simp [read3 h (by omega), trigger]
  have divide (p : Site 4) (role : raw p = .C) : marked p ∨ (p.q = 1 ∧ p.z ≠ h) := by
    have bound : p.z < H := by
      apply Classical.byContradiction
      intro large; simp [raw,Grid.raw,large] at role
    rcases p with ⟨z,q⟩
    rcases fin4_cases q with rfl | rfl | rfl | rfl
    · by_cases atH : z = h
      · exact Or.inl ⟨atH,Or.inl rfl⟩
      · rw [read0 z bound] at role
        by_cases slot : z = t + 1
        · simp only [helper,ite_eq_right atH,ite_eq_left slot] at role; contradiction
        · simp [helper,atH,slot] at role
    · refine Or.inr ⟨rfl,?_⟩
      intro atH; change z = h at atH; subst z
      rw [read1 h bound, show col ⟨h,bound⟩ = .empty from gap] at role; contradiction
    · rw [read2 z bound] at role; contradiction
    · by_cases atH : z = h
      · exact Or.inl ⟨atH,Or.inr rfl⟩
      · simp [read3 z bound,trigger,atH] at role
  have marksAgree (p r : Site 4) (edge : fused raw p r = true) : marked p → marked r := by
    intro pMark
    have c0 := markedC p pMark
    have c1 : raw r = .C := by simp [fused,Bool.and_eq_true] at edge; exact edge.1.2
    rcases divide r c1 with hr | ⟨q1,other⟩
    · exact hr
    · have diff : p.q ≠ r.q := by
        rcases pMark.2 with q0 | q3
        · simp [q0,q1]
        · simp [q3,q1]
      have different : p.z ≠ r.z := fun eq => other (eq.symm.trans pMark.1)
      have conn := fused_connected _ _ _ edge
      simp [connected,c0,c1,diff,different] at conn
  have cutEq : cut spatial (rotate joined 1) .front = spatialF (rotate release 1) := by
    refine cut_of_marked_crystals (rotate joined 1) (rotate release 1) .front marked markedC ?_ ?_ ?_ ?_
    · intro p r edge; exact ⟨marksAgree p r edge, marksAgree r p (fused_symmetric raw p r ▸ edge)⟩
    · intro p role discarded
      rcases divide p role with hm | ⟨q1,_⟩
      · exact hm
      · simp [q1,Side.keeps] at discarded
    · intro p _ _ kept mark
      have qp : p.q = 0 := by
        rcases mark.2 with eq | eq
        · exact eq
        · simp [eq,Side.keeps] at kept
      let v : Site 4 := ⟨h,3⟩
      have pv : raw p = .C := markedC p mark
      have vv : raw v = .C := markedC v ⟨rfl,Or.inr rfl⟩
      refine ⟨v,show h < H by omega,(show Side.front.keeps (3 : Fin 4) = false by decide),?_⟩
      change fused raw v p = true
      simp [fused,connected,pv,vv,v,qp,mark.1,ringAdjacent]
    · rintro ⟨z,q⟩
      by_cases bound : z < H
      · change Grid.raw .empty (rotate release 1) ⟨z,q⟩ =
          if Side.front.keeps q = true ∧ ¬ marked ⟨z,q⟩ then raw ⟨z,q⟩ else .empty
        rcases fin4_cases q with rfl | rfl | rfl | rfl
        · have hole : z + 1 = s ↔ z = h := by dsimp [h]; omega
          by_cases atH : z = h
          · subst z
            have hs : h + 1 = s := hole.mpr rfl
            simp [release,rotate,withHelper,Grid.raw,bound,ringReleasedHelper,hs,marked]
          · have hs : z + 1 ≠ s := fun eq => atH (hole.mp eq)
            simp [release,rotate,withHelper,Grid.raw,bound,ringReleasedHelper,hs,marked,atH,read0 z bound,helper,Side.keeps]
        · simp [release,rotate,withHelper,Grid.raw,bound,marked,read1 z bound,Side.keeps]
        · simp [release,rotate,withHelper,Grid.raw,bound,Side.keeps]
        · simp [release,rotate,withHelper,Grid.raw,bound,Side.keeps]
      · split <;> simp [Grid.raw,bound]
  have physical : cut spatial (rotate joined 1) .front = rotate landed 1 := by
    rw [cutEq,spatialF_rotate,ring_drop_settlement col s t above below fits source gap corridor cap0 cap1 cap2 pins]
  have landedMade : SpatialMake landed := by
    have shiftedMade : SpatialMake (rotate landed 1) := physical ▸
      (.unary (.cut .front) (column_rotate_made joined assembled 1) (by
        change NonemptyGrid spatial (cut spatial (rotate joined 1) .front)
        rw [physical]
        exact ⟨⟨t,show t < H by omega⟩,1,by
          simp [landed,dst,rotate,withHelper,dropColumn,show t ≠ s by omega,show t ≠ s - 1 by omega,cap0,spatial]⟩))
    have output := column_rotate_made _ shiftedMade 3
    exact (rotate_cancel landed 1) ▸ output
  have pinsDst := withPillar_pins col made
  have validPins (z : Fin H) (above : 0 < z.val) (pin : dst z = .P) :
      dst ⟨z.val - 1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ ≠ .empty := by
    have notDst : z.val ≠ s - 1 := by intro eq; simp [dst,dropColumn,eq] at pin
    have notSrc : z.val ≠ s := by intro eq; simp only [dst,dropColumn,ite_eq_right notDst,ite_eq_left eq] at pin; contradiction
    have oldPin : col z = .P := by simpa [dst,dropColumn,notDst,notSrc] using pin
    have oldUnder := pinsDst z above oldPin
    have noSrcBelow : z.val - 1 ≠ s := by
      intro eq
      have row : z.val = s + 1 := by omega
      by_cases atT : z.val = t
      · have eq : z = ⟨t,by omega⟩ := Fin.ext atT
        rw [eq,cap0] at oldPin; contradiction
      · rw [corridor z (by omega) (by omega)] at oldPin; contradiction
    by_cases atDst : z.val - 1 = s - 1 <;> simp [dst,dropColumn,atDst,noSrcBelow,oldUnder]
  have post : SpatialMake (columnGrid positive (fun _ => .N) 1) :=
    np_pillar_spatialMake _ 1 (by simp) ⟨⟨0,positive⟩,by simp⟩ (by simp)
  exact replace_helper_spatialMake dst (ringSettledHelper t) (fun _ => .N) 3 (Or.inr rfl)
    (by intro z; unfold ringSettledHelper ringReleasedHelper; split <;> (first | decide | split <;> decide)) landedMade post
    (by change Stable (rotate (withPillar positive dst 1) 0); rw [rotate_zero_column];
        exact grounded_stable _ (withPillar_grounded dst 1 (Or.inl rfl) validPins))

/-- Iterate the ring cut down a continuous empty interval, with no lower landing support required. -/
theorem ring_drop_spatialMake {positive : 0 < H} (col : Fin H → Role) (s d t : Nat)
    (lower : d ≤ s) (below : s < t) (fits : t + 2 < H)
    (source : col ⟨s, by omega⟩ = .N)
    (gap : ∀ z, d ≤ z.val → z.val < s → col z = .empty)
    (corridor : ∀ z, s < z.val → z.val < t → col z = .empty)
    (cap0 : col ⟨t, by omega⟩ = .C) (cap1 : col ⟨t + 1, by omega⟩ = .C)
    (cap2 : col ⟨t + 2, fits⟩ = .C) (made : SpatialMake (withPillar positive col 1)) :
    SpatialMake (withPillar positive (dropColumn col s d) 1) := by
  induction s using Nat.strongRecOn generalizing col with
  | ind s ih =>
    by_cases done : d = s
    · have eq : dropColumn col s d = col := by
        funext z
        by_cases same : z.val = s
        · have equal : z = ⟨s,by omega⟩ := Fin.ext same
          simpa [dropColumn,done,same,equal] using source.symm
        · simp [dropColumn,done,same]
      rw [eq]; exact made
    let s' := s - 1
    let next := dropColumn col s s'
    have nextLow : d ≤ s' := by dsimp [s']; omega
    have smaller : s' < s := by dsimp [s']; omega
    have nextBelow : s' < t := by omega
    have one : SpatialMake (withPillar positive next 1) :=
      ring_drop_one_spatialMake col s t (by omega) below fits source
        (gap ⟨s',by omega⟩ nextLow smaller) corridor cap0 cap1 cap2 made
    have source' : next ⟨s',by omega⟩ = .N := by simp [next,dropColumn]
    have gap' (z : Fin H) (lo : d ≤ z.val) (hi : z.val < s') : next z = .empty := by
      simp [next, dropColumn, show z.val ≠ s' by omega, show z.val ≠ s by omega, gap z lo (by omega)]
    have corridor' (z : Fin H) (lo : s' < z.val) (hi : z.val < t) : next z = .empty := by
      by_cases old : z.val = s
      · simp only [next, dropColumn, ite_eq_right (show z.val ≠ s' by omega), ite_eq_left old]
      · simp [next,dropColumn,show z.val ≠ s' by omega,old,corridor z (by dsimp [s'] at lo; omega) hi]
    have cap (z : Fin H) (high : t ≤ z.val) : next z = col z := by
      simp [next,dropColumn,show z.val ≠ s' by omega,show z.val ≠ s by omega]
    have result := ih s' smaller next nextLow nextBelow source' gap' corridor'
      ((cap ⟨t,by omega⟩ (Nat.le_refl _)).trans cap0) ((cap ⟨t+1,by omega⟩ (by simp)).trans cap1)
      ((cap ⟨t+2,fits⟩ (by simp)).trans cap2) one
    have saved : dropColumn next s' d = dropColumn col s d := by
      funext z
      by_cases atD : z.val = d
      · simp [dropColumn,atD]
      · by_cases atS : z.val = s
        · simp only [dropColumn,ite_eq_right atD,ite_eq_right (show z.val ≠ s' by omega),next,ite_eq_left atS]
        · by_cases atPrev : z.val = s'
          · have empty := gap z (by omega) (by omega)
            simp [dropColumn,atPrev,empty]
          · simp [dropColumn,next,atD,atS,atPrev]
    rwa [saved] at result

/-- Four-column prestate: target, crystal bridge, full-height trigger, and pin-slot helper. -/
def batchPinPrestate (positive : 0 < H) (col : Fin H → Role) (bridge slots : Fin H → Bool) :
    Skeleton ⟨4,H,by decide,positive⟩ := fun z q =>
  if q = 0 then col z
  else if q = 1 then if bridge z then .C else .N
  else if q = 2 then .C
  else if slots z then .P else .N

/-- Assemble the exact batch-pin prestate by exchanging complete halves. -/
theorem batch_pin_prestate_spatialMake {positive : 0 < H} (col : Fin H → Role) (bridge slots : Fin H → Bool)
    (made : SpatialMake (withPillar positive col 3)) : SpatialMake (batchPinPrestate positive col bridge slots) := by
  let b (z : Fin H) : Role := if bridge z then .C else .N
  let n (z : Fin H) : Role := if slots z then .P else .N
  let left := withHelper positive col b 1
  let trigger := columnGrid positive (fun _ => .C) 2
  let helper := columnGrid positive n 3
  let right : Skeleton ⟨4,H,by decide,positive⟩ := fun z q => if q = 3 then n z else trigger z q
  have bridgeMade : SpatialMake (columnGrid positive b 1) := by
    apply column_grid_rotate_zero b 1 1 rfl
    apply tight_column_spatialMake b H positive (Nat.le_refl _)
    · intro z _; unfold b; split <;> simp
    · intro z h; exact (Nat.not_le_of_gt z.isLt h).elim
  have pins (z : Fin H) (above : 0 < z.val) (pin : col z = .P) :
      col ⟨z.val - 1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ ≠ .empty := by
    have bound : z.val - 1 < H := Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt
    have exactRow : z.val - 1 + 1 = z.val := by omega
    have support := (supportedPins_iff _ _).mp (spatialMake_supportedPins _ made) (z.val - 1) bound 0
    rw [exactRow] at support
    have live := support (by simpa [Grid.raw,z.isLt,withPillar,withHelper] using pin) z.isLt
    simpa [Grid.raw,bound,withPillar,withHelper] using live
  have stable : Stable (rotate left 0) := by
    rw [rotate_zero_column]
    apply grounded_stable
    exact withHelper_grounded col b 1 (Or.inl rfl) (by intro z; unfold b; split <;> decide)
      (by intro z _ _; unfold b; split <;> decide) pins
  have leftMade : SpatialMake left :=
    replace_helper_spatialMake col (fun _ => .N) b 3 (Or.inr rfl) (by simp) made bridgeMade stable
  have triggerMade : SpatialMake trigger := by
    apply column_grid_rotate_zero (fun _ => .C) 2 2 rfl
    apply tight_column_spatialMake _ H positive (Nat.le_refl _)
    · simp
    · intro z h; exact (Nat.not_le_of_gt z.isLt h).elim
  have helperNonempty (z : Fin H) : n z ≠ .empty := by unfold n; split <;> decide
  have helperMade : SpatialMake helper := np_pillar_spatialMake n 3 (by intro z; unfold n; split <;> decide)
    ⟨⟨0,positive⟩,helperNonempty _⟩ (fun z _ _ => helperNonempty _)
  have rightMade : SpatialMake right := by
    apply make_from_join trigger helper right triggerMade helperMade 3
    · intro z q outside; rcases fin4_cases q with rfl | rfl | rfl | rfl <;> simp [trigger,rotate,columnGrid,Side.keeps] at outside ⊢
    · intro z q outside; rcases fin4_cases q with rfl | rfl | rfl | rfl <;> simp [helper,rotate,columnGrid,Side.keeps] at outside ⊢
    · funext z q; rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
        simp [trigger,helper,right,rotate,mergeHalves,columnGrid,Side.keeps]
  apply make_from_join left right (batchPinPrestate positive col bridge slots) leftMade rightMade 0
  · intro z q outside; rcases fin4_cases q with rfl | rfl | rfl | rfl <;> simp [left,withHelper,rotate,Side.keeps] at outside ⊢
  · intro z q outside; rcases fin4_cases q with rfl | rfl | rfl | rfl <;> simp [right,trigger,columnGrid,rotate,Side.keeps] at outside ⊢
  · funext z q; rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
      simp [batchPinPrestate,left,right,trigger,withHelper,columnGrid,rotate,mergeHalves,Side.keeps,b,n]

/-- The full trigger shatters every bridge crystal and every main crystal directly joined to a bridge. -/
theorem batch_pin_trigger_breaks_bridge {positive : 0 < H} (col : Fin H → Role)
    (bridge slots : Fin H → Bool) (z : Fin H) :
    let raw := Grid.raw .empty (batchPinPrestate positive col bridge slots)
    ∃ g : Group 4, g ∈ pinBroken ⟨4,H,by decide,positive⟩ raw ∧
      (⟨z.val,2⟩ : Site 4) ∈ g ∧ (bridge z = true → (⟨z.val,1⟩ : Site 4) ∈ g) ∧
        (bridge z = true → col z = .C → (⟨z.val,0⟩ : Site 4) ∈ g) := by
  let raw := Grid.raw Role.empty (batchPinPrestate positive col bridge slots)
  have trigger (h : Nat) (bound : h < H) : raw ⟨h,2⟩ = .C := by
    simp [raw,Grid.raw,bound,batchPinPrestate]
  obtain ⟨g,hg,here,top⟩ := fusionGroup_covers_vertical_run raw H 2 trigger z.isLt
  have inB (flag : bridge z = true) : (⟨z.val,1⟩ : Site 4) ∈ g := by
    apply fusionGroups_closed_at_edge raw H hg here z.isLt
    have b : raw ⟨z.val,1⟩ = .C := by simp [raw,Grid.raw,z.isLt,batchPinPrestate,flag]
    simp [fused,connected,trigger _ z.isLt,b,ringAdjacent]
  have inA (flag : bridge z = true) (crystal : col z = .C) : (⟨z.val,0⟩ : Site 4) ∈ g := by
    apply fusionGroups_closed_at_edge raw H hg (inB flag) z.isLt
    have a : raw ⟨z.val,0⟩ = .C := by simp [raw,Grid.raw,z.isLt,batchPinPrestate,crystal]
    have b : raw ⟨z.val,1⟩ = .C := by simp [raw,Grid.raw,z.isLt,batchPinPrestate,flag]
    simp [fused,connected,a,b,ringAdjacent]
  change ∃ g : Group 4, g ∈ pinBroken ⟨4,H,by decide,positive⟩ raw ∧ _
  refine ⟨g,List.mem_filter.mpr ⟨hg,?_⟩,here,inB,inA⟩
  exact List.any_eq_true.mpr ⟨⟨H - 1,2⟩,top,by simp⟩

/-- The mask constraints on the main column of a batch-pin prestate. -/
structure BatchCrystalMask (col : Fin H → Role) (bridge removed : Fin H → Bool) : Prop where
  top : ∀ z, z.val = H - 1 → col z = .C → removed z = true
  contact : ∀ z, bridge z = true → col z = .C → removed z = true
  vertical : ∀ z u, z.val + 1 = u.val → col z = .C → col u = .C → removed z = removed u
  trigger : ∀ z, col z = .C → removed z = true → ∃ u, z.val ≤ u.val ∧ bridge u = true ∧
    ∀ v, z.val ≤ v.val → v.val ≤ u.val → col v = .C

/-- A retained crystal component can neither touch the bridge nor reach the cap. -/
theorem batch_pin_retained_crystal_not_broken {positive : 0 < H} (col : Fin H → Role)
    (bridge slots removed : Fin H → Bool) (mask : BatchCrystalMask col bridge removed)
    (z : Fin H) (retained : removed z = false) :
    let c : Config := ⟨4,H,by decide,positive⟩
    ∀ g ∈ pinBroken c (Grid.raw .empty (batchPinPrestate positive col bridge slots)),
      (⟨z.val,0⟩ : Site 4) ∉ g := by
  let c : Config := ⟨4,H,by decide,positive⟩
  let raw := Grid.raw Role.empty (batchPinPrestate positive col bridge slots)
  let keep (p : Site 4) := ∃ h : p.z < H, p.q = 0 ∧ removed ⟨p.z,h⟩ = false
  have read (h : Nat) (bound : h < H) : raw ⟨h,0⟩ = col ⟨h,bound⟩ := by
    simp [raw,Grid.raw,bound,batchPinPrestate]
  have pass (a b : Site 4) (edge : fused raw a b = true) (ha : keep a) : keep b := by
    rcases a with ⟨r,q⟩; rcases b with ⟨s,p⟩
    obtain ⟨rFit,rq,flag⟩ := ha
    change q = 0 at rq; subst q
    have roles := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp edge).1)
    have aC : raw ⟨r,0⟩ = .C := beq_iff_eq.mp roles.1
    have bC : raw ⟨s,p⟩ = .C := beq_iff_eq.mp roles.2
    have sFit : s < H := by
      apply Classical.byContradiction; intro outside; simp [raw,Grid.raw,outside] at bC
    have bond := fused_connected _ _ _ edge
    rcases fin4_cases p with rfl | rfl | rfl | rfl
    · have neighbours : r + 1 = s ∨ s + 1 = r := by
        simpa [connected,aC,bC,ringAdjacent,Bool.or_eq_true] using bond
      refine ⟨sFit,rfl,?_⟩
      have rC := (read r rFit).symm.trans aC
      have sC := (read s sFit).symm.trans bC
      rcases neighbours with up | down
      · exact (mask.vertical ⟨r,rFit⟩ ⟨s,sFit⟩ up rC sC).symm.trans flag
      · exact (mask.vertical ⟨s,sFit⟩ ⟨r,rFit⟩ down sC rC).trans flag
    · have same : r = s := by simpa [connected,aC,bC,ringAdjacent] using bond
      subst s
      have atBridge : bridge ⟨r,rFit⟩ = true := by simpa [raw,Grid.raw,rFit,batchPinPrestate] using bC
      have contradictionFlag := mask.contact ⟨r,rFit⟩ atBridge ((read r rFit).symm.trans aC)
      rw [flag] at contradictionFlag; contradiction
    · simp [connected,aC,bC,ringAdjacent] at bond
    · have reject : raw ⟨s,3⟩ ≠ .C := by
        by_cases slot : slots ⟨s,sFit⟩ = true <;> simp [raw,Grid.raw,sFit,batchPinPrestate,slot]
      exact (reject bC).elim
  change ∀ g ∈ pinBroken c raw, (⟨z.val,0⟩ : Site 4) ∉ g
  intro g group member
  obtain ⟨fusedG,touches⟩ := List.mem_filter.mp group
  obtain ⟨p,hp,cap⟩ := List.any_eq_true.mp touches
  let domain := (sites 4 H).filter fun p => raw p == .C
  have connectedIn : ConnectedIn domain (fused raw) p ⟨z.val,0⟩ := by
    obtain ⟨seed,_,rfl⟩ := components_seed domain (fused raw) fusedG
    have a := (reach_iff _ _ _ _).mp hp
    have b := (reach_iff _ _ _ _).mp member
    exact connectedIn_trans a (connectedIn_symm (fun x y h => fused_symmetric raw x y ▸ h) b)
  have transfer {a b : Site 4} (path : ConnectedIn domain (fused raw) a b) : keep b → keep a := by
    induction path with
    | seed _ eq => rw [of_decide_eq_true eq]; exact id
    | step _ next _ ih => exact fun last => pass _ _ (fused_symmetric raw _ _ ▸ next) (ih last)
  obtain ⟨bound,q0,markedFalse⟩ := transfer connectedIn ⟨z.isLt,rfl,retained⟩
  have row : p.z = H - 1 := beq_iff_eq.mp cap
  have role : col ⟨p.z,bound⟩ = .C := by
    have crystal := fusionGroups_sites_crystal raw H fusedG hp
    rcases p with ⟨h,q⟩; change q = 0 at q0; subst q
    exact (read h bound).symm.trans crystal
  have bad := mask.top ⟨p.z,bound⟩ row role
  rw [markedFalse] at bad; contradiction

/-- A marked main crystal lies in the trigger component through its marked run's upper bridge. -/
theorem batch_pin_marked_crystal_broken {positive : 0 < H} (col : Fin H → Role)
    (bridge slots removed : Fin H → Bool) (mask : BatchCrystalMask col bridge removed)
    (z : Fin H) (crystal : col z = .C) (marked : removed z = true) :
    let raw := Grid.raw .empty (batchPinPrestate positive col bridge slots)
    ∃ g : Group 4, g ∈ pinBroken ⟨4,H,by decide,positive⟩ raw ∧ (⟨z.val,0⟩ : Site 4) ∈ g := by
  let raw := Grid.raw Role.empty (batchPinPrestate positive col bridge slots)
  obtain ⟨u,zu,touch,run⟩ := mask.trigger z crystal marked
  obtain ⟨g,hg,_,_,bridgeMember⟩ := batch_pin_trigger_breaks_bridge (positive := positive) col bridge slots u
  have base := bridgeMember touch (run u zu (Nat.le_refl _))
  have gFusion : g ∈ fusionGroups raw H := (List.mem_filter.mp hg).1
  have read (r : Nat) (lo : z.val ≤ r) (hi : r ≤ u.val) : raw ⟨r,0⟩ = .C := by
    have fits : r < H := Nat.lt_of_le_of_lt hi u.isLt
    simpa [raw,Grid.raw,fits,batchPinPrestate] using run ⟨r,fits⟩ lo hi
  have cover (d : Nat) (fits : d ≤ u.val - z.val) : (⟨u.val - d,0⟩ : Site 4) ∈ g := by
    induction d with
    | zero => simpa using base
    | succ d ih =>
      have low : z.val ≤ u.val - (d + 1) := by omega
      have high : u.val - (d + 1) < H := by have := u.isLt; omega
      refine fusionGroups_closed_at_edge raw H gFusion (ih (by omega)) high ?_
      simp [fused,connected,read _ low (by omega),read (u.val-d) (by omega) (by omega),show u.val - (d+1) + 1 = u.val - d by omega]
  have here := cover (u.val - z.val) (Nat.le_refl _)
  rw [show u.val - (u.val - z.val) = z.val by omega] at here
  exact ⟨g,hg,here⟩

/-- The batch pin's shifted input, with its fresh ground pins and the selected crystals erased. -/
def batchPinPrepared (positive : 0 < H) (col : Fin H → Role) (bridge slots removed : Fin H → Bool) :
    Skeleton ⟨4,H,by decide,positive⟩ := fun z q =>
  match row : z.val with
  | 0 => if q = 0 ∧ col ⟨0,positive⟩ = .empty then .empty else .P
  | r + 1 =>
    let old : Fin H := ⟨r, by have bound := z.isLt; rw [row] at bound; exact Nat.lt_trans (Nat.lt_succ_self r) bound⟩
    if q = 0 then if col old == .C && removed old then .empty else col old
    else if q = 1 then if bridge old then .empty else .N
    else if q = 2 then .empty
    else if slots old then .P else .N

/-- The prepared batch grid agrees at every raw site with the native pin input. -/
theorem batch_pin_input_eq {positive : 0 < H} (col : Fin H → Role) (bridge slots removed : Fin H → Bool)
    (mask : BatchCrystalMask col bridge removed) :
    pinInput spatial (batchPinPrestate positive col bridge slots) =
      Grid.raw .empty (batchPinPrepared positive col bridge slots removed) := by
  let c : Config := ⟨4,H,by decide,positive⟩
  let x := batchPinPrestate positive col bridge slots
  let raw := Grid.raw Role.empty x
  let broken := pinBroken c raw
  let deleted (p : Site 4) := broken.any (·.contains p)
  have absent (p : Site 4) (nonCrystal : raw p ≠ .C) : deleted p = false := by
    apply Bool.eq_false_iff.mpr
    intro flag
    obtain ⟨g,hg,atP⟩ := List.any_eq_true.mp flag
    exact nonCrystal (fusionGroups_sites_crystal raw H (List.mem_filter.mp hg).1 (List.contains_iff_mem.mp atP))
  have present (p : Site 4) (member : ∃ g : Group 4, g ∈ broken ∧ p ∈ g) : deleted p = true := by
    obtain ⟨g,hg,atP⟩ := member
    exact List.any_eq_true.mpr ⟨g,hg,List.contains_iff_mem.mpr atP⟩
  have off0 (z : Fin H) : deleted ⟨z.val,0⟩ = (col z == .C && removed z) := by
    by_cases crystal : col z = .C
    · cases flag : removed z with
      | false =>
        have vanish : deleted ⟨z.val,0⟩ = false := by
          apply Bool.eq_false_iff.mpr; intro hit
          obtain ⟨g,hg,atP⟩ := List.any_eq_true.mp hit
          exact batch_pin_retained_crystal_not_broken (positive := positive) col bridge slots removed mask z flag
            g hg (List.contains_iff_mem.mp atP)
        simp [vanish,crystal]
      | true =>
        have vanish := present _ (batch_pin_marked_crystal_broken (positive := positive) col bridge slots removed mask z crystal flag)
        simp [vanish,crystal]
    · have live := absent ⟨z.val,0⟩ (by simpa [raw,x,Grid.raw,z.isLt,batchPinPrestate] using crystal)
      simp [live,crystal]
  have off1 (z : Fin H) : deleted ⟨z.val,1⟩ = bridge z := by
    cases flag : bridge z with
    | false => exact absent _ (by simp [raw,x,Grid.raw,z.isLt,batchPinPrestate,flag])
    | true =>
      obtain ⟨g,hg,_,atB,_⟩ := batch_pin_trigger_breaks_bridge (positive := positive) col bridge slots z
      exact present _ ⟨g,hg,atB flag⟩
  have off2 (z : Fin H) : deleted ⟨z.val,2⟩ = true := by
    obtain ⟨g,hg,atE,_,_⟩ := batch_pin_trigger_breaks_bridge (positive := positive) col bridge slots z
    exact present _ ⟨g,hg,atE⟩
  have off3 (z : Fin H) : deleted ⟨z.val,3⟩ = false := by
    apply absent
    cases flag : slots z <;> simp [raw,x,Grid.raw,z.isLt,batchPinPrestate,flag]
  funext p
  rcases p with ⟨r,q⟩
  cases r with
  | zero =>
    rcases fin4_cases q with rfl | rfl | rfl | rfl
    · by_cases cell : col ⟨0,positive⟩ = .empty <;>
        simp [pinInput,spatial,Grid.raw,batchPinPrestate,batchPinPrepared,positive,cell]
    · cases b : bridge ⟨0,positive⟩ <;> simp [pinInput,spatial,Grid.raw,batchPinPrestate,batchPinPrepared,positive,b]
    · simp [pinInput,spatial,Grid.raw,batchPinPrestate,batchPinPrepared,positive]
    · cases h : slots ⟨0,positive⟩ <;> simp [pinInput,spatial,Grid.raw,batchPinPrestate,batchPinPrepared,positive,h]
  | succ r =>
    change (if r < H - 1 && !(deleted ⟨r,q⟩) then raw ⟨r,q⟩ else .empty) = _
    by_cases fit : r + 1 < H
    · have under : r < H - 1 := by omega
      let z : Fin H := ⟨r,by omega⟩
      have live : r < H := z.isLt
      rcases fin4_cases q with rfl | rfl | rfl | rfl
      · rw [show deleted ⟨r,0⟩ = (col z == .C && removed z) from off0 z]
        cases flag : col (⟨r,live⟩ : Fin H) == .C && removed ⟨r,live⟩ <;>
          simp [raw,x,Grid.raw,batchPinPrepared,batchPinPrestate,fit,under,live,flag]
      · rw [show deleted ⟨r,1⟩ = bridge z from off1 z]
        cases flag : bridge (⟨r,live⟩ : Fin H) <;> simp [raw,x,Grid.raw,batchPinPrepared,batchPinPrestate,fit,under,live,flag]
      · rw [show deleted ⟨r,2⟩ = true from off2 z]
        simp [Grid.raw,batchPinPrepared,fit]
      · rw [show deleted ⟨r,3⟩ = false from off3 z]
        simp [raw,x,Grid.raw,batchPinPrepared,batchPinPrestate,fit,under,live]
    · have high : ¬ r < H - 1 := by omega
      simp [Grid.raw,fit,high]

/-- Geometric premises for one batch of isolated ordinary blocks. -/
structure BatchLandingSchedule (raw : Raw n Role) (H : Nat) where
  moving : Site n → Bool
  rowAt : Nat → Nat
  stationarySupport : SupportClosed raw H ((occupied raw H).filter fun p => !moving p)
  source : ∀ p ∈ occupied raw H, moving p = true → raw p = .N ∧ 0 < p.z ∧
    raw {p with z := p.z - 1} = .empty
  closed : ∀ p q, moving p = true → connected raw p q = true → moving q = true
  clear : ∀ p ∈ occupied raw H, moving p = true → ∀ b ∈ occupied raw H, b.q = p.q → b.z < p.z →
    (if moving b then rowAt b.z else b.z) < rowAt p.z
  anchor : ∀ p ∈ occupied raw H, moving p = true → 0 < rowAt p.z →
    ∃ u ∈ occupied raw H, moving u = true ∧ u.z = p.z ∧ (u = p ∨ connected raw u p = true) ∧
      ∃ b ∈ occupied raw H, moving b = false ∧ b.q = u.q ∧ b.z < u.z ∧ b.z + 1 = rowAt p.z

def BatchLandingSchedule.destination {raw : Raw n Role} {H : Nat} (plan : BatchLandingSchedule raw H)
    (p : Site n) : Site n := ⟨if plan.moving p then plan.rowAt p.z else p.z,p.q⟩

/-- The stationary support certificate and isolated moving groups give the exact fixed partition. -/
theorem batch_landing_fixed_iff {raw : Raw n Role} {H : Nat} (plan : BatchLandingSchedule raw H)
    {p : Site n} (live : p ∈ occupied raw H) :
    p ∈ (stationaryGroups (adhesionGroups raw H)).flatten ↔ plan.moving p = false := by
  constructor
  · intro fixed
    apply Bool.eq_false_iff.mpr; intro moves
    obtain ⟨g,gFixed,inG⟩ := List.mem_flatten.mp fixed
    have group := stationaryGroups_subset _ gFixed
    have allMove (q : Site n) (h : q ∈ g) : plan.moving q = true := by
      have path := adhesionGroups_connectedIn raw H group h inG
      clear h inG
      induction path with
      | seed _ ends => rw [of_decide_eq_true ends]; exact moves
      | step _ edge _ ih => exact plan.closed _ _ ih (connected_symmetric raw _ _ ▸ edge)
    rcases stationaryGroups_supported _ gFixed with ground | ⟨f,fFixed,_,support⟩
    · obtain ⟨u,ug,atZero⟩ := List.any_eq_true.mp ground
      have above := (plan.source _ (adhesionGroups_occupied raw H group ug) (allMove _ ug)).2.1
      have : u.z = 0 := beq_iff_eq.mp atZero
      omega
    · obtain ⟨u,ug,hasBelow⟩ := List.any_eq_true.mp support
      obtain ⟨v,vf,link⟩ := List.any_eq_true.mp hasBelow
      obtain ⟨same,lower⟩ := Bool.and_eq_true_iff.mp link
      have pos := (plan.source _ (adhesionGroups_occupied raw H group ug) (allMove _ ug)).2
      have under : v = {u with z := u.z - 1} := by
        have col : u.q = v.q := beq_iff_eq.mp same
        have level : u.z = v.z + 1 := beq_iff_eq.mp lower
        cases v with
        | mk z q =>
          rw [Site.mk.injEq]
          exact ⟨by change z = u.z - 1; change u.z = z + 1 at level; omega, col.symm⟩
      exact ((occupied_iff _ _ _).mp (adhesionGroups_occupied raw H (stationaryGroups_subset _ fFixed) vf)).2
        (under.symm ▸ pos.2)
  · intro stays
    obtain ⟨g,hg,inside⟩ := adhesionGroups_cover raw H live
    have inKeep : p ∈ (occupied raw H).filter (fun p => !plan.moving p) :=
      List.mem_filter.mpr ⟨live,by simp [stays]⟩
    have path := support_subset_stationary_reaches _ _ _ plan.stationarySupport g hg ⟨p,inKeep,inside⟩
    exact List.mem_flatten.mpr ⟨g,reaches_domain path,inside⟩

/-- Every certified batch source settles at the declared destination. -/
theorem batch_landing_origin {raw : Raw n Role} {H : Nat} (plan : BatchLandingSchedule raw H)
    {p : Site n} (live : p ∈ occupied raw H) : (plan.destination p,p) ∈ settlement raw H [] := by
  let fixed := (stationaryGroups (adhesionGroups raw H)).flatten
  have missing (q : Site n) (hq : q ∈ occupied raw H) (outside : q ∉ fixed) : plan.moving q = true := by
    cases atQ : plan.moving q
    · exact (outside ((batch_landing_fixed_iff plan hq).mpr atQ)).elim
    · rfl
  have row (q : Site n) (live : q ∈ occupied raw H) :
      (if q ∈ fixed then q.z else plan.rowAt q.z) = (plan.destination q).z := by
    by_cases stationary : q ∈ fixed
    · have flag := (batch_landing_fixed_iff plan live).mp stationary
      simp [BatchLandingSchedule.destination,stationary,flag]
    · simp [BatchLandingSchedule.destination,stationary,missing q live stationary]
  have exactPair : (⟨if p ∈ fixed then p.z else plan.rowAt p.z,p.q⟩,p) ∈ settlement raw H [] := by
    apply settlement_follows_row_schedule raw H plan.rowAt _ _ _ live
    · intro q hq free; simp [(plan.source q hq (missing q hq free)).1]
    · intro q hq free b hb same lower
      change (if b ∈ fixed then b.z else plan.rowAt b.z) < plan.rowAt q.z
      rw [row b hb]
      exact plan.clear q hq (missing q hq free) b hb same lower
    · intro q hq free raised
      obtain ⟨u,hu,move,layer,edge,b,hb,stays,same,below,support⟩ := plan.anchor q hq (missing q hq free) raised
      refine ⟨u,hu,fun stationary => ?_,layer,edge,b,hb,same,below,?_⟩
      · have flag := (batch_landing_fixed_iff plan hu).mp stationary
        rw [flag] at move; contradiction
      · have atRest : b ∈ fixed := (batch_landing_fixed_iff plan hb).mpr stays
        rw [ite_eq_left atRest]; exact support
  rw [row p live] at exactPair
  exact exactPair

/-- A landing certificate matches the occupied sites of the output with scheduled input sites. -/
structure BatchLandingPlan (x y : Skeleton c) where
  schedule : BatchLandingSchedule (Grid.raw .empty x) c.H
  forward : ∀ p ∈ occupied (Grid.raw .empty x) c.H,
    Grid.raw .empty y (schedule.destination p) = Grid.raw .empty x p
  back : ∀ d ∈ occupied (Grid.raw .empty y) c.H,
    ∃ p ∈ occupied (Grid.raw .empty x) c.H, schedule.destination p = d

/-- The certified placement equals the native gravity result. -/
theorem batch_landing_settlement (x y : Skeleton c) (plan : BatchLandingPlan x y) : spatialF x = y := by
  apply spatialF_eq_of_placement x y
  · intro p live; exact ⟨_,batch_landing_origin plan.schedule live,plan.forward p live⟩
  · intro d live
    obtain ⟨p,hp,equal⟩ := plan.back d live
    exact ⟨p,equal ▸ batch_landing_origin plan.schedule hp,equal ▸ plan.forward p hp⟩

/-- A certified batch settles in one pin, then a half cut and helper replacement recover the main column. -/
theorem batch_pin_drop_spatialMake {positive : 0 < H} (col : Fin H → Role)
    (bridge slots removed : Fin H → Bool) (mask : BatchCrystalMask col bridge removed)
    (made : SpatialMake (withPillar positive col 3))
    (out : Skeleton ⟨4,H,by decide,positive⟩)
    (plan : BatchLandingPlan (batchPinPrepared positive col bridge slots removed) out)
    (slotSupport : ∀ z, 0 < z.val → out z 0 ≠ .empty → out z 0 ≠ .P → out z 3 = .P →
      out ⟨z.val - 1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ 0 ≠ .empty) :
    SpatialMake (withPillar positive (fun z => out z 0) 1) := by
  let prepared := batchPinPrepared positive col bridge slots removed
  let raw := Grid.raw Role.empty prepared
  have read (z : Fin H) (q : Fin 4) : raw ⟨z.val,q⟩ = prepared z q := by simp [raw,Grid.raw,z.isLt]
  have sideFull (z : Fin H) : prepared z 3 ≠ .empty := by
    rcases z with ⟨r,fit⟩
    cases r with
    | zero => simp [prepared,batchPinPrepared]
    | succ r => simp [prepared,batchPinPrepared]; split <;> simp
  have noAuxCrystal (z : Fin H) (q : Fin 4) (side : q ≠ 0) : prepared z q ≠ .C := by
    rcases fin4_cases q with rfl | rfl | rfl | rfl
    · exact (side rfl).elim
    all_goals
      rcases z with ⟨r,fit⟩
      cases r with
      | zero => simp [prepared,batchPinPrepared]
      | succ r => simp [prepared,batchPinPrepared] <;> split <;> simp
  have helperReads (z : Fin H) : out z 3 = prepared z 3 := by
    let p : Site 4 := ⟨z.val,3⟩
    have live : p ∈ occupied raw H := (occupied_iff _ _ _).mpr ⟨z.isLt,by simpa [p,read] using sideFull z⟩
    have fixed : plan.schedule.moving p = false := by
      apply Bool.eq_false_iff.mpr
      intro move
      obtain ⟨_,_,below⟩ := plan.schedule.source p live move
      let cur : Fin H := ⟨z.val - 1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩
      change raw ⟨cur.val,3⟩ = .empty at below
      exact sideFull cur ((read cur 3).symm.trans below)
    have role := plan.forward p live
    change Grid.raw .empty out (plan.schedule.destination p) = raw p at role
    simpa [BatchLandingSchedule.destination,fixed,p,read,Grid.raw,z.isLt] using role
  have onlyMain (z : Fin H) (q : Fin 4) (crystal : out z q = .C) : q = 0 := by
    let d : Site 4 := ⟨z.val,q⟩
    have role : Grid.raw .empty out d = .C := by simp [d,Grid.raw,z.isLt,crystal]
    obtain ⟨p,hp,eq⟩ := plan.back d ((occupied_iff _ _ _).mpr ⟨z.isLt,by simp [role]⟩)
    have originRole := plan.forward p hp
    change Grid.raw .empty out (plan.schedule.destination p) = raw p at originRole
    rw [eq,role] at originRole
    have pCol : p.q = q := congrArg Site.q eq
    apply Classical.byContradiction
    intro side
    rcases p with ⟨r,k⟩
    have bound := ((occupied_iff raw H _).mp hp).1
    exact noAuxCrystal ⟨r,bound⟩ k (by change k = q at pCol; rwa [pCol])
      ((read ⟨r,bound⟩ k).symm.trans originRole.symm)
  have preMade := batch_pin_prestate_spatialMake col bridge slots made
  have exactPin : pin spatial (batchPinPrestate positive col bridge slots) = out := by
    change collapse _ .empty id (pinInput spatial (batchPinPrestate positive col bridge slots)) H [] = out
    rw [batch_pin_input_eq col bridge slots removed mask]
    exact batch_landing_settlement prepared out plan
  have outMade : SpatialMake out := by
    refine exactPin ▸ (.unary .pin preMade ?_)
    change NonemptyGrid spatial (pin spatial (batchPinPrestate positive col bridge slots))
    rw [exactPin]
    exact ⟨⟨0,positive⟩,3,by rw [show spatial.role (out ⟨0,positive⟩ 3) = out ⟨0,positive⟩ 3 from rfl,helperReads]; exact sideFull _⟩
  let main (z : Fin H) := out z 0
  let helper (z : Fin H) := out z 3
  let kept := withHelper positive main helper 3
  have pins (z : Fin H) (high : 0 < z.val) (pin : main z = .P) :
      main ⟨z.val - 1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ ≠ .empty := by
    have under : z.val - 1 < H := Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt
    have exactRow : z.val - 1 + 1 = z.val := by omega
    have support := (supportedPins_iff _ _).mp (spatialMake_supportedPins _ outMade) (z.val - 1) under 0
    rw [exactRow] at support
    have live := support (by simpa [Grid.raw,z.isLt] using pin) z.isLt
    simpa [main,Grid.raw,under] using live
  have keptGround : G kept := by
    apply withHelper_grounded_of_slots main helper 3 (Or.inr rfl) _ slotSupport pins
    intro z; change out z 3 ≠ .empty; rw [helperReads]; exact sideFull z
  have keptMade : SpatialMake kept := by
    refine cut_rotated_made out kept outMade ?_ 1 (grounded_stable _ (grounded_rotate kept 1 keptGround)) ?_ ?_
    · exact ⟨⟨0,positive⟩,3,by simpa [kept,withHelper,helper,spatial,helperReads] using sideFull ⟨0,positive⟩⟩
    · funext z q; rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
        simp [columnHalf,rotate,kept,withHelper,main,helper,Side.keeps]
    · intro z q crystal
      rcases fin4_cases q with rfl | rfl | rfl | rfl
      · exact (show Side.front.keeps (0 : Fin 4) = true by decide +kernel)
      · exact (show Side.front.keeps (1 : Fin 4) = true by decide +kernel)
      · have eq := onlyMain z 1 (by simpa [rotate] using crystal); contradiction
      · have eq := onlyMain z 2 (by simpa [rotate] using crystal); contradiction
  have pillarMade : SpatialMake (columnGrid positive (fun _ => .N) 1) :=
    np_pillar_spatialMake _ 1 (by simp) ⟨⟨0,positive⟩,by simp⟩ (by simp)
  exact replace_helper_spatialMake main helper (fun _ => .N) 3 (Or.inr rfl)
    (fun z h => by have eq := onlyMain z 3 h; contradiction) keptMade pillarMade
    (by change Stable (rotate (withPillar positive main 1) 0); rw [rotate_zero_column];
        exact grounded_stable _ (withPillar_grounded main 1 (Or.inl rfl) pins))

private theorem column_last_ordinary (col : Fin H → Role) (a t : Nat)
    (someN : ∃ r, a ≤ r ∧ r < t ∧ columnRole col r = .N) :
    ∃ d, a ≤ d ∧ d < t ∧ columnRole col d = .N ∧ ∀ z, d < z → z < t → columnRole col z ≠ .N := by
  induction t with
  | zero => obtain ⟨r,_,h,_⟩ := someN; omega
  | succ t ih =>
    by_cases last : a ≤ t ∧ columnRole col t = .N
    · exact ⟨t,last.1,by omega,last.2,by intro z above below; omega⟩
    · have before : ∃ r, a ≤ r ∧ r < t ∧ columnRole col r = .N := by
        obtain ⟨r,lo,hi,role⟩ := someN
        refine ⟨r,lo,?_,role⟩
        by_cases eq : r = t
        · subst r; exact (last ⟨lo,role⟩).elim
        · omega
      obtain ⟨d,lo,hi,role,maximal⟩ := ih before
      refine ⟨d,lo,by omega,role,fun z above below occupies => ?_⟩
      by_cases eq : z = t
      · exact last ⟨by omega,eq ▸ occupies⟩
      · exact maximal z above (by omega) occupies

private theorem dropColumn_reverse (col : Fin H → Role) (d t : Fin H)
    (below : d.val < t.val) (source : col d = .N) (dest : col t = .empty) :
    dropColumn (dropColumn col d.val t.val) t.val d.val = col := by
  funext z
  by_cases atD : z.val = d.val
  · have eq : z = d := Fin.ext atD
    simp [dropColumn,eq,source]
  · by_cases atT : z.val = t.val
    · have eq : z = t := Fin.ext atT
      simp [dropColumn,eq,Nat.ne_of_gt below,dest]
    · simp [dropColumn,atD,atT]

private theorem raise_ordinary_restore {positive : 0 < H} (col : Fin H → Role) (d t : Fin H)
    (below : d.val < t.val) (source : col d = .N) (dest : col t = .empty)
    (gap : ∀ z, d.val < z.val → z.val < t.val → col z = .empty)
    (floor : d.val = 0 ∨ col ⟨d.val - 1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.isLt⟩ ≠ .empty)
    (noPins : ∀ z, col z ≠ .P)
    (made : SpatialMake (withPillar positive (dropColumn col d.val t.val) 1)) :
    SpatialMake (withPillar positive col 1) := by
  let up := dropColumn col d.val t.val
  have restore := weak_drop_spatialMake up t d made below (by simp [up,dropColumn]) (by
    intro z lo hi
    have notTop : z.val ≠ t.val := by omega
    by_cases atD : z.val = d.val
    · simp [up,dropColumn,atD,show d.val ≠ t.val by omega]
    · simp [up,dropColumn,notTop,atD,gap z (by omega) hi]) (by
    rcases floor with ground | support
    · exact Or.inl ground
    · by_cases ground : d.val = 0
      · exact Or.inl ground
      · exact Or.inr (by simpa [up,dropColumn,show d.val - 1 ≠ t.val by omega,show d.val - 1 ≠ d.val by omega] using support)) (by
      intro z row; simp [up,dropColumn,show z.val ≠ d.val by omega,show z.val ≠ t.val by omega,noPins])
  rwa [dropColumn_reverse col d t below source dest] at restore

/-- Fill a vacancy by moving ordinary cells above a fixed terminal support. The inverse
weak drops run from high to low, while each prepared lower support is still present. -/
theorem weak_raise_from_anchor {positive : 0 < H} (col : Fin H → Role) (a t : Nat)
    (below : a < t) (fits : t < H)
    (anchor : columnRole col a = .N) (anchored : a = 0 ∨ columnRole col (a - 1) = .N)
    (empty : columnRole col t = .empty)
    (noPins : ∀ z, col z ≠ .P) (noCrystal : ∀ z, a ≤ z.val → z.val ≤ t → col z ≠ .C) :
    ∃ v : Fin H → Role, columnRole v t = .N ∧
      (∀ z, z.val < a ∨ t < z.val → v z = col z) ∧
      (∀ z, v z ≠ .P) ∧ (∀ z, v z = .C ↔ col z = .C) ∧
      (SpatialMake (withPillar positive v 1) → SpatialMake (withPillar positive col 1)) := by
  induction t using Nat.strongRecOn generalizing col with
  | ind t ih =>
    obtain ⟨d,low,high,atD,maximal⟩ := column_last_ordinary col a t ⟨a,Nat.le_refl _,below,anchor⟩
    let D : Fin H := ⟨d,by omega⟩
    let T : Fin H := ⟨t,fits⟩
    have dRead : col D = .N := by simpa [D,columnRole,show d < H by omega] using atD
    have tRead : col T = .empty := by simpa [T,columnRole,fits] using empty
    have corridor (z : Fin H) (lo : d < z.val) (hi : z.val < t) : col z = .empty := by
      have ordinary : col z ≠ .N := by simpa [columnRole,z.isLt] using maximal z.val lo hi
      have crystal := noCrystal z (by omega) (by omega)
      cases cell : col z <;> simp_all [noPins z]
    have lowerPrepared : ∃ u : Fin H → Role,
        (∀ z, d ≤ z.val ∨ z.val < a → u z = col z) ∧
        (∀ z, u z ≠ .P) ∧ (∀ z, u z = .C ↔ col z = .C) ∧
        (d = 0 ∨ u ⟨d - 1,by omega⟩ ≠ .empty) ∧
        (SpatialMake (withPillar positive u 1) → SpatialMake (withPillar positive col 1)) := by
      by_cases zero : d = 0
      · exact ⟨col,by simp,noPins,by simp,Or.inl zero,id⟩
      by_cases foot : columnRole col (d - 1) = .empty
      · have room : a < d - 1 := by
          by_cases atA : a = d
          · rcases anchored with ground | material
            · omega
            · rw [atA,foot] at material; contradiction
          · by_cases adjacent : a = d - 1
            · rw [adjacent,foot] at anchor; contradiction
            · omega
        obtain ⟨u,reaches,outside,pins,crystals,inverse⟩ :=
          ih (d - 1) (by omega) col room (by omega) anchor anchored foot noPins
            (fun z lo hi => noCrystal z lo (by omega))
        refine ⟨u,fun z h => outside z (by omega),pins,crystals,Or.inr ?_,inverse⟩
        have role : u ⟨d-1,by omega⟩ = .N := by simpa [columnRole,show d - 1 < H by omega] using reaches
        simp [role]
      · exact ⟨col,by simp,noPins,by simp,Or.inr (by simpa [columnRole,show d - 1 < H by omega] using foot),id⟩
    obtain ⟨u,outside,pins,crystals,floor,inverse⟩ := lowerPrepared
    let v := dropColumn u d t
    refine ⟨v,by simp [columnRole,fits,v,dropColumn],?_,?_,?_,?_⟩
    · intro z diff
      rw [show v z = u z by simp [v,dropColumn,show z.val ≠ t by omega,show z.val ≠ d by omega]]
      exact outside z (by omega)
    · intro z; change dropColumn u d t z ≠ .P
      unfold dropColumn; split
      · simp
      · split
        · simp
        · exact pins z
    · intro z
      by_cases dest : z.val = t
      · simp [v,dropColumn,dest,noCrystal z (by omega) (by omega)]
      · by_cases source : z.val = d
        · simp only [v,dropColumn,ite_eq_right dest,ite_eq_left source]
          simp [noCrystal z (by omega) (by omega)]
        · simp [v,dropColumn,dest,source,crystals]
    · intro made
      refine inverse (raise_ordinary_restore u D T high ?_ ?_ ?_ floor pins made)
      · exact (outside D (by exact Or.inl (Nat.le_refl _))).trans dRead
      · exact (outside T (by left; exact Nat.le_of_lt high)).trans tRead
      · intro z lo hi; exact (outside z (Or.inl (Nat.le_of_lt lo))).trans (corridor z lo hi)

private theorem pin_free_regular_core {positive : 0 < H} (col : Fin H → Role) (top : Fin H)
    (cap : ∀ z, top.val < z.val → col z = .empty) (pins : ∀ z, col z ≠ .P)
    (under : ∀ r, 0 < r → r ≤ top.val → columnRole col r = .C → columnRole col (r-1) ≠ .empty)
    (cover : ∀ r, r < top.val → columnRole col r = .C → columnRole col (r+1) ≠ .empty) :
    SpatialMake (withPillar positive col 1) := by
  let h := top.val + 1
  let fill (z : Fin H) : Role := if z.val < h ∧ col z = .empty then .C else col z
  have fits : h ≤ H := top.isLt
  have filled : SpatialMake (columnGrid positive fill 0) := by
    apply tight_column_spatialMake fill h (by simp [h]) fits
    · intro z lo
      have noPin := pins z
      cases cell : col z <;> simp [fill,lo,cell] at noPin ⊢
    · intro z hi
      have room : top.val < z.val := by dsimp [h] at hi; omega
      simp [fill,Nat.not_lt_of_ge hi,cap z room]
  refine erase_column_holes col fill h filled (by intro z; rfl) ?_ (fun z hi => cap z (by dsimp [h] at hi; omega))
    (fun z _ pin => (pins z pin).elim)
  intro z upper
  have room : z + 1 ≤ top.val := by dsimp [h] at upper; omega
  exact ⟨fun h => cover z (by omega) h.1 h.2, fun h => by
    have previous : z + 1 - 1 = z := by omega
    exact under (z+1) (by omega) room h.2 (previous.symm ▸ h.1)⟩

/-- The lower end of a short preparation chain or the source of a long-crystal ring move. -/
private def CoreEGap (col : Fin H → Role) (r : Nat) : Prop :=
  ∃ a < r - 1, columnRole col a = .N ∧
    (∀ k < r, columnRole col k = .C → k + 1 < a) ∧
    ((r + 2 < H ∧ columnRole col (r+1) = .C ∧ columnRole col (r+2) = .C ∧
        ∀ k, a < k → k < r → columnRole col k = .empty) ∨
      (a = 0 ∨ columnRole col (a-1) = .N))

private theorem repair_E_gap {positive : 0 < H} (col : Fin H → Role) (r : Nat)
    (fits : r < H) (crystal : columnRole col r = .C) (gap : columnRole col (r-1) = .empty)
    (pins : ∀ z, col z ≠ .P) (resource : CoreEGap col r) :
    ∃ (a : Nat) (v : Fin H → Role), a < r - 1 ∧
      (∀ k < r, columnRole col k = .C → k + 1 < a) ∧
      columnRole v (r-1) = .N ∧ (∀ z, z.val < a ∨ r ≤ z.val → v z = col z) ∧
      (∀ z, v z ≠ .P) ∧ (∀ z, v z = .C ↔ col z = .C) ∧
      (SpatialMake (withPillar positive v 1) → SpatialMake (withPillar positive col 1)) := by
  obtain ⟨a,bound,source,preservesCover,action⟩ := resource
  have noC (z : Fin H) (lo : a ≤ z.val) (hi : z.val < r) : col z ≠ .C := by
    intro eq
    have before := preservesCover z.val hi (by simpa [columnRole,z.isLt] using eq)
    omega
  rcases action with ⟨tall,c1,c2,hole⟩ | anchored
  · let v := dropColumn col a (r-1)
    refine ⟨a,v,bound,preservesCover,by simp [columnRole,show r - 1 < H by omega,v,dropColumn],?_,?_,?_,?_⟩
    · intro z outside; simp [v,dropColumn,show z.val ≠ a by omega,show z.val ≠ r - 1 by omega]
    · intro z; change dropColumn col a (r-1) z ≠ .P
      unfold dropColumn; split
      · simp
      · split
        · simp
        · exact pins z
    · intro z
      by_cases gone : z.val = a
      · have notC := noC z (by omega) (by omega)
        simp [v,dropColumn,gone,show a ≠ r - 1 by omega,notC]
      · by_cases arrives : z.val = r - 1
        · have notC := noC z (by omega) (by omega)
          simp [v,dropColumn,arrives,notC]
        · simp [v,dropColumn,gone,arrives]
    · intro made
      have recovered := ring_drop_spatialMake v (r-1) a r (by omega) (by omega) tall
        (by simp [v,dropColumn]) (by
          intro z lo hi; by_cases atA : z.val = a
          · simp only [v,dropColumn,ite_eq_right (show z.val ≠ r-1 by omega),ite_eq_left atA]
          · have cell := hole z.val (by omega) (by omega)
            simp [v,dropColumn, atA,show z.val ≠ r-1 by omega, show col z = .empty by simpa [columnRole,z.isLt] using cell])
        (by intro z lo hi; omega)
        (by simpa [v,dropColumn,columnRole,fits,show r ≠ a by omega,show r ≠ r-1 by omega] using crystal)
        (by simpa [v,dropColumn,columnRole,show r+1 < H by omega,show r+1 ≠ a by omega,show r+1 ≠ r-1 by omega] using c1)
        (by simpa [v,dropColumn,columnRole,tall,show r+2 ≠ a by omega,show r+2 ≠ r-1 by omega] using c2) made
      have eq : dropColumn v (r-1) a = col :=
        dropColumn_reverse col ⟨a,by omega⟩ ⟨r-1,by omega⟩ bound
          (by simpa [columnRole,show a < H by omega] using source)
          (by simpa [columnRole,show r-1 < H by omega] using gap)
      rwa [eq] at recovered
  · obtain ⟨v,desired,outside,noPins,crystals,restore⟩ := weak_raise_from_anchor (positive := positive) col a (r-1)
      bound (by omega) source anchored gap pins (fun z low hi => noC z low (by omega))
    exact ⟨a,v,bound,preservesCover,desired,fun z h => outside z (by omega),noPins,crystals,restore⟩

private theorem core_E_induction {positive : 0 < H} (col : Fin H → Role) (top : Fin H) (limit : Nat)
    (cap : ∀ z : Fin H, top.val < z.val → col z = .empty) (pins : ∀ z, col z ≠ .P)
    (cover : ∀ r < top.val, columnRole col r = .C → columnRole col (r+1) ≠ .empty)
    (resources : ∀ r < H, 0 < r → columnRole col r = .C → columnRole col (r-1) = .empty → CoreEGap col r)
    (bounded : ∀ r < H, 0 < r → columnRole col r = .C → columnRole col (r-1) = .empty → r ≤ limit) :
    SpatialMake (withPillar positive col 1) := by
  induction limit generalizing col with
  | zero =>
    apply pin_free_regular_core col top cap pins _ cover
    intro r pos rt c gap
    have le := bounded r (Nat.lt_of_le_of_lt rt top.isLt) pos c gap
    omega
  | succ k ih =>
    let r := k + 1
    by_cases atTop : r < H ∧ columnRole col r = .C ∧ columnRole col (r-1) = .empty
    · obtain ⟨fit,role,gap⟩ := atTop
      obtain ⟨a,v,ha,preservesCover,filled,outside,noPins,same,restore⟩ :=
        repair_E_gap (positive := positive) col r fit role gap pins (resources r fit (by dsimp [r]; omega) role gap)
      have boundTop : r ≤ top.val := by
        by_cases hi : top.val < r
        · have empty := cap ⟨r,fit⟩ hi
          simp [columnRole,fit,empty] at role
        · omega
      have unchanged (s : Nat) (h : s < a ∨ r ≤ s) : columnRole v s = columnRole col s := by
        by_cases fit : s < H
        · simpa [columnRole,fit] using outside ⟨s,fit⟩ h
        · simp [columnRole,fit]
      have sameCrystal (s : Nat) : columnRole v s = .C ↔ columnRole col s = .C := by
        by_cases fit : s < H
        · simpa [columnRole,fit] using same ⟨s,fit⟩
        · simp [columnRole,fit]
      have nextCover (s : Nat) (lo : s < top.val) (c : columnRole v s = .C) : columnRole v (s+1) ≠ .empty := by
        have old := (sameCrystal s).mp c
        by_cases low : s < r
        · rw [unchanged _ (Or.inl (preservesCover s low old))]; exact cover _ lo old
        · rw [unchanged _ (Or.inr (by omega))]; exact cover _ lo old
      have still (s : Nat) (within : s < H) (pos : 0 < s) (nowC : columnRole v s = .C)
          (newGap : columnRole v (s-1) = .empty) : s < r ∧ columnRole col s = .C ∧ columnRole col (s-1) = .empty := by
        have old := (sameCrystal s).mp nowC
        by_cases topGap : s = r
        · subst s; rw [filled] at newGap; contradiction
        by_cases lo : s < r
        · exact ⟨lo,old, (unchanged _ (Or.inl (by have := preservesCover s lo old; omega))).symm.trans newGap⟩
        have pre := (unchanged (s-1) (Or.inr (by omega))).symm.trans newGap
        have stop := bounded s within pos old pre
        change s ≤ r at stop
        omega
      apply restore
      refine ih v (fun z high => (outside z (Or.inr (by omega))).trans (cap z high)) noPins nextCover ?_ ?_
      · intro s valid positive c gap'
        obtain ⟨lo,old,wasGap⟩ := still s valid positive c gap'
        have belowA := preservesCover s lo old
        obtain ⟨b,hb,normal,floor,access⟩ := resources s valid positive old wasGap
        refine ⟨b,hb,(unchanged _ (Or.inl (by omega))).trans normal,?_,?_⟩
        · intro l before crystal; exact floor l before ((sameCrystal l).mp crystal)
        · rcases access with ⟨high,c1,c2,between⟩ | ground
          · refine Or.inl ⟨high,(sameCrystal _).mpr c1,(sameCrystal _).mpr c2,?_⟩
            intro z lo hi; exact (unchanged z (Or.inl (by omega))).trans (between z lo hi)
          · rcases ground with atZero | lowN
            · exact Or.inr (Or.inl atZero)
            · exact Or.inr (Or.inr ((unchanged _ (Or.inl (by omega))).trans lowN))
      · intro s valid positive c gap'; have h := (still s valid positive c gap').1; dsimp [r] at h; omega
    · refine ih col cap pins cover resources ?_
      intro s fit pos c gap
      have lo := bounded s fit pos c gap
      by_cases same : s = r
      · subst s; exact (atTop ⟨fit,c,gap⟩).elim
      · change s ≤ r at lo; dsimp [r] at *; omega

/-- Manufacture a pin-free core from its interval witnesses, preserving every lower crystal cover. -/
private theorem supported_core_E_of_resources {positive : 0 < H} (col : Fin H → Role) (top : Fin H)
    (cap : ∀ z : Fin H, top.val < z.val → col z = .empty) (pins : ∀ z, col z ≠ .P)
    (cover : ∀ r < top.val, columnRole col r = .C → columnRole col (r+1) ≠ .empty)
    (resources : ∀ r < H, 0 < r → columnRole col r = .C → columnRole col (r-1) = .empty → CoreEGap col r) :
    SpatialMake (withPillar positive col 1) :=
  core_E_induction col top H cap pins cover resources (fun _ fit _ _ _ => Nat.le_of_lt fit)

private theorem preceding_crystal_dominates (col : Fin H → Role) (r : Nat)
    {k : Nat} (before : k < r) (crystal : columnRole col k = .C) :
    ∃ last, ((List.range r).reverse).find? (fun z => columnRole col z == .C) = some last ∧ k ≤ last := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases found : columnRole col r = .C
    · exact ⟨r,by simp [List.range_succ,found],by omega⟩
    · have earlier : k < r := by
        by_cases same : k = r
        · subst k; exact (found crystal).elim
        · omega
      obtain ⟨last,here,le⟩ := ih earlier
      exact ⟨last,by simpa [List.range_succ,List.find?_cons,found] using here,le⟩

/-- Interpret the short-interval witnesses extracted by the executable column scan. -/
private theorem core_E_short_witness (col : Fin H → Role) (r : Nat)
    (room : r < H) (nonzero : 0 < r) (gap : columnRole col (r-1) = .empty)
    (noPins : ∀ z, col z ≠ .P)
    (choice :
      let prev := ((List.range r).reverse).find? (fun z => columnRole col z == .C)
      (prev.isNone && columnRole col 0 != .empty) = true ∨
        ((List.range (r-1)).any fun v => prev.all (· < v) &&
          columnRole col v != .empty && columnRole col (v+1) != .empty) = true) :
    CoreEGap col r := by
  let prev := ((List.range r).reverse).find? (fun z => columnRole col z == .C)
  have notPin (k : Nat) (fit : k < H) : columnRole col k ≠ .P := by simpa [columnRole,fit] using noPins ⟨k,fit⟩
  have ordinary (k : Nat) (fit : k < H) (live : columnRole col k ≠ .empty) (notC : columnRole col k ≠ .C) :
      columnRole col k = .N := by
    have np := notPin k fit
    cases read : columnRole col k <;> simp_all
  change (_ && _) = true ∨ _ at choice
  rcases choice with grounded | pair
  · obtain ⟨missing,live⟩ := Bool.and_eq_true_iff.mp grounded
    have noPrev (k : Nat) (lo : k < r) : columnRole col k ≠ .C := by
      intro crystal
      obtain ⟨last,eq,_⟩ := preceding_crystal_dominates col r lo crystal
      change prev = some last at eq
      change prev.isNone = true at missing
      rw [eq] at missing; contradiction
    have filled : columnRole col 0 ≠ .empty := by simpa using live
    have aboveGround : 0 < r - 1 := by
      by_cases eq : r - 1 = 0
      · rw [eq] at gap; exact (filled gap).elim
      · omega
    exact ⟨0,aboveGround,ordinary 0 (by omega) filled (noPrev 0 nonzero),
      fun k hk hc => (noPrev k hk hc).elim,Or.inr (Or.inl rfl)⟩
  · obtain ⟨v,hv,flags⟩ := List.any_eq_true.mp pair
    have hi : v < r - 1 := List.mem_range.mp hv
    obtain ⟨warn,upperLive⟩ := Bool.and_eq_true_iff.mp flags
    obtain ⟨left,lowerLive⟩ := Bool.and_eq_true_iff.mp warn
    have before (k : Nat) (hk : k < r) (kC : columnRole col k = .C) : k < v := by
      obtain ⟨last,eq,le⟩ := preceding_crystal_dominates col r hk kC
      change prev = some last at eq
      change prev.all (· < v) = true at left
      have limit : last < v := by simpa [eq] using left
      omega
    have lowN : columnRole col v = .N := ordinary v (by omega) (by simpa using lowerLive)
      (fun h => Nat.lt_irrefl _ (before v (by omega) h))
    have highN : columnRole col (v+1) = .N := ordinary (v+1) (by omega) (by simpa using upperLive)
      (fun h => by have := before (v+1) (by omega) h; omega)
    have fits : v + 1 < r - 1 := by
      by_cases eq : v + 1 = r - 1
      · rw [eq,gap] at highN; contradiction
      · omega
    exact ⟨v+1,fits,highN,fun k hk kc => by have := before k hk kc; omega,
      Or.inr (Or.inr (by simpa using lowN))⟩

/-- E branch on the actual Boolean scan: rule A supplies the cover and nearest ordinary source. -/
private theorem supported_core_E_of_scan {positive : 0 < H} (col : Fin H → Role) (top : Fin H) (bottom : Nat)
    (topC : col top = .C) (cap : ∀ z : Fin H, top.val < z.val → col z = .empty)
    (valid : A (columnGrid positive col 0)) (accepts : supportedColumn col = true)
    (first : (List.range H).find? (fun z => columnRole col z == .C) = some bottom)
    (ground : col ⟨0,positive⟩ ≠ .P)
    (few : ((List.range bottom).filter (fun z => columnRole col z == .empty)).length < 2) :
    SpatialMake (withPillar positive col 1) := by
  let raw := Grid.raw Role.empty (columnGrid positive col 0)
  obtain ⟨_,prefixPins,foot,bridge⟩ := (admissible_iff_column_rules _).mp valid
  have read (r : Nat) : raw ⟨r,0⟩ = columnRole col r := by
    by_cases fit : r < H <;> simp [raw,Grid.raw,columnGrid,columnRole,fit]
  have atTop : columnRole col top.val = .C := by simpa [columnRole,top.isLt] using topC
  have noPins (z : Fin H) : col z ≠ .P := by
    intro pin
    by_cases hi : top.val < z.val
    · rw [cap z hi] at pin; contradiction
    by_cases same : z.val = top.val
    · cases Fin.ext same; rw [topC] at pin; contradiction
    have lo : z.val < top.val := by omega
    have pinRaw : raw ⟨z.val,0⟩ = .P := by rw [read]; simpa [columnRole,z.isLt] using pin
    have grounded := prefixPins top.val top.isLt 0 ((read _).trans atTop) z.val lo pinRaw 0 (Nat.zero_le _)
    exact ground (by simpa [columnRole,positive] using (read 0).symm.trans grounded)
  have cover (r : Nat) (lo : r < top.val) (crystal : columnRole col r = .C) : columnRole col (r+1) ≠ .empty := by
    intro gap
    have fits : r + 1 < top.val := by
      by_cases eq : r + 1 = top.val
      · rw [eq,atTop] at gap; contradiction
      · omega
    exact (bridge 0 r top.val lo top.isLt ((read _).trans crystal) ((read _).trans atTop)
      ⟨r+1,by omega,fits,(read _).trans gap⟩).1 ((read _).trans gap)
  apply supported_core_E_of_resources col top cap noPins cover
  intro r fit positiveR crystal gap
  let test (z : Nat) : Bool :=
    if 0 < z && (columnRole col z == .C) && columnRole col (z-1) == .empty then
      let prev := ((List.range z).reverse).find? (fun k => columnRole col k == .C)
      (z + 3 ≤ H && columnRole col (z+1) == .C && columnRole col (z+2) == .C) ||
      (prev.isNone && columnRole col 0 != .empty) ||
        ((List.range (z-1)).any fun v => prev.all (· < v) && columnRole col v != .empty && columnRole col (v+1) != .empty)
    else true
  have noGroundPin : columnRole col 0 ≠ .P := by simpa [columnRole,positive] using ground
  have allPass : (List.range H).all test = true := by
    have groundFlag : (columnRole col 0 == .P) = false :=
      Bool.eq_false_iff.mpr (fun h => noGroundPin (beq_iff_eq.mp h))
    have countFlag : decide (2 ≤ ((List.range bottom).filter (fun z => columnRole col z == .empty)).length) = false :=
      decide_eq_false (by omega)
    simpa only [supportedColumn,first,groundFlag,countFlag,Bool.false_or] using accepts
  have testPass := List.all_eq_true.mp allPass r (List.mem_range.mpr fit)
  have tested : (0 < r && (columnRole col r == .C) && columnRole col (r-1) == .empty) = true := by
    simp [positiveR,crystal,gap]
  unfold test at testPass
  rw [ite_eq_left tested] at testPass
  rcases Bool.or_eq_true_iff.mp testPass with left | pair
  · rcases Bool.or_eq_true_iff.mp left with triple | grounded
    · obtain ⟨two,height2⟩ := Bool.and_eq_true_iff.mp triple
      obtain ⟨height,height1⟩ := Bool.and_eq_true_iff.mp two
      obtain ⟨a,lo,source,holes⟩ := foot r fit 0 ((read _).trans crystal) positiveR ((read _).trans gap)
      have there : columnRole col a = .N := (read _).symm.trans source
      have room : a < r - 1 := by
        by_cases eq : a = r - 1
        · rw [eq,gap] at there; contradiction
        · omega
      have noLower (k : Nat) (hk : k < r) (kc : columnRole col k = .C) : k + 1 < a := by
        have gapBetween : k < r - 1 := by
          by_cases equal : k = r - 1
          · rw [equal,gap] at kc; contradiction
          · omega
        obtain ⟨_,p,q,pLow,pq,qHi,_,qN⟩ := bridge 0 k r hk fit ((read _).trans kc) ((read _).trans crystal)
          ⟨r-1,gapBetween,by omega,(read _).trans gap⟩
        have bound : q ≤ a := by
          by_cases more : a < q
          · have empty := holes q more qHi; rw [qN] at empty; contradiction
          · omega
        omega
      refine ⟨a,room,there,noLower,Or.inl ⟨by have h : r + 3 ≤ H := of_decide_eq_true height; omega,
        beq_iff_eq.mp height1,beq_iff_eq.mp height2,?_⟩⟩
      intro k lo hi; exact (read _).symm.trans (holes k lo hi)
    · exact core_E_short_witness col r fit positiveR gap noPins (Or.inl grounded)
  · exact core_E_short_witness col r fit positiveR gap noPins (Or.inr pair)

/-- Bottom resources D in the supported-column scan. -/
def supportedColumnD (col : Fin H → Role) : Bool :=
  match (List.range H).find? (fun z => columnRole col z == .C) with
  | none => true
  | some bottom => columnRole col 0 == .P || ((List.range bottom).filter (fun z => columnRole col z == .empty)).length ≥ 2

/-- Manufacture the E core when the supported-column scan succeeds without using bottom resources D. -/
theorem supported_core_E_spatialMake {positive : 0 < H} (col : Fin H → Role) (top : Fin H)
    (topC : col top = .C) (cap : ∀ z : Fin H, top.val < z.val → col z = .empty)
    (valid : A (columnGrid positive col 0)) (accepts : supportedColumn col = true)
    (failsD : supportedColumnD col = false) : SpatialMake (withPillar positive col 1) := by
  cases first : (List.range H).find? (fun z => columnRole col z == .C) with
  | none => simp [supportedColumnD,first] at failsD
  | some bottom =>
    have ground : col ⟨0,positive⟩ ≠ .P := by
      intro pin
      have role : columnRole col 0 = .P := by simpa [columnRole,positive] using pin
      simp [supportedColumnD,first,role] at failsD
    have few : ((List.range bottom).filter (fun z => columnRole col z == .empty)).length < 2 := by
      apply Classical.byContradiction
      intro count
      have more : 2 ≤ ((List.range bottom).filter (fun z => columnRole col z == .empty)).length := Nat.le_of_not_gt count
      simp [supportedColumnD,first,more] at failsD
    exact supported_core_E_of_scan col top bottom topC cap valid accepts first ground few

/-- A crystal foot over a gap and its nearest ordinary cell. The prepared cell is at `r - 1`. -/
def CrystalFootDrop (col : Fin H → Role) (d r : Nat) : Prop :=
  r < H ∧ d + 1 < r ∧ columnRole col r = .C ∧ columnRole col d = .N ∧
    ∀ z, d < z → z < r → columnRole col z = .empty

theorem crystalFootDrop_exists {positive : 0 < H} (col : Fin H → Role)
    (valid : A (columnGrid positive col 0)) {r : Nat} (fit : r < H) (pos : 0 < r)
    (crystal : columnRole col r = .C) (gap : columnRole col (r - 1) = .empty) :
    ∃ d, CrystalFootDrop col d r := by
  let raw := Grid.raw Role.empty (columnGrid positive col 0)
  obtain ⟨_,_,foot,_⟩ := (admissible_iff_column_rules _).mp valid
  have read (z : Nat) : raw ⟨z,0⟩ = columnRole col z := by
    by_cases fits : z < H <;> simp [raw,Grid.raw,columnGrid,columnRole,fits]
  obtain ⟨d,under,source,holes⟩ := foot r fit 0 ((read _).trans crystal) pos ((read _).trans gap)
  have ordinary := (read d).symm.trans source
  have room : d + 1 < r := by
    by_cases same : d = r - 1
    · rw [same,gap] at ordinary; contradiction
    · omega
  exact ⟨d,fit,room,crystal,ordinary,fun z lo hi => (read z).symm.trans (holes z lo hi)⟩

/-- Every lower crystal retains its immediate cover when the ordinary cell at `d` is raised. -/
theorem crystalFootDrop_above_lower_cover {positive : 0 < H} (col : Fin H → Role)
    (valid : A (columnGrid positive col 0)) {d r k : Nat}
    (record : CrystalFootDrop col d r) (below : k < r) (crystal : columnRole col k = .C) :
    k + 1 < d := by
  let raw := Grid.raw Role.empty (columnGrid positive col 0)
  obtain ⟨_,_,_,bridge⟩ := (admissible_iff_column_rules _).mp valid
  have read (z : Nat) : raw ⟨z,0⟩ = columnRole col z := by
    by_cases fits : z < H <;> simp [raw,Grid.raw,columnGrid,columnRole,fits]
  obtain ⟨fit,room,upper,_,holes⟩ := record
  have gap := holes (r - 1) (by omega) (by omega)
  have strictlyBelow : k < r - 1 := by
    by_cases same : k = r - 1
    · rw [same,gap] at crystal; contradiction
    · omega
  obtain ⟨_,a,b,lo,ab,hi,_,ordinary⟩ := bridge 0 k r below fit
    ((read _).trans crystal) ((read _).trans upper)
    ⟨r-1,strictlyBelow,by omega,(read _).trans gap⟩
  have bound : b ≤ d := by
    by_cases bound : b ≤ d
    · exact bound
    · have atB := (read b).symm.trans ordinary
      rw [holes b (by omega) hi] at atB
      contradiction
  omega

theorem crystalFootDrop_unique {col : Fin H → Role} {d e r : Nat}
    (first : CrystalFootDrop col d r) (second : CrystalFootDrop col e r) : d = e := by
  rcases Nat.lt_trichotomy d e with less | same | more
  · have empty := first.2.2.2.2 e less (by have := second.2.1; omega)
    rw [second.2.2.2.1] at empty; contradiction
  · exact same
  · have empty := second.2.2.2.2 d more (by have := first.2.1; omega)
    rw [first.2.2.2.1] at empty; contradiction

/-- Distinct drop intervals are separated by the lower crystal and its cover. -/
theorem crystalFootDrop_separated {positive : 0 < H} (col : Fin H → Role)
    (valid : A (columnGrid positive col 0)) {d r e t : Nat}
    (first : CrystalFootDrop col d r) (second : CrystalFootDrop col e t) (ordered : r < t) :
    r + 1 < e :=
  crystalFootDrop_above_lower_cover col valid second ordered first.2.2.1

theorem crystalFootDrop_pos_of_ground_pin {positive : 0 < H} {col : Fin H → Role}
    (ground : col ⟨0,positive⟩ = .P) {d r : Nat} (record : CrystalFootDrop col d r) :
    0 < d := by
  cases d with
  | zero =>
    have ordinary := record.2.2.2.1
    simp [columnRole,positive,ground] at ordinary
  | succ d => omega

/-- Prepare all the ordinary cells at their crystal feet before the common drop. -/
noncomputable def normalizeCrystalFeet (col : Fin H → Role) (z : Fin H) : Role := by
  classical
  exact if ∃ d, CrystalFootDrop col d (z.val + 1) then .N
    else if ∃ r, CrystalFootDrop col z.val r then .empty else col z

private theorem normalizeCrystalFeet_eq_of_material (col : Fin H → Role) (z : Fin H)
    (live : col z ≠ .empty) (keep : ¬ ∃ r, CrystalFootDrop col z.val r) :
    normalizeCrystalFeet col z = col z := by
  classical
  have noArrival : ¬ ∃ d, CrystalFootDrop col d (z.val + 1) := by
    rintro ⟨d,record⟩
    have bound := record.2.1
    exact live (by simpa [columnRole,z.isLt] using record.2.2.2.2 z.val (by omega) (by omega))
  simp [normalizeCrystalFeet,noArrival,keep]

theorem normalizeCrystalFeet_crystal_iff (col : Fin H → Role) (z : Fin H) :
    normalizeCrystalFeet col z = .C ↔ col z = .C := by
  classical
  constructor
  · intro crystal
    unfold normalizeCrystalFeet at crystal
    split at crystal
    · contradiction
    · split at crystal <;> first | contradiction | exact crystal
  · intro crystal
    apply Eq.trans (normalizeCrystalFeet_eq_of_material col z (by simp [crystal]) ?_) crystal
    rintro ⟨r,record⟩
    simpa [columnRole,z.isLt,crystal] using record.2.2.2.1

theorem normalizeCrystalFeet_pin_iff (col : Fin H → Role) (z : Fin H) :
    normalizeCrystalFeet col z = .P ↔ col z = .P := by
  classical
  constructor
  · intro needle
    unfold normalizeCrystalFeet at needle
    split at needle
    · contradiction
    · split at needle <;> first | contradiction | exact needle
  · intro needle
    apply Eq.trans (normalizeCrystalFeet_eq_of_material col z (by simp [needle]) ?_) needle
    rintro ⟨r,record⟩
    simpa [columnRole,z.isLt,needle] using record.2.2.2.1

/-- After normalizing, each crystal above ground has a nonempty cell directly underneath. -/
theorem normalizeCrystalFeet_crystal_foot {positive : 0 < H} (col : Fin H → Role)
    (valid : A (columnGrid positive col 0)) (z : Fin H) (pos : 0 < z.val)
    (crystal : normalizeCrystalFeet col z = .C) :
    normalizeCrystalFeet col ⟨z.val - 1,by omega⟩ ≠ .empty := by
  classical
  let u : Fin H := ⟨z.val-1,by omega⟩
  have atZ := (normalizeCrystalFeet_crystal_iff col z).mp crystal
  have next : u.val + 1 = z.val := by dsimp [u]; omega
  by_cases hole : col u = .empty
  · obtain ⟨d,record⟩ := crystalFootDrop_exists col valid z.isLt pos
      (by simpa [columnRole,z.isLt] using atZ)
      (by simpa [columnRole,u,show z.val - 1 < H by omega] using hole)
    have arrival : ∃ a, CrystalFootDrop col a (u.val + 1) := ⟨d,next.symm ▸ record⟩
    change normalizeCrystalFeet col u ≠ .empty
    simp [normalizeCrystalFeet,arrival]
  · have stays : ¬ ∃ r, CrystalFootDrop col u.val r := by
      rintro ⟨r,record⟩
      have room := record.2.1
      have empty := record.2.2.2.2 z.val (by omega) (by omega)
      simp [columnRole,z.isLt,atZ] at empty
    change normalizeCrystalFeet col u ≠ .empty
    rw [normalizeCrystalFeet_eq_of_material col u hole stays]
    exact hole

/-- Normalization also preserves the original immediate cover of each crystal. -/
theorem normalizeCrystalFeet_preserves_cover {positive : 0 < H} (col : Fin H → Role)
    (valid : A (columnGrid positive col 0)) (z : Fin H) (room : z.val + 1 < H)
    (crystal : col z = .C) (live : col ⟨z.val + 1,room⟩ ≠ .empty) :
    normalizeCrystalFeet col ⟨z.val + 1,room⟩ = col ⟨z.val + 1,room⟩ := by
  apply normalizeCrystalFeet_eq_of_material col _ live
  rintro ⟨r,record⟩
  change CrystalFootDrop col (z.val + 1) r at record
  have bound := record.2.1
  have above := crystalFootDrop_above_lower_cover col valid (k := z.val) record (by omega)
    (by simpa [columnRole,z.isLt] using crystal)
  omega

/-- The normalized column realizes every drop record: the source is ordinary and the
entire target interval underneath it is empty. -/
theorem normalizeCrystalFeet_drop_ready {positive : 0 < H} (col : Fin H → Role)
    (valid : A (columnGrid positive col 0)) {d r : Nat} (record : CrystalFootDrop col d r) :
    columnRole (normalizeCrystalFeet col) (r - 1) = .N ∧
      ∀ z, d ≤ z → z < r - 1 → columnRole (normalizeCrystalFeet col) z = .empty := by
  classical
  have fits := record.1
  have room := record.2.1
  have source : ∃ e, CrystalFootDrop col e (r - 1 + 1) := ⟨d,by simpa [show r - 1 + 1 = r by omega] using record⟩
  refine ⟨by simp [columnRole,show r - 1 < H by omega,normalizeCrystalFeet,source],?_⟩
  intro z lo hi
  have bounded : z < H := by omega
  have noArrival : ¬ ∃ e, CrystalFootDrop col e (z + 1) := by
    rintro ⟨e,other⟩
    have separated := crystalFootDrop_separated col valid other record (by omega)
    omega
  by_cases atD : z = d
  · subst z
    have leave : ∃ t, CrystalFootDrop col d t := ⟨r,record⟩
    simp [columnRole,bounded,normalizeCrystalFeet,noArrival,leave]
  · have hole := record.2.2.2.2 z (by omega) (by omega)
    have hole' : col ⟨z,bounded⟩ = .empty := by simpa [columnRole,bounded] using hole
    simp [columnRole,bounded,normalizeCrystalFeet,noArrival,hole']

theorem normalizeCrystalFeet_preserves_top {col : Fin H → Role} {top : Fin H}
    (cap : ∀ z : Fin H, top.val < z.val → col z = .empty) (z : Fin H) (above : top.val < z.val) :
    normalizeCrystalFeet col z = .empty := by
  classical
  have noArrival : ¬ ∃ d, CrystalFootDrop col d (z.val + 1) := by
    rintro ⟨d,record⟩
    have fits := record.1
    have crystal := record.2.2.1
    have tooHigh : top.val < (⟨z.val + 1,fits⟩ : Fin H).val := by
      change top.val < z.val + 1
      omega
    simp [columnRole,fits,cap _ tooHigh] at crystal
  simp [normalizeCrystalFeet,noArrival,cap z above]

/-- Normalization leaves the floor of a drop unchanged, including a vacant floor that
needs the auxiliary column. Earlier drops end strictly below that floor. -/
theorem normalizeCrystalFeet_preserves_floor {positive : 0 < H} (col : Fin H → Role)
    (valid : A (columnGrid positive col 0)) {d r : Nat} (record : CrystalFootDrop col d r) (pos : 0 < d) :
    columnRole (normalizeCrystalFeet col) (d - 1) = columnRole col (d - 1) := by
  classical
  have fits := record.1
  have room := record.2.1
  have bounded : d - 1 < H := by omega
  have noArrival : ¬ ∃ e, CrystalFootDrop col e (d - 1 + 1) := by
    rintro ⟨e,other⟩
    have separated := crystalFootDrop_separated col valid other record (by omega)
    omega
  have noDeparture : ¬ ∃ t, CrystalFootDrop col (d - 1) t := by
    rintro ⟨t,other⟩
    rcases Nat.lt_trichotomy t r with before | same | after
    · have separated := crystalFootDrop_separated col valid other record before
      have atT := other.2.1
      omega
    · subst t
      have eq := crystalFootDrop_unique other record
      omega
    · have separated := crystalFootDrop_separated col valid record other after
      omega
  simp [columnRole,bounded,normalizeCrystalFeet,noArrival,noDeparture]

private theorem normalized_ordinary_witness (col : Fin H → Role) (a : Nat)
    (bound : a < H) (ordinary : columnRole col a = .N) :
    ∃ b, a ≤ b ∧ b < H ∧ columnRole (normalizeCrystalFeet col) b = .N ∧
      ∀ u, a < u → columnRole col u ≠ .empty → b < u := by
  classical
  by_cases leaves : ∃ r, CrystalFootDrop col a r
  · obtain ⟨r,record⟩ := leaves
    have fit := record.1
    have room := record.2.1
    have arrives : ∃ d, CrystalFootDrop col d (r - 1 + 1) := ⟨a,by simpa [show r - 1 + 1 = r by omega] using record⟩
    refine ⟨r-1,by omega,by omega,by simp [columnRole,show r-1 < H by omega,normalizeCrystalFeet,arrives],?_⟩
    intro u lo live
    by_cases hi : u < r
    · exact (live (record.2.2.2.2 u lo hi)).elim
    · omega
  · have cell : col ⟨a,bound⟩ = .N := by simpa [columnRole,bound] using ordinary
    refine ⟨a,Nat.le_refl _,bound,?_,fun _ h _ => h⟩
    rw [columnRole, dite_eq_left bound, normalizeCrystalFeet_eq_of_material col _ (by simp [cell]) leaves, cell]

/-- The normal form retains rule A: ordinary witnesses cannot overtake another occupied cell. -/
theorem normalizeCrystalFeet_preserves_A {positive : 0 < H} (col : Fin H → Role)
    (valid : A (columnGrid positive col 0)) : A (columnGrid positive (normalizeCrystalFeet col) 0) := by
  let raw := Grid.raw Role.empty (columnGrid positive col 0)
  let out := Grid.raw Role.empty (columnGrid positive (normalizeCrystalFeet col) 0)
  have read (profile : Fin H → Role) (z : Nat) (q : Fin 4) :
      Grid.raw Role.empty (columnGrid positive profile 0) ⟨z,q⟩ = if q = 0 then columnRole profile z else .empty := by
    by_cases h : z < H <;> simp [Grid.raw,columnGrid,columnRole,h]
  have old (z : Nat) : raw ⟨z,0⟩ = columnRole col z := by simp [raw,read]
  have new (z : Nat) : out ⟨z,0⟩ = columnRole (normalizeCrystalFeet col) z := by simp [out,read]
  have sameP (z : Nat) : out ⟨z,0⟩ = .P ↔ raw ⟨z,0⟩ = .P := by
    rw [new,old]
    by_cases fit : z < H <;> simp [columnRole,fit,normalizeCrystalFeet_pin_iff]
  have sameC (z : Nat) : out ⟨z,0⟩ = .C ↔ raw ⟨z,0⟩ = .C := by
    rw [new,old]
    by_cases fit : z < H <;> simp [columnRole,fit,normalizeCrystalFeet_crystal_iff]
  have only (z : Nat) (q : Fin 4) (live : out ⟨z,q⟩ ≠ .empty) : q = 0 := by
    by_cases main : q = 0
    · exact main
    · exact (live (by simp [out,read,main])).elim
  obtain ⟨pins,prefixPins,_,bridge⟩ := (admissible_iff_column_rules _).mp valid
  apply (admissible_iff_column_rules _).mpr
  change supportedPins out H = true ∧ PinPrefix out H ∧ CrystalLowerStop out H ∧ CrystalBridge out H
  refine ⟨(supportedPins_iff _ _).mpr ?_,?_,?_,?_⟩
  · intro z fit q needle nextFit
    obtain rfl := only (z + 1) q (by simp [needle])
    have before : raw ⟨z,0⟩ ≠ .empty :=
      (supportedPins_iff _ _).mp pins z fit 0 ((sameP _).mp needle) nextFit
    rw [old] at before
    have cell : col ⟨z,fit⟩ ≠ .empty := by simpa [columnRole,fit] using before
    have stays : ¬ ∃ r, CrystalFootDrop col z r := by
      rintro ⟨r,record⟩
      have room := record.2.1
      have empty := record.2.2.2.2 (z+1) (by omega) (by omega)
      have previous := (sameP _).mp needle
      rw [old,empty] at previous; contradiction
    rw [new,columnRole,dite_eq_left fit,normalizeCrystalFeet_eq_of_material col _ cell stays]
    exact cell
  · intro z fit q crystal y below needle t under
    obtain rfl := only z q (by simp [crystal])
    exact (sameP _).mpr (prefixPins z fit 0 ((sameC _).mp crystal) y below ((sameP _).mp needle) t under)
  · intro z fit q crystal pos hole
    obtain rfl := only z q (by simp [crystal])
    have atZ : normalizeCrystalFeet col ⟨z,fit⟩ = .C := by
      simpa [new,columnRole,fit] using crystal
    have foot := normalizeCrystalFeet_crystal_foot col valid ⟨z,fit⟩ pos atZ
    rw [new,columnRole,dite_eq_left (show z - 1 < H by omega)] at hole
    exact (foot hole).elim
  · intro q l u lo fit lower upper vacant
    obtain rfl := only l q (by simp [lower])
    have oldLower := (sameC _).mp lower
    have oldUpper := (sameC _).mp upper
    have atU : columnRole col u = .C := (old u).symm.trans oldUpper
    have oldGap : ∃ z, l < z ∧ z < u ∧ raw ⟨z,0⟩ = .empty := by
      obtain ⟨z,below,above,hole⟩ := vacant
      have zFit : z < H := by omega
      classical
      by_cases leaves : ∃ r, CrystalFootDrop col z r
      · obtain ⟨r,record⟩ := leaves
        have room := record.2.1
        have limit : r ≤ u := by
          by_cases lt : u < r
          · rw [record.2.2.2.2 u above lt] at atU; contradiction
          · omega
        exact ⟨z+1,by omega,by omega,(old _).trans (record.2.2.2.2 _ (by omega) (by omega))⟩
      · refine ⟨z,below,above,?_⟩
        rw [old,columnRole,dite_eq_left zFit]
        by_cases live : col ⟨z,zFit⟩ = .empty
        · exact live
        · rw [new,columnRole,dite_eq_left zFit,normalizeCrystalFeet_eq_of_material col _ live leaves] at hole
          contradiction
    obtain ⟨cover,a,b,la,ab,bu,atA,atB⟩ := bridge 0 l u lo fit oldLower oldUpper oldGap
    have coverFit : l + 1 < H := by omega
    have lowerFit : l < H := by omega
    have crystal : col ⟨l,lowerFit⟩ = .C := by simpa [old,columnRole,lowerFit] using oldLower
    have still : col ⟨l+1,coverFit⟩ ≠ .empty := by
      change raw ⟨l+1,0⟩ ≠ .empty at cover
      simpa [old,columnRole,coverFit] using cover
    have readCover := normalizeCrystalFeet_preserves_cover col valid ⟨l,lowerFit⟩ coverFit crystal still
    refine ⟨by rw [new,columnRole,dite_eq_left coverFit,readCover]; exact still,?_⟩
    have ordinaryA : columnRole col a = .N := (old a).symm.trans atA
    have ordinaryB : columnRole col b = .N := (old b).symm.trans atB
    obtain ⟨a',aa,_,na,orderA⟩ := normalized_ordinary_witness col a (by omega) ordinaryA
    obtain ⟨b',bb,_,nb,orderB⟩ := normalized_ordinary_witness col b (by omega) ordinaryB
    have distinct := orderA b ab (by simp [ordinaryB])
    have inside := orderB u bu (by simp [atU])
    exact ⟨a',b',by omega,by omega,inside,(new _).trans na,(new _).trans nb⟩

/-- Remove the ground pin of the normalized column and fill its remaining vacancies
through the top crystal. The temporary crystals provide material for the trigger cut-off. -/
noncomputable def groundPinBatchColumn (col : Fin H → Role) (top : Fin H) (z : Fin H) : Role :=
  if room : z.val < top.val then
    let cell := normalizeCrystalFeet col ⟨z.val + 1,by omega⟩
    if cell = .empty then .C else cell
  else .empty

/-- The shifted and filled D-pin input column has a manufacturing tree before attaching
the ordinary pillar and the two trigger columns. -/
theorem groundPinBatchColumn_spatialMake {positive : 0 < H} (col : Fin H → Role) (top : Fin H)
    (valid : A (columnGrid positive col 0)) (ground : col ⟨0,positive⟩ = .P)
    (crystal : col top = .C) : SpatialMake (columnGrid positive (groundPinBatchColumn col top) 0) := by
  let v := normalizeCrystalFeet col
  let raw := Grid.raw Role.empty (columnGrid positive v 0)
  have read (z : Nat) : raw ⟨z,0⟩ = columnRole v z := by
    by_cases b : z < H <;> simp [raw,Grid.raw,columnGrid,columnRole,b]
  have topC : v top = .C := (normalizeCrystalFeet_crystal_iff col top).mpr crystal
  have groundP : columnRole v 0 = .P := by
    simpa [columnRole,positive] using (normalizeCrystalFeet_pin_iff col ⟨0,positive⟩).mpr ground
  have topRole : columnRole v top.val = .C := by simpa [columnRole,top.isLt] using topC
  obtain ⟨k,below,stop,initial⟩ := pin_prefix_end v top.val ⟨top.val, Nat.le_refl _, by simp [topRole]⟩
  have kpos : 0 < k := by
    by_cases h : k = 0
    · exact False.elim (stop (h ▸ groundP))
    · omega
  obtain ⟨_,prefixPins,_,_⟩ := (admissible_iff_column_rules _).mp (normalizeCrystalFeet_preserves_A col valid)
  have noPin (z : Fin H) (lo : k ≤ z.val) (hi : z.val ≤ top.val) : v z ≠ .P := by
    intro p
    by_cases eq : z = top
    · subst z; rw [topC] at p; contradiction
    · have lt : z.val < top.val := by
        have neq : z.val ≠ top.val := fun h => eq (Fin.ext h)
        omega
      exact stop ((read k).symm.trans (prefixPins top.val top.isLt 0 ((read _).trans topRole) z.val lt
        ((read _).trans (by simpa [columnRole,z.isLt] using p)) k lo))
  let core (z : Fin H) := if bound : z.val + k ≤ top.val then
      let cell := v ⟨z.val + k,by omega⟩
      if cell = .empty then Role.C else cell
    else .empty
  have full (z : Fin H) (lo : z.val < top.val + 1 - k) : core z = .N ∨ core z = .C := by
    have bound : z.val + k ≤ top.val := by omega
    have fit : z.val + k < H := by have := top.isLt; omega
    have lower : k ≤ (⟨z.val+k,fit⟩ : Fin H).val := by change k ≤ z.val + k; omega
    have allowed := noPin ⟨z.val+k,fit⟩ lower bound
    cases role : v ⟨z.val+k,fit⟩ with
    | P => exact (allowed role).elim
    | empty | N | C => simp [core,bound,role]
  have made := pin_prefix_column_spatialMake (positive := positive) core (top.val + 1 - k) (k - 1)
    (by omega) (by have := top.isLt; omega) full
    (fun z hi => by simp [core, show ¬ z.val + k ≤ top.val by omega])
  have eq : pinPrefixColumn core (k - 1) = groundPinBatchColumn col top := by
    funext z
    by_cases low : z.val < k - 1
    · have room : z.val < top.val := by omega
      have atOld := initial (z.val + 1) (by omega)
      have fit : z.val + 1 < H := by have := top.isLt; omega
      have cell : v ⟨z.val+1,fit⟩ = .P := by simpa [columnRole,fit] using atOld
      simp [pinPrefixColumn,low,groundPinBatchColumn,room,cell,v]
    · have index : z.val - (k - 1) + k = z.val + 1 := by omega
      by_cases room : z.val < top.val
      · simp [pinPrefixColumn,low,core,index,groundPinBatchColumn,room,show z.val + 1 ≤ top.val by omega,v]
      · simp [pinPrefixColumn,low,core,index,groundPinBatchColumn,room,show ¬ z.val + 1 ≤ top.val by omega]
  rwa [eq] at made

/-- Add the full ordinary pillar required by the batch-pin assembly. -/
theorem groundPinBatchColumn_withPillar_spatialMake {positive : 0 < H} (col : Fin H → Role) (top : Fin H)
    (valid : A (columnGrid positive col 0)) (ground : col ⟨0,positive⟩ = .P)
    (crystal : col top = .C) : SpatialMake (withPillar positive (groundPinBatchColumn col top) 3) := by
  let prepared := groundPinBatchColumn col top
  let main := columnGrid positive prepared 0
  let pillar := columnGrid positive (fun _ => .N) 3
  have mainMade : SpatialMake main := groundPinBatchColumn_spatialMake col top valid ground crystal
  have pillarMade : SpatialMake pillar := np_pillar_spatialMake (fun _ => .N) 3 (by simp)
    ⟨⟨0,positive⟩,by decide⟩ (by simp)
  apply make_from_join main pillar _ mainMade pillarMade 0
  · intro z q outside
    rcases fin4_cases q with rfl | rfl | rfl | rfl <;> simp [main,rotate,columnGrid,Side.keeps] at outside ⊢
  · intro z q outside
    rcases fin4_cases q with rfl | rfl | rfl | rfl <;> simp [pillar,rotate,columnGrid,Side.keeps] at outside ⊢
  · funext z q
    rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
      simp [main,pillar,prepared,withPillar,withHelper,rotate,mergeHalves,columnGrid,Side.keeps]

/-- Batch masks use post-pin row numbers; row zero is the new ground-pin layer. -/
def CrystalFootChannel (col : Fin H → Role) (row : Nat) : Prop :=
  ∃ d r, CrystalFootDrop col d r ∧ d ≤ row ∧ row + 1 < r

noncomputable def groundPinBatchRemoved (col : Fin H → Role) (top : Fin H) (z : Fin H) : Bool := by
  classical
  exact decide (z.val < top.val ∧ columnRole (normalizeCrystalFeet col) (z.val + 1) = .empty)

noncomputable def groundPinBatchBridge (col : Fin H → Role) (top : Fin H) (z : Fin H) : Bool := by
  classical
  let v := normalizeCrystalFeet col
  exact decide (CrystalFootChannel col (z.val+1) ∨
    (z.val < top.val ∧ columnRole v (z.val+1) = .empty ∧ columnRole v (z.val+2) ≠ .empty))

noncomputable def groundPinBatchSlots (col : Fin H → Role) (z : Fin H) : Bool := by
  classical
  exact decide (∃ d, CrystalFootDrop col d (z.val + 2))

private theorem groundPinBatchColumn_read (col : Fin H → Role) (top z : Fin H) (within : z.val < top.val) :
    groundPinBatchColumn col top z =
      (if columnRole (normalizeCrystalFeet col) (z.val+1) = .empty then .C
        else columnRole (normalizeCrystalFeet col) (z.val+1)) := by
  simp [groundPinBatchColumn,within,columnRole,show z.val+1 < H from Nat.lt_of_le_of_lt within top.isLt]

private theorem groundPin_removed_iff (col : Fin H → Role) (top z : Fin H) :
    groundPinBatchRemoved col top z = true ↔
      z.val < top.val ∧ columnRole (normalizeCrystalFeet col) (z.val+1) = .empty := by
  classical
  simp [groundPinBatchRemoved]

private theorem groundPin_bridge_iff (col : Fin H → Role) (top z : Fin H) :
    groundPinBatchBridge col top z = true ↔ CrystalFootChannel col (z.val+1) ∨
      (z.val < top.val ∧ columnRole (normalizeCrystalFeet col) (z.val+1) = .empty ∧
        columnRole (normalizeCrystalFeet col) (z.val+2) ≠ .empty) := by
  classical
  simp [groundPinBatchBridge]

private theorem normalized_cover_below_top {positive : 0 < H} (col : Fin H → Role) (top : Fin H)
    (valid : A (columnGrid positive col 0)) (topC : col top = .C) {row : Nat}
    (below : row < top.val) (crystal : columnRole (normalizeCrystalFeet col) row = .C) :
    columnRole (normalizeCrystalFeet col) (row+1) ≠ .empty := by
  let v := normalizeCrystalFeet col
  let raw := Grid.raw Role.empty (columnGrid positive v 0)
  have read (r : Nat) : raw ⟨r,0⟩ = columnRole v r := by
    by_cases fit : r < H <;> simp [raw,Grid.raw,columnGrid,columnRole,fit]
  have const : columnRole v top.val = .C := by
    simpa [columnRole,top.isLt] using (normalizeCrystalFeet_crystal_iff col top).mpr topC
  intro empty
  have gap : row+1 < top.val := by
    by_cases reaches : row+1 = top.val
    · rw [reaches,const] at empty; contradiction
    · omega
  obtain ⟨_,_,_,bridge⟩ := (admissible_iff_column_rules _).mp (normalizeCrystalFeet_preserves_A col valid)
  exact (bridge 0 row top.val below top.isLt ((read _).trans crystal) ((read _).trans const)
    ⟨row+1,by omega,gap,(read _).trans empty⟩).1 ((read _).trans empty)

private theorem empty_run_end (v : Nat → Role) {a top : Nat} (bound : a < top)
    (empty : v a = .empty) (topLive : v top ≠ .empty) :
    ∃ b, a ≤ b ∧ b < top ∧ v (b+1) ≠ .empty ∧
      ∀ t, a ≤ t → t ≤ b → v t = .empty := by
  induction budget : top - a generalizing a with
  | zero => omega
  | succ n ih =>
    by_cases next : v (a+1) = .empty
    · have before : a+1 < top := by
        by_cases endHere : a+1 = top
        · exact (topLive (endHere ▸ next)).elim
        · omega
      obtain ⟨b,lo,hi,live,run⟩ := ih before next (by omega)
      refine ⟨b,by omega,hi,live,?_⟩
      intro t above within
      by_cases same : t = a
      · rwa [same]
      · exact run t (by omega) within
    · exact ⟨a,Nat.le_refl _,bound,next,fun t lo hi => by rwa [show t = a by omega]⟩

/-- Each temporary crystal reaches the trigger, while every retained crystal is isolated
from both the bridge and the height cap. -/
theorem groundPinBatch_crystalMask {positive : 0 < H} (col : Fin H → Role) (top : Fin H)
    (valid : A (columnGrid positive col 0)) (topC : col top = .C) :
    BatchCrystalMask (groundPinBatchColumn col top) (groundPinBatchBridge col top)
      (groundPinBatchRemoved col top) := by
  let v := normalizeCrystalFeet col
  have vTop : columnRole v top.val = .C := by
    simpa [columnRole,top.isLt] using (normalizeCrystalFeet_crystal_iff col top).mpr topC
  have inside (z : Fin H) (crystal : groundPinBatchColumn col top z = .C) : z.val < top.val := by
    by_cases h : z.val < top.val
    · exact h
    · simp [groundPinBatchColumn,h] at crystal
  have temporary (z : Fin H) (fit : z.val < top.val) (crystal : groundPinBatchColumn col top z = .C) :
      columnRole v (z.val+1) = .empty ∨ columnRole v (z.val+1) = .C := by
    rw [groundPinBatchColumn_read col top z fit] at crystal
    change (if columnRole v (z.val+1) = .empty then .C else columnRole v (z.val+1)) = .C at crystal
    by_cases e : columnRole v (z.val+1) = .empty
    · exact Or.inl e
    · exact Or.inr (by simpa [e] using crystal)
  constructor
  · intro z atCap crystal
    have fit := inside z crystal
    have := top.isLt
    omega
  · intro z bridge crystal
    have fit := inside z crystal
    apply (groundPin_removed_iff col top z).mpr
    refine ⟨fit,?_⟩
    rcases (groundPin_bridge_iff col top z).mp bridge with channel | ⟨_,hole,_⟩
    · obtain ⟨d,r,record,lo,hi⟩ := channel
      exact (normalizeCrystalFeet_drop_ready col valid record).2 _ lo (by omega)
    · exact hole
  · intro z u adj zC uC
    have fitsZ := inside z zC
    have fitsU := inside u uC
    have same : columnRole v (z.val+1) = .empty ↔ columnRole v (u.val+1) = .empty := by
      constructor
      · intro zHole
        rcases temporary u fitsU uC with hole | crystal
        · exact hole
        · have bound : u.val+1 < H := by have := top.isLt; omega
          have cell : v ⟨u.val+1,bound⟩ = .C := by simpa [columnRole,bound] using crystal
          have foot := normalizeCrystalFeet_crystal_foot col valid ⟨u.val+1,bound⟩ (by simp) cell
          have same : (u.val+1)-1 = z.val+1 := by omega
          have read : columnRole v ((u.val+1)-1) = .empty := same.symm ▸ zHole
          exact (foot (by simpa [columnRole,show u.val < H from u.isLt] using read)).elim
      · intro uHole
        rcases temporary z fitsZ zC with hole | crystal
        · exact hole
        · have cover := normalized_cover_below_top col top valid topC (row := z.val+1) (by omega) crystal
          exfalso
          apply cover
          rw [show z.val+1+1 = u.val+1 by omega]
          exact uHole
    classical
    simp only [groundPinBatchRemoved,fitsZ,fitsU,true_and]
    change decide (columnRole v (z.val+1) = .empty) = decide (columnRole v (u.val+1) = .empty)
    by_cases hz : columnRole v (z.val+1) = .empty
    · simp [hz,same.mp hz]
    · have hu : columnRole v (u.val+1) ≠ .empty := fun h => hz (same.mpr h)
      simp [hz,hu]
  · intro z crystal marked
    have ⟨fit,hole⟩ := (groundPin_removed_iff col top z).mp marked
    have below : z.val+1 < top.val := by
      by_cases endHere : z.val+1 = top.val
      · rw [endHere,vTop] at hole; contradiction
      · omega
    obtain ⟨r,lo,hi,live,run⟩ := empty_run_end (columnRole v) below hole (by simp [vTop])
    let u : Fin H := ⟨r-1,by have := top.isLt; omega⟩
    have index : u.val+1 = r := by dsimp [u]; omega
    have fitU : u.val < top.val := by dsimp [u]; omega
    refine ⟨u,by dsimp [u]; omega,(groundPin_bridge_iff col top u).mpr (Or.inr ⟨fitU,?_,?_⟩),?_⟩
    · rw [index]; exact run r lo (Nat.le_refl _)
    · rw [show u.val+2 = r+1 by omega]; exact live
    · intro a low high
      rw [groundPinBatchColumn_read col top a (by omega)]
      have empty : columnRole (normalizeCrystalFeet col) (a.val+1) = .empty :=
        run (a.val+1) (by omega) (by omega)
      simp [empty]

private theorem groundPin_slots_iff (col : Fin H → Role) (z : Fin H) :
    groundPinBatchSlots col z = true ↔ ∃ d, CrystalFootDrop col d (z.val+2) := by
  classical
  simp [groundPinBatchSlots]

private theorem groundPin_bridge_is_vacant {positive : 0 < H} (col : Fin H → Role)
    (valid : A (columnGrid positive col 0)) (top z : Fin H)
    (bridge : groundPinBatchBridge col top z = true) :
    columnRole (normalizeCrystalFeet col) (z.val+1) = .empty := by
  rcases (groundPin_bridge_iff col top z).mp bridge with ⟨d,r,record,lo,hi⟩ | ⟨_,gap,_⟩
  · exact (normalizeCrystalFeet_drop_ready col valid record).2 _ lo (by omega)
  · exact gap

/-- Immediately after a removed or moving bridge cell, a surviving bridge cell
is anchored laterally to a target crystal or a stationary ordinary cell. -/
theorem groundPinBatch_bridge_restart {positive : 0 < H} (col : Fin H → Role)
    (valid : A (columnGrid positive col 0)) (top z u : Fin H) (next : z.val+1 = u.val)
    (blocked : groundPinBatchBridge col top z = true ∨ groundPinBatchSlots col z = true)
    (stays : groundPinBatchBridge col top u = false) (fixed : groundPinBatchSlots col u = false) :
    columnRole (normalizeCrystalFeet col) (u.val+1) = .N ∨
      columnRole (normalizeCrystalFeet col) (u.val+1) = .C := by
  let v := normalizeCrystalFeet col
  have adj : z.val+2 = u.val+1 := by omega
  rcases blocked with bridge | slot
  · have lower := groundPin_bridge_is_vacant col valid top z bridge
    rcases (groundPin_bridge_iff col top z).mp bridge with channel | ⟨_,_,live⟩
    · obtain ⟨d,r,record,lo,hi⟩ := channel
      by_cases still : u.val + 2 < r
      · have marked := (groundPin_bridge_iff col top u).mpr (Or.inl ⟨d,r,record,by omega,still⟩)
        rw [stays] at marked; contradiction
      · have marked := (groundPin_slots_iff col u).mpr ⟨d,show CrystalFootDrop col d (u.val+2) by
          rw [show u.val+2 = r by omega]; exact record⟩
        rw [fixed] at marked; contradiction
    · rw [adj] at live
      have fit : u.val+1 < H := by
        by_cases within : u.val+1 < H
        · exact within
        · exact (live (by simp [columnRole,within])).elim
      have noPin : columnRole v (u.val+1) ≠ .P := by
        intro p
        let raw := Grid.raw Role.empty (columnGrid positive v 0)
        have read (r : Nat) : raw ⟨r,0⟩ = columnRole v r := by
          by_cases w : r < H <;> simp [raw,Grid.raw,columnGrid,columnRole,w]
        obtain ⟨pins,_,_,_⟩ := (admissible_iff_column_rules _).mp (normalizeCrystalFeet_preserves_A col valid)
        have lowerFit : z.val+1 < H := by omega
        have upperFit : z.val+1+1 < H := by omega
        have below := (supportedPins_iff _ _).mp pins (z.val+1) lowerFit 0
          ((read _).trans (adj.symm ▸ p)) upperFit
        exact below ((read _).trans lower)
      change columnRole v (u.val+1) = .N ∨ columnRole v (u.val+1) = .C
      cases h : columnRole v (u.val+1) with
      | empty => exact (live h).elim
      | P => exact (noPin h).elim
      | N => exact Or.inl rfl
      | C => exact Or.inr rfl
  · obtain ⟨d,record⟩ := (groundPin_slots_iff col z).mp slot
    have fit := record.1
    have atC : col ⟨z.val+2,fit⟩ = .C := by simpa [columnRole,fit] using record.2.2.1
    have keep : columnRole v (z.val+2) = .C := by
      simpa [columnRole,fit] using (normalizeCrystalFeet_crystal_iff col ⟨z.val+2,fit⟩).mpr atC
    exact Or.inr (adj ▸ keep)

/-- The floor of each ordinary doublet is either the new ground pin or a surviving
bridge cell. A prior doublet cannot occupy that floor. -/
theorem groundPinBatch_landing_floor {positive : 0 < H} (col : Fin H → Role)
    (valid : A (columnGrid positive col 0)) (top : Fin H) {d r : Nat} (record : CrystalFootDrop col d r) :
    ∀ z : Fin H, z.val+2 = d →
    groundPinBatchBridge col top z = false ∧ groundPinBatchSlots col z = false := by
  intro z atFloor
  have room := record.2.1
  have vacant := (normalizeCrystalFeet_drop_ready col valid record).2 d (Nat.le_refl _) (by omega)
  constructor
  · cases marked : groundPinBatchBridge col top z
    · rfl
    · rcases (groundPin_bridge_iff col top z).mp marked with ⟨e,t,other,lo,upper⟩ | ⟨_,_,live⟩
      · rcases Nat.lt_trichotomy t r with less | same | more
        · have apart := crystalFootDrop_separated col valid other record less
          omega
        · subst t
          have eq := crystalFootDrop_unique other record
          omega
        · have apart := crystalFootDrop_separated col valid record other more
          omega
      · exact (live (atFloor.symm ▸ vacant)).elim
  · cases marked : groundPinBatchSlots col z
    · rfl
    · obtain ⟨e,other⟩ := (groundPin_slots_iff col z).mp marked
      have apart := crystalFootDrop_separated col valid other record (by omega)
      omega

private noncomputable def groundPinPrepared (positive : 0 < H) (col : Fin H → Role) (top : Fin H) :
    Skeleton ⟨4,H,by decide,positive⟩ :=
  batchPinPrepared positive (groundPinBatchColumn col top) (groundPinBatchBridge col top)
    (groundPinBatchSlots col) (groundPinBatchRemoved col top)

private theorem groundPinPrepared_main {positive : 0 < H} (col : Fin H → Role) (top : Fin H)
    (ground : col ⟨0,positive⟩ = .P) (topC : col top = .C)
    (cap : ∀ z : Fin H, top.val < z.val → col z = .empty) (row : Nat) :
    Grid.raw .empty (groundPinPrepared positive col top) ⟨row,0⟩ = columnRole (normalizeCrystalFeet col) row := by
  have hTop : 0 < top.val := by
    by_cases h : top.val = 0
    · have eq : top = ⟨0,positive⟩ := Fin.ext h
      rw [eq,ground] at topC; contradiction
    · omega
  have index0 : (⟨0,positive⟩ : Fin H).val < top.val := hTop
  by_cases fit : row < H
  · cases row with
    | zero =>
      have head : groundPinBatchColumn col top ⟨0,positive⟩ ≠ .empty := by
        rw [groundPinBatchColumn_read col top _ index0]
        split <;> simp_all
      have pin := (normalizeCrystalFeet_pin_iff col ⟨0,positive⟩).mpr ground
      simp [Grid.raw,groundPinPrepared,batchPinPrepared,columnRole,positive,head,pin]
    | succ r =>
      have under : r < H := by omega
      let z : Fin H := ⟨r,under⟩
      let cell := columnRole (normalizeCrystalFeet col) (r+1)
      have read : Grid.raw .empty (groundPinPrepared positive col top) ⟨r+1,0⟩ =
          (if (groundPinBatchColumn col top z == .C) && groundPinBatchRemoved col top z
            then .empty else groundPinBatchColumn col top z) := by
        simp [Grid.raw,groundPinPrepared,batchPinPrepared,fit,z]
      change _ = cell
      rw [read]
      by_cases below : r < top.val
      · rw [groundPinBatchColumn_read col top z below]
        by_cases hole : cell = .empty
        · have removed := (groundPin_removed_iff col top z).mpr ⟨below,hole⟩
          change (if ((if cell = .empty then .C else cell) == .C) && groundPinBatchRemoved col top z
            then .empty else (if cell = .empty then .C else cell)) = cell
          simp [hole,removed]
        · have noRemove : groundPinBatchRemoved col top z = false := Bool.eq_false_iff.mpr
            (fun mark => hole ((groundPin_removed_iff col top z).mp mark).2)
          change (if ((if cell = .empty then .C else cell) == .C) && groundPinBatchRemoved col top z
            then .empty else (if cell = .empty then .C else cell)) = cell
          simp [hole,noRemove]
      · have outside : ¬ z.val < top.val := below
        have empty := normalizeCrystalFeet_preserves_top cap ⟨r+1,fit⟩ (show top.val < r+1 by omega)
        simp [groundPinBatchColumn,outside,cell,columnRole,fit,empty]
  · simp [Grid.raw,columnRole,fit]

private theorem groundPinPrepared_aux {positive : 0 < H} (col : Fin H → Role) (top : Fin H)
    (r : Nat) (fit : r+1 < H) (q : Fin 4) (aux : q ≠ 0) :
    Grid.raw .empty (groundPinPrepared positive col top) ⟨r+1,q⟩ =
      (if q = 1 then (if groundPinBatchBridge col top ⟨r,by omega⟩ then .empty else .N)
       else if q = 2 then .empty else (if groundPinBatchSlots col ⟨r,by omega⟩ then .P else .N)) := by
  simp [Grid.raw,groundPinPrepared,batchPinPrepared,fit,aux]

private noncomputable def groundPinMoving (col : Fin H → Role) (p : Site 4) : Bool := by
  classical
  exact decide ((p.q = 0 ∨ p.q = 1) ∧ ∃ d, CrystalFootDrop col d (p.z + 1))

private theorem groundPinMoving_iff (col : Fin H → Role) (p : Site 4) : groundPinMoving col p = true ↔
    (p.q = 0 ∨ p.q = 1) ∧ ∃ d, CrystalFootDrop col d (p.z+1) := by
  classical
  simp [groundPinMoving]

private theorem groundPinMoving_slots (col : Fin H → Role) (z : Fin H) (q : Fin 4)
    (mainPair : q = 0 ∨ q = 1) :
    groundPinMoving col ⟨z.val+1,q⟩ = groundPinBatchSlots col z := by
  apply Bool.eq_iff_iff.mpr
  exact (groundPinMoving_iff col _).trans (and_iff_right mainPair) |>.trans (groundPin_slots_iff col _).symm

private theorem groundPinMoving_ground (col : Fin H → Role) (q : Fin 4) :
    groundPinMoving col ⟨0,q⟩ = false := by
  apply Bool.eq_false_iff.mpr
  rintro h
  obtain ⟨_,d,drop⟩ := (groundPinMoving_iff col _).mp h
  have room := drop.2.1
  change d+1 < 1 at room
  omega

/-- All cells outside the two-column drop sources come with a stationary support certificate.
Each ordinary bridge segment has a route down to its ground pin or to a lateral anchor. -/
theorem groundPinBatch_stationarySupport {positive : 0 < H} (col : Fin H → Role) (top : Fin H)
    (valid : A (columnGrid positive col 0)) (ground : col ⟨0,positive⟩ = .P)
    (topC : col top = .C) (cap : ∀ z : Fin H, top.val < z.val → col z = .empty) :
    let raw := Grid.raw .empty (groundPinPrepared positive col top)
    SupportClosed raw H ((occupied raw H).filter fun p => !groundPinMoving col p) := by
  let raw := Grid.raw Role.empty (groundPinPrepared positive col top)
  let keep := (occupied raw H).filter fun p => !groundPinMoving col p
  let v := normalizeCrystalFeet col
  have main (r : Nat) : raw ⟨r,0⟩ = columnRole v r := groundPinPrepared_main col top ground topC cap r
  have active {r : Nat} (fit : r < H) (q : Fin 4) (side : q = 0 ∨ q = 1) :
      groundPinMoving col ⟨r+1,q⟩ = groundPinBatchSlots col ⟨r,fit⟩ :=
    groundPinMoving_slots col ⟨r,fit⟩ q side
  have still (r : Nat) (q : Fin 4) (away : q ≠ 0 ∧ q ≠ 1) : groundPinMoving col ⟨r,q⟩ = false :=
    Bool.eq_false_iff.mpr (fun h => away.elim fun q0 q1 => ((groundPinMoving_iff col _).mp h).1.elim q0 q1)
  have mem (r : Nat) (q : Fin 4) : (⟨r,q⟩ : Site 4) ∈ keep ↔
      r < H ∧ raw ⟨r,q⟩ ≠ .empty ∧ groundPinMoving col ⟨r,q⟩ = false := by
    simp [keep,occupied_iff,and_assoc]
  have aid (r : Nat) (fit : r+1 < H) :
      raw ⟨r+1,3⟩ = if groundPinBatchSlots col ⟨r,by omega⟩ then .P else .N := by
    simpa using groundPinPrepared_aux (positive := positive) col top r fit 3 (by decide)
  have bridge (r : Nat) (fit : r+1 < H) :
      raw ⟨r+1,1⟩ = if groundPinBatchBridge col top ⟨r,by omega⟩ then .empty else .N := by
    simpa using groundPinPrepared_aux (positive := positive) col top r fit 1 (by decide)
  have atGround (q : Fin 4) (off : q ≠ 0) : raw ⟨0,q⟩ = .P := by
    simp [raw,Grid.raw,groundPinPrepared,batchPinPrepared,positive,off]
  have lower {r : Nat} {q : Fin 4} (there : (⟨r+1,q⟩ : Site 4) ∈ keep)
      (path : Reaches keep (supportWalk raw) (supportSeed raw true) ⟨r,q⟩) :
      Reaches keep (supportWalk raw) (supportSeed raw true) ⟨r+1,q⟩ :=
    .step there (by simp [supportWalk,lowerStep]) path
  have aux3 (r : Nat) (fit : r < H) : (⟨r,3⟩ : Site 4) ∈ keep := by
    apply (mem r 3).mpr
    refine ⟨fit,?_,still r 3 (by decide)⟩
    cases r with
    | zero => rw [atGround _ (by decide)]; decide
    | succ r => rw [aid r fit]; split <;> decide
  have helperPath (r : Nat) (fit : r < H) : Reaches keep (supportWalk raw) (supportSeed raw true) ⟨r,3⟩ := by
    induction r with
    | zero => exact .seed (aux3 0 fit) (by simp [supportSeed])
    | succ r ih => exact lower (aux3 _ fit) (ih (by omega))
  have supportsMain (r : Nat) (inKeep : (⟨r,0⟩ : Site 4) ∈ keep) :
      Reaches keep (supportWalk raw) (supportSeed raw true) ⟨r,0⟩ := by
    rcases r with _ | r
    · exact .seed inKeep (by simp [supportSeed])
    · obtain ⟨fit,live,stays⟩ := (mem (r+1) 0).mp inKeep
      by_cases pin : raw ⟨r+1,0⟩ = .P
      · exact .seed inKeep (by simp [supportSeed,pin])
      have slot : groundPinBatchSlots col ⟨r,by omega⟩ = false := (active (by omega : r < H) 0 (Or.inl rfl)).symm.trans stays
      have ordinary : raw ⟨r+1,3⟩ = .N := by rw [aid r fit,slot]; rfl
      have support3 := helperPath (r+1) fit
      exact .step inKeep (Bool.or_eq_true_iff.mpr (Or.inl (by
        simp [connected,ordinary,live,pin,ringAdjacent]))) support3
  have supportAt (r : Nat) (q : Fin 4) (inKeep : (⟨r,q⟩ : Site 4) ∈ keep) :
      Reaches keep (supportWalk raw) (supportSeed raw true) ⟨r,q⟩ := by
    induction r with
    | zero => exact .seed inKeep (by simp [supportSeed])
    | succ r ih =>
      obtain ⟨fit,live,stays⟩ := (mem (r+1) q).mp inKeep
      rcases fin4_cases q with rfl | rfl | rfl | rfl
      · exact supportsMain _ inKeep
      · cases r with
        | zero =>
          apply lower inKeep
          have h : (⟨0,1⟩ : Site 4) ∈ keep := (mem 0 1).mpr
            ⟨positive,by rw [atGround _ (by decide)]; decide,groundPinMoving_ground col 1⟩
          exact ih h
        | succ n =>
          have lo : n+1 < H := by omega
          have low : n < H := by omega
          by_cases blocked : groundPinBatchBridge col top ⟨n,low⟩ = true ∨ groundPinBatchSlots col ⟨n,low⟩ = true
          · have bridgeFalse : groundPinBatchBridge col top ⟨n+1,lo⟩ = false := by
              apply Bool.eq_false_iff.mpr
              intro mark; exact live (by rw [bridge _ fit,mark]; rfl)
            have slotFalse := (active lo 1 (Or.inr rfl)).symm.trans stays
            have anchor := groundPinBatch_bridge_restart col valid top ⟨n,low⟩ ⟨n+1,lo⟩ rfl blocked bridgeFalse slotFalse
            have mat : raw ⟨n+2,0⟩ = .N ∨ raw ⟨n+2,0⟩ = .C := by rwa [main]
            have nRole : raw ⟨n+2,1⟩ = .N := by rw [bridge _ fit,bridgeFalse]; rfl
            have inMain : (⟨n+2,0⟩ : Site 4) ∈ keep := (mem _ _).mpr
              ⟨fit,by rcases mat with m | m <;> simp [m],(active lo 0 (Or.inl rfl)).trans slotFalse⟩
            apply Reaches.step inKeep _ (supportsMain _ inMain)
            apply Bool.or_eq_true_iff.mpr; left
            rcases mat with m | m <;> simp [connected,nRole,m,ringAdjacent]
          · have b0 : groundPinBatchBridge col top ⟨n,low⟩ = false :=
              Bool.eq_false_iff.mpr (fun h => blocked (Or.inl h))
            have s0 : groundPinBatchSlots col ⟨n,low⟩ = false :=
              Bool.eq_false_iff.mpr (fun h => blocked (Or.inr h))
            exact lower inKeep (ih ((mem _ _).mpr
              ⟨lo,by rw [bridge _ lo,b0]; decide,(active low 1 (Or.inr rfl)).trans s0⟩))
      · have empty := groundPinPrepared_aux (positive := positive) col top r fit 2 (by decide)
        exact (live (by simpa [raw] using empty)).elim
      · exact lower inKeep (ih (aux3 r (by omega)))
  refine ⟨fun p h => (List.mem_filter.mp h).1,fun ⟨r,q⟩ h => supportAt r q h,?_⟩
  intro p hp needle above
  rcases p with ⟨r,q⟩
  change 0 < r at above
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨fit,_,_⟩ := (mem _ _).mp hp
  change (⟨n,q⟩ : Site 4) ∈ keep
  rcases fin4_cases q with rfl | rfl | rfl | rfl
  · have under : n < H := by omega
    let one := Grid.raw Role.empty (columnGrid positive v 0)
    have read (row : Nat) : one ⟨row,0⟩ = columnRole v row := by
      by_cases bound : row < H <;> simp [one,Grid.raw,columnGrid,columnRole,bound]
    obtain ⟨pins,_,_,_⟩ := (admissible_iff_column_rules _).mp (normalizeCrystalFeet_preserves_A col valid)
    have below := (supportedPins_iff _ _).mp pins n under 0
      ((read _).trans ((main _).symm.trans needle)) (show n+1 < H from fit)
    have prev : groundPinMoving col ⟨n,0⟩ = false := Bool.eq_false_iff.mpr (fun h => by
      obtain ⟨_,d,record⟩ := (groundPinMoving_iff col _).mp h
      have fits := record.1
      have c : col ⟨n+1,fits⟩ = .C := by simpa [columnRole,fits] using record.2.2.1
      have retained : columnRole v (n+1) = .C := by
        simpa [columnRole,fits] using (normalizeCrystalFeet_crystal_iff col ⟨n+1,fits⟩).mpr c
      have impossible := (main _).trans retained
      exact Role.noConfusion (impossible.symm.trans needle))
    exact (mem _ _).mpr ⟨under,fun hole => below ((read _).trans ((main _).symm.trans hole)),prev⟩
  · have r := bridge n fit
    split at r <;> exact (Role.noConfusion (r.symm.trans needle))
  · have r := groundPinPrepared_aux (positive := positive) col top n fit 2 (by decide)
    have no : raw ⟨n+1,2⟩ = .empty := by simpa [raw] using r
    exact Role.noConfusion (no.symm.trans needle)
  · exact aux3 n (by omega)

private noncomputable def groundPinLanding (col : Fin H → Role) (s : Nat) : Nat := by
  classical
  exact if record : ∃ d, CrystalFootDrop col d (s+1) then Classical.choose record else s

private theorem groundPinLanding_eq (col : Fin H → Role) {d s : Nat}
    (record : CrystalFootDrop col d (s+1)) : groundPinLanding col s = d := by
  classical
  unfold groundPinLanding
  split
  · next h => exact crystalFootDrop_unique (Classical.choose_spec h) record
  · next h => exact (h ⟨d,record⟩).elim

private theorem groundPinLanding_le (col : Fin H → Role) (s : Nat) : groundPinLanding col s ≤ s := by
  classical
  by_cases h : ∃ d, CrystalFootDrop col d (s+1)
  · obtain ⟨d,record⟩ := h
    have room := record.2.1
    rw [groundPinLanding_eq col record]
    omega
  · simp [groundPinLanding,h]

/-- The D-pin doublets occupy disjoint empty channels and have a fixed B-column floor. -/
noncomputable def groundPinBatch_schedule {positive : 0 < H} (col : Fin H → Role) (top : Fin H)
    (valid : A (columnGrid positive col 0)) (ground : col ⟨0,positive⟩ = .P)
    (topC : col top = .C) (cap : ∀ z : Fin H, top.val < z.val → col z = .empty) :
    BatchLandingSchedule (Grid.raw .empty (groundPinPrepared positive col top)) H := by
  let raw := Grid.raw Role.empty (groundPinPrepared positive col top)
  have main (r : Nat) : raw ⟨r,0⟩ = columnRole (normalizeCrystalFeet col) r :=
    groundPinPrepared_main col top ground topC cap r
  have bridge (r : Nat) (fit : r+1 < H) :
      raw ⟨r+1,1⟩ = if groundPinBatchBridge col top ⟨r,by omega⟩ then .empty else .N := by
    simpa using groundPinPrepared_aux (positive := positive) col top r fit 1 (by decide)
  have slot (r : Nat) (fit : r+1 < H) :
      raw ⟨r+1,3⟩ = if groundPinBatchSlots col ⟨r,by omega⟩ then .P else .N := by
    simpa using groundPinPrepared_aux (positive := positive) col top r fit 3 (by decide)
  have source {d s : Nat} (record : CrystalFootDrop col d (s+1)) :
      raw ⟨s,0⟩ = .N ∧ raw ⟨s,1⟩ = .N ∧ raw ⟨s,2⟩ = .empty ∧ raw ⟨s,3⟩ = .P := by
    have fit := record.1
    have room := record.2.1
    have fits : s - 1 + 1 < H := by omega
    have row : s - 1 + 1 = s := by omega
    have ordinary := (normalizeCrystalFeet_drop_ready col valid record).1
    rw [Nat.add_sub_cancel] at ordinary
    have clearBridge : groundPinBatchBridge col top ⟨s-1,by omega⟩ = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have vacant := groundPin_bridge_is_vacant col valid top ⟨s-1,by omega⟩ h
      change columnRole (normalizeCrystalFeet col) (s-1+1) = .empty at vacant
      rw [row,ordinary] at vacant; contradiction
    have marked : groundPinBatchSlots col ⟨s-1,by omega⟩ = true := by
      apply (groundPin_slots_iff col _).mpr
      exact ⟨d,show CrystalFootDrop col d (s-1+2) by
        rw [show s-1+2 = s+1 by omega]; exact record⟩
    refine ⟨(main _).trans ordinary,?_,?_,?_⟩
    · have read := bridge (s-1) fits
      simp only [clearBridge,Bool.false_eq_true,ite_false] at read
      rwa [row] at read
    · have read := groundPinPrepared_aux (positive := positive) col top (s-1) fits 2 (by decide)
      simpa [row,raw] using read
    · have read := slot (s-1) fits
      simp only [marked,ite_true] at read
      rwa [row] at read
  have gap {d s r : Nat} (record : CrystalFootDrop col d (s+1)) (lo : d ≤ r) (hi : r < s)
      (q : Fin 4) (pair : q = 0 ∨ q = 1) : raw ⟨r,q⟩ = .empty := by
    have pos := crystalFootDrop_pos_of_ground_pin ground record
    have fit := record.1
    rcases pair with rfl | rfl
    · exact (main _).trans ((normalizeCrystalFeet_drop_ready col valid record).2 r lo (by omega))
    · have row : r-1+1 = r := by omega
      have read := bridge (r-1) (by omega)
      have marked : groundPinBatchBridge col top ⟨r-1,by omega⟩ = true :=
        (groundPin_bridge_iff col top _).mpr (Or.inl ⟨d,s+1,record,by change d ≤ r-1+1; omega,by
          change r-1+1+1 < s+1; omega⟩)
      simp only [marked,ite_true] at read
      rwa [row] at read
  refine ⟨groundPinMoving col, groundPinLanding col,
    groundPinBatch_stationarySupport col top valid ground topC cap, ?_, ?_, ?_, ?_⟩
  · intro p _ moves
    rcases p with ⟨s,q⟩
    obtain ⟨pair,d,record⟩ := (groundPinMoving_iff col _).mp moves
    change CrystalFootDrop col d (s+1) at record
    have room := record.2.1
    have roles := source record
    have below : d ≤ s-1 := by omega
    have lower : s-1 < s := by omega
    refine ⟨?_,by change 0 < s; omega,gap record below lower q pair⟩
    rcases pair with rfl | rfl
    · exact roles.1
    · exact roles.2.1
  · intro p b moves contact
    rcases p with ⟨s,q⟩
    rcases b with ⟨t,k⟩
    obtain ⟨pair,d,record⟩ := (groundPinMoving_iff col _).mp moves
    change CrystalFootDrop col d (s+1) at record
    change connected raw ⟨s,q⟩ ⟨t,k⟩ = true at contact
    have roles := source record
    have ordinary : raw ⟨s,q⟩ = .N := by rcases pair with rfl | rfl; exact roles.1; exact roles.2.1
    have both := contact
    simp [connected,ordinary,Bool.and_eq_true] at both
    have same : s = t := both.1.2
    subst t
    apply (groundPinMoving_iff col _).mpr
    refine ⟨?_,d,record⟩
    rcases fin4_cases k with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · simp [connected,roles.2.2.1] at contact
    · simp [connected,roles.2.2.2] at contact
  · intro p _ moves b live same below
    obtain ⟨pair,d,record⟩ := (groundPinMoving_iff col _).mp moves
    have before : b.z < d := by
      by_cases hi : b.z < d
      · exact hi
      · have bPair : b.q = 0 ∨ b.q = 1 := same.symm ▸ pair
        have empty := gap record (Nat.le_of_not_lt hi) below b.q bPair
        exact (((occupied_iff raw H _).mp live).2 empty).elim
    rw [groundPinLanding_eq col record]
    split
    · exact Nat.lt_of_le_of_lt (groundPinLanding_le col b.z) before
    · exact before
  · intro p _ moves _
    rcases p with ⟨s,q⟩
    obtain ⟨pair,d,record⟩ := (groundPinMoving_iff col _).mp moves
    change CrystalFootDrop col d (s+1) at record
    have fit := record.1
    have room := record.2.1
    have pos := crystalFootDrop_pos_of_ground_pin ground record
    have roles := source record
    let u : Site 4 := ⟨s,1⟩
    have uMember : u ∈ occupied raw H := (occupied_iff _ _ _).mpr ⟨by dsimp [u]; omega,by simp [u,roles.2.1]⟩
    have uActive : groundPinMoving col u = true := (groundPinMoving_iff col _).mpr ⟨Or.inr rfl,d,record⟩
    refine ⟨u,uMember,uActive,rfl,?_,?_⟩
    · rcases pair with rfl | rfl
      · right
        change connected raw ⟨s,1⟩ ⟨s,0⟩ = true
        simp [connected,roles.1,roles.2.1,ringAdjacent]
      · exact Or.inl rfl
    let b : Site 4 := ⟨d-1,1⟩
    refine ⟨b,?_,?_,rfl,by dsimp [b,u]; omega,?_⟩
    · apply (occupied_iff _ _ _).mpr
      refine ⟨by dsimp [b]; omega,?_⟩
      change raw ⟨d-1,1⟩ ≠ .empty
      by_cases low : d = 1
      · subst d
        simp [raw,Grid.raw,groundPinPrepared,batchPinPrepared,positive]
      · have atFloor : d-2+2 = d := by omega
        have read := bridge (d-2) (by omega)
        have flag := (groundPinBatch_landing_floor col valid top record ⟨d-2,by omega⟩ atFloor).1
        simp only [flag,Bool.false_eq_true,ite_false] at read
        rw [show d-2+1 = d-1 by omega] at read
        simp [read]
    · change groundPinMoving col ⟨d-1,1⟩ = false
      by_cases low : d = 1
      · simpa [low] using groundPinMoving_ground col 1
      · have atFloor : d-2+2 = d := by omega
        have role := groundPinMoving_slots col ⟨d-2,by omega⟩ 1 (Or.inr rfl)
        have flag := (groundPinBatch_landing_floor col valid top record ⟨d-2,by omega⟩ atFloor).2
        rw [show d-2+1 = d-1 by omega] at role
        exact role.trans flag
    · change d-1+1 = groundPinLanding col s
      rw [groundPinLanding_eq col record]
      omega

private def landingPlanForSettlement (x : Skeleton c)
    (schedule : BatchLandingSchedule (Grid.raw .empty x) c.H) : BatchLandingPlan x (spatialF x) where
  schedule := schedule
  forward := by
    intro p live
    have origin := batch_landing_origin schedule live
    have fit : (schedule.destination p).z < c.H := Nat.lt_of_le_of_lt
      (settlement_nonascending _ _ _ origin) ((occupied_iff _ _ _).mp live).1
    exact (collapse_read_origin c _ _ origin fit).2
  back := by
    intro d live
    obtain ⟨p,origin⟩ := spatialF_has_origin x live
    have hp := settlement_preserves_occupied_source _ _ origin
    exact ⟨p,hp,settlement_unique_destination _ _ _ (batch_landing_origin schedule hp) origin⟩

/-- The ground-pin branch of §4: one batch restores all crystal-foot drops and the ground pin. -/
theorem supported_core_D_pin_spatialMake {positive : 0 < H} (col : Fin H → Role) (top : Fin H)
    (valid : A (columnGrid positive col 0)) (ground : col ⟨0,positive⟩ = .P)
    (topC : col top = .C) (cap : ∀ z : Fin H, top.val < z.val → col z = .empty) :
    SpatialMake (withPillar positive col 1) := by
  classical
  let prepared := groundPinPrepared positive col top
  let raw := Grid.raw Role.empty prepared
  let out := spatialF prepared
  let result := Grid.raw Role.empty out
  let schedule := groundPinBatch_schedule col top valid ground topC cap
  let plan := landingPlanForSettlement prepared schedule
  have main (r : Nat) : raw ⟨r,0⟩ = columnRole (normalizeCrystalFeet col) r :=
    groundPinPrepared_main col top ground topC cap r
  have reading (z : Fin H) (q : Fin 4) : result ⟨z.val,q⟩ = out z q := by
    simp [result,Grid.raw,z.isLt]
  have still {r : Nat} {q : Fin 4} (flag : groundPinMoving col ⟨r,q⟩ = false) :
      schedule.destination ⟨r,q⟩ = ⟨r,q⟩ := by
    change (⟨if groundPinMoving col ⟨r,q⟩ then groundPinLanding col r else r,q⟩ : Site 4) = ⟨r,q⟩
    simp [flag]
  have drop {d r : Nat} (record : CrystalFootDrop col d r) :
      schedule.destination ⟨r-1,0⟩ = ⟨d,0⟩ := by
    have lifted := record.2.1
    have eq : r-1+1 = r := by omega
    have witness : CrystalFootDrop col d (r-1+1) := eq.symm ▸ record
    have active := (groundPinMoving_iff col ⟨r-1,0⟩).mpr ⟨Or.inl rfl,d,witness⟩
    change (⟨if groundPinMoving col ⟨r-1,0⟩ then groundPinLanding col (r-1) else r-1,0⟩ : Site 4) = ⟨d,0⟩
    simp [active,groundPinLanding_eq col witness]
  have outMain (z : Fin H) : out z 0 = col z := by
    have readCol : columnRole col z.val = col z := by simp [columnRole,z.isLt]
    by_cases vacancy : col z = .empty
    · by_cases empty : out z 0 = .empty
      · exact empty.trans vacancy.symm
      · have live : (⟨z.val,0⟩ : Site 4) ∈ occupied result H := (occupied_iff _ _ _).mpr
          ⟨z.isLt,by simpa [reading] using empty⟩
        obtain ⟨p,hp,lands⟩ := plan.back _ live
        rcases p with ⟨r,q⟩
        have side : q = 0 := congrArg Site.q lands
        subst q
        cases moved : groundPinMoving col ⟨r,0⟩
        · have read := (still moved).symm.trans lands
          have eq : r = z.val := congrArg Site.z read
          subst r
          have noArrival : ¬ ∃ d, CrystalFootDrop col d (z.val+1) := by
            rintro ⟨d,record⟩
            have move := (groundPinMoving_iff col ⟨z.val,0⟩).mpr ⟨Or.inl rfl,d,record⟩
            rw [moved] at move; contradiction
          have vacant : raw ⟨z.val,0⟩ = .empty := by
            rw [main]
            simp [columnRole,z.isLt,normalizeCrystalFeet,noArrival,vacancy]
          exact (((occupied_iff raw H _).mp hp).2 vacant).elim
        · obtain ⟨_,d,record⟩ := (groundPinMoving_iff col _).mp moved
          change CrystalFootDrop col d (r+1) at record
          have s : r+1-1 = r := Nat.add_sub_cancel r 1
          have target := drop record
          rw [s] at target
          have eq : d = z.val := congrArg Site.z (target.symm.trans lands)
          have role := record.2.2.2.1
          rw [eq,readCol,vacancy] at role; contradiction
    · by_cases raised : ∃ r, CrystalFootDrop col z.val r
      · obtain ⟨r,record⟩ := raised
        have fit := record.1
        have ready := (main _).trans (normalizeCrystalFeet_drop_ready col valid record).1
        have source : (⟨r-1,0⟩ : Site 4) ∈ occupied raw H := (occupied_iff _ _ _).mpr
          ⟨by change r-1 < H; omega,by simp [ready]⟩
        have decides := plan.forward _ source
        change result (schedule.destination ⟨r-1,0⟩) = raw ⟨r-1,0⟩ at decides
        rw [drop record,reading,ready] at decides
        exact decides.trans ((readCol.symm.trans record.2.2.2.1).symm)
      · have same : raw ⟨z.val,0⟩ = col z := (main _).trans (by
          simpa [columnRole,z.isLt] using normalizeCrystalFeet_eq_of_material col z vacancy raised)
        have live : (⟨z.val,0⟩ : Site 4) ∈ occupied raw H := (occupied_iff _ _ _).mpr
          ⟨z.isLt,by rwa [same]⟩
        have fixed : groundPinMoving col ⟨z.val,0⟩ = false := Bool.eq_false_iff.mpr (fun flag => by
          obtain ⟨_,d,record⟩ := (groundPinMoving_iff col _).mp flag
          change CrystalFootDrop col d (z.val+1) at record
          have bound := record.2.1
          exact vacancy (readCol.symm.trans (record.2.2.2.2 z.val (by omega) (by omega))))
        have reads := plan.forward _ live
        change result (schedule.destination ⟨z.val,0⟩) = raw ⟨z.val,0⟩ at reads
        rwa [still fixed,reading,same] at reads
  have slotSupport (z : Fin H) (above : 0 < z.val) (nonempty : out z 0 ≠ .empty)
      (_ : out z 0 ≠ .P) (pin : out z 3 = .P) :
      out ⟨z.val - 1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ 0 ≠ .empty := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z.val ≠ 0)
    have fit : r+1 < H := by have := z.isLt; omega
    have rFit : r < H := by omega
    have raw3 : raw ⟨z.val,3⟩ = if groundPinBatchSlots col ⟨r,rFit⟩ then .P else .N := by
      simpa [raw,prepared,hr] using groundPinPrepared_aux (positive := positive) col top r fit 3 (by decide)
    have live : (⟨z.val,3⟩ : Site 4) ∈ occupied raw H := (occupied_iff _ _ _).mpr
      ⟨z.isLt,by rw [raw3]; split <;> decide⟩
    have fixed : groundPinMoving col ⟨z.val,3⟩ = false := Bool.eq_false_iff.mpr (fun h => by
      rcases ((groundPinMoving_iff col _).mp h).1 with same | same <;> contradiction)
    have read := plan.forward _ live
    change result (schedule.destination ⟨z.val,3⟩) = raw ⟨z.val,3⟩ at read
    rw [still fixed,reading,pin,raw3] at read
    have active : groundPinBatchSlots col ⟨r,rFit⟩ = true := by
      cases h : groundPinBatchSlots col ⟨r,rFit⟩
      · simp [h] at read
      · rfl
    obtain ⟨d,record⟩ := (groundPin_slots_iff col ⟨r,rFit⟩).mp active
    change CrystalFootDrop col d (r+2) at record
    have bound := record.2.1
    have vacancy := record.2.2.2.2 z.val (by omega) (by omega)
    exact (nonempty ((outMain z).trans (by simpa [columnRole,z.isLt] using vacancy))).elim
  have made := batch_pin_drop_spatialMake _ _ _ _ (groundPinBatch_crystalMask col top valid topC)
    (groundPinBatchColumn_withPillar_spatialMake col top valid ground topC) out plan slotSupport
  have cols : (fun z : Fin H => out z 0) = col := funext outMain
  rwa [cols] at made

/-- Raise the lowest ordinary block `[a,b)` across its entire gap `[b,e)`. -/
def riseBottomOrdinary (v : Nat → Role) (a b e row : Nat) : Role :=
  if row < a + (e-b) then .empty else if row < e then .N else v row

private def BottomOrdinaryRiseFrom (a : Nat) (v w : Nat → Role) : Prop :=
  ∃ b e, a < b ∧ b < e ∧ v e ≠ .empty ∧
    (∀ z, z < a → v z = .empty) ∧ (∀ z, a ≤ z → z < b → v z = .N) ∧
    (∀ z, b ≤ z → z < e → v z = .empty) ∧ w = riseBottomOrdinary v a b e

/-- The recorded block and gap determine both the prestate and the exact retargeted rows. -/
def BottomOrdinaryRise (v w : Nat → Role) : Prop := ∃ a, BottomOrdinaryRiseFrom a v w

private theorem first_in_interval (P : Nat → Prop) {lo hi : Nat} (fit : lo ≤ hi) (atHi : P hi) :
    ∃ i, lo ≤ i ∧ i ≤ hi ∧ P i ∧ ∀ j, lo ≤ j → j < i → ¬ P j := by
  classical
  induction budget : hi-lo generalizing lo with
  | zero => exact ⟨hi,fit,Nat.le_refl _,atHi,fun j loJ hiJ => by omega⟩
  | succ n ih =>
    by_cases here : P lo
    · exact ⟨lo,Nat.le_refl _,fit,here,fun j loJ hiJ => by omega⟩
    · obtain ⟨i,ib,ie,yes,no⟩ := ih (lo := lo+1) (by omega) (by omega)
      refine ⟨i,by omega,ie,yes,?_⟩
      intro j lower before
      by_cases same : j = lo
      · simpa [same] using here
      · exact no j (by omega) before

private theorem bottom_rise_record (v : Nat → Role) {a c : Nat}
    (_before : a < c) (start : v a ≠ .empty) (low : ∀ z, z < a → v z = .empty)
    (top : v c = .C) (uncapped : ∀ z, z < c → v z ≠ .C ∧ v z ≠ .P)
    (hole : ∃ j, a ≤ j ∧ j < c ∧ v j = .empty) :
    ∃ b e, a < b ∧ b < e ∧ e ≤ c ∧ v e ≠ .empty ∧
      (∀ z, a ≤ z → z < b → v z = .N) ∧ (∀ z, b ≤ z → z < e → v z = .empty) ∧
      BottomOrdinaryRiseFrom a v (riseBottomOrdinary v a b e) := by
  obtain ⟨j,lo,high,empty⟩ := hole
  obtain ⟨b,lower,upper,notN,prev⟩ := first_in_interval (fun z => v z ≠ .N) lo (by simp [empty])
  have fit : b < c := by omega
  have gap : v b = .empty := by
    have ⟨notC,notP⟩ := uncapped b fit
    cases cell : v b <;> simp_all
  have moves : a < b := by
    by_cases eq : b = a
    · exact (start (eq ▸ gap)).elim
    · omega
  obtain ⟨e,above,atMost,live,vacant⟩ := first_in_interval (fun z => v z ≠ .empty)
    (show b+1 ≤ c by omega) (by simp [top])
  have os (z : Nat) (lo : a ≤ z) (hi : z < b) : v z = .N := Classical.byContradiction (prev z lo hi)
  have es (z : Nat) (lo : b ≤ z) (hi : z < e) : v z = .empty := by
    by_cases firstGap : z = b
    · rwa [firstGap]
    · exact Classical.byContradiction (vacant z (by omega) hi)
  exact ⟨b,e,moves,by omega,atMost,live,os,es,b,e,moves,by omega,live,low,os,es,rfl⟩

private theorem bottom_two_gaps_prepare_indexed (v : Nat → Role) (c : Nat) (top : v c = .C)
    (uncapped : ∀ z, z < c → v z ≠ .C ∧ v z ≠ .P)
    (holes : ∃ i j, i < j ∧ j < c ∧ v i = .empty ∧ v j = .empty) :
    ∃ w, w 0 = .empty ∧ w 1 = .empty ∧ w c = .C ∧
      (∀ z, z < c → w z ≠ .C ∧ w z ≠ .P) ∧
      (w = v ∨ (∃ a ≤ 1, BottomOrdinaryRiseFrom a v w) ∨
        ∃ mid, BottomOrdinaryRiseFrom 0 v mid ∧ BottomOrdinaryRiseFrom 1 mid w) := by
  obtain ⟨i,j,ij,jc,ei,ej⟩ := holes
  by_cases clear : v 0 = .empty ∧ v 1 = .empty
  · exact ⟨v,clear.1,clear.2,top,uncapped,Or.inl rfl⟩
  let a := if v 0 = .empty then 1 else 0
  have low (z : Nat) (under : z < a) : v z = .empty := by
    by_cases atZero : v 0 = .empty
    · have equal : z = 0 := by simp [a,atZero] at under; omega
      rwa [equal]
    · simp [a,atZero] at under
  have atA : v a ≠ .empty := by
    by_cases atZero : v 0 = .empty
    · simp [a,atZero]
      exact fun h => clear ⟨atZero,h⟩
    · simp [a,atZero]
  have short : a ≤ 1 := by dsimp [a]; split <;> omega
  obtain ⟨b,e,ab,be,ec,_,run,_,rise⟩ := bottom_rise_record v (show a < c by omega) atA low top uncapped
    ⟨j,by omega,jc,ej⟩
  let mid := riseBottomOrdinary v a b e
  have lowMid (z : Nat) (under : z < a+(e-b)) : mid z = .empty := by
    simp [mid,riseBottomOrdinary,under]
  have highMid (z : Nat) (high : e ≤ z) : mid z = v z := by
    have bound : a+(e-b) < e := by omega
    simp [mid,riseBottomOrdinary,show ¬ z < a+(e-b) by omega,show ¬ z < e by omega]
  have midTop : mid c = .C := (highMid c ec).trans top
  have midRoles (z : Nat) (under : z < c) : mid z ≠ .C ∧ mid z ≠ .P := by
    by_cases above : e ≤ z
    · rw [highMid z above]; exact uncapped z under
    · unfold mid riseBottomOrdinary
      simp [show z < e by omega]
      split <;> decide
  by_cases clear2 : 1 < a+(e-b)
  · exact ⟨mid,lowMid 0 (by omega),lowMid 1 clear2,midTop,midRoles,Or.inr (Or.inl ⟨a,short,rise⟩)⟩
  have groundA : a = 0 := by omega
  have adjacent : e = b+1 := by omega
  have later : b < j := by
    have counter : v 0 ≠ .empty := groundA ▸ atA
    have iPos : 0 < i := by
      by_cases eq : i = 0
      · exact (counter (eq ▸ ei)).elim
      · omega
    by_cases bad : j ≤ b
    · have startsN := run i (by omega) (by omega)
      rw [ei] at startsN; contradiction
    · omega
  have firstMid : mid 1 ≠ .empty := by
    have gt : 1 < e := by omega
    have lo' : ¬ 1 < a+(e-b) := by omega
    simp [mid,riseBottomOrdinary,gt,lo']
  obtain ⟨b',e',ab',be',ec',_,_,_,rise'⟩ := bottom_rise_record mid (a := 1) (show 1 < c by omega) firstMid
    (fun z under => lowMid z (by omega)) midTop midRoles ⟨j,by omega,jc,(highMid j (by omega)).trans ej⟩
  let w := riseBottomOrdinary mid 1 b' e'
  have ge : 1 < 1+(e'-b') := by omega
  have top'_bound : ¬ c < 1+(e'-b') := by omega
  refine ⟨w,by simp [w,riseBottomOrdinary,show 0 < 1+(e'-b') by omega],
    by simp [w,riseBottomOrdinary,ge],by simp [w,riseBottomOrdinary,top'_bound,Nat.not_lt.mpr ec',midTop],?_,
    Or.inr (Or.inr ⟨mid,groundA ▸ rise,rise'⟩)⟩
  intro z below
  unfold w riseBottomOrdinary
  split
  · decide
  · split
    · decide
    · exact midRoles z below

/-- For the D-gaps branch, two vacant rows below the first crystal suffice to clear
rows 0 and 1 in at most two maximal bottom-block rises. The lowest crystal stays at `c`. -/
theorem bottom_two_gaps_prepare (v : Nat → Role) (c : Nat) (top : v c = .C)
    (uncapped : ∀ z, z < c → v z ≠ .C ∧ v z ≠ .P)
    (holes : ∃ i j, i < j ∧ j < c ∧ v i = .empty ∧ v j = .empty) :
    ∃ w, w 0 = .empty ∧ w 1 = .empty ∧ w c = .C ∧
      (∀ z, z < c → w z ≠ .C ∧ w z ≠ .P) ∧
      (w = v ∨ BottomOrdinaryRise v w ∨
        ∃ mid, BottomOrdinaryRise v mid ∧ BottomOrdinaryRise mid w) := by
  obtain ⟨w,z0,z1,atC,lower,cases₁⟩ := bottom_two_gaps_prepare_indexed v c top uncapped holes
  refine ⟨w,z0,z1,atC,lower,?_⟩
  rcases cases₁ with same | ⟨a,_,rise⟩ | ⟨mid,first,second⟩
  · exact Or.inl same
  · exact Or.inr (Or.inl ⟨a,rise⟩)
  · exact Or.inr (Or.inr ⟨mid,⟨0,first⟩,⟨1,second⟩⟩)

private theorem bottomRise_restore_from {positive : 0 < H} (col raised : Fin H → Role)
    (a b e : Nat) (ab : a < b) (be : b < e) (eLive : columnRole col e ≠ .empty)
    (low : ∀ z, z < a → columnRole col z = .empty) (block : ∀ z, a ≤ z → z < b → columnRole col z = .N)
    (gap : ∀ z, b ≤ z → z < e → columnRole col z = .empty)
    (eq : columnRole raised = riseBottomOrdinary (columnRole col) a b e) (noPins : ∀ z, col z ≠ .P)
    (ready : (a = 0 ∧ SpatialMake (withPillar positive raised 1)) ∨
      SpatialMake (withPillar positive (dropColumn raised (a+(e-b)) a) 1)) :
    SpatialMake (withPillar positive col 1) := by
  have fit : e < H := by
    by_cases hi : e < H
    · exact hi
    · exact (eLive (by simp [columnRole,hi])).elim
  let β := a + (e-b)
  have delta : a < β := by dsimp [β]; omega
  let profile (i : Nat) (z : Fin H) : Role :=
    if z.val < a then .empty else if z.val < a+i then .N else
    if z.val < β+i then .empty else if z.val < e then .N else col z
  have first : profile 0 = raised := by
    funext z
    have cell := congrFun eq z.val
    have βge : a ≤ β := by omega
    rw [show columnRole raised z.val = raised z by simp [columnRole,z.isLt]] at cell
    rw [cell]
    by_cases under : z.val < a
    · simp [profile,riseBottomOrdinary,under,show z.val < a+(e-b) by dsimp [β] at βge; omega]
    · simp [profile,riseBottomOrdinary,under,β,columnRole,z.isLt]
  have firstDrop : dropColumn raised β a = profile 1 := by
    rw [← first]
    funext z
    by_cases atA : z.val = a
    · simp [dropColumn,profile,atA]
    · by_cases atB : z.val = β
      · simp [dropColumn,profile,atB,show β ≠ a by omega,show ¬ β < a by omega,
          show ¬ β < a+1 by omega]
      · have beforeA : (z.val < a+1) = (z.val < a) := propext ⟨by omega,by omega⟩
        have beforeB : (z.val < β+1) = (z.val < β) := propext ⟨by omega,by omega⟩
        simp [dropColumn,profile,atA,atB,beforeA,beforeB]
  obtain ⟨start,head,groundStart,base⟩ : ∃ i : Nat, i ≤ 1 ∧ (i = 0 → a = 0) ∧
      SpatialMake (withPillar positive (profile i) 1) := by
    rcases ready with ⟨ground,made⟩ | placed
    · exact ⟨0,by omega,fun _ => ground,first.symm ▸ made⟩
    · exact ⟨1,by omega,by omega,firstDrop ▸ placed⟩
  have sorted (i : Nat) (within : i ≤ b-a) (past : start ≤ i) :
      SpatialMake (withPillar positive (profile i) 1) := by
    induction i with
    | zero =>
      have index : start = 0 := by omega
      rwa [index] at base
    | succ i ih =>
      by_cases initial : start = i+1
      · rwa [initial] at base
      have prior : start ≤ i := by omega
      have less : i < b-a := by omega
      have srcFit : β+i < H := by dsimp [β]; omega
      have dstFit : a+i < H := by omega
      let src : Fin H := ⟨β+i,srcFit⟩
      let dst : Fin H := ⟨a+i,dstFit⟩
      have lower : dst.val < src.val := by dsimp [src,dst]; omega
      have source : profile i src = .N := by
        dsimp [profile,src]
        simp [show ¬ β+i < a by omega,show ¬ β+i < a+i by omega,show β+i < e by dsimp [β]; omega]
      have corridor (z : Fin H) (start : dst.val ≤ z.val) (finish : z.val < src.val) : profile i z = .empty := by
        change a+i ≤ z.val at start
        change z.val < β+i at finish
        simp [profile,finish,show ¬ z.val < a by omega,Nat.not_lt.mpr start]
      have floor : dst.val = 0 ∨ profile i ⟨dst.val-1,by dsimp [dst]; omega⟩ ≠ .empty := by
        by_cases empty : dst.val = 0
        · exact Or.inl empty
        · change a+i ≠ 0 at empty
          by_cases firstMove : i = 0
          · have wasGround := groundStart (by omega)
            omega
          · exact Or.inr (by
              change profile i ⟨a+i-1,by omega⟩ ≠ .empty
              have bound : a ≤ a+i-1 := by omega
              simp [profile,Nat.not_lt.mpr bound,show a+i-1 < a+i by omega])
      have noUpperPin (z : Fin H) (_ : z.val = src.val+1) : profile i z ≠ .P := by
        unfold profile
        split <;> try decide
        split <;> try decide
        split <;> try decide
        split <;> first | decide | exact noPins z
      have moved := weak_drop_spatialMake (profile i) src dst (ih (by omega) prior) lower source corridor floor noUpperPin
      have changeProfile : dropColumn (profile i) src.val dst.val = profile (i+1) := by
        funext z
        change dropColumn (profile i) (β+i) (a+i) z = profile (i+1) z
        by_cases atDst : z.val = a+i
        · simp [dropColumn,profile,atDst]
        · by_cases atSrc : z.val = β+i
          · simp [dropColumn,profile,atSrc,show β ≠ a by omega,show ¬ β+i < a by omega,
              show ¬ β+i < a+(i+1) by omega]
          · have aEq : (z.val < a+i) = (z.val < a+(i+1)) := propext ⟨by omega,by omega⟩
            have bEq : (z.val < β+i) = (z.val < β+(i+1)) := propext ⟨by omega,by omega⟩
            simp [dropColumn,profile,atDst,atSrc,aEq,bEq]
      rwa [changeProfile] at moved
  have done : profile (b-a) = col := by
    funext z
    have lowEdge : a+(b-a) = b := by omega
    have upperEdge : β+(b-a) = e := by dsimp [β]; omega
    by_cases lo : z.val < a
    · simpa [profile,lo,columnRole,z.isLt] using (low z.val lo).symm
    · by_cases normal : z.val < b
      · simpa [profile,lo,normal,lowEdge,columnRole,z.isLt] using (block z.val (by omega) normal).symm
      · by_cases spare : z.val < e
        · simpa [profile,lo,normal,spare,lowEdge,upperEdge,columnRole,z.isLt] using (gap z.val (by omega) spare).symm
        · simp [profile,lo,normal,spare,lowEdge,upperEdge]
  simpa [done] using sorted (b-a) (Nat.le_refl _) (by omega)

/-- Restore a block originally reaching the ground by weak drops in bottom-up order. -/
theorem bottomOrdinaryRise_restore {positive : 0 < H} (col raised : Fin H → Role)
    (rise : BottomOrdinaryRise (columnRole col) (columnRole raised)) (noPins : ∀ z, col z ≠ .P)
    (ground : col ⟨0,positive⟩ = .N)
    (made : SpatialMake (withPillar positive raised 1)) : SpatialMake (withPillar positive col 1) := by
  obtain ⟨a,b,e,ab,be,live,low,block,gap,eq⟩ := rise
  have aZero : a = 0 := by
    by_cases h : 0 < a
    · have empty := low 0 h
      simp [columnRole,positive,ground] at empty
    · omega
  exact bottomRise_restore_from col raised a b e ab be live low block gap eq noPins (Or.inl ⟨aZero,made⟩)

/-- In the floating-bottom case, the batch supplies the first ordinary cell.
The remaining cells can use that cell as the floor for successive weak drops. -/
theorem bottomOrdinaryRise_restore_after_first {positive : 0 < H}
    (col raised : Fin H → Role) (b e : Nat) (ab : 1 < b) (be : b < e)
    (live : columnRole col e ≠ .empty) (low : columnRole col 0 = .empty)
    (block : ∀ z, 1 ≤ z → z < b → columnRole col z = .N)
    (gap : ∀ z, b ≤ z → z < e → columnRole col z = .empty)
    (eq : columnRole raised = riseBottomOrdinary (columnRole col) 1 b e)
    (noPins : ∀ z, col z ≠ .P)
    (made : SpatialMake (withPillar positive (dropColumn raised (1+(e-b)) 1) 1)) :
    SpatialMake (withPillar positive col 1) := by
  apply bottomRise_restore_from col raised 1 b e ab be live _ block gap eq noPins (Or.inr made)
  intro z under
  rwa [show z = 0 by omega]

private theorem columnGrid_raw_read {positive : 0 < H} (col : Fin H → Role) (z : Nat) (q : Fin 4) :
    Grid.raw .empty (columnGrid positive col 0) ⟨z,q⟩ = if q = 0 then columnRole col z else .empty := by
  by_cases fit : z < H <;> simp [Grid.raw,columnGrid,columnRole,fit]

private theorem column_A_of_pin_free {positive : 0 < H} (col : Fin H → Role) (pins : ∀ z, col z ≠ .P)
    (foot : CrystalLowerStop (Grid.raw .empty (columnGrid positive col 0)) H)
    (cover : CrystalBridge (Grid.raw .empty (columnGrid positive col 0)) H) : A (columnGrid positive col 0) := by
  have noPin (z : Nat) (q : Fin 4) : Grid.raw .empty (columnGrid positive col 0) ⟨z,q⟩ ≠ .P := by
    rw [columnGrid_raw_read]
    by_cases atMain : q = 0 <;> by_cases fit : z < H <;> simp [atMain,columnRole,fit,pins]
  exact (admissible_iff_column_rules _).mpr
    ⟨(supportedPins_iff _ _).mpr (fun z _ q h _ => (noPin (z+1) q h).elim),
      fun _ _ q _ t _ h => (noPin t q h).elim,foot,cover⟩

/-- A maximal bottom-block rise preserves rule A for a column without pins.
The first crystal either sits directly on the risen block or has its old foot above it. -/
theorem bottomOrdinaryRise_preserves_A {positive : 0 < H} (col raised : Fin H → Role)
    (rise : BottomOrdinaryRise (columnRole col) (columnRole raised))
    (valid : A (columnGrid positive col 0)) (pins : ∀ z, col z ≠ .P) :
    A (columnGrid positive raised 0) ∧ (∀ z, raised z ≠ .P) := by
  obtain ⟨a,b,e,ab,be,live,below,block,gap,eq⟩ := rise
  have stays (z : Nat) (above : e ≤ z) : columnRole raised z = columnRole col z := by
    have w := congrFun eq z
    simpa [riseBottomOrdinary,show ¬ z < a+(e-b) by omega,Nat.not_lt.mpr above] using w
  have lowNew (z : Nat) (under : z < e) : columnRole raised z = .empty ∨ columnRole raised z = .N := by
    rw [congrFun eq z]
    unfold riseBottomOrdinary
    split <;> simp_all
  have noPins (z : Fin H) : raised z ≠ .P := by
    by_cases h : e ≤ z.val
    · have same := stays z.val h
      simp [columnRole,z.isLt] at same
      exact fun pin => pins z (same.symm.trans pin)
    · have roles := lowNew z.val (by omega)
      rcases roles with v | v <;> simp [columnRole,z.isLt] at v <;> simp [v]
  obtain ⟨_,_,foot,cover⟩ := (admissible_iff_column_rules _).mp valid
  have atMain {z : Nat} {q : Fin 4}
      (c : Grid.raw .empty (columnGrid positive raised 0) ⟨z,q⟩ = .C) :
      q = 0 ∧ e ≤ z ∧ columnRole col z = .C := by
    rw [columnGrid_raw_read] at c
    by_cases qi : q = 0
    · subst q
      simp only [ite_true] at c
      by_cases hi : e ≤ z
      · exact ⟨rfl,hi,(stays z hi).symm.trans c⟩
      · rcases lowNew z (by omega) with p | p <;> rw [p] at c <;> contradiction
    · simp [qi] at c
  refine ⟨column_A_of_pin_free raised noPins ?_ ?_,noPins⟩
  · intro z fit q crystal pos hole
    obtain ⟨rfl,high,oldC⟩ := atMain crystal
    rw [columnGrid_raw_read] at hole
    simp only [ite_true] at hole
    have higher : e < z := by
      by_cases isE : z = e
      · subst z
        have last : columnRole raised (e-1) = .N := by
          rw [congrFun eq (e-1)]
          simp [riseBottomOrdinary,show ¬ e-1 < a+(e-b) by omega,show e-1 < e by omega]
        rw [last] at hole; contradiction
      · omega
    have oldHole : columnRole col (z-1) = .empty := (stays _ (by omega)).symm.trans hole
    obtain ⟨d,under,oldN,interval⟩ := foot z fit 0
      (by simpa [columnGrid_raw_read] using oldC) pos (by simpa [columnGrid_raw_read] using oldHole)
    have floor : e ≤ d := by
      by_cases h : e ≤ d
      · exact h
      · exact (live (by simpa [columnGrid_raw_read] using interval e (by omega) higher)).elim
    refine ⟨d,under,?_,?_⟩
    · simpa only [columnGrid_raw_read,ite_true,stays d floor] using oldN
    · intro s lo hi
      simpa only [columnGrid_raw_read,ite_true,stays s (by omega)] using interval s lo hi
  · intro q l u lo fit lower upper ⟨g,lg,gu,hole⟩
    obtain ⟨rfl,highL,oldL⟩ := atMain lower
    obtain ⟨_,_,oldU⟩ := atMain upper
    obtain ⟨cap,d,f,ld,df,fu,atD,atF⟩ := cover 0 l u lo fit
      (by simpa [columnGrid_raw_read] using oldL) (by simpa [columnGrid_raw_read] using oldU)
      ⟨g,lg,gu,by simpa only [columnGrid_raw_read,ite_true,stays g (by omega)] using hole⟩
    refine ⟨?_,d,f,ld,df,fu,?_,?_⟩
    · simpa only [columnGrid_raw_read,ite_true,stays (l+1) (by omega)] using cap
    · simpa only [columnGrid_raw_read,ite_true,stays d (by omega)] using atD
    · simpa only [columnGrid_raw_read,ite_true,stays f (by omega)] using atF

/-- Drop row zero and shift the rest of a column one row toward the ground. -/
def lowerSupportedColumn (col : Fin H → Role) (z : Fin H) : Role := columnRole col (z.val+1)

private theorem columnRole_lowerSupportedColumn (col : Fin H → Role) (z : Nat) :
    columnRole (lowerSupportedColumn col) z = columnRole col (z+1) := by
  by_cases h : z < H
  · simp [columnRole,h,lowerSupportedColumn]
  · simp [columnRole,h,show ¬ z+1 < H by omega]

/-- With the supported column fixed, exchange the ordinary pillar to the other side. -/
theorem supportedPillar_flip {positive : 0 < H} (col : Fin H → Role)
    (made : SpatialMake (withPillar positive col 1)) : SpatialMake (withPillar positive col 3) := by
  have pins := withPillar_pins col made
  have pillar : SpatialMake (columnGrid positive (fun _ => .N) 3) :=
    np_pillar_spatialMake _ 3 (by simp) ⟨⟨0,positive⟩,by simp⟩ (by simp)
  apply replace_helper_spatialMake col (fun _ => .N) (fun _ => .N) 1 (Or.inl rfl) (by simp) made pillar
  exact grounded_stable _ (grounded_rotate _ 1 (withPillar_grounded col 3 (Or.inr rfl) pins))

/-- If the raised profile has two empty bottom rows, its normalized and lowered
batch input has an empty ground row and is manufacturable with either ordinary pillar. -/
theorem groundGapLowered_spatialMake {positive : 0 < H} (col : Fin H → Role) (top : Fin H)
    (valid : A (columnGrid positive col 0)) (pins : ∀ z, col z ≠ .P)
    (empty0 : columnRole col 0 = .empty) (empty1 : columnRole col 1 = .empty)
    (topC : col top = .C) (cap : ∀ z : Fin H, top.val < z.val → col z = .empty) :
    let low := lowerSupportedColumn (normalizeCrystalFeet col)
    columnRole low 0 = .empty ∧ SpatialMake (withPillar positive low 1) ∧
      SpatialMake (withPillar positive low 3) := by
  let v := normalizeCrystalFeet col
  let low := lowerSupportedColumn v
  have t : 1 < top.val := by
    have topRole : columnRole col top.val = .C := by simp [columnRole,top.isLt,topC]
    by_cases h : top.val = 0
    · rw [h,empty0] at topRole; contradiction
    · by_cases h1 : top.val = 1
      · rw [h1,empty1] at topRole; contradiction
      · omega
  have noPins (z : Fin H) : low z ≠ .P := by
    change columnRole v (z.val+1) ≠ .P
    by_cases fit : z.val+1 < H
    · have absent : v ⟨z.val+1,fit⟩ ≠ .P := fun pin => pins _ ((normalizeCrystalFeet_pin_iff col _).mp pin)
      simpa [columnRole,fit] using absent
    · simp [columnRole,fit]
  have firstEmpty : columnRole low 0 = .empty := by
    change columnRole (lowerSupportedColumn v) 0 = .empty
    rw [columnRole_lowerSupportedColumn]
    have fit : 1 < H := by have := top.isLt; omega
    have empty : col ⟨1,fit⟩ = .empty := by simpa [columnRole,fit] using empty1
    classical
    have noLift : ¬ ∃ d, CrystalFootDrop col d 2 := by
      rintro ⟨d,record⟩
      have room := record.2.1
      have zero : d = 0 := by omega
      have ordinary := record.2.2.2.1
      rw [zero,empty0] at ordinary; contradiction
    change columnRole v 1 = .empty
    simp [v,columnRole,fit,normalizeCrystalFeet,empty,noLift]
  have main (z : Nat) : Grid.raw .empty (columnGrid positive low 0) ⟨z,0⟩ = columnRole v (z+1) := by
    rw [columnGrid_raw_read]; simp only [ite_true]
    exact columnRole_lowerSupportedColumn v z
  have old (z : Nat) : Grid.raw .empty (columnGrid positive v 0) ⟨z,0⟩ = columnRole v z := by
    simp [columnGrid_raw_read]
  have only {z : Nat} {q : Fin 4} (c : Grid.raw .empty (columnGrid positive low 0) ⟨z,q⟩ = .C) : q = 0 := by
    rw [columnGrid_raw_read] at c
    split at c <;> first | assumption | contradiction
  have feet (z : Fin H) (above : 0 < z.val) (crystal : low z = .C) :
      low ⟨z.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ ≠ .empty := by
    have fit : z.val+1 < H := by
      by_cases fit : z.val+1 < H
      · exact fit
      · simp [low,lowerSupportedColumn,columnRole,fit] at crystal
    have atC : v ⟨z.val+1,fit⟩ = .C := by simpa [low,lowerSupportedColumn,columnRole,fit] using crystal
    have under := normalizeCrystalFeet_crystal_foot col valid ⟨z.val+1,fit⟩ (by simp) atC
    simpa [low,lowerSupportedColumn,columnRole,z.isLt,show z.val-1+1 = z.val by omega] using under
  have lowerStop : CrystalLowerStop (Grid.raw .empty (columnGrid positive low 0)) H := by
    intro z fit q c pos gap
    obtain rfl := only c
    have crystal : low ⟨z,fit⟩ = .C := by
      simpa [columnGrid_raw_read,columnRole,fit] using c
    have under := feet ⟨z,fit⟩ pos crystal
    have prior : z-1 < H := by omega
    exact (under (by simpa [columnGrid_raw_read,columnRole,prior] using gap)).elim
  have bridge : CrystalBridge (Grid.raw .empty (columnGrid positive low 0)) H := by
    obtain ⟨_,_,_,oldBridge⟩ := (admissible_iff_column_rules _).mp (normalizeCrystalFeet_preserves_A col valid)
    intro q l u lu fit lc uc ⟨k,above,below,gap⟩
    obtain rfl := only lc
    have ucOld : Grid.raw .empty (columnGrid positive v 0) ⟨u+1,0⟩ = .C := (old _).trans ((main _).symm.trans uc)
    have room : u+1 < H := by
      by_cases h : u+1 < H
      · exact h
      · simp [columnGrid_raw_read,columnRole,h] at ucOld
    obtain ⟨cover,a,b,la,ab,bu,atA,atB⟩ := oldBridge 0 (l+1) (u+1) (by omega) room
      ((old _).trans ((main _).symm.trans lc)) ucOld
      ⟨k+1,by omega,by omega,(old _).trans ((main _).symm.trans gap)⟩
    refine ⟨?_,a-1,b-1,by omega,by omega,by omega,?_,?_⟩
    · rw [main]; exact fun h => cover ((old _).trans h)
    · rw [main,show a-1+1 = a by omega]; exact (old _).symm.trans atA
    · rw [main,show b-1+1 = b by omega]; exact (old _).symm.trans atB
  have lim : top.val-1 < H := by have := top.isLt; omega
  let highest : Fin H := ⟨top.val-1,lim⟩
  have highestC : low highest = .C := by
    have norm := (normalizeCrystalFeet_crystal_iff col top).mpr topC
    simpa [low,lowerSupportedColumn,highest,show top.val-1+1 = top.val by omega,columnRole,top.isLt] using norm
  have cap' (z : Fin H) (above : highest.val < z.val) : low z = .empty := by
    change columnRole v (z.val+1) = .empty
    by_cases fit : z.val+1 < H
    · have lt : top.val < z.val+1 := by dsimp [highest] at above; omega
      have empty := normalizeCrystalFeet_preserves_top cap ⟨z.val+1,fit⟩ lt
      simpa [columnRole,fit] using empty
    · simp [columnRole,fit]
  have made := regular_core_spatialMake low (column_A_of_pin_free low noPins lowerStop bridge)
    (Or.inr ⟨highest,highestC,cap'⟩) feet
  exact ⟨firstEmpty,made,supportedPillar_flip low made⟩

/-- A source ordinary cell determines at most one crystal-foot record. -/
theorem crystalFootDrop_unique_top {col : Fin H → Role} {d r t : Nat}
    (first : CrystalFootDrop col d r) (second : CrystalFootDrop col d t) : r = t := by
  rcases Nat.lt_trichotomy r t with before | same | after
  · have crystal := first.2.2.1
    rw [second.2.2.2.2 r (by have := first.2.1; omega) before] at crystal
    contradiction
  · exact same
  · have crystal := second.2.2.1
    rw [first.2.2.2.2 t (by have := second.2.1; omega) after] at crystal
    contradiction

/-- The risen block keeps its lowest ordinary cell. At most one crystal-foot record
can move the occupied cell immediately above it; that record can be restored before Pin. -/
theorem groundGap_early_anchor {positive : 0 < H} (col : Fin H → Role) (β : Nat)
    (valid : A (columnGrid positive col 0)) (pins : ∀ z, col z ≠ .P) (aboveGround : 1 < β)
    (first : columnRole col β = .N) (second : columnRole col (β+1) ≠ .empty)
    (made : SpatialMake (withPillar positive (lowerSupportedColumn (normalizeCrystalFeet col)) 1)) :
    let low := lowerSupportedColumn (normalizeCrystalFeet col)
    ∃ ready : Fin H → Role, SpatialMake (withPillar positive ready 3) ∧
      columnRole ready 0 = columnRole low 0 ∧
      columnRole ready (β-1) = .N ∧
      (columnRole ready β = .N ∨ columnRole ready β = .C) ∧
      ((¬ ∃ r, CrystalFootDrop col (β+1) r) ∧ ready = low ∨
       ∃ r, CrystalFootDrop col (β+1) r ∧ ready = dropColumn low (r-2) β) := by
  classical
  let v := normalizeCrystalFeet col
  let low := lowerSupportedColumn v
  have atβ : β < H := by
    by_cases h : β < H
    · exact h
    · simp [columnRole,h] at first
  have atNext : β+1 < H := by
    by_cases h : β+1 < H
    · exact h
    · simp [columnRole,h] at second
  have lowStop : columnRole low (β-1) = .N := by
    change columnRole (lowerSupportedColumn v) (β-1) = .N
    rw [columnRole_lowerSupportedColumn,show β-1+1 = β by omega]
    have role : col ⟨β,atβ⟩ = .N := by simpa [columnRole,atβ] using first
    have noDeparture : ¬ ∃ r, CrystalFootDrop col β r := by
      rintro ⟨r,record⟩
      have room := record.2.1
      exact second (record.2.2.2.2 (β+1) (by omega) (by omega))
    have same := normalizeCrystalFeet_eq_of_material col ⟨β,atβ⟩ (by simp [role]) noDeparture
    simpa [v,columnRole,atβ,same] using first
  by_cases needs : ∃ r, CrystalFootDrop col (β+1) r
  · obtain ⟨r,record⟩ := needs
    have fit := record.1
    have room := record.2.1
    let s : Fin H := ⟨r-2,by omega⟩
    let d : Fin H := ⟨β,atβ⟩
    let ready := dropColumn low (r-2) β
    have reads (z : Fin H) : low z = columnRole v (z.val+1) := rfl
    have source : low s = .N := by
      rw [reads]
      have index : s.val+1 = r-1 := by dsimp [s]; omega
      rw [index]
      exact (normalizeCrystalFeet_drop_ready col valid record).1
    have gap (z : Fin H) (lo : d.val ≤ z.val) (hi : z.val < s.val) : low z = .empty := by
      rw [reads]
      change β ≤ z.val at lo
      change z.val < r-2 at hi
      exact (normalizeCrystalFeet_drop_ready col valid record).2 _ (by omega) (by omega)
    have stop : low ⟨d.val-1,by dsimp [d]; omega⟩ ≠ .empty := by
      have atStop : low ⟨β-1,by omega⟩ = .N := by
        simpa [columnRole,show β-1 < H by omega] using lowStop
      simp [d,atStop]
    have noUpperPin (z : Fin H) (_ : z.val = s.val + 1) : low z ≠ .P := by
      rw [reads]
      by_cases hi : z.val+1 < H
      · have np : v ⟨z.val+1,hi⟩ ≠ .P := fun h => pins _ ((normalizeCrystalFeet_pin_iff col _).mp h)
        simpa [columnRole,hi] using np
      · simp [columnRole,hi]
    have readyMade : SpatialMake (withPillar positive ready 1) :=
      weak_drop_spatialMake low s d made (by dsimp [s,d]; omega) source gap (Or.inr stop) noUpperPin
    refine ⟨ready,supportedPillar_flip ready readyMade,?_,?_,Or.inl ?_,Or.inr ⟨r,record,rfl⟩⟩
    · change columnRole ready 0 = columnRole low 0
      simp [ready,columnRole,positive,dropColumn,show 0 ≠ β by omega,show 0 ≠ r-2 by omega]
    · simpa [ready,columnRole,show β-1 < H by omega,dropColumn,show β-1 ≠ β by omega,
        show β-1 ≠ r-2 by omega] using lowStop
    · simp [ready,columnRole,atβ,dropColumn]
  · have role : col ⟨β+1,atNext⟩ ≠ .empty := by simpa [columnRole,atNext] using second
    have cell := normalizeCrystalFeet_eq_of_material col ⟨β+1,atNext⟩ role needs
    have retained : columnRole low β = col ⟨β+1,atNext⟩ := by
      change columnRole (lowerSupportedColumn v) β = _
      rw [columnRole_lowerSupportedColumn]
      simpa [v,columnRole,atNext] using cell
    refine ⟨low,supportedPillar_flip low made,rfl,lowStop,?_,Or.inl ⟨needs,rfl⟩⟩
    rw [retained]
    have notPin := pins ⟨β+1,atNext⟩
    cases atCell : col ⟨β+1,atNext⟩ <;> simp_all

private def supportedPrefix (col : Fin H → Role) (cut : Nat) (z : Fin H) : Role :=
  if z.val < cut then col z else .empty

private theorem supportedPrefix_read (col : Fin H → Role) (cut z : Nat) :
    columnRole (supportedPrefix col cut) z = if z < cut then columnRole col z else .empty := by
  by_cases h : z < H <;> by_cases low : z < cut <;> simp [columnRole,supportedPrefix,h,low]

private theorem supportedPrefix_A {positive : 0 < H} (col : Fin H → Role) (cut : Nat)
    (valid : A (columnGrid positive col 0)) : A (columnGrid positive (supportedPrefix col cut) 0) := by
  let raw := Grid.raw Role.empty (columnGrid positive col 0)
  let out := Grid.raw Role.empty (columnGrid positive (supportedPrefix col cut) 0)
  have read (z : Nat) (q : Fin 4) : out ⟨z,q⟩ = if z < cut then raw ⟨z,q⟩ else .empty := by
    by_cases under : z < cut <;> by_cases main : q = 0 <;>
      simp [out,raw,columnGrid_raw_read,supportedPrefix_read,under,main]
  have stays (z : Nat) (q : Fin 4) (under : z < cut) : out ⟨z,q⟩ = raw ⟨z,q⟩ := by simp [read,under]
  have live (z : Nat) (q : Fin 4) (nonempty : out ⟨z,q⟩ ≠ .empty) : z < cut := by
    by_cases under : z < cut
    · exact under
    · exact (nonempty (by simp [read,under])).elim
  obtain ⟨pins,prefixPins,foot,bridge⟩ := (admissible_iff_column_rules _).mp valid
  apply (admissible_iff_column_rules _).mpr
  change supportedPins out H = true ∧ PinPrefix out H ∧ CrystalLowerStop out H ∧ CrystalBridge out H
  refine ⟨(supportedPins_iff _ _).mpr ?_,?_,?_,?_⟩
  · intro z fit q needle cap
    have under := live (z+1) q (by simp [needle])
    rw [stays z q (by omega)]
    exact (supportedPins_iff _ _).mp pins z fit q ((stays _ q under).symm.trans needle) cap
  · intro z fit q crystal y below needle t lo
    have under := live z q (by simp [crystal])
    rw [stays t q (by omega)]
    exact prefixPins z fit q ((stays _ q under).symm.trans crystal) y below ((stays y q (by omega)).symm.trans needle) t lo
  · intro z fit q crystal pos gap
    have under := live z q (by simp [crystal])
    obtain ⟨d,lo,atD,holes⟩ := foot z fit q ((stays _ q under).symm.trans crystal) pos
      ((stays _ q (by omega)).symm.trans gap)
    exact ⟨d,lo,(stays d q (by omega)).trans atD,fun s lower upper =>
      (stays s q (by omega)).trans (holes s lower upper)⟩
  · intro q l u lo fit lc uc ⟨z,above,below,hole⟩
    have under := live u q (by simp [uc])
    obtain ⟨cover,a,b,la,ab,bu,atA,atB⟩ := bridge q l u lo fit
      ((stays _ q (by omega)).symm.trans lc) ((stays _ q under).symm.trans uc)
      ⟨z,above,below,(stays _ q (by omega)).symm.trans hole⟩
    exact ⟨fun h => cover ((stays _ q (by omega)).symm.trans h),a,b,la,ab,bu,
      (stays _ q (by omega)).trans atA,(stays _ q (by omega)).trans atB⟩

private theorem supportedPrefix_crystals (col : Fin H → Role) (cut : Nat)
    (covers : ∀ z, col z = .C → z.val < cut) (z : Nat) :
    (columnRole (supportedPrefix col cut) z == .C) = (columnRole col z == .C) := by
  rw [supportedPrefix_read]
  by_cases under : z < cut
  · simp [under]
  · have notC : columnRole col z ≠ .C := by
      intro hit
      by_cases fit : z < H
      · have hit' : col ⟨z,fit⟩ = .C := by simpa [columnRole,fit] using hit
        exact under (covers ⟨z,fit⟩ hit')
      · simp [columnRole,fit] at hit
    have off : (columnRole col z == .C) = false := Bool.eq_false_iff.mpr (fun h => notC (beq_iff_eq.mp h))
    simp [under,off]

private theorem list_any_congr_on (xs : List α) (f g : α → Bool) (agree : ∀ x ∈ xs, f x = g x) :
    xs.any f = xs.any g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons]
    rw [agree x (by simp),ih (fun y hy => agree y (by simp [hy]))]

/-- Noncrystalline rows above all crystals do not participate in the supported-column scan. -/
theorem supportedPrefix_scan {col : Fin H → Role} {cut : Nat} (positive : 0 < cut)
    (covers : ∀ z, col z = .C → z.val < cut) :
    supportedColumn (supportedPrefix col cut) = supportedColumn col := by
  let start := (List.range H).find? (fun z => columnRole col z == .C)
  have sameC : (fun z => columnRole (supportedPrefix col cut) z == .C) =
      (fun z => columnRole col z == .C) := funext (supportedPrefix_crystals col cut covers)
  have low {z : Nat} (under : z < cut) : columnRole (supportedPrefix col cut) z = columnRole col z := by
    simp [supportedPrefix_read,under]
  have underCap {z : Nat} (c : (columnRole col z == .C) = true) : z < cut := by
    have c' := beq_iff_eq.mp c
    by_cases fit : z < H
    · have cell : col ⟨z,fit⟩ = .C := by simpa [columnRole,fit] using c'
      exact covers ⟨z,fit⟩ cell
    · simp [columnRole,fit] at c'
  simp only [supportedColumn,sameC]
  change (match start with | none => _ | some _ => _) = (match start with | none => _ | some _ => _)
  cases h : start with
  | none => rfl
  | some bottom =>
    have c : (columnRole col bottom == .C) = true :=
      List.find?_some (p := fun z : Nat => columnRole col z == .C) h
    have under := underCap c
    simp only [low positive]
    have sameEmpty : (List.range bottom).filter (fun z => columnRole (supportedPrefix col cut) z == .empty) =
        (List.range bottom).filter (fun z => columnRole col z == .empty) := by
      apply List.filter_congr
      intro z mem
      rw [low (Nat.lt_trans (List.mem_range.mp mem) under)]
    rw [sameEmpty]
    congr 2
    funext z
    have cAt := supportedPrefix_crystals col cut covers z
    have cOne := supportedPrefix_crystals col cut covers (z+1)
    have cTwo := supportedPrefix_crystals col cut covers (z+2)
    by_cases active : (columnRole col z == .C) = true
    · have zUnder := underCap active
      rw [cAt,active,low (show z-1 < cut by omega)]
      by_cases gate : (0 < z && true && (columnRole col (z-1) == .empty)) = true
      · simp only [ite_eq_left gate,cOne,cTwo]
        congr 1
        apply list_any_congr_on
        intro a mem
        have aUnder := List.mem_range.mp mem
        rw [low (show a < cut by omega),low (show a+1 < cut by omega)]
      · simp only [ite_eq_right gate]
    · have off : (columnRole col z == .C) = false := Bool.eq_false_iff.mpr active
      simp [cAt,off]

private theorem supportedPrefix_grounded {positive : 0 < H} (col : Fin H → Role) (cut : Nat)
    (pins : ∀ z, 0 < z.val → col z = .P →
      col ⟨z.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ ≠ .empty) :
    G (withHelper positive (supportedPrefix col cut) (fun z => if z.val < cut then .N else .empty) 3) := by
  let x := withHelper positive (supportedPrefix col cut) (fun z => if z.val < cut then .N else .empty) 3
  let raw := Grid.raw Role.empty x
  let board := occupied raw H
  have main {z : Nat} (fit : z < H) (rows : z < cut) : raw ⟨z,0⟩ = col ⟨z,fit⟩ := by
    simp [raw,x,Grid.raw,withHelper,supportedPrefix,fit,rows]
  have helper {z : Nat} (fit : z < H) (rows : z < cut) : raw ⟨z,3⟩ = .N := by
    simp [raw,x,Grid.raw,withHelper,fit,rows]
  have sidePath (r : Nat) (fit : r < H) (rows : r < cut) :
      Reaches board (supportWalk raw) (·.z == 0) ⟨r,3⟩ := by
    have live : (⟨r,3⟩ : Site 4) ∈ board := (occupied_iff _ _ _).mpr ⟨fit,by simp [helper fit rows]⟩
    induction r with
    | zero => exact .seed live (by simp)
    | succ r ih =>
      have bound : r < H := by omega
      have below : r < cut := by omega
      have here : (⟨r,3⟩ : Site 4) ∈ board := (occupied_iff _ _ _).mpr ⟨bound,by simp [helper bound below]⟩
      exact .step live (by simp [supportWalk,lowerStep]) (ih bound below here)
  have mainPath (r : Nat) (fit : r < H) (rows : r < cut) (live : raw ⟨r,0⟩ ≠ .empty) :
      Reaches board (supportWalk raw) (·.z == 0) ⟨r,0⟩ := by
    have sits : (⟨r,0⟩ : Site 4) ∈ board := (occupied_iff _ _ _).mpr ⟨fit,live⟩
    induction r with
    | zero => exact .seed sits (by simp)
    | succ r ih =>
      by_cases pin : raw ⟨r+1,0⟩ = .P
      · have anchor := pins ⟨r+1,fit⟩ (by simp) ((main fit rows).symm.trans pin)
        have bound : r < H := by omega
        have below : r < cut := by omega
        have stays : raw ⟨r,0⟩ ≠ .empty := by rwa [main bound below]
        exact .step sits (by simp [supportWalk,lowerStep]) (ih bound below stays ((occupied_iff _ _ _).mpr ⟨bound,stays⟩))
      · exact .step sits (Bool.or_eq_true_iff.mpr (Or.inl (by
          simp [connected,helper fit rows,live,pin,ringAdjacent]))) (sidePath _ fit rows)
  apply grounded_of_walks
  rintro ⟨r,q⟩ p
  have ⟨fit,live⟩ := (occupied_iff raw H _).mp p
  have below : r < cut := by
    by_cases h : r < cut
    · exact h
    · exact (live (by simp [raw,x,Grid.raw,withHelper,supportedPrefix,fit,h])).elim
  rcases fin4_cases q with rfl | rfl | rfl | rfl
  · exact mainPath r fit below live
  · exact (live (by simp [raw,x,Grid.raw,withHelper,fit])).elim
  · exact (live (by simp [raw,x,Grid.raw,withHelper,fit])).elim
  · exact sidePath r fit below

private theorem columnRule_pins {positive : 0 < H} (col : Fin H → Role) (valid : A (columnGrid positive col 0)) :
    ∀ z, 0 < z.val → col z = .P →
      col ⟨z.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ ≠ .empty := by
  intro z above pin
  have under : z.val-1 < H := by have := z.isLt; omega
  have next : z.val-1+1 = z.val := by omega
  have rule := (admissible_iff_column_rules _).mp valid |>.1
  have holds := (supportedPins_iff _ _).mp rule (z.val-1) under 0
  rw [next] at holds
  have support := holds (by simp [columnGrid_raw_read,columnRole,z.isLt,pin]) z.isLt
  simpa [columnGrid_raw_read,columnRole,under] using support

/-- A proved core can be extended through the full crystal-free suffix.
The pillar is first shortened to the height of the core. -/
theorem supportedPrefix_extend {positive : 0 < H} (col : Fin H → Role) (cut : Nat)
    (pos : 0 < cut) (fits : cut ≤ H) (valid : A (columnGrid positive col 0))
    (crystal : ∀ z, col z = .C → z.val < cut)
    (made : SpatialMake (withPillar positive (supportedPrefix col cut) 1)) : SpatialMake (withPillar positive col 1) := by
  let core := supportedPrefix col cut
  let helper (z : Fin H) := if z.val < cut then Role.N else .empty
  have helpMade : SpatialMake (columnGrid positive helper 3) := by
    apply np_pillar_spatialMake helper 3
    · intro z; by_cases low : z.val < cut <;> simp [helper,low]
    · exact ⟨⟨0,positive⟩,by simp [helper,pos]⟩
    · intro z above present
      have low : z.val < cut := by
        by_cases h : z.val < cut
        · exact h
        · simp [helper,h] at present
      simp [helper,show z.val-1 < cut by omega]
  let x := withHelper positive core helper 3
  have pins := columnRule_pins col valid
  have stable : Stable (rotate x 1) := grounded_stable _
    (grounded_rotate _ 1 (supportedPrefix_grounded col cut pins))
  have coreMade : SpatialMake x := replace_helper_spatialMake core (fun _ => .N) helper 1
    (Or.inl rfl) (by simp) made helpMade stable
  have right := supported_tail_extend_spatialMake col 3 cut fits (Or.inr rfl) crystal pins coreMade
  have helperMade : SpatialMake (columnGrid positive (fun _ => .N) 1) :=
    np_pillar_spatialMake _ 1 (by simp) ⟨⟨0,positive⟩,by simp⟩ (by simp)
  apply replace_helper_spatialMake col (fun _ => .N) (fun _ => .N) 3 (Or.inr rfl) (by simp) right helperMade
  change Stable (rotate (withPillar positive col 1) 0)
  rw [rotate_zero_column]
  exact grounded_stable _ (withPillar_grounded col 1 (Or.inl rfl) pins)

private theorem firstCrystalRow {col : Fin H → Role} {bottom : Nat}
    (first : (List.range H).find? (fun z => columnRole col z == .C) = some bottom) :
    bottom < H ∧ columnRole col bottom = .C ∧ ∀ z, z < bottom → columnRole col z ≠ .C := by
  obtain ⟨c,index,fits,whereAt,prev⟩ := List.find?_eq_some_iff_getElem.mp first
  have eq : index = bottom := by simpa using whereAt
  subst index
  refine ⟨by simpa using fits,beq_iff_eq.mp c,?_⟩
  intro z below crystal
  have absent := prev z below
  simp [crystal] at absent

private theorem twoEmptyBelow (col : Fin H → Role) (bottom : Nat)
    (count : 2 ≤ ((List.range bottom).filter (fun z => columnRole col z == .empty)).length) :
    ∃ i j, i < j ∧ j < bottom ∧ columnRole col i = .empty ∧ columnRole col j = .empty := by
  let rows := (List.range bottom).filter (fun z => columnRole col z == .empty)
  have distinct : rows.Nodup := List.filter_sublist.nodup List.nodup_range
  cases eq : rows with
  | nil => change 2 ≤ rows.length at count; simp [eq] at count
  | cons a rest =>
    cases rest with
    | nil => change 2 ≤ rows.length at count; simp [eq] at count
    | cons b more =>
      have ab : a ≠ b := by
        rw [eq] at distinct
        have absent := (List.nodup_cons.mp distinct).1
        intro same; exact absent (by simp [same])
      have ma : a ∈ rows := by simp [eq]
      have mb : b ∈ rows := by simp [eq]
      obtain ⟨loA,cA⟩ := List.mem_filter.mp ma
      obtain ⟨loB,cB⟩ := List.mem_filter.mp mb
      have aBelow := List.mem_range.mp loA
      have bBelow := List.mem_range.mp loB
      by_cases sorted : a < b
      · exact ⟨a,b,sorted,bBelow,beq_iff_eq.mp cA,beq_iff_eq.mp cB⟩
      · exact ⟨b,a,by omega,aBelow,beq_iff_eq.mp cB,beq_iff_eq.mp cA⟩

private theorem noPin_below_top {positive : 0 < H} (col : Fin H → Role) (top : Fin H)
    (valid : A (columnGrid positive col 0)) (noGround : col ⟨0,positive⟩ ≠ .P)
    (topC : col top = .C) (cap : ∀ z : Fin H, top.val < z.val → col z = .empty) :
    ∀ z, col z ≠ .P := by
  intro z pin
  by_cases after : top.val < z.val
  · rw [cap z after] at pin; contradiction
  by_cases same : z = top
  · subst z; rw [topC] at pin; contradiction
  have before : z.val < top.val := by
    have different : z.val ≠ top.val := fun e => same (Fin.ext e)
    omega
  have prefixPins := (admissible_iff_column_rules _).mp valid |>.2.1
  have ground := prefixPins top.val top.isLt 0 (by simp [columnGrid_raw_read,columnRole,top.isLt,topC])
    z.val before (by simp [columnGrid_raw_read,columnRole,z.isLt,pin]) 0 (by omega)
  exact noGround (by simpa [columnGrid_raw_read,columnRole,positive] using ground)

private theorem highestCrystal_exists (col : Fin H → Role) (present : ∃ z, col z = .C) :
    ∃ top, col top = .C ∧ ∀ z, col z = .C → z.val ≤ top.val := by
  obtain ⟨entry,cell⟩ := present
  have enters : columnRole col (H-1-(H-1-entry.val)) = .C := by
    rw [show H-1-(H-1-entry.val) = entry.val by have := entry.isLt; omega]
    simp [columnRole,entry.isLt,cell]
  obtain ⟨k,_,le,c,prior⟩ := first_in_interval (fun z => columnRole col (H-1-z) = .C)
    (Nat.zero_le _) enters
  have fit : H-1-k < H := by have := entry.isLt; omega
  refine ⟨⟨H-1-k,fit⟩,by simpa [columnRole,fit] using c,?_⟩
  intro z cry
  change z.val ≤ H-1-k
  by_cases ok : z.val ≤ H-1-k
  · exact ok
  · exfalso
    have alt := prior (H-1-z.val) (Nat.zero_le _) (by have := z.isLt; omega)
    apply alt
    rw [show H-1-(H-1-z.val) = z.val by have := z.isLt; omega]
    simp [columnRole,z.isLt,cry]

/-- The supported-column dispatcher. The sole geometric input is the D-gaps batch
construction for a capped pin-free core; all other branches and suffix assembly are proved here. -/
theorem supportedColumn_spatialMake_of_gap_cores {positive : 0 < H} (col : Fin H → Role)
    (valid : A (columnGrid positive col 0)) (accepts : supportedColumn col = true)
    (gapCore : ∀ (v : Fin H → Role) (top : Fin H) (bottom : Nat),
      A (columnGrid positive v 0) → (∀ z, v z ≠ .P) → v top = .C →
      (∀ z : Fin H, top.val < z.val → v z = .empty) →
      columnRole v bottom = .C → (∀ z, z < bottom → columnRole v z ≠ .C) →
      (∃ i j, i < j ∧ j < bottom ∧ columnRole v i = .empty ∧ columnRole v j = .empty) →
      SpatialMake (withPillar positive v 1)) :
    SpatialMake (withPillar positive col 1) := by
  classical
  by_cases present : ∃ z, col z = .C
  · obtain ⟨top,topC,highest⟩ := highestCrystal_exists col present
    let cut := top.val+1
    let core := supportedPrefix col cut
    have covers (z : Fin H) (c : col z = .C) : z.val < cut := by have := highest z c; dsimp [cut]; omega
    apply supportedPrefix_extend col cut (by dsimp [cut]; omega) top.isLt valid covers
    have coreA := supportedPrefix_A col cut valid
    have cap (z : Fin H) (above : top.val < z.val) : core z = .empty := by
      simp [core,supportedPrefix,cut,show ¬ z.val < top.val+1 by omega]
    have atTop : core top = .C := by simp [core,supportedPrefix,cut,topC]
    have coreAccepts : supportedColumn core = true :=
      (supportedPrefix_scan (show 0 < cut by dsimp [cut]; omega) covers).trans accepts
    by_cases ground : core ⟨0,positive⟩ = .P
    · exact supported_core_D_pin_spatialMake core top coreA ground atTop cap
    cases d : supportedColumnD core
    · exact supported_core_E_spatialMake core top atTop cap coreA coreAccepts d
    · have groundRole : columnRole core 0 ≠ .P := by simpa [columnRole,positive] using ground
      cases first : (List.range H).find? (fun z => columnRole core z == .C) with
      | none =>
        have off := List.find?_eq_none.mp first top.val (List.mem_range.mpr top.isLt)
        exact (off (by simp [columnRole,top.isLt,atTop])).elim
      | some bottom =>
        have count : 2 ≤ ((List.range bottom).filter (fun z => columnRole core z == .empty)).length := by
          have off : (columnRole core 0 == .P) = false := Bool.eq_false_iff.mpr (fun h => groundRole (beq_iff_eq.mp h))
          simpa [supportedColumnD,first,off] using d
        obtain ⟨_,bottomC,least⟩ := firstCrystalRow first
        exact gapCore core top bottom coreA (noPin_below_top core top coreA ground atTop cap) atTop cap
          bottomC least (twoEmptyBelow core bottom count)
  · exact np_with_pillar_spatialMake col 1 (Or.inl rfl) (fun z h => present ⟨z,h⟩) (columnRule_pins col valid)

/-- Keep the normal crystal-foot batch records, except for the one restored early
above an added floating-bottom drop `β → 1`. -/
def GroundGapDrop (col : Fin H → Role) (extra : Option Nat) (d s : Nat) : Prop :=
  (CrystalFootDrop col d (s+1) ∧ ∀ β, extra = some β → d ≠ β+1) ∨
    (extra = some s ∧ d = 1)

/-- Optional extra source: the lowest cell of the risen block, with an occupied cell just above. -/
def GroundGapExtra (col : Fin H → Role) (extra : Option Nat) : Prop :=
  ∀ β, extra = some β → 1 < β ∧ columnRole col β = .N ∧
    columnRole col (β+1) ≠ .empty ∧ (∀ z, z < β → columnRole col z = .empty)

private theorem groundGap_regular_above_extra {col : Fin H → Role} {extra : Option Nat} {β d s : Nat}
    (spec : GroundGapExtra col extra) (ex : extra = some β) (record : CrystalFootDrop col d (s+1))
    (retained : ∀ b, extra = some b → d ≠ b+1) : β+1 < d := by
  obtain ⟨_,_,above,below⟩ := spec β ex
  have ordinary := record.2.2.2.1
  have room := record.2.1
  by_cases lower : d < β
  · rw [below d lower] at ordinary; contradiction
  by_cases same : d = β
  · subst d
    exact (above (record.2.2.2.2 (β+1) (by omega) (by omega))).elim
  exact Nat.lt_of_le_of_ne (by omega) (Ne.symm (retained β ex))

/-- All the D-gaps batch records have positive ordered bounds, and each earlier
source is separated from the next landing floor by at least one row. -/
theorem groundGapDrop_geometry {positive : 0 < H} (col : Fin H → Role) (extra : Option Nat)
    (valid : A (columnGrid positive col 0)) (empty0 : columnRole col 0 = .empty)
    (empty1 : columnRole col 1 = .empty) (spec : GroundGapExtra col extra) :
    (∀ d s, GroundGapDrop col extra d s → 0 < d ∧ d < s ∧ s+1 < H) ∧
    (∀ d s e t, GroundGapDrop col extra d s → GroundGapDrop col extra e t → s < t → s+1 < e) ∧
    (∀ d e s, GroundGapDrop col extra d s → GroundGapDrop col extra e s → d = e) ∧
    (∀ s, GroundGapDrop col extra 1 s ↔ extra = some s) := by
  have room (d s : Nat) (record : GroundGapDrop col extra d s) : 0 < d ∧ d < s ∧ s+1 < H := by
    rcases record with ⟨record,_⟩ | ⟨picked,rfl⟩
    · have ordinary := record.2.2.2.1
      have lo : 0 < d := by
        by_cases z : d = 0
        · rw [z,empty0] at ordinary; contradiction
        · omega
      have further : d < s := by have := record.2.1; omega
      exact ⟨lo,further,record.1⟩
    · have ⟨lo,_,next,_⟩ := spec s picked
      have fit : s+1 < H := by
        by_cases bound : s+1 < H
        · exact bound
        · simp [columnRole,bound] at next
      exact ⟨by omega,lo,fit⟩
  have apart (d s e t : Nat) (first : GroundGapDrop col extra d s) (second : GroundGapDrop col extra e t)
      (ordered : s < t) : s+1 < e := by
    rcases first with ⟨oldA,keepA⟩ | ⟨extraA,_⟩ <;> rcases second with ⟨oldB,keepB⟩ | ⟨extraB,_⟩
    · have sep := crystalFootDrop_separated col valid oldA oldB (by omega)
      omega
    · have toHigh := groundGap_regular_above_extra spec extraB oldA keepA
      have below := oldA.2.1
      omega
    · exact groundGap_regular_above_extra spec extraA oldB keepB
    · have eq := Option.some.inj (extraA.symm.trans extraB)
      omega
  refine ⟨room,apart,?_,?_⟩
  · intro d e s first second
    rcases first with ⟨oldA,keepA⟩ | ⟨extraA,a⟩ <;> rcases second with ⟨oldB,keepB⟩ | ⟨extraB,b⟩
    · exact crystalFootDrop_unique oldA oldB
    · have tooHigh := groundGap_regular_above_extra spec extraB oldA keepA
      have below := oldA.2.1
      omega
    · have tooHigh := groundGap_regular_above_extra spec extraA oldB keepB
      have below := oldB.2.1
      omega
    · omega
  · intro s
    constructor
    · rintro (⟨old,_⟩ | ⟨picked,_⟩)
      · have ordinary := old.2.2.2.1
        rw [empty1] at ordinary; contradiction
      · exact picked
    · exact fun picked => Or.inr ⟨picked,rfl⟩

/-- The bridge floor and the row immediately above a moving doublet lie outside
all other drop channels and moving sources. Together with the early anchor these
are the boundary rows used in the batch support certificate. -/
theorem groundGapDrop_boundary_rows {positive : 0 < H} (col : Fin H → Role) (extra : Option Nat)
    (valid : A (columnGrid positive col 0)) (empty0 : columnRole col 0 = .empty)
    (empty1 : columnRole col 1 = .empty) (spec : GroundGapExtra col extra)
    {d s : Nat} (record : GroundGapDrop col extra d s) :
    ∀ e t, GroundGapDrop col extra e t → (t < d-1 ∨ d-1 < e) ∧ (t < s+1 ∨ s+1 < e) := by
  obtain ⟨bounds,sep,uniq,_⟩ := groundGapDrop_geometry col extra valid empty0 empty1 spec
  have ⟨dPos,dLower,_⟩ := bounds d s record
  intro e t other
  rcases Nat.lt_trichotomy s t with earlier | same | later
  · have after := sep d s e t record other earlier
    exact ⟨Or.inr (by omega),Or.inr after⟩
  · subst t
    have eq := uniq d e s record other
    exact ⟨Or.inr (by omega),Or.inl (by omega)⟩
  · have before := sep e t d s other record later
    exact ⟨Or.inl (by omega),Or.inl (by omega)⟩

private def batchSource (R : Nat → Nat → Prop) (s : Nat) : Prop := ∃ d, R d s
private def batchTarget (R : Nat → Nat → Prop) (d : Nat) : Prop := ∃ s, R d s
private def batchChannel (R : Nat → Nat → Prop) (r : Nat) : Prop :=
  ∃ d s, R d s ∧ d ≤ r ∧ r < s

private noncomputable def gapBatchBridge (R : Nat → Nat → Prop) (z : Fin H) : Bool := by
  classical exact decide (batchChannel R (z.val+1))

private noncomputable def gapBatchSlots (R : Nat → Nat → Prop) (z : Fin H) : Bool := by
  classical exact decide (batchSource R (z.val+1))

private noncomputable def gapBatchMoving (R : Nat → Nat → Prop) (p : Site 4) : Bool := by
  classical exact decide ((p.q = 0 ∨ p.q = 1) ∧ batchSource R p.z)

private noncomputable def gapBatchLanding (R : Nat → Nat → Prop) (s : Nat) : Nat := by
  classical exact if h : batchSource R s then Classical.choose h else s

private theorem gapBatchBridge_iff (R : Nat → Nat → Prop) (z : Fin H) :
    gapBatchBridge R z = true ↔ batchChannel R (z.val+1) := by
  classical simp [gapBatchBridge]

private theorem gapBatchSlots_iff (R : Nat → Nat → Prop) (z : Fin H) :
    gapBatchSlots R z = true ↔ batchSource R (z.val+1) := by
  classical simp [gapBatchSlots]

private theorem gapBatchMoving_iff (R : Nat → Nat → Prop) (p : Site 4) :
    gapBatchMoving R p = true ↔ (p.q = 0 ∨ p.q = 1) ∧ batchSource R p.z := by
  classical simp [gapBatchMoving]

private structure GapBatchGeometry (R : Nat → Nat → Prop) (H : Nat) : Prop where
  bounds : ∀ d s, R d s → 0 < d ∧ d < s ∧ s+1 < H
  separated : ∀ d s e t, R d s → R e t → s < t → s+1 < e
  unique : ∀ d e s, R d s → R e s → d = e
  boundary : ∀ {d s}, R d s → ∀ e t, R e t →
    (t < d-1 ∨ d-1 < e) ∧ (t < s+1 ∨ s+1 < e)

private theorem GapBatchGeometry.outside {R : Nat → Nat → Prop} {H r : Nat}
    (geom : GapBatchGeometry R H) (outside : ∀ e t, R e t → t < r ∨ r < e) :
    ¬ batchSource R r ∧ ¬ batchChannel R r := by
  refine ⟨?_,?_⟩
  · rintro ⟨e,record⟩
    have bound := (geom.bounds e r record).2.1
    rcases outside e r record with h | h <;> omega
  · rintro ⟨e,t,record,lo,hi⟩
    rcases outside e t record with h | h <;> omega

private theorem GapBatchGeometry.interval {R : Nat → Nat → Prop} {H : Nat}
    (geom : GapBatchGeometry R H) {d s e t r : Nat} (a : R d s) (b : R e t)
    (ar : d ≤ r ∧ r ≤ s) (br : e ≤ r ∧ r ≤ t) : d = e ∧ s = t := by
  rcases Nat.lt_trichotomy s t with order | eq | order
  · have h := geom.separated d s e t a b order; omega
  · exact ⟨geom.unique d e s a (eq.symm ▸ b),eq⟩
  · have h := geom.separated e t d s b a order; omega

private theorem GapBatchGeometry.landing {R : Nat → Nat → Prop} {H : Nat}
    (geom : GapBatchGeometry R H) {d s : Nat} (record : R d s) : gapBatchLanding R s = d := by
  classical
  unfold gapBatchLanding
  split
  · next t => exact geom.unique _ _ _ (Classical.choose_spec t) record
  · next t => exact (t ⟨d,record⟩).elim

private theorem GapBatchGeometry.landing_le {R : Nat → Nat → Prop} {H : Nat}
    (geom : GapBatchGeometry R H) (s : Nat) : gapBatchLanding R s ≤ s := by
  classical
  unfold gapBatchLanding
  split
  · next t => exact Nat.le_of_lt (geom.bounds _ _ (Classical.choose_spec t)).2.1
  · exact Nat.le_refl _

private noncomputable def gapBatchMain (R : Nat → Nat → Prop) (target : Fin H → Role) (r : Nat) : Role := by
  classical exact if batchSource R r then .N else if batchTarget R r then .empty else columnRole target r

private structure GapBatchProfile (R : Nat → Nat → Prop) (ready target : Fin H → Role) : Prop where
  geometry : GapBatchGeometry R H
  emptyReady : columnRole ready 0 = .empty
  emptyTarget : columnRole target 0 = .empty
  topReady : columnRole ready (H-1) = .empty
  pinFree : ∀ r, columnRole target r ≠ .P
  corridor : ∀ d s, R d s → columnRole target d = .N ∧
    (∀ r, d < r → r ≤ s → columnRole target r = .empty)
  restart : ∀ d s, R d s → columnRole target (s+1) ≠ .empty
  shifted : ∀ r, 0 < r → r < H → columnRole ready (r-1) = gapBatchMain R target r

private noncomputable def gapBatchPrepared (positive : 0 < H) (R : Nat → Nat → Prop) (ready : Fin H → Role) :
    Skeleton ⟨4,H,by decide,positive⟩ :=
  batchPinPrepared positive ready (gapBatchBridge R) (gapBatchSlots R) (fun _ => false)

private theorem gapBatch_noSource_inChannel {R : Nat → Nat → Prop} {H r : Nat}
    (geom : GapBatchGeometry R H) (channel : batchChannel R r) : ¬ batchSource R r := by
  obtain ⟨d,s,ds,lo,hi⟩ := channel
  rintro ⟨e,er⟩
  have room := (geom.bounds _ _ er).2.1
  have same := (geom.interval ds er ⟨lo,by omega⟩ ⟨by omega,Nat.le_refl _⟩).2
  omega

private theorem gapBatchMain_empty {R : Nat → Nat → Prop} {ready target : Fin H → Role}
    (spec : GapBatchProfile R ready target) {r : Nat} (channel : batchChannel R r) :
    gapBatchMain R target r = .empty := by
  classical
  have off := gapBatch_noSource_inChannel spec.geometry channel
  obtain ⟨d,s,record,lo,hi⟩ := channel
  by_cases same : d = r
  · subst r
    simp [gapBatchMain,off,show batchTarget R d from ⟨s,record⟩]
  · have empty := (spec.corridor d s record).2 r (by omega) (by omega)
    by_cases h : batchTarget R r <;> simp [gapBatchMain,off,h,empty]

private theorem gapBatch_mask {R : Nat → Nat → Prop} {ready target : Fin H → Role}
    (spec : GapBatchProfile R ready target) : BatchCrystalMask ready (gapBatchBridge R) (fun _ => false) := by
  refine ⟨?_,?_,by simp,by simp⟩
  · intro z cap crystal
    have same := spec.topReady
    rw [← cap] at same
    simp [columnRole,z.isLt,crystal] at same
  · intro z marked crystal
    obtain ⟨d,s,record,lo,hi⟩ := (gapBatchBridge_iff R z).mp marked
    have bound := (spec.geometry.bounds d s record).2.2
    have read := spec.shifted (z.val+1) (by omega) (by omega)
    rw [Nat.add_sub_cancel, gapBatchMain_empty spec ⟨d,s,record,lo,hi⟩] at read
    simp [columnRole,z.isLt,crystal] at read

private noncomputable def gapBatch_schedule {positive : 0 < H} {R : Nat → Nat → Prop}
    {ready target : Fin H → Role} (spec : GapBatchProfile R ready target) :
    BatchLandingSchedule (Grid.raw .empty (gapBatchPrepared positive R ready)) H := by
  classical
  let raw := Grid.raw Role.empty (gapBatchPrepared positive R ready)
  let geom := spec.geometry
  let keep := (occupied raw H).filter fun p => !gapBatchMoving R p
  have fixed {r : Nat} {q : Fin 4} (off : ¬ batchSource R r) : gapBatchMoving R ⟨r,q⟩ = false :=
    Bool.eq_false_iff.mpr (fun h => off ((gapBatchMoving_iff R _).mp h).2)
  have sideFixed (r : Nat) (q : Fin 4) (off : q ≠ 0 ∧ q ≠ 1) : gapBatchMoving R ⟨r,q⟩ = false :=
    Bool.eq_false_iff.mpr (fun h => ((gapBatchMoving_iff R _).mp h).1.elim off.1 off.2)
  have moving (r : Nat) (q : Fin 4) (side : q = 0 ∨ q = 1) (on : batchSource R r) :
      gapBatchMoving R ⟨r,q⟩ = true := (gapBatchMoving_iff R _).mpr ⟨side,on⟩
  have mem (r : Nat) (q : Fin 4) : (⟨r,q⟩ : Site 4) ∈ keep ↔
      r < H ∧ raw ⟨r,q⟩ ≠ .empty ∧ gapBatchMoving R ⟨r,q⟩ = false := by
    simp [keep,occupied_iff,and_assoc]
  have noSource0 : ¬ batchSource R 0 := by
    rintro ⟨d,baseRecord⟩; have h := geom.bounds d 0 baseRecord; omega
  have preEmpty : ready ⟨0,positive⟩ = .empty := by simpa [columnRole,positive] using spec.emptyReady
  have ground (q : Fin 4) : raw ⟨0,q⟩ = if q = 0 then .empty else .P := by
    by_cases h : q = 0 <;> simp [raw,Grid.raw,gapBatchPrepared,batchPinPrepared,positive,preEmpty,h]
  have main (r : Nat) (pos : 0 < r) (fit : r < H) : raw ⟨r,0⟩ = gapBatchMain R target r := by
    cases r with
    | zero => omega
    | succ r =>
      have read := spec.shifted (r+1) pos fit
      rw [Nat.add_sub_cancel] at read
      simpa [raw,Grid.raw,gapBatchPrepared,batchPinPrepared,fit] using (by
        simpa [columnRole,show r < H by omega] using read : ready ⟨r,by omega⟩ = gapBatchMain R target (r+1))
  have bridge (r : Nat) (pos : 0 < r) (fit : r < H) :
      raw ⟨r,1⟩ = if batchChannel R r then .empty else .N := by
    cases r with
    | zero => omega
    | succ r =>
      have ch := gapBatchBridge_iff R (⟨r,by omega⟩ : Fin H)
      by_cases marked : batchChannel R (r+1)
      · have flag := ch.mpr marked
        simp [raw,Grid.raw,gapBatchPrepared,batchPinPrepared,fit,flag,marked]
      · have flag := Bool.eq_false_iff.mpr (fun h => marked (ch.mp h))
        simp [raw,Grid.raw,gapBatchPrepared,batchPinPrepared,fit,flag,marked]
  have aid (r : Nat) (pos : 0 < r) (fit : r < H) :
      raw ⟨r,3⟩ = if batchSource R r then .P else .N := by
    cases r with
    | zero => omega
    | succ r =>
      have ch := gapBatchSlots_iff R (⟨r,by omega⟩ : Fin H)
      by_cases marked : batchSource R (r+1)
      · have flag := ch.mpr marked
        simp [raw,Grid.raw,gapBatchPrepared,batchPinPrepared,fit,flag,marked]
      · have flag := Bool.eq_false_iff.mpr (fun h => marked (ch.mp h))
        simp [raw,Grid.raw,gapBatchPrepared,batchPinPrepared,fit,flag,marked]
  have far (r : Nat) (pos : 0 < r) (fit : r < H) : raw ⟨r,2⟩ = .empty := by
    cases r with
    | zero => omega
    | succ r => simp [raw,Grid.raw,gapBatchPrepared,batchPinPrepared,fit]
  have target_inChannel {r : Nat} (t : batchTarget R r) : batchChannel R r := by
    obtain ⟨s,h⟩ := t; exact ⟨r,s,h,Nat.le_refl _,(geom.bounds _ _ h).2.1⟩
  have base3 (r : Nat) (fit : r < H) : (⟨r,3⟩ : Site 4) ∈ keep := by
    refine (mem r 3).mpr ⟨fit,?_,sideFixed r 3 (by decide)⟩
    by_cases h : r = 0
    · subst r; simp [ground]
    · rw [aid r (by omega) fit]; split <;> decide
  have lower {r : Nat} {q : Fin 4} (there : (⟨r+1,q⟩ : Site 4) ∈ keep)
      (path : Reaches keep (supportWalk raw) (supportSeed raw true) ⟨r,q⟩) :
      Reaches keep (supportWalk raw) (supportSeed raw true) ⟨r+1,q⟩ :=
    .step there (by simp [supportWalk,lowerStep]) path
  have helperPath (r : Nat) (fit : r < H) : Reaches keep (supportWalk raw) (supportSeed raw true) ⟨r,3⟩ := by
    induction r with
    | zero => exact .seed (base3 0 fit) (by simp [supportSeed])
    | succ r ih => exact lower (base3 _ fit) (ih (by omega))
  have notPin0 (r : Nat) (fit : r < H) : raw ⟨r,0⟩ ≠ .P := by
    by_cases lo : 0 < r
    · rw [main r lo fit]
      unfold gapBatchMain
      split
      · decide
      · split
        · decide
        · exact spec.pinFree r
    · have eq : r = 0 := by omega
      simp [eq,ground]
  have mainPath (r : Nat) (inside : (⟨r,0⟩ : Site 4) ∈ keep) :
      Reaches keep (supportWalk raw) (supportSeed raw true) ⟨r,0⟩ := by
    obtain ⟨fit,live,stays⟩ := (mem _ _).mp inside
    by_cases pos : 0 < r
    · have noSource : ¬ batchSource R r := fun h => by
        have move := moving r 0 (Or.inl rfl) h
        rw [stays] at move; contradiction
      have ordinary : raw ⟨r,3⟩ = .N := by simp [aid r pos fit,noSource]
      exact .step inside (Bool.or_eq_true_iff.mpr (Or.inl (by
        simp [connected,ordinary,live,notPin0 r fit,ringAdjacent]))) (helperPath _ fit)
    · have eq : r = 0 := by omega
      exact .seed inside (by simp [supportSeed,eq])
  have allPath (r : Nat) (q : Fin 4) (inside : (⟨r,q⟩ : Site 4) ∈ keep) :
      Reaches keep (supportWalk raw) (supportSeed raw true) ⟨r,q⟩ := by
    induction r with
    | zero => exact .seed inside (by simp [supportSeed])
    | succ r ih =>
      obtain ⟨fit,live,_⟩ := (mem _ _).mp inside
      rcases fin4_cases q with rfl | rfl | rfl | rfl
      · exact mainPath _ inside
      · have lo : r < H := by omega
        by_cases zero : r = 0
        · subst r
          exact lower inside (ih ((mem 0 1).mpr ⟨positive,by simp [ground],fixed noSource0⟩))
        · by_cases blocked : batchChannel R r ∨ batchSource R r
          · obtain ⟨d,record⟩ : ∃ d, R d r := by
              rcases blocked with ⟨d,s,ds,lr,rs⟩ | already
              · by_cases still : r+1 < s
                · have next : batchChannel R (r+1) := ⟨d,s,ds,by omega,still⟩
                  exact (live (by simp [bridge _ (by omega) fit,next])).elim
                · have eq : s = r+1 := by omega
                  have stays := ((mem _ _).mp inside).2.2
                  have mark := moving (r+1) 1 (Or.inr rfl) ⟨d,eq ▸ ds⟩
                  rw [stays] at mark; contradiction
              · exact already
            have outside := geom.outside (fun e t h => (geom.boundary record e t h).2)
            have noLanding : ¬ batchTarget R (r+1) := fun h => outside.2 (target_inChannel h)
            have atMain : raw ⟨r+1,0⟩ = columnRole target (r+1) := by
              simp [main _ (by omega) fit,gapBatchMain,outside.1,noLanding]
            have atB : raw ⟨r+1,1⟩ = .N := by simp [bridge _ (by omega) fit,outside.2]
            have mainLive : raw ⟨r+1,0⟩ ≠ .empty := by rw [atMain]; exact spec.restart _ _ record
            have mainSite : (⟨r+1,0⟩ : Site 4) ∈ keep := (mem _ _).mpr ⟨fit,mainLive,fixed outside.1⟩
            exact .step inside (Bool.or_eq_true_iff.mpr (Or.inl (by
              simp [connected,atB,mainLive,notPin0 _ fit,ringAdjacent]))) (mainPath _ mainSite)
          · have off : ¬ batchChannel R r := fun h => blocked (Or.inl h)
            have stays : raw ⟨r,1⟩ = .N := by simp [bridge r (by omega) lo,off]
            exact lower inside (ih ((mem _ _).mpr ⟨lo,by simp [stays],fixed (fun h => blocked (Or.inr h))⟩))
      · exact (live (far _ (by omega) fit)).elim
      · exact helperPath _ fit
  have support : SupportClosed raw H keep := by
    refine ⟨fun p h => (List.mem_filter.mp h).1,fun ⟨r,q⟩ h => allPath r q h,?_⟩
    rintro ⟨r,q⟩ inside pin pos
    change 0 < r at pos
    have fit := ((mem _ _).mp inside).1
    change raw ⟨r,q⟩ = .P at pin
    rcases fin4_cases q with rfl | rfl | rfl | rfl
    · exact (notPin0 r fit pin).elim
    · rw [bridge r pos fit] at pin; split at pin <;> contradiction
    · rw [far r pos fit] at pin; contradiction
    · exact base3 (r-1) (by omega)
  have source {d s : Nat} (h : R d s) :
      raw ⟨s,0⟩ = .N ∧ raw ⟨s,1⟩ = .N ∧ raw ⟨s,2⟩ = .empty ∧ raw ⟨s,3⟩ = .P := by
    obtain ⟨lo,ds,sh⟩ := geom.bounds _ _ h
    have on : batchSource R s := ⟨d,h⟩
    have off : ¬ batchChannel R s := fun ch => gapBatch_noSource_inChannel geom ch on
    simp [main s (by omega) (by omega),bridge s (by omega) (by omega),far s (by omega) (by omega),
      aid s (by omega) (by omega),gapBatchMain,on,off]
  have emptyIn {d s r : Nat} (h : R d s) (lo : d ≤ r) (hi : r < s)
      (q : Fin 4) (pair : q = 0 ∨ q = 1) : raw ⟨r,q⟩ = .empty := by
    have hPos := geom.bounds _ _ h
    have channel : batchChannel R r := ⟨d,s,h,lo,hi⟩
    rcases pair with rfl | rfl
    · rw [main r (by omega) (by omega)]; exact gapBatchMain_empty spec channel
    · simp [bridge r (by omega) (by omega),channel]
  refine ⟨gapBatchMoving R,gapBatchLanding R,support,?_,?_,?_,?_⟩
  · intro p _ moves
    rcases p with ⟨s,q⟩
    obtain ⟨pair,d,h⟩ := (gapBatchMoving_iff R _).mp moves
    change R d s at h
    obtain ⟨lo,ds,_⟩ := geom.bounds _ _ h
    refine ⟨?_,by change 0 < s; omega,emptyIn h (by omega : d ≤ s-1) (by omega : s-1 < s) q pair⟩
    rcases pair with rfl | rfl
    · exact (source h).1
    · exact (source h).2.1
  · rintro ⟨s,q⟩ ⟨t,k⟩ moves contact
    change connected raw ⟨s,q⟩ ⟨t,k⟩ = true at contact
    obtain ⟨pair,d,h⟩ := (gapBatchMoving_iff R _).mp moves
    change R d s at h
    have roles := source h
    have ordinary : raw ⟨s,q⟩ = .N := by rcases pair with rfl | rfl; exact roles.1; exact roles.2.1
    have both := contact
    simp [connected,ordinary,Bool.and_eq_true] at both
    have same : s = t := both.1.2
    subst t
    apply moving s k _ ⟨d,h⟩
    rcases fin4_cases k with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · simp [connected,roles.2.2.1] at contact
    · simp [connected,roles.2.2.2] at contact
  · intro p _ moves b live same below
    obtain ⟨pair,d,record⟩ := (gapBatchMoving_iff R _).mp moves
    have before : b.z < d := by
      by_cases hi : b.z < d
      · exact hi
      · have bPair : b.q = 0 ∨ b.q = 1 := same.symm ▸ pair
        have empty := emptyIn record (Nat.le_of_not_lt hi) below b.q bPair
        exact (((occupied_iff raw H _).mp live).2 empty).elim
    rw [geom.landing record]
    split
    · exact Nat.lt_of_le_of_lt (geom.landing_le b.z) before
    · exact before
  · intro p _ moves _
    rcases p with ⟨s,q⟩
    obtain ⟨pair,d,h⟩ := (gapBatchMoving_iff R _).mp moves
    change R d s at h
    have ⟨lo,ds,fit⟩ := geom.bounds _ _ h
    have roles := source h
    let u : Site 4 := ⟨s,1⟩
    have uMember : u ∈ occupied raw H := (occupied_iff _ _ _).mpr ⟨by dsimp [u]; omega,by simp [u,roles.2.1]⟩
    refine ⟨u,uMember,moving _ _ (Or.inr rfl) ⟨d,h⟩,rfl,?_,?_⟩
    · rcases pair with rfl | rfl
      · right
        change connected raw ⟨s,1⟩ ⟨s,0⟩ = true
        simp [connected,roles.1,roles.2.1,ringAdjacent]
      · exact Or.inl rfl
    have outside := geom.outside (fun e t h' => (geom.boundary h e t h').1)
    have live : raw ⟨d-1,1⟩ ≠ .empty := by
      by_cases g : d = 1
      · simp [g,ground]
      · simp [bridge (d-1) (by omega) (by omega),outside.2]
    refine ⟨⟨d-1,1⟩,(occupied_iff _ _ _).mpr ⟨by change d-1 < H; omega,live⟩,fixed outside.1,rfl,
      by change d-1 < s; omega,?_⟩
    change d-1+1 = gapBatchLanding R s
    rw [geom.landing h]; omega

/-- Run one pin on a certified pin-free profile with disjoint moving doublets,
then remove the two trigger columns and replace the slot column. -/
private theorem gapBatch_make {positive : 0 < H} {R : Nat → Nat → Prop} {ready target : Fin H → Role}
    (spec : GapBatchProfile R ready target) (made : SpatialMake (withPillar positive ready 3)) :
    SpatialMake (withPillar positive target 1) := by
  classical
  let prepared := gapBatchPrepared positive R ready
  let raw := Grid.raw Role.empty prepared
  let out := spatialF prepared
  let result := Grid.raw Role.empty out
  let schedule := gapBatch_schedule spec (positive := positive)
  let plan := landingPlanForSettlement prepared schedule
  let geom := spec.geometry
  have preEmpty : ready ⟨0,positive⟩ = .empty := by simpa [columnRole,positive] using spec.emptyReady
  have q0ground : raw ⟨0,0⟩ = .empty := by
    simp [raw,prepared,Grid.raw,gapBatchPrepared,batchPinPrepared,positive,preEmpty]
  have main (r : Nat) (pos : 0 < r) (fit : r < H) : raw ⟨r,0⟩ = gapBatchMain R target r := by
    cases r with
    | zero => omega
    | succ r =>
      have read := spec.shifted (r+1) pos fit
      rw [Nat.add_sub_cancel] at read
      simpa [raw,prepared,Grid.raw,gapBatchPrepared,batchPinPrepared,fit] using (by
        simpa [columnRole,show r < H by omega] using read : ready ⟨r,by omega⟩ = gapBatchMain R target (r+1))
  have reading (z : Fin H) (q : Fin 4) : result ⟨z.val,q⟩ = out z q := by simp [result,Grid.raw,z.isLt]
  have still {r : Nat} {q : Fin 4} (off : gapBatchMoving R ⟨r,q⟩ = false) :
      schedule.destination ⟨r,q⟩ = ⟨r,q⟩ := by
    change (⟨if gapBatchMoving R ⟨r,q⟩ then gapBatchLanding R r else r,q⟩ : Site 4) = ⟨r,q⟩
    simp [off]
  have drop {d s : Nat} (h : R d s) : schedule.destination ⟨s,0⟩ = ⟨d,0⟩ := by
    have active := (gapBatchMoving_iff R ⟨s,0⟩).mpr ⟨Or.inl rfl,d,h⟩
    change (⟨if gapBatchMoving R ⟨s,0⟩ then gapBatchLanding R s else s,0⟩ : Site 4) = ⟨d,0⟩
    simp [active,geom.landing h]
  have leave {s : Nat} (h : batchSource R s) : columnRole target s = .empty := by
    obtain ⟨d,record⟩ := h
    exact (spec.corridor _ _ record).2 s (geom.bounds _ _ record).2.1 (Nat.le_refl _)
  have inactive {r : Nat} (h : ¬ batchSource R r) : gapBatchMoving R ⟨r,0⟩ = false :=
    Bool.eq_false_iff.mpr (fun active => h ((gapBatchMoving_iff R _).mp active).2)
  have outMain (z : Fin H) : out z 0 = target z := by
    have readCol : columnRole target z.val = target z := by simp [columnRole,z.isLt]
    by_cases vacancy : target z = .empty
    · by_cases empty : out z 0 = .empty
      · exact empty.trans vacancy.symm
      · have live : (⟨z.val,0⟩ : Site 4) ∈ occupied result H := (occupied_iff _ _ _).mpr
          ⟨z.isLt,by simpa [reading] using empty⟩
        obtain ⟨p,hp,lands⟩ := plan.back _ live
        rcases p with ⟨r,q⟩
        have side : q = 0 := congrArg Site.q lands
        subst q
        cases moved : gapBatchMoving R ⟨r,0⟩
        · have eq : r = z.val := congrArg Site.z ((still moved).symm.trans lands)
          subst r
          have absent : ¬ batchSource R z.val := fun h => by
            have mark := (gapBatchMoving_iff R ⟨z.val,0⟩).mpr ⟨Or.inl rfl,h⟩
            rw [moved] at mark; contradiction
          have vacant : raw ⟨z.val,0⟩ = .empty := by
            by_cases pos : 0 < z.val
            · rw [main _ pos z.isLt]
              by_cases arrival : batchTarget R z.val <;> simp [gapBatchMain,absent,arrival,readCol,vacancy]
            · have zero : z.val = 0 := by omega
              rw [zero,q0ground]
          exact (((occupied_iff raw H _).mp hp).2 vacant).elim
        · obtain ⟨_,d,record⟩ := (gapBatchMoving_iff R _).mp moved
          have same : d = z.val := congrArg Site.z ((drop record).symm.trans lands)
          have ordinary := (spec.corridor _ _ record).1
          rw [same,readCol,vacancy] at ordinary; contradiction
    · have pos : 0 < z.val := by
        by_cases atZero : z.val = 0
        · exact (vacancy (readCol.symm.trans (atZero.symm ▸ spec.emptyTarget))).elim
        · omega
      by_cases arrival : batchTarget R z.val
      · obtain ⟨s,record⟩ := arrival
        have ⟨_,lo,h⟩ := geom.bounds _ _ record
        have source : raw ⟨s,0⟩ = .N := by
          rw [main _ (by omega) (by omega)]
          simp [gapBatchMain,show batchSource R s from ⟨_,record⟩]
        have live : (⟨s,0⟩ : Site 4) ∈ occupied raw H := (occupied_iff _ _ _).mpr
          ⟨by change s < H; omega,by simp [source]⟩
        have reads := plan.forward _ live
        change result (schedule.destination ⟨s,0⟩) = raw ⟨s,0⟩ at reads
        rw [drop record,reading,source] at reads
        exact reads.trans ((readCol.symm.trans (spec.corridor _ _ record).1).symm)
      · have off : ¬ batchSource R z.val := fun h => vacancy (readCol.symm.trans (leave h))
        have same : raw ⟨z.val,0⟩ = target z := by
          rw [main _ pos z.isLt]
          simp [gapBatchMain,off,arrival,readCol]
        have live : (⟨z.val,0⟩ : Site 4) ∈ occupied raw H := (occupied_iff _ _ _).mpr
          ⟨z.isLt,by rwa [same]⟩
        have reads := plan.forward _ live
        change result (schedule.destination ⟨z.val,0⟩) = raw ⟨z.val,0⟩ at reads
        rwa [still (inactive off),reading,same] at reads
  have slotSupport (z : Fin H) (above : 0 < z.val) (present : out z 0 ≠ .empty)
      (_ : out z 0 ≠ .P) (pin : out z 3 = .P) :
      out ⟨z.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ 0 ≠ .empty := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z.val ≠ 0)
    have fit : r+1 < H := by have := z.isLt; omega
    let atR : Fin H := ⟨r,by omega⟩
    have raw3 : raw ⟨z.val,3⟩ = if gapBatchSlots R atR then .P else .N := by
      simp [raw,prepared,Grid.raw,gapBatchPrepared,batchPinPrepared,hr,fit,atR]
    have live : (⟨z.val,3⟩ : Site 4) ∈ occupied raw H := (occupied_iff _ _ _).mpr
      ⟨z.isLt,by rw [raw3]; split <;> decide⟩
    have stays : gapBatchMoving R ⟨z.val,3⟩ = false := Bool.eq_false_iff.mpr (fun h => by
      rcases ((gapBatchMoving_iff R _).mp h).1 with same | same <;> contradiction)
    have reads := plan.forward _ live
    change result (schedule.destination ⟨z.val,3⟩) = raw ⟨z.val,3⟩ at reads
    rw [still stays,reading,pin,raw3] at reads
    have active : gapBatchSlots R atR = true := by
      cases q : gapBatchSlots R atR
      · simp [q] at reads
      · rfl
    have event : batchSource R z.val := hr.symm ▸ (gapBatchSlots_iff R atR).mp active
    exact (present ((outMain z).trans (by simpa [columnRole,z.isLt] using leave event))).elim
  have resultMade := batch_pin_drop_spatialMake _ _ _ _ (gapBatch_mask spec) made out plan slotSupport
  have cols : (fun z : Fin H => out z 0) = target := funext outMain
  rwa [cols] at resultMade

private def footBatch (col : Fin H → Role) (d s : Nat) : Prop := CrystalFootDrop col d (s+1)

private theorem footBatch_target (col : Fin H → Role) (d : Nat) :
    batchTarget (footBatch col) d ↔ ∃ t, CrystalFootDrop col d t := by
  constructor
  · rintro ⟨s,h⟩; exact ⟨s+1,h⟩
  · rintro ⟨t,h⟩
    have room := h.2.1
    exact ⟨t-1,show CrystalFootDrop col d (t-1+1) by rwa [show t-1+1 = t by omega]⟩

private theorem footBatch_norm_read (col : Fin H → Role) (r : Nat) (fit : r < H) :
    columnRole (normalizeCrystalFeet col) r = gapBatchMain (footBatch col) col r := by
  classical
  have src : batchSource (footBatch col) r ↔ ∃ d, CrystalFootDrop col d (r+1) := Iff.rfl
  by_cases a : batchSource (footBatch col) r <;> by_cases b : batchTarget (footBatch col) r <;>
    simp [columnRole,fit,normalizeCrystalFeet,gapBatchMain,a,b,← src,← footBatch_target col r]

private def gapTargetColumn (col : Fin H → Role) (extra : Option Nat) : Fin H → Role :=
  match extra with
  | none => col
  | some β => dropColumn col β 1

private theorem gapTargetColumn_read (col : Fin H → Role) (β r : Nat) (fit : r < H) :
    columnRole (gapTargetColumn col (some β)) r =
      if r = 1 then .N else if r = β then .empty else columnRole col r := by
  simp [columnRole,fit,gapTargetColumn,dropColumn]

private theorem groundGapBatch_make {positive : 0 < H} (col : Fin H → Role) (top : Fin H)
    (valid : A (columnGrid positive col 0)) (pins : ∀ z, col z ≠ .P)
    (empty0 : columnRole col 0 = .empty) (empty1 : columnRole col 1 = .empty)
    (topC : col top = .C) (cap : ∀ z : Fin H, top.val < z.val → col z = .empty)
    (extra : Option Nat) (exSpec : GroundGapExtra col extra) :
    SpatialMake (withPillar positive (gapTargetColumn col extra) 1) := by
  classical
  let R := GroundGapDrop col extra
  let target := gapTargetColumn col extra
  let v := normalizeCrystalFeet col
  let low := lowerSupportedColumn v
  have ⟨emptyLow,made1,made3⟩ := groundGapLowered_spatialMake col top valid pins empty0 empty1 topC cap
  change columnRole low 0 = .empty at emptyLow
  have topLow : columnRole low (H-1) = .empty := by
    change columnRole (lowerSupportedColumn v) (H-1) = .empty
    rw [columnRole_lowerSupportedColumn,show H-1+1 = H by omega]
    simp [columnRole]
  have ⟨bounds,separate,unique,_⟩ := groundGapDrop_geometry col extra valid empty0 empty1 exSpec
  let geom : GapBatchGeometry R H :=
    ⟨bounds,separate,unique,groundGapDrop_boundary_rows col extra valid empty0 empty1 exSpec⟩
  have oldNoP (r : Nat) : columnRole col r ≠ .P := by
    by_cases fit : r < H <;> simp [columnRole,fit,pins]
  have farTarget (r : Nat) (apart : ∀ β, extra = some β → β < r ∧ 1 < r) :
      columnRole target r = columnRole col r := by
    cases mode : extra with
    | none => simp [target,mode,gapTargetColumn]
    | some β =>
      have ⟨a,b⟩ := apart β mode
      by_cases fit : r < H
      · simp [target,mode,gapTargetColumn_read col β r fit,show r ≠ β by omega,show r ≠ 1 by omega]
      · simp [columnRole,fit]
  have emptyTarget : columnRole target 0 = .empty := by
    cases mode : extra with
    | none => simpa [target,mode,gapTargetColumn] using empty0
    | some β =>
      have e := (exSpec β mode).1
      simp [target,mode,gapTargetColumn_read col β 0 positive,show 0 ≠ β by omega,empty0]
  have pinFree (r : Nat) : columnRole target r ≠ .P := by
    by_cases fit : r < H
    · cases mode : extra with
      | none => simpa [target,mode,gapTargetColumn] using oldNoP r
      | some β =>
        rw [show target = gapTargetColumn col (some β) by simp [target,mode],gapTargetColumn_read _ _ _ fit]
        split
        · decide
        · split
          · decide
          · exact oldNoP r
    · simp [columnRole,fit]
  have corridor (d s : Nat) (h : R d s) : columnRole target d = .N ∧
      (∀ r, d < r → r ≤ s → columnRole target r = .empty) := by
    have bd := geom.bounds _ _ h
    rcases h with ⟨record,keep⟩ | ⟨mode,rfl⟩
    · have still (r : Nat) (lower : d ≤ r) : columnRole target r = columnRole col r := by
        apply farTarget
        intro β picked
        have high := groundGap_regular_above_extra exSpec picked record keep
        omega
      refine ⟨(still d (Nat.le_refl _)).trans record.2.2.2.1,?_⟩
      intro r lo hi
      exact (still r (by omega)).trans (record.2.2.2.2 r lo (by omega))
    · have lo := (exSpec s mode).1
      have one : 1 < H := by omega
      refine ⟨by simp [target,mode,gapTargetColumn_read col s 1 one],?_⟩
      intro r low high
      have fit : r < H := by omega
      rw [show target = gapTargetColumn col (some s) by simp [target,mode],gapTargetColumn_read col s r fit]
      by_cases hit : r = s
      · simp [hit,show s ≠ 1 by omega]
      · simp [show r ≠ 1 by omega,hit,(exSpec s mode).2.2.2 r (by omega)]
  have restart (d s : Nat) (h : R d s) : columnRole target (s+1) ≠ .empty := by
    rcases h with ⟨record,keep⟩ | ⟨mode,rfl⟩
    · have atEnd : columnRole target (s+1) = .C := by
        rw [farTarget _ (by
          intro β picked
          have h := groundGap_regular_above_extra exSpec picked record keep
          have room := record.2.1
          omega)]
        exact record.2.2.1
      simp [atEnd]
    · have after := (exSpec s mode).2.2.1
      rwa [farTarget _ (by
        intro β picked
        have eq := Option.some.inj (mode.symm.trans picked)
        have d := (exSpec s mode).1
        omega)]
  have assemble (ready : Fin H → Role) (rm : SpatialMake (withPillar positive ready 3))
      (zero : columnRole ready 0 = .empty) (last : columnRole ready (H-1) = .empty)
      (shifted : ∀ r, 0 < r → r < H → columnRole ready (r-1) = gapBatchMain R target r) :
      SpatialMake (withPillar positive target 1) :=
    gapBatch_make ⟨geom,zero,emptyTarget,last,pinFree,corridor,restart,shifted⟩ rm
  cases picked : extra with
  | none =>
    rw [← show target = gapTargetColumn col none by simp [target,picked]]
    apply assemble low made3 emptyLow topLow
    intro r pos fit
    have h : R = footBatch col := by
      funext d s
      apply propext
      simp [R,GroundGapDrop,picked,footBatch]
    change columnRole (lowerSupportedColumn v) (r-1) = _
    rw [columnRole_lowerSupportedColumn,show r-1+1 = r by omega,h]
    simpa [target,picked,gapTargetColumn,v] using footBatch_norm_read col r fit
  | some β =>
    obtain ⟨βhigh,βrole,aboveβ,underβ⟩ := exSpec β picked
    obtain ⟨ready,readyMade,zero,atβ,_,early⟩ := groundGap_early_anchor col β valid pins βhigh βrole aboveβ made1
    change columnRole ready 0 = columnRole low 0 at zero
    have zero' := zero.trans emptyLow
    have βfit : β+1 < H := by
      by_cases inside : β+1 < H
      · exact inside
      · simp [columnRole,inside] at aboveβ
    have last : columnRole ready (H-1) = .empty := by
      rcases early with ⟨_,eq⟩ | ⟨r,record,eq⟩
      · rwa [eq]
      · have rFit := record.1
        have inside : H-1 < H := by omega
        have sNe : H-1 ≠ r-2 := by omega
        have βNe : H-1 ≠ β := by omega
        rw [eq]
        simpa [columnRole,inside,dropColumn,sNe,βNe] using topLow
    rw [← show target = gapTargetColumn col (some β) by simp [target,picked]]
    apply assemble ready readyMade zero' last
    intro r pos fit
    have rβ : ¬ r = β → r ≠ 1 → columnRole target r = columnRole col r := by
      intro off notOne
      simp [target,picked,gapTargetColumn_read _ _ _ fit,off,notOne]
    have fromOld {a s : Nat} (baseRecord : CrystalFootDrop col a (s+1)) (notEarly : a ≠ β+1) : R a s := by
      exact Or.inl ⟨baseRecord,fun k h => Option.some.inj (picked.symm.trans h) ▸ notEarly⟩
    have isβ : R 1 β := Or.inr ⟨picked,rfl⟩
    by_cases hitβ : r = β
    · subst r; simpa [gapBatchMain,show batchSource R β from ⟨1,isβ⟩] using atβ
    by_cases hit1 : r = 1
    · subst r
      have noS := gapBatch_noSource_inChannel geom ⟨1,β,isβ,Nat.le_refl _,by omega⟩
      simpa [gapBatchMain,noS,show batchTarget R 1 from ⟨β,isβ⟩] using zero'
    have restTarget (notAbove : r ≠ β+1) : batchTarget R r ↔ batchTarget (footBatch col) r := by
      constructor
      · rintro ⟨s,⟨baseRecord,_⟩ | ⟨_,eq⟩⟩
        · exact ⟨s,baseRecord⟩
        · exact (hit1 eq).elim
      · rintro ⟨s,baseRecord⟩; exact ⟨s,fromOld baseRecord notAbove⟩
    have fromRec (a s : Nat) (h : R a s) (notβ : s ≠ β) : CrystalFootDrop col a (s+1) := by
      rcases h with ⟨baseRecord,_⟩ | ⟨mode,_⟩
      · exact baseRecord
      · exact (notβ (Option.some.inj (mode.symm.trans picked))).elim
    have rawLow : columnRole low (r-1) = gapBatchMain (footBatch col) col r := by
      change columnRole (lowerSupportedColumn v) (r-1) = _
      rw [columnRole_lowerSupportedColumn,show r-1+1 = r by omega]
      exact footBatch_norm_read col r fit
    have liftCompare (src : batchSource R r ↔ batchSource (footBatch col) r)
        (dst : batchTarget R r ↔ batchTarget (footBatch col) r) :
        gapBatchMain (footBatch col) col r = gapBatchMain R target r := by
      by_cases a : batchSource R r <;> by_cases b : batchTarget R r <;>
        simp [gapBatchMain,a,b,← src,← dst,rβ hitβ hit1]
    rcases early with ⟨noEarly,rfl⟩ | ⟨upper,record,readyEq⟩
    · have src : batchSource R r ↔ batchSource (footBatch col) r := by
        constructor
        · rintro ⟨a,h⟩; exact ⟨a,fromRec a r h hitβ⟩
        · rintro ⟨a,h⟩
          have neq : a ≠ β+1 := fun eq => noEarly ⟨r+1,eq ▸ h⟩
          exact ⟨a,fromOld h neq⟩
      have dst : batchTarget R r ↔ batchTarget (footBatch col) r := by
        by_cases ab : r = β+1
        · subst r
          have noD : ¬ batchTarget (footBatch col) (β+1) := by
            rintro ⟨s,h⟩; exact noEarly ⟨s+1,h⟩
          have noR : ¬ batchTarget R (β+1) := by
            rintro ⟨s,⟨_,forbid⟩ | ⟨_,eq⟩⟩
            · exact forbid β picked rfl
            · omega
          simp [noD,noR]
        · exact restTarget ab
      exact rawLow.trans (liftCompare src dst)
    · have hUpper := record.1
      have room := record.2.1
      let s := upper-1
      have sEq : s+1 = upper := by dsimp [s]; omega
      have earlyRec : CrystalFootDrop col (β+1) (s+1) := by rwa [sEq]
      have ch (k : Nat) (ne : k ≠ β) (off : k ≠ upper-2) :
          columnRole ready k = columnRole low k := by
        rw [readyEq]
        by_cases b : k < H <;> simp [columnRole,b,dropColumn,ne,off,low,v]
      by_cases above : r = β+1
      · subst r
        have active : ¬ batchSource R (β+1) := by
          rintro ⟨a,h⟩
          have baseRecord := fromRec a _ h (by omega)
          have bound := baseRecord.2.1
          exact aboveβ (baseRecord.2.2.2.2 _ (by omega) (by omega))
        have dest : ¬ batchTarget R (β+1) := by
          rintro ⟨t,⟨_,forbid⟩ | ⟨_,eq⟩⟩
          · exact forbid β picked rfl
          · omega
        have reads : columnRole ready β = .N := by
          rw [readyEq]; simp [columnRole,show β < H by omega,dropColumn]
        have oldN := record.2.2.2.1
        rw [show β+1-1 = β by omega,reads]
        simp [gapBatchMain,active,dest,rβ (by omega) (by omega),oldN]
      · by_cases oldSource : r = s
        · subst r
          have noS : ¬ batchSource R s := by
            rintro ⟨d,h⟩
            rcases h with ⟨baseRecord,keep⟩ | ⟨mode,_⟩
            · exact keep β picked (crystalFootDrop_unique baseRecord earlyRec)
            · exact hitβ (Option.some.inj (mode.symm.trans picked))
          have cell : columnRole col s = .empty := record.2.2.2.2 s (by omega) (by omega)
          have readyEmpty : columnRole ready (s-1) = .empty := by
            have eq : s-1 = upper-2 := by dsimp [s]; omega
            rw [readyEq,eq]
            simp [columnRole,show upper-2 < H by omega,dropColumn,show upper-2 ≠ β by omega]
          rw [readyEmpty]
          by_cases dest : batchTarget R s <;> simp [gapBatchMain,noS,dest,rβ hitβ hit1,cell]
        · have src : batchSource R r ↔ batchSource (footBatch col) r := by
            constructor
            · rintro ⟨a,h⟩; exact ⟨a,fromRec a r h hitβ⟩
            · rintro ⟨a,h⟩
              have neq : a ≠ β+1 := fun eq => by
                subst a
                have same := crystalFootDrop_unique_top h earlyRec
                exact oldSource (by omega)
              exact ⟨a,fromOld h neq⟩
          have stay := ch (r-1) (by omega) (by dsimp [s] at oldSource; omega)
          exact stay.trans (rawLow.trans (liftCompare src (restTarget above)))

private theorem bottomRise_finite {positive : 0 < H} (col : Fin H → Role) (top : Fin H)
    (valid : A (columnGrid positive col 0)) (pins : ∀ z, col z ≠ .P)
    (topC : col top = .C) (cap : ∀ z : Fin H, top.val < z.val → col z = .empty)
    {a : Nat} {w : Nat → Role} (rise : BottomOrdinaryRiseFrom a (columnRole col) w) :
    ∃ v : Fin H → Role, columnRole v = w ∧ A (columnGrid positive v 0) ∧
      (∀ z, v z ≠ .P) ∧ v top = .C ∧ (∀ z : Fin H, top.val < z.val → v z = .empty) := by
  let v (z : Fin H) := w z.val
  have lifted := rise
  obtain ⟨b,e,ab,be,live,low,block,gap,shape⟩ := rise
  have fit : e < H := by
    by_cases inside : e < H
    · exact inside
    · simp [columnRole,inside] at live
  have oldHigh (r : Nat) (above : e ≤ r) : w r = columnRole col r := by
    rw [shape]
    simp [riseBottomOrdinary,show ¬ r < a+(e-b) by omega,show ¬ r < e by omega]
  have read : columnRole v = w := by
    funext r
    by_cases inside : r < H
    · simp [columnRole,inside,v]
    · rw [oldHigh r (by omega)]
      simp [columnRole,inside]
  have eBound : e ≤ top.val := by
    have c : columnRole col top.val = .C := by simp [columnRole,top.isLt,topC]
    by_cases earlier : top.val < e
    · by_cases under : top.val < a
      · rw [low top.val under] at c; contradiction
      · by_cases within : top.val < b
        · rw [block _ (by omega) within] at c; contradiction
        · rw [gap _ (by omega) earlier] at c; contradiction
    · omega
  have validNew := bottomOrdinaryRise_preserves_A col v ⟨a,read.symm ▸ lifted⟩ valid pins
  refine ⟨v,read,validNew.1,validNew.2,?_,?_⟩
  · simpa [columnRole,top.isLt,v,topC] using oldHigh top.val eBound
  · intro z above
    simpa [columnRole,z.isLt,v,cap z above] using oldHigh z.val (by omega)

private theorem groundGap_finish_rise {positive : 0 < H} (col raised : Fin H → Role) (top : Fin H)
    (pins : ∀ z, col z ≠ .P) (raisedPins : ∀ z, raised z ≠ .P)
    (valid : A (columnGrid positive raised 0)) (topC : raised top = .C)
    (cap : ∀ z : Fin H, top.val < z.val → raised z = .empty)
    (empty0 : columnRole raised 0 = .empty) (empty1 : columnRole raised 1 = .empty)
    {a : Nat} (aBound : a ≤ 1) (rise : BottomOrdinaryRiseFrom a (columnRole col) (columnRole raised)) :
    SpatialMake (withPillar positive col 1) := by
  have stored := rise
  obtain ⟨b,e,ab,be,live,low,block,gap,shape⟩ := rise
  by_cases ground : a = 0
  · have firstN : col ⟨0,positive⟩ = .N := by
      simpa [columnRole,positive] using block 0 (by omega) (by omega)
    exact bottomOrdinaryRise_restore col raised ⟨a,stored⟩ pins firstN
      (groundGapBatch_make raised top valid raisedPins empty0 empty1 topC cap none (by simp [GroundGapExtra]))
  have one : a = 1 := by omega
  subst a
  let β := 1+(e-b)
  have high : 1 < β := by dsimp [β]; omega
  have within : β < e := by dsimp [β]; omega
  have betaN : columnRole raised β = .N := by
    rw [shape]
    simp [riseBottomOrdinary,← show β = 1+(e-b) by rfl,within]
  have betaNext : columnRole raised (β+1) ≠ .empty := by
    rw [shape]
    change (if β+1 < β then .empty else if β+1 < e then .N else columnRole col (β+1)) ≠ .empty
    by_cases under : β+1 < e
    · simp [under]
    · have same : β+1 = e := by omega
      simpa [under,same,show ¬ e < β by omega] using live
  have lower (z : Nat) (below : z < β) : columnRole raised z = .empty := by
    rw [shape]
    simp [riseBottomOrdinary,← show β = 1+(e-b) by rfl,below]
  have spec : GroundGapExtra raised (some β) := by
    intro q same
    have eq := Option.some.inj same
    subst q
    exact ⟨high,betaN,betaNext,lower⟩
  have batch := groundGapBatch_make raised top valid raisedPins empty0 empty1 topC cap (some β) spec
  exact bottomOrdinaryRise_restore_after_first col raised b e ab be live (low 0 (by omega)) block gap shape pins batch

/-- The D-gaps branch of §5: bottom lifts, one certified pin batch, and weak restoration. -/
theorem supported_core_D_gaps_spatialMake {positive : 0 < H} (col : Fin H → Role) (top : Fin H) (bottom : Nat)
    (valid : A (columnGrid positive col 0)) (pins : ∀ z, col z ≠ .P) (topC : col top = .C)
    (cap : ∀ z : Fin H, top.val < z.val → col z = .empty)
    (bottomC : columnRole col bottom = .C) (least : ∀ z, z < bottom → columnRole col z ≠ .C)
    (holes : ∃ i j, i < j ∧ j < bottom ∧ columnRole col i = .empty ∧ columnRole col j = .empty) :
    SpatialMake (withPillar positive col 1) := by
  have pinFree (r : Nat) : columnRole col r ≠ .P := by
    by_cases fit : r < H <;> simp [columnRole,fit,pins]
  obtain ⟨w,empty0,empty1,_,_,raised⟩ := bottom_two_gaps_prepare_indexed (columnRole col) bottom bottomC
    (fun z lo => ⟨least z lo,pinFree z⟩) holes
  rcases raised with same | ⟨a,aBound,rise⟩ | ⟨mid,first,second⟩
  · subst w
    exact groundGapBatch_make col top valid pins empty0 empty1 topC cap none (by simp [GroundGapExtra])
  · obtain ⟨raised,eq,val,pins',topC',cap'⟩ := bottomRise_finite col top valid pins topC cap rise
    exact groundGap_finish_rise col raised top pins pins' val topC' cap'
      (by rwa [eq]) (by rwa [eq]) aBound (eq.symm ▸ rise)
  · obtain ⟨midCol,midEq,midA,midPins,midTop,midCap⟩ := bottomRise_finite col top valid pins topC cap first
    have lastRise : BottomOrdinaryRiseFrom 1 (columnRole midCol) w := midEq.symm ▸ second
    obtain ⟨raised,eq,val,pins',topC',cap'⟩ := bottomRise_finite midCol top midA midPins midTop midCap lastRise
    have midMade := groundGap_finish_rise midCol raised top midPins pins' val topC' cap'
      (by rwa [eq]) (by rwa [eq]) (by decide : 1 ≤ 1) (eq.symm ▸ lastRise)
    have initialRise : BottomOrdinaryRise (columnRole col) (columnRole midCol) := ⟨0,midEq.symm ▸ first⟩
    obtain ⟨b,e,ab,_,_,_,block,_,_⟩ := first
    have ground : col ⟨0,positive⟩ = .N := by simpa [columnRole,positive] using block 0 (by omega) ab
    exact bottomOrdinaryRise_restore col midCol initialRise pins ground midMade

/-- The supported-column scan of §6 produces a manufacturing tree with its ordinary pillar. -/
theorem supportedColumn_spatialMake {positive : 0 < H} (col : Fin H → Role)
    (valid : admissible ((List.finRange H).map col) = true) (accepts : supportedColumn col = true) :
    SpatialMake (withPillar positive col 1) := by
  have emptyMade : SpatialMake (withPillar positive (fun _ => .empty) 1) :=
    np_with_pillar_spatialMake _ 1 (Or.inl rfl) (by simp) (by simp)
  have blank : admissible ((List.finRange H).map (fun _ => Role.empty)) = true := by
    simpa [withPillar,withHelper] using (spatialMake_implies_A _ emptyMade) (0 : Fin 4)
  have admissibleColumn : A (columnGrid positive col 0) := by
    intro q
    by_cases zero : q = 0
    · subst q
      simpa [columnGrid] using valid
    · simpa [columnGrid,zero] using blank
  exact supportedColumn_spatialMake_of_gap_cores col admissibleColumn accepts supported_core_D_gaps_spatialMake

/-- Reflect the supported column by exchanging its pillar to q3. -/
theorem supportedColumn_spatialMake_right {positive : 0 < H} (col : Fin H → Role)
    (valid : admissible ((List.finRange H).map col) = true) (accepts : supportedColumn col = true) :
    SpatialMake (withPillar positive col 3) :=
  supportedPillar_flip col (supportedColumn_spatialMake col valid accepts)

/-- Lift either supported-column construction to all labels of the target skeleton. -/
theorem supportedColumn_make {positive : 0 < H} (target : Shape ⟨4,H,by decide,positive⟩)
    (col : Fin H → Role) (near : Fin 4) (side : near = 1 ∨ near = 3)
    (shape : erase target = withPillar positive col near)
    (valid : admissible ((List.finRange H).map col) = true) (accepts : supportedColumn col = true) : Make target := by
  apply (make_iff_spatialMake target).mpr
  rw [shape]
  rcases side with rfl | rfl
  · exact supportedColumn_spatialMake col valid accepts
  · exact supportedColumn_spatialMake_right col valid accepts

end TMAM
