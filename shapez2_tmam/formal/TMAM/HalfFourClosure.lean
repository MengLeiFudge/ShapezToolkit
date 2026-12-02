import TMAM.HalfFourArb

namespace TMAM

def AllColumnsB (x : Skeleton (HalfFour H positive)) : Prop :=
  ∀ q, columnB (columnProfile x q) = true

def HalfCBOrEmpty (x : Skeleton (HalfFour H positive)) : Prop :=
  HalfCB x ∨ ∀ z q, x z q = .empty

def CBDecomp (x : Skeleton (HalfFour H positive)) : Prop :=
  ∃ r, ColumnPrefix r x ∧ (AllColumnsB r ∨
    ∃ k a b, HalfCBOrEmpty a ∧ HalfCBOrEmpty b ∧ r = rotate (mergeHalves a (rotate b 2)) k)

/-- A zero turn is the identity on four-quadrant skeletons. -/
theorem rotate_zero (x : Skeleton (HalfFour H positive)) : rotate x 0 = x := by
  funext z q
  unfold rotate
  have pos : q.val % 4 = q.val := Nat.mod_eq_of_lt q.isLt
  simp [pos]

/-- A standard-half shape merged with an empty back half is itself. -/
private theorem mergeHalves_blank {x : Skeleton (HalfFour H positive)}
    (back : ∀ z (q : Fin 4), 2 ≤ q.val → x z q = .empty) :
    mergeHalves x (rotate (fun _ _ => Role.empty) 2) = x := by
  funext z q
  unfold mergeHalves
  by_cases front : q.val < 2
  · simp [Side.keeps, front]
  · simpa [Side.keeps, front, rotate] using (back z q (Nat.le_of_not_lt front)).symm

/-- The empty half, the neutral element of the two-half split. -/
theorem halfCBOrEmpty_blank :
    HalfCBOrEmpty (fun _ _ => Role.empty : Skeleton (HalfFour H positive)) :=
  Or.inr fun _ _ => rfl

/-- Tight base case: a target whose every column is in B needs no split at all. -/
theorem cbDecomp_of_allColumnsB {x : Skeleton (HalfFour H positive)}
    (columns : AllColumnsB x) : CBDecomp x :=
  ⟨x, columnPrefix_refl x, Or.inl columns⟩

/-- Empty base case: an empty target is the swap of two empty halves. -/
theorem cbDecomp_of_empty {x : Skeleton (HalfFour H positive)}
    (empty : ∀ z (q : Fin 4), x z q = .empty) : CBDecomp x := by
  refine ⟨x, columnPrefix_refl x, Or.inr ⟨0, (fun _ _ => Role.empty),
    (fun _ _ => Role.empty), halfCBOrEmpty_blank, halfCBOrEmpty_blank, ?_⟩⟩
  rw [rotate_zero]
  funext z q
  simp [mergeHalves, rotate, empty]

/-- Half base case: one `HalfCB` half plus an empty half already spans the target. -/
theorem cbDecomp_of_halfCB {x : Skeleton (HalfFour H positive)} (preimage : HalfCB x) :
    CBDecomp x :=
  ⟨x, columnPrefix_refl x, Or.inr ⟨0, x, (fun _ _ => Role.empty), Or.inl preimage,
    Or.inr fun _ _ => rfl, by
      rw [rotate_zero]
      exact (mergeHalves_blank (halfCB_standardHalf x preimage).2).symm⟩⟩

/-- Split closure: a decomposition of a prefix lifts to every column-wise extension. -/
theorem cbDecomp_of_columnPrefix {r x : Skeleton (HalfFour H positive)}
    (pref : ColumnPrefix r x) (decomp : CBDecomp r) : CBDecomp x := by
  obtain ⟨base, lower, choice⟩ := decomp
  exact ⟨base, columnPrefix_trans lower pref, choice⟩

/-- Rotating a decomposition preserves its prefix and composes the two turn counts. -/
theorem cbDecomp_rotate {x : Skeleton (HalfFour H positive)} (decomp : CBDecomp x) (turns : Nat) :
    CBDecomp (rotate x turns) := by
  obtain ⟨r,cut,columns | ⟨k,a,b,ha,hb,eq⟩⟩ := decomp
  · exact ⟨rotate r turns, columnPrefix_rotate cut turns, Or.inl (fun q => columns (unturnCol (c := HalfFour H positive) q turns))⟩
  · refine ⟨rotate r turns, columnPrefix_rotate cut turns, Or.inr ⟨k + turns,a,b,ha,hb,?_⟩⟩
    rw [eq]
    funext z q
    change mergeHalves a (rotate b 2) z (unturnCol (unturnCol q turns) k) =
      mergeHalves a (rotate b 2) z (unturnCol q (k + turns))
    have same : unturnCol (unturnCol q turns) k = unturnCol q (k + turns) := by
      apply turnCol_injective (k + turns)
      rw [turnCol_add, turn_unturn, turn_unturn, turn_unturn]
    rw [same]

/-- A stack extends the lower decomposition by a column prefix. -/
theorem cbDecomp_stack {x u : Skeleton (HalfFour H positive)} (decomp : CBDecomp x) (controls : K x) :
    CBDecomp (stack spatial x u) :=
  cbDecomp_of_columnPrefix (columnPrefix_stack x u controls) decomp

/-- A rule-A pin output starts a new decomposition with all columns in B. -/
theorem cbDecomp_pin (x : Skeleton (HalfFour H positive)) (valid : A (pin spatial x)) :
    CBDecomp (pin spatial x) :=
  cbDecomp_of_allColumnsB (pin_output_columnB x valid)

private theorem supportedColumn_of_solid_feet (col : Fin H → Role)
    (feet : ∀ z : Nat, ∀ hz : z < H, 0 < z → col ⟨z,hz⟩ = .C →
      col ⟨z-1, by omega⟩ ≠ .empty) : supportedColumn col = true := by
  let read := fun z => if fit : z < H then col ⟨z,fit⟩ else .empty
  have scan : ((List.range H).all fun z =>
      if 0 < z && (read z == .C) && (read (z-1) == .empty) then
        let previous := ((List.range z).reverse).find? fun r => read r == .C
        (z+3 ≤ H && (read (z+1) == .C) && (read (z+2) == .C)) ||
          (previous.isNone && (read 0 != .empty)) ||
          (List.range (z-1)).any fun r => previous.all (· < r) && (read r != .empty) && (read (r+1) != .empty)
      else true) = true := by
    apply List.all_eq_true.mpr
    intro z hz
    split
    · rename_i gap
      have fit := List.mem_range.mp hz
      have pos : 0 < z := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp gap).1).1
      have crystal := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp gap).1).2
      have blank := beq_iff_eq.mp (Bool.and_eq_true_iff.mp gap).2
      have under : z-1 < H := by omega
      exact False.elim (feet z fit pos (by simpa [read,fit] using crystal)
        (by simpa [read,under] using blank))
    · rfl
  unfold supportedColumn
  dsimp only
  split
  · rfl
  · exact Bool.or_eq_true_iff.mpr (Or.inr scan)

/-- A base input or a packed crystallization has solid crystal feet, so its
columns start on the direct branch of the decomposition. -/
theorem cbDecomp_of_solid_crystal_feet {x : Skeleton (HalfFour H positive)} (valid : A x)
    (feet : ∀ (q : Fin 4) (z : Nat) (hz : z < H), 0 < z → x ⟨z,hz⟩ q = .C →
      x ⟨z-1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hz⟩ q ≠ .empty) : CBDecomp x :=
  cbDecomp_of_allColumnsB (fun q => Bool.and_eq_true_iff.mpr
    ⟨valid q, supportedColumn_of_solid_feet (columnProfile x q) (feet q)⟩)

theorem cbDecomp_base {x : Skeleton (HalfFour H positive)} (base : Base spatial x) : CBDecomp x := by
  apply cbDecomp_of_solid_crystal_feet (spatialMake_implies_A x (.base base))
  intro q z hz _ crystal
  rcases base.2 ⟨z,hz⟩ q with blank | ⟨_,ordinary⟩
  · exact False.elim (Role.noConfusion (crystal.symm.trans blank))
  · exact False.elim (Role.noConfusion (crystal.symm.trans ordinary))

theorem cbDecomp_tight {x : Skeleton (HalfFour H positive)} (valid : A x) (tight : TailNormal.Tight x) :
    CBDecomp x := by
  apply cbDecomp_of_solid_crystal_feet valid
  intro q z hz positiveZ crystal
  obtain ⟨cap,_,reads⟩ := tight.2 q
  have low : z < cap := by
    apply Classical.byContradiction
    exact fun ge => Role.noConfusion (crystal.symm.trans ((reads ⟨z,hz⟩).2 (Nat.le_of_not_lt ge)))
  have entry := (reads ⟨z-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) hz⟩).1 (by change z-1 < cap; omega)
  rcases entry with ordinary | packed
  · simp [ordinary]
  · simp [packed]

private theorem crystal_front {positive : 0 < H} {x : Skeleton (HalfFour H positive)}
    (half : StandardHalf x) (z : Nat) (q : Fin 4) (crystal : Grid.raw .empty x ⟨z,q⟩ = .C) :
    z < H ∧ Side.front.keeps q = true := by
  by_cases fit : z < H
  · refine ⟨fit,?_⟩
    by_cases front : q.val < 2
    · simpa [Side.keeps] using front
    · simp [Grid.raw,fit,half.2 ⟨z,fit⟩ q (by omega)] at crystal
  · simp [Grid.raw,fit] at crystal

/-- Every crystal in one two-column adhesion group belongs to a single fusion group. -/
theorem half_group_single_fusion_component {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (half : StandardHalf x) {g : Group 4} (group : g ∈ adhesionGroups (Grid.raw .empty x) H)
    (crystals : ∃ p ∈ g, Grid.raw .empty x p = .C) :
    ∃ f ∈ fusionGroups (Grid.raw .empty x) H, ∀ p ∈ g, Grid.raw .empty x p = .C → p ∈ f := by
  let raw := Grid.raw Role.empty x
  have existsLowest : ∃ p ∈ g, raw p = .C ∧ ∀ u ∈ g, raw u = .C → p.z ≤ u.z := by
    have minimum (xs : Group 4) (nonempty : ∃ p ∈ xs, raw p = .C) :
        ∃ p ∈ xs, raw p = .C ∧ ∀ u ∈ xs, raw u = .C → p.z ≤ u.z := by
      induction xs with
      | nil => simp at nonempty
      | cons a rest ih =>
        by_cases has : ∃ t ∈ rest, raw t = .C
        · obtain ⟨p,hp,pc,least⟩ := ih has
          by_cases smaller : raw a = .C ∧ a.z < p.z
          · exact ⟨a,by simp,smaller.1,fun u hu uc => by
              rcases List.mem_cons.mp hu with rfl | mem
              · exact Nat.le_refl _
              · exact Nat.le_trans (Nat.le_of_lt smaller.2) (least u mem uc)⟩
          · exact ⟨p,List.mem_cons_of_mem _ hp,pc,fun u hu uc => by
              rcases List.mem_cons.mp hu with rfl | mem
              · exact Nat.le_of_not_gt fun lt => smaller ⟨uc,lt⟩
              · exact least u mem uc⟩
        · obtain ⟨p,hp,pc⟩ := nonempty
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨p,by simp,pc,fun u hu uc => by
              rcases List.mem_cons.mp hu with rfl | mem
              · exact Nat.le_refl _
              · exact (has ⟨u,mem,uc⟩).elim⟩
          · exact (has ⟨p,hp,pc⟩).elim
    exact minimum g crystals
  obtain ⟨p,hp,pc,least⟩ := existsLowest
  have pOcc := adhesionGroups_occupied raw H group hp
  have pDomain : p ∈ (sites 4 H).filter (fun p => raw p == .C) :=
    List.mem_filter.mpr ⟨(List.mem_filter.mp pOcc).1,by simp [pc]⟩
  obtain ⟨f,hf,pf⟩ := components_cover _ (fused raw) pDomain
  have hg : f ∈ fusionGroups raw H := hf
  refine ⟨f,hg,?_⟩
  have sameRow {z : Nat} {a b : Fin 4} (ca : raw ⟨z,a⟩ = .C) (cb : raw ⟨z,b⟩ = .C)
      (inside : (⟨z,a⟩ : Site 4) ∈ f) : (⟨z,b⟩ : Site 4) ∈ f := by
    by_cases same : a = b
    · subst b; exact inside
    obtain ⟨_,fa⟩ := crystal_front half z a ca
    obtain ⟨fit,fb⟩ := crystal_front half z b cb
    have adjacent : ∀ (a b : Fin 4), Side.front.keeps a = true → Side.front.keeps b = true →
        a ≠ b → ringAdjacent b a = true := by decide +kernel
    exact fusionGroups_closed_at_edge raw H hg inside fit (by simp [fused,connected,ca,cb,adjacent a b fa fb same])
  have all (z : Nat) : p.z ≤ z → ∀ u ∈ g, u.z = z → raw u = .C → u ∈ f := by
    induction z with
    | zero =>
      intro low u _ same uc
      have eq : p.z = 0 := Nat.eq_zero_of_le_zero low
      cases p; cases u; simp_all
      exact sameRow pc uc pf
    | succ z ih =>
      intro low u inG same uc
      by_cases start : p.z = z+1
      · have h : p.z = u.z := start.trans same.symm
        cases p; cases u
        simp only at h
        cases h
        exact sameRow pc uc pf
      · have lower : p.z ≤ z := by omega
        obtain ⟨q,inLow,inHigh,lc,hc⟩ := adhesionGroup_crosses_level raw H z group hp inG lower (by omega)
        have lowIn := ih lower ⟨z,q⟩ inLow rfl lc
        have fit : z+1 < H := (crystal_front half (z+1) q hc).1
        have highIn : (⟨z+1,q⟩ : Site 4) ∈ f := fusionGroups_closed_at_edge raw H hg lowIn fit
          (by simp [fused,connected,lc,hc])
        cases u with
        | mk layer col =>
          change layer = z+1 at same
          subst layer
          exact sameRow hc uc highIn
  exact fun u hu uc => all u.z (least u hu uc) u hu rfl uc

/-- The crystal cells of a two-column adhesion group are removed together
whenever a cut mask vacates one of them. -/
theorem half_group_crystals_deleted_together {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (half : StandardHalf x) (prepared : Raw 4 Role) {g : Group 4}
    (group : g ∈ adhesionGroups (Grid.raw .empty x) H)
    {p : Site 4} (member : p ∈ g) (crystal : Grid.raw .empty x p = .C) (discarded : prepared p = .empty) :
    ∀ u ∈ g, Grid.raw .empty x u = .C →
      removeBroken prepared (fusionGroups (Grid.raw .empty x) H) u = .empty := by
  let raw := Grid.raw Role.empty x
  obtain ⟨f,fMem,contains⟩ := half_group_single_fusion_component x half group ⟨p,member,crystal⟩
  have hit : (f.any fun w => prepared w == .empty) = true :=
    List.any_eq_true.mpr ⟨p,contains _ member crystal,by simp [discarded]⟩
  intro u uMem uC
  have broken : f ∈ (fusionGroups raw H).filter (fun h => h.any fun w => prepared w == .empty) :=
    List.mem_filter.mpr ⟨fMem,hit⟩
  have deletes : ((fusionGroups raw H).filter (fun h => h.any fun w => prepared w == .empty)).any (·.contains u) = true :=
    List.any_eq_true.mpr ⟨f,broken,by simpa using contains u uMem uC⟩
  unfold removeBroken
  rw [ite_eq_left deletes]

/-- The empty skeleton is controllable, so a cut on it changes nothing. -/
private theorem empty_controllable (c : Config) :
    K (fun _ _ => Role.empty : Skeleton c) := by
  apply grounded_controllable
  apply solid_columns_grounded
  intro z q positive present
  exact False.elim (present rfl)

private theorem cut_empty (c : Config) (side : Side) :
    cut spatial (fun _ _ => Role.empty : Skeleton c) side =
      (fun _ _ => Role.empty : Skeleton c) :=
  cut_idempotent_of_confined_K (fun _ _ => Role.empty) side (empty_controllable c)
    (fun _ _ _ => rfl)

/-- A half endpoint of the decomposition never reaches its back region. -/
theorem halfCBOrEmpty_backEmpty {x : Skeleton (HalfFour H positive)}
    (endpoint : HalfCBOrEmpty x) :
    ∀ z q, Side.front.keeps q = false → x z q = .empty := by
  intro z q outside
  have standard : ∀ p : Fin 4, Side.front.keeps p = false → 2 ≤ p.val := by decide +kernel
  rcases endpoint with preimage | empty
  · exact (halfCB_standardHalf x preimage).2 z q (standard q outside)
  · exact empty z q

/-- A front-confined half, rotated by two quadrants, is empty in front. -/
private theorem rotate_two_backEmpty {x : Skeleton (HalfFour H positive)}
    (confined : ∀ z q, Side.front.keeps q = false → x z q = .empty) :
    ∀ z q, Side.back.keeps q = false → rotate x 2 z q = .empty := by
  intro z q keep
  apply confined
  have flips : ∀ p : Fin 4, Side.back.keeps p = false →
      Side.front.keeps (⟨(p.val + 4 - 2) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = false := by
    decide +kernel
  exact flips q keep

/-- A front half rotated by two quadrants is already a cut-back endpoint. -/
theorem halfCBOrEmpty_cut_back {b : Skeleton (HalfFour H positive)}
    (endpoint : HalfCBOrEmpty b) :
    cut spatial (rotate b 2) Side.back = rotate b 2 := by
  have controls : K (rotate b 2) := by
    rcases endpoint with preimage | empty
    · exact controllable_rotate b 2 (four_closure_K rfl b (halfCB_spatialMake b preimage))
    · have blank : b = (fun _ _ => Role.empty : Skeleton (HalfFour H positive)) := by
        funext z q
        exact empty z q
      rw [blank]
      exact controllable_rotate _ 2 (empty_controllable _)
  exact cut_idempotent_of_confined_K (rotate b 2) Side.back controls
    (rotate_two_backEmpty (halfCBOrEmpty_backEmpty endpoint))

/-- A half of class B or the empty half is already a cut-front endpoint. -/
theorem halfCBOrEmpty_cut_front {x : Skeleton (HalfFour H positive)}
    (endpoint : HalfCBOrEmpty x) :
    cut spatial x Side.front = x := by
  rcases endpoint with preimage | empty
  · exact cut_idempotent_of_confined_K x Side.front
      (four_closure_K rfl x (halfCB_spatialMake x preimage))
      (halfCBOrEmpty_backEmpty (Or.inl preimage))
  · have blank : x = (fun _ _ => Role.empty : Skeleton (HalfFour H positive)) := by
      funext z q
      exact empty z q
    rw [blank]
    exact cut_empty _ Side.front

/-- The split case is reached by concrete cut endpoints: the base is the rotated
merge of one front cut and one back cut. -/
theorem cbDecomp_cut_endpoints {x : Skeleton (HalfFour H positive)} (decomp : CBDecomp x) :
    ∃ r, ColumnPrefix r x ∧ (AllColumnsB r ∨
      ∃ k a b, HalfCBOrEmpty a ∧ HalfCBOrEmpty b ∧
        r = rotate (mergeHalves (cut spatial a Side.front)
          (cut spatial (rotate b 2) Side.back)) k) := by
  obtain ⟨r, pref, columns | ⟨k, a, b, ha, hb, eq⟩⟩ := decomp
  · exact ⟨r, pref, Or.inl columns⟩
  · refine ⟨r, pref, Or.inr ⟨k, a, b, ha, hb, ?_⟩⟩
    rw [eq, halfCBOrEmpty_cut_front ha, halfCBOrEmpty_cut_back hb]

/-- The sites retained geometrically by the cut, before the fusion test. -/
private def cutMask (x : Skeleton c) (side : Side) : Skeleton c :=
  fun z q => if side.keeps q then x z q else .empty

/-- The cut input after the fusion test and before gravity. -/
def preparedSpatialCut (x : Skeleton c) (side : Side) : Skeleton c :=
  fun z q => removeBroken (Grid.raw .empty (cutMask x side))
    (fusionGroups (Grid.raw .empty x) c.H) ⟨z.val,q⟩

private theorem cutMask_raw (x : Skeleton c) (side : Side) (p : Site c.n) :
    Grid.raw .empty (cutMask x side) p = if side.keeps p.q then Grid.raw .empty x p else .empty := by
  rcases p with ⟨z,q⟩
  by_cases fit : z < c.H <;> cases kept : side.keeps q <;> simp [cutMask,Grid.raw,fit,kept]

private theorem preparedSpatialCut_raw (x : Skeleton c) (side : Side) (p : Site c.n) :
    Grid.raw .empty (preparedSpatialCut x side) p =
      removeBroken (Grid.raw .empty (cutMask x side)) (fusionGroups (Grid.raw .empty x) c.H) p := by
  rcases p with ⟨z,q⟩
  by_cases fit : z < c.H
  · simp [Grid.raw,preparedSpatialCut,fit]
  · rcases removeBroken_eq_or_empty (Grid.raw .empty (cutMask x side))
      (fusionGroups (Grid.raw .empty x) c.H) ⟨z,q⟩ with same | empty
    · simp [Grid.raw,fit,same]
    · simp [Grid.raw,fit,empty]

theorem cut_eq_spatialF_preparedSpatialCut (x : Skeleton c) (side : Side) :
    cut spatial x side = spatialF (preparedSpatialCut x side) := by
  have masked : (fun p : Site c.n => if side.keeps p.q then Grid.raw .empty x p else .empty) =
      Grid.raw .empty (cutMask x side) := funext (fun p => (cutMask_raw x side p).symm)
  change collapse c .empty id (fun p => if side.keeps p.q then Grid.raw .empty x p else .empty)
    c.H (fusionGroups (Grid.raw .empty x) c.H) = _
  rw [masked, collapse_spatial_prepared]
  unfold spatialF
  rw [funext (preparedSpatialCut_raw x side)]

/-- Cutting deletes whole crystal runs from the two kept columns. -/
theorem preparedSpatialCut_runDeletion (x : Skeleton c) (side : Side) :
    CrystalRunDeletion (Grid.raw .empty (cutMask x side)) (Grid.raw .empty (preparedSpatialCut x side)) := by
  let raw := Grid.raw .empty x
  let mask := Grid.raw .empty (cutMask x side)
  let broken := (fusionGroups raw c.H).filter (fun g => g.any (fun p => mask p == .empty))
  have maskRead (p : Site c.n) : mask p = if side.keeps p.q then raw p else .empty := cutMask_raw x side p
  have role (p : Site c.n) : mask p = .C → raw p = .C := by
    rw [maskRead]
    split
    · exact id
    · intro impossible; cases impossible
  have removed (p : Site c.n) (hit : broken.any (·.contains p) = true) : raw p = .C := by
    obtain ⟨g,hg,hp⟩ := List.any_eq_true.mp hit
    exact fusionGroups_sites_crystal raw c.H (List.mem_filter.mp hg).1 (by simpa using hp)
  have reads (p : Site c.n) : Grid.raw .empty (preparedSpatialCut x side) p =
      if broken.any (·.contains p) then .empty else mask p := preparedSpatialCut_raw x side p
  constructor
  · intro p
    rw [reads]
    split
    · rename_i hit
      by_cases kept : side.keeps p.q = true
      · exact Or.inr ⟨by change mask p = .C; rw [maskRead, ite_eq_left kept]; exact removed p hit,rfl⟩
      · exact Or.inl (by change .empty = mask p; rw [maskRead, ite_eq_right kept])
    · exact Or.inl rfl
  · intro q z low high
    have fitLow : z < c.H := by
      apply Classical.byContradiction
      intro no
      simp [Grid.raw,no] at low
    have fitHigh : z+1 < c.H := by
      apply Classical.byContradiction
      intro no
      simp [Grid.raw,no] at high
    let p : Site c.n := ⟨z,q⟩
    let r : Site c.n := ⟨z+1,q⟩
    have pC := role p low
    have rC := role r high
    have ab : fused raw p r = true := by
      simp only [fused, connected, pC, rC, beq_self_eq_true, Bool.true_and]
      simp [p,r]
    have ba : fused raw r p = true := by
      simp only [fused, connected, pC, rC, beq_self_eq_true, Bool.true_and]
      simp [p,r]
    have same : broken.any (·.contains p) = broken.any (·.contains r) := by
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro hit
        obtain ⟨g,hg,hp⟩ := List.any_eq_true.mp hit
        have member : r ∈ g := fusionGroups_closed_at_edge raw c.H (List.mem_filter.mp hg).1
          (show p ∈ g from by simpa using hp) fitHigh ba
        exact List.any_eq_true.mpr ⟨g,hg,by simpa using member⟩
      · intro hit
        obtain ⟨g,hg,hr⟩ := List.any_eq_true.mp hit
        have member : p ∈ g := fusionGroups_closed_at_edge raw c.H (List.mem_filter.mp hg).1
          (show r ∈ g from by simpa using hr) fitLow ab
        exact List.any_eq_true.mpr ⟨g,hg,by simpa using member⟩
    change Grid.raw .empty (preparedSpatialCut x side) p = .C ↔ Grid.raw .empty (preparedSpatialCut x side) r = .C
    rw [reads,reads,same]
    change mask p = .C at low
    change mask r = .C at high
    simp [low,high]

/-- In every retained column, the D/E test survives the cut's fusion test. -/
theorem preparedSpatialCut_preserves_supportedColumn {x : Skeleton (HalfFour H positive)} (side : Side)
    (q : Fin 4) (kept : side.keeps q = true) (good : supportedColumn (columnProfile x q) = true) :
    supportedColumn (columnProfile (preparedSpatialCut x side) q) = true := by
  apply supportedColumn_delete_crystal_runs (preparedSpatialCut_runDeletion x side) q
  have same : columnProfile (cutMask x side) q = columnProfile x q := by
    funext z
    simp [cutMask,columnProfile,kept]
  rwa [same]

/-- The direct cut branch when the fusion test leaves no pin without a lower stop. -/
theorem cut_front_halfCB_of_supported_pins {x : Skeleton (HalfFour H positive)}
    (columns : AllColumnsB x)
    (pins : supportedPins (Grid.raw .empty (preparedSpatialCut x .front)) H = true) :
    HalfCBOrEmpty (cut spatial x .front) := by
  let y := preparedSpatialCut x .front
  have eq := cut_eq_spatialF_preparedSpatialCut x .front
  have deletion := preparedSpatialCut_runDeletion x .front
  have stays (z : Fin H) (q : Fin 4) (off : 2 ≤ q.val) : y z q = .empty := by
    have blank : Grid.raw .empty (cutMask x .front) ⟨z.val,q⟩ = .empty := by
      rw [cutMask_raw]
      have h : Side.front.keeps q = false := by simp [Side.keeps, Nat.not_lt.mpr off]
      rw [h]
      rfl
    rcases deletion.read ⟨z.val,q⟩ with keep | erase
    · simpa [y,Grid.raw,z.isLt] using keep.trans blank
    · simpa [y,Grid.raw,z.isLt] using erase.2
  by_cases live : NonemptyGrid spatial y
  · have emptyA : A (fun _ _ => Role.empty : Skeleton (HalfFour H positive)) := by
      apply (admissible_iff_column_rules _).mpr
      refine ⟨(supportedPins_iff _ _).mpr ?_,?_,?_,?_⟩
      · intro z fit q pin under
        simp [Grid.raw] at pin
      · intro z fit q crystal
        simp [Grid.raw,fit] at crystal
      · intro z fit q crystal
        simp [Grid.raw,fit] at crystal
      · intro q l u lo fit low high
        simp [Grid.raw,fit] at high
    have maskA : A (cutMask x .front) := by
      intro q
      cases keep : Side.front.keeps q
      · simpa [cutMask,keep] using emptyA q
      · have valid : admissible ((List.finRange H).map (columnProfile x q)) = true :=
          (Bool.and_eq_true_iff.mp (columns q)).1
        change admissible ((List.finRange H).map (fun z => x z q)) = true at valid
        simpa [cutMask,keep] using valid
    have column (q : Fin 4) (front : Side.front.keeps q = true) : columnB (columnProfile y q) = true := by
      apply column_delete_crystal_runs deletion maskA pins q
      have same : columnProfile (cutMask x .front) q = columnProfile x q := by
        funext z
        simp [columnProfile,cutMask,front]
      rw [same]
      exact columns q
    exact Or.inl ⟨y,⟨live,stays⟩,column 0 rfl,column 1 rfl,eq.symm⟩
  · have blank : y = (fun _ _ => Role.empty : Skeleton (HalfFour H positive)) := by
      funext z q
      apply Classical.byContradiction
      exact fun present => live ⟨z,q,present⟩
    have stable : Stable y := by
      rw [blank]
      exact controllable_stable _ (empty_controllable (HalfFour H positive))
    exact Or.inr (fun z q => congrFun (congrFun (eq.trans (stable.trans blank)) z) q)

/-- A front-confined cut preparation with valid crystal columns yields a B
preimage once its unsupported pins have been placed. -/
theorem halfCB_of_settleUpperPins {y : Skeleton (HalfFour H positive)} (half : StandardHalf y)
    (prefixPins : Q y) (lower : CrystalLowerStop (Grid.raw .empty y) H)
    (bridge : CrystalBridge (Grid.raw .empty y) H)
    (left : supportedColumn (columnProfile y 0) = true)
    (right : supportedColumn (columnProfile y 1) = true) :
    HalfCB (spatialF (settleUpperPins y)) := by
  have good := settleUpperPins_preserves_column_rules y prefixPins lower bridge
  have check (q : Fin 4) (h : supportedColumn (columnProfile y q) = true) :
      columnB (columnProfile (settleUpperPins y) q) = true :=
    Bool.and_eq_true_iff.mpr ⟨good q,(settleUpperPins_preserves_supportedColumn y prefixPins q).trans h⟩
  exact ⟨settleUpperPins y,settleUpperPins_standardHalf y prefixPins half,check 0 left,check 1 right,rfl⟩

/-- A front cut is fixed by any front-confined skeleton that agrees with its mask,
provided no crystal of the input sits in the vacated back region. -/
theorem cut_front_of_mask {x y : Skeleton (HalfFour H positive)} (stable : Stable y)
    (mask : ∀ z q, (if Side.front.keeps q then x z q else .empty) = y z q)
    (crystals : ∀ z q, x z q = .C → Side.front.keeps q = true) :
    cut spatial x .front = y := by
  let raw := Grid.raw Role.empty x
  let kept : Raw 4 Role := fun p => if Side.front.keeps p.q then raw p else .empty
  have maskEq : kept = Grid.raw .empty y := by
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
    cut spatial x .front =
        collapse (HalfFour H positive) .empty id (removeBroken kept (fusionGroups raw H)) H [] :=
      collapse_spatial_prepared (HalfFour H positive) kept H (fusionGroups raw H)
    _ = spatialF y :=
      congrArg (fun r => collapse (HalfFour H positive) .empty id r H []) (intact.trans maskEq)
    _ = y := stable

/-- A merge whose back half holds no crystal has the front half as its front cut. -/
theorem cut_front_mergeHalves_of_crystalFree {a b : Skeleton (HalfFour H positive)}
    (half : StandardHalf a) (stable : Stable a)
    (free : ∀ z q, rotate b 2 z q = .C → Side.front.keeps q = true) :
    cut spatial (mergeHalves a (rotate b 2)) .front = a := by
  have backQuadrant : ∀ q : Fin 4, Side.front.keeps q = false → 2 ≤ q.val :=
    by decide +kernel
  refine cut_front_of_mask (x := mergeHalves a (rotate b 2)) (y := a) stable ?_ ?_
  · intro z q
    cases kept : Side.front.keeps q
    · simp [half.2 z q (backQuadrant q kept)]
    · simp [mergeHalves, kept]
  · intro z q crystal
    cases kept : Side.front.keeps q
    · have moved : rotate b 2 z q = .C := by
        simpa [mergeHalves, kept] using crystal
      have impossible := free z q moved
      rw [kept] at impossible
      cases impossible
    · rfl

private theorem cutMask_front_A {x : Skeleton (HalfFour H positive)} (valid : A x) : A (cutMask x .front) := by
  have emptyA : A (fun _ _ => Role.empty : Skeleton (HalfFour H positive)) := by
    apply (admissible_iff_column_rules _).mpr
    refine ⟨(supportedPins_iff _ _).mpr ?_,?_,?_,?_⟩
    · intro z fit q pin under; simp [Grid.raw] at pin
    · intro z fit q crystal; simp [Grid.raw,fit] at crystal
    · intro z fit q crystal; simp [Grid.raw,fit] at crystal
    · intro q l u lo fit low high; simp [Grid.raw,fit] at high
  intro q
  cases keep : Side.front.keeps q
  · simpa [cutMask,keep] using emptyA q
  · simpa [cutMask,keep] using valid q

private theorem cut_front_halfCB_of_column_checks_of_settles {x : Skeleton (HalfFour H positive)}
    (valid : A x)
    (check : ∀ q, Side.front.keeps q = true →
      supportedColumn (columnProfile (preparedSpatialCut x .front) q) = true)
    (settles : spatialF (settleUpperPins (preparedSpatialCut x .front)) =
      spatialF (preparedSpatialCut x .front)) : HalfCBOrEmpty (cut spatial x .front) := by
  let y := preparedSpatialCut x Side.front
  have deletion := preparedSpatialCut_runDeletion x Side.front
  have stays (z : Fin H) (q : Fin 4) (off : 2 ≤ q.val) : y z q = .empty := by
    have blank : Grid.raw .empty (cutMask x Side.front) ⟨z.val,q⟩ = .empty := by
      rw [cutMask_raw]
      have h : Side.front.keeps q = false := by simp [Side.keeps, Nat.not_lt.mpr off]
      rw [h]
      rfl
    rcases deletion.read ⟨z.val,q⟩ with keep | erase
    · simpa [y,Grid.raw,z.isLt] using keep.trans blank
    · simpa [y,Grid.raw,z.isLt] using erase.2
  by_cases live : NonemptyGrid spatial y
  · have maskA := cutMask_front_A valid
    obtain ⟨_,prefixPins,lower,bridge⟩ := (admissible_iff_column_rules _).mp maskA
    rw [cut_eq_spatialF_preparedSpatialCut, ← settles]
    exact Or.inl (halfCB_of_settleUpperPins ⟨live,stays⟩
      (crystalRunDeletion_pinPrefix deletion prefixPins)
      (crystalRunDeletion_crystalLowerStop deletion lower)
      (crystalRunDeletion_crystalBridge deletion prefixPins bridge) (check 0 rfl) (check 1 rfl))
  · have blank : y = (fun _ _ => Role.empty : Skeleton (HalfFour H positive)) := by
      funext z q
      apply Classical.byContradiction
      exact fun present => live ⟨z,q,present⟩
    have stable : Stable y := by
      rw [blank]
      exact controllable_stable _ (empty_controllable (HalfFour H positive))
    have same := (cut_eq_spatialF_preparedSpatialCut x .front).trans (stable.trans blank)
    exact Or.inr fun z q => congrFun (congrFun same z) q

/-- All-B cuts admit a B preimage once lowering unsupported pins is known to
preserve the prepared half's settlement. -/
theorem halfCBOrEmpty_cut_front_of_allColumnsB {x : Skeleton (HalfFour H positive)}
    (columns : AllColumnsB x)
    (settles : spatialF (settleUpperPins (preparedSpatialCut x .front)) =
      spatialF (preparedSpatialCut x .front)) : HalfCBOrEmpty (cut spatial x .front) := by
  have valid : A x := fun q => (Bool.and_eq_true_iff.mp (columns q)).1
  exact cut_front_halfCB_of_column_checks_of_settles valid
    (fun q kept => preparedSpatialCut_preserves_supportedColumn .front q kept (Bool.and_eq_true_iff.mp (columns q)).2)
    settles

/-- A prepared front cut with two D/E checks has a B preimage, or is empty. -/
theorem cut_front_halfCB_of_column_checks {x : Skeleton (HalfFour H positive)}
    (valid : A x)
    (check : ∀ q, Side.front.keeps q = true →
      supportedColumn (columnProfile (preparedSpatialCut x .front) q) = true) :
    HalfCBOrEmpty (cut spatial x .front) := by
  exact cut_front_halfCB_of_column_checks_of_settles valid check (spatialF_settleUpperPins _)

/-- A cut along a fusion-closed seam only masks the discarded side before settlement. -/
theorem preparedSpatialCut_eq_mask_of_fusion_closed (x : Skeleton c) (side : Side)
    (closed : ∀ g ∈ fusionGroups (Grid.raw .empty x) c.H, ∀ p ∈ g,
      side.keeps p.q = true → ∀ q ∈ g, side.keeps q.q = true) :
    preparedSpatialCut x side = fun z q => if side.keeps q then x z q else .empty := by
  change preparedSpatialCut x side = cutMask x side
  funext z q
  let p : Site c.n := ⟨z.val,q⟩
  let raw := Grid.raw .empty x
  let mask := Grid.raw .empty (cutMask x side)
  have value : removeBroken mask (fusionGroups raw c.H) p = mask p := by
    by_cases keep : side.keeps q = true
    · unfold removeBroken
      split
      · rename_i broken
        obtain ⟨g,h,present⟩ := List.any_eq_true.mp broken
        obtain ⟨group,hit⟩ := List.mem_filter.mp h
        obtain ⟨w,hw,vacant⟩ := List.any_eq_true.mp hit
        have pMem : p ∈ g := by simpa using present
        have keepW : side.keeps w.q = true := closed g group p pMem keep w hw
        have read : mask w = raw w := (cutMask_raw x side w).trans (ite_eq_left keepW)
        have crystal := fusionGroups_sites_crystal raw c.H group hw
        rw [read,crystal] at vacant
        exact Bool.noConfusion vacant
      · rfl
    · have blank : mask p = .empty := (cutMask_raw x side p).trans (ite_eq_right keep)
      rcases removeBroken_eq_or_empty mask (fusionGroups raw c.H) p with same | gone
      · exact same
      · exact gone.trans blank.symm
  change removeBroken mask (fusionGroups raw c.H) p = cutMask x side z q
  exact value.trans (by simp [mask,p,Grid.raw,z.isLt])

private theorem cbDecomp_crystallize (x : Skeleton (HalfFour H positive)) (color : Color)
    (made : SpatialMake x) (live : NonemptyGrid spatial (crystallize spatial color x)) :
    CBDecomp (crystallize spatial color x) := by
  let label : Role → Cell
    | .empty => .empty
    | .N => .ordinary .rectangle .uncolored
    | .C => .crystal .uncolored
    | .P => .pin
  let input : Shape (HalfFour H positive) := fun z q => label (x z q)
  have projection : erase input = x := by
    funext z q
    change (label (x z q)).role = x z q
    cases x z q <;> rfl
  have erasure : erase (crystallize labeled color input) = crystallize spatial color x := by
    rw [erase_crystallize,projection]
  obtain ⟨top,rows⟩ := crystallize_lift_is_tight x (made_nonempty made) color _ erasure
  apply cbDecomp_of_solid_crystal_feet (spatialMake_implies_A _ (.unary (.crystallize color) made live))
  intro q z fit _ crystal
  have atOrBelow : z ≤ top.val := by
    apply Classical.byContradiction
    intro above
    have blank := (rows ⟨z,fit⟩ q).2 (by change top.val < z; omega)
    change crystallize spatial color x ⟨z,fit⟩ q = .C at crystal
    rw [← erasure] at crystal
    change ((crystallize labeled color input) ⟨z,fit⟩ q).role = .C at crystal
    rw [blank] at crystal
    cases crystal
  change crystallize spatial color x ⟨z-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) fit⟩ q ≠ .empty
  rw [← erasure]
  rcases (rows ⟨z-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) fit⟩ q).1 (by
    change z-1 ≤ top.val
    omega) with ordinary | crystal
  · change ((crystallize labeled color input) _ q).role ≠ .empty
    rw [ordinary]
    decide
  · change ((crystallize labeled color input) _ q).role ≠ .empty
    rw [crystal]
    decide

private theorem cbDecomp_of_endpoint {x : Skeleton (HalfFour H positive)} (endpoint : HalfCBOrEmpty x) :
    CBDecomp x := by
  rcases endpoint with half | empty
  · exact cbDecomp_of_halfCB half
  · exact cbDecomp_of_empty empty

private theorem turn_twice_back (x : Skeleton (HalfFour H positive)) : rotate (rotate x 2) 2 = x :=
  rotate_cancel x 2

private theorem cbDecomp_merge_endpoints {a b : Skeleton (HalfFour H positive)}
    (front : HalfCBOrEmpty a) (back : HalfCBOrEmpty (rotate b 2)) : CBDecomp (mergeHalves a b) := by
  refine ⟨_,columnPrefix_refl _,Or.inr ⟨0,a,rotate b 2,front,back,?_⟩⟩
  rw [rotate_zero,turn_twice_back]

/-- Once cuts return half endpoints, all seven machine cases preserve the
column-prefix decomposition. The cut premise is applied only to input trees. -/
theorem spatialMake_cbDecomp_of_cut_closure {positive : 0 < H}
    (cutClosure : ∀ (x : Skeleton (HalfFour H positive)), A x → CBDecomp x →
      HalfCBOrEmpty (cut spatial x .front) ∧ HalfCBOrEmpty (rotate (cut spatial x .back) 2))
    {x : Skeleton (HalfFour H positive)} (made : SpatialMake x) : CBDecomp x := by
  induction made with
  | base ground => exact cbDecomp_base ground
  | @unary input op prior live ih =>
    cases op with
    | rotate turns => exact cbDecomp_rotate ih turns
    | paint _ => exact ih
    | pin => exact cbDecomp_pin input (spatialMake_implies_A _ (.unary .pin prior live))
    | crystallize color => exact cbDecomp_crystallize input color prior live
    | cut side =>
      have endpoints := cutClosure input (spatialMake_implies_A input prior) ih
      cases side with
      | front => exact cbDecomp_of_endpoint endpoints.1
      | back =>
        have cb := cbDecomp_rotate (cbDecomp_of_endpoint endpoints.2) 2
        rw [turn_twice_back] at cb
        exact cb
  | @binary left right op first second _ ihLeft ihRight =>
    cases op with
    | stack => exact cbDecomp_stack ihLeft (four_closure_K rfl left first)
    | swap side =>
      have a := cutClosure left (spatialMake_implies_A left first) ihLeft
      have b := cutClosure right (spatialMake_implies_A right second) ihRight
      cases side with
      | front => exact cbDecomp_merge_endpoints a.1 b.2
      | back => exact cbDecomp_merge_endpoints b.1 a.2

/-- The same cut premise implies a B preimage for every manufactured standard half. -/
theorem halfCB_of_spatialMake_of_cut_closure {positive : 0 < H}
    (cutClosure : ∀ (x : Skeleton (HalfFour H positive)), A x → CBDecomp x →
      HalfCBOrEmpty (cut spatial x .front) ∧ HalfCBOrEmpty (rotate (cut spatial x .back) 2))
    {x : Skeleton (HalfFour H positive)} (half : StandardHalf x) (made : SpatialMake x) : HalfCB x := by
  have endpoints := (cutClosure x (spatialMake_implies_A x made)
    (spatialMake_cbDecomp_of_cut_closure cutClosure made)).1
  have eq : cut spatial x .front = x := by
    apply cut_front_of_mask (controllable_stable x (four_closure_K rfl x made))
    · intro z q
      by_cases kept : q.val < 2
      · simp [Side.keeps,kept]
      · simp [Side.keeps,kept,half.2 z q (Nat.le_of_not_lt kept)]
    · intro z q crystal
      by_cases kept : q.val < 2
      · simp [Side.keeps,HalfFour,kept]
      · exfalso
        exact Role.noConfusion (crystal.symm.trans (half.2 z q (Nat.le_of_not_lt kept)))
  rw [eq] at endpoints
  rcases endpoints with yes | no
  · exact yes
  · obtain ⟨z,q,live⟩ := half.1
    exact (live (no z q)).elim

/-- The two geometric obligations suffice for the full standard-half recognition
biconditional. Soundness already follows from the corner constructions. -/
theorem four_half_make_iff_arb_of_cut_closure {positive : 0 < H}
    (cutClosure : ∀ (x : Skeleton (HalfFour H positive)), A x → CBDecomp x →
      HalfCBOrEmpty (cut spatial x .front) ∧ HalfCBOrEmpty (rotate (cut spatial x .back) 2))
    (recognizes : ∀ x : Skeleton (HalfFour H positive), HalfCB x → acceptsHalfArb x = true)
    (x : Skeleton (HalfFour H positive)) (half : StandardHalf x) :
    SpatialMake x ↔ acceptsHalfArb x = true :=
  ⟨fun made => recognizes x (halfCB_of_spatialMake_of_cut_closure cutClosure half made),
    four_half_arb_sound x half⟩

/-- A half-turn exchanges the two cut outlets, including their fusion tests. -/
theorem rotate_cut_back_two (x : Skeleton (HalfFour H positive)) :
    rotate (cut spatial x .back) 2 = cut spatial (rotate x 2) .front := by
  let shift : ColumnRelabel (HalfFour H positive).n := {
    forward := fun q => turnCol q 2
    backward := fun q => unturnCol q 2
    left := fun q => unturn_turn q 2
    right := fun q => turn_unturn q 2
    adjacent := fun a b => rotate_adjacency a b 2 }
  have roles (p : Site 4) : Grid.raw .empty (rotate x 2) (shift.site p) = Grid.raw .empty x p := by
    rcases p with ⟨z,q⟩
    change (if f : z < H then rotate x 2 ⟨z,f⟩ (turnCol q 2) else .empty) =
      (if f : z < H then x ⟨z,f⟩ q else .empty)
    by_cases fit : z < H
    · simp only [fit, dite_true]
      change x ⟨z,fit⟩ (unturnCol (turnCol q 2) 2) = x ⟨z,fit⟩ q
      rw [unturn_turn]
    · simp only [fit, dite_false]
  have outlets : ∀ q : Fin 4, Side.front.keeps (turnCol (c := HalfFour H positive) q 2) =
      Side.back.keeps q := by
    intro q
    have check : ∀ j : Fin 4, Side.front.keeps (⟨(j.val + 2) % 4,
        Nat.mod_lt _ (by decide)⟩ : Fin 4) = Side.back.keeps j := by decide +kernel
    exact check q
  have masks (p : Site 4) : Grid.raw .empty (cutMask (rotate x 2) .front) (shift.site p) =
      Grid.raw .empty (cutMask x .back) p := by
    rw [cutMask_raw,cutMask_raw,roles]
    change (if Side.front.keeps (turnCol (c := HalfFour H positive) p.q 2) then _ else _) = _
    rw [outlets]
  rw [cut_eq_spatialF_preparedSpatialCut,cut_eq_spatialF_preparedSpatialCut]
  unfold spatialF
  apply collapse_rotate
  intro p
  change Grid.raw .empty (preparedSpatialCut (rotate x 2) .front) (shift.site p) = _
  rw [preparedSpatialCut_raw,preparedSpatialCut_raw]
  exact removeBroken_relabel shift _ _ _ _ H roles masks p

/-- Front cut closure suffices for the two outlets in the manufacturing induction. -/
theorem cut_closure_of_front {positive : 0 < H}
    (front : ∀ (x : Skeleton (HalfFour H positive)), A x → CBDecomp x →
      HalfCBOrEmpty (cut spatial x .front))
    (x : Skeleton (HalfFour H positive)) (rules : A x) (decomp : CBDecomp x) :
    HalfCBOrEmpty (cut spatial x .front) ∧ HalfCBOrEmpty (rotate (cut spatial x .back) 2) := by
  refine ⟨front x rules decomp,?_⟩
  rw [rotate_cut_back_two]
  exact front (rotate x 2) (fun q => rules (unturnCol q 2)) (cbDecomp_rotate decomp 2)

/-- A single-pin settlement theorem discharges the all-B cut branch. The only
remaining cut premise concerns prefixes assembled from two half endpoints. -/
theorem four_half_make_iff_arb_of_pin_drop_and_merged_cut {positive : 0 < H}
    (drop : ∀ a b : Skeleton (HalfFour H positive), dropPinOnce a = some b → spatialF b = spatialF a)
    (merged : ∀ (x r : Skeleton (HalfFour H positive)), A x → ColumnPrefix r x →
      (∃ k a b, HalfCBOrEmpty a ∧ HalfCBOrEmpty b ∧ r = rotate (mergeHalves a (rotate b 2)) k) →
      HalfCBOrEmpty (cut spatial x .front))
    (x : Skeleton (HalfFour H positive)) (half : StandardHalf x) :
    SpatialMake x ↔ acceptsHalfArb x = true := by
  apply four_half_make_iff_arb_of_cut_closure _ (halfCB_implies_acceptsHalfArb_of_dropPinOnce drop) x half
  apply cut_closure_of_front
  intro y rules decomp
  obtain ⟨r,prefixRY,columns | joined⟩ := decomp
  · have all (q : Fin 4) : columnB (columnProfile y q) = true := by
      have coreA : A r := fun q => (Bool.and_eq_true_iff.mp (columns q)).1
      exact (columnB_eq_of_columnPrefix prefixRY coreA rules q).symm.trans (columns q)
    exact halfCBOrEmpty_cut_front_of_allColumnsB all
      (spatialF_settleUpperPins_of_dropPinOnce drop (preparedSpatialCut y .front))
  · exact merged y r rules prefixRY joined

private def turnSite (p : Site 4) (k : Nat) : Site 4 :=
  {p with q := turnCol (c := HalfFour 1 (by decide)) p.q k}

/-- In a crystal-preserving embedding, a fused path to a discarded column
makes the original crystal disappear from the cut preparation. -/
private theorem embedded_fusion_deleted {a x : Skeleton (HalfFour H positive)}
    (k : Nat) (reads : ∀ p : Site 4, Grid.raw .empty a p = .C → Grid.raw .empty x (turnSite p k) = .C)
    {g : Group 4} (group : g ∈ fusionGroups (Grid.raw .empty a) H)
    {u v : Site 4} (uIn : u ∈ g) (vIn : v ∈ g)
    (gone : Grid.raw .empty (preparedSpatialCut x .front) (turnSite v k) = .empty) :
    Grid.raw .empty (preparedSpatialCut x .front) (turnSite u k) = .empty := by
  let raw := Grid.raw .empty a
  let target := Grid.raw .empty x
  let domain := (sites 4 H).filter (fun p => raw p == .C)
  have ray : ConnectedIn domain (fused raw) v u := by
    obtain ⟨seed,_,rfl⟩ := components_seed domain (fused raw) group
    apply connectedIn_trans ((reach_iff _ _ _ _).mp vIn)
    apply connectedIn_symm _ ((reach_iff _ _ _ _).mp uIn)
    intro p q edge
    simp only [fused,Bool.and_eq_true_iff] at edge ⊢
    exact ⟨⟨edge.1.2,edge.1.1⟩,connected_symmetric _ p q ▸ edge.2⟩
  have role (p : Site 4) (live : p ∈ domain) : raw p = .C :=
    beq_iff_eq.mp (List.mem_filter.mp live).2
  have fits (p : Site 4) (live : p ∈ domain) : p.z < H := by
    have live := (List.mem_filter.mp live).1
    rcases p with ⟨z,q⟩
    simp only [sites,List.mem_flatMap,List.mem_range,List.mem_map] at live
    obtain ⟨r,lt,v,_,eq⟩ := live
    have same := congrArg Site.z eq
    change r = z at same
    exact same ▸ lt
  let domainX := (sites 4 H).filter (fun p => target p == .C)
  have uDom : turnSite u k ∈ domainX := by
    have uOld : u ∈ domain := components_subset _ _ group uIn
    refine List.mem_filter.mpr ⟨?_,beq_iff_eq.mpr (reads _ (role u uOld))⟩
    obtain ⟨z,q⟩ := u
    exact List.mem_flatMap.mpr ⟨z,List.mem_range.mpr (fits _ uOld),List.mem_map.mpr ⟨_,by simp,rfl⟩⟩
  obtain ⟨h,hg,uh⟩ := components_cover domainX (fused target) uDom
  have preserves {p q : Site 4} (cp : raw p = .C) (cq : raw q = .C)
      (edge : fused raw p q = true) : fused target (turnSite p k) (turnSite q k) = true := by
    have cols : (turnSite p k).q = (turnSite q k).q ↔ p.q = q.q := by
      change turnCol (c := HalfFour 1 (by decide)) p.q k = turnCol q.q k ↔ p.q = q.q
      exact ⟨fun h => by simpa only [unturn_turn] using congrArg (fun q => unturnCol q k) h,
        fun h => congrArg (fun q => turnCol q k) h⟩
    have equality : ((turnSite p k).q == (turnSite q k).q) = (p.q == q.q) :=
      Bool.eq_iff_iff.mpr (by simpa only [beq_iff_eq] using cols)
    have adjacency : ringAdjacent (turnSite p k).q (turnSite q k).q = ringAdjacent p.q q.q :=
      rotate_adjacency (c := HalfFour 1 (by decide)) p.q q.q k
    have tp : target (turnSite p k) = .C := reads p cp
    have tq : target (turnSite q k) = .C := reads q cq
    simpa only [fused,connected,cp,cq,tp,tq,equality,adjacency,show (turnSite p k).z = p.z from rfl,
      show (turnSite q k).z = q.z from rfl] using edge
  have carry {p : Site 4} (path : ConnectedIn domain (fused raw) p u) : turnSite p k ∈ h := by
    induction path with
    | @seed p _ eq =>
      have eq : p = u := of_decide_eq_true eq
      rwa [eq]
    | @step p q live bond tail ih =>
      exact fusionGroups_closed_at_edge target H hg ih (fits p live)
        (preserves (role p live) (role q (reaches_domain tail)) bond)
  have vh := carry ray
  let masked := Grid.raw .empty (cutMask x Side.front)
  have hitsDiscard : (h.any (fun p => masked p == .empty)) = true := by
    by_cases maskedOut : masked (turnSite v k) = .empty
    · exact List.any_eq_true.mpr ⟨_,vh,beq_iff_eq.mpr maskedOut⟩
    · rw [preparedSpatialCut_raw] at gone
      change removeBroken masked (fusionGroups target H) (turnSite v k) = .empty at gone
      unfold removeBroken at gone
      split at gone
      next removed =>
        obtain ⟨other,ho,site⟩ := List.any_eq_true.mp removed
        obtain ⟨belongs,hit⟩ := List.mem_filter.mp ho
        have inside : turnSite v k ∈ other := by simpa using site
        have eq : other = h := by
          obtain ⟨p,_,rfl⟩ := components_seed domainX (fused target) belongs
          obtain ⟨q,_,rfl⟩ := components_seed domainX (fused target) hg
          apply component_eq_of_shared domainX (fused target) _ inside vh
          intro s t edge
          simp only [fused,Bool.and_eq_true_iff] at edge ⊢
          exact ⟨⟨edge.1.2,edge.1.1⟩,connected_symmetric _ s t ▸ edge.2⟩
        exact eq ▸ hit
      next _ => exact (maskedOut gone).elim
  have remove : ((fusionGroups target H).filter (fun g => g.any (fun p => masked p == .empty))).any
      (·.contains (turnSite u k)) = true :=
    List.any_eq_true.mpr ⟨_,List.mem_filter.mpr ⟨hg,hitsDiscard⟩,by simpa using uh⟩
  rw [preparedSpatialCut_raw]
  change removeBroken masked (fusionGroups target H) _ = _
  unfold removeBroken
  rw [ite_eq_left remove]

/-- When a seam separates the two source columns, every failed E interval
loses its top crystal, so the surviving column passes D/E after the cut. -/
theorem halfCB_cross_cut_column {a x : Skeleton (HalfFour H positive)} (cb : HalfCB a)
    (k : Nat) (q : Fin 4) (front : Side.front.keeps q = true)
    (keep : Side.front.keeps (turnSite ⟨0,q⟩ k).q = true)
    (discard : ∀ v : Fin 4, Side.front.keeps v = true → v ≠ q → Side.front.keeps (turnSite ⟨0,v⟩ k).q = false)
    (cap : Nat) (core : ∀ z : Fin H, z.val < cap → a z q = x z (turnSite ⟨0,q⟩ k).q)
    (topA : ∀ z : Fin H, a z q = .C → z.val < cap)
    (topX : ∀ z : Fin H, x z (turnSite ⟨0,q⟩ k).q = .C → z.val < cap)
    (reads : ∀ p : Site 4, Grid.raw .empty a p = .C → Grid.raw .empty x (turnSite p k) = .C) :
    supportedColumn (columnProfile (preparedSpatialCut x .front) (turnSite ⟨0,q⟩ k).q) = true := by
  let target := (turnSite ⟨0,q⟩ k).q
  refine supportedColumn_after_transported_run_deletion q target cap
    (x := cutMask x .front) (a := a) ?_ topA ?_ (preparedSpatialCut_runDeletion x .front) ?_
  · intro z low
    simpa [cutMask,target,keep] using core z low
  · intro z crystal
    exact topX z (by simpa [cutMask,target,keep] using crystal)
  · intro notD lo top gap
    obtain ⟨g,hg,topIn,allCrystal⟩ := halfCB_failed_gap_in_crystal_group a cb front gap notD
    have frontCols : ∀ q : Fin 4, Side.front.keeps q = true →
      ∃ v : Fin 4, Side.front.keeps v = true ∧ v ≠ q := by decide +kernel
    obtain ⟨v,hv,neq⟩ := frontCols q front
    obtain ⟨z,otherIn,otherC⟩ := allCrystal v hv
    obtain ⟨f,hf,contains⟩ := half_group_single_fusion_component a (halfCB_standardHalf a cb) hg
      ⟨⟨top,q⟩,topIn,gap.crystal⟩
    have gone : Grid.raw .empty (preparedSpatialCut x .front) (turnSite ⟨z,v⟩ k) = .empty := by
      have mask : Grid.raw .empty (cutMask x .front) (turnSite ⟨z,v⟩ k) = .empty := by
        rw [cutMask_raw, show Side.front.keeps (turnSite ⟨z,v⟩ k).q = false from discard v hv neq]
        rfl
      rcases (preparedSpatialCut_runDeletion x .front).read (turnSite ⟨z,v⟩ k) with same | dead
      · exact same.trans mask
      · exact dead.2
    have blank := embedded_fusion_deleted k reads hf (contains _ topIn gap.crystal)
      (contains _ otherIn otherC) gone
    exact fun live => Role.noConfusion (blank.symm.trans live)

private theorem halfCBOrEmpty_cross_cut_column {a r x : Skeleton (HalfFour H positive)}
    (half : HalfCBOrEmpty a) (pref : ColumnPrefix r x) (k : Nat) (q : Fin 4)
    (origin : ∀ z (v : Fin 4), Side.front.keeps v = true → r z (turnSite ⟨0,v⟩ k).q = a z v)
    (front : Side.front.keeps q = true) (keep : Side.front.keeps (turnSite ⟨0,q⟩ k).q = true)
    (discard : ∀ v : Fin 4, Side.front.keeps v = true → v ≠ q → Side.front.keeps (turnSite ⟨0,v⟩ k).q = false) :
    supportedColumn (columnProfile (preparedSpatialCut x .front) (turnSite ⟨0,q⟩ k).q) = true := by
  let target := (turnSite ⟨0,q⟩ k).q
  obtain ⟨cap,_,below,contains⟩ := pref target
  have core (z : Fin H) (low : z.val < cap) : a z q = x z target :=
    (origin z q front).symm.trans (by simpa [low] using below z)
  have srcBound (z : Fin H) (crystal : a z q = .C) : z.val < cap := by
    apply Classical.byContradiction
    intro out
    exact Role.noConfusion (crystal.symm.trans ((origin z q front).symm.trans (by simpa [out] using below z)))
  rcases half with cb | empty
  · refine halfCB_cross_cut_column cb k q front keep discard cap core srcBound contains ?_
    intro p crystal
    obtain ⟨fit,fromFront⟩ := crystal_front (halfCB_standardHalf a cb) p.z p.q crystal
    have atA : a ⟨p.z,fit⟩ p.q = .C := by simpa [Grid.raw,fit] using crystal
    let v := (turnSite ⟨0,p.q⟩ k).q
    have atR : r ⟨p.z,fit⟩ v = .C := (origin _ _ fromFront).trans atA
    obtain ⟨h,_,read,_⟩ := pref v
    have low : p.z < h := by
      apply Classical.byContradiction
      intro notLow
      exact Role.noConfusion (atR.symm.trans (by simpa [notLow] using read ⟨p.z,fit⟩))
    have readsSame : r ⟨p.z,fit⟩ v = x ⟨p.z,fit⟩ v := by simpa [low] using read ⟨p.z,fit⟩
    have atX := readsSame.symm.trans atR
    change Grid.raw .empty x ⟨p.z,v⟩ = .C
    simpa [Grid.raw,fit] using atX
  · apply preparedSpatialCut_preserves_supportedColumn .front target keep
    unfold supportedColumn
    have absent : ((List.range H).find? (fun z =>
        (if fit : z < H then columnProfile x target ⟨z,fit⟩ else Role.empty) == Role.C)) = none := by
      apply List.find?_eq_none.mpr
      intro z hz hit
      have fit := List.mem_range.mp hz
      have crystal : x ⟨z,fit⟩ target = .C := by simpa [columnProfile,fit] using hit
      exact Role.noConfusion ((empty ⟨z,fit⟩ q).symm.trans ((core ⟨z,fit⟩ (contains _ crystal)).trans crystal))
    change (match (List.range H).find? (fun z =>
      (if fit : z < H then columnProfile x target ⟨z,fit⟩ else Role.empty) == Role.C) with
      | none => true | some _ => _) = true
    rw [absent]

/-- A one-quadrant change of seam separates the two columns of both sources. -/
theorem cut_front_cbDecomp_cross_one {a b x : Skeleton (HalfFour H positive)}
    (left : HalfCBOrEmpty a) (right : HalfCBOrEmpty b) (valid : A x)
    (pref : ColumnPrefix (rotate (mergeHalves a (rotate b 2)) 1) x) :
    HalfCBOrEmpty (cut spatial x .front) := by
  let r := rotate (mergeHalves a (rotate b 2)) 1
  have readA (z : Fin H) (v : Fin 4) (front : Side.front.keeps v = true) :
      r z (turnSite ⟨0,v⟩ 1).q = a z v := by
    have casesFront : ∀ v : Fin 4, Side.front.keeps v = true → v = 0 ∨ v = 1 := by decide +kernel
    rcases casesFront v front with rfl | rfl <;>
      simp [r,rotate,mergeHalves,Side.keeps,turnSite,turnCol,HalfFour]
  have readB (z : Fin H) (v : Fin 4) (front : Side.front.keeps v = true) :
      r z (turnSite ⟨0,v⟩ 3).q = b z v := by
    have casesFront : ∀ v : Fin 4, Side.front.keeps v = true → v = 0 ∨ v = 1 := by decide +kernel
    rcases casesFront v front with rfl | rfl <;>
      simp [r,rotate,mergeHalves,Side.keeps,turnSite,turnCol,HalfFour,show (3 : Fin 4).val = 3 by decide]
  have discardA : ∀ v : Fin 4, Side.front.keeps v = true → v ≠ 0 →
      Side.front.keeps (turnSite ⟨0,v⟩ 1).q = false := by decide +kernel
  have discardB : ∀ v : Fin 4, Side.front.keeps v = true → v ≠ 1 →
      Side.front.keeps (turnSite ⟨0,v⟩ 3).q = false := by decide +kernel
  have first := halfCBOrEmpty_cross_cut_column right pref 3 1 readB rfl rfl discardB
  have second := halfCBOrEmpty_cross_cut_column left pref 1 0 readA rfl rfl discardA
  apply cut_front_halfCB_of_column_checks valid
  intro q front
  have casesFront : ∀ v : Fin 4, Side.front.keeps v = true → v = 0 ∨ v = 1 := by decide +kernel
  rcases casesFront q front with rfl | rfl
  · exact first
  · exact second

private theorem rotate_join_two (a b : Skeleton (HalfFour H positive)) :
    rotate (mergeHalves a (rotate b 2)) 2 = mergeHalves b (rotate a 2) := by
  funext z q
  have outlets : ∀ q : Fin 4, Side.front.keeps (unturnCol (c := HalfFour 1 (by decide)) q 2) =
      !Side.front.keeps q := by decide +kernel
  change mergeHalves a (rotate b 2) z (unturnCol q 2) = _
  unfold mergeHalves
  have flipped : Side.front.keeps (unturnCol (c := HalfFour H positive) q 2) =
      !Side.front.keeps q := outlets q
  rw [flipped]
  have reads : rotate b 2 z (unturnCol q 2) = b z q :=
    congrFun (congrFun (rotate_cancel b 2) z) q
  rw [reads]
  cases Side.front.keeps q <;> rfl

private theorem rotate_four_compose (x : Skeleton (HalfFour H positive)) (a b : Nat) :
    rotate (rotate x a) b = rotate x (a+b) := by
  funext z q
  unfold rotate
  congr 1
  apply Fin.ext
  have bound : q.val < 4 := q.isLt
  change (((q.val + 4 - b % 4) % 4) + 4 - a % 4) % 4 = (q.val + 4 - (a + b) % 4) % 4
  omega

private theorem rotate_eq_turn_residue (x : Skeleton (HalfFour H positive)) (k : Nat) :
    rotate x k = rotate x (k % 4) := by
  funext z q
  unfold rotate
  congr 1
  apply Fin.ext
  change (q.val + 4 - k % 4) % 4 = (q.val + 4 - (k % 4) % 4) % 4
  rw [Nat.mod_mod]

/-- A seam at either odd rotation separates the two columns of each source. -/
theorem cut_front_cbDecomp_cross {a b x : Skeleton (HalfFour H positive)} {k : Nat}
    (left : HalfCBOrEmpty a) (right : HalfCBOrEmpty b) (valid : A x)
    (pref : ColumnPrefix (rotate (mergeHalves a (rotate b 2)) k) x)
    (cross : k % 4 = 1 ∨ k % 4 = 3) : HalfCBOrEmpty (cut spatial x .front) := by
  rw [rotate_eq_turn_residue] at pref
  rcases cross with one | three
  · rw [one] at pref
    exact cut_front_cbDecomp_cross_one left right valid pref
  · rw [three] at pref
    rw [← show rotate (rotate (mergeHalves a (rotate b 2)) 2) 1 =
      rotate (mergeHalves a (rotate b 2)) 3 from rotate_four_compose _ 2 1, rotate_join_two] at pref
    exact cut_front_cbDecomp_cross_one right left valid pref

/-- A same-axis cut is in C_B whenever every retained column already passes
D/E or the cut removes the top crystal of each of its failed intervals. -/
theorem cut_front_cbDecomp_same_zero_of_deleted_failures
    {a b x : Skeleton (HalfFour H positive)} (valid : A x)
    (pref : ColumnPrefix (mergeHalves a (rotate b 2)) x)
    (pass : ∀ q : Fin 4, Side.front.keeps q = true →
      supportedColumn (columnProfile a q) = true ∨
      (supportedColumnD (columnProfile a q) = false → ∀ lo top, HalfEFailure a q lo top →
        Grid.raw .empty (preparedSpatialCut x .front) ⟨top,q⟩ ≠ .C)) :
    HalfCBOrEmpty (cut spatial x .front) := by
  apply cut_front_halfCB_of_column_checks valid
  intro q front
  obtain ⟨cap,_,reads,highX⟩ := pref q
  have readsA (z : Fin H) : a z q = if z.val < cap then x z q else .empty := by
    simpa [mergeHalves,front] using reads z
  have core (z : Fin H) (low : z.val < cap) : a z q = x z q := by
    simpa [low] using readsA z
  have highA (z : Fin H) (crystal : a z q = .C) : z.val < cap := by
    apply Classical.byContradiction
    intro off
    exact Role.noConfusion (crystal.symm.trans (by simpa [off] using readsA z))
  rcases pass q front with direct | deleted
  · have same := supportedColumn_tail_invariant cap core highA highX
    exact preparedSpatialCut_preserves_supportedColumn .front q front (same.symm.trans direct)
  · refine supportedColumn_after_transported_run_deletion q q cap (x := cutMask x .front) (a := a)
      ?_ highA ?_ (preparedSpatialCut_runDeletion x .front) deleted
    · intro z low
      simpa [cutMask,front] using core z low
    · intro z crystal
      exact highX z (by simpa [cutMask,front] using crystal)

/-- For the remaining even seam it is enough to handle the front source in its
unrotated orientation. The other cases already follow from the arbitrary-height model. -/
theorem cut_front_cbDecomp_of_same_axis {positive : 0 < H}
    (sameAxis : ∀ {a b x : Skeleton (HalfFour H positive)}, HalfCBOrEmpty a → HalfCBOrEmpty b →
      A x → ColumnPrefix (mergeHalves a (rotate b 2)) x → HalfCBOrEmpty (cut spatial x .front))
    (x : Skeleton (HalfFour H positive)) (valid : A x) (decomp : CBDecomp x) :
    HalfCBOrEmpty (cut spatial x .front) := by
  obtain ⟨r,prefixRX,columns | joined⟩ := decomp
  · have coreA : A r := fun q => (Bool.and_eq_true_iff.mp (columns q)).1
    have all (q : Fin 4) : columnB (columnProfile x q) = true :=
      (columnB_eq_of_columnPrefix prefixRX coreA valid q).symm.trans (columns q)
    exact halfCBOrEmpty_cut_front_of_allColumnsB all (spatialF_settleUpperPins _)
  · obtain ⟨k,a,b,left,right,rfl⟩ := joined
    by_cases crossed : k % 4 = 1 ∨ k % 4 = 3
    · exact cut_front_cbDecomp_cross left right valid prefixRX crossed
    · rw [rotate_eq_turn_residue] at prefixRX
      have eq : k % 4 = 0 ∨ k % 4 = 2 := by omega
      rcases eq with zero | two
      · rw [zero,rotate_zero] at prefixRX
        exact sameAxis left right valid prefixRX
      · rw [two,rotate_join_two] at prefixRX
        exact sameAxis right left valid prefixRX

private theorem turnSite_zero (p : Site 4) : turnSite p 0 = p := by
  obtain ⟨z,q⟩ := p
  have same : turnCol (c := HalfFour 1 (by decide)) q 0 = q := by
    apply Fin.ext
    change (q.val + 0 % 4) % 4 = q.val
    simp [Nat.mod_eq_of_lt q.isLt]
  exact congrArg (fun q => Site.mk z q) same

/-- The same-axis case where a failed interval loses its top crystal. All
other failed intervals share its fusion component and lose their tops too. -/
theorem cut_front_cbDecomp_same_zero_of_removed_group
    {a b x : Skeleton (HalfFour H positive)} (cb : HalfCB a) (valid : A x)
    (pref : ColumnPrefix (mergeHalves a (rotate b 2)) x)
    {q : Fin 4} (front : Side.front.keeps q = true) {lo top : Nat}
    (gap : HalfEFailure a q lo top) (notD : supportedColumnD (columnProfile a q) = false)
    (gone : Grid.raw .empty (preparedSpatialCut x .front) ⟨top,q⟩ = .empty) :
    HalfCBOrEmpty (cut spatial x .front) := by
  have reads (p : Site 4) (crystal : Grid.raw .empty a p = .C) :
      Grid.raw .empty x (turnSite p 0) = .C := by
    obtain ⟨fit,kept⟩ := crystal_front (halfCB_standardHalf a cb) p.z p.q crystal
    have atA : a ⟨p.z,fit⟩ p.q = .C := by simpa [Grid.raw,fit] using crystal
    have atJoin : Grid.raw .empty (mergeHalves a (rotate b 2)) p = .C := by
      rcases p with ⟨z,w⟩
      simpa [Grid.raw,fit,mergeHalves,kept] using atA
    rw [turnSite_zero, columnPrefix_keeps pref p (by simp [atJoin]),atJoin]
  apply cut_front_cbDecomp_same_zero_of_deleted_failures valid pref
  intro w kept
  apply Or.inr
  intro dW lower tip failing
  obtain ⟨g,hg,head,next⟩ := halfCB_failed_gaps_share_group a cb front kept gap failing notD dW
  obtain ⟨f,hf,contains⟩ := half_group_single_fusion_component a (halfCB_standardHalf a cb) hg
    ⟨⟨top,q⟩,head,gap.crystal⟩
  have blank := embedded_fusion_deleted 0 reads hf (contains _ next failing.crystal)
    (contains _ head gap.crystal) (by simpa only [turnSite_zero] using gone)
  rw [turnSite_zero] at blank
  exact fun live => Role.noConfusion (blank.symm.trans live)

/-- Only the even seam retaining the top of a failed interval remains to be
handled by a lift of the prepared half. -/
theorem cut_front_cbDecomp_of_retained_failure {positive : 0 < H}
    (retainCase : ∀ {a b x : Skeleton (HalfFour H positive)}, HalfCB a → HalfCBOrEmpty b → A x →
      ColumnPrefix (mergeHalves a (rotate b 2)) x →
      (∃ q : Fin 4, Side.front.keeps q = true ∧ supportedColumnD (columnProfile a q) = false ∧
        ∃ lo top, HalfEFailure a q lo top ∧ Grid.raw .empty (preparedSpatialCut x .front) ⟨top,q⟩ = .C) →
      HalfCBOrEmpty (cut spatial x .front))
    (x : Skeleton (HalfFour H positive)) (valid : A x) (decomp : CBDecomp x) :
    HalfCBOrEmpty (cut spatial x .front) := by
  apply cut_front_cbDecomp_of_same_axis _ x valid decomp
  intro a b y left right rules pref
  by_cases removed : ∃ q : Fin 4, Side.front.keeps q = true ∧
      supportedColumnD (columnProfile a q) = false ∧
      ∃ lo top, HalfEFailure a q lo top ∧ Grid.raw .empty (preparedSpatialCut y .front) ⟨top,q⟩ = .empty
  · obtain ⟨q,front,notD,lo,top,gap,gone⟩ := removed
    rcases left with cb | empty
    · exact cut_front_cbDecomp_same_zero_of_removed_group cb rules pref front gap notD gone
    · have blank : Grid.raw .empty a ⟨top,q⟩ = .empty := by simp [Grid.raw,gap.fits,empty]
      exact (Role.noConfusion (blank.symm.trans gap.crystal) : False).elim
  · by_cases surviving : ∃ q : Fin 4, Side.front.keeps q = true ∧
      supportedColumnD (columnProfile a q) = false ∧
      ∃ lo top, HalfEFailure a q lo top ∧ Grid.raw .empty (preparedSpatialCut y .front) ⟨top,q⟩ = .C
    · rcases left with cb | empty
      · exact retainCase cb right rules pref surviving
      · obtain ⟨q,_,_,lo,top,gap,_⟩ := surviving
        have blank : Grid.raw .empty a ⟨top,q⟩ = .empty := by simp [Grid.raw,gap.fits,empty]
        exact (Role.noConfusion (blank.symm.trans gap.crystal) : False).elim
    · apply cut_front_cbDecomp_same_zero_of_deleted_failures rules pref
      intro q kept
      exact Or.inr (fun notD lo top gap live => surviving ⟨q,kept,notD,lo,top,gap,live⟩)

private theorem front_prefix_of_join {a b x : Skeleton (HalfFour H positive)} (half : StandardHalf a)
    (pref : ColumnPrefix (mergeHalves a (rotate b 2)) x) : ColumnPrefix a (cutMask x .front) := by
  intro q
  obtain ⟨cap,bound,reads,crystals⟩ := pref q
  cases keep : Side.front.keeps q
  · have off : 2 ≤ q.val := by
      apply Nat.le_of_not_lt
      intro lt
      have yes : Side.front.keeps q = true := by simp [Side.keeps,lt]
      exact Bool.noConfusion (keep.symm.trans yes)
    exact ⟨0,Nat.zero_le _,fun z => by simp [half.2 z q off],
      fun z crystal => by simp [cutMask,keep] at crystal⟩
  · exact ⟨cap,bound,fun z => by simpa [mergeHalves,cutMask,keep] using reads z,
      fun z crystal => crystals z (by simpa [cutMask,keep] using crystal)⟩

/-- A two-column ordinary pair may be moved past an empty band before gravity. -/
def EmptyBandLiftLaw (H : Nat) (positive : 0 < H) : Prop :=
  ∀ (y : Skeleton (HalfFour H positive)) (r s : Nat),
    (∀ z q, 2 ≤ q.val → y z q = .empty) → r < s → s < H →
    (∀ q, Side.front.keeps q = true → Grid.raw .empty y ⟨r,q⟩ = .N) →
    (∀ z, r < z → z ≤ s → ∀ q, Side.front.keeps q = true → Grid.raw .empty y ⟨z,q⟩ = .empty) →
    spatialF (liftOrdinaryPair y r s) = spatialF y

/-- Lift the settled source's B preimage through the enlarged tail and through
whole-run crystal deletion. The empty-band law identifies its cut endpoint. -/
theorem cut_front_cbDecomp_of_empty_band_lift {positive : 0 < H}
    (settles : EmptyBandLiftLaw H positive)
    (x : Skeleton (HalfFour H positive)) (valid : A x) (decomp : CBDecomp x) :
    HalfCBOrEmpty (cut spatial x .front) := by
  apply cut_front_cbDecomp_of_retained_failure _ x valid decomp
  intro a b target cb _ rules pref failure
  obtain ⟨q,front,notD,lo,top,gap,_⟩ := failure
  obtain ⟨r,s,drop,roof,row,band,left,right⟩ := halfCB_inverse_lift_of_failure a cb front gap notD
  let masked := cutMask target .front
  let y := preparedSpatialCut target .front
  let lifted := liftOrdinaryPair y r s
  have half := halfCB_standardHalf a cb
  have frontPref : ColumnPrefix a masked := front_prefix_of_join half pref
  have maskRoof (v : Fin 4) (kept : Side.front.keeps v = true) :
      ∃ z : Fin H, s < z.val ∧ masked z v = .C := by
    obtain ⟨z,above,crystal⟩ := roof v kept
    have rawC : Grid.raw .empty a ⟨z.val,v⟩ = .C := by simp [Grid.raw,z.isLt,crystal]
    have before := columnPrefix_keeps frontPref (⟨z.val,v⟩ : Site 4) (by simp [rawC])
    exact ⟨z,above,by simpa [Grid.raw,z.isLt] using before.trans rawC⟩
  have fit : s < H := by obtain ⟨z,high,_⟩ := roof 0 (show Side.front.keeps (0 : Fin 4) = true by decide); exact Nat.lt_trans high z.isLt
  have agree (z : Nat) (low : z ≤ s) (v : Fin 4) (kept : Side.front.keeps v = true) :
      Grid.raw .empty masked ⟨z,v⟩ = Grid.raw .empty a ⟨z,v⟩ := by
    obtain ⟨cap,_,read,crystals⟩ := frontPref v
    obtain ⟨c,high,crystal⟩ := maskRoof v kept
    have cover := crystals c crystal
    have within : z < H := by omega
    have eq := read ⟨z,within⟩
    simpa [Grid.raw,within,show z < cap by omega] using eq.symm
  have maskedRow : ∀ v, Side.front.keeps v = true → Grid.raw .empty masked ⟨r,v⟩ = .N :=
    fun v kept => (agree r (Nat.le_of_lt drop) v kept).trans (row v kept)
  have maskedBand : ∀ z, r < z → z ≤ s → ∀ v, Side.front.keeps v = true → Grid.raw .empty masked ⟨z,v⟩ = .empty :=
    fun z lower upper v kept => (agree z upper v kept).trans (band z lower upper v kept)
  have deletion := preparedSpatialCut_runDeletion target .front
  have same (z : Nat) (v : Fin 4) (nonC : Grid.raw .empty masked ⟨z,v⟩ ≠ .C) :
      Grid.raw .empty y ⟨z,v⟩ = Grid.raw .empty masked ⟨z,v⟩ := by
    rcases deletion.read ⟨z,v⟩ with same | deleted
    · exact same
    · exact (nonC deleted.1).elim
  have yRow : ∀ v, Side.front.keeps v = true → Grid.raw .empty y ⟨r,v⟩ = .N := by
    intro v kept
    have value := maskedRow v kept
    exact (same r v (fun crystal => Role.noConfusion (value.symm.trans crystal))).trans value
  have yBand : ∀ z, r < z → z ≤ s → ∀ v, Side.front.keeps v = true → Grid.raw .empty y ⟨z,v⟩ = .empty := by
    intro z low high v kept
    have value := maskedBand z low high v kept
    exact (same z v (fun crystal => Role.noConfusion (value.symm.trans crystal))).trans value
  have confined (z : Fin H) (v : Fin 4) (outside : 2 ≤ v.val) : y z v = .empty := by
    have off : Side.front.keeps v = false := by simpa [Side.keeps] using Nat.not_lt.mpr outside
    have blank : Grid.raw .empty masked ⟨z.val,v⟩ = .empty := by
      simp [masked,Grid.raw,z.isLt,cutMask,off]
    have remains := (same z.val v (fun crystal => Role.noConfusion (blank.symm.trans crystal))).trans blank
    simpa [Grid.raw,z.isLt] using remains
  have liftHalf : StandardHalf lifted := by
    refine ⟨⟨⟨s,fit⟩,0,?_⟩,?_⟩
    · simp [lifted,liftOrdinaryPair,spatial]
    · intro z v outside
      have off : ¬ v.val < 2 := by omega
      simp [lifted,liftOrdinaryPair,off,confined z v outside]
  obtain ⟨validLift,leftLift,rightLift⟩ := liftOrdinaryPair_prefix_B frontPref (cutMask_front_A rules)
    drop maskRoof half left right
  have liftDel := crystalRunDeletion_liftOrdinaryPair deletion drop fit maskedRow
    (fun v kept => maskedBand s drop (Nat.le_refl _) v kept)
  have pins := ((admissible_iff_column_rules _).mp validLift).2.1
  have pinLift : Q lifted := crystalRunDeletion_pinPrefix liftDel pins
  have clean := settleUpperPins_standardHalf lifted pinLift liftHalf
  have check := columnB_delete_fusion_components liftDel validLift
  refine Or.inl ⟨settleUpperPins lifted,clean,check 0 leftLift,check 1 rightLift,?_⟩
  rw [spatialF_settleUpperPins,cut_eq_spatialF_preparedSpatialCut]
  exact settles y r s confined drop fit yRow yBand

/-- The arbitrary-height half criterion follows from the empty-band lift law. -/
theorem four_half_make_iff_arb_of_empty_band_lift {positive : 0 < H}
    (settles : EmptyBandLiftLaw H positive) (x : Skeleton (HalfFour H positive)) (half : StandardHalf x) :
    SpatialMake x ↔ acceptsHalfArb x = true :=
  four_half_make_iff_arb_of_cut_closure (cut_closure_of_front (cut_front_cbDecomp_of_empty_band_lift settles))
    halfCB_implies_acceptsHalfArb x half

/-- Front cutting a decomposed grid preserves a half certificate, including empty output. -/
theorem cut_front_cbDecomp_in_halfCB {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (valid : A x) (decomp : CBDecomp x) : HalfCBOrEmpty (cut spatial x .front) :=
  cut_front_cbDecomp_of_empty_band_lift spatialF_liftOrdinaryPair_of_empty_band x valid decomp

/-- Manufacturing preserves the crystal-complete prefix decomposition. -/
theorem spatialMake_cbDecomp {positive : 0 < H} {x : Skeleton (HalfFour H positive)}
    (made : SpatialMake x) : CBDecomp x :=
  spatialMake_cbDecomp_of_cut_closure (cut_closure_of_front cut_front_cbDecomp_in_halfCB) made

/-- A manufactured input yields certified halves on both outlets after orientation. -/
theorem spatialMake_cut_in_halfCB {positive : 0 < H} {x : Skeleton (HalfFour H positive)}
    (made : SpatialMake x) :
    HalfCBOrEmpty (cut spatial x .front) ∧ HalfCBOrEmpty (rotate (cut spatial x .back) 2) :=
  cut_closure_of_front cut_front_cbDecomp_in_halfCB x (spatialMake_implies_A x made) (spatialMake_cbDecomp made)

/-- The two-candidate test decides manufacturing for standard halves at any height. -/
theorem four_half_make_iff_arb {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (half : StandardHalf x) : SpatialMake x ↔ acceptsHalfArb x = true :=
  four_half_make_iff_arb_of_empty_band_lift spatialF_liftOrdinaryPair_of_empty_band x half

/-- The half criterion also decides manufacturing of fully labelled targets. -/
theorem make_four_half_iff_arb {positive : 0 < H} (x : Shape (HalfFour H positive))
    (half : StandardHalf (erase x)) : Make x ↔ acceptsHalfArb (erase x) = true :=
  (make_iff_spatialMake x).trans (four_half_make_iff_arb (erase x) half)

/-- Condition B is necessary and sufficient with a full ordinary pillar in q1. -/
theorem supportedColumn_iff_spatialMake_withPillar {positive : 0 < H} (col : Fin H → Role) :
    SpatialMake (withPillar positive col 1) ↔ columnB col = true := by
  constructor
  · intro made
    let x := withPillar positive col 1
    have half : StandardHalf x := ⟨made_nonempty made, by
      intro z q bound
      have away0 : q ≠ 0 := by
        intro eq
        have val := congrArg Fin.val eq
        change q.val = 0 at val
        omega
      have away1 : q ≠ 1 := by
        intro eq
        have val := congrArg Fin.val eq
        change q.val = 1 at val
        omega
      simp [x,withPillar,withHelper,away0,away1]⟩
    have accepted := (four_half_make_iff_arb x half).mp made
    have plain : ∀ z, x z 1 ≠ .C := by simp [x,withPillar,withHelper]
    exact (columnB_of_acceptsHalfArb_of_crystalFree_column x accepted (Or.inr plain)).1
  · intro accepts
    exact supportedColumn_spatialMake col (Bool.and_eq_true_iff.mp accepts).1 (Bool.and_eq_true_iff.mp accepts).2

/-- The same column criterion holds with the pillar on the other side. -/
theorem supportedColumn_iff_spatialMake_withPillar_right {positive : 0 < H} (col : Fin H → Role) :
    SpatialMake (withPillar positive col 3) ↔ columnB col = true := by
  constructor
  · intro made
    let x := rotate (withPillar positive col 3) 1
    have left (z : Fin H) : x z 0 = .N := rfl
    have right (z : Fin H) : x z 1 = col z := by
      simp [x,rotate,withPillar,withHelper]
    have clear (z : Fin H) : x z 2 = .empty ∧ x z 3 = .empty := by
      simp [x,rotate,withPillar,withHelper,Fin.ext_iff,
        show (3 : Fin 4).val = 3 by decide]
    have material : NonemptyGrid spatial x := ⟨⟨0,positive⟩,0,by change x ⟨0,positive⟩ 0 ≠ .empty; rw [left]; decide⟩
    have rotated : SpatialMake x := .unary (.rotate 1) made material
    have half : StandardHalf x := ⟨material,by
      intro z q bound
      have cases : q = 2 ∨ q = 3 :=
        (show ∀ t : Fin 4, 2 ≤ t.val → t = 2 ∨ t = 3 by decide) q bound
      rcases cases with rfl | rfl
      · exact (clear z).1
      · exact (clear z).2⟩
    have accepted := (four_half_make_iff_arb x half).mp rotated
    have plain : ∀ z, x z 0 ≠ .C := by simp [left]
    have reads : columnProfile x 1 = col := funext right
    simpa only [reads] using (columnB_of_acceptsHalfArb_of_crystalFree_column x accepted (Or.inl plain)).2
  · intro accepts
    exact supportedColumn_spatialMake_right col (Bool.and_eq_true_iff.mp accepts).1 (Bool.and_eq_true_iff.mp accepts).2

end TMAM
