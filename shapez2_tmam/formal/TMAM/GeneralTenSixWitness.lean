import TMAM.SixFourStripConstruction

namespace TMAM

@[reducible] def tenSix : Config := ⟨10, 6, by decide, by decide⟩

private def roleOfTenSix : Char → Role
  | 'N' => .N
  | 'C' => .C
  | 'P' => .P
  | _ => .empty

-- Encode row literals once, so replay uses bit lookups for cell reads.
syntax "rows10% " "[" str,* "]" : term

macro_rules
  | `(rows10% [$rows:str,*]) => do
    let coded : Array (Lean.TSyntax `term) := rows.getElems.map fun s =>
      let bits := s.getString.toList.foldr (fun ch rest =>
        let v := if ch = 'N' then 1 else if ch = 'P' then 2 else if ch = 'C' then 3 else 0
        4 * rest + v) 0
      Lean.quote bits
    `([$[$coded],*])

private def tenSixGrid (rows : List Nat) : Skeleton tenSix := fun z q =>
  match ((rows[z.val]?.getD 0) >>> (2*q.val)) &&& 3 with
  | 1 => .N
  | 2 => .P
  | 3 => .C
  | _ => .empty

/-- The two crystals at the top straddle the front seam. -/
def tenSixPreCut : Skeleton tenSix :=
  tenSixGrid (rows10% ["N...NN", ".....N", "CNNNCN", "C.N.CN", "CNN.NN", "...NCC"])

private def tenSixCutResult : Skeleton tenSix :=
  tenSixGrid (rows10% ["N...N", "", "CNNNC", "C.NNC", "CNN.N"])

private theorem grid_ext10 {a b : Skeleton tenSix}
    (eq : ∀ z q, a z q = b z q) : a = b := funext fun z => funext (eq z)

/-- The occupied rows satisfy all four admissibility conditions. -/
theorem tenSixPreCut_A : A tenSixPreCut := by
  unfold A
  decide +kernel

/-- Before the cut, the suspended groups and the top ordinary cell are stationary. -/
theorem tenSixPreCut_stable : Stable tenSixPreCut := grid_ext10 (by decide +kernel)

/-- The top ordinary cell lands at row three when the two seam crystals break. -/
theorem tenSix_cut_eq : cut spatial tenSixPreCut .front = tenSixCutResult :=
  grid_ext10 (by decide +kernel)

/-- The output contains a suspended group that falls on a second settlement. -/
theorem tenSix_cut_not_stable : ¬ Stable (cut spatial tenSixPreCut .front) := by
  rw [tenSix_cut_eq]
  intro fixed
  have differs : spatialF tenSixCutResult 2 0 ≠ tenSixCutResult 2 0 := by decide +kernel
  exact differs (congrArg (fun x : Skeleton tenSix => x 2 0) fixed)

/-- The front half still contains the foot in column zero. -/
theorem tenSix_cut_nonempty : NonemptyGrid spatial (cut spatial tenSixPreCut .front) := by
  rw [tenSix_cut_eq]
  exact ⟨0,0,by decide⟩

private inductive TenSixOp
  | solid
  | packed
  | unary (op : Unary) (input : Nat)
  | binary (op : Binary) (left right : Nat)

private structure TenSixStep where
  op : TenSixOp
  rows : List Nat

private abbrev TenSixOrigins := List (Site 10 × Site 10)

-- Traverse the settlement before comparing cells, so each cell uses the same placement list.
private def withOrigins (k : TenSixOrigins → Bool) : TenSixOrigins → Bool
  | [] => k []
  | (⟨dz,dq⟩,⟨sz,sq⟩) :: rest => withOrigins (fun xs => k ((⟨dz,dq⟩,⟨sz,sq⟩) :: xs)) rest

private theorem withOrigins_eq (k : TenSixOrigins → Bool) (xs : TenSixOrigins) : withOrigins k xs = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨⟨dz,dq⟩,⟨sz,sq⟩⟩ := head
    exact ih _

private def tenSixSame (x y : Skeleton tenSix) : Bool :=
  (List.finRange 6).all fun z => (List.finRange 10).all fun q => x z q == y z q

private theorem tenSixSame_eq {x y : Skeleton tenSix} (check : tenSixSame x y = true) : x = y :=
  grid_ext10 fun z q => beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp check z (by simp)) q (by simp))

private def withSettlement (raw : Raw 10 Role) (height : Nat) (fusion : List (Group 10))
    (k : Skeleton tenSix → Bool) : Bool :=
  withOrigins (fun origins => k (fun z q => select .empty raw origins ⟨z.val,q⟩)) (settlement raw height fusion)

private theorem withSettlement_eq (raw : Raw 10 Role) (height : Nat) (fusion : List (Group 10))
    (k : Skeleton tenSix → Bool) : withSettlement raw height fusion k = k (collapse tenSix .empty id raw height fusion) :=
  withOrigins_eq _ _

private def withCut (x : Skeleton tenSix) (side : Side) (k : Skeleton tenSix → Bool) : Bool :=
  let raw := Grid.raw Role.empty x
  withSettlement (fun p => if side.keeps p.q then raw p else .empty) 6 (fusionGroups raw 6) k

private theorem withCut_eq (x : Skeleton tenSix) (side : Side) (k : Skeleton tenSix → Bool) :
    withCut x side k = k (cut spatial x side) := withSettlement_eq _ _ _ _

private def tenSixUnaryCheck (op : Unary) (x y : Skeleton tenSix) : Bool :=
  match op with
  | .cut side => withCut x side (tenSixSame · y)
  | _ => tenSixSame (op.apply spatial x) y

private def tenSixBinaryCheck (op : Binary) (x y z : Skeleton tenSix) : Bool :=
  match op with
  | .stack => withSettlement (stackInput spatial x y) 13 [] (tenSixSame · z)
  | .swap .front => withCut x .front (fun left => withCut y .back (fun right => tenSixSame (mergeHalves left right) z))
  | .swap .back => withCut y .front (fun left => withCut x .back (fun right => tenSixSame (mergeHalves left right) z))

private theorem tenSixUnary_eq (op : Unary) (x y : Skeleton tenSix) (pass : tenSixUnaryCheck op x y = true) :
    op.apply spatial x = y := by
  cases op <;> apply tenSixSame_eq
  all_goals simpa only [tenSixUnaryCheck, withCut_eq, Unary.apply] using pass

private theorem tenSixBinary_eq (op : Binary) (x y z : Skeleton tenSix) (pass : tenSixBinaryCheck op x y z = true) :
    op.apply spatial x y = z := by
  cases op with
  | stack => exact tenSixSame_eq (by simpa only [tenSixBinaryCheck,withSettlement_eq,Binary.apply,stack,spatial] using pass)
  | swap side =>
    cases side <;> apply tenSixSame_eq <;> simpa only [tenSixBinaryCheck,withCut_eq,Binary.apply,swap] using pass

private def tenSixFits (prev : List TenSixStep) (step : TenSixStep) : Prop :=
  let out := tenSixGrid step.rows
  let input := fun i => tenSixGrid ((prev[i]?).map TenSixStep.rows |>.getD [])
  NonemptyGrid spatial out ∧ match step.op with
  | .solid =>
    (∀ z q, 0 < z.val → out z q ≠ .empty → out ⟨z.val-1, by omega⟩ q ≠ .empty) ∧
    (∀ z q, out z q ≠ .C)
  | .packed => ∃ top : Fin 6,
    (∀ z q, z.val ≤ top.val → out z q = .N ∨ out z q = .C) ∧
    (∀ z q, top.val < z.val → out z q = .empty)
  | .unary op a => a < prev.length ∧ tenSixUnaryCheck op (input a) out = true
  | .binary op a b => a < prev.length ∧ b < prev.length ∧
    tenSixBinaryCheck op (input a) (input b) out = true

private instance (prev : List TenSixStep) (step : TenSixStep) : Decidable (tenSixFits prev step) := by
  obtain ⟨op,rows⟩ := step
  cases op <;> simp only [tenSixFits, NonemptyGrid] <;> infer_instance

private theorem tenSixFits_sound (prev : List TenSixStep) (step : TenSixStep)
    (made : ∀ a ∈ prev, SpatialMake (tenSixGrid a.rows)) (fits : tenSixFits prev step) :
    SpatialMake (tenSixGrid step.rows) := by
  have input (i : Nat) (fit : i < prev.length) :
      SpatialMake (tenSixGrid ((prev[i]?).map TenSixStep.rows |>.getD [])) := by
    rw [List.getElem?_eq_getElem fit]
    exact made _ (List.getElem_mem _)
  obtain ⟨live,test⟩ := fits
  cases e : step.op <;> rw [e] at test
  case solid =>
    apply crystal_free_make_of_grounded _ _ _ live
    · exact solid_columns_grounded _ test.1
    · exact test.2
  case packed =>
    obtain ⟨top, packed, above⟩ := test
    exact strip_make_rectangular _ top packed above
  case unary op i =>
    have eq := tenSixUnary_eq op _ _ test.2
    exact eq ▸ MakeWith.unary op (input i test.1) (eq.symm ▸ live)
  case binary op a b =>
    have eq := tenSixBinary_eq op _ _ _ test.2.2
    exact eq ▸ MakeWith.binary op (input a test.1) (input b test.2.1) (eq.symm ▸ live)

private def tenSixCheck (prev : List TenSixStep) : List TenSixStep → Bool
  | [] => true
  | step :: todo => decide (tenSixFits prev step) && tenSixCheck (prev ++ [step]) todo

private theorem tenSixCheck_sound (prev todo : List TenSixStep)
    (made : ∀ step ∈ prev, SpatialMake (tenSixGrid step.rows)) (check : tenSixCheck prev todo = true) :
    ∀ step ∈ prev ++ todo, SpatialMake (tenSixGrid step.rows) := by
  induction todo generalizing prev with
  | nil => simpa using made
  | cons step todo ih =>
    obtain ⟨fits,rest⟩ := Bool.and_eq_true_iff.mp check
    have next (s : TenSixStep) (mem : s ∈ prev ++ [step]) : SpatialMake (tenSixGrid s.rows) := by
      rcases List.mem_append.mp mem with old | new
      · exact made s old
      · have eq := List.mem_singleton.mp new
        exact eq.symm ▸ tenSixFits_sound prev step made (of_decide_eq_true fits)
    simpa only [List.append_assoc, List.singleton_append] using ih (prev ++ [step]) next rest

/-- The column donors, scaffold transfers and final independent pillar, in topological order. -/
private def tenSixTrace : List TenSixStep := [
  ⟨.packed, (rows10% ["NNNNCNNNNN", "NNNNNNNNNN", "NNNNCNNNNN", "NNNNCNNNNN", "NNNNCNNNNN"])⟩,
  ⟨.unary (.cut .front) 0, (rows10% ["NNNNC", "NNNNN", "NNNNC", "NNNNC", "NNNNC"])⟩,
  ⟨.unary (.rotate 6) 1, (rows10% ["C.....NNNN", "N.....NNNN", "C.....NNNN", "C.....NNNN", "C.....NNNN"])⟩,
  ⟨.unary (.cut .front) 2, (rows10% ["C", "N", "C", "C", "C"])⟩,
  ⟨.solid, (rows10% [".........N", ".........P", ".........N", ".........N", ".........N", ".........N"])⟩,
  ⟨.binary (.swap .front) 3 4, (rows10% ["C........N", "N........P", "C........N", "C........N", "C........N", ".........N"])⟩,
  ⟨.unary (.rotate 4) 5, (rows10% ["...NC", "...PN", "...NC", "...NC", "...NC", "...N"])⟩,
  ⟨.packed, (rows10% ["NNNCCNNNNN"])⟩,
  ⟨.unary (.cut .front) 7, (rows10% ["NNNCC"])⟩,
  ⟨.unary (.rotate 7) 8, (rows10% ["CC.....NNN"])⟩,
  ⟨.unary (.cut .front) 9, (rows10% ["CC"])⟩,
  ⟨.unary (.rotate 1) 10, (rows10% [".CC"])⟩,
  ⟨.solid, (rows10% [".NN"])⟩,
  ⟨.binary .stack 11 12, (rows10% [".CC", ".NN"])⟩,
  ⟨.binary .stack 13 12, (rows10% [".CC", ".NN", ".NN"])⟩,
  ⟨.binary .stack 14 12, (rows10% [".CC", ".NN", ".NN", ".NN"])⟩,
  ⟨.binary .stack 15 12, (rows10% [".CC", ".NN", ".NN", ".NN", ".NN"])⟩,
  ⟨.binary .stack 16 12, (rows10% [".CC", ".NN", ".NN", ".NN", ".NN", ".NN"])⟩,
  ⟨.unary (.rotate 4) 17, (rows10% [".....CC", ".....NN", ".....NN", ".....NN", ".....NN", ".....NN"])⟩,
  ⟨.binary (.swap .front) 6 18, (rows10% ["...NCCC", "...PNNN", "...NCNN", "...NCNN", "...NCNN", "...N.NN"])⟩,
  ⟨.unary (.rotate 9) 19, (rows10% ["..NCCC", "..PNNN", "..NCNN", "..NCNN", "..NCNN", "..N.NN"])⟩,
  ⟨.unary (.cut .front) 20, (rows10% ["..NNN", "..P", "..NCN", "..NCN", "..NCN", "..N.N"])⟩,
  ⟨.unary (.rotate 1) 21, (rows10% ["...NNN", "...P", "...NCN", "...NCN", "...NCN", "...N.N"])⟩,
  ⟨.unary (.cut .front) 22, (rows10% ["...NN", "...P", "...NC", "...NC", "...NC", "...N"])⟩,
  ⟨.solid, (rows10% [".........N", ".........N"])⟩,
  ⟨.solid, (rows10% ["N........N"])⟩,
  ⟨.binary .stack 24 25, (rows10% [".........N", ".........N", "N........N"])⟩,
  ⟨.solid, (rows10% [".........N"])⟩,
  ⟨.binary .stack 26 27, (rows10% [".........N", ".........N", "N........N", ".........N"])⟩,
  ⟨.binary .stack 28 25, (rows10% [".........N", ".........N", "N........N", ".........N", "N........N"])⟩,
  ⟨.binary .stack 29 27, (rows10% [".........N", ".........N", "N........N", ".........N", "N........N", ".........N"])⟩,
  ⟨.unary (.rotate 4) 30, (rows10% ["...N", "...N", "...NN", "...N", "...NN", "...N"])⟩,
  ⟨.solid, (rows10% [".....NN", ".....NN", ".....NN", ".....NN", ".....NN", ".....NN"])⟩,
  ⟨.binary (.swap .front) 31 32, (rows10% ["...N.NN", "...N.NN", "...NNNN", "...N.NN", "...NNNN", "...N.NN"])⟩,
  ⟨.unary (.rotate 9) 33, (rows10% ["..N.NN", "..N.NN", "..NNNN", "..N.NN", "..NNNN", "..N.NN"])⟩,
  ⟨.unary (.cut .front) 34, (rows10% ["..N.N", "..N.N", "..NNN", "..N.N", "..NNN", "..N.N"])⟩,
  ⟨.unary (.rotate 1) 35, (rows10% ["...N.N", "...N.N", "...NNN", "...N.N", "...NNN", "...N.N"])⟩,
  ⟨.binary .stack 26 25, (rows10% [".........N", ".........N", "N........N", "N........N"])⟩,
  ⟨.binary .stack 37 25, (rows10% [".........N", ".........N", "N........N", "N........N", "N........N"])⟩,
  ⟨.binary .stack 38 27, (rows10% [".........N", ".........N", "N........N", "N........N", "N........N", ".........N"])⟩,
  ⟨.unary (.rotate 4) 39, (rows10% ["...N", "...N", "...NN", "...NN", "...NN", "...N"])⟩,
  ⟨.binary (.swap .front) 40 32, (rows10% ["...N.NN", "...N.NN", "...NNNN", "...NNNN", "...NNNN", "...N.NN"])⟩,
  ⟨.unary (.rotate 9) 41, (rows10% ["..N.NN", "..N.NN", "..NNNN", "..NNNN", "..NNNN", "..N.NN"])⟩,
  ⟨.unary (.cut .front) 42, (rows10% ["..N.N", "..N.N", "..NNN", "..NNN", "..NNN", "..N.N"])⟩,
  ⟨.unary (.rotate 1) 43, (rows10% ["...N.N", "...N.N", "...NNN", "...NNN", "...NNN", "...N.N"])⟩,
  ⟨.binary .stack 28 27, (rows10% [".........N", ".........N", "N........N", ".........N", ".........N"])⟩,
  ⟨.binary .stack 45 25, (rows10% [".........N", ".........N", "N........N", ".........N", ".........N", "N........N"])⟩,
  ⟨.unary (.rotate 4) 46, (rows10% ["...N", "...N", "...NN", "...N", "...N", "...NN"])⟩,
  ⟨.binary (.swap .front) 47 32, (rows10% ["...N.NN", "...N.NN", "...NNNN", "...N.NN", "...N.NN", "...NNNN"])⟩,
  ⟨.unary (.rotate 9) 48, (rows10% ["..N.NN", "..N.NN", "..NNNN", "..N.NN", "..N.NN", "..NNNN"])⟩,
  ⟨.unary (.cut .front) 49, (rows10% ["..N.N", "..N.N", "..NNN", "..N.N", "..N.N", "..NNN"])⟩,
  ⟨.unary (.rotate 1) 50, (rows10% ["...N.N", "...N.N", "...NNN", "...N.N", "...N.N", "...NNN"])⟩,
  ⟨.packed, (rows10% ["NNNNCNNNNN", "NNNNNNNNNN", "NNNNCNNNNN", "NNNNCNNNNN", "NNNNNNNNNN", "NNNNCNNNNN"])⟩,
  ⟨.unary (.cut .front) 52, (rows10% ["NNNNC", "NNNNN", "NNNNC", "NNNNC", "NNNNN", "NNNNC"])⟩,
  ⟨.unary (.rotate 6) 53, (rows10% ["C.....NNNN", "N.....NNNN", "C.....NNNN", "C.....NNNN", "N.....NNNN", "C.....NNNN"])⟩,
  ⟨.unary (.cut .front) 54, (rows10% ["C", "N", "C", "C", "N", "C"])⟩,
  ⟨.binary (.swap .front) 55 4, (rows10% ["C........N", "N........P", "C........N", "C........N", "N........N", "C........N"])⟩,
  ⟨.unary (.rotate 4) 56, (rows10% ["...NC", "...PN", "...NC", "...NC", "...NN", "...NC"])⟩,
  ⟨.binary (.swap .front) 57 18, (rows10% ["...NCCC", "...PNNN", "...NCNN", "...NCNN", "...NNNN", "...NCNN"])⟩,
  ⟨.unary (.rotate 9) 58, (rows10% ["..NCCC", "..PNNN", "..NCNN", "..NCNN", "..NNNN", "..NCNN"])⟩,
  ⟨.unary (.cut .front) 59, (rows10% ["..NNN", "..P", "..NCN", "..NCN", "..NNN", "..NCN"])⟩,
  ⟨.unary (.rotate 1) 60, (rows10% ["...NNN", "...P", "...NCN", "...NCN", "...NNN", "...NCN"])⟩,
  ⟨.unary (.cut .front) 61, (rows10% ["...NN", "...P", "...NC", "...NC", "...NN", "...NC"])⟩,
  ⟨.solid, (rows10% [".....NNNNN", ".....NNNNN", ".....NNNNN", ".....NNNNN", ".....NNNNN", ".....NNNNN"])⟩,
  ⟨.binary (.swap .front) 62 63, (rows10% ["...NNNNNNN", "...P.NNNNN", "...NCNNNNN", "...NCNNNNN", "...NNNNNNN", "...NCNNNNN"])⟩,
  ⟨.unary (.rotate 6) 64, (rows10% ["NNNNNN...N", ".NNNNN...P", "CNNNNN...N", "CNNNNN...N", "NNNNNN...N", "CNNNNN...N"])⟩,
  ⟨.unary (.cut .front) 65, (rows10% ["NNNNN", ".NNNN", "CNNNN", "CNNNN", "NNNNN", "CNNNN"])⟩,
  ⟨.unary (.rotate 5) 66, (rows10% [".....NNNNN", "......NNNN", ".....CNNNN", ".....CNNNN", ".....NNNNN", ".....CNNNN"])⟩,
  ⟨.binary (.swap .front) 47 67, (rows10% ["...N.NNNNN", "...N..NNNN", "...NNCNNNN", "...N.CNNNN", "...N.NNNNN", "...NNCNNNN"])⟩,
  ⟨.unary (.rotate 6) 68, (rows10% [".NNNNN...N", "..NNNN...N", "NCNNNN...N", ".CNNNN...N", ".NNNNN...N", "NCNNNN...N"])⟩,
  ⟨.unary (.cut .front) 69, (rows10% [".NNNN", "..NNN", "NCNNN", ".CNNN", ".NNNN", "NCNNN"])⟩,
  ⟨.unary (.rotate 5) 70, (rows10% ["......NNNN", ".......NNN", ".....NCNNN", "......CNNN", "......NNNN", ".....NCNNN"])⟩,
  ⟨.binary (.swap .front) 40 71, (rows10% ["...N..NNNN", "...N...NNN", "...NNNCNNN", "...NN.CNNN", "...NN.NNNN", "...N.NCNNN"])⟩,
  ⟨.unary (.rotate 6) 72, (rows10% ["..NNNN...N", "...NNN...N", "NNCNNN...N", "N.CNNN...N", "N.NNNN...N", ".NCNNN...N"])⟩,
  ⟨.unary (.cut .front) 73, (rows10% ["..NNN", "...NN", "NNCNN", "N.CNN", "N.NNN", ".NCNN"])⟩,
  ⟨.unary (.rotate 5) 74, (rows10% [".......NNN", "........NN", ".....NNCNN", ".....N.CNN", ".....N.NNN", "......NCNN"])⟩,
  ⟨.binary (.swap .front) 31 75, (rows10% ["...N...NNN", "...N....NN", "...NNNNCNN", "...N.N.CNN", "...NNN.NNN", "...N..NCNN"])⟩,
  ⟨.unary (.rotate 6) 76, (rows10% ["...NNN...N", "....NN...N", "NNNCNN...N", ".N.CNN...N", "NN.NNN...N", "..NCNN...N"])⟩,
  ⟨.unary (.cut .front) 77, (rows10% ["...NN", "....N", "NNNCN", ".N.CN", "NN.NN", "..NCN"])⟩,
  ⟨.unary (.rotate 5) 78, (rows10% ["........NN", ".........N", ".....NNNCN", "......N.CN", ".....NN.NN", ".......NCN"])⟩,
  ⟨.binary (.swap .front) 23 79, (rows10% ["...NN...NN", "...P.....N", "...NCNNNCN", "...NC.N.CN", "...NCNN.NN", "...N...NCN"])⟩,
  ⟨.unary (.rotate 6) 80, (rows10% ["N...NN...N", ".....N...P", "CNNNCN...N", "C.N.CN...N", "CNN.NN...N", "...NCN...N"])⟩,
  ⟨.unary (.cut .front) 81, (rows10% ["N...N", "", "CNNNC", "C.N.C", "CNN.N", "...NC"])⟩,
  ⟨.packed, (rows10% ["NNNNNNNNNN", "NNNNNNNNNN", "NNNNNNNNNN", "NNNNNNNNNN", "NNNNNNNNNN", "NNNNCNNNNN"])⟩,
  ⟨.unary (.cut .front) 83, (rows10% ["NNNNN", "NNNNN", "NNNNN", "NNNNN", "NNNNN", "NNNNC"])⟩,
  ⟨.unary (.rotate 6) 84, (rows10% ["N.....NNNN", "N.....NNNN", "N.....NNNN", "N.....NNNN", "N.....NNNN", "C.....NNNN"])⟩,
  ⟨.unary (.cut .front) 85, (rows10% ["N", "N", "N", "N", "N", "C"])⟩,
  ⟨.unary (.rotate 5) 86, (rows10% [".....N", ".....N", ".....N", ".....N", ".....N", ".....C"])⟩,
  ⟨.binary (.swap .front) 82 87, (rows10% ["N...NN", ".....N", "CNNNCN", "C.N.CN", "CNN.NN", "...NCC"])⟩
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem tenSixTrace_valid : tenSixCheck [] tenSixTrace = true := by decide +kernel

theorem tenSixPreCut_spatialMake : SpatialMake tenSixPreCut :=
  tenSixCheck_sound [] tenSixTrace (by simp) tenSixTrace_valid tenSixTrace[88]
    (List.getElem_mem (by decide))

/-- The six-layer witness is a manufactured stable input with an unstable manufactured half-cut. -/
theorem tenSix_unstable_cut_witness :
    (A tenSixPreCut ∧ Stable tenSixPreCut ∧ SpatialMake tenSixPreCut) ∧
    (NonemptyGrid spatial (cut spatial tenSixPreCut .front) ∧
      SpatialMake (cut spatial tenSixPreCut .front) ∧ ¬ Stable (cut spatial tenSixPreCut .front)) :=
  ⟨⟨tenSixPreCut_A,tenSixPreCut_stable,tenSixPreCut_spatialMake⟩,tenSix_cut_nonempty,
    .unary (.cut .front) tenSixPreCut_spatialMake tenSix_cut_nonempty,tenSix_cut_not_stable⟩

private def witnessCell10 (row col : Nat) : Role :=
  roleOfTenSix (((["N...NN", ".....N", "CNNNCN", "C.N.CN", "CNN.NN", "...NCC"][row]?.getD "").toList)[col]?.getD '.')

/-- Place the six occupied columns consecutively across the half-cut seam. -/
def generalTenSixPreCut (c : Config) : Skeleton c := fun z q =>
  let start := c.n / 2 - 5
  if start ≤ q.val then witnessCell10 z.val (q.val - start) else .empty

private theorem witnessCell10_above (z q : Nat) (high : 6 ≤ z) : witnessCell10 z q = .empty := by
  unfold witnessCell10
  have outside : ["N...NN", ".....N", "CNNNCN", "C.N.CN", "CNN.NN", "...NCC"][z]? = none :=
    List.getElem?_eq_none high
  rw [outside]
  rfl

private theorem witnessCell10_outside (z q : Nat) (far : 6 ≤ q) : witnessCell10 z q = .empty := by
  by_cases hz : z < 6
  · have rowLength : ∀ i : Fin 6,
        (["N...NN", ".....N", "CNNNCN", "C.N.CN", "CNN.NN", "...NCC"][i.val]?.getD "").toList.length = 6 := by decide
    unfold witnessCell10
    rw [List.getElem?_eq_none (by rw [rowLength ⟨z,hz⟩]; exact far)]
    rfl
  · exact witnessCell10_above z q (by omega)

/-- The seam-aligned embedding specializes to the ten-column input. -/
theorem generalTenSixPreCut_tenSix : generalTenSixPreCut tenSix = tenSixPreCut := by
  exact grid_ext10 (by decide +kernel)

local macro "rule%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.RuleA 0 |>.str "TMAM") name.getId.toString)

private theorem admissible_padEmpty (rows : List Role) (n : Nat) :
    admissible (rows ++ List.replicate n .empty) = admissible rows := by
  have scan (state : rule% ColumnScan) :
      (rule% scanColumn) state (rows ++ List.replicate n .empty) = (rule% scanColumn) state rows := by
    induction rows generalizing state with
    | nil =>
      induction n generalizing state with
      | zero => rfl
      | succ n ih => exact ih ((rule% advanceColumn) state .empty)
    | cons cell rows ih =>
      exact congrArg ((rule% acceptsColumn) state cell && ·) (ih ((rule% advanceColumn) state cell))
  exact scan _

private theorem generalColumn10 (c : Config) (height : 6 ≤ c.H) (q : Fin c.n) :
    (List.finRange c.H).map (fun z => generalTenSixPreCut c z q) =
      (List.finRange 6).map (fun z => if c.n / 2 - 5 ≤ q.val then
        witnessCell10 z.val (q.val - (c.n/2-5)) else .empty) ++ List.replicate (c.H-6) .empty := by
  apply List.ext_getElem
  · simp; omega
  · intro i inside right
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_append]
    by_cases hi : i < 6
    · simp [generalTenSixPreCut,hi]
    · simp [generalTenSixPreCut, hi, witnessCell10_above i _ (by omega)]

/-- Padding the six-column diagram with empty rows and columns preserves rule A. -/
theorem generalTenSixPreCut_A (c : Config) (height : 6 ≤ c.H) : A (generalTenSixPreCut c) := by
  intro q
  rw [generalColumn10 c height q, admissible_padEmpty]
  by_cases lo : c.n / 2 - 5 ≤ q.val
  · simp only [lo, ite_true]
    by_cases hi : q.val - (c.n/2-5) < 6
    · have columns : ∀ i : Fin 6,
          admissible ((List.finRange 6).map (fun z => witnessCell10 z.val i.val)) = true := by decide
      exact columns ⟨q.val - (c.n/2-5), hi⟩
    · have empty : (fun z : Fin 6 => witnessCell10 z.val (q.val - (c.n/2-5))) = fun _ => .empty :=
        funext fun z => witnessCell10_outside z.val _ (by omega)
      rw [empty]; decide
  · simp only [lo, ite_false]
    decide

@[reducible] private def twelveSix : Config := ⟨12,6,by decide, by decide⟩

private def gappedTwelveSix : Skeleton twelveSix := fun z q =>
  if q.val = 6 then witnessCell10 z.val 5 else if q.val < 5 then witnessCell10 z.val q.val else .empty

/-- Moving just the trigger across the extra column gives a stable cut at width twelve. -/
theorem tenSix_trigger_gap_cut_stable : Stable (cut spatial gappedTwelveSix .front) := by
  apply funext
  intro z
  apply funext
  intro q
  have point : ∀ (z : Fin 6) (q : Fin 12),
    spatialF (cut spatial gappedTwelveSix .front) z q = cut spatial gappedTwelveSix .front z q := by decide +kernel
  exact point z q

end TMAM
