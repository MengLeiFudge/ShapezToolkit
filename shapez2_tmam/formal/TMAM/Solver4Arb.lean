import TMAM.HalfFourClosure
import TMAM.Solver4

namespace TMAM

/-- The concrete column map of `rotate x 2`. -/
private def flipQuad (q : Fin 4) : Fin 4 :=
  ⟨(q.val + 4 - 2 % 4) % 4, Nat.mod_lt _ (by decide)⟩

private theorem flipQuad_back_keeps : ∀ q : Fin 4, Side.back.keeps (flipQuad q) = Side.front.keeps q := by
  decide

private theorem rotate_two_eq (x : Skeleton (FourConfig H positive)) :
    rotate x 2 = fun z q => x z (flipQuad q) := rfl

/-- The retained front half of a seam-aligned skeleton. -/
def frontHalf (T : Skeleton (FourConfig H positive)) (start : Nat) : Skeleton (FourConfig H positive) :=
  halfMask (rotate T start) .front

/-- The retained back half, turned two quadrants so that it becomes a standard half. -/
def backHalf (T : Skeleton (FourConfig H positive)) (start : Nat) : Skeleton (FourConfig H positive) :=
  rotate (halfMask (rotate T start) .back) 2

private theorem backHalf_apply (T : Skeleton (FourConfig H positive)) (start : Nat) (z : Fin H) (q : Fin 4) :
    backHalf T start z q =
      if Side.front.keeps q then rotate T start z (flipQuad q) else .empty := by
  simp [backHalf, rotate_two_eq, halfMask, flipQuad_back_keeps]

private theorem backHalf_confined (T : Skeleton (FourConfig H positive)) (start : Nat) :
    ∀ z (q : Fin 4), 2 ≤ q.val → backHalf T start z q = .empty := by
  intro z q off
  simp [backHalf_apply, Side.keeps, Nat.not_lt.mpr off]

private theorem frontHalf_confined (T : Skeleton (FourConfig H positive)) (start : Nat) :
    ∀ z (q : Fin 4), 2 ≤ q.val → frontHalf T start z q = .empty := by
  intro z q off
  simp [frontHalf, halfMask, Side.keeps, Nat.not_lt.mpr off]

private theorem mask_vacant {x : Skeleton c} (side : Side) (dead : hasMaterial (halfMask x side) = false)
    {z : Fin c.H} {q : Fin c.n} (kept : side.keeps q = true) : x z q = .empty := by
  have point : halfMask x side z q = .empty := by
    apply Classical.byContradiction
    intro live
    have bad : hasMaterial (halfMask x side) = true := (hasMaterial_iff _).mpr ⟨z, q, live⟩
    rw [bad] at dead
    exact Bool.noConfusion dead
  simpa [halfMask, kept] using point

private theorem arb_spatial_rotate (x : Skeleton c) (k : Nat) (made : SpatialMake x) : SpatialMake (rotate x k) := by
  obtain ⟨z, q, h⟩ := made_nonempty made
  refine .unary (.rotate k) made ⟨z, turnCol q k, ?_⟩
  change spatial.role (x z (unturnCol (turnCol q k) k)) ≠ .empty
  rwa [unturn_turn]

private theorem spatialMake_of_rotate (x : Skeleton c) (k : Nat) (made : SpatialMake (rotate x k)) :
    SpatialMake x := by
  have step := arb_spatial_rotate (rotate x k) (c.n - k % c.n) made
  rwa [rotate_cancel x k] at step

/-- Half-level test of one seam prefix: both retained halves must be nonempty and accepted,
or one of them must be empty so that the other one already carries the whole prefix. -/
def checkSplitArb (T : Skeleton (FourConfig H positive)) (start : Nat) (cut : Fin 4 → Nat) : Bool :=
  let D := prefixGrid T cut
  let f := frontHalf D start
  let b := backHalf D start
  (List.finRange 4).all (fun q => crystalCut T q ≤ cut q) && hasMaterial D && additionsSupported D T &&
    ((hasMaterial f && hasMaterial b && acceptsHalfArb f && acceptsHalfArb b) ||
      (!hasMaterial f && hasMaterial b && acceptsHalfArb b) ||
      (hasMaterial f && acceptsHalfArb f && !hasMaterial b))

/-- Propositional reading of `checkSplitArb`. -/
def SplitArb (T : Skeleton (FourConfig H positive)) (start : Nat) (cut : Fin 4 → Nat) : Prop :=
  let D := prefixGrid T cut
  let f := frontHalf D start
  let b := backHalf D start
  (∀ q, crystalCut T q ≤ cut q) ∧ hasMaterial D = true ∧ additionsSupported D T = true ∧
    ((hasMaterial f = true ∧ hasMaterial b = true ∧ acceptsHalfArb f = true ∧ acceptsHalfArb b = true) ∨
      (hasMaterial f = false ∧ hasMaterial b = true ∧ acceptsHalfArb b = true) ∨
      (hasMaterial f = true ∧ acceptsHalfArb f = true ∧ hasMaterial b = false))

theorem checkSplitArb_iff (T : Skeleton (FourConfig H positive)) (start : Nat) (cut : Fin 4 → Nat) :
    checkSplitArb T start cut = true ↔ SplitArb T start cut := by
  simp [checkSplitArb, SplitArb, List.all_eq_true, and_assoc, Bool.or_assoc]

/-- The scan of every cut vector at one seam orientation. -/
def scanStartArb (T : Skeleton (FourConfig H positive)) (start : Nat) : Bool :=
  (cutVectors H).any fun cut => checkSplitArb T start cut

theorem scanStartArb_iff (T : Skeleton (FourConfig H positive)) (start : Nat) :
    scanStartArb T start = true ↔ ∃ cut, (∀ q, cut q ≤ H) ∧ SplitArb T start cut := by
  simp [scanStartArb, List.any_eq_true, mem_cutVectors_iff, checkSplitArb_iff]

private theorem splitArb_makes_prefix (T : Skeleton (FourConfig H positive)) (start : Nat)
    (cut : Fin 4 → Nat) (accept : SplitArb T start cut) : SpatialMake (prefixGrid T cut) := by
  let D := prefixGrid T cut
  let aligned := rotate D start
  let a := frontHalf D start
  let b := backHalf D start
  let back := halfMask aligned .back
  obtain ⟨_,_,_,tested⟩ := accept
  have twice : rotate b 2 = back := rotate_cancel back 2
  have frontMade (live : hasMaterial a = true) (yes : acceptsHalfArb a = true) : SpatialMake a :=
    four_half_arb_sound a ⟨(hasMaterial_iff a).mp live,frontHalf_confined D start⟩ yes
  have backMade (live : hasMaterial b = true) (yes : acceptsHalfArb b = true) : SpatialMake back :=
    twice ▸ arb_spatial_rotate b 2 (four_half_arb_sound b ⟨(hasMaterial_iff b).mp live,backHalf_confined D start⟩ yes)
  have complement : ∀ q : Fin 4, Side.front.keeps q = !Side.back.keeps q := by decide +kernel
  apply spatialMake_of_rotate D start
  change SpatialMake aligned
  rcases tested with ⟨liveA,liveB,yesA,yesB⟩ | ⟨deadA,liveB,yesB⟩ | ⟨liveA,yesA,deadB⟩
  · have am := frontMade liveA yesA
    have bm := backMade liveB yesB
    have recover : swap spatial a back .front = aligned := by
      change mergeHalves (TMAM.cut spatial a .front) (TMAM.cut spatial back .back) = aligned
      rw [cut_idempotent_of_confined_K a .front (four_closure_K rfl a am)
          (by intro z q off; simp [a,frontHalf,halfMask,off]),
        cut_idempotent_of_confined_K back .back (four_closure_K rfl back bm)
          (by intro z q off; simp [back,halfMask,off])]
      funext z q
      change (if Side.front.keeps q then halfMask aligned .front z q else halfMask aligned .back z q) = _
      cases keep : Side.back.keeps q <;> simp [halfMask,complement q,keep]
    have liveAligned : NonemptyGrid spatial aligned := by
      obtain ⟨z,q,live⟩ := made_nonempty am
      by_cases keep : Side.front.keeps q = true
      · exact ⟨z,q,by simpa [a,frontHalf,halfMask,aligned,keep] using live⟩
      · exact False.elim (live (by simp [a,frontHalf,halfMask,keep,spatial]))
    have liveSwap : NonemptyGrid spatial (swap spatial a back .front) := recover.symm ▸ liveAligned
    exact recover ▸ (.binary (.swap .front) am bm liveSwap)
  · have same : back = aligned := by
      funext z q
      cases keep : Side.back.keeps q
      · have f : Side.front.keeps q = true := by simp [complement q,keep]
        have vacant : aligned z q = .empty := mask_vacant .front (show hasMaterial (halfMask aligned .front) = false from deadA) f
        simp [back,halfMask,keep,vacant]
      · simp [back,halfMask,keep]
    exact same ▸ backMade liveB yesB
  · have dead : hasMaterial back = false := by
      cases hit : hasMaterial back
      · rfl
      · have live := (hasMaterial_iff back).mp hit
        obtain ⟨z,q,cell⟩ := live
        have someB : hasMaterial b = true := (hasMaterial_iff b).mpr ⟨z,turnCol q 2,by
          change spatial.role (back z (unturnCol (turnCol q 2) 2)) ≠ .empty
          rwa [unturn_turn]⟩
        rw [deadB] at someB
        contradiction
    have same : a = aligned := by
      funext z q
      cases keep : Side.front.keeps q
      · have other : Side.back.keeps q = true := by
          cases value : Side.back.keeps q <;> simp [complement q,value] at keep ⊢
        simp [a,frontHalf,halfMask,aligned,keep,mask_vacant .back dead other]
      · simp [a,frontHalf,halfMask,aligned,keep]
    exact same ▸ frontMade liveA yesA

/-- Test the material-only case or scan the two seam orientations for a legal prefix. -/
def solveZeroPinArb (x : Skeleton (FourConfig H positive)) : Bool :=
  hasMaterial x && (!hasCell x .C || scanStartArb x 0 || scanStartArb x 1)

private theorem solveZeroPinArb_sound (x : Skeleton (FourConfig H positive)) (k : K x)
    (solved : solveZeroPinArb x = true) : SpatialMake x := by
  obtain ⟨live,finish⟩ := Bool.and_eq_true_iff.mp solved
  have via (start : Nat) (hs : scanStartArb x start = true) : SpatialMake x := by
    obtain ⟨cut,cap,split⟩ := (scanStartArb_iff _ _).mp hs
    have made := splitArb_makes_prefix x start cut split
    obtain ⟨keeps,_,supported,_⟩ := split
    have pref := prefixGrid_columnPrefix x cut cap keeps
    exact stackAppend_preserves_spatialMake made ((stackAppend_iff_appendable _ _ (four_closure_K rfl _ made)).mpr
      ((additionsSupported_iff pref).mp supported))
  rcases Bool.or_eq_true_iff.mp finish with option | second
  · rcases Bool.or_eq_true_iff.mp option with clear | first
    · apply (crystal_free_spatialMake_iff x ?_).mpr ⟨controllable_stable x k,(hasMaterial_iff x).mp live⟩
      intro z q crystal
      have hit := (hasCell_iff x .C).mpr ⟨z,q,crystal⟩
      simp [hit] at clear
    · exact via 0 first
  · exact via 1 second

private def checkArbA (x : Skeleton c) : Bool :=
  (List.finRange c.n).all fun q => admissible ((List.finRange c.H).map fun z => x z q)

def solveTailArb (x : Skeleton (FourConfig H positive)) : Nat → Bool
  | 0 => controllable x && checkArbA x && solveZeroPinArb x
  | fuel + 1 => controllable x && checkArbA x && (solveZeroPinArb x ||
    (stackPreds x).any fun p => (pinPreds p).any fun y => solveTailArb y fuel)

private theorem solveTailArb_sound (x : Skeleton (FourConfig H positive)) (fuel : Nat)
    (solved : solveTailArb x fuel = true) : SpatialMake x := by
  induction fuel generalizing x with
  | zero =>
    simp only [solveTailArb, Bool.and_eq_true] at solved
    exact solveZeroPinArb_sound x solved.1.1 solved.2
  | succ fuel ih =>
    simp only [solveTailArb, Bool.and_eq_true] at solved
    rcases Bool.or_eq_true_iff.mp solved.2 with zero | next
    · exact solveZeroPinArb_sound x solved.1.1 zero
    · obtain ⟨p,stackMem,tested⟩ := List.any_eq_true.mp next
      obtain ⟨y,pinMem,sub⟩ := List.any_eq_true.mp tested
      obtain ⟨live,fixed,append⟩ := (mem_stackPreds_iff p x).mp stackMem
      have pinned := (mem_pinPreds_sound pinMem).2
      have pinLive : NonemptyGrid spatial (pin spatial y) := pinned.symm ▸ live
      have pinnedMake : SpatialMake p := pinned ▸ (.unary .pin (ih y sub) pinLive)
      exact stackAppend_preserves_spatialMake pinnedMake ((stackAppend_iff_appendable _ _ fixed).mpr append)

/-- An executable bounded inverse search using the arbitrary-height half test. -/
def solveFourArb (x : Skeleton (FourConfig H positive)) : Bool := solveTailArb x (tailDepthBound x)

theorem solveFourArb_sound (x : Skeleton (FourConfig H positive)) (solved : solveFourArb x = true) :
    SpatialMake x := solveTailArb_sound x _ solved

/-- Once zero-pin completeness is available, the ordinary depth bound
and the existing predecessor lists suffice for completeness at every height. -/
theorem solveFourArb_iff_of_zeroPin_complete {H : Nat} {positive : 0 < H}
    (zeroComplete : ∀ {r x : Skeleton (FourConfig H positive)},
      RootFamily r → SpatialMake r → TailForm r x 0 → solveZeroPinArb x = true)
    (x : Skeleton (FourConfig H positive)) : solveFourArb x = true ↔ SpatialMake x := by
  refine ⟨solveFourArb_sound x,?_⟩
  intro made
  obtain ⟨r,pins,root,maker,tail,bound⟩ := four_tailForm_depth_bound rfl x made
  suffices complete : ∀ {pins fuel : Nat} {target : Skeleton (FourConfig H positive)},
      TailForm r target pins → pins ≤ fuel → solveTailArb target fuel = true from complete tail bound
  intro pins fuel target history
  have sound := tailForm_preserves_spatialMake rfl maker history
  have k : controllable target = true := four_closure_K rfl target sound
  have a : checkArbA target = true := by
    simpa [checkArbA,A,List.all_eq_true] using spatialMake_implies_A target sound
  induction history generalizing fuel with
  | zero steps =>
    intro _
    have yes := zeroComplete root maker (.zero steps)
    cases fuel <;> simp [solveTailArb,k,a,yes]
  | @step y pins target prior chain ih =>
    intro bound
    cases fuel with
    | zero => omega
    | succ fuel =>
      have ym := tailForm_preserves_spatialMake rfl maker prior
      have yk := four_closure_K rfl y ym
      have yp : SpatialMake (pin spatial y) := .unary .pin ym (pin_nonempty_of_K y yk (made_nonempty ym))
      have pk := four_closure_K rfl _ yp
      have stackMem := (mem_stackPreds_iff (pin spatial y) target).mpr
        ⟨made_nonempty yp,pk,(stackAppend_iff_appendable _ _ pk).mp chain⟩
      have ya : checkArbA y = true := by
        simpa [checkArbA,A,List.all_eq_true] using spatialMake_implies_A y ym
      have found : ((stackPreds target).any fun p => (pinPreds p).any fun z => solveTailArb z fuel) = true :=
        List.any_eq_true.mpr ⟨_,stackMem,List.any_eq_true.mpr
          ⟨y,mem_pinPreds_complete ym rfl,ih ym yk ya (by omega)⟩⟩
      simp [solveTailArb,k,a,found]

private theorem arb_rotate_add (x : Skeleton c) (a b : Nat) : rotate (rotate x a) b = rotate x (a+b) := by
  funext z q
  change x z (unturnCol (unturnCol q b) a) = x z (unturnCol q (a+b))
  congr 1
  apply turnCol_injective (a+b)
  rw [turnCol_add,turn_unturn,turn_unturn,turn_unturn]

private theorem arb_rotate_mod (x : Skeleton c) (k : Nat) : rotate x (k % c.n) = rotate x k := by
  funext z q
  unfold rotate
  congr 1
  apply Fin.ext
  change (q.val + c.n - (k % c.n) % c.n) % c.n = (q.val + c.n - k % c.n) % c.n
  simp

private theorem arb_mask_confined (x : Skeleton c) (side : Side)
    (off : ∀ z q, side.keeps q = false → x z q = .empty) : halfMask x side = x := by
  funext z q
  cases h : side.keeps q <;> simp [halfMask,h,off z q]

private theorem front_shift (x : Skeleton (FourConfig H positive)) (k : Nat) :
    frontHalf x (k+2) = backHalf x k := by
  funext z q
  rw [backHalf_apply]
  unfold frontHalf
  rw [← arb_rotate_add]
  rfl

private theorem back_shift (x : Skeleton (FourConfig H positive)) (k : Nat) :
    backHalf x (k+2) = frontHalf x k := by
  rw [← front_shift]
  unfold frontHalf
  have eq : (k+2+2) % 4 = k % 4 := by omega
  have turns : rotate x (k+2+2) = rotate x k := by
    rw [← arb_rotate_mod x (k+2+2),← arb_rotate_mod x k]
    exact congrArg (rotate x) eq
  rw [turns]

private theorem hasMaterial_empty (c : Config) :
    hasMaterial (fun _ _ => .empty : Skeleton c) = false := by
  cases h : hasMaterial (fun _ _ => .empty : Skeleton c)
  · rfl
  · obtain ⟨z,q,alive⟩ := (hasMaterial_iff _).mp h
    exact (alive rfl).elim

private theorem supported_solid_column {col : Fin H → Role} (bound : Nat)
    (solid : ∀ z, z.val < bound → col z ≠ .empty)
    (above : ∀ z, col z = .C → z.val < bound) : supportedColumn col = true := by
  let role := fun z => if h : z < H then col ⟨z,h⟩ else Role.empty
  let test := fun z => if 0 < z && (role z == .C) && role (z-1) == .empty then
    let previous := ((List.range z).reverse).find? (fun t => role t == .C)
    (z + 3 ≤ H && (role (z+1) == .C) && role (z+2) == .C) || (previous.isNone && role 0 != .empty) ||
    ((List.range (z-1)).any fun r => previous.all (· < r) && role r != .empty && role (r+1) != .empty)
    else true
  have pass : (List.range H).all test = true := List.all_eq_true.mpr fun z hz => by
    have fit := List.mem_range.mp hz
    unfold test
    split
    · rename_i check
      obtain ⟨left,vacant⟩ := Bool.and_eq_true_iff.mp check
      obtain ⟨pos,c⟩ := Bool.and_eq_true_iff.mp left
      have hi : z < bound := above ⟨z,fit⟩ (by simpa [role,fit] using (beq_iff_eq.mp c))
      have prev : z-1 < H := by omega
      exact (solid ⟨z-1,prev⟩ (by change z-1 < bound; omega)
        (by simpa [role,prev] using (beq_iff_eq.mp vacant))).elim
    · rfl
  change (match (List.range H).find? (fun z => role z == .C) with
    | none => true
    | some bottom => (role 0 == Role.P) || decide (2 ≤ ((List.range bottom).filter (fun z => role z == Role.empty)).length) ||
      (List.range H).all test) = true
  split <;> simp [pass]

private theorem arb_mask_A (x : Skeleton c) (side : Side) (good : A x) : A (halfMask x side) := by
  let blank : Skeleton c := fun _ _ => .empty
  have emptyA : A blank := by
    apply (admissible_iff_column_rules blank).mpr
    rw [supportedPins_iff]
    refine ⟨?_,?_,?_,?_⟩
    · intro z bound q pin fit; simp [blank,Grid.raw] at pin
    · intro z fit q crystal; simp [blank,Grid.raw] at crystal
    · intro z fit q crystal; simp [blank,Grid.raw] at crystal
    · intro q a b lt fit crystal; simp [blank,Grid.raw] at crystal
  intro q
  cases keep : side.keeps q with
  | false => simpa [A,halfMask,keep,blank] using emptyA q
  | true => simpa [A,halfMask,keep] using good q

/-! ## Prefixes of retained halves -/

/-- Ordered truncations form a column prefix if the smaller one retains every crystal. -/
theorem columnPrefix_prefixGrid_le (T : Skeleton c) (cut other : Fin c.n → Nat)
    (bound : ∀ q, cut q ≤ c.H) (le : ∀ q, cut q ≤ other q)
    (keeps : ∀ q z, T z q = .C → z.val < cut q) :
    ColumnPrefix (prefixGrid T cut) (prefixGrid T other) := by
  intro q
  refine ⟨cut q, bound q, ?_, ?_⟩
  · intro z
    by_cases low : z.val < cut q
    · have within : z.val < other q := Nat.lt_of_lt_of_le low (le q)
      simp [prefixGrid, low, within]
    · simp [prefixGrid, low]
  · intro z crystal
    by_cases wide : z.val < other q
    · exact keeps q z (by simpa [prefixGrid,wide] using crystal)
    · simp [prefixGrid,wide] at crystal

/-- Keeping one side of two ordered prefixes keeps them ordered, crystals included. -/
theorem columnPrefix_halfMask {D E : Skeleton c} (pref : ColumnPrefix D E) (side : Side) :
    ColumnPrefix (halfMask D side) (halfMask E side) := by
  intro q
  obtain ⟨cut, bound, read, retain⟩ := pref q
  refine ⟨cut, bound, ?_, ?_⟩
  · intro z
    by_cases keep : side.keeps q = true
    · simp [halfMask, keep, read z]
    · simp [halfMask, keep]
  · intro z crystal
    by_cases keep : side.keeps q = true
    · exact retain z (by simpa [halfMask, keep] using crystal)
    · simp [halfMask, keep] at crystal

/-- The retained front halves of two ordered prefixes stay ordered. -/
theorem columnPrefix_frontHalf {D E : Skeleton (FourConfig H positive)}
    (pref : ColumnPrefix D E) (start : Nat) :
    ColumnPrefix (frontHalf D start) (frontHalf E start) :=
  columnPrefix_halfMask (columnPrefix_rotate pref start) .front

/-- The retained back halves of two ordered prefixes stay ordered. -/
theorem columnPrefix_backHalf {D E : Skeleton (FourConfig H positive)}
    (pref : ColumnPrefix D E) (start : Nat) :
    ColumnPrefix (backHalf D start) (backHalf E start) :=
  columnPrefix_rotate (columnPrefix_halfMask (columnPrefix_rotate pref start) .back) 2

/-- Two ordered prefixes have ordered front halves and ordered back halves. -/
theorem columnPrefix_halves_of_le (T : Skeleton (FourConfig H positive)) (start : Nat)
    (cut other : Fin 4 → Nat) (bound : ∀ q, cut q ≤ H) (le : ∀ q, cut q ≤ other q)
    (keeps : ∀ q z, T z q = .C → z.val < cut q) :
    ColumnPrefix (frontHalf (prefixGrid T cut) start) (frontHalf (prefixGrid T other) start) ∧
      ColumnPrefix (backHalf (prefixGrid T cut) start) (backHalf (prefixGrid T other) start) :=
  let pref := columnPrefix_prefixGrid_le T cut other bound le keeps
  ⟨columnPrefix_frontHalf pref start, columnPrefix_backHalf pref start⟩

/-- Material of a prefix survives every extension of that prefix. -/
theorem hasMaterial_of_columnPrefix {D E : Skeleton c} (pref : ColumnPrefix D E)
    (live : hasMaterial D = true) : hasMaterial E = true := by
  obtain ⟨z, q, alive⟩ := (hasMaterial_iff D).mp live
  have inside : Grid.raw .empty D (⟨z.val, q⟩ : Site c.n) ≠ .empty := by
    simpa [Grid.raw, z.isLt, spatial] using alive
  refine (hasMaterial_iff E).mpr ⟨z, q, ?_⟩
  have kept := columnPrefix_keeps pref ⟨z.val,q⟩ inside
  have liveE : Grid.raw .empty E ⟨z.val,q⟩ ≠ .empty := kept.symm ▸ inside
  simpa [Grid.raw,z.isLt,spatial] using liveE

private def HalvesMade (x : Skeleton (FourConfig H positive)) (k : Nat) : Prop :=
  (NonemptyGrid spatial (frontHalf x k) → SpatialMake (frontHalf x k)) ∧
  (NonemptyGrid spatial (backHalf x k) → SpatialMake (backHalf x k))

private theorem small_halves (x : Skeleton (FourConfig H positive)) (k : Nat)
    (built : HalvesMade x k) : ∃ start ∈ [0,1], HalvesMade x start := by
  have modEq : rotate x (k % 4) = rotate x k := arb_rotate_mod x k
  have small : HalvesMade x (k % 4) := by simpa only [HalvesMade,frontHalf,backHalf,modEq] using built
  have bound : k % 4 < 4 := Nat.mod_lt _ (by decide)
  by_cases first : k % 4 < 2
  · exact ⟨k % 4,by simp; omega,small⟩
  · let start := k % 4 - 2
    have align : k % 4 = start + 2 := by dsimp [start]; omega
    rw [align] at small
    unfold HalvesMade at small
    rw [front_shift,back_shift] at small
    exact ⟨start,by simp [start]; omega,small.2,small.1⟩

private theorem tight_front_made (x : Skeleton (FourConfig H positive)) (tight : TailNormal.Tight x)
    (good : A x) (live : NonemptyGrid spatial (halfMask x .front)) : SpatialMake (halfMask x .front) := by
  have valid := arb_mask_A x .front good
  have confined (z : Fin H) (q : Fin 4) (off : 2 ≤ q.val) : halfMask x .front z q = .empty := by
    simp [halfMask,Side.keeps,Nat.not_lt.mpr off]
  have b (q : Fin 4) (keep : Side.front.keeps q = true) : columnB (columnProfile (halfMask x .front) q) = true := by
    apply Bool.and_eq_true_iff.mpr
    refine ⟨valid q,?_⟩
    obtain ⟨h,_,roles⟩ := tight.2 q
    apply supported_solid_column h
    · intro z low
      change halfMask x .front z q ≠ .empty
      rcases (roles z).1 low with n | crystal
      · simp [halfMask,keep,n]
      · simp [halfMask,keep,crystal]
    · intro z crystal
      by_cases below : z.val < h
      · exact below
      · exact False.elim (Role.noConfusion (((roles z).2 (by omega)).symm.trans
          (by simpa [columnProfile,halfMask,keep] using crystal)))
  have keep0 : Side.front.keeps (0 : Fin 4) = true := by decide
  have keep1 : Side.front.keeps (1 : Fin 4) = true := by decide
  have made := pair_of_supportedColumns (halfMask x .front) ⟨live,confined⟩ (b 0 keep0) (b 1 keep1)
  have fixed : Stable (halfMask x .front) := by
    apply grounded_stable
    apply solid_columns_grounded
    intro z q above alive
    cases keep : Side.front.keeps q with
    | false => exact (alive (by simp [halfMask,keep])).elim
    | true =>
      obtain ⟨h,_,roles⟩ := tight.2 q
      have fit : z.val < h := by
        by_cases fit : z.val < h
        · exact fit
        · exact (alive (by simp [halfMask,keep,(roles z).2 (by omega)])).elim
      rcases (roles ⟨z.val-1,by have := z.isLt; omega⟩).1 (by change z.val-1 < h; omega) with n | crystal
      · simp [halfMask,keep,n]
      · simp [halfMask,keep,crystal]
  exact fixed ▸ made

private theorem arb_tight_rotate (x : Skeleton c) (tight : TailNormal.Tight x) (k : Nat)
    (live : NonemptyGrid spatial (rotate x k)) : TailNormal.Tight (rotate x k) :=
  ⟨live,fun q => tight.2 (unturnCol q k)⟩

private theorem root_halves_made (x : Skeleton (FourConfig H positive)) (root : RootFamily x)
    (made : SpatialMake x) (crystal : ∃ z q, x z q = .C) : ∃ k ∈ [0,1], HalvesMade x k := by
  rcases root with base | tight | ⟨k,half,built⟩ | ⟨a,b,k,aHalf,bHalf,am,bm,eq⟩
  · obtain ⟨z,q,material⟩ := crystal
    rcases base.2 z q with empty | normal
    · exact False.elim (Role.noConfusion (material.symm.trans empty))
    · exact False.elim (Role.noConfusion (material.symm.trans normal.2))
  · have same : rotate x 0 = x := by
      funext z q
      change x z (unturnCol q 0) = _
      congr 1
      apply Fin.ext
      simp [unturnCol,Nat.mod_eq_of_lt q.isLt]
    refine ⟨0,by simp,?_⟩
    constructor
    · intro live
      unfold frontHalf at live ⊢
      rw [same] at live ⊢
      exact tight_front_made x tight (spatialMake_implies_A x made) live
    · rw [← front_shift]
      intro live
      unfold frontHalf at live ⊢
      have turned := arb_spatial_rotate x 2 made
      exact tight_front_made (rotate x 2) (arb_tight_rotate x tight 2 (made_nonempty turned))
        (spatialMake_implies_A _ turned) live
  · apply small_halves x k
    have front : ∀ q : Fin 4, Side.front.keeps q = false → 2 ≤ q.val := by decide +kernel
    have back : ∀ q : Fin 4, Side.back.keeps q = true → 2 ≤ q.val := by decide +kernel
    constructor
    · intro _
      unfold frontHalf
      rw [arb_mask_confined _ _ (fun z q off => half.2 z q (front q off))]
      exact arb_spatial_rotate x k built
    · intro live
      obtain ⟨z,q,hit⟩ := live
      rw [backHalf_apply] at hit
      have other : ∀ q : Fin 4, Side.front.keeps q = true → Side.back.keeps (flipQuad q) = true := by decide +kernel
      by_cases kept : Side.front.keeps q = true
      · exact (hit (by simp [kept,half.2 z (flipQuad q) (back _ (other q kept)),spatial])).elim
      · exact (hit (by simp [kept,spatial])).elim
  · let b' := rotate b 2
    let y := swap spatial a b' .front
    have aligned : rotate x (4 - k % 4) = y := by rw [eq]; exact rotate_cancel y k
    have notFront : ∀ q : Fin 4, Side.front.keeps q = false → 2 ≤ q.val := by decide +kernel
    have flipMask : ∀ q : Fin 4, Side.front.keeps (flipQuad q) = Side.back.keeps q := by decide +kernel
    have af : ∀ z q, Side.front.keeps q = false → a z q = .empty :=
      fun z q off => aHalf.2 z q (notFront q off)
    have bf : ∀ z q, Side.back.keeps q = false → b' z q = .empty := by
      intro z q off
      exact bHalf.2 z (flipQuad q) (notFront _ ((flipMask q).trans off))
    have comp : ∀ q : Fin 4, Side.front.keeps q = !Side.back.keeps q := by decide +kernel
    have left : halfMask y .front = a := by
      funext z q
      change (if Side.front.keeps q then (if Side.front.keeps q then cut spatial a .front z q else cut spatial b' .back z q) else .empty) = _
      rw [cut_idempotent_of_confined_K a .front (four_closure_K rfl a am) af]
      cases keep : Side.front.keeps q <;> simp [keep,af z q]
    have right : halfMask y .back = b' := by
      funext z q
      change (if Side.back.keeps q then (if Side.front.keeps q then cut spatial a .front z q else cut spatial b' .back z q) else .empty) = _
      rw [cut_idempotent_of_confined_K b' .back (four_closure_K rfl b' (arb_spatial_rotate b 2 bm)) bf,comp q]
      cases keep : Side.back.keeps q <;> simp [keep,bf z q]
    apply small_halves x (4 - k % 4)
    constructor
    · intro _; unfold frontHalf; rwa [aligned,left]
    · intro _; unfold backHalf; rw [aligned,right,show rotate b' 2 = b from rotate_cancel b 2]; exact bm

private theorem splitArb_of_accepted_halves (x : Skeleton (FourConfig H positive)) (k : Nat) (cut : Fin 4 → Nat)
    (keeps : ∀ q, crystalCut x q ≤ cut q) (live : NonemptyGrid spatial (prefixGrid x cut))
    (pref : ColumnPrefix (prefixGrid x cut) x) (delta : AppendableDelta (prefixGrid x cut) x)
    (acceptsFront : hasMaterial (frontHalf (prefixGrid x cut) k) = true →
      acceptsHalfArb (frontHalf (prefixGrid x cut) k) = true)
    (acceptsBack : hasMaterial (backHalf (prefixGrid x cut) k) = true →
      acceptsHalfArb (backHalf (prefixGrid x cut) k) = true) : SplitArb x k cut := by
  let D := prefixGrid x cut
  let a := frontHalf D k
  let b := backHalf D k
  have either : hasMaterial a = true ∨ hasMaterial b = true := by
    obtain ⟨z,q,occupied⟩ := live
    let t := turnCol q k
    have read : spatial.role (rotate D k z t) ≠ .empty := by
      change spatial.role (D z (unturnCol (turnCol q k) k)) ≠ .empty
      rwa [unturn_turn]
    by_cases side : Side.front.keeps t = true
    · exact Or.inl ((hasMaterial_iff a).mpr ⟨z,t,by simpa [a,frontHalf,halfMask,side] using read⟩)
    · have comp : ∀ q : Fin 4, Side.front.keeps q = !Side.back.keeps q := by decide +kernel
      have keep : Side.back.keeps t = true := by cases h : Side.back.keeps t <;> simp [comp t,h] at side ⊢
      apply Or.inr
      apply (hasMaterial_iff b).mpr
      refine ⟨z,turnCol t 2,?_⟩
      change spatial.role (halfMask (rotate D k) .back z (unturnCol (turnCol t 2) 2)) ≠ .empty
      rw [unturn_turn]
      simpa [halfMask,keep] using read
  refine ⟨keeps,(hasMaterial_iff D).mpr live,(additionsSupported_iff pref).mpr delta,?_⟩
  change ((hasMaterial a = true ∧ hasMaterial b = true ∧ acceptsHalfArb a = true ∧ acceptsHalfArb b = true) ∨
    (hasMaterial a = false ∧ hasMaterial b = true ∧ acceptsHalfArb b = true) ∨
    (hasMaterial a = true ∧ acceptsHalfArb a = true ∧ hasMaterial b = false))
  rcases either with ha | hb
  · cases hb : hasMaterial b
    · exact Or.inr (Or.inr ⟨ha,acceptsFront ha,rfl⟩)
    · exact Or.inl ⟨ha,rfl,acceptsFront ha,acceptsBack hb⟩
  · cases ha : hasMaterial a
    · exact Or.inr (Or.inl ⟨rfl,hb,acceptsBack hb⟩)
    · exact Or.inl ⟨rfl,hb,acceptsFront ha,acceptsBack hb⟩

private theorem stable_of_made_when_nonempty (x : Skeleton (FourConfig H positive))
    (build : NonemptyGrid spatial x → SpatialMake x) : Stable x := by
  by_cases live : NonemptyGrid spatial x
  · exact controllable_stable _ (four_closure_K rfl x (build live))
  · apply grounded_stable
    apply solid_columns_grounded
    intro z q _ material
    exact (live ⟨z,q,material⟩).elim

/-- Both retained halves of a skeleton whose halves are manufacturable are stable. -/
private theorem halves_stable (x : Skeleton (FourConfig H positive)) (k : Nat)
    (halves : HalvesMade x k) :
    Stable (halfMask (rotate x k) .front) ∧ Stable (halfMask (rotate x k) .back) := by
  constructor
  · exact stable_of_made_when_nonempty _ halves.1
  · apply stable_of_made_when_nonempty
    intro live
    obtain ⟨j,t,material⟩ := live
    have rotLive : NonemptyGrid spatial (backHalf x k) := by
      refine ⟨j,turnCol t 2,?_⟩
      change spatial.role (halfMask (rotate x k) .back j (unturnCol (turnCol t 2) 2)) ≠ .empty
      rwa [unturn_turn]
    exact (show rotate (backHalf x k) 2 = halfMask (rotate x k) .back from rotate_cancel _ 2) ▸
      arb_spatial_rotate _ 2 (halves.2 rotLive)

/-- A zero-pin source with a crystal carries one seam whose extended prefix is both a
feasible minimum-prefix candidate and a certified split of the source. -/
private theorem route_seam_data {H : Nat} {positive : 0 < H} {r x : Skeleton (FourConfig H positive)}
    (root : RootFamily r) (made : SpatialMake r) (tail : TailForm r x 0)
    (crystal : ∃ z q, x z q = .C) :
    ∃ k ∈ [0,1], ∃ cut : Fin 4 → Nat, ZeroPinSplitFeasible x k cut ∧
      (∀ q : Fin 4, crystalCut x q ≤ cut q) ∧ HalvesMade (prefixGrid x cut) k := by
  obtain ⟨chain⟩ := tail
  have controls := four_closure_K rfl r made
  have pref := stackAppend_columnPrefix controls chain
  have append := (stackAppend_iff_appendable _ _ controls).mp chain
  obtain ⟨z,q,c⟩ := crystal
  have rCrystal : r z q = .C := by
    obtain ⟨cut,_,read,keeps⟩ := pref q
    rw [read z,ite_eq_left (keeps z c),c]
  obtain ⟨k,small,halves⟩ := root_halves_made r root made ⟨z,q,rCrystal⟩
  obtain ⟨cut,bound,keeps,same⟩ := columnPrefix_exists_cut pref
  have steady := halves_stable r k halves
  subst r
  exact ⟨k,small,cut,⟨bound,made_nonempty made,pref,append,steady.1,steady.2⟩,keeps,halves⟩

/-- Half completeness suffices for the finite scan's zero-pin branch at any height. -/
theorem solveZeroPinArb_complete_of_half {H : Nat} {positive : 0 < H}
    (halfComplete : ∀ h : Skeleton (FourConfig H positive), StandardHalf h → SpatialMake h → acceptsHalfArb h = true)
    {r x : Skeleton (FourConfig H positive)} (root : RootFamily r) (made : SpatialMake r)
    (tail : TailForm r x 0) : solveZeroPinArb x = true := by
  have xm := tailForm_preserves_spatialMake rfl made tail
  have live := (hasMaterial_iff x).mpr (made_nonempty xm)
  cases crystal : hasCell x .C
  · simp [solveZeroPinArb,live,crystal]
  · obtain ⟨z,q,c⟩ := (hasCell_iff x .C).mp crystal
    obtain ⟨k,small,cut,feasible,keeps,halves⟩ := route_seam_data root made tail ⟨z,q,c⟩
    obtain ⟨bound,liveD,pref,delta,_,_⟩ := feasible
    let a := frontHalf (prefixGrid x cut) k
    let b := backHalf (prefixGrid x cut) k
    have acceptanceA (ha : hasMaterial a = true) : acceptsHalfArb a = true :=
      halfComplete a ⟨(hasMaterial_iff a).mp ha,frontHalf_confined _ _⟩ (halves.1 ((hasMaterial_iff a).mp ha))
    have acceptanceB (hb : hasMaterial b = true) : acceptsHalfArb b = true :=
      halfComplete b ⟨(hasMaterial_iff b).mp hb,backHalf_confined _ _⟩ (halves.2 ((hasMaterial_iff b).mp hb))
    have good := splitArb_of_accepted_halves x k cut keeps liveD pref delta acceptanceA acceptanceB
    have hit := (scanStartArb_iff x k).mpr ⟨cut,bound,good⟩
    have axes : k = 0 ∨ k = 1 := by simpa using small
    rcases axes with rfl | rfl <;> simp [solveZeroPinArb,live,hit]

theorem solveFourArb_iff_of_half_complete {H : Nat} {positive : 0 < H}
    (halfComplete : ∀ h : Skeleton (FourConfig H positive), StandardHalf h → SpatialMake h → acceptsHalfArb h = true)
    (x : Skeleton (FourConfig H positive)) : solveFourArb x = true ↔ SpatialMake x :=
  solveFourArb_iff_of_zeroPin_complete (solveZeroPinArb_complete_of_half halfComplete) x

/-- A zero-pin manufacturing route has a feasible minimum prefix at one
of the two seams, independently of height or half-test completeness. -/
theorem minimalStart_exists_of_zeroPin_arb {r x : Skeleton (FourConfig H positive)}
    (root : RootFamily r) (made : SpatialMake r) (tail : TailForm r x 0)
    (crystal : ∃ z q, x z q = .C) :
    (minimalStart x 0).isSome = true ∨ (minimalStart x 1).isSome = true := by
  have xMade := tailForm_preserves_spatialMake rfl made tail
  obtain ⟨k,small,cut,feasible,_,_⟩ := route_seam_data root made tail crystal
  obtain ⟨minimum,found,_⟩ := minimalStart_minimal x k (spatialMake_implies_A _ xMade) feasible
  have axes : k = 0 ∨ k = 1 := by simpa using small
  rcases axes with rfl | rfl
  · exact Or.inl (by simp [found])
  · exact Or.inr (by simp [found])

/-- A minimum prefix with accepted nonempty halves can be assembled and extended to the target. -/
theorem minimalStart_certified_makes_arb (x : Skeleton (FourConfig H positive)) (k : Nat)
    (good : A x) (crystal : ∃ z q, x z q = .C) {cut : Fin 4 → Nat}
    (found : minimalStart x k = some cut)
    (acceptsFront : hasMaterial (frontHalf (prefixGrid x cut) k) = true →
      acceptsHalfArb (frontHalf (prefixGrid x cut) k) = true)
    (acceptsBack : hasMaterial (backHalf (prefixGrid x cut) k) = true →
      acceptsHalfArb (backHalf (prefixGrid x cut) k) = true) : SpatialMake x := by
  let D := prefixGrid x cut
  obtain ⟨_,live,pref,delta,_,_⟩ := minimalStart_sound x k good crystal found
  have keeps (q : Fin 4) : crystalCut x q ≤ cut q := by
    apply (crystalCut_le_iff x q (cut q)).mpr
    intro z crystal
    obtain ⟨u,_,read,retain⟩ := pref q
    have atD : prefixGrid x cut z q = .C := by rw [read z,ite_eq_left (retain z crystal),crystal]
    by_cases lo : z.val < cut q
    · exact lo
    · simp [prefixGrid,lo] at atD
  have split := splitArb_of_accepted_halves x k cut keeps live pref delta acceptsFront acceptsBack
  have root := splitArb_makes_prefix x k cut split
  exact stackAppend_preserves_spatialMake root
    ((stackAppend_iff_appendable D x (four_closure_K rfl _ root)).mpr delta)

/-- A feasible split is itself a root: its two retained halves are exactly the
decomposition that `RootFamily` admits, so no separate assembly is needed. -/
private theorem root_family_of_split (T : Skeleton (FourConfig H positive)) (start : Nat)
    (cut : Fin 4 → Nat) (accept : SplitArb T start cut) : RootFamily (prefixGrid T cut) := by
  let D := prefixGrid T cut
  let aligned := rotate D start
  let a := frontHalf D start
  let b := backHalf D start
  let back := halfMask aligned .back
  have made := splitArb_makes_prefix T start cut accept
  obtain ⟨_,_,_,tested⟩ := accept
  have twice : rotate b 2 = back := rotate_cancel back 2
  have complement : ∀ q : Fin 4, Side.front.keeps q = !Side.back.keeps q := by decide +kernel
  have frontMade (live : hasMaterial a = true) (yes : acceptsHalfArb a = true) : SpatialMake a :=
    four_half_arb_sound a ⟨(hasMaterial_iff a).mp live,frontHalf_confined D start⟩ yes
  have backMade (live : hasMaterial b = true) (yes : acceptsHalfArb b = true) : SpatialMake b :=
    four_half_arb_sound b ⟨(hasMaterial_iff b).mp live,backHalf_confined D start⟩ yes
  rcases tested with ⟨liveA,liveB,yesA,yesB⟩ | ⟨deadA,liveB,yesB⟩ | ⟨liveA,yesA,deadB⟩
  · have am := frontMade liveA yesA
    have bm := backMade liveB yesB
    have rotatedBack : SpatialMake back := twice ▸ arb_spatial_rotate b 2 bm
    have recover : swap spatial a back .front = aligned := by
      change mergeHalves (TMAM.cut spatial a .front) (TMAM.cut spatial back .back) = aligned
      rw [cut_idempotent_of_confined_K a .front (four_closure_K rfl a am)
          (by intro z q off; simp [a,frontHalf,halfMask,off]),
        cut_idempotent_of_confined_K back .back (four_closure_K rfl back rotatedBack)
          (by intro z q off; simp [back,halfMask,off])]
      funext z q
      change (if Side.front.keeps q then halfMask aligned .front z q else halfMask aligned .back z q) = _
      cases keep : Side.back.keeps q <;> simp [halfMask,complement q,keep]
    exact Or.inr (Or.inr (Or.inr ⟨a,b,4 - start % 4,
      ⟨(hasMaterial_iff a).mp liveA,frontHalf_confined D start⟩,
      ⟨(hasMaterial_iff b).mp liveB,backHalf_confined D start⟩,
      am,bm,by change D = rotate (swap spatial a (rotate b 2) .front) (4 - start % 4)
               rw [twice,recover]; exact (rotate_cancel D start).symm⟩))
  · have same : back = aligned := by
      funext z q
      cases keep : Side.back.keeps q
      · have f : Side.front.keeps q = true := by simp [complement q,keep]
        have vacant : aligned z q = .empty := mask_vacant .front (show hasMaterial (halfMask aligned .front) = false from deadA) f
        simp [back,halfMask,keep,vacant]
      · simp [back,halfMask,keep]
    have canonical : rotate D (start + 2) = b := by
      have turns : rotate aligned 2 = rotate D (start + 2) := by
        funext z q
        change D z (unturnCol (unturnCol q 2) start) = D z (unturnCol q (start+2))
        congr 1
        apply turnCol_injective (start+2)
        rw [turnCol_add, turn_unturn, turn_unturn, turn_unturn]
      exact turns.symm.trans (congrArg (fun y => rotate y 2) same.symm)
    exact Or.inr (Or.inr (Or.inl ⟨start+2, canonical ▸ ⟨(hasMaterial_iff b).mp liveB, backHalf_confined D start⟩, made⟩))
  · have dead : hasMaterial back = false := by
      cases hit : hasMaterial back
      · rfl
      · have live := (hasMaterial_iff back).mp hit
        obtain ⟨z,q,cell⟩ := live
        have someB : hasMaterial b = true := (hasMaterial_iff b).mpr ⟨z,turnCol q 2,by
          change spatial.role (back z (unturnCol (turnCol q 2) 2)) ≠ .empty
          rwa [unturn_turn]⟩
        rw [deadB] at someB
        contradiction
    have same : a = aligned := by
      funext z q
      cases keep : Side.front.keeps q
      · have other : Side.back.keeps q = true := by
          cases value : Side.back.keeps q <;> simp [complement q,value] at keep ⊢
        simp [a,frontHalf,halfMask,aligned,keep,mask_vacant .back dead other]
      · simp [a,frontHalf,halfMask,aligned,keep]
    have std : StandardHalf a := ⟨(hasMaterial_iff a).mp liveA, frontHalf_confined D start⟩
    have alignedHalf : StandardHalf aligned := same ▸ std
    exact Or.inr (Or.inr (Or.inl ⟨start, alignedHalf, made⟩))

/-- A feasible minimum prefix is a zero-pin root of the target: the split of that prefix
is a `RootFamily` member and the target stacks on it with no pin step. -/
theorem minimalStart_certified_zeroPin_arb (x : Skeleton (FourConfig H positive)) (k : Nat)
    (good : A x) (crystal : ∃ z q, x z q = .C) {cut : Fin 4 → Nat}
    (found : minimalStart x k = some cut)
    (acceptsFront : hasMaterial (frontHalf (prefixGrid x cut) k) = true →
      acceptsHalfArb (frontHalf (prefixGrid x cut) k) = true)
    (acceptsBack : hasMaterial (backHalf (prefixGrid x cut) k) = true →
      acceptsHalfArb (backHalf (prefixGrid x cut) k) = true) :
    RootFamily (prefixGrid x cut) ∧ SpatialMake (prefixGrid x cut) ∧
      TailForm (prefixGrid x cut) x 0 := by
  let D := prefixGrid x cut
  obtain ⟨bound,live,pref,delta,_,_⟩ := minimalStart_sound x k good crystal found
  have keeps (q : Fin 4) : crystalCut x q ≤ cut q := by
    apply (crystalCut_le_iff x q (cut q)).mpr
    intro z material
    obtain ⟨u,_,read,retain⟩ := pref q
    have atD : D z q = .C := by
      change prefixGrid x cut z q = .C
      simp [read z, retain z material, material]
    by_cases lo : z.val < cut q
    · exact lo
    · simp [D,prefixGrid,lo] at atD
  have split := splitArb_of_accepted_halves x k cut keeps live pref delta acceptsFront acceptsBack
  have root := splitArb_makes_prefix x k cut split
  refine ⟨root_family_of_split x k cut split,root,.zero ?_⟩
  exact (stackAppend_iff_appendable D x (four_closure_K rfl D root)).mpr delta

/-! ## Recognition at the minimum prefix -/

/-- A minimum prefix with a certified split on one of the two seams. -/
def MinimalStartSplit (x : Skeleton (FourConfig H positive)) : Prop :=
  ∃ k ∈ [0, 1], ∃ cut, minimalStart x k = some cut ∧ SplitArb x k cut

/-- Transport an accepted split to the minimum prefix on its seam. -/
def SplitVerdictStable (x : Skeleton (FourConfig H positive)) : Prop :=
  ∀ k cut, minimalStart x k = some cut →
    (∃ other, (∀ q, cut q ≤ other q) ∧ SplitArb x k other) → SplitArb x k cut

/-- An accepted split transports to the minimum prefix of the same seam by
tail invariance on its two stable halves. -/
theorem splitVerdictStable_of_tail_invariant {H : Nat} {positive : 0 < H}
    (x : Skeleton (FourConfig H positive)) (good : A x) (crystal : ∃ z q, x z q = .C) :
    SplitVerdictStable x := by
  intro k cut found extended
  obtain ⟨other, below, split⟩ := extended
  let D := prefixGrid x cut
  obtain ⟨bound, live, pref, delta, stableFront, stableBack⟩ := minimalStart_sound x k good crystal found
  have frontStable : Stable (frontHalf D k) := stableFront
  have backStable : Stable (backHalf D k) := by
    let rawHalf := halfMask (rotate D k) .back
    have rotateSettlement := collapse_rotate (Grid.raw .empty rawHalf)
      (Grid.raw .empty (rotate rawHalf 2)) H 2 (by
        intro p
        simp only [Grid.raw]
        split
        · rename_i inside
          change rawHalf ⟨p.z,inside⟩ (unturnCol (turnCol p.q 2) 2) = _
          rw [unturn_turn]
        · rfl)
    change rotate (spatialF rawHalf) 2 = spatialF (rotate rawHalf 2) at rotateSettlement
    exact rotateSettlement.symm.trans (congrArg (fun y => rotate y 2) stableBack)
  have belowCut (q : Fin 4) : ∀ z, x z q = .C → z.val < cut q := by
    intro z material
    obtain ⟨u,_,read,retain⟩ := pref q
    have atD : D z q = .C := by
      change prefixGrid x cut z q = .C
      simp [read z, retain z material, material]
    by_cases lo : z.val < cut q
    · exact lo
    · simp [D,prefixGrid,lo] at atD
  have keeps (q : Fin 4) : crystalCut x q ≤ cut q :=
    (crystalCut_le_iff x q (cut q)).mpr (belowCut q)
  have halves := columnPrefix_halves_of_le x k cut other bound below belowCut
  obtain ⟨_,_,_,tested⟩ := split
  have carries {a b : Skeleton (HalfFour H positive)} (prefixAB : ColumnPrefix a b) (stable : Stable a)
      (onlyA : ∀ z q, 2 ≤ q.val → a z q = .empty) (onlyB : ∀ z q, 2 ≤ q.val → b z q = .empty)
      (liveA : hasMaterial a = true) (accepted : acceptsHalfArb b = true) : acceptsHalfArb a = true := by
    have steady := (acceptsHalfArb_iff b).mp accepted
    have liveB := hasMaterial_of_columnPrefix prefixAB liveA
    have same := acceptsHalfArb_tail_invariant ⟨(hasMaterial_iff a).mp liveA,onlyA⟩
      ⟨(hasMaterial_iff b).mp liveB,onlyB⟩ stable steady.1
      (columnPrefix_preserves_A steady.2.1 prefixAB) steady.2.1 prefixAB
    exact same.trans accepted
  refine splitArb_of_accepted_halves x k cut keeps live pref delta ?_ ?_
  · intro liveFront
    have widened := hasMaterial_of_columnPrefix halves.1 liveFront
    apply carries halves.1 frontStable (frontHalf_confined _ _) (frontHalf_confined _ _) liveFront
    rcases tested with ⟨_,_,yesFront,_⟩ | ⟨deadFront,_,_⟩ | ⟨_,yesFront,_⟩
    · exact yesFront
    · rw [deadFront] at widened
      exact Bool.noConfusion widened
    · exact yesFront
  · intro liveBack
    have widened := hasMaterial_of_columnPrefix halves.2 liveBack
    apply carries halves.2 backStable (backHalf_confined _ _) (backHalf_confined _ _) liveBack
    rcases tested with ⟨_,_,_,yesBack⟩ | ⟨_,_,yesBack⟩ | ⟨_,_,deadBack⟩
    · exact yesBack
    · exact yesBack
    · rw [deadBack] at widened
      exact Bool.noConfusion widened

/-- A zero-pin source gives an accepted prefix extending the closure on its seam. -/
def SourceLeavesSplit (x : Skeleton (FourConfig H positive)) : Prop :=
  (∃ r, RootFamily r ∧ SpatialMake r ∧ TailForm r x 0) →
    ∃ k ∈ [0, 1], ∃ other,
      (∃ cut, minimalStart x k = some cut ∧ ∀ q, cut q ≤ other q) ∧ SplitArb x k other

private theorem splitArb_accepts_front (T : Skeleton (FourConfig H positive)) (start : Nat)
    (cut : Fin 4 → Nat) (accept : SplitArb T start cut) :
    hasMaterial (frontHalf (prefixGrid T cut) start) = true →
      acceptsHalfArb (frontHalf (prefixGrid T cut) start) = true := by
  obtain ⟨_,_,_,tested⟩ := accept
  intro live
  rcases tested with ⟨_,_,yes,_⟩ | ⟨dead,_,_⟩ | ⟨_,yes,_⟩
  · exact yes
  · rw [dead] at live
    exact Bool.noConfusion live
  · exact yes

private theorem splitArb_accepts_back (T : Skeleton (FourConfig H positive)) (start : Nat)
    (cut : Fin 4 → Nat) (accept : SplitArb T start cut) :
    hasMaterial (backHalf (prefixGrid T cut) start) = true →
      acceptsHalfArb (backHalf (prefixGrid T cut) start) = true := by
  obtain ⟨_,_,_,tested⟩ := accept
  intro live
  rcases tested with ⟨_,_,_,yes⟩ | ⟨_,_,yes⟩ | ⟨_,_,dead⟩
  · exact yes
  · exact yes
  · rw [dead] at live
    exact Bool.noConfusion live

/-- The equivalence follows from accepting a source split and transporting its verdict to the minimum. -/
theorem zeroPin_iff_minimalStart_arb_of_split_transport (x : Skeleton (FourConfig H positive)) (good : A x)
    (crystal : ∃ z q, x z q = .C) (mono : SplitVerdictStable x)
    (source : SourceLeavesSplit x) :
    (∃ r, RootFamily r ∧ SpatialMake r ∧ TailForm r x 0) ↔ MinimalStartSplit x := by
  constructor
  · intro route
    obtain ⟨k, mem, other, ⟨cut, found, below⟩, split⟩ := source route
    exact ⟨k, mem, cut, found, mono k cut found ⟨other, below, split⟩⟩
  · rintro ⟨k, _, cut, found, split⟩
    obtain ⟨root, made, tail⟩ :=
      minimalStart_certified_zeroPin_arb x k good crystal found
        (splitArb_accepts_front x k cut split) (splitArb_accepts_back x k cut split)
    exact ⟨_, root, made, tail⟩

/-- Half completeness at every height turns any zero-pin source into an accepted split
above the minimum prefix of one of the two seams. -/
theorem sourceLeavesSplit_of_half_complete {H : Nat} {positive : 0 < H}
    (halfComplete : ∀ h : Skeleton (FourConfig H positive), StandardHalf h → SpatialMake h → acceptsHalfArb h = true)
    (x : Skeleton (FourConfig H positive)) (crystal : ∃ z q, x z q = .C) :
    SourceLeavesSplit x := by
  rintro ⟨r,root,made,tail⟩
  have xMade := tailForm_preserves_spatialMake rfl made tail
  obtain ⟨k,small,cut,feasible,keeps,halves⟩ := route_seam_data root made tail crystal
  obtain ⟨minimum,found,below⟩ := minimalStart_minimal x k (spatialMake_implies_A _ xMade) feasible
  obtain ⟨_,live,pref,delta,_,_⟩ := feasible
  let a := frontHalf (prefixGrid x cut) k
  let b := backHalf (prefixGrid x cut) k
  have acceptanceA (ha : hasMaterial a = true) : acceptsHalfArb a = true :=
    halfComplete a ⟨(hasMaterial_iff a).mp ha,frontHalf_confined _ _⟩ (halves.1 ((hasMaterial_iff a).mp ha))
  have acceptanceB (hb : hasMaterial b = true) : acceptsHalfArb b = true :=
    halfComplete b ⟨(hasMaterial_iff b).mp hb,backHalf_confined _ _⟩ (halves.2 ((hasMaterial_iff b).mp hb))
  have split := splitArb_of_accepted_halves x k cut keeps live pref delta acceptanceA acceptanceB
  exact ⟨k,small,cut,⟨minimum,found,below⟩,split⟩

/-- Arbitrary-height zero-pin recognition follows from half recognition completeness. -/
theorem zeroPin_iff_minimalStart_arb_of_half_complete {H : Nat} {positive : 0 < H}
    (halfComplete : ∀ h : Skeleton (FourConfig H positive), StandardHalf h → SpatialMake h → acceptsHalfArb h = true)
    (x : Skeleton (FourConfig H positive)) (good : A x) (crystal : ∃ z q, x z q = .C) :
    (∃ r, RootFamily r ∧ SpatialMake r ∧ TailForm r x 0) ↔ MinimalStartSplit x :=
  zeroPin_iff_minimalStart_arb_of_split_transport x good crystal
    (splitVerdictStable_of_tail_invariant x good crystal)
    (sourceLeavesSplit_of_half_complete halfComplete x crystal)

/-- A certified split supplies a minimum prefix on its seam. -/
theorem minimalStart_isSome_of_split (x : Skeleton (FourConfig H positive))
    (rec : MinimalStartSplit x) :
    (minimalStart x 0).isSome = true ∨ (minimalStart x 1).isSome = true := by
  obtain ⟨k, mem, cut, found, _⟩ := rec
  have axes : k = 0 ∨ k = 1 := by simpa using mem
  rcases axes with rfl | rfl
  · exact Or.inl (by simp [found])
  · exact Or.inr (by simp [found])

/-- The enumerating zero-pin branch accepts a certified minimum prefix. -/
theorem solveZeroPinArb_of_minimalStart_split (x : Skeleton (FourConfig H positive))
    (good : A x) (crystal : ∃ z q, x z q = .C) (live : hasMaterial x = true)
    (rec : MinimalStartSplit x) : solveZeroPinArb x = true := by
  obtain ⟨k, mem, cut, found, split⟩ := rec
  obtain ⟨bound,_,_,_,_,_⟩ :=
    (minimalStart_sound x k good crystal found : ZeroPinSplitFeasible x k cut)
  have scan : scanStartArb x k = true := (scanStartArb_iff x k).mpr ⟨cut, bound, split⟩
  have axes : k = 0 ∨ k = 1 := by simpa using mem
  rcases axes with rfl | rfl
  · simp [solveZeroPinArb, live, scan]
  · simp [solveZeroPinArb, live, scan]

/-- The minimal prefixes decide whether a crystalline target has a zero-pin tail. -/
theorem zeroPin_iff_minimalStart_arb {H : Nat} {positive : 0 < H}
    (x : Skeleton (FourConfig H positive)) (good : A x) (crystal : ∃ z q, x z q = .C) :
    (∃ r, RootFamily r ∧ SpatialMake r ∧ TailForm r x 0) ↔ MinimalStartSplit x :=
  zeroPin_iff_minimalStart_arb_of_half_complete (fun h half => (four_half_make_iff_arb h half).mp) x good crystal

/-- The bounded inverse solver decides manufacturing at every positive height. -/
theorem solveFourArb_iff_spatialMake {H : Nat} {positive : 0 < H}
    (x : Skeleton (FourConfig H positive)) : solveFourArb x = true ↔ SpatialMake x :=
  solveFourArb_iff_of_half_complete (fun h half => (four_half_make_iff_arb h half).mp) x

def decidableSpatialMake_four_arb {H : Nat} {positive : 0 < H}
    (x : Skeleton (FourConfig H positive)) : Decidable (SpatialMake x) :=
  if eq : solveFourArb x = true then .isTrue ((solveFourArb_iff_spatialMake x).mp eq)
  else .isFalse (fun made => eq ((solveFourArb_iff_spatialMake x).mpr made))

def decidableMake_four_arb {H : Nat} {positive : 0 < H}
    (x : Shape (FourConfig H positive)) : Decidable (Make x) :=
  letI := decidableSpatialMake_four_arb (erase x)
  decidable_of_iff (SpatialMake (erase x)) (make_iff_spatialMake x).symm

end TMAM
