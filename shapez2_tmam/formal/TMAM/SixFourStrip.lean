import TMAM.SixFourHalfEquiv
import TMAM.Solver4

namespace TMAM

/-- The four-column example from Theory III, with its opposite half empty. -/
abbrev eightFour : Config := ⟨8, 4, by decide, by decide⟩

def blindSpot : Skeleton eightFour := fun z q =>
  match z.val, q.val with
  | 0, 0 => .N
  | 1, 0 => .C
  | 1, 1 | 1, 2 => .N
  | 0, 3 | 1, 3 | 2, 3 => .P
  | 3, 1 | 3, 2 | 3, 3 => .C
  | _, _ => .empty

theorem blindSpot_stable : Stable blindSpot := by
  funext z q
  exact (show ∀ (r : Fin 4) (s : Fin 8), spatialF blindSpot r s = blindSpot r s by decide +kernel) z q

theorem blindSpot_A : A blindSpot := by
  intro q
  exact (show ∀ s : Fin 8, admissible ((List.finRange 4).map (fun z => blindSpot z s)) = true by
    decide +kernel) q

/-- The contiguous three-column windows inside the four occupied columns. -/
def blindSpotWindow (start : Fin 2) : Skeleton sixFour := fun z q =>
  if kept : q.val < 3 then blindSpot z ⟨start.val + q.val, by change start.val + q.val < 8; omega⟩ else .empty

/-- The two internal three-column windows avoid both orientations of the forbidden scan. -/
theorem blindSpot_windows_avoid_forbidden (start : Fin 2) :
    sixFourForbidden (blindSpotWindow start) = false ∧
      sixFourForbidden (mirror6 (blindSpotWindow start)) = false :=
  (show ∀ k : Fin 2, sixFourForbidden (blindSpotWindow k) = false ∧
    sixFourForbidden (mirror6 (blindSpotWindow k)) = false by decide +kernel) start

/-- The native half-width of the strip is `k + 2`. -/
abbrev stripConfig (k : Nat) : Config := ⟨2 * (k + 2), 4, by omega, by decide⟩

def stripInner (k : Nat) (i : Fin k) : Fin (stripConfig k).n := ⟨i.val + 1, by change i.val + 1 < 2 * (k + 2); omega⟩

def stripRight (k : Nat) : Fin (stripConfig k).n := ⟨k + 1, by change k + 1 < 2 * (k + 2); omega⟩

/-- A strip with `k` interior columns on the front side of the native ring. -/
structure StripHalf (k : Nat) (x : Skeleton (stripConfig k)) : Prop where
  positive : 0 < k
  admissible : A x
  stable : Stable x
  confined : ∀ z q, k + 2 ≤ q.val → x z q = .empty
  leftGround : x 0 0 ≠ .empty
  leftLow : x 1 0 = .N ∨ x 1 0 = .C
  leftTop : x 3 0 = .empty ∨ x 3 0 = .P
  innerGround : ∀ i, x 0 (stripInner k i) = .empty
  innerLow : ∀ i, x 1 (stripInner k i) = .N
  innerTop : ∀ i, x 3 (stripInner k i) = .N ∨ x 3 (stripInner k i) = .C
  rightFull : ∀ z, x z (stripRight k) ≠ .empty
  rightLow : x 1 (stripRight k) = .P
  rightTop : x 3 (stripRight k) = .N ∨ x 3 (stripRight k) = .C

/-- The three proposed construction branches for a strip. -/
def StripBranches (k : Nat) (x : Skeleton (stripConfig k)) : Prop :=
  (∃ i, x 2 (stripInner k i) ≠ .empty) ∨
  ((∀ i, x 3 (stripInner k i) = .N) ∧ x 3 (stripRight k) = .N) ∨
  (x 1 0 = .N ∧ x 2 0 ≠ .C ∧ x 2 (stripRight k) = .P)

private def stripObstructionColumn (k q : Nat) (z : Fin 4) : Role :=
  if q = 0 then (match z.val with | 0 => .N | 1 => .C | _ => .empty)
  else if q = k + 1 then (if z.val < 3 then .P else .C)
  else if q < k + 1 then (match z.val with | 1 => .N | 3 => .C | _ => .empty)
  else .empty

/-- The proposed obstruction at every strip length. -/
def badStrip (k : Nat) : Skeleton (stripConfig k) := fun z q => stripObstructionColumn k q.val z

theorem badStrip_two : badStrip 2 = blindSpot := by
  funext z q
  exact (show ∀ (a : Fin 4) (b : Fin 8), badStrip 2 a b = blindSpot a b by decide +kernel) z q

/-- The pattern obeys the column language at every length. -/
theorem badStrip_A (k : Nat) : A (badStrip k) := by
  intro q
  change admissible ((List.finRange 4).map (stripObstructionColumn k q.val)) = true
  have leftColumn : admissible ((List.finRange 4).map (fun z =>
      match z.val with | 0 => Role.N | 1 => .C | _ => .empty)) = true := by decide +kernel
  have rightColumn : admissible ((List.finRange 4).map (fun z =>
      if z.val < 3 then Role.P else .C)) = true := by decide +kernel
  have innerColumn : admissible ((List.finRange 4).map (fun z =>
      match z.val with | 1 => Role.N | 3 => .C | _ => .empty)) = true := by decide +kernel
  have emptyColumn : admissible ((List.finRange 4).map (fun _ => Role.empty)) = true := by decide +kernel
  unfold stripObstructionColumn
  by_cases left : q.val = 0
  · simp only [left, ite_true]
    exact leftColumn
  by_cases right : q.val = k + 1
  · simp only [right, ite_true]
    exact rightColumn
  by_cases interior : q.val < k + 1
  · simp only [left, right, interior, ite_false, ite_true]
    exact innerColumn
  · simp only [left, right, interior, ite_false]
    exact emptyColumn

/-- None of the proposed constructive branches applies to the obstruction pattern. -/
theorem badStrip_no_branch (k : Nat) : ¬ StripBranches k (badStrip k) := by
  have mid (i : Fin k) : badStrip k 2 (stripInner k i) = .empty := by
    change stripObstructionColumn k (i.val+1) 2 = .empty
    simp only [stripObstructionColumn, show i.val+1 ≠ 0 by omega,
      show i.val+1 ≠ k+1 by omega, show i.val+1 < k+1 by omega, ite_false, ite_true]
  have right : badStrip k 3 (stripRight k) = .C := by
    change stripObstructionColumn k (k+1) 3 = .C
    simp only [stripObstructionColumn, show k+1 ≠ 0 by omega, ite_false, ite_true]
    rfl
  have left : badStrip k 1 0 = .C := by
    change stripObstructionColumn k 0 1 = .C
    rfl
  rintro (⟨i,live⟩ | ⟨_,normal⟩ | ⟨normal,_,_⟩)
  · exact live (mid i)
  · exact Role.noConfusion (right.symm.trans normal)
  · exact Role.noConfusion (left.symm.trans normal)

/-- The ordinary low band reaches the left foot and the crystal high band
reaches the right pin column at every width. -/
theorem badStrip_grounded (k : Nat) : G (badStrip k) := by
  let x := badStrip k
  let raw := Grid.raw .empty x
  let path (z : Nat) (q : Fin (stripConfig k).n) :=
    Reaches (occupied raw 4) (supportWalk raw) (·.z == 0) (⟨z,q⟩ : Site (stripConfig k).n)
  have reads (z : Fin 4) (q : Fin (stripConfig k).n) : raw ⟨z.val,q⟩ = stripObstructionColumn k q.val z := by
    change (if h : z.val < 4 then x ⟨z.val,h⟩ q else .empty) = _
    rw [dite_eq_left z.isLt]
    rfl
  have left0 : raw ⟨0,0⟩ = .N := (reads (0 : Fin 4) 0).trans rfl
  have left1 : raw ⟨1,0⟩ = .C := (reads (1 : Fin 4) 0).trans rfl
  have inner (q : Fin (stripConfig k).n) (lo : 0 < q.val) (hi : q.val < k+1) (z : Fin 4) :
      raw ⟨z.val,q⟩ = (match z.val with | 1 => .N | 3 => .C | _ => .empty) := by
    rw [reads]
    simp [stripObstructionColumn, show q.val ≠ 0 by omega, show q.val ≠ k+1 by omega, hi]
  have right (z : Fin 4) : raw ⟨z.val,stripRight k⟩ = (if z.val < 3 then .P else .C) := by
    rw [reads]
    change stripObstructionColumn k (k+1) z = _
    simp [stripObstructionColumn]
  have site (z : Nat) (q : Fin (stripConfig k).n) (fit : z < 4) (live : raw ⟨z,q⟩ ≠ .empty) :
      (⟨z,q⟩ : Site (stripConfig k).n) ∈ occupied raw 4 := (occupied_iff _ _ _).mpr ⟨fit,live⟩
  have descend (z : Nat) (q : Fin (stripConfig k).n) (fit : z+1 < 4) (live : raw ⟨z+1,q⟩ ≠ .empty)
      (toward : path z q) : path (z+1) q :=
    .step (site _ _ fit live) (by simp [supportWalk,lowerStep]) toward
  have sideStep (z : Nat) (q r : Fin (stripConfig k).n) (fit : z < 4)
      (a : raw ⟨z,q⟩ = .N ∨ raw ⟨z,q⟩ = .C) (b : raw ⟨z,r⟩ = .N ∨ raw ⟨z,r⟩ = .C)
      (adj : ringAdjacent q r = true) (toward : path z r) : path z q := by
    have live : raw ⟨z,q⟩ ≠ .empty := by rcases a with h | h <;> simp [h]
    apply Reaches.step (site _ _ fit live) _ toward
    apply Bool.or_eq_true_iff.mpr
    left
    rcases a with ha | ha <;> rcases b with hb | hb <;> simp [connected,ha,hb,adj]
  have rightPath (z : Nat) (fit : z < 4) : path z (stripRight k) := by
    induction z with
    | zero => exact .seed (site _ _ fit (by have h := right 0; change raw ⟨0,stripRight k⟩ = .P at h; simp [h])) rfl
    | succ z ih =>
      apply descend z _ fit _ (ih (by omega))
      rw [right ⟨z+1,fit⟩]
      split <;> decide
  have lowPath (q : Fin (stripConfig k).n) (hi : q.val < k+1) : path 1 q := by
    induction hq : q.val generalizing q with
    | zero =>
      have eq : q = 0 := Fin.ext hq
      subst q
      exact descend 0 _ (by decide) (by simp [left1]) (.seed (site _ _ (by decide) (by simp [left0])) rfl)
    | succ a ih =>
      let r : Fin (stripConfig k).n := ⟨a, by omega⟩
      have rHi : r.val < k+1 := by change a < k+1; omega
      have adj : ringAdjacent q r = true := by
        apply Bool.or_eq_true_iff.mpr
        right
        apply beq_iff_eq.mpr
        change (a+1) % (2*(k+2)) = q.val
        rw [Nat.mod_eq_of_lt (by omega),hq]
      apply sideStep 1 q r (by decide) (Or.inl (inner q (by omega) hi 1)) _ adj (ih r rHi rfl)
      by_cases zero : a = 0
      · exact Or.inr (by have eq : r = 0 := Fin.ext zero; rw [eq]; exact left1)
      · exact Or.inl (inner r (Nat.pos_of_ne_zero zero) rHi 1)
  have highPath (q : Fin (stripConfig k).n) (lo : 0 < q.val) (hi : q.val ≤ k+1) : path 3 q := by
    induction gap : k+1-q.val generalizing q with
    | zero =>
      have eq : q = stripRight k := Fin.ext (by change q.val = k+1; omega)
      subst q
      exact rightPath 3 (by decide)
    | succ a ih =>
      let r : Fin (stripConfig k).n := ⟨q.val+1, by change q.val + 1 < 2 * (k + 2); omega⟩
      have rHi : r.val ≤ k+1 := by change q.val+1 ≤ k+1; omega
      have adj : ringAdjacent q r = true := by
        apply Bool.or_eq_true_iff.mpr
        left
        apply beq_iff_eq.mpr
        change (q.val+1) % (2*(k+2)) = q.val+1
        exact Nat.mod_eq_of_lt (by omega)
      apply sideStep 3 q r (by decide) (Or.inr (inner q lo (by omega) 3)) _ adj
        (ih r (by change 0 < q.val+1; omega) rHi (by change k+1-(q.val+1) = a; omega))
      right
      by_cases boundary : r.val = k+1
      · have eq : r = stripRight k := Fin.ext boundary
        rw [eq]
        exact right 3
      · exact inner r (by change 0 < q.val+1; omega) (by omega) 3
  apply grounded_of_walks x
  rintro ⟨z,q⟩ point
  obtain ⟨fit,live⟩ := (occupied_iff raw 4 _).mp point
  change path z q
  by_cases ground : z = 0
  · subst z; exact .seed point rfl
  by_cases edge : q.val = k+1
  · have eq : q = stripRight k := Fin.ext edge
    subst q
    exact rightPath z fit
  by_cases left : q.val = 0
  · have eq : q = 0 := Fin.ext left
    subst q
    have row : z = 1 := by
      apply Classical.byContradiction
      intro ne
      apply live
      rw [reads ⟨z,fit⟩]
      simp only [stripObstructionColumn, Fin.val_zero, ite_true]
    subst z
    exact lowPath 0 (by simp)
  by_cases interior : q.val < k+1
  · have row : z = 1 ∨ z = 3 := by
      apply Classical.byContradiction
      intro ne
      apply live
      rw [inner q (by omega) interior ⟨z,fit⟩]
      have notLow : z ≠ 1 := fun h => ne (Or.inl h)
      have notHigh : z ≠ 3 := fun h => ne (Or.inr h)
      split <;> simp_all
    rcases row with rfl | rfl
    · exact lowPath q interior
    · exact highPath q (by omega) (by omega)
  exfalso
  apply live
  rw [reads ⟨z,fit⟩]
  simp [stripObstructionColumn,left,edge,interior]

theorem badStrip_stable (k : Nat) : Stable (badStrip k) := grounded_stable _ (badStrip_grounded k)

private theorem badStrip_inner_read (k : Nat) (i : Fin k) (z : Fin 4) :
    badStrip k z (stripInner k i) = (match z.val with | 1 => .N | 3 => .C | _ => .empty) := by
  change stripObstructionColumn k (i.val+1) z = _
  simp only [stripObstructionColumn, show i.val+1 ≠ 0 by omega,
    show i.val+1 ≠ k+1 by omega, show i.val+1 < k+1 by omega, ite_false, ite_true]

private theorem badStrip_right_read (k : Nat) (z : Fin 4) :
    badStrip k z (stripRight k) = if z.val < 3 then .P else .C := by
  change stripObstructionColumn k (k+1) z = _
  simp only [stripObstructionColumn, show k+1 ≠ 0 by omega, ite_false, ite_true]

/-- The pattern satisfies all geometric and static hypotheses of the strip criterion. -/
theorem badStrip_is_stripHalf (k : Nat) (positive : 0 < k) : StripHalf k (badStrip k) := by
  refine ⟨positive, badStrip_A k, badStrip_stable k, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z q beyond
    change stripObstructionColumn k q.val z = .empty
    simp [stripObstructionColumn, show q.val ≠ 0 by omega, show q.val ≠ k+1 by omega,
      show ¬q.val < k+1 by omega]
  · exact Role.noConfusion
  · exact Or.inr rfl
  · exact Or.inl rfl
  · intro i; exact badStrip_inner_read k i 0
  · intro i; exact badStrip_inner_read k i 1
  · intro i; exact Or.inr (badStrip_inner_read k i 3)
  · intro z
    rw [badStrip_right_read]
    split <;> decide
  · exact (badStrip_right_read k 1).trans rfl
  · exact Or.inr ((badStrip_right_read k 3).trans rfl)

/-- A crystal-complete column prefix of the obstruction must be the whole strip. -/
theorem badStrip_columnPrefix_rigid (k : Nat) (x : Skeleton (stripConfig k))
    (pref : ColumnPrefix x (badStrip k)) : x = badStrip k := by
  have cover (z : Fin 4) (q : Fin (stripConfig k).n) (live : badStrip k z q ≠ .empty) :
      ∃ top : Fin 4, z.val ≤ top.val ∧ badStrip k top q = .C := by
    change stripObstructionColumn k q.val z ≠ .empty at live
    by_cases left : q.val = 0
    · refine ⟨1,?_,?_⟩
      · rw [show stripObstructionColumn k q.val z =
          (match z.val with | 0 => Role.N | 1 => .C | _ => .empty) by simp [stripObstructionColumn,left]] at live
        have lower : ∀ f : Fin 4, (match f.val with | 0 => Role.N | 1 => .C | _ => .empty) ≠ .empty → f.val ≤ 1 := by
          decide +kernel
        exact lower z live
      · change stripObstructionColumn k q.val 1 = .C
        rw [show stripObstructionColumn k q.val 1 =
          (match (1 : Fin 4).val with | 0 => Role.N | 1 => .C | _ => .empty) by simp [stripObstructionColumn,left]]
        rfl
    have bound : z.val ≤ (3 : Fin 4).val := by change z.val ≤ 3; omega
    refine ⟨3,bound,?_⟩
    change stripObstructionColumn k q.val 3 = .C
    by_cases right : q.val = k+1
    · simp only [stripObstructionColumn,right,ite_true]
      rfl
    by_cases interior : q.val < k+1
    · simp only [stripObstructionColumn,left,right,interior,ite_false,ite_true]
      rfl
    · exact (live (by simp [stripObstructionColumn,left,right,interior])).elim
  funext z q
  obtain ⟨cap,_,reads,retains⟩ := pref q
  by_cases live : badStrip k z q ≠ .empty
  · obtain ⟨top,below,crystal⟩ := cover z q live
    have keeps := retains top crystal
    rw [reads,ite_eq_left (by omega)]
  · have empty : badStrip k z q = .empty := Classical.byContradiction live
    rw [reads,empty,ite_self]

/-- A stack cannot be the first operation to make the obstruction from a controllable lower input. -/
theorem badStrip_stack_rigid (k : Nat) (lower upper : Skeleton (stripConfig k)) (controls : K lower)
    (eq : stack spatial lower upper = badStrip k) : lower = badStrip k := by
  apply badStrip_columnPrefix_rigid
  rw [← eq]
  exact columnPrefix_stack lower upper controls

/-- The interior band's low ordinary cell sits on the first layer above the empty ground row. -/
theorem badStrip_inner_low (k : Nat) (i : Fin k) :
    badStrip k 1 (stripInner k i) = .N := by
  change stripObstructionColumn k (i.val + 1) 1 = .N
  simp only [stripObstructionColumn, show i.val + 1 ≠ 0 by omega,
    show i.val + 1 ≠ k + 1 by omega, show i.val + 1 < k + 1 by omega, ite_false, ite_true]
  rfl

/-- The obstruction is not a legal base feed: its interior band carries a cell above
the ground row, where base material may hold nothing but ordinary ground cells. -/
theorem badStrip_no_base (k : Nat) (positive : 0 < k) : ¬ Base spatial (badStrip k) := by
  rintro ⟨_, ground⟩
  have cell : badStrip k 1 (stripInner k ⟨0, positive⟩) = Role.empty ∨
      ((1 : Fin 4).val = 0 ∧ badStrip k 1 (stripInner k ⟨0, positive⟩) = Role.N) :=
    ground 1 (stripInner k ⟨0, positive⟩)
  rw [badStrip_inner_low k ⟨0, positive⟩] at cell
  rcases cell with empty | ⟨zero, _⟩
  · exact Role.noConfusion empty
  · exact absurd zero (by decide)

/-- Painting only relabels colours, which the spatial skeleton discards: a painted
obstruction forces the obstruction itself as input. -/
theorem badStrip_paint_last (k : Nat) (color : Color) (x : Skeleton (stripConfig k))
    (eq : Unary.apply spatial (.paint color) x = badStrip k) : x = badStrip k := by
  exact eq

private theorem crystallize_preserves_noncrystal (k : Nat) (color : Color)
    (x : Skeleton (stripConfig k)) (z : Fin 4) (q : Fin (stripConfig k).n)
    (notCrystal : crystallize spatial color x z q ≠ .C) :
    x z q = crystallize spatial color x z q := by
  dsimp only [crystallize] at notCrystal ⊢
  split
  · rename_i fills
    rw [ite_eq_left fills] at notCrystal
    exact (notCrystal rfl).elim
  · rfl

theorem badStrip_no_crystallize (k : Nat) (positive : 0 < k) (color : Color)
    (x : Skeleton (stripConfig k)) : crystallize spatial color x ≠ badStrip k := by
  intro eq
  let q := stripInner k ⟨0, positive⟩
  have bottom : crystallize spatial color x 0 q = .empty := by
    rw [eq, badStrip_inner_read]
    rfl
  have above : crystallize spatial color x 1 q = .N := by
    rw [eq, badStrip_inner_low]
  have input0 := crystallize_preserves_noncrystal k color x 0 q (by rw [bottom]; decide)
  have input1 := crystallize_preserves_noncrystal k color x 1 q (by rw [above]; decide)
  rw [bottom] at input0
  rw [above] at input1
  have live : (⟨1, q⟩ : Site (stripConfig k).n) ∈ occupied (Grid.raw .empty x) 4 := by
    apply (occupied_iff _ _ _).mpr
    exact ⟨by change 1 < 4; decide, by simpa [Grid.raw] using (show x 1 q ≠ .empty from by rw [input1]; decide)⟩
  have seen : (occupied (Grid.raw .empty x) 4).any (fun p => (0 : Fin 4).val ≤ p.z) = true :=
    List.any_eq_true.mpr ⟨_, live, by simp⟩
  simp only [crystallize, spatial, id_eq, seen, Bool.true_and, input0] at bottom
  exact Role.noConfusion bottom

theorem badStrip_no_pin (k : Nat) (x : Skeleton (stripConfig k)) (good : A x) :
    pin spatial x ≠ badStrip k := by
  intro eq
  have crystal : Grid.raw .empty (pin spatial x) ⟨1, 0⟩ = .C := by
    rw [eq]
    rfl
  have origin := (pin_crystal_origin x ⟨1, 0⟩ (by change 1 < 4; decide) crystal).2
  have input : x 0 0 = .C := origin
  have ground := (pin_ground_pin_iff_of_A x good 0).mpr (by
    change x 0 0 ≠ .empty
    rw [input]
    decide)
  rw [eq] at ground
  exact Role.noConfusion ground

/-- 三列窗口从条带的 `start` 列开始读取。 -/
def stripWindow (k start : Nat) : Skeleton sixFour := fun z q =>
  if q.val < 3 then
    badStrip k z ⟨(start + q.val) % (stripConfig k).n, Nat.mod_lt _ (stripConfig k).widthPositive⟩
  else .empty

/-- 跨度至少为二时，任何完整的三列窗口都无法同时看到两端的地面支撑。 -/
theorem badStrip_windows_avoid_forbidden (k start : Nat) (wide : 2 ≤ k)
    (within : start + 2 ≤ k + 1) :
    sixFourForbidden (stripWindow k start) = false ∧
      sixFourForbidden (mirror6 (stripWindow k start)) = false := by
  let w := stripWindow k start
  have reject {x : Skeleton sixFour} (empty : x 0 0 = .empty ∨ x 0 2 = .empty) :
      sixFourForbidden x = false := by
    rcases empty with left | right
    · simp [sixFourForbidden, bilateralFailure6, left]
    · simp [sixFourForbidden, bilateralFailure6, right]
  have empty (q : Fin 6) (small : q.val < 3) (low : 0 < start + q.val)
      (high : start + q.val < k + 1) : w 0 q = .empty := by
    have bound : start + q.val < (stripConfig k).n := by
      change start + q.val < 2 * (k + 2)
      omega
    change (if q.val < 3 then stripObstructionColumn k ((start + q.val) % (stripConfig k).n) 0
      else .empty) = .empty
    rw [ite_eq_left small, Nat.mod_eq_of_lt bound]
    unfold stripObstructionColumn
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left high]
    rfl
  have endpoints : w 0 0 = .empty ∨ w 0 2 = .empty := by
    by_cases atLeft : start = 0
    · right
      apply empty 2 (by decide) <;> change _ < _ <;> simp [atLeft] <;> omega
    · left
      apply empty 0 (by decide) <;> change _ < _ <;> simp <;> omega
  refine ⟨reject endpoints, reject ?_⟩
  rcases endpoints with left | right
  · exact Or.inr left
  · exact Or.inl right

/-- The temporary top-helper branch of the three-column criterion, written as a strip. -/
def topHelperStrip : Skeleton (stripConfig 1) := fun z q =>
  match z.val, q.val with
  | 0, 0 | 1, 0 | 2, 0 => .N
  | 1, 1 | 3, 1 => .N
  | 0, 2 | 1, 2 => .P
  | 2, 2 => .N
  | 3, 2 => .C
  | _, _ => .empty

private theorem topHelperStrip_half : StripHalf 1 topHelperStrip := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (admissibleHalf6_iff topHelperStrip).mp (by decide)
  · funext z q
    exact (show ∀ (a : Fin 4) (b : Fin 6), spatialF topHelperStrip a b = topHelperStrip a b by decide +kernel) z q
  · decide
  · decide
  · exact Or.inl rfl
  · exact Or.inl rfl
  · decide
  · decide
  · decide
  · decide
  · rfl
  · exact Or.inr rfl

/-- The three branches in Theory III §4 omit a manufacturable strip already at `k = 1`. -/
theorem strip_three_branch_counterexample :
    StripHalf 1 topHelperStrip ∧ SpatialMake topHelperStrip ∧ ¬ StripBranches 1 topHelperStrip := by
  have half : StandardHalf6 topHelperStrip := ⟨⟨0,0,Role.noConfusion⟩, topHelperStrip_half.confined⟩
  refine ⟨topHelperStrip_half, bilateralB_make_of_top_helper topHelperStrip half
    topHelperStrip_half.admissible (by decide) rfl (Or.inl rfl), ?_⟩
  rintro (⟨i, live⟩ | ⟨_, top⟩ | ⟨_, _, stop⟩)
  · exact live ((by decide : ∀ j : Fin 1, topHelperStrip 2 (stripInner 1 j) = .empty) i)
  · exact Role.noConfusion top
  · exact Role.noConfusion stop

/-- Keeping the left end and the sole interior column cannot be repaired within `StripHalf`. -/
theorem no_stripHalf_completion_of_badStrip_one_left (x : Skeleton (stripConfig 1))
    (half : StripHalf 1 x) (agrees : ∀ z q, q.val ≤ 1 → x z q = badStrip 1 z q) : ¬ SpatialMake x := by
  have m0 : x 0 1 = .empty := (agrees 0 1 (by decide)).trans rfl
  have m1 : x 1 1 = .N := (agrees 1 1 (by decide)).trans rfl
  have m2 : x 2 1 = .empty := (agrees 2 1 (by decide)).trans rfl
  have m3 : x 3 1 = .C := (agrees 3 1 (by decide)).trans rfl
  have l1 : x 1 0 = .C := (agrees 1 0 (by decide)).trans rfl
  have obstruction : ForbiddenWindow6 x 0 1 2 :=
    ⟨by decide, m0, m1, m2, half.leftGround, half.leftLow, half.leftTop, half.rightFull, half.rightLow,
      half.rightTop, Or.inl ⟨m3, Or.inl l1⟩⟩
  intro made
  exact spatialMake_avoids_forbiddenWindow6 x made 0 1 2 obstruction

/-- The omitted construction cuts away a temporary crystal to the left of the interior top band. -/
def StripTopHelper (k : Nat) (x : Skeleton (stripConfig k)) : Prop :=
  x 3 1 = .N ∧ (x 2 0 = .N ∨ (x 1 0 = .N ∧ x 2 0 ≠ .C))

private theorem stripHalf_one_standard (x : Skeleton (stripConfig 1)) (h : StripHalf 1 x) : StandardHalf6 x :=
  ⟨⟨0,0,h.leftGround⟩, h.confined⟩

private theorem stripHalf_one_failure (x : Skeleton (stripConfig 1)) (h : StripHalf 1 x)
    (gap : x 2 1 = .empty) : bilateralFailure6 x = true := by
  have one : stripInner 1 0 = 1 := rfl
  have m0 := h.innerGround 0
  have m1 := h.innerLow 0
  have m3 := h.innerTop 0
  have right0 := h.rightFull 0
  have right2 := h.rightFull 2
  rw [one] at m0 m1 m3
  change x 0 2 ≠ .empty at right0
  change x 2 2 ≠ .empty at right2
  have rightPin : x 1 2 = .P := h.rightLow
  have rightTop : x 3 2 = .N ∨ x 3 2 = .C := h.rightTop
  rcases m3 with mid | mid <;> rcases h.leftLow with low | low <;>
    rcases h.leftTop with top | top <;> rcases rightTop with last | last <;>
    simp [bilateralFailure6, m0, m1, gap, mid, h.leftGround, low, top, right0, rightPin, right2, last] <;> decide

private theorem stripBranches_one_read (x : Skeleton (stripConfig 1)) :
    StripBranches 1 x ↔ x 2 1 ≠ .empty ∨ (x 3 1 = .N ∧ x 3 2 = .N) ∨
      (x 1 0 = .N ∧ x 2 0 ≠ .C ∧ x 2 2 = .P) := by
  have point (i : Fin 1) : stripInner 1 i = 1 := by
    have eq : i = 0 := Fin.ext (by have bounded := i.isLt; omega)
    rw [eq]
    rfl
  unfold StripBranches
  simp only [point, exists_const, forall_const]
  rfl

/-- At the three-column width, adding the top-helper branch restores the exact test. -/
theorem strip_four_make_iff_one (x : Skeleton (stripConfig 1)) (h : StripHalf 1 x) :
    SpatialMake x ↔ StripBranches 1 x ∨ StripTopHelper 1 x := by
  have half := stripHalf_one_standard x h
  rw [stripBranches_one_read]
  by_cases gap : x 2 1 = .empty
  · have shape := stripHalf_one_failure x h gap
    have descriptor := h.innerTop 0
    change x 3 1 = .N ∨ x 3 1 = .C at descriptor
    have test : bilateralB x = true ↔
        (x 2 1 ≠ .empty ∨ (x 3 1 = .N ∧ x 3 2 = .N) ∨
          (x 1 0 = .N ∧ x 2 0 ≠ .C ∧ x 2 2 = .P)) ∨ StripTopHelper 1 x := by
      rcases descriptor with mtop | mtop
      · by_cases low : x 1 0 = .N ∧ x 2 0 ≠ .C
        · obtain ⟨l1,l2⟩ := low
          simp [bilateralB, StripTopHelper, gap, mtop, l1, l2]
        · have third : ¬ (x 1 0 = .N ∧ x 2 0 ≠ .C ∧ x 2 2 = .P) := fun t => low ⟨t.1,t.2.1⟩
          simp [bilateralB, StripTopHelper, gap, mtop, low, third]
      · simp [bilateralB, StripTopHelper, gap, mtop, and_assoc]
    rw [← test]
    constructor
    · intro made
      cases result : bilateralB x
      · have forbidden : sixFourForbidden x = true := by rw [sixFourForbidden_eq_not_bilateralB x shape, result]; rfl
        exact (sixFourForbidden_not_spatialMake x half forbidden made).elim
      · rfl
    · intro hit
      exact six_four_half_sound x half ((acceptsHalf6_iff x).mpr
        ⟨h.stable, h.admissible, Or.inr (Or.inl (Bool.and_eq_true_iff.mpr ⟨shape,hit⟩))⟩)
  · have peel : peelB x = true := by
      cases flag : peelB x
      · have failed := bilateral_failure_shape x half h.stable h.admissible flag
        rcases failed with direct | mirror
        · exact (gap (bilateralFailure6_window x direct).2.2.1).elim
        · have blank := (bilateralFailure6_window (mirror6 x) mirror).2.2.1
          exact (gap blank).elim
      · rfl
    exact ⟨fun _ => Or.inl (Or.inl gap), fun _ => peelB_sound x half h.stable h.admissible peel⟩

/-- The corrected three-column test also decides manufacturing with labels. -/
theorem strip_four_make_iff_labeled_one (x : Shape (stripConfig 1)) (half : StripHalf 1 (erase x)) :
    Make x ↔ StripBranches 1 (erase x) ∨ StripTopHelper 1 (erase x) :=
  (make_iff_spatialMake x).trans (strip_four_make_iff_one (erase x) half)

/-! ## Tracing the obstruction through settlement -/

private abbrev StripCol (k : Nat) := Fin (stripConfig k).n
private abbrev stripTurn (k start : Nat) (q : StripCol k) : StripCol k :=
  turnCol (c := stripConfig k) q start

/-- A copy of the obstruction on a consecutive arc, with arbitrary columns outside the arc. -/
def BadStripWindow (k : Nat) (x : Skeleton (stripConfig k)) (start : Nat) : Prop :=
  ∀ (z : Fin 4) (q : StripCol k), q.val ≤ k + 1 → x z (stripTurn k start q) = badStrip k z q

private theorem stripInside_neighbor (k start : Nat) (q : StripCol k)
    (lo : 0 < q.val) (hi : q.val < k + 1) (p : StripCol k)
    (edge : ringAdjacent (stripTurn k start q) p = true) :
    ∃ t : StripCol k, p = stripTurn k start t ∧ t.val ≤ k + 1 := by
  let t := unturnCol (c := stripConfig k) p start
  have eq : stripTurn k start t = p := turn_unturn (c := stripConfig k) p start
  rw [← eq, rotate_adjacency (c := stripConfig k)] at edge
  refine ⟨t,eq.symm,?_⟩
  have n := t.isLt
  change t.val < 2 * (k + 2) at n
  rcases Bool.or_eq_true_iff.mp edge with forward | backward
  · have h := beq_iff_eq.mp forward
    change (q.val + 1) % (2 * (k + 2)) = t.val at h
    rw [Nat.mod_eq_of_lt (by omega)] at h
    omega
  · have h := beq_iff_eq.mp backward
    change (t.val + 1) % (2 * (k + 2)) = q.val at h
    by_cases noWrap : t.val + 1 < 2 * (k + 2)
    · rw [Nat.mod_eq_of_lt noWrap] at h; omega
    · have wrap : t.val + 1 = 2 * (k + 2) := by omega
      rw [wrap, Nat.mod_self] at h
      omega

private theorem inside_stripInner (q : StripCol k) (lo : 0 < q.val) (hi : q.val < k + 1) :
    ∃ i : Fin k, q = stripInner k i := by
  refine ⟨⟨q.val - 1, by omega⟩, Fin.ext ?_⟩
  change q.val = q.val - 1 + 1
  omega

private abbrev stripSettle (k : Nat) (raw : Raw (stripConfig k).n Role) (height : Nat) :
    Skeleton (stripConfig k) := collapse (stripConfig k) .empty id raw height []

private abbrev stripFixed (k : Nat) (raw : Raw (stripConfig k).n Role) (height : Nat) :
    Group (stripConfig k).n := (stationaryGroups (adhesionGroups raw height)).flatten

private theorem strip_readOrigin (k : Nat) (raw : Raw (stripConfig k).n Role) (height : Nat)
    (z : Fin 4) (q : StripCol k) {s : Site (stripConfig k).n}
    (pair : (⟨z.val,q⟩,s) ∈ settlement raw height []) : stripSettle k raw height z q = raw s := by
  simpa [Grid.raw, z.isLt] using (collapse_read_origin (stripConfig k) raw height pair z.isLt).2

private theorem strip_hasOrigin (k : Nat) (raw : Raw (stripConfig k).n Role) (height : Nat)
    (z : Fin 4) (q : StripCol k) (live : stripSettle k raw height z q ≠ .empty) :
    ∃ s : Site (stripConfig k).n, (⟨z.val,q⟩,s) ∈ settlement raw height [] :=
  collapse_has_origin (stripConfig k) raw height
    ((occupied_iff _ _ _).mpr ⟨z.isLt, by simpa [Grid.raw, z.isLt] using live⟩)

private theorem strip_fixedPair (k : Nat) (raw : Raw (stripConfig k).n Role) (height : Nat)
    {p : Site (stripConfig k).n} (fixed : p ∈ stripFixed k raw height) : (p,p) ∈ settlement raw height [] := by
  obtain ⟨g,hg,hp⟩ := List.mem_flatten.mp fixed
  exact settlement_keeps_fixed raw height [] hg hp

private theorem strip_crystalFixed (k : Nat) (raw : Raw (stripConfig k).n Role) (height : Nat)
    (z : Fin 4) (q : StripCol k) (crystal : stripSettle k raw height z q = .C) :
    ⟨z.val,q⟩ ∈ stripFixed k raw height := by
  obtain ⟨s,pair⟩ := strip_hasOrigin k raw height z q (by rw [crystal]; decide)
  have role := (strip_readOrigin k raw height z q pair).symm.trans crystal
  have same := settlement_crystal_fixed raw height [] pair role
  subst s
  exact List.mem_flatten.mpr (settlement_crystal_group_fixed raw height pair role)

private theorem strip_low_fixed_of_left_fixed (k start : Nat) (raw : Raw (stripConfig k).n Role) (height : Nat)
    (leftFixed : (⟨1,stripTurn k start 0⟩ : Site (stripConfig k).n) ∈ stripFixed k raw height)
    (ground : ∀ j, stripSettle k raw height 0 (stripTurn k start (stripInner k j)) = .empty)
    (low : ∀ j, stripSettle k raw height 1 (stripTurn k start (stripInner k j)) = .N)
    (rightPin : stripSettle k raw height 1 (stripTurn k start (stripRight k)) = .P) (i : Fin k) :
    (⟨1,stripTurn k start (stripInner k i)⟩ : Site (stripConfig k).n) ∈ stripFixed k raw height := by
  let x := stripSettle k raw height
  let left := stripTurn k start 0
  let l : Site (stripConfig k).n := ⟨1,left⟩
  let p : Site (stripConfig k).n := ⟨1,stripTurn k start (stripInner k i)⟩
  let view : Raw (stripConfig k).n Role := fun a => if a = l then .empty else Grid.raw .empty x a
  let inBand (a : Site (stripConfig k).n) := ∃ j : Fin k, a = ⟨1,stripTurn k start (stripInner k j)⟩
  have live : p ∈ occupied (Grid.raw .empty x) 4 := by
    apply (occupied_iff _ _ _).mpr
    refine ⟨by change 1 < 4; decide, ?_⟩
    have h : x 1 (stripTurn k start (stripInner k i)) = .N := low i
    change x 1 (stripTurn k start (stripInner k i)) ≠ .empty
    rw [h]; decide
  have span (a b : Site (stripConfig k).n) (inside : inBand a) (edge : connected view a b = true) : inBand b := by
    obtain ⟨j,rfl⟩ := inside
    let q := stripInner k j
    let q' := stripTurn k start q
    obtain ⟨bz,bq⟩ := b
    have notLeft : q' ≠ left := by
      intro same
      have bad : j.val + 1 = 0 := congrArg Fin.val (turnCol_injective (c := stripConfig k) start same)
      omega
    have role : view ⟨1,q'⟩ = .N := by
      have reads : x 1 q' = .N := low j
      have loc : (⟨1,q'⟩ : Site (stripConfig k).n) ≠ l := fun eq => notLeft (congrArg Site.q eq)
      simp only [view, ite_eq_right loc]
      exact reads
    have h : view ⟨bz,bq⟩ ≠ .empty ∧ view ⟨bz,bq⟩ ≠ .P ∧ 1 = bz ∧ ringAdjacent q' bq = true := by
      change connected view ⟨1,q'⟩ ⟨bz,bq⟩ = true at edge
      simpa [connected, role, Bool.and_eq_true, and_assoc] using edge
    obtain ⟨active,pin,heightEq,near⟩ := h
    subst bz
    obtain ⟨t,rfl,bound⟩ := stripInside_neighbor k start q (by change 0 < j.val+1; omega)
      (by have hj := j.isLt; change j.val+1 < k+1; omega) bq near
    by_cases zero : t.val = 0
    · have eq : t = 0 := Fin.ext zero
      subst t
      exact False.elim (active (by simp [view,l,left]))
    by_cases right : t.val = k + 1
    · have eq : t = stripRight k := Fin.ext right
      subst t
      have rightRole : x 1 (stripTurn k start (stripRight k)) = .P := rightPin
      by_cases omitted : (⟨1,stripTurn k start (stripRight k)⟩ : Site (stripConfig k).n) = l
      · exact False.elim (active (by simp [view,omitted]))
      · exact False.elim (pin (by simp [view,omitted,Grid.raw,rightRole]))
    · obtain ⟨a,rfl⟩ := inside_stripInner t (by omega) (by omega)
      exact ⟨a,rfl⟩
  have stays {a b : Site (stripConfig k).n}
      (path : ConnectedIn (occupied view 4) (connected view) a b) (inside : inBand a) : inBand b := by
    induction path with
    | seed _ done => exact (of_decide_eq_true done) ▸ inside
    | step _ bond rest ih => exact ih (span _ _ inside bond)
  apply Classical.byContradiction
  intro moving
  have keeps (a b : Site (stripConfig k).n) (pair : (a,b) ∈ settlement raw height [])
      (_ : a.z = p.z) (unfixed : b ∉ stripFixed k raw height) : view a = Grid.raw .empty x a := by
    by_cases atLeft : a = l
    · subst a
      exact (unfixed (settlement_unique_origin raw height [] pair (strip_fixedPair k raw height leftFixed) ▸ leftFixed)).elim
    · simp [view,atLeft]
  obtain ⟨u,v,path,vLive,below,_⟩ := collapse_at_row_moved_support (stripConfig k) raw height view live
    (by change 0 < 1; decide) moving keeps
  obtain ⟨j,rfl⟩ := stays path ⟨i,rfl⟩
  have step : stripTurn k start (stripInner k j) = v.q ∧ 1 = v.z + 1 := by simpa [lowerStep] using below
  have vEq : v = ⟨0,stripTurn k start (stripInner k j)⟩ := by
    cases v with
    | mk z q =>
      have h : z = 0 := by have h := step.2; change 1 = z+1 at h; omega
      have col := step.1
      change _ = q at col
      subst z
      subst q
      rfl
  subst v
  have h := ground j
  exact ((occupied_iff _ _ _).mp vLive).2 (by simpa [Grid.raw] using h)

/-- A fixed left crystal forces every cell in the low strip band to start at its output height. -/
theorem strip_low_fixed_of_left_crystal (k start : Nat) (raw : Raw (stripConfig k).n Role) (height : Nat)
    (leftCrystal : stripSettle k raw height 1 (stripTurn k start 0) = .C)
    (ground : ∀ j, stripSettle k raw height 0 (stripTurn k start (stripInner k j)) = .empty)
    (low : ∀ j, stripSettle k raw height 1 (stripTurn k start (stripInner k j)) = .N)
    (rightPin : stripSettle k raw height 1 (stripTurn k start (stripRight k)) = .P) (i : Fin k) :
    (⟨1,stripTurn k start (stripInner k i)⟩ : Site (stripConfig k).n) ∈ stripFixed k raw height :=
  strip_low_fixed_of_left_fixed k start raw height (strip_crystalFixed k raw height 1 _ leftCrystal)
    ground low rightPin i

/-- The low cells of the specific obstruction already occupy their output sites before gravity. -/
theorem badStripWindow_low_fixed (k start : Nat) (raw : Raw (stripConfig k).n Role) (height : Nat)
    (window : BadStripWindow k (stripSettle k raw height) start) (i : Fin k) :
    (⟨1,stripTurn k start (stripInner k i)⟩ : Site (stripConfig k).n) ∈ stripFixed k raw height := by
  have bound (j : Fin k) : (stripInner k j).val ≤ k+1 := by
    have h := j.isLt; change j.val+1 ≤ k+1; omega
  exact strip_low_fixed_of_left_crystal k start raw height ((window 1 0 (by simp)).trans rfl)
    (fun j => (window 0 _ (bound j)).trans (badStrip_inner_read k j 0))
    (fun j => (window 1 _ (bound j)).trans (badStrip_inner_low k j))
    ((window 1 _ (Nat.le_refl _)).trans ((badStrip_right_read k 1).trans rfl)) i

private theorem strip_groundFixed (k : Nat) (raw : Raw (stripConfig k).n Role) (height : Nat)
    (q : StripCol k) (fits : 0 < height) (live : raw ⟨0,q⟩ ≠ .empty) :
    (⟨0,q⟩ : Site (stripConfig k).n) ∈ stripFixed k raw height := by
  obtain ⟨g,hg,hp⟩ := adhesionGroups_cover raw height ((occupied_iff _ _ _).mpr ⟨fits,live⟩)
  exact List.mem_flatten.mpr ⟨g,stationaryGroups_ground _ hg (List.any_eq_true.mpr ⟨_,hp,rfl⟩),hp⟩

private theorem strip_connectedFixed (k : Nat) (raw : Raw (stripConfig k).n Role) (height : Nat)
    {a b : Site (stripConfig k).n} (fixed : b ∈ stripFixed k raw height)
    (live : a ∈ occupied raw height) (edge : connected raw a b = true) : a ∈ stripFixed k raw height := by
  obtain ⟨g,hg,hp⟩ := List.mem_flatten.mp fixed
  have group := stationaryGroups_subset _ hg
  have path : ConnectedIn (occupied raw height) (connected raw) a b :=
    .step live edge (.seed (adhesionGroups_occupied raw height group hp) (by simp))
  exact List.mem_flatten.mpr ⟨g,hg,adhesionGroups_closed raw height group hp path⟩

private theorem strip_readBelowFixed (k : Nat) (raw : Raw (stripConfig k).n Role) (height : Nat)
    (z : Fin 4) (q : StripCol k)
    (above : (⟨z.val+1,q⟩,⟨z.val+1,q⟩) ∈ settlement raw height [])
    (live : stripSettle k raw height z q ≠ .empty) :
    (⟨z.val,q⟩,⟨z.val,q⟩) ∈ settlement raw height [] := by
  obtain ⟨p, origin⟩ := strip_hasOrigin k raw height z q live
  have lo := settlement_nonascending raw height [] origin
  have hi := settlement_reflects_column_order raw height [] origin above rfl (by simp)
  have col := settlement_column raw height [] origin
  have row : p.z = z.val := by change p.z < z.val+1 at hi; change z.val ≤ p.z at lo; omega
  have eq : p = ⟨z.val,q⟩ := by cases p; simp_all
  subst p
  exact origin

private theorem strip_emptyGround (k : Nat) (raw : Raw (stripConfig k).n Role) (height : Nat) (fits : 0 < height)
    (q : StripCol k) (blank : stripSettle k raw height 0 q = .empty) : raw ⟨0,q⟩ = .empty := by
  by_cases h : raw ⟨0,q⟩ = .empty
  · exact h
  · exact (h ((strip_readOrigin k raw height 0 q (strip_fixedPair k raw height (strip_groundFixed k raw height q fits h))).symm.trans blank)).elim

private theorem strip_emptyUnderTop (k : Nat) (raw : Raw (stripConfig k).n Role) (height : Nat) (fits : 3 < height)
    (z : Fin 3) (q : StripCol k)
    (below : (⟨z.val,q⟩ : Site (stripConfig k).n) ∈ stripFixed k raw height)
    (blank : stripSettle k raw height ⟨z.val+1,by have h := z.isLt; change z.val+1 < 4; omega⟩ q = .empty) :
    raw ⟨z.val+1,q⟩ = .empty := by
  by_cases h : raw ⟨z.val+1,q⟩ = .empty
  · exact h
  · have live : (⟨z.val+1,q⟩ : Site (stripConfig k).n) ∈ occupied raw height :=
      (occupied_iff _ _ _).mpr ⟨by have bound := z.isLt; change z.val+1 < height; omega,h⟩
    have fixed := stationary_cell_above raw height z.val q below live
    exact (h ((strip_readOrigin k raw height ⟨z.val+1,by have bound := z.isLt; omega⟩ q
      (strip_fixedPair k raw height fixed)).symm.trans blank)).elim

/-- An obstruction window in the result of gravity was already present in its raw input. -/
theorem badStripWindow_raw_origin (k start : Nat) (positive : 0 < k)
    (raw : Raw (stripConfig k).n Role) (height : Nat) (fits : 3 < height)
    (window : BadStripWindow k (stripSettle k raw height) start)
    (z : Fin 4) (q : StripCol k) (inside : q.val ≤ k+1) :
    raw ⟨z.val,stripTurn k start q⟩ = badStrip k z q := by
  let l := stripTurn k start 0
  let r := stripTurn k start (stripRight k)
  have leftFixed := strip_crystalFixed k raw height 1 l ((window 1 0 (by simp)).trans rfl)
  have leftRead : stripSettle k raw height 0 l = raw ⟨0,l⟩ := by
    apply strip_readOrigin k raw height 0 l
    exact strip_readBelowFixed k raw height 0 l (strip_fixedPair k raw height leftFixed) (by
      have h : stripSettle k raw height 0 l = .N := (window 0 0 (by simp)).trans rfl
      rw [h]; decide)
  have left2 : raw ⟨2,l⟩ = .empty :=
    strip_emptyUnderTop k raw height fits 1 l leftFixed ((window 2 0 (by simp)).trans rfl)
  have left3 : raw ⟨3,l⟩ = .empty := by
    cases h : raw ⟨3,l⟩ with
    | empty => rfl
    | P =>
      obtain ⟨p, atP⟩ := settlement_noncrystal_origin raw height []
        (p := ⟨3,l⟩) ((occupied_iff _ _ _).mpr ⟨fits,by rw [h]; decide⟩) (by rw [h]; decide) (by simp)
      have lower := settlement_ordered raw height [] _ (strip_fixedPair k raw height leftFixed) _ atP rfl (by change 1 < 3; decide)
      have upper := settlement_nonascending raw height [] atP
      have col := settlement_column raw height [] atP
      have row : p.z = 2 ∨ p.z = 3 := by change 1 < p.z at lower; change p.z ≤ 3 at upper; omega
      have vanished (z : Fin 4) (e : p.z = z.val) (blank : badStrip k z 0 = .empty) : False := by
        have addr : p = ⟨z.val,l⟩ := by cases p; simp_all
        subst p
        have read := strip_readOrigin k raw height z l atP
        exact Role.noConfusion (h.symm.trans (read.symm.trans ((window z 0 (by simp)).trans blank)))
      exact (row.elim (fun e => vanished 2 e rfl) (fun e => vanished 3 e rfl)).elim
    | N | C =>
      let j : Fin k := ⟨0,positive⟩
      let u := stripTurn k start (stripInner k j)
      have high : stripSettle k raw height 3 u = .C := (window 3 (stripInner k j) (by
        have bound := j.isLt; change j.val + 1 ≤ k+1; omega)).trans (badStrip_inner_read k j 3)
      have topFixed := strip_crystalFixed k raw height 3 u high
      have c : raw ⟨3,u⟩ = .C := (strip_readOrigin k raw height 3 u (strip_fixedPair k raw height topFixed)).symm.trans high
      have adjacent : ringAdjacent l u = true := by
        change ringAdjacent (stripTurn k start 0) (stripTurn k start (stripInner k j)) = true
        rw [rotate_adjacency (c := stripConfig k)]
        exact Bool.or_eq_true_iff.mpr (Or.inl (beq_iff_eq.mpr (by change 1 % (2*(k+2)) = 1; rw [Nat.mod_eq_of_lt (by omega)])))
      have live : (⟨3,l⟩ : Site (stripConfig k).n) ∈ occupied raw height := (occupied_iff _ _ _).mpr ⟨fits,by rw [h]; decide⟩
      have edge : connected raw ⟨3,l⟩ ⟨3,u⟩ = true := by simp [connected, h, c, adjacent]
      have fixed := strip_connectedFixed k raw height topFixed live edge
      have read := strip_readOrigin k raw height 3 l (strip_fixedPair k raw height fixed)
      have blank : stripSettle k raw height 3 l = .empty := (window 3 0 (by simp)).trans rfl
      exact (((occupied_iff _ _ _).mp live).2 (read.symm.trans blank)).elim
  have rows : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := (by decide : ∀ t : Fin 4, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) z
  by_cases left : q = 0
  · subst q
    rcases rows with rfl | rfl | rfl | rfl
    · exact leftRead.symm.trans (window 0 0 inside)
    · exact (strip_readOrigin k raw height 1 l (strip_fixedPair k raw height leftFixed)).symm.trans (window 1 0 inside)
    · exact left2
    · exact left3
  by_cases right : q = stripRight k
  · subst q
    have live (z' : Fin 4) : stripSettle k raw height z' r ≠ .empty := by
      rw [show stripSettle k raw height z' r = badStrip k z' (stripRight k) from window z' _ inside, badStrip_right_read]
      split <;> decide
    have o3 := strip_fixedPair k raw height (strip_crystalFixed k raw height 3 r ((window 3 _ inside).trans ((badStrip_right_read k 3).trans rfl)))
    have o2 := strip_readBelowFixed k raw height 2 r o3 (live 2)
    have o1 := strip_readBelowFixed k raw height 1 r o2 (live 1)
    have o0 := strip_readBelowFixed k raw height 0 r o1 (live 0)
    rcases rows with rfl | rfl | rfl | rfl
    · exact (strip_readOrigin k raw height 0 r o0).symm.trans (window 0 _ inside)
    · exact (strip_readOrigin k raw height 1 r o1).symm.trans (window 1 _ inside)
    · exact (strip_readOrigin k raw height 2 r o2).symm.trans (window 2 _ inside)
    · exact (strip_readOrigin k raw height 3 r o3).symm.trans (window 3 _ inside)
  have lo : 0 < q.val := Nat.pos_of_ne_zero (fun e => left (Fin.ext e))
  have hi : q.val < k+1 := Nat.lt_of_le_of_ne inside (fun e => right (Fin.ext e))
  obtain ⟨i,rfl⟩ := inside_stripInner q lo hi
  let m := stripTurn k start (stripInner k i)
  have fixed1 := badStripWindow_low_fixed k start raw height window i
  rcases rows with rfl | rfl | rfl | rfl
  · exact (strip_emptyGround k raw height (by omega) m ((window 0 _ inside).trans (badStrip_inner_read k i 0))).trans
      (badStrip_inner_read k i 0).symm
  · exact (strip_readOrigin k raw height 1 m (strip_fixedPair k raw height fixed1)).symm.trans (window 1 _ inside)
  · exact (strip_emptyUnderTop k raw height fits 1 m fixed1 ((window 2 _ inside).trans (badStrip_inner_read k i 2))).trans
      (badStrip_inner_read k i 2).symm
  · have fixed3 := strip_crystalFixed k raw height 3 m ((window 3 _ inside).trans (badStrip_inner_read k i 3))
    exact (strip_readOrigin k raw height 3 m (strip_fixedPair k raw height fixed3)).symm.trans (window 3 _ inside)

/-- Stacking a grid that contains the obstruction requires the same window in the lower input. -/
theorem badStripWindow_stack_lower (k start : Nat) (positive : 0 < k)
    (lower upper : Skeleton (stripConfig k)) (window : BadStripWindow k (stack spatial lower upper) start) :
    BadStripWindow k lower start := by
  intro z q inside
  have read := badStripWindow_raw_origin k start positive (stackInput spatial lower upper) 9 (by decide) window z q inside
  have low : z.val < 5 := by have v := z.isLt; omega
  simpa [stackInput, spatial, Grid.raw, z.isLt, low] using read

/-- The ground row of a pin input cannot provide the obstruction's ordinary left foot. -/
theorem badStripWindow_no_pin (k start : Nat) (positive : 0 < k) (x : Skeleton (stripConfig k)) :
    ¬ BadStripWindow k (pin spatial x) start := by
  intro window
  have foot := badStripWindow_raw_origin k start positive (pinInput spatial x) 4 (by decide) window 0 0 (by simp)
  change (if Grid.raw Role.empty x ⟨0,stripTurn k start 0⟩ != .empty then .P else .empty) = Role.N at foot
  split at foot <;> exact Role.noConfusion foot

/-- A left crystal at row one or two keeps the entire inner low band in place, ruling out a last pin. -/
theorem strip_pin_excludes_left_crystal (k start : Nat) (x target : Skeleton (stripConfig k))
    (good : A x) (half : StripHalf k target) (crystal : target 1 0 = .C ∨ target 2 0 = .C)
    (window : ∀ z (q : StripCol k), q.val ≤ k+1 →
      pin spatial x z (turnCol (c := stripConfig k) q start) = target z q) : False := by
  let raw := pinInput spatial x
  let left := stripTurn k start 0
  have leftFixed : (⟨1,left⟩ : Site (stripConfig k).n) ∈ stripFixed k raw 4 := by
    rcases crystal with low | upper
    · exact strip_crystalFixed k raw 4 1 left ((window 1 0 (by simp)).trans low)
    · have fixed := strip_crystalFixed k raw 4 2 left ((window 2 0 (by simp)).trans upper)
      have live1 : stripSettle k raw 4 1 left ≠ .empty := by
        change pin spatial x 1 left ≠ .empty
        change pin spatial x 1 (stripTurn k start 0) ≠ .empty
        rw [window 1 0 (by simp)]
        rcases half.leftLow with role | role <;> simp [role]
      have pair1 := strip_readBelowFixed k raw 4 1 left (strip_fixedPair k raw 4 fixed) live1
      have live0 : stripSettle k raw 4 0 left ≠ .empty := fun empty => half.leftGround ((window 0 0 (by simp)).symm.trans empty)
      have pair0 := strip_readBelowFixed k raw 4 0 left pair1 live0
      have below : raw ⟨0,left⟩ ≠ .empty := fun empty => live0 ((strip_readOrigin k raw 4 0 left pair0).trans empty)
      have onGround := strip_groundFixed k raw 4 left (by decide) below
      have first : (⟨1,left⟩ : Site (stripConfig k).n) ∈ occupied raw 4 :=
        (occupied_iff _ _ _).mpr ⟨by change 1 < 4; decide,
          fun empty => live1 ((strip_readOrigin k raw 4 1 left pair1).trans empty)⟩
      exact stationary_cell_above raw 4 0 left onGround first
  have bound (j : Fin k) : (stripInner k j).val ≤ k+1 := by
    have h := j.isLt; change j.val+1 ≤ k+1; omega
  let i : Fin k := ⟨0,half.positive⟩
  let col := stripTurn k start (stripInner k i)
  have fixed := strip_low_fixed_of_left_fixed k start raw 4 leftFixed
    (fun j => (window 0 _ (bound j)).trans (half.innerGround j))
    (fun j => (window 1 _ (bound j)).trans (half.innerLow j))
    ((window 1 _ (Nat.le_refl _)).trans half.rightLow) i
  have result := (strip_readOrigin k raw 4 1 col (strip_fixedPair k raw 4 fixed)).symm.trans
    ((window 1 _ (bound i)).trans (half.innerLow i))
  have blank : x 0 col = .empty := by
    by_cases live : x 0 col = .empty
    · exact live
    have pin : pin spatial x 0 col = .P := (pin_ground_pin_iff_of_A x good col).mpr live
    exact Role.noConfusion (((window 0 _ (bound i)).trans (half.innerGround i)).symm.trans pin)
  have rawBlank : raw ⟨1,col⟩ = .empty := by
    simp [raw,pinInput,Grid.raw,blank,spatial]
  exact Role.noConfusion (rawBlank.symm.trans result)

private def stripCutMask (k : Nat) (x : Skeleton (stripConfig k)) (side : Side) : Raw (stripConfig k).n Role :=
  fun p => if side.keeps p.q then Grid.raw .empty x p else .empty

private abbrev stripCutRaw (k : Nat) (x : Skeleton (stripConfig k)) (side : Side) : Raw (stripConfig k).n Role :=
  removeBroken (stripCutMask k x side) (fusionGroups (Grid.raw .empty x) 4)

private theorem strip_fused_shape (k : Nat) (raw : Raw (stripConfig k).n Role) (a b : Site (stripConfig k).n)
    (edge : fused raw a b = true) : raw b = .C ∧ ((a.q = b.q ∧ (a.z + 1 = b.z ∨ b.z + 1 = a.z)) ∨
      (a.z = b.z ∧ ringAdjacent a.q b.q = true)) := by
  have bc : raw b = .C := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp edge).1).2
  have h := fused_connected raw a b edge
  dsimp only [connected] at h
  rcases Bool.or_eq_true_iff.mp h with v | h
  · obtain ⟨same, step⟩ := Bool.and_eq_true_iff.mp v
    exact ⟨bc,Or.inl ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp same).2,
      (Bool.or_eq_true_iff.mp step).imp beq_iff_eq.mp beq_iff_eq.mp⟩⟩
  · obtain ⟨same,near⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨bc,Or.inr ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp same).2,near⟩⟩

/-- The exact obstruction window also survives the reverse step through fusion deletion. -/
theorem badStripWindow_cut_input (k start : Nat) (positive : 0 < k)
    (x : Skeleton (stripConfig k)) (side : Side) (window : BadStripWindow k (cut spatial x side) start) :
    BadStripWindow k x start := by
  let orig := Grid.raw Role.empty x
  let mask := stripCutMask k x side
  let raw := stripCutRaw k x side
  let f := stripTurn k start
  have eq : cut spatial x side = stripSettle k raw 4 := collapse_spatial_prepared (stripConfig k) mask 4 (fusionGroups orig 4)
  have reads (z : Fin 4) (q : StripCol k) (inside : q.val ≤ k+1) : raw ⟨z.val,f q⟩ = badStrip k z q :=
    badStripWindow_raw_origin k start positive raw 4 (by decide) (eq ▸ window) z q inside
  have innerBound (i : Fin k) : (stripInner k i).val ≤ k+1 := by
    have h := i.isLt; change i.val + 1 ≤ k+1; omega
  have rBound : (stripRight k).val ≤ k+1 := Nat.le_refl _
  have lowLive (q : StripCol k) (inside : q.val ≤ k+1) : badStrip k 1 q ≠ .empty := by
    by_cases left : q.val = 0
    · have q0 : q = 0 := Fin.ext left
      subst q; change Role.C ≠ Role.empty; decide
    by_cases right : q.val = k+1
    · have qr : q = stripRight k := Fin.ext right
      subst q; rw [badStrip_right_read]; change Role.P ≠ Role.empty; decide
    · obtain ⟨i,rfl⟩ := inside_stripInner q (by omega) (by omega)
      rw [badStrip_inner_low]; decide +revert
  have keep (q : StripCol k) (inside : q.val ≤ k+1) : side.keeps (f q) = true := by
    cases h : side.keeps (f q)
    · exact (lowLive q inside ((window 1 q inside).symm.trans (cut_spatial_confined x side 1 (f q) h))).elim
    · rfl
  let broken := (fusionGroups orig 4).filter (fun g => g.any (fun p => mask p == .empty))
  have deleted (g : Group (stripConfig k).n) (hg : g ∈ broken) (p : Site (stripConfig k).n) (hp : p ∈ g) : raw p = .empty := by
    change (if broken.any (·.contains p) then .empty else mask p) = .empty
    rw [ite_eq_left (List.any_eq_true.mpr ⟨g,hg,by simpa using hp⟩)]
  have retained (g : Group (stripConfig k).n) (hg : g ∈ broken) (p q : Site (stripConfig k).n)
      (hp : p ∈ g) (hi : q.z < 4) (edge : fused orig p q = true) (live : raw q ≠ .empty) : False :=
    live (deleted g hg q (fusionGroups_closed_at_edge orig 4 (List.mem_filter.mp hg).1 hp hi
      (fused_symmetric orig p q ▸ edge)))
  have gCrystal (g : Group (stripConfig k).n) (hg : g ∈ broken) (p : Site (stripConfig k).n) (hp : p ∈ g) : orig p = .C :=
    fusionGroups_sites_crystal orig 4 (List.mem_filter.mp hg).1 hp
  have left0 : raw ⟨0,f 0⟩ = .N := (reads 0 0 (by simp)).trans rfl
  have left1 : raw ⟨1,f 0⟩ = .C := (reads 1 0 (by simp)).trans rfl
  have right0 : raw ⟨0,f (stripRight k)⟩ = .P := (reads 0 _ rBound).trans ((badStrip_right_read k 0).trans rfl)
  have inner1 (i : Fin k) : raw ⟨1,f (stripInner k i)⟩ = .N := (reads 1 _ (innerBound i)).trans (badStrip_inner_low k i)
  have inner3 (i : Fin k) : raw ⟨3,f (stripInner k i)⟩ = .C := (reads 3 _ (innerBound i)).trans (badStrip_inner_read k i 3)
  have blankHit (g : Group (stripConfig k).n) (hg : g ∈ broken) (z : Fin 4) (q : StripCol k)
      (inside : q.val ≤ k+1) (hp : (⟨z.val,f q⟩ : Site (stripConfig k).n) ∈ g) : badStrip k z q = .empty :=
    (reads z q inside).symm.trans (deleted g hg _ hp)
  have cannotDeleteGround (g : Group (stripConfig k).n) (hg : g ∈ broken) (i : Fin k)
      (base : (⟨0,f (stripInner k i)⟩ : Site (stripConfig k).n) ∈ g) : False := by
    let p : Site (stripConfig k).n := ⟨0,f (stripInner k i)⟩
    let domain := (sites (stripConfig k).n 4).filter (fun s => orig s == .C)
    let floorBand (u : Site (stripConfig k).n) := ∃ j : Fin k, u = ⟨0,f (stripInner k j)⟩
    have insideStep (u v : Site (stripConfig k).n) (zone : floorBand u) (edge : fused orig u v = true)
        (vBound : v.z < 4) (uIn : u ∈ g) : floorBand v := by
      obtain ⟨j,rfl⟩ := zone
      obtain ⟨_,geom⟩ := strip_fused_shape k orig _ _ edge
      have vIn := fusionGroups_closed_at_edge orig 4 (List.mem_filter.mp hg).1 uIn vBound (fused_symmetric orig _ _ ▸ edge)
      rcases geom with ⟨col,high | low⟩ | ⟨same,near⟩
      · have loc : v = ⟨1,f (stripInner k j)⟩ := by cases v; simp_all
        exact False.elim (Role.noConfusion ((inner1 j).symm.trans (deleted g hg _ (loc ▸ vIn))))
      · change v.z + 1 = 0 at low; omega
      · obtain ⟨q,turn,bound⟩ := stripInside_neighbor k start (stripInner k j)
          (by change 0 < j.val+1; omega) (by have h := j.isLt; change j.val+1 < k+1; omega) v.q near
        by_cases left : q.val = 0
        · have qEq : q = 0 := Fin.ext left
          subst q
          have loc : v = ⟨0,f 0⟩ := by cases v; simp_all [f]
          exact False.elim (Role.noConfusion (left0.symm.trans (deleted g hg _ (loc ▸ vIn))))
        by_cases right : q.val = k+1
        · have qEq : q = stripRight k := Fin.ext right
          subst q
          have loc : v = ⟨0,f (stripRight k)⟩ := by cases v; simp_all [f]
          exact False.elim (Role.noConfusion (right0.symm.trans (deleted g hg _ (loc ▸ vIn))))
        · obtain ⟨a,rfl⟩ := inside_stripInner q (by omega) (by omega)
          exact ⟨a,by cases v; simp_all [f]⟩
    obtain ⟨dest, withDest, blank⟩ := List.any_eq_true.mp (List.mem_filter.mp hg).2
    obtain ⟨seed,_,shape⟩ := components_seed domain (fused orig) (List.mem_filter.mp hg).1
    have sourceReach : ConnectedIn domain (fused orig) p seed :=
      (reach_iff _ _ _ _).mp (by have here : p ∈ g := base; rw [shape] at here; exact here)
    have destReach : ConnectedIn domain (fused orig) dest seed :=
      (reach_iff _ _ _ _).mp (by rw [shape] at withDest; exact withDest)
    have route := connectedIn_trans sourceReach (connectedIn_symm (fun a b e => fused_symmetric orig a b ▸ e) destReach)
    have names {a b : Site (stripConfig k).n} (path : ConnectedIn domain (fused orig) a b)
        (aIn : a ∈ g) (zone : floorBand a) : floorBand b := by
      induction path with
      | seed _ hit => exact (of_decide_eq_true hit) ▸ zone
      | @step u v _ bond rest ih =>
        have vPoint := (List.mem_filter.mp (reaches_domain rest)).1
        have fits : v.z < 4 := by
          obtain ⟨row,inRange,h⟩ := List.mem_flatMap.mp vPoint
          obtain ⟨col,_,e⟩ := List.mem_map.mp h
          cases e; exact List.mem_range.mp inRange
        have vIn := fusionGroups_closed_at_edge orig 4 (List.mem_filter.mp hg).1 aIn fits
          (fused_symmetric orig u v ▸ bond)
        exact ih vIn (insideStep u v zone bond fits aIn)
    obtain ⟨j,rfl⟩ := names route base ⟨i,rfl⟩
    have rawRead : mask ⟨0,f (stripInner k j)⟩ = orig ⟨0,f (stripInner k j)⟩ := by
      simp [mask,stripCutMask,keep _ (innerBound j),orig]
    exact Role.noConfusion ((gCrystal g hg _ withDest).symm.trans (rawRead.symm.trans (beq_iff_eq.mp blank)))
  intro z q inside
  let p : Site (stripConfig k).n := ⟨z.val,f q⟩
  have spec : raw p = if broken.any (·.contains p) then .empty else mask p := rfl
  cases cutHit : broken.any (·.contains p)
  · have intact : raw p = orig p := by rw [spec,cutHit]; simp [mask,stripCutMask,p,keep q inside,orig]
    have origReads : orig p = x z (f q) := by simp [orig,p,Grid.raw,z.isLt]
    exact origReads.symm.trans (intact.symm.trans (reads z q inside))
  · obtain ⟨g,hg,member⟩ := List.any_eq_true.mp cutHit
    have hp : p ∈ g := by simpa using member
    have blank := blankHit g hg z q inside hp
    have zCases : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := (by decide : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) z
    by_cases l : q = 0
    · subst q
      have c := gCrystal g hg p hp
      rcases zCases with rfl | rfl | rfl | rfl
      · exact Role.noConfusion (show Role.N = Role.empty from blank)
      · exact Role.noConfusion (show Role.C = Role.empty from blank)
      · have crystal : orig ⟨1,f 0⟩ = .C := by
          rcases removeBroken_eq_or_empty mask (fusionGroups orig 4) ⟨1,f 0⟩ with kept | gone
          · have copy : mask ⟨1,f 0⟩ = orig ⟨1,f 0⟩ := by simp [mask,stripCutMask,keep 0 (by simp),orig]
            exact (kept.trans copy).symm.trans left1
          · exact Role.noConfusion (left1.symm.trans gone)
        have edge : fused orig p ⟨1,f 0⟩ = true := by change orig ⟨2,f 0⟩ = .C at c; simp [p, fused, connected, c, crystal]
        exact (retained g hg p _ hp (by change 1 < 4; decide) edge (by rw [left1]; decide)).elim
      · let i : Fin k := ⟨0,positive⟩
        let a := f (stripInner k i)
        have crystal : orig ⟨3,a⟩ = .C := by
          rcases removeBroken_eq_or_empty mask (fusionGroups orig 4) ⟨3,a⟩ with kept | gone
          · have copy : mask ⟨3,a⟩ = orig ⟨3,a⟩ := by simp [a,mask,stripCutMask,keep _ (innerBound i),orig]
            exact (kept.trans copy).symm.trans (inner3 i)
          · exact Role.noConfusion ((inner3 i).symm.trans gone)
        have near : ringAdjacent (f 0) a = true := by
          change ringAdjacent (stripTurn k start 0) (stripTurn k start (stripInner k i)) = true
          rw [rotate_adjacency (c := stripConfig k)]
          exact Bool.or_eq_true_iff.mpr (Or.inl (beq_iff_eq.mpr (by change 1 % (2*(k+2)) = 1; rw [Nat.mod_eq_of_lt (by omega)])))
        have edge : fused orig p ⟨3,a⟩ = true := by
          change orig ⟨3,f 0⟩ = .C at c
          change fused orig ⟨3,f 0⟩ ⟨3,a⟩ = true
          simp [fused,connected,c,crystal,near]
        exact (retained g hg p _ hp (by change 3 < 4; decide) edge (show raw ⟨3,a⟩ ≠ .empty from by rw [inner3 i]; decide)).elim
    by_cases r : q = stripRight k
    · subst q
      rw [badStrip_right_read] at blank
      split at blank <;> exact Role.noConfusion blank
    obtain ⟨i,rfl⟩ := inside_stripInner q (by have h : q.val ≠ 0 := fun e => l (Fin.ext e); omega)
      (by have h : q.val ≠ k+1 := fun e => r (Fin.ext e); omega)
    rcases zCases with rfl | rfl | rfl | rfl
    · exact (cannotDeleteGround g hg i hp).elim
    · exact Role.noConfusion ((badStrip_inner_low k i).symm.trans blank)
    · have c : orig ⟨2,f (stripInner k i)⟩ = .C := gCrystal g hg p hp
      have top : orig ⟨3,f (stripInner k i)⟩ = .C := by
        rcases removeBroken_eq_or_empty mask (fusionGroups orig 4) ⟨3,f (stripInner k i)⟩ with kept | gone
        · have copy : mask ⟨3,f (stripInner k i)⟩ = orig ⟨3,f (stripInner k i)⟩ := by
            simp [mask,stripCutMask,keep _ (innerBound i),orig]
          exact (kept.trans copy).symm.trans (inner3 i)
        · exact Role.noConfusion ((inner3 i).symm.trans gone)
      have edge : fused orig p ⟨3,f (stripInner k i)⟩ = true := by simp [p, fused, connected, c, top]
      exact (retained g hg p _ hp (by change 3 < 4; decide) edge (by rw [inner3 i]; decide)).elim
    · exact Role.noConfusion ((badStrip_inner_read k i 3).symm.trans blank)

private theorem settled_band_needs_support (k : Nat) (raw : Raw (stripConfig k).n Role)
    (y : Skeleton (stripConfig k)) (settled : y = stripSettle k raw 4)
    (band : Site (stripConfig k).n → Prop) (p : Site (stripConfig k).n)
    (live : p ∈ occupied (Grid.raw .empty y) 4) (inside : band p)
    (above : ∀ u, band u → 0 < u.z)
    (emptyBelow : ∀ u, band u → Grid.raw .empty y {u with z := u.z - 1} = .empty)
    (closed : ∀ u v, band u → v ∈ occupied (Grid.raw .empty y) 4 →
      connected (Grid.raw .empty y) u v = true → band v) : False := by
  subst y
  let after := Grid.raw .empty (stripSettle k raw 4)
  let groups := adhesionGroups raw 4
  let fixed := stationaryGroups groups
  have noLower (u v : Site (stripConfig k).n) (hu : band u) (hv : v ∈ occupied after 4)
      (lower : lowerStep u v = true) : False := by
    have coords : u.q = v.q ∧ u.z = v.z + 1 := by simpa [lowerStep] using lower
    have atV : v = {u with z := u.z - 1} := by cases u; cases v; simp_all
    exact ((occupied_iff _ _ _).mp hv).2 (atV ▸ emptyBelow u hu)
  have stays {a b} (route : Reaches (occupied after 4) (supportWalk after) (fun q => decide (q = b)) a)
      (ha : band a) : band b := by
    induction route with
    | seed _ yes => exact (of_decide_eq_true yes) ▸ ha
    | @step u v _ edge rest ih =>
      rcases Bool.or_eq_true_iff.mp edge with bond | lower
      · exact ih (closed u v ha (reaches_domain rest) bond)
      · exact (noLower u v ha (reaches_domain rest) lower).elim
  have survives (g : Group (stripConfig k).n) (hg : g ∈ fixed) (u : Site (stripConfig k).n)
      (hu : u ∈ g) : u ∈ occupied after 4 ∧ after u = raw u := by
    have orig := stationaryGroups_subset groups hg
    have within := ((occupied_iff _ _ _).mp (adhesionGroups_occupied raw 4 orig hu)).1
    exact collapse_read_origin (stripConfig k) raw 4 (settlement_keeps_fixed raw 4 [] hg hu) within
  by_cases isFixed : p ∈ fixed.flatten
  · obtain ⟨g,hg,hp⟩ := List.mem_flatten.mp isFixed
    have all (u) (hu : u ∈ g) : band u := stays
      (walk_of_group_connection raw after 4 4 _ (stationaryGroups_subset groups hg) (survives g hg) hp hu
        (.seed (survives g hg u hu).1 (by simp))) inside
    rcases stationaryGroups_supported groups hg with ground | ⟨h,hh,_,support⟩
    · obtain ⟨u,hu,zero⟩ := List.any_eq_true.mp ground
      exact (Nat.ne_of_gt (above u (all u hu))) (beq_iff_eq.mp zero)
    · obtain ⟨u,hu,hit⟩ := List.any_eq_true.mp support
      obtain ⟨v,hv,lower⟩ := List.any_eq_true.mp hit
      exact noLower u v (all u hu) (survives h hh v hv).1 lower
  · obtain ⟨u,v,route,down,edge,_⟩ := collapse_moved_support (stripConfig k) raw 4 live (above p inside) isFixed
    have promote {a b} (path : ConnectedIn (occupied after 4) (connected after) a b) :
        Reaches (occupied after 4) (supportWalk after) (fun q => decide (q = b)) a := by
      induction path with
      | seed h yes => exact .seed h yes
      | step h bond _ ih => exact .step h (Bool.or_eq_true_iff.mpr (Or.inl bond)) ih
    exact noLower u v (stays (promote route) inside) down edge

private structure StripBandGeometry (k : Nat) (target : Skeleton (stripConfig k)) : Prop where
  innerGround : ∀ i, target 0 (stripInner k i) = .empty
  innerLow : ∀ i, target 1 (stripInner k i) = .N
  innerGap : ∀ i, target 2 (stripInner k i) = .empty
  innerHigh : ∀ i, target 3 (stripInner k i) = .N ∨ target 3 (stripInner k i) = .C
  leftTop : target 3 0 = .empty ∨ target 3 0 = .P
  rightLow : target 1 (stripRight k) = .P

set_option maxHeartbeats 600000 in
private theorem strip_cut_band_needs_end (k start : Nat) (x target : Skeleton (stripConfig k)) (side : Side)
    (geometry : StripBandGeometry k target)
    (readKept : ∀ (z : Fin 4) (q : StripCol k), q.val ≤ k+1 → side.keeps (stripTurn k start q) = true →
      cut spatial x side z (stripTurn k start q) = target z q)
    (i : Fin k) (keepsInner : side.keeps (stripTurn k start (stripInner k i)) = true)
    (row : Nat) (useRow : row = 1 ∨ row = 3) :
    side.keeps (stripTurn k start (if row = 1 then 0 else stripRight k)) = true := by
  let f := stripTurn k start
  let y := cut spatial x side
  let after := Grid.raw .empty y
  let band (p : Site (stripConfig k).n) := ∃ j : Fin k, p = ⟨row,f (stripInner k j)⟩
  let stop : StripCol k := if row = 1 then 0 else stripRight k
  have rowBound : row < 4 := by omega
  have bound (j : Fin k) : (stripInner k j).val ≤ k+1 := by
    have h := j.isLt; change j.val+1 ≤ k+1; omega
  have read (z : Fin 4) (q : StripCol k) (inside : q.val ≤ k+1) :
      after ⟨z.val,f q⟩ = if side.keeps (f q) then target z q else .empty := by
    change Grid.raw .empty y ⟨z.val,f q⟩ = _
    rw [show Grid.raw .empty y ⟨z.val,f q⟩ = y z (f q) by simp [Grid.raw,z.isLt]]
    cases kept : side.keeps (f q)
    · simpa [kept,y] using cut_spatial_confined x side z (f q) kept
    · simpa [kept,y] using readKept z q inside kept
  cases stopKept : side.keeps (f stop)
  · exfalso
    have blankBelow (j : Fin k) : after ⟨row-1,f (stripInner k j)⟩ = .empty := by
      rcases useRow with rfl | rfl
      · simpa [geometry.innerGround] using read 0 (stripInner k j) (bound j)
      · simpa [geometry.innerGap] using read 2 (stripInner k j) (bound j)
    have rowRead (j : Fin k) : after ⟨row,f (stripInner k j)⟩ =
        if side.keeps (f (stripInner k j)) then (if h : row < 4 then target ⟨row,h⟩ (stripInner k j) else .empty) else .empty := by
      rw [dite_eq_left rowBound]
      exact read ⟨row,rowBound⟩ (stripInner k j) (bound j)
    have closed (u v) (hu : band u) (hv : v ∈ occupied after 4) (edge : connected after u v = true) : band v := by
      obtain ⟨j,rfl⟩ := hu
      obtain ⟨height,vLive⟩ := (occupied_iff _ _ _).mp hv
      rcases Bool.or_eq_true_iff.mp edge with vertical | horizontal
      · simp only [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true] at vertical
        obtain ⟨⟨⟨crystal, _⟩, col⟩, moves⟩ := vertical
        rcases useRow with atOne | atTop
        · have readLow := read 1 (stripInner k j) (bound j)
          rw [geometry.innerLow] at readLow
          rw [atOne] at crystal
          change after ⟨1,f (stripInner k j)⟩ = _ at readLow
          rw [readLow] at crystal
          split at crystal <;> exact Role.noConfusion crystal
        · change row+1 = v.z ∨ v.z+1 = row at moves
          have vRow : v.z = row - 1 := by omega
          have loc : v = ⟨row-1,f (stripInner k j)⟩ := by
            cases v; simp only [Site.mk.injEq]; exact ⟨vRow,col.symm⟩
          exact False.elim (vLive (loc ▸ blankBelow j))
      · simp only [Bool.and_eq_true, beq_iff_eq] at horizontal
        obtain ⟨⟨⟨⟨⟨_,_⟩,_⟩,notPin⟩,same⟩,near⟩ := horizontal
        obtain ⟨q,turn,boundQ⟩ := stripInside_neighbor k start (stripInner k j)
          (by change 0 < j.val+1; omega) (by have h := j.isLt; change j.val+1 < k+1; omega) v.q near
        have loc : v = ⟨row,f q⟩ := by cases v; simp_all [f]
        by_cases left : q.val = 0
        · have qEq : q = 0 := Fin.ext left
          subst q
          rcases useRow with rfl | rfl
          · have lost : side.keeps (f 0) = false := stopKept
            have blank : after ⟨1,f 0⟩ = .empty := by simpa [lost] using read 1 0 (by simp)
            exact False.elim (vLive (loc ▸ blank))
          · have value := read 3 0 (by simp)
            split at value
            · rcases geometry.leftTop with blank | pin
              · exact False.elim (vLive (loc ▸ (value.trans blank)))
              · have isPin : after v = .P := loc ▸ (value.trans pin)
                simp [isPin] at notPin
            · exact False.elim (vLive (loc ▸ value))
        by_cases right : q.val = k+1
        · have qEq : q = stripRight k := Fin.ext right
          subst q
          rcases useRow with rfl | rfl
          · have val := read 1 (stripRight k) (Nat.le_refl _)
            rw [geometry.rightLow] at val
            split at val
            · have isPin : after v = .P := loc ▸ val
              simp [isPin] at notPin
            · exact False.elim (vLive (loc ▸ val))
          · have lost : side.keeps (f (stripRight k)) = false := stopKept
            have blank : after ⟨3,f (stripRight k)⟩ = .empty := by
              have value := read 3 (stripRight k) (Nat.le_refl _)
              rw [ite_eq_right (by simpa using lost)] at value
              exact value
            exact False.elim (vLive (loc ▸ blank))
        · obtain ⟨a,rfl⟩ := inside_stripInner q (by omega) (by omega)
          exact ⟨a,loc⟩
    have live : (⟨row,f (stripInner k i)⟩ : Site (stripConfig k).n) ∈ occupied after 4 := by
      apply (occupied_iff _ _ _).mpr ⟨rowBound,?_⟩
      rw [rowRead, ite_eq_left keepsInner, dite_eq_left rowBound]
      rcases useRow with rfl | rfl
      · exact fun h => Role.noConfusion ((geometry.innerLow i).symm.trans h)
      · rcases geometry.innerHigh i with n | c
        · exact fun h => Role.noConfusion (n.symm.trans h)
        · exact fun h => Role.noConfusion (c.symm.trans h)
    have noFloor (u) (hu : band u) : 0 < u.z := by
      obtain ⟨j,rfl⟩ := hu; change 0 < row; omega
    have under (u) (hu : band u) : after {u with z := u.z-1} = .empty := by
      obtain ⟨j,rfl⟩ := hu; exact blankBelow j
    have settled : y = stripSettle k (stripCutRaw k x side) 4 :=
      collapse_spatial_prepared (stripConfig k) (stripCutMask k x side) 4 (fusionGroups (Grid.raw .empty x) 4)
    exact settled_band_needs_support k (stripCutRaw k x side) y settled band _ live ⟨i,rfl⟩ noFloor under closed
  · rfl

private theorem strip_merge_band (k start : Nat) (positive : 0 < k)
    (x y target : Skeleton (stripConfig k)) (geometry : StripBandGeometry k target)
    (window : ∀ z (q : StripCol k), q.val ≤ k+1 →
      mergeHalves (cut spatial x .front) (cut spatial y .back) z (stripTurn k start q) = target z q) :
    (∀ z (q : StripCol k), q.val ≤ k+1 → cut spatial x .front z (stripTurn k start q) = target z q) ∨
    (∀ z (q : StripCol k), q.val ≤ k+1 → cut spatial y .back z (stripTurn k start q) = target z q) := by
  let f := stripTurn k start
  let a := cut spatial x .front
  let b := cut spatial y .back
  have front (z : Fin 4) (q : StripCol k) (inside : q.val ≤ k+1) (kept : Side.front.keeps (f q) = true) :
      a z (f q) = target z q := by
    have value := window z q inside
    change (if Side.front.keeps (f q) then a z (f q) else b z (f q)) = _ at value
    simpa only [kept,ite_true] using value
  have compl (q : StripCol k) : Side.back.keeps q = !Side.front.keeps q := by
    simp [Side.keeps]
    by_cases front : q.val < k+2
    · rw [decide_eq_false (Nat.not_le_of_lt front), decide_eq_true front]; rfl
    · rw [decide_eq_true (Nat.le_of_not_gt front), decide_eq_false front]; rfl
  have back (z : Fin 4) (q : StripCol k) (inside : q.val ≤ k+1) (kept : Side.back.keeps (f q) = true) :
      b z (f q) = target z q := by
    have off : Side.front.keeps (f q) = false := by simpa [compl] using kept
    have value := window z q inside
    change (if Side.front.keeps (f q) then a z (f q) else b z (f q)) = _ at value
    simpa only [off,Bool.false_eq_true,ite_false] using value
  have fEnds (i : Fin k) (hit : Side.front.keeps (f (stripInner k i)) = true) :
      Side.front.keeps (f 0) = true ∧ Side.front.keeps (f (stripRight k)) = true :=
    ⟨strip_cut_band_needs_end k start x target .front geometry front i hit 1 (Or.inl rfl),
     strip_cut_band_needs_end k start x target .front geometry front i hit 3 (Or.inr rfl)⟩
  have bEnds (i : Fin k) (hit : Side.back.keeps (f (stripInner k i)) = true) :
      Side.back.keeps (f 0) = true ∧ Side.back.keeps (f (stripRight k)) = true :=
    ⟨strip_cut_band_needs_end k start y target .back geometry back i hit 1 (Or.inl rfl),
     strip_cut_band_needs_end k start y target .back geometry back i hit 3 (Or.inr rfl)⟩
  let i : Fin k := ⟨0,positive⟩
  have all (side : Side) (l : side.keeps (f 0) = true) (r : side.keeps (f (stripRight k)) = true)
      (inner : ∀ j : Fin k, side.keeps (f (stripInner k j)) = true)
      (q : StripCol k) (inside : q.val ≤ k+1) : side.keeps (f q) = true := by
    by_cases atL : q.val = 0
    · exact (Fin.ext atL : q = 0).symm ▸ l
    by_cases atR : q.val = k+1
    · exact (Fin.ext atR : q = stripRight k).symm ▸ r
    obtain ⟨j,rfl⟩ := inside_stripInner q (by omega) (by omega)
    exact inner j
  cases picked : Side.front.keeps (f (stripInner k i))
  · have ends := bEnds i (by simp [compl,picked])
    have inner (j : Fin k) : Side.back.keeps (f (stripInner k j)) = true := by
      cases h : Side.front.keeps (f (stripInner k j))
      · simp [compl,h]
      · have l := (fEnds j h).1
        simp [compl,l] at ends
    exact Or.inr (fun z q inside => back z q inside (all .back ends.1 ends.2 inner q inside))
  · have ends := fEnds i picked
    have inner (j : Fin k) : Side.front.keeps (f (stripInner k j)) = true := by
      cases h : Side.front.keeps (f (stripInner k j))
      · have l := (bEnds j (by simp [compl,h])).1
        simp [compl,ends.1] at l
      · rfl
    exact Or.inl (fun z q inside => front z q inside (all .front ends.1 ends.2 inner q inside))

/-- A strip with an empty inner third row comes entirely from one half-cut of an exchange. -/
theorem strip_gap_swap_projection (k start : Nat) (x y target : Skeleton (stripConfig k))
    (half : StripHalf k target) (gap : ∀ i, target 2 (stripInner k i) = .empty) (side : Side)
    (window : ∀ z (q : StripCol k), q.val ≤ k+1 →
      swap spatial x y side z (turnCol (c := stripConfig k) q start) = target z q) :
    (∃ outlet, ∀ z (q : StripCol k), q.val ≤ k+1 →
      cut spatial x outlet z (turnCol (c := stripConfig k) q start) = target z q) ∨
    (∃ outlet, ∀ z (q : StripCol k), q.val ≤ k+1 →
      cut spatial y outlet z (turnCol (c := stripConfig k) q start) = target z q) := by
  have geometry : StripBandGeometry k target :=
    ⟨half.innerGround,half.innerLow,gap,half.innerTop,half.leftTop,half.rightLow⟩
  cases side with
  | front =>
    exact (strip_merge_band k start half.positive x y target geometry window).imp
      (fun matched => ⟨.front,matched⟩) (fun matched => ⟨.back,matched⟩)
  | back =>
    exact (strip_merge_band k start half.positive y x target geometry window).symm.imp
      (fun matched => ⟨.back,matched⟩) (fun matched => ⟨.front,matched⟩)

private theorem strip_merge_window (k start : Nat) (positive : 0 < k)
    (x y : Skeleton (stripConfig k))
    (window : BadStripWindow k (mergeHalves (cut spatial x .front) (cut spatial y .back)) start) :
    BadStripWindow k x start ∨ BadStripWindow k y start := by
  have geometry : StripBandGeometry k (badStrip k) := ⟨fun i => badStrip_inner_read k i 0,
    badStrip_inner_low k, fun i => badStrip_inner_read k i 2, fun i => Or.inr (badStrip_inner_read k i 3),
    Or.inl rfl, by rw [badStrip_right_read]; rfl⟩
  exact (strip_merge_band k start positive x y _ geometry window).imp
    (badStripWindow_cut_input k start positive x .front) (badStripWindow_cut_input k start positive y .back)

/-- Exchange must inherit the whole obstruction window from one input. -/
theorem badStripWindow_swap_input (k start : Nat) (positive : 0 < k) (x y : Skeleton (stripConfig k))
    (side : Side) (window : BadStripWindow k (swap spatial x y side) start) :
    BadStripWindow k x start ∨ BadStripWindow k y start := by
  cases side with
  | front => exact strip_merge_window k start positive x y window
  | back => exact (strip_merge_window k start positive y x window).symm

private theorem strip_unturn (k turns : Nat) (q : StripCol k) :
    unturnCol (c := stripConfig k) q turns = turnCol (c := stripConfig k) q ((stripConfig k).n - turns % (stripConfig k).n) := by
  apply Fin.ext
  have h := Nat.mod_lt turns (stripConfig k).widthPositive
  let n := (stripConfig k).n
  let t := turns % n
  change (q.val + n - t) % n = (q.val + (n-t) % n) % n
  rw [Nat.add_sub_assoc (Nat.le_of_lt h), Nat.add_mod q.val (n-t), Nat.add_mod q.val ((n-t)%n), Nat.mod_mod]

/-- The obstruction is excluded in every orientation by induction on manufacturing. -/
theorem spatialMake_avoids_badStripWindow (k : Nat) (positive : 0 < k) (x : Skeleton (stripConfig k))
    (made : SpatialMake x) : ∀ start, ¬ BadStripWindow k x start := by
  induction made with
  | @base x feed =>
    intro start window
    let i : Fin k := ⟨0,positive⟩
    have fits : (stripInner k i).val ≤ k+1 := by change i.val+1 ≤ k+1; have h := i.isLt; omega
    have reads := (window 1 _ fits).trans (badStrip_inner_low k i)
    rcases feed.2 1 (stripTurn k start (stripInner k i)) with empty | ⟨zero,_⟩
    · exact Role.noConfusion (reads.symm.trans empty)
    · change (1 : Nat) = 0 at zero; omega
  | @unary x op before _ ih =>
    intro start window
    cases op with
    | rotate turns =>
      apply ih (start + ((stripConfig k).n - turns % (stripConfig k).n))
      intro z q inside
      have reads := window z q inside
      change x z (unturnCol (c := stripConfig k) (stripTurn k start q) turns) = _ at reads
      rw [strip_unturn, ← turnCol_add] at reads
      exact reads
    | cut side => exact ih start (badStripWindow_cut_input k start positive x side window)
    | pin => exact badStripWindow_no_pin k start positive x window
    | paint _ => exact ih start window
    | crystallize color =>
      let i : Fin k := ⟨0,positive⟩
      let q := stripTurn k start (stripInner k i)
      have fits : (stripInner k i).val ≤ k+1 := by change i.val+1 ≤ k+1; have h := i.isLt; omega
      have bottom : crystallize spatial color x 0 q = .empty :=
        (window 0 _ fits).trans (badStrip_inner_read k i 0)
      have above : crystallize spatial color x 1 q = .N := (window 1 _ fits).trans (badStrip_inner_low k i)
      have input0 := (crystallize_preserves_noncrystal k color x 0 q (by rw [bottom]; decide)).trans bottom
      have input1 := (crystallize_preserves_noncrystal k color x 1 q (by rw [above]; decide)).trans above
      have live : (⟨1,q⟩ : Site (stripConfig k).n) ∈ occupied (Grid.raw .empty x) 4 := by
        apply (occupied_iff _ _ _).mpr
        exact ⟨by change 1 < 4; decide, by simpa [Grid.raw] using (show x 1 q ≠ .empty from by rw [input1]; decide)⟩
      have seen : (occupied (Grid.raw .empty x) 4).any (fun p => (0 : Fin 4).val ≤ p.z) = true :=
        List.any_eq_true.mpr ⟨_, live, by simp⟩
      simp only [crystallize, spatial, id_eq, seen, Bool.true_and, input0] at bottom
      exact Role.noConfusion bottom
  | @binary a b op _ _ _ ihA ihB =>
    intro start window
    cases op with
    | stack => exact ihA start (badStripWindow_stack_lower k start positive a b window)
    | swap side => exact (badStripWindow_swap_input k start positive a b side window).elim (ihA start) (ihB start)

/-- The exact obstruction strip is unmanufacturable at every positive width. -/
theorem badStrip_not_spatialMake (k : Nat) (positive : 0 < k) : ¬ SpatialMake (badStrip k) := by
  intro made
  apply spatialMake_avoids_badStripWindow k positive _ made 0
  intro z q _
  have zero : stripTurn k 0 q = q := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt q.isLt
  rw [zero]

/-- The obstruction is also excluded with any legal labels. -/
theorem badStrip_not_make (k : Nat) (positive : 0 < k) (x : Shape (stripConfig k))
    (erased : erase x = badStrip k) : ¬ Make x := by
  intro made
  exact badStrip_not_spatialMake k positive (erased ▸ (make_iff_spatialMake x).mp made)

/-- The four-column blind spot is the obstruction with two interior columns. -/
theorem blindSpot_not_spatialMake : ¬ SpatialMake blindSpot := by
  rw [← badStrip_two]
  exact badStrip_not_spatialMake 2 (by decide)

theorem blindSpot_not_make (x : Shape eightFour) (erased : erase x = blindSpot) : ¬ Make x :=
  badStrip_not_make 2 (by decide) x (erased.trans badStrip_two.symm)

/-- Theory III, Theorem 4.1: three-column windows miss this four-column obstruction. -/
theorem eight_four_blind_spot : A blindSpot ∧ Stable blindSpot ∧
    (∀ start : Fin 2, sixFourForbidden (blindSpotWindow start) = false ∧
      sixFourForbidden (mirror6 (blindSpotWindow start)) = false) ∧ ¬ SpatialMake blindSpot :=
  ⟨blindSpot_A, blindSpot_stable, blindSpot_windows_avoid_forbidden, blindSpot_not_spatialMake⟩

private def repairLeftOne : Skeleton sixFour := fun z q =>
  if q = 0 then (if z.val < 2 then .N else .empty) else badStrip 1 z q

private def repairRightOne : Skeleton sixFour := fun z q =>
  if q = 2 then (if z.val < 3 then .N else .C) else badStrip 1 z q

/-- With the conclusion ranging over half shapes, every proper interval of the smallest obstruction has a completion. -/
theorem fixed_window_inadequate_one : ¬ SpatialMake (badStrip 1) ∧
    ∀ lo hi : Nat, hi ≤ 2 → (0 < lo ∨ hi < 2) →
      ∃ x : Skeleton sixFour, StandardHalf6 x ∧ SpatialMake x ∧
        ∀ z q, lo ≤ q.val → q.val ≤ hi → x z q = badStrip 1 z q := by
  have left : StandardHalf6 repairLeftOne := ⟨⟨0, 0, by decide⟩, by decide⟩
  have right : StandardHalf6 repairRightOne := ⟨⟨0, 0, by decide⟩, by decide⟩
  refine ⟨badStrip_not_spatialMake 1 (by decide), ?_⟩
  intro lo hi _ proper
  rcases proper with skipLeft | skipRight
  · refine ⟨repairLeftOne, left, (six_four_half_spatialMake_iff _ left).mpr (by decide +kernel), ?_⟩
    intro z q qLo _
    have different : q ≠ 0 := by intro h; subst q; change lo ≤ 0 at qLo; omega
    simp [repairLeftOne, different]
  · refine ⟨repairRightOne, right, (six_four_half_spatialMake_iff _ right).mpr (by decide +kernel), ?_⟩
    intro z q _ qHi
    have different : q ≠ 2 := by intro h; subst q; change 2 ≤ hi at qHi; omega
    simp [repairRightOne, different]

end TMAM
