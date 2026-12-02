import TMAM.SixFourHalf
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

end TMAM
