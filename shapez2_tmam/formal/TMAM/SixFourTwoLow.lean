import TMAM.SixFourRoots
import TMAM.PinBoundFourFive

namespace TMAM

/-! ## 根检验与两针轨迹 -/

/-- On an admissible, stable half, excluding both orientations of the forbidden forms suffices. -/
theorem acceptsHalf6_of_no_forbidden {h : Skeleton sixFour} (half : StandardHalf6 h)
    (rules : A h) (steady : Stable h) (direct : sixFourForbidden h = false)
    (reflected : sixFourForbidden (mirror6 h) = false) : acceptsHalf6 h = true := by
  apply (acceptsHalf6_iff h).mpr
  refine ⟨steady,rules,?_⟩
  cases peel : peelB h
  · have allowed (x : Skeleton sixFour) (form : bilateralFailure6 x = true)
        (safe : sixFourForbidden x = false) : (bilateralFailure6 x && bilateralB x) = true := by
      rw [sixFourForbidden_eq_not_bilateralB x form] at safe
      cases branch : bilateralB x <;> simp_all
    rcases bilateral_failure_shape h half steady rules peel with form | form
    · exact Or.inr (Or.inl (allowed h form direct))
    · exact Or.inr (Or.inr (allowed (mirror6 h) form reflected))
  · exact Or.inl rfl

private theorem twoLow_rotate_live (x : Skeleton sixFour) (k : Nat) (live : NonemptyGrid spatial x) :
    NonemptyGrid spatial (rotate x k) := by
  obtain ⟨z,q,hit⟩ := live
  refine ⟨z,turnCol (c := sixFour) q k,?_⟩
  change spatial.role (x z (unturnCol (turnCol q k) k)) ≠ .empty
  rwa [unturn_turn]

private theorem twoLow_rotate_make {x : Skeleton sixFour} (made : SpatialMake x) (k : Nat) :
    SpatialMake (rotate x k) :=
  .unary (.rotate k) made (twoLow_rotate_live x k (made_nonempty made))

private theorem twoLow_back_mask (x : Skeleton sixFour) :
    rotate (sixCutMask x .back) 3 = sixCutMask (rotate x 3) .front := by
  have eq : ∀ q : Fin 6, Side.back.keeps (unturnCol (c := sixFour) q 3) = Side.front.keeps q := by decide
  funext z q
  exact congrArg (fun keep => if keep then rotate x 3 z q else .empty) (eq q)

private theorem twoLow_rotate_zero (x : Skeleton sixFour) : rotate x 0 = x := by
  funext z q
  change x z (unturnCol q 0) = x z q
  congr 1
  apply Fin.ext
  change (q.val + 6 - 0 % 6) % 6 = q.val
  simp [Nat.mod_eq_of_lt q.isLt]

/-- A nonempty grid with two grounded, admissible halves at a native seam passes the root check. -/
theorem rootCheck6_of_seam_halves (x : Skeleton sixFour) (live : NonemptyGrid spatial x)
    (seam : ∃ k : Nat, let y := rotate x k
      let Good := fun h : Skeleton sixFour => (∀ z q, h z q = .empty) ∨
        (A h ∧ G h ∧ sixFourForbidden h = false ∧ sixFourForbidden (mirror6 h) = false)
      Good (sixCutMask y .front) ∧ Good (rotate (sixCutMask y .back) 3)) :
    rootCheck6 x = true ∧ SpatialMake x := by
  obtain ⟨k,front,back⟩ := seam
  let y := rotate x k
  have passes (t : Skeleton sixFour)
      (good : (∀ z q, sixCutMask t .front z q = .empty) ∨
        (A (sixCutMask t .front) ∧ G (sixCutMask t .front) ∧ sixFourForbidden (sixCutMask t .front) = false ∧
          sixFourForbidden (mirror6 (sixCutMask t .front)) = false)) :
      (!hasMaterial (sixCutMask t .front) || acceptsHalf6 (sixCutMask t .front)) = true := by
    cases h : hasMaterial (sixCutMask t .front)
    · simp only [Bool.not_false, Bool.true_or]
    · have present := (hasMaterial_iff _).mp h
      rcases good with blank | ⟨rules,grounded,safe,mirrorSafe⟩
      · obtain ⟨z,q,occupied⟩ := present
        exact (occupied (blank z q)).elim
      · have half : StandardHalf6 (sixCutMask t .front) := ⟨present,fun z q wide => by
          simp [sixCutMask, Side.keeps, Nat.not_lt_of_ge wide]⟩
        exact Bool.or_eq_true_iff.mpr (Or.inr (acceptsHalf6_of_no_forbidden half rules
          (grounded_stable _ grounded) safe mirrorSafe))
  have frontPass := passes y front
  rw [twoLow_back_mask] at back
  have backPass := passes (rotate y 3) back
  rw [← twoLow_back_mask] at backPass
  have checked : rootCheck6 y = true := by
    refine Bool.and_eq_true_iff.mpr ⟨(hasMaterial_iff _).mpr (twoLow_rotate_live x k live), ?_⟩
    refine Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨0,by decide,?_⟩))
    rw [twoLow_rotate_zero]
    exact Bool.and_eq_true_iff.mpr ⟨frontPass,backPass⟩
  have result := (rootCheck6_rotate x k).symm.trans checked
  exact ⟨result,rootCheck6_sound x result⟩

/-- The two pin inputs and the chain of single-layer stacks between the pins. -/
structure SixFourTwoTrace (r x first second : Skeleton sixFour) : Prop where
  before : StackAppend r first
  between : StackAppend (pin spatial first) second
  after : StackAppend (pin spatial second) x

/-- A two-pin tail unfolds into three append chains around the two pins. -/
theorem sixFour_two_trace {r x : Skeleton sixFour} (tail : TailForm r x 2) :
    ∃ first second, SixFourTwoTrace r x first second := by
  cases tail with
  | step prior after =>
    cases prior with
    | step initial between =>
      cases initial with
      | zero before => exact ⟨_,_,⟨before,between,after⟩⟩

private theorem twoLow_raw_read (x : Skeleton sixFour) (z : Fin 4) (q : Fin 6) :
    Grid.raw .empty x ⟨z.val,q⟩ = x z q := dite_eq_left z.isLt

private theorem twoLow_pin_origin (x : Skeleton sixFour) (row : Nat) (q : Fin 6) (inside : row + 1 < 4)
    (hit : Grid.raw .empty (pin spatial x) ⟨row + 1,q⟩ = .C) :
    Grid.raw .empty x ⟨row,q⟩ = .C ∧ ¬ pinDeletes x ⟨row,q⟩ := by
  have src := pin_crystal_origin_unbroken x ⟨row + 1,q⟩ inside hit
  have h : (row + 1) - 1 = row := by omega
  rw [show ({z := row + 1 - 1, q := q} : Site 6) = ⟨row,q⟩ from congrArg (fun z => Site.mk z q) h] at src
  exact ⟨src.2.1,fun ⟨g,hg,mem⟩ => src.2.2 g hg mem⟩

/-- A top crystal follows the same column from row one through both pin stages. -/
theorem sixFour_twoTrace_top_crystal {r x first second : Skeleton sixFour}
    (trace : SixFourTwoTrace r x first second) (q : Fin 6) (hit : x 3 q = .C) :
    first 1 q = .C ∧ pin spatial first 2 q = .C ∧ second 2 q = .C ∧ pin spatial second 3 q = .C := by
  have after := stackAppend_crystal_source trace.after 3 q hit
  have midRaw := (twoLow_pin_origin second 2 q (by decide)
    ((dite_eq_left (by decide : 3 < 4)).trans after)).1
  have mid : second 2 q = .C := (twoLow_raw_read second 2 q).symm.trans midRaw
  have fromFirst := stackAppend_crystal_source trace.between 2 q mid
  have initial := (twoLow_pin_origin first 1 q (by decide)
    ((dite_eq_left (by decide : 2 < 4)).trans fromFirst)).1
  exact ⟨(twoLow_raw_read first 1 q).symm.trans initial, fromFirst,mid,after⟩

/-- A first-slot low deletion meets row one, and a second-slot low deletion meets row two. -/
def SixFourLowSlot (x : Skeleton sixFour) (row : Nat) : Prop :=
  ∃ q : Fin 6, pinDeletes x ⟨row,q⟩

private theorem twoLow_deleted_role {x : Skeleton sixFour} {p : Site 6} (deleted : pinDeletes x p) :
    Grid.raw .empty x p = .C := by
  obtain ⟨g,hg,mem⟩ := deleted
  exact fusionGroups_sites_crystal _ _ (List.mem_filter.mp hg).1 mem

private theorem twoLow_fused_horizontal (raw : Raw 6 Role) (row : Nat) {a b : Fin 6}
    (near : ringAdjacent a b = true) (ca : raw ⟨row,a⟩ = .C) (cb : raw ⟨row,b⟩ = .C) :
    fused raw ⟨row,a⟩ ⟨row,b⟩ = true := by
  simp [fused, connected, ca, cb, near]

private theorem twoLow_deletes_along {x : Skeleton sixFour} {p v : Site 6} (within : v.z < 4)
    (edge : fused (Grid.raw .empty x) v p = true) (deleted : pinDeletes x p) : pinDeletes x v := by
  obtain ⟨g,hg,inGroup⟩ := deleted
  exact ⟨g,hg,fusionGroups_closed_at_edge _ _ (List.mem_filter.mp hg).1 inGroup within edge⟩

/-- Neighbouring crystals at the same height have the same deletion status. -/
theorem sixFour_pinDeletes_horizontal {x : Skeleton sixFour} (row : Nat) (within : row < 4)
    {a b : Fin 6} (near : ringAdjacent a b = true)
    (ca : Grid.raw .empty x ⟨row,a⟩ = .C) (cb : Grid.raw .empty x ⟨row,b⟩ = .C) :
    pinDeletes x ⟨row,a⟩ ↔ pinDeletes x ⟨row,b⟩ := by
  let raw := Grid.raw .empty x
  have edge := twoLow_fused_horizontal raw row near ca cb
  exact ⟨twoLow_deletes_along within (fused_symmetric raw _ _ ▸ edge), twoLow_deletes_along within edge⟩

/-- A crystal adjacent to the anchor survives either pin whenever it is present at that slot. -/
theorem sixFour_twoTrace_neighbor_crystals_undeleted {r x first second : Skeleton sixFour}
    (trace : SixFourTwoTrace r x first second) (anchor : x 3 0 = .C) {q : Fin 6}
    (adjacent : ringAdjacent q 0 = true) :
    ¬ pinDeletes first ⟨1,q⟩ ∧ ¬ pinDeletes second ⟨2,q⟩ := by
  obtain ⟨one,carry,two,finish⟩ := sixFour_twoTrace_top_crystal trace 0 anchor
  have keepFirst := (twoLow_pin_origin first 1 0 (by decide)
    ((dite_eq_left (by decide : 2 < 4)).trans carry)).2
  have keepSecond := (twoLow_pin_origin second 2 0 (by decide)
    ((dite_eq_left (by decide : 3 < 4)).trans finish)).2
  exact ⟨fun hit => keepFirst ((sixFour_pinDeletes_horizontal 1 (by decide) adjacent
      (twoLow_deleted_role hit) ((twoLow_raw_read first 1 0).trans one)).mp hit),
    fun hit => keepSecond ((sixFour_pinDeletes_horizontal 2 (by decide) adjacent
      (twoLow_deleted_role hit) ((twoLow_raw_read second 2 0).trans two)).mp hit)⟩

private theorem twoLow_ring_place : ∀ a b : Fin 6,
    (a ≠ 0 ∧ a ≠ 1 ∧ a ≠ 5) → (b ≠ 0 ∧ b ≠ 1 ∧ b ≠ 5) →
    a ≠ b → ringAdjacent a b = false → (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2) := by decide +kernel

private theorem twoLow_deletes_not_near_anchor {x : Skeleton sixFour} {row : Nat} {q : Fin 6}
    (inside : row + 1 < 4) (kept : Grid.raw .empty (pin spatial x) ⟨row + 1,0⟩ = .C)
    (deleted : pinDeletes x ⟨row,q⟩) : q ≠ 0 ∧ q ≠ 1 ∧ q ≠ 5 := by
  have ⟨crystal,retained⟩ := twoLow_pin_origin x row 0 inside kept
  have noAdjacent (h : ringAdjacent q 0 = true) : False :=
    retained ((sixFour_pinDeletes_horizontal row (by omega) h (twoLow_deleted_role deleted) crystal).mp deleted)
  exact ⟨fun eq => retained (eq ▸ deleted), fun eq => noAdjacent (eq ▸ (by decide : ringAdjacent (1 : Fin 6) 0 = true)),
    fun eq => noAdjacent (eq ▸ (by decide : ringAdjacent (5 : Fin 6) 0 = true))⟩

/-- When both slots delete a row-one source, their columns are the nonadjacent pair 2 and 4. -/
theorem sixFour_twoTrace_two_slots_columns {r x first second : Skeleton sixFour}
    (trace : SixFourTwoTrace r x first second) (retained : x 3 0 = .C)
    {a b : Fin 6} (early : pinDeletes first ⟨1,a⟩) (late : pinDeletes second ⟨2,b⟩) :
    (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2) := by
  obtain ⟨_,carry,_,finish⟩ := sixFour_twoTrace_top_crystal trace 0 retained
  have later : second 2 b = .C := by
    rw [← twoLow_raw_read second 2 b]
    exact twoLow_deleted_role late
  have before := stackAppend_crystal_source trace.between 2 b later
  have ⟨old,notEarly⟩ := twoLow_pin_origin first 1 b (by decide)
    ((dite_eq_left (by decide : 2 < 4)).trans before)
  have apart : a ≠ b := fun eq => notEarly (eq ▸ early)
  have notNear : ringAdjacent a b = false := by
    cases edge : ringAdjacent a b
    · rfl
    · exact (notEarly ((sixFour_pinDeletes_horizontal 1 (by decide) edge (twoLow_deleted_role early) old).mp early)).elim
  exact twoLow_ring_place a b
    (twoLow_deletes_not_near_anchor (row := 1) (by decide)
      ((dite_eq_left (by decide : 2 < 4)).trans carry) early)
    (twoLow_deletes_not_near_anchor (row := 2) (by decide)
      ((dite_eq_left (by decide : 3 < 4)).trans finish) late) apart notNear

private theorem twoLow_pinInput_floor (x : Skeleton sixFour) (q : Fin 6) :
    pinInput spatial x ⟨0,q⟩ = if x 0 q = .empty then .empty else .P := by
  change (if Grid.raw .empty x ⟨0,q⟩ != .empty then Role.P else .empty) = _
  rw [show Grid.raw .empty x ⟨0,q⟩ = x 0 q from twoLow_raw_read x 0 q]
  cases x 0 q <;> rfl

private theorem twoLow_pinInput_lift (x : Skeleton sixFour) (row : Nat) (q : Fin 6) (h : row < 3) :
    pinInput spatial x ⟨row+1,q⟩ =
      if (pinBroken sixFour (Grid.raw .empty x)).any (·.contains ⟨row,q⟩) then .empty
      else Grid.raw .empty x ⟨row,q⟩ := by
  change (if row < 3 && !(pinBroken sixFour (Grid.raw .empty x)).any (·.contains ⟨row,q⟩)
      then Grid.raw .empty x ⟨row,q⟩ else .empty) = _
  cases (pinBroken sixFour (Grid.raw .empty x)).any (·.contains ⟨row,q⟩) <;> simp [h]

private theorem twoLow_delete_test (x : Skeleton sixFour) (p : Site 6) :
    (pinBroken sixFour (Grid.raw .empty x)).any (·.contains p) = true ↔ pinDeletes x p := by
  simp only [pinDeletes, List.any_eq_true, List.contains_iff_mem]

private theorem twoLow_input_keeps (x : Skeleton sixFour) (row : Nat) (q : Fin 6) (h : row < 3)
    (notDeleted : ¬ pinDeletes x ⟨row,q⟩) :
    pinInput spatial x ⟨row+1,q⟩ = Grid.raw .empty x ⟨row,q⟩ := by
  rw [twoLow_pinInput_lift x row q h]
  split
  · expose_names
    exact (notDeleted ((twoLow_delete_test x ⟨row,q⟩).mp ‹_›)).elim
  · rfl

private theorem twoLow_ground_fixed (raw : Raw 6 Role) (q : Fin 6) (live : raw ⟨0,q⟩ ≠ .empty) :
    (⟨0,q⟩ : Site 6) ∈ (stationaryGroups (adhesionGroups raw 4)).flatten := by
  obtain ⟨g,hg,hp⟩ := adhesionGroups_cover raw 4 ((occupied_iff _ _ _).mpr ⟨by change 0 < 4; decide,live⟩)
  exact List.mem_flatten.mpr ⟨g,stationaryGroups_ground _ hg (List.any_eq_true.mpr ⟨_,hp,rfl⟩),hp⟩

private theorem twoLow_above_fixed (raw : Raw 6 Role) (row : Nat) (q : Fin 6) (inside : row+1<4)
    (base : (⟨row,q⟩ : Site 6) ∈ (stationaryGroups (adhesionGroups raw 4)).flatten)
    (live : raw ⟨row+1,q⟩ ≠ .empty) :
    (⟨row+1,q⟩ : Site 6) ∈ (stationaryGroups (adhesionGroups raw 4)).flatten :=
  stationary_cell_above raw 4 row q base ((occupied_iff _ _ _).mpr ⟨inside,live⟩)

private theorem twoLow_at_fixed (raw : Raw 6 Role) (p : Site 6) (inside : p.z < 4)
    (pinned : p ∈ (stationaryGroups (adhesionGroups raw 4)).flatten) :
    Grid.raw .empty (collapse sixFour .empty id raw 4 []) p = raw p := by
  obtain ⟨g,hg,mem⟩ := List.mem_flatten.mp pinned
  exact (collapse_read_origin sixFour raw 4 (settlement_keeps_fixed raw 4 [] hg mem) inside).2

private theorem twoLow_rowOne_foot (x : Skeleton sixFour) (rules : A x) (q : Fin 6)
    (crystal : Grid.raw .empty x ⟨1,q⟩ = .C) : Grid.raw .empty x ⟨0,q⟩ ≠ .empty := by
  intro gap
  obtain ⟨t,below,ordinary,_⟩ := ((admissible_iff_column_rules x).mp rules).2.2.1
    1 (by decide) q crystal (by decide) gap
  have eq : t = 0 := by omega
  subst t
  rw [gap] at ordinary
  cases ordinary

private theorem twoLow_lift_below_crystal (x : Skeleton sixFour) (q : Fin 6)
    (retained : ¬ pinDeletes x ⟨1,q⟩)
    (crystal : Grid.raw .empty x ⟨1,q⟩ = .C) :
    ¬ pinDeletes x ⟨0,q⟩ := by
  intro removed
  have bottom := twoLow_deleted_role removed
  exact retained (twoLow_deletes_along (show 1 < 4 by decide)
    (by simp [fused, connected, crystal, bottom]) removed)

private theorem twoLow_pin_rowOne_crystal (x : Skeleton sixFour) (rules : A x) (q : Fin 6)
    (crystal : Grid.raw .empty x ⟨1,q⟩ = .C) (kept : ¬ pinDeletes x ⟨1,q⟩) :
    Grid.raw .empty (pin spatial x) ⟨2,q⟩ = .C := by
  let raw := pinInput spatial x
  have live := twoLow_rowOne_foot x rules q crystal
  have needle : raw ⟨0,q⟩ = .P := by
    change pinInput spatial x ⟨0,q⟩ = .P
    rw [twoLow_pinInput_floor x q]
    exact ite_eq_right (fun h => live ((twoLow_raw_read x 0 q).trans h))
  have underneath : raw ⟨1,q⟩ ≠ .empty := by
    change pinInput spatial x ⟨0+1,q⟩ ≠ .empty
    rw [twoLow_input_keeps x 0 q (by decide) (twoLow_lift_below_crystal x q kept crystal)]
    exact live
  have top : raw ⟨2,q⟩ = .C := (twoLow_input_keeps x 1 q (by decide) kept).trans crystal
  have p0 := twoLow_ground_fixed raw q (by rw [needle]; decide)
  have p1 := twoLow_above_fixed raw 0 q (by decide) p0 underneath
  have p2 := twoLow_above_fixed raw 1 q (by decide) p1 (by rw [top]; decide)
  exact (twoLow_at_fixed raw ⟨2,q⟩ (by change 2 < 4; decide) p2).trans top

/-- In the double-deletion case, the only row-one crystals are the anchor and the two triggers. -/
theorem sixFour_twoTrace_double_slot_rowOne {r x first second : Skeleton sixFour}
    (trace : SixFourTwoTrace r x first second) (rules : A first) (anchor : x 3 0 = .C)
    {early late : Fin 6} (deletedFirst : pinDeletes first ⟨1,early⟩)
    (deletedSecond : pinDeletes second ⟨2,late⟩) (q : Fin 6) :
    first 1 q = .C ↔ q = 0 ∨ q = early ∨ q = late := by
  obtain ⟨initial,carried,inSecond,_⟩ := sixFour_twoTrace_top_crystal trace 0 anchor
  have pair := sixFour_twoTrace_two_slots_columns trace anchor deletedFirst deletedSecond
  have lateSecond : second 2 late = .C := (twoLow_raw_read second 2 late).symm.trans (twoLow_deleted_role deletedSecond)
  have lateBefore := stackAppend_crystal_source trace.between 2 late lateSecond
  have ⟨lateFirst,kept⟩ := twoLow_pin_origin first 1 late (by decide)
    ((dite_eq_left (by decide : 2 < 4)).trans lateBefore)
  constructor
  · intro hit
    by_cases allowed : q = 0 ∨ q = early ∨ q = late
    · exact allowed
    have alternatives : ringAdjacent q 0 = true ∨ (ringAdjacent q early = true ∧ ringAdjacent q late = true) := by
      have check : ∀ q a b : Fin 6, ((a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2)) →
          ¬ (q = 0 ∨ q = a ∨ q = b) →
          ringAdjacent q 0 = true ∨ (ringAdjacent q a = true ∧ ringAdjacent q b = true) := by decide +kernel
      exact check q early late pair allowed
    have raw := (twoLow_raw_read first 1 q).trans hit
    rcases alternatives with near | ⟨nearEarly,nearLate⟩
    · have protect := (twoLow_pin_origin first 1 0 (by decide)
          ((dite_eq_left (by decide : 2 < 4)).trans carried)).2
      have safe : ¬ pinDeletes first ⟨1,q⟩ := fun broken => protect
        ((sixFour_pinDeletes_horizontal 1 (by decide) near raw ((twoLow_raw_read first 1 0).trans initial)).mp broken)
      have carriedQ := twoLow_pin_rowOne_crystal first rules q raw safe
      have ctrl : K (pin spatial first) := sixFour_pin_K first rules
      have pref := stackAppend_columnPrefix ctrl trace.between
      have goes := columnPrefix_keeps pref ⟨2,q⟩ (by rw [carriedQ]; decide)
      have atSecond : Grid.raw .empty second ⟨2,q⟩ = .C := goes.trans carriedQ
      have forced : ringAdjacent q late = true ∨ ringAdjacent q early = true := by
        have check : ∀ a b q : Fin 6, ((a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2)) →
            ringAdjacent q 0 = true → ringAdjacent q b = true ∨ ringAdjacent q a = true := by decide
        exact check early late q pair near
      rcases forced with adjacent | adjacent
      · have bad := (sixFour_pinDeletes_horizontal 2 (by decide) adjacent atSecond
            ((twoLow_raw_read second 2 late).trans lateSecond)).mpr deletedSecond
        have finish := (sixFour_twoTrace_top_crystal trace 0 anchor).2.2.2
        have keep := (twoLow_pin_origin second 2 0 (by decide)
          ((dite_eq_left (by decide : 3 < 4)).trans finish)).2
        exact (keep ((sixFour_pinDeletes_horizontal 2 (by decide) near atSecond
          ((twoLow_raw_read second 2 0).trans inSecond)).mp bad)).elim
      · exact (safe ((sixFour_pinDeletes_horizontal 1 (by decide) adjacent raw
          (twoLow_deleted_role deletedFirst)).mpr deletedFirst)).elim
    · have deletedQ := (sixFour_pinDeletes_horizontal 1 (by decide) nearEarly raw
          (twoLow_deleted_role deletedFirst)).mpr deletedFirst
      exact (kept ((sixFour_pinDeletes_horizontal 1 (by decide) nearLate raw lateFirst).mp deletedQ)).elim
  · rintro (rfl | rfl | rfl)
    · exact initial
    · exact (twoLow_raw_read first 1 q).symm.trans (twoLow_deleted_role deletedFirst)
    · exact (twoLow_raw_read first 1 q).symm.trans lateFirst

/-! ## 双删槽位的晶体几何 -/

private def twoLow_crystals (raw : Raw 6 Role) : List (Site 6) :=
  (sites 6 4).filter fun p => raw p == .C

private theorem twoLow_fusion_path (raw : Raw 6 Role) {g : Group 6} (hg : g ∈ fusionGroups raw 4)
    {a b : Site 6} (ha : a ∈ g) (hb : b ∈ g) : ConnectedIn (twoLow_crystals raw) (fused raw) a b := by
  obtain ⟨seed,_,identity⟩ := components_seed (twoLow_crystals raw) (fused raw) hg
  subst g
  have ap : ConnectedIn (twoLow_crystals raw) (fused raw) a seed := (reach_iff _ _ _ _).mp ha
  have bp : ConnectedIn (twoLow_crystals raw) (fused raw) b seed := (reach_iff _ _ _ _).mp hb
  exact connectedIn_trans ap (connectedIn_symm (fun p q h => fused_symmetric raw p q ▸ h) bp)

private theorem twoLow_crystal_domain {raw : Raw 6 Role} {p : Site 6} (mem : p ∈ twoLow_crystals raw) :
    p.z < 4 ∧ raw p = .C := by
  obtain ⟨site,role⟩ := List.mem_filter.mp mem
  obtain ⟨z,hz,r⟩ := List.mem_flatMap.mp site
  obtain ⟨q,_,eq⟩ := List.mem_map.mp r
  exact ⟨(congrArg Site.z eq) ▸ List.mem_range.mp hz, beq_iff_eq.mp role⟩

private theorem twoLow_fused_up {raw : Raw 6 Role} {a b : Site 6} (edge : fused raw a b = true)
    (up : a.z < b.z) : b.z = a.z + 1 ∧ b.q = a.q := by
  have bond := fused_connected raw a b edge
  simp only [connected, Bool.or_eq_true_iff, Bool.and_eq_true_iff, beq_iff_eq] at bond
  rcases bond with ⟨⟨⟨_,_⟩,same⟩,next|next⟩ | ⟨⟨_,same⟩,_⟩
  · exact ⟨next.symm,same.symm⟩
  · omega
  · omega

private theorem twoLow_broken_bridge (x : Skeleton sixFour) {g : Group 6}
    (broken : g ∈ pinBroken sixFour (Grid.raw .empty x)) {a : Site 6} (ha : a ∈ g)
    (row : Nat) (below : a.z ≤ row) (top : row < 3) :
    ∃ q, (⟨row,q⟩ : Site 6) ∈ g ∧ (⟨row+1,q⟩ : Site 6) ∈ g := by
  let raw := Grid.raw Role.empty x
  obtain ⟨group,touches⟩ := List.mem_filter.mp broken
  obtain ⟨b,hb,height⟩ := List.any_eq_true.mp touches
  have level : b.z = 3 := beq_iff_eq.mp height
  have path := twoLow_fusion_path raw group ha hb
  unfold ConnectedIn at path
  induction path with
  | seed _ endAt =>
    have hz := congrArg Site.z (of_decide_eq_true endAt)
    omega
  | @step p q _ edge tail ih =>
    have hq := fusionGroups_closed_at_edge raw 4 group ha (twoLow_crystal_domain (reaches_domain tail)).1
      (fused_symmetric raw _ _ ▸ edge)
    by_cases low : q.z ≤ row
    · exact ih hq low
    · obtain ⟨next,col⟩ := twoLow_fused_up edge (by omega)
      have hp : p.z = row := by omega
      have hq' : q.z = row+1 := by omega
      refine ⟨p.q, ?_, ?_⟩
      · cases p
        exact hp ▸ ha
      · have eq : q = ⟨row+1,p.q⟩ := by
          cases q
          rw [Site.mk.injEq]
          exact ⟨hq',col⟩
        exact eq ▸ hq

/-- Low deletions counted through the slot's source row have a crystal on that row. -/
theorem sixFour_lowSlot_iff_stageDeletesLow (x : Skeleton sixFour) (slot : Nat) (within : 1 + slot < 3) :
    SixFourLowSlot x (1+slot) ↔ StageDeletesLow (slot,x) := by
  constructor
  · rintro ⟨q,g,broken,member⟩
    exact ⟨g,broken,⟨⟨1+slot,q⟩,member,Nat.le_refl _⟩⟩
  · rintro ⟨g,broken,a,member,below⟩
    obtain ⟨q,cross,_⟩ := twoLow_broken_bridge x broken member (1+slot) below within
    exact ⟨q,g,broken,cross⟩

private theorem twoLow_pinInput_spine (x : Skeleton sixFour) (rules : A x) (q : Fin 6)
    (crystal : Grid.raw .empty x ⟨1,q⟩ = .C) (kept : ¬ pinDeletes x ⟨1,q⟩) :
    pinInput spatial x ⟨0,q⟩ = .P ∧ pinInput spatial x ⟨1,q⟩ ≠ .empty ∧
      pinInput spatial x ⟨2,q⟩ = .C := by
  have live := twoLow_rowOne_foot x rules q crystal
  refine ⟨?_,?_,(twoLow_input_keeps x 1 q (by decide) kept).trans crystal⟩
  · rw [twoLow_pinInput_floor]
    exact ite_eq_right (fun h => live ((twoLow_raw_read x 0 q).trans h))
  · exact fun h => live ((twoLow_input_keeps x 0 q (by decide)
      (twoLow_lift_below_crystal x q kept crystal)).symm.trans h)

private theorem twoLow_top_deleted {x : Skeleton sixFour} (q : Fin 6)
    (hit : Grid.raw .empty x ⟨3,q⟩ = .C) : pinDeletes x ⟨3,q⟩ := by
  let raw := Grid.raw .empty x
  have live : (⟨3,q⟩ : Site 6) ∈ twoLow_crystals raw := List.mem_filter.mpr
    ⟨List.mem_flatMap.mpr ⟨3,by decide,List.mem_map.mpr ⟨q,by simp,rfl⟩⟩,beq_iff_eq.mpr hit⟩
  obtain ⟨g,hg,mem⟩ := components_cover (twoLow_crystals raw) (fused raw) live
  exact ⟨g,List.mem_filter.mpr ⟨hg,List.any_eq_true.mpr ⟨_,mem,rfl⟩⟩,mem⟩

private theorem twoLow_fused_vertical (raw : Raw 6 Role) (row : Nat) (q : Fin 6)
    (lo : raw ⟨row,q⟩ = .C) (hi : raw ⟨row+1,q⟩ = .C) : fused raw ⟨row,q⟩ ⟨row+1,q⟩ = true := by
  simp [fused, connected, lo, hi]

private theorem twoLow_input_deleted (x : Skeleton sixFour) (row : Nat) (q : Fin 6) (h : row < 3)
    (deleted : pinDeletes x ⟨row,q⟩) : pinInput spatial x ⟨row+1,q⟩ = .empty := by
  rw [twoLow_pinInput_lift x row q h, ite_eq_left ((twoLow_delete_test x ⟨row,q⟩).mpr deleted)]

/-- Geometry of the first pin's input and the second pin's surviving trigger. -/
structure SixFourDoubleSlotGeometry (first second : Skeleton sixFour) (early late : Fin 6) : Prop where
  columns : (early = 2 ∧ late = 4) ∨ (early = 4 ∧ late = 2)
  anchor : pinInput spatial first ⟨0,0⟩ = .P ∧ pinInput spatial first ⟨1,0⟩ ≠ .empty ∧ pinInput spatial first ⟨2,0⟩ = .C
  tower : pinInput spatial first ⟨0,late⟩ = .P ∧ pinInput spatial first ⟨1,late⟩ ≠ .empty ∧
    pinInput spatial first ⟨2,late⟩ = .C ∧ pinInput spatial first ⟨3,late⟩ = .C
  earlyBlank : pinInput spatial first ⟨2,early⟩ = .empty ∧ pinInput spatial first ⟨3,early⟩ = .empty
  earlyFoot : pinInput spatial first ⟨0,early⟩ = .P
  secondCrystals : ∀ q, second 2 q = .C ↔ q = 0 ∨ q = late
  secondTower : second 3 late = .C
  secondAnchorTop : second 3 0 ≠ .C

/-- Double deletion forces the early column to clear at rows two and three of the first lift. -/
theorem sixFour_twoTrace_double_slot_geometry {r x first second : Skeleton sixFour}
    (trace : SixFourTwoTrace r x first second) (rules : A first) (anchor : x 3 0 = .C)
    {early late : Fin 6} (deletedFirst : pinDeletes first ⟨1,early⟩)
    (deletedSecond : pinDeletes second ⟨2,late⟩) : SixFourDoubleSlotGeometry first second early late := by
  obtain ⟨_,carry,anchorSecond,finish⟩ := sixFour_twoTrace_top_crystal trace 0 anchor
  have columns := sixFour_twoTrace_two_slots_columns trace anchor deletedFirst deletedSecond
  have line := sixFour_twoTrace_double_slot_rowOne trace rules anchor deletedFirst deletedSecond
  have ⟨initial,keepInitial⟩ := twoLow_pin_origin first 1 0 (by decide) ((dite_eq_left (by decide : 2<4)).trans carry)
  have ⟨anchorHit,keepAnchor⟩ := twoLow_pin_origin second 2 0 (by decide) ((dite_eq_left (by decide : 3<4)).trans finish)
  have lateSecond : second 2 late = .C := (twoLow_raw_read second 2 late).symm.trans (twoLow_deleted_role deletedSecond)
  have carriedLate := stackAppend_crystal_source trace.between 2 late lateSecond
  have ⟨initialLate,keepLate⟩ := twoLow_pin_origin first 1 late (by decide)
    ((dite_eq_left (by decide : 2<4)).trans carriedLate)
  have lowCrystals (q : Fin 6) : second 2 q = .C ↔ q = 0 ∨ q = late := by
    constructor
    · intro hit
      have prior := stackAppend_crystal_source trace.between 2 q hit
      have ⟨old,kept⟩ := twoLow_pin_origin first 1 q (by decide) ((dite_eq_left (by decide : 2<4)).trans prior)
      rcases (line q).mp ((twoLow_raw_read first 1 q).symm.trans old) with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (kept deletedFirst).elim
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact anchorSecond
      · exact lateSecond
  have qEarlyUp : pinDeletes first ⟨2,early⟩ := by
    obtain ⟨g,hg,mem⟩ := deletedFirst
    obtain ⟨q,atOne,atTwo⟩ := twoLow_broken_bridge first hg mem 1 (Nat.le_refl _) (by decide)
    have hit : first 1 q = .C := (twoLow_raw_read first 1 q).symm.trans (twoLow_deleted_role ⟨g,hg,atOne⟩)
    rcases (line q).mp hit with rfl | rfl | rfl
    · exact (keepInitial ⟨g,hg,atOne⟩).elim
    · exact ⟨g,hg,atTwo⟩
    · exact (keepLate ⟨g,hg,atOne⟩).elim
  have towerTop : second 3 late = .C := by
    obtain ⟨g,hg,mem⟩ := deletedSecond
    obtain ⟨q,atTwo,atThree⟩ := twoLow_broken_bridge second hg mem 2 (Nat.le_refl _) (by decide)
    have hit := (twoLow_raw_read second 2 q).symm.trans (twoLow_deleted_role ⟨g,hg,atTwo⟩)
    rcases (lowCrystals q).mp hit with rfl | rfl
    · exact (keepAnchor ⟨g,hg,atTwo⟩).elim
    · exact (twoLow_raw_read second 3 q).symm.trans (twoLow_deleted_role ⟨g,hg,atThree⟩)
  have carryTop := stackAppend_crystal_source trace.between 3 late towerTop
  have ⟨oldTop,keptTop⟩ := twoLow_pin_origin first 2 late (by decide)
    ((dite_eq_left (by decide : 3<4)).trans carryTop)
  have firstSpine := twoLow_pinInput_spine first rules 0 initial keepInitial
  have lateSpine := twoLow_pinInput_spine first rules late initialLate keepLate
  refine ⟨columns,firstSpine,⟨lateSpine.1,lateSpine.2.1,lateSpine.2.2,
    (twoLow_input_keeps first 2 late (by decide) keptTop).trans oldTop⟩,
    ⟨twoLow_input_deleted first 1 early (by decide) deletedFirst,
      twoLow_input_deleted first 2 early (by decide) qEarlyUp⟩,?_,lowCrystals,towerTop,?_⟩
  · rw [twoLow_pinInput_floor]
    have foot := twoLow_rowOne_foot first rules early (twoLow_deleted_role deletedFirst)
    exact ite_eq_right (fun h => foot ((twoLow_raw_read first 0 early).trans h))
  · intro hit
    have high := (twoLow_raw_read second 3 0).trans hit
    exact keepAnchor (twoLow_deletes_along (show 2<4 by decide)
      (twoLow_fused_vertical (Grid.raw .empty second) 2 0 anchorHit high) (twoLow_top_deleted 0 high))

/-- Drop the first pin's surplus top row while keeping the later trigger tower. -/
def sixFourKeepTower (x : Skeleton sixFour) (late : Fin 6) : Skeleton sixFour := fun z q =>
  if z.val < 3 ∨ q = late then x z q else .empty

private theorem twoLow_kept_raw (x : Skeleton sixFour) (late : Fin 6) (p : Site 6) :
    Grid.raw .empty (sixFourKeepTower x late) p =
      if p.z < 3 ∨ p.q = late then Grid.raw .empty x p else .empty := by
  by_cases inside : p.z < 4 <;> simp [Grid.raw, sixFourKeepTower, inside]

private theorem twoLow_del_trim {x : Skeleton sixFour} {late : Fin 6}
    (tower : x 2 late = .C) (top : x 3 late = .C)
    (onlyBridge : ∀ q, x 2 q = .C → x 3 q = .C → q = late)
    (p : Site 6) (low : p.z < 3) : pinDeletes (sixFourKeepTower x late) p ↔ pinDeletes x p := by
  let trim := sixFourKeepTower x late
  let raw := Grid.raw Role.empty x
  let view := Grid.raw Role.empty trim
  have keep (p : Site 6) (yes : p.z < 3 ∨ p.q = late) : view p = raw p :=
    (twoLow_kept_raw x late p).trans (ite_eq_left yes)
  have valid (p : Site 6) (hit : view p = .C) : p.z < 3 ∨ p.q = late := by
    by_cases yes : p.z < 3 ∨ p.q = late
    · exact yes
    · have no : view p = .empty := (twoLow_kept_raw x late p).trans (ite_eq_right yes)
      exact (Role.noConfusion (no.symm.trans hit))
  have topRaw : raw ⟨3,late⟩ = .C := (twoLow_raw_read x 3 late).trans top
  have lowRaw : raw ⟨2,late⟩ = .C := (twoLow_raw_read x 2 late).trans tower
  constructor
  · rintro ⟨g,hg,hp⟩
    obtain ⟨group,trigger⟩ := List.mem_filter.mp hg
    obtain ⟨t,ht,level⟩ := List.any_eq_true.mp trigger
    have tz : t.z = 3 := beq_iff_eq.mp level
    have material := fusionGroups_sites_crystal view 4 group ht
    have tq : t.q = late := (valid t material).resolve_left (by omega)
    have isTop : t = ⟨3,late⟩ := by cases t; rw [Site.mk.injEq]; exact ⟨tz,tq⟩
    have path := twoLow_fusion_path view group hp ht
    clear hp ht low
    unfold ConnectedIn at path
    induction path with
    | seed _ endAt => exact ((of_decide_eq_true endAt).trans isTop).symm ▸ twoLow_top_deleted late topRaw
    | @step a b ha edge rest ih =>
      obtain ⟨inside,ca⟩ := twoLow_crystal_domain ha
      have cb := (twoLow_crystal_domain (reaches_domain rest)).2
      have edge' : fused raw a b = true := by
        simpa only [fused, connected, keep a (valid a ca), keep b (valid b cb)] using edge
      exact twoLow_deletes_along inside edge' ih
  · rintro ⟨g,hg,hp⟩
    obtain ⟨group,trigger⟩ := List.mem_filter.mp hg
    obtain ⟨t,ht,level⟩ := List.any_eq_true.mp trigger
    have tz : t.z = 3 := beq_iff_eq.mp level
    have path := twoLow_fusion_path raw group hp ht
    clear hp ht
    unfold ConnectedIn at path
    induction path with
    | seed _ endAt =>
      have h := congrArg Site.z (of_decide_eq_true endAt)
      omega
    | @step a b ha edge rest ih =>
      obtain ⟨inside,ca⟩ := twoLow_crystal_domain ha
      have cb := (twoLow_crystal_domain (reaches_domain rest)).2
      by_cases below : b.z < 3
      · have bond : fused view a b = true := by
          simpa only [fused, connected, keep a (Or.inl low), keep b (Or.inl below)] using edge
        exact twoLow_deletes_along inside bond (ih below)
      · obtain ⟨step,col⟩ := twoLow_fused_up edge (by omega)
        have a2 : a.z = 2 := by omega
        have b3 : b.z = 3 := by omega
        have eqA : a = ⟨2,a.q⟩ := by cases a; exact congrArg (fun z => Site.mk z _) a2
        have eqB : b = ⟨3,a.q⟩ := by cases b; rw [Site.mk.injEq]; exact ⟨b3,col⟩
        rw [eqA] at ca ⊢
        rw [eqB] at cb
        have atLate := onlyBridge a.q ((twoLow_raw_read x 2 a.q).symm.trans ca)
          ((twoLow_raw_read x 3 a.q).symm.trans cb)
        rw [atLate]
        have vTop := (keep ⟨3,late⟩ (Or.inr rfl)).trans topRaw
        have vLow := (keep ⟨2,late⟩ (Or.inr rfl)).trans lowRaw
        exact twoLow_deletes_along (show 2 < 4 by decide) (twoLow_fused_vertical view 2 late vLow vTop)
          (twoLow_top_deleted (x := trim) late vTop)

private theorem twoLow_pin_trim {x : Skeleton sixFour} {late : Fin 6}
    (tower : x 2 late = .C) (top : x 3 late = .C)
    (onlyBridge : ∀ q, x 2 q = .C → x 3 q = .C → q = late) :
    pin spatial (sixFourKeepTower x late) = pin spatial x := by
  have eq : pinInput spatial (sixFourKeepTower x late) = pinInput spatial x := by
    funext p
    obtain ⟨z,q⟩ := p
    cases z with
    | zero => rw [twoLow_pinInput_floor, twoLow_pinInput_floor]; rfl
    | succ z =>
      by_cases low : z < 3
      · rw [twoLow_pinInput_lift _ _ _ low, twoLow_pinInput_lift _ _ _ low, twoLow_kept_raw,
          ite_eq_left (Or.inl low : z < 3 ∨ q = late)]
        have test : (pinBroken sixFour (Grid.raw .empty (sixFourKeepTower x late))).any (·.contains ⟨z,q⟩) =
            (pinBroken sixFour (Grid.raw .empty x)).any (·.contains ⟨z,q⟩) := by
          apply Bool.eq_iff_iff.mpr
          rw [twoLow_delete_test, twoLow_delete_test]
          exact twoLow_del_trim tower top onlyBridge ⟨z,q⟩ low
        rw [test]
      · change (if z < 3 && _ then _ else Role.empty) = (if z < 3 && _ then _ else Role.empty)
        simp [low]
  change collapse sixFour .empty id (pinInput spatial (sixFourKeepTower x late)) 4 =
    collapse sixFour .empty id (pinInput spatial x) 4
  rw [eq]

private theorem twoLow_append_trim {a b : Skeleton sixFour} {late : Fin 6}
    (append : AppendableDelta a b) (tower : b 3 late = .C) :
    AppendableDelta (sixFourKeepTower a late) (sixFourKeepTower b late) := by
  let d := sixFourKeepTower a late
  let t := sixFourKeepTower b late
  let d0 := prefixGrid a (fun _ => 3)
  let t0 := prefixGrid b (fun _ => 3)
  have clipped : AppendableDelta d0 t0 := appendableDelta_truncate append 3
  have col (z : Fin 4) : a z late = b z late := by
    obtain ⟨cut,_,reads,bound⟩ := append.1 late
    have top := bound 3 tower
    have small : z.val < cut := by have := z.isLt; change 3 < cut at top; omega
    simpa only [small, ite_true] using reads z
  have pref : ColumnPrefix d t := by
    intro q
    by_cases atTower : q = late
    · subst q
      refine ⟨4,Nat.le_refl _,fun z => ?_,fun z _ => z.isLt⟩
      simpa only [d,t,sixFourKeepTower,or_true,ite_true,z.isLt] using col z
    · obtain ⟨cut,room,reads,keeps⟩ := clipped.1 q
      refine ⟨cut,room,fun z => ?_,fun z material => ?_⟩
      · simpa only [d,t,sixFourKeepTower,atTower,or_false,d0,t0,prefixGrid] using reads z
      · exact keeps z (by simpa only [t,sixFourKeepTower,atTower,or_false,t0,prefixGrid] using material)
  have delta : deltaRaw d t = deltaRaw d0 t0 := by
    funext p
    by_cases fits : p.z < 4
    · by_cases lower : p.z < 3
      · simp [deltaRaw, d,t,d0,t0,Grid.raw,prefixGrid,sixFourKeepTower,fits,lower]
      · by_cases atTower : p.q = late
        · obtain ⟨z,q⟩ := p
          change q = late at atTower
          subst q
          have same := col ⟨z,fits⟩
          simp [deltaRaw,d,t,d0,t0,Grid.raw,prefixGrid,sixFourKeepTower,fits,lower,same]
        · simp [deltaRaw,d,t,d0,t0,Grid.raw,prefixGrid,sixFourKeepTower,fits,lower,atTower]
    · simp [deltaRaw,Grid.raw,fits]
  refine ⟨pref,columnPrefix_delta_crystal_free pref,?_⟩
  intro g hg
  rw [delta] at hg
  obtain ⟨p,hp,base⟩ := clipped.2.2 g hg
  refine ⟨p,hp,?_⟩
  rcases base with ground | live
  · exact Or.inl ground
  · right
    have pos : p.z - 1 < 4 := Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      ((occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ hg hp)).1
    have low : p.z - 1 < 3 := by
      by_cases h : p.z - 1 < 3
      · exact h
      · exact (live (by simp [t0,Grid.raw,prefixGrid,pos,h])).elim
    simpa [t,t0,Grid.raw,prefixGrid,sixFourKeepTower,pos,low] using live

/-- With the trimmed first-pin state as a root, the low stacks and the second pin replay unchanged. -/
theorem sixFour_twoTrace_replay_from_trimmed_first {r x first second : Skeleton sixFour}
    (trace : SixFourTwoTrace r x first second) (rules : A first) (anchor : x 3 0 = .C)
    {early late : Fin 6} (deletedFirst : pinDeletes first ⟨1,early⟩)
    (deletedSecond : pinDeletes second ⟨2,late⟩)
    (root : rootCheck6 (sixFourKeepTower (pin spatial first) late) = true) :
    ∃ r', SpatialMake r' ∧ rootCheck6 r' = true ∧ TailForm r' x 1 := by
  have geom := sixFour_twoTrace_double_slot_geometry trace rules anchor deletedFirst deletedSecond
  let start := sixFourKeepTower (pin spatial first) late
  have made := rootCheck6_sound start root
  have controls := sixFour_pin_K first rules
  have append := (stackAppend_iff_appendable _ _ controls).mp trace.between
  have trim := twoLow_append_trim append geom.secondTower
  have chain := (stackAppend_iff_appendable _ _ (six_four_closure_K _ made)).mpr trim
  have pinSame := twoLow_pin_trim ((geom.secondCrystals late).mpr (Or.inr rfl)) geom.secondTower (by
    intro q low top
    rcases (geom.secondCrystals q).mp low with rfl | rfl
    · exact (geom.secondAnchorTop top).elim
    · rfl)
  have final := trace.after
  rw [← pinSame] at final
  exact ⟨start,made,root,.step (.zero chain) final⟩

private abbrev twoLow_fixed (raw : Raw 6 Role) : List (Site 6) :=
  (stationaryGroups (adhesionGroups raw 4)).flatten

private theorem twoLow_fixed_occupied (raw : Raw 6 Role) {p : Site 6} (fixed : p ∈ twoLow_fixed raw) :
    p ∈ occupied raw 4 := by
  obtain ⟨g,hg,hp⟩ := List.mem_flatten.mp fixed
  exact adhesionGroups_occupied _ _ (stationaryGroups_subset _ hg) hp

private theorem twoLow_fixed_pair (raw : Raw 6 Role) {p : Site 6} (fixed : p ∈ twoLow_fixed raw) :
    (p,p) ∈ settlement raw 4 [] := by
  obtain ⟨g,hg,hp⟩ := List.mem_flatten.mp fixed
  exact settlement_keeps_fixed _ _ [] hg hp

private theorem twoLow_fixed_neighbor (raw : Raw 6 Role) {p a : Site 6} (anchor : a ∈ twoLow_fixed raw)
    (live : p ∈ occupied raw 4) (edge : connected raw p a = true) : p ∈ twoLow_fixed raw := by
  obtain ⟨g,hg,ha⟩ := List.mem_flatten.mp anchor
  have path : ConnectedIn (occupied raw 4) (connected raw) p a :=
    .step live edge (.seed (twoLow_fixed_occupied raw anchor) (by simp))
  exact List.mem_flatten.mpr ⟨g,hg,adhesionGroups_closed _ _ (stationaryGroups_subset _ hg) ha path⟩

private theorem twoLow_rowOne_supported (x : Skeleton sixFour) (q : Fin 6)
    (live : pinInput spatial x ⟨1,q⟩ ≠ .empty) : pinInput spatial x ⟨0,q⟩ ≠ .empty := by
  have atFloor : x 0 q ≠ .empty := by
    intro blank
    apply live
    change pinInput spatial x ⟨0+1,q⟩ = .empty
    rw [twoLow_pinInput_lift x 0 q (by decide), show Grid.raw .empty x ⟨0,q⟩ = x 0 q from twoLow_raw_read x 0 q, blank]
    simp
  simp [twoLow_pinInput_floor, atFloor]

private abbrev twoLow_freeCol (early : Fin 6) : Fin 6 := if early = 2 then 1 else 5
private abbrev twoLow_turn (early : Fin 6) : Nat := if early = 2 then 1 else 2

private theorem twoLow_rowTwo_neighbor (e l q : Fin 6) (side : Side)
    (columns : (e = 2 ∧ l = 4) ∨ (e = 4 ∧ l = 2)) (q0 : q ≠ 0) (ql : q ≠ l) (qe : q ≠ e)
    (kept : side.keeps (turnCol (c := sixFour) q (twoLow_turn e)) = true) :
    ∃ t : Fin 6, (t = 0 ∨ t = l) ∧ ringAdjacent q t = true ∧
      side.keeps (turnCol (c := sixFour) t (twoLow_turn e)) = true := by
  have test : ∀ b : Bool, ∀ e l q : Fin 6, let side := if b then Side.front else Side.back
      ((e = 2 ∧ l = 4) ∨ (e = 4 ∧ l = 2)) → q ≠ 0 → q ≠ l → q ≠ e →
      side.keeps (turnCol (c := sixFour) q (twoLow_turn e)) = true →
      ∃ t : Fin 6, (t = 0 ∨ t = l) ∧ ringAdjacent q t = true ∧
        side.keeps (turnCol (c := sixFour) t (twoLow_turn e)) = true := by decide +kernel
  cases side
  · exact test true e l q columns q0 ql qe kept
  · exact test false e l q columns q0 ql qe kept

private theorem twoLow_rowThree_neighbor : ∀ e l q : Fin 6,
    ((e = 2 ∧ l = 4) ∨ (e = 4 ∧ l = 2)) → q ≠ l → q ≠ 0 → q ≠ e →
    q ≠ twoLow_freeCol e → ringAdjacent q l = true := by decide +kernel

private theorem twoLow_static_bases {x y : Skeleton sixFour} {early late : Fin 6}
    (g : SixFourDoubleSlotGeometry x y early late) :
    ∀ q, q = 0 ∨ q = late → ∀ z < 3, (⟨z,q⟩ : Site 6) ∈ twoLow_fixed (pinInput spatial x) := by
  let raw := pinInput spatial x
  intro q kind z bound
  have ⟨a,b,c⟩ : raw ⟨0,q⟩ = .P ∧ raw ⟨1,q⟩ ≠ .empty ∧ raw ⟨2,q⟩ = .C := by
    rcases kind with rfl | rfl
    · exact g.anchor
    · exact ⟨g.tower.1,g.tower.2.1,g.tower.2.2.1⟩
  have f0 := twoLow_ground_fixed raw q (by rw [a]; decide)
  have f1 := twoLow_above_fixed raw 0 q (by decide) f0 b
  have f2 := twoLow_above_fixed raw 1 q (by decide) f1 (by rw [c]; decide)
  have rows : z = 0 ∨ z = 1 ∨ z = 2 := by omega
  rcases rows with rfl | rfl | rfl
  · exact f0
  · exact f1
  · exact f2

private theorem twoLow_mobile_source {x y : Skeleton sixFour} {early late : Fin 6}
    (g : SixFourDoubleSlotGeometry x y early late) (p : Site 6)
    (live : p ∈ occupied (pinInput spatial x) 4) (moving : p ∉ twoLow_fixed (pinInput spatial x))
    (notCrystal : pinInput spatial x p ≠ .C) :
    pinInput spatial x p = .P ∨ (p.q = twoLow_freeCol early ∧ pinInput spatial x p = .N) := by
  let raw := pinInput spatial x
  obtain ⟨inside,present⟩ := (occupied_iff _ _ _).mp live
  have ordinary : raw p = .P ∨ raw p = .N := by
    change raw p ≠ .C at notCrystal
    change raw p ≠ .empty at present
    cases h : raw p <;> simp_all
  rcases ordinary with pin | ordinary
  · exact Or.inl pin
  right
  refine ⟨?_,ordinary⟩
  rcases p with ⟨z,q⟩
  change z < 4 at inside
  have fixed (t : Fin 6) (special : t = 0 ∨ t = late) (z : Nat) (bound : z < 3) :=
    twoLow_static_bases g t special z bound
  have attach (t : Fin 6) (ht : (⟨z,t⟩ : Site 6) ∈ twoLow_fixed raw) (near : ringAdjacent q t = true)
      (material : raw ⟨z,t⟩ = .C) : False :=
    moving (twoLow_fixed_neighbor raw ht live (by simp [connected, ordinary, material, near]))
  have rows : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by omega
  rcases rows with rfl | rfl | rfl | rfl
  · exact (moving (twoLow_ground_fixed raw q present)).elim
  · exact (moving (twoLow_above_fixed raw 0 q (by decide)
      (twoLow_ground_fixed raw q (twoLow_rowOne_supported x q present)) present)).elim
  · by_cases q0 : q = 0
    · exact (moving (fixed q (Or.inl q0) 2 (by decide))).elim
    by_cases ql : q = late
    · exact (moving (fixed q (Or.inr ql) 2 (by decide))).elim
    by_cases qe : q = early
    · exact (present (qe ▸ g.earlyBlank.1)).elim
    let side := if Side.front.keeps (turnCol (c := sixFour) q (twoLow_turn early)) then Side.front else Side.back
    have sideKeep : side.keeps (turnCol (c := sixFour) q (twoLow_turn early)) = true := by
      have test : ∀ t : Fin 6, (if Side.front.keeps t then Side.front else Side.back).keeps t = true := by decide
      exact test _
    obtain ⟨t,special,near,_⟩ := twoLow_rowTwo_neighbor early late q side g.columns q0 ql qe sideKeep
    have material : raw ⟨2,t⟩ = .C := by rcases special with rfl | rfl; exact g.anchor.2.2; exact g.tower.2.2.1
    exact (attach t (fixed t special 2 (by decide)) near material).elim
  · by_cases q0 : q = 0
    · exact (moving (twoLow_above_fixed raw 2 q (by decide) (fixed q (Or.inl q0) 2 (by decide)) present)).elim
    have tower := twoLow_above_fixed raw 2 late (by decide) (fixed late (Or.inr rfl) 2 (by decide))
      (by change pinInput spatial x ⟨3,late⟩ ≠ .empty; rw [g.tower.2.2.2]; decide)
    by_cases ql : q = late
    · exact (moving (ql ▸ tower)).elim
    by_cases qe : q = early
    · exact (present (qe ▸ g.earlyBlank.2)).elim
    by_cases free : q = twoLow_freeCol early
    · exact free
    · exact (attach late tower (twoLow_rowThree_neighbor early late q g.columns ql q0 qe free) g.tower.2.2.2).elim

-- The late tower and the empty early column leave at most one mobile ordinary column.
private theorem twoLow_moved_has_foot {x y : Skeleton sixFour} {early late : Fin 6}
    (g : SixFourDoubleSlotGeometry x y early late) (d : Site 6)
    (live : d ∈ occupied (Grid.raw .empty (pin spatial x)) 4) (above : 0 < d.z)
    (moving : d ∉ twoLow_fixed (pinInput spatial x)) :
    Grid.raw .empty (pin spatial x) {d with z := d.z - 1} ≠ .empty := by
  classical
  let raw := pinInput spatial x
  let out := Grid.raw .empty (pin spatial x)
  let active : Raw 6 Role := fun p => if p ∈ twoLow_fixed raw then .empty else out p
  have type (p : Site 6) (inView : p ∈ occupied active 4) :
      active p = .P ∨ (p.q = twoLow_freeCol early ∧ active p = .N) := by
    obtain ⟨fits,material⟩ := (occupied_iff _ _ _).mp inView
    have move : p ∉ twoLow_fixed raw := fun still => material (ite_eq_left still)
    have eq : active p = out p := ite_eq_right move
    have appears : p ∈ occupied out 4 := (occupied_iff _ _ _).mpr ⟨fits,eq ▸ material⟩
    obtain ⟨src,origin⟩ := collapse_has_origin sixFour raw 4 appears
    have value := (collapse_read_origin sixFour raw 4 origin fits).2
    have srcMoving : src ∉ twoLow_fixed raw := by
      intro fixed
      exact move (settlement_unique_destination raw 4 [] origin (twoLow_fixed_pair raw fixed) ▸ fixed)
    have notCrystal : raw src ≠ .C := by
      intro crystal
      obtain ⟨group,hg,mem⟩ := settlement_crystal_group_fixed raw 4 origin crystal
      exact srcMoving (List.mem_flatten.mpr ⟨group,hg,mem⟩)
    have col := settlement_column raw 4 [] origin
    rcases twoLow_mobile_source g src (settlement_preserves_occupied_source raw 4 origin) srcMoving notCrystal with pin | ⟨q,n⟩
    · exact Or.inl (eq.trans (value.trans pin))
    · exact Or.inr ⟨col.trans q,eq.trans (value.trans n)⟩
  have noEdge (a b : Site 6) (ha : a ∈ occupied active 4) (hb : b ∈ occupied active 4) :
      connected active a b = false := by
    rcases type a ha with p | ⟨qa,n⟩
    · simp [connected, p]
    · rcases type b hb with p | ⟨qb,m⟩
      · simp [connected, n, p]
      · have noSelf : ∀ q : Fin 6, ringAdjacent q q = false := by decide
        simp [connected, n,m,qa,qb,noSelf]
  have keeps (a b : Site 6) (origin : (a,b) ∈ settlement raw 4 [])
      (_ : a.z = d.z) (m : b ∉ twoLow_fixed raw) : active a = out a := by
    apply ite_eq_right
    intro fixed
    have eq := settlement_unique_origin raw 4 [] origin (twoLow_fixed_pair raw fixed)
    exact m (eq.symm ▸ fixed)
  obtain ⟨u,v,path,occupies,below,_⟩ := collapse_at_row_moved_support sixFour raw 4 active live above moving keeps
  have eq : d = u := by
    unfold ConnectedIn at path
    cases path with
    | seed _ same => exact of_decide_eq_true same
    | step initial edge rest =>
      have dead := noEdge _ _ initial (reaches_domain rest)
      exact Bool.noConfusion (dead.symm.trans edge)
  subst u
  obtain ⟨col,step⟩ := Bool.and_eq_true_iff.mp below
  have vRow : v.z = d.z-1 := by have := beq_iff_eq.mp step; omega
  have same : v = {d with z := d.z-1} := by
    cases v
    cases d
    rw [Site.mk.injEq]
    exact ⟨vRow,(beq_iff_eq.mp col).symm⟩
  exact same ▸ ((occupied_iff _ _ _).mp occupies).2

/-! ## 截顶后的两半接地 -/

private def twoLow_half (x : Skeleton sixFour) (early : Fin 6) (side : Side) : Skeleton sixFour :=
  fun z q => if side.keeps (turnCol (c := sixFour) q (twoLow_turn early)) then x z q else .empty

private theorem twoLow_trimmed_half_grounded {r target x y : Skeleton sixFour}
    (trace : SixFourTwoTrace r target x y) (rules : A x) {early late : Fin 6}
    (g : SixFourDoubleSlotGeometry x y early late) (side : Side) :
    G (twoLow_half (sixFourKeepTower (pin spatial x) late) early side) := by
  let raw := pinInput spatial x
  let out := Grid.raw .empty (pin spatial x)
  let keep (q : Fin 6) := side.keeps (turnCol (c := sixFour) q (twoLow_turn early))
  let h := twoLow_half (sixFourKeepTower (pin spatial x) late) early side
  let view := Grid.raw Role.empty h
  have read (p : Site 6) (fits : p.z < 4) : view p =
      if keep p.q = true ∧ (p.z < 3 ∨ p.q = late) then out p else .empty := by
    by_cases one : keep p.q = true <;> by_cases two : p.z < 3 ∨ p.q = late <;>
      simp [view, h, twoLow_half, sixFourKeepTower, out, Grid.raw, fits, keep, one, two]
  have keeps (p : Site 6) (mem : p ∈ occupied view 4) : keep p.q = true ∧ (p.z < 3 ∨ p.q = late) := by
    obtain ⟨fits,live⟩ := (occupied_iff _ _ _).mp mem
    by_cases hold : keep p.q = true ∧ (p.z < 3 ∨ p.q = late)
    · exact hold
    · exact (live ((read p fits).trans (ite_eq_right hold))).elim
  have atView (p : Site 6) (fits : p.z < 4) (kept : keep p.q = true) (low : p.z < 3 ∨ p.q = late)
      (live : out p ≠ .empty) : p ∈ occupied view 4 :=
    (occupied_iff _ _ _).mpr ⟨fits,fun blank => live ((ite_eq_left ⟨kept,low⟩).symm.trans
      ((read p fits).symm.trans blank))⟩
  have fromPair (p : Site 6) (fixed : p ∈ twoLow_fixed raw) : out p = raw p :=
    twoLow_at_fixed raw p ((occupied_iff _ _ _).mp (twoLow_fixed_occupied raw fixed)).1 fixed
  have ctrl := sixFour_pin_K x rules
  have pref := stackAppend_columnPrefix ctrl trace.between
  have pinRules : supportedPins out 4 = true := (Bool.and_eq_true_iff.mp ctrl).1
  have routes (z : Nat) : ∀ p ∈ occupied view 4, p.z = z →
      Reaches (occupied view 4) (supportWalk view) (·.z == 0) p := by
    induction z using Nat.strongRecOn with
    | ind z prev =>
      intro p present rowAt
      obtain ⟨fits,inView⟩ := (occupied_iff _ _ _).mp present
      obtain ⟨kept,low⟩ := keeps p present
      have reads : view p = out p := (read p fits).trans (ite_eq_left ⟨kept,low⟩)
      by_cases floor : p.z = 0
      · exact .seed present (by simp [floor])
      have down (p : Site 6) (hp : p ∈ occupied view 4) (lifted : p.z = z)
          (solid : out {p with z := p.z - 1} ≠ .empty) :
          Reaches (occupied view 4) (supportWalk view) (·.z == 0) p := by
        have pinCol := (keeps p hp).1
        have cap := ((occupied_iff _ _ _).mp hp).1
        have below : p.z - 1 < 3 := by omega
        let d : Site 6 := {p with z := p.z-1}
        have mem := atView d (by change p.z-1 < 4; omega) pinCol (Or.inl below) solid
        refine .step hp ?_ (prev d.z (by change p.z-1 < z; omega) d mem rfl)
        have next : p.z - 1 + 1 = p.z := by omega
        simp [supportWalk, lowerStep, d, next]
      by_cases fixed : p ∈ twoLow_fixed raw
      · obtain ⟨j,q⟩ := p
        have zFits : j < 4 := fits
        have jpos : j ≠ 0 := floor
        have rows : j = 1 ∨ j = 2 ∨ j = 3 := by omega
        have still := fromPair ⟨j,q⟩ fixed
        have source : raw ⟨j,q⟩ ≠ .empty := ((occupied_iff _ _ _).mp (twoLow_fixed_occupied raw fixed)).2
        rcases rows with rfl | rfl | rfl
        · have f0 := twoLow_ground_fixed raw q (twoLow_rowOne_supported x q source)
          exact down _ present rowAt (fun blank => twoLow_rowOne_supported x q source ((fromPair _ f0).symm.trans blank))
        · by_cases needle : out ⟨2,q⟩ = .P
          · have stop := (supportedPins_iff _ _).mp pinRules 1 (by decide) q needle (by decide)
            exact down _ present rowAt stop
          by_cases q0 : q = 0
          · subst q
            have below := twoLow_static_bases g 0 (Or.inl rfl) 1 (by decide)
            exact down _ present rowAt (fun h => g.anchor.2.1 ((fromPair _ below).symm.trans h))
          by_cases ql : q = late
          · subst q
            have below := twoLow_static_bases g late (Or.inr rfl) 1 (by decide)
            exact down _ present rowAt (fun h => g.tower.2.1 ((fromPair _ below).symm.trans h))
          by_cases qe : q = early
          · exact (source (qe ▸ g.earlyBlank.1)).elim
          have noCrystal : out ⟨2,q⟩ ≠ .C := by
            intro crys
            have inY : y 2 q = .C := (twoLow_raw_read y 2 q).symm.trans
              ((columnPrefix_keeps pref ⟨2,q⟩ (by change out ⟨2,q⟩ ≠ .empty; rw [crys]; decide)).trans crys)
            exact ((g.secondCrystals q).mp inY).elim q0 ql
          have ordinary : out ⟨2,q⟩ = .N := by
            change view ⟨2,q⟩ ≠ .empty at inView
            rw [reads] at inView
            cases role : out ⟨2,q⟩ <;> simp_all
          obtain ⟨t,special,near,ht⟩ := twoLow_rowTwo_neighbor early late q side g.columns q0 ql qe kept
          have material : raw ⟨2,t⟩ = .C := by rcases special with rfl | rfl; exact g.anchor.2.2; exact g.tower.2.2.1
          have tfixed := twoLow_static_bases g t special 2 (by decide)
          have tout : out ⟨2,t⟩ = .C := (fromPair _ tfixed).trans material
          have point := atView ⟨2,t⟩ (by change 2 < 4; decide) ht (Or.inl (show 2 < 3 by decide)) (by rw [tout]; decide)
          have tRead := (read ⟨2,t⟩ (by change 2 < 4; decide)).trans (ite_eq_left ⟨ht,Or.inl (show 2 < 3 by decide)⟩)
          have edge : supportWalk view ⟨2,q⟩ ⟨2,t⟩ = true := by
            rw [supportWalk, show connected view ⟨2,q⟩ ⟨2,t⟩ = true by simp [connected,reads,tRead,ordinary,tout,near]]
            rfl
          have below := twoLow_static_bases g t special 1 (by decide)
          have foot : raw ⟨1,t⟩ ≠ .empty := by rcases special with rfl | rfl; exact g.anchor.2.1; exact g.tower.2.1
          exact .step present edge (down _ point rowAt (fun h => foot ((fromPair _ below).symm.trans h)))
        · have ql : q = late := low.resolve_left (show ¬ 3 < 3 by decide)
          subst q
          have below := twoLow_static_bases g late (Or.inr rfl) 2 (by decide)
          exact down _ present rowAt (by change out ⟨2,late⟩ ≠ .empty; rw [fromPair _ below]; change pinInput spatial x ⟨2,late⟩ ≠ .empty; rw [g.tower.2.2.1]; decide)
      · have seen : p ∈ occupied out 4 := (occupied_iff _ _ _).mpr ⟨fits,reads ▸ inView⟩
        exact down _ present rowAt (twoLow_moved_has_foot g p seen (Nat.pos_of_ne_zero floor) fixed)
  exact grounded_of_walks h (fun p hp => routes p.z p hp rfl)

private theorem twoLow_pin_out_rowOne_foot {x y : Skeleton sixFour} {early late : Fin 6}
    (g : SixFourDoubleSlotGeometry x y early late) (q : Fin 6) (live : pin spatial x 1 q ≠ .empty) :
    pin spatial x 0 q ≠ .empty := by
  let raw := pinInput spatial x
  let p : Site 6 := ⟨1,q⟩
  have present : p ∈ occupied (Grid.raw .empty (pin spatial x)) 4 :=
    (occupied_iff _ _ _).mpr ⟨by change 1 < 4; decide,fun gap => live ((twoLow_raw_read _ 1 q).symm.trans gap)⟩
  by_cases fixed : p ∈ twoLow_fixed raw
  · have stop := twoLow_rowOne_supported x q ((occupied_iff _ _ _).mp (twoLow_fixed_occupied raw fixed)).2
    have there := twoLow_ground_fixed raw q stop
    exact fun h => stop ((twoLow_at_fixed raw ⟨0,q⟩ (by change 0 < 4; decide) there).symm.trans
      ((twoLow_raw_read _ 0 q).trans h))
  · have below := twoLow_moved_has_foot g p present (by change 0 < 1; decide) fixed
    exact fun h => below ((twoLow_raw_read _ 0 q).trans h)

private theorem twoLow_trim_A (x : Skeleton sixFour) (late : Fin 6) (rules : A x) : A (sixFourKeepTower x late) := by
  have truncate : ∀ a b c d : Role, admissible [a,b,c,d] = true → admissible [a,b,c,.empty] = true := by
    intro a b c d
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  have rows : List.finRange 4 = [0,1,2,3] := by decide
  intro q
  have old := rules q
  change admissible ((List.finRange 4).map (fun z => x z q)) = true at old
  change admissible ((List.finRange 4).map (fun z => sixFourKeepTower x late z q)) = true
  by_cases keep : q = late
  · simpa only [sixFourKeepTower, keep, or_true, ite_true] using old
  · rw [rows] at old ⊢
    change admissible [x 0 q,x 1 q,x 2 q,x 3 q] = true at old
    have eq : [sixFourKeepTower x late 0 q,sixFourKeepTower x late 1 q,
        sixFourKeepTower x late 2 q,sixFourKeepTower x late 3 q] = [x 0 q,x 1 q,x 2 q,.empty] := by
      simp only [sixFourKeepTower, keep, or_false, show (0 : Fin 4).val < 3 by decide,
        show (1 : Fin 4).val < 3 by decide, show (2 : Fin 4).val < 3 by decide,
        show ¬ (3 : Fin 4).val < 3 by decide, ite_true, ite_false]
    change admissible [sixFourKeepTower x late 0 q,sixFourKeepTower x late 1 q,
      sixFourKeepTower x late 2 q,sixFourKeepTower x late 3 q] = true
    rw [eq]
    exact truncate _ _ _ _ old

private theorem twoLow_mask_A (x : Skeleton sixFour) (side : Side) (rules : A x) : A (sixCutMask x side) := by
  intro q
  cases keeps : side.keeps q
  · have blank : admissible ((List.finRange 4).map (fun _ => Role.empty)) = true := by decide
    simpa only [sixCutMask, keeps, Bool.false_eq_true, ite_false] using blank
  · simpa only [sixCutMask, keeps, ite_true] using rules q

private theorem twoLow_no_forbidden (x : Skeleton sixFour)
    (base : ∀ q, x 1 q ≠ .empty → x 0 q ≠ .empty) : sixFourForbidden x = false := by
  cases flag : sixFourForbidden x
  · rfl
  · have shape := (Bool.and_eq_true_iff.mp flag).1
    obtain ⟨empty,ordinary,_⟩ := bilateralFailure6_window x shape
    exact (base 1 (by rw [ordinary]; decide) empty).elim

/-- The trimmed double-deletion intermediate has a native seam with manufacturable halves. -/
theorem sixFour_twoTrace_double_slot_root {r target x y : Skeleton sixFour}
    (trace : SixFourTwoTrace r target x y) (made : SpatialMake r) (top : target 3 0 = .C)
    {early late : Fin 6} (first : pinDeletes x ⟨1,early⟩) (second : pinDeletes y ⟨2,late⟩) :
    rootCheck6 (sixFourKeepTower (pin spatial x) late) = true := by
  have started := stackAppend_preserves_spatialMake made trace.before
  have rules := spatialMake_implies_A x started
  have g := sixFour_twoTrace_double_slot_geometry trace rules top first second
  let z := sixFourKeepTower (pin spatial x) late
  let k := twoLow_turn early
  have pinMade : SpatialMake (pin spatial x) := .unary .pin started
    (pin_nonempty_of_K x (six_four_closure_K _ started) (made_nonempty started))
  have valid := twoLow_trim_A _ late (spatialMake_implies_A _ pinMade)
  have lowCell (row : Fin 4) (q : Fin 6) (below : row.val < 3) : z row q = pin spatial x row q :=
    ite_eq_left (Or.inl below)
  have live : NonemptyGrid spatial z := ⟨2,0,by
    have hit := (sixFour_twoTrace_top_crystal trace 0 top).2.1
    change z 2 0 ≠ .empty
    rw [lowCell 2 0 (by decide),hit]; decide⟩
  have floor (q : Fin 6) (live : z 1 q ≠ .empty) : z 0 q ≠ .empty := by
    rw [lowCell 1 q (by decide)] at live
    rw [lowCell 0 q (by decide)]
    exact twoLow_pin_out_rowOne_foot g q live
  have halfGround (side : Side) : G (sixCutMask (rotate z k) side) := by
    have eq : rotate (twoLow_half z early side) k = sixCutMask (rotate z k) side := by
      funext row q
      exact congrArg (fun keep => if keep then rotate z k row q else .empty)
        (congrArg (fun q => side.keeps q) (turn_unturn q k))
    rw [← eq]
    exact grounded_rotate _ _ (twoLow_trimmed_half_grounded trace rules g side)
  have baseHalf (side : Side) (q : Fin 6) (live : sixCutMask (rotate z k) side 1 q ≠ .empty) :
      sixCutMask (rotate z k) side 0 q ≠ .empty := by
    cases keep : side.keeps q
    · exact (live (by simp [sixCutMask, keep])).elim
    · simp only [sixCutMask, keep, ite_true] at live ⊢
      exact floor (unturnCol (c := sixFour) q k) live
  have rotatedValid : A (rotate z k) := fun q => valid (unturnCol (c := sixFour) q k)
  have front (q : Fin 6) := baseHalf .front q
  have back (q : Fin 6) := baseHalf .back (unturnCol (c := sixFour) q 3)
  exact (rootCheck6_of_seam_halves z live ⟨k,Or.inr ⟨twoLow_mask_A _ .front rotatedValid,halfGround .front,
    twoLow_no_forbidden _ front,twoLow_no_forbidden _ (fun q => front (mirrorCol6 q))⟩,
    Or.inr ⟨fun q => twoLow_mask_A _ .back rotatedValid (unturnCol (c := sixFour) q 3),
      grounded_rotate _ 3 (halfGround .back),twoLow_no_forbidden _ back,
      twoLow_no_forbidden _ (fun q => back (mirrorCol6 q))⟩⟩).1

/-- Two low deletions admit a checked root followed by exactly one tail pin. -/
theorem sixFour_twoTrace_reduce_double_slot {r target x y : Skeleton sixFour}
    (trace : SixFourTwoTrace r target x y) (made : SpatialMake r) (top : target 3 0 = .C)
    (first : SixFourLowSlot x 1) (second : SixFourLowSlot y 2) :
    ∃ root, SpatialMake root ∧ rootCheck6 root = true ∧ TailForm root target 1 := by
  obtain ⟨early,hEarly⟩ := first
  obtain ⟨late,hLate⟩ := second
  exact sixFour_twoTrace_replay_from_trimmed_first trace (spatialMake_implies_A x (stackAppend_preserves_spatialMake made trace.before))
    top hEarly hLate (sixFour_twoTrace_double_slot_root trace made top hEarly hLate)

private theorem twoLow_tail_made {r x : Skeleton sixFour} {p : Nat} (made : SpatialMake r)
    (tail : TailForm r x p) : SpatialMake x := by
  induction tail with
  | zero chain => exact stackAppend_preserves_spatialMake made chain
  | step _ chain ih =>
    exact stackAppend_preserves_spatialMake
      (.unary .pin ih (pin_nonempty_of_K _ (six_four_closure_K _ ih) (made_nonempty ih))) chain

private theorem twoLow_rotate_tail {r x : Skeleton sixFour} {p : Nat}
    (made : SpatialMake r) (tail : TailForm r x p) (turns : Nat) :
    TailForm (rotate r turns) (rotate x turns) p := by
  induction tail with
  | zero chain => exact .zero (stackAppend_rotate_of_K (six_four_closure_K _ made) chain turns)
  | @step y n x prior chain ih =>
    have before := twoLow_tail_made made prior
    have lifted : SpatialMake (pin spatial y) :=
      .unary .pin before (pin_nonempty_of_K _ (six_four_closure_K _ before) (made_nonempty before))
    have between := stackAppend_rotate_of_K (six_four_closure_K _ lifted) chain turns
    rw [rotate_pin] at between
    exact .step ih between

/-- Case D1 in the orientation where a surviving top crystal lies in column zero. -/
def SixFourOneSlotReduce : Prop :=
  ∀ (r x first second : Skeleton sixFour), SixFourRoot r → SpatialMake r →
    SixFourTwoTrace r x first second → x 3 0 = .C →
    (¬ SixFourLowSlot first 1 ∨ ¬ SixFourLowSlot second 2) →
    ∃ r' p, SpatialMake r' ∧ rootCheck6 r' = true ∧ TailForm r' x p ∧ p ≤ 1

/-- The two-pin reduction follows from Case D1, since Case D2 replays from a checked root. -/
theorem sixFourTwoReduce_of_oneSlot (oneSlot : SixFourOneSlotReduce) : SixFourTwoReduce := by
  classical
  intro r x rooted made tail high
  obtain ⟨q,hit⟩ := high
  let turns := 6 - q.val
  let r0 := rotate r turns
  let x0 := rotate x turns
  have aligns : ∀ q : Fin 6, unturnCol (c := sixFour) 0 (6-q.val) = q := by decide +kernel
  have atAnchor : x0 3 0 = .C := by
    change x 3 (unturnCol (c := sixFour) 0 turns) = .C
    rw [aligns q]
    exact hit
  have origin : SpatialMake r0 := twoLow_rotate_make made turns
  obtain ⟨first,second,trace⟩ := sixFour_two_trace (twoLow_rotate_tail made tail turns)
  have result : ∃ r' p, SpatialMake r' ∧ rootCheck6 r' = true ∧ TailForm r' x0 p ∧ p ≤ 1 := by
    by_cases firstDeletes : SixFourLowSlot first 1
    · by_cases secondDeletes : SixFourLowSlot second 2
      · obtain ⟨base,built,checked,trail⟩ := sixFour_twoTrace_reduce_double_slot trace origin atAnchor firstDeletes secondDeletes
        exact ⟨base,1,built,checked,trail,Nat.le_refl _⟩
      · exact oneSlot r0 x0 first second (.rotate rooted) origin trace atAnchor (Or.inr secondDeletes)
    · exact oneSlot r0 x0 first second (.rotate rooted) origin trace atAnchor (Or.inl firstDeletes)
  obtain ⟨base,p,built,checked,trail,bound⟩ := result
  let undo := 6 - turns % 6
  have reverted := twoLow_rotate_tail built trail undo
  have original : rotate x0 undo = x := rotate_cancel x turns
  rw [original] at reverted
  exact ⟨rotate base undo,p,twoLow_rotate_make built undo,
    (rootCheck6_rotate base undo).trans checked,reverted,bound⟩

end TMAM
