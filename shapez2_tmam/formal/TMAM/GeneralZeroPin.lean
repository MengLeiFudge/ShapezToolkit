import TMAM.GeneralClosure
import TMAM.StackInverse
import TMAM.TailNormal
import TMAM.HalfFourArb

namespace TMAM

local macro "tailNZ%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.TailNormal 0 |>.str "TMAM" |>.str name.getId.toString)

variable {c : Config}

private def zeroPinFloor (cells : Fin c.n → Role) : Skeleton c := fun z q =>
  if z.val = 0 then cells q else .empty

private def groundMask (mask : Fin c.n → Bool) : Skeleton c :=
  zeroPinFloor (fun q => if mask q then .C else .empty)

private def spines (mask : Fin c.n → Bool) (top : Fin c.H) : Skeleton c :=
  fun z q => if mask q then
    if z.val < top.val then .P else if z.val = top.val then .C else .empty
  else .empty

private theorem mask_live (mask : Fin c.n → Bool) {q : Fin c.n} (mark : mask q = true) :
    NonemptyGrid spatial (groundMask mask) :=
  (tailNZ% groundShape_live) _ q (by simp [mark])

private theorem grow_rotation {x : Skeleton c} (made : SpatialMake x) (k : Nat) : SpatialMake (rotate x k) := by
  obtain ⟨z, q, live⟩ := made_nonempty made
  apply MakeWith.unary (.rotate k) made
  refine ⟨z, turnCol q k, ?_⟩
  change x z (unturnCol (turnCol q k) k) ≠ .empty
  rw [unturn_turn]
  exact live

private theorem back_iff_not_front (q : Fin c.n) : Side.back.keeps q = !Side.front.keeps q := by
  by_cases h : q.val < c.n / 2
  · simp [Side.keeps, h, show ¬ c.n / 2 ≤ q.val by omega]
  · simp [Side.keeps, h, show c.n / 2 ≤ q.val by omega]

private theorem turn_to (a b : Fin c.n) : ∃ k, turnCol a k = b := by
  refine ⟨b.val + c.n - a.val, Fin.ext ?_⟩
  change (a.val + (b.val + c.n - a.val) % c.n) % c.n = b.val
  rw [Nat.add_mod_mod, show a.val + (b.val + c.n - a.val) = b.val + c.n by have := a.isLt; omega]
  simp [Nat.mod_eq_of_lt b.isLt]

/-- Isolate one crystal by intersecting two rotated front cuts. -/
private theorem make_ground_single (q : Fin c.n) : SpatialMake (groundMask (fun j => j == q)) := by
  let zero : Fin c.n := ⟨0, c.widthPositive⟩
  by_cases unit : c.n = 1
  · have all (j : Fin c.n) : j = q := by apply Fin.ext; have := j.isLt; have := q.isLt; omega
    have dense : SpatialMake (zeroPinFloor (c := c) (fun _ => .C)) :=
      (tailNZ% make_ground_dense) (fun _ => true)
    have same : groundMask (fun j => j == q) = zeroPinFloor (fun _ => .C) := by
      funext z j
      simp [groundMask, zeroPinFloor, all j]
    exact same.symm ▸ dense
  have wide : 2 ≤ c.n := by have := c.widthPositive; omega
  let a := c.n / 2 - 1
  have aBound : a < c.n := by dsimp [a]; omega
  have aFront : a < c.n / 2 := by dsimp [a]; omega
  let center : Fin c.n := ⟨a, aBound⟩
  let cells (j : Fin c.n) := if j == zero then Role.C else .N
  let first (j : Fin c.n) := if Side.front.keeps j then cells j else .empty
  let moved (j : Fin c.n) := first (unturnCol j a)
  have dense : SpatialMake (zeroPinFloor cells) := (tailNZ% make_ground_dense) (fun j => j == zero)
  have keepZero : Side.front.keeps zero = true := by simp [Side.keeps, zero]; omega
  have cut₁ := (tailNZ% cut_ground_shape) cells .front (by
    intro j crystal
    have eq : j = zero := by
      by_cases same : j = zero
      · exact same
      · simp [cells, same] at crystal
    simpa [eq] using keepZero)
  have make₁ : SpatialMake (zeroPinFloor first) := by
    change SpatialMake ((tailNZ% groundShape) first)
    rw [← cut₁]
    apply MakeWith.unary (.cut .front) dense
    change NonemptyGrid spatial (cut spatial ((tailNZ% groundShape) cells) .front)
    rw [cut₁]
    exact (tailNZ% groundShape_live) first zero (by simp [first, cells, keepZero])
  have turnSmall (j : Fin c.n) (hj : j.val < c.n / 2) : (turnCol j a).val = j.val + a := by
    change (j.val + a % c.n) % c.n = j.val + a
    rw [Nat.mod_eq_of_lt aBound, Nat.mod_eq_of_lt (by dsimp [a]; omega)]
  have turnZero : turnCol zero a = center := Fin.ext (by
    rw [turnSmall zero (by dsimp [zero]; omega)]
    simp [zero, center])
  have inCenter (j : Fin c.n) (keep : Side.front.keeps j = true) :
      (if Side.front.keeps j then moved j else .empty) = (if j == center then Role.C else .empty) := by
    let old := unturnCol j a
    have mapped : turnCol old a = j := turn_unturn j a
    by_cases frontOld : Side.front.keeps old = true
    · have oldLow : old.val < c.n / 2 := of_decide_eq_true frontOld
      have newLow : j.val < c.n / 2 := of_decide_eq_true keep
      have sum := (turnSmall old oldLow).symm.trans (congrArg Fin.val mapped)
      have oldZero : old = zero := by apply Fin.ext; change old.val = 0; dsimp [a] at sum; omega
      have jCenter : j = center := by rw [← mapped, oldZero, turnZero]
      have value : moved j = .C := by
        change first old = .C
        rw [oldZero]
        simp [first, cells, keepZero]
      rw [ite_eq_left keep, value]
      simp [jCenter]
    · have other : j ≠ center := by
        intro same
        have oldZero : old = zero := turnCol_injective a (mapped.trans (same.trans turnZero.symm))
        exact frontOld (oldZero.symm ▸ keepZero)
      have out : Side.front.keeps old = false := Bool.eq_false_iff.mpr frontOld
      simp [keep, moved, first, show Side.front.keeps (unturnCol j a) = false from out, other]
  have keptMoved (j : Fin c.n) (crystal : moved j = .C) : Side.front.keeps j = true := by
    let old := unturnCol j a
    have oldZero : old = zero := by
      by_cases same : old = zero
      · exact same
      · by_cases s : Side.front.keeps old = true <;>
          simp [show moved j = first old from rfl, first, cells, s, same] at crystal
    have same : j = center := calc
      j = turnCol old a := (turn_unturn j a).symm
      _ = center := by rw [oldZero, turnZero]
    simpa [same, Side.keeps, center] using aFront
  have cut₂ := (tailNZ% cut_ground_shape) moved .front keptMoved
  have exactMask : cut spatial (zeroPinFloor moved) .front = groundMask (fun j => j == center) := by
    change cut spatial ((tailNZ% groundShape) moved) .front = _
    rw [cut₂]
    funext z j
    by_cases frontJ : Side.front.keeps j = true
    · simp only [groundMask]
      exact congrArg (fun r : Role => if z.val = 0 then r else .empty) (inCenter j frontJ)
    · have diff : j ≠ center := by
        intro eq
        exact frontJ (by simpa [eq, Side.keeps, center] using aFront)
      change (if z.val = 0 then (if Side.front.keeps j then moved j else .empty) else .empty) = _
      simp [groundMask, zeroPinFloor, frontJ, diff]
  have centered : SpatialMake (groundMask (fun j => j == center)) := by
    rw [← exactMask]
    apply MakeWith.unary (.cut .front) (grow_rotation make₁ a)
    change NonemptyGrid spatial (cut spatial (zeroPinFloor moved) .front)
    rw [exactMask]
    exact mask_live _ (q := center) (by simp)
  obtain ⟨k, eq⟩ := turn_to center q
  have same : rotate (groundMask (fun j => j == center)) k = groundMask (fun j => j == q) := by
    funext z j
    have keep : (unturnCol j k == center) = (j == q) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      constructor
      · intro h
        rw [← eq, ← h, turn_unturn]
      · intro h
        rw [h, ← eq, unturn_turn]
    change (if z.val = 0 then (if unturnCol j k == center then Role.C else Role.empty) else Role.empty) = _
    rw [keep]
    rfl
  exact same ▸ grow_rotation centered k

private theorem make_ground_mask (mask : Fin c.n → Bool) (live : ∃ q, mask q = true) :
    SpatialMake (groundMask mask) := by
  let cols := List.finRange c.n
  suffices build : ∀ count, ∀ tag : Fin c.n → Bool, (cols.filter tag).length = count →
      (∃ q, tag q = true) → SpatialMake (groundMask tag) from build _ mask rfl live
  intro count
  induction count using Nat.strongRecOn with
  | ind count ih =>
    intro tag measured nonempty
    by_cases pair : ∃ a b, tag a = true ∧ tag b = true ∧ a ≠ b
    · obtain ⟨a, b, ha, hb, diff⟩ := pair
      obtain ⟨k, front, back⟩ := rotate_separates_columns diff
      let part (side : Side) (q : Fin c.n) := tag q && side.keeps (turnCol q k)
      have noFront : Side.front.keeps (turnCol b k) = false := by
        simpa [back_iff_not_front] using back
      have shorter (side : Side) (q : Fin c.n) (chosen : tag q = true) (miss : part side q = false) :
          (cols.filter (part side)).length < count := by
        have filtered : (cols.filter tag).filter (part side) = cols.filter (part side) := by
          rw [List.filter_filter]
          apply List.filter_congr
          intro u _
          cases h : tag u <;> simp [part, h]
        have sub : (cols.filter (part side)).Sublist (cols.filter tag) := by rw [← filtered]; exact List.filter_sublist
        have le := sub.length_le
        apply Classical.byContradiction
        intro notLess
        have same : (cols.filter (part side)).length = (cols.filter tag).length := by omega
        have qIn : q ∈ cols.filter tag := by simp [cols, chosen]
        rw [← sub.eq_of_length same] at qIn
        simp [miss] at qIn
      have left := ih _ (shorter .front b hb (by simp [part, noFront])) (part .front) rfl ⟨a, by simp [part, ha, front]⟩
      have right := ih _ (shorter .back a ha (by simp [part, back_iff_not_front, front])) (part .back) rfl ⟨b, by simp [part, hb, back]⟩
      let sideCells (side : Side) (q : Fin c.n) := if part side (unturnCol q k) then Role.C else .empty
      have align (side : Side) : cut spatial (rotate (groundMask (part side)) k) side = rotate (groundMask (part side)) k := by
        change cut spatial ((tailNZ% groundShape) (sideCells side)) side = (tailNZ% groundShape) (sideCells side)
        rw [(tailNZ% cut_ground_shape) (sideCells side) side (by
          intro q crystal
          by_cases kept : side.keeps q = true
          · exact kept
          · simp [sideCells, part, turn_unturn, kept] at crystal)]
        congr 1
        funext q
        by_cases kept : side.keeps q = true <;> simp [sideCells, part, turn_unturn, kept]
      let joined := swap spatial (rotate (groundMask (part .front)) k) (rotate (groundMask (part .back)) k) .front
      have agree : joined = rotate (groundMask tag) k := by
        change mergeHalves (cut spatial (rotate (groundMask (part .front)) k) .front)
          (cut spatial (rotate (groundMask (part .back)) k) .back) = _
        rw [align .front, align .back]
        funext z q
        change (if Side.front.keeps q then groundMask (part .front) z (unturnCol q k)
          else groundMask (part .back) z (unturnCol q k)) = groundMask tag z (unturnCol q k)
        cases keep : Side.front.keeps q <;>
          simp [keep, groundMask, zeroPinFloor, part, turn_unturn, back_iff_not_front]
      have good : NonemptyGrid spatial joined := by
        rw [agree]
        obtain ⟨z, col, present⟩ := mask_live tag ha
        exact ⟨z, turnCol col k, by change groundMask tag z (unturnCol (turnCol col k) k) ≠ .empty; rwa [unturn_turn]⟩
      have made : SpatialMake joined := .binary (.swap .front) (grow_rotation left k) (grow_rotation right k) good
      rw [agree] at made
      have done := grow_rotation made (c.n - k % c.n)
      rwa [rotate_cancel] at done
    · obtain ⟨q, hq⟩ := nonempty
      have same : tag = fun j => j == q := by
        funext j
        by_cases same : j = q
        · simp [same, hq]
        · have absent : tag j = false := Bool.eq_false_iff.mpr (fun hj => pair ⟨j, q, hj, hq, same⟩)
          simp [absent, same]
      rw [same]
      exact make_ground_single q

private theorem raise_ground_mask (mask : Fin c.n → Bool) (top : Fin c.H) (live : ∃ q, mask q = true) :
    SpatialMake (spines mask top) := by
  obtain ⟨q, hq⟩ := live
  have base : SpatialMake ((tailNZ% crystalSpines) mask 0) := by
    have shape : (tailNZ% crystalSpines) mask 0 = groundMask mask := by
      funext z j
      change (if mask j then if z.val < 0 then Role.P else if z.val = 0 then Role.C else Role.empty else Role.empty) = _
      by_cases hm : mask j = true <;> by_cases hz : z.val = 0 <;> simp [groundMask, zeroPinFloor, hm, hz]
    rw [shape]
    exact make_ground_mask mask ⟨q, hq⟩
  exact (tailNZ% make_spines) top base q hq

private theorem spines_control (mask : Fin c.n → Bool) (top : Fin c.H) : K (spines mask top) :=
  grounded_controllable _ (solid_columns_grounded _ ((tailNZ% spine_solid) mask top.val))

private theorem make_pin_spines (mask : Fin c.n → Bool) (top : Fin c.H) (live : ∃ q, mask q = true) :
    SpatialMake (spines mask top) := by
  let part (side : Side) (q : Fin c.n) := mask q && side.keeps q
  have confined (side : Side) (z : Fin c.H) (q : Fin c.n) (off : side.keeps q = false) :
      spines (part side) top z q = .empty := by simp [spines, part, off]
  have unchanged (side : Side) : cut spatial (spines (part side) top) side = spines (part side) top :=
    cut_idempotent_of_confined_K _ side (spines_control (part side) top) (confined side)
  by_cases twoSides : (∃ q, part .front q = true) ∧ (∃ q, part .back q = true)
  · have joined : swap spatial (spines (part .front) top) (spines (part .back) top) .front = spines mask top := by
      change mergeHalves (cut spatial (spines (part .front) top) .front)
        (cut spatial (spines (part .back) top) .back) = _
      rw [unchanged .front, unchanged .back]
      funext z q
      cases keep : Side.front.keeps q <;> simp [part, spines, mergeHalves, keep, back_iff_not_front]
    have out : NonemptyGrid spatial (swap spatial (spines (part .front) top) (spines (part .back) top) .front) := by
      rw [joined]
      obtain ⟨q, marks⟩ := live
      exact (tailNZ% spine_nonempty) mask top q marks
    rw [← joined]
    exact .binary (.swap .front) (raise_ground_mask (part .front) top twoSides.1)
      (raise_ground_mask (part .back) top twoSides.2) out
  · exact raise_ground_mask mask top live

/-- A prepared seed is either a crystal-free grounded grid or an array of solid `P^p C` columns. -/
def GeneralZeroPinSeed (x : Skeleton c) : Prop :=
  (G x ∧ ∀ z q, x z q ≠ .C) ∨ ∃ top : Fin c.H, ∃ mask : Fin c.n → Bool,
    (∃ q, mask q = true) ∧ x = spines mask top

/-- Every surviving crystal has a source in the same column, exactly `p` layers lower. -/
theorem general_tail_crystal_origin {r x : Skeleton c} {p : Nat} (tail : TailForm r x p)
    (z : Fin c.H) (q : Fin c.n) (crystal : x z q = .C) :
    ∃ source : Fin c.H, source.val + p = z.val ∧ r source q = .C := by
  induction tail generalizing z with
  | zero stack => exact ⟨z, by simp, stackAppend_crystal_source stack z q crystal⟩
  | @step y p x previous stack ih =>
    have moved := stackAppend_crystal_source stack z q crystal
    have origin := pin_crystal_origin y ⟨z.val, q⟩ z.isLt (by simp [Grid.raw, z.isLt, moved])
    have within : z.val - 1 < c.H := Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt
    have old : y ⟨z.val - 1, within⟩ q = .C := by simpa [Grid.raw, within] using origin.2
    obtain ⟨source, rise, material⟩ := ih ⟨z.val - 1, within⟩ old
    change source.val + p = z.val - 1 at rise
    have positive : 0 < z.val := origin.1
    exact ⟨source, by omega, material⟩

/-- The ground condition concerns the original sites of surviving crystals only. -/
def GroundCrystalOrigins (r x : Skeleton c) (p : Nat) : Prop :=
  ∀ source dest q, r source q = .C → x dest q = .C → source.val + p = dest.val → source.val = 0

private theorem spine_prefix_of_tail {r x : Skeleton c} {p : Nat} (top : Fin c.H)
    (clock : top.val = p) (tail : TailForm r x p) (onlyRow : ∀ z q, x z q = .C → z = top) :
    ColumnPrefix (spines (fun q => x top q == .C) top) x := by
  intro q
  by_cases hit : x top q = .C
  · refine ⟨top.val + 1, by have := top.isLt; omega, ?_, ?_⟩
    · intro z
      by_cases less : z.val < top.val
      · have low : z.val < top.val + 1 := by omega
        have needle := (tailNZ% crystal_at_clock_has_needle_prefix) tail top q clock hit z.val less
        have same : x z q = .P := by simpa [Grid.raw, z.isLt] using needle
        simp [spines, hit, less, low, same]
      · by_cases eq : z = top
        · subst z; simp [spines, hit]
        · have ne : z.val ≠ top.val := fun same => eq (Fin.ext same)
          have above : ¬ z.val < top.val + 1 := by omega
          simp [spines, hit, less, ne, above]
    · intro z material
      rw [onlyRow z q material]
      omega
  · refine ⟨0, Nat.zero_le _, fun z => ?_, fun z crystal => ?_⟩
    · simp [spines, hit]
    · exact (hit ((onlyRow z q crystal) ▸ crystal)).elim

private theorem append_after_spines {r x : Skeleton c} (pref : ColumnPrefix r x) (steady : Stable x)
    (top : Fin c.H) (onlyRow : ∀ z q, x z q = .C → z = top)
    (grounded : G (pinClockPrefix x top.val))
    (noOrdinary : ∀ p, Grid.raw .empty r p ≠ .N) :
    AppendableDelta r x := by
  let raw := Grid.raw Role.empty x
  let prior := Grid.raw Role.empty r
  let delta := deltaRaw r x
  have noC := columnPrefix_delta_crystal_free pref
  refine ⟨pref, noC, ?_⟩
  intro g hg
  obtain ⟨p, hp⟩ := adhesionGroup_has_site delta c.H hg
  have row (q : Site c.n) (hq : q ∈ g) : q.z = p.z :=
    adhesionGroups_crystal_free_single_layer delta c.H (fun s _ => noC s) hg q hq p hp
  have origin (s : Site c.n) (live : s ∈ occupied delta c.H) : s ∈ occupied raw c.H ∧ delta s = raw s := by
    obtain ⟨cap, present⟩ := (occupied_iff _ _ _).mp live
    have eq : delta s = raw s := by
      change (if prior s = .empty then raw s else .empty) = _
      split
      · rfl
      · exact False.elim (present (ite_eq_right (by assumption)))
    exact ⟨(occupied_iff _ _ _).mpr ⟨cap, eq ▸ present⟩, eq⟩
  have pLive := (origin p (adhesionGroups_occupied delta c.H hg hp)).1
  have pNo : raw p ≠ .C := (origin p (adhesionGroups_occupied delta c.H hg hp)).2 ▸ noC p
  have extend (view : Raw c.n Role)
      (reads : ∀ s ∈ occupied view c.H, view s = raw s)
      (noCrystalRow : ∀ s : Site c.n, s.z = p.z → view s ≠ .C)
      {a b : Site c.n} (aa : a ∈ occupied view c.H) (bb : b ∈ occupied view c.H)
      (inG : b ∈ g) (bond : connected view a b = true) : a ∈ g := by
    have flat : view a != .empty && view b != .empty && view a != .P && view b != .P &&
        a.z == b.z && ringAdjacent a.q b.q = true := by
      simpa [connected, noCrystalRow b (row b inG)] using bond
    have data := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp flat).1).1
    have level : a.z = b.z := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp flat).1).2
    have aNoPin : view a ≠ .P := by
      simpa using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp data).1).2
    have aNo := noCrystalRow a (level.trans (row b inG))
    have alive := ((occupied_iff _ _ _).mp aa).2
    have aNormal : view a = .N := by cases material : view a <;> simp_all
    have rawNormal : raw a = .N := (reads a aa).symm.trans aNormal
    have empty : prior a = .empty := by
      apply Classical.byContradiction
      intro kept
      exact noOrdinary a ((columnPrefix_keeps pref a kept).symm.trans rawNormal)
    have aEq : delta a = raw a := ite_eq_left empty
    have aLive : a ∈ occupied delta c.H := (occupied_iff _ _ _).mpr
      ⟨((occupied_iff _ _ _).mp aa).1, by rw [aEq, rawNormal]; decide⟩
    have bLive := adhesionGroups_occupied delta c.H hg inG
    have edge : connected delta a b = true := by
      simpa only [connected, aEq, (origin b bLive).2, ← reads a aa, ← reads b bb] using bond
    exact adhesionGroups_closed delta c.H hg inG (.step aLive edge (.seed bLive (by simp)))
  by_cases low : p.z ≤ top.val
  · let view := Grid.raw .empty (pinClockPrefix x top.val)
    have live : p ∈ occupied view c.H := ((tailNZ% clockView_live) raw top.val top.isLt p).mpr
      ⟨low, pNo, ((occupied_iff _ _ _).mp pLive).2⟩
    have reads (s : Site c.n) (mem : s ∈ occupied view c.H) : view s = raw s := by
      obtain ⟨below, role, _⟩ := ((tailNZ% clockView_live) raw top.val top.isLt s).mp mem
      exact (tailNZ% clockView_value) raw top.val top.isLt s below role
    have noCrystalRow (s : Site c.n) (_ : s.z = p.z) : view s ≠ .C := by
      change Grid.raw .empty ((tailNZ% clockView) raw top.val) s ≠ .C
      rw [(tailNZ% raw_clockView) raw top.val top.isLt]
      by_cases below : s.z ≤ top.val <;> by_cases crystal : raw s = .C <;> simp [below, crystal]
    have path := grounded_walk_in (pinClockPrefix x top.val) grounded view c.H (fun _ h => ⟨h, rfl⟩) live
    have support {s : Site c.n} (path : Reaches (occupied view c.H) (supportWalk view) (·.z == 0) s)
        (inG : s ∈ g) : ∃ q ∈ g, q.z = 0 ∨ raw {q with z := q.z - 1} ≠ .empty := by
      induction path with
      | @seed a _ floor => exact ⟨a, inG, Or.inl (beq_iff_eq.mp floor)⟩
      | @step a b aa edge path ih =>
        have bb := reaches_domain path
        rcases Bool.or_eq_true_iff.mp edge with bond | down
        · have flip := connected_symmetric view a b ▸ bond
          exact ih (extend view reads noCrystalRow bb aa inG flip)
        · have col : a.q = b.q := beq_iff_eq.mp (Bool.and_eq_true_iff.mp down).1
          have successor : a.z = b.z + 1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp down).2
          have eq : b = {a with z := a.z - 1} := (tailNZ% site_eq_of_coords) (by change _ = _ - 1; omega) col.symm
          exact ⟨a, inG, Or.inr (eq ▸ (reads b bb ▸ ((occupied_iff _ _ _).mp bb).2))⟩
    exact support path hp
  · obtain ⟨h, hh, member⟩ := adhesionGroups_cover raw c.H pLive
    have noCrystalRow (s : Site c.n) (same : s.z = p.z) : raw s ≠ .C := by
      intro crystal
      have within : s.z < c.H := by rw [same]; exact ((occupied_iff _ _ _).mp pLive).1
      have material : x ⟨s.z, within⟩ s.q = .C := by simpa [raw, Grid.raw, within] using crystal
      have eq := congrArg Fin.val (onlyRow ⟨s.z, within⟩ s.q material)
      exact low (by change s.z = top.val at eq; omega)
    have withinDelta {s : Site c.n} (path : ConnectedIn (occupied raw c.H) (connected raw) s p) : s ∈ g := by
      induction path with
      | @seed a _ seed =>
        have eq : a = p := of_decide_eq_true seed
        exact eq ▸ hp
      | @step a b aa edge rest ih => exact extend raw (fun _ _ => rfl) noCrystalRow aa (reaches_domain rest) ih edge
    have subset : ∀ s ∈ h, s ∈ g := fun _ mem => withinDelta (adhesionGroups_connectedIn raw c.H hh mem member)
    rcases stationaryGroups_supported _ (stationaryGroups_of_stable x steady h hh) with bottom | ⟨below, hb, _, edge⟩
    · obtain ⟨s, mem, floor⟩ := List.any_eq_true.mp bottom
      exact ⟨s, subset s mem, Or.inl (beq_iff_eq.mp floor)⟩
    · obtain ⟨s, mem, other⟩ := List.any_eq_true.mp edge
      obtain ⟨t, ht, down⟩ := List.any_eq_true.mp other
      have col : s.q = t.q := beq_iff_eq.mp (Bool.and_eq_true_iff.mp down).1
      have successor : s.z = t.z + 1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp down).2
      have eq : t = {s with z := s.z - 1} := (tailNZ% site_eq_of_coords) (by change _ = _ - 1; omega) col.symm
      have tLive := adhesionGroups_occupied raw c.H (stationaryGroups_subset _ hb) ht
      exact ⟨s, subset s mem, Or.inr (eq ▸ ((occupied_iff _ _ _).mp tLive).2)⟩

/-- Theory V, Theorem 3.2. Move solid crystal spines to preparation, then append ordinary cells and pins. -/
theorem general_zero_pin_of_ground_crystals {r x : Skeleton c} {p : Nat}
    (tail : TailForm r x p) (ground : GroundCrystalOrigins r x p)
    (steady : Stable x) (nonempty : NonemptyGrid spatial x) :
    ∃ start, GeneralZeroPinSeed start ∧ SpatialMake start ∧ TailForm start x 0 := by
  by_cases hasCrystal : ∃ z q, x z q = .C
  · obtain ⟨z, q, crystal⟩ := hasCrystal
    have cap := Nat.lt_of_le_of_lt (tailForm_pin_le_crystal tail z q crystal) z.isLt
    let top : Fin c.H := ⟨p, cap⟩
    have onlyRow (w : Fin c.H) (j : Fin c.n) (cw : x w j = .C) : w = top := by
      obtain ⟨source, rise, role⟩ := general_tail_crystal_origin tail w j cw
      have low := ground source w j role cw rise
      exact Fin.ext (by change w.val = p; omega)
    let mask (j : Fin c.n) := x top j == .C
    have live : ∃ j, mask j = true := ⟨q, beq_iff_eq.mpr ((onlyRow z q crystal) ▸ crystal)⟩
    let start := spines mask top
    have pref : ColumnPrefix start x := spine_prefix_of_tail top rfl tail onlyRow
    have noOrdinary (s : Site c.n) : Grid.raw .empty start s ≠ .N := by
      by_cases hs : s.z < c.H
      · cases flag : mask s.q <;> by_cases low : s.z < top.val <;> by_cases same : s.z = top.val <;>
          simp [Grid.raw, hs, start, spines, flag, low, same]
      · simp [Grid.raw, hs]
    have append := append_after_spines pref steady top onlyRow (pin_clock_prefix_grounded tail cap) noOrdinary
    exact ⟨start, Or.inr ⟨top, mask, live, rfl⟩, make_pin_spines mask top live,
      .zero ((stackAppend_iff_appendable _ _ (spines_control mask top)).mpr append)⟩
  · have absent (z : Fin c.H) (q : Fin c.n) : x z q ≠ .C := fun hit => hasCrystal ⟨z, q, hit⟩
    have grounded := (crystal_free_stable_iff_grounded x absent).mp steady
    exact ⟨x, Or.inl ⟨grounded, absent⟩, crystal_free_make_of_grounded x grounded absent nonempty, .zero .refl⟩

/-- At least `H - 1` pins force all surviving sources to be in the ground layer. -/
theorem general_ground_origins_of_many_pins {r x : Skeleton c} {p : Nat}
    (tall : c.H - 1 ≤ p) : GroundCrystalOrigins r x p := by
  intro source dest _ _ _ rise
  have within := dest.isLt
  omega

theorem general_zero_pin_of_many_pins {r x : Skeleton c} {p : Nat} (tail : TailForm r x p)
    (tall : c.H - 1 ≤ p) (steady : Stable x) (nonempty : NonemptyGrid spatial x) :
    ∃ start, GeneralZeroPinSeed start ∧ SpatialMake start ∧ TailForm start x 0 :=
  general_zero_pin_of_ground_crystals tail (general_ground_origins_of_many_pins tall) steady nonempty

/-- The height bound holds for any route class that admits the prepared seeds. -/
theorem general_tail_pin_le_height_sub_two {x : Skeleton c} (height : 2 ≤ c.H)
    (steady : Stable x) (nonempty : NonemptyGrid spatial x)
    (allowed : Skeleton c → Prop) (seedAllowed : ∀ start, GeneralZeroPinSeed start → allowed start)
    (route : ∃ start p, allowed start ∧ SpatialMake start ∧ TailForm start x p) :
    ∃ start p, allowed start ∧ SpatialMake start ∧ TailForm start x p ∧ p ≤ c.H - 2 := by
  obtain ⟨start, p, legal, made, tail⟩ := route
  by_cases short : p ≤ c.H - 2
  · exact ⟨start, p, legal, made, tail, short⟩
  · obtain ⟨seed, root, seedMade, zero⟩ := general_zero_pin_of_many_pins tail (by omega) steady nonempty
    exact ⟨seed, 0, seedAllowed seed root, seedMade, zero, Nat.zero_le _⟩


/-- The least legal pin count inherits the upper bound for an admissible root class. -/
theorem general_min_tail_pin_le_height_sub_two {x : Skeleton c} {minimum : Nat} (height : 2 ≤ c.H)
    (steady : Stable x) (nonempty : NonemptyGrid spatial x)
    (allowed : Skeleton c → Prop) (seedAllowed : ∀ start, GeneralZeroPinSeed start → allowed start)
    (route : ∃ start p, allowed start ∧ SpatialMake start ∧ TailForm start x p)
    (least : ∀ start p, allowed start → SpatialMake start → TailForm start x p → minimum ≤ p) :
    minimum ≤ c.H - 2 := by
  obtain ⟨start, p, root, made, tail, bound⟩ :=
    general_tail_pin_le_height_sub_two height steady nonempty allowed seedAllowed route
  exact Nat.le_trans (least start p root made tail) bound

/-- `TailForm` alone also admits the empty identity, which is not a manufacturing route. -/
theorem general_empty_tail_boundary (c : Config) :
    let empty : Skeleton c := fun _ _ => .empty
    TailForm empty empty 0 ∧ ¬ ∃ start, SpatialMake start ∧ TailForm start empty 0 := by
  intro empty
  refine ⟨.zero .refl, ?_⟩
  rintro ⟨start, made, tail⟩
  cases tail with
  | zero chain =>
    obtain ⟨z, q, live⟩ := made_nonempty (stackAppend_preserves_spatialMake made chain)
    exact live rfl

end TMAM
