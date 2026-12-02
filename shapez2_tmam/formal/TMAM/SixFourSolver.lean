import TMAM.SixFourHalf
import TMAM.TailNormal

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

end TMAM
