import TMAM.SixFiveCorners
import TMAM.SixFiveSwap

namespace TMAM

/-! Theory IV, Theorem 4.2: the explicit six-quadrant, five-layer two-pin witness. -/

section Construction

local notation "E" => Role.empty
local notation "N" => Role.N
local notation "C" => Role.C
local notation "P" => Role.P

private def grid65 (rows : List (List Role)) : Skeleton sixFive := fun z q =>
  ((rows[z.val]?.getD [])[q.val]?).getD .empty

/-- The target of Theorem 4.2, in its paper orientation. -/
def witness6q5l : Skeleton sixFive := grid65 [
  [E,P,P,P,E,E],
  [E,P,P,P,E,E],
  [E,N,N,N,E,E],
  [N,C,C,E,E,E],
  [C,E,E,E,N,N]]

/-- The complementary swap before either pin. Rows are written from the ground up. -/
def witness6q5lStart : Skeleton sixFive := grid65 [
  [E,N,N,N,E,E],
  [N,C,C,E,E,E],
  [C,E,E,C,N,N],
  [E,E,E,C,P,E],
  [E,E,E,C,N,E]]

private def witnessMiddle : Skeleton sixFive := grid65 [
  [E,P,P,P,E,E],
  [E,N,N,N,E,E],
  [N,C,C,E,E,E],
  [C,E,E,E,N,N],
  [E,E,E,E,P,E]]

/-- The two native half masks in some cut direction are admissible and stable.
Both masks have manufacturing certificates. -/
def StableSplit65 (r : Skeleton sixFive) : Prop :=
  ∃ k : Fin 3, ∀ side, let half := stripMask (rotate r k.val) side
    A half ∧ Stable half ∧ SpatialMake half

private theorem gridEq {x y : Skeleton sixFive} (check : sameGrid x y = true) : x = y :=
  (sameGrid_iff _ _).mp check

private theorem stableGrid (x : Skeleton sixFive) (check : sameGrid (spatialF x) x = true) : Stable x :=
  gridEq check

-- The concrete certificates reduce settlement once, then read the resulting cells.
private def siteIndex (p : Site 6) : Nat := 6 * p.z + p.q.val

private theorem siteIndex_injective {p q : Site 6} (same : siteIndex p = siteIndex q) : p = q := by
  have hp := p.q.isLt
  have hq := q.q.isLt
  unfold siteIndex at same
  have row : p.z = q.z := by omega
  have col : p.q = q.q := Fin.ext (by omega)
  cases p; cases q; exact Site.mk.injEq _ _ _ _ |>.mpr ⟨row,col⟩

private def rendered (raw : Raw 6 Role) (origins : List (Site 6 × Site 6)) : List Role :=
  origins.foldr (fun (d,s) cells => cells.set (siteIndex d) (raw s)) (List.replicate 30 .empty)

private theorem rendered_read (raw : Raw 6 Role) (origins : List (Site 6 × Site 6)) (p : Site 6)
    (fit : p.z < 5) : (rendered raw origins)[siteIndex p]?.getD .empty = select .empty raw origins p := by
  have bound : siteIndex p < 30 := by unfold siteIndex; have := p.q.isLt; omega
  have len (xs : List (Site 6 × Site 6)) : (rendered raw xs).length = 30 := by
    induction xs with
    | nil => rfl
    | cons h t ih => simpa [rendered] using ih
  induction origins with
  | nil =>
    change (List.replicate 30 Role.empty)[siteIndex p]?.getD .empty = .empty
    rw [List.getElem?_eq_getElem (by simpa using bound), List.getElem_replicate]; rfl
  | cons h t ih =>
    obtain ⟨d,s⟩ := h
    have eq : rendered raw ((d,s)::t) = (rendered raw t).set (siteIndex d) (raw s) := rfl
    rw [eq]
    by_cases same : d = p
    · subst d
      simp [select,bound,len]
    · have indices : siteIndex d ≠ siteIndex p := fun eq => same (siteIndex_injective eq)
      simp [select,same,indices,beq_iff_eq,ih]

private def checksSettlement (raw : Raw 6 Role) (fusion : List (Group 6)) (x : Skeleton sixFive) : Prop :=
  rendered raw (settlement raw 5 fusion) = (List.finRange 5).flatMap (fun z => (List.finRange 6).map (x z))

private instance (raw : Raw 6 Role) (fusion : List (Group 6)) (x : Skeleton sixFive) :
    Decidable (checksSettlement raw fusion x) := inferInstanceAs (Decidable (_ = _))

private theorem settlementEq {raw : Raw 6 Role} {fusion : List (Group 6)} {x : Skeleton sixFive}
    (checked : checksSettlement raw fusion x) : collapse sixFive .empty id raw 5 fusion = x := by
  funext z q
  change select .empty raw (settlement raw 5 fusion) ⟨z.val,q⟩ = x z q
  rw [← rendered_read _ _ _ z.isLt]
  unfold checksSettlement at checked
  rw [checked,show List.finRange 5 = [0,1,2,3,4] by decide,show List.finRange 6 = [0,1,2,3,4,5] by decide]
  have rows : ∀ z : Fin 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
  have cols : ∀ q : Fin 6, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by decide
  rcases rows z with rfl | rfl | rfl | rfl | rfl <;>
    rcases cols q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem rotateMade {x : Skeleton sixFive} (made : SpatialMake x) (k : Nat) :
    SpatialMake (rotate x k) := by
  obtain ⟨z,q,live⟩ := made_nonempty made
  refine MakeWith.unary (x := x) (.rotate k) made ⟨z,turnCol q k,?_⟩
  change x z (unturnCol (turnCol q k) k) ≠ .empty
  rwa [unturn_turn]

private theorem cutMade {x y : Skeleton sixFive} (made : SpatialMake x) (side : Side)
    (check : checksSettlement (fun p => if side.keeps p.q then Grid.raw .empty x p else .empty)
      (fusionGroups (Grid.raw .empty x) 5) y) (live : hasMaterial y = true) : SpatialMake y := by
  have eq : cut spatial x side = y := settlementEq check
  rw [← eq] at live ⊢
  exact MakeWith.unary (x := x) (.cut side) made ((hasMaterial_iff _).mp live)

private theorem stackMade {x y t : Skeleton sixFive} (a : SpatialMake x) (b : SpatialMake y)
    (check : sameGrid (stack spatial x y) t = true) (live : hasMaterial t = true) : SpatialMake t := by
  rw [← gridEq check] at live ⊢
  exact MakeWith.binary (x := x) (y := y) .stack a b ((hasMaterial_iff _).mp live)

private theorem swapMade {x y t : Skeleton sixFive} (a : SpatialMake x) (b : SpatialMake y) (k : Nat)
    (aStable : checksSettlement (Grid.raw .empty x) [] x) (bStable : checksSettlement (Grid.raw .empty y) [] y)
    (front : ∀ z q, Side.front.keeps q = false → rotate x k z q = .empty)
    (back : ∀ z q, Side.back.keeps q = false → rotate y k z q = .empty)
    (check : sameGrid (rotate (mergeHalves (rotate x k) (rotate y k)) (6-k)) t = true) : SpatialMake t := by
  have made := strip_make_merge_stable (rotate x k) (rotate y k) (rotateMade a k) (rotateMade b k)
    (stable_rotate65 x k (settlementEq aStable)) (stable_rotate65 y k (settlementEq bStable)) front back
  exact gridEq check ▸ rotateMade made (6-k)

private def column (roles : List Role) (q : Fin 6) : Skeleton sixFive := fun z p =>
  if p = q then roles[z.val]?.getD .empty else .empty

private def packedStock (roles : List Role) : Skeleton sixFive := fun z q =>
  if z.val < roles.length then if q = 0 then roles[z.val]?.getD .empty else .N else .empty

private theorem packedColumn (roles : List Role) (q : Fin 6) (top : Fin 5)
    (packed : ∀ z p, z.val ≤ top.val → packedStock roles z p = .N ∨ packedStock roles z p = .C)
    (above : ∀ z p, top.val < z.val → packedStock roles z p = .empty)
    (check : sameGrid (rotate (stripMask (rotate (stripMask (packedStock roles) .front) 2) .front)
      (q.val + 4)) (column roles q) = true)
    (live : hasMaterial (column roles q) = true) : SpatialMake (column roles q) := by
  let stock := packedStock roles
  let a := stripMask stock .front
  let b := rotate a 2
  let d := stripMask b .front
  have packedAt (z : Fin 5) (p : Fin 6) : stock z p ≠ .empty ↔ z.val ≤ top.val := by
    refine ⟨fun h => Nat.le_of_not_gt (fun ht => h (above z p ht)),?_⟩
    intro h
    rcases packed z p h with role | role
    · exact fun e => Role.noConfusion (role.symm.trans e)
    · exact fun e => Role.noConfusion (role.symm.trans e)
  have crystals (z : Fin 5) (p : Fin 6) (h : stock z p = .C) : p = 0 := by
    apply Classical.byContradiction
    intro ne
    change (if z.val < roles.length then if p = 0 then roles[z.val]?.getD .empty else .N else .empty) = .C at h
    simp [ne] at h
    split at h <;> contradiction
  have stableMask (keep : Fin 6 → Bool) (turns : Nat) :
      Stable (fun z p => if keep p then stock z (unturnCol p turns) else .empty) := by
    apply grounded_stable _ (solid_columns_grounded _ ?_)
    intro z p _ filled
    by_cases kept : keep p = true
    · simp only [kept,ite_true] at filled ⊢
      exact (packedAt _ _).mpr (Nat.le_trans (Nat.sub_le ..) ((packedAt _ _).mp filled))
    · exact (filled (ite_eq_right kept)).elim
  have first : cut spatial stock .front = a := by
    apply strip_cut_eq_stable_mask stock .front
    · intro z p h
      rw [crystals z p h]; decide
    · change Stable a
      have eq : a = (fun (z : Fin 5) (p : Fin 6) => if Side.front.keeps p then stock z (unturnCol p 0) else .empty) := by
        funext z p
        rw [show ∀ p : Fin 6, unturnCol (c := sixFive) p 0 = p by decide]
        rfl
      rw [eq]
      exact stableMask _ 0
  have second : cut spatial b .front = d := by
    apply strip_cut_eq_stable_mask b .front
    · intro z p h
      change (if Side.front.keeps (unturnCol (c := sixFive) p 2) then stock z (unturnCol p 2) else .empty) = .C at h
      split at h
      · exact (show ∀ p : Fin 6, unturnCol (c := sixFive) p 2 = 0 → Side.front.keeps p = true by decide)
          p (crystals _ _ h)
      · contradiction
    · change Stable d
      let keep (p : Fin 6) := Side.front.keeps p && Side.front.keeps (unturnCol (c := sixFive) p 2)
      have eq : d = (fun (z : Fin 5) (p : Fin 6) => if keep p then stock z (unturnCol p 2) else .empty) := by
        funext z p
        change (if Side.front.keeps p then if Side.front.keeps (unturnCol (c := sixFive) p 2) then
          stock z (unturnCol p 2) else .empty else .empty) = _
        cases keepP : Side.front.keeps p <;> simp [keep,keepP]
      rw [eq]
      exact stableMask keep 2
  have aLive : NonemptyGrid spatial a := ⟨0,0,(packedAt 0 0).mpr (Nat.zero_le _)⟩
  have dLive : NonemptyGrid spatial d := by
    obtain ⟨z,p,hit⟩ := (hasMaterial_iff _).mp live
    rw [← gridEq check] at hit
    exact ⟨z,unturnCol p (q.val+4),hit⟩
  have aMade : SpatialMake a := first ▸
    MakeWith.unary (x := stock) (.cut .front) (strip_make_rectangular _ top packed above)
      (show NonemptyGrid spatial (cut spatial stock .front) from first.symm ▸ aLive)
  have dMade : SpatialMake d := second ▸
    MakeWith.unary (x := b) (.cut .front) (rotateMade aMade 2)
      (show NonemptyGrid spatial (cut spatial b .front) from second.symm ▸ dLive)
  exact gridEq check ▸ rotateMade dMade (q.val+4)

private def witnessFront := grid65 [[E,N,N,E,E,E], [N,C,C,E,E,E], [C,E,E,E,E,E]]
private def witnessBack := grid65 [[E,E,E,N,E,E], [E,E,E,E,E,E], [E,E,E,C,N,N], [E,E,E,C,P,E], [E,E,E,C,N,E]]

-- The cut removes the ground crystal under q0 together with its trigger at q5.
private theorem witnessFront_made : SpatialMake witnessFront := by
  have a : SpatialMake (column [.C,.N,.C] 0) := by
    apply packedColumn _ _ 2 <;> decide +kernel
  have b : SpatialMake (column [.N,.C] 1) := by
    apply packedColumn _ _ 1 <;> decide +kernel
  have c : SpatialMake (column [.N,.C] 2) := by
    apply packedColumn _ _ 1 <;> decide +kernel
  have trigger : SpatialMake (column [.C] 5) := by
    apply packedColumn _ _ 0 <;> decide +kernel
  have pair : SpatialMake (grid65 [[E,N,N,E,E,E], [E,C,C,E,E,E]]) :=
    by apply swapMade b c 1 <;> decide +kernel
  have triple : SpatialMake (grid65 [[C,N,N,E,E,E], [N,C,C,E,E,E], [C,E,E,E,E,E]]) :=
    by apply swapMade pair a 5 <;> decide +kernel
  have stock : SpatialMake (grid65 [[C,N,N,E,E,C], [N,C,C,E,E,E], [C,E,E,E,E,E]]) :=
    by apply swapMade triple trigger 0 <;> decide +kernel
  exact cutMade stock .front (by decide +kernel) (by decide +kernel)

-- The back cut breaks the bottom crystal band. The q3 ordinary cell drops
-- to the ground, while the upper q3/q4 support cycle keeps the high cells.
private theorem witnessBack_made : SpatialMake witnessBack := by
  have a : SpatialMake (column [.C,.N,.C,.C,.C] 3) := by
    apply packedColumn _ _ 4 <;> decide +kernel
  have b : SpatialMake (column [.C,.C,.N] 4) := by
    apply packedColumn _ _ 2 <;> decide +kernel
  have c : SpatialMake (column [.C,.C,.N] 5) := by
    apply packedColumn _ _ 2 <;> decide +kernel
  have trigger : SpatialMake (column [.C] 0) := by
    apply packedColumn _ _ 0 <;> decide +kernel
  have needle : SpatialMake (column [.P] 4) :=
    (crystal_free_spatialMake_iff _ (by decide +kernel)).mpr
      ⟨stableGrid _ (by decide +kernel), ⟨0,4,by decide⟩⟩
  have normal : SpatialMake (column [.N] 4) :=
    (crystal_free_spatialMake_iff _ (by decide +kernel)).mpr
      ⟨stableGrid _ (by decide +kernel), ⟨0,4,by decide⟩⟩
  have pillar : SpatialMake (column [.C,.C,.N,.P,.N] 4) := by
    have first : SpatialMake (column [.C,.C,.N,.P] 4) :=
      stackMade b needle (by decide +kernel) (by decide +kernel)
    exact stackMade first normal (by decide +kernel) (by decide +kernel)
  have pair : SpatialMake (grid65 [[E,E,E,E,C,C], [E,E,E,E,C,C], [E,E,E,E,N,N], [E,E,E,E,P,E], [E,E,E,E,N,E]]) :=
    by apply swapMade pillar c 4 <;> decide +kernel
  have triple : SpatialMake (grid65 [[E,E,E,C,C,C], [E,E,E,N,C,C], [E,E,E,C,N,N], [E,E,E,C,P,E], [E,E,E,C,N,E]]) :=
    by apply swapMade pair a 2 <;> decide +kernel
  have stock : SpatialMake (grid65 [[C,E,E,C,C,C], [E,E,E,N,C,C], [E,E,E,C,N,N], [E,E,E,C,P,E], [E,E,E,C,N,E]]) :=
    by apply swapMade trigger triple 0 <;> decide +kernel
  exact cutMade stock .back (by decide +kernel) (by decide +kernel)

private theorem witnessFront_checked : checksSettlement (Grid.raw .empty witnessFront) [] witnessFront := by
  decide +kernel

private theorem witnessBack_checked : checksSettlement (Grid.raw .empty witnessBack) [] witnessBack := by
  decide +kernel

private theorem witnessStart_made : SpatialMake witness6q5lStart := by
  apply swapMade witnessFront_made witnessBack_made 0 witnessFront_checked witnessBack_checked <;> decide +kernel

private theorem witnessStart_split : StableSplit65 witness6q5lStart := by
  refine ⟨0,?_⟩
  intro side
  dsimp only
  cases side with
  | front =>
    have eq : stripMask (rotate witness6q5lStart 0) .front = witnessFront := gridEq (by decide +kernel)
    exact eq.symm ▸ (show A witnessFront ∧ Stable witnessFront ∧
      SpatialMake witnessFront from
      ⟨spatialMake_implies_A _ witnessFront_made,settlementEq witnessFront_checked,witnessFront_made⟩)
  | back =>
    have eq : stripMask (rotate witness6q5lStart 0) .back = witnessBack := gridEq (by decide +kernel)
    exact eq.symm ▸ (show A witnessBack ∧ Stable witnessBack ∧
      SpatialMake witnessBack from
      ⟨spatialMake_implies_A _ witnessBack_made,settlementEq witnessBack_checked,witnessBack_made⟩)

private theorem witnessFirst_pin : pin spatial witness6q5lStart = witnessMiddle :=
  settlementEq (show checksSettlement (pinInput spatial witness6q5lStart) [] witnessMiddle by decide +kernel)

private theorem witnessSecond_pin : pin spatial witnessMiddle = witness6q5l :=
  settlementEq (show checksSettlement (pinInput spatial witnessMiddle) [] witness6q5l by decide +kernel)

/-- A complementary swap followed by two consecutive pins manufactures the target. -/
theorem witness6q5l_spatialMake : SpatialMake witness6q5l := by
  have firstLive : NonemptyGrid spatial witnessMiddle := ⟨0,1,by decide⟩
  have secondLive : NonemptyGrid spatial witness6q5l := ⟨0,1,by decide⟩
  have firstPinLive : NonemptyGrid spatial (pin spatial witness6q5lStart) := witnessFirst_pin.symm ▸ firstLive
  have secondPinLive : NonemptyGrid spatial (pin spatial witnessMiddle) := witnessSecond_pin.symm ▸ secondLive
  have first : SpatialMake (pin spatial witness6q5lStart) :=
    MakeWith.unary (x := witness6q5lStart) .pin witnessStart_made firstPinLive
  have second : SpatialMake (pin spatial witnessMiddle) :=
    MakeWith.unary (x := witnessMiddle) .pin (witnessFirst_pin ▸ first) secondPinLive
  exact witnessSecond_pin ▸ second

/-- No stack is needed before, between, or after the two witness pins. -/
theorem witness6q5l_two_pin_tail : ∃ r, StableSplit65 r ∧ SpatialMake r ∧ TailForm r witness6q5l 2 := by
  have addPin {r x : Skeleton sixFive} {k : Nat} (tail : TailForm r x k) :
      TailForm r (pin spatial x) (k+1) := .step tail .refl
  have first : TailForm witness6q5lStart witnessMiddle 1 :=
    witnessFirst_pin ▸ addPin (.zero .refl : TailForm witness6q5lStart witness6q5lStart 0)
  have second : TailForm witness6q5lStart witness6q5l 2 := witnessSecond_pin ▸ addPin first
  exact ⟨witness6q5lStart,witnessStart_split,witnessStart_made,second⟩

end Construction

private theorem appendKeepsRow {D T : Skeleton sixFive} (append : AppendableDelta D T)
    (z : Fin 5) (high : 0 < z.val) (q : Fin 6) (normal : T z q = .N)
    (unsupported : ∀ b, T z b = .N → T ⟨z.val-1,Nat.lt_of_le_of_lt (Nat.sub_le ..) z.isLt⟩ b = .empty) :
    D z q = .N := by
  let p : Site 6 := ⟨z.val,q⟩
  let raw := deltaRaw D T
  have readT : Grid.raw .empty T p = .N := (dite_eq_left z.isLt).trans normal
  by_cases here : D z q = .empty
  · have vacant : Grid.raw .empty D p = .empty := (dite_eq_left z.isLt).trans here
    have read : raw p = .N := by simp [raw,deltaRaw,vacant,readT]
    have live : p ∈ occupied raw 5 := (occupied_iff _ _ _).mpr ⟨z.isLt,by simp [read]⟩
    obtain ⟨g,hg,hp⟩ := adhesionGroups_cover raw 5 live
    obtain ⟨b,hb,foot⟩ := append.2.2 g hg
    have layer : b.z = z.val := adhesionGroup_layer_of_no_crystal raw 5 hg (fun s _ => append.2.1 s) b hb p hp
    have value : raw b = .N := by
      cases role : raw b with
      | N => rfl
      | C => exact (append.2.1 _ role).elim
      | empty => exact (((occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ hg hb)).2 role).elim
      | P =>
        have same := pin_connectedIn_eq raw _ role (adhesionGroups_connectedIn _ _ hg hb hp)
        subst b
        rw [read] at role
        contradiction
    have original : Grid.raw .empty T b = .N := by
      unfold raw deltaRaw at value
      split at value
      · exact value
      · contradiction
    have atRow : T z b.q = .N := by
      have site : b = ⟨z.val,b.q⟩ := by cases b; simp_all
      rwa [site, Grid.raw, dite_eq_left z.isLt] at original
    rcases foot with low | foot
    · omega
    · apply (foot ?_).elim
      rw [show ({b with z := b.z - 1} : Site 6) = ⟨z.val - 1,b.q⟩ by simp [layer]]
      exact (dite_eq_left (Nat.lt_of_le_of_lt (Nat.sub_le ..) z.isLt)).trans (unsupported b.q atRow)
  · have live : Grid.raw .empty D p ≠ .empty := fun h => here ((dite_eq_left z.isLt).symm.trans h)
    have keeps := columnPrefix_keeps append.1 p live
    exact (dite_eq_left z.isLt).symm.trans (keeps.symm.trans readT)

private def witnessFinish (cap : Fin 4) : Skeleton sixFive := fun z q =>
  if q = 3 ∧ cap.val ≤ z.val then .empty else witness6q5l z q

private theorem pinFinishRead {w : Skeleton sixFive} {cap : Fin 4} (finish : pin spatial w = witnessFinish cap)
    (z : Fin 5) (q : Fin 6) : Grid.raw .empty (pin spatial w) ⟨z.val,q⟩ = witnessFinish cap z q :=
  (dite_eq_left z.isLt).trans (congrFun (congrFun finish z) q)

private theorem witnessFinish_complete {x : Skeleton sixFive} (append : AppendableDelta x witness6q5l) :
    ∃ cap : Fin 4, x = witnessFinish cap := by
  have top (q : Fin 6) (normal : witness6q5l 4 q = .N) : x 4 q = .N :=
    appendKeepsRow append 4 (by decide) q normal (by decide +kernel)
  obtain ⟨cap,_,at3,_⟩ := append.1 3
  refine ⟨⟨min cap 3,by omega⟩,?_⟩
  funext z q
  by_cases middle : q = 3
  · subst q
    have blank : ∀ z : Fin 5, 3 ≤ z.val → witness6q5l z 3 = .empty := by decide +kernel
    change x z 3 = if (3 : Fin 6) = 3 ∧ min cap 3 ≤ z.val then .empty else witness6q5l z 3
    rw [at3]
    by_cases high : 3 ≤ z.val
    · simp [blank z high]
    · have same : min cap 3 ≤ z.val ↔ ¬ z.val < cap := by omega
      by_cases keep : z.val < cap <;> simp [same, keep]
  · rw [witnessFinish,ite_eq_right (fun h => middle h.1)]
    obtain ⟨cut,_,reads,crystals⟩ := append.1 q
    have bound : z.val < 5 := z.isLt
    have cols : ∀ q : Fin 6, q ≠ 3 → q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 4 ∨ q = 5 := by decide
    rcases cols q middle with rfl | rfl | rfl | rfl | rfl
    · rw [reads,ite_eq_left (show z.val < cut from Nat.lt_of_le_of_lt (Nat.le_of_lt_succ z.isLt) (crystals 4 rfl))]
    · by_cases high : z = 4
      · subst z; simp [reads,show witness6q5l 4 1 = .empty from rfl]
      · have le : z.val ≤ 3 := by
          have ne : z.val ≠ 4 := fun eq => high (Fin.ext eq)
          omega
        rw [reads,ite_eq_left (Nat.lt_of_le_of_lt le (crystals 3 rfl))]
    · by_cases high : z = 4
      · subst z; simp [reads,show witness6q5l 4 2 = .empty from rfl]
      · have le : z.val ≤ 3 := by
          have ne : z.val ≠ 4 := fun eq => high (Fin.ext eq)
          omega
        rw [reads,ite_eq_left (Nat.lt_of_le_of_lt le (crystals 3 rfl))]
    · have room : (4 : Nat) < cut := by
        have value := top 4 rfl
        rw [reads] at value
        split at value
        · assumption
        · contradiction
      rw [reads,ite_eq_left (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ z.isLt) room)]
    · have room : (4 : Nat) < cut := by
        have value := top 5 rfl
        rw [reads] at value
        split at value
        · assumption
        · contradiction
      rw [reads,ite_eq_left (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ z.isLt) room)]

/-- The zero-pin obstruction for column-prefix stacking. The two high ordinary
cells are present in every prefix, so all three cut directions fail. -/
private theorem witness6q5l_no_appendable_stable_split {r : Skeleton sixFive}
    (append : AppendableDelta r witness6q5l) : ¬ StableSplit65 r := by
  obtain ⟨cap,rfl⟩ := witnessFinish_complete append
  rintro ⟨k,sides⟩
  let side : Fin 3 → Side := fun k => if k = 2 then .front else .back
  let row : Fin 3 → Fin 5 := fun k => if k = 2 then 3 else 4
  let col : Fin 3 → Fin 6 := fun k => if k = 2 then 2 else if k = 1 then 5 else 4
  have test : ∀ (cap : Fin 4) (k : Fin 3),
      let half := stripMask (rotate (witnessFinish cap) k.val) (side k)
      spatialF half (row k) (col k) ≠ half (row k) (col k) := by decide +kernel
  exact test cap k (congrFun (congrFun (sides (side k)).2.1 (row k)) (col k))

/-- A root satisfying the six-by-five stable invariant cannot reach the target with zero pins. -/
private theorem witness6q5l_no_zero_pin_of_stableInv :
    ¬ ∃ r, StableSplit65 r ∧ SixFiveStableInv r ∧ TailForm r witness6q5l 0 := by
  rintro ⟨r,split,inv,tail⟩
  cases tail with
  | zero chain =>
    exact witness6q5l_no_appendable_stable_split
      ((sixFive_stackAppend_iff_appendable _ _ inv).mp chain) split

private theorem pinNormalSurvives (w : Skeleton sixFive) (p : Site 6) (room : p.z < 4)
    (role : Grid.raw .empty w p = .N) : pinInput spatial w {p with z := p.z+1} = .N := by
  let raw := Grid.raw Role.empty w
  have intact : (pinBroken sixFive raw).any (·.contains p) = false := by
    cases hit : (pinBroken sixFive raw).any (·.contains p) with
    | false => rfl
    | true =>
      obtain ⟨g,hg,hp⟩ := List.any_eq_true.mp hit
      have crystal := fusionGroups_sites_crystal raw 5 (List.mem_filter.mp hg).1 (by simpa using hp)
      exact Role.noConfusion (role.symm.trans crystal)
  cases p with
  | mk z q =>
    change (if z < 4 && !(pinBroken sixFive raw).any (·.contains ⟨z,q⟩) then raw ⟨z,q⟩ else .empty) = .N
    change (pinBroken sixFive raw).any (·.contains ⟨z,q⟩) = false at intact
    rw [intact, ite_eq_left (by simp [room])]
    exact role

private theorem ordinaryBelowVacantGround (w : Skeleton sixFive) (good : A w) (q : Fin 6)
    (ground : Grid.raw .empty w ⟨0,q⟩ = .empty) (z : Nat) (fit : z < 5)
    (live : Grid.raw .empty w ⟨z,q⟩ ≠ .empty) :
    ∃ t ≤ z, Grid.raw .empty w ⟨t,q⟩ = .N := by
  let raw := Grid.raw Role.empty w
  obtain ⟨pins,_,lowerStop,_⟩ := (admissible_iff_column_rules w).mp good
  induction z using Nat.strongRecOn with
  | ind z ih =>
    have pos : 0 < z := Nat.pos_of_ne_zero (fun eq => live (eq.symm ▸ ground))
    cases role : raw ⟨z,q⟩ with
    | empty => exact (live role).elim
    | N => exact ⟨z,Nat.le_refl _,role⟩
    | P =>
      have pin : raw ⟨z-1+1,q⟩ = .P := by rwa [Nat.sub_add_cancel (by omega)]
      have foot := (supportedPins_iff _ _).mp pins (z-1) (show z-1 < 5 by omega) q pin
        (show z-1+1 < 5 by omega)
      obtain ⟨t,ht,normal⟩ := ih (z-1) (by omega) (by omega) foot
      exact ⟨t,by omega,normal⟩
    | C =>
      by_cases foot : raw ⟨z-1,q⟩ = .empty
      · obtain ⟨t,ht,normal,_⟩ := lowerStop z fit q role pos foot
        exact ⟨t,by omega,normal⟩
      · obtain ⟨t,ht,normal⟩ := ih (z-1) (by omega) (by omega) foot
        exact ⟨t,by omega,normal⟩

private theorem pinNormalSource (w : Skeleton sixFive) (good : A w) (q : Fin 6) (top : Nat)
    (pos : 0 < top) (fit : top < 5)
    (normal : Grid.raw .empty (pin spatial w) ⟨top,q⟩ = .N)
    (vacant : ∀ z < top, Grid.raw .empty (pin spatial w) ⟨z,q⟩ = .empty)
    (originRow : ∀ s, (⟨top,q⟩,s) ∈ settlement (pinInput spatial w) 5 [] → s.z = top) :
    Grid.raw .empty w ⟨top-1,q⟩ = .N ∧ ∀ z < top-1, Grid.raw .empty w ⟨z,q⟩ = .empty := by
  let input := pinInput spatial w
  have present : (⟨top,q⟩ : Site 6) ∈ occupied (Grid.raw .empty (pin spatial w)) 5 :=
    (occupied_iff _ _ _).mpr ⟨fit,by simp [normal]⟩
  obtain ⟨s,place⟩ := collapse_has_origin sixFive input 5 present
  have same : s = (⟨top,q⟩ : Site 6) := by
    cases s
    exact Site.mk.injEq _ _ _ _ |>.mpr ⟨originRow _ place,(settlement_column _ _ _ place).symm⟩
  subst s
  have value : input ⟨top,q⟩ = .N := (collapse_read_origin sixFive input 5 place fit).2.symm.trans normal
  obtain ⟨h,rfl⟩ : ∃ h, top = h+1 := ⟨top-1,by omega⟩
  have old : Grid.raw .empty w ⟨h,q⟩ = .N := by
    have step : input ⟨h+1,q⟩ = (if h < 4 && !(pinBroken sixFive (Grid.raw .empty w)).any (·.contains ⟨h,q⟩)
      then Grid.raw .empty w ⟨h,q⟩ else .empty) := rfl
    have read := step.symm.trans value
    split at read
    · exact read
    · exact Role.noConfusion read
  refine ⟨by simpa using old,?_⟩
  intro z low
  apply Classical.byContradiction
  intro live
  simp only [Nat.add_sub_cancel] at low
  have emptyGround : Grid.raw .empty w ⟨0,q⟩ = .empty := by
    apply Classical.byContradiction
    intro ne
    have occupiedGround : w 0 q ≠ .empty := ne
    have needle := (pin_ground_pin_iff_of_A w good q).mpr occupiedGround
    have blank := vacant 0 (by omega)
    exact Role.noConfusion (needle.symm.trans blank)
  obtain ⟨t,lower,earlier⟩ := ordinaryBelowVacantGround w good q emptyGround z (by omega) live
  have raised : input ⟨t+1,q⟩ = .N := pinNormalSurvives w ⟨t,q⟩ (by change t < 4; omega) earlier
  have occ : (⟨t+1,q⟩ : Site 6) ∈ occupied input 5 := (occupied_iff _ _ _).mpr ⟨by
    change t+1 < 5; omega,by simp [raised]⟩
  obtain ⟨d,placed⟩ := settlement_noncrystal_origin input 5 [] occ (by simp [raised]) (by simp)
  have earlierDest := settlement_ordered input 5 [] (d,⟨t+1,q⟩) placed
    (⟨h+1,q⟩,⟨h+1,q⟩) place rfl (by change t+1 < h+1; omega)
  have col := settlement_column input 5 [] placed
  have empty : Grid.raw .empty (pin spatial w) d = .empty := by
    cases d with
    | mk row column =>
      change column = q at col
      subst column
      exact vacant row earlierDest
  have dstFit : d.z < 5 := by change d.z < h+1 at earlierDest; omega
  exact Role.noConfusion (empty.symm.trans ((collapse_read_origin sixFive input 5 placed dstFit).2.trans raised))

/-- The raised ordinary cells under and beside the high crystal have forced
source rows. Their input columns are vacant below those rows. -/
private theorem witness6q5l_pin_source_columns (w : Skeleton sixFive) (good : A w)
    (after : AppendableDelta (pin spatial w) witness6q5l) :
    w 2 0 = .N ∧ w 0 0 = .empty ∧ w 1 0 = .empty ∧
      ∀ q : Fin 6, q = 4 ∨ q = 5 →
        w 3 q = .N ∧ ∀ z : Fin 5, z.val < 3 → w z q = .empty := by
  obtain ⟨cap,finish⟩ := witnessFinish_complete after
  let input := pinInput spatial w
  let out := Grid.raw Role.empty (pin spatial w)
  have ray (q : Fin 6) (top : Nat) (whereTop : top < 5)
      (value : out ⟨top,q⟩ = .N) (blank : ∀ z < top, out ⟨z,q⟩ = .empty)
      (pos : 0 < top) (force : ∀ s, (⟨top,q⟩,s) ∈ settlement input 5 [] → s.z = top) :
      Grid.raw .empty w ⟨top-1,q⟩ = .N ∧
        ∀ z < top-1, Grid.raw .empty w ⟨z,q⟩ = .empty :=
    pinNormalSource w good q top pos whereTop value blank force
  have crown : out ⟨4,0⟩ = .C := (pinFinishRead finish 4 0).trans rfl
  have fixedCrown : ((⟨4,0⟩ : Site 6),⟨4,0⟩) ∈ settlement input 5 [] := by
    obtain ⟨s,placed⟩ := collapse_has_origin sixFive input 5 (d := ⟨4,0⟩)
      ((occupied_iff _ _ _).mpr ⟨by decide,by change out ⟨4,0⟩ ≠ .empty; rw [crown]; decide⟩)
    have crystal := (collapse_read_origin sixFive input 5 placed (by decide)).2.symm.trans crown
    have eq := settlement_crystal_fixed input 5 [] placed crystal
    exact eq ▸ placed
  have main := ray 0 3 (by decide) ((pinFinishRead finish 3 0).trans rfl) (by
    intro z low
    have rows : z = 0 ∨ z = 1 ∨ z = 2 := by omega
    rcases rows with rfl | rfl | rfl
    · exact (pinFinishRead finish 0 0).trans rfl
    · exact (pinFinishRead finish 1 0).trans rfl
    · exact (pinFinishRead finish 2 0).trans rfl) (by decide) (by
    intro s place
    have above := settlement_nonascending input 5 [] place
    have below := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ place)).1
    have notCrown : s.z ≠ 4 := by
      intro ht
      have hq := (settlement_column input 5 [] place).symm
      have eq : s = (⟨4,0⟩ : Site 6) := by cases s; exact Site.mk.injEq _ _ _ _ |>.mpr ⟨ht,hq⟩
      subst s
      have clash := settlement_unique_destination input 5 [] fixedCrown place
      exact (show (4 : Nat) ≠ 3 by decide) (congrArg Site.z clash)
    change 3 ≤ s.z at above
    omega)
  refine ⟨main.1,main.2 0 (by decide),main.2 1 (by decide),?_⟩
  intro q side
  have last (z : Fin 5) : witness6q5l z q = if z = 4 then .N else .empty := by
    exact (show ∀ (q : Fin 6) (z : Fin 5), q = 4 ∨ q = 5 →
      witness6q5l z q = (if z = 4 then Role.N else .empty) by decide +kernel) q z side
  have outLast (z : Fin 5) : pin spatial w z q = if z = 4 then .N else .empty := by
    have other : q ≠ 3 := by rcases side with rfl | rfl <;> decide
    rw [finish,witnessFinish,ite_eq_right (fun h => other h.1),last]
  have outer := ray q 4 (by decide) ((dite_eq_left (show 4 < 5 by decide)).trans (outLast 4)) (by
    intro z low
    have fit : z < 5 := by omega
    have notTop : (⟨z,fit⟩ : Fin 5) ≠ 4 := fun eq => by
      have eq := congrArg Fin.val eq; change z = 4 at eq; omega
    exact (dite_eq_left fit).trans ((outLast ⟨z,fit⟩).trans (ite_eq_right notTop))) (by decide) (by
    intro s place
    have above := settlement_nonascending input 5 [] place
    have below := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ place)).1
    change 4 ≤ s.z at above
    omega)
  exact ⟨outer.1,fun z hz => (dite_eq_left z.isLt).symm.trans (outer.2 z.val hz)⟩

private theorem stackAppend_of_sameSpine {r w : Skeleton sixFive} (same : SameSpineV3 r)
    (chain : StackAppend r w) : w = r ∨ StackAppend (spatialF r) w := by
  induction chain with
  | refl => exact .inl rfl
  | @step y layer before feed live ih =>
    rcases ih with rfl | previous
    · rw [sameSpineV3_stack_eq_collapse_stack same layer] at live ⊢
      exact .inr (.step .refl feed live)
    · exact .inr (.step previous feed live)

/-- The zero-pin contradiction also holds in the unstable same-spine case.
A classification of stable splits supplies the two exhaustive root cases. -/
private theorem witness6q5l_no_zero_pin_of_split_classification
    (classify : ∀ r, StableSplit65 r → SixFiveStableInv r ∨ SameSpineV3 r) :
    ¬ ∃ r, StableSplit65 r ∧ TailForm r witness6q5l 0 := by
  rintro ⟨r,split,tail⟩
  rcases classify r split with inv | same
  · exact witness6q5l_no_zero_pin_of_stableInv ⟨r,split,inv,tail⟩
  cases tail with
  | zero chain =>
    rcases stackAppend_of_sameSpine same chain with eq | collapsed
    · subst r
      have rules : A witnessMiddle := by unfold A; decide +kernel
      have controls := sixFive_pin_K_of_A witnessMiddle rules
      rw [witnessSecond_pin] at controls
      exact sameSpineV3_not_stable same (controllable_stable _ controls)
    · have crystal := stackAppend_crystal_source collapsed 4 0 (by rfl)
      exact (show (4 : Nat) ≠ 0 by decide) (sameSpineV3_collapse_ground_crystals same crystal)

private def pinFixed (w : Skeleton sixFive) : Group 6 :=
  (stationaryGroups (adhesionGroups (pinInput spatial w) 5)).flatten

private theorem pinFixed_reads (w : Skeleton sixFive) {p : Site 6} (fit : p.z < 5)
    (fixed : p ∈ pinFixed w) : Grid.raw .empty (pin spatial w) p = pinInput spatial w p := by
  obtain ⟨g,hg,hp⟩ := List.mem_flatten.mp fixed
  have member : g ∈ stationaryGroups (adhesionGroups (removeBroken (pinInput spatial w) []) 5) := by
    simpa [removeBroken] using hg
  exact (collapse_read_origin sixFive _ 5 (settlement_keeps_fixed _ _ [] member hp) fit).2

private theorem pinFixed_crystal (w : Skeleton sixFive) {p : Site 6} (fit : p.z < 5)
    (crystal : Grid.raw .empty (pin spatial w) p = .C) : p ∈ pinFixed w := by
  obtain ⟨s,placed⟩ := collapse_has_origin sixFive (pinInput spatial w) 5
    ((occupied_iff (Grid.raw .empty (pin spatial w)) 5 p).mpr ⟨fit,by rw [crystal]; decide⟩)
  have read := (collapse_read_origin sixFive _ 5 placed fit).2.symm.trans crystal
  have eq := settlement_crystal_fixed _ _ _ placed read
  subst s
  exact List.mem_flatten.mpr (settlement_crystal_group_fixed _ _ placed read)

private theorem pinFixed_horizontal (w : Skeleton sixFive) (z : Nat) (fit : z < 5) (a b : Fin 6)
    (near : ringAdjacent b a = true)
    (left : pinInput spatial w ⟨z,a⟩ = .N ∨ pinInput spatial w ⟨z,a⟩ = .C)
    (right : pinInput spatial w ⟨z,b⟩ = .N) (fixed : ⟨z,a⟩ ∈ pinFixed w) : ⟨z,b⟩ ∈ pinFixed w := by
  let raw := pinInput spatial w
  obtain ⟨g,hg,ha⟩ := List.mem_flatten.mp fixed
  have gg : g ∈ adhesionGroups raw 5 := stationaryGroups_subset _ hg
  have hb : (⟨z,b⟩ : Site 6) ∈ occupied raw 5 := (occupied_iff _ _ _).mpr ⟨fit,by simp [raw,right]⟩
  have edge : connected raw ⟨z,b⟩ ⟨z,a⟩ = true := by
    rcases left with h | h <;> simp [raw,connected,right,h,near]
  exact List.mem_flatten.mpr ⟨g,hg,adhesionGroups_closed _ _ gg ha
    (.step hb edge (.seed (adhesionGroups_occupied _ _ gg ha) (by simp)))⟩

private theorem pinLiftNoncrystal (w : Skeleton sixFive) (z : Nat) (q : Fin 6) (fit : z < 4)
    (nc : Grid.raw .empty w ⟨z,q⟩ ≠ .C) : pinInput spatial w ⟨z+1,q⟩ = Grid.raw .empty w ⟨z,q⟩ := by
  let raw := Grid.raw .empty w
  let p : Site 6 := ⟨z,q⟩
  have kept : (pinBroken sixFive raw).any (·.contains p) = false := by
    cases hit : (pinBroken sixFive raw).any (·.contains p) with
    | false => rfl
    | true =>
      obtain ⟨g,hg,hp⟩ := List.any_eq_true.mp hit
      exact (nc (fusionGroups_sites_crystal raw 5 (List.mem_filter.mp hg).1 (by simpa using hp))).elim
  change (if z < 4 && !(pinBroken sixFive raw).any (·.contains p) then raw p else .empty) = raw p
  rw [kept,ite_eq_left (by simp [fit])]

private theorem pinKeepsFusedNeighbor (w : Skeleton sixFive) (a b : Site 6)
    (aFit : a.z+1 < 5) (bFit : b.z < 5) (edge : fused (Grid.raw .empty w) b a = true)
    (kept : Grid.raw .empty (pin spatial w) {a with z := a.z+1} = .C) :
    Grid.raw .empty (pin spatial w) {b with z := b.z+1} = .C := by
  let raw := Grid.raw .empty w
  let dom := (sites 6 5).filter fun p => raw p == .C
  have aC := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp edge).1).2
  have aMem : a ∈ dom := List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨a.z, List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨a.q,List.mem_finRange _,by cases a; rfl⟩⟩,aC⟩
  obtain ⟨g,hg,ha⟩ := components_cover dom (fused raw) aMem
  have hb := fusionGroups_closed_at_edge raw 5 hg ha bFit edge
  exact (pin_preserves_fusion_component w g hg a ha aFit kept b hb).2

/-- The retained crystal rows constrain the other columns of any one-pin predecessor. -/
private theorem witness6q5l_pin_source_seam (w : Skeleton sixFive) (good : A w)
    (after : AppendableDelta (pin spatial w) witness6q5l) :
    w 3 0 = .C ∧ (∀ q : Fin 6, q = 1 ∨ q = 2 → w 2 q = .C ∧ w 3 q = .empty) ∧
      w 2 3 ≠ .N ∧ w 3 3 ≠ .N ∧ (w 3 3 = .C → w 2 3 = .empty) := by
  let raw := Grid.raw .empty w
  let input := pinInput spatial w
  let out := Grid.raw .empty (pin spatial w)
  obtain ⟨cap,eq⟩ := witnessFinish_complete after
  have high : out ⟨4,0⟩ = .C := (pinFinishRead eq 4 0).trans rfl
  have inner (q : Fin 6) (h : q = 1 ∨ q = 2) : out ⟨3,q⟩ = .C ∧ out ⟨4,q⟩ = .empty := by
    rcases h with rfl | rfl
    · exact ⟨(pinFinishRead eq 3 1).trans rfl,(pinFinishRead eq 4 1).trans rfl⟩
    · exact ⟨(pinFinishRead eq 3 2).trans rfl,(pinFinishRead eq 4 2).trans rfl⟩
  have fixedHigh := pinFixed_crystal w (by decide) high
  have fixedInner (q : Fin 6) (h : q = 1 ∨ q = 2) : (⟨3,q⟩ : Site 6) ∈ pinFixed w :=
    pinFixed_crystal w (by change 3 < 5; decide) (inner q h).1
  have originalInner (q : Fin 6) (h : q = 1 ∨ q = 2) : raw ⟨2,q⟩ = .C :=
    (pin_crystal_origin w ⟨3,q⟩ (by change 3 < 5; decide) (inner q h).1).2
  have blankHigh : out ⟨4,3⟩ = .empty := by
    exact (pinFinishRead eq 4 3).trans ((show ∀ cap : Fin 4, witnessFinish cap 4 3 = .empty by decide) cap)
  have blankInner : out ⟨3,3⟩ = .empty := by
    exact (pinFinishRead eq 3 3).trans ((show ∀ cap : Fin 4, witnessFinish cap 3 3 = .empty by decide) cap)
  have q3low : raw ⟨2,3⟩ ≠ .C := by
    intro crystal
    have bond : fused raw ⟨2,3⟩ ⟨2,2⟩ = true := by
      simp [fused,connected,crystal,originalInner 2 (.inr rfl),show ringAdjacent (3 : Fin 6) 2 = true by decide]
    exact Role.noConfusion (blankInner.symm.trans (pinKeepsFusedNeighbor w ⟨2,2⟩ ⟨2,3⟩
      (by decide) (by decide) bond (inner 2 (.inr rfl)).1))
  have noLow : raw ⟨2,3⟩ ≠ .N := by
    intro role
    have raised : input ⟨3,3⟩ = .N := (pinLiftNoncrystal w 2 3 (by decide) q3low).trans role
    have anchored := pinFixed_horizontal w 3 (by decide) 2 3 (by decide)
      (.inr ((pinFixed_reads w (by decide) (fixedInner 2 (.inr rfl))).symm.trans (inner 2 (.inr rfl)).1))
      raised (fixedInner 2 (.inr rfl))
    exact Role.noConfusion (blankInner.symm.trans ((pinFixed_reads w (by decide) anchored).trans raised))
  have noHigh : raw ⟨3,3⟩ ≠ .N := by
    intro role
    have outer := (witness6q5l_pin_source_columns w good after).2.2.2
    have raised (q : Fin 6) (old : raw ⟨3,q⟩ = .N) : input ⟨4,q⟩ = .N :=
      (pinLiftNoncrystal w 3 q (by decide) (fun crystal => Role.noConfusion (old.symm.trans crystal))).trans old
    have q5 := raised 5 (outer 5 (.inr rfl)).1
    have q4 := raised 4 (outer 4 (.inl rfl)).1
    have fixed5 := pinFixed_horizontal w 4 (by decide) 0 5 (by decide)
      (.inr ((pinFixed_reads w (by decide) fixedHigh).symm.trans high)) q5 fixedHigh
    have fixed4 := pinFixed_horizontal w 4 (by decide) 5 4 (by decide) (.inl q5) q4 fixed5
    have fixed3 := pinFixed_horizontal w 4 (by decide) 4 3 (by decide) (.inl q4) (raised 3 role) fixed4
    exact Role.noConfusion (blankHigh.symm.trans ((pinFixed_reads w (by decide) fixed3).trans (raised 3 role)))
  refine ⟨(pin_crystal_origin w ⟨4,0⟩ (by decide) high).2,?_,noLow,noHigh,?_⟩
  · intro q h
    refine ⟨originalInner q h,?_⟩
    apply Classical.byContradiction
    intro live
    by_cases crystal : raw ⟨3,q⟩ = .C
    · have edge : fused raw ⟨3,q⟩ ⟨2,q⟩ = true := by simp [fused,connected,crystal,originalInner q h]
      exact Role.noConfusion ((inner q h).2.symm.trans
        (pinKeepsFusedNeighbor w ⟨2,q⟩ ⟨3,q⟩ (by change 3 < 5; decide) (by change 3 < 5; decide) edge (inner q h).1))
    · have raised : input ⟨4,q⟩ = raw ⟨3,q⟩ := pinLiftNoncrystal w 3 q (by decide) crystal
      have occ : (⟨4,q⟩ : Site 6) ∈ occupied input 5 :=
        (occupied_iff _ _ _).mpr ⟨by change 4 < 5; decide,by rw [raised]; exact live⟩
      have anchored := stationary_cell_above input 5 3 q (fixedInner q h) occ
      exact live (raised.symm.trans ((pinFixed_reads w (by change 4 < 5; decide) anchored).symm.trans (inner q h).2))
  · intro auxiliary
    cases role : raw ⟨2,3⟩ with
    | empty => exact role
    | C => exact (q3low role).elim
    | N => exact (noLow role).elim
    | P =>
      have prior := ((admissible_iff_column_rules w).mp good).2.1
      have old (z : Nat) (le : z ≤ 2) : raw ⟨z,3⟩ = .P := prior 3 (by decide) 3 auxiliary 2 (by decide) role z le
      have raised (z : Nat) (le : z ≤ 2) : input ⟨z,3⟩ = .P := by
        cases z with
        | zero =>
          change (if raw ⟨0,3⟩ != .empty then Role.P else .empty) = .P
          simp [old 0 (by decide)]
        | succ z =>
          have o := old z (by omega)
          exact (pinLiftNoncrystal w z 3 (by omega) (fun hc => Role.noConfusion (o.symm.trans hc))).trans o
      have fixed := ground_pins_fixed input 5 3 2 (by decide) raised
      have extra : pin spatial w 2 3 = .P := (pinFixed_reads w (by decide) fixed).trans (raised 2 (by decide))
      rw [eq] at extra
      exact ((show ∀ cap : Fin 4, witnessFinish cap 2 3 ≠ .P by decide) cap extra).elim

private theorem noSupportWalk (x : Skeleton sixFive) (k : K x) (blocked : Site 6 → Prop)
    (closed : ∀ a b, a ∈ occupied (Grid.raw .empty x) 5 → b ∈ occupied (Grid.raw .empty x) 5 →
      blocked a → supportWalk (Grid.raw .empty x) a b = true → blocked b)
    (noSeed : ∀ p, blocked p → supportSeed (Grid.raw .empty x) true p = false)
    (p : Site 6) (live : p ∈ occupied (Grid.raw .empty x) 5) (bad : blocked p) : False := by
  have path := controllable_walk_in x k (Grid.raw .empty x) 5 (fun _ h => ⟨h,rfl⟩) live
  clear live
  induction path with
  | seed _ h => simp [noSeed _ bad] at h
  | step ha edge rest ih => exact ih (closed _ _ ha (reaches_domain rest) bad edge)

private theorem isolatedNormal (x : Skeleton sixFive) (q : Fin 6)
    (normal : x 2 q = .N) (floor : x 1 q = .empty)
    (alone : ∀ p, ringAdjacent q p = true → x 2 p = .empty) : ¬ K x := by
  intro k
  let raw := Grid.raw .empty x
  let s : Site 6 := ⟨2,q⟩
  have occ : s ∈ occupied raw 5 :=
    (occupied_iff _ _ _).mpr ⟨show 2 < 5 by decide, by change x 2 q ≠ .empty; rw [normal]; decide⟩
  apply noSupportWalk x k (· = s) _ _ s occ rfl
  · intro a b _ hb same step
    subst a
    obtain ⟨z,p⟩ := b
    change (connected raw s ⟨z,p⟩ || lowerStep s ⟨z,p⟩) = true at step
    rcases Bool.or_eq_true_iff.mp step with bond | lower
    · have read : raw s = .N := normal
      simp [connected,read,s] at bond
      have row : z = 2 := bond.1.2.symm
      subst z
      exact (((occupied_iff _ _ _).mp hb).2 (alone p bond.2)).elim
    · have d := Bool.and_eq_true_iff.mp lower
      have col : p = q := (beq_iff_eq.mp d.1).symm
      have row : z = 1 := by have eq : 2 = z+1 := beq_iff_eq.mp d.2; omega
      subst p; subst z
      exact (((occupied_iff _ _ _).mp hb).2 floor).elim
  · rintro p rfl
    have read : raw s = .N := normal
    change ((2 == 0) || (true && raw s == .P)) = false
    rw [read]; rfl

private theorem unsupportedHigh (x : Skeleton sixFive) (q : Fin 6) (normal : x 3 q = .N)
    (gap : ∀ p, x 3 p ≠ .empty → x 3 p ≠ .P → x 2 p = .empty)
    (noPins : (∃ p, x 3 p = .C) → ∀ p, x 3 p ≠ .P) : ¬ K x := by
  intro k
  let raw := Grid.raw .empty x
  let hasC := ∃ p, x 3 p = .C
  let bad (p : Site 6) := (p.z = 3 ∨ p.z = 4 ∧ hasC) ∧ raw p ≠ .P
  have occ : (⟨3,q⟩ : Site 6) ∈ occupied raw 5 :=
    (occupied_iff _ _ _).mpr ⟨show 3 < 5 by decide, by change x 3 q ≠ .empty; rw [normal]; decide⟩
  apply noSupportWalk x k bad _ _ ⟨3,q⟩ occ ⟨.inl rfl, fun h => Role.noConfusion (normal.symm.trans h)⟩
  · intro a b ha hb ⟨rows,nonpin⟩ step
    obtain ⟨az,aq⟩ := a
    obtain ⟨bz,bq⟩ := b
    obtain ⟨bound,live⟩ := (occupied_iff _ _ _).mp hb
    change bz < 5 at bound
    change az = 3 ∨ az = 4 ∧ hasC at rows
    have start := ((occupied_iff _ _ _).mp ha).2
    have fromRow3 : az = 3 → bz = 2 → bq = aq → False := by
      intro za zb col
      subst az; subst bz; subst bq
      exact live (gap aq start nonpin)
    change (connected raw ⟨az,aq⟩ ⟨bz,bq⟩ || lowerStep ⟨az,aq⟩ ⟨bz,bq⟩) = true at step
    rcases Bool.or_eq_true_iff.mp step with bond | lower
    · simp only [connected,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at bond
      rcases bond with ⟨⟨⟨ca,cb⟩,col⟩,dz⟩ | ⟨⟨⟨⟨⟨_,_⟩,_⟩,nb⟩,same⟩,_⟩
      · rcases rows with ha | ⟨ha,has⟩
        · subst az
          have newest : bz = 4 := by
            rcases dz with up | down
            · omega
            · exfalso; exact fromRow3 rfl (by omega) col.symm
          exact ⟨.inr ⟨newest,⟨aq,ca⟩⟩,fun p => Role.noConfusion (cb.symm.trans p)⟩
        · have recent : bz = 3 := by rcases dz with up | down <;> omega
          exact ⟨.inl recent,fun p => Role.noConfusion (cb.symm.trans p)⟩
      · exact ⟨by cases same; exact rows,nb⟩
    · have d := Bool.and_eq_true_iff.mp lower
      have col : bq = aq := (beq_iff_eq.mp d.1).symm
      have level : az = bz+1 := beq_iff_eq.mp d.2
      rcases rows with ha | ⟨ha,has⟩
      · exact (fromRow3 ha (by omega) col).elim
      · have r : bz = 3 := by omega
        subst bz
        exact ⟨.inl rfl,noPins has bq⟩
  · intro p ⟨row,noPin⟩
    have hi : p.z ≠ 0 := by rcases row with r | ⟨r,_⟩ <;> omega
    change ((p.z == 0) || (true && raw p == .P)) = false
    simp [hi,noPin]

private theorem occupiedSpineRowTwo (u : Skeleton sixFive) (h : NonKSkeletonHalf65 u) (q : Fin 6)
    (kept : Side.front.keeps q = true) : u 2 q ≠ .empty := by
  have all (u : Skeleton sixFive) (h : NonKSkeletonLeft65 u) (q : Fin 6)
      (kept : Side.front.keeps q = true) : u 2 q ≠ .empty := by
    have cols : ∀ q : Fin 6, Side.front.keeps q = true → q = 0 ∨ q = 1 ∨ q = 2 := by decide
    rcases cols q kept with rfl | rfl | rfl
    · rw [h.2.2.1.2.2.1]; decide
    · rcases h.2.2.2.1.2.2.2 with r | r <;> rw [r] <;> decide
    · rcases h.2.2.2.2.2.2.2.1 with r | r <;> rw [r] <;> decide
  rcases h with left | right
  · exact all _ left q kept
  · have accepts : ∀ q : Fin 6, Side.front.keeps q = true → Side.front.keeps (mirrorCol6 q) = true := by decide
    have hit := all _ right (mirrorCol6 q) (accepts q kept)
    change mirror65 (mirror65 u) 2 q ≠ .empty at hit
    rwa [mirror65_twice] at hit

private theorem frontControls (x : Skeleton sixFive) (half : Half65 x) (rules : A x) (stable : Stable x)
    (q : Fin 6) (kept : Side.front.keeps q = true) (hole : x 2 q = .empty) : K x := by
  apply Classical.byContradiction
  intro bad
  exact occupiedSpineRowTwo x (sixFive_half_not_K_implies_skeleton x half rules stable bad) q kept hole

set_option maxHeartbeats 500000 in
private theorem maskedControls (x : Skeleton sixFive) (side : Side)
    (rules : A (stripMask x side)) (stable : Stable (stripMask x side))
    (made : SpatialMake (stripMask x side)) (q : Fin 6)
    (kept : side.keeps q = true) (hole : stripMask x side 2 q = .empty) : K (stripMask x side) := by
  let u := stripMask x side
  cases side with
  | front =>
    exact frontControls u ⟨made_nonempty made,fun z p hp =>
      ite_eq_right (show ¬ Side.front.keeps p = true from by simpa [Side.keeps] using hp)⟩ rules stable q kept hole
  | back =>
    let v := rotate u 3
    have into : ∀ p : Fin 6, Side.back.keeps p = true → Side.front.keeps (turnCol (c := sixFive) p 3) = true := by decide
    have away : ∀ p : Fin 6, 3 ≤ p.val → Side.back.keeps (unturnCol (c := sixFive) p 3) = false := by decide
    have half : Half65 v := by
      refine ⟨made_nonempty (rotateMade made 3),?_⟩
      intro z p hp
      change (if Side.back.keeps (unturnCol (c := sixFive) p 3) then x z (unturnCol p 3) else .empty) = .empty
      exact ite_eq_right (by rw [away p hp]; decide)
    have blank : v 2 (turnCol q 3) = .empty := by
      change u 2 (unturnCol (turnCol q 3) 3) = .empty
      rwa [unturn_turn]
    have vk := frontControls v half (fun p => rules (unturnCol p 3)) (stable_rotate65 u 3 stable)
      (turnCol (c := sixFive) q 3) (into q kept) blank
    have uk := controllable_rotate v (sixFive.n - 3 % sixFive.n) vk
    change K (rotate (rotate u 3) (sixFive.n - 3 % sixFive.n)) at uk
    rwa [rotate_cancel] at uk

private theorem prefixRole {r w : Skeleton sixFive} (pref : ColumnPrefix r w) (z : Fin 5) (q : Fin 6) :
    r z q = w z q ∨ r z q = .empty := by
  obtain ⟨_,_,reads,_⟩ := pref q
  rw [reads]
  split <;> simp

private theorem onePinPrefix_noSplit {r w : Skeleton sixFive} (before : AppendableDelta r w)
    (good : A w) (after : AppendableDelta (pin spatial w) witness6q5l) : ¬ StableSplit65 r := by
  obtain ⟨main,_,mainFoot,outer⟩ := witness6q5l_pin_source_columns w good after
  obtain ⟨crown,inner,noLow,noHigh,auxFoot⟩ := witness6q5l_pin_source_seam w good after
  have cols : ∀ q : Fin 6, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by decide
  have foot4 : w 2 4 = .empty := (outer 4 (.inl rfl)).2 2 (by decide)
  have foot5 : w 2 5 = .empty := (outer 5 (.inr rfl)).2 2 (by decide)
  have keepMain : r 2 0 = .N := by
    apply appendKeepsRow before 2 (by decide) 0 main
    intro q h
    rcases cols q with rfl | rfl | rfl | rfl | rfl | rfl
    · exact mainFoot
    · rw [(inner 1 (.inl rfl)).1] at h; contradiction
    · rw [(inner 2 (.inr rfl)).1] at h; contradiction
    · exact (noLow h).elim
    · rw [foot4] at h; contradiction
    · rw [foot5] at h; contradiction
  have keepOuter : r 3 4 = .N := by
    apply appendKeepsRow before 3 (by decide) 4 (outer 4 (.inl rfl)).1
    intro q h
    rcases cols q with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [crown] at h; contradiction
    · rw [(inner 1 (.inl rfl)).2] at h; contradiction
    · rw [(inner 2 (.inr rfl)).2] at h; contradiction
    · exact (noHigh h).elim
    · exact foot4
    · exact foot5
  have blank (z : Fin 5) (q : Fin 6) (empty : w z q = .empty) : r z q = .empty :=
    (prefixRole before.1 z q).elim (·.trans empty) id
  have high (keep : Fin 6 → Bool) (off : keep 0 = false) (on : keep 4 = true) :
      ¬ K (fun z q => if keep q then r z q else .empty : Skeleton sixFive) := by
    let x : Skeleton sixFive := fun z q => if keep q then r z q else .empty
    change ¬ K x
    have row3 (q : Fin 6) : x 3 q = w 3 q ∨ x 3 q = .empty := by
      change (if keep q then r 3 q else .empty) = _ ∨ (if keep q then r 3 q else .empty) = _
      cases tag : keep q
      · exact .inr rfl
      · exact prefixRole before.1 3 q
    have x0 : x 3 0 = .empty := ite_eq_right (by simp [off])
    have x1 : x 3 1 = .empty := (row3 1).elim (·.trans (inner 1 (.inl rfl)).2) id
    have x2 : x 3 2 = .empty := (row3 2).elim (·.trans (inner 2 (.inr rfl)).2) id
    have xOuter (q : Fin 6) (side : q = 4 ∨ q = 5) : x 3 q = .N ∨ x 3 q = .empty :=
      (row3 q).elim (fun v => .inl (v.trans (outer q side).1)) Or.inr
    have support (q : Fin 6) (h : w 2 q = .empty) : x 2 q = .empty := by
      change (if keep q then r 2 q else .empty) = _
      simp [blank 2 q h]
    apply unsupportedHigh x 4 (by change (if keep 4 then r 3 4 else .empty) = .N; simp [on,keepOuter])
    · intro q present noP
      rcases cols q with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (present x0).elim
      · exact (present x1).elim
      · exact (present x2).elim
      · rcases row3 3 with reads | empty
        · have c : w 3 3 = .C := by
            cases cell : w 3 3
            · exact (present (reads.trans cell)).elim
            · exact (noHigh cell).elim
            · rfl
            · exact (noP (reads.trans cell)).elim
          exact support 3 (auxFoot c)
        · exact (present empty).elim
      · exact support 4 foot4
      · exact support 5 foot5
    · rintro ⟨p,crystal⟩ q needle
      have only : p = 3 := by
        rcases cols p with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [x0] at crystal; contradiction
        · rw [x1] at crystal; contradiction
        · rw [x2] at crystal; contradiction
        · rfl
        · rcases xOuter 4 (.inl rfl) with h | h <;> rw [h] at crystal <;> contradiction
        · rcases xOuter 5 (.inr rfl) with h | h <;> rw [h] at crystal <;> contradiction
      subst p
      rcases cols q with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [x0] at needle; contradiction
      · rw [x1] at needle; contradiction
      · rw [x2] at needle; contradiction
      · rw [crystal] at needle; contradiction
      · rcases xOuter 4 (.inl rfl) with h | h <;> rw [h] at needle <;> contradiction
      · rcases xOuter 5 (.inr rfl) with h | h <;> rw [h] at needle <;> contradiction
  rintro ⟨k,sides⟩
  let halfSide : Side := if k = 2 then .front else .back
  let u := stripMask (rotate r k.val) halfSide
  let keep (q : Fin 6) := halfSide.keeps (turnCol (c := sixFive) q k.val)
  have keep4 : ∀ k : Fin 3, (if k = 2 then Side.front else .back).keeps (turnCol (c := sixFive) 4 k.val) = true := by decide
  have row (z : Fin 5) (q : Fin 6) : u z (turnCol q k.val) = if keep q then r z q else .empty := by
    change (if keep q then r z (unturnCol (turnCol q k.val) k.val) else .empty) = _
    rw [unturn_turn]
  have hole : u 2 (turnCol 4 k.val) = .empty := by rw [row]; simp [blank 2 4 foot4]
  have uk := maskedControls (rotate r k.val) halfSide (sides halfSide).1 (sides halfSide).2.1
    (sides halfSide).2.2 (turnCol (c := sixFive) 4 k.val) (keep4 k) hole
  have rotated := controllable_rotate u (6-k.val) uk
  have same : rotate u (6-k.val) = (fun z q => if keep q then r z q else .empty : Skeleton sixFive) := by
    funext z q
    have inverse : ∀ (k : Fin 3) (q : Fin 6), unturnCol (c := sixFive) q (6-k.val) = turnCol q k.val := by decide
    change u z (unturnCol q (6-k.val)) = _
    rw [inverse, row]
  rw [same] at rotated
  by_cases facing : k = 2
  · have kept : keep 0 = true := by simp [keep,halfSide,facing]; decide
    have neighbors : ∀ q : Fin 6, ringAdjacent 0 q = true → q = 1 ∨ q = 5 := by decide
    apply isolatedNormal _ 0 _ _ _ rotated
    · simpa only [kept,ite_true] using keepMain
    · simpa only [kept,ite_true] using blank 1 0 mainFoot
    · intro q adj
      rcases neighbors q adj with rfl | rfl
      · have miss : keep 1 = false := by simp [keep,halfSide,facing]; decide
        simp [miss]
      · simp [blank 2 5 foot5]
  · have off : ∀ k : Fin 3, k ≠ 2 → Side.back.keeps (turnCol (c := sixFive) 0 k.val) = false := by decide
    exact high keep (by simpa [keep,halfSide,facing] using off k facing) (keep4 k) rotated

private theorem stableMaskCut (x : Skeleton sixFive) (side : Side) (stable : Stable (stripMask x side)) :
    cut spatial (stripMask x side) side = stripMask x side := by
  have mask : stripMask (stripMask x side) side = stripMask x side := by
    funext z q
    cases h : side.keeps q <;> simp [stripMask,h]
  apply (strip_cut_eq_stable_mask _ side ?_ (mask.symm ▸ stable)).trans mask
  intro z q live
  cases h : side.keeps q
  · have blank : stripMask x side z q = .empty := ite_eq_right (by simp [h])
    exact Role.noConfusion (blank.symm.trans live)
  · rfl

private theorem stableMaskCuts (x : Skeleton sixFive) (side : Side) (stable : Stable (stripMask x side)) :
    ∀ s, Stable (cut spatial (stripMask x side) s) := by
  intro s
  by_cases same : s = side
  · subst s; rw [stableMaskCut x side stable]; exact stable
  let u := stripMask x side
  have vacant : (fun (p : Site 6) => if s.keeps p.q then Grid.raw .empty u p else .empty) = fun _ => .empty := by
    funext p
    cases keep : s.keeps p.q
    · rfl
    · have opposite : ∀ (s side : Side) (q : Fin 6), s ≠ side → s.keeps q = true → side.keeps q = false := by
        intro a b q; cases a <;> cases b <;> have := q.isLt <;> simp [Side.keeps] <;> omega
      simp [Grid.raw,u,stripMask,opposite s side p.q same keep]
  have eq : cut spatial u s = grid65 [] := by
    change collapse sixFive .empty id (fun p => if s.keeps p.q then Grid.raw .empty u p else .empty) 5
      (fusionGroups (Grid.raw .empty u) 5) = _
    rw [collapse_spatial_prepared, vacant]
    have rawEmpty : removeBroken (fun _ : Site 6 => Role.empty) (fusionGroups (Grid.raw .empty u) 5) = fun _ => .empty := by
      funext p; simp [removeBroken]
    rw [rawEmpty]
    rfl
  rw [eq]
  exact stableGrid _ (by decide +kernel)

private theorem splitClassified (r : Skeleton sixFive) (split : StableSplit65 r) :
    SixFiveStableInv r ∨ SameSpineV3 r := by
  obtain ⟨k,sides⟩ := split
  let y := rotate r k.val
  let a := stripMask y .front
  let b := stripMask y .back
  have swapEq : swap spatial a b .front = y := by
    change mergeHalves (cut spatial a .front) (cut spatial b .back) = y
    rw [stableMaskCut y .front (sides .front).2.1, stableMaskCut y .back (sides .back).2.1]
    funext z q
    have opposite : ∀ q : Fin 6, Side.front.keeps q = false → Side.back.keeps q = true := by decide
    cases tag : Side.front.keeps q
    · simp [mergeHalves,stripMask,tag,opposite q tag]
    · simp [mergeHalves,stripMask,tag]
  have result := sixFive_swap_invariant_of_stable_cuts a b (sides .front).1 (sides .back).1 .front
    (stableMaskCuts y .front (sides .front).2.1) (stableMaskCuts y .back (sides .back).2.1)
  rw [swapEq] at result
  rcases result with inv | same
  · have back := sixFiveStableInv_rotate inv (6 - k.val % 6)
    change SixFiveStableInv (rotate (rotate r k.val) (sixFive.n - k.val % sixFive.n)) at back
    rw [rotate_cancel] at back
    exact .inl back
  · have back := sameSpineV3_rotate same (6 - k.val % 6)
    change SameSpineV3 (rotate (rotate r k.val) (sixFive.n - k.val % sixFive.n)) at back
    rw [rotate_cancel] at back
    exact .inr back

/-- All stable tangential splits are excluded at zero pins. -/
theorem witness6q5l_no_zero_pin : ¬ ∃ r, StableSplit65 r ∧ TailForm r witness6q5l 0 :=
  witness6q5l_no_zero_pin_of_split_classification splitClassified

private theorem sameSpine_rowTwo (r : Skeleton sixFive) (same : SameSpineV3 r) (q : Fin 6) : r 2 q ≠ .empty := by
  obtain ⟨k,pair⟩ := same
  let y := rotate r k.val
  let a := stripMask y .front
  let b := rotate (stripMask y .back) 3
  have halves : NonKSkeletonHalf65 a ∧ NonKSkeletonHalf65 b := by
    rcases pair with ⟨l,r⟩ | ⟨l,r⟩
    · exact ⟨.inl l,.inl r⟩
    · exact ⟨.inr l,.inr r⟩
  let p := turnCol (c := sixFive) q k.val
  have original : y 2 p = r 2 q := by change r 2 (unturnCol (turnCol q k.val) k.val) = _; rw [unturn_turn]
  cases side : Side.front.keeps p
  · have fromBack : ∀ p : Fin 6, Side.front.keeps p = false →
        Side.back.keeps p = true ∧ Side.front.keeps (turnCol (c := sixFive) p 3) = true := by decide
    obtain ⟨kept,moved⟩ := fromBack p side
    have hit := occupiedSpineRowTwo b halves.2 (turnCol p 3) moved
    change (if Side.back.keeps (unturnCol (turnCol p 3) 3) then y 2 (unturnCol (turnCol p 3) 3) else .empty) ≠ .empty at hit
    rwa [unturn_turn,ite_eq_left kept,original] at hit
  · have hit := occupiedSpineRowTwo a halves.1 p side
    change (if Side.front.keeps p then y 2 p else .empty) ≠ .empty at hit
    rwa [ite_eq_left side,original] at hit

private theorem pinAppend {w : Skeleton sixFive} (good : A w) (after : StackAppend (pin spatial w) witness6q5l) :
    AppendableDelta (pin spatial w) witness6q5l :=
  (stackAppend_iff_appendable _ _ (sixFive_pin_K_of_A w good)).mp after

/-- The forced ordinary source rows prevent any single-pin tail from a stable tangential split. -/
theorem witness6q5l_no_one_pin : ¬ ∃ r, StableSplit65 r ∧ TailForm r witness6q5l 1 := by
  rintro ⟨r,split,tail⟩
  cases tail with
  | @step w k z before after =>
    cases before with
    | zero chain =>
      rcases splitClassified r split with inv | same
      · have good := (sixFive_stackAppend_preserves_stableInv inv chain).2.1
        exact onePinPrefix_noSplit ((sixFive_stackAppend_iff_appendable _ _ inv).mp chain) good (pinAppend good after) split
      · rcases stackAppend_of_sameSpine same chain with eq | collapsed
        · subst w
          have good := spatialMake_implies_A r (sameSpineV3_spatialMake same)
          have h := (witness6q5l_pin_source_columns r good (pinAppend good after)).2.2.2 4 (.inl rfl)
          exact sameSpine_rowTwo r same 4 (h.2 2 (by decide))
        · have high : Grid.raw .empty (pin spatial w) (⟨4,0⟩ : Site 6) = .C :=
            stackAppend_crystal_source after 4 0 (by rfl)
          have origin : w 3 0 = .C := (pin_crystal_origin w ⟨4,0⟩ (by decide) high).2
          exact (show (3 : Nat) ≠ 0 by decide)
            (sameSpineV3_collapse_ground_crystals same (stackAppend_crystal_source collapsed 3 0 origin))

end TMAM
