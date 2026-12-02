import TMAM.SupportedColumn
import TMAM.TailNormal

namespace TMAM

@[local simp] private theorem finFour_three : (3 : Fin 4).val = 3 := rfl

abbrev HalfFour (H : Nat) (positive : 0 < H) : Config := ⟨4, H, by decide, positive⟩

/-- The bottom-to-top profile of one quadrant. -/
def columnProfile (x : Skeleton (HalfFour H positive)) (q : Fin 4) : Fin H → Role := fun z => x z q

/-- Rule A together with the supported-column scan (condition B of 02-13). -/
def columnB (col : Fin H → Role) : Bool :=
  admissible ((List.finRange H).map col) && supportedColumn col

private def pairB (x : Skeleton (HalfFour H positive)) : Bool :=
  columnB (columnProfile x 0) && columnB (columnProfile x 1)

private def frontOnly (x : Skeleton (HalfFour H positive)) : Prop :=
  ∀ z (q : Fin 4), 2 ≤ q.val → x z q = .empty

private def sameGrid (x y : Skeleton c) : Bool :=
  (List.finRange c.H).all fun z => (List.finRange c.n).all fun q => x z q == y z q

private theorem sameGrid_iff (x y : Skeleton c) : sameGrid x y = true ↔ x = y := by
  simp [sameGrid, List.all_eq_true, beq_iff_eq, funext_iff]

private def highestCrystal (col : Fin H → Role) : Option (Fin H) :=
  (List.finRange H).reverse.find? fun z => col z == .C

def liftOrdinaryPair (x : Skeleton (HalfFour H positive)) (fromRow toRow : Nat) :
    Skeleton (HalfFour H positive) := fun z q =>
  if q.val < 2 then
    if z.val = toRow then .N else if z.val = fromRow then .empty else x z q
  else x z q

private def liftedPair (x : Skeleton (HalfFour H positive)) : Option (Skeleton (HalfFour H positive)) := do
  let h0 ← highestCrystal (columnProfile x 0)
  let h1 ← highestCrystal (columnProfile x 1)
  if h0.val = h1.val then none else
    let lower : Site 4 := if h0.val < h1.val then ⟨h0.val,0⟩ else ⟨h1.val,1⟩
    let raw := Grid.raw .empty x
    let group ← (adhesionGroups raw H).find? (·.contains lower)
    let m ← (group.map Site.z).min?
    let r ← (List.range m).reverse.find? fun z => raw ⟨z,0⟩ != .empty || raw ⟨z,1⟩ != .empty
    if r + 1 < m && raw ⟨r,0⟩ == .N && raw ⟨r,1⟩ == .N &&
        raw ⟨m-1,0⟩ == .empty && raw ⟨m-1,1⟩ == .empty then
      some (liftOrdinaryPair x r (m-1))
    else none

/-- Try the unchanged half, or the one inverse lift under the lower crystal group. -/
def pairPreimage (x : Skeleton (HalfFour H positive)) : Option (Skeleton (HalfFour H positive)) :=
  if pairB x then some x else do
    let y ← liftedPair x
    if pairB y && sameGrid (spatialF y) x then some y else none

/-- On standard halves, check stability, all column rules A, and the candidate preimage. -/
def acceptsHalfArb (x : Skeleton (HalfFour H positive)) : Bool :=
  sameGrid (spatialF x) x && ((List.finRange 4).all fun q => admissible ((List.finRange H).map (columnProfile x q))) &&
    (pairPreimage x).isSome

private theorem fourColumns (q : Fin 4) : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by
  exact (show ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 by decide +kernel) q

private theorem rotatedMake (x : Skeleton c) (k : Nat) (made : SpatialMake x) : SpatialMake (rotate x k) := by
  obtain ⟨z,q,h⟩ := made_nonempty made
  refine .unary (.rotate k) made ⟨z,turnCol q k,?_⟩
  change spatial.role (x z (unturnCol (turnCol q k) k)) ≠ .empty
  rwa [unturn_turn]

private theorem half_cut_of_front_crystals (whole x : Skeleton (HalfFour H positive))
    (kept : ∀ z q, (if Side.front.keeps q then whole z q else .empty) = x z q)
    (crystals : ∀ z q, whole z q = .C → Side.front.keeps q = true) :
    cut spatial whole .front = spatialF x := by
  let raw := Grid.raw Role.empty whole
  let mask : Raw 4 Role := fun p => if Side.front.keeps p.q then raw p else .empty
  have same : mask = Grid.raw .empty x := by
    funext p
    by_cases fit : p.z < H
    · simpa [mask,raw,Grid.raw,fit] using kept ⟨p.z,fit⟩ p.q
    · simp [mask,raw,Grid.raw,fit]
  have intact : removeBroken mask (fusionGroups raw H) = mask := by
    funext p
    unfold removeBroken
    split
    · rename_i broken
      obtain ⟨g,hg,_⟩ := List.any_eq_true.mp broken
      obtain ⟨member,hole⟩ := List.mem_filter.mp hg
      obtain ⟨s,hs,empty⟩ := List.any_eq_true.mp hole
      have hit := fusionGroups_sites_crystal raw H member hs
      have fit : s.z < H := by
        by_cases h : s.z < H
        · exact h
        · simp [raw,Grid.raw,h] at hit
      have front := crystals ⟨s.z,fit⟩ s.q (by simpa [raw,Grid.raw,fit] using hit)
      simp [mask,front,hit] at empty
    · rfl
  calc
    cut spatial whole .front = collapse (HalfFour H positive) .empty id (removeBroken mask (fusionGroups raw H)) H [] :=
      collapse_spatial_prepared (HalfFour H positive) mask H (fusionGroups raw H)
    _ = spatialF x := congrArg (fun r => collapse (HalfFour H positive) .empty id r H []) (intact.trans same)

private theorem half_make_A (x : Skeleton (HalfFour H positive)) (only : frontOnly x)
    (left : columnB (columnProfile x 0) = true) (right : columnB (columnProfile x 1) = true) : A x := by
  have blankMade : SpatialMake (withPillar positive (fun _ => .empty) (1 : Fin 4)) :=
    np_with_pillar_spatialMake _ 1 (Or.inl rfl) (by simp) (by simp)
  have blank : admissible ((List.finRange H).map (fun _ => Role.empty)) = true := by
    simpa [withPillar,withHelper] using (spatialMake_implies_A _ blankMade) (0 : Fin 4)
  intro q
  rcases fourColumns q with rfl | rfl | rfl | rfl
  · exact (Bool.and_eq_true_iff.mp left).1
  · exact (Bool.and_eq_true_iff.mp right).1
  · have eq : (fun z => x z (2 : Fin 4)) = fun _ => Role.empty := funext (fun z => only z 2 (by decide))
    rwa [eq]
  · have eq : (fun z => x z (3 : Fin 4)) = fun _ => Role.empty := funext (fun z => only z 3 (by decide))
    rwa [eq]

private theorem spatialF_nonempty_of_A (x : Skeleton c) (valid : A x)
    (live : NonemptyGrid spatial x) : NonemptyGrid spatial (spatialF x) := by
  let raw := Grid.raw .empty x
  obtain ⟨z,q,cell⟩ := live
  have fit : z.val < c.H := z.isLt
  have liveRaw : raw ⟨z.val,q⟩ ≠ .empty := by simpa [raw,Grid.raw,fit,spatial] using cell
  have least (r₀ : Nat) (fit : r₀ < c.H) (liveRaw : raw ⟨r₀,q⟩ ≠ .empty) :
      ∃ r < c.H, raw ⟨r,q⟩ ≠ .empty ∧ ∀ t < r, raw ⟨t,q⟩ = .empty := by
    induction r₀ using Nat.strongRecOn with
    | ind r ih =>
      by_cases smaller : ∃ t < r, raw ⟨t,q⟩ ≠ .empty
      · obtain ⟨t,lt,present⟩ := smaller
        exact ih t lt (by omega) present
      · exact ⟨r,fit,liveRaw,fun t lt => Classical.byContradiction (fun h => smaller ⟨t,lt,h⟩)⟩
  obtain ⟨r,bound,notEmpty,lowest⟩ := least z.val fit liveRaw
  let p : Site c.n := ⟨r,q⟩
  have occ : p ∈ occupied raw c.H := (occupied_iff _ _ _).mpr ⟨bound,notEmpty⟩
  have origin : ∃ d, (d,p) ∈ settlement raw c.H [] := by
    by_cases crystal : raw p = .C
    · have zero : r = 0 := by
        by_cases atGround : r = 0
        · exact atGround
        · have foot := ((admissible_iff_column_rules _).mp valid).2.2.1
          obtain ⟨t,lt,ordinary,_⟩ := foot r bound q crystal (by omega) (lowest (r-1) (by omega))
          exact Role.noConfusion ((lowest t lt).symm.trans ordinary)
      obtain ⟨g,group,inside⟩ := adhesionGroups_cover raw c.H occ
      have atGround : touchesGround g = true := List.any_eq_true.mpr ⟨p,inside,by simp [p,zero]⟩
      have fixed : g ∈ stationaryGroups (adhesionGroups raw c.H) := by
        refine stationaryGroups_greatest _ [g] ?_ ?_ g (by simp)
        · intro h hh; have he : h = g := by simpa using hh
          rwa [he]
        · intro h hh; have he : h = g := by simpa using hh
          exact Or.inl (he.symm ▸ atGround)
      exact ⟨p,settlement_keeps_fixed raw c.H [] (by simpa [removeBroken] using fixed) inside⟩
    · exact settlement_noncrystal_origin raw c.H [] occ crystal (by simp)
  obtain ⟨d,pair⟩ := origin
  obtain ⟨boundD,matter⟩ := (occupied_iff _ _ _).mp (spatialF_read_origin x pair).1
  exact ⟨⟨d.z,boundD⟩,d.q,by simpa [Grid.raw,boundD,spatial] using matter⟩

/-- Assemble both supported columns across a seam and cut off their ordinary pillars. -/
theorem pair_of_supportedColumns {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (half : StandardHalf x) (left : columnB (columnProfile x 0) = true)
    (right : columnB (columnProfile x 1) = true) : SpatialMake (spatialF x) := by
  let a := columnProfile x 0
  let b := columnProfile x 1
  let leftHalf := rotate (withPillar positive a 3) 1
  let rightHalf := rotate (rotate (withPillar positive b 1) 1) 1
  obtain ⟨aA,aB⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨bA,bB⟩ := Bool.and_eq_true_iff.mp right
  have leftMade : SpatialMake leftHalf := rotatedMake _ 1 (supportedColumn_spatialMake_right a aA aB)
  have rightMade : SpatialMake rightHalf := rotatedMake _ 1 (rotatedMake _ 1 (supportedColumn_spatialMake b bA bB))
  have atLeft (z : Fin H) : leftHalf z 0 = .N ∧ leftHalf z 1 = a z ∧
      leftHalf z 2 = .empty ∧ leftHalf z 3 = .empty := by
    simp [leftHalf,rotate,withPillar,withHelper]
  have atRight (z : Fin H) : rightHalf z 0 = .empty ∧ rightHalf z 1 = .empty ∧
      rightHalf z 2 = b z ∧ rightHalf z 3 = .N := by
    simp [rightHalf,rotate,withPillar,withHelper]
  have front : ∀ z q, Side.front.keeps q = false → leftHalf z q = .empty := by
    intro z q h
    rcases fourColumns q with rfl | rfl | rfl | rfl
    · exact ((show Side.front.keeps (0 : Fin 4) = true by decide).symm.trans h |> Bool.noConfusion)
    · exact ((show Side.front.keeps (1 : Fin 4) = true by decide).symm.trans h |> Bool.noConfusion)
    · exact (atLeft z).2.2.1
    · exact (atLeft z).2.2.2
  have back : ∀ z q, Side.back.keeps q = false → rightHalf z q = .empty := by
    intro z q h
    rcases fourColumns q with rfl | rfl | rfl | rfl
    · exact (atRight z).1
    · exact (atRight z).2.1
    · exact ((show Side.back.keeps (2 : Fin 4) = true by decide).symm.trans h |> Bool.noConfusion)
    · exact ((show Side.back.keeps (3 : Fin 4) = true by decide).symm.trans h |> Bool.noConfusion)
  have cutL := cut_idempotent_of_confined_K leftHalf .front (four_closure_K rfl _ leftMade) front
  have cutR := cut_idempotent_of_confined_K rightHalf .back (four_closure_K rfl _ rightMade) back
  let joined := swap spatial leftHalf rightHalf .front
  have join : joined = mergeHalves leftHalf rightHalf := by
    change mergeHalves (cut spatial leftHalf .front) (cut spatial rightHalf .back) = _
    rw [cutL,cutR]
  have joinedMade : SpatialMake joined := by
    refine .binary (.swap .front) leftMade rightMade ?_
    change NonemptyGrid spatial joined
    rw [join]
    refine ⟨⟨0,positive⟩,0,?_⟩
    simp [mergeHalves,show Side.front.keeps (0 : Fin 4) = true by decide,(atLeft _).1,spatial]
  let whole := rotate joined 3
  have roles (z : Fin H) : whole z 0 = a z ∧ whole z 1 = b z ∧ whole z 2 = .N ∧ whole z 3 = .N := by
    change (rotate joined 3) z 0 = a z ∧ (rotate joined 3) z 1 = b z ∧
      (rotate joined 3) z 2 = .N ∧ (rotate joined 3) z 3 = .N
    rw [join]
    simp [rotate,mergeHalves,Side.keeps,atLeft,atRight]
  have finish : cut spatial whole .front = spatialF x := by
    apply half_cut_of_front_crystals
    · intro z q
      rcases fourColumns q with rfl | rfl | rfl | rfl
      · rw [ite_eq_left (show Side.front.keeps (0 : Fin 4) = true by decide)]; exact (roles _).1
      · rw [ite_eq_left (show Side.front.keeps (1 : Fin 4) = true by decide)]; exact (roles _).2.1
      · rw [show Side.front.keeps (2 : Fin 4) = false by decide,ite_eq_right (by decide : ¬ false = true)]
        exact (half.2 z 2 (by change 2 ≤ 2; decide)).symm
      · rw [show Side.front.keeps (3 : Fin 4) = false by decide,ite_eq_right (by decide : ¬ false = true)]
        exact (half.2 z 3 (by change 2 ≤ 3; decide)).symm
    · intro z q hit
      rcases fourColumns q with rfl | rfl | rfl | rfl
      · exact (show Side.front.keeps (0 : Fin 4) = true by decide)
      · exact (show Side.front.keeps (1 : Fin 4) = true by decide)
      · rw [(roles _).2.2.1] at hit; contradiction
      · rw [(roles _).2.2.2] at hit; contradiction
  have outLive := spatialF_nonempty_of_A x (half_make_A x half.2 left right) half.1
  have liveCut : NonemptyGrid spatial (cut spatial whole .front) := finish.symm ▸ outLive
  have madeCut : SpatialMake (cut spatial whole .front) := .unary (.cut .front) (rotatedMake _ 3 joinedMade) liveCut
  exact finish ▸ madeCut

private theorem liftedPair_confined (x y : Skeleton (HalfFour H positive))
    (hit : liftedPair x = some y) (only : frontOnly x) : frontOnly y := by
  unfold liftedPair at hit
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,_,_,hit⟩ := hit
  split at hit
  · contradiction
  · simp only [Option.bind_eq_some_iff] at hit
    obtain ⟨_,_,_,_,_,_,hit⟩ := hit
    split at hit
    · cases Option.some.inj hit
      intro z q off
      simp [liftOrdinaryPair, Nat.not_lt.mpr off, only z q off]
    · contradiction

private theorem pairPreimage_spec (x y : Skeleton (HalfFour H positive))
    (stable : Stable x) (only : frontOnly x) (hit : pairPreimage x = some y) :
    frontOnly y ∧ pairB y = true ∧ spatialF y = x := by
  unfold pairPreimage at hit
  split at hit
  · rename_i direct
    cases Option.some.inj hit
    exact ⟨only,direct,stable⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hit
    obtain ⟨v,found,checked⟩ := hit
    split at checked
    · rename_i checkedBoth
      cases Option.some.inj checked
      have ⟨b,eq⟩ := Bool.and_eq_true_iff.mp checkedBoth
      exact ⟨liftedPair_confined x y found only,b,(sameGrid_iff _ _).mp eq⟩
    · contradiction

private theorem nonempty_before_spatialF (x : Skeleton c) (live : NonemptyGrid spatial (spatialF x)) :
    NonemptyGrid spatial x := by
  obtain ⟨z,q,cell⟩ := live
  have present : (⟨z.val,q⟩ : Site c.n) ∈ occupied (Grid.raw .empty (spatialF x)) c.H :=
    (occupied_iff _ _ _).mpr ⟨z.isLt,by simpa [Grid.raw,z.isLt,spatial] using cell⟩
  obtain ⟨s,lands⟩ := spatialF_has_origin x present
  obtain ⟨fit,alive⟩ := (occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ lands)
  exact ⟨⟨s.z,fit⟩,s.q,by simpa [Grid.raw,fit,spatial] using alive⟩

/-- The Boolean test reflects stability, rule A, and existence of a candidate. -/
theorem acceptsHalfArb_iff {positive : 0 < H} (x : Skeleton (HalfFour H positive)) :
    acceptsHalfArb x = true ↔ Stable x ∧ A x ∧ (pairPreimage x).isSome = true := by
  simp [acceptsHalfArb,sameGrid_iff,Stable,A,List.all_eq_true,Bool.and_eq_true,and_assoc]
  intros; rfl

/-- A returned candidate for a stable standard half has both columns in B and settles to the target. -/
theorem pairPreimage_sound {positive : 0 < H} (x y : Skeleton (HalfFour H positive))
    (half : StandardHalf x) (stable : Stable x) (hit : pairPreimage x = some y) :
    StandardHalf y ∧ columnB (columnProfile y 0) = true ∧
      columnB (columnProfile y 1) = true ∧ spatialF y = x := by
  obtain ⟨confined,both,settles⟩ := pairPreimage_spec x y stable half.2 hit
  have live : NonemptyGrid spatial y := nonempty_before_spatialF y (settles.symm ▸ half.1)
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp both
  exact ⟨⟨live,confined⟩,left,right,settles⟩

/-- Every accepted standard half has a legal manufacturing tree. -/
theorem four_half_arb_sound {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (half : StandardHalf x) (accepts : acceptsHalfArb x = true) : SpatialMake x := by
  obtain ⟨stable,_,existsPreimage⟩ := (acceptsHalfArb_iff x).mp accepts
  cases hit : pairPreimage x with
  | none => simp [hit] at existsPreimage
  | some y =>
    obtain ⟨input,left,right,settles⟩ := pairPreimage_sound x y half stable hit
    exact settles ▸ pair_of_supportedColumns y input left right

/-- The class C_B: a single settling of a standard-half B input. The settling operator
already deletes the crystals of moving groups, so no crystal-survival hypothesis is imposed. -/
def HalfCB (x : Skeleton (HalfFour H positive)) : Prop :=
  ∃ y, StandardHalf y ∧ columnB (columnProfile y 0) = true ∧
    columnB (columnProfile y 1) = true ∧ spatialF y = x

theorem acceptsHalfArb_implies_halfCB {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (half : StandardHalf x) (accepts : acceptsHalfArb x = true) : HalfCB x := by
  obtain ⟨stable,_,existsPreimage⟩ := (acceptsHalfArb_iff x).mp accepts
  cases hit : pairPreimage x with
  | none => simp [hit] at existsPreimage
  | some y => exact ⟨y,pairPreimage_sound x y half stable hit⟩

theorem halfCB_spatialMake {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (preimage : HalfCB x) : SpatialMake x := by
  obtain ⟨y,half,left,right,settles⟩ := preimage
  exact settles ▸ pair_of_supportedColumns y half left right

theorem halfCB_standardHalf {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (preimage : HalfCB x) : StandardHalf x := by
  refine ⟨made_nonempty (halfCB_spatialMake x preimage),?_⟩
  obtain ⟨y,half,_,_,settles⟩ := preimage
  subst x
  intro z q off
  by_cases alive : spatialF y z q ≠ .empty
  · let d : Site 4 := ⟨z.val,q⟩
    have dst : d ∈ occupied (Grid.raw .empty (spatialF y)) H := (occupied_iff _ _ _).mpr
      ⟨z.isLt,by simpa [d,Grid.raw,z.isLt] using alive⟩
    obtain ⟨s,lands⟩ := spatialF_has_origin y dst
    obtain ⟨sz,hits⟩ := (occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ lands)
    have same : q = s.q := settlement_column _ _ _ lands
    have cell : y ⟨s.z,sz⟩ s.q ≠ .empty := by simpa [Grid.raw,sz] using hits
    exact False.elim (cell (half.2 _ _ (same ▸ off)))
  · exact Classical.byContradiction alive

theorem halfCB_stable {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (preimage : HalfCB x) : Stable x :=
  controllable_stable x (four_closure_K rfl x (halfCB_spatialMake x preimage))

/-- A row in the retained half meets at most one non-pin adhesion group. -/
theorem four_front_nonpin_group_unique (raw : Raw 4 Role) (H row : Nat) {g h : Group 4}
    (hg : g ∈ adhesionGroups raw H) (hh : h ∈ adhesionGroups raw H) (a b : Fin 4)
    (fa : Side.front.keeps a = true) (fb : Side.front.keeps b = true)
    (ga : (⟨row,a⟩ : Site 4) ∈ g) (hb : (⟨row,b⟩ : Site 4) ∈ h)
    (aNotPin : raw ⟨row,a⟩ ≠ .P) (bNotPin : raw ⟨row,b⟩ ≠ .P) : g = h := by
  by_cases same : a = b
  · subst b; exact adhesionGroups_eq_of_shared raw H hg hh ga hb
  have aLive := adhesionGroups_occupied raw H hg ga
  have bLive := adhesionGroups_occupied raw H hh hb
  have aliveA := ((occupied_iff _ _ _).mp aLive).2
  have aliveB := ((occupied_iff _ _ _).mp bLive).2
  have edge := four_half_row_connected raw .front row a b same fa fb aliveA aliveB aNotPin bNotPin
  have link : ConnectedIn (occupied raw H) (connected raw) ⟨row,b⟩ ⟨row,a⟩ :=
    .step bLive (connected_symmetric raw _ _ ▸ edge) (.seed aLive (by simp))
  exact adhesionGroups_eq_of_shared raw H hg hh (adhesionGroups_closed raw H hg ga link) hb

/-- In a single settlement, a crystal is retained precisely when its original adhesion group stays fixed. -/
theorem half_preimage_crystal_retained_iff (x : Skeleton c) (z : Fin c.H) (q : Fin c.n)
    (crystal : x z q = .C) {g : Group c.n} (group : g ∈ adhesionGroups (Grid.raw .empty x) c.H)
    (inside : (⟨z.val,q⟩ : Site c.n) ∈ g) :
    spatialF x z q = .C ↔ g ∈ stationaryGroups (adhesionGroups (Grid.raw .empty x) c.H) := by
  let raw := Grid.raw Role.empty x
  let p : Site c.n := ⟨z.val,q⟩
  have atCrystal : raw p = .C := by simp [raw,p,Grid.raw,z.isLt,crystal]
  constructor
  · intro after
    have live : p ∈ occupied (Grid.raw .empty (spatialF x)) c.H := (occupied_iff _ _ _).mpr
      ⟨z.isLt,by simp [p,Grid.raw,z.isLt,after]⟩
    obtain ⟨s,lands⟩ := spatialF_has_origin x live
    have same : raw s = .C := (spatialF_read_origin x lands).2.symm.trans (by simp [p,Grid.raw,z.isLt,after])
    have eq := settlement_crystal_fixed raw c.H [] lands same
    have ⟨h,stationary,member⟩ := settlement_crystal_group_fixed raw c.H lands same
    have atP : p ∈ h := eq.symm ▸ member
    have sameGroup := adhesionGroups_eq_of_shared raw c.H group (stationaryGroups_subset _ stationary) inside atP
    exact sameGroup.symm ▸ stationary
  · intro stationary
    have lands : (p,p) ∈ settlement raw c.H [] :=
      settlement_keeps_fixed raw c.H [] (by simpa [removeBroken] using stationary) inside
    have retained := (spatialF_read_origin x lands).2.trans atCrystal
    simpa [p,Grid.raw,z.isLt] using retained

private abbrev eightHalf : Config := HalfFour 8 (by decide)

private def inverseLiftExample : Skeleton eightHalf := fun z q =>
  match z.val, q.val with
  | 0, 0 | 5, 0 | 5, 1 | 6, 1 | 7, 1 => .C
  | 1, 0 | 3, 0 | 7, 0 | 0, 1 | 1, 1 | 2, 1 | 3, 1 => .N
  | 6, 0 => .P
  | _, _ => .empty

/-- The eight-layer example from 02-13 needs the inverse lift, from row 3 to row 4. -/
theorem four_half_arb_eight_layer_inverse_lift :
    pairB inverseLiftExample = false ∧ acceptsHalfArb inverseLiftExample = true ∧
      (match pairPreimage inverseLiftExample with
      | none => false
      | some y => sameGrid y (liftOrdinaryPair inverseLiftExample 3 4)) = true := by
  decide +kernel

/-- A pin chain closes within one front-half adhesion group when the non-pin
endpoints in column `u` belong to that group. The group also has a crystal in `u`. -/
structure HalfInternalPinRing (raw : Raw 4 Role) (g : Group 4) (u : Fin 4) (lo hi : Nat) : Prop where
  front : Side.front.keeps u = true
  length : lo+1 < hi
  bottom : (⟨lo,u⟩ : Site 4) ∈ g
  top : (⟨hi,u⟩ : Site 4) ∈ g
  bottomOrdinary : raw ⟨lo,u⟩ ≠ .P
  pins : ∀ z, lo < z → z < hi → raw ⟨z,u⟩ = .P
  crystal : ∃ r, (⟨r,u⟩ : Site 4) ∈ g ∧ raw ⟨r,u⟩ = .C

private theorem rawFrontOfLive {positive : 0 < H} {x : Skeleton (HalfFour H positive)}
    (half : StandardHalf x) (p : Site 4) (live : Grid.raw .empty x p ≠ .empty) : Side.front.keeps p.q = true := by
  by_cases fit : p.z < H
  · by_cases front : p.q.val < 2
    · simpa [Side.keeps] using front
    · have empty := half.2 ⟨p.z,fit⟩ p.q (by omega)
      exact (live (by simp [Grid.raw,fit,empty])).elim
  · exact (live (by simp [Grid.raw,fit])).elim

/-- Every bond crossing a row of the internal pin chain uses the opposite kept
column. In particular, the whole needle span is bypassed by one crystal spine. -/
theorem halfInternalPinRing_spine {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (half : StandardHalf x) {g : Group 4} (group : g ∈ adhesionGroups (Grid.raw .empty x) H)
    {u : Fin 4} {lo hi : Nat} (ring : HalfInternalPinRing (Grid.raw .empty x) g u lo hi)
    (v : Fin 4) (front : Side.front.keeps v = true) (other : v ≠ u) :
    ∀ z, lo ≤ z → z < hi →
      (⟨z,v⟩ : Site 4) ∈ g ∧ (⟨z+1,v⟩ : Site 4) ∈ g ∧
        Grid.raw .empty x ⟨z,v⟩ = .C ∧ Grid.raw .empty x ⟨z+1,v⟩ = .C := by
  intro z low high
  let raw := Grid.raw Role.empty x
  obtain ⟨q,above,below,lC,uC⟩ := adhesionGroup_crosses_level raw H z group ring.bottom ring.top low high
  have qFront := rawFrontOfLive half ⟨z,q⟩ (by change raw ⟨z,q⟩ ≠ .empty; simp [lC])
  have qDifferent : q ≠ u := by
    intro same; subst q
    by_cases atBottom : z = lo
    · have pin := ring.pins (z+1) (by omega) (by have := ring.length; omega)
      exact Role.noConfusion (uC.symm.trans pin)
    · have pin := ring.pins z (by omega) high
      exact Role.noConfusion (lC.symm.trans pin)
  have unique : ∀ a b v : Fin 4, Side.front.keeps a = true → Side.front.keeps b = true →
      Side.front.keeps v = true → a ≠ v → b ≠ v → a = b := by decide +kernel
  have eq := unique q v u qFront front ring.front qDifferent other
  subst q
  exact ⟨above,below,lC,uC⟩

private def HighestCrystalRaw (raw : Raw 4 Role) (H : Nat) (u : Fin 4) (t : Nat) : Prop :=
  t < H ∧ raw ⟨t,u⟩ = .C ∧ ∀ r < H, raw ⟨r,u⟩ = .C → r ≤ t

private theorem highestCrystalRaw_exists (raw : Raw 4 Role) (H : Nat) (u : Fin 4)
    (found : ∃ r < H, raw ⟨r,u⟩ = .C) : ∃ t, HighestCrystalRaw raw H u t := by
  induction H with
  | zero => obtain ⟨_,impossible,_⟩ := found; omega
  | succ H ih =>
    by_cases here : raw ⟨H,u⟩ = .C
    · exact ⟨H,by omega,here,fun r hr _ => by omega⟩
    · obtain ⟨a,ar,ac⟩ := found
      have aNe : a ≠ H := fun h => here (h ▸ ac)
      obtain ⟨t,h,tC,max⟩ := ih ⟨a,by omega,ac⟩
      refine ⟨t,by omega,tC,fun r h c => max r ?_ c⟩
      have rNe : r ≠ H := fun e => here (e ▸ c)
      omega

/-- The pin-chain column has the lower highest crystal, and that crystal belongs to the ring group. -/
theorem halfInternalPinRing_lower_peak {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (half : StandardHalf x) (pinPrefix : Q x) {g : Group 4} (group : g ∈ adhesionGroups (Grid.raw .empty x) H)
    {u : Fin 4} {lo hi : Nat} (ring : HalfInternalPinRing (Grid.raw .empty x) g u lo hi)
    (v : Fin 4) (front : Side.front.keeps v = true) (other : v ≠ u) :
    let raw := Grid.raw .empty x
    ∃ t s, HighestCrystalRaw raw H u t ∧ HighestCrystalRaw raw H v s ∧ t < s ∧ (⟨t,u⟩ : Site 4) ∈ g := by
  let raw := Grid.raw Role.empty x
  obtain ⟨r,inG,rC⟩ := ring.crystal
  have rBound := ((occupied_iff _ _ _).mp (adhesionGroups_occupied raw H group inG)).1
  obtain ⟨t,topU⟩ := highestCrystalRaw_exists raw H u ⟨r,rBound,rC⟩
  have firstPin := ring.pins (lo+1) (by omega) ring.length
  have topBelow : t ≤ lo := by
    by_cases this : t = lo+1
    · have impossible : raw ⟨lo+1,u⟩ = .C := this ▸ topU.2.1
      exact Role.noConfusion (firstPin.symm.trans impossible)
    · by_cases high : lo+1 < t
      · exact (ring.bottomOrdinary (pinPrefix t topU.1 u topU.2.1 (lo+1) high firstPin lo (by omega))).elim
      · omega
  obtain ⟨_,across,_,atC⟩ := halfInternalPinRing_spine x half group ring v front other lo (by omega) (by have := ring.length; omega)
  have acrossBound : lo+1 < H := ((occupied_iff _ _ _).mp (adhesionGroups_occupied raw H group across)).1
  obtain ⟨s,topV⟩ := highestCrystalRaw_exists raw H v ⟨lo+1,acrossBound,atC⟩
  have more := topV.2.2 _ acrossBound atC
  have tIn : (⟨t,u⟩ : Site 4) ∈ g := by
    have below := topU.2.2 r rBound rC
    have higher : t < (⟨lo+1,v⟩ : Site 4).z := by change t < lo+1; omega
    obtain ⟨q,inRow,_,crystal,_⟩ := adhesionGroup_crosses_level raw H t group inG across below higher
    have uLive : (⟨t,u⟩ : Site 4) ∈ occupied raw H := (occupied_iff _ _ _).mpr ⟨topU.1,by simp [topU.2.1]⟩
    obtain ⟨h,hg,hh⟩ := adhesionGroups_cover raw H uLive
    have qFront := rawFrontOfLive half ⟨t,q⟩ (by change raw ⟨t,q⟩ ≠ .empty; simp [crystal])
    have same := four_front_nonpin_group_unique raw H t group hg q u qFront ring.front inRow hh
      (by simp [crystal]) (by simp [topU.2.1])
    exact same.symm ▸ hh
  exact ⟨t,s,topU,topV,by omega,tIn⟩

/-- Two internal pin-ring certificates with crystals in both kept columns belong to the same adhesion group. -/
theorem halfInternalPinRing_unique {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (half : StandardHalf x) (pinPrefix : Q x) {g h : Group 4}
    (hg : g ∈ adhesionGroups (Grid.raw .empty x) H) (hh : h ∈ adhesionGroups (Grid.raw .empty x) H)
    {u v : Fin 4} {a b d e : Nat}
    (left : HalfInternalPinRing (Grid.raw .empty x) g u a b)
    (right : HalfInternalPinRing (Grid.raw .empty x) h v d e) : g = h := by
  let raw := Grid.raw Role.empty x
  by_cases columns : u = v
  · subst v
    have other : ∀ u : Fin 4, Side.front.keeps u = true → ∃ v : Fin 4, Side.front.keeps v = true ∧ v ≠ u := by
      decide +kernel
    obtain ⟨v,hv,diff⟩ := other u left.front
    obtain ⟨t,_,topT,_,_,tIn⟩ := halfInternalPinRing_lower_peak x half pinPrefix hg left v hv diff
    obtain ⟨s,_,topS,_,_,sIn⟩ := halfInternalPinRing_lower_peak x half pinPrefix hh right v hv diff
    have same : t = s := Nat.le_antisymm (topS.2.2 t topT.1 topT.2.1) (topT.2.2 s topS.1 topS.2.1)
    exact adhesionGroups_eq_of_shared raw H hg hh tIn (same.symm ▸ sIn)
  · obtain ⟨a,b,topA,topB,ordered,_⟩ := halfInternalPinRing_lower_peak x half pinPrefix hg left v right.front (Ne.symm columns)
    obtain ⟨d,e,topD,topE,reverse,_⟩ := halfInternalPinRing_lower_peak x half pinPrefix hh right u left.front columns
    have low := topA.2.2 e topE.1 topE.2.1
    have high := topD.2.2 b topB.1 topB.2.1
    omega

/-- Crystal positions preserved in one settlement. No crystal can be created by settlement. -/
def CrystalRetaining (x : Skeleton c) : Prop :=
  ∀ z q, x z q = .C → spatialF x z q = .C

private theorem crystal_read_before (x : Skeleton c) (z : Fin c.H) (q : Fin c.n)
    (hit : spatialF x z q = .C) : x z q = .C := by
  let p : Site c.n := ⟨z.val,q⟩
  have live : p ∈ occupied (Grid.raw .empty (spatialF x)) c.H :=
    (occupied_iff _ _ _).mpr ⟨z.isLt,by simp [p,Grid.raw,z.isLt,hit]⟩
  obtain ⟨s,lands⟩ := spatialF_has_origin x live
  have crystal := (spatialF_read_origin x lands).2.symm.trans (show Grid.raw .empty (spatialF x) p = .C by simp [p,Grid.raw,z.isLt,hit])
  have eq := settlement_crystal_fixed (Grid.raw .empty x) c.H [] lands crystal
  rw [← eq] at crystal
  simpa [p,Grid.raw,z.isLt] using crystal

private theorem all_sources_retained (x : Skeleton c) (retains : CrystalRetaining x)
    {s : Site c.n} (live : s ∈ occupied (Grid.raw .empty x) c.H) :
    ∃ d, (d,s) ∈ settlement (Grid.raw .empty x) c.H [] := by
  let raw := Grid.raw .empty x
  by_cases h : raw s = .C
  · have ⟨fit,_⟩ := (occupied_iff _ _ _).mp live
    have atS : x ⟨s.z,fit⟩ s.q = .C := by simpa [raw,Grid.raw,fit] using h
    have after : Grid.raw .empty (spatialF x) s = .C := by
      simp [Grid.raw,fit,retains _ _ atS]
    have occupiedAfter : s ∈ occupied (Grid.raw .empty (spatialF x)) c.H :=
      (occupied_iff _ _ _).mpr ⟨fit,by simp [after]⟩
    obtain ⟨a,lands⟩ := spatialF_has_origin x occupiedAfter
    have old : raw a = .C := (spatialF_read_origin x lands).2.symm.trans after
    exact ⟨s,(settlement_crystal_fixed raw c.H [] lands old).symm ▸ lands⟩
  · exact settlement_noncrystal_origin raw c.H [] live h (by simp)

/-- A crystal-retaining settlement preserves exactly the occupied count below every
crystal. The matched sources and destinations cannot cross the fixed crystal. -/
theorem settlement_retains_count_below_crystal (x : Skeleton c) (retains : CrystalRetaining x)
    (u : Fin c.H) (q : Fin c.n) (crystal : x u q = .C) :
    ((List.range u.val).filter (fun r => Grid.raw .empty (spatialF x) ⟨r,q⟩ != .empty)).length =
      ((List.range u.val).filter (fun r => Grid.raw .empty x ⟨r,q⟩ != .empty)).length := by
  classical
  let raw := Grid.raw Role.empty x
  let out := Grid.raw Role.empty (spatialF x)
  let place := settlement raw c.H []
  let S (read : Raw c.n Role) := (List.range u.val).filter (fun r => read ⟨r,q⟩ != .empty)
  have mem (read : Raw c.n Role) (r : Nat) : r ∈ S read ↔ r < u.val ∧ read ⟨r,q⟩ ≠ .empty := by
    simp [S,List.mem_filter,ne_eq]
  let anchor : Site c.n := ⟨u.val,q⟩
  have anchorLive : anchor ∈ occupied raw c.H := (occupied_iff _ _ _).mpr
    ⟨u.isLt,by simp [anchor,raw,Grid.raw,u.isLt,crystal]⟩
  obtain ⟨t,anchorPair⟩ := all_sources_retained x retains anchorLive
  have anchorRole : raw anchor = .C := by simp [anchor,raw,Grid.raw,u.isLt,crystal]
  have fixed : (anchor,anchor) ∈ place := (settlement_crystal_fixed raw c.H [] anchorPair anchorRole) ▸ anchorPair
  let link (s d : Nat) : Prop := ((⟨d,q⟩ : Site c.n),(⟨s,q⟩ : Site c.n)) ∈ place
  have forward (r : Nat) (found : r ∈ S raw) : ∃ d ∈ S out, link r d := by
    obtain ⟨lo,live⟩ := (mem _ _).mp found
    have bound : r < c.H := Nat.lt_trans lo u.isLt
    have occupiedR : (⟨r,q⟩ : Site c.n) ∈ occupied raw c.H := (occupied_iff _ _ _).mpr ⟨bound,live⟩
    obtain ⟨d,lands⟩ := all_sources_retained x retains occupiedR
    have col : d.q = q := settlement_column _ _ _ lands
    have hi : d.z < u.val := settlement_ordered _ _ _ _ lands _ fixed rfl lo
    have hit : out d ≠ .empty := ((occupied_iff _ _ _).mp (spatialF_read_origin x lands).1).2
    have atQ : d = (⟨d.z,q⟩ : Site c.n) := by cases d; exact congrArg (Site.mk _) col
    exact ⟨d.z,(mem _ _).mpr ⟨hi,atQ ▸ hit⟩,atQ ▸ lands⟩
  have backward (r : Nat) (found : r ∈ S out) : ∃ s ∈ S raw, link s r := by
    obtain ⟨lo,live⟩ := (mem _ _).mp found
    have bound : r < c.H := Nat.lt_trans lo u.isLt
    have occupiedR : (⟨r,q⟩ : Site c.n) ∈ occupied out c.H := (occupied_iff _ _ _).mpr ⟨bound,live⟩
    obtain ⟨s,lands⟩ := spatialF_has_origin x occupiedR
    have col : q = s.q := settlement_column _ _ _ lands
    have hi : s.z < u.val := settlement_reflects_column_order raw c.H [] lands fixed rfl lo
    have hit := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ lands)).2
    have atQ : s = (⟨s.z,q⟩ : Site c.n) := by cases s; exact congrArg (Site.mk _) col.symm
    exact ⟨s.z,(mem _ _).mpr ⟨hi,atQ ▸ hit⟩,atQ ▸ lands⟩
  have leftUnique {s t d : Nat} (a : link s d) (b : link t d) : s = t :=
    congrArg Site.z (settlement_unique_origin raw c.H [] a b)
  have rightUnique {s d e : Nat} (a : link s d) (b : link s e) : d = e :=
    congrArg Site.z (settlement_unique_destination raw c.H [] a b)
  have boundOf (a b : List Nat) (R : Nat → Nat → Prop) (nodup : a.Nodup)
      (onto : ∀ s ∈ a, ∃ d ∈ b, R s d) (inject : ∀ s t d, R s d → R t d → s = t) :
      a.length ≤ b.length := by
    let pick (s : Nat) := if h : s ∈ a then Classical.choose (onto s h) else 0
    have reads (s : Nat) (h : s ∈ a) : pick s ∈ b ∧ R s (pick s) := by
      simpa [pick,h] using Classical.choose_spec (onto s h)
    have distinct : (a.map pick).Nodup := by
      unfold List.Nodup
      rw [List.pairwise_map]
      apply List.Pairwise.imp_of_mem _ nodup
      intro s t hs ht diff same
      exact diff (inject s t (pick t) (same ▸ (reads s hs).2) (reads t ht).2)
    have sub : a.map pick ⊆ b := by
      intro k hk
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hk
      exact (reads s hs).1
    simpa using distinct.length_le_of_subset sub
  have nodup (read : Raw c.n Role) : (S read).Nodup := List.filter_sublist.nodup List.nodup_range
  exact Nat.le_antisymm
    (boundOf _ _ (fun r s => link s r) (nodup _) backward (fun _ _ _ => rightUnique))
    (boundOf _ _ link (nodup _) forward (fun _ _ _ => leftUnique))

private theorem length_filter_partition (f : α → Bool) (rows : List α) :
    (rows.filter f).length + (rows.filter fun x => !f x).length = rows.length := by
  induction rows with
  | nil => rfl
  | cons a rest ih => cases h : f a <;> simp [h] <;> omega

theorem settlement_retains_vacancies_below_crystal (x : Skeleton c) (retains : CrystalRetaining x)
    (u : Fin c.H) (q : Fin c.n) (crystal : x u q = .C) :
    ((List.range u.val).filter (fun r => Grid.raw .empty (spatialF x) ⟨r,q⟩ == Role.empty)).length =
      ((List.range u.val).filter (fun r => Grid.raw .empty x ⟨r,q⟩ == Role.empty)).length := by
  have same := settlement_retains_count_below_crystal x retains u q crystal
  have before := length_filter_partition (fun r => Grid.raw .empty x ⟨r,q⟩ == Role.empty) (List.range u.val)
  have after := length_filter_partition (fun r => Grid.raw .empty (spatialF x) ⟨r,q⟩ == Role.empty) (List.range u.val)
  change _ + ((List.range u.val).filter (fun r => Grid.raw .empty x ⟨r,q⟩ != .empty)).length = _ at before
  change _ + ((List.range u.val).filter (fun r => Grid.raw .empty (spatialF x) ⟨r,q⟩ != .empty)).length = _ at after
  omega

/-- With no loss of occupied sites, direct pin support prevents a new ground pin
from arriving from above. Conversely every old ground pin survives. -/
theorem settlement_retains_ground_pin_iff (x : Skeleton c) (retains : CrystalRetaining x) (valid : A x) (q : Fin c.n) :
    spatialF x ⟨0,c.heightPositive⟩ q = .P ↔ x ⟨0,c.heightPositive⟩ q = .P := by
  let raw := Grid.raw Role.empty x
  let out := Grid.raw Role.empty (spatialF x)
  let p : Site c.n := ⟨0,q⟩
  have rawRead : raw p = x ⟨0,c.heightPositive⟩ q := by simp [raw,p,Grid.raw,c.heightPositive]
  have outRead : out p = spatialF x ⟨0,c.heightPositive⟩ q := by simp [out,p,Grid.raw,c.heightPositive]
  rw [← rawRead,← outRead]
  constructor
  · intro pin
    have live : p ∈ occupied out c.H := (occupied_iff _ _ _).mpr ⟨c.heightPositive,by simp [pin]⟩
    obtain ⟨s,lands⟩ := spatialF_has_origin x live
    have same : p.q = s.q := settlement_column _ _ _ lands
    have old : raw s = .P := (spatialF_read_origin x lands).2.symm.trans pin
    have below : s.z = 0 := by
      by_cases z : s.z = 0
      · exact z
      have fit := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ lands)).1
      have prev : s.z-1 < c.H := by omega
      have zEq : s.z-1+1 = s.z := by omega
      have up : (⟨s.z-1+1,s.q⟩ : Site c.n) = s := by cases s; exact congrArg (fun z => Site.mk z _) zEq
      have supports := ((admissible_iff_column_rules _).mp valid).1
      have liveBelow := (supportedPins_iff _ _).mp supports (s.z-1) prev s.q (up.symm ▸ old) (zEq.symm ▸ fit)
      have occupiedBelow : (⟨s.z-1,s.q⟩ : Site c.n) ∈ occupied raw c.H := (occupied_iff _ _ _).mpr ⟨prev,liveBelow⟩
      obtain ⟨d,falls⟩ := all_sources_retained x retains occupiedBelow
      have impossible := settlement_ordered raw c.H [] _ falls _ lands rfl (by change s.z-1 < s.z; omega)
      change d.z < 0 at impossible
      omega
    have eq : p = s := by
      cases s with
      | mk z k => exact (congrArg (fun r => Site.mk r q) below.symm).trans (congrArg (Site.mk z) same)
    exact eq.symm ▸ old
  · intro pin
    have live : p ∈ occupied raw c.H := (occupied_iff _ _ _).mpr ⟨c.heightPositive,by simp [pin]⟩
    obtain ⟨d,lands⟩ := all_sources_retained x retains live
    have same : d.q = p.q := settlement_column _ _ _ lands
    have base : d.z ≤ 0 := settlement_nonascending _ _ _ lands
    have height : d.z = 0 := by omega
    have eq : d = p := by
      cases d with
      | mk h k => exact (congrArg (fun z => Site.mk z k) height).trans (congrArg (Site.mk 0) same)
    have outPin : out d = .P := (spatialF_read_origin x lands).2.trans pin
    exact eq ▸ outPin

private theorem raw_columnProfile (x : Skeleton (HalfFour H positive)) (r : Nat) (q : Fin 4)
    (fit : r < H) : Grid.raw .empty x ⟨r,q⟩ = columnProfile x q ⟨r,fit⟩ := by simp [Grid.raw,fit,columnProfile]

/-- Under crystal retention, D has the same truth value in each column before and after settling. -/
theorem half_settlement_preserves_columnD {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (valid : A x) (retains : CrystalRetaining x) (q : Fin 4) :
    supportedColumnD (columnProfile (spatialF x) q) = supportedColumnD (columnProfile x q) := by
  let raw := Grid.raw Role.empty x
  let out := Grid.raw Role.empty (spatialF x)
  have same (r : Nat) : (out ⟨r,q⟩ == .C) = (raw ⟨r,q⟩ == .C) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    by_cases fit : r < H
    · rw [show out ⟨r,q⟩ = spatialF x ⟨r,fit⟩ q by simp [out,Grid.raw,fit],
        show raw ⟨r,q⟩ = x ⟨r,fit⟩ q by simp [raw,Grid.raw,fit]]
      exact ⟨crystal_read_before x ⟨r,fit⟩ q,retains ⟨r,fit⟩ q⟩
    · simp [raw,out,Grid.raw,fit]
  have countEq (u : Nat) (fit : u < H) (crystal : raw ⟨u,q⟩ = .C) :
      ((List.range u).filter (fun r => out ⟨r,q⟩ == Role.empty)).length =
        ((List.range u).filter (fun r => raw ⟨r,q⟩ == Role.empty)).length := by
    have cell : x ⟨u,fit⟩ q = .C := (raw_columnProfile x u q fit).symm.trans crystal
    exact settlement_retains_vacancies_below_crystal x retains ⟨u,fit⟩ q cell
  have pinSame : (out ⟨0,q⟩ == Role.P) = (raw ⟨0,q⟩ == Role.P) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    simpa [raw,out,Grid.raw,positive] using settlement_retains_ground_pin_iff x retains valid q
  change (match (List.range H).find? (fun r => out ⟨r,q⟩ == .C) with
    | none => true
    | some b => (out ⟨0,q⟩ == Role.P) || 2 ≤ ((List.range b).filter (fun r => out ⟨r,q⟩ == Role.empty)).length) =
    (match (List.range H).find? (fun r => raw ⟨r,q⟩ == .C) with
    | none => true
    | some b => (raw ⟨0,q⟩ == Role.P) || 2 ≤ ((List.range b).filter (fun r => raw ⟨r,q⟩ == Role.empty)).length)
  rw [show (fun r => out ⟨r,q⟩ == .C) = (fun r => raw ⟨r,q⟩ == .C) from funext same]
  cases h : (List.range H).find? (fun r => raw ⟨r,q⟩ == .C) with
  | none => rfl
  | some b =>
    have fit := List.mem_range.mp (List.mem_of_find?_eq_some h)
    have hit : raw ⟨b,q⟩ = .C := beq_iff_eq.mp (List.find?_some (p := fun r : Nat => raw ⟨r,q⟩ == .C) h)
    simp only [pinSame,countEq b fit hit]

/-- Both sides of a B half obey the common rules P (formalized as `A`) before and
after settlement, even when some crystals shatter. -/
theorem half_settlement_common_rules {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (half : StandardHalf x) (a : columnB (columnProfile x 0) = true)
    (b : columnB (columnProfile x 1) = true) : A x ∧ A (spatialF x) :=
  ⟨half_make_A x half.2 a b,spatialMake_implies_A _ (pair_of_supportedColumns x half a b)⟩

/-- An ordinary cell that drops either has an ordinary mate at both source and
destination, or lands on the ground or a directly occupied floor in its own column. -/
theorem half_moved_ordinary_mate_or_floor {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    {d s : Site 4} (lands : (d,s) ∈ settlement (Grid.raw .empty x) H [])
    (drops : d.z < s.z) (_ordinary : Grid.raw .empty x s = .N) :
    (∃ q : Fin 4, q ≠ s.q ∧ Grid.raw .empty x ⟨s.z,q⟩ = .N ∧
      (⟨d.z,q⟩,⟨s.z,q⟩) ∈ settlement (Grid.raw .empty x) H []) ∨
    (d.z = 0 ∨ Grid.raw .empty (spatialF x) ⟨d.z-1,d.q⟩ ≠ .empty) := by
  let raw := Grid.raw Role.empty x
  have place := lands
  change (d,s) ∈ settlement raw H [] at place
  simp only [settlement,removeBroken,List.filter_nil,List.any_nil,Bool.false_eq_true,ite_false] at place
  rcases List.mem_append.mp place with rests | falls
  · obtain ⟨p,_,equal⟩ := List.mem_map.mp rests
    cases equal; omega
  by_cases ground : d.z = 0
  · exact Or.inr (Or.inl ground)
  rcases lands_support _ _ [] falls (by omega) with impossible | ⟨g,hg,hs,allLand,u,hu,v,same,zEq,below⟩
  · simp at impossible
  obtain ⟨r,_,row⟩ := movingLayers_member _ _ _ hg
  by_cases companion : ∃ t ∈ g, t ≠ s
  · obtain ⟨t,ht,neq⟩ := companion
    have sameZ : t.z = s.z := (row _ ht).1.trans (row _ hs).1.symm
    have different : t.q ≠ s.q := by
      intro sameCol; apply neq
      cases t; cases s; simp_all
    have notPin : raw t ≠ .P := fun pin => neq (pin_connectedIn_eq raw g pin (movingLayers_path _ _ _ hg ht hs))
    have ⟨tOcc,test⟩ := List.mem_filter.mp (row _ ht).2
    have notCrystal : raw t ≠ .C := by
      intro hit
      simp [hit] at test
    have occupied := (occupied_iff _ _ _).mp tOcc |>.2
    have tN : raw t = .N := by cases h : raw t <;> simp_all
    have sourceEq : t = (⟨s.z,t.q⟩ : Site 4) := by cases t; exact congrArg (fun z => Site.mk z _) sameZ
    have tPair : (⟨d.z,t.q⟩,t) ∈ settlement raw H [] := List.mem_append_right _ (allLand t ht)
    exact Or.inl ⟨t.q,different,sourceEq ▸ tN,sourceEq ▸ tPair⟩
  have isSource : u = s := Classical.byContradiction (fun neq => companion ⟨u,hu,neq⟩)
  have col : v.q = d.q := same.symm.trans ((congrArg Site.q isSource).trans (settlement_column _ _ _ lands).symm)
  have level : v.z = d.z-1 := by omega
  have vEq : v = (⟨d.z-1,d.q⟩ : Site 4) := by
    cases v with
    | mk z q => exact (congrArg (fun r => Site.mk r q) level).trans (congrArg (Site.mk (d.z-1)) col)
  have support : v ∈ occupied (Grid.raw .empty (spatialF x)) H := by
    rcases below with stable | ⟨p,atFloor⟩
    · exact (spatialF_fixed_site x stable).1
    · exact (spatialF_read_origin x (List.mem_append_right _ atFloor)).1
  exact Or.inr (Or.inr (vEq ▸ ((occupied_iff _ _ _).mp support).2))

private theorem covered_below_crystal (x : Skeleton c) (valid : A x) (q : Fin c.n) {l u : Nat}
    (lo : l < u) (fit : u < c.H) (lower : Grid.raw .empty x ⟨l,q⟩ = .C)
    (upper : Grid.raw .empty x ⟨u,q⟩ = .C) : Grid.raw .empty x ⟨l+1,q⟩ ≠ .empty := by
  intro empty
  by_cases next : l+1 = u
  · rw [next,upper] at empty; contradiction
  · have bridge := ((admissible_iff_column_rules _).mp valid).2.2.2
    exact (bridge q l u lo fit lower upper ⟨l+1,by omega,by omega,empty⟩).1 empty

/-- In a crystal-retaining settlement, a moving singleton below a crystal supplies
an E resource: ground ordinary support, an ordinary pair, or a ground pin (D). -/
theorem half_moved_ordinary_resource {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (valid : A x) (retains : CrystalRetaining x) {d s : Site 4} (u : Fin H)
    (upper : x u d.q = .C) (under : d.z < u.val)
    (lands : (d,s) ∈ settlement (Grid.raw .empty x) H []) (drops : d.z < s.z)
    (ordinary : Grid.raw .empty x s = .N) :
    (∃ q : Fin 4, q ≠ s.q ∧ Grid.raw .empty x ⟨s.z,q⟩ = .N ∧
      (⟨d.z,q⟩,⟨s.z,q⟩) ∈ settlement (Grid.raw .empty x) H []) ∨
    d.z = 0 ∨ Grid.raw .empty (spatialF x) ⟨d.z-1,d.q⟩ = .N ∨ spatialF x ⟨0,positive⟩ d.q = .P := by
  let raw := Grid.raw Role.empty x
  let out := Grid.raw Role.empty (spatialF x)
  by_cases atGround : d.z = 0
  · exact Or.inr (Or.inl atGround)
  have pos : 0 < d.z := by omega
  rcases half_moved_ordinary_mate_or_floor x lands drops ordinary with doublet | ground | lower
  · exact Or.inl doublet
  · exact Or.inr (Or.inl ground)
  let b : Site 4 := ⟨d.z-1,d.q⟩
  have bFit : d.z-1 < H := by have := u.isLt; omega
  have uFit : u.val < H := u.isLt
  have upperRaw : raw ⟨u.val,d.q⟩ = .C := by simp [raw,Grid.raw,uFit,upper]
  change out b ≠ .empty at lower
  cases h : out b with
  | empty => exact (lower h).elim
  | N => exact Or.inr (Or.inr (Or.inl h))
  | P =>
    have qBefore := ((admissible_iff_column_rules _).mp valid).2.1
    have qAfter : Q (spatialF x) := collapse_preserves_Q _ raw H (Nat.le_refl _) qBefore
    have upperAfter : out ⟨u.val,d.q⟩ = .C := by simp [out,Grid.raw,uFit,retains _ _ upper]
    have pin := qAfter u.val uFit d.q upperAfter (d.z-1) (by omega) h 0 (by omega)
    exact Or.inr (Or.inr (Or.inr (by simpa [out,Grid.raw,positive] using pin)))
  | C =>
    have after : spatialF x ⟨d.z-1,bFit⟩ d.q = .C := by simpa [b,out,Grid.raw,bFit] using h
    have crystal := crystal_read_before x ⟨d.z-1,bFit⟩ d.q after
    have bRole : raw b = .C := by simp [b,raw,Grid.raw,bFit,crystal]
    have bLive : b ∈ occupied raw H := (occupied_iff _ _ _).mpr ⟨bFit,by simp [bRole]⟩
    obtain ⟨bDest,lowerPair⟩ := all_sources_retained x retains bLive
    have fixedPair : (b,b) ∈ settlement raw H [] := (settlement_crystal_fixed raw H [] lowerPair bRole) ▸ lowerPair
    have next : d.z-1+1 = d.z := by omega
    have between := covered_below_crystal x valid d.q (by omega) uFit bRole upperRaw
    rw [next] at between
    have fit : d.z < H := by omega
    have dLive : d ∈ occupied raw H := (occupied_iff _ _ _).mpr ⟨fit,by cases d; exact between⟩
    obtain ⟨w,falls⟩ := all_sources_retained x retains dLive
    have sameD : d.q = s.q := settlement_column _ _ _ lands
    have before := settlement_ordered raw H [] _ fixedPair _ falls rfl (by change d.z-1 < d.z; omega)
    have after := settlement_ordered raw H [] _ falls _ lands sameD drops
    change d.z-1 < w.z at before
    change w.z < d.z at after
    omega

/-- An ordinary doublet is a boundary for every group meeting a higher row:
no vertical crystal bond can cross it. -/
theorem half_group_above_ordinary_doublet {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (half : StandardHalf x) {g : Group 4} (group : g ∈ adhesionGroups (Grid.raw .empty x) H)
    (r : Nat) (left : Grid.raw .empty x ⟨r,0⟩ = .N) (right : Grid.raw .empty x ⟨r,1⟩ = .N)
    {p : Site 4} (pIn : p ∈ g) (above : r < p.z) : ∀ a ∈ g, r < a.z := by
  intro a aIn
  by_cases high : r < a.z
  · exact high
  exfalso
  let raw := Grid.raw Role.empty x
  obtain ⟨q,_,_,crystal,_⟩ := adhesionGroup_crosses_level raw H r group aIn pIn (by omega) above
  have qFront := rawFrontOfLive half ⟨r,q⟩ (by change raw ⟨r,q⟩ ≠ .empty; simp [crystal])
  have allowed : ∀ q : Fin 4, Side.front.keeps q = true → q = 0 ∨ q = 1 := by decide +kernel
  rcases allowed q qFront with rfl | rfl
  · exact Role.noConfusion (crystal.symm.trans left)
  · exact Role.noConfusion (crystal.symm.trans right)

def HalfRowLands (x : Skeleton (HalfFour H positive)) (source dest : Nat) : Prop :=
  ∀ q : Fin 4, Side.front.keeps q = true →
    (⟨dest,q⟩,⟨source,q⟩) ∈ settlement (Grid.raw .empty x) H []

/-- A cell immediately above a doublet is stationary or lands immediately above
it. Its landing blocker cannot come from between the two source rows. -/
theorem half_row_above_doublet_follows_or_fixed {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (half : StandardHalf x) {s r e : Nat} {q : Fin 4}
    (front : Side.front.keeps q = true) (lower : HalfRowLands x s r)
    (upper : (⟨e,q⟩,⟨s+1,q⟩) ∈ settlement (Grid.raw .empty x) H []) :
    e = r+1 ∨ ∃ g ∈ stationaryGroups (adhesionGroups (Grid.raw .empty x) H), (⟨s+1,q⟩ : Site 4) ∈ g := by
  let raw := Grid.raw Role.empty x
  have ordered := settlement_ordered raw H [] _ (lower q front) _ upper rfl (by simp)
  change r < e at ordered
  have place := upper
  change (⟨e,q⟩,⟨s+1,q⟩) ∈ settlement raw H [] at place
  simp only [settlement,removeBroken,List.filter_nil,List.any_nil,Bool.false_eq_true,ite_false] at place
  rcases List.mem_append.mp place with rests | falls
  · obtain ⟨p,member,eq⟩ := List.mem_map.mp rests
    have source : p = (⟨s+1,q⟩ : Site 4) := congrArg Prod.snd eq
    subst p
    exact Or.inr (List.mem_flatten.mp member)
  apply Or.inl
  rcases lands_support _ _ [] falls (show 0 < e by omega) with impossible |
    ⟨g,hg,hs,allLand,u,hu,v,same,height,below⟩
  · simp at impossible
  obtain ⟨_,_,row⟩ := movingLayers_member _ _ _ hg
  have alignment : u.z = s+1 := (row _ hu).1.trans (row _ hs).1.symm
  have uLive := (occupied_iff _ _ _).mp (List.mem_filter.mp (row u hu).2).1
  have uFront := rawFrontOfLive half u uLive.2
  have vOrigin : ∃ source, (v,source) ∈ settlement raw H [] := by
    rcases below with still | ⟨source,pair⟩
    · exact ⟨v,List.mem_append_left _ (List.mem_map.mpr ⟨v,still,rfl⟩)⟩
    · exact ⟨source,List.mem_append_right _ pair⟩
  obtain ⟨origin,originPair⟩ := vOrigin
  have upperPair : (⟨e,u.q⟩,u) ∈ settlement raw H [] := List.mem_append_right _ (allLand u hu)
  have earlier := settlement_reflects_column_order raw H [] originPair upperPair same.symm (show v.z < e by change v.z + 1 = e at height; omega)
  have lowOrigin : origin.z ≤ s := by omega
  have originCol : origin.q = u.q := (settlement_column raw H [] originPair).symm.trans same.symm
  have vLow : v.z ≤ r := by
    rcases Nat.lt_or_eq_of_le lowOrigin with lt | eq
    · exact Nat.le_of_lt (settlement_ordered raw H [] _ originPair _ (lower u.q uFront) originCol lt)
    · have siteEq : origin = (⟨s,u.q⟩ : Site 4) := by cases origin; simp_all
      rw [siteEq] at originPair
      have destEq := settlement_unique_destination raw H [] originPair (lower u.q uFront)
      exact Nat.le_of_eq (congrArg Site.z destEq)
  change v.z + 1 = e at height
  omega

/-- A stationary group immediately above a moving doublet has its bottom in
the next row and has a crystal bond from that row to the one above it. -/
theorem half_stationary_group_over_moving_doublet {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (half : StandardHalf x) {s r : Nat} (moves : r < s) (lower : HalfRowLands x s r)
    (left : Grid.raw .empty x ⟨s,0⟩ = .N) (right : Grid.raw .empty x ⟨s,1⟩ = .N)
    {g : Group 4} (fixed : g ∈ stationaryGroups (adhesionGroups (Grid.raw .empty x) H))
    {q : Fin 4} (above : (⟨s+1,q⟩ : Site 4) ∈ g) :
    (∀ a ∈ g, s+1 ≤ a.z) ∧ ∃ u : Fin 4, (⟨s+1,u⟩ : Site 4) ∈ g ∧
      Grid.raw .empty x ⟨s+1,u⟩ = .C ∧ Grid.raw .empty x ⟨s+2,u⟩ = .C := by
  let raw := Grid.raw Role.empty x
  have gMem := stationaryGroups_subset _ fixed
  have minRow (a : Site 4) (ha : a ∈ g) : s+1 ≤ a.z :=
    half_group_above_ordinary_doublet x half gMem s left right above (Nat.lt_succ_self _) a ha
  refine ⟨minRow,?_⟩
  rcases stationaryGroups_supported _ fixed with ground | ⟨other,hFixed,_,edge⟩
  · obtain ⟨a,ha,atGround⟩ := List.any_eq_true.mp ground
    have zero : a.z = 0 := by simpa using atGround
    have := minRow a ha
    omega
  unfold supports at edge
  obtain ⟨a,ha,links⟩ := List.any_eq_true.mp edge
  obtain ⟨b,hb,tests⟩ := List.any_eq_true.mp links
  have height : a.z = b.z + 1 := (show a.q = b.q ∧ a.z = b.z + 1 by simpa using tests).2
  have bLive := adhesionGroups_occupied raw H (stationaryGroups_subset _ hFixed) hb
  have bFront := rawFrontOfLive half b ((occupied_iff _ _ _).mp bLive).2
  have bNotRow : b.z ≠ s := by
    intro eq
    have remains := settlement_keeps_fixed raw H [] (by simpa [removeBroken] using hFixed) hb
    have bEq : b = (⟨s,b.q⟩ : Site 4) := by cases b; cases eq; rfl
    have same := settlement_unique_destination raw H [] remains (bEq.symm ▸ lower b.q bFront)
    have eqHeight : b.z = r := congrArg Site.z same
    omega
  have crosses : s+1 < a.z := by have := minRow a ha; omega
  obtain ⟨u,atBottom,_,crystal,upper⟩ := adhesionGroup_crosses_level raw H (s+1) gMem above ha (Nat.le_refl _) crosses
  exact ⟨u,atBottom,crystal,upper⟩

private theorem stationary_pin_predecessor (raw : Raw 4 Role) (H : Nat) (p : Site 4)
    (fixed : p ∈ (stationaryGroups (adhesionGroups raw H)).flatten)
    (pin : raw p = .P) (pos : 0 < p.z) :
    ({p with z := p.z-1} : Site 4) ∈ (stationaryGroups (adhesionGroups raw H)).flatten := by
  obtain ⟨g,hg,hp⟩ := List.mem_flatten.mp fixed
  have sole (a : Site 4) (ha : a ∈ g) : p = a :=
    pin_connectedIn_eq raw _ pin (adhesionGroups_connectedIn raw H (stationaryGroups_subset _ hg) hp ha)
  rcases stationaryGroups_supported _ hg with ground | ⟨h,hh,_,edge⟩
  · obtain ⟨a,ha,atGround⟩ := List.any_eq_true.mp ground
    have zero : a.z = 0 := by simpa using atGround
    have := congrArg Site.z (sole a ha)
    omega
  unfold supports at edge
  obtain ⟨a,ha,links⟩ := List.any_eq_true.mp edge
  obtain ⟨b,hb,tests⟩ := List.any_eq_true.mp links
  have ⟨col,height⟩ : a.q = b.q ∧ a.z = b.z + 1 := by simpa using tests
  have eq : b = {p with z := p.z-1} := by
    rw [sole a ha]
    cases a; cases b; simp_all
  exact eq ▸ List.mem_flatten.mpr ⟨h,hh,hb⟩

private theorem half_moving_doublet_has_pin_chain {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (half : StandardHalf x) {s r : Nat} (moves : r < s) (lower : HalfRowLands x s r)
    (left : Grid.raw .empty x ⟨s,0⟩ = .N) (right : Grid.raw .empty x ⟨s,1⟩ = .N)
    {g : Group 4} (fixed : g ∈ stationaryGroups (adhesionGroups (Grid.raw .empty x) H))
    {q : Fin 4} (above : (⟨s+1,q⟩ : Site 4) ∈ g) :
    ∃ (u : Fin 4) (lo hi : Nat), Side.front.keeps u = true ∧ lo+1 < hi ∧
      (⟨lo,u⟩ : Site 4) ∈ g ∧ (⟨hi,u⟩ : Site 4) ∈ g ∧ Grid.raw .empty x ⟨lo,u⟩ ≠ .P ∧
      (∀ z, lo < z → z < hi → Grid.raw .empty x ⟨z,u⟩ = .P) := by
  let raw := Grid.raw Role.empty x
  let stationary := stationaryGroups (adhesionGroups raw H)
  have gMem := stationaryGroups_subset _ fixed
  obtain ⟨minRow,_⟩ := half_stationary_group_over_moving_doublet x half moves lower left right fixed above
  have aboveRow (b : Site 4) (hb : b ∈ stationary.flatten) (low : s ≤ b.z) : s < b.z := by
    by_cases eq : b.z = s
    · exfalso
      obtain ⟨h,hh,hb⟩ := List.mem_flatten.mp hb
      have bLive := adhesionGroups_occupied raw H (stationaryGroups_subset _ hh) hb
      have bFront := rawFrontOfLive half b ((occupied_iff _ _ _).mp bLive).2
      have remains := settlement_keeps_fixed raw H [] (by simpa [removeBroken,stationary] using hh) hb
      have bEq : b = (⟨s,b.q⟩ : Site 4) := by cases b; cases eq; rfl
      have same := settlement_unique_destination raw H [] remains (bEq.symm ▸ lower b.q bFront)
      have eqHeight : b.z = r := congrArg Site.z same
      omega
    · omega
  rcases stationaryGroups_supported _ fixed with ground | ⟨h,hh,different,edge⟩
  · obtain ⟨a,ha,atGround⟩ := List.any_eq_true.mp ground
    have zero : a.z = 0 := by simpa using atGround
    have := minRow a ha
    omega
  unfold supports at edge
  obtain ⟨a,ha,links⟩ := List.any_eq_true.mp edge
  obtain ⟨b,hb,tests⟩ := List.any_eq_true.mp links
  have ⟨aligned,height⟩ : a.q = b.q ∧ a.z = b.z + 1 := by simpa using tests
  have bLive := adhesionGroups_occupied raw H (stationaryGroups_subset _ hh) hb
  have front := rawFrontOfLive half b ((occupied_iff _ _ _).mp bLive).2
  have bFlat : b ∈ stationary.flatten := List.mem_flatten.mpr ⟨h,hh,hb⟩
  have bAbove := aboveRow b bFlat (by have := minRow a ha; omega)
  have member (z : Nat) (low : s < z) (high : z < a.z)
      (stay : (⟨z,b.q⟩ : Site 4) ∈ stationary.flatten)
      (notPin : raw ⟨z,b.q⟩ ≠ .P) : (⟨z,b.q⟩ : Site 4) ∈ g := by
    obtain ⟨v,vIn,_,cLow,_⟩ := adhesionGroup_crosses_level raw H z gMem above ha
      (show s+1 ≤ z by omega) high
    have vFront := rawFrontOfLive half ⟨z,v⟩ (by change raw ⟨z,v⟩ ≠ .empty; simp [cLow])
    obtain ⟨k,hk,inside⟩ := List.mem_flatten.mp stay
    have same := four_front_nonpin_group_unique raw H z gMem (stationaryGroups_subset _ hk)
      v b.q vFront front vIn inside (by simp [cLow]) notPin
    exact same.symm ▸ inside
  have bPin : raw b = .P := by
    by_cases isPin : raw b = .P
    · exact isPin
    have bEq : (⟨b.z,b.q⟩ : Site 4) = b := by cases b; rfl
    have inside := member b.z bAbove (by omega) (bEq.symm ▸ bFlat) (bEq.symm ▸ isPin)
    exact (different (adhesionGroups_eq_of_shared raw H gMem (stationaryGroups_subset _ hh) (bEq ▸ inside) hb)).elim
  have chain (z : Nat) (high : z < a.z) (low : s < z)
      (stay : (⟨z,b.q⟩ : Site 4) ∈ stationary.flatten) :
      ∃ lo ≤ z, (⟨lo,b.q⟩ : Site 4) ∈ g ∧ raw ⟨lo,b.q⟩ ≠ .P ∧
        ∀ t, lo < t → t ≤ z → raw ⟨t,b.q⟩ = .P := by
    induction z using Nat.strongRecOn with
    | ind z ih =>
      by_cases pin : raw ⟨z,b.q⟩ = .P
      · have prev : (⟨z-1,b.q⟩ : Site 4) ∈ stationary.flatten :=
          stationary_pin_predecessor raw H ⟨z,b.q⟩ stay pin (show 0 < z by omega)
        have prevAbove := aboveRow ⟨z-1,b.q⟩ prev (show s ≤ z-1 by omega)
        obtain ⟨lo,leLo,inG,notPin,span⟩ := ih (z-1) (by omega) (by omega) prevAbove prev
        refine ⟨lo,by omega,inG,notPin,fun t loT tz => ?_⟩
        by_cases equal : t = z
        · simpa [equal] using pin
        · exact span t loT (by omega)
      · exact ⟨z,Nat.le_refl _,member z low high stay pin,pin,fun _ h₁ h₂ => (by omega)⟩
  have eta : (⟨b.z,b.q⟩ : Site 4) = b := by cases b; rfl
  obtain ⟨lo,loLe,loIn,notPin,span⟩ := chain b.z (by omega) bAbove (eta.symm ▸ bFlat)
  have strict : lo < b.z := by
    by_cases eq : lo = b.z
    · exact False.elim (notPin (eq.symm ▸ (eta.symm ▸ bPin)))
    · omega
  have aEq : (⟨a.z,b.q⟩ : Site 4) = a := by cases a; simp_all
  exact ⟨b.q,lo,a.z,front,by omega,loIn,aEq.symm ▸ ha,notPin,fun t loT hiT => span t loT (by omega)⟩

/-- The pin chain returning to a stationary group yields the two-crystal-column
ring certificate when there are crystals in both columns of the group. -/
theorem half_moving_doublet_internal_pin_ring {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (half : StandardHalf x) {s r : Nat} (moves : r < s) (lower : HalfRowLands x s r)
    (left : Grid.raw .empty x ⟨s,0⟩ = .N) (right : Grid.raw .empty x ⟨s,1⟩ = .N)
    {g : Group 4} (fixed : g ∈ stationaryGroups (adhesionGroups (Grid.raw .empty x) H))
    {q : Fin 4} (above : (⟨s+1,q⟩ : Site 4) ∈ g)
    (both : ∀ u, Side.front.keeps u = true →
      ∃ z, (⟨z,u⟩ : Site 4) ∈ g ∧ Grid.raw .empty x ⟨z,u⟩ = .C) :
    ∃ u lo hi, HalfInternalPinRing (Grid.raw .empty x) g u lo hi := by
  obtain ⟨u,lo,hi,front,length,bot,top,notPin,pins⟩ :=
    half_moving_doublet_has_pin_chain x half moves lower left right fixed above
  exact ⟨u,lo,hi,front,length,bot,top,notPin,pins,both u front⟩

/-- If all crystals of the group above the moving doublet are in one column,
the group bottom in that column starts a run of at least three crystals. -/
theorem half_one_crystal_column_over_moving_doublet_has_triple {positive : 0 < H}
    (x : Skeleton (HalfFour H positive)) (half : StandardHalf x)
    {s r : Nat} (moves : r < s) (lower : HalfRowLands x s r)
    (left : Grid.raw .empty x ⟨s,0⟩ = .N) (right : Grid.raw .empty x ⟨s,1⟩ = .N)
    {g : Group 4} (fixed : g ∈ stationaryGroups (adhesionGroups (Grid.raw .empty x) H))
    {q : Fin 4} (above : (⟨s+1,q⟩ : Site 4) ∈ g)
    (oneCol : ∀ a ∈ g, Grid.raw .empty x a = .C → a.q = q) :
    Grid.raw .empty x ⟨s+1,q⟩ = .C ∧ Grid.raw .empty x ⟨s+2,q⟩ = .C ∧
      Grid.raw .empty x ⟨s+3,q⟩ = .C := by
  let raw := Grid.raw Role.empty x
  obtain ⟨_,lo,hi,_,length,bot,top,_,_⟩ :=
    half_moving_doublet_has_pin_chain x half moves lower left right fixed above
  obtain ⟨minimum,_⟩ := half_stationary_group_over_moving_doublet x half moves lower left right fixed above
  have loGe : s+1 ≤ lo := minimum _ bot
  have cross (z : Nat) (low : s+1 ≤ z) (high : z < hi) :
      raw ⟨z,q⟩ = .C ∧ raw ⟨z+1,q⟩ = .C := by
    obtain ⟨v,vIn,_,vC,wC⟩ := adhesionGroup_crosses_level raw H z
      (stationaryGroups_subset _ fixed) above top low high
    have same : v = q := oneCol _ vIn vC
    exact same ▸ ⟨vC,wC⟩
  have first := cross (s+1) (Nat.le_refl _) (by omega)
  have second := cross (s+2) (by omega) (by omega)
  exact ⟨first.1,first.2,second.2⟩

/-- Two moving doublets immediately under stationary two-crystal-column groups
must have the same group, the same source row, and the same destination row. -/
theorem half_moving_doublet_unique {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (half : StandardHalf x) (pinPrefix : Q x) {g h : Group 4}
    (gFixed : g ∈ stationaryGroups (adhesionGroups (Grid.raw .empty x) H))
    (hFixed : h ∈ stationaryGroups (adhesionGroups (Grid.raw .empty x) H))
    {s r t v : Nat} {a b : Fin 4} (gBottom : (⟨s+1,a⟩ : Site 4) ∈ g)
    (hBottom : (⟨t+1,b⟩ : Site 4) ∈ h)
    (gLeft : Grid.raw .empty x ⟨s,0⟩ = .N) (gRight : Grid.raw .empty x ⟨s,1⟩ = .N)
    (hLeft : Grid.raw .empty x ⟨t,0⟩ = .N) (hRight : Grid.raw .empty x ⟨t,1⟩ = .N)
    (fallsG : r < s) (fallsH : v < t) (gRow : HalfRowLands x s r) (hRow : HalfRowLands x t v)
    (gCrystals : ∀ q, Side.front.keeps q = true →
      ∃ z, (⟨z,q⟩ : Site 4) ∈ g ∧ Grid.raw .empty x ⟨z,q⟩ = .C)
    (hCrystals : ∀ q, Side.front.keeps q = true →
      ∃ z, (⟨z,q⟩ : Site 4) ∈ h ∧ Grid.raw .empty x ⟨z,q⟩ = .C) :
    g = h ∧ s = t ∧ r = v := by
  obtain ⟨_,_,_,ringG⟩ := half_moving_doublet_internal_pin_ring x half fallsG gRow gLeft gRight gFixed gBottom gCrystals
  obtain ⟨_,_,_,ringH⟩ := half_moving_doublet_internal_pin_ring x half fallsH hRow hLeft hRight hFixed hBottom hCrystals
  have same := halfInternalPinRing_unique x half pinPrefix (stationaryGroups_subset _ gFixed)
    (stationaryGroups_subset _ hFixed) ringG ringH
  obtain ⟨minG,_⟩ := half_stationary_group_over_moving_doublet x half fallsG gRow gLeft gRight gFixed gBottom
  obtain ⟨minH,_⟩ := half_stationary_group_over_moving_doublet x half fallsH hRow hLeft hRight hFixed hBottom
  have st : s = t := by
    have st := minG _ (same.symm ▸ hBottom)
    have ts := minH _ (same ▸ gBottom)
    change s+1 ≤ t+1 at st
    change t+1 ≤ s+1 at ts
    omega
  subst t
  have front : Side.front.keeps (0 : Fin 4) = true := by decide
  have rv := settlement_unique_destination (Grid.raw .empty x) H [] (gRow 0 front) (hRow 0 front)
  exact ⟨same,rfl,congrArg Site.z rv⟩

/-- If the settled B input itself has two B columns, the test needs no lift. -/
theorem halfCB_accepts_of_pairB {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (preimage : HalfCB x) (both : pairB x = true) : acceptsHalfArb x = true := by
  apply (acceptsHalfArb_iff x).mpr
  exact ⟨halfCB_stable x preimage,spatialMake_implies_A _ (halfCB_spatialMake x preimage),
    by simp [pairPreimage,both]⟩

/-- The two columns between the doublet's landing row and the group bottom
are empty after settlement. In each column an in-group crystal prevents new
arrivals from above, and the original doublet prevents arrivals from below. -/
theorem half_moving_doublet_leaves_empty_band {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (half : StandardHalf x) (pinPrefix : Q x) {s r : Nat} (moves : r < s) (lower : HalfRowLands x s r)
    (left : Grid.raw .empty x ⟨s,0⟩ = .N) (right : Grid.raw .empty x ⟨s,1⟩ = .N)
    {g : Group 4} (fixed : g ∈ stationaryGroups (adhesionGroups (Grid.raw .empty x) H))
    {q : Fin 4} (above : (⟨s+1,q⟩ : Site 4) ∈ g)
    (both : ∀ u, Side.front.keeps u = true →
      ∃ z, (⟨z,u⟩ : Site 4) ∈ g ∧ Grid.raw .empty x ⟨z,u⟩ = .C) :
    ∀ z, r < z → z ≤ s → ∀ u, Side.front.keeps u = true → Grid.raw .empty (spatialF x) ⟨z,u⟩ = .empty := by
  let raw := Grid.raw Role.empty x
  have gMem := stationaryGroups_subset _ fixed
  obtain ⟨minimum,_⟩ := half_stationary_group_over_moving_doublet x half moves lower left right fixed above
  intro z rLt zLe u front
  obtain ⟨top,topIn,topC⟩ := both u front
  have topFit : top < H := ((occupied_iff _ _ _).mp (adhesionGroups_occupied raw H gMem topIn)).1
  have sLtTop : s < top := minimum _ topIn
  by_cases empty : Grid.raw Role.empty (spatialF x) ⟨z,u⟩ = .empty
  · exact empty
  exfalso
  obtain ⟨p,pair⟩ := spatialF_has_origin x ((occupied_iff _ _ _).mpr ⟨show z < H by omega,empty⟩)
  have bounded := (occupied_iff _ _ _).mp (settlement_preserves_occupied_source raw H pair)
  have aligns : u = p.q := settlement_column raw H [] pair
  have srcLow : s < p.z := settlement_reflects_column_order raw H [] (lower u front) pair rfl rLt
  have topPair : (⟨top,u⟩,⟨top,u⟩) ∈ settlement raw H [] :=
    settlement_keeps_fixed raw H [] (by simpa [removeBroken,raw] using fixed) topIn
  have srcHigh : p.z < top := settlement_reflects_column_order raw H [] pair topPair rfl (by change z < top; omega)
  have anotherPair : (p,p) ∈ settlement raw H [] := by
    by_cases pin : raw p = .P
    · have pins : ∀ t ≤ p.z, raw ⟨t,p.q⟩ = .P :=
        pinPrefix top topFit p.q (aligns ▸ topC) p.z srcHigh (by cases p; exact pin)
      have pStay := ground_pins_fixed raw H p.q p.z bounded.1 pins
      have pEta : (⟨p.z,p.q⟩ : Site 4) = p := by cases p; rfl
      obtain ⟨k,hk,hp⟩ := List.mem_flatten.mp (pEta ▸ pStay)
      exact settlement_keeps_fixed raw H [] (by simpa [removeBroken] using hk) hp
    · obtain ⟨k,hk,hp⟩ := adhesionGroups_cover raw H (settlement_preserves_occupied_source raw H pair)
      obtain ⟨v,vIn,_,vC,_⟩ := adhesionGroup_crosses_level raw H p.z gMem above topIn
        (Nat.succ_le_iff.mpr srcLow) srcHigh
      have vFront := rawFrontOfLive half ⟨p.z,v⟩ (by change raw ⟨p.z,v⟩ ≠ .empty; simp [vC])
      have pEta : (⟨p.z,p.q⟩ : Site 4) = p := by cases p; rfl
      have eq := four_front_nonpin_group_unique raw H p.z gMem hk v p.q vFront (aligns ▸ front)
        vIn (pEta.symm ▸ hp) (by simp [vC]) (pEta.symm ▸ pin)
      exact settlement_keeps_fixed raw H [] (by simpa [removeBroken,raw] using fixed) (eq.symm ▸ hp)
  have dest := settlement_unique_destination raw H [] pair anotherPair
  have eq : z = p.z := congrArg Site.z dest
  omega

/-- If a moving ordinary cell below a crystal leaves no singleton resource,
its mate fills the other column. If the cell immediately above it fails to
follow, that upper cell belongs to a stationary group starting at that row. -/
theorem half_failed_resource_over_doublet {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (half : StandardHalf x) (valid : A x) (retains : CrystalRetaining x)
    {r s e : Nat} {q : Fin 4} (front : Side.front.keeps q = true) (u : Fin H)
    (upperCrystal : x u q = .C) (under : r < u.val)
    (lower : (⟨r,q⟩,⟨s,q⟩) ∈ settlement (Grid.raw .empty x) H []) (moves : r < s)
    (ordinary : Grid.raw .empty x ⟨s,q⟩ = .N)
    (noAnchor : ¬ (r = 0 ∨ Grid.raw .empty (spatialF x) ⟨r-1,q⟩ = .N ∨ spatialF x ⟨0,positive⟩ q = .P))
    (upper : (⟨e,q⟩,⟨s+1,q⟩) ∈ settlement (Grid.raw .empty x) H []) (separates : e ≠ r+1) :
    HalfRowLands x s r ∧ ∃ g ∈ stationaryGroups (adhesionGroups (Grid.raw .empty x) H),
      (⟨s+1,q⟩ : Site 4) ∈ g ∧ ∀ a ∈ g, s+1 ≤ a.z := by
  rcases half_moved_ordinary_resource x valid retains u upperCrystal under lower moves ordinary with
    ⟨v,different,otherN,mate⟩ | resource
  · have otherFront := rawFrontOfLive half ⟨s,v⟩ (by simp [otherN])
    have columns : ∀ a b w : Fin 4, Side.front.keeps a = true → Side.front.keeps b = true →
        Side.front.keeps w = true → a ≠ b → w = a ∨ w = b := by decide +kernel
    have lowerRow : HalfRowLands x s r := by
      intro w hw
      rcases columns q v w front otherFront hw (Ne.symm different) with rfl | rfl
      · exact lower
      · exact mate
    have doublet : ∀ w : Fin 4, Side.front.keeps w = true → Grid.raw .empty x ⟨s,w⟩ = .N := by
      intro w hw
      rcases columns q v w front otherFront hw (Ne.symm different) with rfl | rfl
      · exact ordinary
      · exact otherN
    rcases half_row_above_doublet_follows_or_fixed x half front lowerRow upper with follows | ⟨g,hg,above⟩
    · exact (separates follows).elim
    · have ⟨least,_⟩ := half_stationary_group_over_moving_doublet x half moves lowerRow
        (doublet 0 (by decide)) (doublet 1 (by decide)) hg above
      exact ⟨lowerRow,g,hg,above,least⟩
  · exact (noAnchor resource).elim

/-- When the bottom cell above the doublet is ordinary and has a higher
crystal in its own column, the stationary group itself contains crystals in
both columns. A chain in the ordinary column could not pass that higher crystal. -/
theorem half_ordinary_bottom_forces_two_crystal_columns {positive : 0 < H}
    (x : Skeleton (HalfFour H positive)) (half : StandardHalf x) (pinPrefix : Q x)
    {s r : Nat} (moves : r < s) (lower : HalfRowLands x s r)
    (left : Grid.raw .empty x ⟨s,0⟩ = .N) (right : Grid.raw .empty x ⟨s,1⟩ = .N)
    {g : Group 4} (fixed : g ∈ stationaryGroups (adhesionGroups (Grid.raw .empty x) H))
    {q : Fin 4} (above : (⟨s+1,q⟩ : Site 4) ∈ g) (ordinary : Grid.raw .empty x ⟨s+1,q⟩ = .N)
    {z : Nat} (zFit : z < H) (zHigh : s+1 < z) (zC : Grid.raw .empty x ⟨z,q⟩ = .C) :
    ∀ w, Side.front.keeps w = true →
      ∃ t, (⟨t,w⟩ : Site 4) ∈ g ∧ Grid.raw .empty x ⟨t,w⟩ = .C := by
  let raw := Grid.raw Role.empty x
  have gMem := stationaryGroups_subset _ fixed
  obtain ⟨_,v,vIn,vC,_⟩ := half_stationary_group_over_moving_doublet x half moves lower left right fixed above
  have vFront := rawFrontOfLive half ⟨s+1,v⟩ (by simp [vC])
  have qFront := rawFrontOfLive half ⟨s+1,q⟩ (by simp [ordinary])
  have different : v ≠ q := by intro same; subst v; exact Role.noConfusion (vC.symm.trans ordinary)
  have cols : ∀ a b w : Fin 4, Side.front.keeps a = true → Side.front.keeps b = true →
      Side.front.keeps w = true → a ≠ b → w = a ∨ w = b := by decide +kernel
  intro w wFront
  rcases cols v q w vFront qFront wFront different with toV | toQ
  · exact toV.symm ▸ ⟨s+1,vIn,vC⟩
  subst w
  apply Classical.byContradiction
  intro noCrystal
  obtain ⟨u,lo,hi,uFront,length,bot,top,notPin,pins⟩ :=
    half_moving_doublet_has_pin_chain x half moves lower left right fixed above
  have eq : u = q := by
    rcases cols v q u vFront qFront uFront different with toV | toQ
    · subst u
      obtain ⟨a,aIn,_,aC,_⟩ := adhesionGroup_crosses_level raw H (lo+1) gMem bot top (by simp) length
      have aFront := rawFrontOfLive half ⟨lo+1,a⟩ (by change raw ⟨lo+1,a⟩ ≠ .empty; simp [aC])
      rcases cols v q a vFront qFront aFront different with av | aq
      · subst a
        exact (Role.noConfusion (aC.symm.trans (pins (lo+1) (Nat.lt_succ_self _) length)) : False).elim
      · subst a
        exact (noCrystal ⟨lo+1,aIn,aC⟩).elim
    · exact toQ
  subst u
  have zp : z ≤ lo := by
    by_cases before : z ≤ lo
    · exact before
    by_cases same : z = lo+1
    · subst z
      exact (Role.noConfusion (zC.symm.trans (pins (lo+1) (Nat.lt_succ_self _) length)) : False).elim
    exact (notPin (pinPrefix z zFit q zC (lo+1) (by omega) (pins (lo+1) (Nat.lt_succ_self _) length) lo (by omega))).elim
  obtain ⟨a,aIn,_,aC,_⟩ := adhesionGroup_crosses_level raw H z gMem above top
    (show s+1 ≤ z by omega) (show z < hi by omega)
  have aFront := rawFrontOfLive half ⟨z,a⟩ (by change raw ⟨z,a⟩ ≠ .empty; simp [aC])
  obtain ⟨h,hMem,zIn⟩ := adhesionGroups_cover raw H (p := ⟨z,q⟩) ((occupied_iff _ _ _).mpr ⟨zFit,show Grid.raw Role.empty x ⟨z,q⟩ ≠ .empty by simp [zC]⟩)
  have same := four_front_nonpin_group_unique raw H z gMem hMem a q aFront qFront aIn zIn (by simp [aC]) (show Grid.raw Role.empty x ⟨z,q⟩ ≠ .P by simp [zC])
  exact noCrystal ⟨z,same.symm ▸ zIn,zC⟩

/-- A failed short-crystal interval, with `lo` the first row strictly above
the preceding crystal, or zero when this is the first crystal. -/
structure HalfEFailure (x : Skeleton (HalfFour H positive)) (q : Fin 4) (lo top : Nat) : Prop where
  fits : top < H
  lower : lo < top
  crystal : Grid.raw .empty x ⟨top,q⟩ = .C
  foot : Grid.raw .empty x ⟨top-1,q⟩ = .empty
  short : ¬ (Grid.raw .empty x ⟨top+1,q⟩ = .C ∧ Grid.raw .empty x ⟨top+2,q⟩ = .C)
  previous : 0 < lo → Grid.raw .empty x ⟨lo-1,q⟩ = .C
  between : ∀ z, lo ≤ z → z < top → Grid.raw .empty x ⟨z,q⟩ ≠ .C
  noGround : lo = 0 → Grid.raw .empty x ⟨0,q⟩ = .empty
  noPair : ∀ z, lo ≤ z → z+1 < top →
    ¬ (Grid.raw .empty x ⟨z,q⟩ = .N ∧ Grid.raw .empty x ⟨z+1,q⟩ = .N)
  noPin : x ⟨0,positive⟩ q ≠ .P

/-- The doublet, its stationary group, and the half-width empty band needed
for inverse lifting. Rows `r` and `s` are the destination and source. -/
structure HalfDoubletWitness (x : Skeleton (HalfFour H positive)) (r s : Nat) (g : Group 4) : Prop where
  falls : r < s
  row : HalfRowLands x s r
  ordinary : ∀ q, Side.front.keeps q = true → Grid.raw .empty x ⟨s,q⟩ = .N
  stationary : g ∈ stationaryGroups (adhesionGroups (Grid.raw .empty x) H)
  bottom : ∃ q, (⟨s+1,q⟩ : Site 4) ∈ g
  both : ∀ q, Side.front.keeps q = true →
    ∃ z, (⟨z,q⟩ : Site 4) ∈ g ∧ Grid.raw .empty x ⟨z,q⟩ = .C
  emptyBand : ∀ z, r < z → z ≤ s → ∀ q, Side.front.keeps q = true →
    Grid.raw .empty (spatialF x) ⟨z,q⟩ = .empty

private theorem raw_crystal_preserved (x : Skeleton c) (keeps : CrystalRetaining x) (p : Site c.n) :
    Grid.raw .empty (spatialF x) p = .C ↔ Grid.raw .empty x p = .C := by
  cases p with
  | mk z q =>
    by_cases fit : z < c.H
    · simpa [Grid.raw,fit] using
        (show spatialF x ⟨z,fit⟩ q = .C ↔ x ⟨z,fit⟩ q = .C from
          ⟨crystal_read_before x ⟨z,fit⟩ q, keeps ⟨z,fit⟩ q⟩)
    · simp [Grid.raw,fit]

private theorem origin_in_failed_interval {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (retains : CrystalRetaining x) {q : Fin 4} {lo top s r : Nat}
    (gap : HalfEFailure (spatialF x) q lo top) (loS : lo ≤ s) (hiS : s < top)
    (pair : (⟨r,q⟩,⟨s,q⟩) ∈ settlement (Grid.raw .empty x) H []) : lo ≤ r ∧ r < top := by
  have upper : r ≤ s := settlement_nonascending _ _ _ pair
  by_cases positiveLo : 0 < lo
  · have oldC := (raw_crystal_preserved x retains ⟨lo-1,q⟩).mp (gap.previous positiveLo)
    have occ : (⟨lo-1,q⟩ : Site 4) ∈ occupied (Grid.raw .empty x) H :=
      (occupied_iff _ _ _).mpr ⟨show lo-1 < H by have := gap.fits; have := gap.lower; omega,by simp [oldC]⟩
    obtain ⟨d,prior⟩ := all_sources_retained x retains occ
    have same := settlement_crystal_fixed _ _ _ prior oldC
    subst d
    have before := settlement_ordered (Grid.raw .empty x) H [] _ prior _ pair rfl (show lo-1 < s by omega)
    change lo-1 < r at before
    omega
  · omega

private theorem failed_interval_no_singleton_anchor {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    {q : Fin 4} {lo top r : Nat} (gap : HalfEFailure (spatialF x) q lo top)
    (low : lo ≤ r) (high : r < top) (cell : Grid.raw .empty (spatialF x) ⟨r,q⟩ = .N) :
    ¬ (r = 0 ∨ Grid.raw .empty (spatialF x) ⟨r-1,q⟩ = .N ∨ spatialF x ⟨0,positive⟩ q = .P) := by
  rintro (atGround | below | pin)
  · subst r
    exact Role.noConfusion ((gap.noGround (by omega)).symm.trans cell)
  · by_cases rZero : r = 0
    · subst r
      exact Role.noConfusion ((gap.noGround (by omega)).symm.trans cell)
    by_cases inInterval : lo ≤ r-1
    · exact gap.noPair (r-1) inInterval (by omega) ⟨below,by simpa [show r-1+1 = r by omega] using cell⟩
    · have rEq : r = lo := by omega
      exact Role.noConfusion ((gap.previous (by omega)).symm.trans (by simpa [rEq] using below))
  · exact gap.noPin pin

private theorem landing_row_ordinary {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    {r s : Nat} (row : HalfRowLands x s r) {q : Fin 4} (front : Side.front.keeps q = true)
    (ordinary : Grid.raw .empty x ⟨s,q⟩ = .N) : Grid.raw .empty (spatialF x) ⟨r,q⟩ = .N :=
  (spatialF_read_origin x (row q front)).2.trans ordinary

private theorem source_row_ordinary {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    {s : Nat} (q : Fin 4) (front : Side.front.keeps q = true)
    (half : StandardHalf x) {u : Fin 4} (uFront : Side.front.keeps u = true)
    (ordinary : Grid.raw .empty x ⟨s,u⟩ = .N) (mate : ∃ v, v ≠ u ∧ Grid.raw .empty x ⟨s,v⟩ = .N) :
    Grid.raw .empty x ⟨s,q⟩ = .N := by
  obtain ⟨v,diff,other⟩ := mate
  have vFront := rawFrontOfLive half ⟨s,v⟩ (by simp [other])
  have only : ∀ a b w : Fin 4, Side.front.keeps a = true → Side.front.keeps b = true →
      Side.front.keeps w = true → a ≠ b → w = a ∨ w = b := by decide +kernel
  rcases only u v q uFront vFront front diff.symm with eq | eq
  · exact eq.symm ▸ ordinary
  · exact eq.symm ▸ other

/-- The two ways to lose an E resource (a direct `N` foot, or an adjacent pair
in the interval) select the same kind of stationary group and moving doublet. -/
theorem half_failed_interval_of_source_resource {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (half : StandardHalf x) (valid : A x) (retains : CrystalRetaining x)
    {q : Fin 4} (front : Side.front.keeps q = true) {lo top : Nat}
    (gap : HalfEFailure (spatialF x) q lo top)
    (resource : Grid.raw .empty x ⟨top-1,q⟩ = .N ∨
      ∃ s, lo ≤ s ∧ s+1 < top ∧ Grid.raw .empty x ⟨s,q⟩ = .N ∧ Grid.raw .empty x ⟨s+1,q⟩ = .N) :
    ∃ r s g, HalfDoubletWitness x r s g ∧ lo ≤ r ∧ s < top ∧
      (s+1 = top ∨ Grid.raw .empty (spatialF x) ⟨s+1,q⟩ = .N) := by
  let raw := Grid.raw Role.empty x
  let out := Grid.raw Role.empty (spatialF x)
  have topFit := gap.fits
  have loLt := gap.lower
  have topC : raw ⟨top,q⟩ = .C := (raw_crystal_preserved x retains _).mp gap.crystal
  have atTop : x ⟨top,topFit⟩ q = .C := by simpa [raw,Grid.raw,topFit] using topC
  have pinPrefix := ((admissible_iff_column_rules _).mp valid).2.1
  have origin (s : Nat) (fit : s < H) (live : raw ⟨s,q⟩ ≠ .empty) :
      ∃ r, (⟨r,q⟩,⟨s,q⟩) ∈ settlement raw H [] := by
    obtain ⟨d,lands⟩ := all_sources_retained x retains ((occupied_iff _ _ ⟨s,q⟩).mpr ⟨fit,live⟩)
    have align := settlement_column raw H [] lands
    cases d with
    | mk r w =>
      change w = q at align
      subst w
      exact ⟨r,lands⟩
  have build {s r : Nat} (sourceLo : lo ≤ s) (sourceHi : s < top) (ordinary : raw ⟨s,q⟩ = .N)
      (lower : (⟨r,q⟩,⟨s,q⟩) ∈ settlement raw H []) (moves : r < s)
      {e : Nat} (upper : (⟨e,q⟩,⟨s+1,q⟩) ∈ settlement raw H []) (separates : e ≠ r+1)
      (upperRole : s+1 = top ∨ raw ⟨s+1,q⟩ = .N)
      (cover : ∀ g ∈ stationaryGroups (adhesionGroups raw H), (⟨s+1,q⟩ : Site 4) ∈ g →
        HalfRowLands x s r → (∀ w, Side.front.keeps w = true → raw ⟨s,w⟩ = .N) →
        ∀ w, Side.front.keeps w = true → ∃ z, (⟨z,w⟩ : Site 4) ∈ g ∧ raw ⟨z,w⟩ = .C) :
      ∃ r s g, HalfDoubletWitness x r s g ∧ lo ≤ r ∧ s < top ∧
      (s+1 = top ∨ Grid.raw .empty (spatialF x) ⟨s+1,q⟩ = .N) := by
    have ⟨rLo,rHi⟩ := origin_in_failed_interval x retains gap sourceLo sourceHi lower
    have outN : out ⟨r,q⟩ = .N := (spatialF_read_origin x lower).2.trans ordinary
    have noAnchor := failed_interval_no_singleton_anchor x gap rLo rHi outN
    obtain ⟨row,g,fixed,bottom,_⟩ := half_failed_resource_over_doublet x half valid retains front
      ⟨top,topFit⟩ atTop rHi lower moves ordinary noAnchor upper separates
    have allN : ∀ w, Side.front.keeps w = true → raw ⟨s,w⟩ = .N := by
      rcases half_moved_ordinary_resource x valid retains ⟨top,topFit⟩ atTop rHi lower moves ordinary with
        ⟨v,diff,otherN,_⟩ | anchor
      · exact fun w fw => source_row_ordinary x w fw half front ordinary ⟨v,diff,otherN⟩
      · exact (noAnchor anchor).elim
    have both := cover g fixed bottom row allN
    have gapBand := half_moving_doublet_leaves_empty_band x half pinPrefix moves row
      (allN 0 (show Side.front.keeps (0 : Fin 4) = true by decide))
      (allN 1 (show Side.front.keeps (1 : Fin 4) = true by decide)) fixed bottom both
    refine ⟨r,s,g,⟨moves,row,allN,fixed,⟨q,bottom⟩,both,gapBand⟩,rLo,sourceHi,?_⟩
    exact upperRole.imp_right fun n => (spatialF_read_origin x
      (settlement_keeps_fixed raw H [] (by simpa [removeBroken,raw] using fixed) bottom)).2.trans n
  rcases resource with foot | ⟨s,sLo,high,lowerN,upperN⟩
  · let s := top-1
    have sLo : lo ≤ s := by dsimp [s]; omega
    have sHi : s < top := by dsimp [s]; omega
    have sNext : s+1 = top := by dsimp [s]; omega
    obtain ⟨r,lands⟩ := origin s (by omega) (by change Grid.raw Role.empty x ⟨top-1,q⟩ ≠ .empty; simp [foot])
    have rLe : r ≤ s := settlement_nonascending _ _ _ lands
    have rLt : r < s := by
      by_cases eq : r = s
      · subst r
        exact (Role.noConfusion (gap.foot.symm.trans ((spatialF_read_origin x lands).2.trans foot)) : False).elim
      · omega
    obtain ⟨e,topLand⟩ := origin top topFit (by simp [topC])
    have same := settlement_crystal_fixed _ _ _ topLand topC
    have eTop : e = top := congrArg Site.z same
    subst e
    apply build sLo sHi foot lands rLt (e := top) (by simpa [sNext] using topLand) (by omega) (Or.inl sNext)
    intro g fixed bottom row allN w wFront
    by_cases same : w = q
    · subst w
      exact ⟨s+1,bottom,by rw [sNext]; exact topC⟩
    apply Classical.byContradiction
    intro missing
    have oneCol (a : Site 4) (aIn : a ∈ g) (c : raw a = .C) : a.q = q := by
      have aFront := rawFrontOfLive half a (by change raw a ≠ .empty; simp [c])
      have only : ∀ a b w : Fin 4, Side.front.keeps a = true → Side.front.keeps b = true →
          Side.front.keeps w = true → a ≠ b → w = a ∨ w = b := by decide +kernel
      rcases only w q a.q wFront front aFront same with eq | eq
      · exact (missing ⟨a.z,by cases a; cases eq; exact aIn,by cases a; cases eq; exact c⟩).elim
      · exact eq
    have ⟨_,second,third⟩ := half_one_crystal_column_over_moving_doublet_has_triple x half rLt row
      (allN 0 (show Side.front.keeps (0 : Fin 4) = true by decide))
      (allN 1 (show Side.front.keeps (1 : Fin 4) = true by decide)) fixed bottom oneCol
    have h2 : s+2 = top+1 := by omega
    have h3 : s+3 = top+2 := by omega
    rw [h2] at second
    rw [h3] at third
    exact gap.short ⟨(raw_crystal_preserved x retains _).mpr second,(raw_crystal_preserved x retains _).mpr third⟩
  · obtain ⟨r,lower⟩ := origin s (by omega) (by change Grid.raw Role.empty x ⟨s,q⟩ ≠ .empty; simp [lowerN])
    obtain ⟨e,upper⟩ := origin (s+1) (by omega) (by change Grid.raw Role.empty x ⟨s+1,q⟩ ≠ .empty; simp [upperN])
    have ⟨rLo,_⟩ := origin_in_failed_interval x retains gap sLo (by omega) lower
    have eLe : e ≤ s+1 := settlement_nonascending _ _ _ upper
    have eGt : r < e := settlement_ordered raw H [] _ lower _ upper rfl (by simp)
    have separates : e ≠ r+1 := by
      intro eq
      subst e
      exact gap.noPair r rLo (by omega)
        ⟨(spatialF_read_origin x lower).2.trans lowerN,(spatialF_read_origin x upper).2.trans upperN⟩
    have falls : r < s := by omega
    apply build sLo (by omega) lowerN lower falls upper separates (Or.inr upperN)
    intro g fixed bottom row allN
    exact half_ordinary_bottom_forces_two_crystal_columns x half pinPrefix falls row
      (allN 0 (show Side.front.keeps (0 : Fin 4) = true by decide))
      (allN 1 (show Side.front.keeps (1 : Fin 4) = true by decide)) fixed bottom upperN topFit high topC

private def precedingCrystal (raw : Raw 4 Role) (q : Fin 4) (top : Nat) : Option Nat :=
  ((List.range top).reverse).find? (fun z => raw ⟨z,q⟩ == .C)

private theorem precedingCrystal_spec (raw : Raw 4 Role) (q : Fin 4) (top : Nat) :
    match precedingCrystal raw q top with
    | none => ∀ z < top, raw ⟨z,q⟩ ≠ .C
    | some last => last < top ∧ raw ⟨last,q⟩ = .C ∧
        ∀ z < top, raw ⟨z,q⟩ = .C → z ≤ last := by
  induction top with
  | zero => simp [precedingCrystal]
  | succ top ih =>
    by_cases here : raw ⟨top,q⟩ = .C
    · simpa [precedingCrystal,List.range_succ,here] using
        (show ∀ z < top+1, raw ⟨z,q⟩ = .C → z ≤ top from fun _ h _ => by omega)
    · have recurrence : precedingCrystal raw q (top+1) = precedingCrystal raw q top := by
        simp [precedingCrystal,List.range_succ,here]
      rw [recurrence]
      cases old : precedingCrystal raw q top with
      | none =>
        rw [old] at ih
        intro z below crystal
        by_cases eq : z = top
        · exact here (eq ▸ crystal)
        · exact ih z (by omega) crystal
      | some t =>
        rw [old] at ih
        exact ⟨by have := ih.1; omega,ih.2.1,fun z below crystal =>
          ih.2.2 z (by have neq : z ≠ top := fun e => here (e ▸ crystal); omega) crystal⟩

private def halfGapTest (raw : Raw 4 Role) (H : Nat) (q : Fin 4) (z : Nat) : Bool :=
  if 0 < z && (raw ⟨z,q⟩ == .C) && raw ⟨z-1,q⟩ == .empty then
    let last := precedingCrystal raw q z
    (z + 3 ≤ H && (raw ⟨z+1,q⟩ == .C) && raw ⟨z+2,q⟩ == .C) ||
      (last.isNone && raw ⟨0,q⟩ != .empty) ||
      ((List.range (z-1)).any fun v => last.all (· < v) && raw ⟨v,q⟩ != .empty && raw ⟨v+1,q⟩ != .empty)
  else true

private theorem supportedColumn_eq_gap_scan {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (q : Fin 4) (notD : supportedColumnD (columnProfile x q) = false) :
    supportedColumn (columnProfile x q) = (List.range H).all (halfGapTest (Grid.raw .empty x) H q) := by
  let raw := Grid.raw Role.empty x
  let first := (List.range H).find? (fun z => raw ⟨z,q⟩ == .C)
  change (match first with
    | none => true
    | some b => (raw ⟨0,q⟩ == Role.P) || decide (2 ≤ ((List.range b).filter (fun z => raw ⟨z,q⟩ == Role.empty)).length)) = false at notD
  change (match first with
    | none => true
    | some b => (raw ⟨0,q⟩ == Role.P) || decide (2 ≤ ((List.range b).filter (fun z => raw ⟨z,q⟩ == Role.empty)).length) ||
      (List.range H).all (halfGapTest raw H q)) = _
  cases found : first with
  | none => simp [found] at notD
  | some b =>
    simp only [found] at notD
    change (_ || (List.range H).all (halfGapTest raw H q)) = _
    rw [notD]
    rfl

private theorem supportedColumnD_false_no_pin {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (q : Fin 4) (notD : supportedColumnD (columnProfile x q) = false) : x ⟨0,positive⟩ q ≠ .P := by
  intro pin
  let raw := Grid.raw Role.empty x
  let first := (List.range H).find? (fun z => raw ⟨z,q⟩ == .C)
  change (match first with
    | none => true
    | some b => (raw ⟨0,q⟩ == Role.P) || decide (2 ≤ ((List.range b).filter (fun z => raw ⟨z,q⟩ == Role.empty)).length)) = false at notD
  have bottom : raw ⟨0,q⟩ = .P := by simp [raw,Grid.raw,positive,pin]
  cases found : first <;> simp [found,bottom] at notD

private theorem raw_interval_ordinary {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (prefixPins : Q x) (q : Fin 4) {z top : Nat} (fit : top < H) (below : z < top)
    (ctop : Grid.raw .empty x ⟨top,q⟩ = .C) (noPin : x ⟨0,positive⟩ q ≠ .P)
    (noC : Grid.raw .empty x ⟨z,q⟩ ≠ .C) (live : Grid.raw .empty x ⟨z,q⟩ ≠ .empty) :
    Grid.raw .empty x ⟨z,q⟩ = .N := by
  have np : Grid.raw .empty x ⟨z,q⟩ ≠ .P := by
    intro pin
    have := prefixPins top fit q ctop z below pin 0 (Nat.zero_le _)
    exact noPin (by simpa [Grid.raw,positive] using this)
  cases h : Grid.raw Role.empty x ⟨z,q⟩ <;> simp_all

private theorem halfEFailure_at_of_gapTest_false {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (q : Fin 4) (notD : supportedColumnD (columnProfile x q) = false) (top : Nat) (fit : top < H)
    (failed : halfGapTest (Grid.raw .empty x) H q top = false) : ∃ lo, HalfEFailure x q lo top := by
  let raw := Grid.raw Role.empty x
  change halfGapTest raw H q top = false at failed
  unfold halfGapTest at failed
  split at failed
  · rename_i tested
    obtain ⟨lowerTests,foot⟩ := Bool.and_eq_true_iff.mp tested
    obtain ⟨topPos,crystal⟩ := Bool.and_eq_true_iff.mp lowerTests
    have pos : 0 < top := of_decide_eq_true topPos
    have topC : raw ⟨top,q⟩ = .C := beq_iff_eq.mp crystal
    have emptyFoot : raw ⟨top-1,q⟩ = .empty := beq_iff_eq.mp foot
    let last := precedingCrystal raw q top
    let triple := (top + 3 ≤ H && (raw ⟨top+1,q⟩ == .C) && raw ⟨top+2,q⟩ == .C)
    let ground := (last.isNone && raw ⟨0,q⟩ != .empty)
    let pairs := ((List.range (top-1)).any fun v => last.all (· < v) && raw ⟨v,q⟩ != .empty && raw ⟨v+1,q⟩ != .empty)
    change (triple || ground || pairs) = false at failed
    obtain ⟨tg,noPairs⟩ := Bool.or_eq_false_iff.mp failed
    obtain ⟨noTriple,noGround⟩ := Bool.or_eq_false_iff.mp tg
    have short : ¬ (raw ⟨top+1,q⟩ = .C ∧ raw ⟨top+2,q⟩ = .C) := by
      rintro ⟨mid,high⟩
      have room : top+2 < H := by
        by_cases bound : top+2 < H
        · exact bound
        · simp [raw,Grid.raw,bound] at high
      have yes : triple = true := by simp [triple,mid,high,show top+3 ≤ H by omega]
      rw [noTriple] at yes
      contradiction
    have prev := precedingCrystal_spec raw q top
    change (match last with | none => _ | some _ => _) at prev
    let lo := last.elim 0 (·+1)
    have lower : lo < top := by
      cases h : last with
      | none => simpa [lo,h] using pos
      | some l =>
        rw [h] at prev
        have bound : l < top := prev.1
        have neq : l ≠ top-1 := fun eq => Role.noConfusion (prev.2.1.symm.trans (eq.symm ▸ emptyFoot))
        simp [lo,h]
        omega
    refine ⟨lo,⟨fit,lower,topC,emptyFoot,short,?_,?_,?_,?_,supportedColumnD_false_no_pin x q notD⟩⟩
    · intro lp
      cases h : last with
      | none => simp [lo,h] at lp
      | some l =>
        rw [h] at prev
        simpa [lo,h] using prev.2.1
    · intro z low high zC
      cases h : last with
      | none => rw [h] at prev; exact prev z high zC
      | some l =>
        rw [h] at prev
        have := prev.2.2 z high zC
        simp [lo,h] at low
        omega
    · intro zero
      cases h : last with
      | none => simpa [ground,h,raw] using noGround
      | some l => simp [lo,h] at zero
    · rintro z low high ⟨a,b⟩
      have testBound : z < top-1 := by omega
      have afterLast : last.all (· < z) = true := by
        cases h : last with
        | none => rfl
        | some l => simp [lo,h] at low; simp [show l < z by omega]
      have yes : pairs = true := List.any_eq_true.mpr
        ⟨z,List.mem_range.mpr testBound,by simp [afterLast,show raw ⟨z,q⟩ = .N from a,show raw ⟨z+1,q⟩ = .N from b]⟩
      rw [noPairs] at yes
      contradiction
  · contradiction

/-- Failure of the executable E scan selects a specific short-crystal interval. -/
theorem halfEFailure_of_supportedColumn_false {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (q : Fin 4) (notD : supportedColumnD (columnProfile x q) = false)
    (fails : supportedColumn (columnProfile x q) = false) : ∃ lo top, HalfEFailure x q lo top := by
  let raw := Grid.raw Role.empty x
  let test := halfGapTest raw H q
  have allNo : (List.range H).all test = false := (supportedColumn_eq_gap_scan x q notD).symm.trans fails
  have found : ∃ top < H, test top = false := by
    apply Classical.byContradiction
    intro no
    have yes : (List.range H).all test = true := List.all_eq_true.mpr (fun t ht => by
      cases val : test t
      · exact (no ⟨t,List.mem_range.mp ht,val⟩).elim
      · rfl)
    rw [allNo] at yes
    contradiction
  obtain ⟨top,fit,failed⟩ := found
  obtain ⟨lo,gap⟩ := halfEFailure_at_of_gapTest_false x q notD top fit failed
  exact ⟨lo,top,gap⟩

/-- With D unavailable before settlement, every failed output interval selects
the unique moving doublet under a stationary group with crystals in both columns. -/
private theorem half_interval_source_resource {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (valid : A x) (q : Fin 4) {lo top : Nat} (fit : top < H) (loLt : lo < top)
    (topC : Grid.raw .empty x ⟨top,q⟩ = .C)
    (noC : ∀ z, lo ≤ z → z < top → Grid.raw .empty x ⟨z,q⟩ ≠ .C)
    (short : ¬ (Grid.raw .empty x ⟨top+1,q⟩ = .C ∧ Grid.raw .empty x ⟨top+2,q⟩ = .C))
    (previous : 0 < lo → Grid.raw .empty x ⟨lo-1,q⟩ = .C)
    (groundBlank : lo = 0 → Grid.raw .empty x ⟨0,q⟩ = .empty)
    (notD : supportedColumnD (columnProfile x q) = false)
    (before : supportedColumn (columnProfile x q) = true) :
    Grid.raw .empty x ⟨top-1,q⟩ = .N ∨ ∃ z, lo ≤ z ∧ z+1 < top ∧
      Grid.raw .empty x ⟨z,q⟩ = .N ∧ Grid.raw .empty x ⟨z+1,q⟩ = .N := by
  let raw := Grid.raw .empty x
  have noPin := supportedColumnD_false_no_pin x q notD
  have prefixPins := ((admissible_iff_column_rules _).mp valid).2.1
  have ordinary {z : Nat} (low : lo ≤ z) (high : z < top) (live : raw ⟨z,q⟩ ≠ .empty) : raw ⟨z,q⟩ = .N :=
    raw_interval_ordinary x prefixPins q fit high topC noPin (noC z low high) live
  by_cases foot : raw ⟨top-1,q⟩ = .empty
  · right
    have scan : (List.range H).all (halfGapTest raw H q) = true :=
      (supportedColumn_eq_gap_scan x q notD).symm.trans before
    have passes := List.all_eq_true.mp scan top (List.mem_range.mpr fit)
    have premise : (0 < top && (raw ⟨top,q⟩ == .C) && raw ⟨top-1,q⟩ == .empty) = true := by
      have crystal : raw ⟨top,q⟩ = .C := topC
      simp [show 0 < top by omega,crystal,foot]
    unfold halfGapTest at passes
    rw [ite_eq_left premise] at passes
    have prev := precedingCrystal_spec raw q top
    let last := precedingCrystal raw q top
    change (match last with | none => _ | some _ => _) at prev
    rcases Bool.or_eq_true_iff.mp passes with choice | pair
    · rcases Bool.or_eq_true_iff.mp choice with triple | ground
      · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp triple
        have mid := beq_iff_eq.mp (Bool.and_eq_true_iff.mp a).2
        have high := beq_iff_eq.mp b
        exact (short ⟨mid,high⟩).elim
      · obtain ⟨never,live⟩ := Bool.and_eq_true_iff.mp ground
        change last.isNone = true at never
        have zero : lo = 0 := by
          by_cases lp : 0 < lo
          · cases eq : last with
            | some _ => simp [eq] at never
            | none =>
              rw [eq] at prev
              exact (prev (lo-1) (by omega) (previous lp)).elim
          · omega
        have groundLive : raw ⟨0,q⟩ ≠ .empty := by simpa using live
        exact (groundLive (groundBlank zero)).elim
    · obtain ⟨s,inRange,tests⟩ := List.any_eq_true.mp pair
      have high : s+1 < top := by have := List.mem_range.mp inRange; omega
      obtain ⟨a,upper⟩ := Bool.and_eq_true_iff.mp tests
      obtain ⟨prevBelow,lower⟩ := Bool.and_eq_true_iff.mp a
      change last.all (· < s) = true at prevBelow
      have low : lo ≤ s := by
        by_cases lp : 0 < lo
        · have prior := previous lp
          cases eq : last with
          | none => rw [eq] at prev; exact (prev (lo-1) (by omega) prior).elim
          | some p =>
            rw [eq] at prev
            have before := prev.2.2 (lo-1) (by omega) prior
            have pLo : p < s := by simpa [eq] using prevBelow
            omega
        · omega
      exact ⟨s,low,high,ordinary low (by omega) (by simpa using lower),ordinary (by omega) high (by simpa using upper)⟩
  · exact Or.inl (ordinary (by omega) (by omega) foot)

private theorem half_source_ground_blank {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (retains : CrystalRetaining x) (q : Fin 4)
    (blank : Grid.raw .empty (spatialF x) ⟨0,q⟩ = .empty) :
    Grid.raw .empty x ⟨0,q⟩ = .empty := by
  apply Classical.byContradiction
  intro live
  have atGround : (⟨0,q⟩ : Site 4) ∈ occupied (Grid.raw .empty x) H :=
    (occupied_iff _ _ _).mpr ⟨positive,live⟩
  obtain ⟨d,lands⟩ := all_sources_retained x retains atGround
  have dz : d.z = 0 := Nat.eq_zero_of_le_zero (settlement_nonascending _ _ _ lands)
  have dq : d.q = q := settlement_column _ _ _ lands
  have dEq : d = (⟨0,q⟩ : Site 4) := by cases d; simp_all
  subst d
  exact live ((spatialF_read_origin x lands).2.symm.trans blank)

theorem halfEFailure_forces_doublet {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (half : StandardHalf x) (valid : A x) (retains : CrystalRetaining x)
    {q : Fin 4} (front : Side.front.keeps q = true) {lo top : Nat}
    (gap : HalfEFailure (spatialF x) q lo top)
    (notD : supportedColumnD (columnProfile x q) = false)
    (before : supportedColumn (columnProfile x q) = true) :
    ∃ r s g, HalfDoubletWitness x r s g ∧ lo ≤ r ∧ s < top ∧
      (s+1 = top ∨ Grid.raw .empty (spatialF x) ⟨s+1,q⟩ = .N) := by
  apply half_failed_interval_of_source_resource x half valid retains front gap
  apply half_interval_source_resource x valid q gap.fits gap.lower
    ((raw_crystal_preserved x retains _).mp gap.crystal) _ _ _ _ notD before
  · intro z low high crystal
    exact gap.between z low high ((raw_crystal_preserved x retains _).mpr crystal)
  · rintro ⟨a,b⟩
    exact gap.short ⟨(raw_crystal_preserved x retains _).mpr a,(raw_crystal_preserved x retains _).mpr b⟩
  · intro pos
    exact (raw_crystal_preserved x retains _).mp (gap.previous pos)
  · intro zero
    exact half_source_ground_blank x retains q (gap.noGround zero)

/-- A B-legal standard half with all crystals retained has at most one
correction shared by every column that fails the supported-column scan. -/
theorem half_settlement_failed_column_doublet {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (half : StandardHalf x) (retains : CrystalRetaining x)
    (left : columnB (columnProfile x 0) = true) (right : columnB (columnProfile x 1) = true)
    {q : Fin 4} (front : Side.front.keeps q = true)
    (fails : supportedColumn (columnProfile (spatialF x) q) = false) :
    ∃ lo top r s g, HalfEFailure (spatialF x) q lo top ∧ HalfDoubletWitness x r s g ∧
      lo ≤ r ∧ s < top ∧ (s+1 = top ∨ Grid.raw .empty (spatialF x) ⟨s+1,q⟩ = .N) := by
  have valid := (half_settlement_common_rules x half left right).1
  have noD (y : Skeleton (HalfFour H positive)) (fail : supportedColumn (columnProfile y q) = false) :
      supportedColumnD (columnProfile y q) = false := by
    let raw := Grid.raw Role.empty y
    let first := (List.range H).find? (fun z => raw ⟨z,q⟩ == .C)
    let d := fun b => (raw ⟨0,q⟩ == Role.P) || decide (2 ≤ ((List.range b).filter (fun z => raw ⟨z,q⟩ == Role.empty)).length)
    change (match first with | none => true | some b => d b) = false
    change (match first with
      | none => true
      | some b => d b || (List.range H).all (halfGapTest raw H q)) = false at fail
    cases found : first with
    | none => simp [found] at fail
    | some _ =>
      simp only [found] at fail
      exact (Bool.or_eq_false_iff.mp fail).1
  have notD := noD (spatialF x) fails
  obtain ⟨lo,top,gap⟩ := halfEFailure_of_supportedColumn_false (spatialF x) q notD fails
  have frontCols : ∀ q : Fin 4, Side.front.keeps q = true → q = 0 ∨ q = 1 := by decide +kernel
  have col : columnB (columnProfile x q) = true := by
    rcases frontCols q front with rfl | rfl <;> assumption
  have passes := (Bool.and_eq_true_iff.mp col).2
  have beforeD := (half_settlement_preserves_columnD x valid retains q).symm.trans notD
  obtain ⟨r,s,g,witness,loLe,topLt,preserved⟩ := halfEFailure_forces_doublet x half valid retains front gap beforeD passes
  exact ⟨lo,top,r,s,g,gap,witness,loLe,topLt,preserved⟩

/-- The lift repairs each failing interval: it fills the crystal foot or makes
an ordinary pair with the stationary cell at the group bottom. -/
theorem half_lift_restores_failed_interval {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    {q : Fin 4} (front : Side.front.keeps q = true) {lo top r s : Nat} {g : Group 4}
    (gap : HalfEFailure (spatialF x) q lo top) (witness : HalfDoubletWitness x r s g)
    (low : lo ≤ r) (high : s < top)
    (endPoint : s+1 = top ∨ Grid.raw .empty (spatialF x) ⟨s+1,q⟩ = .N) :
    let up := Grid.raw .empty (liftOrdinaryPair (spatialF x) r s)
    up ⟨top-1,q⟩ = .N ∨ ∃ t, lo ≤ t ∧ t+1 < top ∧ up ⟨t,q⟩ = .N ∧ up ⟨t+1,q⟩ = .N := by
  have rLt := witness.falls
  have fit := gap.fits
  have qLt : q.val < 2 := by simpa [Side.keeps] using front
  let up := Grid.raw Role.empty (liftOrdinaryPair (spatialF x) r s)
  have atS : up ⟨s,q⟩ = .N := by
    have sFit : s < H := by omega
    simp [up,Grid.raw,sFit,liftOrdinaryPair,qLt]
  rcases endPoint with same | above
  · apply Or.inl
    change up ⟨top-1,q⟩ = .N
    have eq : top-1 = s := by omega
    exact eq.symm ▸ atS
  · have below : s+1 < top := by
      by_cases eq : s+1 = top
      · have atTop : Grid.raw .empty (spatialF x) ⟨top,q⟩ = .N := eq ▸ above
        exact (Role.noConfusion (atTop.symm.trans gap.crystal) : False).elim
      · omega
    have upperFit : s+1 < H := by omega
    have notDest : s+1 ≠ r := by omega
    have kept : up ⟨s+1,q⟩ = .N := by
      have equivalent : up ⟨s+1,q⟩ = Grid.raw .empty (spatialF x) ⟨s+1,q⟩ := by
        simp [up,Grid.raw,upperFit,liftOrdinaryPair,qLt,notDest]
      exact equivalent.trans above
    exact Or.inr ⟨s,by omega,below,atS,kept⟩

theorem halfDoubletWitness_unique {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (half : StandardHalf x) (pinPrefix : Q x) {r s r' s' : Nat} {g h : Group 4}
    (left : HalfDoubletWitness x r s g) (right : HalfDoubletWitness x r' s' h) :
    g = h ∧ s = s' ∧ r = r' := by
  obtain ⟨_,ga⟩ := left.bottom
  obtain ⟨_,ha⟩ := right.bottom
  have front0 : Side.front.keeps (0 : Fin 4) = true := by decide
  have front1 : Side.front.keeps (1 : Fin 4) = true := by decide
  exact half_moving_doublet_unique x half pinPrefix left.stationary right.stationary ga ha
    (left.ordinary 0 front0) (left.ordinary 1 front1) (right.ordinary 0 front0) (right.ordinary 1 front1)
    left.falls right.falls left.row right.row left.both right.both

/-- Once one failure supplies the doublet, its single inverse lift repairs
every interval failing E in either column of the settled half. -/
theorem half_lift_restores_all_failed_intervals {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (half : StandardHalf x) (valid : A x) (retains : CrystalRetaining x)
    {r s : Nat} {g : Group 4} (witness : HalfDoubletWitness x r s g)
    (before : ∀ q, Side.front.keeps q = true → supportedColumn (columnProfile x q) = true)
    {q : Fin 4} (front : Side.front.keeps q = true) {lo top : Nat}
    (gap : HalfEFailure (spatialF x) q lo top) (notD : supportedColumnD (columnProfile (spatialF x) q) = false) :
    let up := Grid.raw .empty (liftOrdinaryPair (spatialF x) r s)
    up ⟨top-1,q⟩ = .N ∨ ∃ t, lo ≤ t ∧ t+1 < top ∧ up ⟨t,q⟩ = .N ∧ up ⟨t+1,q⟩ = .N := by
  have beforeD := (half_settlement_preserves_columnD x valid retains q).symm.trans notD
  obtain ⟨r',s',g',other,low,high,anchor⟩ :=
    halfEFailure_forces_doublet x half valid retains front gap beforeD (before q front)
  have prefixPins := ((admissible_iff_column_rules _).mp valid).2.1
  obtain ⟨_,sameSource,sameDest⟩ := halfDoubletWitness_unique x half prefixPins witness other
  subst s'
  subst r'
  exact half_lift_restores_failed_interval x front gap witness low high anchor

/-- The supported-column scan depends only on the prefix through the highest
crystal. The admissibility of a new ordinary or pin tail is checked separately. -/
theorem supportedColumn_tail_invariant {a b : Fin H → Role} (cut : Nat)
    (prefixEq : ∀ z, z.val < cut → a z = b z)
    (aTop : ∀ z, a z = .C → z.val < cut) (bTop : ∀ z, b z = .C → z.val < cut) :
    supportedColumn a = supportedColumn b := by
  let ra := fun z => if h : z < H then a ⟨z,h⟩ else Role.empty
  let rb := fun z => if h : z < H then b ⟨z,h⟩ else Role.empty
  have below (z : Nat) (lt : z < cut) : ra z = rb z := by
    by_cases fit : z < H
    · simpa [ra,rb,fit] using prefixEq ⟨z,fit⟩ lt
    · simp [ra,rb,fit]
  have atC (z : Nat) : (ra z == Role.C) = (rb z == Role.C) := by
    by_cases low : z < cut
    · rw [below z low]
    by_cases fit : z < H
    · have na : a ⟨z,fit⟩ ≠ .C := fun h => low (aTop _ h)
      have nb : b ⟨z,fit⟩ ≠ .C := fun h => low (bTop _ h)
      have ha : (a ⟨z,fit⟩ == Role.C) = false := Bool.eq_false_iff.mpr (fun h => na (beq_iff_eq.mp h))
      have hb : (b ⟨z,fit⟩ == Role.C) = false := Bool.eq_false_iff.mpr (fun h => nb (beq_iff_eq.mp h))
      simpa [ra,rb,fit] using ha.trans hb.symm
    · simp [ra,rb,fit]
  let rawA : Raw 4 Role := fun p => ra p.z
  let rawB : Raw 4 Role := fun p => rb p.z
  have finder : (fun z => ra z == Role.C) = (fun z => rb z == Role.C) := funext atC
  have test (z : Nat) : halfGapTest rawA H 0 z = halfGapTest rawB H 0 z := by
    by_cases crystal : ra z = .C
    · have low : z < cut := by
        by_cases fit : z < H
        · exact aTop ⟨z,fit⟩ (by simpa [ra,fit] using crystal)
        · simp [ra,fit] at crystal
      have cB : rb z = .C := (below z low).symm.trans crystal
      have tailEq : precedingCrystal rawA 0 z = precedingCrystal rawB 0 z := by
        unfold precedingCrystal
        change ((List.range z).reverse).find? (fun t => ra t == .C) = _
        rw [finder]
      have belowZ (t : Nat) (lt : t ≤ z) : ra t = rb t := below t (by omega)
      unfold halfGapTest
      change (if 0 < z && (ra z == .C) && ra (z-1) == .empty then _ else true) =
        (if 0 < z && (rb z == .C) && rb (z-1) == .empty then _ else true)
      simp only [belowZ (z-1) (by omega),crystal,cB,beq_self_eq_true,tailEq]
      split
      · have pairEq : ((List.range (z-1)).any fun t => (precedingCrystal rawB 0 z).all (· < t) && ra t != Role.empty && ra (t+1) != Role.empty) =
            ((List.range (z-1)).any fun t => (precedingCrystal rawB 0 z).all (· < t) && rb t != Role.empty && rb (t+1) != Role.empty) := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true]
          constructor <;> rintro ⟨t,mem,ok⟩ <;> refine ⟨t,mem,?_⟩ <;>
            have range := List.mem_range.mp mem <;>
            simpa only [belowZ t (by omega),belowZ (t+1) (by omega)] using ok
        dsimp only [rawA,rawB]
        rw [atC,atC,belowZ 0 (by omega),pairEq]
      · rfl
    · have cB : rb z ≠ .C := by
        intro c
        have eq := atC z
        simp [crystal,c] at eq
      simp [halfGapTest,rawA,rawB,crystal,cB]
  change (match (List.range H).find? (fun z => ra z == .C) with
    | none => true
    | some bottom => ra 0 == Role.P || decide (2 ≤ ((List.range bottom).filter (fun z => ra z == Role.empty)).length) ||
      (List.range H).all (halfGapTest rawA H 0)) =
    (match (List.range H).find? (fun z => rb z == .C) with
    | none => true
    | some bottom => rb 0 == Role.P || decide (2 ≤ ((List.range bottom).filter (fun z => rb z == Role.empty)).length) ||
      (List.range H).all (halfGapTest rawB H 0))
  rw [finder]
  cases found : (List.range H).find? (fun z => rb z == .C) with
  | none => rfl
  | some bottom =>
    have bounds := List.find?_some found
    have bFit := List.mem_range.mp (List.mem_of_find?_eq_some found)
    have cb := beq_iff_eq.mp bounds
    have lo : bottom < cut := bTop ⟨bottom,bFit⟩ (by simpa [rb,bFit] using cb)
    have sameFilter : (List.range bottom).filter (fun z => ra z == .empty) =
        (List.range bottom).filter (fun z => rb z == .empty) := by
      apply List.filter_congr
      intro z hz
      rw [below z (by have := List.mem_range.mp hz; omega)]
    simp only
    rw [below 0 (by omega),sameFilter,show halfGapTest rawA H 0 = halfGapTest rawB H 0 from funext test]

theorem columnB_append_tail {a b : Fin H → Role} (cut : Nat)
    (prefixEq : ∀ z, z.val < cut → a z = b z)
    (aTop : ∀ z, a z = .C → z.val < cut) (bTop : ∀ z, b z = .C → z.val < cut)
    (valid : admissible ((List.finRange H).map b) = true)
    (supported : columnB a = true) : columnB b = true := by
  have same := supportedColumn_tail_invariant cut prefixEq aTop bTop
  exact Bool.and_eq_true_iff.mpr ⟨valid,same.symm.trans (Bool.and_eq_true_iff.mp supported).2⟩

private theorem collapse_two_vacancies (c : Config) (input : Raw c.n Role) (q : Fin c.n)
    (zero : input ⟨0,q⟩ = .empty) (one : input ⟨1,q⟩ = .empty)
    {top : Nat} (fit : top < c.H)
    (crystal : Grid.raw .empty (collapse c .empty id input c.H) ⟨top,q⟩ = .C) :
    2 ≤ ((List.range top).filter
      (fun r => Grid.raw .empty (collapse c .empty id input c.H) ⟨r,q⟩ == .empty)).length := by
  classical
  let out := Grid.raw Role.empty (collapse c .empty id input c.H)
  let live := (List.range top).filter (fun r => out ⟨r,q⟩ != .empty)
  let anchor : Site c.n := ⟨top,q⟩
  have anchorOcc : anchor ∈ occupied out c.H := (occupied_iff _ _ _).mpr
    ⟨fit,by change out ⟨top,q⟩ ≠ .empty; simp [show out ⟨top,q⟩ = .C from crystal]⟩
  obtain ⟨s,atTop⟩ := collapse_has_origin c input c.H anchorOcc
  have material := (collapse_read_origin c input c.H atTop fit).2.symm.trans crystal
  have fixed : (anchor,anchor) ∈ settlement input c.H [] :=
    (settlement_crystal_fixed _ _ _ atTop material) ▸ atTop
  have anchorInput : input anchor = .C := (settlement_crystal_fixed _ _ _ atTop material) ▸ material
  have topMin : 2 ≤ top := by
    apply Classical.byContradiction
    intro h
    have casesTop : top = 0 ∨ top = 1 := by omega
    rcases casesTop with eq | eq <;> subst top
    · exact Role.noConfusion (zero.symm.trans anchorInput)
    · exact Role.noConfusion (one.symm.trans anchorInput)
  have hasSrc (r : Nat) (hr : r ∈ live) :
      ∃ k, 2 ≤ k ∧ k < top ∧ (⟨r,q⟩,⟨k,q⟩) ∈ settlement input c.H [] := by
    obtain ⟨range,alive⟩ := List.mem_filter.mp hr
    have below := List.mem_range.mp range
    have here : (⟨r,q⟩ : Site c.n) ∈ occupied out c.H := (occupied_iff _ _ _).mpr
      ⟨Nat.lt_trans below fit,by simpa using alive⟩
    obtain ⟨p,lands⟩ := collapse_has_origin c input c.H here
    have sourceBelow : p.z < top := settlement_reflects_column_order input c.H [] lands fixed rfl below
    have col : q = p.q := settlement_column _ _ _ lands
    cases p with
    | mk k column =>
      change q = column at col
      subst column
      have srcLive := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ lands)).2
      have kLo : 2 ≤ k := by
        apply Classical.byContradiction
        intro h
        have hk : k = 0 ∨ k = 1 := by omega
        rcases hk with hk | hk <;> subst k
        · exact srcLive zero
        · exact srcLive one
      exact ⟨k,kLo,sourceBelow,lands⟩
  let src (r : Nat) := if h : r ∈ live then Classical.choose (hasSrc r h) else 0
  have reads (r : Nat) (mem : r ∈ live) :
      2 ≤ src r ∧ src r < top ∧ (⟨r,q⟩,⟨src r,q⟩) ∈ settlement input c.H [] := by
    simpa [src,mem] using Classical.choose_spec (hasSrc r mem)
  have distinct : (live.map (fun r => src r - 2)).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.filter_sublist.nodup List.nodup_range)
    intro r t hr ht diff same
    obtain ⟨rLo,_,rPair⟩ := reads r hr
    obtain ⟨tLo,_,tPair⟩ := reads t ht
    have eq : src r = src t := by omega
    rw [eq] at rPair
    exact diff (congrArg Site.z (settlement_unique_destination _ _ _ rPair tPair))
  have included : live.map (fun r => src r - 2) ⊆ List.range (top-2) := by
    intro k hk
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hk
    obtain ⟨lo,hi,_⟩ := reads r mem
    exact List.mem_range.mpr (by omega)
  have upper : live.length ≤ top-2 := by simpa using distinct.length_le_of_subset included
  have total := length_filter_partition (fun r => out ⟨r,q⟩ == Role.empty) (List.range top)
  change ((List.range top).filter (fun r => out ⟨r,q⟩ == Role.empty)).length + live.length = _ at total
  simp only [List.length_range] at total
  change 2 ≤ ((List.range top).filter fun r => out ⟨r,q⟩ == Role.empty).length
  omega

/-- Every column of a pin output passes D, even for an arbitrary input skeleton. -/
theorem pin_output_columnD {positive : 0 < H} (x : Skeleton (HalfFour H positive)) (q : Fin 4) :
    supportedColumnD (columnProfile (pin spatial x) q) = true := by
  let input := pinInput spatial x
  let out := Grid.raw Role.empty (pin spatial x)
  let first := (List.range H).find? (fun z => out ⟨z,q⟩ == Role.C)
  change (match first with
    | none => true
    | some b => (out ⟨0,q⟩ == Role.P) || decide (2 ≤ ((List.range b).filter (fun z => out ⟨z,q⟩ == Role.empty)).length)) = true
  cases found : first with
  | none => rfl
  | some b =>
    by_cases ground : Grid.raw .empty x ⟨0,q⟩ = .empty
    · have zero : input ⟨0,q⟩ = .empty := by simp [input,pinInput,spatial,ground]
      have one : input ⟨1,q⟩ = .empty := by simp [input,pinInput,spatial,ground]
      have found' : (List.range H).find? (fun z => out ⟨z,q⟩ == Role.C) = some b := found
      have fit := List.mem_range.mp (List.mem_of_find?_eq_some found')
      have hit : (out ⟨b,q⟩ == Role.C) = true := List.find?_some (p := fun z => out ⟨z,q⟩ == Role.C) found'
      have crystal := beq_iff_eq.mp hit
      have many := collapse_two_vacancies (HalfFour H positive) input q zero one fit crystal
      have count : 2 ≤ ((List.range b).filter (fun z => out ⟨z,q⟩ == Role.empty)).length := many
      simp [count]
    · have needle : input ⟨0,q⟩ = .P := by simp [input,pinInput,spatial,ground]
      have live : (⟨0,q⟩ : Site 4) ∈ occupied input H := (occupied_iff _ _ _).mpr ⟨positive,by simp [needle]⟩
      obtain ⟨d,lands⟩ := settlement_noncrystal_origin input H [] live (by simp [needle]) (by simp)
      have dh : d.z = 0 := Nat.eq_zero_of_le_zero (settlement_nonascending _ _ _ lands)
      have dq : d.q = q := settlement_column _ _ _ lands
      have de : d = (⟨0,q⟩ : Site 4) := by cases d; simp_all
      subst d
      have outPin : out ⟨0,q⟩ = .P := (collapse_read_origin (HalfFour H positive) input H lands positive).2.trans needle
      simp [outPin]

private theorem supportedColumn_of_D (col : Fin H → Role) (d : supportedColumnD col = true) :
    supportedColumn col = true := by
  unfold supportedColumn supportedColumnD at *
  dsimp only
  split
  · rfl
  · rename_i found
    rw [found] at d
    simp only at d
    rw [d]
    rfl

/-- A pin output that obeys rule A passes the complete B scan in every column. -/
theorem pin_output_columnB {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (valid : A (pin spatial x)) (q : Fin 4) : columnB (columnProfile (pin spatial x) q) = true :=
  Bool.and_eq_true_iff.mpr ⟨valid q,supportedColumn_of_D _ (pin_output_columnD x q)⟩

/-- A stable grid has no occupied sites outside its stationary adhesion groups. -/
theorem stationaryGroups_of_stable (x : Skeleton c) (stable : Stable x) :
    let groups := adhesionGroups (Grid.raw .empty x) c.H
    ∀ g ∈ groups, g ∈ stationaryGroups groups := by
  let raw := Grid.raw Role.empty x
  let groups := adhesionGroups raw c.H
  let fixed := (stationaryGroups groups).flatten
  have keeps {p : Site c.n} (live : p ∈ occupied raw c.H) :=
    all_sources_retained x (fun z q value => by rwa [stable]) live
  have closure : ∀ g ∈ groups, touchesGround g = true ∨
      ∃ h ∈ groups, g ≠ h ∧ supports g h = true := by
    intro g hg
    by_cases stationary : g ∈ stationaryGroups groups
    · exact (stationaryGroups_supported groups stationary).imp_right fun ⟨h,hh,apart,edge⟩ =>
        ⟨h,stationaryGroups_subset groups hh,apart,edge⟩
    have noC (p : Site c.n) (hp : p ∈ g) : raw p ≠ .C := by
      intro crystal
      obtain ⟨d,origin⟩ := keeps (adhesionGroups_occupied raw c.H hg hp)
      obtain ⟨h,hh,member⟩ := settlement_crystal_group_fixed raw c.H origin crystal
      have same := adhesionGroups_eq_of_shared raw c.H hg (stationaryGroups_subset _ hh) hp member
      exact stationary (same.symm ▸ hh)
    obtain ⟨p,occupiedP,shape⟩ := components_seed _ _ hg
    have pIn : p ∈ g := shape ▸ component_contains_seed _ _ occupiedP
    by_cases ground : p.z = 0
    · exact Or.inl (List.any_eq_true.mpr ⟨p,pIn,by simpa using ground⟩)
    obtain ⟨d,origin⟩ := keeps occupiedP
    have same := settlement_identity_of_stable x stable origin
    subst d
    simp only [settlement,removeBroken,List.filter_nil,List.any_nil,Bool.false_eq_true,ite_false] at origin
    rcases List.mem_append.mp origin with stays | lands
    · obtain ⟨s,hs,eq⟩ := List.mem_map.mp stays
      cases eq
      obtain ⟨h,hh,inH⟩ := List.mem_flatten.mp hs
      have same := adhesionGroups_eq_of_shared raw c.H hg (stationaryGroups_subset groups hh) pIn inH
      exact (stationary (same.symm ▸ hh)).elim
    rcases lands_support fixed _ [] lands (Nat.pos_of_ne_zero ground) with impossible |
      ⟨block,hb,pInBlock,_,u,uInBlock,v,aligned,level,floor⟩
    · simp at impossible
    obtain ⟨_,_,row⟩ := movingLayers_member raw c.H _ hb
    have path := movingLayers_path raw c.H _ hb uInBlock pInBlock
    have expanded : ConnectedIn (occupied raw c.H) (connected raw) u p := by
      unfold ConnectedIn at path ⊢
      clear uInBlock pInBlock aligned
      induction path with
      | seed mem stop => exact .seed (List.mem_filter.mp (row _ mem).2).1 stop
      | step mem edge _ ih => exact .step (List.mem_filter.mp (row _ mem).2).1 edge ih
    have uIn : u ∈ g := adhesionGroups_closed raw c.H hg pIn expanded
    have vLive : v ∈ occupied raw c.H := by
      rcases floor with fixedV | ⟨s,pair⟩
      · obtain ⟨h,hh,inH⟩ := List.mem_flatten.mp fixedV
        exact adhesionGroups_occupied raw c.H (stationaryGroups_subset _ hh) inH
      · have origin : (v,s) ∈ settlement raw c.H [] := List.mem_append_right _ pair
        have eq := settlement_identity_of_stable x stable origin
        subst s
        exact settlement_preserves_occupied_source raw c.H origin
    obtain ⟨h,hh,vIn⟩ := adhesionGroups_cover raw c.H vLive
    have uLevel := (row u uInBlock).1.trans (row p pInBlock).1.symm
    have apart : g ≠ h := by
      intro eq
      subst h
      obtain ⟨q,inG,_,crystal,_⟩ := adhesionGroup_crosses_level raw c.H v.z hg vIn uIn
        (Nat.le_refl _) (by change v.z+1 = p.z at level; omega)
      exact noC ⟨v.z,q⟩ inG crystal
    refine Or.inr ⟨h,hh,apart,List.any_eq_true.mpr ⟨u,uIn,List.any_eq_true.mpr ⟨v,vIn,?_⟩⟩⟩
    simp [aligned,uLevel,level]
  exact stationaryGroups_greatest groups groups (fun _ h => h) closure

private theorem half_pair_row_only {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (half : StandardHalf x) {s : Nat} (row : ∀ q, Side.front.keeps q = true → Grid.raw .empty x ⟨s,q⟩ = .N)
    {g : Group 4} (group : g ∈ adhesionGroups (Grid.raw .empty x) H) {q : Fin 4}
    (inside : (⟨s,q⟩ : Site 4) ∈ g) : ∀ u ∈ g, u.z = s := by
  let raw := Grid.raw Role.empty x
  have noC (q : Fin 4) (hit : raw ⟨s,q⟩ = .C) : False := by
    have front := rawFrontOfLive half ⟨s,q⟩ (by change raw ⟨s,q⟩ ≠ .empty; simp [hit])
    exact Role.noConfusion (hit.symm.trans (row q front))
  intro u hu
  rcases Nat.lt_trichotomy u.z s with below | same | above
  · obtain ⟨v,_,_,_,crystal⟩ := adhesionGroup_crosses_level raw H (s-1) group hu inside (by omega)
      (show s-1 < s by omega)
    have eq : s-1+1 = s := by omega
    exact (noC v (eq ▸ crystal)).elim
  · exact same
  · obtain ⟨v,_,_,crystal,_⟩ := adhesionGroup_crosses_level raw H s group inside hu (Nat.le_refl _) above
    exact (noC v crystal).elim

private theorem half_pair_stationary_floor {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (half : StandardHalf x) (stable : Stable x) {r : Nat} (rFit : r < H) (rPos : 0 < r)
    (row : ∀ q, Side.front.keeps q = true → Grid.raw .empty x ⟨r,q⟩ = .N) :
    ∃ q, Side.front.keeps q = true ∧ Grid.raw .empty x ⟨r-1,q⟩ ≠ .empty := by
  let raw := Grid.raw Role.empty x
  have inGrid : (⟨r,0⟩ : Site 4) ∈ occupied raw H := (occupied_iff _ _ _).mpr
    ⟨rFit,by change Grid.raw Role.empty x ⟨r,0⟩ ≠ .empty; simp [row 0 (show Side.front.keeps (0 : Fin 4) = true by decide)]⟩
  obtain ⟨g,hg,p⟩ := adhesionGroups_cover raw H inGrid
  have only := half_pair_row_only x half row hg p
  rcases stationaryGroups_supported _ (stationaryGroups_of_stable x stable g hg) with ground | ⟨h,hh,_,edge⟩
  · obtain ⟨a,ha,zero⟩ := List.any_eq_true.mp ground
    have level := only a ha
    have az : a.z = 0 := by simpa using zero
    omega
  · unfold supports at edge
    obtain ⟨a,ha,links⟩ := List.any_eq_true.mp edge
    obtain ⟨b,hb,tests⟩ := List.any_eq_true.mp links
    have ⟨_,height⟩ : a.q = b.q ∧ a.z = b.z+1 := by simpa using tests
    have bEq : b.z = r-1 := by have := only a ha; omega
    have exist := ((occupied_iff _ _ _).mp (adhesionGroups_occupied raw H (stationaryGroups_subset _ hh) hb)).2
    exact ⟨b.q,rawFrontOfLive half b exist,by cases b; cases bEq; exact exist⟩

/-- Lifting an ordinary doublet through a wholly empty band changes only its
own landing. The row below the old doublet supplies a floor in at least one column. -/
theorem half_lift_resettles_of_stable {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (half : StandardHalf x) (stable : Stable x) {r s : Nat} (rLt : r < s) (sFit : s < H)
    (row : ∀ q, Side.front.keeps q = true → Grid.raw .empty x ⟨r,q⟩ = .N)
    (band : ∀ z, r < z → z ≤ s → ∀ q, Side.front.keeps q = true → Grid.raw .empty x ⟨z,q⟩ = .empty) :
    spatialF (liftOrdinaryPair x r s) = x := by
  classical
  let y := liftOrdinaryPair x r s
  let raw := Grid.raw Role.empty x
  let new := Grid.raw Role.empty y
  let U := (occupied raw H).filter fun p => p.z != r
  let fixed := (stationaryGroups (adhesionGroups new H)).flatten
  have rFit : r < H := by omega
  have yHalf : StandardHalf y := by
    refine ⟨⟨⟨s,sFit⟩,0,by simp [y,liftOrdinaryPair,spatial]⟩,?_⟩
    intro z q off
    simp [y,liftOrdinaryPair,Nat.not_lt.mpr off,half.2 z q off]
  have same {p : Site 4} (neR : p.z ≠ r) (neS : p.z ≠ s) : new p = raw p := by
    by_cases fit : p.z < H <;> simp [new,raw,y,Grid.raw,fit,liftOrdinaryPair,neR,neS]
  have newRow (q : Fin 4) (keep : Side.front.keeps q = true) : new ⟨s,q⟩ = .N := by
    have qFit : q.val < 2 := by simpa [Side.keeps] using keep
    simp [new,y,Grid.raw,sFit,liftOrdinaryPair,qFit]
  have newEmpty (z : Nat) (low : r ≤ z) (high : z < s) (q : Fin 4) (keep : Side.front.keeps q = true) :
      new ⟨z,q⟩ = .empty := by
    by_cases atR : z = r
    · subst z
      have qFit : q.val < 2 := by simpa [Side.keeps] using keep
      simp [new,y,Grid.raw,rFit,liftOrdinaryPair,qFit,show r ≠ s by omega]
    · exact (same (p := ⟨z,q⟩) atR (show z ≠ s by omega)).trans (band z (by omega) (by omega) q keep)
  have uRead {p : Site 4} (pU : p ∈ U) : p ∈ occupied raw H ∧ new p = raw p := by
    obtain ⟨live,away⟩ := List.mem_filter.mp pU
    have present := (occupied_iff _ _ _).mp live
    have front := rawFrontOfLive half p present.2
    have neqS : p.z ≠ s := by
      intro eq
      have site : p = (⟨s,p.q⟩ : Site 4) := by cases p; cases eq; rfl
      exact present.2 (site.symm ▸ band s rLt (Nat.le_refl _) p.q front)
    exact ⟨live,same (by simpa using away) neqS⟩
  have avoid {a b : Site 4} (aU : a ∈ U) (bLive : b ∈ occupied raw H)
      (step : supportWalk raw a b = true) : b ∈ U := by
    apply List.mem_filter.mpr
    refine ⟨bLive,?_⟩
    have noR : b.z ≠ r := by
      intro eq
      have bFront := rawFrontOfLive half b ((occupied_iff _ _ _).mp bLive).2
      have bN : raw b = .N := by
        have bEq : b = (⟨r,b.q⟩ : Site 4) := by cases b; cases eq; rfl
        exact bEq.symm ▸ row b.q bFront
      rcases Bool.or_eq_true_iff.mp step with bonds | falls
      · have bonded : a.z = b.z := (show ((raw a ≠ .empty ∧ raw a ≠ .P) ∧ a.z = b.z) ∧ ringAdjacent a.q b.q = true by
          simpa [connected,bN] using (show connected raw a b = true from bonds)).1.2
        have away : a.z ≠ r := by simpa using (List.mem_filter.mp aU).2
        exact away (bonded.trans eq)
      · have height : a.z = b.z+1 := (show a.q = b.q ∧ a.z = b.z+1 by simpa [lowerStep] using falls).2
        have aFront := rawFrontOfLive half a ((occupied_iff _ _ _).mp (uRead aU).1).2
        have zEq : a.z = r+1 := height.trans (congrArg (·+1) eq)
        have aEq : a = (⟨r+1,a.q⟩ : Site 4) := by cases a; cases zEq; rfl
        exact ((occupied_iff _ _ _).mp (uRead aU).1).2 (aEq.symm ▸ band (r+1) (by omega) (by omega) a.q aFront)
    simpa using noR
  have controls : K x := by
    have cutEq : cut spatial x .front = spatialF x := by
      apply half_cut_of_front_crystals x x
      · intro z q
        cases h : Side.front.keeps q
        · have off : ∀ q : Fin 4, Side.front.keeps q = false → 2 ≤ q.val := by decide +kernel
          exact (half.2 z q (off q h)).symm
        · rfl
      · intro z q crystal
        exact rawFrontOfLive half ⟨z.val,q⟩ (by simp [Grid.raw,z.isLt,crystal])
    rw [← stable,← cutEq]
    exact four_cut_K x rfl .front
  have certificate : SupportClosed new H U := by
    refine ⟨?_,?_,?_⟩
    · intro p pU
      have ⟨live,read⟩ := uRead pU
      obtain ⟨fit,role⟩ := (occupied_iff _ _ _).mp live
      exact (occupied_iff _ _ _).mpr ⟨fit,read.symm ▸ role⟩
    · intro p pU
      have path := controllable_walk_in x controls raw H (fun _ h => ⟨h,rfl⟩) (uRead pU).1
      induction path with
      | seed _ seed => exact .seed pU (by simpa [supportSeed,(uRead pU).2] using seed)
      | step _ bond path ih =>
        have bU := avoid pU (reaches_domain path) bond
        exact .step pU (by simpa [supportWalk,connected,(uRead pU).2,(uRead bU).2] using bond) (ih bU)
    · intro p pU pin pos
      have ⟨live,read⟩ := uRead pU
      have pFit := ((occupied_iff _ _ _).mp live).1
      have pEq : p.z-1+1 = p.z := by omega
      have oldPin : raw ⟨p.z-1+1,p.q⟩ = .P := by rw [pEq]; cases p; exact read.symm.trans pin
      have below := (supportedPins_iff raw H).mp (Bool.and_eq_true_iff.mp controls).1
        (p.z-1) (by omega) p.q oldPin (by omega)
      apply avoid pU ((occupied_iff _ _ _).mpr ⟨show p.z-1 < H by omega,below⟩)
      exact Bool.or_eq_true_iff.mpr (Or.inr (by simp [lowerStep,pEq]))
  have uFixed {p : Site 4} (pU : p ∈ U) : p ∈ fixed := by
    obtain ⟨g,gMem,inside⟩ := adhesionGroups_cover new H (certificate.occupied p pU)
    exact List.mem_flatten.mpr ⟨g,(reaches_domain (support_subset_stationary_reaches _ _ _ certificate g gMem ⟨p,pU,inside⟩)),inside⟩
  have otherFixed {p : Site 4} (present : p ∈ occupied new H) (neS : p.z ≠ s) : p ∈ fixed := by
    obtain ⟨fit,role⟩ := (occupied_iff _ _ _).mp present
    have keep := rawFrontOfLive yHalf p role
    have neqR : p.z ≠ r := by
      intro eq
      have site : p = (⟨r,p.q⟩ : Site 4) := by cases p; cases eq; rfl
      exact role (site.symm ▸ newEmpty r (Nat.le_refl _) rLt p.q keep)
    apply uFixed
    exact List.mem_filter.mpr ⟨(occupied_iff _ _ _).mpr ⟨fit,(same neqR neS) ▸ role⟩,by simpa using neqR⟩
  have pairFalls (q : Fin 4) (keep : Side.front.keeps q = true) : (⟨s,q⟩ : Site 4) ∉ fixed := by
    intro h
    obtain ⟨g,hg,inside⟩ := List.mem_flatten.mp h
    have only := half_pair_row_only y yHalf newRow (stationaryGroups_subset _ hg) inside
    rcases stationaryGroups_supported _ hg with ground | ⟨g',hg',_,edge⟩
    · obtain ⟨p,hp,zero⟩ := List.any_eq_true.mp ground
      have eq : p.z = 0 := by simpa using zero
      have := only p hp
      omega
    · unfold supports at edge
      obtain ⟨p,hp,links⟩ := List.any_eq_true.mp edge
      obtain ⟨b,hb,tests⟩ := List.any_eq_true.mp links
      have height := (show p.q = b.q ∧ p.z = b.z+1 by simpa using tests).2
      have bLive := (occupied_iff _ _ _).mp (adhesionGroups_occupied new H (stationaryGroups_subset _ hg') hb)
      have bLevel : b.z = s-1 := by have := only p hp; omega
      have bEq : b = (⟨s-1,b.q⟩ : Site 4) := by cases b; cases bLevel; rfl
      exact bLive.2 (bEq.symm ▸ newEmpty (s-1) (by omega) (by omega) b.q (rawFrontOfLive yHalf b bLive.2))
  let target := fun z => if z = s then r else z
  have pair q (keep : Side.front.keeps q = true) : (⟨r,q⟩,⟨s,q⟩) ∈ settlement new H [] := by
    have present : (⟨s,q⟩ : Site 4) ∈ occupied new H := (occupied_iff _ _ _).mpr ⟨sFit,by simp [newRow q keep]⟩
    have schedule := settlement_follows_row_schedule new H target
      (fun p hp moving => ?_) (fun p hp moving b hb sameCol lower => ?_) (fun p hp moving positive => ?_) present
    · simpa [fixed,target,pairFalls q keep] using schedule
    · have eq : p.z = s := Classical.byContradiction fun neq => moving (otherFixed hp neq)
      have front := rawFrontOfLive yHalf p ((occupied_iff _ _ _).mp hp).2
      have atS : p = (⟨s,p.q⟩ : Site 4) := by cases p; cases eq; rfl
      exact (atS.symm ▸ newRow p.q front).symm ▸ Role.noConfusion
    · have eq : p.z = s := Classical.byContradiction fun neq => moving (otherFixed hp neq)
      have bs : b.z < s := by omega
      have bFixed := otherFixed hb (by omega)
      have br : b.z < r := by
        by_cases low : b.z < r
        · exact low
        have live := ((occupied_iff _ _ _).mp hb).2
        have front := rawFrontOfLive yHalf b live
        have eta : (⟨b.z,b.q⟩ : Site 4) = b := by cases b; rfl
        exact (live (eta ▸ newEmpty b.z (by omega) bs b.q front)).elim
      simpa only [show b ∈ (stationaryGroups (adhesionGroups new H)).flatten from bFixed,ite_true,target,eq] using br
    · have eq : p.z = s := Classical.byContradiction fun neq => moving (otherFixed hp neq)
      have rPos : 0 < r := by simpa [target,eq] using positive
      obtain ⟨col,front,floor⟩ := half_pair_stationary_floor x half stable rFit rPos row
      let u : Site 4 := ⟨s,col⟩
      let b : Site 4 := ⟨r-1,col⟩
      have uOcc : u ∈ occupied new H := (occupied_iff _ _ _).mpr ⟨sFit,by simp [u,newRow col front]⟩
      have pu := rawFrontOfLive yHalf p ((occupied_iff _ _ _).mp hp).2
      have pEta : p = (⟨s,p.q⟩ : Site 4) := by cases p; cases eq; rfl
      have touch : u = p ∨ connected new u p = true := by
        by_cases matchCol : col = p.q
        · exact Or.inl ((congrArg (Site.mk s) matchCol).trans pEta.symm)
        · apply Or.inr
          rw [pEta]
          exact four_half_row_connected new .front s col p.q matchCol front pu
            (by simp [newRow col front]) (by simp [newRow p.q pu])
            (by simp [newRow col front]) (by simp [newRow p.q pu])
      have blo : b.z < r := by change r-1 < r; omega
      have bOcc : b ∈ occupied new H := (occupied_iff _ _ _).mpr
        ⟨by change r-1 < H; omega,(same (p := b) (show b.z ≠ r by omega) (show b.z ≠ s by omega)).symm ▸ floor⟩
      have bFixed := otherFixed bOcc (by omega)
      refine ⟨u,uOcc,pairFalls col front,eq.symm,touch,b,bOcc,rfl,by change r-1 < s; omega,?_⟩
      simp [fixed] at bFixed
      simp [b,target,eq,bFixed,Nat.sub_add_cancel rPos]
  have source (p : Site 4) (live : p ∈ occupied new H) :
      ∃ d, (d,p) ∈ settlement new H [] ∧ raw d = new p := by
    by_cases eq : p.z = s
    · have keep := rawFrontOfLive yHalf p ((occupied_iff _ _ _).mp live).2
      have pEta : p = (⟨s,p.q⟩ : Site 4) := by cases p; cases eq; rfl
      refine ⟨⟨r,p.q⟩,pEta.symm ▸ pair p.q keep,(row p.q keep).trans ?_⟩
      exact pEta.symm ▸ (newRow p.q keep).symm
    · obtain ⟨g,mem,inside⟩ := List.mem_flatten.mp (otherFixed live eq)
      have noR : p.z ≠ r := by
        intro sameRow
        have keep := rawFrontOfLive yHalf p ((occupied_iff _ _ _).mp live).2
        have eta : p = (⟨r,p.q⟩ : Site 4) := by cases p; cases sameRow; rfl
        exact ((occupied_iff _ _ _).mp live).2 (eta.symm ▸ newEmpty r (Nat.le_refl _) rLt p.q keep)
      exact ⟨p,settlement_keeps_fixed new H [] (by simpa [removeBroken] using mem) inside,(same noR eq).symm⟩
  change spatialF y = x
  funext z q
  let d : Site 4 := ⟨z.val,q⟩
  have oldRead : raw d = x z q := by simp [raw,d,Grid.raw,z.isLt]
  have outRead : Grid.raw .empty (spatialF y) d = spatialF y z q := by simp [d,Grid.raw,z.isLt]
  rw [← oldRead,← outRead]
  by_cases old : raw d = .empty
  · rw [old]
    by_cases empty : Grid.raw .empty (spatialF y) d = .empty
    · exact empty
    · obtain ⟨p,lands⟩ := spatialF_has_origin y ((occupied_iff _ _ _).mpr ⟨z.isLt,empty⟩)
      obtain ⟨e,chosen,read⟩ := source p (settlement_preserves_occupied_source new H lands)
      have sameDest := settlement_unique_destination new H [] lands chosen
      exact (spatialF_read_origin y lands).2.trans ((sameDest.symm ▸ read).symm.trans old)
  · have live : d ∈ occupied raw H := (occupied_iff _ _ _).mpr ⟨z.isLt,old⟩
    by_cases atR : z.val = r
    · have front := rawFrontOfLive half d old
      have eq : d = (⟨r,q⟩ : Site 4) := congrArg (fun z => Site.mk z q) atR
      rw [eq]
      exact (spatialF_read_origin y (pair q front)).2.trans ((newRow q front).trans (row q front).symm)
    · have dU : d ∈ U := List.mem_filter.mpr ⟨live,by simpa [d] using atR⟩
      obtain ⟨g,hg,inside⟩ := List.mem_flatten.mp (uFixed dU)
      have hit := settlement_keeps_fixed new H [] (by simpa [removeBroken] using hg) inside
      exact (spatialF_read_origin y hit).2.trans (uRead dU).2

/-- The geometrically selected lift needs only the column check once the
target is stable and the lifted row lies inside an empty band. -/
theorem halfCB_accepts_of_inverse_lift {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (cb : HalfCB x) {r s : Nat} (rLt : r < s) (sFit : s < H)
    (row : ∀ q, Side.front.keeps q = true → Grid.raw .empty x ⟨r,q⟩ = .N)
    (band : ∀ z, r < z → z ≤ s → ∀ q, Side.front.keeps q = true → Grid.raw .empty x ⟨z,q⟩ = .empty)
    (selected : liftedPair x = some (liftOrdinaryPair x r s))
    (valid : pairB (liftOrdinaryPair x r s) = true) : acceptsHalfArb x = true := by
  have stable := halfCB_stable x cb
  have settles := half_lift_resettles_of_stable x (halfCB_standardHalf x cb) stable rLt sFit row band
  apply (acceptsHalfArb_iff x).mpr
  refine ⟨stable,spatialMake_implies_A x (halfCB_spatialMake x cb),?_⟩
  by_cases direct : pairB x = true
  · simp [pairPreimage,direct]
  · have failed : pairB x = false := Bool.eq_false_iff.mpr direct
    have check := (sameGrid_iff _ _).mpr settles
    simp [pairPreimage,failed,selected,valid,check]

/-- Erase just the crystals that would shatter on the first move. Ordinary
cells and pins stay in their original sites. -/
def eraseMovingCrystals (x : Skeleton c) : Skeleton c := fun z q =>
  if x z q == .C && !(fixedSites x).contains ⟨z.val,q⟩ then .empty else x z q

/-- Erasure keeps the stationary crystals and preserves their original sites. -/
theorem eraseMovingCrystals_crystal_iff (x : Skeleton c) (z : Fin c.H) (q : Fin c.n) :
    eraseMovingCrystals x z q = .C ↔ x z q = .C ∧ spatialF x z q = .C := by
  let p : Site c.n := ⟨z.val,q⟩
  by_cases c0 : x z q = .C
  · have live : p ∈ occupied (Grid.raw .empty x) c.H := (occupied_iff _ _ _).mpr
      ⟨z.isLt,by simp [p,Grid.raw,z.isLt,c0]⟩
    obtain ⟨g,hg,hp⟩ := adhesionGroups_cover _ _ live
    have keep : p ∈ fixedSites x ↔ g ∈ stationaryGroups (adhesionGroups (Grid.raw .empty x) c.H) := by
      constructor
      · intro mem
        obtain ⟨h,hh,pH⟩ := List.mem_flatten.mp mem
        have eq := adhesionGroups_eq_of_shared _ _ hg (stationaryGroups_subset _ hh) hp pH
        exact eq.symm ▸ hh
      · exact fun stationary => List.mem_flatten.mpr ⟨g,stationary,hp⟩
    rw [half_preimage_crystal_retained_iff x z q c0 hg hp,← keep]
    change (if x z q == .C && !(fixedSites x).contains p then .empty else x z q) = .C ↔ _
    by_cases fixed : p ∈ fixedSites x <;> simp [fixed,c0]
  · simp [eraseMovingCrystals,c0,show (x z q == Role.C) = false from Bool.eq_false_iff.mpr (fun h => c0 (beq_iff_eq.mp h))]

private theorem find_last_row (test : Nat → Bool) (bound r : Nat) (fits : r < bound)
    (hit : test r = true) (above : ∀ z, r < z → z < bound → test z = false) :
    ((List.range bound).reverse).find? test = some r := by
  induction bound with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.reverse_append]
    by_cases eq : r = n
    · subst r; simp [hit]
    · have h : test n = false := above n (by omega) (by omega)
      simpa [h] using ih (by omega) (fun z lo hi => above z lo (by omega))

private theorem highestCrystal_of_maximum (col : Fin H → Role) (peak : Fin H)
    (crystal : col peak = .C) (maximal : ∀ z, col z = .C → z.val ≤ peak.val) :
    highestCrystal col = some peak := by
  induction H with
  | zero => exact Fin.elim0 peak
  | succ H ih =>
    unfold highestCrystal
    rw [List.finRange_succ_last, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.find?_cons]
    by_cases top : col (Fin.last H) = .C
    · have eq : Fin.last H = peak := Fin.ext (by simpa using maximal _ top |> Nat.le_antisymm (Nat.le_of_lt_succ peak.isLt) |> Eq.symm)
      simp [eq, crystal]
    · have below : peak.val < H := by
        apply Classical.byContradiction
        intro h
        have eq : Fin.last H = peak := Fin.ext (by simp; omega)
        exact top (eq ▸ crystal)
      let i : Fin H := ⟨peak.val,below⟩
      have same : i.castSucc = peak := rfl
      have found := ih (fun z => col z.castSucc) i (same ▸ crystal)
        (fun z hc => maximal z.castSucc hc)
      unfold highestCrystal at found
      have absent : (col (Fin.last H) == Role.C) = false := Bool.eq_false_iff.mpr (fun h => top (beq_iff_eq.mp h))
      simp only [absent, ← List.map_reverse, List.find?_map]
      change Option.map Fin.castSucc ((List.finRange H).reverse.find? fun z => col z.castSucc == .C) = some peak
      rw [found]
      exact congrArg some same

private theorem stationary_group_in_settlement (x : Skeleton c)
    {g : Group c.n} (fixed : g ∈ stationaryGroups (adhesionGroups (Grid.raw .empty x) c.H))
    {a : Site c.n} (ha : a ∈ g) :
    ∃ h ∈ adhesionGroups (Grid.raw .empty (spatialF x)) c.H, ∀ p ∈ g, p ∈ h := by
  let raw := Grid.raw .empty x
  let settled := Grid.raw .empty (spatialF x)
  have hg := stationaryGroups_subset _ fixed
  have kept (p) (hp : p ∈ g) := spatialF_fixed_site x (List.mem_flatten.mpr ⟨g, fixed, hp⟩)
  obtain ⟨h, hh, anchor⟩ := adhesionGroups_cover settled c.H (kept a ha).1
  refine ⟨h, hh, fun p hp => ?_⟩
  have path := adhesionGroups_connectedIn raw c.H hg hp ha
  have transport {b : Site c.n} (route : ConnectedIn (occupied raw c.H) (connected raw) b a) :
      b ∈ g ∧ ConnectedIn (occupied settled c.H) (connected settled) b a := by
    induction route with
    | @seed b _ sel =>
      have eq := of_decide_eq_true sel
      subst b
      exact ⟨ha, .seed (kept a ha).1 (by simp)⟩
    | @step b d live edge tail ih =>
      have hb := adhesionGroups_closed raw c.H hg ha (.step live edge tail)
      have link : connected settled b d = true := by
        have eb : settled b = raw b := (kept b hb).2
        have ed : settled d = raw d := (kept d ih.1).2
        simpa only [connected, eb, ed] using edge
      exact ⟨hb, .step (kept b hb).1 link ih.2⟩
  exact adhesionGroups_closed settled c.H hh anchor (transport path).2

/-- The executable selector lifts the row given by the lower peak's group
bottom and the empty band directly below it. -/
theorem liftedPair_eq_of_geometry {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    {h0 h1 : Fin H} (left : highestCrystal (columnProfile x 0) = some h0)
    (right : highestCrystal (columnProfile x 1) = some h1) (different : h0.val ≠ h1.val)
    {g : Group 4} (group : g ∈ adhesionGroups (Grid.raw .empty x) H)
    (contains : (if h0.val < h1.val then (⟨h0.val,0⟩ : Site 4) else ⟨h1.val,1⟩) ∈ g)
    {r s : Nat} (rLt : r < s) (bottom : ∃ p ∈ g, p.z = s+1) (minimum : ∀ p ∈ g, s+1 ≤ p.z)
    (row : ∀ q, Side.front.keeps q = true → Grid.raw .empty x ⟨r,q⟩ = .N)
    (band : ∀ z, r < z → z ≤ s → ∀ q, Side.front.keeps q = true → Grid.raw .empty x ⟨z,q⟩ = .empty) :
    liftedPair x = some (liftOrdinaryPair x r s) := by
  let raw := Grid.raw Role.empty x
  let p : Site 4 := if h0.val < h1.val then ⟨h0.val,0⟩ else ⟨h1.val,1⟩
  let q0 : Fin 4 := 0
  let q1 : Fin 4 := 1
  have front0 : Side.front.keeps q0 = true := rfl
  have front1 : Side.front.keeps q1 = true := rfl
  have picked : ((adhesionGroups raw H).find? (·.contains p)) = some g := by
    cases found : (adhesionGroups raw H).find? (·.contains p) with
    | none =>
      exact (List.find?_eq_none.mp found g group (by simpa using contains)).elim
    | some h =>
      have mem : p ∈ h := by
        have hit : h.contains p = true := List.find?_some (p := fun h : Group 4 => h.contains p) found
        simpa using hit
      rw [adhesionGroups_eq_of_shared raw H (List.mem_of_find?_eq_some found) group mem contains]
  have minRow : (g.map Site.z).min? = some (s+1) := by
    apply List.min?_eq_some_iff.mpr
    obtain ⟨p,mem,atBottom⟩ := bottom
    refine ⟨List.mem_map.mpr ⟨p,mem,atBottom⟩,?_⟩
    intro z hz
    obtain ⟨u,hu,eq⟩ := List.mem_map.mp hz
    exact eq ▸ minimum u hu
  let test := fun z => raw ⟨z,q0⟩ != .empty || raw ⟨z,q1⟩ != .empty
  have last := find_last_row test (s+1) r (by omega) (by simp [test,raw,row q0 front0])
    (fun z low high => by simp [test,raw,band z low (by omega) q0 front0,band z low (by omega) q1 front1])
  have a : Grid.raw .empty x ⟨r,0⟩ = .N := row q0 front0
  have b : Grid.raw .empty x ⟨r,1⟩ = .N := row q1 front1
  have c : Grid.raw .empty x ⟨s,0⟩ = .empty := band s rLt (Nat.le_refl _) q0 front0
  have d : Grid.raw .empty x ⟨s,1⟩ = .empty := band s rLt (Nat.le_refl _) q1 front1
  have hit : ((List.range (s+1)).reverse).find? (fun z => Grid.raw .empty x ⟨z,0⟩ != .empty || Grid.raw .empty x ⟨z,1⟩ != .empty) = some r := last
  have pick : (adhesionGroups (Grid.raw .empty x) H).find? (fun h => h.contains
      (if h0.val < h1.val then ⟨h0.val,0⟩ else ⟨h1.val,1⟩)) = some g := picked
  simp only [liftedPair, left, right, Option.bind_eq_bind, Option.bind_some, different, ite_false,
    pick, minRow, hit, Nat.add_sub_cancel, a,b,c,d, beq_self_eq_true, Bool.and_true]
  exact ite_eq_left (by simp; omega)

/-- With all crystals retained, the lower peak identifies the same fixed
group after settlement and the selector recovers the original doublet. -/
theorem liftedPair_eq_of_doubletWitness {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (half : StandardHalf x) (pinPrefix : Q x) (retains : CrystalRetaining x)
    {r s : Nat} {g : Group 4} (w : HalfDoubletWitness x r s g) :
    liftedPair (spatialF x) = some (liftOrdinaryPair (spatialF x) r s) := by
  let raw := Grid.raw .empty x
  let out := Grid.raw .empty (spatialF x)
  have front0 : Side.front.keeps (0 : Fin 4) = true := rfl
  have front1 : Side.front.keeps (1 : Fin 4) = true := rfl
  obtain ⟨q,hq⟩ := w.bottom
  obtain ⟨u,lo,hi,ring⟩ := half_moving_doublet_internal_pin_ring x half w.falls w.row
    (w.ordinary 0 front0) (w.ordinary 1 front1) w.stationary hq w.both
  obtain ⟨h,hh,inside⟩ := stationary_group_in_settlement x w.stationary hq
  have blank (k : Fin 4) : out ⟨s,k⟩ = .empty := by
    by_cases kept : Side.front.keeps k = true
    · exact w.emptyBand s w.falls (Nat.le_refl s) k kept
    · have outside : 2 ≤ k.val := by
        have fact : ∀ k : Fin 4, Side.front.keeps k ≠ true → 2 ≤ k.val := by decide +kernel
        exact fact k kept
      apply Classical.byContradiction
      intro live
      have fit : s < H := by
        apply Classical.byContradiction
        exact fun hf => live (by simp [out, Grid.raw, hf])
      obtain ⟨src, origin⟩ := spatialF_has_origin x ((occupied_iff _ _ _).mpr ⟨fit,live⟩)
      have col := settlement_column raw H [] origin
      have nonempty := (occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ origin)
      exact nonempty.2 (by simpa [raw, Grid.raw, nonempty.1, ← col] using half.2 ⟨src.z,nonempty.1⟩ k outside)
  have bottom : ∃ p ∈ h, p.z = s+1 := ⟨⟨s+1,q⟩, inside _ hq, rfl⟩
  have min : ∀ p ∈ h, s+1 ≤ p.z := by
    intro p hp
    apply Classical.byContradiction
    intro high
    have ne : p.z ≠ s := by
      intro eq
      have live := ((occupied_iff _ _ _).mp (adhesionGroups_occupied out H hh hp)).2
      rcases p with ⟨z,k⟩
      change z = s at eq
      subst z
      exact live (blank k)
    have lt : p.z < s := by omega
    have impossible := (adhesionGroup_gap out H s blank hh hp (inside _ hq)).mp lt
    change s+1 < s at impossible
    omega
  have peak (k : Fin 4) (z : Nat) (top : HighestCrystalRaw raw H k z) :
      highestCrystal (columnProfile (spatialF x) k) = some ⟨z,top.1⟩ := by
    apply highestCrystal_of_maximum
    · have survived := (raw_crystal_preserved x retains ⟨z,k⟩).mpr top.2.1
      simpa [columnProfile, out, Grid.raw, top.1] using survived
    · intro j jc
      apply top.2.2 j.val j.isLt
      exact (raw_crystal_preserved x retains ⟨j.val,k⟩).mp (by simpa [columnProfile,Grid.raw,j.isLt] using jc)
  have landed (k : Fin 4) (front : Side.front.keeps k = true) : out ⟨r,k⟩ = .N :=
    (spatialF_read_origin x (w.row k front)).2.trans (w.ordinary k front)
  have hu : u = 0 ∨ u = 1 := by
    have fact : ∀ k : Fin 4, Side.front.keeps k = true → k = 0 ∨ k = 1 := by decide +kernel
    exact fact u ring.front
  rcases hu with eq | eq
  · subst u
    obtain ⟨a,b,topA,topB,low,member⟩ := halfInternalPinRing_lower_peak x half pinPrefix
      (stationaryGroups_subset _ w.stationary) ring 1 front1 (by decide)
    exact liftedPair_eq_of_geometry _ (peak _ _ topA) (peak _ _ topB) (Nat.ne_of_lt low)
      hh (by simpa [low] using inside _ member) w.falls bottom min landed w.emptyBand
  · subst u
    obtain ⟨b,a,topB,topA,low,member⟩ := halfInternalPinRing_lower_peak x half pinPrefix
      (stationaryGroups_subset _ w.stationary) ring 0 front0 (by decide)
    exact liftedPair_eq_of_geometry _ (peak _ _ topA) (peak _ _ topB) (Nat.ne_of_gt low)
      hh (by simpa [Nat.not_lt_of_ge (Nat.le_of_lt low)] using inside _ member) w.falls bottom min landed w.emptyBand

private theorem erasing_preserves_group (raw new : Raw n Role) (height : Nat)
    (erased : ∀ p, new p ≠ .empty → new p = raw p)
    {g : Group n} (hg : g ∈ adhesionGroups raw height)
    (kept : ∀ p ∈ g, new p = raw p) {a : Site n} (ha : a ∈ g) :
    g ∈ adhesionGroups new height := by
  have unchanged (p) (hp : p ∈ g) : p ∈ occupied new height := by
    obtain ⟨fit, live⟩ := (occupied_iff _ _ _).mp (adhesionGroups_occupied raw height hg hp)
    exact (occupied_iff _ _ _).mpr ⟨fit, by simpa [kept p hp] using live⟩
  obtain ⟨h, hh, ah⟩ := adhesionGroups_cover new height (unchanged a ha)
  have forward {p} (path : ConnectedIn (occupied raw height) (connected raw) p a) :
      p ∈ g ∧ ConnectedIn (occupied new height) (connected new) p a := by
    induction path with
    | @seed b _ eq =>
      have same := of_decide_eq_true eq
      subst b
      exact ⟨ha, .seed (unchanged a ha) (by simp)⟩
    | @step b d live edge tail ih =>
      have mem := adhesionGroups_closed raw height hg ha (.step live edge tail)
      have link : connected new b d = true := by simpa only [connected, kept b mem, kept d ih.1] using edge
      exact ⟨mem, .step (unchanged b mem) link ih.2⟩
  have backward {p} (path : ConnectedIn (occupied new height) (connected new) p a) :
      ConnectedIn (occupied raw height) (connected raw) p a := by
    have still (b) (live : b ∈ occupied new height) : b ∈ occupied raw height := by
      obtain ⟨fit, hb⟩ := (occupied_iff _ _ _).mp live
      exact (occupied_iff _ _ _).mpr ⟨fit, erased b hb ▸ hb⟩
    induction path with
    | seed live eq => exact .seed (still _ live) eq
    | @step b d live edge tail ih =>
      have eB := erased b ((occupied_iff _ _ _).mp live).2
      have eD := erased d ((occupied_iff _ _ _).mp (reaches_domain tail)).2
      have link : connected raw b d = true := by simpa only [connected, eB, eD] using edge
      exact .step (still _ live) link ih
  have member (p : Site n) : p ∈ g ↔ p ∈ h := by
    constructor
    · intro hp
      exact adhesionGroups_closed new height hh ah (forward (adhesionGroups_connectedIn raw height hg hp ha)).2
    · intro hp
      exact adhesionGroups_closed raw height hg ha (backward (adhesionGroups_connectedIn new height hh hp ah))
  have canonical (x : Raw n Role) (u : Group n) (hu : u ∈ adhesionGroups x height) :
      u = (sites n height).filter (fun p => decide (p ∈ u)) := by
    obtain ⟨b, _, eq⟩ := components_seed _ _ hu
    have repr : u = reach (occupied x height) (connected x) (fun p => decide (p = b)) := eq
    have filter : u = (occupied x height).filter (fun p => decide (p ∈ u)) := by
      simp only [repr]
      exact reach_canonical _ _ _
    conv => lhs; rw [filter]
    rw [occupied, List.filter_filter]
    apply List.filter_congr
    intro p _
    by_cases hp : p ∈ u
    · have live := ((occupied_iff _ _ _).mp (adhesionGroups_occupied x height hu hp)).2
      have nonempty : (x p != Role.empty) = true := by simpa using live
      simp [hp, nonempty]
    · simp [hp]
  have eq : g = h := by
    conv => lhs; rw [canonical raw g hg]
    conv => rhs; rw [canonical new h hh]
    exact List.filter_congr (fun p _ => by simp [member p])
  exact eq ▸ hh

private theorem erase_moving_raw (x : Skeleton c) (p : Site c.n) :
    Grid.raw .empty (eraseMovingCrystals x) p =
      if Grid.raw .empty x p == .C && !(fixedSites x).contains p then .empty else Grid.raw .empty x p := by
  rcases p with ⟨z,q⟩
  by_cases fit : z < c.H <;> simp [Grid.raw, eraseMovingCrystals, fit]

/-- Erasing crystals outside the stationary groups preserves precisely the stationary sites. -/
theorem eraseMovingCrystals_fixedSites (x : Skeleton c) (p : Site c.n) :
    p ∈ fixedSites (eraseMovingCrystals x) ↔ p ∈ fixedSites x := by
  let raw := Grid.raw .empty x
  let new := Grid.raw .empty (eraseMovingCrystals x)
  let oldFixed := stationaryGroups (adhesionGroups raw c.H)
  let newFixed := stationaryGroups (adhesionGroups new c.H)
  have unchanged (b : Site c.n) (live : new b ≠ .empty) : new b = raw b := by
    change Grid.raw .empty (eraseMovingCrystals x) b ≠ .empty at live
    change Grid.raw .empty (eraseMovingCrystals x) b = Grid.raw .empty x b
    rw [erase_moving_raw] at live ⊢
    split at live
    · contradiction
    · rename_i notErased
      exact ite_eq_right (fun h => (notErased h).elim)
  have keep (b : Site c.n) (fixed : b ∈ oldFixed.flatten) : new b = raw b := by
    change b ∈ fixedSites x at fixed
    change Grid.raw .empty (eraseMovingCrystals x) b = Grid.raw .empty x b
    simp [erase_moving_raw, fixed]
  have sameGroups (g : Group c.n) (fixed : g ∈ oldFixed) (a : Site c.n) (ha : a ∈ g) :
      g ∈ adhesionGroups new c.H :=
    erasing_preserves_group raw new c.H unchanged (stationaryGroups_subset _ fixed)
      (fun b hb => keep b (List.mem_flatten.mpr ⟨g, fixed, hb⟩)) ha
  have inhabited (g : Group c.n) (fixed : g ∈ oldFixed) : ∃ a ∈ g, True := by
    obtain ⟨a, ha, eq⟩ := components_seed _ _ (stationaryGroups_subset _ fixed)
    exact ⟨a, eq ▸ ((reach_iff _ _ _ _).mpr (.seed ha (by simp))), trivial⟩
  have forward : ∀ g ∈ oldFixed, g ∈ newFixed := by
    apply stationaryGroups_greatest (adhesionGroups new c.H) oldFixed
    · intro g hg
      obtain ⟨a,ha,_⟩ := inhabited g hg
      exact sameGroups g hg a ha
    · exact fun _ hg => stationaryGroups_supported _ hg
  change p ∈ newFixed.flatten ↔ p ∈ oldFixed.flatten
  refine ⟨?_, fun hp => ?_⟩
  · have back (z : Nat) : ∀ b : Site c.n, b.z = z → b ∈ newFixed.flatten → b ∈ oldFixed.flatten := by
      induction z using Nat.strongRecOn with
      | ind z ih =>
        intro b level hb
        obtain ⟨h, hh, bh⟩ := List.mem_flatten.mp hb
        have hg := stationaryGroups_subset _ hh
        have shared (a : Site c.n) (ah : a ∈ h) (af : a ∈ oldFixed.flatten) : b ∈ oldFixed.flatten := by
          obtain ⟨g, hg, ag⟩ := List.mem_flatten.mp af
          have eq := adhesionGroups_eq_of_shared new c.H (sameGroups g hg a ag) (stationaryGroups_subset _ hh) ag ah
          exact List.mem_flatten.mpr ⟨g, hg, eq ▸ bh⟩
        by_cases hasCrystal : ∃ a ∈ h, new a = .C
        · obtain ⟨a, ah, crystal⟩ := hasCrystal
          have af : a ∈ fixedSites x := by
            change Grid.raw .empty (eraseMovingCrystals x) a = .C at crystal
            rw [erase_moving_raw] at crystal
            by_cases fixed : a ∈ fixedSites x
            · exact fixed
            · by_cases c0 : Grid.raw .empty x a = .C
              · simp [fixed, c0] at crystal
              · simp [fixed, c0] at crystal
          exact shared a ah af
        have same := adhesionGroup_layer_of_no_crystal new c.H hg
          (fun a ha ca => hasCrystal ⟨a,ha,ca⟩)
        rcases stationaryGroups_supported _ hh with ground | ⟨lower, hl, _, support⟩
        · obtain ⟨a, ah, atGround⟩ := List.any_eq_true.mp ground
          have live := (occupied_iff _ _ _).mp (adhesionGroups_occupied new c.H hg ah)
          obtain ⟨g, hg, ag⟩ := adhesionGroups_cover raw c.H
            ((occupied_iff _ _ _).mpr ⟨live.1, unchanged a live.2 ▸ live.2⟩)
          exact shared a ah (List.mem_flatten.mpr ⟨g, stationaryGroups_ground _ hg
            (List.any_eq_true.mpr ⟨a,ag,atGround⟩), ag⟩)
        · obtain ⟨a, ah, below⟩ := List.any_eq_true.mp support
          obtain ⟨d, dl, edge⟩ := List.any_eq_true.mp below
          obtain ⟨col, height⟩ := Bool.and_eq_true_iff.mp edge
          have colEq : a.q = d.q := beq_iff_eq.mp col
          have above : a.z = d.z + 1 := beq_iff_eq.mp height
          have aLevel := same a ah b bh
          have df := ih d.z (by omega) d rfl (List.mem_flatten.mpr ⟨lower,hl,dl⟩)
          have live := (occupied_iff _ _ _).mp (adhesionGroups_occupied new c.H hg ah)
          have ao : a ∈ occupied raw c.H := (occupied_iff _ _ _).mpr ⟨live.1, unchanged a live.2 ▸ live.2⟩
          have eq : (⟨d.z+1,d.q⟩ : Site c.n) = a := by cases a; simp_all
          exact shared a ah (eq ▸ stationary_cell_above raw c.H d.z d.q (by cases d; exact df) (eq.symm ▸ ao))
    exact back p.z p rfl
  · obtain ⟨g,hg,hp⟩ := List.mem_flatten.mp hp
    exact List.mem_flatten.mpr ⟨g,forward g hg,hp⟩

/-- After erasure every remaining crystal is stationary in the new input. -/
theorem eraseMovingCrystals_retains (x : Skeleton c) : CrystalRetaining (eraseMovingCrystals x) := by
  intro z q crystal
  let y := eraseMovingCrystals x
  let p : Site c.n := ⟨z.val,q⟩
  have inRaw : Grid.raw .empty y p = .C := by simpa [y,p,Grid.raw,z.isLt] using crystal
  have old : p ∈ fixedSites x := by
    rw [show Grid.raw .empty y p = Grid.raw .empty (eraseMovingCrystals x) p from rfl, erase_moving_raw] at inRaw
    by_cases hp : p ∈ fixedSites x
    · exact hp
    · by_cases role : Grid.raw .empty x p = .C <;> simp [hp,role] at inRaw
  have read := (spatialF_fixed_site y ((eraseMovingCrystals_fixedSites x p).mpr old)).2
  have settled := read.trans (show Grid.raw .empty y p = .C by simpa [y,p,Grid.raw,z.isLt] using crystal)
  simpa [p,Grid.raw,z.isLt] using settled

-- Use the imported settlement helpers while keeping the upstream module intact.
local macro "physics%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.Physics 0 |>.str "TMAM") n.getId.toString)

private theorem components_congr_on_sites (domain : Group n) (a b : Site n → Site n → Bool)
    (same : ∀ p ∈ domain, ∀ q ∈ domain, a p q = b p q) :
    (physics% components) domain a = (physics% components) domain b := by
  have path {edge next : Site n → Site n → Bool}
      (links : ∀ p ∈ domain, ∀ q ∈ domain, edge p q = next p q) {seed p : Site n}
      (route : ConnectedIn domain edge p seed) : ConnectedIn domain next p seed := by
    induction route with
    | seed live selected => exact .seed live selected
    | step live link tail ih => exact .step live ((links _ live _ (reaches_domain tail)) ▸ link) ih
  have comp (seed : Site n) : reach domain a (fun p => decide (p = seed)) =
      reach domain b (fun p => decide (p = seed)) := by
    conv => lhs; rw [reach_canonical]
    conv => rhs; rw [reach_canonical]
    apply List.filter_congr
    intro p _
    simp only [decide_eq_decide, reach_iff]
    exact ⟨path same, path (fun p hp q hq => (same p hp q hq).symm)⟩
  have run (xs : Group n) (inside : ∀ p ∈ xs, p ∈ domain) (acc : List (Group n)) :
      xs.foldl (fun gs seed => if gs.any (·.contains seed) then gs else
        gs ++ [(physics% component) domain a seed]) acc =
      xs.foldl (fun gs seed => if gs.any (·.contains seed) then gs else
        gs ++ [(physics% component) domain b seed]) acc := by
    induction xs generalizing acc with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.foldl_cons]
      change ps.foldl _ (if acc.any (·.contains p) then acc else acc ++ [reach domain a (fun q => decide (q = p))]) =
        ps.foldl _ (if acc.any (·.contains p) then acc else acc ++ [reach domain b (fun q => decide (q = p))])
      rw [comp]
      exact ih (fun q hq => inside q (List.mem_cons_of_mem p hq)) _
  exact run domain (fun _ h => h) []

private theorem foldl_max_sites_le (weight : Site n → Nat) (xs : Group n) (start cap : Nat) :
    xs.foldl (fun top p => max top (weight p)) start ≤ cap ↔
      start ≤ cap ∧ ∀ p ∈ xs, weight p ≤ cap := by
  induction xs generalizing start with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, ih, Nat.max_le, List.mem_cons]
    grind

private theorem land_fixed_membership {a b : Group n} (same : ∀ p, p ∈ a ↔ p ∈ b)
    (placed : List (Site n × Site n)) (block : Group n) :
    (physics% land) a placed block = (physics% land) b placed block := by
  cases block with
  | nil => rfl
  | cons p rest =>
    let xs := p :: rest
    have landEq : (physics% landingHeight) xs a placed p.z =
        (physics% landingHeight) xs b placed p.z := by
      let weight := fun u : Site n => if xs.any (·.q == u.q) then u.z + 1 else 0
      let floors := (placed.filter (fun origin => origin.2.z < p.z)).map Prod.fst
      let as := a.filter (·.z < p.z) ++ floors
      let bs := b.filter (·.z < p.z) ++ floors
      have members (u : Site n) : u ∈ as ↔ u ∈ bs := by simp [as,bs,same u]
      have sameCap (cap : Nat) :
          as.foldl (fun top u => max top (weight u)) 0 ≤ cap ↔
          bs.foldl (fun top u => max top (weight u)) 0 ≤ cap := by
        simp only [foldl_max_sites_le, members]
      have eq := Nat.le_antisymm ((sameCap _).mpr (Nat.le_refl _)) ((sameCap _).mp (Nat.le_refl _))
      have normalize (top : Nat) (u : Site n) :
          (if xs.any (·.q == u.q) then max top (u.z + 1) else top) = max top (weight u) := by
        simp only [weight]; split <;> simp
      change as.foldl (fun top u => if xs.any (·.q == u.q) then max top (u.z + 1) else top) 0 =
        bs.foldl (fun top u => if xs.any (·.q == u.q) then max top (u.z + 1) else top) 0
      simpa only [← normalize] using eq
    change placed ++ xs.map (fun u => (⟨(physics% landingHeight) xs a placed p.z,u.q⟩,u)) =
      placed ++ xs.map (fun u => (⟨(physics% landingHeight) xs b placed p.z,u.q⟩,u))
    rw [landEq]

private theorem erase_moving_settlement (x : Skeleton c) (d p : Site c.n) :
    (d,p) ∈ settlement (Grid.raw .empty (eraseMovingCrystals x)) c.H [] ↔
      (d,p) ∈ settlement (Grid.raw .empty x) c.H [] := by
  let a := Grid.raw .empty x
  let b := Grid.raw .empty (eraseMovingCrystals x)
  let fa := fixedSites x
  let fb := fixedSites (eraseMovingCrystals x)
  let active (raw : Raw c.n Role) (fixed : Group c.n) : Group c.n :=
    (occupied raw c.H).filter (fun u => !fixed.contains u && raw u != .C)
  have fixed (u : Site c.n) : u ∈ fb ↔ u ∈ fa := eraseMovingCrystals_fixedSites x u
  have erased (u : Site c.n) : b u = if a u == .C && !fa.contains u then .empty else a u := erase_moving_raw x u
  have activeEq : active b fb = active a fa := by
    unfold active occupied
    rw [List.filter_filter, List.filter_filter]
    apply List.filter_congr
    intro u _
    have fbEq : fb.contains u = fa.contains u := by simp only [List.contains_eq_mem, fixed u]
    rw [fbEq, erased]
    cases a u <;> cases fa.contains u <;> decide
  have reads (u : Site c.n) (hu : u ∈ active a fa) : b u = a u := by
    have nonC : a u ≠ .C := by simpa [bne_iff_ne] using (Bool.and_eq_true_iff.mp (List.mem_filter.mp hu).2).2
    have check : (a u == Role.C) = false := Bool.eq_false_iff.mpr (fun h => nonC (beq_iff_eq.mp h))
    simp [erased u,check]
  have blocks : (physics% movingLayers) b c.H fb =
      (physics% movingLayers) a c.H fa := by
    change (List.range c.H).flatMap (fun z => (physics% components)
      ((active b fb).filter (·.z == z)) (connected b)) = _
    rw [activeEq]
    congr 1
    funext z
    apply components_congr_on_sites
    intro u hu v hv
    simp only [connected, reads u (List.mem_filter.mp hu).1, reads v (List.mem_filter.mp hv).1]
  have landEq : (physics% land) fb = (physics% land) fa := by
    funext placed block
    exact land_fixed_membership fixed placed block
  change (d,p) ∈ (fb.map fun u => (u,u)) ++
    ((physics% movingLayers) b c.H fb).foldl ((physics% land) fb) [] ↔
    (d,p) ∈ (fa.map fun u => (u,u)) ++
    ((physics% movingLayers) a c.H fa).foldl ((physics% land) fa) []
  simp only [blocks,landEq,List.mem_append,List.mem_map,fixed]

/-- Deleting crystals that would shatter leaves the entire first settlement unchanged. -/
theorem spatialF_erase_moving_crystals (x : Skeleton c) :
    spatialF (eraseMovingCrystals x) = spatialF x := by
  funext z q
  let p : Site c.n := ⟨z.val,q⟩
  let y := eraseMovingCrystals x
  have read {s : Site c.n} (origin : (p,s) ∈ settlement (Grid.raw .empty x) c.H []) :
      spatialF y z q = spatialF x z q := by
    have left := (spatialF_read_origin y ((erase_moving_settlement x p s).mpr origin)).2
    have right := (spatialF_read_origin x origin).2
    have same : Grid.raw .empty y s = Grid.raw .empty x s := by
      rw [show Grid.raw .empty y s = Grid.raw .empty (eraseMovingCrystals x) s from rfl, erase_moving_raw]
      split
      · have live := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _
          ((erase_moving_settlement x p s).mpr origin))).2
        rw [erase_moving_raw] at live
        rename_i h
        exact False.elim (live (by simp only [h, ite_true]))
      · rfl
    have eq := left.trans (same.trans right.symm)
    simpa [p,Grid.raw,z.isLt] using eq
  by_cases existsOrigin : ∃ s, (p,s) ∈ settlement (Grid.raw .empty x) c.H []
  · obtain ⟨s,hs⟩ := existsOrigin
    exact read hs
  · have vacant (t : Skeleton c) (noOrigin : ¬ ∃ s, (p,s) ∈ settlement (Grid.raw .empty t) c.H []) :
        spatialF t z q = .empty := by
      apply Classical.byContradiction
      intro live
      exact noOrigin (spatialF_has_origin t ((occupied_iff _ _ _).mpr ⟨z.isLt,by
        simpa [p,Grid.raw,z.isLt] using live⟩))
    exact (vacant y (fun ⟨s,hs⟩ => existsOrigin ⟨s,(erase_moving_settlement x p s).mp hs⟩)).trans
      (vacant x existsOrigin).symm

/-- The landing row of the doublet cannot occupy the immediate cover of
a crystal with another crystal above it. -/
theorem half_doublet_landing_not_crystal_cover {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (valid : A x) (retains : CrystalRetaining x) {r s : Nat} {g : Group 4}
    (w : HalfDoubletWitness x r s g) {q : Fin 4} (front : Side.front.keeps q = true)
    {l u : Nat} (higher : l < u) (fit : u < H)
    (lowC : Grid.raw .empty (spatialF x) ⟨l,q⟩ = .C)
    (highC : Grid.raw .empty (spatialF x) ⟨u,q⟩ = .C) : r ≠ l+1 := by
  intro eq
  subst r
  let raw := Grid.raw .empty x
  have cL := (raw_crystal_preserved x retains ⟨l,q⟩).mp lowC
  have cU := (raw_crystal_preserved x retains ⟨u,q⟩).mp highC
  let a : Site 4 := ⟨l,q⟩
  let b : Site 4 := ⟨l+1,q⟩
  have bLive : raw b ≠ .empty := by
    intro blank
    have apart : l+1 < u := by
      by_cases eq : l+1 = u
      · have filled : raw b = .C := by simpa [b,eq] using cU
        exact False.elim (Role.noConfusion (blank.symm.trans filled))
      · omega
    have bridge := ((admissible_iff_column_rules x).mp valid).2.2.2
    exact (bridge q l u higher fit cL cU ⟨l+1,by omega,apart,blank⟩).1 blank
  obtain ⟨da,pa⟩ := all_sources_retained x retains (s := a)
    ((occupied_iff _ _ _).mpr ⟨by change l < H; omega, by change raw a ≠ .empty; rw [show raw a = .C from cL]; decide⟩)
  have same := settlement_crystal_fixed raw H [] pa (show raw a = .C from cL)
  subst da
  obtain ⟨db,pb⟩ := all_sources_retained x retains (s := b)
    ((occupied_iff _ _ _).mpr ⟨by change l+1 < H; omega,bLive⟩)
  have col : db.q = q := settlement_column raw H [] pb
  have upper := settlement_nonascending raw H [] pb
  have lower := settlement_ordered raw H [] _ pa _ pb rfl (show a.z < b.z by simp [a,b])
  have zEq : db.z = l+1 := by dsimp [a,b] at upper lower; omega
  have dbEq : db = b := by
    cases db
    simp_all [b]
  subst db
  have origin := settlement_unique_origin raw H [] pb (w.row q front)
  have height := congrArg Site.z origin
  have falls := w.falls
  change l+1 = s at height
  omega

/-! ### Deleting complete crystal runs

The pieces below are independent of the half-four acceptance scan. They isolate the frame
arithmetic of deleting one maximal run of crystals from a single column, together with the
invariants that survive the deletion.
Helpful existing API in this development:

* `CrystalFoot` and `collapse_preserves_crystalFoot` (RuleA.lean): the gap-foot
  invariant and its settlement frame lemma.
* `PinPrefix`/`Q` and `collapse_preserves_Q` (RuleA.lean): the pin-prefix invariant `Q`.
* `CrystalBridge`, `collapse_preserves_crystalBridge`, `pin_preserves_crystalBridge`,
  `cut_preserves_crystalBridge` (RuleA.lean): the bridge invariant that combines with `Q`.
* `eraseMovingCrystals`, `erase_moving_raw`, `eraseMovingCrystals_crystal_iff` and
  `eraseMovingCrystals_fixedSites` (this file): the existing concrete shatter erasure, i.e.
  the instance that a run deletion has to reproduce.
* `spatialF_erase_moving_crystals` (this file): crystal-free deletion leaves the first
  settlement untouched. -/

/-- Deletion only empties crystal sites and never splits a vertical crystal run. -/
structure CrystalRunDeletion (raw out : Raw n Role) : Prop where
  read : ∀ p, out p = raw p ∨ (raw p = .C ∧ out p = .empty)
  run : ∀ q z, raw ⟨z,q⟩ = .C → raw ⟨z+1,q⟩ = .C →
    (out ⟨z,q⟩ = .C ↔ out ⟨z+1,q⟩ = .C)

private theorem CrystalRunDeletion.keep {raw out : Raw n Role} (h : CrystalRunDeletion raw out)
    (p : Site n) (noncrystal : raw p ≠ .C) : out p = raw p :=
  (h.read p).resolve_right (fun bad => noncrystal bad.1)

private theorem CrystalRunDeletion.old_crystal {raw out : Raw n Role} (h : CrystalRunDeletion raw out)
    {p : Site n} (atOut : out p = .C) : raw p = .C := by
  rcases h.read p with eq | erased
  · exact eq ▸ atOut
  · exact erased.1

private theorem CrystalRunDeletion.foot {raw out : Raw n Role} (h : CrystalRunDeletion raw out)
    {q : Fin n} {z : Nat} (pos : 0 < z) (atOut : out ⟨z,q⟩ = .C) :
    out ⟨z-1,q⟩ = raw ⟨z-1,q⟩ := by
  by_cases c : raw ⟨z-1,q⟩ = .C
  · have next : z-1+1 = z := by omega
    have link := h.run q (z-1) c (next.symm ▸ h.old_crystal atOut)
    exact ((link).mpr (next.symm ▸ atOut)).trans c.symm
  · exact h.keep _ c

/-- Removing complete crystal runs preserves the ground pin prefix below every surviving crystal. -/
theorem crystalRunDeletion_pinPrefix {raw out : Raw n Role} (h : CrystalRunDeletion raw out)
    (good : PinPrefix raw H) : PinPrefix out H := by
  intro z fit q c y low pin t le
  have oldPin : raw ⟨y,q⟩ = .P := by
    rcases h.read ⟨y,q⟩ with eq | erased
    · exact eq ▸ pin
    · exact False.elim (Role.noConfusion (erased.2.symm.trans pin))
  have base := good z fit q (h.old_crystal c) y low oldPin t le
  exact (h.keep _ (by simp [base])).trans base

/-- Removing complete crystal runs preserves the nearest ordinary stop below a crystal foot. -/
theorem crystalRunDeletion_crystalLowerStop {raw out : Raw n Role} (h : CrystalRunDeletion raw out)
    (good : CrystalLowerStop raw H) : CrystalLowerStop out H := by
  intro z fit q c pos gap
  obtain ⟨t,lo,ordinary,spaces⟩ := good z fit q (h.old_crystal c) pos ((h.foot pos c).symm.trans gap)
  refine ⟨t,lo,(h.keep _ (by simp [ordinary])).trans ordinary,fun u low high => ?_⟩
  have blank := spaces u low high
  exact (h.keep _ (by simp [blank])).trans blank

private theorem halfGapTest_after_run_deletion {raw out : Raw 4 Role}
    (h : CrystalRunDeletion raw out) (q : Fin 4) (z : Nat)
    (good : out ⟨z,q⟩ = .C → halfGapTest raw H q z = true) : halfGapTest out H q z = true := by
  unfold halfGapTest
  split
  · rename_i gap
    obtain ⟨lower,blank⟩ := Bool.and_eq_true_iff.mp gap
    obtain ⟨pos,crystal⟩ := Bool.and_eq_true_iff.mp lower
    have zPos : 0 < z := of_decide_eq_true pos
    have c : out ⟨z,q⟩ = .C := beq_iff_eq.mp crystal
    have oldGap := (h.foot zPos c).symm.trans (beq_iff_eq.mp blank)
    have rawC := h.old_crystal c
    have prior := good c
    simp only [halfGapTest, pos, rawC, oldGap, beq_self_eq_true, Bool.and_true, ite_true] at prior
    let a := precedingCrystal raw q z
    let b := precedingCrystal out q z
    have oldSpec := precedingCrystal_spec raw q z
    have newSpec := precedingCrystal_spec out q z
    have before (t : Nat) (lo : a.all (· < t) = true) (fit : t < z) : b.all (· < t) = true := by
      cases found : b with
      | none => rfl
      | some v =>
        rw [show precedingCrystal out q z = some v from found] at newSpec
        have vC := h.old_crystal newSpec.2.1
        cases old : a with
        | none =>
          rw [show precedingCrystal raw q z = _ from old] at oldSpec
          exact (oldSpec _ newSpec.1 vC).elim
        | some u =>
          rw [show precedingCrystal raw q z = _ from old] at oldSpec
          have vu := oldSpec.2.2 _ newSpec.1 vC
          have ut : u < t := by simpa [old] using lo
          simpa [found] using (show v < t by omega)
    change (_ || _ || _) = true at prior ⊢
    rcases Bool.or_eq_true_iff.mp prior with pass | pass
    · rcases Bool.or_eq_true_iff.mp pass with triple | ground
      · apply Bool.or_eq_true_iff.mpr
        apply Or.inl
        apply Bool.or_eq_true_iff.mpr
        apply Or.inl
        obtain ⟨short,third⟩ := Bool.and_eq_true_iff.mp triple
        obtain ⟨fits,second⟩ := Bool.and_eq_true_iff.mp short
        have s := (h.run q z rawC (beq_iff_eq.mp second)).mp c
        have t := (h.run q (z+1) (beq_iff_eq.mp second) (beq_iff_eq.mp third)).mp s
        simp only [fits,s,t,beq_self_eq_true, Bool.and_true]
      · obtain ⟨noneA,live⟩ := Bool.and_eq_true_iff.mp ground
        change a.isNone = true at noneA
        have noA : a = none := by cases found : a <;> simp_all only [Option.isNone_none, Option.isNone_some, Bool.false_eq_true]
        have noB : b = none := by
          have earlier := before 0 (by simp [noA]) zPos
          cases found : b with
          | none => rfl
          | some v => simp [found] at earlier
        rw [show precedingCrystal raw q z = none from noA] at oldSpec
        have groundEq := h.keep ⟨0,q⟩ (oldSpec 0 zPos)
        exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inr (by simpa [show precedingCrystal out q z = none from noB,groundEq] using live))))
    · obtain ⟨t,mem,ok⟩ := List.any_eq_true.mp pass
      have fit := List.mem_range.mp mem
      obtain ⟨lo,liveNext⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨prev,live⟩ := Bool.and_eq_true_iff.mp lo
      have notC (v : Nat) (ge : t ≤ v) (lt : v < z) : raw ⟨v,q⟩ ≠ .C := by
        cases found : a with
        | none => rw [show precedingCrystal raw q z = none from found] at oldSpec; exact oldSpec v lt
        | some u =>
          rw [show precedingCrystal raw q z = some u from found] at oldSpec
          have ut : u < t := by simpa [a,found] using prev
          exact fun hc => by have := oldSpec.2.2 v lt hc; omega
      have order := before t prev (by omega)
      have eq₀ := h.keep ⟨t,q⟩ (notC t (by omega) (by omega))
      have eq₁ := h.keep ⟨t+1,q⟩ (notC (t+1) (by omega) (by omega))
      exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr
        ⟨t,mem,by simp only [show (precedingCrystal out q z).all (· < t) = true from order,eq₀,eq₁,live,liveNext,Bool.and_true]⟩))
  · rfl

private theorem first_crystal_minimum (raw : Raw 4 Role) (q : Fin 4) {cap t : Nat}
    (found : (List.range cap).find? (fun z => raw ⟨z,q⟩ == .C) = some t)
    {u : Nat} (fit : u < cap) (crystal : raw ⟨u,q⟩ = .C) : t ≤ u := by
  induction cap with
  | zero => omega
  | succ cap ih =>
    rw [List.range_succ, List.find?_append] at found
    cases first : (List.range cap).find? (fun z => raw ⟨z,q⟩ == .C) with
    | none =>
      simp [first, List.find?_cons] at found
      have same : u = cap := by
        by_cases low : u < cap
        · exact (List.find?_eq_none.mp first u (List.mem_range.mpr low) (by simp [crystal])).elim
        · omega
      split at found <;> simp_all
    | some v =>
      have eq : v = t := by simpa [first] using found
      have vFit := List.mem_range.mp (List.mem_of_find?_eq_some first)
      subst v
      by_cases low : u < cap
      · exact ih first low
      · omega

/-- Removing a complete crystal run cannot destroy either bottom resource in D. -/
theorem crystalRunDeletion_preserves_D {positive : 0 < H} {x y : Skeleton (HalfFour H positive)}
    (h : CrystalRunDeletion (Grid.raw .empty x) (Grid.raw .empty y)) (q : Fin 4)
    (valid : supportedColumnD (columnProfile x q) = true) : supportedColumnD (columnProfile y q) = true := by
  let raw := Grid.raw .empty x
  let out := Grid.raw .empty y
  let old := (List.range H).find? (fun z => raw ⟨z,q⟩ == .C)
  let new := (List.range H).find? (fun z => out ⟨z,q⟩ == .C)
  let emptyCount (v : Raw 4 Role) (limit : Nat) := ((List.range limit).filter (fun z => v ⟨z,q⟩ == .empty)).length
  let test (v : Raw 4 Role) (limit : Nat) := (v ⟨0,q⟩ == .P) || decide (2 ≤ emptyCount v limit)
  change (match old with | none => true | some t => test raw t) = true at valid
  change (match new with | none => true | some t => test out t) = true
  cases next : new with
  | none => rfl
  | some t =>
    have c : out ⟨t,q⟩ = .C := beq_iff_eq.mp (List.find?_some (p := fun z => out ⟨z,q⟩ == .C) next)
    have fit : t < H := List.mem_range.mp (List.mem_of_find?_eq_some (show _ = some t from next))
    have beforeC := h.old_crystal c
    cases first : old with
    | none =>
      have all := List.find?_eq_none.mp (show (List.range H).find? (fun z => raw ⟨z,q⟩ == .C) = none from first)
      exact (all t (List.mem_range.mpr fit) (beq_iff_eq.mpr beforeC)).elim
    | some s =>
      have lower := first_crystal_minimum raw q (show _ = some s from first) fit beforeC
      rw [first] at valid
      change test out t = true
      rcases Bool.or_eq_true_iff.mp valid with pin | many
      · have oldPin : raw ⟨0,q⟩ = .P := beq_iff_eq.mp pin
        have kept : out ⟨0,q⟩ = raw ⟨0,q⟩ := h.keep ⟨0,q⟩ (fun hc => Role.noConfusion (oldPin.symm.trans hc))
        exact Bool.or_eq_true_iff.mpr (Or.inl (beq_iff_eq.mpr (kept.trans oldPin)))
      · apply Bool.or_eq_true_iff.mpr
        apply Or.inr
        apply decide_eq_true
        have mono : emptyCount raw s ≤ emptyCount out t := by
          apply (List.filter_sublist.nodup List.nodup_range).length_le_of_subset
          intro z hz
          obtain ⟨mem,blank⟩ := List.mem_filter.mp hz
          have oldEmpty : raw ⟨z,q⟩ = .empty := beq_iff_eq.mp blank
          have live : out ⟨z,q⟩ = .empty :=
            (h.keep ⟨z,q⟩ (fun hc => Role.noConfusion (oldEmpty.symm.trans hc))).trans oldEmpty
          exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp mem) lower),beq_iff_eq.mpr live⟩
        exact Nat.le_trans (of_decide_eq_true many) mono

private theorem supportedColumn_after_run_deletion {positive : 0 < H} {x y : Skeleton (HalfFour H positive)}
    (h : CrystalRunDeletion (Grid.raw .empty x) (Grid.raw .empty y)) (q : Fin 4)
    (passes : ∀ z < H, Grid.raw .empty y ⟨z,q⟩ = .C → halfGapTest (Grid.raw .empty x) H q z = true) :
    supportedColumn (columnProfile y q) = true := by
  cases d : supportedColumnD (columnProfile y q)
  · rw [supportedColumn_eq_gap_scan y q d]
    exact List.all_eq_true.mpr (fun z hz => halfGapTest_after_run_deletion h q z (passes z (List.mem_range.mp hz)))
  · exact supportedColumn_of_D _ d

/-- Condition D or E remains valid after deleting any collection of complete vertical crystal runs. -/
theorem supportedColumn_delete_crystal_runs {positive : 0 < H} {x y : Skeleton (HalfFour H positive)}
    (h : CrystalRunDeletion (Grid.raw .empty x) (Grid.raw .empty y)) (q : Fin 4)
    (valid : supportedColumn (columnProfile x q) = true) : supportedColumn (columnProfile y q) = true := by
  cases d : supportedColumnD (columnProfile x q)
  · rw [supportedColumn_eq_gap_scan x q d] at valid
    exact supportedColumn_after_run_deletion h q (fun z hz _ => List.all_eq_true.mp valid z (List.mem_range.mpr hz))
  · exact supportedColumn_of_D _ (crystalRunDeletion_preserves_D h q d)

private theorem CrystalRunDeletion.link {raw out : Raw n Role} (h : CrystalRunDeletion raw out)
    (q : Fin n) (a b : Nat) (le : a ≤ b) (run : ∀ z, a ≤ z → z ≤ b → raw ⟨z,q⟩ = .C) :
    out ⟨a,q⟩ = .C ↔ out ⟨b,q⟩ = .C := by
  induction b with
  | zero =>
    have eq : a = 0 := by omega
    rw [eq]
  | succ b ih =>
    by_cases endAt : a = b+1
    · subst a; rfl
    · have lower : a ≤ b := by omega
      exact (ih lower (fun z lo hi => run z lo (by omega))).trans
        (h.run q b (run b lower (by omega)) (run (b+1) le (by omega)))

/-- Complete-run deletion preserves both ordinary separators and the lower
crystal's immediate cover across a gap between surviving crystals. -/
theorem crystalRunDeletion_crystalBridge {raw out : Raw n Role} (h : CrystalRunDeletion raw out)
    (prefixPins : PinPrefix raw H) (bridge : CrystalBridge raw H) : CrystalBridge out H := by
  intro q l u lo hi cL cU gap
  have oldL := h.old_crystal cL
  have oldU := h.old_crystal cU
  have keepN {t : Nat} (ordinary : raw ⟨t,q⟩ = .N) : out ⟨t,q⟩ = .N :=
    (h.keep ⟨t,q⟩ (by simp [ordinary])).trans ordinary
  have cover (live : raw ⟨l+1,q⟩ ≠ .empty) : out ⟨l+1,q⟩ ≠ .empty := by
    by_cases next : raw ⟨l+1,q⟩ = .C
    · have liveC := (h.run q l oldL next).mp cL
      simp [liveC]
    · rw [h.keep _ next]
      exact live
  by_cases oldGap : ∃ z, l < z ∧ z < u ∧ raw ⟨z,q⟩ = .empty
  · obtain ⟨live,a,b,la,ab,bu,nA,nB⟩ := bridge q l u lo hi oldL oldU oldGap
    exact ⟨cover live,a,b,la,ab,bu,keepN nA,keepN nB⟩
  · obtain ⟨k,lk,ku,blank⟩ := gap
    have live (t : Nat) (lt : l < t) (tu : t < u) : raw ⟨t,q⟩ ≠ .empty :=
      fun gone => oldGap ⟨t,lt,tu,gone⟩
    have noP (t : Nat) (lt : l < t) (tu : t < u) : raw ⟨t,q⟩ ≠ .P := by
      intro p
      have impossible := prefixPins u hi q oldU t tu p l (by omega)
      exact Role.noConfusion (oldL.symm.trans impossible)
    have filled (t : Nat) (lt : l < t) (tu : t < u) (noN : raw ⟨t,q⟩ ≠ .N) : raw ⟨t,q⟩ = .C := by
      cases role : raw ⟨t,q⟩ with
      | empty => exact False.elim (live t lt tu role)
      | P => exact False.elim (noP t lt tu role)
      | N => exact False.elim (noN role)
      | C => rfl
    have oldK : raw ⟨k,q⟩ = .C := by
      rcases h.read ⟨k,q⟩ with same | erased
      · exact False.elim (live k lk ku (same.symm.trans blank))
      · exact erased.1
    have notK : out ⟨k,q⟩ ≠ .C := by simp [blank]
    have left : ∃ t, l < t ∧ t < k ∧ raw ⟨t,q⟩ = .N := by
      apply Classical.byContradiction
      intro absent
      apply notK
      apply (h.link q l k (by omega) ?_).mp cL
      intro t lt tk
      by_cases lower : t = l
      · simpa [lower] using oldL
      by_cases upper : t = k
      · simpa [upper] using oldK
      exact filled t (by omega) (by omega) (fun n => absent ⟨t,by omega,by omega,n⟩)
    have right : ∃ t, k < t ∧ t < u ∧ raw ⟨t,q⟩ = .N := by
      apply Classical.byContradiction
      intro absent
      apply notK
      apply (h.link q k u (by omega) ?_).mpr cU
      intro t kt tu
      by_cases lower : t = k
      · simpa [lower] using oldK
      by_cases upper : t = u
      · simpa [upper] using oldU
      exact filled t (by omega) (by omega) (fun n => absent ⟨t,by omega,by omega,n⟩)
    obtain ⟨a,la,ak,nA⟩ := left
    obtain ⟨b,kb,bu,nB⟩ := right
    exact ⟨cover (live (l+1) (by omega) (by omega)),a,b,la,by omega,bu,keepN nA,keepN nB⟩

/-- Once the exposed pins have support, a complete-run deletion preserves the
full rule A and each column's supported-column test. -/
theorem column_delete_crystal_runs {positive : 0 < H} {x y : Skeleton (HalfFour H positive)}
    (h : CrystalRunDeletion (Grid.raw .empty x) (Grid.raw .empty y)) (valid : A x)
    (pins : supportedPins (Grid.raw .empty y) H = true) (q : Fin 4)
    (before : columnB (columnProfile x q) = true) : columnB (columnProfile y q) = true := by
  obtain ⟨_,prefixPins,stop,bridge⟩ := (admissible_iff_column_rules x).mp valid
  have after : A y := (admissible_iff_column_rules y).mpr
    ⟨pins, crystalRunDeletion_pinPrefix h prefixPins, crystalRunDeletion_crystalLowerStop h stop,
      crystalRunDeletion_crystalBridge h prefixPins bridge⟩
  exact Bool.and_eq_true_iff.mpr ⟨after q, supportedColumn_delete_crystal_runs h q (Bool.and_eq_true_iff.mp before).2⟩

private theorem mem_pin_sites (p : Site n) : p ∈ sites n H ↔ p.z < H := by
  rcases p with ⟨z,q⟩
  constructor
  · intro h
    obtain ⟨row,mem,hit⟩ := List.mem_flatMap.mp h
    obtain ⟨col,_,eq⟩ := List.mem_map.mp hit
    cases eq
    exact List.mem_range.mp mem
  · intro h
    exact List.mem_flatMap.mpr ⟨z,List.mem_range.mpr h,List.mem_map.mpr ⟨q,List.mem_finRange q,rfl⟩⟩

private theorem pin_sites_nodup (n H : Nat) : (sites n H).Nodup := by
  unfold sites List.Nodup
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro row _
    rw [List.pairwise_map]
    exact (List.nodup_finRange n).imp (fun diff eq => diff (congrArg Site.q eq))
  · apply List.pairwise_lt_range.imp
    intro a b lt p hp q hq eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hq
    exact (Nat.ne_of_lt lt) (congrArg Site.z eq)

private def pinCanDrop (x : Skeleton c) (p : Site c.n) : Bool :=
  decide (0 < p.z) && (Grid.raw .empty x p == .P) && (Grid.raw .empty x {p with z := p.z-1} == .empty)

private def dropPinAt (x : Skeleton c) (p : Site c.n) : Skeleton c := fun z q =>
  let u : Site c.n := ⟨z.val,q⟩
  if u = p then .empty else if u = {p with z := p.z-1} then .P else x z q

/-- Lower the first pin with a vacant cell immediately below it. -/
def dropPinOnce (x : Skeleton c) : Option (Skeleton c) :=
  ((sites c.n c.H).find? (pinCanDrop x)).map (dropPinAt x)

/-- The total height of all pins strictly decreases at each step. -/
def pinHeightSum (x : Skeleton c) : Nat :=
  ((sites c.n c.H).map fun p => if Grid.raw .empty x p = .P then p.z else 0).sum

private theorem dropPinOnce_origin (x y : Skeleton c) (step : dropPinOnce x = some y) :
    ∃ p ∈ sites c.n c.H, pinCanDrop x p = true ∧ y = dropPinAt x p := by
  unfold dropPinOnce at step
  cases found : (sites c.n c.H).find? (pinCanDrop x) with
  | none => simp [found] at step
  | some p =>
    have eq : dropPinAt x p = y := by simpa [found] using step
    exact ⟨p,List.mem_of_find?_eq_some found,List.find?_some found,eq.symm⟩

private theorem dropPinOnce_decreases (x y : Skeleton c) (step : dropPinOnce x = some y) :
    pinHeightSum y < pinHeightSum x := by
  obtain ⟨p,hp,can,rfl⟩ := dropPinOnce_origin x y step
  obtain ⟨upper,lower⟩ := Bool.and_eq_true_iff.mp can
  obtain ⟨positive,pin⟩ := Bool.and_eq_true_iff.mp upper
  have pos : 0 < p.z := of_decide_eq_true positive
  let q : Site c.n := {p with z := p.z-1}
  have pFit := (mem_pin_sites p).mp hp
  have qFit : q.z < c.H := by dsimp [q]; omega
  have distinct : q ≠ p := by
    intro eq
    have zEq := congrArg Site.z eq
    change p.z-1 = p.z at zEq
    omega
  let all := sites c.n c.H
  let rest := (all.erase p).erase q
  have dq : q ∈ all.erase p := (List.Nodup.mem_erase_iff (pin_sites_nodup _ _)).mpr
    ⟨distinct,(mem_pin_sites q).mpr qFit⟩
  have order : all.Perm (p :: q :: rest) :=
    (List.perm_cons_erase hp).trans ((List.perm_cons_erase dq).cons p)
  let weight (t : Skeleton c) := fun a : Site c.n => if Grid.raw .empty t a = .P then a.z else 0
  have restEq : rest.map (weight (dropPinAt x p)) = rest.map (weight x) := by
    apply List.map_congr_left
    intro t mem
    have once := (List.Nodup.mem_erase_iff ((pin_sites_nodup c.n c.H).erase p)).mp mem
    have twice := (List.Nodup.mem_erase_iff (pin_sites_nodup c.n c.H)).mp once.2
    have fit := (mem_pin_sites t).mp twice.2
    simp [weight,Grid.raw,dropPinAt,fit,twice.1,show t ≠ {p with z := p.z-1} from once.1]
  have pNew : Grid.raw .empty (dropPinAt x p) p = .empty := by simp [Grid.raw,dropPinAt,pFit]
  have qNew : Grid.raw .empty (dropPinAt x p) q = .P := by simp [Grid.raw,dropPinAt,qFit,distinct,q]
  have pOld : Grid.raw .empty x p = .P := beq_iff_eq.mp pin
  have qOld : Grid.raw .empty x q = .empty := beq_iff_eq.mp lower
  unfold pinHeightSum
  change (all.map (weight (dropPinAt x p))).sum < (all.map (weight x)).sum
  rw [(order.map (weight (dropPinAt x p))).sum_nat,(order.map (weight x)).sum_nat]
  simp only [List.map_cons, List.sum_cons, restEq]
  simp [weight,pNew,qNew,pOld,qOld]
  change p.z-1 < p.z
  omega

/-- Iterate pin-only drops until every pin has a lower stop or is on the floor. -/
def settleUpperPins (x : Skeleton c) : Skeleton c :=
  match _step : dropPinOnce x with
  | none => x
  | some y => settleUpperPins y
termination_by pinHeightSum x
decreasing_by exact dropPinOnce_decreases x y _step

private theorem dropPinOnce_none_supported (x : Skeleton c) (done : dropPinOnce x = none) :
    supportedPins (Grid.raw .empty x) c.H = true := by
  apply (supportedPins_iff _ _).mpr
  intro z _ q pin fits blank
  have absent : (sites c.n c.H).find? (pinCanDrop x) = none := by
    unfold dropPinOnce at done
    cases h : (sites c.n c.H).find? (pinCanDrop x) <;> simp_all
  have hit : pinCanDrop x ⟨z+1,q⟩ = true := by simp [pinCanDrop,pin,blank]
  exact List.find?_eq_none.mp absent _ ((mem_pin_sites _).mpr fits) hit

theorem settleUpperPins_supportedPins (x : Skeleton c) :
    supportedPins (Grid.raw .empty (settleUpperPins x)) c.H = true := by
  rw [settleUpperPins]
  split
  · exact dropPinOnce_none_supported x (by assumption)
  · exact settleUpperPins_supportedPins _
termination_by pinHeightSum x
decreasing_by exact dropPinOnce_decreases x _ (by assumption)

private structure PinTailChange (a b : Raw n Role) : Prop where
  crystals : ∀ p, b p = .C ↔ a p = .C
  ordinary : ∀ p, b p = .N ↔ a p = .N
  below : ∀ (q : Fin n) z t, a ⟨t,q⟩ = .C → z ≤ t → b ⟨z,q⟩ = a ⟨z,q⟩
  emptyColumns : ∀ q, (∀ z, a ⟨z,q⟩ = .empty) → ∀ z, b ⟨z,q⟩ = .empty

private theorem PinTailChange.prefixPins {a b : Raw n Role} (changeTail : PinTailChange a b)
    (old : PinPrefix a H) : PinPrefix b H := by
  intro z fit q crystal y low pin t le
  have oldCrystal := (changeTail.crystals _).mp crystal
  rw [changeTail.below q y z oldCrystal (by omega)] at pin
  rw [changeTail.below q t z oldCrystal (by omega)]
  exact old z fit q oldCrystal y low pin t le

private theorem pinTailChange_dropPinOnce (x y : Skeleton c) (old : PinPrefix (Grid.raw .empty x) c.H)
    (step : dropPinOnce x = some y) : PinTailChange (Grid.raw .empty x) (Grid.raw .empty y) := by
  obtain ⟨p,hp,can,rfl⟩ := dropPinOnce_origin x y step
  let a := Grid.raw .empty x
  let b := Grid.raw .empty (dropPinAt x p)
  let t : Site c.n := {p with z := p.z-1}
  obtain ⟨upper,lower⟩ := Bool.and_eq_true_iff.mp can
  obtain ⟨positive,pin⟩ := Bool.and_eq_true_iff.mp upper
  have pos : 0 < p.z := of_decide_eq_true positive
  have pP : a p = .P := beq_iff_eq.mp pin
  have tEmpty : a t = .empty := beq_iff_eq.mp lower
  have read (u : Site c.n) : b u = if u = p then .empty else if u = t then .P else a u := by
    by_cases fit : u.z < c.H
    · rcases u with ⟨z,q⟩
      simp [b,a,Grid.raw,dropPinAt,fit,t]
    · have upperFit := (mem_pin_sites p).mp hp
      have lowerFit : t.z < c.H := Nat.lt_of_le_of_lt (Nat.sub_le _ _) upperFit
      have diffP : u ≠ p := fun eq => fit (eq.symm ▸ upperFit)
      have diffT : u ≠ t := fun eq => fit (eq.symm ▸ lowerFit)
      simp [b,a,Grid.raw,fit,diffP,diffT]
  have high (z : Nat) (crystal : a ⟨z,p.q⟩ = .C) : z < t.z := by
    have fit : z < c.H := by
      apply Classical.byContradiction
      intro no
      simp [a,Grid.raw,no] at crystal
    have diff : z ≠ p.z := by
      intro eq
      subst z
      exact Role.noConfusion (pP.symm.trans (by cases p; exact crystal))
    have low : z ≠ t.z := by
      intro eq
      subst z
      exact Role.noConfusion (tEmpty.symm.trans crystal)
    have earlier : ¬ p.z < z := by
      intro lt
      have impossible := old z fit p.q crystal p.z lt (by cases p; exact pP) t.z (Nat.sub_le _ _)
      exact Role.noConfusion (tEmpty.symm.trans impossible)
    dsimp [t] at low ⊢
    omega
  refine ⟨?_,?_,?_,?_⟩
  · intro u
    change b u = _ ↔ a u = _
    rw [read u]
    by_cases one : u = p
    · subst u; simp [pP]
    · by_cases two : u = t
      · subst u; simp [one,tEmpty]
      · simp [one,two]
  · intro u
    change b u = _ ↔ a u = _
    rw [read u]
    by_cases one : u = p
    · subst u; simp [pP]
    · by_cases two : u = t
      · subst u; simp [one,tEmpty]
      · simp [one,two]
  · intro q row z crystal le
    change b ⟨row,q⟩ = a ⟨row,q⟩
    rw [read]
    have unchanged (u : Site c.n) (same : u.q = p.q) (height : t.z ≤ u.z) : (⟨row,q⟩ : Site c.n) ≠ u := by
      intro eq
      have qq : q = p.q := (congrArg Site.q eq).trans same
      subst q
      have r := congrArg Site.z eq
      change row = u.z at r
      have top := high z crystal
      omega
    rw [ite_eq_right (unchanged p rfl (Nat.sub_le _ _)), ite_eq_right (unchanged t rfl (Nat.le_refl _))]
  · intro q blank row
    change b ⟨row,q⟩ = .empty
    rw [read]
    have different : q ≠ p.q := by
      intro eq
      subst q
      exact Role.noConfusion (pP.symm.trans (by cases p; exact blank _))
    have first : (⟨row,q⟩ : Site c.n) ≠ p := fun e => different (congrArg Site.q e)
    have second : (⟨row,q⟩ : Site c.n) ≠ t := fun e => different (congrArg Site.q e)
    rw [ite_eq_right first, ite_eq_right second]
    exact blank row

private theorem settleUpperPins_tail (x : Skeleton c) (old : PinPrefix (Grid.raw .empty x) c.H) :
    PinTailChange (Grid.raw .empty x) (Grid.raw .empty (settleUpperPins x)) := by
  rw [settleUpperPins]
  split
  · exact ⟨fun _ => Iff.rfl,fun _ => Iff.rfl,fun _ _ _ _ _ => rfl,fun _ h => h⟩
  · rename_i y step
    have now := pinTailChange_dropPinOnce x y old step
    have later := settleUpperPins_tail y (now.prefixPins old)
    exact ⟨fun p => (later.crystals p).trans (now.crystals p),
      fun p => (later.ordinary p).trans (now.ordinary p),
      fun q z t c le => (later.below q z t ((now.crystals _).mpr c) le).trans (now.below q z t c le),
      fun q no => later.emptyColumns q (now.emptyColumns q no)⟩
termination_by pinHeightSum x
decreasing_by exact dropPinOnce_decreases x _ (by assumption)

/-- Normalization changes only the pin and vacancy layout above the crystal core. -/
theorem settleUpperPins_preserves_column_rules (x : Skeleton c) (prefixPins : Q x)
    (lower : CrystalLowerStop (Grid.raw .empty x) c.H) (bridge : CrystalBridge (Grid.raw .empty x) c.H) :
    A (settleUpperPins x) := by
  let a := Grid.raw .empty x
  let b := Grid.raw .empty (settleUpperPins x)
  have tail := settleUpperPins_tail x prefixPins
  apply (admissible_iff_column_rules _).mpr
  refine ⟨settleUpperPins_supportedPins x,tail.prefixPins prefixPins,?_,?_⟩
  · intro z fit q crystal pos vacancy
    have old := (tail.crystals _).mp crystal
    have below (t : Nat) (le : t ≤ z) : b ⟨t,q⟩ = a ⟨t,q⟩ := tail.below q t z old le
    obtain ⟨t,low,ordinary,empty⟩ := lower z fit q old pos ((below _ (Nat.sub_le _ _)).symm.trans vacancy)
    exact ⟨t,low,(below _ (Nat.le_of_lt low)).trans ordinary,
      fun s ts sz => (below s (Nat.le_of_lt sz)).trans (empty s ts sz)⟩
  · intro q l u lu fit lc uc gap
    have oldC := (tail.crystals _).mp uc
    have below (t : Nat) (le : t ≤ u) : b ⟨t,q⟩ = a ⟨t,q⟩ := tail.below q t u oldC le
    obtain ⟨k,lk,ku,blank⟩ := gap
    obtain ⟨cover,v,w,lv,vw,wu,nv,nw⟩ := bridge q l u lu fit ((tail.crystals _).mp lc) oldC
      ⟨k,lk,ku,(below k (Nat.le_of_lt ku)).symm.trans blank⟩
    exact ⟨fun hole => cover ((below _ (by omega)).symm.trans hole),v,w,lv,vw,wu,
      (below v (by omega)).trans nv,(below w (Nat.le_of_lt wu)).trans nw⟩

/-- The normalized tail leaves conditions D and E unchanged. -/
theorem settleUpperPins_preserves_supportedColumn {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (prefixPins : Q x) (q : Fin 4) :
    supportedColumn (columnProfile (settleUpperPins x) q) = supportedColumn (columnProfile x q) := by
  let raw := Grid.raw .empty x
  have core := settleUpperPins_tail x prefixPins
  by_cases present : ∃ z < H, raw ⟨z,q⟩ = .C
  · obtain ⟨top,fit,isC,maximal⟩ := highestCrystalRaw_exists raw H q present
    apply supportedColumn_tail_invariant (top+1)
    · intro z hz
      have same := core.below q z.val top isC (by omega)
      simpa [raw,Grid.raw,z.isLt,columnProfile] using same
    · intro z isCrystal
      exact Nat.lt_succ_of_le (maximal z.val z.isLt ((core.crystals _).mp
        (by simpa [Grid.raw,z.isLt,columnProfile] using isCrystal)))
    · intro z isCrystal
      exact Nat.lt_succ_of_le (maximal z.val z.isLt (by simpa [raw,Grid.raw,z.isLt,columnProfile] using isCrystal))
  · have noCrystal (z : Nat) : raw ⟨z,q⟩ ≠ .C := by
      intro crystal
      by_cases fit : z < H
      · exact present ⟨z,fit,crystal⟩
      · simp [raw,Grid.raw,fit] at crystal
    have scan (y : Skeleton (HalfFour H positive)) (crystalFree : ∀ z, Grid.raw .empty y ⟨z,q⟩ ≠ .C) :
        supportedColumn (columnProfile y q) = true := by
      let read := Grid.raw .empty y
      have h : (List.range H).find? (fun z => read ⟨z,q⟩ == .C) = none :=
        List.find?_eq_none.mpr (fun z _ hit => crystalFree z (beq_iff_eq.mp hit))
      unfold supportedColumn
      dsimp only
      change (match (List.range H).find? (fun z => read ⟨z,q⟩ == .C) with | none => true | some b => _) = true
      rw [h]
    exact (scan _ (fun z hit => noCrystal z ((core.crystals _).mp hit))).trans (scan x noCrystal).symm

private theorem dropPinOnce_nonempty (x y : Skeleton c) (step : dropPinOnce x = some y) :
    NonemptyGrid spatial y := by
  obtain ⟨p,hp,can,rfl⟩ := dropPinOnce_origin x y step
  have pos : 0 < p.z := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp can).1).1
  let t : Site c.n := {p with z := p.z-1}
  have tFit : t.z < c.H := Nat.lt_of_le_of_lt (Nat.sub_le _ _) ((mem_pin_sites p).mp hp)
  have diff : t ≠ p := by
    intro eq
    have same := congrArg Site.z eq
    change p.z-1 = p.z at same
    omega
  refine ⟨⟨t.z,tFit⟩,t.q,?_⟩
  change dropPinAt x p ⟨t.z,tFit⟩ t.q ≠ .empty
  simp [dropPinAt,show (⟨t.z,t.q⟩ : Site c.n) ≠ p from diff,show (⟨t.z,t.q⟩ : Site c.n) = t from rfl,t]

private theorem settleUpperPins_nonempty (x : Skeleton c) (live : NonemptyGrid spatial x) :
    NonemptyGrid spatial (settleUpperPins x) := by
  rw [settleUpperPins]
  split
  · exact live
  · rename_i y step
    exact settleUpperPins_nonempty y (dropPinOnce_nonempty x y step)
termination_by pinHeightSum x
decreasing_by exact dropPinOnce_decreases x _ (by assumption)

theorem settleUpperPins_standardHalf {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (prefixPins : Q x) (half : StandardHalf x) : StandardHalf (settleUpperPins x) := by
  refine ⟨settleUpperPins_nonempty x half.1,?_⟩
  intro z q outside
  have blank (r : Nat) : Grid.raw .empty x ⟨r,q⟩ = .empty := by
    by_cases fit : r < H <;> simp [Grid.raw,fit,half.2 _ q outside]
  have kept := (settleUpperPins_tail x prefixPins).emptyColumns q blank z.val
  simpa [Grid.raw,z.isLt] using kept

/-- The crystal at the top of a failed interval belongs to the stationary group
identified by its doublet, so deleting the group's crystals removes that failure. -/
theorem half_failed_top_in_doublet_group {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (half : StandardHalf x) (prefixPins : Q x) (retains : CrystalRetaining x)
    {q : Fin 4} (front : Side.front.keeps q = true) {lo top r s : Nat} {g : Group 4}
    (gap : HalfEFailure (spatialF x) q lo top) (w : HalfDoubletWitness x r s g)
    (lower : lo ≤ r) (upper : s < top) : (⟨top,q⟩ : Site 4) ∈ g := by
  let raw := Grid.raw .empty x
  have group := stationaryGroups_subset _ w.stationary
  have topC : raw ⟨top,q⟩ = .C := (raw_crystal_preserved x retains _).mp gap.crystal
  obtain ⟨v,base⟩ := w.bottom
  have c0 : Side.front.keeps (0 : Fin 4) = true := rfl
  have c1 : Side.front.keeps (1 : Fin 4) = true := rfl
  have bottom := (half_stationary_group_over_moving_doublet x half w.falls w.row
    (w.ordinary 0 c0) (w.ordinary 1 c1) w.stationary base).1
  obtain ⟨u,a,b,ring⟩ := half_moving_doublet_internal_pin_ring x half w.falls w.row
    (w.ordinary 0 c0) (w.ordinary 1 c1) w.stationary base w.both
  have across (p : Site 4) (hp : p ∈ g) (high : top < p.z) : (⟨top,q⟩ : Site 4) ∈ g := by
    obtain ⟨k,seen,_,crystal,_⟩ := adhesionGroup_crosses_level raw H top group base hp (by change s+1 ≤ top; omega) high
    have kFront := rawFrontOfLive half ⟨top,k⟩ (by change raw ⟨top,k⟩ ≠ .empty; simp [crystal])
    obtain ⟨h,hh,contains⟩ := adhesionGroups_cover raw H ((occupied_iff _ _ _).mpr
      ⟨gap.fits,show raw ⟨top,q⟩ ≠ .empty by simp [topC]⟩)
    have eq := four_front_nonpin_group_unique raw H top group hh k q kFront front seen contains
      (by simp [crystal]) (by simp [topC])
    exact eq.symm ▸ contains
  by_cases same : u = q
  · subst u
    have other : ∀ p : Fin 4, Side.front.keeps p = true → ∃ k, Side.front.keeps k = true ∧ k ≠ p := by decide +kernel
    obtain ⟨k,hk,diff⟩ := other q front
    obtain ⟨peak,_,hp,_,_,inside⟩ := halfInternalPinRing_lower_peak x half prefixPins group ring k hk diff
    have ht := hp.2.2 top gap.fits topC
    by_cases eq : top = peak
    · exact eq.symm ▸ inside
    · exact across ⟨peak,q⟩ inside (by change top < peak; omega)
  · have aLarge : top ≤ a := by
      apply Classical.byContradiction
      intro lt
      obtain ⟨_,_,cAt,_⟩ := halfInternalPinRing_spine x half group ring q front (Ne.symm same) a (Nat.le_refl _) (by have := ring.length; omega)
      have level := bottom ⟨a,u⟩ ring.bottom
      change s+1 ≤ a at level
      exact gap.between a (by have := w.falls; omega) (Nat.lt_of_not_ge lt)
        ((raw_crystal_preserved x retains _).mpr cAt)
    exact across ⟨b,u⟩ ring.top (by have := ring.length; change top < b; omega)

private theorem stationary_pin_has_stop (raw : Raw n Role) (height : Nat) {p : Site n}
    (pin : raw p = .P) (fixed : p ∈ (stationaryGroups (adhesionGroups raw height)).flatten) :
    p.z = 0 ∨ {p with z := p.z-1} ∈ (stationaryGroups (adhesionGroups raw height)).flatten := by
  obtain ⟨g,hg,pg⟩ := List.mem_flatten.mp fixed
  have singleton (u : Site n) (hu : u ∈ g) : u = p :=
    (pin_connectedIn_eq raw _ pin (adhesionGroups_connectedIn raw height (stationaryGroups_subset _ hg) pg hu)).symm
  rcases stationaryGroups_supported _ hg with ground | ⟨h,hh,_,edge⟩
  · obtain ⟨u,hu,onGround⟩ := List.any_eq_true.mp ground
    exact Or.inl (singleton u hu ▸ beq_iff_eq.mp onGround)
  · obtain ⟨u,hu,lower⟩ := List.any_eq_true.mp edge
    obtain ⟨d,hd,link⟩ := List.any_eq_true.mp lower
    obtain ⟨col,level⟩ := Bool.and_eq_true_iff.mp link
    have same := singleton u hu
    subst u
    have dq : p.q = d.q := beq_iff_eq.mp col
    have dz : p.z = d.z+1 := beq_iff_eq.mp level
    have eq : d = {p with z := p.z-1} := by cases d; simp_all
    exact Or.inr (List.mem_flatten.mpr ⟨h,hh,eq ▸ hd⟩)

private theorem dropPinAt_raw (x : Skeleton c) (p : Site c.n) (fit : p.z < c.H) (u : Site c.n) :
    Grid.raw .empty (dropPinAt x p) u =
      if u = p then .empty else if u = {p with z := p.z-1} then .P else Grid.raw .empty x u := by
  by_cases present : u.z < c.H
  · rcases u with ⟨z,q⟩
    simp [Grid.raw,dropPinAt,present]
  · have before : ¬ u = p := fun eq => present (eq.symm ▸ fit)
    have after : ¬ u = {p with z := p.z-1} := fun eq =>
      present (eq.symm ▸ Nat.lt_of_le_of_lt (Nat.sub_le _ _) fit)
    simp [Grid.raw,present,before,after]

private theorem dropPinAt_fixed_of_other (x : Skeleton c) (p : Site c.n) (fit : p.z < c.H)
    (pos : 0 < p.z) (pin : Grid.raw .empty x p = .P)
    (hole : Grid.raw .empty x {p with z := p.z-1} = .empty) (u : Site c.n)
    (notT : u ≠ {p with z := p.z-1}) :
    u ∈ fixedSites (dropPinAt x p) ↔ u ∈ fixedSites x := by
  let a := Grid.raw .empty x
  let b := Grid.raw .empty (dropPinAt x p)
  let t : Site c.n := {p with z := p.z-1}
  let mid : Raw c.n Role := fun v => if v = p then .empty else a v
  have tNe : t ≠ p := by
    intro eq
    have level := congrArg Site.z eq
    change p.z-1 = p.z at level
    omega
  have pBlank : b p = .empty := by simp [b,dropPinAt_raw x p fit p]
  have newPin : b t = .P := by
    change Grid.raw .empty (dropPinAt x p) t = .P
    rw [dropPinAt_raw x p fit t, ite_eq_right tNe, ite_eq_left (show t = {p with z := p.z-1} from rfl)]
  have tEmpty : a t = .empty := hole
  have noFixed : p ∉ fixedSites x := by
    intro hp
    rcases stationary_pin_has_stop a c.H pin hp with zero | support
    · omega
    · obtain ⟨g,hg,inG⟩ := List.mem_flatten.mp support
      exact ((occupied_iff _ _ _).mp (adhesionGroups_occupied a c.H (stationaryGroups_subset _ hg) inG)).2 hole
  have midA (v : Site c.n) (live : mid v ≠ .empty) : mid v = a v := by
    by_cases eq : v = p <;> simp [mid,eq] at live ⊢
  have midB (v : Site c.n) (live : mid v ≠ .empty) : mid v = b v := by
    have offP : v ≠ p := fun eq => live (by simp [mid,eq])
    have offT : v ≠ t := fun eq => live (by simp [mid,eq,tNe,tEmpty])
    change mid v = Grid.raw .empty (dropPinAt x p) v
    rw [dropPinAt_raw x p fit v, ite_eq_right offP, ite_eq_right offT]
    exact midA v live
  have keep (v : Site c.n) (offP : v ≠ p) (offT : v ≠ t) : b v = a v := by
    change Grid.raw .empty (dropPinAt x p) v = a v
    rw [dropPinAt_raw x p fit v, ite_eq_right offP, ite_eq_right offT]
  have backAndForth {g : Group c.n} (hg : g ∈ adhesionGroups a c.H) (offP : p ∉ g) :
      g ∈ adhesionGroups b c.H := by
    obtain ⟨v,hv⟩ := adhesionGroup_has_site a c.H hg
    have absentT : t ∉ g := fun ht =>
      ((occupied_iff _ _ _).mp (adhesionGroups_occupied a c.H hg ht)).2 tEmpty
    have live := (occupied_iff _ _ _).mp (adhesionGroups_occupied a c.H hg hv)
    have read : b v = a v := keep v (fun eq => offP (eq ▸ hv)) (fun eq => absentT (eq ▸ hv))
    obtain ⟨h,hh,inH⟩ := adhesionGroups_cover b c.H ((occupied_iff _ _ _).mpr ⟨live.1,read.symm ▸ live.2⟩)
    have voidT : t ∉ h := fun ht => absentT ((pin_connectedIn_eq b _ newPin
      (adhesionGroups_connectedIn b c.H hh ht inH)).symm ▸ hv)
    have gMid := erasing_preserves_group a mid c.H midA hg
      (fun w hw => by simp [mid,show w ≠ p from fun eq => offP (eq ▸ hw)]) hv
    have hMid := erasing_preserves_group b mid c.H midB hh (fun w hw => by
      have off : w ≠ p := fun eq => ((occupied_iff _ _ _).mp (adhesionGroups_occupied b c.H hh (eq ▸ hw))).2 pBlank
      rw [keep w off (fun eq => voidT (eq ▸ hw))]
      simp [mid,off]) inH
    exact (adhesionGroups_eq_of_shared mid c.H gMid hMid hv inH).symm ▸ hh
  have back {g : Group c.n} (hg : g ∈ adhesionGroups b c.H) (offT : t ∉ g) :
      g ∈ adhesionGroups a c.H := by
    obtain ⟨v,hv⟩ := adhesionGroup_has_site b c.H hg
    have off (w) (hw : w ∈ g) : w ≠ p := fun eq =>
      ((occupied_iff _ _ _).mp (adhesionGroups_occupied b c.H hg (eq ▸ hw))).2 pBlank
    have live := (occupied_iff _ _ _).mp (adhesionGroups_occupied b c.H hg hv)
    have copy := keep v (off v hv) (fun eq => offT (eq ▸ hv))
    obtain ⟨h,hh,inH⟩ := adhesionGroups_cover a c.H ((occupied_iff _ _ _).mpr ⟨live.1,copy ▸ live.2⟩)
    have absent : p ∉ h := fun hp => off v hv (pin_connectedIn_eq a _ pin
      (adhesionGroups_connectedIn a c.H hh hp inH)).symm
    exact (adhesionGroups_eq_of_shared b c.H hg (backAndForth hh absent) hv inH).symm ▸ hh
  have forward : ∀ g ∈ stationaryGroups (adhesionGroups a c.H), g ∈ stationaryGroups (adhesionGroups b c.H) := by
    apply stationaryGroups_greatest _ (stationaryGroups (adhesionGroups a c.H))
    · intro g hg
      exact backAndForth (stationaryGroups_subset _ hg) (fun hp => noFixed (List.mem_flatten.mpr ⟨g,hg,hp⟩))
    · exact fun _ hg => stationaryGroups_supported _ hg
  let remaining := (stationaryGroups (adhesionGroups b c.H)).filter fun g => !g.contains t
  have backward : ∀ g ∈ remaining, g ∈ stationaryGroups (adhesionGroups a c.H) := by
    apply stationaryGroups_greatest _ remaining
    · intro g hg
      obtain ⟨fixed,off⟩ := List.mem_filter.mp hg
      exact back (stationaryGroups_subset _ fixed) (by simpa using off)
    · intro g hg
      obtain ⟨fixed,_⟩ := List.mem_filter.mp hg
      rcases stationaryGroups_supported _ fixed with ground | ⟨h,hh,ne,edge⟩
      · exact Or.inl ground
      · refine Or.inr ⟨h,List.mem_filter.mpr ⟨hh,?_⟩,ne,edge⟩
        simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
        intro ht
        obtain ⟨v,hv,under⟩ := List.any_eq_true.mp edge
        obtain ⟨w,hw,link⟩ := List.any_eq_true.mp under
        have wt := pin_connectedIn_eq b _ newPin (adhesionGroups_connectedIn b c.H
          (stationaryGroups_subset _ hh) ht hw)
        subst w
        obtain ⟨col,height⟩ := Bool.and_eq_true_iff.mp link
        have vq : v.q = p.q := beq_iff_eq.mp col
        have vz : v.z = p.z := by have z := (beq_iff_eq.mp height : v.z = t.z+1); dsimp [t] at z; omega
        have eq : v = p := by cases v; cases p; simp_all
        exact ((occupied_iff _ _ _).mp (adhesionGroups_occupied b c.H (stationaryGroups_subset _ fixed) hv)).2
          (eq.symm ▸ pBlank)
  constructor
  · intro hu
    obtain ⟨g,hg,member⟩ := List.mem_flatten.mp hu
    have offT : t ∉ g := fun ht => notT (pin_connectedIn_eq b _ newPin
      (adhesionGroups_connectedIn b c.H (stationaryGroups_subset _ hg) ht member)).symm
    exact List.mem_flatten.mpr ⟨g,backward g (List.mem_filter.mpr ⟨hg,by simpa using offT⟩),member⟩
  · intro hu
    obtain ⟨g,hg,member⟩ := List.mem_flatten.mp hu
    exact List.mem_flatten.mpr ⟨g,forward g hg,member⟩

/-- Lowering an unsupported pin preserves every other stationary site; only
the receiving site can become newly stationary. -/
theorem dropPinOnce_stationary_sites (x y : Skeleton c) (step : dropPinOnce x = some y) :
    ∃ p ∈ sites c.n c.H, 0 < p.z ∧ Grid.raw .empty x p = .P ∧
      Grid.raw .empty x {p with z := p.z-1} = .empty ∧
      ∀ u, u ∈ fixedSites y ↔ u ∈ fixedSites x ∨
        (u = {p with z := p.z-1} ∧ u ∈ fixedSites y) := by
  obtain ⟨p,hp,can,rfl⟩ := dropPinOnce_origin x y step
  obtain ⟨upper,lower⟩ := Bool.and_eq_true_iff.mp can
  obtain ⟨zPos,pPin⟩ := Bool.and_eq_true_iff.mp upper
  have pos : 0 < p.z := of_decide_eq_true zPos
  have pin : Grid.raw .empty x p = .P := beq_iff_eq.mp pPin
  let t : Site c.n := {p with z := p.z-1}
  have blank : Grid.raw .empty x t = .empty := beq_iff_eq.mp lower
  refine ⟨p,hp,pos,pin,blank,fun u => ?_⟩
  by_cases atTarget : u = t
  · subst u
    have notFixed : t ∉ fixedSites x := by
      intro h
      obtain ⟨g,hg,member⟩ := List.mem_flatten.mp h
      exact ((occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ (stationaryGroups_subset _ hg) member)).2 blank
    simp [notFixed,t]
  · have same := dropPinAt_fixed_of_other x p ((mem_pin_sites p).mp hp) pos pin blank u atTarget
    have diff : u ≠ {p with z := p.z-1} := atTarget
    simpa [diff] using same

private theorem unsupported_pin_lands_below (x : Skeleton c) (p d : Site c.n)
    (pin : Grid.raw .empty x p = .P) (hole : Grid.raw .empty x {p with z := p.z-1} = .empty)
    (pos : 0 < p.z) (pair : (d,p) ∈ settlement (Grid.raw .empty x) c.H []) : d.z < p.z := by
  let raw := Grid.raw .empty x
  have le := settlement_nonascending raw c.H [] pair
  by_cases lower : d.z < p.z
  · exact lower
  · have sameRow : d.z = p.z := by omega
    have sameCol := settlement_column raw c.H [] pair
    have eq : d = p := by cases d; cases p; simp_all
    subst d
    have notFixed : p ∉ fixedSites x := by
      intro h
      rcases stationary_pin_has_stop raw c.H pin h with ground | support
      · omega
      · obtain ⟨g,hg,member⟩ := List.mem_flatten.mp support
        exact ((occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ (stationaryGroups_subset _ hg) member)).2 hole
    obtain ⟨live,value⟩ := spatialF_read_origin x pair
    obtain ⟨s,t,path,below,edge,_⟩ := spatialF_moved_support x live pos notFixed
    have sp : s = p := (pin_connectedIn_eq _ _ (value.trans pin) path).symm
    subst s
    have tq : p.q = t.q := beq_iff_eq.mp (Bool.and_eq_true_iff.mp edge).1
    have tz : p.z = t.z+1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp edge).2
    obtain ⟨source,origin⟩ := spatialF_has_origin x below
    have depth := settlement_reflects_column_order raw c.H [] origin pair tq.symm (by omega)
    have srcBound := settlement_nonascending raw c.H [] origin
    have srcCol := settlement_column raw c.H [] origin
    have srcZ : source.z = p.z-1 := by omega
    have srcQ : source.q = p.q := srcCol.symm.trans tq.symm
    have src : source = {p with z := p.z-1} := by cases source; cases p; simp_all
    exact (((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ origin)).2 (src.symm ▸ hole)).elim

private theorem landingHeight_after_same_row (fixed block next : Group n) (z : Nat)
    (placed : List (Site n × Site n)) (row : ∀ p ∈ block, p.z = z) :
    (physics% landingHeight) next fixed ((physics% land) fixed placed block) z =
      (physics% landingHeight) next fixed placed z := by
  cases block with
  | nil => rfl
  | cons p rest =>
    let additions := (p :: rest).map fun s =>
      ((⟨(physics% landingHeight) (p :: rest) fixed placed p.z,s.q⟩,s) : Site n × Site n)
    have ignored : additions.filter (fun e => e.2.z < z) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro e he
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp he
      simp [row s hs]
    have priorEq : (placed ++ additions).filter (fun e => e.2.z < z) =
        placed.filter (fun e => e.2.z < z) := by
      rw [List.filter_append,ignored,List.append_nil]
    change ((fixed.filter (·.z < z)) ++
      ((placed ++ additions).filter (fun e => e.2.z < z)).map Prod.fst).foldl _ 0 =
      ((fixed.filter (·.z < z)) ++ (placed.filter (fun e => e.2.z < z)).map Prod.fst).foldl _ 0
    rw [priorEq]

/-- Every block of a source row sees the same lower-row placements. -/
theorem foldl_land_layer_mem (fixed : Group n) (blocks : List (Group n)) (z : Nat)
    (row : ∀ g ∈ blocks, ∀ u ∈ g, u.z = z) (placed : List (Site n × Site n)) (dest src : Site n) :
    (dest,src) ∈ blocks.foldl ((physics% land) fixed) placed ↔
      (dest,src) ∈ placed ∨ ∃ g ∈ blocks, src ∈ g ∧
        dest = ⟨(physics% landingHeight) g fixed placed z,src.q⟩ := by
  induction blocks generalizing placed with
  | nil => simp
  | cons block rest ih =>
    have sameRow := row block (by simp)
    have first : (dest,src) ∈ (physics% land) fixed placed block ↔
        (dest,src) ∈ placed ∨ src ∈ block ∧
          dest = ⟨(physics% landingHeight) block fixed placed z,src.q⟩ := by
      cases block with
      | nil => change _ ∈ placed ↔ _; simp
      | cons p ps =>
        have pRow := sameRow p (by simp)
        change (dest,src) ∈ placed ++ (p :: ps).map (fun u =>
          (⟨(physics% landingHeight) (p :: ps) fixed placed p.z,u.q⟩,u)) ↔ _
        rw [List.mem_append,pRow]
        apply or_congr_right
        constructor
        · intro inMap
          obtain ⟨u,hu,eq⟩ := List.mem_map.mp inMap
          have same : u = src := congrArg Prod.snd eq
          subst u
          exact ⟨hu,(congrArg Prod.fst eq).symm⟩
        · rintro ⟨inside,rfl⟩
          exact List.mem_map.mpr ⟨src,inside,rfl⟩
    rw [List.foldl_cons, ih (fun g hg => row g (by simp [hg])), first]
    simp only [landingHeight_after_same_row fixed block _ z placed sameRow, List.mem_cons]
    constructor
    · rintro ((old | ⟨inside,atDest⟩) | ⟨g,inRest,inside,atDest⟩)
      · exact Or.inl old
      · exact Or.inr ⟨block,Or.inl rfl,inside,atDest⟩
      · exact Or.inr ⟨g,Or.inr inRest,inside,atDest⟩
    · rintro (old | ⟨g,(rfl | inRest),inside,atDest⟩)
      · exact Or.inl (Or.inl old)
      · exact Or.inl (Or.inr ⟨inside,atDest⟩)
      · exact Or.inr ⟨g,inRest,inside,atDest⟩

private theorem dropPinAt_stationary_target_origin (x : Skeleton c) (p : Site c.n)
    (fit : p.z < c.H) (pos : 0 < p.z) (pin : Grid.raw .empty x p = .P)
    (blank : Grid.raw .empty x {p with z := p.z-1} = .empty) :
    let t : Site c.n := {p with z := p.z-1}
    t ∈ fixedSites (dropPinAt x p) → (t,p) ∈ settlement (Grid.raw .empty x) c.H [] := by
  let t : Site c.n := {p with z := p.z-1}
  have apart : t ≠ p := by
    intro eq
    have e := congrArg Site.z eq
    change p.z-1 = p.z at e
    omega
  change t ∈ fixedSites (dropPinAt x p) → _
  intro fixed
  have read : Grid.raw .empty (dropPinAt x p) t = .P := by
    rw [dropPinAt_raw x p fit, ite_eq_right apart, ite_eq_left (show t = {p with z := p.z-1} from rfl)]
  let raw := Grid.raw .empty x
  have occupiedP : p ∈ occupied raw c.H := (occupied_iff _ _ _).mpr ⟨fit,by simp [raw,pin]⟩
  obtain ⟨d,origin⟩ := settlement_noncrystal_origin raw c.H [] occupiedP (by simp [raw,pin]) (by simp)
  have hi := unsupported_pin_lands_below x p d pin blank pos origin
  have lo : t.z ≤ d.z := by
    rcases stationary_pin_has_stop _ _ read fixed with onGround | support
    · omega
    · let s : Site c.n := {t with z := t.z-1}
      by_cases ground : t.z = 0
      · omega
      · have off : s ≠ t := by
          intro eq
          have level := congrArg Site.z eq
          change t.z-1 = t.z at level
          omega
        have old := (dropPinAt_fixed_of_other x p fit pos pin blank s off).mp support
        obtain ⟨g,hg,member⟩ := List.mem_flatten.mp old
        have self : (s,s) ∈ settlement raw c.H [] := settlement_keeps_fixed raw c.H [] hg member
        have ordered := settlement_ordered raw c.H [] _ self _ origin rfl (by change t.z-1 < p.z; dsimp [t]; omega)
        change t.z-1 < d.z at ordered
        omega
  have zEq : d.z = t.z := by dsimp [t] at lo ⊢; omega
  have qEq : d.q = p.q := settlement_column raw c.H [] origin
  have eq : d = t := by cases d; cases p; simp_all [t]
  change (t,p) ∈ settlement raw c.H []
  rwa [← eq]

/-- If the drop makes the pin stationary, the unedited input already lands
that pin at exactly the same destination. -/
theorem dropPinOnce_stationary_target_origin (x y : Skeleton c) (step : dropPinOnce x = some y) :
    ∃ p ∈ sites c.n c.H, pinCanDrop x p = true ∧
      let t : Site c.n := {p with z := p.z-1}
      t ∈ fixedSites y → (t,p) ∈ settlement (Grid.raw .empty x) c.H [] := by
  obtain ⟨p,hp,can,rfl⟩ := dropPinOnce_origin x y step
  obtain ⟨upper,lower⟩ := Bool.and_eq_true_iff.mp can
  obtain ⟨zPos,pPin⟩ := Bool.and_eq_true_iff.mp upper
  have pos : 0 < p.z := of_decide_eq_true zPos
  have pin : Grid.raw .empty x p = .P := beq_iff_eq.mp pPin
  let t : Site c.n := {p with z := p.z-1}
  have blank : Grid.raw .empty x t = .empty := beq_iff_eq.mp lower
  have fit := (mem_pin_sites p).mp hp
  exact ⟨p,hp,can,dropPinAt_stationary_target_origin x p fit pos pin blank⟩

/-- The simultaneous lift preserves the common admissibility rules. -/
theorem half_lift_preserves_A {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (valid : A x) (after : A (spatialF x)) (retains : CrystalRetaining x)
    {r s : Nat} {g : Group 4} (w : HalfDoubletWitness x r s g) :
    A (liftOrdinaryPair (spatialF x) r s) := by
  let y := spatialF x
  let a := Grid.raw .empty y
  let b := Grid.raw .empty (liftOrdinaryPair y r s)
  have sFit : s < H := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _
    (w.row 0 (by rfl)))).1
  have rFit : r < H := by have := w.falls; omega
  have row (q : Fin 4) (front : Side.front.keeps q = true) : a ⟨r,q⟩ = .N :=
    (spatialF_read_origin x (w.row q front)).2.trans (w.ordinary q front)
  have band (q : Fin 4) (front : Side.front.keeps q = true) (z : Nat) (zr : r < z) (zs : z ≤ s) :
      a ⟨z,q⟩ = .empty := w.emptyBand z zr zs q front
  have reads (q : Fin 4) (z : Nat) : b ⟨z,q⟩ =
      if Side.front.keeps q then if z = s then .N else if z = r then .empty else a ⟨z,q⟩ else a ⟨z,q⟩ := by
    by_cases fit : z < H
    · simp [b,a,Grid.raw,fit,liftOrdinaryPair,Side.keeps]
    · have neS : z ≠ s := by omega
      have neR : z ≠ r := by omega
      simp [b,a,Grid.raw,fit,neR,neS]
  have same (q : Fin 4) (z : Nat) (hz : z ≠ r) (ht : z ≠ s) : b ⟨z,q⟩ = a ⟨z,q⟩ := by
    rw [reads]; simp [hz,ht]
  have roles (q : Fin 4) (z : Nat) (tag : Role) (nonempty : tag ≠ .empty) (notN : tag ≠ .N) :
      b ⟨z,q⟩ = tag ↔ a ⟨z,q⟩ = tag := by
    rw [reads]
    cases front : Side.front.keeps q
    · rfl
    · by_cases atS : z = s
      · subst z; simp [band q front s w.falls (Nat.le_refl _), Ne.symm nonempty, Ne.symm notN]
      · by_cases atR : z = r
        · subst z; simp [atS,row q front, Ne.symm nonempty, Ne.symm notN]
        · simp [atR,atS]
  have C (q z) := roles q z .C (by decide) (by decide)
  have P (q z) := roles q z .P (by decide) (by decide)
  obtain ⟨pins,prefixPins,lower,bridge⟩ := (admissible_iff_column_rules y).mp after
  apply (admissible_iff_column_rules _).mpr
  refine ⟨(supportedPins_iff _ _).mpr ?_,?_,?_,?_⟩
  · intro z fit q pin cap
    change b ⟨z,q⟩ ≠ .empty
    have old := (P q (z+1)).mp pin
    have live := (supportedPins_iff _ _).mp pins z fit q old cap
    cases front : Side.front.keeps q
    · rw [reads]; simpa [front] using live
    · by_cases atR : z = r
      · subst z
        have blank := band q front (r+1) (by omega) (by have := w.falls; omega)
        cases blank.symm.trans old
      · by_cases atS : z = s
        · subst z; rw [reads]; simp [front]
        · rwa [same q z atR atS]
  · intro z fit q crystal k low pin t le
    exact (P q t).mpr (prefixPins z fit q ((C q z).mp crystal) k low ((P q k).mp pin) t le)
  · intro z fit q crystal pos empty
    change b ⟨z-1,q⟩ = .empty at empty
    have oldC := (C q z).mp crystal
    cases front : Side.front.keeps q
    · have eq (t : Nat) : b ⟨t,q⟩ = a ⟨t,q⟩ := by rw [reads]; simp [front]
      obtain ⟨t,lo,n,space⟩ := lower z fit q oldC pos ((eq _).symm.trans empty)
      exact ⟨t,lo,(eq _).trans n,fun j lj hj => (eq _).trans (space j lj hj)⟩
    have zSide : z < r ∨ s < z := by
      by_cases left : z ≤ r
      · have ne : z ≠ r := fun e => Role.noConfusion ((e ▸ oldC).symm.trans (row q front))
        exact Or.inl (by omega)
      · by_cases right : z ≤ s
        · exact (Role.noConfusion (oldC.symm.trans (band q front z (by omega) right)) : False).elim
        · exact Or.inr (by omega)
    have prevR : z-1 ≠ r := by rcases zSide with l | h <;> have := w.falls <;> omega
    have prevS : z-1 ≠ s := by
      intro eq
      rw [reads, eq] at empty
      simp [front] at empty
    obtain ⟨t,lo,n,space⟩ := lower z fit q oldC pos ((same q (z-1) prevR prevS).symm.trans empty)
    rcases zSide with zR | zS
    · exact ⟨t,lo,(same q t (by omega) (by have := w.falls; omega)).trans n,
        fun j lj hj => (same q j (by omega) (by have := w.falls; omega)).trans (space j lj hj)⟩
    · by_cases tBelow : t < s
      · exact ⟨s,zS,by change b ⟨s,q⟩ = .N; rw [reads]; simp [front],fun j lj hj =>
          (same q j (by have := w.falls; omega) (by omega)).trans (space j (by omega) hj)⟩
      · have nt : t ≠ s := fun e => Role.noConfusion ((e ▸ n).symm.trans (band q front s w.falls (Nat.le_refl _)))
        exact ⟨t,lo,(same q t (by have := w.falls; omega) nt).trans n,
          fun j lj hj => (same q j (by have := w.falls; omega) (by omega)).trans (space j lj hj)⟩
  · intro q l u lu fit cL cU gap
    have oldL := (C q l).mp cL
    have oldU := (C q u).mp cU
    cases front : Side.front.keeps q
    · have eq (z : Nat) : b ⟨z,q⟩ = a ⟨z,q⟩ := by rw [reads]; simp [front]
      obtain ⟨k,lk,ku,hole⟩ := gap
      obtain ⟨cover,j,t,lj,jt,tu,nj,nt⟩ := bridge q l u lu fit oldL oldU ⟨k,lk,ku,(eq k).symm.trans hole⟩
      exact ⟨fun empty => cover ((eq _).symm.trans empty),j,t,lj,jt,tu,(eq _).trans nj,(eq _).trans nt⟩
    have side (z : Nat) (atC : a ⟨z,q⟩ = .C) : z < r ∨ s < z := by
      by_cases lo : z < r
      · exact Or.inl lo
      · have ne : z ≠ r := fun e => Role.noConfusion ((e ▸ atC).symm.trans (row q front))
        by_cases hi : z ≤ s
        · exact (Role.noConfusion (atC.symm.trans (band q front z (by omega) hi)) : False).elim
        · exact Or.inr (by omega)
    have hasOldGap : ∃ z, l < z ∧ z < u ∧ a ⟨z,q⟩ = .empty := by
      obtain ⟨k,lk,ku,hole⟩ := gap
      change b ⟨k,q⟩ = .empty at hole
      by_cases eqR : k = r
      · subst k
        have uS : s < u := (side u oldU).resolve_left (by omega)
        exact ⟨s,by have := w.falls; omega,uS,band q front s w.falls (Nat.le_refl _)⟩
      · have neS : k ≠ s := by
          intro atS; subst k; rw [reads] at hole; simp [front] at hole
        exact ⟨k,lk,ku,(same q k eqR neS).symm.trans hole⟩
    obtain ⟨cover,j,t,lj,jt,tu,nj,nt⟩ := bridge q l u lu fit oldL oldU hasOldGap
    have staysCovered : b ⟨l+1,q⟩ ≠ .empty := by
      rw [reads]
      simp only [front, ite_true]
      have neR := half_doublet_landing_not_crystal_cover x valid retains w front lu fit oldL oldU
      split
      · decide
      · simpa [Ne.symm neR] using cover
    let move := fun z => if z = r then s else z
    have ord (z : Nat) (n : a ⟨z,q⟩ = .N) : b ⟨move z,q⟩ = .N := by
      by_cases atR : z = r
      · subst z; simp [move,reads,front]
      · have neS : z ≠ s := fun e => Role.noConfusion ((e ▸ n).symm.trans (band q front s w.falls (Nat.le_refl _)))
        simpa [move,atR] using (same q z atR neS).trans n
    have ju : move j < u := by
      by_cases atR : j = r
      · subst j; simp [move]; exact (side u oldU).resolve_left (by omega)
      · simp [move,atR]; omega
    have tv : move t < u := by
      by_cases atR : t = r
      · subst t; simp [move]; exact (side u oldU).resolve_left (by omega)
      · simpa [move,atR] using tu
    have lv : l < move j := by
      by_cases atR : j = r
      · subst j; simp [move]; have := w.falls; omega
      · simpa [move,atR] using lj
    have order : move j < move t := by
      by_cases atR : j = r
      · subst j
        have different : t ≠ r := by omega
        have above : s < t := by
          apply Classical.byContradiction
          intro small
          exact Role.noConfusion (nt.symm.trans (band q front t jt (Nat.le_of_not_gt small)))
        simpa [move,different] using above
      · by_cases atT : t = r
        · subst t; simp [move,atR]; have := w.falls; omega
        · simpa [move,atR,atT] using jt
    exact ⟨staysCovered,move j,move t,lv,order,tv,ord j nj,ord t nt⟩

private theorem range_filter_add_site (test : Nat → Bool) {u cap : Nat}
    (fit : u < cap) (absent : test u = false) :
    ((List.range cap).filter (fun z => (z == u) || test z)).length =
      ((List.range cap).filter test).length + 1 := by
  induction cap with
  | zero => omega
  | succ cap ih =>
    rw [List.range_succ, List.filter_append, List.filter_append, List.length_append, List.length_append]
    by_cases here : cap = u
    · subst cap
      have agree : (List.range u).filter (fun z => (z == u) || test z) = (List.range u).filter test := by
        apply List.filter_congr
        intro z hz
        have ne : z ≠ u := Nat.ne_of_lt (List.mem_range.mp hz)
        simp [ne]
      simp [agree, absent]
    · have below : u < cap := by omega
      rw [ih below]
      cases tested : test cap <;> simp [here,tested] <;> omega

/-- Inverse lifting preserves D: neither the ground pin nor the number of
vacancies below the first crystal changes. -/
theorem half_lift_preserves_D {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    {r s : Nat} {g : Group 4} (w : HalfDoubletWitness x r s g)
    (q : Fin 4) (front : Side.front.keeps q = true) :
    supportedColumnD (columnProfile (liftOrdinaryPair (spatialF x) r s) q) =
      supportedColumnD (columnProfile (spatialF x) q) := by
  let y := spatialF x
  let a (z : Nat) := Grid.raw .empty y ⟨z,q⟩
  let b (z : Nat) := Grid.raw .empty (liftOrdinaryPair y r s) ⟨z,q⟩
  have rs := w.falls
  have sFit : s < H := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _
    (w.row q front))).1
  have atR : a r = .N := (spatialF_read_origin x (w.row q front)).2.trans (w.ordinary q front)
  have atS : a s = .empty := w.emptyBand s rs (Nat.le_refl _) q front
  have read (z : Nat) : b z = if z = s then .N else if z = r then .empty else a z := by
    by_cases fit : z < H
    · have keep : q.val < 2 := by simpa [Side.keeps] using front
      simp [b,a,Grid.raw,fit,liftOrdinaryPair,keep]
    · have neS : z ≠ s := by omega
      have neR : z ≠ r := by omega
      simp [b,a,Grid.raw,fit,neS,neR]
  have crystals : (fun z => b z == .C) = (fun z => a z == .C) := by
    funext z
    rw [read]
    by_cases zs : z = s
    · subst z; rw [ite_eq_left rfl,atS]; decide
    · by_cases zr : z = r
      · subst z; rw [ite_eq_right zs,ite_eq_left rfl,atR]; decide
      · simp [zs,zr]
  have ground : (b 0 == .P) = (a 0 == .P) := by
    rw [read]
    have ns : (0 : Nat) ≠ s := by omega
    by_cases zr : (0 : Nat) = r
    · rw [ite_eq_right ns, ite_eq_left zr, zr, atR] <;> decide
    · simp [ns,zr]
  change (match (List.range H).find? (fun z => b z == .C) with
    | none => true
    | some t => (b 0 == Role.P) || 2 ≤ ((List.range t).filter (fun z => b z == Role.empty)).length) =
    (match (List.range H).find? (fun z => a z == .C) with
    | none => true
    | some t => (a 0 == Role.P) || 2 ≤ ((List.range t).filter (fun z => a z == Role.empty)).length)
  rw [crystals]
  cases first : (List.range H).find? (fun z => a z == .C) with
  | none => rfl
  | some top =>
    have peak : a top = .C := beq_iff_eq.mp (List.find?_some (p := fun z => a z == .C) first)
    have outside : top < r ∨ s < top := by
      by_cases low : top < r
      · exact Or.inl low
      · right
        apply Classical.byContradiction
        intro high
        have different : top ≠ r := by intro eq; subst top; simp [atR] at peak
        have vacant := w.emptyBand top (by omega) (by omega) q front
        exact Role.noConfusion (peak.symm.trans vacant)
    have count : ((List.range top).filter (fun z => b z == .empty)).length =
        ((List.range top).filter (fun z => a z == .empty)).length := by
      rcases outside with low | high
      · congr 1
        apply List.filter_congr
        intro z hz
        have mem := List.mem_range.mp hz
        rw [read,ite_eq_right (show z ≠ s by omega),ite_eq_right (show z ≠ r by omega)]
      · let common (z : Nat) := (z != s) && (a z == .empty)
        have original : (fun z => (z == s) || common z) = (fun z => a z == .empty) := by
          funext z
          by_cases eq : z = s
          · subst z; simp [atS]
          · have miss : (z == s) = false := Bool.eq_false_iff.mpr fun hit => eq (beq_iff_eq.mp hit)
            have keep : (z != s) = true := bne_iff_ne.mpr eq
            simp [common,miss,keep]
        have lifted : (fun z => (z == r) || common z) = (fun z => b z == .empty) := by
          funext z
          rw [read]
          by_cases zr : z = r
          · subst z; simp [show r ≠ s from Nat.ne_of_lt rs]
          · by_cases zs : z = s
            · subst z
              have miss : (s == r) = false := Bool.eq_false_iff.mpr fun hit => zr (beq_iff_eq.mp hit)
              simp [common,miss,show (Role.N == Role.empty) = false by decide]
            · have miss : (z == r) = false := Bool.eq_false_iff.mpr fun hit => zr (beq_iff_eq.mp hit)
              have keep : (z != s) = true := bne_iff_ne.mpr zs
              simp [common,zs,zr,miss,keep]
        have firstCount := range_filter_add_site common high (by simp [common])
        have nextCount := range_filter_add_site common (show r < top by omega)
          (by simp [common,atR,show (Role.N == Role.empty) = false by decide])
        rw [original] at firstCount
        rw [lifted] at nextCount
        exact nextCount.trans firstCount.symm
    simp only [ground,count]

/-- An admissible tail extension preserves each supported-column verdict. -/
theorem columnB_eq_of_columnPrefix {a b : Skeleton (HalfFour H positive)}
    (prefixAB : ColumnPrefix a b) (validA : A a) (validB : A b) (q : Fin 4) :
    columnB (columnProfile a q) = columnB (columnProfile b q) := by
  obtain ⟨cut,_,read,retain⟩ := prefixAB q
  have equal : ∀ z : Fin H, z.val < cut → columnProfile a q z = columnProfile b q z := by
    intro z low
    simpa [columnProfile,low] using read z
  have left : ∀ z : Fin H, columnProfile a q z = .C → z.val < cut := by
    intro z crystal
    apply Classical.byContradiction
    intro out
    have empty := read z
    simp [out] at empty
    exact Role.noConfusion (crystal.symm.trans empty)
  have right : ∀ z : Fin H, columnProfile b q z = .C → z.val < cut := fun z => retain z
  have test := supportedColumn_tail_invariant cut equal left right
  unfold columnB
  rw [show admissible ((List.finRange H).map (columnProfile a q)) = true from validA q,
    show admissible ((List.finRange H).map (columnProfile b q)) = true from validB q, test]

/-- The direct branch of half recognition is invariant under admissible tail extensions. -/
theorem acceptsHalfArb_tail_invariant_of_pairB {a b : Skeleton (HalfFour H positive)}
    (prefixAB : ColumnPrefix a b) (stableA : Stable a) (stableB : Stable b)
    (validA : A a) (validB : A b)
    (left : columnB (columnProfile a 0) = true) (right : columnB (columnProfile a 1) = true) :
    acceptsHalfArb a = acceptsHalfArb b := by
  have same : pairB a = pairB b := by
    unfold pairB
    rw [columnB_eq_of_columnPrefix prefixAB validA validB 0,
      columnB_eq_of_columnPrefix prefixAB validA validB 1]
  have source : pairB a = true := Bool.and_eq_true_iff.mpr ⟨left,right⟩
  have target : pairB b = true := same.symm.trans source
  have yesA := (acceptsHalfArb_iff a).mpr ⟨stableA,validA,by simp [pairPreimage,source]⟩
  have yesB := (acceptsHalfArb_iff b).mpr ⟨stableB,validB,by simp [pairPreimage,target]⟩
  exact yesA.trans yesB.symm

/-- A failed E interval after inverse lifting straddles the edited band when D is false. -/
theorem half_lift_failed_interval_crosses_band {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (half : StandardHalf x) (valid : A x) (retains : CrystalRetaining x)
    {r s : Nat} {g : Group 4} (w : HalfDoubletWitness x r s g)
    (before : ∀ q, Side.front.keeps q = true → supportedColumn (columnProfile x q) = true)
    {q : Fin 4} (front : Side.front.keeps q = true) {lo top : Nat}
    (gap : HalfEFailure (liftOrdinaryPair (spatialF x) r s) q lo top)
    (notD : supportedColumnD (columnProfile (spatialF x) q) = false) : lo ≤ r ∧ s + 1 < top := by
  let y := spatialF x
  let a (z : Nat) := Grid.raw .empty y ⟨z,q⟩
  let b (z : Nat) := Grid.raw .empty (liftOrdinaryPair y r s) ⟨z,q⟩
  have rs := w.falls
  have sFit : s < H := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _
    (w.row q front))).1
  have read (z : Nat) : b z = if z = s then .N else if z = r then .empty else a z := by
    by_cases fit : z < H
    · have keep : q.val < 2 := by simpa [Side.keeps] using front
      simp [b,a,Grid.raw,fit,liftOrdinaryPair,keep]
    · have neS : z ≠ s := by omega
      have neR : z ≠ r := by omega
      simp [b,a,Grid.raw,fit,neS,neR]
  have unchanged (z : Nat) (notR : z ≠ r) (notS : z ≠ s) : b z = a z := by
    simp [read,notR,notS]
  have band (z : Nat) (low : r ≤ z) (high : z ≤ s) : b z ≠ .C := by
    rw [read]
    by_cases atS : z = s
    · simp [atS]
    · by_cases atR : z = r
      · rw [ite_eq_right atS,ite_eq_left atR]; decide
      · have vacant := w.emptyBand z (by omega) high q front
        change a z = .empty at vacant
        simp [atS,atR,vacant]
  have oldC (z : Nat) : b z = .C ↔ a z = .C := by
    by_cases inBand : r ≤ z ∧ z ≤ s
    · have noC : a z ≠ .C := by
        by_cases row : z = r
        · subst z
          have material : a r = .N := (spatialF_read_origin x (w.row q front)).2.trans (w.ordinary q front)
          simp [material]
        · have vacant := w.emptyBand z (by omega) inBand.2 q front
          change a z = .empty at vacant
          simp [vacant]
      simp [band z inBand.1 inBand.2,noC]
    · rw [unchanged z (by omega) (by omega)]
  have minimum := gap.lower
  have topOutside : top < r ∨ s < top := by
    by_cases low : top < r
    · exact Or.inl low
    · right
      apply Classical.byContradiction
      intro high
      exact band top (by omega) (by omega) gap.crystal
  have notOutside (apart : ∀ z, lo ≤ z → z < top → z ≠ r ∧ z ≠ s) : False := by
    have same (z : Nat) (low : lo ≤ z) (high : z < top) : b z = a z :=
      unchanged z (apart z low high).1 (apart z low high).2
    have old : HalfEFailure y q lo top := {
      fits := gap.fits
      lower := gap.lower
      crystal := (oldC top).mp gap.crystal
      foot := (same (top-1) (by omega) (by omega)).symm.trans gap.foot
      short := fun ⟨u,v⟩ => gap.short ⟨(oldC (top+1)).mpr u,(oldC (top+2)).mpr v⟩
      previous := fun pos => (oldC (lo-1)).mp (gap.previous pos)
      between := fun z low high c => gap.between z low high ((oldC z).mpr c)
      noGround := fun zero => (same 0 (by omega) (by omega)).symm.trans (gap.noGround zero)
      noPair := fun z low high ⟨m,n⟩ => gap.noPair z low high
        ⟨(same z low (by omega)).trans m,(same (z+1) (by omega) high).trans n⟩
      noPin := by
        intro pin
        have p : a 0 = .P := by simp [a,Grid.raw,positive,pin]
        have ns : (0 : Nat) ≠ s := by omega
        have nr : (0 : Nat) ≠ r := by
          intro eq
          have material : a r = .N := (spatialF_read_origin x (w.row q front)).2.trans (w.ordinary q front)
          exact Role.noConfusion (p.symm.trans (eq.symm ▸ material))
        have bp := (unchanged 0 nr ns).trans p
        apply gap.noPin
        simpa [b,Grid.raw,positive] using bp }
    rcases half_lift_restores_all_failed_intervals x half valid retains w before front old notD with
      foot | ⟨z,lower,upper,u,v⟩
    · exact Role.noConfusion (gap.foot.symm.trans foot)
    · exact gap.noPair z lower upper ⟨u,v⟩
  have loBound : lo ≤ r := by
    apply Classical.byContradiction
    intro high
    have prev : b (lo-1) = .C := gap.previous (by omega)
    have after : s < lo-1 := by
      apply Classical.byContradiction
      intro beforeS
      exact band (lo-1) (by omega) (by omega) prev
    exact notOutside fun z low _ => ⟨by omega,by omega⟩
  have sBound : s < top := by
    rcases topOutside with low | high
    · exact (notOutside fun z _ high => ⟨by omega,by omega⟩).elim
    · exact high
  refine ⟨loBound,?_⟩
  apply Classical.byContradiction
  intro high
  have eq : top-1 = s := by omega
  have vacant : b (top-1) = .empty := gap.foot
  rw [eq,read,ite_eq_left rfl] at vacant
  cases vacant

private theorem landing_blocker_fold_le (block : Group n) (points : Group n) (base bound : Nat) :
    points.foldl (fun top p => if block.any (·.q == p.q) then max top (p.z + 1) else top) base ≤ bound ↔
      base ≤ bound ∧ ∀ p ∈ points, block.any (·.q == p.q) = true → p.z + 1 ≤ bound := by
  induction points generalizing base with
  | nil => simp
  | cons p rest ih =>
    rw [List.foldl_cons, ih]
    by_cases hit : block.any (·.q == p.q) = true
    · rw [ite_eq_left hit, Nat.max_le]
      constructor
      · rintro ⟨⟨start,head⟩,tail⟩
        exact ⟨start,fun q hq ok => by
          rcases List.mem_cons.mp hq with rfl | inRest
          · exact head
          · exact tail q inRest ok⟩
      · rintro ⟨start,all⟩
        exact ⟨⟨start,all p (by simp) hit⟩,fun q hq ok => all q (by simp [hq]) ok⟩
    · rw [ite_eq_right hit]
      constructor
      · rintro ⟨start,tail⟩
        exact ⟨start,fun q hq ok => by
          rcases List.mem_cons.mp hq with rfl | inRest
          · exact (hit ok).elim
          · exact tail q inRest ok⟩
      · rintro ⟨start,all⟩
        exact ⟨start,fun q hq ok => all q (by simp [hq]) ok⟩

/-- Landing height depends on the set of relevant blockers, regardless of list order
or whether each blocker comes from a stationary site or an earlier moving row. -/
theorem landingHeight_eq_of_blocker_membership (a b fa fb : Group n)
    (pa pb : List (Site n × Site n)) (za zb : Nat)
    (same : ∀ p : Site n,
      (p ∈ fa.filter (·.z < za) ++ (pa.filter (fun e => e.2.z < za)).map Prod.fst ∧
        a.any (·.q == p.q) = true) ↔
      (p ∈ fb.filter (·.z < zb) ++ (pb.filter (fun e => e.2.z < zb)).map Prod.fst ∧
        b.any (·.q == p.q) = true)) :
    (physics% landingHeight) a fa pa za = (physics% landingHeight) b fb pb zb := by
  change (fa.filter (·.z < za) ++ (pa.filter (fun e => e.2.z < za)).map Prod.fst).foldl _ 0 =
    (fb.filter (·.z < zb) ++ (pb.filter (fun e => e.2.z < zb)).map Prod.fst).foldl _ 0
  apply Nat.le_antisymm
  · apply (landing_blocker_fold_le _ _ _ _).mpr
    refine ⟨Nat.zero_le _,fun p hp hit => ?_⟩
    have rhs := (same p).mp ⟨hp,hit⟩
    exact ((landing_blocker_fold_le _ _ _ _).mp (Nat.le_refl _)).2 p rhs.1 rhs.2
  · apply (landing_blocker_fold_le _ _ _ _).mpr
    refine ⟨Nat.zero_le _,fun p hp hit => ?_⟩
    have lhs := (same p).mpr ⟨hp,hit⟩
    exact ((landing_blocker_fold_le _ _ _ _).mp (Nat.le_refl _)).2 p lhs.1 lhs.2

private theorem crystal_iff_of_columnPrefix {a b : Skeleton c} (pref : ColumnPrefix a b)
    (z : Fin c.H) (q : Fin c.n) : a z q = .C ↔ b z q = .C := by
  obtain ⟨cut,_,read,keeps⟩ := pref q
  by_cases low : z.val < cut
  · rw [read z,ite_eq_left low]
  · rw [read z,ite_eq_right low]
    exact ⟨fun impossible => Role.noConfusion impossible,fun crystal => (low (keeps z crystal)).elim⟩

private theorem highestCrystal_eq_of_columnPrefix {a b : Skeleton (HalfFour H positive)}
    (pref : ColumnPrefix a b) (q : Fin 4) :
    highestCrystal (columnProfile a q) = highestCrystal (columnProfile b q) := by
  unfold highestCrystal
  congr 1
  funext z
  exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact crystal_iff_of_columnPrefix pref z q)

private theorem front_new_site_is_leaf {raw : Raw 4 Role} {u v w : Site 4}
    (ordinary : raw u = .N) (frontV : Side.front.keeps v.q = true) (frontW : Side.front.keeps w.q = true)
    (left : connected raw u v = true) (right : connected raw u w = true) : v = w ∧ u.z = v.z := by
  have geometry {p : Site 4} (edge : connected raw u p = true) :
      u.z = p.z ∧ ringAdjacent u.q p.q = true := by
    have noVertical : (Role.N == Role.C) = false := by decide
    simp only [connected,ordinary,noVertical,Bool.false_and,Bool.false_or] at edge
    obtain ⟨conditions,around⟩ := Bool.and_eq_true_iff.mp edge
    exact ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp conditions).2,around⟩
  have unique : ∀ a b c : Fin 4, Side.front.keeps a = true → Side.front.keeps b = true →
      ringAdjacent c a = true → ringAdjacent c b = true → a = b := by decide +kernel
  obtain ⟨zV,adjV⟩ := geometry left
  obtain ⟨zW,adjW⟩ := geometry right
  have sameQ := unique v.q w.q u.q frontV frontW adjV adjW
  exact ⟨by cases v; cases w; simp_all,zV⟩

/-- Added ordinary cells on a two-column tail are leaves. Every site of an
extended path to an old site either has an old path itself or is joined to one
at the same height by a single horizontal edge. -/
private theorem half_prefix_path_core {a b : Skeleton (HalfFour H positive)}
    (pref : ColumnPrefix a b) (half : StandardHalf b) {p u : Site 4}
    (anchor : p ∈ occupied (Grid.raw .empty a) H)
    (path : ConnectedIn (occupied (Grid.raw .empty b) H) (connected (Grid.raw .empty b)) u p) :
    (u ∈ occupied (Grid.raw .empty a) H ∧
      ConnectedIn (occupied (Grid.raw .empty a) H) (connected (Grid.raw .empty a)) u p) ∨
    (u ∉ occupied (Grid.raw .empty a) H ∧ ∃ v ∈ occupied (Grid.raw .empty a) H,
      connected (Grid.raw .empty b) u v = true ∧ u.z = v.z ∧
        ConnectedIn (occupied (Grid.raw .empty a) H) (connected (Grid.raw .empty a)) v p) := by
  let ra := Grid.raw .empty a
  let rb := Grid.raw .empty b
  let old := occupied ra H
  let extended := occupied rb H
  have front {s : Site 4} (live : s ∈ extended) : Side.front.keeps s.q = true := by
    obtain ⟨fit,nonempty⟩ := (occupied_iff rb H s).mp live
    have inside : s.q.val < 2 := by
      apply Classical.byContradiction
      intro outside
      apply nonempty
      have cut := half.2 ⟨s.z,fit⟩ s.q (by omega)
      simpa [rb,Grid.raw,fit] using cut
    simpa [Side.keeps] using inside
  have readOld {s : Site 4} (live : s ∈ old) : rb s = ra s :=
    columnPrefix_keeps pref s ((occupied_iff ra H s).mp live).2
  have onlyOrdinary {s t : Site 4} (live : s ∈ extended) (new : s ∉ old)
      (adjacent : connected rb s t = true) : rb s = .N := by
    obtain ⟨fit,nonempty⟩ := (occupied_iff rb H s).mp live
    cases role : rb s with
    | empty => exact (nonempty role).elim
    | N => rfl
    | P =>
      have never : connected rb s t = false := by simp [connected,role]
      simp [never] at adjacent
    | C =>
      have bCrystal : b ⟨s.z,fit⟩ s.q = .C := by simpa [rb,Grid.raw,fit] using role
      have aCrystal := (crystal_iff_of_columnPrefix pref ⟨s.z,fit⟩ s.q).mpr bCrystal
      exact (new ((occupied_iff ra H s).mpr ⟨fit,by simp [ra,Grid.raw,fit,aCrystal]⟩)).elim
  change Reaches extended (connected rb) (fun s => decide (s = p)) u at path
  induction path with
  | @seed s live eq =>
    have same : s = p := of_decide_eq_true eq
    subst s
    exact Or.inl ⟨anchor,.seed anchor (by simp)⟩
  | @step s t sLive edge rest ih =>
    have tLive := reaches_domain rest
    by_cases oldS : s ∈ old
    · rcases ih with ⟨oldT,reach⟩ | ⟨newT,v,_,edgeTV,_,reach⟩
      · have sameEdge : connected ra s t = true := by
          simpa only [connected,readOld oldS,readOld oldT] using edge
        exact Or.inl ⟨oldS,.step oldS sameEdge reach⟩
      · have rev : connected rb t s = true := by rwa [connected_symmetric]
        have role := onlyOrdinary tLive newT rev
        have oldV := reaches_domain reach
        have bounds := (occupied_iff ra H v).mp oldV
        have vIn : v ∈ extended := (occupied_iff rb H v).mpr ⟨bounds.1,(readOld oldV).symm ▸ bounds.2⟩
        have same := (front_new_site_is_leaf role (front sLive) (front vIn) rev edgeTV).1
        exact Or.inl ⟨oldS,same.symm ▸ reach⟩
    · rcases ih with ⟨oldT,reach⟩ | ⟨newT,v,oldV,edgeTV,_,_⟩
      · have role := onlyOrdinary sLive oldS edge
        exact Or.inr ⟨oldS,t,oldT,edge,(front_new_site_is_leaf role (front tLive) (front tLive) edge edge).2,reach⟩
      · have rev : connected rb t s = true := by rwa [connected_symmetric]
        have role := onlyOrdinary tLive newT rev
        have bounds := (occupied_iff ra H v).mp oldV
        have vIn : v ∈ extended := (occupied_iff rb H v).mpr ⟨bounds.1,(readOld oldV).symm ▸ bounds.2⟩
        have same := (front_new_site_is_leaf role (front sLive) (front vIn) rev edgeTV).1
        exact (oldS (same.symm ▸ oldV)).elim

/-- For any old site, its adhesion group's bottom row is invariant under
adding a crystal-preserving tail to a two-column half. -/
theorem half_columnPrefix_group_min {a b : Skeleton (HalfFour H positive)}
    (pref : ColumnPrefix a b) (half : StandardHalf b) {g h : Group 4} {p : Site 4}
    (gMem : g ∈ adhesionGroups (Grid.raw .empty a) H) (hMem : h ∈ adhesionGroups (Grid.raw .empty b) H)
    (inG : p ∈ g) (inH : p ∈ h) {m : Nat}
    (minimum : (g.map Site.z).min? = some m) : (h.map Site.z).min? = some m := by
  let ra := Grid.raw .empty a
  let rb := Grid.raw .empty b
  let old := occupied ra H
  let extended := occupied rb H
  have readOld (s : Site 4) (live : s ∈ old) : rb s = ra s :=
    columnPrefix_keeps pref s ((occupied_iff ra H s).mp live).2
  have extendsDomain (s : Site 4) (live : s ∈ old) : s ∈ extended := by
    obtain ⟨fit,material⟩ := (occupied_iff ra H s).mp live
    exact (occupied_iff rb H s).mpr ⟨fit,by rwa [readOld s live]⟩
  obtain ⟨w,hw,atBottom⟩ := List.mem_map.mp (List.min?_eq_some_iff.mp minimum).1
  have pathOld : ConnectedIn old (connected ra) w p := adhesionGroups_connectedIn ra H gMem hw inG
  have pathExtended : ConnectedIn extended (connected rb) w p := by
    apply reaches_map old extended (connected ra) (connected rb)
      (fun s => decide (s = p)) (fun s => decide (s = p)) id
    · exact extendsDomain
    · intro s hs t ht edge
      simpa only [id_eq,connected,readOld s hs,readOld t ht] using edge
    · intro s hs target
      exact .seed (extendsDomain s hs) target
    · exact pathOld
  have wInH := adhesionGroups_closed rb H hMem inH pathExtended
  apply List.min?_eq_some_iff.mpr
  refine ⟨List.mem_map.mpr ⟨w,wInH,atBottom⟩,?_⟩
  intro row rowMem
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp rowMem
  have path := adhesionGroups_connectedIn rb H hMem hs inH
  have pOld := adhesionGroups_occupied ra H gMem inG
  have lower (t : Site 4) (tPath : ConnectedIn old (connected ra) t p) : m ≤ t.z :=
    (List.min?_eq_some_iff.mp minimum).2 t.z
      (List.mem_map.mpr ⟨t,adhesionGroups_closed ra H gMem inG tPath,rfl⟩)
  rcases half_prefix_path_core pref half pOld path with ⟨_,core⟩ | ⟨_,t,_,_,sameZ,core⟩
  · exact lower s core
  · rw [sameZ]; exact lower t core

/-- Both crystal peaks and all row reads at or below the lower peak are shared
by a crystal-preserving prefix and its tail extension. -/
theorem half_columnPrefix_peak_band {a b : Skeleton (HalfFour H positive)}
    (pref : ColumnPrefix a b) {z0 z1 : Fin H}
    (first : highestCrystal (columnProfile a 0) = some z0)
    (second : highestCrystal (columnProfile a 1) = some z1) :
    highestCrystal (columnProfile b 0) = some z0 ∧
    highestCrystal (columnProfile b 1) = some z1 ∧
    ∀ z ≤ min z0.val z1.val, ∀ q : Fin 4, Side.front.keeps q = true →
      Grid.raw .empty a ⟨z,q⟩ = Grid.raw .empty b ⟨z,q⟩ := by
  refine ⟨(highestCrystal_eq_of_columnPrefix pref 0).symm.trans first,
    (highestCrystal_eq_of_columnPrefix pref 1).symm.trans second,?_⟩
  have belowCrystal {q : Fin 4} (top : Fin H) (crystal : a top q = .C) (z : Nat) (below : z ≤ top.val) :
      Grid.raw .empty a ⟨z,q⟩ = Grid.raw .empty b ⟨z,q⟩ := by
    obtain ⟨cut,_,read,keeps⟩ := pref q
    have peak : top.val < cut := keeps top ((crystal_iff_of_columnPrefix pref top q).mp crystal)
    have fit : z < H := Nat.lt_of_le_of_lt below top.isLt
    have agrees : a ⟨z,fit⟩ q = b ⟨z,fit⟩ q := by
      rw [read ⟨z,fit⟩,ite_eq_left (show z < cut by omega)]
    simpa [Grid.raw,fit] using agrees
  intro z below q keep
  rcases fourColumns q with rfl | rfl | rfl | rfl
  · exact belowCrystal z0 (beq_iff_eq.mp (List.find?_some (p := fun t => columnProfile a 0 t == .C) first))
      z (Nat.le_trans below (Nat.min_le_left _ _))
  · exact belowCrystal z1 (beq_iff_eq.mp (List.find?_some (p := fun t => columnProfile a 1 t == .C) second))
      z (Nat.le_trans below (Nat.min_le_right _ _))
  · cases keep
  · cases keep

private theorem above_find_last_row {test : Nat → Bool} {cap r : Nat}
    (found : (List.range cap).reverse.find? test = some r) {z : Nat}
    (above : r < z) (fit : z < cap) : test z = false := by
  induction cap with
  | zero => omega
  | succ cap ih =>
    rw [List.range_succ,List.reverse_append] at found
    by_cases hit : test cap = true
    · simp [hit] at found
      omega
    · have miss : test cap = false := Bool.eq_false_iff.mpr hit
      simp [miss] at found
      by_cases last : z = cap
      · simpa [last] using miss
      · exact ih found (by omega)

private theorem common_lift_rows_geometry {a b : Skeleton (HalfFour H positive)}
    (pref : ColumnPrefix a b) (half : StandardHalf b) :
    ∃ rows : Option (Nat × Nat), liftedPair a = rows.map (fun p => liftOrdinaryPair a p.1 p.2) ∧
      liftedPair b = rows.map (fun p => liftOrdinaryPair b p.1 p.2) ∧
      ∀ r s, rows = some (r,s) → r < s ∧ s < H ∧
        (∀ q, Side.front.keeps q = true → ∃ top : Fin H, s < top.val ∧ b top q = .C) ∧
        (∀ q, Side.front.keeps q = true → Grid.raw .empty a ⟨r,q⟩ = .N ∧ Grid.raw .empty b ⟨r,q⟩ = .N) ∧
        (∀ z, r < z → z ≤ s → ∀ q, Side.front.keeps q = true →
          Grid.raw .empty a ⟨z,q⟩ = .empty ∧ Grid.raw .empty b ⟨z,q⟩ = .empty) := by
  have peak0 := highestCrystal_eq_of_columnPrefix pref 0
  have peak1 := highestCrystal_eq_of_columnPrefix pref 1
  cases first : highestCrystal (columnProfile a 0) with
  | none => exact ⟨none, by simp [liftedPair,first], by simp [liftedPair,← peak0,first], by simp⟩
  | some z0 =>
    cases second : highestCrystal (columnProfile a 1) with
    | none => exact ⟨none, by simp [liftedPair,first,second], by simp [liftedPair,← peak0,← peak1,first,second],by simp⟩
    | some z1 =>
      obtain ⟨firstB,secondB,sameBand⟩ := half_columnPrefix_peak_band pref first second
      by_cases equal : z0.val = z1.val
      · exact ⟨none,by simp [liftedPair,first,second,equal],by simp [liftedPair,firstB,secondB,equal],by simp⟩
      let p : Site 4 := if z0.val < z1.val then ⟨z0.val,0⟩ else ⟨z1.val,1⟩
      let ra := Grid.raw .empty a
      let rb := Grid.raw .empty b
      have pCol : Side.front.keeps p.q = true := by dsimp [p]; split <;> rfl
      have pRow : p.z = min z0.val z1.val := by
        dsimp [p]
        split
        · next lt => exact (Nat.min_eq_left (Nat.le_of_lt lt)).symm
        · next notLt => exact (Nat.min_eq_right (Nat.le_of_not_gt notLt)).symm
      have pFit : p.z < H := by rw [pRow]; exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) z0.isLt
      have pC : ra p = .C := by
        have c0 := beq_iff_eq.mp (List.find?_some (p := fun t => columnProfile a 0 t == .C) first)
        have c1 := beq_iff_eq.mp (List.find?_some (p := fun t => columnProfile a 1 t == .C) second)
        dsimp [p]
        split
        · simpa [ra,Grid.raw,z0.isLt,columnProfile] using c0
        · simpa [ra,Grid.raw,z1.isLt,columnProfile] using c1
      have pB : rb p = .C := by
        have eq := sameBand p.z (by omega) p.q pCol
        have eta : (⟨p.z,p.q⟩ : Site 4) = p := by cases p; rfl
        have reads : ra p = rb p := by simpa only [eta] using eq
        exact reads.symm.trans pC
      have foundA : ((adhesionGroups ra H).find? (·.contains p)).isSome := by
        obtain ⟨g,hg,mem⟩ := adhesionGroups_cover ra H ((occupied_iff ra H p).mpr ⟨pFit,by simp [pC]⟩)
        exact List.find?_isSome.mpr ⟨g,hg,by simpa using mem⟩
      have foundB : ((adhesionGroups rb H).find? (·.contains p)).isSome := by
        obtain ⟨g,hg,mem⟩ := adhesionGroups_cover rb H ((occupied_iff rb H p).mpr ⟨pFit,by simp [pB]⟩)
        exact List.find?_isSome.mpr ⟨g,hg,by simpa using mem⟩
      cases selectedA : (adhesionGroups ra H).find? (·.contains p) with
      | none => rw [selectedA] at foundA; cases foundA
      | some g =>
        cases selectedB : (adhesionGroups rb H).find? (·.contains p) with
        | none => rw [selectedB] at foundB; cases foundB
        | some h =>
          have inG : p ∈ g := by simpa using List.find?_some (p := fun group : Group 4 => group.contains p) selectedA
          have inH : p ∈ h := by simpa using List.find?_some (p := fun group : Group 4 => group.contains p) selectedB
          cases minimum : (g.map Site.z).min? with
          | none =>
            have blank := List.min?_eq_none_iff.mp minimum
            have member : p.z ∈ g.map Site.z := List.mem_map.mpr ⟨p,inG,rfl⟩
            rw [blank] at member
            exact (List.not_mem_nil member).elim
          | some m =>
            have other := half_columnPrefix_group_min pref half (List.mem_of_find?_eq_some selectedA)
              (List.mem_of_find?_eq_some selectedB) inG inH minimum
            have mBound : m ≤ min z0.val z1.val := pRow ▸ (List.min?_eq_some_iff.mp minimum).2 p.z
              (List.mem_map.mpr ⟨p,inG,rfl⟩)
            have read (z : Nat) (low : z ≤ m) (q : Fin 4) (keep : Side.front.keeps q = true) :
                ra ⟨z,q⟩ = rb ⟨z,q⟩ := sameBand z (Nat.le_trans low mBound) q keep
            let scan (raw : Raw 4 Role) := (List.range m).reverse.find? fun z =>
              raw ⟨z,0⟩ != .empty || raw ⟨z,1⟩ != .empty
            have scanCongr (rows : List Nat) (fit : ∀ z ∈ rows, z < m) :
                rows.find? (fun z => ra ⟨z,0⟩ != .empty || ra ⟨z,1⟩ != .empty) =
                  rows.find? (fun z => rb ⟨z,0⟩ != .empty || rb ⟨z,1⟩ != .empty) := by
              induction rows with
              | nil => rfl
              | cons z tail ih =>
                have low := Nat.le_of_lt (fit z (by simp))
                simp only [List.find?_cons,read z low 0 rfl,read z low 1 rfl,
                  ih (fun t ht => fit t (List.mem_cons_of_mem _ ht))]
            have scans : scan ra = scan rb := scanCongr _
              (fun _ inRange => List.mem_range.mp (List.mem_reverse.mp inRange))
            have testA : liftedPair a = (scan ra).bind (fun r =>
                if r + 1 < m && ra ⟨r,0⟩ == .N && ra ⟨r,1⟩ == .N &&
                  ra ⟨m-1,0⟩ == .empty && ra ⟨m-1,1⟩ == .empty then
                  some (liftOrdinaryPair a r (m-1)) else none) := by
              simp only [liftedPair,first,second,Option.bind_eq_bind,Option.bind_some,equal,ite_false]
              change ((adhesionGroups ra H).find? (·.contains p)).bind _ = _
              rw [selectedA,Option.bind_some,minimum]
              rfl
            have testB : liftedPair b = (scan rb).bind (fun r =>
                if r + 1 < m && rb ⟨r,0⟩ == .N && rb ⟨r,1⟩ == .N &&
                  rb ⟨m-1,0⟩ == .empty && rb ⟨m-1,1⟩ == .empty then
                  some (liftOrdinaryPair b r (m-1)) else none) := by
              simp only [liftedPair,firstB,secondB,Option.bind_eq_bind,Option.bind_some,equal,ite_false]
              change ((adhesionGroups rb H).find? (·.contains p)).bind _ = _
              rw [selectedB,Option.bind_some,other]
              rfl
            cases last : scan ra with
            | none => exact ⟨none,by simp [testA,last],by simp [testB,← scans,last],by simp⟩
            | some r =>
              have low : r < m := List.mem_range.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some last))
              have c0 := read r (by omega) 0 rfl
              have c1 := read r (by omega) 1 rfl
              have d0 := read (m-1) (by omega) 0 rfl
              have d1 := read (m-1) (by omega) 1 rfl
              let condition : Bool := r + 1 < m && ra ⟨r,0⟩ == .N && ra ⟨r,1⟩ == .N &&
                ra ⟨m-1,0⟩ == .empty && ra ⟨m-1,1⟩ == .empty
              have caseA : liftedPair a = if condition then some (liftOrdinaryPair a r (m-1)) else none := by
                rw [testA,last]; rfl
              have caseB : liftedPair b = if condition then some (liftOrdinaryPair b r (m-1)) else none := by
                rw [testB,← scans,last,Option.bind_some,← c0,← c1,← d0,← d1]
              cases passes : condition with
              | false => exact ⟨none,by simpa only [Option.map_none,passes,Bool.false_eq_true,ite_false] using caseA,
                  by simpa only [Option.map_none,passes,Bool.false_eq_true,ite_false] using caseB,by simp⟩
              | true =>
                refine ⟨some (r,m-1),by simpa only [Option.map_some,passes,ite_true] using caseA,
                  by simpa only [Option.map_some,passes,ite_true] using caseB,?_⟩
                intro r' s' eq
                have coordinates : r = r' ∧ m-1 = s' := Prod.mk.inj (Option.some.inj eq)
                obtain ⟨rfl,rfl⟩ := coordinates
                have checks := passes
                simp only [condition,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at checks
                rcases checks with ⟨⟨⟨⟨lt,at0⟩,at1⟩,_⟩,_⟩
                have cap : m ≤ H := Nat.le_trans mBound (Nat.le_trans (Nat.min_le_left _ _) (Nat.le_of_lt z0.isLt))
                refine ⟨by omega,by omega,?_,?_,?_⟩
                · intro q keep
                  rcases fourColumns q with rfl | rfl | rfl | rfl
                  · exact ⟨z0,by have := Nat.min_le_left z0.val z1.val; omega,
                      beq_iff_eq.mp (List.find?_some (p := fun t => columnProfile b 0 t == .C) firstB)⟩
                  · exact ⟨z1,by have := Nat.min_le_right z0.val z1.val; omega,
                      beq_iff_eq.mp (List.find?_some (p := fun t => columnProfile b 1 t == .C) secondB)⟩
                  · have bad : Side.front.keeps (2 : Fin 4) = false := by decide +kernel
                    exact Bool.noConfusion (bad.symm.trans keep)
                  · have bad : Side.front.keeps (3 : Fin 4) = false := by decide +kernel
                    exact Bool.noConfusion (bad.symm.trans keep)
                · intro q keep
                  rcases fourColumns q with rfl | rfl | rfl | rfl
                  · exact ⟨at0,c0.symm.trans at0⟩
                  · exact ⟨at1,c1.symm.trans at1⟩
                  · have bad : Side.front.keeps (2 : Fin 4) = false := by decide +kernel
                    exact Bool.noConfusion (bad.symm.trans keep)
                  · have bad : Side.front.keeps (3 : Fin 4) = false := by decide +kernel
                    exact Bool.noConfusion (bad.symm.trans keep)
                · intro z above below q keep
                  have blank := above_find_last_row
                    (test := fun z => ra ⟨z,0⟩ != .empty || ra ⟨z,1⟩ != .empty) last above (by omega)
                  have vc0 : ra ⟨z,0⟩ = .empty := by simpa using (Bool.or_eq_false_iff.mp blank).1
                  have vc1 : ra ⟨z,1⟩ = .empty := by simpa using (Bool.or_eq_false_iff.mp blank).2
                  have same := read z (by omega) q keep
                  have vc : ra ⟨z,q⟩ = .empty := by
                    rcases fourColumns q with rfl | rfl | rfl | rfl
                    · exact vc0
                    · exact vc1
                    · have bad : Side.front.keeps (2 : Fin 4) = false := by decide +kernel
                      exact Bool.noConfusion (bad.symm.trans keep)
                    · have bad : Side.front.keeps (3 : Fin 4) = false := by decide +kernel
                      exact Bool.noConfusion (bad.symm.trans keep)
                  exact ⟨vc,same.symm.trans vc⟩

/-- Both halves select the same inverse-lift rows, or both have no candidate. -/
theorem half_liftedPair_rows_of_columnPrefix {a b : Skeleton (HalfFour H positive)}
    (pref : ColumnPrefix a b) (half : StandardHalf b) :
    ∃ rows : Option (Nat × Nat), liftedPair a = rows.map (fun p => liftOrdinaryPair a p.1 p.2) ∧
      liftedPair b = rows.map (fun p => liftOrdinaryPair b p.1 p.2) := by
  obtain ⟨rows,left,right,_⟩ := common_lift_rows_geometry pref half
  exact ⟨rows,left,right⟩

private theorem crystal_rules_transfer {a b : Raw n Role} {cap : Nat}
    (core : ∀ q z, z < cap → b ⟨z,q⟩ = .C → ∀ t ≤ z, a ⟨t,q⟩ = b ⟨t,q⟩)
    (pin : PinPrefix a cap) (stop : CrystalLowerStop a cap) (bridge : CrystalBridge a cap) :
    PinPrefix b cap ∧ CrystalLowerStop b cap ∧ CrystalBridge b cap := by
  refine ⟨?_,?_,?_⟩
  · intro z fit q crystal y below p t lower
    have same := core q z fit crystal
    exact (same t (by omega)).symm.trans
      (pin z fit q ((same z (by omega)).trans crystal) y below ((same y (by omega)).trans p) t lower)
  · intro z fit q crystal pos hole
    have same := core q z fit crystal
    obtain ⟨t,below,ord,vacant⟩ := stop z fit q ((same z (by omega)).trans crystal) pos
      ((same (z-1) (by omega)).trans hole)
    exact ⟨t,below,(same t (by omega)).symm.trans ord,
      fun s lo hi => (same s (by omega)).symm.trans (vacant s lo hi)⟩
  · intro q l u lo fit low high ⟨k,kl,ku,hole⟩
    have same := core q u fit high
    obtain ⟨cover,j,t,jl,jt,tu,nj,nt⟩ := bridge q l u lo fit
      ((same l (by omega)).trans low) ((same u (by omega)).trans high)
      ⟨k,kl,ku,(same k (by omega)).trans hole⟩
    refine ⟨fun empty => cover ((same (l+1) (by omega)).trans empty),j,t,jl,jt,tu,
      (same j (by omega)).symm.trans nj,(same t (by omega)).symm.trans nt⟩

private theorem lift_prefix_rules {a b : Skeleton (HalfFour H positive)}
    (pref : ColumnPrefix a b) (valid : A b) {r s : Nat} (rs : r < s)
    (roof : ∀ q, Side.front.keeps q = true → ∃ top : Fin H, s < top.val ∧ b top q = .C) :
    ColumnPrefix (liftOrdinaryPair a r s) (liftOrdinaryPair b r s) ∧
      (A (liftOrdinaryPair a r s) ↔ A (liftOrdinaryPair b r s)) := by
  let u := liftOrdinaryPair a r s
  let v := liftOrdinaryPair b r s
  let ru := Grid.raw .empty u
  let rv := Grid.raw .empty v
  let rb := Grid.raw .empty b
  have cut_data (q : Fin 4) : ∃ cut ≤ H,
      (∀ z : Fin H, a z q = if z.val < cut then b z q else .empty) ∧
      (∀ z : Fin H, b z q = .C → z.val < cut) ∧
      (Side.front.keeps q = true → s+1 < cut) := by
    obtain ⟨cut,bound,reads,keeps⟩ := pref q
    refine ⟨cut,bound,reads,keeps,fun keep => ?_⟩
    obtain ⟨top,high,crystal⟩ := roof q keep
    have covered := keeps top crystal
    omega
  have edited (x : Skeleton (HalfFour H positive)) (z : Fin H) (q : Fin 4) :
      liftOrdinaryPair x r s z q = if Side.front.keeps q then
        if z.val = s then .N else if z.val = r then .empty else x z q else x z q := by
    simp [liftOrdinaryPair,Side.keeps]
  have transport (q : Fin 4) (cut : Nat)
      (old : ∀ z : Fin H, a z q = if z.val < cut then b z q else .empty)
      (keeps : ∀ z : Fin H, b z q = .C → z.val < cut)
      (margin : Side.front.keeps q = true → s+1 < cut) :
      (∀ z : Fin H, u z q = if z.val < cut then v z q else .empty) ∧
      (∀ z : Fin H, v z q = .C → z.val < cut) ∧
      (∀ z : Fin H, cut ≤ z.val+1 → v z q = b z q) := by
    have upper (z : Fin H) (high : cut ≤ z.val+1) (x : Skeleton (HalfFour H positive)) :
        liftOrdinaryPair x r s z q = x z q := by
      rw [edited]
      cases keep : Side.front.keeps q
      · rfl
      · have bound := margin keep
        simp [show z.val ≠ r by omega,show z.val ≠ s by omega]
    refine ⟨?_,?_,fun z hz => upper z hz b⟩
    · intro z
      by_cases low : z.val < cut
      · have same : a z q = b z q := by rw [old z,ite_eq_left low]
        rw [ite_eq_left low]
        change liftOrdinaryPair a r s z q = liftOrdinaryPair b r s z q
        rw [edited,edited,same]
      · rw [ite_eq_right low]
        change liftOrdinaryPair a r s z q = .empty
        rw [upper z (by omega) a,old z,ite_eq_right low]
    · intro z crystal
      by_cases low : z.val < cut
      · exact low
      · change liftOrdinaryPair b r s z q = .C at crystal
        have high : cut ≤ z.val+1 := by omega
        rw [upper z high b] at crystal
        exact (low (keeps z crystal)).elim
  have newPrefix : ColumnPrefix u v := by
    intro q
    obtain ⟨cut,bound,old,keeps,margin⟩ := cut_data q
    obtain ⟨read,keep,_⟩ := transport q cut old keeps margin
    exact ⟨cut,bound,read,keep⟩
  have core (q : Fin 4) (z : Nat) (fit : z < H) (crystal : rv ⟨z,q⟩ = .C) (t : Nat) (lo : t ≤ z) :
      ru ⟨t,q⟩ = rv ⟨t,q⟩ := by
    obtain ⟨cut,_,read,keeps⟩ := newPrefix q
    have low : z < cut := keeps ⟨z,fit⟩ (by simpa [rv,Grid.raw,fit] using crystal)
    have tFit : t < H := by omega
    have same := read ⟨t,tFit⟩
    rw [ite_eq_left (show t < cut by omega)] at same
    simpa [ru,rv,Grid.raw,tFit] using same
  have pinsB := ((admissible_iff_column_rules b).mp valid).1
  refine ⟨newPrefix,?_⟩
  constructor
  · intro good
    obtain ⟨pins,prefixPins,stop,bridge⟩ := (admissible_iff_column_rules u).mp good
    apply (admissible_iff_column_rules v).mpr
    refine ⟨(supportedPins_iff _ _).mpr ?_,crystal_rules_transfer core prefixPins stop bridge⟩
    intro z fit q needle higher
    obtain ⟨cut,bound,old,keeps,margin⟩ := cut_data q
    obtain ⟨read,_,upper⟩ := transport q cut old keeps margin
    by_cases low : z+1 < cut
    · have below := read ⟨z,fit⟩
      have above := read ⟨z+1,higher⟩
      rw [ite_eq_left (show z < cut by omega)] at below
      rw [ite_eq_left low] at above
      have lo : ru ⟨z,q⟩ = rv ⟨z,q⟩ := by simpa [ru,rv,Grid.raw,fit] using below
      have hi : ru ⟨z+1,q⟩ = rv ⟨z+1,q⟩ := by simpa [ru,rv,Grid.raw,higher] using above
      change rv ⟨z,q⟩ ≠ .empty
      rw [← lo]
      exact (supportedPins_iff _ _).mp pins z fit q (hi.trans needle) higher
    · have near : cut ≤ z+1 := by omega
      have lo : rv ⟨z,q⟩ = rb ⟨z,q⟩ := by
        simpa [rv,rb,Grid.raw,fit] using upper ⟨z,fit⟩ near
      have far : cut ≤ z+1+1 := by omega
      have hi : rv ⟨z+1,q⟩ = rb ⟨z+1,q⟩ := by
        simpa [rv,rb,Grid.raw,higher] using upper ⟨z+1,higher⟩ far
      change rv ⟨z,q⟩ ≠ .empty
      rw [lo]
      exact (supportedPins_iff _ _).mp pinsB z fit q (hi.symm.trans needle) higher
  · intro good
    obtain ⟨pins,prefixPins,stop,bridge⟩ := (admissible_iff_column_rules v).mp good
    have reverseCore (q : Fin 4) (z : Nat) (fit : z < H) (crystal : ru ⟨z,q⟩ = .C)
        (t : Nat) (low : t ≤ z) : rv ⟨t,q⟩ = ru ⟨t,q⟩ := by
      have cell : u ⟨z,fit⟩ q = .C := by simpa [ru,Grid.raw,fit] using crystal
      have cell' := (crystal_iff_of_columnPrefix newPrefix ⟨z,fit⟩ q).mp cell
      exact (core q z fit (by simpa [rv,Grid.raw,fit] using cell') t low).symm
    apply (admissible_iff_column_rules u).mpr
    refine ⟨(supportedPins_iff _ _).mpr ?_,crystal_rules_transfer reverseCore prefixPins stop bridge⟩
    intro z fit q needle higher
    obtain ⟨cut,_,read,_⟩ := newPrefix q
    have p : u ⟨z+1,higher⟩ q = .P := by simpa [ru,Grid.raw,higher] using needle
    have low : z+1 < cut := by
      by_cases high : z+1 < cut
      · exact high
      · have bad := read ⟨z+1,higher⟩
        rw [ite_eq_right high] at bad
        exact Role.noConfusion (p.symm.trans bad)
    have above := read ⟨z+1,higher⟩
    have below := read ⟨z,fit⟩
    rw [ite_eq_left low] at above
    rw [ite_eq_left (show z < cut by omega)] at below
    have lo : ru ⟨z,q⟩ = rv ⟨z,q⟩ := by simpa [ru,rv,Grid.raw,fit] using below
    have hi : ru ⟨z+1,q⟩ = rv ⟨z+1,q⟩ := by simpa [ru,rv,Grid.raw,higher] using above
    change ru ⟨z,q⟩ ≠ .empty
    rw [lo]
    exact (supportedPins_iff _ _).mp pins z fit q (hi.symm.trans needle) higher

/-- Stable, admissible halves with the same crystal-bearing column prefix have
identical recognition verdicts. This covers both preimage branches. -/
theorem acceptsHalfArb_tail_invariant {a b : Skeleton (HalfFour H positive)}
    (halfA : StandardHalf a) (halfB : StandardHalf b) (stableA : Stable a) (stableB : Stable b)
    (validA : A a) (validB : A b) (pref : ColumnPrefix a b) : acceptsHalfArb a = acceptsHalfArb b := by
  have direct : pairB a = pairB b := by
    unfold pairB
    rw [columnB_eq_of_columnPrefix pref validA validB 0,columnB_eq_of_columnPrefix pref validA validB 1]
  by_cases yes : pairB a = true
  · exact acceptsHalfArb_tail_invariant_of_pairB pref stableA stableB validA validB
      (Bool.and_eq_true_iff.mp yes).1 (Bool.and_eq_true_iff.mp yes).2
  have no := Bool.eq_false_iff.mpr yes
  have noB := direct.symm.trans no
  apply Bool.eq_iff_iff.mpr
  rw [acceptsHalfArb_iff,acceptsHalfArb_iff]
  simp only [stableA,stableB,validA,validB,true_and]
  obtain ⟨rows,selectA,selectB,geometry⟩ := common_lift_rows_geometry pref halfB
  cases rows with
  | none => simp [pairPreimage,no,noB,selectA,selectB]
  | some pair =>
    obtain ⟨r,s⟩ := pair
    obtain ⟨order,fit,roof,atRow,band⟩ := geometry r s rfl
    let u := liftOrdinaryPair a r s
    let v := liftOrdinaryPair b r s
    have uOk : spatialF u = a := half_lift_resettles_of_stable a halfA stableA order fit
      (fun q h => (atRow q h).1) (fun z hz hs q h => (band z hz hs q h).1)
    have vOk : spatialF v = b := half_lift_resettles_of_stable b halfB stableB order fit
      (fun q h => (atRow q h).2) (fun z hz hs q h => (band z hz hs q h).2)
    obtain ⟨newPref,aw⟩ := lift_prefix_rules pref validB order roof
    have aPicked : liftedPair a = some u := selectA
    have bPicked : liftedPair b = some v := selectB
    have pairTest : pairB u = true ↔ pairB v = true := by
      have onlyU : frontOnly u := liftedPair_confined a u aPicked halfA.2
      have onlyV : frontOnly v := liftedPair_confined b v bPicked halfB.2
      constructor
      · intro test
        obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp test
        have gu := half_make_A u onlyU left right
        have gv := aw.mp gu
        exact Bool.and_eq_true_iff.mpr ⟨(columnB_eq_of_columnPrefix newPref gu gv 0).symm.trans left,
          (columnB_eq_of_columnPrefix newPref gu gv 1).symm.trans right⟩
      · intro test
        obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp test
        have gv := half_make_A v onlyV left right
        have gu := aw.mpr gv
        exact Bool.and_eq_true_iff.mpr ⟨(columnB_eq_of_columnPrefix newPref gu gv 0).trans left,
          (columnB_eq_of_columnPrefix newPref gu gv 1).trans right⟩
    have same : pairB u = pairB v := Bool.eq_iff_iff.mpr pairTest
    rw [show pairPreimage a = (if pairB u then some u else none) from by
      simp [pairPreimage,no,aPicked,(sameGrid_iff _ _).mpr uOk],
      show pairPreimage b = (if pairB v then some v else none) from by
      simp [pairPreimage,noB,bPicked,(sameGrid_iff _ _).mpr vOk],same]
    cases pairB v <;> rfl

private theorem half_lift_failed_interval_boundaries {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (half : StandardHalf x) (valid : A x) (after : A (spatialF x)) (retains : CrystalRetaining x)
    {r s : Nat} {g : Group 4} (w : HalfDoubletWitness x r s g)
    (before : ∀ q, Side.front.keeps q = true → supportedColumn (columnProfile x q) = true)
    {q : Fin 4} (front : Side.front.keeps q = true) {lo top : Nat}
    (gap : HalfEFailure (liftOrdinaryPair (spatialF x) r s) q lo top)
    (notD : supportedColumnD (columnProfile (spatialF x) q) = false)
    : Grid.raw .empty (spatialF x) ⟨s+1,q⟩ = .empty ∧
      (lo = 0 → Grid.raw .empty (spatialF x) ⟨0,q⟩ = .empty) := by
  let y := spatialF x
  let raw := Grid.raw .empty x
  let a (z : Nat) := Grid.raw .empty y ⟨z,q⟩
  let b (z : Nat) := Grid.raw .empty (liftOrdinaryPair y r s) ⟨z,q⟩
  obtain ⟨loR,sTop⟩ := half_lift_failed_interval_crosses_band x half valid retains w before front gap notD
  have rs := w.falls
  have topFits := gap.fits
  have read (z : Nat) : b z = if z = s then .N else if z = r then .empty else a z := by
    by_cases fit : z < H
    · have keep : q.val < 2 := by simpa [Side.keeps] using front
      simp [b,a,Grid.raw,fit,liftOrdinaryPair,keep]
    · have neS : z ≠ s := by omega
      have neR : z ≠ r := by omega
      simp [b,a,Grid.raw,fit,neS,neR]
  have same (z : Nat) (nr : z ≠ r) (ns : z ≠ s) : b z = a z := by simp [read,nr,ns]
  have pin := supportedColumnD_false_no_pin y q notD
  have topC : a top = .C := (same top (by omega) (by omega)).symm.trans gap.crystal
  have nextBlank : a (s+1) = .empty := by
    have reads := same (s+1) (by omega) (by omega)
    have raised : b s = .N := by rw [read,ite_eq_left rfl]
    have notN : a (s+1) ≠ .N := fun n => gap.noPair s (by omega) sTop ⟨raised,reads.trans n⟩
    have notC : a (s+1) ≠ .C := fun c => gap.between (s+1) (by omega) sTop (reads.trans c)
    have notP : a (s+1) ≠ .P := by
      intro p
      have prefixPins := ((admissible_iff_column_rules y).mp after).2.1
      have ground := prefixPins top topFits q topC (s+1) sTop p 0 (by omega)
      apply pin
      simpa [a,Grid.raw,positive] using ground
    cases role : a (s+1)
    · rfl
    · exact (notN role).elim
    · exact (notC role).elim
    · exact (notP role).elim
  have groundBlank (zero : lo = 0) : a 0 = .empty := by
    by_cases atR : (0 : Nat) = r
    · have lowerC : ∀ z < top, a z ≠ .C := by
        intro z fit crystal
        by_cases atS : z = s
        · subst z
          exact Role.noConfusion (crystal.symm.trans (w.emptyBand s rs (by omega) q front))
        by_cases atDrop : z = r
        · subst z
          have row : a r = .N := (spatialF_read_origin x (w.row q front)).2.trans (w.ordinary q front)
          exact Role.noConfusion (crystal.symm.trans row)
        exact gap.between z (by omega) fit ((same z atDrop atS).trans crystal)
      have firstBelow (cap : Nat) (fit : top < cap) :
          (List.range cap).find? (fun z => a z == .C) = some top := by
        induction cap with
        | zero => omega
        | succ cap ih =>
          rw [List.range_succ,List.find?_append]
          by_cases eq : top = cap
          · subst cap
            have absent : (List.range top).find? (fun z => a z == .C) = none := by
              apply List.find?_eq_none.mpr
              intro z hz
              exact fun hit => lowerC z (List.mem_range.mp hz) (beq_iff_eq.mp hit)
            simp [absent,topC]
          · rw [ih (by omega)]
            rfl
      have first := firstBelow H topFits
      have many : 2 ≤ ((List.range top).filter (fun z => a z == .empty)).length := by
        have pair : ([s,s+1] : List Nat).Nodup := by simp
        exact pair.length_le_of_subset (by
          intro z hz
          rcases List.mem_cons.mp hz with main | tail
          · have fit : s < top := by omega
            have blank := w.emptyBand s rs (Nat.le_refl _) q front
            rw [main]
            exact List.mem_filter.mpr ⟨List.mem_range.mpr fit,beq_iff_eq.mpr blank⟩
          · have eq : z = s+1 := List.mem_singleton.mp tail
            subst z
            exact List.mem_filter.mpr ⟨List.mem_range.mpr sTop,beq_iff_eq.mpr nextBlank⟩)
      change (match (List.range H).find? (fun z => a z == .C) with
        | none => true
        | some t => (a 0 == Role.P) || decide (2 ≤ ((List.range t).filter (fun z => a z == Role.empty)).length)) = false at notD
      rw [first] at notD
      simp [many] at notD
    · have ns : (0 : Nat) ≠ s := by omega
      exact (same 0 atR ns).symm.trans (gap.noGround zero)
  exact ⟨nextBlank,groundBlank⟩

/-- The row just above a restored doublet cannot supply an ordinary source
for an interval that fails after the lift. -/
theorem half_lift_failed_interval_no_source_above {positive : 0 < H}
    (x : Skeleton (HalfFour H positive)) (half : StandardHalf x) (valid : A x)
    (after : A (spatialF x)) (retains : CrystalRetaining x)
    {r s : Nat} {g : Group 4} (w : HalfDoubletWitness x r s g)
    (before : ∀ q, Side.front.keeps q = true → supportedColumn (columnProfile x q) = true)
    {q : Fin 4} (front : Side.front.keeps q = true) {lo top : Nat}
    (gap : HalfEFailure (liftOrdinaryPair (spatialF x) r s) q lo top)
    (notD : supportedColumnD (columnProfile (spatialF x) q) = false) :
    Grid.raw .empty x ⟨s+1,q⟩ ≠ .N := by
  intro ordinary
  obtain ⟨_,upper⟩ := half_lift_failed_interval_crosses_band x half valid retains w before front gap notD
  have nextBlank := (half_lift_failed_interval_boundaries x half valid after retains w before front gap notD).1
  have fit := gap.fits
  have rs := w.falls
  have present : (⟨s+1,q⟩ : Site 4) ∈ occupied (Grid.raw .empty x) H :=
    (occupied_iff _ _ _).mpr ⟨show s+1 < H by omega, by simp [ordinary]⟩
  obtain ⟨d,lands⟩ := all_sources_retained x retains present
  have col : d.q = q := settlement_column _ _ _ lands
  have high : d.z ≤ s+1 := settlement_nonascending _ _ _ lands
  have low : r < d.z := settlement_ordered _ _ [] _ (w.row q front) _ lands rfl (show s < s+1 by omega)
  have blank : Grid.raw .empty (spatialF x) d = .empty := by
    obtain ⟨z,v⟩ := d
    change v = q at col
    subst v
    by_cases border : z = s+1
    · simpa [border] using nextBlank
    · exact w.emptyBand z low (by simp at high; omega) q front
  exact Role.noConfusion (blank.symm.trans ((spatialF_read_origin x lands).2.trans ordinary))

/-- Ordinary sources in a failed inverse-lift interval, other than the lifted
pair itself, land without a singleton support witness. -/
theorem half_lift_failed_interval_no_anchor {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (half : StandardHalf x) (valid : A x) (after : A (spatialF x)) (retains : CrystalRetaining x)
    {r s : Nat} {g : Group 4} (w : HalfDoubletWitness x r s g)
    (before : ∀ q, Side.front.keeps q = true → supportedColumn (columnProfile x q) = true)
    {q : Fin 4} (front : Side.front.keeps q = true) {lo top : Nat}
    (gap : HalfEFailure (liftOrdinaryPair (spatialF x) r s) q lo top)
    (notD : supportedColumnD (columnProfile (spatialF x) q) = false)
    {u d : Nat} (low : lo ≤ u) (high : u < top) (other : u ≠ s)
    (ordinary : Grid.raw .empty x ⟨u,q⟩ = .N)
    (lands : (⟨d,q⟩,⟨u,q⟩) ∈ settlement (Grid.raw .empty x) H []) :
    ¬ (d = 0 ∨ Grid.raw .empty (spatialF x) ⟨d-1,q⟩ = .N ∨ (spatialF x) ⟨0,positive⟩ q = .P) := by
  let y := spatialF x
  let raw := Grid.raw .empty x
  let a (z : Nat) := Grid.raw .empty y ⟨z,q⟩
  let b (z : Nat) := Grid.raw .empty (liftOrdinaryPair y r s) ⟨z,q⟩
  have cross := half_lift_failed_interval_crosses_band x half valid retains w before front gap notD
  have sTop := cross.2
  have rs := w.falls
  have topFits := gap.fits
  have read (z : Nat) : b z = if z = s then .N else if z = r then .empty else a z := by
    by_cases fit : z < H
    · have keep : q.val < 2 := by simpa [Side.keeps] using front
      simp [b,a,Grid.raw,fit,liftOrdinaryPair,keep]
    · have neS : z ≠ s := by omega
      have neR : z ≠ r := by omega
      simp [b,a,Grid.raw,fit,neS,neR]
  have same (z : Nat) (nr : z ≠ r) (ns : z ≠ s) : b z = a z := by simp [read,nr,ns]
  have pin := supportedColumnD_false_no_pin y q notD
  obtain ⟨nextBlank,groundBlank⟩ := half_lift_failed_interval_boundaries x half valid after retains w before front gap notD
  have dHi : d < top := Nat.lt_of_le_of_lt (settlement_nonascending _ _ _ lands) high
  have dLo : lo ≤ d := by
    by_cases pos : 0 < lo
    · have eq := same (lo-1) (by omega) (by omega)
      have old : raw ⟨lo-1,q⟩ = .C :=
        (raw_crystal_preserved x retains _).mp (eq.symm.trans (gap.previous pos))
      have fits : lo-1 < H := by omega
      have occurs : (⟨lo-1,q⟩ : Site 4) ∈ occupied raw H := (occupied_iff _ _ _).mpr
        ⟨fits,by simp [old]⟩
      obtain ⟨dest,origin⟩ := all_sources_retained x retains occurs
      have fixed := settlement_crystal_fixed _ _ _ origin old
      subst dest
      have order := settlement_ordered raw H [] _ origin _ lands rfl (show lo-1 < u by omega)
      change lo-1 < d at order
      omega
    · omega
  have outN : a d = .N := (spatialF_read_origin x lands).2.trans ordinary
  have nr : d ≠ r := by
    intro eq
    subst d
    have sources := settlement_unique_origin raw H [] lands (w.row q front)
    exact other (congrArg Site.z sources)
  have noBand : ¬ (r < d ∧ d ≤ s) := by
    intro ⟨lo,hi⟩
    exact Role.noConfusion (outN.symm.trans (w.emptyBand d lo hi q front))
  have ns : d ≠ s := by omega
  have positiveD : 0 < d := by
    by_cases zero : d = 0
    · subst d
      exfalso
      exact Role.noConfusion (outN.symm.trans (groundBlank (by omega)))
    · omega
  have nrBelow : d-1 ≠ r := by
    intro eq
    have dEq : d = r+1 := by omega
    exact noBand ⟨by omega,by omega⟩
  intro anchor
  rcases anchor with ground | below | needle
  · subst d
    exact Role.noConfusion (outN.symm.trans (groundBlank (by omega)))
  · by_cases atBottom : lo ≤ d-1
    · have nd : d-1 ≠ s := by
        intro eq
        have dEq : d = s+1 := by omega
        exact Role.noConfusion (outN.symm.trans (dEq.symm ▸ nextBlank))
      refine gap.noPair (d-1) atBottom (by omega) ⟨(same (d-1) nrBelow nd).trans below,?_⟩
      have value := (same d nr ns).trans outN
      have idx : d-1+1 = d := by omega
      rw [idx]
      exact value
    · have eq : d = lo := by omega
      have positiveLo : 0 < lo := by omega
      have samePrev := same (lo-1) (by omega) (by omega)
      have c : a (lo-1) = .C := samePrev.symm.trans (gap.previous positiveLo)
      rw [eq] at below
      exact Role.noConfusion (below.symm.trans c)
  · exact pin needle

/-- An interval that fails after an inverse lift still has a concrete ordinary
resource in the original input, since the lift preserves its crystal endpoints. -/
theorem half_lift_failed_interval_source_resource {positive : 0 < H}
    (x : Skeleton (HalfFour H positive)) (half : StandardHalf x) (valid : A x)
    (after : A (spatialF x)) (retains : CrystalRetaining x)
    {r s : Nat} {g : Group 4} (w : HalfDoubletWitness x r s g)
    (before : ∀ q, Side.front.keeps q = true → supportedColumn (columnProfile x q) = true)
    {q : Fin 4} (front : Side.front.keeps q = true) {lo top : Nat}
    (gap : HalfEFailure (liftOrdinaryPair (spatialF x) r s) q lo top)
    (notD : supportedColumnD (columnProfile (spatialF x) q) = false) :
    Grid.raw .empty x ⟨top-1,q⟩ = .N ∨ ∃ a, lo ≤ a ∧ a+1 < top ∧
      Grid.raw .empty x ⟨a,q⟩ = .N ∧ Grid.raw .empty x ⟨a+1,q⟩ = .N := by
  obtain ⟨_,sTop⟩ := half_lift_failed_interval_crosses_band x half valid retains w before front gap notD
  have groundBlank := (half_lift_failed_interval_boundaries x half valid after retains w before front gap notD).2
  have fit := gap.fits
  have rs := w.falls
  have keep : q.val < 2 := by simpa [Side.keeps] using front
  have dropOrd : Grid.raw .empty (spatialF x) ⟨r,q⟩ = .N :=
    (spatialF_read_origin x (w.row q front)).2.trans (w.ordinary q front)
  have dropBlank := w.emptyBand s rs (Nat.le_refl _) q front
  have crystals (z : Nat) : Grid.raw .empty x ⟨z,q⟩ = .C ↔
      Grid.raw .empty (liftOrdinaryPair (spatialF x) r s) ⟨z,q⟩ = .C := by
    rw [← raw_crystal_preserved x retains]
    by_cases within : z < H
    · by_cases atS : z = s
      · subst z
        simp [Grid.raw,within,liftOrdinaryPair,keep] at dropBlank ⊢
        simp [dropBlank]
      · by_cases atR : z = r
        · subst z
          simp [Grid.raw,within,liftOrdinaryPair,keep,atS] at dropOrd ⊢
          simp [dropOrd]
        · simp [Grid.raw,within,liftOrdinaryPair,keep,atS,atR]
    · simp [Grid.raw,within]
  apply half_interval_source_resource x valid q fit gap.lower
    ((crystals _).mpr gap.crystal) _ _ _ _
    ((half_settlement_preserves_columnD x valid retains q).symm.trans notD) (before q front)
  · exact fun z low high crystal => gap.between z low high ((crystals z).mp crystal)
  · exact fun ⟨a,b⟩ => gap.short ⟨(crystals _).mp a,(crystals _).mp b⟩
  · exact fun pos => (crystals _).mpr (gap.previous pos)
  · exact fun zero => half_source_ground_blank x retains q (groundBlank zero)

private theorem settlement_has_source_iff (x : Skeleton c) (s : Site c.n) :
    (∃ d, (d,s) ∈ settlement (Grid.raw .empty x) c.H []) ↔
      s ∈ occupied (Grid.raw .empty x) c.H ∧ (Grid.raw .empty x s ≠ .C ∨ s ∈ fixedSites x) := by
  constructor
  · rintro ⟨d,origin⟩
    refine ⟨settlement_preserves_occupied_source _ _ origin,?_⟩
    by_cases crystal : Grid.raw .empty x s = .C
    · obtain ⟨g,hg,member⟩ := settlement_crystal_group_fixed _ _ origin crystal
      exact Or.inr (List.mem_flatten.mpr ⟨g,hg,member⟩)
    · exact Or.inl crystal
  · rintro ⟨present,ordinary | fixed⟩
    · exact settlement_noncrystal_origin _ _ _ present ordinary (by simp)
    · obtain ⟨g,hg,member⟩ := List.mem_flatten.mp fixed
      exact ⟨s,settlement_keeps_fixed _ _ _ hg member⟩

/-- Lowering a pin does not add or remove any other settlement source. -/
theorem dropPinAt_preserves_other_sources (x : Skeleton c) (p : Site c.n)
    (fit : p.z < c.H) (pos : 0 < p.z) (pin : Grid.raw .empty x p = .P)
    (vacant : Grid.raw .empty x {p with z := p.z-1} = .empty)
    (s : Site c.n) (oldSite : s ≠ p) (newSite : s ≠ {p with z := p.z-1}) :
    (∃ d, (d,s) ∈ settlement (Grid.raw .empty (dropPinAt x p)) c.H []) ↔
      (∃ d, (d,s) ∈ settlement (Grid.raw .empty x) c.H []) := by
  have role : Grid.raw .empty (dropPinAt x p) s = Grid.raw .empty x s := by
    rw [dropPinAt_raw x p fit,ite_eq_right oldSite,ite_eq_right newSite]
  rw [settlement_has_source_iff,settlement_has_source_iff,occupied_iff,occupied_iff,role,
    dropPinAt_fixed_of_other x p fit pos pin vacant s newSite]

/-- A gravity-preserving single pin drop gives gravity-preserving normalization. -/
theorem spatialF_settleUpperPins_of_dropPinOnce
    (preserves : ∀ x y : Skeleton c, dropPinOnce x = some y → spatialF y = spatialF x)
    (x : Skeleton c) : spatialF (settleUpperPins x) = spatialF x := by
  rw [settleUpperPins]
  split
  · rfl
  · rename_i y step
    exact (spatialF_settleUpperPins_of_dropPinOnce preserves y).trans (preserves x y step)
termination_by pinHeightSum x
decreasing_by exact dropPinOnce_decreases x _ (by assumption)

/-- Another ordinary row cannot land immediately below the doublet in both
columns: it would already supply a pair in the failed interval. -/
theorem half_failed_interval_excludes_doublet_below {positive : 0 < H}
    {x : Skeleton (HalfFour H positive)} {r s : Nat} {g : Group 4}
    (w : HalfDoubletWitness x r s g) {q : Fin 4} (front : Side.front.keeps q = true)
    {lo top d : Nat} (gap : HalfEFailure (spatialF x) q lo top) (lower : lo ≤ r)
    (upper : r < top) (adjacent : d+1 = r)
    (ordinary : Grid.raw .empty (spatialF x) ⟨d,q⟩ = .N) : False := by
  have atR := (spatialF_read_origin x (w.row q front)).2.trans (w.ordinary q front)
  by_cases within : lo ≤ d
  · exact gap.noPair d within (by omega) ⟨ordinary, by rwa [adjacent]⟩
  · have loEq : lo = d+1 := by omega
    have previous := gap.previous (by omega)
    rw [loEq, Nat.add_sub_cancel] at previous
    exact Role.noConfusion (ordinary.symm.trans previous)

/-- A lift under the unique failing ordinary doublet cannot create an E failure. -/
private theorem half_lift_failed_interval_impossible {positive : 0 < H}
    (x : Skeleton (HalfFour H positive)) (half : StandardHalf x) (valid : A x)
    (after : A (spatialF x)) (retains : CrystalRetaining x)
    {r s : Nat} {g : Group 4} (w : HalfDoubletWitness x r s g)
    (before : ∀ q, Side.front.keeps q = true → supportedColumn (columnProfile x q) = true)
    {bad : Fin 4} (badFront : Side.front.keeps bad = true) {badLo badTop : Nat}
    (original : HalfEFailure (spatialF x) bad badLo badTop) (badBelow : badLo ≤ r) (badAbove : r < badTop)
    {q : Fin 4} (front : Side.front.keeps q = true) {lo top : Nat}
    (gap : HalfEFailure (liftOrdinaryPair (spatialF x) r s) q lo top)
    (notD : supportedColumnD (columnProfile (spatialF x) q) = false) : False := by
  let raw := Grid.raw Role.empty x
  let out := Grid.raw Role.empty (spatialF x)
  let up := Grid.raw Role.empty (liftOrdinaryPair (spatialF x) r s)
  obtain ⟨loR,sTop⟩ := half_lift_failed_interval_crosses_band x half valid retains w before front gap notD
  have rs := w.falls
  have fit := gap.fits
  have keep : q.val < 2 := by simpa [Side.keeps] using front
  have same (z : Nat) (nr : z ≠ r) (ns : z ≠ s) : up ⟨z,q⟩ = out ⟨z,q⟩ := by
    by_cases within : z < H <;> simp [up,out,Grid.raw,liftOrdinaryPair,within,keep,nr,ns]
  have topC : raw ⟨top,q⟩ = .C := (raw_crystal_preserved x retains _).mp
    ((same top (by omega) (by omega)).symm.trans gap.crystal)
  have atTop : x ⟨top,fit⟩ q = .C := by simpa [raw,Grid.raw,fit] using topC
  have pins := ((admissible_iff_column_rules _).mp valid).2.1
  have allFront : ∀ a b c : Fin 4, Side.front.keeps a = true → Side.front.keeps b = true →
      Side.front.keeps c = true → a ≠ b → c = a ∨ c = b := by decide +kernel
  have origin (u : Nat) (hi : u < top) (ordinary : raw ⟨u,q⟩ = .N) :
      ∃ d, (⟨d,q⟩,⟨u,q⟩) ∈ settlement raw H [] := by
    have present : (⟨u,q⟩ : Site 4) ∈ occupied raw H :=
      (occupied_iff _ _ _).mpr ⟨show u < H by omega,by simp [ordinary]⟩
    obtain ⟨d,lands⟩ := all_sources_retained x retains present
    have col := settlement_column _ _ _ lands
    rcases d with ⟨z,v⟩
    change v = q at col
    subst v
    exact ⟨z,lands⟩
  have lowerBound {u d : Nat} (low : lo ≤ u)
      (lands : (⟨d,q⟩,⟨u,q⟩) ∈ settlement raw H []) : lo ≤ d := by
    by_cases pos : 0 < lo
    · have crystal : raw ⟨lo-1,q⟩ = .C := (raw_crystal_preserved x retains _).mp
        ((same (lo-1) (by omega) (by omega)).symm.trans (gap.previous pos))
      have present : (⟨lo-1,q⟩ : Site 4) ∈ occupied raw H :=
        (occupied_iff _ _ _).mpr ⟨show lo-1 < H by have := gap.lower; omega, by simp [crystal]⟩
      obtain ⟨dest,landsC⟩ := all_sources_retained x retains present
      have fixed := settlement_crystal_fixed _ _ _ landsC crystal
      subst dest
      have order := settlement_ordered raw H [] _ landsC _ lands rfl (show lo-1 < u by omega)
      change lo-1 < d at order
      omega
    · omega
  have ordinaryAfter {u d : Nat} (other : u ≠ s) (ordinary : raw ⟨u,q⟩ = .N)
      (lands : (⟨d,q⟩,⟨u,q⟩) ∈ settlement raw H []) : up ⟨d,q⟩ = .N := by
    have outN : out ⟨d,q⟩ = .N := (spatialF_read_origin x lands).2.trans ordinary
    have nr : d ≠ r := by
      intro eq
      subst d
      exact other (congrArg Site.z (settlement_unique_origin raw H [] lands (w.row q front)))
    have ns : d ≠ s := by
      intro eq
      subst d
      exact Role.noConfusion (outN.symm.trans (w.emptyBand s rs (by omega) q front))
    exact (same d nr ns).trans outN
  have noAnchor {u d : Nat} (low : lo ≤ u) (hi : u < top) (other : u ≠ s)
      (ordinary : raw ⟨u,q⟩ = .N) (lands : (⟨d,q⟩,⟨u,q⟩) ∈ settlement raw H []) :=
    half_lift_failed_interval_no_anchor x half valid after retains w before front gap notD low hi other ordinary lands
  have contradiction {u d e : Nat} (other : u ≠ s) (moves : d < u) (under : d < top)
      (ordinary : raw ⟨u,q⟩ = .N) (lower : (⟨d,q⟩,⟨u,q⟩) ∈ settlement raw H [])
      (anchor : ¬ (d = 0 ∨ out ⟨d-1,q⟩ = .N ∨ spatialF x ⟨0,positive⟩ q = .P))
      (upper : (⟨e,q⟩,⟨u+1,q⟩) ∈ settlement raw H []) (apart : e ≠ d+1)
      (cover : ∀ g' ∈ stationaryGroups (adhesionGroups raw H), (⟨u+1,q⟩ : Site 4) ∈ g' →
        HalfRowLands x u d → (∀ v, Side.front.keeps v = true → raw ⟨u,v⟩ = .N) →
        ∀ v, Side.front.keeps v = true → ∃ z, (⟨z,v⟩ : Site 4) ∈ g' ∧ raw ⟨z,v⟩ = .C) : False := by
    obtain ⟨row,g',fixed,bottom,_⟩ := half_failed_resource_over_doublet x half valid retains front
      ⟨top,fit⟩ atTop under lower moves ordinary anchor upper apart
    have allN : ∀ v, Side.front.keeps v = true → raw ⟨u,v⟩ = .N := by
      rcases half_moved_ordinary_resource x valid retains ⟨top,fit⟩ atTop under lower moves ordinary with
        ⟨v,diff,otherN,_⟩ | resource
      · exact fun v fv => source_row_ordinary x v fv half front ordinary ⟨_,diff,otherN⟩
      · exact (anchor resource).elim
    have both := cover g' fixed bottom row allN
    have band := half_moving_doublet_leaves_empty_band x half pins moves row
      (allN 0 (show Side.front.keeps (0 : Fin 4) = true by decide))
      (allN 1 (show Side.front.keeps (1 : Fin 4) = true by decide)) fixed bottom both
    have new : HalfDoubletWitness x d u g' := ⟨moves,row,allN,fixed,⟨q,bottom⟩,both,band⟩
    exact other (halfDoubletWitness_unique x half pins new w).2.1
  rcases half_lift_failed_interval_source_resource x half valid after retains w before front gap notD with
    foot | ⟨a,loA,hiA,left,right⟩
  · let u := top-1
    have low : lo ≤ u := by dsimp [u]; omega
    have hi : u < top := by dsimp [u]; omega
    have next : u+1 = top := by dsimp [u]; omega
    have other : u ≠ s := by omega
    obtain ⟨d,lands⟩ := origin u hi foot
    have bound : d ≤ u := settlement_nonascending _ _ _ lands
    have moves : d < u := by
      by_cases eq : d = u
      · subst d
        exact (Role.noConfusion (gap.foot.symm.trans (ordinaryAfter other foot lands)) : False).elim
      · omega
    have fixedTop : (⟨top,q⟩,⟨top,q⟩) ∈ settlement raw H [] := by
      have live : (⟨top,q⟩ : Site 4) ∈ occupied raw H := (occupied_iff _ _ _).mpr ⟨fit,by simp [topC]⟩
      obtain ⟨e,landsTop⟩ := all_sources_retained x retains live
      simpa [settlement_crystal_fixed _ _ _ landsTop topC] using landsTop
    apply contradiction other moves (by omega) foot lands (noAnchor low hi other foot lands)
      (e := top) (by simpa [next] using fixedTop) (by omega)
    intro g' fixed bottom row allN v fv
    by_cases eq : v = q
    · subst v
      exact ⟨u+1,bottom,by rwa [next]⟩
    apply Classical.byContradiction
    intro missing
    have only (p : Site 4) (inside : p ∈ g') (crystal : raw p = .C) : p.q = q := by
      have pf := rawFrontOfLive half p (by change raw p ≠ .empty; simp [crystal])
      rcases allFront v q p.q fv front pf eq with col | col
      · exact (missing ⟨p.z,by cases p; cases col; exact inside,
          by cases p; cases col; exact crystal⟩).elim
      · exact col
    have ⟨_,second,third⟩ := half_one_crystal_column_over_moving_doublet_has_triple x half moves row
      (allN 0 (show Side.front.keeps (0 : Fin 4) = true by decide))
      (allN 1 (show Side.front.keeps (1 : Fin 4) = true by decide)) fixed bottom only
    have secondRow : u+2 = top+1 := by omega
    have thirdRow : u+3 = top+2 := by omega
    rw [secondRow] at second
    rw [thirdRow] at third
    exact gap.short ⟨(same (top+1) (by omega) (by omega)).trans ((raw_crystal_preserved x retains _).mpr second),
      (same (top+2) (by omega) (by omega)).trans ((raw_crystal_preserved x retains _).mpr third)⟩
  · have notA : a ≠ s := by
      intro eq
      subst a
      exact half_lift_failed_interval_no_source_above x half valid after retains w before front gap notD right
    obtain ⟨d,lower⟩ := origin a (by omega) left
    have dMax : d ≤ a := settlement_nonascending _ _ _ lower
    have under : d < top := by omega
    have anchor := noAnchor loA (by omega) notA left lower
    by_cases sameSource : a+1 = s
    · have upper := w.row q front
      rw [← sameSource] at upper
      have dr : d < r := settlement_ordered raw H [] _ lower _ upper rfl (show a < a+1 by omega)
      have moves : d < a := by omega
      by_cases close : d+1 = r
      · rcases half_moved_ordinary_resource x valid retains ⟨top,fit⟩ atTop under lower moves left with
          ⟨v,diff,vN,vLands⟩ | resource
        · have vf := rawFrontOfLive half ⟨a,v⟩ (by simp [vN])
          have belowN : out ⟨d,bad⟩ = .N := by
            rcases allFront q v bad front vf badFront (Ne.symm diff) with eq | eq
            · subst bad
              exact (spatialF_read_origin x lower).2.trans left
            · subst bad
              exact (spatialF_read_origin x vLands).2.trans vN
          exact half_failed_interval_excludes_doublet_below w badFront original badBelow badAbove close belowN
        · exact anchor resource
      · obtain ⟨_,g',fixed,bottom,_⟩ := half_failed_resource_over_doublet x half valid retains front
          ⟨top,fit⟩ atTop under lower moves left anchor upper (Ne.symm close)
        have stays := settlement_keeps_fixed raw H [] (by simpa [removeBroken,raw] using fixed) bottom
        rw [sameSource] at stays
        have same := settlement_unique_destination raw H [] (w.row q front) stays
        have eq := congrArg Site.z same
        change r = s at eq
        omega
    · obtain ⟨e,upper⟩ := origin (a+1) hiA right
      have ed : d < e := settlement_ordered raw H [] _ lower _ upper rfl (show a < a+1 by omega)
      have eMax : e ≤ a+1 := settlement_nonascending _ _ _ upper
      have apart : e ≠ d+1 := by
        intro eq
        exact gap.noPair d (lowerBound loA lower) (by omega)
          ⟨ordinaryAfter notA left lower, eq ▸ ordinaryAfter sameSource right upper⟩
      have moves : d < a := by omega
      apply contradiction notA moves under left lower anchor upper apart
      intro g' fixed bottom row allN
      exact half_ordinary_bottom_forces_two_crystal_columns x half pins moves row
        (allN 0 (show Side.front.keeps (0 : Fin 4) = true by decide))
        (allN 1 (show Side.front.keeps (1 : Fin 4) = true by decide)) fixed bottom right fit hiA topC

/-- The inverse lift under the failed interval restores both column checks. -/
theorem half_lift_pairB {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (half : StandardHalf x) (retains : CrystalRetaining x) (before : pairB x = true)
    {r s : Nat} {g : Group 4} (w : HalfDoubletWitness x r s g)
    {bad : Fin 4} (badFront : Side.front.keeps bad = true) {badLo badTop : Nat}
    (original : HalfEFailure (spatialF x) bad badLo badTop) (badBelow : badLo ≤ r) (badAbove : r < badTop) :
    pairB (liftOrdinaryPair (spatialF x) r s) = true := by
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp before
  obtain ⟨valid,after⟩ := half_settlement_common_rules x half left right
  have passes (q : Fin 4) (front : Side.front.keeps q = true) :
      supportedColumn (columnProfile x q) = true := by
    have columns : ∀ q : Fin 4, Side.front.keeps q = true → q = 0 ∨ q = 1 := by decide +kernel
    rcases columns q front with rfl | rfl
    · exact (Bool.and_eq_true_iff.mp left).2
    · exact (Bool.and_eq_true_iff.mp right).2
  have columns (q : Fin 4) (front : Side.front.keeps q = true) :
      columnB (columnProfile (liftOrdinaryPair (spatialF x) r s) q) = true := by
    have liftedA := half_lift_preserves_A x valid after retains w
    refine Bool.and_eq_true_iff.mpr ⟨liftedA q,?_⟩
    by_cases d : supportedColumnD (columnProfile (spatialF x) q) = true
    · exact supportedColumn_of_D _ ((half_lift_preserves_D x w q front).trans d)
    · have notD := Bool.eq_false_iff.mpr d
      apply Classical.byContradiction
      intro fails
      have liftedD := (half_lift_preserves_D x w q front).trans notD
      obtain ⟨lo,top,gap⟩ := halfEFailure_of_supportedColumn_false _ q liftedD (Bool.eq_false_iff.mpr fails)
      exact half_lift_failed_interval_impossible x half valid after retains w passes badFront
        original badBelow badAbove front gap notD
  exact Bool.and_eq_true_iff.mpr ⟨columns 0 rfl,columns 1 rfl⟩

/-- The half recognizer is complete when the B preimage keeps its crystals. -/
theorem halfCB_crystalRetaining_implies_acceptsHalfArb {positive : 0 < H}
    (x : Skeleton (HalfFour H positive)) (half : StandardHalf x)
    (before : pairB x = true) (retains : CrystalRetaining x) : acceptsHalfArb (spatialF x) = true := by
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp before
  have cb : HalfCB (spatialF x) := ⟨x,half,left,right,rfl⟩
  obtain ⟨valid,after⟩ := half_settlement_common_rules x half left right
  by_cases direct : pairB (spatialF x) = true
  · exact (acceptsHalfArb_iff _).mpr ⟨halfCB_stable _ cb,after,by simp [pairPreimage,direct]⟩
  have failure : ∃ q : Fin 4, Side.front.keeps q = true ∧
      supportedColumn (columnProfile (spatialF x) q) = false := by
    by_cases a : supportedColumn (columnProfile (spatialF x) 0) = true
    · by_cases b : supportedColumn (columnProfile (spatialF x) 1) = true
      · exact (direct (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨after 0,a⟩,
          Bool.and_eq_true_iff.mpr ⟨after 1,b⟩⟩)).elim
      · exact ⟨1,rfl,Bool.eq_false_iff.mpr b⟩
    · exact ⟨0,rfl,Bool.eq_false_iff.mpr a⟩
  obtain ⟨q,front,fails⟩ := failure
  obtain ⟨lo,top,r,s,g,gap,w,below,above,_⟩ :=
    half_settlement_failed_column_doublet x half retains left right front fails
  have fits : s < H := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _
    (w.row q front))).1
  apply halfCB_accepts_of_inverse_lift _ cb w.falls fits _ w.emptyBand
    (liftedPair_eq_of_doubletWitness x half ((admissible_iff_column_rules _).mp valid).2.1 retains w)
    (half_lift_pairB x half retains before w front gap below (by have := w.falls; omega))
  intro v kept
  exact (spatialF_read_origin x (w.row v kept)).2.trans (w.ordinary v kept)

/-- Gravity erases an entire vertical crystal run or keeps it intact. -/
theorem eraseMovingCrystals_runDeletion (x : Skeleton c) :
    CrystalRunDeletion (Grid.raw .empty x) (Grid.raw .empty (eraseMovingCrystals x)) := by
  let raw := Grid.raw .empty x
  constructor
  · intro p
    rw [erase_moving_raw]
    split
    · rename_i erased
      exact Or.inr ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp erased).1,rfl⟩
    · exact Or.inl rfl
  · intro q z lower upper
    let a : Site c.n := ⟨z,q⟩
    let b : Site c.n := ⟨z+1,q⟩
    have within (p : Site c.n) (crystal : raw p = .C) : p ∈ occupied raw c.H := by
      apply (occupied_iff _ _ _).mpr
      refine ⟨?_,by simp [crystal]⟩
      by_cases fit : p.z < c.H
      · exact fit
      · have empty : raw p = .empty := by simp [raw,Grid.raw,fit]
        exact Role.noConfusion (empty.symm.trans crystal)
    have aOcc := within a lower
    have bOcc := within b upper
    have ca : raw a = .C := lower
    have cb : raw b = .C := upper
    have edge : connected raw a b = true := by simp [connected,ca,cb,a,b]
    have moves (p t : Site c.n) (hp : p ∈ occupied raw c.H) (ht : t ∈ occupied raw c.H)
        (link : connected raw t p = true) (fixed : p ∈ fixedSites x) : t ∈ fixedSites x := by
      obtain ⟨g,hg,inside⟩ := List.mem_flatten.mp fixed
      have member := adhesionGroups_closed raw c.H (stationaryGroups_subset _ hg) inside
        (.step ht link (.seed hp (by simp)))
      exact List.mem_flatten.mpr ⟨g,hg,member⟩
    have joint : a ∈ fixedSites x ↔ b ∈ fixedSites x :=
      ⟨moves a b aOcc bOcc (connected_symmetric raw a b ▸ edge),moves b a bOcc aOcc edge⟩
    have read (p : Site c.n) (crystal : raw p = .C) :
        Grid.raw .empty (eraseMovingCrystals x) p = .C ↔ p ∈ fixedSites x := by
      rw [erase_moving_raw]
      by_cases fixed : p ∈ fixedSites x <;> simp [show Grid.raw .empty x p = .C from crystal,fixed]
    exact (read a lower).trans (joint.trans (read b upper).symm)

/-- Complete crystal run deletion followed by tail-pin normalization preserves B. -/
theorem columnB_delete_fusion_components {positive : 0 < H} {x y : Skeleton (HalfFour H positive)}
    (deletion : CrystalRunDeletion (Grid.raw .empty x) (Grid.raw .empty y)) (valid : A x)
    (q : Fin 4) (before : columnB (columnProfile x q) = true) :
    columnB (columnProfile (settleUpperPins y) q) = true := by
  obtain ⟨_,pins,stop,bridge⟩ := (admissible_iff_column_rules x).mp valid
  have keptPins := crystalRunDeletion_pinPrefix deletion pins
  have after := settleUpperPins_preserves_column_rules y keptPins
    (crystalRunDeletion_crystalLowerStop deletion stop)
    (crystalRunDeletion_crystalBridge deletion pins bridge)
  refine Bool.and_eq_true_iff.mpr ⟨after q,?_⟩
  rw [settleUpperPins_preserves_supportedColumn y keptPins q]
  exact supportedColumn_delete_crystal_runs deletion q (Bool.and_eq_true_iff.mp before).2

/-- A B preimage can be chosen so that every one of its crystals survives. -/
theorem halfCB_retaining_preimage_of_dropPinOnce {positive : 0 < H}
    (preserves : ∀ a b : Skeleton (HalfFour H positive), dropPinOnce a = some b → spatialF b = spatialF a)
    (x : Skeleton (HalfFour H positive)) (cb : HalfCB x) :
    ∃ y, StandardHalf y ∧ columnB (columnProfile y 0) = true ∧ columnB (columnProfile y 1) = true ∧
      CrystalRetaining y ∧ spatialF y = x := by
  obtain ⟨y,half,left,right,rfl⟩ := cb
  let erased := eraseMovingCrystals y
  let clean := settleUpperPins erased
  have deletion := eraseMovingCrystals_runDeletion y
  have valid := half_make_A y half.2 left right
  have pins : Q erased := crystalRunDeletion_pinPrefix deletion ((admissible_iff_column_rules y).mp valid).2.1
  have pass := columnB_delete_fusion_components deletion valid
  have settle : spatialF clean = spatialF erased := spatialF_settleUpperPins_of_dropPinOnce preserves erased
  have eraseEq : spatialF erased = spatialF y := spatialF_erase_moving_crystals y
  have live : NonemptyGrid spatial erased := by
    have made := pair_of_supportedColumns y half left right
    obtain ⟨z,q,has⟩ := made_nonempty made
    have liveF : Grid.raw .empty (spatialF erased) ⟨z.val,q⟩ ≠ .empty := by
      rw [eraseEq]
      simpa [Grid.raw,z.isLt,spatial] using has
    obtain ⟨src,lands⟩ := spatialF_has_origin erased ((occupied_iff _ _ _).mpr ⟨z.isLt,liveF⟩)
    have occ := (occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ lands)
    exact ⟨⟨src.z,occ.1⟩,src.q,by simpa [Grid.raw,occ.1,spatial] using occ.2⟩
  have confined : StandardHalf erased := ⟨live,fun z q off => by simp [erased,eraseMovingCrystals,half.2 z q off]⟩
  have retaining : CrystalRetaining clean := by
    intro z q crystal
    have rawC : Grid.raw .empty clean ⟨z.val,q⟩ = .C := by simp [Grid.raw,z.isLt,crystal]
    have old := ((settleUpperPins_tail erased pins).crystals _).mp rawC
    have erasedC : erased z q = .C := by simpa [Grid.raw,z.isLt] using old
    rw [settle]
    exact eraseMovingCrystals_retains y z q erasedC
  exact ⟨clean,settleUpperPins_standardHalf erased pins confined,pass 0 left,pass 1 right,retaining,
    settle.trans eraseEq⟩

/-- Once pin normalization preserves gravity, shattering preimages reduce to
crystal-retaining B preimages. -/
theorem halfCB_implies_acceptsHalfArb_of_dropPinOnce {positive : 0 < H}
    (preserves : ∀ a b : Skeleton (HalfFour H positive), dropPinOnce a = some b → spatialF b = spatialF a)
    (x : Skeleton (HalfFour H positive)) (cb : HalfCB x) : acceptsHalfArb x = true := by
  obtain ⟨y,half,left,right,retaining,rfl⟩ := halfCB_retaining_preimage_of_dropPinOnce preserves x cb
  exact halfCB_crystalRetaining_implies_acceptsHalfArb y half (Bool.and_eq_true_iff.mpr ⟨left,right⟩) retaining

/-- The rescheduled pin changes moving components only in its source and receiving rows. -/
theorem dropPinAt_other_moving_row (x : Skeleton c) (p : Site c.n)
    (fit : p.z < c.H) (pos : 0 < p.z) (pin : Grid.raw .empty x p = .P)
    (vacant : Grid.raw .empty x {p with z := p.z-1} = .empty)
    (row : Nat) (offSource : row ≠ p.z) (offTarget : row ≠ p.z-1) :
    let blocks (y : Skeleton c) :=
      let raw := Grid.raw .empty y
      (physics% components) (((occupied raw c.H).filter
        (fun u => !(fixedSites y).contains u && raw u != .C)).filter (·.z == row)) (connected raw)
    blocks (dropPinAt x p) = blocks x := by
  dsimp only
  let a := Grid.raw .empty x
  let y := dropPinAt x p
  let b := Grid.raw .empty y
  let moving (raw : Raw c.n Role) (fixed : Group c.n) :=
    ((occupied raw c.H).filter (fun u => !fixed.contains u && raw u != .C)).filter (·.z == row)
  let old := moving a (fixedSites x)
  have distinct (u : Site c.n) (level : u.z = row) : u ≠ p ∧ u ≠ {p with z := p.z-1} := by
    refine ⟨fun eq => offSource (level.symm.trans (congrArg Site.z eq)),?_⟩
    intro eq
    exact offTarget (level.symm.trans (congrArg Site.z eq))
  have unchanged (u : Site c.n) (level : u.z = row) : b u = a u := by
    obtain ⟨first,second⟩ := distinct u level
    exact (dropPinAt_raw x p fit u).trans (by rw [ite_eq_right first,ite_eq_right second])
  have rows : moving b (fixedSites y) = old := by
    simp only [old,moving,occupied,List.filter_filter]
    apply List.filter_congr
    intro u _
    by_cases level : u.z = row
    · obtain ⟨_,other⟩ := distinct u level
      have fixed := dropPinAt_fixed_of_other x p fit pos pin vacant u other
      simp [level,unchanged u level,List.contains_eq_mem,fixed,y]
    · simp [Bool.eq_false_iff.mpr (fun h => level (beq_iff_eq.mp h))]
  change (physics% components) (moving b (fixedSites y)) (connected b) =
    (physics% components) old (connected a)
  rw [rows]
  apply components_congr_on_sites
  intro u hu v hv
  have ur : u.z = row := beq_iff_eq.mp (List.mem_filter.mp hu).2
  have vr : v.z = row := beq_iff_eq.mp (List.mem_filter.mp hv).2
  simp only [connected,unchanged u ur,unchanged v vr]

private def movingRow (x : Skeleton c) (z : Nat) : List (Group c.n) :=
  let raw := Grid.raw .empty x
  (physics% components) ((((occupied raw c.H).filter fun p =>
    !(fixedSites x).contains p && raw p != .C)).filter (·.z == z)) (connected raw)

private def placementsBelow (x : Skeleton c) (z : Nat) : List (Site c.n × Site c.n) :=
  ((List.range z).flatMap (movingRow x)).foldl ((physics% land) (fixedSites x)) []

private theorem movingRow_level (x : Skeleton c) {z : Nat} {g : Group c.n}
    (hg : g ∈ movingRow x z) {p : Site c.n} (hp : p ∈ g) : p.z = z :=
  beq_iff_eq.mp (List.mem_filter.mp (components_subset _ _ hg hp)).2

private theorem placementsBelow_succ (x : Skeleton c) (z : Nat) :
    placementsBelow x (z+1) = (movingRow x z).foldl ((physics% land) (fixedSites x))
      (placementsBelow x z) := by
  simp only [placementsBelow,List.range_succ,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,List.foldl_append]

private theorem placementsBelow_step (x : Skeleton c) (z : Nat) (d p : Site c.n) :
    (d,p) ∈ placementsBelow x (z+1) ↔ (d,p) ∈ placementsBelow x z ∨
      ∃ g ∈ movingRow x z, p ∈ g ∧
        d = ⟨(physics% landingHeight) g (fixedSites x) (placementsBelow x z) z,p.q⟩ := by
  rw [placementsBelow_succ,foldl_land_layer_mem]
  exact fun _ hg _ hp => movingRow_level x hg hp

private theorem placementsBelow_source (x : Skeleton c) (z : Nat) {d p : Site c.n}
    (h : (d,p) ∈ placementsBelow x z) : p.z < z := by
  induction z with
  | zero => simp [placementsBelow] at h
  | succ z ih =>
    rcases (placementsBelow_step x z d p).mp h with old | ⟨g,hg,hp,_⟩
    · exact Nat.lt_trans (ih old) (Nat.lt_succ_self _)
    · rw [movingRow_level x hg hp]
      exact Nat.lt_succ_self _

private theorem placementsBelow_monotone (x : Skeleton c) {z height : Nat} (le : z ≤ height)
    {d p : Site c.n} (h : (d,p) ∈ placementsBelow x z) : (d,p) ∈ placementsBelow x height := by
  induction le with
  | refl => exact h
  | @step k _ ih => exact (placementsBelow_step x k d p).mpr (Or.inl ih)

private theorem placementsBelow_restrict (x : Skeleton c) {z height : Nat} (le : z ≤ height)
    {d p : Site c.n} (low : p.z < z) (h : (d,p) ∈ placementsBelow x height) :
    (d,p) ∈ placementsBelow x z := by
  induction height with
  | zero =>
    have eq : z = 0 := by omega
    subst z
    exact h
  | succ k ih =>
    by_cases eq : z = k+1
    · simpa [eq] using h
    · rcases (placementsBelow_step x k d p).mp h with old | ⟨g,hg,hp,_⟩
      · exact ih (by omega) old
      · have level := movingRow_level x hg hp
        omega

private theorem settlement_pairs (x : Skeleton c) :
    settlement (Grid.raw .empty x) c.H [] =
      (fixedSites x).map (fun u => (u,u)) ++ placementsBelow x c.H := by
  simp only [settlement,removeBroken,List.filter_nil,List.any_nil,Bool.false_eq_true,ite_false]
  rfl

/-- A moving block's height can be read using the complete settlement table.
Only earlier sources can contribute, and stationary entries agree with the
stationary table. -/
theorem movingRow_lands_from_settlement (x : Skeleton c) {z : Nat} (fit : z < c.H)
    {g : Group c.n} (hg : g ∈ movingRow x z) {p : Site c.n} (hp : p ∈ g) :
    (⟨(physics% landingHeight) g (fixedSites x) (settlement (Grid.raw .empty x) c.H []) z,p.q⟩,p) ∈
      settlement (Grid.raw .empty x) c.H [] := by
  let a := placementsBelow x z
  let b := settlement (Grid.raw .empty x) c.H []
  let fixed := (fixedSites x).filter (·.z < z)
  have same : ∀ u : Site c.n,
      u ∈ fixed ++ (a.filter (fun e => e.2.z < z)).map Prod.fst ↔
      u ∈ fixed ++ (b.filter (fun e => e.2.z < z)).map Prod.fst := by
    intro u
    simp only [List.mem_append,List.mem_map,List.mem_filter,decide_eq_true_eq,Prod.exists]
    constructor
    · rintro (h | ⟨d,s,⟨hit,small⟩,rfl⟩)
      · exact Or.inl h
      · refine Or.inr ⟨d,s,⟨?_,small⟩,rfl⟩
        rw [show b = _ from settlement_pairs x]
        exact List.mem_append_right _ (placementsBelow_monotone x (Nat.le_of_lt fit) hit)
    · rintro (h | ⟨d,s,⟨hit,small⟩,rfl⟩)
      · exact Or.inl h
      · rw [show b = _ from settlement_pairs x,List.mem_append] at hit
        rcases hit with stay | fall
        · obtain ⟨q,hq,eq⟩ := List.mem_map.mp stay
          cases eq
          exact Or.inl (List.mem_filter.mpr ⟨hq,by simpa using small⟩)
        · exact Or.inr ⟨d,s,⟨placementsBelow_restrict x (Nat.le_of_lt fit) small fall,small⟩,rfl⟩
  have heights := landingHeight_eq_of_blocker_membership g g (fixedSites x) (fixedSites x)
    a b z z (fun u => and_congr_left' (same u))
  have entry := (placementsBelow_step x z
    ⟨(physics% landingHeight) g (fixedSites x) a z,p.q⟩ p).mpr (Or.inr ⟨g,hg,hp,rfl⟩)
  rw [heights] at entry
  rw [settlement_pairs]
  exact List.mem_append_right _ (placementsBelow_monotone x (by omega) entry)

private def movingRowSites (x : Skeleton c) (row : Nat) : Group c.n :=
  let raw := Grid.raw .empty x
  ((occupied raw c.H).filter (fun p => !(fixedSites x).contains p && raw p != .C)).filter (·.z == row)

private theorem movingRowSites_iff (x : Skeleton c) (p : Site c.n) (z : Nat) :
    p ∈ movingRowSites x z ↔ p.z = z ∧ p ∈ occupied (Grid.raw .empty x) c.H ∧
      p ∉ fixedSites x ∧ Grid.raw .empty x p ≠ .C := by
  simp only [movingRowSites,List.mem_filter,List.contains_eq_mem,Bool.and_eq_true_iff,
    Bool.not_eq_true',decide_eq_false_iff_not,bne_iff_ne,beq_iff_eq]
  exact and_comm

private theorem movingRow_path (x : Skeleton c) {z : Nat} {g : Group c.n}
    (hg : g ∈ movingRow x z) {p q : Site c.n} (hp : p ∈ g) (hq : q ∈ g) :
    ConnectedIn (movingRowSites x z) (connected (Grid.raw .empty x)) p q := by
  let edge := connected (Grid.raw .empty x)
  obtain ⟨seed,_,rfl⟩ := components_seed (movingRowSites x z) edge hg
  exact connectedIn_trans ((reach_iff _ _ _ _).mp hp)
    (connectedIn_symm (fun a b h => connected_symmetric _ a b ▸ h) ((reach_iff _ _ _ _).mp hq))

private theorem movingRow_closed (x : Skeleton c) {z : Nat} {g : Group c.n}
    (hg : g ∈ movingRow x z) {p q : Site c.n} (hq : q ∈ g)
    (path : ConnectedIn (movingRowSites x z) (connected (Grid.raw .empty x)) p q) : p ∈ g := by
  obtain ⟨seed,_,rfl⟩ := components_seed (movingRowSites x z) (connected (Grid.raw .empty x)) hg
  exact (reach_iff _ _ _ _).mpr (connectedIn_trans path ((reach_iff _ _ _ _).mp hq))

/-- The two exceptional rows also preserve every component other than the
isolated moved pin. The comparison is at the level of component members. -/
theorem dropPinAt_movingRow_components (x : Skeleton c) (p : Site c.n)
    (fit : p.z < c.H) (pos : 0 < p.z) (pin : Grid.raw .empty x p = .P)
    (vacant : Grid.raw .empty x {p with z := p.z-1} = .empty)
    (z : Nat) {g : Group c.n} (hg : g ∈ movingRow x z) {u : Site c.n} (hu : u ∈ g)
    (other : u ≠ p) : ∃ h ∈ movingRow (dropPinAt x p) z, ∀ v, v ∈ h ↔ v ∈ g := by
  let t : Site c.n := {p with z := p.z-1}
  let y := dropPinAt x p
  let a := Grid.raw .empty x
  let b := Grid.raw .empty y
  have distinct : t ≠ p := by
    intro eq
    have level := congrArg Site.z eq
    change p.z-1 = p.z at level
    omega
  have atT : b t = .P := by rw [show b t = _ from dropPinAt_raw x p fit t,ite_eq_right distinct,ite_eq_left rfl]
  have atP : b p = .empty := by rw [show b p = _ from dropPinAt_raw x p fit p,ite_eq_left rfl]
  have unchanged (v : Site c.n) (vp : v ≠ p) (vt : v ≠ t) : b v = a v := by
    rw [show b v = _ from dropPinAt_raw x p fit v,ite_eq_right vp,ite_eq_right vt]
  have sameSite (v : Site c.n) (vp : v ≠ p) (vt : v ≠ t) :
      v ∈ movingRowSites y z ↔ v ∈ movingRowSites x z := by
    rw [movingRowSites_iff,movingRowSites_iff,occupied_iff,occupied_iff,
      dropPinAt_fixed_of_other x p fit pos pin vacant v vt]
    change (_ ∧ (_ ∧ b v ≠ .empty) ∧ _ ∧ b v ≠ .C) ↔ _
    rw [unchanged v vp vt]
  have site {v : Site c.n} (inG : v ∈ g) : v ∈ movingRowSites x z := components_subset _ _ hg inG
  have noT : u ≠ t := by
    intro eq
    subst u
    exact ((occupied_iff _ _ _).mp ((movingRowSites_iff x t z).mp (site hu)).2.1).2 vacant
  obtain ⟨h,hh,hit⟩ := components_cover (movingRowSites y z) (connected b) ((sameSite u other noT).mpr (site hu))
  have oldOff (v : Site c.n) (live : v ∈ movingRowSites x z)
      (path : ConnectedIn (movingRowSites x z) (connected a) v u) : v ≠ p ∧ v ≠ t := by
    constructor
    · intro eq
      subst v
      exact other (pin_connectedIn_eq a _ pin path).symm
    · intro eq
      subst v
      exact ((occupied_iff _ _ _).mp ((movingRowSites_iff x t z).mp live).2.1).2 vacant
  have newOff (v : Site c.n) (live : v ∈ movingRowSites y z)
      (path : ConnectedIn (movingRowSites y z) (connected b) v u) : v ≠ p ∧ v ≠ t := by
    constructor
    · intro eq
      subst v
      exact ((occupied_iff _ _ _).mp ((movingRowSites_iff y p z).mp live).2.1).2 atP
    · intro eq
      subst v
      exact noT (pin_connectedIn_eq b _ atT path).symm
  have forward {v : Site c.n} (path : ConnectedIn (movingRowSites x z) (connected a) v u) :
      ConnectedIn (movingRowSites y z) (connected b) v u := by
    induction path with
    | @seed selected live seed =>
      have eq : selected = u := of_decide_eq_true seed
      rw [eq] at live ⊢
      exact .seed ((sameSite _ other noT).mpr live) (by simp)
    | @step v s live edge tail ih =>
      have off := oldOff v live (.step live edge tail)
      have off' := oldOff s (reaches_domain tail) tail
      have link : connected b v s = true := by
        simpa only [connected,unchanged v off.1 off.2,unchanged s off'.1 off'.2] using edge
      exact .step ((sameSite v off.1 off.2).mpr live) link ih
  have backward {v : Site c.n} (path : ConnectedIn (movingRowSites y z) (connected b) v u) :
      ConnectedIn (movingRowSites x z) (connected a) v u := by
    induction path with
    | @seed selected live seed =>
      have eq : selected = u := of_decide_eq_true seed
      rw [eq] at live ⊢
      exact .seed ((sameSite _ other noT).mp live) (by simp)
    | @step v s live edge tail ih =>
      have off := newOff v live (.step live edge tail)
      have off' := newOff s (reaches_domain tail) tail
      have link : connected a v s = true := by
        simpa only [connected,unchanged v off.1 off.2,unchanged s off'.1 off'.2] using edge
      exact .step ((sameSite v off.1 off.2).mp live) link ih
  exact ⟨h,hh,fun v => ⟨fun hv => movingRow_closed x hg hu (backward (movingRow_path y hh hv hit)),
    fun hv => movingRow_closed y hh hit (forward (movingRow_path x hg hv hu))⟩⟩

private theorem stationary_origin (x : Skeleton c) {p : Site c.n} (fixed : p ∈ fixedSites x) :
    (p,p) ∈ settlement (Grid.raw .empty x) c.H [] := by
  rw [settlement_pairs]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨p,fixed,rfl⟩)

private theorem earlier_blocker_iff (x : Skeleton c) (z : Nat) (u : Site c.n) :
    u ∈ (fixedSites x).filter (·.z < z) ++
      ((settlement (Grid.raw .empty x) c.H []).filter (fun e => e.2.z < z)).map Prod.fst ↔
      ∃ s : Site c.n, s.z < z ∧ (u,s) ∈ settlement (Grid.raw .empty x) c.H [] := by
  constructor
  · intro hit
    rcases List.mem_append.mp hit with fixed | placed
    · obtain ⟨member,low⟩ := List.mem_filter.mp fixed
      exact ⟨u,of_decide_eq_true low,stationary_origin x member⟩
    · obtain ⟨⟨d,s⟩,entry,rfl⟩ := List.mem_map.mp placed
      obtain ⟨entry,low⟩ := List.mem_filter.mp entry
      exact ⟨s,of_decide_eq_true low,entry⟩
  · rintro ⟨s,low,entry⟩
    exact List.mem_append_right _ (List.mem_map.mpr ⟨(u,s),List.mem_filter.mpr ⟨entry,by simpa⟩,rfl⟩)

private theorem landingHeight_eq_of_earlier_sources (x y : Skeleton c) (z w : Nat) (g h : Group c.n)
    (cols : ∀ q, (∃ v ∈ h, v.q = q) ↔ ∃ v ∈ g, v.q = q)
    (earlier : ∀ d : Site c.n, (∃ v ∈ g, v.q = d.q) →
      ((∃ s : Site c.n, s.z < z ∧ (d,s) ∈ settlement (Grid.raw .empty x) c.H []) ↔
        ∃ s : Site c.n, s.z < w ∧ (d,s) ∈ settlement (Grid.raw .empty y) c.H [])) :
    (physics% landingHeight) g (fixedSites x) (settlement (Grid.raw .empty x) c.H []) z =
      (physics% landingHeight) h (fixedSites y) (settlement (Grid.raw .empty y) c.H []) w := by
  apply landingHeight_eq_of_blocker_membership
  intro u
  simp only [earlier_blocker_iff,List.any_eq_true,beq_iff_eq,cols]
  exact ⟨fun ⟨prev,target⟩ => ⟨(earlier u target).mp prev,target⟩,
    fun ⟨prev,target⟩ => ⟨(earlier u target).mpr prev,target⟩⟩

private theorem movingRow_for_origin (x : Skeleton c) {d u : Site c.n}
    (lands : (d,u) ∈ settlement (Grid.raw .empty x) c.H []) (moving : u ∉ fixedSites x) :
    ∃ g ∈ movingRow x u.z, u ∈ g := by
  have present := settlement_preserves_occupied_source _ _ lands
  have noncrystal : Grid.raw .empty x u ≠ .C := by
    intro cut
    obtain ⟨g,hg,member⟩ := settlement_crystal_group_fixed _ _ lands cut
    exact moving (List.mem_flatten.mpr ⟨g,hg,member⟩)
  exact components_cover (movingRowSites x u.z) _
    ((movingRowSites_iff x u u.z).mpr ⟨rfl,present,moving,noncrystal⟩)

private theorem dropPinAt_raw_target_eq (x : Skeleton c) (p : Site c.n)
    (fit : p.z < c.H) (pos : 0 < p.z) :
    Grid.raw .empty (dropPinAt x p) {p with z := p.z-1} = .P := by
  have different : ({p with z := p.z-1} : Site c.n) ≠ p := by
    intro eq
    have level := congrArg Site.z eq
    change p.z-1 = p.z at level
    omega
  rw [dropPinAt_raw x p fit,ite_eq_right different,ite_eq_left rfl]

private theorem dropPinAt_settlement (x : Skeleton c) (p : Site c.n)
    (fit : p.z < c.H) (pos : 0 < p.z) (pin : Grid.raw .empty x p = .P)
    (vacant : Grid.raw .empty x {p with z := p.z-1} = .empty) :
    let y := dropPinAt x p
    let t : Site c.n := {p with z := p.z-1}
    ∀ d u, (d,u) ∈ settlement (Grid.raw .empty x) c.H [] →
      (d,if u = p then t else u) ∈ settlement (Grid.raw .empty y) c.H [] := by
  let y := dropPinAt x p
  let t : Site c.n := {p with z := p.z-1}
  let a := Grid.raw .empty x
  let b := Grid.raw .empty y
  let A := settlement a c.H []
  let B := settlement b c.H []
  have tLevel : t.z + 1 = p.z := by dsimp [t]; omega
  have tCol : t.q = p.q := rfl
  have distinct : t ≠ p := by
    intro eq
    have level := congrArg Site.z eq
    omega
  have atT : b t = .P := dropPinAt_raw_target_eq x p fit pos
  have atP : b p = .empty := by rw [show b p = _ from dropPinAt_raw x p fit p,ite_eq_left rfl]
  have offA {d u : Site c.n} (h : (d,u) ∈ A) : u ≠ t := by
    intro eq
    subst u
    exact ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ h)).2 vacant
  have offB {d u : Site c.n} (h : (d,u) ∈ B) : u ≠ p := by
    intro eq
    subst u
    exact ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ h)).2 atP
  have oldPin : ∃ d, (d,p) ∈ A :=
    settlement_noncrystal_origin a c.H [] ((occupied_iff _ _ _).mpr ⟨fit,by simp [a,pin]⟩)
      (by simp [a,pin]) (by simp)
  have newPin : ∃ d, (d,t) ∈ B :=
    settlement_noncrystal_origin b c.H [] ((occupied_iff _ _ _).mpr ⟨by omega,by simp [atT]⟩)
      (by simp [atT]) (by simp)
  have pMoves : p ∉ fixedSites x := by
    intro h
    rcases stationary_pin_has_stop a c.H pin h with ground | support
    · omega
    · exact offA (stationary_origin x support) rfl
  have back {d u : Site c.n} (h : (d,u) ∈ B) : ∃ e, (e,if u = t then p else u) ∈ A := by
    by_cases atTarget : u = t
    · simpa [atTarget] using oldPin
    · rw [ite_eq_right atTarget]
      exact (dropPinAt_preserves_other_sources x p fit pos pin vacant u (offB h) atTarget).mp ⟨d,h⟩
  have levelEq (u v : Site c.n) (col : u.q = v.q) (level : u.z = v.z) : u = v := by
    cases u; cases v; simp_all
  have run (k : Nat) : ∀ d u : Site c.n, u.z = k → (d,u) ∈ A →
      (d,if u = p then t else u) ∈ B := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro d u level lands
      let v := if u = p then t else u
      change (d,v) ∈ B
      have colV : v.q = u.q := by by_cases eq : u = p <;> simp [v,eq,tCol]
      have vExists : ∃ e, (e,v) ∈ B := by
        by_cases eq : u = p
        · simpa [v,eq] using newPin
        · rw [show v = u by simp [v,eq]]
          exact (dropPinAt_preserves_other_sources x p fit pos pin vacant u eq (offA lands)).mpr ⟨d,lands⟩
      obtain ⟨e,landsB⟩ := vExists
      by_cases still : v ∈ fixedSites y
      · have eV := settlement_unique_destination _ _ [] landsB (stationary_origin y still)
        have old : (v,u) ∈ A := by
          by_cases eq : u = p
          · subst u; simp only [v,ite_true] at still ⊢
            exact dropPinAt_stationary_target_origin x p fit pos pin vacant still
          · have vu : v = u := by simp [v,eq]
            rw [vu] at still ⊢
            exact stationary_origin x ((dropPinAt_fixed_of_other x p fit pos pin vacant u (offA lands)).mp still)
        have dV := settlement_unique_destination _ _ [] lands old
        simpa [dV,eV] using landsB
      have moving : u ∉ fixedSites x := by
        by_cases eq : u = p
        · simpa [eq] using pMoves
        · intro fixed
          apply still
          have vu : v = u := by simp [v,eq]
          rw [vu]
          exact (dropPinAt_fixed_of_other x p fit pos pin vacant u (offA lands)).mpr fixed
      obtain ⟨g,hg,ug⟩ := movingRow_for_origin x lands moving
      have alignGroups : ∃ h ∈ movingRow y v.z, v ∈ h ∧
          ∀ q, (∃ w ∈ h, w.q = q) ↔ ∃ w ∈ g, w.q = q := by
        by_cases eq : u = p
        · subst u
          have vt : v = t := by simp [v]
          obtain ⟨h,hh,vh⟩ := movingRow_for_origin y landsB still
          have oldOnly (w : Site c.n) (inG : w ∈ g) : w = p :=
            (pin_connectedIn_eq a _ pin (movingRow_path x hg ug inG)).symm
          have newOnly (w : Site c.n) (inH : w ∈ h) : w = v :=
            (pin_connectedIn_eq b _ (vt.symm ▸ atT) (movingRow_path y hh vh inH)).symm
          refine ⟨h,hh,vh,fun q => ⟨?_,?_⟩⟩
          · rintro ⟨w,hw,eq⟩
            exact ⟨p,ug,colV.symm.trans ((congrArg Site.q (newOnly w hw)).symm.trans eq)⟩
          · rintro ⟨w,hw,eq⟩
            exact ⟨v,vh,colV.trans ((congrArg Site.q (oldOnly w hw)).symm.trans eq)⟩
        · have vu : v = u := by simp [v,eq]
          obtain ⟨h,hh,memberEq⟩ := dropPinAt_movingRow_components x p fit pos pin vacant _ hg ug eq
          exact ⟨h,by simpa [vu] using hh,by simpa [vu] using (memberEq u).mpr ug,
            fun q => ⟨fun ⟨w,hw,eq⟩ => ⟨w,(memberEq w).mp hw,eq⟩,
              fun ⟨w,hw,eq⟩ => ⟨w,(memberEq w).mpr hw,eq⟩⟩⟩
      obtain ⟨h,hh,vh,columns⟩ := alignGroups
      have earlier (f : Site c.n) (relevant : ∃ w ∈ g, w.q = f.q) :
          ((∃ s : Site c.n, s.z < u.z ∧ (f,s) ∈ A) ↔ ∃ s : Site c.n, s.z < v.z ∧ (f,s) ∈ B) := by
        constructor
        · rintro ⟨s,prior,old⟩
          have next := ih s.z (by omega) f s rfl old
          refine ⟨if s = p then t else s,?_,next⟩
          by_cases pins : u = p
          · have src : s ≠ p := by intro eq; rw [eq,pins] at prior; omega
            have cq : s.q = p.q := by
              obtain ⟨w,hw,wq⟩ := relevant
              have wp : w = p := (pin_connectedIn_eq a _ pin
                (movingRow_path x hg (pins ▸ ug) hw)).symm
              exact (settlement_column _ _ [] old).symm.trans (wq.symm.trans (congrArg Site.q wp))
            have st : s.z ≠ t.z := fun eq => offA old (levelEq s t (cq.trans tCol.symm) eq)
            simp only [src,ite_false]
            have vt : v = t := by simp [v,pins]
            rw [vt]
            have pLow : s.z < p.z := pins ▸ prior
            omega
          · have vu : v = u := by simp [v,pins]
            rw [vu]
            by_cases src : s = p
            · simp only [src,ite_true] at *
              omega
            · simpa [src] using prior
        · rintro ⟨s,prior,new⟩
          obtain ⟨e0,original⟩ := back new
          let s0 := if s = t then p else s
          have prior0 : s0.z < u.z := by
            by_cases pins : u = p
            · have vt : v = t := by simp [v,pins]
              have st : s ≠ t := fun eq => by rw [eq,vt] at prior; omega
              have lower : s.z < t.z := vt ▸ prior
              simp [s0,st,pins]
              omega
            · have vu : v = u := by simp [v,pins]
              have lower : s.z < u.z := vu ▸ prior
              by_cases atTarget : s = t
              · subst s
                have rowNe : u.z ≠ p.z := by
                  intro eq
                  obtain ⟨w,hw,wq⟩ := relevant
                  have col : w.q = p.q := wq.trans ((settlement_column _ _ [] new).trans tCol)
                  have wp := levelEq w p col ((movingRow_level x hg hw).trans eq)
                  exact pins ((pin_connectedIn_eq a _ pin (movingRow_path x hg (wp ▸ hw) ug)).symm)
                simp [s0]
                omega
              · simpa [s0,atTarget] using lower
          have shifted := ih s0.z (by omega) e0 s0 rfl original
          have round : (if s0 = p then t else s0) = s := by
            by_cases hit : s = t
            · simp [s0,hit]
            · simp [s0,hit,offB new]
          rw [round] at shifted
          exact ⟨s0,prior0,settlement_unique_destination _ _ [] new shifted ▸ original⟩
      have heights := landingHeight_eq_of_earlier_sources x y u.z v.z g h columns earlier
      have uFit := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ lands)).1
      have vFit := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ landsB)).1
      have originA := movingRow_lands_from_settlement x uFit hg ug
      have originB := movingRow_lands_from_settlement y vFit hh vh
      have dEq := settlement_unique_destination _ _ [] lands originA
      change (d,v) ∈ B
      rw [dEq,heights,← colV]
      exact originB
  exact fun d u => run u.z d u rfl

/-- Moving an unsupported pin down one empty row preserves settlement. -/
theorem spatialF_dropPinOnce (x y : Skeleton c) (step : dropPinOnce x = some y) :
    spatialF y = spatialF x := by
  obtain ⟨p,hp,can,rfl⟩ := dropPinOnce_origin x y step
  obtain ⟨⟨zPos,pPin⟩,lower⟩ := (Bool.and_eq_true_iff.mp can).imp_left Bool.and_eq_true_iff.mp
  have pos : 0 < p.z := of_decide_eq_true zPos
  have pin : Grid.raw .empty x p = .P := beq_iff_eq.mp pPin
  let t : Site c.n := {p with z := p.z-1}
  have vacant : Grid.raw .empty x t = .empty := beq_iff_eq.mp lower
  have fit := (mem_pin_sites p).mp hp
  let y := dropPinAt x p
  let a := Grid.raw .empty x
  let b := Grid.raw .empty y
  let A := settlement a c.H []
  let B := settlement b c.H []
  have transport := dropPinAt_settlement x p fit pos pin vacant
  have read {d u : Site c.n} (old : (d,u) ∈ A) : b (if u = p then t else u) = a u := by
    by_cases hit : u = p
    · subst u
      simp only [ite_true]
      exact (dropPinAt_raw_target_eq x p fit pos).trans pin.symm
    · have off : u ≠ t := by
        intro eq
        subst u
        exact ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ old)).2 vacant
      simp only [hit,ite_false]
      rw [show b u = _ from dropPinAt_raw x p fit u,ite_eq_right hit,ite_eq_right off]
  have back {d v : Site c.n} (origin : (d,v) ∈ B) : ∃ u, (d,u) ∈ A ∧ b v = a u := by
    have notP : v ≠ p := by
      intro eq
      subst v
      have atP : b p = .empty := by rw [show b p = _ from dropPinAt_raw x p fit p,ite_eq_left rfl]
      exact ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ origin)).2 atP
    let u := if v = t then p else v
    have existsOld : ∃ e, (e,u) ∈ A := by
      by_cases atT : v = t
      · simp only [u,atT,ite_true]
        exact settlement_noncrystal_origin a c.H []
          ((occupied_iff _ _ _).mpr ⟨fit,by simp [a,pin]⟩) (by simp [a,pin]) (by simp)
      · rw [show u = v by simp [u,atT]]
        exact (dropPinAt_preserves_other_sources x p fit pos pin vacant v notP atT).mp ⟨d,origin⟩
    obtain ⟨e,old⟩ := existsOld
    have round : (if u = p then t else u) = v := by
      by_cases hit : v = t <;> simp [u,hit,notP]
    have same := transport e u old
    rw [round] at same
    have eq := settlement_unique_destination _ _ [] same origin
    refine ⟨u,eq ▸ old,?_⟩
    simpa only [round] using read old
  funext z q
  let d : Site c.n := ⟨z.val,q⟩
  change spatialF y z q = spatialF x z q
  have reads (w : Skeleton c) : Grid.raw .empty (spatialF w) d = spatialF w z q := by
    simp [d,Grid.raw,z.isLt]
  rw [← reads x, ← reads y]
  by_cases live : Grid.raw .empty (spatialF x) d = .empty
  · by_cases empty : Grid.raw .empty (spatialF y) d = .empty
    · exact empty.trans live.symm
    · obtain ⟨v,origin⟩ := spatialF_has_origin y ((occupied_iff _ _ _).mpr ⟨z.isLt,empty⟩)
      obtain ⟨u,old,role⟩ := back origin
      exact (spatialF_read_origin y origin).2.trans (role.trans (spatialF_read_origin x old).2.symm)
  · obtain ⟨u,old⟩ := spatialF_has_origin x ((occupied_iff _ _ _).mpr ⟨z.isLt,live⟩)
    have origin := transport d u old
    exact (spatialF_read_origin y origin).2.trans ((read old).trans (spatialF_read_origin x old).2.symm)

/-- Tail pin normalization leaves the settled half unchanged. -/
theorem spatialF_settleUpperPins (x : Skeleton c) : spatialF (settleUpperPins x) = spatialF x :=
  spatialF_settleUpperPins_of_dropPinOnce spatialF_dropPinOnce x

/-- Removing moving crystals and normalizing remaining pins preserves settlement. -/
theorem spatialF_of_erase_and_settlePins (x : Skeleton c) :
    spatialF (settleUpperPins (eraseMovingCrystals x)) = spatialF x :=
  (spatialF_settleUpperPins _).trans (spatialF_erase_moving_crystals x)

/-- The half recognizer accepts every half with a B preimage. -/
theorem halfCB_implies_acceptsHalfArb {positive : 0 < H}
    (x : Skeleton (HalfFour H positive)) (cb : HalfCB x) : acceptsHalfArb x = true :=
  halfCB_implies_acceptsHalfArb_of_dropPinOnce spatialF_dropPinOnce x cb

/-- Every half in C_B has a crystal-retaining B preimage. -/
theorem halfCB_retaining_preimage {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (cb : HalfCB x) :
    ∃ y, StandardHalf y ∧ columnB (columnProfile y 0) = true ∧ columnB (columnProfile y 1) = true ∧
      CrystalRetaining y ∧ spatialF y = x :=
  halfCB_retaining_preimage_of_dropPinOnce spatialF_dropPinOnce x cb

/-- Deleting the top crystal of each failed E interval restores the supported-column check. -/
theorem supportedColumn_delete_crystal_runs_of_failures {positive : 0 < H}
    {x y : Skeleton (HalfFour H positive)}
    (h : CrystalRunDeletion (Grid.raw .empty x) (Grid.raw .empty y)) (q : Fin 4)
    (deleted : supportedColumnD (columnProfile x q) = false →
      ∀ lo top, HalfEFailure x q lo top → Grid.raw .empty y ⟨top,q⟩ ≠ .C) :
    supportedColumn (columnProfile y q) = true := by
  by_cases yes : supportedColumnD (columnProfile x q) = true
  · exact supportedColumn_of_D _ (crystalRunDeletion_preserves_D h q yes)
  · apply supportedColumn_after_run_deletion h q
    intro top fit crystal
    by_cases passes : halfGapTest (Grid.raw .empty x) H q top = true
    · exact passes
    · obtain ⟨lo,gap⟩ := halfEFailure_at_of_gapTest_false x q (Bool.eq_false_iff.mpr yes)
        top fit (Bool.eq_false_iff.mpr passes)
      exact (deleted (Bool.eq_false_iff.mpr yes) lo top gap crystal).elim

/-- All failed E intervals of a settled B half are attached to a doublet's
stationary group, and that entire group survives at the same sites. -/
theorem halfCB_failed_gap_in_crystal_group {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (cb : HalfCB x) {q : Fin 4} (front : Side.front.keeps q = true) {lo top : Nat}
    (gap : HalfEFailure x q lo top) (notD : supportedColumnD (columnProfile x q) = false) :
    ∃ g ∈ adhesionGroups (Grid.raw .empty x) H, (⟨top,q⟩ : Site 4) ∈ g ∧
      ∀ w, Side.front.keeps w = true → ∃ z, (⟨z,w⟩ : Site 4) ∈ g ∧ Grid.raw .empty x ⟨z,w⟩ = .C := by
  obtain ⟨y,half,left,right,retains,rfl⟩ := halfCB_retaining_preimage x cb
  have valid := half_make_A y half.2 left right
  have pins := ((admissible_iff_column_rules _).mp valid).2.1
  have inputD := (half_settlement_preserves_columnD y valid retains q).symm.trans notD
  have before : supportedColumn (columnProfile y q) = true := by
    have columns : ∀ q : Fin 4, Side.front.keeps q = true → q = 0 ∨ q = 1 := by decide +kernel
    rcases columns q front with rfl | rfl
    · exact (Bool.and_eq_true_iff.mp left).2
    · exact (Bool.and_eq_true_iff.mp right).2
  obtain ⟨r,s,g,witness,low,high,_⟩ := halfEFailure_forces_doublet y half valid retains front gap inputD before
  have topMember := half_failed_top_in_doublet_group y half pins retains front gap witness low high
  obtain ⟨h,hh,inside⟩ := stationary_group_in_settlement y witness.stationary topMember
  refine ⟨h,hh,inside _ topMember,?_⟩
  intro w kept
  obtain ⟨z,hz,crystal⟩ := witness.both w kept
  exact ⟨z,inside _ hz,(raw_crystal_preserved y retains _).mpr crystal⟩

/-- Run deletion can be checked against the failed intervals of an earlier
column with the same crystal core, even when that column has moved sideways. -/
theorem supportedColumn_after_transported_run_deletion {positive : 0 < H}
    {a x y : Skeleton (HalfFour H positive)} (source target : Fin 4) (cap : Nat)
    (core : ∀ z : Fin H, z.val < cap → a z source = x z target)
    (topA : ∀ z : Fin H, a z source = .C → z.val < cap)
    (topX : ∀ z : Fin H, x z target = .C → z.val < cap)
    (deletion : CrystalRunDeletion (Grid.raw .empty x) (Grid.raw .empty y))
    (deleted : supportedColumnD (columnProfile a source) = false →
      ∀ lo top, HalfEFailure a source lo top → Grid.raw .empty y ⟨top,target⟩ ≠ .C) :
    supportedColumn (columnProfile y target) = true := by
  let ra (z : Nat) := Grid.raw .empty a ⟨z,source⟩
  let rx (z : Nat) := Grid.raw .empty x ⟨z,target⟩
  have same (z : Nat) (lt : z < cap) : ra z = rx z := by
    by_cases fit : z < H
    · simpa [ra,rx,Grid.raw,fit] using core ⟨z,fit⟩ lt
    · simp [ra,rx,Grid.raw,fit]
  have underA {z : Nat} (crystal : ra z = .C) : z < cap := by
    by_cases fit : z < H
    · exact topA ⟨z,fit⟩ (by simpa [ra,Grid.raw,fit] using crystal)
    · simp [ra,Grid.raw,fit] at crystal
  have underX {z : Nat} (crystal : rx z = .C) : z < cap := by
    by_cases fit : z < H
    · exact topX ⟨z,fit⟩ (by simpa [rx,Grid.raw,fit] using crystal)
    · simp [rx,Grid.raw,fit] at crystal
  have crystal (z : Nat) : ra z = .C ↔ rx z = .C :=
    ⟨fun c => (same z (underA c)).symm.trans c,fun c => (same z (underX c)).trans c⟩
  have compareD : supportedColumnD (columnProfile a source) = supportedColumnD (columnProfile x target) := by
    change (match (List.range H).find? (fun z => ra z == .C) with
      | none => true
      | some t => (ra 0 == Role.P) || decide (2 ≤ ((List.range t).filter (fun z => ra z == Role.empty)).length)) =
      (match (List.range H).find? (fun z => rx z == .C) with
      | none => true
      | some t => (rx 0 == Role.P) || decide (2 ≤ ((List.range t).filter (fun z => rx z == Role.empty)).length))
    have tests : (fun z => ra z == .C) = fun z => rx z == .C := by
      funext z
      exact Bool.eq_iff_iff.mpr (by simpa only [beq_iff_eq] using crystal z)
    rw [tests]
    cases found : (List.range H).find? (fun z => rx z == .C) with
    | none => rfl
    | some z =>
      have hit : (rx z == Role.C) = true := List.find?_some (p := fun n : Nat => rx n == Role.C) found
      have low := underX (beq_iff_eq.mp hit)
      have count : (List.range z).filter (fun z => ra z == .empty) =
          (List.range z).filter (fun z => rx z == .empty) := by
        apply List.filter_congr
        intro t ht
        rw [same t (Nat.lt_trans (List.mem_range.mp ht) low)]
      simp only [count,same 0 (by omega)]
  apply supportedColumn_delete_crystal_runs_of_failures deletion target
  intro notD lo top gap
  have under := underX gap.crystal
  have sameThrough (z : Nat) (le : z ≤ top) : ra z = rx z := same z (Nat.lt_of_le_of_lt le under)
  have old : HalfEFailure a source lo top := {
    fits := gap.fits
    lower := gap.lower
    crystal := (crystal top).mpr gap.crystal
    foot := (sameThrough (top-1) (by omega)).trans gap.foot
    short := fun ⟨mid,high⟩ => gap.short ⟨(crystal _).mp mid,(crystal _).mp high⟩
    previous := fun pos => (crystal _).mpr (gap.previous pos)
    between := fun z low high old => gap.between z low high ((crystal z).mp old)
    noGround := fun atGround => (sameThrough 0 (by omega)).trans (gap.noGround atGround)
    noPair := fun z low high ⟨u,v⟩ => gap.noPair z low high
      ⟨(sameThrough z (by omega)).symm.trans u,(sameThrough (z+1) (by omega)).symm.trans v⟩
    noPin := by
      intro needle
      have atGround : ra 0 = .P := by simp [ra,Grid.raw,positive,needle]
      apply gap.noPin
      simpa [rx,Grid.raw,positive] using (sameThrough 0 (by omega)).symm.trans atGround }
  exact deleted (compareD.trans notD) lo top old

/-- Two failed E intervals of a settled B half lie in the same adhesion group. -/
theorem halfCB_failed_gaps_share_group {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (cb : HalfCB x) {q v : Fin 4} (frontQ : Side.front.keeps q = true) (frontV : Side.front.keeps v = true)
    {lo top low tip : Nat} (first : HalfEFailure x q lo top) (second : HalfEFailure x v low tip)
    (dQ : supportedColumnD (columnProfile x q) = false) (dV : supportedColumnD (columnProfile x v) = false) :
    ∃ g ∈ adhesionGroups (Grid.raw .empty x) H, (⟨top,q⟩ : Site 4) ∈ g ∧ (⟨tip,v⟩ : Site 4) ∈ g := by
  obtain ⟨y,half,left,right,retains,rfl⟩ := halfCB_retaining_preimage x cb
  have valid := half_make_A y half.2 left right
  have pins := ((admissible_iff_column_rules _).mp valid).2.1
  have before (w : Fin 4) (front : Side.front.keeps w = true) : supportedColumn (columnProfile y w) = true := by
    have columns : ∀ w : Fin 4, Side.front.keeps w = true → w = 0 ∨ w = 1 := by decide +kernel
    rcases columns w front with rfl | rfl
    · exact (Bool.and_eq_true_iff.mp left).2
    · exact (Bool.and_eq_true_iff.mp right).2
  obtain ⟨r,s,g,witness,under,above,_⟩ := halfEFailure_forces_doublet y half valid retains frontQ first
    ((half_settlement_preserves_columnD y valid retains q).symm.trans dQ) (before q frontQ)
  obtain ⟨r',s',g',other,under',above',_⟩ := halfEFailure_forces_doublet y half valid retains frontV second
    ((half_settlement_preserves_columnD y valid retains v).symm.trans dV) (before v frontV)
  have joined := (halfDoubletWitness_unique y half pins witness other).1
  have one := half_failed_top_in_doublet_group y half pins retains frontQ first witness under above
  have two := half_failed_top_in_doublet_group y half pins retains frontV second other under' above'
  obtain ⟨h,hh,inside⟩ := stationary_group_in_settlement y witness.stationary one
  exact ⟨h,hh,inside _ one,inside _ (joined.symm ▸ two)⟩

/-- A failed E interval identifies a lift that is B-legal and lies strictly below
some crystal in each column. -/
theorem halfCB_inverse_lift_of_failure {positive : 0 < H} (x : Skeleton (HalfFour H positive))
    (cb : HalfCB x) {q : Fin 4} (front : Side.front.keeps q = true) {lo top : Nat}
    (gap : HalfEFailure x q lo top) (notD : supportedColumnD (columnProfile x q) = false) :
    ∃ r s, r < s ∧
      (∀ w, Side.front.keeps w = true → ∃ z : Fin H, s < z.val ∧ x z w = .C) ∧
      (∀ w, Side.front.keeps w = true → Grid.raw .empty x ⟨r,w⟩ = .N) ∧
      (∀ z, r < z → z ≤ s → ∀ w, Side.front.keeps w = true → Grid.raw .empty x ⟨z,w⟩ = .empty) ∧
      columnB (columnProfile (liftOrdinaryPair x r s) 0) = true ∧
      columnB (columnProfile (liftOrdinaryPair x r s) 1) = true := by
  obtain ⟨y,half,left,right,retains,rfl⟩ := halfCB_retaining_preimage x cb
  have valid := half_make_A y half.2 left right
  have pins := ((admissible_iff_column_rules _).mp valid).2.1
  have inputD := (half_settlement_preserves_columnD y valid retains q).symm.trans notD
  have before : supportedColumn (columnProfile y q) = true := by
    have columns : ∀ q : Fin 4, Side.front.keeps q = true → q = 0 ∨ q = 1 := by decide +kernel
    rcases columns q front with rfl | rfl
    · exact (Bool.and_eq_true_iff.mp left).2
    · exact (Bool.and_eq_true_iff.mp right).2
  obtain ⟨r,s,g,witness,low,high,_⟩ := halfEFailure_forces_doublet y half valid retains front gap inputD before
  obtain ⟨u,member⟩ := witness.bottom
  have bottom := (half_stationary_group_over_moving_doublet y half witness.falls witness.row
    (witness.ordinary 0 (show Side.front.keeps (0 : Fin 4) = true by decide))
    (witness.ordinary 1 (show Side.front.keeps (1 : Fin 4) = true by decide)) witness.stationary member).1
  have pair := half_lift_pairB y half retains (Bool.and_eq_true_iff.mpr ⟨left,right⟩) witness front gap low
    (by have := witness.falls; omega)
  refine ⟨r,s,witness.falls,?_,?_,witness.emptyBand,(Bool.and_eq_true_iff.mp pair).1,(Bool.and_eq_true_iff.mp pair).2⟩
  · intro w kept
    obtain ⟨z,hz,crystal⟩ := witness.both w kept
    have fit := ((occupied_iff _ _ _).mp (adhesionGroups_occupied _ _
      (stationaryGroups_subset _ witness.stationary) hz)).1
    refine ⟨⟨z,fit⟩,bottom _ hz,?_⟩
    simpa [Grid.raw,fit] using (raw_crystal_preserved y retains (⟨z,w⟩ : Site 4)).mpr crystal
  · intro w kept
    exact (spatialF_read_origin y (witness.row w kept)).2.trans (witness.ordinary w kept)

/-- A lifted B prefix still passes B after appending a valid tail. -/
theorem liftOrdinaryPair_prefix_B {a b : Skeleton (HalfFour H positive)}
    (pref : ColumnPrefix a b) (valid : A b) {r s : Nat} (order : r < s)
    (roof : ∀ q, Side.front.keeps q = true → ∃ top : Fin H, s < top.val ∧ b top q = .C)
    (half : StandardHalf a)
    (left : columnB (columnProfile (liftOrdinaryPair a r s) 0) = true)
    (right : columnB (columnProfile (liftOrdinaryPair a r s) 1) = true) :
    A (liftOrdinaryPair b r s) ∧
      columnB (columnProfile (liftOrdinaryPair b r s) 0) = true ∧
      columnB (columnProfile (liftOrdinaryPair b r s) 1) = true := by
  obtain ⟨lifted,rules⟩ := lift_prefix_rules pref valid order roof
  have confined : frontOnly (liftOrdinaryPair a r s) := by
    intro z q off
    have notKept : ¬ q.val < 2 := by omega
    simp [liftOrdinaryPair,notKept,half.2 z q off]
  have source := half_make_A _ confined left right
  have target := rules.mp source
  exact ⟨target,(columnB_eq_of_columnPrefix lifted source target 0).symm.trans left,
    (columnB_eq_of_columnPrefix lifted source target 1).symm.trans right⟩

/-- Lifting a noncrystal doublet commutes with deleting whole crystal runs. -/
theorem crystalRunDeletion_liftOrdinaryPair {a b : Skeleton (HalfFour H positive)}
    (deletion : CrystalRunDeletion (Grid.raw .empty a) (Grid.raw .empty b)) {r s : Nat}
    (fall : r < s) (fit : s < H)
    (row : ∀ q, Side.front.keeps q = true → Grid.raw .empty a ⟨r,q⟩ = .N)
    (band : ∀ q, Side.front.keeps q = true → Grid.raw .empty a ⟨s,q⟩ = .empty) :
    CrystalRunDeletion (Grid.raw .empty (liftOrdinaryPair a r s)) (Grid.raw .empty (liftOrdinaryPair b r s)) := by
  let raw (x : Skeleton (HalfFour H positive)) := Grid.raw .empty x
  have affected (p : Site 4) (front : Side.front.keeps p.q = true) (z : p.z = r ∨ p.z = s) :
      raw a p ≠ .C ∧ raw b p ≠ .C := by
    rcases p with ⟨p,zq⟩
    have notC : raw a ⟨p,zq⟩ ≠ .C := by
      rcases z with rfl | rfl
      · exact fun c => Role.noConfusion ((row zq front).symm.trans c)
      · exact fun c => Role.noConfusion ((band zq front).symm.trans c)
    exact ⟨notC,fun c => notC ((deletion.keep _ notC).symm.trans c)⟩
  have frame (x : Skeleton (HalfFour H positive)) (p : Site 4) :
      raw (liftOrdinaryPair x r s) p =
        if Side.front.keeps p.q then if p.z = s then .N else if p.z = r then .empty else raw x p
        else raw x p := by
    obtain ⟨z,q⟩ := p
    by_cases within : z < H
    · change raw (liftOrdinaryPair x r s) ⟨z,q⟩ = _
      cases kept : Side.front.keeps q
      · have notKept : ¬ q.val < 2 := by simpa [Side.keeps] using kept
        simp [raw,Grid.raw,within,liftOrdinaryPair,notKept]
      · have qFit : q.val < 2 := by simpa [Side.keeps] using kept
        simp [raw,Grid.raw,within,liftOrdinaryPair,qFit]
    · have rs : z ≠ r := by omega
      have ss : z ≠ s := by omega
      simp [raw,Grid.raw,within,rs,ss]
  have crystals (p : Site 4) :
      (raw (liftOrdinaryPair a r s) p = .C ↔ raw a p = .C) ∧
      (raw (liftOrdinaryPair b r s) p = .C ↔ raw b p = .C) := by
    rw [frame,frame]
    cases kept : Side.front.keeps p.q
    · simp
    · by_cases atS : p.z = s
      · obtain ⟨first,second⟩ := affected p kept (Or.inr atS)
        simp [atS,first,second]
      · by_cases atR : p.z = r
        · obtain ⟨first,second⟩ := affected p kept (Or.inl atR)
          simp [atR,show r ≠ s by omega,first,second]
        · simp [atS,atR]
  constructor
  · intro p
    change raw (liftOrdinaryPair b r s) p = raw (liftOrdinaryPair a r s) p ∨
      (raw (liftOrdinaryPair a r s) p = .C ∧ raw (liftOrdinaryPair b r s) p = .empty)
    rw [frame,frame]
    cases kept : Side.front.keeps p.q
    · simpa using deletion.read p
    · by_cases atS : p.z = s
      · simp [atS]
      · by_cases atR : p.z = r
        · simp [atR]
        · simpa [atS,atR] using deletion.read p
  · intro q z lo hi
    rw [(crystals ⟨z,q⟩).2,(crystals ⟨z+1,q⟩).2]
    exact deletion.run q z ((crystals ⟨z,q⟩).1.mp lo) ((crystals ⟨z+1,q⟩).1.mp hi)

private theorem adhesionGroup_of_ordinary_row {raw : Raw n Role} {height z : Nat}
    (normal : ∀ p ∈ occupied raw height, p.z = z → raw p = .N)
    {g : Group n} (hg : g ∈ adhesionGroups raw height) {a : Site n} (inside : a ∈ g) (row : a.z = z) :
    ∀ p ∈ g, p.z = z := by
  have walk {p : Site n} (path : ConnectedIn (occupied raw height) (connected raw) p a) : p.z = z := by
    induction path with
    | @seed p _ eq => exact congrArg Site.z (of_decide_eq_true eq) ▸ row
    | @step p q _ edge tail ih =>
      have ordinary := normal q (reaches_domain tail) ih
      have rigid : (raw p != .empty && raw p != .P && p.z == q.z && ringAdjacent p.q q.q) = true := by
        simpa [connected,ordinary,Bool.and_assoc] using edge
      exact (beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp rigid).1).2).trans ih
  exact fun p hp => walk (adhesionGroups_connectedIn raw height hg hp inside)

private theorem stationary_except_isolated_rows {a b : Raw n Role} (height r s : Nat)
    (read : ∀ p : Site n, p.z ≠ r → p.z ≠ s → b p = a p)
    (oldGap : ∀ p : Site n, p.z = s → a p = .empty)
    (newGap : ∀ p : Site n, p.z = r → b p = .empty)
    (oldNormal : ∀ p ∈ occupied a height, p.z = r → a p = .N)
    (newNormal : ∀ p ∈ occupied b height, p.z = s → b p = .N)
    (oldUpper : ∀ p : Site n, p.z = r+1 → a p = .empty)
    (newLower : ∀ p : Site n, p.z = s-1 → b p = .empty)
    (pos : 0 < s) :
    let fa := (stationaryGroups (adhesionGroups a height)).flatten
    let fb := (stationaryGroups (adhesionGroups b height)).flatten
    (∀ p ∈ fb, p.z ≠ s) ∧ ∀ p, p.z ≠ r → (p ∈ fb ↔ p ∈ fa) := by
  let mid : Raw n Role := fun p => if p.z = r then .empty else a p
  let ga := adhesionGroups a height
  let gb := adhesionGroups b height
  let sa := stationaryGroups ga
  let sb := stationaryGroups gb
  have midA (p) (live : mid p ≠ .empty) : mid p = a p := by
    by_cases eq : p.z = r <;> simp [mid,eq] at live ⊢
  have midB (p) (live : mid p ≠ .empty) : mid p = b p := by
    have offR : p.z ≠ r := fun eq => live (by simp [mid,eq])
    have offS : p.z ≠ s := fun eq => live (by simp [mid,offR,oldGap p eq])
    rw [read p offR offS]
    exact midA p live
  have oldOff {g : Group n} (hg : g ∈ ga) {p : Site n} (hp : p ∈ g) (pr : p.z ≠ r) :
      ∀ q ∈ g, q.z ≠ r := fun q hq qr => pr (adhesionGroup_of_ordinary_row oldNormal hg hq qr p hp)
  have newOff {g : Group n} (hg : g ∈ gb) {p : Site n} (hp : p ∈ g) (ps : p.z ≠ s) :
      ∀ q ∈ g, q.z ≠ s := fun q hq qs => ps (adhesionGroup_of_ordinary_row newNormal hg hq qs p hp)
  have oldNoS {g : Group n} (hg : g ∈ ga) {p : Site n} (hp : p ∈ g) : p.z ≠ s :=
    fun eq => ((occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ hg hp)).2 (oldGap p eq)
  have newNoR {g : Group n} (hg : g ∈ gb) {p : Site n} (hp : p ∈ g) : p.z ≠ r :=
    fun eq => ((occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ hg hp)).2 (newGap p eq)
  have oldGroupMid {g : Group n} (hg : g ∈ ga) {p : Site n} (hp : p ∈ g) (pr : p.z ≠ r) :
      g ∈ adhesionGroups mid height :=
    erasing_preserves_group a mid height midA hg (fun q hq => by simp [mid,oldOff hg hp pr q hq]) hp
  have newGroupMid {g : Group n} (hg : g ∈ gb) {p : Site n} (hp : p ∈ g) (ps : p.z ≠ s) :
      g ∈ adhesionGroups mid height := by
    apply erasing_preserves_group b mid height midB hg _ hp
    intro q hq
    have nr := newNoR hg hq
    simp [mid,nr,read q nr (newOff hg hp ps q hq)]
  have go {g : Group n} (hg : g ∈ ga) (away : ∀ p ∈ g, p.z ≠ r) : g ∈ gb := by
    obtain ⟨p,hp⟩ := adhesionGroup_has_site a height hg
    obtain ⟨fit,live⟩ := (occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ hg hp)
    have readP := read p (away p hp) (oldNoS hg hp)
    obtain ⟨h,hh,ph⟩ := adhesionGroups_cover b height ((occupied_iff _ _ _).mpr ⟨fit,readP.symm ▸ live⟩)
    exact (adhesionGroups_eq_of_shared mid height (oldGroupMid hg hp (away p hp))
      (newGroupMid hh ph (oldNoS hg hp)) hp ph).symm ▸ hh
  have back {g : Group n} (hg : g ∈ gb) (away : ∀ p ∈ g, p.z ≠ s) : g ∈ ga := by
    obtain ⟨p,hp⟩ := adhesionGroup_has_site b height hg
    obtain ⟨fit,live⟩ := (occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ hg hp)
    have readP := read p (newNoR hg hp) (away p hp)
    obtain ⟨h,hh,ph⟩ := adhesionGroups_cover a height ((occupied_iff _ _ _).mpr ⟨fit,readP ▸ live⟩)
    exact (adhesionGroups_eq_of_shared mid height (oldGroupMid hh ph (newNoR hg hp))
      (newGroupMid hg hp (away p hp)) ph hp) ▸ hh
  have above (g : Group n) (hg : g ∈ sb) (p : Site n) (hp : p ∈ g) : p.z ≠ s := by
    intro eq
    have row := adhesionGroup_of_ordinary_row newNormal (stationaryGroups_subset _ hg) hp eq
    rcases stationaryGroups_supported _ hg with ground | ⟨h,hh,_,edge⟩
    · obtain ⟨q,hq,atGround⟩ := List.any_eq_true.mp ground
      have same := row q hq
      have zero : q.z = 0 := beq_iff_eq.mp atGround
      omega
    · obtain ⟨u,hu,hit⟩ := List.any_eq_true.mp edge
      obtain ⟨v,hv,link⟩ := List.any_eq_true.mp hit
      have level := beq_iff_eq.mp (Bool.and_eq_true_iff.mp link).2
      have uRow := row u hu
      exact ((occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ (stationaryGroups_subset _ hh) hv)).2
        (newLower v (by omega))
  have backward : ∀ g ∈ sb, g ∈ sa := by
    apply stationaryGroups_greatest _ sb
    · intro g hg
      exact back (stationaryGroups_subset _ hg) (above g hg)
    · exact fun _ hg => stationaryGroups_supported _ hg
  let rest := sa.filter (fun g => !g.any (·.z == r))
  have off {g : Group n} (hg : g ∈ rest) (p : Site n) (hp : p ∈ g) : p.z ≠ r := by
    have no := (List.mem_filter.mp hg).2
    intro eq
    have yes : g.any (·.z == r) = true := List.any_eq_true.mpr ⟨p,hp,beq_iff_eq.mpr eq⟩
    simp [yes] at no
  have forward : ∀ g ∈ rest, g ∈ sb := by
    apply stationaryGroups_greatest _ rest
    · intro g hg
      exact go (stationaryGroups_subset _ (List.mem_filter.mp hg).1) (off hg)
    · intro g hg
      rcases stationaryGroups_supported _ (List.mem_filter.mp hg).1 with ground | ⟨h,hh,ne,edge⟩
      · exact Or.inl ground
      · refine Or.inr ⟨h,List.mem_filter.mpr ⟨hh,?_⟩,ne,edge⟩
        cases hit : h.any (·.z == r)
        · rfl
        · obtain ⟨w,hw,wRow⟩ := List.any_eq_true.mp hit
          have rows := adhesionGroup_of_ordinary_row oldNormal (stationaryGroups_subset _ hh) hw (beq_iff_eq.mp wRow)
          obtain ⟨u,hu,hit⟩ := List.any_eq_true.mp edge
          obtain ⟨v,hv,link⟩ := List.any_eq_true.mp hit
          have level := beq_iff_eq.mp (Bool.and_eq_true_iff.mp link).2
          exact (((occupied_iff _ _ _).mp (adhesionGroups_occupied _ _
            (stationaryGroups_subset _ (List.mem_filter.mp hg).1) hu)).2 (oldUpper u ((rows v hv) ▸ level))).elim
  constructor
  · intro p pFixed
    obtain ⟨g,hg,hp⟩ := List.mem_flatten.mp pFixed
    exact above g hg p hp
  · intro p pr
    constructor
    · intro pFixed
      obtain ⟨g,hg,hp⟩ := List.mem_flatten.mp pFixed
      exact List.mem_flatten.mpr ⟨g,backward g hg,hp⟩
    · intro pFixed
      obtain ⟨g,hg,hp⟩ := List.mem_flatten.mp pFixed
      have away := oldOff (stationaryGroups_subset _ hg) hp pr
      have inRest : g ∈ rest := List.mem_filter.mpr ⟨hg,by
        have no : g.any (·.z == r) = false :=
          List.any_eq_false.mpr (fun q hq eq => away q hq (beq_iff_eq.mp eq))
        simp [no]⟩
      exact List.mem_flatten.mpr ⟨g,forward g inRest,hp⟩

/-- Shifting a two-column ordinary pair across an empty band before gravity
preserves all destinations, even if the starting half is unsettled. -/
theorem spatialF_liftOrdinaryPair_of_empty_band {positive : 0 < H}
    (x : Skeleton (HalfFour H positive)) (r s : Nat)
    (confined : ∀ z q, 2 ≤ q.val → x z q = .empty) (rs : r < s) (fit : s < H)
    (row : ∀ q, Side.front.keeps q = true → Grid.raw .empty x ⟨r,q⟩ = .N)
    (band : ∀ z, r < z → z ≤ s → ∀ q, Side.front.keeps q = true → Grid.raw .empty x ⟨z,q⟩ = .empty) :
    spatialF (liftOrdinaryPair x r s) = spatialF x := by
  let y := liftOrdinaryPair x r s
  let a := Grid.raw .empty x
  let b := Grid.raw .empty y
  let A := settlement a H []
  let B := settlement b H []
  have front (q : Fin 4) : Side.front.keeps q = true ↔ q.val < 2 := by simp [Side.keeps]
  have formula (p : Site 4) : b p = if Side.front.keeps p.q then
      if p.z = s then .N else if p.z = r then .empty else a p else a p := by
    obtain ⟨z,q⟩ := p
    by_cases atH : z < H
    · by_cases inFront : q.val < 2
      · simp [a,b,y,Grid.raw,liftOrdinaryPair,atH,inFront,(front q).mpr inFront]
      · have off : Side.front.keeps q = false := Bool.eq_false_iff.mpr (fun h => inFront ((front q).mp h))
        simp [a,b,y,Grid.raw,liftOrdinaryPair,atH,inFront,off]
    · have offR : z ≠ r := by omega
      have offS : z ≠ s := by omega
      simp [a,b,y,Grid.raw,atH,offR,offS]
  have aOutside (p : Site 4) (off : ¬ p.q.val < 2) : a p = .empty := by
    obtain ⟨z,q⟩ := p
    by_cases fit : z < H <;> simp [a,Grid.raw,fit,confined _ q (Nat.le_of_not_lt off)]
  have bOutside (p : Site 4) (off : ¬ p.q.val < 2) : b p = .empty := by
    rw [formula,ite_eq_right (fun t => off ((front p.q).mp t))]
    exact aOutside p off
  have aFront {p : Site 4} (live : p ∈ occupied a H) : Side.front.keeps p.q = true := by
    apply (front p.q).mpr
    exact Classical.byContradiction (fun off => ((occupied_iff _ _ _).mp live).2 (aOutside p off))
  have bFront {p : Site 4} (live : p ∈ occupied b H) : Side.front.keeps p.q = true := by
    apply (front p.q).mpr
    exact Classical.byContradiction (fun off => ((occupied_iff _ _ _).mp live).2 (bOutside p off))
  have oldBlank (p : Site 4) (lo : r < p.z) (hi : p.z ≤ s) : a p = .empty := by
    by_cases kept : Side.front.keeps p.q = true
    · cases p; exact band _ lo hi _ kept
    · exact aOutside p (fun h => kept ((front _).mpr h))
  have newBlank (p : Site 4) (lo : r ≤ p.z) (hi : p.z < s) : b p = .empty := by
    rw [formula]
    by_cases kept : Side.front.keeps p.q = true
    · rw [ite_eq_left kept,ite_eq_right (by omega : p.z ≠ s)]
      by_cases atR : p.z = r
      · simp [atR]
      · rw [ite_eq_right atR]
        exact oldBlank p (by omega) (by omega)
    · rw [ite_eq_right kept]
      exact aOutside p (fun h => kept ((front _).mpr h))
  have offReads (p : Site 4) (nr : p.z ≠ r) (ns : p.z ≠ s) : b p = a p := by simp [formula,nr,ns]
  have aN (p : Site 4) (live : p ∈ occupied a H) (atR : p.z = r) : a p = .N := by
    obtain ⟨z,q⟩ := p
    change z = r at atR
    subst z
    exact row q (aFront live)
  have bN (p : Site 4) (atS : p.z = s) (kept : Side.front.keeps p.q = true) : b p = .N := by
    simp [formula,atS,kept]
  obtain ⟨notFixed,fix⟩ := stationary_except_isolated_rows H r s offReads
    (fun p atS => oldBlank p (by omega) (by omega))
    (fun p atR => newBlank p (by omega) (by omega)) aN
    (fun p live atS => bN p atS (bFront live))
    (fun p upper => oldBlank p (by omega) (by omega))
    (fun p lower => newBlank p (by omega) (by omega)) (by omega)
  let move (p : Site 4) : Site 4 := if p.z = r then {p with z := s} else p
  let unmove (p : Site 4) : Site 4 := if p.z = s then {p with z := r} else p
  have moveColumn (p : Site 4) : (move p).q = p.q := by by_cases h : p.z = r <;> simp [move,h]
  have activeA {d u : Site 4} (lands : (d,u) ∈ A) : u.z ≤ r ∨ s < u.z := by
    by_cases within : r < u.z ∧ u.z ≤ s
    · exact (((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ lands)).2
        (oldBlank u within.1 within.2)).elim
    · omega
  have activeB {d v : Site 4} (lands : (d,v) ∈ B) : v.z < r ∨ s ≤ v.z := by
    by_cases within : r ≤ v.z ∧ v.z < s
    · exact (((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ lands)).2
        (newBlank v within.1 within.2)).elim
    · omega
  have outA {p : Site 4} (kept : Side.front.keeps p.q = true) (atR : p.z = r) : ∃ d, (d,p) ∈ A := by
    obtain ⟨z,q⟩ := p
    change z = r at atR
    subst z
    have cell := row q kept
    exact settlement_noncrystal_origin a H [] ((occupied_iff _ _ _).mpr ⟨show r < H by omega, by simp [a,cell]⟩)
      (by simp [a,cell]) (by simp)
  have outB {p : Site 4} (kept : Side.front.keeps p.q = true) (atS : p.z = s) : ∃ d, (d,p) ∈ B := by
    have cell := bN p atS kept
    exact settlement_noncrystal_origin b H [] ((occupied_iff _ _ _).mpr ⟨show p.z < H by omega,by simp [cell]⟩)
      (by simp [cell]) (by simp)
  have offExists (p : Site 4) (nr : p.z ≠ r) (ns : p.z ≠ s) :
      (∃ d, (d,p) ∈ A) ↔ ∃ d, (d,p) ∈ B := by
    change (∃ d, (d,p) ∈ settlement (Grid.raw .empty x) H []) ↔ ∃ d, (d,p) ∈ settlement (Grid.raw .empty y) H []
    rw [settlement_has_source_iff x p,settlement_has_source_iff y p]
    simp only [occupied_iff]
    change (_ ∧ a p ≠ .empty) ∧ _ ↔ (_ ∧ b p ≠ .empty) ∧ _
    have read : Grid.raw .empty y p = Grid.raw .empty x p := offReads p nr ns
    have fixed : p ∈ fixedSites y ↔ p ∈ fixedSites x := fix p nr
    rw [read, fixed, offReads p nr ns]
  have forwards {d u : Site 4} (lands : (d,u) ∈ A) : ∃ e, (e,move u) ∈ B := by
    by_cases atR : u.z = r
    · apply outB
      · rw [moveColumn]
        exact aFront (settlement_preserves_occupied_source _ _ lands)
      · simp [move,atR]
    · rw [show move u = u by simp [move,atR]]
      have allowed := activeA lands
      exact (offExists u atR (by omega)).mp ⟨d,lands⟩
  have backwards {d v : Site 4} (lands : (d,v) ∈ B) : ∃ e, (e,unmove v) ∈ A := by
    by_cases atS : v.z = s
    · exact outA (by simpa [unmove,atS] using bFront (settlement_preserves_occupied_source _ _ lands))
        (by simp [unmove,atS])
    · rw [show unmove v = v by simp [unmove,atS]]
      have allowed := activeB lands
      exact (offExists v (by omega) atS).mpr ⟨d,lands⟩
  have round {d v : Site 4} (lands : (d,v) ∈ B) : move (unmove v) = v := by
    have allowed := activeB lands
    by_cases atS : v.z = s
    · obtain ⟨z,q⟩ := v; change z = s at atS; subst z; simp [move,unmove]
    · have away : v.z ≠ r := by omega
      simp [move,unmove,atS,away]
  have rowBlocks (z : Nat) (nr : z ≠ r) (ns : z ≠ s) : movingRow x z = movingRow y z := by
    have sitesEq : movingRowSites x z = movingRowSites y z := by
      simp only [movingRowSites,occupied,List.filter_filter]
      apply List.filter_congr
      intro p _
      by_cases atZ : p.z = z
      · have nearR : p.z ≠ r := atZ ▸ nr
        have nearS : p.z ≠ s := atZ ▸ ns
        have copy := offReads p nearR nearS
        have fixedEq : p ∈ fixedSites y ↔ p ∈ fixedSites x := fix p nearR
        simp [atZ,show Grid.raw .empty y p = Grid.raw .empty x p from copy,List.contains_eq_mem,fixedEq]
      · simp [Bool.eq_false_iff.mpr (fun h => atZ (beq_iff_eq.mp h))]
    change (physics% components) (movingRowSites x z) (connected a) =
      (physics% components) (movingRowSites y z) (connected b)
    rw [← sitesEq]
    apply components_congr_on_sites
    intro p hp q hq
    have pp := (movingRowSites_iff x p z).mp hp |>.1
    have qq := (movingRowSites_iff x q z).mp hq |>.1
    simp only [connected,offReads p (pp ▸ nr) (pp ▸ ns),offReads q (qq ▸ nr) (qq ▸ ns)]
  have frontAdjacent : ∀ q w : Fin 4, q.val < 2 → w.val < 2 → q ≠ w → ringAdjacent q w = true := by decide
  have preservesOrder {d e u w : Site 4} (hu : (d,u) ∈ A) (hw : (e,w) ∈ A) :
      (move w).z < (move u).z ↔ w.z < u.z := by
    have au := activeA hu
    have aw := activeA hw
    by_cases uR : u.z = r <;> by_cases wR : w.z = r <;> simp only [move,uR,wR,ite_true,ite_false] <;> omega
  have pairGroup (v : Skeleton (HalfFour H positive)) (z : Nat) (g : Group 4)
      (members : g ∈ movingRow v z)
      (both : ∀ q, Side.front.keeps q = true → (⟨z,q⟩ : Site 4) ∈ movingRowSites v z)
      (ordinary : ∀ q, Side.front.keeps q = true → Grid.raw .empty v ⟨z,q⟩ = .N)
      (only : ∀ p ∈ occupied (Grid.raw .empty v) H, Side.front.keeps p.q = true)
      (nonempty : ∃ p, p ∈ g) : ∀ q, (∃ p ∈ g, p.q = q) ↔ Side.front.keeps q = true := by
    obtain ⟨p,hp⟩ := nonempty
    have get {u : Site 4} (hu : u ∈ g) := (movingRowSites_iff v u z).mp (components_subset _ _ members hu)
    have pz := (get hp).1
    have pf := only p (get hp).2.1
    intro q
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact only u (get hu).2.1
    · intro qf
      refine ⟨⟨z,q⟩,?_,rfl⟩
      by_cases same : q = p.q
      · have eq : (⟨z,q⟩ : Site 4) = p := by cases p; simp_all
        exact eq ▸ hp
      · have adj := frontAdjacent q p.q ((front q).mp qf) ((front p.q).mp pf) same
        have pn : Grid.raw .empty v p = .N := by obtain ⟨k,col⟩ := p; change k = z at pz; subst k; exact ordinary _ pf
        apply movingRow_closed v members hp
        exact .step (both q qf) (by simp [connected,ordinary q qf,pn,pz,adj])
          (.seed (components_subset _ _ members hp) (by simp))
  have allOldMoving {u : Site 4} (uLive : u ∈ occupied a H) (uz : u.z = r) (um : u ∉ fixedSites x) :
      ∀ q, Side.front.keeps q = true → (⟨r,q⟩ : Site 4) ∈ movingRowSites x r := by
    intro q qf
    have qn := row q qf
    have qlive : (⟨r,q⟩ : Site 4) ∈ occupied a H := (occupied_iff _ _ _).mpr ⟨show r < H by omega,by simp [a,qn]⟩
    apply (movingRowSites_iff x _ _).mpr
    refine ⟨rfl,qlive,?_,by simp [qn]⟩
    intro fixed
    obtain ⟨g,gs,hq⟩ := List.mem_flatten.mp fixed
    have hg := stationaryGroups_subset _ gs
    by_cases same : u.q = q
    · have eq : u = (⟨r,q⟩ : Site 4) := by cases u; simp_all
      exact um (eq ▸ fixed)
    · have adj : ringAdjacent u.q q = true := by
        have ul := (front u.q).mp (aFront uLive)
        have ql := (front q).mp qf
        exact frontAdjacent u.q q ul ql same
      have edge : connected a u ⟨r,q⟩ = true := by simp [connected,aN u uLive uz,show a ⟨r,q⟩ = .N from qn,uz,adj]
      exact um (List.mem_flatten.mpr ⟨g,gs,adhesionGroups_closed a H hg hq (.step uLive edge (.seed qlive (by simp)))⟩)
  have transport (k : Nat) : ∀ d u, u.z = k → (d,u) ∈ A → (d,move u) ∈ B := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro d u uk old
      let v := move u
      obtain ⟨e,new⟩ := forwards old
      have ulive := settlement_preserves_occupied_source _ _ old
      have vlive := settlement_preserves_occupied_source _ _ new
      have prior (floor : Site 4) : (∃ w : Site 4, w.z < u.z ∧ (floor,w) ∈ A) ↔
          ∃ w : Site 4, w.z < v.z ∧ (floor,w) ∈ B := by
        constructor
        · rintro ⟨w,lt,entry⟩
          exact ⟨move w,(preservesOrder old entry).mpr lt,ih w.z (uk ▸ lt) floor w rfl entry⟩
        · rintro ⟨w,lt,entry⟩
          obtain ⟨f,origin⟩ := backwards entry
          have wr := round entry
          have before : (unmove w).z < u.z := (preservesOrder old origin).mp (by simpa only [wr] using lt)
          have copy := ih _ (uk ▸ before) f _ rfl origin
          rw [wr] at copy
          exact ⟨unmove w,before,settlement_unique_destination _ _ [] copy entry ▸ origin⟩
      by_cases hit : u.z = r
      · have vz : v.z = s := by simp [v,move,hit]
        have vm : v ∉ fixedSites y := fun h => notFixed _ h vz
        obtain ⟨h,hh,vh⟩ := movingRow_for_origin y new vm
        rw [vz] at hh
        have both : ∀ q, Side.front.keeps q = true → (⟨s,q⟩ : Site 4) ∈ movingRowSites y s := by
          intro q qf
          have bn : Grid.raw .empty y ⟨s,q⟩ = .N := bN ⟨s,q⟩ rfl qf
          exact (movingRowSites_iff y _ _).mpr ⟨rfl,(occupied_iff _ _ _).mpr ⟨fit,by simp [bn]⟩,
            fun frozen => notFixed _ frozen rfl, by simp [bn]⟩
        have hc := pairGroup y s h hh both (fun q qf => bN ⟨s,q⟩ rfl qf) (fun _ => bFront) ⟨v,vh⟩
        have hdest := movingRow_lands_from_settlement y ((occupied_iff _ _ _).mp vlive).1 (vz.symm ▸ hh) vh
        have col := moveColumn u
        by_cases frozen : u ∈ fixedSites x
        · have du := settlement_unique_destination _ _ [] old (stationary_origin x frozen)
          have heightEq : (physics% landingHeight) h (fixedSites y) B v.z = r := by
            change ((fixedSites y).filter (·.z < v.z) ++ (B.filter (fun e => e.2.z < v.z)).map Prod.fst).foldl _ 0 = r
            apply Nat.le_antisymm
            · apply (landing_blocker_fold_le _ _ _ _).mpr
              refine ⟨Nat.zero_le _,?_⟩
              intro floor hfloor _
              obtain ⟨w,lt,entry⟩ := (prior floor).mpr ((earlier_blocker_iff y _ _).mp hfloor)
              have below := settlement_nonascending _ _ [] entry
              omega
            · obtain ⟨g,gs,ug⟩ := List.mem_flatten.mp frozen
              have hg := stationaryGroups_subset _ gs
              have allRows := adhesionGroup_of_ordinary_row aN hg ug hit
              by_cases ground : touchesGround g = true
              · obtain ⟨p,hp,at0⟩ := List.any_eq_true.mp ground
                have := allRows p hp
                have pz : p.z = 0 := beq_iff_eq.mp at0
                omega
              · rcases stationaryGroups_supported _ gs with impossible | ⟨j,js,_,link⟩
                · exact (ground impossible).elim
                obtain ⟨p,hp,has⟩ := List.any_eq_true.mp link
                obtain ⟨w,hw,down⟩ := List.any_eq_true.mp has
                have pz := beq_iff_eq.mp (Bool.and_eq_true_iff.mp down).2
                have pq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp down).1
                have pr := allRows p hp
                have wEntry := stationary_origin x (List.mem_flatten.mpr ⟨j,js,hw⟩)
                have wEarlier := (earlier_blocker_iff y _ _).mpr ((prior w).mp ⟨w,by omega,wEntry⟩)
                have pFront := aFront (adhesionGroups_occupied a H hg hp)
                have has := (hc w.q).mpr (pq ▸ pFront)
                have touch : h.any (fun t => t.q == w.q) = true := List.any_eq_true.mpr
                  (by obtain ⟨t,ht,tq⟩ := has; exact ⟨t,ht,beq_iff_eq.mpr tq⟩)
                have lower := ((landing_blocker_fold_le h _ 0 _).mp (Nat.le_refl _)).2 w wEarlier touch
                have height : r ≤ (physics% landingHeight) h (fixedSites y) B v.z := by
                  change w.z + 1 ≤ (physics% landingHeight) h (fixedSites y) B v.z at lower
                  exact (pr.symm.trans pz) ▸ lower
                exact height
          have de : d = (⟨r,v.q⟩ : Site 4) := by cases u; simp_all [v,move]
          change (d,v) ∈ B
          rw [de,← heightEq]
          exact hdest
        · obtain ⟨g,hg,ug⟩ := movingRow_for_origin x old frozen
          have gc := pairGroup x r g (hit ▸ hg) (allOldMoving ulive hit frozen) row (fun _ => aFront) ⟨u,ug⟩
          have heightEq := landingHeight_eq_of_earlier_sources x y u.z v.z g h
            (fun q => (hc q).trans (gc q).symm) (fun floor _ => prior floor)
          have gdest := movingRow_lands_from_settlement x ((occupied_iff _ _ _).mp ulive).1 hg ug
          have de := settlement_unique_destination _ _ [] old gdest
          change (d,v) ∈ B
          rw [de,heightEq,← col]
          exact hdest
      · have vu : v = u := by simp [v,move,hit]
        have us := activeA old
        by_cases frozen : u ∈ fixedSites x
        · have du := settlement_unique_destination _ _ [] old (stationary_origin x frozen)
          change (d,v) ∈ B
          rw [du,vu]
          exact stationary_origin y ((fix u hit).mpr frozen)
        · have vm : v ∉ fixedSites y := fun stays => frozen ((fix u hit).mp (vu ▸ stays))
          obtain ⟨g,hg,ug⟩ := movingRow_for_origin x old frozen
          have hh := rowBlocks u.z hit (by omega) ▸ hg
          have heightEq := landingHeight_eq_of_earlier_sources x y u.z v.z g g
            (fun _ => Iff.rfl) (fun floor _ => prior floor)
          have gdest := movingRow_lands_from_settlement x ((occupied_iff _ _ _).mp ulive).1 hg ug
          have hdest := movingRow_lands_from_settlement y ((occupied_iff _ _ _).mp vlive).1 (vu.symm ▸ hh) (vu.symm ▸ ug)
          have de := settlement_unique_destination _ _ [] old gdest
          change (d,v) ∈ B
          rw [de,heightEq,← moveColumn u]
          exact hdest
  have carries {d u : Site 4} (entry : (d,u) ∈ A) : b (move u) = a u := by
    have hu := activeA entry
    by_cases hit : u.z = r
    · have kept := aFront (settlement_preserves_occupied_source _ _ entry)
      rw [aN _ (settlement_preserves_occupied_source _ _ entry) hit]
      exact bN _ (by simp [move,hit]) (by simpa only [moveColumn] using kept)
    · rw [show move u = u by simp [move,hit]]
      exact offReads _ hit (by omega)
  funext z q
  let d : Site 4 := ⟨z.val,q⟩
  by_cases live : Grid.raw .empty (spatialF x) d ≠ .empty
  · obtain ⟨u,entry⟩ := spatialF_has_origin x ((occupied_iff _ _ _).mpr ⟨z.isLt,live⟩)
    have out := (spatialF_read_origin y (transport _ _ _ rfl entry)).2.trans
      ((carries entry).trans (spatialF_read_origin x entry).2.symm)
    simpa [d,Grid.raw,z.isLt] using out
  · apply Classical.byContradiction
    intro different
    have oldEmpty : Grid.raw .empty (spatialF x) d = .empty := Classical.byContradiction live
    have newLive : Grid.raw .empty (spatialF y) d ≠ .empty := fun dead => different (by
      change spatialF y z q = spatialF x z q
      simpa [d,Grid.raw,z.isLt] using dead.trans oldEmpty.symm)
    obtain ⟨v,entry⟩ := spatialF_has_origin y ((occupied_iff _ _ _).mpr ⟨z.isLt,newLive⟩)
    obtain ⟨e,old⟩ := backwards entry
    have shifted := transport _ _ _ rfl old
    rw [round entry] at shifted
    have eq := settlement_unique_destination _ _ [] shifted entry
    have old' : (d,unmove v) ∈ A := eq ▸ old
    have keep := carries old'
    rw [round entry] at keep
    exact newLive ((spatialF_read_origin y entry).2.trans (keep.trans
      ((spatialF_read_origin x old').2.symm.trans oldEmpty)))

/-- When a half has a crystal-free column, acceptance must use the direct candidate. -/
theorem columnB_of_acceptsHalfArb_of_crystalFree_column (x : Skeleton (HalfFour H positive))
    (accepts : acceptsHalfArb x = true)
    (plain : (∀ z, x z 0 ≠ .C) ∨ ∀ z, x z 1 ≠ .C) :
    columnB (columnProfile x 0) = true ∧ columnB (columnProfile x 1) = true := by
  have found := (Bool.and_eq_true_iff.mp accepts).2
  have noPeak (q : Fin 4) (no : ∀ z, x z q ≠ .C) : highestCrystal (columnProfile x q) = none := by
    simp [highestCrystal,List.find?_eq_none,columnProfile,no]
  have noLift : liftedPair x = none := by
    rcases plain with left | right
    · simp [liftedPair,noPeak 0 left]
    · cases h : highestCrystal (columnProfile x 0) <;> simp [liftedPair,h,noPeak 1 right]
  have both : pairB x = true := by
    cases h : pairB x with
    | true => rfl
    | false => simp [pairPreimage,h,noLift] at found
  exact Bool.and_eq_true_iff.mp both

end TMAM
