import TMAM.SixFourStrip
import TMAM.PinBoundFourFive

namespace TMAM

private def profileCell : Role → Cell
  | .empty => .empty
  | .N => .ordinary .circle .uncolored
  | .P => .pin
  | .C => .crystal .red

/-- A rectangular array of packed ordinary and crystal cells is manufacturable. -/
theorem strip_make_rectangular {c : Config} (x : Skeleton c) (top : Fin c.H)
    (packed : ∀ z q, z.val ≤ top.val → x z q = .N ∨ x z q = .C)
    (above : ∀ z q, top.val < z.val → x z q = .empty) : SpatialMake x := by
  let labeledGrid : Shape c := fun z q => profileCell (x z q)
  have role (z : Fin c.H) (q : Fin c.n) : (labeledGrid z q).role = x z q := by
    change (profileCell (x z q)).role = x z q
    cases x z q <;> rfl
  have made := tight_constructible labeledGrid ⟨top, fun z q =>
    ⟨fun h => (role z q).symm ▸ packed z q h, fun h => by simp [labeledGrid, above z q h, profileCell]⟩⟩
  have eq : erase labeledGrid = x := funext fun z => funext fun q => role z q
  exact eq ▸ make_erase labeledGrid made

private theorem strip_make_rotate {c : Config} {x : Skeleton c} (made : SpatialMake x) (turns : Nat) :
    SpatialMake (rotate x turns) := by
  apply MakeWith.unary (.rotate turns) made
  obtain ⟨z,q,live⟩ := made_nonempty made
  refine ⟨z,turnCol q turns,?_⟩
  change x z (unturnCol (turnCol q turns) turns) ≠ .empty
  rwa [unturn_turn]

/-- The projection onto one side before gravity or crystal deletion. -/
def stripMask {c : Config} (x : Skeleton c) (side : Side) : Skeleton c :=
  fun z q => if side.keeps q then x z q else .empty

/-- A stable projection is unchanged by a cut when every crystal is retained. -/
theorem strip_cut_eq_stable_mask {c : Config} (x : Skeleton c) (side : Side)
    (crystals : ∀ z q, x z q = .C → side.keeps q = true)
    (stable : Stable (stripMask x side)) : cut spatial x side = stripMask x side := by
  let raw := Grid.raw .empty x
  let kept : Raw c.n Role := fun p => if side.keeps p.q then raw p else .empty
  have mask : Grid.raw .empty (stripMask x side) = kept := by
    funext p
    by_cases h : p.z < c.H <;> cases tag : side.keeps p.q <;> simp [Grid.raw, stripMask, kept, raw, h, tag]
  have noDelete : removeBroken kept (fusionGroups raw c.H) = kept := by
    funext p
    unfold removeBroken
    split
    · rename_i deletes
      obtain ⟨g,hg,_⟩ := List.any_eq_true.mp deletes
      obtain ⟨present,hasOutside⟩ := List.mem_filter.mp hg
      obtain ⟨a,ha,empty⟩ := List.any_eq_true.mp hasOutside
      have crystal := fusionGroups_sites_crystal raw c.H present ha
      have fits : a.z < c.H := by
        by_cases h : a.z < c.H
        · exact h
        · simp [raw, Grid.raw, h] at crystal
      have read : x ⟨a.z,fits⟩ a.q = .C := by simpa [raw,Grid.raw,fits] using crystal
      simp [kept, crystals _ _ read, crystal] at empty
    · rfl
  change collapse c .empty id kept c.H (fusionGroups raw c.H) = _
  rw [collapse_spatial_prepared, noDelete, ← mask]
  exact stable

private theorem strip_confined_cut {c : Config} (side : Side) {x : Skeleton c} (stable : Stable x)
    (confined : ∀ z q, side.keeps q = false → x z q = .empty) : cut spatial x side = x := by
  have equal : stripMask x side = x := by
    funext z q
    cases h : side.keeps q <;> simp [stripMask, h, confined]
  rw [strip_cut_eq_stable_mask x side ?_ (equal.symm ▸ stable), equal]
  intro z q crystal
  cases h : side.keeps q
  · exact Role.noConfusion (crystal.symm.trans (confined z q h))
  · rfl

/-- A rotated window with a stable projection and no lost crystals can be manufactured by cutting. -/
theorem strip_make_stable_window {c : Config} (x : Skeleton c) (start : Nat) (made : SpatialMake x)
    (crystals : ∀ z q, rotate x (c.n - start % c.n) z q = .C → Side.front.keeps q = true)
    (stable : Stable (stripMask (rotate x (c.n - start % c.n)) .front))
    (live : NonemptyGrid spatial (stripMask (rotate x (c.n - start % c.n)) .front)) :
    SpatialMake (rotate (stripMask (rotate x (c.n - start % c.n)) .front) start) := by
  let aligned := rotate x (c.n - start % c.n)
  have exactCut : cut spatial aligned .front = stripMask aligned .front :=
    strip_cut_eq_stable_mask aligned .front crystals stable
  have nonempty : NonemptyGrid spatial (cut spatial aligned .front) := exactCut.symm ▸ live
  have cutMade : SpatialMake (cut spatial aligned .front) :=
    .unary (.cut .front) (strip_make_rotate made _) nonempty
  exact strip_make_rotate (exactCut ▸ cutMade) start

/-- Two stable manufactured grids confined to complementary halves can be exchanged without gravity changing them. -/
theorem strip_make_merge_stable {c : Config} (left right : Skeleton c)
    (madeLeft : SpatialMake left) (madeRight : SpatialMake right)
    (stableLeft : Stable left) (stableRight : Stable right)
    (inLeft : ∀ z q, Side.front.keeps q = false → left z q = .empty)
    (inRight : ∀ z q, Side.back.keeps q = false → right z q = .empty) :
    SpatialMake (mergeHalves left right) := by
  have eq : swap spatial left right .front = mergeHalves left right := by
    change mergeHalves (cut spatial left .front) (cut spatial right .back) = _
    rw [strip_confined_cut .front stableLeft inLeft, strip_confined_cut .back stableRight inRight]
  have live : NonemptyGrid spatial (mergeHalves left right) := by
    obtain ⟨z,q,hasCell⟩ := made_nonempty madeLeft
    have keeps : Side.front.keeps q = true := by
      cases tag : Side.front.keeps q
      · exact (hasCell (inLeft z q tag)).elim
      · rfl
    exact ⟨z,q,by simpa [mergeHalves, keeps] using hasCell⟩
  rw [← eq] at live ⊢
  exact .binary (.swap .front) madeLeft madeRight live

private theorem strip_bands_grounded (k : Nat) (x : Skeleton (stripConfig k))
    (confined : ∀ z q, k+2 ≤ q.val → x z q = .empty)
    (leftFoot : x 0 0 ≠ .empty) (leftLow : x 1 0 = .N ∨ x 1 0 = .C)
    (leftStop : x 3 0 ≠ .empty → x 2 0 ≠ .empty)
    (innerLow : ∀ i, x 1 (stripInner k i) = .N)
    (rightPacked : ∀ z : Fin 4, z.val < 3 → x z (stripRight k) ≠ .empty)
    (tops : (∀ i, x 3 (stripInner k i) = .empty) ∨
      ((∀ i, x 3 (stripInner k i) = .N ∨ x 3 (stripInner k i) = .C) ∧
        (x 3 (stripRight k) = .N ∨ x 3 (stripRight k) = .C))) : G x := by
  let raw := Grid.raw .empty x
  let path (level : Nat) (q : Fin (stripConfig k).n) : Prop :=
    Reaches (occupied raw 4) (supportWalk raw) (·.z == 0) ⟨level,q⟩
  have reads (z : Fin 4) (q : Fin (stripConfig k).n) : raw ⟨z.val,q⟩ = x z q := by
    simp [raw,Grid.raw,z.isLt]
  have read0 (q) : raw ⟨0,q⟩ = x 0 q := reads 0 q
  have read1 (q) : raw ⟨1,q⟩ = x 1 q := reads 1 q
  have read2 (q) : raw ⟨2,q⟩ = x 2 q := reads 2 q
  have read3 (q) : raw ⟨3,q⟩ = x 3 q := reads 3 q
  have collect (z : Nat) (q : Fin (stripConfig k).n) (fit : z < 4) (live : raw ⟨z,q⟩ ≠ .empty) :
      (⟨z,q⟩ : Site (stripConfig k).n) ∈ occupied raw 4 := (occupied_iff _ _ _).mpr ⟨fit,live⟩
  have down (z : Nat) (q : Fin (stripConfig k).n) (fit : z+1 < 4) (live : raw ⟨z+1,q⟩ ≠ .empty)
      (below : path z q) : path (z+1) q :=
    .step (collect _ _ fit live) (by simp [supportWalk,lowerStep]) below
  have along (z : Nat) (q r : Fin (stripConfig k).n) (fit : z < 4)
      (a : raw ⟨z,q⟩ = .N ∨ raw ⟨z,q⟩ = .C) (b : raw ⟨z,r⟩ = .N ∨ raw ⟨z,r⟩ = .C)
      (edge : ringAdjacent q r = true) (near : path z r) : path z q := by
    have live : raw ⟨z,q⟩ ≠ .empty := by rcases a with h | h <;> simp [h]
    apply Reaches.step (collect _ _ fit live) _ near
    rcases a with h | h <;> rcases b with g | g <;> simp [supportWalk,connected,h,g,edge]
  have innerIndex (q : Fin (stripConfig k).n) (lo : 0 < q.val) (hi : q.val < k+1) :
      ∃ i : Fin k, q = stripInner k i := by
    refine ⟨⟨q.val-1,by omega⟩,Fin.ext ?_⟩
    change q.val = q.val-1+1; omega
  have leftContact : raw ⟨1,0⟩ = .N ∨ raw ⟨1,0⟩ = .C := by
    rwa [read1]
  have rightFloor (z : Nat) (fit : z < 3) : path z (stripRight k) := by
    induction z with
    | zero => exact .seed (collect _ _ (by decide) (by rw [read0]; exact rightPacked 0 (by decide))) rfl
    | succ z ih =>
      apply down z _ (by omega) _ (ih (by omega))
      simpa only [reads (⟨z+1,by omega⟩ : Fin 4)] using rightPacked ⟨z+1,by omega⟩ fit
  have innerContact (q : Fin (stripConfig k).n) (lo : 0 < q.val) (hi : q.val < k+1) : raw ⟨1,q⟩ = .N := by
    obtain ⟨i,rfl⟩ := innerIndex q lo hi
    rw [read1]; exact innerLow i
  have lowPath (q : Fin (stripConfig k).n) (hi : q.val < k+1) : path 1 q := by
    induction h : q.val generalizing q with
    | zero =>
      have eq : q = 0 := Fin.ext h
      subst q
      apply down 0 _ (by decide) _ (.seed (collect _ _ (by decide) (by rw [read0]; exact leftFoot)) rfl)
      rcases leftContact with h | h <;> simp [h]
    | succ i ih =>
      let prev : Fin (stripConfig k).n := ⟨i,by change i < 2*(k+2); omega⟩
      have inside : prev.val < k+1 := by change i < k+1; omega
      have edge : ringAdjacent q prev = true := by
        apply Bool.or_eq_true_iff.mpr
        right
        apply beq_iff_eq.mpr
        change (i+1) % (2*(k+2)) = q.val
        rw [Nat.mod_eq_of_lt (by omega),h]
      apply along 1 q prev (by decide) (Or.inl (innerContact q (by omega) hi)) _ edge (ih prev inside rfl)
      by_cases zero : i = 0
      · rw [show prev = 0 from Fin.ext zero]; exact leftContact
      · exact Or.inl (innerContact prev (Nat.pos_of_ne_zero zero) inside)
  have highPath (band : ∀ i, x 3 (stripInner k i) = .N ∨ x 3 (stripInner k i) = .C)
      (right : x 3 (stripRight k) = .N ∨ x 3 (stripRight k) = .C)
      (q : Fin (stripConfig k).n) (lo : 0 < q.val) (hi : q.val ≤ k+1) : path 3 q := by
    have highContact (r : Fin (stripConfig k).n) (rLo : 0 < r.val) (rHi : r.val ≤ k+1) :
        raw ⟨3,r⟩ = .N ∨ raw ⟨3,r⟩ = .C := by
      rw [read3]
      by_cases endpoint : r.val = k+1
      · rw [show r = stripRight k from Fin.ext endpoint]; exact right
      · obtain ⟨i,rfl⟩ := innerIndex r rLo (by omega)
        exact band i
    induction gap : k+1-q.val generalizing q with
    | zero =>
      have eq : q = stripRight k := Fin.ext (by change q.val = k+1; omega)
      subst q
      apply down 2 _ (by decide) _ (rightFloor 2 (by decide))
      rcases highContact (stripRight k) lo hi with h | h <;> simp [h]
    | succ i ih =>
      let next : Fin (stripConfig k).n := ⟨q.val+1,by change q.val+1 < 2*(k+2); omega⟩
      have nLo : 0 < next.val := by change 0 < q.val+1; omega
      have nHi : next.val ≤ k+1 := by change q.val+1 ≤ k+1; omega
      have edge : ringAdjacent q next = true := by
        apply Bool.or_eq_true_iff.mpr
        left
        apply beq_iff_eq.mpr
        change (q.val+1) % (2*(k+2)) = q.val+1
        exact Nat.mod_eq_of_lt (by omega)
      exact along 3 q next (by decide) (highContact q lo hi) (highContact next nLo nHi) edge
        (ih next nLo nHi (by change k+1-(q.val+1)=i; omega))
  apply grounded_of_walks x
  rintro ⟨z,q⟩ pLive
  obtain ⟨fit,live⟩ := (occupied_iff raw 4 _).mp pLive
  change z < 4 at fit
  change path z q
  by_cases beyond : k+2 ≤ q.val
  · exact (live ((reads ⟨z,fit⟩ q).trans (confined ⟨z,fit⟩ q beyond))).elim
  have rows : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by omega
  rcases rows with rfl | rfl | rfl | rfl
  · exact .seed pLive rfl
  · by_cases endpoint : q.val = k+1
    · rw [show q = stripRight k from Fin.ext endpoint]; exact rightFloor 1 (by decide)
    · exact lowPath q (by omega)
  · by_cases endpoint : q.val = k+1
    · rw [show q = stripRight k from Fin.ext endpoint]; exact rightFloor 2 (by decide)
    · exact down 1 q (by decide) live (lowPath q (by omega))
  · by_cases left : q = 0
    · subst q
      apply down 2 _ (by decide) live
      apply down 1 _ (by decide) _ (lowPath 0 (by simp))
      change raw ⟨2,0⟩ ≠ .empty
      rw [read2]
      apply leftStop
      rw [read3] at live
      exact live
    by_cases endpoint : q.val = k+1
    · have eq : q = stripRight k := Fin.ext endpoint
      subst q
      exact down 2 _ (by decide) live (rightFloor 2 (by decide))
    have positive : 0 < q.val := by
      apply Nat.pos_of_ne_zero
      intro zero; exact left (Fin.ext zero)
    rcases tops with off | ⟨allHigh,right⟩
    · obtain ⟨i,rfl⟩ := innerIndex q positive (by omega)
      exact (live ((reads (3 : Fin 4) _).trans (off i))).elim
    · exact highPath allHigh right q positive (by omega)

/-- The two horizontal bands of a strip always have support paths to ground. -/
theorem stripHalf_grounded (k : Nat) (x : Skeleton (stripConfig k)) (half : StripHalf k x) : G x := by
  refine strip_bands_grounded k x half.confined half.leftGround half.leftLow ?_ half.innerLow
    (fun z _ => half.rightFull z) (Or.inr ⟨half.innerTop,half.rightTop⟩)
  intro live
  rcases half.leftTop with empty | pin
  · exact (live empty).elim
  · have supported := (admissible_iff_column_rules x).mp half.admissible |>.1
    have below := (supportedPins_iff (Grid.raw .empty x) 4).mp supported 2 (by decide) 0
      (by simpa [Grid.raw] using pin) (by decide)
    simpa [Grid.raw] using below

/-- The ordinary top band is an appendable feed from the grounded three-row prefix. -/
theorem strip_ordinary_top_stackAppend (k : Nat) (x : Skeleton (stripConfig k)) (half : StripHalf k x)
    (inner : ∀ i, x 3 (stripInner k i) = .N) (right : x 3 (stripRight k) = .N) :
    StackAppend (prefixGrid x (fun _ => 3)) x := by
  let d := prefixGrid x (fun _ => 3)
  have dGround : G d := by
    apply strip_bands_grounded k d
    · intro z q beyond; simp [d,prefixGrid,half.confined z q beyond]
    · exact half.leftGround
    · exact half.leftLow
    · intro present; exact (present rfl).elim
    · exact half.innerLow
    · intro z fit; simpa [d,prefixGrid,fit] using half.rightFull z
    · exact Or.inl (fun _ => rfl)
  have retained (z : Fin 4) (q : Fin (stripConfig k).n) (crystal : x z q = .C) : z.val < 3 := by
    by_cases fit : z.val < 3
    · exact fit
    have zTop : z = 3 := Fin.ext (by have h := z.isLt; omega)
    subst z
    by_cases beyond : k+2 ≤ q.val
    · exact Role.noConfusion ((half.confined 3 q beyond).symm.trans crystal)
    by_cases left : q.val = 0
    · have eq : q = 0 := Fin.ext left
      subst q
      rcases half.leftTop with empty | pin
      · exact Role.noConfusion (empty.symm.trans crystal)
      · exact Role.noConfusion (pin.symm.trans crystal)
    by_cases edge : q.val = k+1
    · have eq : q = stripRight k := Fin.ext edge
      subst q
      exact Role.noConfusion (right.symm.trans crystal)
    let i : Fin k := ⟨q.val-1,by omega⟩
    have eq : q = stripInner k i := Fin.ext (by change q.val = q.val-1+1; omega)
    exact Role.noConfusion ((eq ▸ crystal).symm.trans (inner i))
  have controls := grounded_controllable x (stripHalf_grounded k x half)
  exact (stackAppend_iff_appendable d x (grounded_controllable d dGround)).mpr
    (appendableDelta_above_crystals x controls 3 (by change 3 ≤ 4; decide) retained)

/-- Once the prefix is manufactured, the ordinary top branch needs only ordinary feeds. -/
theorem strip_make_of_ordinary_top_prefix (k : Nat) (x : Skeleton (stripConfig k))
    (half : StripHalf k x) (inner : ∀ i, x 3 (stripInner k i) = .N) (right : x 3 (stripRight k) = .N)
    (prefixMade : SpatialMake (prefixGrid x (fun _ => 3))) : SpatialMake x :=
  stackAppend_preserves_spatialMake prefixMade (strip_ordinary_top_stackAppend k x half inner right)

/-- Replace only the omitted end of the obstruction. -/
def stripEndRepair (k : Nat) (repairLeft : Bool) : Skeleton (stripConfig k) := fun z q =>
  if repairLeft then
    if q = 0 then (if z.val < 2 then .N else .empty) else badStrip k z q
  else
    if q = stripRight k then (if z.val < 3 then .N else .C) else badStrip k z q

/-- Either repaired strip is a grounded standard half, with all columns except the chosen end unchanged. -/
theorem stripEndRepair_geometry (k : Nat) (positive : 0 < k) (repairLeft : Bool) :
    let x := stripEndRepair k repairLeft
    NonemptyGrid spatial x ∧ (∀ z q, k+2 ≤ q.val → x z q = .empty) ∧ G x ∧
      ∀ z q, q ≠ (if repairLeft then 0 else stripRight k) → x z q = badStrip k z q := by
  let x := stripEndRepair k repairLeft
  have half := badStrip_is_stripHalf k positive
  have rightApart : stripRight k ≠ 0 := by
    intro same; have value := congrArg Fin.val same; change k+1 = 0 at value; omega
  have same (z : Fin 4) (q : Fin (stripConfig k).n)
      (other : q ≠ (if repairLeft then 0 else stripRight k)) : x z q = badStrip k z q := by
    cases repairLeft <;> simp_all [x,stripEndRepair]
  have innerSame (z : Fin 4) (i : Fin k) : x z (stripInner k i) = badStrip k z (stripInner k i) := by
    apply same
    have small := i.isLt
    split <;> intro eq
    · have bad := congrArg Fin.val eq; change i.val+1 = 0 at bad; omega
    · have bad := congrArg Fin.val eq; change i.val+1 = k+1 at bad; omega
  have xEmpty (z : Fin 4) (q : Fin (stripConfig k).n) (beyond : k+2 ≤ q.val) : x z q = .empty := by
    rw [same z q ?_]
    · exact half.confined z q beyond
    · split <;> intro eq
      · have bad := congrArg Fin.val eq; change q.val = 0 at bad; omega
      · have bad := congrArg Fin.val eq; change q.val = k+1 at bad; omega
  have leftGround : x 0 0 ≠ .empty := by
    cases repairLeft
    · simpa [x,stripEndRepair,Ne.symm rightApart] using half.leftGround
    · exact Role.noConfusion
  refine ⟨⟨0,0,leftGround⟩,xEmpty,?_,same⟩
  apply strip_bands_grounded k x xEmpty leftGround
  · cases repairLeft
    · simpa [x,stripEndRepair,Ne.symm rightApart] using half.leftLow
    · exact Or.inl rfl
  · intro here
    have blank : x 3 0 = .empty := by
      cases repairLeft
      · have zero : badStrip k 3 0 = .empty := rfl
        simpa [x,stripEndRepair,Ne.symm rightApart] using zero
      · rfl
    exact (here blank).elim
  · intro i; rw [innerSame]; exact half.innerLow i
  · intro z below
    cases repairLeft
    · have value : x z (stripRight k) = .N := by simp [x,stripEndRepair,below]
      rw [value]; exact Role.noConfusion
    · simpa [x,stripEndRepair,rightApart] using half.rightFull z
  · apply Or.inr
    refine ⟨fun i => (innerSame 3 i).symm ▸ half.innerTop i,?_⟩
    cases repairLeft
    · exact Or.inr (by simp [x,stripEndRepair]; change 3 ≤ 3; exact Nat.le_refl _)
    · simpa [x,stripEndRepair,rightApart] using half.rightTop

/-- The repair at the omitted end preserves every cell of the requested interval. -/
theorem stripEndRepair_preserves_interval (k lo hi : Nat) (positive : 0 < k)
    (proper : 0 < lo ∨ hi < k+1) :
    ∃ repairLeft : Bool, ∀ z (q : Fin (stripConfig k).n), lo ≤ q.val → q.val ≤ hi →
      stripEndRepair k repairLeft z q = badStrip k z q := by
  rcases proper with noLeft | noRight
  · refine ⟨true,fun z q lower _ => ?_⟩
    apply (stripEndRepair_geometry k positive true).2.2.2 z q
    intro eq; have value := congrArg Fin.val eq; change q.val = 0 at value; omega
  · refine ⟨false,fun z q _ upper => ?_⟩
    apply (stripEndRepair_geometry k positive false).2.2.2 z q
    intro eq; have value := congrArg Fin.val eq; change q.val = k+1 at value; omega

private def stripRowsOfCodes (rows : List (List Nat)) : Skeleton eightFour := fun z q =>
  match ((rows[z.val]?.getD [])[q.val]?).getD 0 with
  | 1 => .N
  | 2 => .C
  | 3 => .P
  | _ => .empty

local macro "stripRows" "[" rows:str,* "]" : term => do
  let codes := rows.getElems.toList.map fun row => row.getString.toList.map fun ch =>
    if ch = 'N' then 1 else if ch = 'C' then 2 else if ch = 'P' then 3 else 0
  `(stripRowsOfCodes $(Lean.quote codes))

local instance (x : Skeleton eightFour) : Decidable (NonemptyGrid spatial x) :=
  decidable_of_iff ((List.finRange 4).any (fun z => (List.finRange 8).any (fun q => x z q != .empty)) = true) (by
    change _ ↔ ∃ z q, x z q ≠ .empty
    simp [List.any_eq_true])

private theorem strip_make_free8 (x : Skeleton eightFour) (free : ∀ z q, x z q ≠ .C)
    (stable : sameGrid (spatialF x) x = true) (live : NonemptyGrid spatial x) : SpatialMake x :=
  (crystal_free_spatialMake_iff x free).mpr ⟨(sameGrid_iff _ _).mp stable,live⟩

private theorem strip_unary8 (op : Unary) {x y : Skeleton eightFour} (made : SpatialMake x)
    (reads : sameGrid (op.apply spatial x) y = true) (live : NonemptyGrid spatial y) : SpatialMake y := by
  rw [← (sameGrid_iff _ _).mp reads] at live ⊢
  exact .unary op made live

private theorem strip_binary8 (op : Binary) {x y output : Skeleton eightFour}
    (left : SpatialMake x) (right : SpatialMake y) (reads : sameGrid (op.apply spatial x y) output = true)
    (live : NonemptyGrid spatial output) : SpatialMake output := by
  rw [← (sameGrid_iff _ _).mp reads] at live ⊢
  exact .binary op left right live

/-- From left to right the four columns are `NNN.`, `.N.N`, `.N.C` and `PPNC`. -/
def mixedTopStrip : Skeleton (stripConfig 2) := stripRows ["N..P", "NNNP", "N..N", ".NCC"]

/-- The first inner top cell can be ordinary even when a later inner top cell is crystal. -/
theorem mixedTopStrip_make : SpatialMake mixedTopStrip := by
  -- Prepare the packed top helper and isolate it with a neighboring ordinary column.
  have packed : SpatialMake (stripRows ["NNNNNNNN", "NNNNNNNN", "NNNNNNNN", "NNNCNNNN"]) :=
    strip_make_rectangular _ 3 (by decide) (by decide)
  have helperHalf : SpatialMake (stripRows ["NNNN....", "NNNN....", "NNNN....", "NNNC...."]) :=
    strip_unary8 (.cut .front) packed (by decide +kernel) (by decide)
  have alignedHelper : SpatialMake (stripRows ["NN....NN", "NN....NN", "NN....NN", "NC....NN"]) :=
    strip_unary8 (.rotate 6) helperHalf (by decide) (by decide)
  have helperPair : SpatialMake (stripRows ["NN......", "NN......", "NN......", "NC......"]) :=
    strip_unary8 (.cut .front) alignedHelper (by decide +kernel) (by decide)
  have helper : SpatialMake (stripRows ["..NN....", "..NN....", "..NN....", "..NC...."]) :=
    strip_unary8 (.rotate 2) helperPair (by decide) (by decide)

  -- Use an outer trigger to turn a packed `CCNC` column into `.N.C`.
  have packedColumn : SpatialMake (stripRows ["NNNCNNNN", "NNNCNNNN", "NNNNNNNN", "NNNCNNNN"]) :=
    strip_make_rectangular _ 3 (by decide) (by decide)
  have columnHalf : SpatialMake (stripRows ["NNNC....", "NNNC....", "NNNN....", "NNNC...."]) :=
    strip_unary8 (.cut .front) packedColumn (by decide +kernel) (by decide)
  have columnAligned : SpatialMake (stripRows ["C....NNN", "C....NNN", "N....NNN", "C....NNN"]) :=
    strip_unary8 (.rotate 5) columnHalf (by decide) (by decide)
  have column : SpatialMake (stripRows ["C.......", "C.......", "N.......", "C......."]) :=
    strip_unary8 (.cut .front) columnAligned (by decide +kernel) (by decide)
  have pinPillar : SpatialMake (stripRows [".......N", ".......N", ".......P", ".......N"]) :=
    strip_make_free8 _ (by decide) (by decide +kernel) (by decide)
  have withPinPillar : SpatialMake (stripRows ["C......N", "C......N", "N......P", "C......N"]) :=
    strip_binary8 (.swap .front) column pinPillar (by decide +kernel) (by decide)
  have pairAligned : SpatialMake (stripRows ["..NC....", "..NC....", "..PN....", "..NC...."]) :=
    strip_unary8 (.rotate 3) withPinPillar (by decide) (by decide)
  have packedTrigger : SpatialMake (stripRows ["NNNNNNNN", "NNCCNNNN"]) :=
    strip_make_rectangular _ 1 (by decide) (by decide)
  have triggerHalf : SpatialMake (stripRows ["NNNN....", "NNCC...."]) :=
    strip_unary8 (.cut .front) packedTrigger (by decide +kernel) (by decide)
  have alignedTrigger : SpatialMake (stripRows ["NN....NN", "CC....NN"]) :=
    strip_unary8 (.rotate 6) triggerHalf (by decide) (by decide)
  have triggerPair : SpatialMake (stripRows ["NN......", "CC......"]) :=
    strip_unary8 (.cut .front) alignedTrigger (by decide +kernel) (by decide)
  have triggerLow : SpatialMake (stripRows [".NN.....", ".CC....."]) :=
    strip_unary8 (.rotate 1) triggerPair (by decide) (by decide)
  have feed : SpatialMake (stripRows [".NN....."]) :=
    strip_make_free8 _ (by decide) (by decide +kernel) (by decide)
  have trigger3 : SpatialMake (stripRows [".NN.....", ".CC.....", ".NN....."]) :=
    strip_binary8 .stack triggerLow feed (by decide +kernel) (by decide)
  have trigger4 : SpatialMake (stripRows [".NN.....", ".CC.....", ".NN.....", ".NN....."]) :=
    strip_binary8 .stack trigger3 feed (by decide +kernel) (by decide)
  have trigger : SpatialMake (stripRows ["....NN..", "....CC..", "....NN..", "....NN.."]) :=
    strip_unary8 (.rotate 3) trigger4 (by decide) (by decide)
  have seeded : SpatialMake (stripRows ["..NCNN..", "..NCCC..", "..PNNN..", "..NCNN.."]) :=
    strip_binary8 (.swap .front) pairAligned trigger (by decide +kernel) (by decide)
  have releaseAligned : SpatialMake (stripRows [".NCNN...", ".NCCC...", ".PNNN...", ".NCNN..."]) :=
    strip_unary8 (.rotate 7) seeded (by decide) (by decide)
  have released : SpatialMake (stripRows [".N.N....", ".NNN....", ".P......", ".NCN...."]) :=
    strip_unary8 (.cut .front) releaseAligned (by decide +kernel) (by decide)
  have residueAligned : SpatialMake (stripRows ["..N.N...", "..NNN...", "..P.....", "..NCN..."]) :=
    strip_unary8 (.rotate 1) released (by decide) (by decide)
  have supportedCrystal : SpatialMake (stripRows ["..N.....", "..NN....", "..P.....", "..NC...."]) :=
    strip_unary8 (.cut .front) residueAligned (by decide +kernel) (by decide)

  -- Transfer the support from the right ordinary columns to the packed left helper.
  have ordinaryHalf : SpatialMake (stripRows ["....NNNN", "....NNNN", "....NNNN", "....NNNN"]) :=
    strip_make_free8 _ (by decide) (by decide +kernel) (by decide)
  have propped : SpatialMake (stripRows ["..N.NNNN", "..NNNNNN", "..P.NNNN", "..NCNNNN"]) :=
    strip_binary8 (.swap .front) supportedCrystal ordinaryHalf (by decide +kernel) (by decide)
  have proppedAligned : SpatialMake (stripRows [".NNNN..N", "NNNNN..N", ".NNNN..P", "CNNNN..N"]) :=
    strip_unary8 (.rotate 5) propped (by decide) (by decide)
  have crystalHalf : SpatialMake (stripRows [".NNN....", "NNNN....", ".NNN....", "CNNN...."]) :=
    strip_unary8 (.cut .front) proppedAligned (by decide +kernel) (by decide)
  have crystalBack : SpatialMake (stripRows [".....NNN", "....NNNN", ".....NNN", "....CNNN"]) :=
    strip_unary8 (.rotate 4) crystalHalf (by decide) (by decide)
  have ordinaryBand : SpatialMake (stripRows ["..N.....", "..NN....", "..N.....", "..NN...."]) :=
    strip_make_free8 _ (by decide) (by decide +kernel) (by decide)
  have withBand : SpatialMake (stripRows ["..N..NNN", "..NNNNNN", "..N..NNN", "..NNCNNN"]) :=
    strip_binary8 (.swap .front) ordinaryBand crystalBack (by decide +kernel) (by decide)
  have bandAligned : SpatialMake (stripRows ["..NNN..N", "NNNNN..N", "..NNN..N", "NCNNN..N"]) :=
    strip_unary8 (.rotate 5) withBand (by decide) (by decide)
  have bands : SpatialMake (stripRows ["..NN....", "NNNN....", "..NN....", "NCNN...."]) :=
    strip_unary8 (.cut .front) bandAligned (by decide +kernel) (by decide)
  have bandsBack : SpatialMake (stripRows ["......NN", "....NNNN", "......NN", "....NCNN"]) :=
    strip_unary8 (.rotate 4) bands (by decide) (by decide)
  have extendBand : SpatialMake (stripRows ["..NN..NN", "..NNNNNN", "..NN..NN", "..NCNCNN"]) :=
    strip_binary8 (.swap .front) helper bandsBack (by decide +kernel) (by decide)
  have extendAligned : SpatialMake (stripRows ["N..NN..N", "NNNNN..N", "N..NN..N", "CNCNN..N"]) :=
    strip_unary8 (.rotate 5) extendBand (by decide) (by decide)
  have extended : SpatialMake (stripRows ["N..N....", "NNNN....", "N..N....", "CNCN...."]) :=
    strip_unary8 (.cut .front) extendAligned (by decide +kernel) (by decide)
  have extendedBack : SpatialMake (stripRows ["....N..N", "....NNNN", "....N..N", "....CNCN"]) :=
    strip_unary8 (.rotate 4) extended (by decide) (by decide)
  have bothHelpers : SpatialMake (stripRows ["..NNN..N", "..NNNNNN", "..NNN..N", "..NCCNCN"]) :=
    strip_binary8 (.swap .front) helper extendedBack (by decide +kernel) (by decide)
  have bothAligned : SpatialMake (stripRows ["NN..N..N", "NNNNN..N", "NN..N..N", "CCNCN..N"]) :=
    strip_unary8 (.rotate 5) bothHelpers (by decide) (by decide)
  have prepared : SpatialMake (stripRows ["NN......", "NNNN....", "NN......", "CCNC...."]) :=
    strip_unary8 (.cut .front) bothAligned (by decide +kernel) (by decide)

  -- Bring in the `PPNC` column, discard the temporary top crystal and keep both inner tops.
  have packedRight : SpatialMake (stripRows ["NNNNNNNN", "NNNCNNNN"]) :=
    strip_make_rectangular _ 1 (by decide) (by decide)
  have rightHalf : SpatialMake (stripRows ["NNNN....", "NNNC...."]) :=
    strip_unary8 (.cut .front) packedRight (by decide +kernel) (by decide)
  have rightAligned : SpatialMake (stripRows ["N....NNN", "C....NNN"]) :=
    strip_unary8 (.rotate 5) rightHalf (by decide) (by decide)
  have rightCore : SpatialMake (stripRows ["N.......", "C......."]) :=
    strip_unary8 (.cut .front) rightAligned (by decide +kernel) (by decide)
  have rightCoreBack : SpatialMake (stripRows ["....N...", "....C..."]) :=
    strip_unary8 (.rotate 4) rightCore (by decide) (by decide)
  have rightOne : SpatialMake (stripRows ["....P...", "....N...", "....C..."]) :=
    strip_unary8 .pin rightCoreBack (by decide +kernel) (by decide)
  have right : SpatialMake (stripRows ["....P...", "....P...", "....N...", "....C..."]) :=
    strip_unary8 .pin rightOne (by decide +kernel) (by decide)
  have assembled : SpatialMake (stripRows ["NN..P...", "NNNNP...", "NN..N...", "CCNCC..."]) :=
    strip_binary8 (.swap .front) prepared right (by decide +kernel) (by decide)
  have lastCut : SpatialMake (stripRows ["N..P...N", "NNNP...N", "N..N...N", "CNCC...C"]) :=
    strip_unary8 (.rotate 7) assembled (by decide) (by decide)
  exact strip_unary8 (.cut .front) lastCut (by decide +kernel) (by decide)

/-- This mixed top band needs the fourth branch; requiring every inner top to be `N` loses it. -/
theorem strip_mixed_top_counterexample : StripHalf 2 mixedTopStrip ∧ SpatialMake mixedTopStrip ∧
    StripTopHelper 2 mixedTopStrip ∧ ¬ StripBranches 2 mixedTopStrip ∧
    mixedTopStrip 3 (stripInner 2 1) = .C := by
  have half : StripHalf 2 mixedTopStrip := by
    refine ⟨by decide, ?_, (sameGrid_iff _ _).mp (by decide +kernel), by decide, by decide,
      Or.inl rfl, Or.inl rfl, by decide, by decide, by decide, by decide, rfl, Or.inr rfl⟩
    intro q
    exact (show ∀ q : Fin 8, admissible ((List.finRange 4).map (fun z => mixedTopStrip z q)) = true by decide) q
  refine ⟨half,mixedTopStrip_make,⟨rfl,Or.inl rfl⟩,?_,rfl⟩
  rintro (⟨i,live⟩ | ⟨allTop,_⟩ | ⟨_,_,right⟩)
  · exact live ((by decide : ∀ j : Fin 2, mixedTopStrip 2 (stripInner 2 j) = .empty) i)
  · exact Role.noConfusion (show Role.C = Role.N from allTop 1)
  · exact Role.noConfusion (show Role.N = Role.P from right)

end TMAM
