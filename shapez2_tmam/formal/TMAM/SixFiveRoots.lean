import TMAM.SixFiveCutStable
import TMAM.TailNormal
import TMAM.SixFourStripPeel

set_option backward.isDefEq.respectTransparency true

namespace TMAM

private theorem spine_rows65 (D : Skeleton sixFive) (same : SameSpineV3 D) :
    (∀ q, D 1 q = .empty) ∧ (∀ q, D 2 q ≠ .P ∧ D 3 q ≠ .P) := by
  have left (h : Skeleton sixFive) (shape : NonKSkeletonLeft65 h) :
      (∀ q, h 1 q = .empty) ∧ (∀ q, h 2 q ≠ .P ∧ h 3 q ≠ .P) := by
    obtain ⟨half,_,⟨_,s3,s2,s1,_⟩,⟨m3,m1,_,m2⟩,⟨r1,_,r3,r2,_⟩⟩ := shape
    have cols : ∀ q : Fin 6, q = 0 ∨ q = 1 ∨ q = 2 ∨ 3 ≤ q.val := by decide
    refine ⟨fun q => ?_,fun q => ?_⟩
    · rcases cols q with rfl | rfl | rfl | high
      · exact s1
      · exact m1
      · exact r1
      · exact half.2 _ _ high
    · rcases cols q with rfl | rfl | rfl | high
      · simp [s2,s3]
      · rcases m2 with h | h <;> simp [h,m3]
      · rcases r2 with h | h <;> rcases r3 with j | j <;> simp [h,j]
      · simp [half.2 _ _ high]
  have reflected (h : Skeleton sixFive) (shape : NonKSkeletonLeft65 (mirror65 h)) :
      (∀ q, h 1 q = .empty) ∧ (∀ q, h 2 q ≠ .P ∧ h 3 q ≠ .P) := by
    have spec := left _ shape
    have atMirror (z : Fin 5) (q : Fin 6) : mirror65 (mirror65 h) z q = h z q :=
      congrFun (congrFun (mirror65_twice h) z) q
    exact ⟨fun q => (atMirror 1 q) ▸ spec.1 (mirrorCol6 q),fun q =>
      ⟨fun pin => (spec.2 (mirrorCol6 q)).1 ((atMirror 2 q).trans pin),
        fun pin => (spec.2 (mirrorCol6 q)).2 ((atMirror 3 q).trans pin)⟩⟩
  obtain ⟨k,shapes⟩ := same
  let x := rotate D k.val
  let f := stripMask x .front
  let b := rotate (stripMask x .back) 3
  change (NonKSkeletonLeft65 f ∧ NonKSkeletonLeft65 b) ∨
    (NonKSkeletonLeft65 (mirror65 f) ∧ NonKSkeletonLeft65 (mirror65 b)) at shapes
  have pair : ((∀ q, f 1 q = .empty) ∧ (∀ q, f 2 q ≠ .P ∧ f 3 q ≠ .P)) ∧
      ((∀ q, b 1 q = .empty) ∧ (∀ q, b 2 q ≠ .P ∧ b 3 q ≠ .P)) :=
    shapes.elim (fun h => ⟨left f h.1,left b h.2⟩) (fun h => ⟨reflected f h.1,reflected b h.2⟩)
  obtain ⟨⟨f1,fh⟩,⟨b1,bh⟩⟩ := pair
  have test : ∀ q : Fin 6, Side.front.keeps q = false → Side.back.keeps q = true := by decide
  have front (z : Fin 5) (q : Fin 6) (keep : Side.front.keeps q = true) : f z q = x z q := by simp [f,stripMask,keep]
  have back (z : Fin 5) (q : Fin 6) (keep : Side.front.keeps q = false) :
      b z (turnCol (c := sixFive) q 3) = x z q := by
    change stripMask x .back z (unturnCol (turnCol q 3) 3) = x z q
    rw [unturn_turn]
    simp [stripMask,test q keep]
  have rows (q : Fin 6) : x 1 q = .empty ∧ x 2 q ≠ .P ∧ x 3 q ≠ .P := by
    cases keep : Side.front.keeps q
    · exact ⟨(back 1 q keep).symm.trans (b1 _),fun e => (bh _).1 ((back 2 q keep).trans e),
        fun e => (bh _).2 ((back 3 q keep).trans e)⟩
    · exact ⟨(front 1 q keep).symm.trans (f1 _),fun e => (fh _).1 ((front 2 q keep).trans e),
        fun e => (fh _).2 ((front 3 q keep).trans e)⟩
  have turned (z : Fin 5) (q : Fin 6) : x z (turnCol q k.val) = D z q := by
    change D z (unturnCol (turnCol q k.val) k.val) = _
    rw [unturn_turn]
  exact ⟨fun q => (turned 1 q).symm.trans (rows _).1,fun q =>
    ⟨fun h => (rows _).2.1 ((turned 2 q).trans h),fun h => (rows _).2.2 ((turned 3 q).trans h)⟩⟩

/-- A pin on a same-spine grid retains crystals only from its ground row. -/
theorem sameSpineV3_pin_ground_crystals {D : Skeleton sixFive} (same : SameSpineV3 D)
    (z : Fin 5) (q : Fin 6) (hit : pin spatial D z q = .C) : z = 1 ∧ D 0 q = .C := by
  let raw := pinInput spatial D
  let groups := adhesionGroups raw 5
  let fixed := stationaryGroups groups
  have spec := spine_rows65 D same
  have gap (q : Fin 6) : raw ⟨2,q⟩ = .empty := by
    change (if 1 < 4 && !(pinBroken sixFive (Grid.raw .empty D)).any (·.contains ⟨1,q⟩) then
      Grid.raw .empty D ⟨1,q⟩ else .empty) = _
    have empty : Grid.raw .empty D ⟨1,q⟩ = .empty := (dite_eq_left (by decide : 1 < 5)).trans (spec.1 q)
    rw [empty]; split <;> rfl
  have noPin (p : Site 6) (rows : p.z = 3 ∨ p.z = 4) : raw p ≠ .P := by
    rcases p with ⟨z,q⟩
    rcases rows with e | e
    · change z = 3 at e
      subst z
      change (if 2 < 4 && !(pinBroken sixFive (Grid.raw .empty D)).any (·.contains ⟨2,q⟩) then
        Grid.raw .empty D ⟨2,q⟩ else .empty) ≠ .P
      split
      · exact (spec.2 q).1
      · decide
    · change z = 4 at e
      subst z
      change (if 3 < 4 && !(pinBroken sixFive (Grid.raw .empty D)).any (·.contains ⟨3,q⟩) then
        Grid.raw .empty D ⟨3,q⟩ else .empty) ≠ .P
      split
      · exact (spec.2 q).2
      · decide
  let high := fixed.filter (fun g => g.any fun p => 2 < p.z)
  have region (g : Group 6) (hg : g ∈ high) (p : Site 6) (hp : p ∈ g) : 2 < p.z ∧ p.z < 5 := by
    obtain ⟨hf,h⟩ := List.mem_filter.mp hg
    obtain ⟨a,ha,gt⟩ := List.any_eq_true.mp h
    have member := stationaryGroups_subset groups hf
    obtain ⟨fit,live⟩ := (occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ member hp)
    have notLow : ¬ p.z < 2 := fun e => Nat.not_lt_of_ge (Nat.le_of_lt (of_decide_eq_true gt))
      ((adhesionGroup_gap raw 5 2 gap member hp ha).mp e)
    have notTwo : p.z ≠ 2 := by
      intro eq
      have same : p = ⟨2,p.q⟩ := by cases p; exact congrArg (fun z => Site.mk z _) eq
      exact live (same.symm ▸ gap p.q)
    exact ⟨by omega,fit⟩
  have none : high = [] := by
    by_cases h : high = []
    · exact h
    exfalso
    apply six_two_layer_no_needle_free_cycle raw 5 3 high h
    · exact fun g hg => stationaryGroups_subset groups (List.mem_filter.mp hg).1
    · intro g hg p hp
      obtain ⟨lo,hi⟩ := region g hg p hp
      exact ⟨by omega,noPin p (by omega)⟩
    · intro g hg
      rcases stationaryGroups_supported _ (List.mem_filter.mp hg).1 with gnd | ⟨h,hh,ne,sup⟩
      · obtain ⟨p,hp,zero⟩ := List.any_eq_true.mp gnd
        have z := beq_iff_eq.mp zero
        have low := (region g hg p hp).1
        omega
      · obtain ⟨p,hp,edge⟩ := List.any_eq_true.mp sup
        obtain ⟨a,ha,lower⟩ := List.any_eq_true.mp edge
        have diff := beq_iff_eq.mp (Bool.and_eq_true_iff.mp lower).2
        have lo := (region g hg p hp).1
        have ne2 : a.z ≠ 2 := by
          intro eq
          have live := ((occupied_iff _ _ _).mp (adhesionGroups_occupied raw 5 (stationaryGroups_subset _ hh) ha)).2
          have ae : a = ⟨2,a.q⟩ := by cases a; exact congrArg (fun z => Site.mk z _) eq
          exact live (ae.symm ▸ gap a.q)
        refine ⟨h,List.mem_filter.mpr ⟨hh,List.any_eq_true.mpr ⟨a,ha,decide_eq_true (by omega)⟩⟩,?_⟩
        exact Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr ne,sup⟩
  let dest : Site 6 := ⟨z.val,q⟩
  have live : dest ∈ occupied (Grid.raw .empty (pin spatial D)) 5 := (occupied_iff _ _ _).mpr
    ⟨z.isLt,by change (if h : z.val < 5 then pin spatial D ⟨z.val,h⟩ q else .empty) ≠ .empty; rw [dite_eq_left z.isLt]; simp [hit]⟩
  obtain ⟨src,pair⟩ := collapse_has_origin sixFive raw 5 live
  have out : Grid.raw .empty (pin spatial D) dest = .C := by
    change (if h : z.val < 5 then pin spatial D ⟨z.val,h⟩ q else .empty) = .C
    rw [dite_eq_left z.isLt]; exact hit
  have role := (collapse_read_origin sixFive raw 5 pair z.isLt).2.symm.trans out
  have eq := settlement_crystal_fixed raw 5 [] pair role
  subst src
  obtain ⟨g,hg,hp⟩ := settlement_crystal_group_fixed raw 5 pair role
  have low : dest.z ≤ 2 := by
    apply Nat.le_of_not_gt
    intro above
    have belongs : g ∈ high := List.mem_filter.mpr ⟨hg,List.any_eq_true.mpr ⟨dest,hp,decide_eq_true above⟩⟩
    rw [none] at belongs
    exact List.not_mem_nil belongs
  have notTwo : dest.z ≠ 2 := by
    intro two
    have equal : dest = ⟨2,q⟩ := Site.mk.injEq .. |>.mpr ⟨two,rfl⟩
    exact Role.noConfusion ((equal ▸ role).symm.trans (gap q))
  have origin := pin_crystal_origin_unbroken D dest z.isLt out
  have one : z.val = 1 := by change z.val ≤ 2 at low; change z.val ≠ 2 at notTwo; have := origin.1; change 0 < z.val at this; omega
  refine ⟨Fin.ext one,?_⟩
  have value := origin.2.1
  change Grid.raw .empty D ⟨z.val - 1,q⟩ = .C at value
  rw [one] at value
  exact value

/-- The stable starting operations of a tail, with arbitrary final orientation. -/
inductive SixFiveRoot : Skeleton sixFive → Prop where
  | base {x} : Base spatial x → SixFiveRoot x
  | crystallize {x} (made : SpatialMake x) (color : Color)
      (live : NonemptyGrid spatial (TMAM.crystallize spatial color x)) : SixFiveRoot (TMAM.crystallize spatial color x)
  | cut {x} (made : SpatialMake x) (side : Side) (live : NonemptyGrid spatial (cut spatial x side)) :
      SixFiveRoot (cut spatial x side)
  | swap {x y} (madeX : SpatialMake x) (madeY : SpatialMake y) (side : Side)
      (live : NonemptyGrid spatial (TMAM.swap spatial x y side)) (stable : Stable (TMAM.swap spatial x y side)) :
      SixFiveRoot (TMAM.swap spatial x y side)
  | rotate {x} : SixFiveRoot x → (turns : Nat) → SixFiveRoot (rotate x turns)

private theorem rotate_made65 {x : Skeleton sixFive} (made : SpatialMake x) (turns : Nat) :
    SpatialMake (rotate x turns) := by
  apply MakeWith.unary (.rotate turns) made
  obtain ⟨z,q,h⟩ := made_nonempty made
  exact ⟨z,turnCol q turns,by change spatial.role (x z (unturnCol (turnCol q turns) turns)) ≠ .empty; rwa [unturn_turn]⟩

private theorem cut_apply65 (x : Skeleton sixFive) (side : Side) :
    Unary.apply spatial (.cut side) x = cut spatial x side := rfl

/-- Each root comes with a manufacturing certificate and a stable output. -/
theorem SixFiveRoot.made_and_inv {r : Skeleton sixFive} (root : SixFiveRoot r) :
    SpatialMake r ∧ SixFiveStableInv r := by
  have built : SpatialMake r := by
    induction root with
    | base feed => exact .base feed
    | crystallize made color live => exact MakeWith.unary (.crystallize color) made live
    | @cut x made side live =>
      rw [← cut_apply65 x side] at live ⊢
      exact MakeWith.unary (.cut side) made live
    | swap a b side live _ => exact MakeWith.binary (.swap side) a b live
    | rotate _ turns ih => exact rotate_made65 ih turns
  have stable : Stable r := by
    clear built
    induction root with
    | @base x base =>
      exact grounded_stable x (crystal_free_make_grounded x (.base base)
        (by intro z q c; simpa [spatial,c] using base.2 z q))
    | @crystallize x _ color _ => exact grounded_stable _ (crystallize_grounded x color)
    | @cut x made side _ => exact sixFive_cut_stable x (spatialMake_implies_A x made) side
    | swap _ _ _ _ stable => exact stable
    | @rotate x _ turns ih => exact stable_rotate65 x turns ih
  refine ⟨built,?_⟩
  rcases sixFive_spatialMake_invariant built with inv | same
  · exact inv
  · exact (sameSpineV3_not_stable same stable).elim

theorem SixFiveRoot.stableInv {r : Skeleton sixFive} (root : SixFiveRoot r) : SixFiveStableInv r :=
  root.made_and_inv.2

private def floor65 (cells : Fin 6 → Role) : Skeleton sixFive :=
  fun z q => if z.val = 0 then cells q else .empty

private def atColumn65 (col : Fin 5 → Role) (focus : Fin 6) : Skeleton sixFive :=
  fun z q => if q = focus then col z else .empty

private theorem floor_stable65 (cells : Fin 6 → Role) : Stable (floor65 cells) :=
  grounded_stable _ (solid_columns_grounded _ (by
    intro z q above live
    exact (live (by simp [floor65,Nat.ne_of_gt above])).elim))

private theorem ground_crystal_single65 : SpatialMake (atColumn65 (floor65 (fun _ => .C) · 0) 0) := by
  let seed := floor65 (fun q => if q = 0 then .C else .N)
  have made : SpatialMake seed := strip_make_rectangular seed 0
    (by intro z q h; have eq : z = 0 := Fin.ext (by exact Nat.eq_zero_of_le_zero h); subst z; by_cases same : q = 0 <;> simp [seed,floor65,same])
    (by intro z q h; change 0 < z.val at h; simp [seed,floor65,Nat.ne_of_gt h])
  have cutFloor (cells : Fin 6 → Role) (turns : Nat) (made : SpatialMake (floor65 cells))
      (keep : ∀ q, cells q = .C → stripWindowKeeps (c := sixFive) turns q = true)
      (live : (if stripWindowKeeps (c := sixFive) turns 0 then cells 0 else .empty) ≠ .empty) :
      SpatialMake (floor65 (fun q => if stripWindowKeeps (c := sixFive) turns q then cells q else .empty)) := by
    have eq : stripWindowMask (floor65 cells) turns =
        floor65 (fun q => if stripWindowKeeps (c := sixFive) turns q then cells q else .empty) := by
      funext z q
      by_cases h : z.val = 0 <;> simp [stripWindowMask,floor65,h]
    rw [← eq]
    apply strip_make_window_mask _ _ made
    · intro z q h
      by_cases ground : z.val = 0
      · exact keep q (by simpa [floor65,ground] using h)
      · simp [floor65,ground] at h
    · rw [eq]; exact floor_stable65 _
    · rw [eq]; exact ⟨0,0,live⟩
  have first := cutFloor _ 0 made (by decide +kernel) (by decide)
  have last := cutFloor _ 4 first (by decide +kernel) (by decide)
  have cells : ∀ q : Fin 6,
      (if stripWindowKeeps (c := sixFive) 4 q then
        if stripWindowKeeps (c := sixFive) 0 q then (if q = 0 then Role.C else .N) else .empty
        else .empty) = if q = 0 then .C else .empty := by decide +kernel
  rw [show (fun q : Fin 6 => _) = _ from funext cells] at last
  have eq : floor65 (fun q => if q = 0 then .C else .empty) = atColumn65 (floor65 (fun _ => .C) · 0) 0 := by
    funext z q
    by_cases h : z.val = 0 <;> simp [atColumn65,floor65,h]
  exact eq ▸ last

private theorem ground_cell_single65 (q : Fin 6) (role : Role) (nonempty : role ≠ .empty) :
    SpatialMake (atColumn65 (fun z => if z.val = 0 then role else .empty) q) := by
  cases role with
  | empty => exact (nonempty rfl).elim
  | N =>
    apply MakeWith.base
    refine ⟨⟨0,q,by simp [spatial,atColumn65]⟩,?_⟩
    intro z p
    by_cases h : p = q <;> by_cases l : z.val = 0 <;> simp [spatial,atColumn65,h,l]
  | P =>
    have built := make_erase _ (groundPin_make sixFive q)
    have eq : erase (groundPins sixFive (fun r => r == q)) = atColumn65 (fun z => if z.val = 0 then .P else .empty) q := by
      funext z p
      by_cases h : p = q <;> by_cases l : z.val = 0 <;> simp [erase,groundPins,atColumn65,Cell.role,h,l]
    exact eq ▸ built
  | C =>
    have built := rotate_made65 ground_crystal_single65 q.val
    have eq : rotate (atColumn65 (floor65 (fun _ => .C) · 0) 0) q.val =
        atColumn65 (fun z => if z.val = 0 then .C else .empty) q := by
      funext z p
      have all : ∀ p q : Fin 6, unturnCol (c := sixFive) p q.val = 0 ↔ p = q := by decide +kernel
      change (if unturnCol (c := sixFive) p q.val = 0 then _ else _) = (if p = q then _ else _)
      simp [all p q,floor65]
    exact eq ▸ built

private def crystalCol65 (clock : Nat) (z : Fin 5) : Role :=
  if z.val < clock then .P else if z.val = clock then .C else .empty

private theorem crystalCol_solid65 (clock : Nat) (z : Fin 5) : crystalCol65 clock z ≠ .empty ↔ z.val ≤ clock := by
  by_cases lo : z.val < clock <;> by_cases eq : z.val = clock <;> simp [crystalCol65,lo,eq] <;> omega

private theorem column_solid65 (q : Fin 6) (col : Fin 5 → Role)
    (under : ∀ z : Fin 5, 0 < z.val → col z ≠ .empty → col ⟨z.val-1,by have := z.isLt; omega⟩ ≠ .empty) :
    G (atColumn65 col q) := by
  apply solid_columns_grounded
  intro z p above live
  by_cases same : p = q
  · simpa [atColumn65,same] using under z above (by simpa [atColumn65,same] using live)
  · exact (live (by simp [atColumn65,same])).elim

private theorem pin_crystal_col65 (q : Fin 6) (clock : Nat) (room : clock + 1 < 5) :
    pin spatial (atColumn65 (crystalCol65 clock) q) = atColumn65 (crystalCol65 (clock+1)) q := by
  let x := atColumn65 (crystalCol65 clock) q
  let y := atColumn65 (crystalCol65 (clock+1)) q
  have top : ∀ p, p.z = 4 → Grid.raw .empty x p ≠ .C := by
    intro p high
    have fit : p.z < 5 := by omega
    have above : clock < p.z := by omega
    simp [Grid.raw,fit,x,atColumn65,crystalCol65,Nat.not_lt_of_ge (Nat.le_of_lt above),Nat.ne_of_gt above]
  have clear : pinBroken sixFive (Grid.raw .empty x) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro g hg
    intro hit
    obtain ⟨p,hp,high⟩ := List.any_eq_true.mp hit
    exact top p (beq_iff_eq.mp high) (fusionGroups_sites_crystal _ _ hg hp)
  have input : pinInput spatial x = Grid.raw .empty y := by
    funext p
    rcases p with ⟨z,r⟩
    by_cases same : r = q
    · subst r
      cases z with
      | zero =>
        change (if Grid.raw .empty x ⟨0,q⟩ != .empty then Role.P else .empty) = Grid.raw .empty y ⟨0,q⟩
        have floor : x 0 q ≠ .empty := by simpa [x,atColumn65] using (crystalCol_solid65 clock 0).mpr (Nat.zero_le _)
        simp [Grid.raw, y, atColumn65, crystalCol65, floor]
      | succ z =>
        change (if z < 4 && !(pinBroken sixFive (Grid.raw .empty x)).any (·.contains ⟨z,q⟩)
          then Grid.raw .empty x ⟨z,q⟩ else .empty) = _
        rw [clear]
        by_cases fit : z < 4
        · have inX : z < 5 := by omega
          have inY : z+1 < 5 := by omega
          simp [fit,Grid.raw,inX,inY,x,y,atColumn65,crystalCol65,Nat.add_lt_add_iff_right,Nat.add_right_cancel_iff]
        · have out : ¬ z+1 < 5 := by omega
          simp [fit,Grid.raw,out]
    · cases z with
      | zero =>
        change (if Grid.raw .empty x ⟨0,r⟩ != .empty then Role.P else .empty) = _
        simp [Grid.raw,x,y,atColumn65,same]
      | succ z =>
        change (if z < 4 && !(pinBroken sixFive (Grid.raw .empty x)).any (·.contains ⟨z,r⟩)
          then Grid.raw .empty x ⟨z,r⟩ else .empty) = _
        by_cases fit : z < 4
        · have inX : z < 5 := by omega
          have inY : z+1 < 5 := by omega
          simp [clear,fit,Grid.raw,inX,inY,x,y,atColumn65,same]
        · have out : ¬ z+1 < 5 := by omega
          simp [clear,fit,Grid.raw,out]
  change collapse sixFive .empty id (pinInput spatial x) 5 = y
  rw [input]
  exact grounded_stable _ (column_solid65 q _ (by
    intro z above live
    apply (crystalCol_solid65 _ _).mpr
    have le := (crystalCol_solid65 _ _).mp live
    change z.val-1 ≤ clock+1
    omega))

private theorem crystal_column_made65 (q : Fin 6) (k : Nat) (fit : k < 5) :
    SpatialMake (atColumn65 (crystalCol65 k) q) := by
  induction k with
  | zero =>
    have eq : crystalCol65 0 = fun z => if z.val = 0 then Role.C else .empty := by
      funext z; simp only [crystalCol65,Nat.not_lt_zero,ite_false]
    rw [eq]
    exact ground_cell_single65 q .C (by decide)
  | succ k ih =>
    rw [← pin_crystal_col65 q k fit]
    apply MakeWith.unary .pin (ih (by omega))
    rw [show Unary.apply spatial .pin (atColumn65 (crystalCol65 k) q) = _ from pin_crystal_col65 q k fit]
    exact ⟨⟨k+1,fit⟩,q,by simp [atColumn65,crystalCol65,spatial]⟩

private theorem root_of_columns65 (x : Skeleton sixFive) (live : NonemptyGrid spatial x)
    (solid : ∀ (z : Fin 5) q, 0 < z.val → x z q ≠ .empty → x ⟨z.val-1,by change z.val - 1 < 5; have := z.isLt; omega⟩ q ≠ .empty)
    (single : ∀ q, (∃ z, x z q ≠ .empty) → SpatialMake (atColumn65 (fun z => x z q) q)) : SixFiveRoot x := by
  let window (lo len : Nat) : Skeleton sixFive := fun z q => if lo ≤ q.val ∧ q.val < lo+len then x z q else .empty
  have controls (lo len : Nat) : K (window lo len) := by
    apply grounded_controllable
    apply solid_columns_grounded
    intro z q above present
    by_cases keep : lo ≤ q.val ∧ q.val < lo+len
    · simpa [window,keep] using solid z q above (by simpa [window,keep] using present)
    · exact (present (by simp [window,keep])).elim
  have half (lo : Nat) (place : lo = 0 ∨ lo = 3) (len : Nat) (fits : len ≤ 3)
      (nonempty : NonemptyGrid spatial (window lo len)) : SpatialMake (window lo len) := by
    induction len with
    | zero =>
      obtain ⟨z,q,present⟩ := nonempty
      have off : ¬ (lo ≤ q.val ∧ q.val < lo+0) := by omega
      exact (present (show window lo 0 z q = .empty from ite_eq_right off)).elim
    | succ n ih =>
      have less : lo+n < 6 := by omega
      let q : Fin 6 := ⟨lo+n,less⟩
      have front (p : Fin 6) (hp : lo ≤ p.val ∧ p.val < lo+n) : stripWindowKeeps (c := sixFive) (lo+n+3) p = true := by
        change decide ((p.val + 6 - (lo+n+3) % 6) % 6 < 3) = true
        exact decide_eq_true (by omega)
      have back : stripWindowKeeps (c := sixFive) (lo+n+3) q = false := by
        change decide (((lo+n) + 6 - (lo+n+3) % 6) % 6 < 3) = false
        exact decide_eq_false (by omega)
      by_cases has : ∃ z, x z q ≠ .empty
      · have unit := single q has
        have unitStable := grounded_stable _ (column_solid65 q _ (fun z a h => solid z q a h))
        by_cases prefixLive : NonemptyGrid spatial (window lo n)
        · have combined := strip_make_merge_at (window lo n) (atColumn65 (fun z => x z q) q) (lo+n+3)
            (ih (by omega) prefixLive) unit (controllable_stable _ (controls lo n)) unitStable
            (fun z p miss => by
              have out : ¬ (lo ≤ p.val ∧ p.val < lo+n) := fun h => Bool.noConfusion ((front p h).symm.trans miss)
              simp [window,out])
            (fun z p hit => by
              have ne : p ≠ q := fun h => by subst p; rw [back] at hit; contradiction
              simp [atColumn65,ne])
          have eq : (fun z p => if stripWindowKeeps (c := sixFive) (lo+n+3) p then window lo n z p
            else atColumn65 (fun z => x z q) q z p) = window lo (n+1) := by
            funext z p
            by_cases old : lo ≤ p.val ∧ p.val < lo+n
            · have new : lo ≤ p.val ∧ p.val < lo+(n+1) := by omega
              simp [front p old,window,old,new]
            · by_cases same : p = q
              · subst p
                have new : lo ≤ q.val ∧ q.val < lo+(n+1) := by dsimp [q]; omega
                simp [back,atColumn65,window,new]
              · have neq : p.val ≠ lo+n := fun e => same (Fin.ext e)
                have new : ¬ (lo ≤ p.val ∧ p.val < lo+(n+1)) := by omega
                simp [window,atColumn65,old,new,same]
          exact eq ▸ combined
        · have eq : window lo (n+1) = atColumn65 (fun z => x z q) q := by
            funext z p
            by_cases same : p = q
            · subst p
              have new : lo ≤ q.val ∧ q.val < lo+(n+1) := by dsimp [q]; omega
              simp [atColumn65,window,new]
            · have neq : p.val ≠ lo+n := fun e => same (Fin.ext e)
              by_cases new : lo ≤ p.val ∧ p.val < lo+(n+1)
              · have old : lo ≤ p.val ∧ p.val < lo+n := by omega
                have empty : x z p = .empty := Classical.byContradiction fun h => prefixLive ⟨z,p,by simpa [window,old,spatial] using h⟩
                simp [window,atColumn65,new,same,empty]
              · simp [window,atColumn65,new,same]
          exact eq.symm ▸ unit
      · have eq : window lo (n+1) = window lo n := by
          funext z p
          by_cases old : lo ≤ p.val ∧ p.val < lo+n
          · have new : lo ≤ p.val ∧ p.val < lo+(n+1) := by omega
            simp [window,old,new]
          · by_cases new : lo ≤ p.val ∧ p.val < lo+(n+1)
            · have same : p = q := Fin.ext (by change p.val = lo+n; omega)
              subst p
              have empty : x z q = .empty := Classical.byContradiction fun h => has ⟨z,h⟩
              simp [window,new,empty]
            · simp [window,old,new]
        exact eq.symm ▸ ih (by omega) (eq ▸ nonempty)
  let a := window 0 3
  let b := window 3 3
  have mark : ∀ q : Fin 6, (Side.front.keeps q = true ↔ q.val < 3) ∧
      (Side.back.keeps q = true ↔ 3 ≤ q.val) := by decide +kernel
  have aSide (z : Fin 5) (q : Fin 6) (out : Side.front.keeps q = false) : a z q = .empty := by
    have notIn : ¬ q.val < 3 := fun h => Bool.noConfusion (((mark q).1.mpr h).symm.trans out)
    simp [a,window,notIn]
  have bSide (z : Fin 5) (q : Fin 6) (out : Side.back.keeps q = false) : b z q = .empty := by
    have notIn : ¬ 3 ≤ q.val := fun h => Bool.noConfusion (((mark q).2.mpr h).symm.trans out)
    simp [b,window,notIn]
  have merged : mergeHalves a b = x := by
    funext z q
    cases keep : Side.front.keeps q
    · have lo : 3 ≤ q.val := Nat.le_of_not_gt (fun h => Bool.noConfusion (((mark q).1.mpr h).symm.trans keep))
      simp [mergeHalves,keep,b,window,lo]
    · simp [mergeHalves,keep,a,window,(mark q).1.mp keep]
  by_cases left : NonemptyGrid spatial a
  · have ca := cut_idempotent_of_confined_K a .front (controls 0 3) aSide
    have ma := half 0 (.inl rfl) 3 (by decide) left
    by_cases right : NonemptyGrid spatial b
    · have cb := cut_idempotent_of_confined_K b .back (controls 3 3) bSide
      have mb := half 3 (.inr rfl) 3 (by decide) right
      have eq : swap spatial a b .front = x := by
        change mergeHalves (cut spatial a .front) (cut spatial b .back) = x
        rw [ca,cb,merged]
      exact eq ▸ SixFiveRoot.swap ma mb .front (eq.symm ▸ live)
        (eq.symm ▸ grounded_stable x (solid_columns_grounded x solid))
    · have eq : a = x := by
        funext z q
        cases keep : Side.front.keeps q
        · have absent : b z q = .empty := Classical.byContradiction fun h => right ⟨z,q,h⟩
          exact (aSide z q keep).trans (absent.symm.trans (by simpa [mergeHalves,keep] using congrFun (congrFun merged z) q))
        · simpa [mergeHalves,keep] using congrFun (congrFun merged z) q
      exact (ca.trans eq) ▸ SixFiveRoot.cut ma .front (ca.symm ▸ left)
  · have eq : b = x := by
      funext z q
      cases keep : Side.front.keeps q
      · simpa [mergeHalves,keep] using congrFun (congrFun merged z) q
      · have absent : a z q = .empty := Classical.byContradiction fun h => left ⟨z,q,h⟩
        have out : Side.back.keeps q = false := by
          have test : ∀ q : Fin 6, Side.front.keeps q = true → Side.back.keeps q = false := by decide
          exact test q keep
        exact (bSide z q out).trans (absent.symm.trans (by simpa [mergeHalves,keep] using congrFun (congrFun merged z) q))
    have right : NonemptyGrid spatial b := eq.symm ▸ live
    have mb := half 3 (.inr rfl) 3 (by decide) right
    have cb := cut_idempotent_of_confined_K b .back (controls 3 3) bSide
    exact (cb.trans eq) ▸ SixFiveRoot.cut mb .back (cb.symm ▸ right)

private theorem clockRaw65 (x : Skeleton sixFive) (top : Nat) (fit : top < 5) (p : Site 6) :
    Grid.raw .empty (pinClockPrefix x top) p =
      if p.z ≤ top && Grid.raw .empty x p != .C then Grid.raw .empty x p else .empty := by
  by_cases inside : p.z < 5
  · change (if h : p.z < 5 then pinClockPrefix x top ⟨p.z,h⟩ p.q else .empty) = _
    rw [dite_eq_left inside]
    rfl
  · have above : ¬ p.z ≤ top := by omega
    simp [Grid.raw,inside,above]

private theorem clock_appendable65 {r x : Skeleton sixFive} (pref : ColumnPrefix r x)
    (steady : Stable x) (top : Nat) (fit : top < 5) (onlyRow : ∀ z q, x z q = .C → z.val = top)
    (grounded : G (pinClockPrefix x top)) (noOrdinary : ∀ p : Site 6, 0 < p.z → Grid.raw .empty r p ≠ .N) :
    AppendableDelta r x := by
  let raw := Grid.raw Role.empty x
  let delta := deltaRaw r x
  let prior := Grid.raw Role.empty r
  have crystalRow (p : Site 6) (crystal : raw p = .C) : p.z = top := by
    by_cases cap : p.z < 5
    · exact onlyRow ⟨p.z,cap⟩ p.q ((dite_eq_left cap).symm.trans crystal)
    · simp [raw,Grid.raw,cap] at crystal
  have noC := columnPrefix_delta_crystal_free pref
  refine ⟨pref,noC,?_⟩
  intro g hg
  obtain ⟨p,hp⟩ := adhesionGroup_has_site delta 5 hg
  by_cases floor : p.z = 0
  · exact ⟨p,hp,.inl floor⟩
  have pOcc := adhesionGroups_occupied delta 5 hg hp
  have deltaRead (a : Site 6) (ha : a ∈ occupied delta 5) : a ∈ occupied raw 5 ∧ delta a = raw a := by
    obtain ⟨cap,live⟩ := (occupied_iff _ _ _).mp ha
    have eq : delta a = raw a := by
      change (if prior a = .empty then raw a else .empty) = _
      split
      · rfl
      · exact (live (ite_eq_right (by assumption))).elim
    exact ⟨(occupied_iff _ _ _).mpr ⟨cap,eq ▸ live⟩,eq⟩
  have blocker (view : Skeleton sixFive) (viewStable : Stable view)
      (reads : ∀ a ∈ occupied (Grid.raw .empty view) 5, Grid.raw .empty view a = raw a)
      (oneRow : ∀ a b, connected (Grid.raw .empty view) a b = true → a.z = b.z)
      (clear : ∀ a : Site 6, a.z = p.z → Grid.raw .empty view a ≠ .C)
      (present : p ∈ occupied (Grid.raw .empty view) 5) :
      ∃ a ∈ g, a.z = 0 ∨ raw {a with z := a.z-1} ≠ .empty := by
    let image := Grid.raw Role.empty view
    obtain ⟨h,hh,ph⟩ := adhesionGroups_cover image 5 present
    have aligned (a : Site 6) (ha : a ∈ h) : a.z = p.z :=
      adhesionGroup_constant image 5 Site.z (fun a _ b _ => oneRow a b) hh ha ph
    have copied (a : Site 6) (ha : a ∈ h) : a ∈ g := by
      have link := adhesionGroups_connectedIn image 5 hh ha ph
      change Reaches _ _ _ a at link
      induction link with
      | seed _ eq => exact (of_decide_eq_true eq).symm ▸ hp
      | @step u v ulive edge tail ih =>
        have flt : image u != .empty && image v != .empty && image u != .P && image v != .P &&
            u.z == v.z && ringAdjacent u.q v.q = true := by
          have no : image u ≠ .C := clear u (aligned u ha)
          simpa [connected,no] using edge
        have uN : image u = .N := by
          have notPin := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
            (Bool.and_eq_true_iff.mp flt).1).1).1).2
          have live := ((occupied_iff _ _ _).mp ulive).2
          have no : image u ≠ .C := clear u (aligned u ha)
          cases e : image u <;> simp_all
        have value : raw u = .N := (reads u ulive).symm.trans uN
        have blank : prior u = .empty := Classical.byContradiction fun hit =>
          noOrdinary u (by rw [aligned u ha]; omega) ((columnPrefix_keeps pref u hit).symm.trans value)
        have uDelta : delta u = raw u := ite_eq_left blank
        have uOcc : u ∈ occupied delta 5 := (occupied_iff _ _ _).mpr
          ⟨((occupied_iff _ _ _).mp ulive).1,by rw [uDelta,value]; decide⟩
        have vlive := reaches_domain tail
        have vh := adhesionGroups_closed image 5 hh ha
          (.step vlive (connected_symmetric image u v ▸ edge) (.seed ulive (by simp)))
        have vg := ih vh
        have vOcc := adhesionGroups_occupied delta 5 hg vg
        have uEq : delta u = image u := uDelta.trans (reads u ulive).symm
        have vEq : delta v = image v := (deltaRead v vOcc).2.trans (reads v vlive).symm
        have link : connected delta u v = true := by simpa only [connected,uEq,vEq] using edge
        exact adhesionGroups_closed delta 5 hg vg (.step uOcc link (.seed vOcc (by simp)))
    have fixed := stationaryGroups_of_stable view viewStable h hh
    rcases stationaryGroups_supported _ fixed with floor | ⟨j,hj,_,support⟩
    · obtain ⟨a,ha,zero⟩ := List.any_eq_true.mp floor
      exact ⟨a,copied a ha,.inl (beq_iff_eq.mp zero)⟩
    · obtain ⟨a,ha,step⟩ := List.any_eq_true.mp support
      obtain ⟨b,hb,below⟩ := List.any_eq_true.mp step
      have bl := adhesionGroups_occupied image 5 (stationaryGroups_subset _ hj) hb
      have ⟨col,row⟩ := Bool.and_eq_true_iff.mp below
      have lev := beq_iff_eq.mp row
      have level : b.z = a.z-1 := by omega
      have eq : b = {a with z := a.z-1} := by cases a; cases b; exact Site.mk.injEq .. |>.mpr ⟨level,(beq_iff_eq.mp col).symm⟩
      exact ⟨a,copied a ha,.inr (eq ▸ ((reads b bl).symm ▸ ((occupied_iff _ _ _).mp bl).2))⟩
  have pLive := (deltaRead p pOcc).1
  have pNonC : raw p ≠ .C := (deltaRead p pOcc).2 ▸ noC p
  by_cases low : p.z ≤ top
  · let view := pinClockPrefix x top
    let image := Grid.raw Role.empty view
    have reads (a : Site 6) : image a = if a.z ≤ top && raw a != .C then raw a else .empty := clockRaw65 x top fit a
    have no (a : Site 6) : image a ≠ .C := by
      rw [reads]; split
      · exact bne_iff_ne.mp (Bool.and_eq_true_iff.mp ‹_ = true›).2
      · decide
    apply blocker view (grounded_stable _ grounded)
    · intro a ha
      have live : image a ≠ .empty := ((occupied_iff _ _ _).mp ha).2
      change image a = raw a
      rw [reads] at live ⊢
      split
      · rfl
      · exact (live (ite_eq_right (by assumption))).elim
    · intro a b link
      have h : image a != .empty && image b != .empty && image a != .P && image b != .P &&
          a.z == b.z && ringAdjacent a.q b.q = true := by
        change connected image a b = true at link
        simpa [connected,no a] using link
      exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
    · exact fun a _ => no a
    · obtain ⟨cap,mat⟩ := (occupied_iff _ _ _).mp pLive
      apply (occupied_iff _ _ _).mpr
      refine ⟨cap,?_⟩
      change image p ≠ .empty
      simpa [reads,low,pNonC] using mat
  · apply blocker x steady (fun _ _ => rfl)
    · intro a b edge
      change connected raw a b = true at edge
      simp only [connected,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at edge
      rcases edge with ⟨⟨⟨ac,bc⟩,_⟩,up | down⟩ | ⟨⟨_,row⟩,_⟩
      · have za := crystalRow a ac; have zb := crystalRow b bc; omega
      · have za := crystalRow a ac; have zb := crystalRow b bc; omega
      · exact row
    · exact fun a row crystal => low (Nat.le_of_eq (row.symm.trans (crystalRow a crystal)))
    · exact pLive

private theorem clock_pin_at65 {r x : Skeleton sixFive} {k : Nat} (tail : TailForm r x k)
    (top : Fin 5) (clock : top.val = k) (q : Fin 6) (hit : x top q = .C)
    (onlyRow : ∀ z q, x z q = .C → z.val = k) (z : Fin 5) (lo : z.val < k) : x z q = .P := by
  have cap := tailForm_pin_le_column_cap tail top q hit
  have ordinary : ordinaryBelow x top q = 0 := by omega
  have holes : holeBelow x top q = 0 := by omega
  have low : z.val < top.val := by omega
  cases value : x z q with
  | empty =>
    have has : (List.range top.val).any (fun i => Grid.raw .empty x ⟨i,q⟩ == .empty) = true :=
      List.any_eq_true.mpr ⟨z.val,List.mem_range.mpr low,by simp [Grid.raw,z.isLt,value]⟩
    simp [holeBelow,has] at holes
  | N =>
    change ((List.range top.val).filter (fun i => Grid.raw .empty x ⟨i,q⟩ == .N)).length = 0 at ordinary
    have has : z.val ∈ (List.range top.val).filter (fun i => Grid.raw .empty x ⟨i,q⟩ == .N) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr low,by simp [Grid.raw,z.isLt,value]⟩
    rw [List.length_eq_zero_iff.mp ordinary] at has
    exact (List.not_mem_nil has).elim
  | C => exact (Nat.ne_of_lt lo (onlyRow z q value)).elim
  | P => rfl

/-- If every surviving crystal is on the pin clock, rebuild the target with a stable root and stacks alone. -/
theorem sixFive_zero_pin_of_all_ground_crystals {r x : Skeleton sixFive} {k : Nat}
    (made : SpatialMake x) (steady : Stable x) (tail : TailForm r x k)
    (onlyRow : ∀ z q, x z q = .C → z.val = k) :
    ∃ r', SixFiveRoot r' ∧ SpatialMake r' ∧ TailForm r' x 0 := by
  by_cases marked : ∃ z q, x z q = .C
  · obtain ⟨top,c,hit⟩ := marked
    have clock := onlyRow top c hit
    have fit : k < 5 := clock ▸ top.isLt
    let start : Skeleton sixFive := fun z q => if x top q = .C then crystalCol65 k z else .empty
    have live : NonemptyGrid spatial start := ⟨top,c,by simp [start,hit,spatial,crystalCol65,clock]⟩
    have solid (z : Fin 5) (q : Fin 6) (hi : 0 < z.val) (present : start z q ≠ .empty) :
        start ⟨z.val-1,by change z.val - 1 < 5; have := z.isLt; omega⟩ q ≠ .empty := by
      by_cases h : x top q = .C
      · have bound := (crystalCol_solid65 k z).mp (by simpa [start,h] using present)
        simp only [start,h,ite_true]
        apply (crystalCol_solid65 _ _).mpr
        simpa only using Nat.le_trans (Nat.sub_le z.val 1) bound
      · exact (present (by simp [start,h])).elim
    have single (q : Fin 6) (present : ∃ z, start z q ≠ .empty) : SpatialMake (atColumn65 (fun z => start z q) q) := by
      obtain ⟨z,nonblank⟩ := present
      by_cases h : x top q = .C
      · simpa [start,h] using crystal_column_made65 q k fit
      · exact (nonblank (by simp [start,h])).elim
    have root := root_of_columns65 start live solid single
    have pref : ColumnPrefix start x := by
      intro q
      by_cases h : x top q = .C
      · refine ⟨k+1,by change k+1 ≤ 5; omega,?_ ,?_⟩
        · intro z
          by_cases lo : z.val < k
          · simp [start,h,crystalCol65,lo,show z.val < k+1 by omega,clock_pin_at65 tail top clock q h onlyRow z lo]
          · by_cases eq : z.val = k
            · have same : z = top := Fin.ext (eq.trans clock.symm)
              subst z
              simp [start,h,crystalCol65,clock]
            · have above : ¬ z.val < k+1 := by omega
              simp [start,h,crystalCol65,lo,eq,above]
        · intro z crystal
          have := onlyRow z q crystal
          omega
      · refine ⟨0,Nat.zero_le _,fun z => by simp [start,h],?_⟩
        intro z crystal
        have same : z = top := Fin.ext ((onlyRow z q crystal).trans clock.symm)
        exact (h (same ▸ crystal)).elim
    have noN (p : Site 6) (_ : 0 < p.z) : Grid.raw .empty start p ≠ .N := by
      by_cases cap : p.z < 5
      · simp only [Grid.raw,cap,dite_true,start,crystalCol65]
        split <;> try decide
        split <;> try decide
        split <;> decide
      · simp [Grid.raw,cap]
    have append := clock_appendable65 pref steady k fit onlyRow (pin_clock_prefix_grounded tail fit) noN
    exact ⟨start,root,root.made_and_inv.1,.zero ((sixFive_stackAppend_iff_appendable start x root.stableInv).mpr append)⟩
  · have noC (z : Fin 5) (q : Fin 6) : x z q ≠ .C := fun h => marked ⟨z,q,h⟩
    have grounded := crystal_free_make_grounded x made noC
    let raw := Grid.raw Role.empty x
    obtain ⟨z,q,present⟩ := made_nonempty made
    have live : (⟨z.val,q⟩ : Site 6) ∈ occupied raw 5 := (occupied_iff _ _ _).mpr
      ⟨z.isLt,by simpa [raw,Grid.raw,z.isLt,spatial] using present⟩
    have floor (p : Site 6) (walk : Reaches (occupied raw 5) (supportWalk raw) (·.z == 0) p) :
        ∃ q, x 0 q ≠ .empty := by
      induction walk with
      | @seed p hp zero =>
        obtain ⟨r,q⟩ := p
        have ground : r = 0 := beq_iff_eq.mp zero
        subst r
        exact ⟨q,((occupied_iff _ _ _).mp hp).2⟩
      | step _ _ _ ih => exact ih
    obtain ⟨q,hq⟩ := floor _ (grounded_walk_in x grounded raw 5 (fun _ h => ⟨h,rfl⟩) live)
    let start := floor65 (x 0)
    have root : SixFiveRoot start := root_of_columns65 start ⟨0,q,hq⟩
      (fun z q above h => (h (by simp [start,floor65,Nat.ne_of_gt above])).elim) (by
        intro q h
        have pos : x 0 q ≠ .empty := by
          obtain ⟨z,h⟩ := h
          intro empty
          exact h (by simp [start,floor65,empty])
        exact ground_cell_single65 q (x 0 q) pos)
    have pref : ColumnPrefix start x := by
      intro q
      refine ⟨1,by decide,?_ ,fun z c => (noC z q c).elim⟩
      intro z
      by_cases floor : z.val = 0
      · have eq : z = 0 := Fin.ext floor
        subst z; rfl
      · have out : ¬ z.val < 1 := by omega
        simp [start,floor65,floor,out]
    have low := pin_clock_prefix_grounded (c := sixFive) (.zero (.refl : StackAppend x x)) (by decide : 0 < 5)
    have append := clock_appendable65 pref steady 0 (by decide) (fun z q hit => (noC z q hit).elim) low
      (by intro p hi; simp [start,floor65,Grid.raw,Nat.ne_of_gt hi])
    exact ⟨start,root,root.made_and_inv.1,.zero ((sixFive_stackAppend_iff_appendable start x root.stableInv).mpr append)⟩

/-- A stable target with crystals only on the ground needs no tail pins. -/
theorem sixFive_zero_pin_of_ground_crystals (x : Skeleton sixFive) (made : SpatialMake x)
    (steady : Stable x) (onFloor : ∀ z q, x z q = .C → z.val = 0) :
    ∃ r, SixFiveRoot r ∧ SpatialMake r ∧ TailForm r x 0 :=
  sixFive_zero_pin_of_all_ground_crystals made steady (.zero (.refl : StackAppend x x)) onFloor

private theorem rotate_stack65 (x y : Skeleton sixFive) (turns : Nat) :
    rotate (stack spatial x y) turns = stack spatial (rotate x turns) (rotate y turns) := by
  change rotate (collapse sixFive .empty id (stackInput spatial x y) (2*5+1)) turns = _
  apply collapse_rotate
  intro p
  rcases p with ⟨z,q⟩
  have point (a : Skeleton sixFive) (row : Nat) :
      Grid.raw .empty (rotate a turns) ⟨row,turnCol q turns⟩ = Grid.raw .empty a ⟨row,q⟩ := by
    by_cases fit : row < 5
    · change (if h : row < 5 then a ⟨row,h⟩ (unturnCol (turnCol q turns) turns) else .empty) = _
      rw [unturn_turn]
      rfl
    · simp [Grid.raw,fit]
  change (if z < 6 then Grid.raw .empty (rotate x turns) ⟨z,turnCol q turns⟩
    else Grid.raw .empty (rotate y turns) ⟨z-6,turnCol q turns⟩) =
      (if z < 6 then Grid.raw .empty x ⟨z,q⟩ else Grid.raw .empty y ⟨z-6,q⟩)
  rw [point,point]

private theorem rotate_append65 {a b : Skeleton sixFive} (append : StackAppend a b) (turns : Nat) :
    StackAppend (rotate a turns) (rotate b turns) := by
  induction append with
  | refl => exact .refl
  | @step y stock prior feed live ih =>
    rw [rotate_stack65]
    apply StackAppend.step ih
    · obtain ⟨made,z,noc,rows⟩ := feed
      exact ⟨rotate_made65 made turns,z,fun t q => noc t (unturnCol q turns),fun t q h => rows t (unturnCol q turns) h⟩
    · rw [← rotate_stack65]
      obtain ⟨z,q,h⟩ := live
      exact ⟨z,turnCol q turns,by change spatial.role (stack spatial y stock z (unturnCol (turnCol q turns) turns)) ≠ .empty; rwa [unturn_turn]⟩

private theorem rotate_tail65 {r x : Skeleton sixFive} {k : Nat} (tail : TailForm r x k) (turns : Nat) :
    TailForm (rotate r turns) (rotate x turns) k := by
  induction tail with
  | zero chain => exact .zero (rotate_append65 chain turns)
  | step _ chain ih =>
    have rotated := rotate_append65 chain turns
    rw [rotate_pin] at rotated
    exact .step ih rotated

private theorem extend_tail65 {r x y : Skeleton sixFive} {k : Nat} (tail : TailForm r x k) (extra : StackAppend x y) :
    TailForm r y k := by
  have concat {a b d : Skeleton sixFive} (first : StackAppend a b) (next : StackAppend b d) : StackAppend a d := by
    induction next with
    | refl => exact first
    | step _ feed live ih => exact .step ih feed live
  cases tail with
  | zero chain => exact .zero (concat chain extra)
  | step prior chain => exact .step prior (concat chain extra)

/-- A stable manufactured grid has a tail starting at a stable root, resetting at any intervening unstable swap. -/
theorem spatialMake_six_five_stable_tailForm (x : Skeleton sixFive) (made : SpatialMake x) (stable : Stable x) :
    ∃ r k, SixFiveRoot r ∧ SpatialMake r ∧ TailForm r x k := by
  induction made with
  | base base => exact ⟨_,0,.base base,.base base,.zero .refl⟩
  | @unary x op mx live ih =>
    cases op with
    | paint color => exact ih stable
    | rotate turns =>
      have old : Stable x := by
        have rev := stable_rotate65 _ (6 - turns % 6) stable
        change Stable (rotate (rotate x turns) (sixFive.n - turns % sixFive.n)) at rev
        rw [rotate_cancel] at rev
        exact rev
      obtain ⟨r,k,root,built,tail⟩ := ih old
      exact ⟨_,k,.rotate root turns,rotate_made65 built turns,rotate_tail65 tail turns⟩
    | cut side =>
      change ∃ r k, SixFiveRoot r ∧ SpatialMake r ∧ TailForm r (cut spatial x side) k
      have root : SixFiveRoot (cut spatial x side) := .cut mx side live
      exact ⟨_,0,root,root.made_and_inv.1,.zero .refl⟩
    | crystallize color =>
      change ∃ r k, SixFiveRoot r ∧ SpatialMake r ∧ TailForm r (crystallize spatial color x) k
      exact ⟨crystallize spatial color x,0,.crystallize mx color live,MakeWith.unary (.crystallize color) mx live,.zero .refl⟩
    | pin =>
      rcases sixFive_spatialMake_invariant mx with inv | same
      · obtain ⟨r,k,root,built,tail⟩ := ih inv.1
        exact ⟨r,k+1,root,built,.step tail .refl⟩
      · have trail : TailForm x (pin spatial x) 1 := .step (.zero .refl) .refl
        obtain ⟨r,root,built,tail⟩ := sixFive_zero_pin_of_all_ground_crystals
          (.unary .pin mx live) stable trail (fun z q hit => congrArg Fin.val (sameSpineV3_pin_ground_crystals same z q hit).1)
        exact ⟨r,0,root,built,tail⟩
  | @binary x y op mx my live ih _ =>
    cases op with
    | swap side =>
      change ∃ r k, SixFiveRoot r ∧ SpatialMake r ∧ TailForm r (swap spatial x y side) k
      exact ⟨swap spatial x y side,0,.swap mx my side live stable,MakeWith.binary (.swap side) mx my live,.zero .refl⟩
    | stack =>
      rcases sixFive_spatialMake_invariant mx with inv | same
      · obtain ⟨r,k,root,built,tail⟩ := ih inv.1
        exact ⟨r,k,root,built,extend_tail65 tail (sixFive_stackAppend_of_stable x y inv)⟩
      · have grounded := sameSpineV3_collapse_K same
        obtain ⟨r,root,built,tail⟩ := sixFive_zero_pin_of_ground_crystals _
          (sameSpineV3_collapse_spatialMake same) (controllable_stable _ grounded.1)
          (fun _ _ hit => sameSpineV3_collapse_ground_crystals same hit)
        exact ⟨r,0,root,built,extend_tail65 tail (sameSpineV3_stackAppend_of_collapse same y)⟩

/-- A surviving crystal keeps its column and comes from exactly one row lower per tail pin. -/
theorem sixFive_tail_crystal_source {r x : Skeleton sixFive} {k : Nat} (tail : TailForm r x k)
    (z : Fin 5) (q : Fin 6) (crystal : x z q = .C) :
    r ⟨z.val-k,by change z.val - k < 5; have := z.isLt; omega⟩ q = .C := by
  induction tail generalizing z with
  | zero chain => exact stackAppend_crystal_source chain z q crystal
  | @step y n x prior chain ih =>
    have hit := stackAppend_crystal_source chain z q crystal
    have read : Grid.raw .empty (pin spatial y) ⟨z.val,q⟩ = .C := (dite_eq_left z.isLt).trans hit
    have origin := pin_crystal_origin_unbroken y ⟨z.val,q⟩ z.isLt read
    have oldBound : z.val-1 < 5 := by have := z.isLt; omega
    have old : y ⟨z.val-1,oldBound⟩ q = .C := (dite_eq_left oldBound).symm.trans origin.2.1
    have source := ih ⟨z.val-1,oldBound⟩ old
    have eq : z.val-1-n = z.val-(n+1) := by omega
    have same : (⟨(z.val-1)-n,by have := z.isLt; change z.val-1-n < 5; omega⟩ : Fin 5) =
        ⟨z.val-(n+1),by have := z.isLt; change z.val-(n+1) < 5; omega⟩ := Fin.ext eq
    exact same ▸ source

private theorem tail_budget65 (x : Skeleton sixFive) (made : SpatialMake x) (stable : Stable x)
    (cap : Nat) (positive : 0 < cap) (capFit : cap < 5)
    (upper : ∀ z q, x z q = .C → z.val ≤ cap) :
    ∃ r k, SixFiveRoot r ∧ SpatialMake r ∧ TailForm r x k ∧ k ≤ cap-1 ∧
      (k = cap-1 → 0 < k → ∃ q, x ⟨cap,capFit⟩ q = .C ∧ r 1 q = .C) := by
  obtain ⟨r,k,root,built,tail⟩ := spatialMake_six_five_stable_tailForm x made stable
  by_cases high : ∃ z q, k < z.val ∧ x z q = .C
  · obtain ⟨z,q,above,hit⟩ := high
    have hi := upper z q hit
    refine ⟨r,k,root,built,tail,by omega,?_⟩
    intro count _
    have eq : z = ⟨cap,capFit⟩ := Fin.ext (by change z.val = cap; omega)
    have source := sixFive_tail_crystal_source tail z q hit
    have atOne : (⟨z.val-k,by have := z.isLt; omega⟩ : Fin 5) = 1 := Fin.ext (by change z.val-k = 1; omega)
    exact ⟨q,eq ▸ hit,atOne ▸ source⟩
  · have only (z : Fin 5) (q : Fin 6) (hit : x z q = .C) : z.val = k := by
      have le := tailForm_pin_le_crystal tail z q hit
      have ge := Nat.le_of_not_gt (fun gt => high ⟨z,q,gt,hit⟩)
      omega
    obtain ⟨r',root',made',zero⟩ := sixFive_zero_pin_of_all_ground_crystals made stable tail only
    exact ⟨r',0,root',made',zero,Nat.zero_le _,fun _ h => (Nat.lt_irrefl 0 h).elim⟩

/-- Three pins suffice for the initial five-layer reduction. Equality forces a row-one source. -/
theorem sixFive_tail_le_three_of_spatialMake (x : Skeleton sixFive) (made : SpatialMake x) (stable : Stable x) :
    ∃ r k, SixFiveRoot r ∧ SpatialMake r ∧ TailForm r x k ∧ k ≤ 3 ∧
      (k = 3 → ∃ q, x 4 q = .C ∧ r 1 q = .C) := by
  obtain ⟨r,k,root,built,tail,le,source⟩ := tail_budget65 x made stable 4 (by decide) (by decide)
    (by intro z q _; exact Nat.le_of_lt_succ z.isLt)
  exact ⟨r,k,root,built,tail,le,fun h => source h (by omega)⟩

/-- Without a top-layer crystal, the initial reduction needs at most two pins. -/
theorem sixFive_tail_le_two_of_no_top_crystal (x : Skeleton sixFive) (made : SpatialMake x) (stable : Stable x)
    (noTop : ∀ q, x 4 q ≠ .C) : ∃ r k, SixFiveRoot r ∧ SpatialMake r ∧ TailForm r x k ∧ k ≤ 2 ∧
      (k = 2 → ∃ q, x 3 q = .C ∧ r 1 q = .C) := by
  obtain ⟨r,k,root,built,tail,le,source⟩ := tail_budget65 x made stable 3 (by decide) (by decide) (by
    intro z q hit
    have fit : z.val < 5 := z.isLt
    by_cases eq : z.val = 4
    · exact (noTop q ((show z = 4 from Fin.ext eq) ▸ hit)).elim
    · omega)
  exact ⟨r,k,root,built,tail,le,fun h => source h (by omega)⟩

end TMAM
