import TMAM.TailNormal
import TMAM.StackInverse
import TMAM.GeneralZeroPin

namespace TMAM

set_option backward.isDefEq.respectTransparency true

local macro "altFour%" id:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.FourClosure 0 |>.str "TMAM" |>.str id.getId.toString)

local macro "altTail%" id:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.TailNormal 0 |>.str "TMAM" |>.str id.getId.toString)

abbrev AlternatingFour (H : Nat) (positive : 0 < H) : Config := ⟨4,H,by decide,positive⟩

variable {c : Config}

private def CrystalAt (x : Skeleton c) (r : Nat) (q : Fin c.n) : Prop :=
  Grid.raw .empty x ⟨r,q⟩ = .C

/-- A deep pin has a vertical crystal edge into the ceiling. -/
def DeepPin (x : Skeleton c) : Prop :=
  ∃ q, CrystalAt x (c.H - 2) q ∧ CrystalAt x (c.H - 1) q

/-- At height at least two every pin is either deep or light. -/
def LightPin (x : Skeleton c) : Prop := ¬ DeepPin x

private theorem crystalAt_lt {x : Skeleton c} {z : Nat} {q : Fin c.n} (hit : CrystalAt x z q) : z < c.H := by
  by_cases h : z < c.H
  · exact h
  · simp [CrystalAt,Grid.raw,h] at hit

private theorem crystalAt_stackAppend {x y : Skeleton c} (append : StackAppend x y)
    {z : Nat} {q : Fin c.n} (hit : CrystalAt y z q) : CrystalAt x z q := by
  have fit := crystalAt_lt hit
  unfold CrystalAt at *
  simp only [Grid.raw,fit,dite_true] at hit ⊢
  exact stackAppend_crystal_source append ⟨z,fit⟩ q hit

private theorem crystalAt_pin {x : Skeleton c} {z : Nat} {q : Fin c.n} (hit : CrystalAt (pin spatial x) z q) :
    0 < z ∧ CrystalAt x (z - 1) q ∧
      ∀ g ∈ pinBroken c (Grid.raw .empty x), (⟨z - 1,q⟩ : Site c.n) ∉ g :=
  pin_crystal_origin_unbroken x ⟨z,q⟩ (crystalAt_lt hit) hit

private theorem ceiling_group {x : Skeleton c} {q : Fin c.n} (high : CrystalAt x (c.H - 1) q) :
    ∃ g ∈ pinBroken c (Grid.raw .empty x), (⟨c.H - 1,q⟩ : Site c.n) ∈ g := by
  let raw := Grid.raw Role.empty x
  let p : Site c.n := ⟨c.H - 1,q⟩
  have member : p ∈ (sites c.n c.H).filter (fun s => raw s == .C) := by
    refine List.mem_filter.mpr ⟨?_,beq_iff_eq.mpr high⟩
    exact List.mem_flatMap.mpr ⟨p.z,List.mem_range.mpr (crystalAt_lt high),
      List.mem_map.mpr ⟨p.q,by simp,rfl⟩⟩
  obtain ⟨g,hg,inside⟩ := components_cover _ _ member
  exact ⟨g,List.mem_filter.mpr ⟨hg,List.any_eq_true.mpr ⟨p,inside,by simp [p]⟩⟩,inside⟩

private theorem vertical_fusion {x : Skeleton c} {z : Nat} {q : Fin c.n}
    (lo : CrystalAt x z q) (hi : CrystalAt x (z + 1) q) :
    fused (Grid.raw .empty x) ⟨z,q⟩ ⟨z + 1,q⟩ = true := by
  unfold CrystalAt at *
  simp [fused,connected,lo,hi]

private theorem horizontal_fusion {x : Skeleton c} {z : Nat} {q r : Fin c.n}
    (a : CrystalAt x z q) (b : CrystalAt x z r) (near : ringAdjacent q r = true) :
    fused (Grid.raw .empty x) ⟨z,q⟩ ⟨z,r⟩ = true := by
  unfold CrystalAt at *
  simp [fused,connected,a,b,near]

private theorem deep_fuses_below {x : Skeleton c} (height : 2 ≤ c.H) {q : Fin c.n}
    (lo : CrystalAt x (c.H - 2) q) (top : CrystalAt x (c.H - 1) q) :
    ∃ g ∈ pinBroken c (Grid.raw .empty x), (⟨c.H - 2,q⟩ : Site c.n) ∈ g := by
  obtain ⟨g,hg,inside⟩ := ceiling_group top
  have sum : c.H - 2 + 1 = c.H - 1 := by omega
  have edge := vertical_fusion lo (sum ▸ top)
  rw [sum] at edge
  exact ⟨g,hg,fusionGroups_closed_at_edge _ _ (List.mem_filter.mp hg).1 inside
    (crystalAt_lt lo) (fused_symmetric _ _ _ ▸ edge)⟩

private theorem opposite_of_survival {H : Nat} {pos : 0 < H}
    {x : Skeleton (AlternatingFour H pos)} (height : 2 ≤ H) {a b : Fin 4}
    (aLow : CrystalAt x (H - 2) a) (aRoof : CrystalAt x (H - 1) a)
    (bCell : CrystalAt (pin spatial x) (H - 1) b) : b = a + 2 := by
  have borigin := crystalAt_pin bCell
  have row : H - 1 - 1 = H - 2 := by omega
  rw [row] at borigin
  obtain ⟨g,hg,inA⟩ := deep_fuses_below height aLow aRoof
  have geometry : ∀ i j : Fin 4, j = i ∨ ringAdjacent i j = true ∨ j = i + 2 := by decide
  rcases geometry a b with equal | neighbor | opposite
  · subst b
    exact (borigin.2.2 g hg inA).elim
  · have edge := horizontal_fusion aLow borigin.2.1 neighbor
    exact (borigin.2.2 g hg (fusionGroups_closed_at_edge _ _ (List.mem_filter.mp hg).1 inA
      (crystalAt_lt borigin.2.1) (fused_symmetric _ _ _ ▸ edge))).elim
  · exact opposite

/-- Stacks between the three pins cannot restore any crystal destroyed at the first pin. -/
theorem four_no_three_deep_pins {H : Nat} {pos : 0 < H} (height : 2 ≤ H)
    {x y z : Skeleton (AlternatingFour H pos)}
    (firstStack : StackAppend (pin spatial x) y) (secondStack : StackAppend (pin spatial y) z)
    (first : DeepPin x) (second : DeepPin y) (third : DeepPin z) : False := by
  obtain ⟨a,aLow,aRoof⟩ := first
  obtain ⟨b,bLow,bRoof⟩ := second
  obtain ⟨d,dLow,dRoof⟩ := third
  have ba := opposite_of_survival height aLow aRoof (crystalAt_stackAppend firstStack bRoof)
  have db := opposite_of_survival height bLow bRoof (crystalAt_stackAppend secondStack dRoof)
  have oppositeTwice : ∀ q : Fin 4, q + 2 + 2 = q := by decide
  have da : d = a := by rw [db, ba, oppositeTwice]
  rw [da] at dRoof
  have source₂ := crystalAt_pin (crystalAt_stackAppend secondStack dRoof)
  have source₁ := crystalAt_pin (crystalAt_stackAppend firstStack source₂.2.1)
  have positive : 0 < H - 1 - 1 := source₁.1
  have hThree : 3 ≤ H := by omega
  obtain ⟨g,hg,af⟩ := deep_fuses_below height aLow aRoof
  have adj := vertical_fusion source₁.2.1 (show CrystalAt x (H - 1 - 1 - 1 + 1) a by
    rwa [show H - 1 - 1 - 1 + 1 = H - 2 by omega])
  rw [show H - 1 - 1 - 1 + 1 = H - 2 by omega] at adj
  exact source₁.2.2 g hg (fusionGroups_closed_at_edge _ _ (List.mem_filter.mp hg).1 af
    (crystalAt_lt source₁.2.1) adj)

def groundAt (x : Skeleton c) (q : Fin c.n) : Prop := x ⟨0,c.heightPositive⟩ q ≠ .empty

private theorem groundAt_append {x y : Skeleton c} (controls : K x) (append : StackAppend x y)
    (q : Fin c.n) (old : groundAt x q) : groundAt y q := by
  have kept := columnPrefix_keeps (stackAppend_columnPrefix controls append) (⟨0,q⟩ : Site c.n)
  have same := kept (by simpa [Grid.raw,c.heightPositive,groundAt] using old)
  have cells : y ⟨0,c.heightPositive⟩ q = x ⟨0,c.heightPositive⟩ q := by
    simpa only [Grid.raw,c.heightPositive,dite_true] using same
  exact fun blank => old (cells.symm.trans blank)

private theorem groundAt_pin {x : Skeleton c} (q : Fin c.n) (old : groundAt x q) : groundAt (pin spatial x) q :=
  fun blank => Role.noConfusion (((altTail% pin_ground_of_occupied) x q old).symm.trans blank)

private theorem light_no_break_below {x : Skeleton c} (height : 2 ≤ c.H) (light : LightPin x)
    {p : Site c.n} (low : p.z < c.H - 1) : ∀ g ∈ pinBroken c (Grid.raw .empty x), p ∉ g := by
  intro g hg hp
  let raw := Grid.raw Role.empty x
  obtain ⟨fusion,top⟩ := List.mem_filter.mp hg
  obtain ⟨b,hb,peak⟩ := List.any_eq_true.mp top
  have roof : b.z = c.H - 1 := beq_iff_eq.mp peak
  have path := (altFour% fusion_connected) raw c.H fusion hp hb
  suffices stays : ∀ (a : Site c.n),
      ConnectedIn ((sites c.n c.H).filter fun s => raw s == .C) (fused raw) a b →
      a.z < c.H - 1 → False from stays p path low
  intro a onward
  unfold ConnectedIn at onward
  induction onward with
  | seed _ equal =>
    have atPeak := congrArg Site.z (of_decide_eq_true equal)
    omega
  | @step a next inside bond rest ih =>
    intro below
    by_cases nextBelow : next.z < c.H - 1
    · exact ih nextBelow
    · have ca : raw a = .C := beq_iff_eq.mp (List.mem_filter.mp inside).2
      have cb : raw next = .C := beq_iff_eq.mp (List.mem_filter.mp (reaches_domain rest)).2
      have nextFit := crystalAt_lt (show CrystalAt x next.z next.q from cb)
      have jump : a.q = next.q ∧ a.z + 1 = next.z := by
        have rel := fused_connected raw a next bond
        simp only [connected, Bool.or_eq_true_iff, Bool.and_eq_true_iff, beq_iff_eq] at rel
        rcases rel with ⟨same,up | down⟩ | ⟨⟨_,same⟩,_⟩
        · exact ⟨same.2,up⟩
        · omega
        · omega
      have ar : a.z = c.H - 2 := by omega
      have br : next.z = c.H - 1 := by omega
      exact light ⟨a.q, by simpa only [CrystalAt, ← ar] using ca,
        by simpa only [CrystalAt,← br,jump.1] using cb⟩

/-- The exact result of lifting an input without a vertical ceiling bond. -/
def lightLift (x : Skeleton c) : Skeleton c := fun z q =>
  if z.val = 0 then if x ⟨0,c.heightPositive⟩ q = .empty then .empty else .P
  else x ⟨z.val - 1, by have := z.isLt; omega⟩ q

private theorem pinInput_eq_lightLift (x : Skeleton c) (height : 2 ≤ c.H) (light : LightPin x)
    (z : Fin c.H) (q : Fin c.n) : pinInput spatial x ⟨z.val,q⟩ = lightLift x z q := by
  rcases z with ⟨z,bound⟩
  cases z with
  | zero => simp [pinInput,lightLift,spatial,Grid.raw,c.heightPositive]
  | succ z =>
    have low : z < c.H - 1 := by omega
    have clear : (pinBroken c (Grid.raw .empty x)).any (·.contains ⟨z,q⟩) = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨g,hg,inside⟩ := List.any_eq_true.mp yes
      exact light_no_break_below height light low g hg (by simpa using inside)
    change (if z < c.H - 1 && !(pinBroken c (Grid.raw .empty x)).any (·.contains ⟨z,q⟩) then
      Grid.raw .empty x ⟨z,q⟩ else .empty) = _
    rw [clear]
    simp [lightLift,Grid.raw,low,show z < c.H by omega]

/-- Controlled inputs with a light pin undergo exactly one lift. In particular,
    vacancies cannot receive additional falling material during this pin. -/
theorem light_pin_eq_lift (x : Skeleton c) (height : 2 ≤ c.H) (controls : K x) (light : LightPin x) :
    pin spatial x = lightLift x := by
  let raw := Grid.raw Role.empty x
  let U := (occupied raw c.H).filter fun p => p.z ≤ c.H - 2
  let input := pinInput spatial x
  have lowPart : SupportClosed raw c.H U := by
    apply support_subset_below_cap x controls (c.H - 2)
    intro q lower upper
    exact light ⟨q,lower,by rw [show c.H - 1 = c.H - 2 + 1 by omega]; exact upper⟩
  have old (p : Site c.n) (hp : p ∈ U) : p.z < c.H - 1 := by
    have b := of_decide_eq_true (List.mem_filter.mp hp).2
    omega
  have lifted := support_subset_lift_pin x U lowPart
    (fun p hp => ⟨old p hp,light_no_break_below height light (old p hp)⟩)
  let new := (altFour% liftSupport) U
  have covers (p : Site c.n) (hp : p ∈ occupied input c.H) : p ∈ new := by
    obtain ⟨fit,active⟩ := (occupied_iff _ _ _).mp hp
    rcases p with ⟨z,q⟩
    have value := pinInput_eq_lightLift x height light ⟨z,fit⟩ q
    change input ⟨z,q⟩ = _ at value
    cases z with
    | zero =>
      have ground : x ⟨0,c.heightPositive⟩ q ≠ .empty := by
        intro h; exact active (by simp [value,lightLift,h])
      have inU : (⟨0,q⟩ : Site c.n) ∈ U := List.mem_filter.mpr
        ⟨(occupied_iff raw c.H _).mpr ⟨fit,by simpa [raw,Grid.raw,fit] using ground⟩,by simp⟩
      exact List.mem_append_right _ (List.mem_map.mpr ⟨⟨0,q⟩,List.mem_filter.mpr ⟨inU,by simp⟩,rfl⟩)
    | succ z =>
      have lower : z < c.H := by change z + 1 < c.H at fit; omega
      have oldLive : raw ⟨z,q⟩ ≠ .empty := by
        rw [value] at active
        simpa [lightLift,raw,Grid.raw,lower] using active
      have low : z ≤ c.H - 2 := by change z + 1 < c.H at fit; omega
      have inU : (⟨z,q⟩ : Site c.n) ∈ U := List.mem_filter.mpr
        ⟨(occupied_iff raw c.H _).mpr ⟨lower,oldLive⟩,by simpa using low⟩
      exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨z,q⟩,inU,rfl⟩)
  have fixed : collapse c .empty id input c.H = fun z q => input ⟨z.val,q⟩ := by
    apply collapse_eq_raw_when_all_fixed c .empty id input c.H (Nat.le_refl _) (fun _ => Iff.rfl)
    intro g hg
    obtain ⟨p,hp⟩ := adhesionGroup_has_site input c.H hg
    exact reaches_domain (support_subset_stationary_reaches input c.H new lifted.1 g hg
      ⟨p,covers p (adhesionGroups_occupied _ _ hg hp),hp⟩)
  change collapse c .empty id input c.H = _
  rw [fixed]
  exact funext fun z => funext fun q => pinInput_eq_lightLift x height light z q

/-- Only a real final exchange is free in the tail cost model. -/
def AlternatingSwapRoot (x : Skeleton c) : Prop :=
  ∃ a b : Skeleton c, SpatialMake a ∧ SpatialMake b ∧ x = swap spatial a b .front ∧
    NonemptyGrid spatial x

private theorem pin_confined (x : Skeleton c) (q : Fin c.n)
    (blank : ∀ z, x z q = .empty) (z : Fin c.H) : pin spatial x z q = .empty := by
  have nothing (h : Nat) : Grid.raw .empty x ⟨h,q⟩ = .empty := by simp [Grid.raw,blank]
  by_cases live : pin spatial x z q = .empty
  · exact live
  · change select .empty (pinInput spatial x) (settlement (pinInput spatial x) c.H []) ⟨z.val,q⟩ ≠ .empty at live
    obtain ⟨s,origin,value⟩ := select_origin .empty (pinInput spatial x)
      (settlement (pinInput spatial x) c.H []) (p := ⟨z.val,q⟩) live
    have col := settlement_column _ _ _ origin
    obtain ⟨r,q'⟩ := s
    change q = q' at col
    subst q'
    have absent : pinInput spatial x ⟨r,q⟩ = .empty := by
      cases r <;> simp [pinInput,spatial,nothing]
    exact (live (value.trans absent)).elim

private theorem make_pin_four (four : c.n = 4) {x : Skeleton c} (made : SpatialMake x) :
    SpatialMake (pin spatial x) :=
  .unary .pin made (pin_nonempty_of_K x (four_closure_K four x made) (made_nonempty made))

/-- For a light first pin, lift the two actual selected halves in preparation.
    There are no low deletions on either half, even if their top crystals
    originally touch across the final seam. -/
theorem four_light_pin_swap_root (four : c.n = 4) (height : 2 ≤ c.H)
    {x : Skeleton c} (root : AlternatingSwapRoot x) (light : LightPin x) :
    AlternatingSwapRoot (pin spatial x) := by
  obtain ⟨a,b,ma,mb,rfl,live⟩ := root
  let left := cut spatial a .front
  let right := cut spatial b .back
  let x := mergeHalves left right
  have lowerBound (side : Side) (s : Skeleton c) (same : ∀ z q, side.keeps q = true → s z q = x z q)
      (confined : ∀ z q, side.keeps q = false → s z q = .empty) : LightPin s := by
    rintro ⟨q,lo,hi⟩
    have keep : side.keeps q = true := by
      cases h : side.keeps q
      · have fits := crystalAt_lt lo
        simp [CrystalAt, Grid.raw, fits, confined _ _ h] at lo
      · rfl
    apply light
    change DeepPin x
    refine ⟨q,?_,?_⟩
    · have fits := crystalAt_lt lo
      simpa [CrystalAt,Grid.raw,fits,same _ _ keep] using lo
    · have fits := crystalAt_lt hi
      simpa [CrystalAt,Grid.raw,fits,same _ _ keep] using hi
  have back (q : Fin c.n) : Side.back.keeps q = !Side.front.keeps q := by
    by_cases h : q.val < c.n / 2
    · simp [Side.keeps,h,show ¬ c.n / 2 ≤ q.val by omega]
    · simp [Side.keeps,h,show c.n / 2 ≤ q.val by omega]
  have agreeLeft (z) (q : Fin c.n) (h : Side.front.keeps q = true) : left z q = x z q := by
    simp [x,mergeHalves,h]
  have agreeRight (z) (q : Fin c.n) (h : Side.back.keeps q = true) : right z q = x z q := by
    rw [back] at h
    have off : Side.front.keeps q = false := by cases eq : Side.front.keeps q <;> simp [eq] at h ⊢
    simp [x,mergeHalves,off]
  have confLeft := cut_spatial_confined a .front
  have confRight := cut_spatial_confined b .back
  have mx : SpatialMake x := .binary (.swap .front) ma mb live
  have pinX := light_pin_eq_lift x height (four_closure_K four x mx) light
  have update (s : Skeleton c) (ms : SpatialMake s) (side : Side)
      (agree : ∀ z q, side.keeps q = true → cut spatial s side z q = x z q) :
      ∃ t, SpatialMake t ∧ ∀ z q, side.keeps q = true →
        cut spatial t side z q = pin spatial x z q := by
    let h := cut spatial s side
    have confined := cut_spatial_confined s side
    have clean : LightPin h := lowerBound side h agree confined
    have lifted := light_pin_eq_lift h height (four_cut_K s four side) clean
    have restricted (z : Fin c.H) (q : Fin c.n) (kept : side.keeps q = true) :
        lightLift h z q = lightLift x z q := by
      by_cases bottom : z.val = 0
      · simp [lightLift,bottom,show h ⟨0,c.heightPositive⟩ q = x ⟨0,c.heightPositive⟩ q from agree _ _ kept]
      · simp [lightLift,bottom,show h ⟨z.val - 1,by have := z.isLt; omega⟩ q =
          x ⟨z.val - 1,by have := z.isLt; omega⟩ q from agree _ _ kept]
    by_cases occupied : NonemptyGrid spatial h
    · have prepared : SpatialMake (pin spatial h) := make_pin_four four (.unary (.cut side) ms occupied)
      refine ⟨pin spatial h,prepared,?_⟩
      rw [cut_idempotent_of_confined_K _ side (four_closure_K four _ prepared)
        (fun z q off => pin_confined h q (fun z => confined z q off) z),lifted,pinX]
      exact restricted
    · refine ⟨s,ms,?_⟩
      intro z q kept
      have blank (z : Fin c.H) (q : Fin c.n) : h z q = .empty := by
        by_cases e : h z q = .empty
        · exact e
        · exact (occupied ⟨z,q,e⟩).elim
      have liftedBlank : lightLift h z q = .empty := by
        unfold lightLift
        split <;> simp [blank]
      rw [pinX,← restricted z q kept,liftedBlank]
      exact blank z q
  obtain ⟨a',ma',ae⟩ := update a ma .front agreeLeft
  obtain ⟨b',mb',be⟩ := update b mb .back agreeRight
  refine ⟨a',b',ma',mb',?_,made_nonempty (make_pin_four four mx)⟩
  funext z q
  change pin spatial x z q = mergeHalves (cut spatial a' .front) (cut spatial b' .back) z q
  cases turn : Side.front.keeps q
  · simpa only [mergeHalves,turn,Bool.false_eq_true,ite_false] using (be z q (by simp [back,turn])).symm
  · simpa only [mergeHalves,turn,ite_true] using (ae z q turn).symm

private theorem ground_of_nonempty {x : Skeleton c} (controls : K x) (rules : A x)
    (live : NonemptyGrid spatial x) : ∃ q, groundAt x q := by
  let raw := Grid.raw Role.empty x
  let cells := occupied raw c.H
  have seek (r : Nat) : ∀ p ∈ cells, p.z = r → ∃ q, groundAt x q := by
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro p hp row
      by_cases lower : ∃ s ∈ cells, s.z < r
      · obtain ⟨s,hs,old⟩ := lower
        exact ih s.z old s hs rfl
      by_cases zero : r = 0
      · have pr : p.z = 0 := row.trans zero
        exact ⟨p.q,by simpa [groundAt,raw,Grid.raw,pr,c.heightPositive] using ((occupied_iff _ _ _).mp hp).2⟩
      have gap (z : Nat) (q : Fin c.n) (low : z < r) : raw ⟨z,q⟩ = .empty := by
        by_cases blank : raw ⟨z,q⟩ = .empty
        · exact blank
        have fit := ((occupied_iff _ _ _).mp hp).1
        exact (lower ⟨⟨z,q⟩,(occupied_iff _ _ _).mpr ⟨by change z < c.H; omega,blank⟩,low⟩).elim
      have clean (s : Site c.n) (fits : s.z < c.H) (atRow : s.z = r) : raw s ≠ .C := by
        obtain ⟨z,q⟩ := s
        change z = r at atRow
        intro crys
        obtain ⟨i,lt,normal,_⟩ := ((admissible_iff_column_rules x).mp rules).2.2.1 z fits q crys
          (by omega) (gap (z-1) q (by omega))
        exact Role.noConfusion ((gap i q (by omega)).symm.trans normal)
      obtain ⟨g,hg,pg⟩ := adhesionGroups_cover raw c.H hp
      have all (s : Site c.n) (hs : s ∈ g) : s.z = r := by
        have path := adhesionGroups_connectedIn raw c.H hg hs pg
        unfold ConnectedIn at path
        clear hs
        induction path with
        | seed _ same => exact (congrArg Site.z (of_decide_eq_true same)).trans row
        | @step a b _ edge next same =>
          have fit := ((occupied_iff _ _ _).mp (reaches_domain next)).1
          have no := clean b fit same
          have noBEq : (raw b == .C) = false := Bool.eq_false_iff.mpr fun h => no (beq_iff_eq.mp h)
          simp only [connected,noBEq,Bool.and_false,Bool.false_and,Bool.false_or,
            Bool.and_eq_true_iff,beq_iff_eq] at edge
          exact edge.1.2.trans same
      have fixed := stationaryGroups_of_stable x (controllable_stable x controls) g hg
      rcases stationaryGroups_supported _ fixed with floor | ⟨h,hh,_,contact⟩
      · obtain ⟨s,hs,atFloor⟩ := List.any_eq_true.mp floor
        exact (zero ((all s hs).symm.trans (beq_iff_eq.mp atFloor))).elim
      · obtain ⟨a,ha,edge⟩ := List.any_eq_true.mp contact
        obtain ⟨b,hb,down⟩ := List.any_eq_true.mp edge
        have level : a.z = b.z + 1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp down).2
        have ar := all a ha
        exact (lower ⟨b,adhesionGroups_occupied raw c.H (stationaryGroups_subset _ hh) hb,by omega⟩).elim
  obtain ⟨z,q,active⟩ := live
  exact seek z.val ⟨z.val,q⟩ ((occupied_iff _ _ _).mpr
    ⟨z.isLt,by simpa [raw,Grid.raw,z.isLt,spatial] using active⟩) rfl

theorem four_pin_swap_root_of_empty_half (four : c.n = 4) {x : Skeleton c}
    (root : AlternatingSwapRoot x) (emptyHalf : ∃ side : Side, ∀ q, side.keeps q = true → ¬ groundAt x q) :
    AlternatingSwapRoot (pin spatial x) := by
  obtain ⟨a,b,ma,mb,rfl,live⟩ := root
  let left := cut spatial a .front
  let right := cut spatial b .back
  let x := mergeHalves left right
  have mx : SpatialMake x := .binary (.swap .front) ma mb live
  have back (q : Fin c.n) : Side.back.keeps q = !Side.front.keeps q := by
    by_cases h : q.val < c.n / 2
    · simp [Side.keeps,h,show ¬ c.n / 2 ≤ q.val by omega]
    · simp [Side.keeps,h,show c.n / 2 ≤ q.val by omega]
  have noSide (s : Skeleton c) (ms : SpatialMake s) (side : Side)
      (no : ∀ q, side.keeps q = true → ¬ groundAt (cut spatial s side) q) :
      ∀ z q, cut spatial s side z q = .empty := by
    intro z q
    by_cases blank : cut spatial s side z q = .empty
    · exact blank
    have alive : NonemptyGrid spatial (cut spatial s side) := ⟨z,q,blank⟩
    have made : SpatialMake (cut spatial s side) := .unary (.cut side) ms alive
    obtain ⟨q',h⟩ := ground_of_nonempty (four_cut_K s four side)
      (spatialMake_implies_A _ made) alive
    cases keep : side.keeps q'
    · exact (h (cut_spatial_confined s side _ _ keep)).elim
    · exact (no q' keep h).elim
  have makeX := make_pin_four four mx
  obtain ⟨side,none⟩ := emptyHalf
  cases side with
  | front =>
    have gone := noSide a ma .front (fun q kept h => none q kept (by
      simpa [groundAt,swap,mergeHalves,kept] using h))
    have eq : x = right := by
      funext z q
      cases turn : Side.front.keeps q
      · simp [x,mergeHalves,turn]
      · have off : Side.back.keeps q = false := by simp [back,turn]
        simp [x,left,mergeHalves,turn,gone z q,show right z q = .empty from cut_spatial_confined b .back _ _ off]
    refine ⟨a,pin spatial x,ma,makeX,?_,made_nonempty makeX⟩
    have cutPin := cut_idempotent_of_confined_K (pin spatial x) .back (four_closure_K four _ makeX)
      (fun z q off => pin_confined x q (fun t => by rw [eq]; exact cut_spatial_confined b .back _ _ off) z)
    change pin spatial x = mergeHalves left (cut spatial (pin spatial x) .back)
    rw [cutPin]
    funext z q
    cases turn : Side.front.keeps q
    · simp [mergeHalves,turn]
    · have off : Side.back.keeps q = false := by simp [back,turn]
      have blank := pin_confined x q (fun t => by rw [eq]; exact cut_spatial_confined b .back _ _ off) z
      simp [mergeHalves,turn,left,gone z q,blank]
  | back =>
    have gone := noSide b mb .back (fun q kept h => none q kept (by
      have off : Side.front.keeps q = false := by
        rw [back] at kept; cases turn : Side.front.keeps q <;> simp [turn] at kept ⊢
      simpa [groundAt,swap,mergeHalves,off] using h))
    have eq : x = left := by
      funext z q
      cases turn : Side.front.keeps q
      · simp [x,right,mergeHalves,turn,gone z q,show left z q = .empty from cut_spatial_confined a .front _ _ turn]
      · simp [x,mergeHalves,turn]
    refine ⟨pin spatial x,b,makeX,mb,?_,made_nonempty makeX⟩
    have cutPin := cut_idempotent_of_confined_K (pin spatial x) .front (four_closure_K four _ makeX)
      (fun z q off => pin_confined x q (fun t => by rw [eq]; exact cut_spatial_confined a .front _ _ off) z)
    change pin spatial x = mergeHalves (cut spatial (pin spatial x) .front) right
    rw [cutPin]
    funext z q
    cases turn : Side.front.keeps q
    · have blank := pin_confined x q (fun t => by rw [eq]; exact cut_spatial_confined a .front _ _ turn) z
      simp [mergeHalves,turn,right,gone z q,blank]
    · simp [mergeHalves,turn]

/-- Stack-only traces retain their exact operation count. -/
inductive CountedStack : Skeleton c → Skeleton c → Nat → Prop where
  | nil : CountedStack x x 0
  | cons : SingleLayerFeed feed → NonemptyGrid spatial (stack spatial x feed) →
      CountedStack (stack spatial x feed) y n → CountedStack x y (n+1)

theorem countedStack_append {x y : Skeleton c} {n : Nat} (t : CountedStack x y n) : StackAppend x y := by
  induction t with
  | nil => exact .refl
  | @cons feed x y n made live _ ih =>
    exact (altTail% stackAppend_trans) (.step .refl made live) ih

/-- The cost-sensitive physical replay obligation for crossing a light pin. -/
def LightReplay (c : Config) : Prop :=
  ∀ {x y : Skeleton c} {m : Nat}, SpatialMake x → CountedStack x y m → LightPin y →
    ∃ r, CountedStack (pin spatial x) (pin spatial y) r ∧
      r ≤ m + 1 ∧ ((∀ q, groundAt y q → groundAt x q) → r ≤ m)

inductive AlternatingOp where
  | P | S
  deriving DecidableEq

inductive AlternatingRoute : Skeleton c → Skeleton c → List AlternatingOp → Prop where
  | nil : AlternatingRoute x x []
  | lift : NonemptyGrid spatial (pin spatial x) → AlternatingRoute (pin spatial x) y w →
      AlternatingRoute x y (.P :: w)
  | stack : SingleLayerFeed feed → NonemptyGrid spatial (stack spatial x feed) →
      AlternatingRoute (stack spatial x feed) y w → AlternatingRoute x y (.S :: w)

private theorem countedRoute {x y z : Skeleton c} {m : Nat} {w : List AlternatingOp}
    (stacks : CountedStack x y m) (rest : AlternatingRoute y z w) :
    AlternatingRoute x z (List.replicate m .S ++ w) := by
  induction stacks with
  | nil => exact rest
  | cons made live _ ih =>
    simpa only [List.replicate_succ, List.cons_append] using AlternatingRoute.stack made live (ih rest)

/-- In a uniquely shortest tail, every nonempty stack segment just before a
    non-first light pin fills at least one previously vacant ground column. -/
theorem alternating_light_gap_requires_new_ground (four : c.n = 4) (replay : LightReplay c)
    {x y goal : Skeleton c} {m : Nat} {w : List AlternatingOp} (made : SpatialMake x)
    (stacks : CountedStack (pin spatial x) y m) (positive : 0 < m) (light : LightPin y)
    (suffix : AlternatingRoute (pin spatial y) goal w)
    (unique : ∀ w', AlternatingRoute x goal w' → w'.length ≤ m + 2 + w.length →
      w' = .P :: List.replicate m .S ++ .P :: w) :
    ∃ q, groundAt y q ∧ ¬ groundAt (pin spatial x) q := by
  apply Classical.byContradiction
  intro noNew
  have no : ∀ q, groundAt y q → groundAt (pin spatial x) q := by
    intro q current
    apply Classical.byContradiction
    exact fun old => noNew ⟨q,current,old⟩
  obtain ⟨r,rewritten,_,noExtra⟩ := replay (make_pin_four four made) stacks light
  have bound := noExtra no
  have first := make_pin_four four made
  have second := make_pin_four four first
  have run := AlternatingRoute.lift (made_nonempty first)
    (AlternatingRoute.lift (made_nonempty second) (countedRoute rewritten suffix))
  have ext := unique _ run (by simp; omega)
  cases m with
  | zero => omega
  | succ m => simp [List.replicate_succ] at ext

/-- A bounded run of deep events, reset by each light event. -/
inductive DeepRuns : Nat → List Bool → Prop where
  | nil : DeepRuns credit []
  | light : DeepRuns 2 w → DeepRuns credit (false :: w)
  | deep : DeepRuns credit w → DeepRuns (credit+1) (true :: w)

private theorem deepRuns_length {w : List Bool} {credit : Nat} (runs : DeepRuns credit w) :
    w.length ≤ 3 * (w.count false) + credit := by
  induction runs with
  | nil => simp
  | light _ ih => simp at *; omega
  | deep _ ih => simp at *; omega

/-- The arithmetic conclusion of Paper VII once the light events have been
    assigned distinct newly occupied ground columns. -/
theorem four_alternating_bound_of_ground_count {w : List Bool} {vacant : Nat}
    (runs : DeepRuns 2 w) (charged : w.count false ≤ vacant) (two : vacant ≤ 2) :
    w.length ≤ 3 * vacant + 2 ∧ w.length ≤ 8 := by
  have bound := deepRuns_length runs
  omega

theorem four_not_nine_alternating_of_ground_count {w : List Bool} {vacant : Nat}
    (runs : DeepRuns 2 w) (charged : w.count false ≤ vacant) (two : vacant ≤ 2)
    (nine : 9 ≤ w.length) : False := by
  have bound := (four_alternating_bound_of_ground_count runs charged two).2
  omega

/-- At height two the lifted result reads only the input's ground row. If
    a stack segment adds no ground column, all its steps can be erased. -/
theorem two_layer_light_replay_without_growth (four : c.n = 4) (height : c.H = 2)
    {x y : Skeleton c} {m : Nat} (made : SpatialMake x) (stacks : CountedStack x y m)
    (light : LightPin y) (sameGround : ∀ q, groundAt y q → groundAt x q) :
    CountedStack (pin spatial x) (pin spatial y) 0 := by
  have controls := four_closure_K four x made
  have append := countedStack_append stacks
  have pref := stackAppend_columnPrefix controls append
  have same (q : Fin c.n) : y ⟨0,c.heightPositive⟩ q = x ⟨0,c.heightPositive⟩ q := by
    by_cases live : groundAt y q
    · have kept := columnPrefix_keeps pref (⟨0,q⟩ : Site c.n)
        (by simpa [Grid.raw,groundAt,c.heightPositive] using sameGround q live)
      simpa [Grid.raw,c.heightPositive] using kept
    · have old : ¬ groundAt x q := fun h => live (groundAt_append controls append q h)
      exact (Classical.not_not.mp live).trans (Classical.not_not.mp old).symm
  have before : LightPin x := by
    intro deep
    obtain ⟨q,lo,hi⟩ := deep
    have pass (r : Nat) (h : CrystalAt x r q) : CrystalAt y r q := by
      have kept := columnPrefix_keeps pref (⟨r,q⟩ : Site c.n) (by simp [CrystalAt] at h; rw [h]; decide)
      exact kept.trans h
    exact light ⟨q,pass _ lo,pass _ hi⟩
  have eq : pin spatial x = pin spatial y := by
    rw [light_pin_eq_lift x (by omega) controls before,
      light_pin_eq_lift y (by omega) (stackAppend_preserves_K controls append) light]
    funext z q
    have fit := z.isLt
    by_cases zero : z.val = 0
    · simp [lightLift,zero,same q]
    · have pred : z.val - 1 = 0 := by omega
      have atZero : (⟨z.val-1,by omega⟩ : Fin c.H) = ⟨0,c.heightPositive⟩ := Fin.ext pred
      simp [lightLift,zero,atZero,same q]
  rw [← eq]
  exact .nil

/-- Capacity and inclusion for vacant columns. The count is over the width,
    so this argument is independent of the manufacturing height. -/
noncomputable def vacantGround (x : Skeleton c) : Nat := by
  classical
  exact ((List.finRange c.n).filter fun q => decide (¬ groundAt x q)).length

private theorem vacant_le {x y : Skeleton c} (monotone : ∀ q, groundAt x q → groundAt y q) :
    vacantGround y ≤ vacantGround x := by
  classical
  unfold vacantGround
  apply List.Sublist.length_le
  induction (List.finRange c.n) with
  | nil => exact .slnil
  | cons q qs ih =>
    simp only [List.filter_cons]
    by_cases yFilled : groundAt y q
    · by_cases xFilled : groundAt x q
      · simpa [yFilled,xFilled] using ih
      · simpa [yFilled,xFilled] using List.Sublist.cons q ih
    · have xBlank := fun hx => yFilled (monotone q hx)
      change ¬ groundAt x q at xBlank
      simpa [yFilled,xBlank] using List.Sublist.cons_cons q ih

private theorem vacant_lt {x y : Skeleton c} (monotone : ∀ q, groundAt x q → groundAt y q)
    (new : ∃ q, groundAt y q ∧ ¬ groundAt x q) : vacantGround y < vacantGround x := by
  classical
  obtain ⟨q,filled,blank⟩ := new
  have proofFilter (qs : List (Fin c.n)) :
      ((qs.filter fun j => decide (¬ groundAt y j)).length ≤
        (qs.filter fun j => decide (¬ groundAt x j)).length) ∧
      (q ∈ qs → (qs.filter fun j => decide (¬ groundAt y j)).length <
        (qs.filter fun j => decide (¬ groundAt x j)).length) := by
    induction qs with
    | nil => simp
    | cons a rest ih =>
      by_cases inY : groundAt y a
      · by_cases inX : groundAt x a
        · have distinct : q ≠ a := fun equal => blank (equal ▸ inX)
          simpa [inY,inX,distinct] using ih
        · simpa [inY,inX] using And.intro (Nat.le_succ_of_le ih.1)
            (fun _ : q ∈ a :: rest => Nat.lt_succ_of_le ih.1)
      · have notX := fun old => inY (monotone a old)
        have distinct : q ≠ a := fun equal => inY (equal ▸ filled)
        change ¬ groundAt x a at notX
        simpa [inY,notX,distinct] using ih
  exact (proofFilter (List.finRange c.n)).2 (by simp)

/-- A light-event list bounded by the actual decrease in available ground space.
    Every transition may add several columns, while a charged light event needs one. -/
inductive GroundCharges : Nat → Nat → List Bool → Prop where
  | nil (monotone : finish ≤ start) : GroundCharges start finish []
  | deep (monotone : middle ≤ start) : GroundCharges middle finish w → GroundCharges start finish (true :: w)
  | light (growth : middle < start) : GroundCharges middle finish w → GroundCharges start finish (false :: w)

theorem groundCharges_count {a b : Nat} {w : List Bool} (trace : GroundCharges a b w) :
    w.count false + b ≤ a := by
  induction trace with
  | nil h => simpa using h
  | deep h _ ih => simp; omega
  | light h _ ih => simp; omega

theorem four_alternating_bound_of_charged_trace {w : List Bool} {initial final : Nat}
    (runs : DeepRuns 2 w) (charged : GroundCharges initial final w) (capacity : initial ≤ 2) :
    w.length ≤ 8 := by
  have h := groundCharges_count charged
  exact (four_alternating_bound_of_ground_count runs (by omega) capacity).2

/-- A tail that starts with a pin and has stacks in every internal gap. -/
inductive AlternatingStages : Skeleton c → Skeleton c → List AlternatingOp → List Bool → Prop where
  | last : (tag = true ↔ DeepPin x) → CountedStack (pin spatial x) goal m →
      AlternatingStages x goal (.P :: List.replicate m .S) [tag]
  | next : (tag = true ↔ DeepPin x) → 0 < m → CountedStack (pin spatial x) y m →
      AlternatingStages y goal w events →
      AlternatingStages x goal (.P :: List.replicate m .S ++ w) (tag :: events)

private theorem stages_route (four : c.n = 4) {x goal : Skeleton c} {w tags}
    (trace : AlternatingStages x goal w tags) (made : SpatialMake x) : AlternatingRoute x goal w := by
  induction trace with
  | last _ stacks =>
    refine .lift (made_nonempty (make_pin_four four made)) ?_
    simpa only [List.append_nil] using countedRoute stacks .nil
  | next _ _ stacks rest ih =>
    have pinMade := make_pin_four four made
    have tailMade := stackAppend_preserves_spatialMake pinMade (countedStack_append stacks)
    exact .lift (made_nonempty pinMade) (countedRoute stacks (ih tailMade))

/-- The comparison ranges over all real final-exchange roots and all paid tails. -/
def UniqueShortestTail (goal : Skeleton c) (word : List AlternatingOp) : Prop :=
  ∀ r w, AlternatingSwapRoot r → AlternatingRoute r goal w → w.length ≤ word.length → w = word

private theorem route_local_unique {x goal : Skeleton c} {w}
    (unique : ∀ w', AlternatingRoute x goal w' → w'.length ≤ w.length → w' = w)
    {y : Skeleton c} {m : Nat} (pinLive : NonemptyGrid spatial (pin spatial x))
    (stacks : CountedStack (pin spatial x) y m) {tail} (eq : w = .P :: List.replicate m .S ++ tail) :
    ∀ w', AlternatingRoute y goal w' → w'.length ≤ tail.length → w' = tail := by
  intro w' alt bound
  have compared := unique _ (.lift pinLive (countedRoute stacks alt)) (by rw [eq]; simp; omega)
  rw [eq] at compared
  exact List.append_cancel_left (List.cons.inj compared).2

private def leadingDeep : List Bool → Nat
  | true :: w => 1 + leadingDeep w
  | _ => 0

private def noTriple : List Bool → Prop
  | [] => True
  | tag :: w => leadingDeep (tag :: w) ≤ 2 ∧ noTriple w

private theorem runs_of_noTriple {w : List Bool} {credit : Nat}
    (all : noTriple w) (enough : leadingDeep w ≤ credit) : DeepRuns credit w := by
  induction w generalizing credit with
  | nil => exact .nil
  | cons tag w ih =>
    have suffix : noTriple w := all.2
    cases tag with
    | false =>
      have bound : leadingDeep w ≤ 2 := by cases w with
        | nil => decide
        | cons _ _ => exact suffix.1
      exact .light (ih suffix bound)
    | true =>
      cases credit with
      | zero => have : 1 + leadingDeep w ≤ 0 := enough; omega
      | succ k => exact .deep (ih suffix (by change 1 + leadingDeep w ≤ k+1 at enough; omega))

private theorem stages_noTriple {H : Nat} {pos : 0 < H} (height : 2 ≤ H)
    {x goal : Skeleton (AlternatingFour H pos)} {w tags} (trace : AlternatingStages x goal w tags) :
    noTriple tags := by
  induction trace with
  | @last tag x goal m typed stacks =>
    cases tag <;> simp [noTriple,leadingDeep]
  | @next tag x m y goal u ev typed nz stacks rest ih =>
    refine ⟨?_,ih⟩
    cases tag with
    | false => exact Nat.zero_le _
    | true =>
      cases rest with
      | @last second _ _ m₂ typed₂ _ => cases second <;> decide
      | @next second _ m₂ z _ u₂ ev₂ typed₂ _ stacks₂ tail =>
        cases second with
        | false => exact Nat.le_succ _
        | true =>
          have forbidden : ¬ DeepPin z := fun d => four_no_three_deep_pins height
            (countedStack_append stacks) (countedStack_append stacks₂) (typed.mp rfl) (typed₂.mp rfl) d
          cases tail with
          | @last third _ _ _ typed₃ _ =>
            cases third
            · decide
            · exact (forbidden (typed₃.mp rfl)).elim
          | @next third _ _ _ _ _ _ typed₃ _ _ _ =>
            cases third
            · exact Nat.le_refl _
            · exact (forbidden (typed₃.mp rfl)).elim

private theorem stages_deepRuns {H : Nat} {pos : 0 < H} (height : 2 ≤ H)
    {x goal : Skeleton (AlternatingFour H pos)} {w tags} (trace : AlternatingStages x goal w tags) :
    DeepRuns 2 tags := by
  have all := stages_noTriple height trace
  apply runs_of_noTriple all
  cases tags with
  | nil => decide
  | cons _ _ => exact all.1

private theorem stages_head {x goal : Skeleton c} {w tags} (t : AlternatingStages x goal w tags) :
    ∃ b bs tail, tags = b :: bs ∧ w = .P :: tail ∧ (b = true ↔ DeepPin x) := by
  cases t with
  | last typed _ => exact ⟨_,[],_,rfl,rfl,typed⟩
  | next typed _ _ _ => exact ⟨_,_,_,rfl,rfl,typed⟩

private theorem stages_charges (four : c.n = 4) (replay : LightReplay c)
    {x goal : Skeleton c} {w tags} (trace : AlternatingStages x goal w tags) (made : SpatialMake x)
    (unique : ∀ w', AlternatingRoute x goal w' → w'.length ≤ w.length → w' = w) :
    GroundCharges (vacantGround x) 0 tags.tail := by
  induction trace with
  | last _ _ => exact .nil (Nat.zero_le _)
  | @next tag x m y goal w tags typed positive stacks rest ih =>
    have pinMade := make_pin_four four made
    have chain := countedStack_append stacks
    have yMade := stackAppend_preserves_spatialMake pinMade chain
    have localUnique := route_local_unique unique (made_nonempty pinMade) stacks rfl
    have charges := ih yMade localUnique
    have monotone (q : Fin c.n) (h : groundAt x q) : groundAt y q :=
      groundAt_append (four_closure_K four _ pinMade) chain q (groundAt_pin (x := x) q h)
    obtain ⟨b,bs,suffix,listEq,wordEq,classify⟩ := stages_head rest
    have arrival := stages_route four rest yMade
    rw [wordEq] at arrival
    rw [listEq] at charges ⊢
    cases b with
    | true => exact .deep (vacant_le monotone) charges
    | false =>
      have clean : LightPin y := fun d => Bool.noConfusion (classify.mpr d)
      cases arrival with
      | lift _ tail =>
        have new := alternating_light_gap_requires_new_ground four replay made stacks positive clean tail
          (fun u run le => unique u run (by rw [wordEq]; simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using le) |>.trans
            (by rw [wordEq]))
        exact .light (vacant_lt monotone (new.imp fun q h => ⟨h.1,fun old => h.2 (groundAt_pin (x := x) q old)⟩)) charges

private theorem first_pin_cannot_move {x goal : Skeleton c} {w tags} (four : c.n = 4)
    (root : AlternatingSwapRoot x) (trace : AlternatingStages x goal w tags)
    (unique : UniqueShortestTail goal w) : ¬ AlternatingSwapRoot (pin spatial x) := by
  intro successor
  have made : SpatialMake x := by
    obtain ⟨a,b,ma,mb,rfl,live⟩ := root
    exact .binary (.swap .front) ma mb live
  obtain ⟨_,_,tail,_,eq,_⟩ := stages_head trace
  have route := stages_route four trace made
  rw [eq] at route
  cases route with
  | lift _ smaller =>
    have same := unique (pin spatial x) tail successor smaller (by rw [eq]; simp)
    have sizes := congrArg List.length (same.trans eq)
    simp at sizes

private theorem two_ground_capacity {H : Nat} {pos : 0 < H} {x : Skeleton (AlternatingFour H pos)}
    (ha : ∃ q, Side.front.keeps q = true ∧ groundAt x q)
    (hb : ∃ q, Side.back.keeps q = true ∧ groundAt x q) : vacantGround x ≤ 2 := by
  classical
  have front (q : Fin 4) (ok : Side.front.keeps q = true) : q = 0 ∨ q = 1 := by
    have bound : q.val < 2 := of_decide_eq_true ok
    by_cases h : q.val = 0
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by change q.val = 1; omega))
  have back (q : Fin 4) (ok : Side.back.keeps q = true) : q = 2 ∨ q = 3 := by
    have bound : 2 ≤ q.val := of_decide_eq_true ok
    have upper := q.isLt
    by_cases h : q.val = 2
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by change q.val = 3; omega))
  obtain ⟨a,af,av⟩ := ha
  obtain ⟨b,bf,bv⟩ := hb
  change (([0,1,2,3] : List (Fin 4)).filter fun q => decide (¬ groundAt x q)).length ≤ 2
  by_cases a0 : groundAt x 0 <;> by_cases a1 : groundAt x 1 <;>
    by_cases a2 : groundAt x 2 <;> by_cases a3 : groundAt x 3 <;>
    rcases front a af with rfl | rfl <;> rcases back b bf with rfl | rfl <;>
    simp_all

/-- Paper VII, Theorem 3.1, reduced to cost-preserving physical light replay. -/
theorem four_alternating_bound_of_lightReplay {H : Nat} {pos : 0 < H} (height : 2 ≤ H)
    (replay : LightReplay (AlternatingFour H pos)) {x goal : Skeleton (AlternatingFour H pos)}
    {w tags} (root : AlternatingSwapRoot x) (trace : AlternatingStages x goal w tags)
    (unique : UniqueShortestTail goal w) : tags.length ≤ 3 * vacantGround x + 2 ∧ tags.length ≤ 8 := by
  have blocked := first_pin_cannot_move rfl root trace unique
  have both (side : Side) : ∃ q, side.keeps q = true ∧ groundAt x q := by
    apply Classical.byContradiction
    intro missing
    exact blocked (four_pin_swap_root_of_empty_half rfl root ⟨side,fun q h live => missing ⟨q,h,live⟩⟩)
  have capacity := two_ground_capacity (both .front) (both .back)
  have first : DeepPin x := by
    apply Classical.byContradiction
    exact fun clean => blocked (four_light_pin_swap_root rfl height root clean)
  have made : SpatialMake x := by
    obtain ⟨a,b,ma,mb,rfl,live⟩ := root
    exact .binary (.swap .front) ma mb live
  have charges := groundCharges_count (stages_charges rfl replay trace made (fun w' r h => unique x w' root r h))
  have runs := stages_deepRuns height trace
  obtain ⟨b,bs,_,eq,_,classified⟩ := stages_head trace
  have isDeep := classified.mpr first
  rw [eq,isDeep] at charges
  apply four_alternating_bound_of_ground_count runs _ capacity
  rw [eq,isDeep]
  simpa using charges

theorem four_not_nine_alternating_of_lightReplay {H : Nat} {pos : 0 < H} (height : 2 ≤ H)
    (replay : LightReplay (AlternatingFour H pos)) {x goal : Skeleton (AlternatingFour H pos)}
    {w tags} (root : AlternatingSwapRoot x) (trace : AlternatingStages x goal w tags) (nine : 9 ≤ tags.length) :
    ¬ UniqueShortestTail goal w := by
  intro unique
  have bound := (four_alternating_bound_of_lightReplay height replay root trace unique).2
  omega

private theorem lightLift_read_succ (x : Skeleton c) (z : Nat) (q : Fin c.n) (fit : z+1 < c.H) :
    Grid.raw .empty (lightLift x) ⟨z+1,q⟩ = Grid.raw .empty x ⟨z,q⟩ := by
  simp [lightLift,Grid.raw,fit,show z < c.H by omega]

private theorem lightLift_read_floor (x : Skeleton c) (q : Fin c.n) :
    Grid.raw .empty (lightLift x) ⟨0,q⟩ = if x ⟨0,c.heightPositive⟩ q = .empty then .empty else .P := by
  simp [lightLift,Grid.raw,c.heightPositive]

private theorem lightLift_delta_succ (x y : Skeleton c) (z : Nat) (q : Fin c.n) (fit : z+1 < c.H) :
    deltaRaw (lightLift x) (lightLift y) ⟨z+1,q⟩ = deltaRaw x y ⟨z,q⟩ := by
  simp only [deltaRaw,lightLift_read_succ _ _ _ fit]

private theorem lifted_column_prefix {x y : Skeleton c} (before : ColumnPrefix x y) :
    ColumnPrefix (lightLift x) (lightLift y) := by
  intro q
  obtain ⟨stop,hstop,read,crystals⟩ := before q
  by_cases zero : stop = 0
  · subst stop
    have empty : ∀ z, x z q = .empty := by simpa using read
    have crystalFree : ∀ z, y z q ≠ .C := by
      intro z hit; have := crystals z hit; omega
    refine ⟨0,Nat.zero_le _,fun z => by simp [lightLift,empty],?_⟩
    intro z hit
    exfalso
    unfold lightLift at hit
    split at hit
    · split at hit <;> contradiction
    · exact crystalFree _ hit
  refine ⟨min c.H (stop+1),Nat.min_le_left _ _,?_,?_⟩
  · intro z
    have fit := z.isLt
    cases z with
    | mk z fit =>
      cases z with
      | zero =>
        have within : 0 < min c.H (stop+1) := by omega
        have present : 0 < stop := by omega
        simp [lightLift,within, read ⟨0,fit⟩,present]
      | succ z =>
        have low : z < c.H := by omega
        have within : z+1 < min c.H (stop+1) ↔ z < stop := by omega
        simpa [lightLift,within] using read ⟨z,low⟩
  · intro z h
    have nonzero : z.val ≠ 0 := by
      intro bottom
      simp only [lightLift,bottom,ite_true] at h
      split at h <;> contradiction
    have low := crystals ⟨z.val-1,by have := z.isLt; omega⟩ (by simpa [lightLift,nonzero] using h)
    change z.val - 1 < stop at low
    have fit := z.isLt
    omega

private theorem lift_appendable {x y : Skeleton c} (possible : AppendableDelta x y) :
    AppendableDelta (lightLift x) (lightLift y) := by
  have pref := lifted_column_prefix possible.1
  refine ⟨pref,columnPrefix_delta_crystal_free pref,?_⟩
  let old := deltaRaw x y
  let new := deltaRaw (lightLift x) (lightLift y)
  intro g hg
  obtain ⟨⟨z,q⟩,mem⟩ := adhesionGroup_has_site new c.H hg
  cases z with
  | zero => exact ⟨⟨0,q⟩,mem,Or.inl rfl⟩
  | succ z =>
    have present := (occupied_iff _ _ _).mp (adhesionGroups_occupied new c.H hg mem)
    have fit : z+1 < c.H := present.1
    have lowerFit : z < c.H := by omega
    have transfer : new ⟨z+1,q⟩ = old ⟨z,q⟩ := lightLift_delta_succ x y z q fit
    have source : (⟨z,q⟩ : Site c.n) ∈ occupied old c.H := (occupied_iff _ _ _).mpr
      ⟨lowerFit, fun gap => present.2 (transfer.trans gap)⟩
    obtain ⟨h,hh,inside⟩ := adhesionGroups_cover old c.H source
    obtain ⟨a,ha,support⟩ := possible.2.2 h hh
    have row (p : Site c.n) (hp : p ∈ h) : p.z = z :=
      adhesionGroups_crystal_free_single_layer old c.H (fun p _ => possible.2.1 p) hh p hp _ inside
    let up (p : Site c.n) : Site c.n := ⟨p.z+1,p.q⟩
    have value (p : Site c.n) (hp : p ∈ h) : new (up p) = old p := by
      obtain ⟨r,t⟩ := p
      have same : r = z := row ⟨r,t⟩ hp
      exact lightLift_delta_succ x y r t (same.symm ▸ fit)
    have lifted (p : Site c.n) (hp : p ∈ h) : up p ∈ occupied new c.H :=
      (occupied_iff _ _ _).mpr ⟨by change p.z+1 < c.H; rw [row p hp]; exact fit,
        fun gone => ((occupied_iff _ _ _).mp (adhesionGroups_occupied old c.H hh hp)).2 ((value p hp).symm.trans gone)⟩
    have hpath : ConnectedIn h (connected old) a ⟨z,q⟩ := by
      have path := adhesionGroups_connectedIn old c.H hh ha inside
      unfold ConnectedIn at path ⊢
      clear support
      induction path with
      | seed _ hit => exact .seed ha hit
      | @step p r _ edge rest ih =>
        have inH : r ∈ h := adhesionGroups_closed old c.H hh ha
          (.step (reaches_domain rest) (connected_symmetric old p r ▸ edge)
            (.seed ((adhesionGroups_occupied old c.H hh ha)) (by simp)))
        exact .step ha edge (ih inH)
    have route := reaches_map h (occupied new c.H) (connected old) (connected new)
      (fun p => decide (p = (⟨z,q⟩ : Site c.n))) (fun p => decide (p = (⟨z+1,q⟩ : Site c.n)))
      up lifted (fun p hp t ht edge => by
        simpa [connected,up,value p hp,value t ht,Nat.add_right_cancel_iff] using edge)
      (fun p hp hit => by
        have same := of_decide_eq_true hit
        exact .seed (lifted p hp) (by simp [same,up])) hpath
    have member : up a ∈ g := adhesionGroups_closed new c.H hg mem route
    refine ⟨up a,member,Or.inr ?_⟩
    rcases a with ⟨r,t⟩
    change Grid.raw .empty (lightLift y) ⟨r,t⟩ ≠ .empty
    cases r with
    | zero =>
      have alive := ((occupied_iff _ _ _).mp (adhesionGroups_occupied old c.H hh ha)).2
      have lower : y ⟨0,c.heightPositive⟩ t ≠ .empty := by
        intro blank
        exact alive (by simp [deltaRaw,old,Grid.raw,c.heightPositive,blank])
      rw [lightLift_read_floor,ite_eq_right lower]
      decide
    | succ r =>
      have siteRow := row ⟨r+1,t⟩ ha
      change r+1 = z at siteRow
      rw [lightLift_read_succ _ _ _ (by omega)]
      exact support.resolve_left (by simp)

/-- A light pin commutes with a stack segment at the level of manufacturability.
    The reconstructed segment is allowed to split an original feed into
    multiple single-layer feeds. -/
theorem four_light_replay_uncounted (four : c.n = 4) (height : 2 ≤ c.H)
    {x y : Skeleton c} (made : SpatialMake x) (append : StackAppend x y) (light : LightPin y) :
    StackAppend (pin spatial x) (pin spatial y) := by
  have kx := four_closure_K four x made
  have ky := stackAppend_preserves_K kx append
  have pref := stackAppend_columnPrefix kx append
  have clean : LightPin x := by
    rintro ⟨q,a,b⟩
    have carries {r : Nat} (h : CrystalAt x r q) : CrystalAt y r q :=
      (columnPrefix_keeps pref ⟨r,q⟩ (fun gap => Role.noConfusion (gap.symm.trans h))).trans h
    exact light ⟨q,carries a,carries b⟩
  apply (stackAppend_iff_appendable _ _ (four_closure_K four _ (make_pin_four four made))).mpr
  rw [light_pin_eq_lift x height kx clean,light_pin_eq_lift y height ky light]
  exact lift_appendable ((stackAppend_iff_appendable _ _ kx).mp append)

/-- The exact repeated `PS` word, with no omitted stack between pairs. -/
def alternatingPS : Nat → List AlternatingOp
  | 0 => []
  | k+1 => .P :: .S :: alternatingPS k

private theorem alternatingPS_stages {x goal : Skeleton c} {k : Nat} (positive : 0 < k)
    (route : AlternatingRoute x goal (alternatingPS k)) :
    ∃ tags, tags.length = k ∧ AlternatingStages x goal (alternatingPS k) tags := by
  classical
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    change AlternatingRoute x goal (.P :: .S :: alternatingPS k) at route
    cases route with
    | lift _ afterPin =>
      cases afterPin with
      | stack feed live remaining =>
        let tag : Bool := decide (DeepPin x)
        have typed : tag = true ↔ DeepPin x := decide_eq_true_iff
        have one := CountedStack.cons feed live CountedStack.nil
        cases k with
        | zero =>
          cases remaining
          exact ⟨[tag],rfl,.last typed one⟩
        | succ k =>
          obtain ⟨tags,size,steps⟩ := ih (by omega) remaining
          exact ⟨tag :: tags, by simp [size], .next typed (by decide) one steps⟩

/-- Paper VII, Corollary 3.2, with the cost-preserving replay obligation explicit. -/
theorem four_PS_nine_not_unique_of_lightReplay {H : Nat} {pos : 0 < H} (height : 2 ≤ H)
    (replay : LightReplay (AlternatingFour H pos)) {x goal : Skeleton (AlternatingFour H pos)}
    (root : AlternatingSwapRoot x) (route : AlternatingRoute x goal (alternatingPS 9)) :
    ¬ UniqueShortestTail goal (alternatingPS 9) := by
  obtain ⟨tags,size,steps⟩ := alternatingPS_stages (by decide) route
  exact four_not_nine_alternating_of_lightReplay height replay root steps (by omega)

/-- Dropping the manufacturing condition would let a nominally light pin
    settle floating material. A single suspended ordinary cell is enough. -/
theorem floating_light_pin_changes_more_than_lift :
    let c : Config := ⟨4,3,by decide,by decide⟩
    let floating : Skeleton c := fun z q => if z.val = 1 ∧ q.val = 0 then .N else .empty
    LightPin floating ∧ pin spatial floating ≠ lightLift floating := by
  dsimp only
  constructor
  · rintro ⟨q,lo,_⟩
    change (if 1 = 1 ∧ q.val = 0 then Role.N else .empty) = .C at lo
    split at lo <;> contradiction
  · intro equal
    have atFloor := congrFun (congrFun equal ⟨0,by decide⟩) ⟨0,by decide⟩
    exact Role.noConfusion (show Role.N = Role.empty from atFloor)

end TMAM
