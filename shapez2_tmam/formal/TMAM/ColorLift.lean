import TMAM.Support

namespace TMAM

theorem make_of_spatial_base (x : Shape c) (base : Base spatial (erase x)) : Make x :=
  MakeWith.base base

private def defaultLabel : Role → Cell
  | .empty => .empty
  | .N => .ordinary .circle .uncolored
  | .C => .crystal .uncolored
  | .P => .pin

theorem collapse_lift (raw : Raw c.n Role) (height : Nat) (fusion : List (Group c.n))
    (x : Shape c) (shape : erase x = collapse c .empty id raw height fusion) :
    ∃ input : Raw c.n Cell, (∀ p, (input p).role = raw p) ∧
      collapse c .empty Cell.role input height fusion = x := by
  classical
  let realizable (src : Site c.n) := ∃ dest : Site c.n, dest.z < c.H ∧
    (dest, src) ∈ settlement raw height fusion
  let labelAt (p : Site c.n) (within : p.z < c.H) : Cell := x ⟨p.z, within⟩ p.q
  let input : Raw c.n Cell := fun p =>
    if h : realizable p then labelAt h.choose h.choose_spec.1 else defaultLabel (raw p)
  have readBack {p source : Site c.n} (within : p.z < c.H)
      (origin : (p, source) ∈ settlement raw height fusion) :
      (labelAt p within).role = raw source := by
    have cell := congrFun (congrFun shape ⟨p.z, within⟩) p.q
    change (labelAt p within).role = select .empty raw (settlement raw height fusion) p at cell
    exact cell.trans (select_settlement_source Role.empty id raw height fusion origin)
  have sameRole (p : Site c.n) : (input p).role = raw p := by
    unfold input
    split
    · rename_i found
      exact readBack found.choose_spec.1 found.choose_spec.2
    · cases raw p <;> rfl
  refine ⟨input, sameRole, ?_⟩
  have roleMap : (fun p => (input p).role) = raw := funext sameRole
  have projected : erase (collapse c .empty Cell.role input height fusion) = erase x := by
    rw [collapse_erase, roleMap, shape]
  funext z q
  let p : Site c.n := ⟨z.val, q⟩
  by_cases alive : x z q = .empty
  · have skeleton := congrFun (congrFun projected z) q
    simp only [erase, alive] at skeleton
    generalize output : collapse c .empty Cell.role input height fusion z q = cell at skeleton ⊢
    cases cell <;> simp_all [Cell.role]
  · have projectedLive : collapse c .empty id raw height fusion z q ≠ .empty := by
      have same := congrFun (congrFun shape z) q
      intro zero
      have impossible : (x z q).role = .empty := same.trans zero
      generalize output : x z q = cell at impossible alive
      cases cell <;> simp_all [Cell.role]
    change select .empty raw (settlement raw height fusion) p ≠ .empty at projectedLive
    obtain ⟨src, origin, _⟩ := select_origin Role.empty raw _ projectedLive
    have typedOrigin : (p, src) ∈ settlement raw height fusion := origin
    have hasDest : realizable src := ⟨p, z.isLt, typedOrigin⟩
    have dest : hasDest.choose = p := settlement_unique_destination _ _ _ hasDest.choose_spec.2 typedOrigin
    change select .empty input (settlement (fun p => (input p).role) height fusion) p = x z q
    rw [roleMap]
    have rawMatch : select .empty input (settlement raw height fusion) p = input src := by
      have withRole : (p, src) ∈ settlement (fun p => (input p).role) height fusion := by simpa only [roleMap]
      simpa only [roleMap] using select_settlement_source .empty Cell.role input height fusion withRole
    rw [rawMatch]
    simp [input, hasDest, labelAt, dest, p]

theorem rotate_lift (start : Skeleton c) (turns : Nat) (x : Shape c)
    (shape : erase x = rotate start turns) :
    ∃ input : Shape c, erase input = start ∧ rotate input turns = x := by
  let input : Shape c := fun z q => x z (turnCol q turns)
  refine ⟨input, ?_, ?_⟩
  · funext z q
    have same := congrFun (congrFun shape z) (turnCol q turns)
    change (x z (turnCol q turns)).role = start z (unturnCol (turnCol q turns) turns) at same
    simpa only [erase, input, unturn_turn] using same
  · funext z q
    change x z (turnCol (unturnCol q turns) turns) = x z q
    rw [turn_unturn]

theorem stack_lift (lower upper : Skeleton c) (x : Shape c)
    (shape : erase x = stack spatial lower upper) :
    ∃ a b : Shape c, erase a = lower ∧ erase b = upper ∧ stack labeled a b = x := by
  let raw := stackInput spatial lower upper
  obtain ⟨input, roles, result⟩ := collapse_lift raw (2 * c.H + 1) [] x shape
  let a : Shape c := fun z q => input ⟨z.val, q⟩
  let b : Shape c := fun z q => input ⟨z.val + (c.H + 1), q⟩
  have isEmpty (cell : Cell) (empty : cell.role = .empty) : cell = .empty := by
    cases cell <;> simp_all [Cell.role]
  refine ⟨a, b, ?_, ?_, ?_⟩
  · funext z q
    change (input ⟨z.val, q⟩).role = lower z q
    rw [roles]
    simp [raw, stackInput, spatial, Grid.raw, z.isLt, Nat.lt_succ_of_lt z.isLt]
  · funext z q
    change (input ⟨z.val + (c.H + 1), q⟩).role = upper z q
    rw [roles]
    have high : ¬ z.val + (c.H + 1) < c.H + 1 := by omega
    simp [raw, stackInput, spatial, Grid.raw, z.isLt, high]
  · have assembled : stackInput labeled a b = input := by
      funext p
      unfold stackInput
      split
      · rename_i low
        by_cases within : p.z < c.H
        · simp [Grid.raw, within, a]
        · have emptyRole : (input p).role = .empty := by
            rw [roles]
            simp [raw, stackInput, spatial, low, Grid.raw, within]
          have empty : input p = .empty := isEmpty _ emptyRole
          simp [Grid.raw, within, labeled, empty]
      · rename_i high
        by_cases within : p.z - (c.H + 1) < c.H
        · have level : p.z - (c.H + 1) + (c.H + 1) = p.z := by omega
          simp [Grid.raw, within, b, level]
        · have emptyRole : (input p).role = .empty := by
            rw [roles]
            simp [raw, stackInput, spatial, high, Grid.raw, within]
          have empty : input p = .empty := isEmpty _ emptyRole
          simp [Grid.raw, within, labeled, empty]
    rw [stack, assembled]
    exact result

theorem cut_lift (start : Skeleton c) (side : Side) (x : Shape c)
    (shape : erase x = cut spatial start side) :
    ∃ input : Shape c, erase input = start ∧ cut labeled input side = x := by
  let raw := Grid.raw Role.empty start
  let fusion := fusionGroups raw c.H
  let kept : Raw c.n Role := fun p => if side.keeps p.q then raw p else .empty
  obtain ⟨labels, roles, result⟩ := collapse_lift kept c.H fusion x shape
  let input : Shape c := fun z q =>
    if side.keeps q then labels ⟨z.val, q⟩ else defaultLabel (start z q)
  have projected : erase input = start := by
    funext z q
    unfold erase input
    split
    · rename_i inside
      rw [roles]
      simp [kept, raw, inside, Grid.raw, z.isLt]
    · cases start z q <;> rfl
  have sameRaw (p : Site c.n) : (Grid.raw Cell.empty input p).role = raw p := by
    rw [erase_raw, projected]
  refine ⟨input, projected, ?_⟩
  have trimmed : (fun p => if side.keeps p.q then Grid.raw Cell.empty input p else .empty) = labels := by
    funext p
    have empty (h : kept p = .empty) : labels p = .empty := by
      have role : (labels p).role = .empty := (roles p).trans h
      generalize labels p = cell at role ⊢
      cases cell <;> simp_all [Cell.role]
    by_cases inside : side.keeps p.q = true
    · by_cases within : p.z < c.H
      · simp [inside, Grid.raw, within, input]
      · have absent : kept p = .empty := by simp [kept, raw, inside, Grid.raw, within]
        simp [inside, Grid.raw, within, empty absent]
    · have absent : kept p = .empty := by simp [kept, inside]
      simp [inside, empty absent]
  simp only [cut, labeled]
  rw [show (fun p => (Grid.raw Cell.empty input p).role) = raw from funext sameRaw, trimmed]
  exact result

theorem swap_lift (first second : Skeleton c) (outlet : Side) (x : Shape c)
    (shape : erase x = swap spatial first second outlet) :
    ∃ a b : Shape c, erase a = first ∧ erase b = second ∧ swap labeled a b outlet = x := by
  have combine (left right : Skeleton c)
      (projection : erase x = mergeHalves (cut spatial left .front) (cut spatial right .back)) :
      ∃ a b : Shape c, erase a = left ∧ erase b = right ∧
        mergeHalves (cut labeled a .front) (cut labeled b .back) = x := by
    let front : Shape c := fun z q => if Side.front.keeps q then x z q else .empty
    let back : Shape c := fun z q => if Side.back.keeps q then x z q else .empty
    have opposite (q : Fin c.n) : Side.back.keeps q = !Side.front.keeps q := by
      rw [Bool.eq_iff_iff]
      simp [Side.keeps]
    have frontProjection : erase front = cut spatial left .front := by
      funext z q
      have cell := congrFun (congrFun projection z) q
      by_cases inside : Side.front.keeps q = true
      · simpa [erase, front, mergeHalves, inside] using cell
      · have outside : Side.front.keeps q = false := by cases v : Side.front.keeps q <;> simp_all
        simp [erase, front, inside, Cell.role, cut_spatial_confined left .front z q outside]
    have backProjection : erase back = cut spatial right .back := by
      funext z q
      have cell := congrFun (congrFun projection z) q
      by_cases inside : Side.front.keeps q = true
      · have outside : Side.back.keeps q = false := by simp [opposite, inside]
        simp [erase, back, outside, Cell.role, cut_spatial_confined right .back z q outside]
      · simpa [erase, back, mergeHalves, opposite, inside] using cell
    obtain ⟨a, aRole, aValue⟩ := cut_lift left .front front frontProjection
    obtain ⟨b, bRole, bValue⟩ := cut_lift right .back back backProjection
    refine ⟨a, b, aRole, bRole, ?_⟩
    rw [aValue, bValue]
    funext z q
    by_cases inside : Side.front.keeps q = true <;> simp [mergeHalves, front, back, opposite, inside]
  cases outlet with
  | front => exact combine first second shape
  | back =>
    obtain ⟨b, a, bRole, aRole, result⟩ := combine second first shape
    exact ⟨a, b, aRole, bRole, result⟩

theorem pin_lift (start : Skeleton c) (x : Shape c)
    (shape : erase x = pin spatial start) :
    ∃ input : Shape c, erase input = start ∧ pin labeled input = x := by
  let raw := Grid.raw Role.empty start
  let broken := pinBroken c raw
  let prepared := pinInput spatial start
  obtain ⟨labels, roles, result⟩ := collapse_lift prepared c.H [] x shape
  let keep (p : Site c.n) : Bool := p.z < c.H - 1 && !broken.any (·.contains p)
  let input : Shape c := fun z q =>
    if keep ⟨z.val, q⟩ then labels ⟨z.val + 1, q⟩ else defaultLabel (start z q)
  have projected : erase input = start := by
    funext z q
    unfold erase input
    split
    · rename_i kept
      rw [roles]
      change (if keep ⟨z.val, q⟩ then raw ⟨z.val, q⟩ else .empty) = start z q
      rw [ite_eq_left kept]
      simp [raw, Grid.raw, z.isLt]
    · cases start z q <;> rfl
  have sameRaw (p : Site c.n) : (Grid.raw Cell.empty input p).role = raw p := by
    rw [erase_raw, projected]
  have fixedLabel (p : Site c.n) (fixed : prepared p = .empty ∨ prepared p = .P) :
      labels p = defaultLabel (prepared p) := by
    have h := roles p
    rcases fixed with empty | pinCell
    · rw [empty] at h ⊢
      generalize labels p = cell at h ⊢
      cases cell <;> simp_all [Cell.role, defaultLabel]
    · rw [pinCell] at h ⊢
      generalize labels p = cell at h ⊢
      cases cell <;> simp_all [Cell.role, defaultLabel]
  have before : pinInput labeled input = labels := by
    funext p
    obtain ⟨level, q⟩ := p
    simp only [pinInput, labeled, show (fun p => (Grid.raw Cell.empty input p).role) = raw from funext sameRaw]
    cases level with
    | zero =>
      have either : prepared ⟨0, q⟩ = .empty ∨ prepared ⟨0, q⟩ = .P := by
        change (if raw ⟨0, q⟩ != Role.empty then Role.P else Role.empty) = Role.empty ∨
          (if raw ⟨0, q⟩ != Role.empty then Role.P else Role.empty) = Role.P
        split <;> simp
      rw [fixedLabel _ either]
      change (if (Grid.raw Cell.empty input ⟨0, q⟩).role != Role.empty then Cell.pin else Cell.empty) =
        defaultLabel (if raw ⟨0, q⟩ != Role.empty then Role.P else Role.empty)
      rw [sameRaw]
      split <;> rfl
    | succ level =>
      by_cases kept : keep ⟨level, q⟩ = true
      · have height : level < c.H - 1 := of_decide_eq_true (Bool.and_eq_true_iff.mp kept).1
        have within : level < c.H := by omega
        change (if keep ⟨level, q⟩ then Grid.raw .empty input ⟨level, q⟩ else .empty) =
          labels ⟨level + 1, q⟩
        simp [kept, Grid.raw, within, input]
      · have absent : prepared ⟨level + 1, q⟩ = .empty := by
          change (if keep ⟨level, q⟩ then raw ⟨level, q⟩ else .empty) = .empty
          rw [ite_eq_right kept]
        change (if keep ⟨level, q⟩ then Grid.raw .empty input ⟨level, q⟩ else .empty) =
          labels ⟨level + 1, q⟩
        rw [ite_eq_right kept, fixedLabel _ (Or.inl absent), absent]
        rfl
  exact ⟨input, projected, by rw [pin, before]; exact result⟩

def Tight (x : Shape c) : Prop :=
  ∃ top : Fin c.H, ∀ z q, (z.val ≤ top.val → (x z q).role = .N ∨ (x z q).role = .C) ∧
    (top.val < z.val → x z q = .empty)

theorem crystallize_lift_is_tight (start : Skeleton c) (nonempty : NonemptyGrid spatial start)
    (color : Color) (x : Shape c) (shape : erase x = crystallize spatial color start) : Tight x := by
  let raw := Grid.raw Role.empty start
  let live := occupied raw c.H
  have inside {p : Site c.n} (mem : p ∈ live) : p.z < c.H := by
    have inSites := (List.mem_filter.mp mem).1
    simp only [sites, List.mem_flatMap, List.mem_map, List.mem_range] at inSites
    obtain ⟨z, below, q, _, eq⟩ := inSites
    cases eq
    exact below
  have occupiedAt (z : Fin c.H) (q : Fin c.n) (h : start z q ≠ .empty) :
      (⟨z.val, q⟩ : Site c.n) ∈ live := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_flatMap.mpr ⟨_, List.mem_range.mpr z.isLt, List.mem_map.mpr ⟨q, by simp, rfl⟩⟩,
      by simp [raw, Grid.raw, z.isLt, h]⟩
  obtain ⟨z, q, h⟩ := nonempty
  have levels : (live.map Site.z) ≠ [] := fun empty => by
    have belongs : z.val ∈ live.map Site.z := List.mem_map.mpr ⟨_, occupiedAt z q h, rfl⟩
    simp [empty] at belongs
  have maximum := List.max?_eq_some_max levels
  obtain ⟨p, hp, atLevel⟩ := List.mem_map.mp (List.max?_mem maximum)
  have topBound : p.z < c.H := inside hp
  have greatest (u : Site c.n) (hu : u ∈ live) : u.z ≤ p.z := by
    rw [atLevel]
    exact (List.max?_eq_some_iff.mp maximum).2 _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
  refine ⟨⟨p.z, topBound⟩, fun z q => ⟨?_, ?_⟩⟩
  · intro below
    have fill : (live.any (fun u => z.val ≤ u.z)) = true :=
      List.any_eq_true.mpr ⟨p, hp, by simpa using below⟩
    have value := congrFun (congrFun shape z) q
    change (x z q).role = (if (live.any (fun u => z.val ≤ u.z)) &&
      (start z q == .empty || start z q == .P) then .C else start z q) at value
    rw [value, fill]
    cases start z q <;> decide
  · intro above
    have blank : start z q = .empty := by
      by_cases absent : start z q = .empty
      · exact absent
      · have below := greatest ⟨z.val, q⟩ (occupiedAt z q absent)
        exact False.elim (Nat.not_lt_of_ge below above)
    have noAnchor : (live.any (fun u => z.val ≤ u.z)) = false := by
      cases seen : live.any (fun u => z.val ≤ u.z) with
      | false => rfl
      | true =>
        obtain ⟨u, hu, locate⟩ := List.any_eq_true.mp seen
        have below := greatest u hu
        have higher : z.val ≤ u.z := by simpa using locate
        have topLt : p.z < z.val := above
        omega
    have value := congrFun (congrFun shape z) q
    change (x z q).role = (if (live.any (fun u => z.val ≤ u.z)) &&
      (start z q == .empty || start z q == .P) then .C else start z q) at value
    simp only [noAnchor, Bool.false_and, Bool.false_eq_true, ite_false, blank] at value
    generalize x z q = cell at value ⊢
    cases cell <;> simp_all [Cell.role]

theorem make_lift_of_tight_constructible (construct : ∀ input : Shape c, Tight input → Make input)
    {start : Skeleton c} (made : SpatialMake start) (x : Shape c) (shape : erase x = start) : Make x := by
  induction made generalizing x with
  | base base => exact make_of_spatial_base x (shape.symm ▸ base)
  | @unary start op prior nonempty lift =>
    have output : NonemptyGrid labeled x := by
      change NonemptyGrid spatial (erase x)
      exact shape.symm ▸ nonempty
    have assemble (input : Shape c) (role : erase input = start) (value : op.apply labeled input = x) : Make x :=
      value ▸ MakeWith.unary op (lift input role) (value.symm ▸ output)
    cases op with
    | rotate turns =>
      obtain ⟨input, role, value⟩ := rotate_lift start turns x shape
      exact assemble input role value
    | cut side =>
      obtain ⟨input, role, value⟩ := cut_lift start side x shape
      exact assemble input role value
    | pin =>
      obtain ⟨input, role, value⟩ := pin_lift start x shape
      exact assemble input role value
    | paint color => exact lift x shape
    | crystallize color =>
      exact construct x (crystallize_lift_is_tight start (made_nonempty prior) color x shape)
  | @binary first second op _ _ nonempty liftA liftB =>
    have output : NonemptyGrid labeled x := by
      change NonemptyGrid spatial (erase x)
      exact shape.symm ▸ nonempty
    have assemble (a b : Shape c) (ar : erase a = first) (br : erase b = second)
        (value : op.apply labeled a b = x) : Make x :=
      value ▸ MakeWith.binary op (liftA a ar) (liftB b br) (value.symm ▸ output)
    cases op with
    | swap outlet =>
      obtain ⟨a, b, ar, br, value⟩ := swap_lift first second outlet x shape
      exact assemble a b ar br value
    | stack =>
      obtain ⟨a, b, ar, br, value⟩ := stack_lift first second x shape
      exact assemble a b ar br value

theorem make_iff_spatialMake_of_tight (construct : ∀ input : Shape c, Tight input → Make input)
    (x : Shape c) : Make x ↔ SpatialMake (erase x) :=
  ⟨make_erase x, fun made => make_lift_of_tight_constructible construct made x rfl⟩

theorem crystallize_eq_replace_pin (input : Shape c) (color : Color) (top : Fin c.H) (col : Fin c.n)
    (atPin : input top col = .pin)
    (intact : ∀ z q, z.val ≤ top.val → (z ≠ top ∨ q ≠ col) →
      (input z q).role = .N ∨ (input z q).role = .C)
    (above : ∀ z q, top.val < z.val → input z q = .empty) :
    crystallize labeled color input = fun z q =>
      if z = top ∧ q = col then .crystal color else input z q := by
  let raw := Cell.role ∘ Grid.raw .empty input
  let live := occupied raw c.H
  have witness : (⟨top.val, col⟩ : Site c.n) ∈ live := by
    apply (occupied_iff _ _ _).mpr
    exact ⟨top.isLt, by simp [raw, Grid.raw, top.isLt, atPin, Cell.role]⟩
  funext z q
  change (if (live.any (fun p => z.val ≤ p.z)) &&
    ((input z q).role == .empty || (input z q).role == .P) then .crystal color else input z q) = _
  by_cases there : z = top ∧ q = col
  · obtain ⟨rfl, rfl⟩ := there
    have hit : (live.any fun p => z.val ≤ p.z) = true :=
      List.any_eq_true.mpr ⟨⟨z.val, q⟩, witness, by simp⟩
    rw [hit, atPin]
    simp [Cell.role]
  rw [ite_eq_right there]
  by_cases within : z.val ≤ top.val
  · have outside : z ≠ top ∨ q ≠ col := by
      by_cases equal : z = top
      · exact Or.inr (fun eq => there ⟨equal, eq⟩)
      · exact Or.inl equal
    rcases intact z q within outside with normal | crystal
    · simp [normal]
    · simp [crystal]
  · have none : (live.any fun p => z.val ≤ p.z) = false := by
      cases found : live.any (fun p => z.val ≤ p.z) with
      | false => rfl
      | true =>
        obtain ⟨p, hp, lower⟩ := List.any_eq_true.mp found
        obtain ⟨bound, present⟩ := (occupied_iff _ _ _).mp hp
        have zLe : z.val ≤ p.z := by simpa using lower
        have higher : top.val < p.z := by omega
        have gone := above ⟨p.z, bound⟩ p.q higher
        exact False.elim (present (by simp [raw, Grid.raw, bound, gone, Cell.role]))
    simp [none]

theorem make_floorLayer_at_most_one_pin (feed : Fin c.n → Cell)
    (nonempty : ∃ q, (feed q).role ≠ .empty) (noCrystal : ∀ q, (feed q).role ≠ .C)
    (onePin : ∀ q r, feed q = .pin → feed r = .pin → q = r) :
    Make (floorLayer c .empty feed) := by
  have base (row : Fin c.n → Cell) (isFull : ∃ q, (row q).role ≠ .empty)
      (roles : ∀ q, (row q).role = .empty ∨ (row q).role = .N) : Make (floorLayer c .empty row) := by
    obtain ⟨q, nonempty⟩ := isFull
    apply MakeWith.base
    refine ⟨⟨⟨0, c.heightPositive⟩, q, by simpa [floorLayer, labeled] using nonempty⟩, ?_⟩
    intro z r
    by_cases h : z.val = 0
    · rcases roles r with absent | present
      · exact Or.inl (by simpa [floorLayer, labeled, h] using absent)
      · exact Or.inr ⟨h, by simpa [floorLayer, labeled, h] using present⟩
    · simp [floorLayer, labeled, h, Cell.role]
  have withoutPin (q : Fin c.n) (notPin : feed q ≠ .pin) : (feed q).role = .empty ∨ (feed q).role = .N := by
    cases h : feed q with
    | empty => exact Or.inl rfl
    | ordinary _ _ => exact Or.inr rfl
    | crystal _ => exact False.elim (noCrystal q (by rw [h]; rfl))
    | pin => exact False.elim (notPin h)
  by_cases pins : ∃ q, feed q = .pin
  · obtain ⟨q, pin⟩ := pins
    let row (r : Fin c.n) := if r = q then Cell.empty else feed r
    let pinRow (r : Fin c.n) := if r = q then Cell.pin else Cell.empty
    let lower := floorLayer c .empty row
    let zero : Fin c.H := ⟨0, c.heightPositive⟩
    have prepared : floorLayer c .empty pinRow = groundPins c (fun r => r == q) := by
      funext z r
      by_cases bottom : z.val = 0 <;> by_cases atPin : r = q <;> simp [floorLayer, groundPins, bottom, pinRow, atPin]
    have madePin : Make (floorLayer c .empty pinRow) := prepared.symm ▸ groundPin_make c q
    have finish :
        (fun z r => if z = zero ∧ (pinRow r).role ≠ .empty then pinRow r else lower z r) = floorLayer c .empty feed := by
      funext z r
      have bottom : z = zero ↔ z.val = 0 := ⟨fun eq => congrArg Fin.val eq, fun eq => Fin.ext eq⟩
      by_cases atPin : r = q
      · subst r
        simp [bottom, pinRow, lower, floorLayer, row, pin, Cell.role]
      · simp [atPin, pinRow, lower, floorLayer, row, Cell.role]
    by_cases ordinary : ∃ r, (row r).role ≠ .empty
    · have lowerMade : Make lower := base row ordinary (fun r => by
        by_cases same : r = q
        · simp [row, same, Cell.role]
        · simpa [row, same] using withoutPin r (fun h => same (onePin r q h pin)))
      have lowGround : G (erase lower) := by
        apply solid_columns_grounded
        intro z r above live
        simp [erase, lower, floorLayer, Nat.ne_of_gt above, Cell.role] at live
      have stacked : stack labeled lower (floorLayer c .empty pinRow) = floorLayer c .empty feed := by
        refine (stack_layer_on_grounded labeled cell_role_empty_iff lower lowGround zero pinRow ?_ ?_ (Or.inl rfl)).trans finish
        · intro r
          by_cases atPin : r = q <;> simp [pinRow, atPin, labeled, Cell.role]
        · intro z r _ alive
          by_cases atPin : r = q
          · simp [lower, floorLayer, row, atPin, labeled]
          · simp [pinRow, atPin, labeled] at alive
      rw [← stacked]
      exact MakeWith.binary .stack lowerMade madePin (by
        change NonemptyGrid labeled (stack labeled lower (floorLayer c .empty pinRow))
        rw [stacked]
        exact ⟨zero, q, by simp [floorLayer, zero, pin, labeled, Cell.role]⟩)
    · have exactly : pinRow = feed := by
        funext r
        by_cases atPin : r = q
        · simp [pinRow, atPin, pin]
        · have value : (row r).role = .empty := Decidable.byContradiction (fun h => ordinary ⟨r, h⟩)
          have e := (cell_role_empty_iff _).mp value
          simpa [pinRow, row, atPin] using e.symm
      rwa [exactly] at madePin
  · exact base feed nonempty (fun r => withoutPin r (fun hit => pins ⟨r, hit⟩))

private def ordinaryScaffold : Cell := .ordinary .circle .uncolored

theorem make_tight_column {c : Config} (profile : Fin c.H → Cell) (focus : Fin c.n) (height : Nat)
    (positive : 0 < height) (fits : height ≤ c.H)
    (valid : ∀ z, z.val < height → (profile z).role = .N ∨ (profile z).role = .C) :
    Make (fun z q => if z.val < height then if q = focus then profile z else ordinaryScaffold else .empty) := by
  let desired (z : Fin c.H) (q : Fin c.n) : Cell := if q = focus then profile z else ordinaryScaffold
  let layers (h : Nat) : Shape c := fun z q => if z.val < h then desired z q else .empty
  have roles (z : Fin c.H) (q : Fin c.n) (inside : z.val < height) :
      (desired z q).role = .N ∨ (desired z q).role = .C := by
    by_cases same : q = focus
    · simpa [desired, same] using valid z inside
    · simp [desired, same, ordinaryScaffold, Cell.role]
  have maker (k : Nat) : k ≤ height → 0 < k → Make (layers k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro bounded _
      let target : Fin c.H := ⟨k, by omega⟩
      let feed (q : Fin c.n) : Cell := if (desired target q).role = .C then .pin else desired target q
      let stage : Shape c := fun z q => if z = target then feed q else layers k z q
      have atTarget (q : Fin c.n) : (desired target q).role = .N ∨ (desired target q).role = .C :=
        roles target q (show k < height by omega)
      have material (q : Fin c.n) : (feed q).role ≠ .empty := by
        rcases atTarget q with normal | crystal
        · simp [feed, normal]
        · simp only [feed, crystal, ite_true]
          decide
      have notCrystal (q : Fin c.n) : (feed q).role ≠ .C := by
        rcases atTarget q with normal | crystal
        · simp [feed, normal]
        · simp only [feed, crystal, ite_true]
          decide
      have onlyPin (q : Fin c.n) (pin : feed q = .pin) : q = focus := by
        by_cases equal : q = focus
        · exact equal
        · simp [feed, desired, equal, ordinaryScaffold, Cell.role] at pin
      have feedMade := make_floorLayer_at_most_one_pin feed ⟨focus, material focus⟩ notCrystal
        (fun q r pq pr => (onlyPin q pq).trans (onlyPin r pr).symm)
      have stageNonempty : NonemptyGrid labeled stage := ⟨target, focus, by simpa [labeled, stage] using material focus⟩
      have stageMade : Make stage := by
        by_cases bottom : k = 0
        · have same : floorLayer c .empty feed = stage := by
            funext z q
            have atZero : z = target ↔ z.val = 0 := ⟨fun eq => by simpa [eq, target] using bottom,
              fun eq => Fin.ext (eq.trans bottom.symm)⟩
            simp [floorLayer, stage, atZero, layers, bottom]
          exact same ▸ feedMade
        · have previous := ih (by omega) (by omega)
          have grounded : G (erase (layers k)) := by
            apply solid_columns_grounded
            intro z q high live
            by_cases short : z.val < k
            · have earlier : z.val - 1 < k := by omega
              rcases roles ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ q (by
                change z.val - 1 < height; omega) with normal | crystal
              · simp [erase, layers, earlier, normal]
              · simp [erase, layers, earlier, crystal]
            · simp [erase, layers, short, Cell.role] at live
          have placed : stack labeled (layers k) (floorLayer c .empty feed) = stage := by
            refine (stack_layer_on_grounded labeled cell_role_empty_iff (layers k) grounded target feed
              notCrystal ?_ ?_).trans ?_
            · intro z q bound _
              have tooHigh : ¬z.val < k := Nat.not_lt_of_ge bound
              simp [layers, tooHigh, labeled]
            · apply Or.inr
              intro q live
              apply Reaches.seed live
              have earlier : k - 1 < k := by omega
              have inHeight : k - 1 < height := by omega
              rcases roles ⟨k - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) target.isLt⟩ q inHeight with normal | crystal
              · simp [layers, target, labeled, earlier, normal]
              · simp [layers, target, labeled, earlier, crystal]
            · funext z q
              simp [stage, material q, labeled]
          rw [← placed]
          exact MakeWith.binary .stack previous feedMade (by
            change NonemptyGrid labeled (stack labeled (layers k) (floorLayer c .empty feed))
            rwa [placed])
      have columnEq (q : Fin c.n) (other : q ≠ focus) : feed q = desired target q := by
        simp [feed, desired, other, ordinaryScaffold, Cell.role]
      have restore : (fun z q => if z = target then desired target q else layers k z q) = layers (k + 1) := by
        funext z q
        by_cases isk : z = target
        · subst z
          simp [layers, target]
        · have neq : z.val ≠ k := fun eq => isk (Fin.ext eq)
          have keep : z.val < k + 1 ↔ z.val < k := by omega
          simp [isk, layers, keep]
      have profileRole := valid target (show k < height by omega)
      cases label : profile target with
      | empty => simp [label, Cell.role] at profileRole
      | pin => simp [label, Cell.role] at profileRole
      | ordinary kind color =>
        have same : stage = layers (k + 1) := by
          rw [← restore]
          funext z q
          by_cases atCol : q = focus
          · simp [stage, feed, desired, atCol, label, Cell.role]
          · simp [stage, columnEq q atCol]
        exact same ▸ stageMade
      | crystal color =>
        have atPin : stage target focus = .pin := by simp [stage, feed, desired, label, Cell.role]
        have repaired : crystallize labeled color stage = layers (k + 1) := by
          rw [crystallize_eq_replace_pin stage color target focus atPin]
          · rw [← restore]
            funext z q
            by_cases row : z = target
            · subst z
              by_cases col : q = focus
              · simp [col, desired, label]
              · simp [col, stage, columnEq q col]
            · simp [row, stage]
          · intro z q within other
            by_cases row : z = target
            · subst z
              have col := other.resolve_left (by simp)
              simp [stage, columnEq q col, desired, col, ordinaryScaffold, Cell.role]
            · have before : z.val < k := by
                have notSame : z.val ≠ k := fun equal => row (Fin.ext equal)
                change z.val ≤ k at within
                omega
              simpa [stage, row, layers, before] using roles z q (by omega)
          · intro z q high
            have row : z ≠ target := fun eq => by subst z; exact Nat.lt_irrefl _ high
            change k < z.val at high
            simp [stage, row, layers, Nat.not_lt_of_ge (Nat.le_of_lt high)]
        rw [← repaired]
        exact MakeWith.unary (.crystallize color) stageMade (by
          change NonemptyGrid labeled (crystallize labeled color stage)
          rw [repaired]
          exact ⟨target, focus, by simp [layers, desired, target, label, labeled, Cell.role]⟩)
  exact maker height (Nat.le_refl _) positive

theorem make_rotate (x : Shape c) (made : Make x) (turns : Nat) : Make (rotate x turns) := by
  obtain ⟨z, q, present⟩ := made_nonempty made
  apply MakeWith.unary (.rotate turns) made
  refine ⟨z, turnCol q turns, ?_⟩
  change (x z (unturnCol (turnCol q turns) turns)).role ≠ .empty
  rwa [unturn_turn]

theorem tight_constructible (x : Shape c) (tight : Tight x) : Make x := by
  obtain ⟨top, filled⟩ := tight
  let height := top.val + 1
  let shape (selected : Fin c.n → Bool) : Shape c := fun z q =>
    if z.val < height then (if selected q then x z q else ordinaryScaffold) else .empty
  have good (selected : Fin c.n → Bool) (z : Fin c.H) (q : Fin c.n) (within : z.val < height) :
      ((shape selected z q).role = .N ∨ (shape selected z q).role = .C) := by
    cases tag : selected q with
    | false => simp [shape, within, tag, ordinaryScaffold, Cell.role]
    | true => simpa [shape, within, tag] using (filled z q).1 (Nat.le_of_lt_succ within)
  have present (selected : Fin c.n → Bool) (z : Fin c.H) (q : Fin c.n) (within : z.val < height) :
      shape selected z q ≠ .empty := by
    intro absent
    rcases good selected z q within with ordinary | crystal <;> simp [absent, Cell.role] at *
  have low : 0 < height := by dsimp [height]; omega
  have bound : height ≤ c.H := top.isLt
  have cutShape (selected : Fin c.n → Bool) (t : Nat) (side : Side)
      (aligned : ∀ q, selected q = true → side.keeps (turnCol q t) = true) :
      cut labeled (rotate (shape selected) t) side =
        fun z q => if side.keeps q then rotate (shape selected) t z q else .empty := by
    apply cut_eq_mask_of_solid_columns
    · intro z q above live
      change shape selected z (unturnCol q t) ≠ .empty at live
      have inside : z.val < height := by
        by_cases h : z.val < height
        · exact h
        · simp [shape, h] at live
      exact present selected _ (unturnCol q t) (by change z.val - 1 < height; omega)
    · intro g hg
      apply Or.inl
      intro p hp
      have crystal := fusionGroups_sites_crystal _ _ hg hp
      by_cases inside : p.z < c.H
      · simp only [Function.comp_apply, Grid.raw, dite_eq_left inside] at crystal
        change (shape selected ⟨p.z, inside⟩ (unturnCol p.q t)).role = .C at crystal
        have chosen : selected (unturnCol p.q t) = true := by
          cases tag : selected (unturnCol p.q t) with
          | true => rfl
          | false =>
            by_cases under : p.z < height <;> simp [shape, under, tag, ordinaryScaffold, Cell.role] at crystal
        simpa only [turn_unturn] using aligned (unturnCol p.q t) chosen
      · simp [Grid.raw, inside, Cell.role] at crystal
  let cols := List.finRange c.n
  have build (count : Nat) : ∀ selected : Fin c.n → Bool, (cols.filter selected).length = count → Make (shape selected) := by
    induction count using Nat.strongRecOn with
    | ind count earlier =>
      intro selected measured
      by_cases multiple : ∃ a b, selected a = true ∧ selected b = true ∧ a ≠ b
      · obtain ⟨a, b, ha, hb, apart⟩ := multiple
        obtain ⟨t, frontA, backB⟩ := rotate_separates_columns apart
        let left (q : Fin c.n) := selected q && Side.front.keeps (turnCol q t)
        let right (q : Fin c.n) := selected q && Side.back.keeps (turnCol q t)
        have sides (q : Fin c.n) : Side.back.keeps q = !Side.front.keeps q := by
          by_cases h : q.val < c.n / 2
          · simp [Side.keeps, h, show ¬c.n / 2 ≤ q.val by omega]
          · simp [Side.keeps, h, show c.n / 2 ≤ q.val by omega]
        have shorter (part : Fin c.n → Bool) (inside : ∀ q, part q = true → selected q = true)
            (missed : ∃ q, selected q = true ∧ part q = false) : (cols.filter part).length < count := by
          obtain ⟨q, added, excluded⟩ := missed
          have restrict : (cols.filter selected).filter part = cols.filter part := by
            rw [List.filter_filter]
            apply List.filter_congr
            intro u _
            cases hit : part u <;> simp [hit, inside u]
          have sub : (cols.filter part).Sublist (cols.filter selected) := by rw [← restrict]; exact List.filter_sublist
          have small := sub.length_le
          by_cases strict : (cols.filter part).length < count
          · exact strict
          · have equal : (cols.filter part).length = (cols.filter selected).length := by omega
            have qIn : q ∈ cols.filter selected := by simp [cols, added]
            rw [← sub.eq_of_length equal] at qIn
            simp [excluded] at qIn
        have leftMade : Make (shape left) := earlier _ (shorter left (fun q h => (Bool.and_eq_true_iff.mp h).1)
          ⟨b, hb, by
            have notFront : Side.front.keeps (turnCol b t) = false := by
              rw [sides] at backB
              simpa using backB
            simp [left, notFront]⟩) left rfl
        have rightMade : Make (shape right) := earlier _ (shorter right (fun q h => (Bool.and_eq_true_iff.mp h).1)
          ⟨a, ha, by simp [right, sides, frontA]⟩) right rfl
        let first := rotate (shape left) t
        let second := rotate (shape right) t
        have firstCut := cutShape left t .front (fun q h => (Bool.and_eq_true_iff.mp h).2)
        have secondCut := cutShape right t .back (fun q h => (Bool.and_eq_true_iff.mp h).2)
        have joined : swap labeled first second .front = rotate (shape selected) t := by
          change mergeHalves (cut labeled first .front) (cut labeled second .back) = _
          change cut labeled first .front = _ at firstCut
          change cut labeled second .back = _ at secondCut
          rw [firstCut, secondCut]
          funext z q
          cases side : Side.front.keeps q with
          | true =>
            simp only [mergeHalves, side, ite_true]
            change shape left z (unturnCol q t) = shape selected z (unturnCol q t)
            simp [shape, left, turn_unturn, side]
          | false =>
            have rear : Side.back.keeps q = true := by simp [sides, side]
            simp only [mergeHalves, side, rear, Bool.false_eq_true, ite_false, ite_true]
            change shape right z (unturnCol q t) = shape selected z (unturnCol q t)
            simp [shape, right, turn_unturn, rear]
        have joinedMade : Make (rotate (shape selected) t) := by
          rw [← joined]
          apply MakeWith.binary (.swap .front) (make_rotate _ leftMade t) (make_rotate _ rightMade t)
          change NonemptyGrid labeled (swap labeled first second .front)
          rw [joined]
          let z0 : Fin c.H := ⟨0, c.heightPositive⟩
          let q0 : Fin c.n := ⟨0, c.widthPositive⟩
          refine ⟨z0, q0, ?_⟩
          change (shape selected z0 (unturnCol q0 t)).role ≠ .empty
          exact mt (cell_role_empty_iff _).mp (present selected z0 (unturnCol q0 t) low)
        have finished := make_rotate _ joinedMade (c.n - t % c.n)
        rwa [rotate_cancel] at finished
      · let base : Fin c.n := ⟨0, c.widthPositive⟩
        have single : ∃ focus : Fin c.n, ∀ q, selected q = true → q = focus := by
          by_cases some : ∃ q, selected q = true
          · obtain ⟨focus, h⟩ := some
            exact ⟨focus, fun q hq => Decidable.byContradiction (fun different => multiple ⟨q, focus, hq, h, different⟩)⟩
          · exact ⟨base, fun q hq => False.elim (some ⟨q, hq⟩)⟩
        obtain ⟨focus, focused⟩ := single
        let profile (z : Fin c.H) := if selected focus then x z focus else ordinaryScaffold
        have labels : ∀ z, z.val < height → (profile z).role = .N ∨ (profile z).role = .C := by
          intro z within
          change (if selected focus then x z focus else ordinaryScaffold).role = .N ∨ _
          simpa [shape, within, profile] using good selected z focus within
        have result := make_tight_column profile focus height low bound labels
        have same : (fun z q => if z.val < height then if q = focus then profile z else ordinaryScaffold else .empty) = shape selected := by
          funext z q
          by_cases equal : q = focus
          · simp [shape, profile, equal]
          · have quiet : selected q = false := by
              cases h : selected q with
              | false => rfl
              | true => exact False.elim (equal (focused q h))
            simp [shape, equal, quiet]
        exact same ▸ result
  have result := build _ (fun _ => true) rfl
  have shapeEq : shape (fun _ => true) = x := by
    funext z q
    by_cases inside : z.val < height
    · simp [shape, inside]
    · have higher : top.val < z.val := Nat.lt_of_succ_le (Nat.le_of_not_gt inside)
      simp [shape, inside, (filled z q).2 higher]
  exact shapeEq ▸ result

theorem make_iff_spatialMake (x : Shape c) : Make x ↔ SpatialMake (erase x) :=
  make_iff_spatialMake_of_tight tight_constructible x

end TMAM
