import TMAM.SixFourTwoLow

namespace TMAM

private theorem prelift_admissible_column (a b arrival : Role) (tower : Bool)
    (pinFoot : b = .P → a ≠ .empty) (crystalFoot : b = .C → a ≠ .empty)
    (arrivalOrdinary : arrival ≠ .C) (towerFoot : tower = true → b = .C) :
    admissible [if a = .empty then arrival else .P, a, b, if tower then .C else .empty] = true := by
  cases a <;> cases b <;> cases arrival <;> cases tower <;>
    simp at pinFoot crystalFoot arrivalOrdinary towerFoot <;> decide

private theorem prelift_raw (old : Skeleton sixFour) (base arrival : Fin 6 → Role)
    (tower : Fin 6 → Nat) (q : Fin 6) :
    Grid.raw .empty (preliftGrid old base arrival (fun _ => false) tower) ⟨0,q⟩ =
      (if base q = .empty then arrival q else .P) ∧
    Grid.raw .empty (preliftGrid old base arrival (fun _ => false) tower) ⟨1,q⟩ = base q ∧
    Grid.raw .empty (preliftGrid old base arrival (fun _ => false) tower) ⟨2,q⟩ = old 1 q ∧
    Grid.raw .empty (preliftGrid old base arrival (fun _ => false) tower) ⟨3,q⟩ =
      (if 3 ≤ tower q then .C else .empty) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem prelift_old_foot (old : Skeleton sixFour) (rules : A old) (q : Fin 6)
    (role : old 1 q = .P ∨ old 1 q = .C) : old 0 q ≠ .empty := by
  have columnRules := (admissible_iff_column_rules old).mp rules
  rcases role with pin | crystal
  · exact (supportedPins_iff _ _).mp columnRules.1 0 (by decide) q pin (by decide)
  · intro gap
    obtain ⟨t,lower,ordinary,_⟩ := columnRules.2.2.1 1 (by decide) q crystal (by decide) gap
    have zero : t = 0 := by omega
    subst t
    have impossible : Role.empty = .N := gap.symm.trans ordinary
    exact Role.noConfusion impossible

private theorem six_preLift_A (old : Skeleton sixFour) (base arrival : Fin 6 → Role)
    (tower : Fin 6 → Nat) (rules : A old) (arrives : ∀ q, arrival q ≠ .C)
    (floor : ∀ q, old 0 q ≠ .empty → base q ≠ .empty)
    (towerFoot : ∀ q, 3 ≤ tower q → old 1 q = .C) :
    A (preliftGrid old base arrival (fun _ => false) tower) := by
  intro q
  have rows : List.finRange 4 = [0,1,2,3] := by decide
  change admissible ((List.finRange 4).map _) = true
  rw [rows]
  have test := prelift_admissible_column (base q) (old 1 q) (arrival q) (decide (3 ≤ tower q))
    (fun needle => floor q (prelift_old_foot old rules q (Or.inl needle)))
    (fun crystal => floor q (prelift_old_foot old rules q (Or.inr crystal))) (arrives q)
    (fun tall => towerFoot q (of_decide_eq_true tall))
  obtain ⟨a,b,d,e⟩ := prelift_raw old base arrival tower q
  let raw := Grid.raw .empty (preliftGrid old base arrival (fun _ => false) tower)
  change admissible [raw ⟨0,q⟩,raw ⟨1,q⟩,raw ⟨2,q⟩,raw ⟨3,q⟩] = true
  change admissible [Grid.raw .empty (preliftGrid old base arrival (fun _ => false) tower) ⟨0,q⟩,
    Grid.raw .empty (preliftGrid old base arrival (fun _ => false) tower) ⟨1,q⟩,
    Grid.raw .empty (preliftGrid old base arrival (fun _ => false) tower) ⟨2,q⟩,
    Grid.raw .empty (preliftGrid old base arrival (fun _ => false) tower) ⟨3,q⟩] = true
  rw [a,b,d,e]
  simpa only [decide_eq_true_eq] using test

private theorem six_preLift_G (old : Skeleton sixFour) (base arrival : Fin 6 → Role)
    (tower : Fin 6 → Nat) (rules : A old) (control : K old)
    (floor : ∀ q, old 0 q ≠ .empty → base q ≠ .empty)
    (towerFoot : ∀ q, 3 ≤ tower q → old 1 q = .C) :
    G (preliftGrid old base arrival (fun _ => false) tower) := by
  let x := preliftGrid old base arrival (fun _ => false) tower
  let a := Grid.raw .empty old
  let b := Grid.raw .empty x
  let Ground := fun p : Site 6 => Reaches (occupied b 4) (supportWalk b) (·.z == 0) p
  have rowZero (q : Fin 6) : b ⟨0,q⟩ = if base q = .empty then arrival q else .P := (prelift_raw _ _ _ _ q).1
  have rowOne (q : Fin 6) : b ⟨1,q⟩ = base q := (prelift_raw _ _ _ _ q).2.1
  have rowTwo (q : Fin 6) : b ⟨2,q⟩ = a ⟨1,q⟩ := (prelift_raw old base arrival tower q).2.2.1
  have rowThree (q : Fin 6) : b ⟨3,q⟩ = if 3 ≤ tower q then .C else .empty := (prelift_raw _ _ _ _ q).2.2.2
  have down (z : Nat) (q : Fin 6) (inside : z+1 < 4) (live : b ⟨z+1,q⟩ ≠ .empty)
      (lower : Ground ⟨z,q⟩) : Ground ⟨z+1,q⟩ :=
    .step ((occupied_iff _ _ _).mpr ⟨inside,live⟩) (by simp [supportWalk,lowerStep]) lower
  have atFloor (q : Fin 6) (live : b ⟨0,q⟩ ≠ .empty) : Ground ⟨0,q⟩ :=
    .seed ((occupied_iff _ _ _).mpr ⟨by change 0 < 4; decide,live⟩) rfl
  have atBase (q : Fin 6) (live : base q ≠ .empty) : Ground ⟨1,q⟩ :=
    down 0 q (by decide) ((rowOne q).symm ▸ live)
      (atFloor q (by rw [rowZero, ite_eq_right live]; decide))
  have fixed (q : Fin 6) (role : old 1 q = .P ∨ old 1 q = .C) : Ground ⟨2,q⟩ := by
    have live : b ⟨2,q⟩ ≠ .empty := by
      rw [rowTwo]
      change old 1 q ≠ .empty
      rcases role with needle | crystal
      · rw [needle]; decide
      · rw [crystal]; decide
    exact down 1 q (by decide) live (atBase q (floor q (prelift_old_foot old rules q role)))
  have ordin {p : Site 6} (path : Reaches (occupied a 4) (supportWalk a) (supportSeed a true) p)
      (row : p.z = 1) (role : a p = .N) : Ground ⟨2,p.q⟩ := by
    induction path with
    | @seed p _ hit => simp [supportSeed,row,role] at hit
    | @step p n live edge rest ih =>
      have top : b ⟨2,p.q⟩ = .N := by
        rw [rowTwo]
        obtain ⟨z,q⟩ := p
        change z = 1 at row
        subst z
        exact role
      by_cases baseLive : base p.q ≠ .empty
      · exact down 1 p.q (by decide) (by rw [top]; decide) (atBase _ baseLive)
      rcases Bool.or_eq_true_iff.mp edge with bond | below
      · have horizontal : (a n != .empty && a n != .P && p.z == n.z && ringAdjacent p.q n.q) = true := by
          simpa [connected,role] using bond
        have same : n.z = 1 := (beq_iff_eq.mp (Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp horizontal).1).2).symm.trans row
        have next : a ⟨1,n.q⟩ = a n := by
          obtain ⟨z,q⟩ := n
          change z = 1 at same
          subst z
          rfl
        have other : b ⟨2,n.q⟩ = a n := (rowTwo n.q).trans next
        have join (value : a n ≠ .empty) (nonPin : a n ≠ .P) (tail : Ground ⟨2,n.q⟩) : Ground ⟨2,p.q⟩ :=
          .step ((occupied_iff _ _ _).mpr ⟨by change 2 < 4; decide,by rw [top]; decide⟩)
            (by simp [supportWalk,connected,top,other,value,nonPin,(Bool.and_eq_true_iff.mp horizontal).2]) tail
        cases h : a n with
        | empty => simp [h] at horizontal
        | P => simp [h] at horizontal
        | C => exact join (by rw [h]; decide) (by rw [h]; decide) (fixed n.q (Or.inr (next.trans h)))
        | N => exact join (by rw [h]; decide) (by rw [h]; decide) (ih same h)
      · obtain ⟨same,lower⟩ := Bool.and_eq_true_iff.mp below
        have z : n.z = 0 := by
          have := beq_iff_eq.mp lower
          omega
        have q : n.q = p.q := (beq_iff_eq.mp same).symm
        have eq : n = ⟨0,p.q⟩ := by cases n; simp_all
        have stop := ((occupied_iff _ _ _).mp (reaches_domain rest)).2
        rw [eq] at stop
        exact (baseLive (floor p.q stop)).elim
  apply grounded_of_walks x
  intro p live
  obtain ⟨within,nonempty⟩ := (occupied_iff _ _ _).mp live
  obtain ⟨z,q⟩ := p
  have rows : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by change z < 4 at within; omega
  rcases rows with rfl | rfl | rfl | rfl
  · exact atFloor q nonempty
  · exact atBase q ((rowOne q) ▸ nonempty)
  · have orig : a ⟨1,q⟩ ≠ .empty := (rowTwo q) ▸ nonempty
    cases h : old 1 q with
    | empty => exact (orig h).elim
    | P => exact fixed q (Or.inl h)
    | C => exact fixed q (Or.inr h)
    | N => exact ordin (controllable_walk_in old control a 4 (fun _ hp => ⟨hp,rfl⟩)
        ((occupied_iff _ _ _).mpr ⟨by change 1 < 4; decide,orig⟩)) rfl h
  · have tall : 3 ≤ tower q := by
      apply Classical.byContradiction
      intro h
      exact nonempty ((rowThree q).trans (ite_eq_right h))
    exact down 2 q (by decide) nonempty (fixed q (Or.inr (towerFoot q tall)))

private theorem prelift_mask (old : Skeleton sixFour) (base arrival : Fin 6 → Role)
    (tower : Fin 6 → Nat) (side : Side) :
    sixCutMask (preliftGrid old base arrival (fun _ => false) tower) side =
      preliftGrid (sixCutMask old side) (fun q => if side.keeps q then base q else .empty)
        (fun q => if side.keeps q then arrival q else .empty) (fun _ => false)
        (fun q => if side.keeps q then tower q else 0) := by
  funext z q
  have rows : ∀ z : Fin 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
  rcases rows z with rfl | rfl | rfl | rfl
  · change (if side.keeps q then (if base q = .empty then arrival q else .P) else .empty) =
      (if (if side.keeps q then base q else .empty) = .empty then
        (if side.keeps q then arrival q else .empty) else .P)
    cases side.keeps q <;> simp
  · rfl
  · rfl
  · change (if side.keeps q then (if 3 ≤ tower q then Role.C else .empty) else .empty) =
      (if 3 ≤ (if side.keeps q then tower q else 0) then Role.C else .empty)
    cases side.keeps q <;> simp

private theorem prelift_rotate6 (old : Skeleton sixFour) (base arrival : Fin 6 → Role)
    (tower : Fin 6 → Nat) (k : Nat) :
    rotate (preliftGrid old base arrival (fun _ => false) tower) k =
      preliftGrid (rotate old k) (fun q => base (unturnCol q k)) (fun q => arrival (unturnCol q k))
        (fun _ => false) (fun q => tower (unturnCol q k)) := by
  funext z q
  have rows : ∀ z : Fin 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
  rcases rows z with rfl | rfl | rfl | rfl <;> rfl

private theorem prelift_no_forbidden {x : Skeleton sixFour}
    (foot : ∀ q, x 1 q ≠ .empty → x 0 q ≠ .empty) : sixFourForbidden x = false := by
  cases h : sixFourForbidden x
  · rfl
  · obtain ⟨gap,ordinary,_⟩ := bilateralFailure6_window x (Bool.and_eq_true_iff.mp h).1
    exact (foot 1 (by rw [ordinary]; decide) gap).elim

private theorem prelift_mask_A (x : Skeleton sixFour) (side : Side) (rules : A x) : A (sixCutMask x side) := by
  intro q
  cases keeps : side.keeps q
  · have blank : admissible ((List.finRange 4).map (fun _ => Role.empty)) = true := by decide
    simpa only [sixCutMask, keeps, Bool.false_eq_true, ite_false] using blank
  · simpa only [sixCutMask, keeps, ite_true] using rules q

private theorem prelift_mask_grounded (old : Skeleton sixFour) (base arrival : Fin 6 → Role)
    (tower : Fin 6 → Nat) (side : Side) (rules : A old) (control : K (sixCutMask old side))
    (floor : ∀ q, old 0 q ≠ .empty → base q ≠ .empty)
    (towerFoot : ∀ q, 3 ≤ tower q → old 1 q = .C) :
    G (sixCutMask (preliftGrid old base arrival (fun _ => false) tower) side) := by
  rw [prelift_mask]
  apply six_preLift_G _ _ _ _ (prelift_mask_A old side rules) control
  · intro q present
    cases h : side.keeps q
    · exact (present (by simp [sixCutMask,h])).elim
    · simpa [sixCutMask,h] using floor q (by simpa [sixCutMask,h] using present)
  · intro q present
    cases h : side.keeps q
    · simp [h] at present
    · simpa [sixCutMask,h] using towerFoot q (by simpa [h] using present)

private theorem prelift_half_control (x : Skeleton sixFour)
    (outside : ∀ z q, 3 ≤ q.val → x z q = .empty)
    (passes : (!hasMaterial x || acceptsHalf6 x) = true) : K x := by
  rcases Bool.or_eq_true_iff.mp passes with blank | accepted
  · apply grounded_controllable
    apply solid_columns_grounded
    intro z q _ live
    have hit := (hasMaterial_iff x).mpr ⟨z,q,live⟩
    rw [hit] at blank
    exact Bool.noConfusion blank
  · by_cases live : NonemptyGrid spatial x
    · exact six_four_closure_K x ((six_four_half_spatialMake_iff x ⟨live,outside⟩).mpr accepted)
    · apply grounded_controllable
      apply solid_columns_grounded
      intro z q _ present
      exact (live ⟨z,q,present⟩).elim

private theorem prelift_back_mask (x : Skeleton sixFour) :
    rotate (sixCutMask x .back) 3 = sixCutMask (rotate x 3) .front := by
  have eq : ∀ q : Fin 6, Side.back.keeps (unturnCol (c := sixFour) q 3) = Side.front.keeps q := by decide
  funext z q
  exact congrArg (fun keep => if keep then rotate x 3 z q else .empty) (eq q)

private theorem prelift_root_seam (old : Skeleton sixFour) (checked : rootCheck6 old = true)
    (crystal : ∃ z q, old z q = .C) :
    ∃ k : Nat, K (sixCutMask (rotate old k) .front) ∧ K (sixCutMask (rotate old k) .back) := by
  change (hasMaterial old && ((!hasCell old .C && stableB old) || (List.range 3).any fun k =>
    (!hasMaterial (sixCutMask (rotate old k) .front) || acceptsHalf6 (sixCutMask (rotate old k) .front)) &&
    (!hasMaterial (rotate (sixCutMask (rotate old k) .back) 3) ||
      acceptsHalf6 (rotate (sixCutMask (rotate old k) .back) 3)))) = true at checked
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).2 with clear | split
  · have present := (hasCell_iff old .C).mpr crystal
    rw [present] at clear
    exact Bool.noConfusion clear
  obtain ⟨k,_,passes⟩ := List.any_eq_true.mp split
  obtain ⟨front,back⟩ := Bool.and_eq_true_iff.mp passes
  have mask (x : Skeleton sixFour) (z : Fin 4) (q : Fin 6) (outside : 3 ≤ q.val) :
      sixCutMask x .front z q = .empty := by simp [sixCutMask,Side.keeps,Nat.not_lt_of_ge outside]
  have backControl := prelift_half_control (rotate (sixCutMask (rotate old k) .back) 3)
    (by rw [prelift_back_mask]; exact mask _) back
  have inverse := controllable_rotate _ (6 - 3 % 6) backControl
  rw [rotate_cancel] at inverse
  exact ⟨k,prelift_half_control _ (mask _) front,inverse⟩

/-- Raising the first two rows on a fresh floor preserves a checked seam, with optional crystal towers. -/
theorem sixFour_prelift_root (old : Skeleton sixFour) (base arrival : Fin 6 → Role)
    (tower : Fin 6 → Nat) (rules : A old) (checked : rootCheck6 old = true)
    (crystal : ∃ q, old 1 q = .C) (arrives : ∀ q, arrival q ≠ .C)
    (floor : ∀ q, old 0 q ≠ .empty → base q ≠ .empty)
    (towerFoot : ∀ q, 3 ≤ tower q → old 1 q = .C) :
    let r := preliftGrid old base arrival (fun _ => false) tower
    rootCheck6 r = true ∧ SpatialMake r := by
  let r := preliftGrid old base arrival (fun _ => false) tower
  obtain ⟨q,hit⟩ := crystal
  have live : NonemptyGrid spatial r := ⟨2,q, by change old 1 q ≠ .empty; rw [hit]; decide⟩
  obtain ⟨k,front,back⟩ := prelift_root_seam old checked ⟨1,q,hit⟩
  let u (q : Fin 6) := unturnCol (c := sixFour) q k
  have newA := six_preLift_A old base arrival tower rules arrives floor towerFoot
  have halfGround (side : Side) (control : K (sixCutMask (rotate old k) side)) :
      G (sixCutMask (rotate r k) side) := by
    change G (sixCutMask (rotate (preliftGrid old base arrival (fun _ => false) tower) k) side)
    rw [prelift_rotate6]
    exact prelift_mask_grounded _ (fun q => base (u q)) (fun q => arrival (u q)) (fun q => tower (u q)) side
      (fun q => rules (u q)) control (fun q => floor (u q)) (fun q => towerFoot (u q))
  have originalFoot (q : Fin 6) (nonempty : r 1 q ≠ .empty) : r 0 q ≠ .empty := by
    change base q ≠ .empty at nonempty
    change (if base q = .empty then arrival q else .P) ≠ .empty
    rw [ite_eq_right nonempty]
    decide
  have foot (side : Side) (q : Fin 6) (present : sixCutMask (rotate r k) side 1 q ≠ .empty) :
      sixCutMask (rotate r k) side 0 q ≠ .empty := by
    cases h : side.keeps q
    · exact (present (by simp [sixCutMask,h])).elim
    · simp only [sixCutMask,h,ite_true] at present ⊢
      change r 1 (u q) ≠ .empty at present
      change r 0 (u q) ≠ .empty
      exact originalFoot (u q) present
  have frontSafe := prelift_no_forbidden (foot .front)
  have frontMirror := prelift_no_forbidden (x := mirror6 (sixCutMask (rotate r k) .front))
    (fun q => foot .front (mirrorCol6 q))
  have backFoot (q : Fin 6) := foot .back (unturnCol (c := sixFour) q 3)
  have backSafe := prelift_no_forbidden (x := rotate (sixCutMask (rotate r k) .back) 3) backFoot
  have backMirror := prelift_no_forbidden (x := mirror6 (rotate (sixCutMask (rotate r k) .back) 3))
    (fun q => backFoot (mirrorCol6 q))
  exact rootCheck6_of_seam_halves r live ⟨k,
    Or.inr ⟨prelift_mask_A _ .front (fun q => newA (u q)),halfGround .front front,frontSafe,frontMirror⟩,
    Or.inr ⟨fun q => prelift_mask_A _ .back (fun q => newA (u q)) (unturnCol q 3),
      grounded_rotate _ 3 (halfGround .back back),backSafe,backMirror⟩⟩

/-- The first stage can be prelifted from a checked root using only ordinary appends. -/
theorem sixFour_prelift_first_stage {r first : Skeleton sixFour} (root : SixFourRoot r)
    (made : SpatialMake r) (chain : StackAppend r first) (arrival : Fin 6 → Role) (tower : Fin 6 → Nat)
    (anchor : first 1 0 = .C) (arrives : ∀ q, arrival q ≠ .C)
    (towerFoot : ∀ q, 3 ≤ tower q → first 1 q = .C) :
    let r' := preliftGrid r (first 0) arrival (fun _ => false) tower
    rootCheck6 r' = true ∧ SpatialMake r' ∧
      TailForm r' (preliftGrid first (first 0) arrival (fun _ => false) tower) 0 := by
  let r' := preliftGrid r (first 0) arrival (fun _ => false) tower
  have ctrl := six_four_closure_K r made
  have append := (stackAppend_iff_appendable _ _ ctrl).mp chain
  have crystal (q : Fin 6) (hit : first 1 q = .C) : r 1 q = .C := stackAppend_crystal_source chain 1 q hit
  have floor (q : Fin 6) (present : r 0 q ≠ .empty) : first 0 q ≠ .empty := by
    have stays := columnPrefix_keeps append.1 ⟨0,q⟩ present
    change first 0 q = r 0 q at stays
    exact stays.symm ▸ present
  have built := sixFour_prelift_root r (first 0) arrival tower (spatialMake_implies_A r made)
    (rootCheck6_complete_of_sixFourRoot r root made) ⟨0,crystal 0 anchor⟩ arrives floor
    (fun q h => crystal q (towerFoot q h))
  have raised := appendableDelta_prelift append (by decide) arrival tower towerFoot
  exact ⟨built.1,built.2,.zero ((stackAppend_iff_appendable _ _ (six_four_closure_K r' built.2)).mpr raised)⟩

/-- A six-column tail's low source band obtains support within its own rows. -/
theorem sixFour_tail_low_support_closed {r y : Skeleton sixFour} {i : Nat}
    (tail : TailForm r y i) (made : SpatialMake y) :
    SupportClosed (Grid.raw .empty y) 4 ((occupied (Grid.raw .empty y) 4).filter fun p => p.z ≤ 1 + i) := by
  let raw := Grid.raw Role.empty y
  let U := (occupied raw 4).filter fun p => p.z ≤ 1 + i
  have inside (p : Site 6) : p ∈ U ↔ p ∈ occupied raw 4 ∧ p.z ≤ 1 + i := by simp [U]
  have controls := six_four_closure_K y made
  have accepted := spatialMake_implies_A y made
  have pins := ((admissible_iff_column_rules y).mp accepted).1
  have columnPath (p : Site 6) (live : p ∈ U) (packed : ∀ t < p.z, raw ⟨t,p.q⟩ ≠ .empty) :
      Reaches U (supportWalk raw) (supportSeed raw true) p := by
    rcases p with ⟨z,q⟩
    induction z with
    | zero => exact .seed live (by simp [supportSeed])
    | succ z ih =>
      obtain ⟨high,low⟩ := (inside _).mp live
      have cap : z + 1 < 4 := ((occupied_iff _ _ _).mp high).1
      have below : (⟨z,q⟩ : Site 6) ∈ U := (inside _).mpr
        ⟨(occupied_iff _ _ _).mpr ⟨Nat.lt_of_succ_lt cap, packed z (Nat.lt_succ_self _)⟩,
          show z ≤ 1 + i from Nat.le_trans (Nat.le_succ z) low⟩
      exact .step live (by simp [supportWalk,lowerStep]) (ih below (fun t ht => packed t (Nat.lt_succ_of_lt ht)))
  have pull {p : Site 6} (path : Reaches (occupied raw 4) (supportWalk raw) (supportSeed raw true) p)
      (low : p.z ≤ 1 + i) : Reaches U (supportWalk raw) (supportSeed raw true) p := by
    induction path with
    | seed live seed => exact .seed ((inside _).mpr ⟨live,low⟩) seed
    | @step a b live edge rest ih =>
      have member := (inside a).mpr ⟨live,low⟩
      by_cases stays : b.z ≤ 1 + i
      · exact .step member edge (ih stays)
      · have crystal : raw a = .C := by
          rcases Bool.or_eq_true_iff.mp edge with bonded | down
          · simp only [connected,Bool.or_eq_true_iff,Bool.and_eq_true_iff,beq_iff_eq] at bonded
            rcases bonded with ⟨⟨⟨ca,_⟩,_⟩,_⟩ | ⟨⟨_,row⟩,_⟩
            · exact ca
            · omega
          · have desc := beq_iff_eq.mp (Bool.and_eq_true_iff.mp down).2
            omega
        have bound : a.z < 4 := ((occupied_iff _ _ _).mp live).1
        have atCell : y ⟨a.z,bound⟩ a.q = .C := (dite_eq_left bound).symm.trans crystal
        exact columnPath a member (tailForm_low_crystal_column_full tail accepted ⟨a.z,bound⟩ a.q low atCell)
  refine ⟨fun p hp => ((inside p).mp hp).1,?_,?_⟩
  · intro p hp
    obtain ⟨live,low⟩ := (inside p).mp hp
    exact pull (controllable_walk_in y controls raw 4 (fun _ h => ⟨h,rfl⟩) live) low
  · intro p hp isPin pos
    obtain ⟨live,low⟩ := (inside p).mp hp
    have bound := ((occupied_iff _ _ _).mp live).1
    refine (inside _).mpr ⟨(occupied_iff _ _ _).mpr ⟨?_,?_⟩,?_⟩
    · change p.z - 1 < 4; omega
    · rcases p with ⟨z,q⟩
      cases z with
      | zero => exact (Nat.lt_irrefl _ pos).elim
      | succ z => exact (supportedPins_iff _ _).mp pins z (Nat.lt_of_succ_lt bound) q isPin bound
    · change p.z - 1 ≤ 1 + i; omega

private theorem prelift_columnPrefix_of_arrivals {D T : Skeleton sixFour}
    (keeps : ∀ z q, D z q ≠ .empty → T z q = D z q)
    (crystals : ∀ z q, T z q = .C → D z q ≠ .empty)
    (above : ∀ z w q, D z q = .empty → T z q ≠ .empty → D w q ≠ .empty → w.val < z.val) :
    ColumnPrefix D T := by
  intro q
  let rows := (List.finRange 4).filter (fun z => D z q != .empty)
  have inRows (z : Fin 4) (live : D z q ≠ .empty) : z.val ∈ rows.map Fin.val :=
    List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨by simp,by simpa using live⟩,rfl⟩
  cases highest : (rows.map Fin.val).max? with
  | none =>
    have empty (z : Fin 4) : D z q = .empty := by
      by_cases live : D z q = .empty
      · exact live
      · have mem := inRows z live
        rw [List.max?_eq_none_iff.mp highest] at mem
        exact (List.not_mem_nil mem).elim
    exact ⟨0,Nat.zero_le _,fun z => by simp [empty z],fun z role => (crystals z q role (empty z)).elim⟩
  | some top =>
    obtain ⟨w,member,eq⟩ := List.mem_map.mp (List.max?_eq_some_iff.mp highest).1
    have wLive : D w q ≠ .empty := by simpa using (List.mem_filter.mp member).2
    have bound (z : Fin 4) (live : D z q ≠ .empty) : z.val ≤ top :=
      (List.max?_eq_some_iff.mp highest).2 _ (inRows z live)
    refine ⟨top + 1,by rw [← eq]; exact w.isLt,?_,fun z role => Nat.lt_succ_of_le (bound z (crystals z q role))⟩
    intro z
    by_cases live : D z q = .empty
    · by_cases low : z.val < top + 1
      · have empty : T z q = .empty := by
          by_cases material : T z q = .empty
          · exact material
          · have := above z w q live material wLive
            omega
        simp [live,low,empty]
      · simp [live,low]
    · simp [Nat.lt_succ_of_le (bound z live),keeps z q live]

/-- On a clean pin, material arriving from above the low band can be supplied by stacks. -/
theorem sixFour_pin_low_arrivals {r y : Skeleton sixFour} {i : Nat} (tail : TailForm r y i)
    (made : SpatialMake y) (room : i + 2 < 4) (clean : ¬ SixFourLowSlot y (1 + i)) :
    AppendableDelta
      (prefixGrid (fun z q => pinInput spatial y ⟨z.val,q⟩ : Skeleton sixFour) (fun _ => i + 3))
      (prefixGrid (pin spatial y) (fun _ => i + 3)) := by
  let input := pinInput spatial y
  let out := Grid.raw Role.empty (pin spatial y)
  let D := prefixGrid (fun z q => input ⟨z.val,q⟩ : Skeleton sixFour) (fun _ => i + 3)
  let T := prefixGrid (pin spatial y) (fun _ => i + 3)
  let delta := deltaRaw D T
  let fixed := (stationaryGroups (adhesionGroups input 4)).flatten
  have closed := sixFour_tail_low_support_closed tail made
  have noDelete : ¬ StageDeletesLow (i,y) := fun bad => clean ((sixFour_lowSlot_iff_stageDeletesLow y i (by omega)).mpr bad)
  obtain ⟨_,stationary,arrival⟩ := pin_closed_low_origins y i room closed noDelete
  have inputRead (p : Site 6) (low : p.z ≤ i + 2) : Grid.raw .empty D p = input p := by
    have within : p.z < 4 := by omega
    have cap : p.z < i + 3 := by omega
    simp [D,prefixGrid,Grid.raw,within,cap,sixFour]
  have outputRead (p : Site 6) (low : p.z ≤ i + 2) : Grid.raw .empty T p = out p := by
    have within : p.z < 4 := by omega
    have cap : p.z < i + 3 := by omega
    simp [T,prefixGrid,Grid.raw,out,within,cap,sixFour]
  have fixedPair (p : Site 6) (hp : p ∈ fixed) : (p,p) ∈ settlement input 4 [] := by
    obtain ⟨g,hg,hp⟩ := List.mem_flatten.mp hp
    exact settlement_keeps_fixed input 4 [] hg hp
  have atLow (z : Fin 4) (q : Fin 6) (live : T z q ≠ .empty) : z.val ≤ i + 2 := by
    by_cases cap : z.val < i + 3
    · omega
    · exact (live (by simp [T,prefixGrid,cap])).elim
  have lowData (z : Fin 4) (q : Fin 6) (low : z.val ≤ i + 2) :
      D z q = input ⟨z.val,q⟩ ∧ T z q = out ⟨z.val,q⟩ := by
    exact ⟨(dite_eq_left z.isLt).symm.trans (inputRead ⟨z.val,q⟩ low),
      (dite_eq_left z.isLt).symm.trans (outputRead ⟨z.val,q⟩ low)⟩
  have pref : ColumnPrefix D T := by
    apply prelift_columnPrefix_of_arrivals
    · intro z q live
      have low : z.val ≤ i + 2 := by
        by_cases cap : z.val < i + 3
        · omega
        · exact (live (by simp [D,prefixGrid,cap])).elim
      obtain ⟨first,second⟩ := lowData z q low
      have inputLive : input ⟨z.val,q⟩ ≠ .empty := by rwa [← first]
      have pos := stationary ⟨z.val,q⟩ low inputLive
      exact second.trans ((collapse_read_origin sixFour input 4 (fixedPair _ pos) z.isLt).2.trans first.symm)
    · intro z q crystal empty
      have low := atLow z q (by rw [crystal]; decide)
      obtain ⟨first,second⟩ := lowData z q low
      have inputEmpty : input ⟨z.val,q⟩ = .empty := by rwa [← first]
      have outLive : out ⟨z.val,q⟩ ≠ .empty := by rw [← second,crystal]; decide
      obtain ⟨s,pair,_,_,noC,_⟩ := arrival ⟨z.val,q⟩ low inputEmpty outLive
      exact noC ((collapse_read_origin sixFour input 4 pair z.isLt).2.symm.trans (second.symm.trans crystal))
    · intro z w q empty live prior
      have low := atLow z q live
      have wLow : w.val ≤ i + 2 := by
        by_cases cap : w.val < i + 3
        · omega
        · exact (prior (by simp [D,prefixGrid,cap])).elim
      obtain ⟨first,second⟩ := lowData z q low
      have inputEmpty : input ⟨z.val,q⟩ = .empty := by rwa [← first]
      have outLive : out ⟨z.val,q⟩ ≠ .empty := by rwa [← second]
      have priorLive : input ⟨w.val,q⟩ ≠ .empty := by rwa [← (lowData w q wLow).1]
      obtain ⟨_,_,_,_,_,above⟩ := arrival ⟨z.val,q⟩ low inputEmpty outLive
      exact above ⟨w.val,q⟩ wLow rfl priorLive
  refine ⟨pref,columnPrefix_delta_crystal_free pref,?_⟩
  intro g hg
  obtain ⟨d,hd⟩ := adhesionGroup_has_site delta 4 hg
  by_cases ground : d.z = 0
  · exact ⟨d,hd,Or.inl ground⟩
  obtain ⟨within,material⟩ := (occupied_iff _ _ _).mp (adhesionGroups_occupied delta 4 hg hd)
  have dLow : d.z ≤ i + 2 := by
    by_cases cap : d.z < i + 3
    · omega
    · have absent : Grid.raw .empty T d = .empty := by simp [T,prefixGrid,Grid.raw,within,cap,sixFour]
      exact (material (by simp [delta,deltaRaw,absent])).elim
  have empty : input d = .empty := by
    by_cases empty : input d = .empty
    · exact empty
    · exact (material (by simp [delta,deltaRaw,inputRead d dLow,empty])).elim
  have dLive : d ∈ occupied out 4 := (occupied_iff _ _ _).mpr
    ⟨within,by simpa [delta,deltaRaw,inputRead d dLow,outputRead d dLow,empty] using material⟩
  have unfixed : d ∉ fixed := fun present =>
    ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source input 4 (fixedPair d present))).2 empty
  obtain ⟨u,v,path,vLive,stop,level⟩ := collapse_at_row_moved_support sixFour input 4 delta dLive
    (Nat.pos_of_ne_zero ground) unfixed (by
      intro a b pair same moving
      have low : a.z ≤ i + 2 := same.symm ▸ dLow
      have vacant : input a = .empty := by
        by_cases empty : input a = .empty
        · exact empty
        · have stays := stationary a low empty
          have eq := settlement_unique_origin input 4 [] pair (fixedPair a stays)
          exact (moving (eq.symm ▸ stays)).elim
      simp [delta,deltaRaw,inputRead a low,outputRead a low,vacant]
      rfl)
  have inGroup := adhesionGroups_closed delta 4 hg hd
    (connectedIn_symm (fun a b h => connected_symmetric delta a b ▸ h) path)
  have vLevel := beq_iff_eq.mp (Bool.and_eq_true_iff.mp stop).2
  have sameCol := beq_iff_eq.mp (Bool.and_eq_true_iff.mp stop).1
  have same : ({u with z := u.z - 1} : Site 6) = v := by
    have row : u.z - 1 = v.z := by omega
    cases u
    cases v
    simp_all
  exact ⟨u,inGroup,Or.inr (by rw [same,outputRead v (by omega)]; exact ((occupied_iff _ _ _).mp vLive).2)⟩

private theorem prelift_deleted_role {x : Skeleton sixFour} {p : Site 6} (deleted : pinDeletes x p) :
    Grid.raw .empty x p = .C := by
  obtain ⟨g,hg,mem⟩ := deleted
  exact fusionGroups_sites_crystal _ _ (List.mem_filter.mp hg).1 mem

private theorem prelift_deletes_along {x : Skeleton sixFour} {a b : Site 6} (fits : a.z < 4)
    (edge : fused (Grid.raw .empty x) a b = true) (deletes : pinDeletes x b) : pinDeletes x a := by
  obtain ⟨g,hg,member⟩ := deletes
  exact ⟨g,hg,fusionGroups_closed_at_edge _ _ (List.mem_filter.mp hg).1 member fits edge⟩

private theorem prelift_top_deleted (x : Skeleton sixFour) (p : Site 6) (top : p.z = 3)
    (hit : Grid.raw .empty x p = .C) : pinDeletes x p := by
  let raw := Grid.raw .empty x
  have site : p ∈ sites 6 4 := by
    obtain ⟨z,q⟩ := p
    exact List.mem_flatMap.mpr ⟨z,List.mem_range.mpr (by change z = 3 at top; omega),
      List.mem_map.mpr ⟨q,by simp,rfl⟩⟩
  have live : p ∈ (sites 6 4).filter (fun p => raw p == .C) :=
    List.mem_filter.mpr ⟨site,beq_iff_eq.mpr hit⟩
  obtain ⟨g,hg,hp⟩ := components_cover _ (fused raw) live
  exact ⟨g,List.mem_filter.mpr ⟨hg,List.any_eq_true.mpr ⟨p,hp,beq_iff_eq.mpr top⟩⟩,hp⟩

private theorem prelift_deletion_path {x : Skeleton sixFour} {p : Site 6} (deleted : pinDeletes x p) :
    ∃ t, t.z = 3 ∧ ConnectedIn ((sites 6 4).filter fun a => Grid.raw .empty x a == .C)
      (fused (Grid.raw .empty x)) p t := by
  obtain ⟨g,hg,hp⟩ := deleted
  obtain ⟨group,trigger⟩ := List.mem_filter.mp hg
  obtain ⟨t,ht,top⟩ := List.any_eq_true.mp trigger
  refine ⟨t,beq_iff_eq.mp top,?_⟩
  let raw := Grid.raw .empty x
  let dom := (sites 6 4).filter fun p => raw p == .C
  obtain ⟨seed,_,same⟩ := components_seed dom (fused raw) group
  subst g
  have fromP := (reach_iff _ _ _ _).mp hp
  have fromT := (reach_iff _ _ _ _).mp ht
  exact connectedIn_trans fromP (connectedIn_symm (fun a b h => fused_symmetric raw a b ▸ h) fromT)

private theorem prelift_crystal_dom {x : Skeleton sixFour} {p : Site 6}
    (mem : p ∈ (sites 6 4).filter fun a => Grid.raw .empty x a == .C) :
    p.z < 4 ∧ Grid.raw .empty x p = .C := by
  obtain ⟨domain,role⟩ := List.mem_filter.mp mem
  obtain ⟨z,hz,r⟩ := List.mem_flatMap.mp domain
  obtain ⟨q,_,eq⟩ := List.mem_map.mp r
  exact ⟨(congrArg Site.z eq) ▸ List.mem_range.mp hz,beq_iff_eq.mp role⟩

private theorem prelift_fusion_up {x : Raw 6 Role} {a b : Site 6} (edge : fused x a b = true)
    (up : a.z < b.z) : b.z = a.z + 1 ∧ b.q = a.q := by
  have bond := fused_connected x a b edge
  simp only [connected,Bool.or_eq_true_iff,Bool.and_eq_true_iff,beq_iff_eq] at bond
  rcases bond with ⟨⟨⟨_,_⟩,same⟩,next|next⟩ | ⟨⟨_,same⟩,_⟩
  · exact ⟨next.symm,same.symm⟩
  · omega
  · omega

private def replayBridge (x : Skeleton sixFour) (q : Fin 6) : Prop :=
  x 2 q = .C ∧ x 3 q = .C

private instance replayBridgeDecidable (x : Skeleton sixFour) (q : Fin 6) : Decidable (replayBridge x q) :=
  inferInstanceAs (Decidable (x 2 q = .C ∧ x 3 q = .C))

private def replayTowers (source x : Skeleton sixFour) : Skeleton sixFour :=
  fun z q => if z.val < 3 then x z q else if replayBridge source q then .C else .empty

private theorem replay_towers_raw (source x : Skeleton sixFour) (p : Site 6) (fits : p.z < 4) :
    Grid.raw .empty (replayTowers source x) p =
      if p.z < 3 then Grid.raw .empty x p else if replayBridge source p.q then .C else .empty := by
  simp [replayTowers,Grid.raw,sixFour,fits]

private theorem replay_tower_deletes (x : Skeleton sixFour) (p : Site 6) (low : p.z < 3) :
    pinDeletes (replayTowers x x) p ↔ pinDeletes x p := by
  classical
  let trim := replayTowers x x
  let a := Grid.raw .empty x
  let b := Grid.raw .empty trim
  have eq (p : Site 6) (below : p.z < 3) : b p = a p := by
    change Grid.raw .empty (replayTowers x x) p = a p
    rw [replay_towers_raw x x p (by omega),ite_eq_left below]
  have included (p : Site 6) (fits : p.z < 4) (crystal : b p = .C) : b p = a p := by
    by_cases below : p.z < 3
    · exact eq p below
    have top : p.z = 3 := by omega
    obtain ⟨z,q⟩ := p
    change z = 3 at top
    subst z
    have bridge : replayBridge x q := by
      change Grid.raw .empty (replayTowers x x) ⟨3,q⟩ = .C at crystal
      rw [replay_towers_raw x x ⟨3,q⟩ (show 3 < 4 by decide),ite_eq_right (show ¬ 3 < 3 by decide)] at crystal
      split at crystal
      · assumption
      · exact Role.noConfusion crystal
    exact crystal.trans bridge.2.symm
  constructor
  · intro removed
    obtain ⟨t,top,path⟩ := prelift_deletion_path removed
    clear low removed
    unfold ConnectedIn at path
    induction path with
    | @seed v hv endAt =>
      obtain ⟨fits,crystal⟩ := prelift_crystal_dom hv
      exact prelift_top_deleted x v ((congrArg Site.z (of_decide_eq_true endAt)).trans top)
        ((included v fits crystal).symm.trans crystal)
    | @step u v hu bond rest ih =>
      obtain ⟨fits,crystal⟩ := prelift_crystal_dom hu
      obtain ⟨near,other⟩ := prelift_crystal_dom (reaches_domain rest)
      have edge : fused a u v = true := by
        change fused b u v = true at bond
        simpa only [fused,connected,included u fits crystal,included v near other] using bond
      exact prelift_deletes_along fits edge ih
  · intro removed
    obtain ⟨t,top,path⟩ := prelift_deletion_path removed
    clear removed
    unfold ConnectedIn at path
    induction path with
    | seed _ atEnd =>
      have same := congrArg Site.z (of_decide_eq_true atEnd)
      omega
    | @step u v hu bond rest ih =>
      obtain ⟨fits,crystal⟩ := prelift_crystal_dom hu
      obtain ⟨near,other⟩ := prelift_crystal_dom (reaches_domain rest)
      by_cases under : v.z < 3
      · have edge : fused b u v = true := by simpa only [fused,connected,eq u low,eq v under] using bond
        exact prelift_deletes_along fits edge (ih under)
      · obtain ⟨next,col⟩ := prelift_fusion_up bond (by omega)
        have ur : u.z = 2 := by omega
        have vr : v.z = 3 := by omega
        have ua : u = ⟨2,u.q⟩ := by cases u; exact congrArg (fun z => Site.mk z _) ur
        have va : v = ⟨3,u.q⟩ := by cases v; rw [Site.mk.injEq]; exact ⟨vr,col⟩
        rw [ua] at crystal ⊢
        rw [va] at other
        have bridge : replayBridge x u.q := ⟨crystal,other⟩
        have high : b ⟨3,u.q⟩ = .C := by
          change Grid.raw .empty (replayTowers x x) ⟨3,u.q⟩ = .C
          rw [replay_towers_raw x x ⟨3,u.q⟩ (show 3 < 4 by decide),ite_eq_right (show ¬ 3 < 3 by decide),ite_eq_left bridge]
        have base : b ⟨2,u.q⟩ = .C := (eq _ (show 2 < 3 by decide)).trans crystal
        have edge : fused b ⟨2,u.q⟩ ⟨3,u.q⟩ = true := by simp [fused,connected,base,high]
        exact prelift_deletes_along (show 2 < 4 by decide) edge
          (prelift_top_deleted trim _ rfl high)

/-- Keeping just the top crystals that bridge to row two preserves the next pin. -/
theorem sixFour_pin_keep_bridges (x : Skeleton sixFour) :
    pin spatial (replayTowers x x) = pin spatial x := by
  have agrees : pinInput spatial (replayTowers x x) = pinInput spatial x := by
    funext p
    obtain ⟨z,q⟩ := p
    cases z with
    | zero =>
      change (if Grid.raw .empty (replayTowers x x) ⟨0,q⟩ != .empty then Role.P else .empty) =
        (if Grid.raw .empty x ⟨0,q⟩ != .empty then Role.P else .empty)
      rw [replay_towers_raw x x ⟨0,q⟩ (show 0 < 4 by decide),ite_eq_left (show 0 < 3 by decide)]
    | succ z =>
      change (if z < 3 && !(pinBroken sixFour (Grid.raw .empty (replayTowers x x))).any (·.contains ⟨z,q⟩)
        then Grid.raw .empty (replayTowers x x) ⟨z,q⟩ else .empty) =
        (if z < 3 && !(pinBroken sixFour (Grid.raw .empty x)).any (·.contains ⟨z,q⟩)
          then Grid.raw .empty x ⟨z,q⟩ else .empty)
      by_cases low : z < 3
      · rw [replay_towers_raw _ _ _ (show z < 4 by omega),ite_eq_left low]
        have holds (y : Skeleton sixFour) :
            (pinBroken sixFour (Grid.raw .empty y)).any (·.contains ⟨z,q⟩) = true ↔ pinDeletes y ⟨z,q⟩ := by
          simp only [pinDeletes,List.any_eq_true,List.contains_iff_mem]
        rw [Bool.eq_iff_iff.mpr ((holds _).trans ((replay_tower_deletes x ⟨z,q⟩ low).trans (holds _).symm))]
      · simp [low]
  change collapse sixFour .empty id (pinInput spatial (replayTowers x x)) 4 = _
  rw [agrees]
  rfl

private theorem replay_towers_append {source a b : Skeleton sixFour} (append : AppendableDelta a b)
    (lowA : ∀ q, a 3 q = .empty) (lowB : ∀ q, b 3 q = .empty)
    (tower : ∀ q, replayBridge source q → b 2 q = .C) :
    AppendableDelta (replayTowers source a) (replayTowers source b) := by
  let d := replayTowers source a
  let t := replayTowers source b
  have rows : ∀ z : Fin 4, z.val < 3 ∨ z = 3 := by decide
  have pref : ColumnPrefix d t := by
    intro q
    obtain ⟨cut,bound,reads,crystals⟩ := append.1 q
    by_cases bridge : replayBridge source q
    · have included : 2 < cut := crystals 2 (tower q bridge)
      refine ⟨4,Nat.le_refl _,fun z => ?_,fun z _ => z.isLt⟩
      have inside : z.val < 4 := z.isLt
      simp only [inside,ite_true]
      rcases rows z with low | rfl
      · have old : a z q = b z q := (reads z).trans (ite_eq_left (by omega))
        simpa only [d,t,replayTowers,low,ite_true] using old
      · simp [d,t,replayTowers,bridge,show ¬ (3 : Fin 4).val < 3 by decide]
    · refine ⟨cut,bound,fun z => ?_,fun z hit => ?_⟩
      · rcases rows z with low | rfl
        · simpa only [d,t,replayTowers,low,ite_true] using reads z
        · simp [d,t,replayTowers,bridge,show ¬ (3 : Fin 4).val < 3 by decide]
      · rcases rows z with low | rfl
        · apply crystals z
          simpa only [t,replayTowers,low,ite_true] using hit
        · simp [t,replayTowers,bridge,show ¬ (3 : Fin 4).val < 3 by decide] at hit
  have delta : deltaRaw d t = deltaRaw a b := by
    funext p
    by_cases fits : p.z < 4
    · rw [deltaRaw,deltaRaw]
      change (if Grid.raw .empty (replayTowers source a) p = .empty then
          Grid.raw .empty (replayTowers source b) p else .empty) = _
      rw [replay_towers_raw source a p fits,replay_towers_raw source b p fits]
      by_cases low : p.z < 3
      · simp only [low,ite_true]
      · obtain ⟨row,q⟩ := p
        have top : row = 3 := by change row < 4 at fits; change ¬ row < 3 at low; omega
        subst row
        have az : Grid.raw .empty a ⟨3,q⟩ = .empty := lowA q
        have bz : Grid.raw .empty b ⟨3,q⟩ = .empty := lowB q
        rw [az,bz]
        simp only [low,ite_false,ite_true]
        split <;> decide
    · have height : ¬ p.z < sixFour.H := fits
      simp [deltaRaw,Grid.raw,height]
  refine ⟨pref,columnPrefix_delta_crystal_free pref,?_⟩
  intro g hg
  rw [delta] at hg
  obtain ⟨p,hp,stop⟩ := append.2.2 g hg
  refine ⟨p,hp,?_⟩
  rcases stop with atGround | below
  · exact Or.inl atGround
  · right
    have fits : p.z < 4 := ((occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ hg hp)).1
    have low : p.z - 1 < 3 := by omega
    change Grid.raw .empty (replayTowers source b) {p with z := p.z - 1} ≠ .empty
    rw [replay_towers_raw source b _ (by change p.z - 1 < 4; omega),ite_eq_left low]
    exact below

private theorem prelift_clean_shift (x : Skeleton sixFour) (i row : Nat) (room : 1+i < 3)
    (clean : ¬ SixFourLowSlot x (1+i)) (low : row ≤ 1+i) (q : Fin 6) :
    pinInput spatial x ⟨row+1,q⟩ = Grid.raw .empty x ⟨row,q⟩ := by
  let raw := Grid.raw .empty x
  have fits : row < 3 := by omega
  have tested : (pinBroken sixFour raw).any (·.contains ⟨row,q⟩) = false := by
    cases test : (pinBroken sixFour raw).any (·.contains ⟨row,q⟩)
    · rfl
    · obtain ⟨g,hg,member⟩ := List.any_eq_true.mp test
      exact (clean ((sixFour_lowSlot_iff_stageDeletesLow x i room).mpr
        ⟨g,hg,⟨row,q⟩,List.contains_iff_mem.mp member,low⟩)).elim
  change (if row < 3 && !(pinBroken sixFour raw).any (·.contains ⟨row,q⟩) then raw ⟨row,q⟩ else .empty) = _
  rw [tested]
  exact ite_eq_left (by simp [fits])

/-- Case D1a. The clean first pin is absorbed into the root while bridges schedule the remaining deletion. -/
theorem sixFour_skip_clean_first {r x first second : Skeleton sixFour} (root : SixFourRoot r)
    (made : SpatialMake r) (trace : SixFourTwoTrace r x first second) (top : x 3 0 = .C)
    (clean : ¬ SixFourLowSlot first 1) :
    ∃ r', SpatialMake r' ∧ rootCheck6 r' = true ∧ TailForm r' x 1 := by
  let tower (q : Fin 6) := if replayBridge second q then 3 else 0
  let D := prefixGrid (fun z q => pinInput spatial first ⟨z.val,q⟩ : Skeleton sixFour) (fun _ => 3)
  let T := prefixGrid second (fun _ => 3)
  let p := pin spatial first
  have firstMade := stackAppend_preserves_spatialMake made trace.before
  have liftK := sixFour_pin_K first (spatialMake_implies_A first firstMade)
  have carries (q : Fin 6) (hit : second 2 q = .C) : first 1 q = .C := by
    have retained : p 2 q = .C := stackAppend_crystal_source trace.between 2 q hit
    have role : Grid.raw .empty p ⟨2,q⟩ = .C := retained
    exact (pin_crystal_origin_unbroken first ⟨2,q⟩ (show 2 < 4 by decide) role).2.1
  have tall (q : Fin 6) (atTop : 3 ≤ tower q) : replayBridge second q := by
    by_cases h : replayBridge second q
    · exact h
    · have zero : tower q = 0 := ite_eq_right h
      omega
  obtain ⟨anchor,-⟩ := sixFour_twoTrace_top_crystal trace 0 top
  obtain ⟨checked,built,start⟩ := sixFour_prelift_first_stage root made trace.before (fun _ => .empty) tower
    anchor (fun _ => by decide) (fun q h => carries q (tall q h).1)
  have arrivals : AppendableDelta D (prefixGrid p (fun _ => 3)) :=
    sixFour_pin_low_arrivals (.zero trace.before) firstMade (i := 0) (by decide) clean
  have rest := appendableDelta_truncate ((stackAppend_iff_appendable _ _ liftK).mp trace.between) 3
  have append : AppendableDelta D T := appendableDelta_trans arrivals rest
  have TBridge (q : Fin 6) (h : replayBridge second q) : T 2 q = .C := h.1
  have trimmed := replay_towers_append append (fun _ => rfl) (fun _ => rfl) TBridge
  have startEq : preliftGrid first (first 0) (fun _ => .empty) (fun _ => false) tower = replayTowers second D := by
    funext z q
    have rows : ∀ z : Fin 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
    rcases rows z with rfl | rfl | rfl | rfl
    · change (if first 0 q = .empty then Role.empty else .P) = (if first 0 q != .empty then .P else .empty)
      by_cases idle : first 0 q = .empty <;> simp [idle]
    · change first 0 q = pinInput spatial first ⟨0+1,q⟩
      exact (prelift_clean_shift first 0 0 (by decide) clean (by decide) q).symm
    · change first 1 q = pinInput spatial first ⟨1+1,q⟩
      exact (prelift_clean_shift first 0 1 (by decide) clean (by decide) q).symm
    · change (if 3 ≤ tower q then Role.C else .empty) = (if replayBridge second q then .C else .empty)
      by_cases bridge : replayBridge second q <;> simp [tower,bridge]
  have endEq : replayTowers second T = replayTowers second second := by
    funext z q
    by_cases low : z.val < 3 <;> simp [replayTowers,T,prefixGrid,low]
  rw [endEq,← startEq] at trimmed
  cases start with
  | zero initial =>
    have ctrl := six_four_closure_K _ built
    have initialDelta := (stackAppend_iff_appendable _ _ ctrl).mp initial
    have chain := (stackAppend_iff_appendable _ _ ctrl).mpr (appendableDelta_trans initialDelta trimmed)
    refine ⟨_,built,checked,.step (.zero chain) ?_⟩
    rw [sixFour_pin_keep_bridges]
    exact trace.after

/-- A clean second slot needs no top triggers. Its low setup can be replayed from any checked trimmed first output. -/
theorem sixFour_skip_clean_second_of_checked_prefix {r x first second : Skeleton sixFour}
    (trace : SixFourTwoTrace r x first second) (originalMade : SpatialMake r)
    (clean : ¬ SixFourLowSlot second 2)
    (checked : rootCheck6 (prefixGrid (pin spatial first) (fun _ => 3)) = true) :
    ∃ r', SpatialMake r' ∧ rootCheck6 r' = true ∧ TailForm r' x 1 := by
  let r' := prefixGrid (pin spatial first) (fun _ => 3)
  have made := rootCheck6_sound r' checked
  have liftK := sixFour_pin_K first
    (spatialMake_implies_A first (stackAppend_preserves_spatialMake originalMade trace.before))
  have delta := appendableDelta_truncate ((stackAppend_iff_appendable _ _ liftK).mp trace.between) 3
  have chain := (stackAppend_iff_appendable _ _ (six_four_closure_K r' made)).mpr delta
  have noBridge (q : Fin 6) : ¬ replayBridge second q := by
    intro h
    have top : Grid.raw .empty second ⟨3,q⟩ = .C := h.2
    have bottom : Grid.raw .empty second ⟨2,q⟩ = .C := h.1
    have joined : fused (Grid.raw .empty second) ⟨2,q⟩ ⟨3,q⟩ = true := by simp [fused,connected,top,bottom]
    exact clean ⟨q,prelift_deletes_along (show 2 < 4 by decide) joined (prelift_top_deleted second _ rfl top)⟩
  have rebuilt : replayTowers second second = prefixGrid second (fun _ => 3) := by
    funext z q
    simp [replayTowers,prefixGrid,noBridge q]
  have last := sixFour_pin_keep_bridges second
  rw [rebuilt] at last
  exact ⟨r',made,checked,.step (.zero chain) (last.symm ▸ trace.after)⟩

/-- In a newly grounded column the material below the second slot is ordinary or a pin. If an
ordinary source was already suspended in row one, it supplies the first contact at the floor. -/
theorem sixFour_first_pin_ground_arrival {first second : Skeleton sixFour}
    (chain : StackAppend (pin spatial first) second) (rules : A first)
    (q : Fin 6) (gap : first 0 q = .empty) :
    second 0 q ≠ .C ∧ (second 0 q ≠ .empty → first 1 q = .N →
      ((⟨0,q⟩ : Site 6),⟨2,q⟩) ∈ settlement (pinInput spatial first) 4 []) := by
  let p := pin spatial first
  let raw := Grid.raw .empty first
  let input := pinInput spatial first
  let out := Grid.raw .empty p
  have pref := stackAppend_columnPrefix (sixFour_pin_K first rules) chain
  constructor
  · intro hit
    have atPin : p 0 q = .C := stackAppend_crystal_source chain 0 q hit
    have impossible := (pin_crystal_origin first ⟨0,q⟩ (show 0 < 4 by decide) atPin).1
    exact (Nat.lt_irrefl 0 impossible).elim
  · intro arrives oldN
    have srcN : input ⟨2,q⟩ = .N := by
      have old : raw ⟨1,q⟩ = .N := oldN
      have never : ¬ pinDeletes first ⟨1,q⟩ := fun bad => Role.noConfusion (old.symm.trans (prelift_deleted_role bad))
      have test : (pinBroken sixFour raw).any (·.contains ⟨1,q⟩) = false := by
        cases h : (pinBroken sixFour raw).any (·.contains ⟨1,q⟩)
        · rfl
        · obtain ⟨g,hg,member⟩ := List.any_eq_true.mp h
          exact (never ⟨g,hg,List.contains_iff_mem.mp member⟩).elim
      change (if 1 < 3 && !(pinBroken sixFour raw).any (·.contains ⟨1,q⟩) then raw ⟨1,q⟩ else .empty) = .N
      rw [test]
      exact (ite_eq_left (by decide : (decide (1 < 3) && !false) = true)).trans old
    obtain ⟨d,atD⟩ := settlement_noncrystal_origin input 4 []
      ((occupied_iff _ _ _).mpr ⟨show 2 < 4 by decide,by rw [srcN]; decide⟩)
      (by rw [srcN]; decide) (fun _ hg => (List.not_mem_nil hg).elim)
    have sameCol : d.q = q := settlement_column input 4 [] atD
    have fit : d.z < 4 := Nat.lt_of_le_of_lt (settlement_nonascending input 4 [] atD) (show 2 < 4 by decide)
    have dRole : out d = .N := (collapse_read_origin sixFour input 4 atD fit).2.trans srcN
    have used : out d ≠ .empty := by rw [dRole]; decide
    obtain ⟨cut,_,reads,_⟩ := pref q
    have room : d.z < cut := by
      have live : p ⟨d.z,fit⟩ q ≠ .empty := by
        rw [← sameCol]
        exact fun h => used ((dite_eq_left fit).trans h)
      by_cases inside : d.z < cut
      · exact inside
      · exact (live ((reads ⟨d.z,fit⟩).trans (ite_eq_right inside))).elim
    have floorPresent : out ⟨0,q⟩ ≠ .empty := by
      change pin spatial first 0 q ≠ .empty
      rw [reads,ite_eq_left (show (0 : Fin 4).val < cut by change 0 < cut; omega)]
      exact arrives
    obtain ⟨s,atFloor⟩ := collapse_has_origin sixFour input 4
      ((occupied_iff _ _ _).mpr ⟨show 0 < 4 by decide,floorPresent⟩)
    have source := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source input 4 atFloor)).2
    have col := (settlement_column input 4 [] atFloor).symm
    have lower : 2 ≤ s.z := by
      obtain ⟨row,k⟩ := s
      change k = q at col
      subst k
      cases row with
      | zero =>
        have blank : input ⟨0,q⟩ = .empty := by
          change (if first 0 q != .empty then Role.P else .empty) = .empty
          simp [gap]
        exact (source blank).elim
      | succ row =>
        cases row with
        | zero =>
          have blank : input ⟨1,q⟩ = .empty := by
            change (if 0 < 3 && !(pinBroken sixFour raw).any (·.contains ⟨0,q⟩) then raw ⟨0,q⟩ else .empty) = .empty
            have old : raw ⟨0,q⟩ = .empty := gap
            rw [old]
            split <;> rfl
          exact (source blank).elim
        | succ row => exact Nat.le_add_left 2 row
    rcases Nat.eq_or_lt_of_le lower with eq | later
    · have point : s = ⟨2,q⟩ := by cases s; rw [Site.mk.injEq]; exact ⟨eq.symm,col⟩
      rwa [point] at atFloor
    · have below := settlement_ordered input 4 [] _ atD _ atFloor col.symm later
      exact (Nat.not_lt_zero _ below).elim

private def preliftUp (p : Site 6) : Site 6 := {p with z := p.z + 1}

private theorem prelift_shift_fused (a b : Raw 6 Role) (p q : Site 6)
    (atP : b (preliftUp p) = a p) (atQ : b (preliftUp q) = a q) :
    fused b (preliftUp p) (preliftUp q) = fused a p q := by
  have shift (i j : Nat) : (i+1 == j+1) = (i == j) := by
    apply Bool.eq_iff_iff.mpr
    simp [beq_iff_eq]
  simp only [fused,connected,atP,atQ]
  simp only [preliftUp,shift]

/-- Putting a top trigger above each marked row-one crystal preserves the first slot's low deletions
after the low band is raised. The newly inserted floor has no crystal. -/
theorem sixFour_prelift_preserves_deletions (x : Skeleton sixFour) (arrival : Fin 6 → Role)
    (tower : Fin 6 → Nat) (arrives : ∀ q, arrival q ≠ .C)
    (trigger : ∀ q, 3 ≤ tower q ↔ pinDeletes x ⟨1,q⟩) (p : Site 6) (low : p.z < 2) :
    pinDeletes (preliftGrid x (x 0) arrival (fun _ => false) tower) {p with z := p.z+1} ↔ pinDeletes x p := by
  let w := preliftGrid x (x 0) arrival (fun _ => false) tower
  let a := Grid.raw .empty x
  let b := Grid.raw .empty w
  change pinDeletes w (preliftUp p) ↔ pinDeletes x p
  have reads (p : Site 6) (below : p.z < 2) : b (preliftUp p) = a p := by
    obtain ⟨z,q⟩ := p
    have rows : z = 0 ∨ z = 1 := by change z < 2 at below; omega
    rcases rows with rfl | rfl <;> rfl
  have floor (q : Fin 6) : b ⟨0,q⟩ ≠ .C := by
    change (if x 0 q = .empty then arrival q else Role.P) ≠ .C
    split
    · exact arrives q
    · decide
  have marked (q : Fin 6) : b ⟨3,q⟩ = .C ↔ pinDeletes x ⟨1,q⟩ := by
    change (if 3 ≤ tower q then Role.C else .empty) = .C ↔ _
    rw [← trigger q]
    by_cases h : 3 ≤ tower q <;> simp [h]
  have planted (q : Fin 6) (deleted : pinDeletes x ⟨1,q⟩) : pinDeletes w (preliftUp ⟨1,q⟩) := by
    have above := (marked q).mpr deleted
    have lower : b ⟨2,q⟩ = .C := (reads _ (show 1 < 2 by decide)).trans (prelift_deleted_role deleted)
    have edge : fused b ⟨2,q⟩ ⟨3,q⟩ = true := by simp [fused,connected,lower,above]
    exact prelift_deletes_along (show 2 < 4 by decide) edge (prelift_top_deleted w _ rfl above)
  constructor
  · intro deleted
    obtain ⟨t,top,path⟩ := prelift_deletion_path deleted
    have start : 0 < (preliftUp p).z ∧ (preliftUp p).z < 3 := by simp [preliftUp]; omega
    have walk {v : Site 6} (path : ConnectedIn ((sites 6 4).filter fun a => b a == .C) (fused b) v t)
        (within : 0 < v.z ∧ v.z < 3) : pinDeletes x {v with z := v.z-1} := by
      unfold ConnectedIn at path
      induction path with
      | seed _ endAt =>
        have same := congrArg Site.z (of_decide_eq_true endAt)
        omega
      | @step u v hu edge rest ih =>
        let u0 : Site 6 := {u with z := u.z-1}
        let v0 : Site 6 := {v with z := v.z-1}
        have orig : preliftUp u0 = u := by
          have row : u.z-1+1 = u.z := by omega
          cases u; simpa [preliftUp,u0] using row
        have lowU : u0.z < 2 := by change u.z-1 < 2; omega
        have atV := prelift_crystal_dom (x := w) (reaches_domain rest)
        have posV : 0 < v.z := by
          apply Nat.pos_of_ne_zero
          intro h
          have eq : v = ⟨0,v.q⟩ := by cases v; simp_all
          exact floor v.q (by rw [← eq]; exact atV.2)
        by_cases lowV : v.z < 3
        · have oldV : preliftUp v0 = v := by
            have row : v.z-1+1 = v.z := by omega
            cases v; simpa [preliftUp,v0] using row
          have fits : v0.z < 2 := by change v.z-1 < 2; omega
          have bond := prelift_shift_fused a b u0 v0 (reads _ lowU) (reads _ fits)
          rw [orig,oldV,edge] at bond
          exact prelift_deletes_along (Nat.lt_trans lowU (by decide)) bond.symm (ih ⟨posV,lowV⟩)
        · obtain ⟨next,same⟩ := prelift_fusion_up edge (by omega)
          have urow : u.z = 2 := by omega
          have vrow : v.z = 3 := by have := atV.1; omega
          have eqU : u0 = ⟨1,v.q⟩ := by
            rw [Site.mk.injEq]
            exact ⟨by change u.z-1 = 1; omega,same.symm⟩
          have eqV : v = ⟨3,v.q⟩ := by cases v; simp_all
          change pinDeletes x u0
          rw [eqU]
          exact (marked v.q).mp (by rw [← eqV]; exact atV.2)
    have atStart := walk path start
    have eq : ({preliftUp p with z := (preliftUp p).z-1} : Site 6) = p := by cases p; rfl
    rwa [eq] at atStart
  · intro deleted
    obtain ⟨t,top,path⟩ := prelift_deletion_path deleted
    have walk {v : Site 6} (path : ConnectedIn ((sites 6 4).filter fun p => a p == .C) (fused a) v t)
        (within : v.z < 2) (removed : pinDeletes x v) : pinDeletes w (preliftUp v) := by
      unfold ConnectedIn at path
      induction path with
      | seed _ endAt =>
        have same := congrArg Site.z (of_decide_eq_true endAt)
        omega
      | @step u v hu edge rest ih =>
        by_cases hit : u.z = 1
        · have eq : u = ⟨1,u.q⟩ := by cases u; simp_all
          exact eq.symm ▸ planted u.q (eq ▸ removed)
        · have zero : u.z = 0 := by omega
          have nextFits : v.z < 2 := by
            by_cases h : v.z < 2
            · exact h
            · have step := (prelift_fusion_up edge (by omega)).1
              omega
          have backwards : fused a v u = true := (fused_symmetric a u v).symm.trans edge
          have target := ih nextFits (prelift_deletes_along (Nat.lt_trans nextFits (by decide)) backwards removed)
          have bond := prelift_shift_fused a b u v (reads _ within) (reads _ nextFits)
          change fused a u v = true at edge
          exact prelift_deletes_along (show (preliftUp u).z < 4 by change u.z+1 < 4; omega) (bond.trans edge) target
    exact walk path low deleted

/-- Once a replay restores the clean second slot's lifted inputs, all remaining low arrivals and
the final append chain can be replayed without another pin. -/
theorem sixFour_finish_clean_second_replay {r x first second start prelift : Skeleton sixFour}
    (trace : SixFourTwoTrace r x first second) (made : SpatialMake r)
    (clean : ¬ SixFourLowSlot second 2) (built : SpatialMake start) (checked : rootCheck6 start = true)
    (setup : StackAppend start prelift)
    (replay : AppendableDelta (pin spatial prelift) (fun z q => pinInput spatial second ⟨z.val,q⟩)) :
    ∃ r', SpatialMake r' ∧ rootCheck6 r' = true ∧ TailForm r' x 1 := by
  have madeFirst := stackAppend_preserves_spatialMake made trace.before
  have p : SpatialMake (pin spatial first) := .unary .pin madeFirst
    (pin_nonempty_of_K first (six_four_closure_K first madeFirst) (made_nonempty madeFirst))
  have madeSecond := stackAppend_preserves_spatialMake p trace.between
  have secondTail : TailForm r second 1 := .step (.zero trace.before) trace.between
  have arrivals := sixFour_pin_low_arrivals secondTail madeSecond (by decide) clean
  have prefixAll (y : Skeleton sixFour) : prefixGrid y (fun _ => 4) = y := by
    funext z q
    exact ite_eq_left z.isLt
  change AppendableDelta
    (prefixGrid (fun z q => pinInput spatial second ⟨z.val,q⟩) (fun _ => 4))
    (prefixGrid (pin spatial second) (fun _ => 4)) at arrivals
  rw [prefixAll,prefixAll] at arrivals
  have preliftMade := stackAppend_preserves_spatialMake built setup
  have pinMade : SpatialMake (pin spatial prelift) := .unary .pin preliftMade
    (pin_nonempty_of_K prelift (six_four_closure_K prelift preliftMade) (made_nonempty preliftMade))
  have control := six_four_closure_K _ pinMade
  have finalDelta := (stackAppend_iff_appendable _ _ (sixFour_pin_K second
    (spatialMake_implies_A second madeSecond))).mp trace.after
  have final := (stackAppend_iff_appendable _ _ control).mpr
    (appendableDelta_trans replay (appendableDelta_trans arrivals finalDelta))
  exact ⟨start,built,checked,.step (.zero setup) final⟩

end TMAM
