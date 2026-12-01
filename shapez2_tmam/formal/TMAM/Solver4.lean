import TMAM.PrefixClosure

namespace TMAM

/-- Stable, nonempty lower inputs with an appendable noncrystal difference. -/
def stackPreds (T : Skeleton (FourConfig H positive)) : List (Skeleton (FourConfig H positive)) :=
  ((cutVectors H).filterMap fun cut =>
    let D := prefixGrid T cut
    if (List.finRange 4).all (fun q => crystalCut T q ≤ cut q) && hasMaterial D &&
        controllable D && additionsSupported D T then some D else none)

theorem mem_stackPreds_iff (D T : Skeleton (FourConfig H positive)) :
    D ∈ stackPreds T ↔ NonemptyGrid spatial D ∧ K D ∧ AppendableDelta D T := by
  constructor
  · intro mem
    obtain ⟨cut, hm, hit⟩ := List.mem_filterMap.mp mem
    have bound := (mem_cutVectors_iff cut).mp hm
    dsimp only at hit
    split at hit
    · rename_i accepted
      injection hit with eq
      subst D
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq,
        hasMaterial_iff] at accepted
      obtain ⟨⟨⟨keeps, live⟩, controls⟩, supports⟩ := accepted
      have pref := prefixGrid_columnPrefix T cut bound keeps
      exact ⟨live, controls, (additionsSupported_iff pref).mp supports⟩
    · contradiction
  · rintro ⟨live, controls, append⟩
    obtain ⟨cut, bound, keeps, eq⟩ := columnPrefix_exists_cut append.1
    subst D
    apply List.mem_filterMap.mpr
    refine ⟨cut, (mem_cutVectors_iff cut).mpr bound, ?_⟩
    have retained : (List.finRange 4).all (fun q => crystalCut T q ≤ cut q) = true := by
      simpa [List.all_eq_true] using keeps
    simp [retained, (hasMaterial_iff _).mpr live, show controllable (prefixGrid T cut) = true from controls,
      (additionsSupported_iff append.1).mpr append]

private theorem pin_input_noncrystal (y : Skeleton c) (p : Site c.n)
    (inside : p.z < c.H - 1) (nonCrystal : Grid.raw .empty y p ≠ .C) :
    pinInput spatial y {p with z := p.z + 1} = Grid.raw .empty y p := by
  let raw := Grid.raw Role.empty y
  have intact : (pinBroken c raw).any (·.contains p) = false := by
    cases hit : (pinBroken c raw).any (·.contains p) with
    | false => rfl
    | true =>
      obtain ⟨g, hg, hp⟩ := List.any_eq_true.mp hit
      exact False.elim (nonCrystal (fusionGroups_sites_crystal raw c.H (List.mem_filter.mp hg).1 (by simpa using hp)))
  cases p with
  | mk z q =>
    change (if z < c.H - 1 && !(pinBroken c raw).any (·.contains ⟨z, q⟩) then
      raw ⟨z, q⟩ else .empty) = raw ⟨z, q⟩
    rw [intact]
    exact ite_eq_left (by simpa using inside)

private theorem ordinary_below_of_ground_empty (y : Skeleton c) (good : A y) (q : Fin c.n)
    (vacant : Grid.raw .empty y ⟨0, q⟩ = .empty) (z : Nat) (inside : z < c.H)
    (live : Grid.raw .empty y ⟨z, q⟩ ≠ .empty) : ∃ t ≤ z, Grid.raw .empty y ⟨t, q⟩ = .N := by
  let raw := Grid.raw Role.empty y
  obtain ⟨pins, _, lowerStop, _⟩ := (admissible_iff_column_rules y).mp good
  induction z using Nat.strongRecOn with
  | ind z ih =>
    have pos : 0 < z := Nat.pos_of_ne_zero (fun eq => live (eq.symm ▸ vacant))
    cases role : raw ⟨z, q⟩ with
    | empty => exact False.elim (live role)
    | N => exact ⟨z, Nat.le_refl _, role⟩
    | P =>
      obtain ⟨t, ht, hn⟩ := ih (z - 1) (by omega) (by omega) (by
        have atPin : raw ⟨z - 1 + 1, q⟩ = .P := by rwa [Nat.sub_add_cancel (by omega)]
        exact (supportedPins_iff _ _).mp pins (z - 1) (by omega) q atPin (by omega))
      exact ⟨t, by omega, hn⟩
    | C =>
      by_cases empty : raw ⟨z - 1, q⟩ = .empty
      · obtain ⟨t, ht, hn, _⟩ := lowerStop z inside q role pos empty
        exact ⟨t, by omega, hn⟩
      · obtain ⟨t, ht, hn⟩ := ih (z - 1) (by omega) (by omega) empty
        exact ⟨t, by omega, hn⟩

private theorem pin_output_of_ground_material (y : Skeleton c) (q : Fin c.n)
    (live : y ⟨0, c.heightPositive⟩ q ≠ .empty) : pin spatial y ⟨0, c.heightPositive⟩ q = .P := by
  let input := pinInput spatial y
  let p : Site c.n := ⟨0, q⟩
  have needle : input p = .P := by simp [input, p, pinInput, spatial, Grid.raw, c.heightPositive, live]
  have present : p ∈ occupied input c.H := (occupied_iff _ _ _).mpr ⟨c.heightPositive, by simp [needle]⟩
  obtain ⟨d, origin⟩ := settlement_noncrystal_origin input c.H [] present (by simp [needle]) (by simp)
  have col := settlement_column input c.H [] origin
  have lev := settlement_nonascending input c.H [] origin
  have same : d = p := by
    cases d
    simp only [p, Site.mk.injEq] at col lev ⊢
    exact ⟨Nat.eq_zero_of_le_zero lev, col⟩
  subst d
  have value := (collapse_read_origin c input c.H origin (show p.z < c.H from c.heightPositive)).2.trans needle
  change collapse c .empty id input c.H [] ⟨0, c.heightPositive⟩ q = .P
  simpa only [Grid.raw, p, c.heightPositive, dite_true] using value

theorem pin_ground_pin_iff_of_A (y : Skeleton c) (good : A y) (q : Fin c.n) :
    pin spatial y ⟨0, c.heightPositive⟩ q = .P ↔ y ⟨0, c.heightPositive⟩ q ≠ .empty := by
  refine ⟨?_, pin_output_of_ground_material y q⟩
  intro needle ground
  let raw := Grid.raw Role.empty y
  let input := pinInput spatial y
  let d : Site c.n := ⟨0, q⟩
  have vacant : raw d = .empty := by simpa [raw, d, Grid.raw, c.heightPositive] using ground
  have out : Grid.raw .empty (pin spatial y) d = .P := by simpa [d, Grid.raw, c.heightPositive] using needle
  have live : d ∈ occupied (Grid.raw .empty (pin spatial y)) c.H :=
    (occupied_iff _ _ _).mpr ⟨c.heightPositive, by simp [out]⟩
  obtain ⟨⟨z, srcQ⟩, origin⟩ := collapse_has_origin c input c.H live
  have oldBound := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ origin)).1
  have oldRole : input ⟨z, srcQ⟩ = .P := (collapse_read_origin c input c.H origin c.heightPositive).2.symm.trans out
  have col : srcQ = q := (settlement_column _ _ _ origin).symm
  subst srcQ
  cases z with
  | zero =>
    change (if raw d != .empty then Role.P else .empty) = .P at oldRole
    simp [vacant] at oldRole
  | succ z =>
    have read : raw ⟨z, q⟩ = .P := by
      change (if z < c.H - 1 && !(pinBroken c raw).any (·.contains ⟨z,q⟩) then raw ⟨z,q⟩ else .empty) = .P at oldRole
      split at oldRole
      · exact oldRole
      · contradiction
    change z + 1 < c.H at oldBound
    obtain ⟨t, bound, normal⟩ := ordinary_below_of_ground_empty y good q vacant z (by omega) (by simp [raw, read])
    have earlier : t < z := by
      apply Nat.lt_of_le_of_ne bound
      intro eq
      subst t
      exact Role.noConfusion (normal.symm.trans read)
    have value : input ⟨t + 1, q⟩ = .N := by
      exact (pin_input_noncrystal y ⟨t, q⟩ (by change t < c.H - 1; omega) (by simp [normal])).trans normal
    have occ : (⟨t + 1, q⟩ : Site c.n) ∈ occupied input c.H :=
      (occupied_iff _ _ _).mpr ⟨by change t+1 < c.H; omega, by simp [value]⟩
    obtain ⟨d', used⟩ := settlement_noncrystal_origin _ _ [] occ (by simp [value]) (by simp)
    have ordered := settlement_ordered input c.H [] (d', ⟨t + 1, q⟩) used (d, ⟨z + 1, q⟩) origin rfl
      (by change t + 1 < z + 1; omega)
    exact Nat.not_lt_zero _ ordered

private def columnRoles : (n : Nat) → List (Fin n → Role)
  | 0 => [Fin.elim0]
  | n + 1 => [Role.empty, .N, .C, .P].flatMap fun head => (columnRoles n).map (Fin.cases head)

private theorem mem_columnRoles (col : Fin h → Role) : col ∈ columnRoles h := by
  induction h with
  | zero =>
    simp only [columnRoles, List.mem_singleton]
    funext z
    exact Fin.elim0 z
  | succ h ih =>
    apply List.mem_flatMap.mpr
    refine ⟨col 0, by cases col 0 <;> simp, List.mem_map.mpr ⟨fun z => col z.succ, ih _, ?_⟩⟩
    funext z
    refine Fin.cases ?_ (fun k => ?_) z
    · rfl
    · rfl

private def pinColumns (P : Skeleton (FourConfig H positive)) (q : Fin 4) : List (Fin H → Role) :=
  (columnRoles H).filter fun col =>
    (P ⟨0, positive⟩ q == .P) == (col ⟨0, positive⟩ != .empty) &&
    admissible ((List.finRange H).map col) &&
    (List.finRange H).all fun z =>
      P z q != .C || (0 < z.val && col ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ == .C)

private def pinInputs (P : Skeleton (FourConfig H positive)) : List (Skeleton (FourConfig H positive)) :=
  (pinColumns P 0).flatMap fun a => (pinColumns P 1).flatMap fun b =>
    (pinColumns P 2).flatMap fun d => (pinColumns P 3).map fun e =>
      fun z q => match q.val with | 0 => a z | 1 => b z | 2 => d z | _ => e z

def pinPreds (P : Skeleton (FourConfig H positive)) : List (Skeleton (FourConfig H positive)) :=
  if (List.finRange 4).any (fun q => P ⟨0, positive⟩ q == .C) then [] else
    (pinInputs P).filter fun y => controllable y && sameGrid (pin spatial y) P

theorem mem_pinPreds_sound {P y : Skeleton (FourConfig H positive)} (mem : y ∈ pinPreds P) :
    K y ∧ pin spatial y = P := by
  unfold pinPreds at mem
  split at mem
  · simp at mem
  · obtain ⟨_, check⟩ := List.mem_filter.mp mem
    exact ⟨(Bool.and_eq_true_iff.mp check).1, (sameGrid_iff _ _).mp (Bool.and_eq_true_iff.mp check).2⟩

theorem mem_pinPreds_complete {P y : Skeleton (FourConfig H positive)} (made : SpatialMake y)
    (eq : pin spatial y = P) : y ∈ pinPreds P := by
  subst P
  have noGroundCrystal : (List.finRange 4).any (fun q => pin spatial y ⟨0, positive⟩ q == .C) = false := by
    cases hit : (List.finRange 4).any (fun q => pin spatial y ⟨0, positive⟩ q == .C)
    · rfl
    · obtain ⟨q, _, crystal⟩ := List.any_eq_true.mp hit
      have raw : Grid.raw .empty (pin spatial y) ⟨0,q⟩ = .C := by
        simpa [Grid.raw, positive] using crystal
      have impossible := (pin_crystal_origin y ⟨0,q⟩ positive raw).1
      exact False.elim ((Nat.lt_irrefl 0) impossible)
  have good := spatialMake_implies_A y made
  have every (q : Fin 4) : (fun z => y z q) ∈ pinColumns (pin spatial y) q := by
    apply List.mem_filter.mpr
    refine ⟨mem_columnRoles _, ?_⟩
    rw [Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨?_, good q⟩, ?_⟩
    · exact beq_iff_eq.mpr (Bool.eq_iff_iff.mpr (by
        simp only [beq_iff_eq, bne_iff_ne]
        exact pin_ground_pin_iff_of_A y good q))
    · apply List.all_eq_true.mpr
      intro z _
      by_cases material : pin spatial y z q = .C
      · have raw : Grid.raw .empty (pin spatial y) ⟨z.val,q⟩ = .C := by simpa [Grid.raw, z.isLt] using material
        obtain ⟨pos, reads⟩ := pin_crystal_origin y ⟨z.val,q⟩ z.isLt raw
        have within := Nat.lt_of_le_of_lt (Nat.sub_le z.val 1) z.isLt
        simp [material, show 0 < z.val from pos, Grid.raw, within] at reads ⊢
        exact reads
      · simp [material]
  simp only [pinPreds, noGroundCrystal, Bool.false_eq_true, ite_false, List.mem_filter]
  refine ⟨?_, Bool.and_eq_true_iff.mpr ⟨four_closure_K rfl y made, (sameGrid_iff _ _).mpr rfl⟩⟩
  simp only [pinInputs, List.mem_flatMap, List.mem_map]
  refine ⟨_, every 0, _, every 1, _, every 2, _, every 3, ?_⟩
  funext z q
  have cols : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide +kernel
  rcases cols q with rfl | rfl | rfl | rfl <;> rfl

private def checkA (x : Skeleton c) : Bool :=
  (List.finRange c.n).all fun q => admissible ((List.finRange c.H).map (fun z => x z q))

private theorem checkA_iff (x : Skeleton c) : checkA x = true ↔ A x := by
  simp [checkA, A, List.all_eq_true]

def solveZeroPin (x : Skeleton (FourConfig H positive)) : Bool :=
  hasMaterial x && (!hasCell x .C || (minimalStart x 0).isSome || (minimalStart x 1).isSome)

private theorem solveZeroPin_sound (x : Skeleton (FourConfig H positive)) (le5 : H ≤ 5)
    (controls : K x) (good : A x) (solved : solveZeroPin x = true) : SpatialMake x := by
  obtain ⟨live, zero⟩ := Bool.and_eq_true_iff.mp solved
  cases crystal : hasCell x .C
  · apply (crystal_free_spatialMake_iff x ?_).mpr
      ⟨controllable_stable x controls, (hasMaterial_iff x).mp live⟩
    intro z q eq
    have impossible := (hasCell_iff x .C).mpr ⟨z, q, eq⟩
    rw [crystal] at impossible
    contradiction
  · have feasible : ((minimalStart x 0).isSome || (minimalStart x 1).isSome) = true := by
      simpa [crystal] using zero
    obtain ⟨r, _, made, tail⟩ := (zeroPin_iff_minimalStart_le5 x le5 good ((hasCell_iff x .C).mp crystal)).mpr
      (Bool.or_eq_true_iff.mp feasible)
    exact tailForm_preserves_spatialMake rfl made tail

private theorem solveZeroPin_complete (x : Skeleton (FourConfig H positive)) (le5 : H ≤ 5)
    (r : Skeleton (FourConfig H positive)) (root : RootFamily r) (maker : SpatialMake r)
    (tail : TailForm r x 0) : solveZeroPin x = true := by
  apply Bool.and_eq_true_iff.mpr
  have made := tailForm_preserves_spatialMake rfl maker tail
  refine ⟨(hasMaterial_iff x).mpr (made_nonempty made), ?_⟩
  cases crystal : hasCell x .C
  · simp
  · have feasible := (zeroPin_iff_minimalStart_le5 x le5 (spatialMake_implies_A x made)
      ((hasCell_iff x .C).mp crystal)).mp ⟨r, root, maker, tail⟩
    simpa using Bool.or_eq_true_iff.mpr feasible

/-- Try a zero-pin finish, then remove one stack segment and one pin per recursive edge. -/
def solveTail (x : Skeleton (FourConfig H positive)) : Nat → Bool
  | 0 => controllable x && checkA x && solveZeroPin x
  | fuel + 1 => controllable x && checkA x && (solveZeroPin x ||
    (stackPreds x).any fun p => (pinPreds p).any fun y => solveTail y fuel)

private theorem solveTail_sound (le5 : H ≤ 5) (x : Skeleton (FourConfig H positive)) (fuel : Nat)
    (solved : solveTail x fuel = true) : SpatialMake x := by
  induction fuel generalizing x with
  | zero =>
    simp only [solveTail, Bool.and_eq_true] at solved
    obtain ⟨⟨controls, good⟩, zero⟩ := solved
    exact solveZeroPin_sound x le5 controls ((checkA_iff x).mp good) zero
  | succ fuel ih =>
    simp only [solveTail, Bool.and_eq_true] at solved
    obtain ⟨⟨controls, good⟩, search⟩ := solved
    rcases Bool.or_eq_true_iff.mp search with zero | next
    · exact solveZeroPin_sound x le5 controls ((checkA_iff x).mp good) zero
    · obtain ⟨p, stackMem, tested⟩ := List.any_eq_true.mp next
      obtain ⟨y, pinMem, sub⟩ := List.any_eq_true.mp tested
      obtain ⟨live, fixed, append⟩ := (mem_stackPreds_iff p x).mp stackMem
      have pinned := (mem_pinPreds_sound pinMem).2
      have pinLive : NonemptyGrid spatial (pin spatial y) := by rw [pinned]; exact live
      have pinnedMake : SpatialMake p := pinned ▸ (.unary .pin (ih y sub) pinLive)
      exact stackAppend_preserves_spatialMake pinnedMake ((stackAppend_iff_appendable p x fixed).mpr append)

private theorem solveTail_complete (le5 : H ≤ 5) {r x : Skeleton (FourConfig H positive)}
    (root : RootFamily r) (maker : SpatialMake r) {pins fuel : Nat} (tail : TailForm r x pins)
    (bound : pins ≤ fuel) : solveTail x fuel = true := by
  have made := tailForm_preserves_spatialMake rfl maker tail
  have k : controllable x = true := four_closure_K rfl x made
  have a := (checkA_iff x).mpr (spatialMake_implies_A x made)
  induction tail generalizing fuel with
  | zero chain =>
    have zero := solveZeroPin_complete _ le5 r root maker (.zero chain)
    cases fuel <;> simp [solveTail, k, a, zero]
  | @step y pins x before chain ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have ym := tailForm_preserves_spatialMake rfl maker before
      have yp : SpatialMake (pin spatial y) := .unary .pin ym
        (pin_nonempty_of_K y (four_closure_K rfl y ym) (made_nonempty ym))
      have pk := four_closure_K rfl _ yp
      have append := (stackAppend_iff_appendable _ _ pk).mp chain
      have stackMem := (mem_stackPreds_iff (pin spatial y) x).mpr ⟨made_nonempty yp, pk, append⟩
      have found : ((stackPreds x).any fun p => (pinPreds p).any fun y => solveTail y fuel) = true :=
        List.any_eq_true.mpr ⟨_, stackMem, List.any_eq_true.mpr
          ⟨y, mem_pinPreds_complete ym rfl, ih (by omega) ym (four_closure_K rfl _ ym)
            ((checkA_iff y).mpr (spatialMake_implies_A y ym))⟩⟩
      simp [solveTail, k, a, found]

def solveFour (x : Skeleton (FourConfig H positive)) : Bool := solveTail x (tailDepthBound x)

theorem solveFour_sound_le5 (le5 : H ≤ 5) (x : Skeleton (FourConfig H positive)) :
    solveFour x = true → SpatialMake x := solveTail_sound le5 x _

theorem solveFour_complete_le5 (le5 : H ≤ 5) (x : Skeleton (FourConfig H positive)) (made : SpatialMake x) :
    solveFour x = true := by
  obtain ⟨r, _, root, maker, tail, bound⟩ := four_tailForm_depth_bound rfl x made
  exact solveTail_complete le5 root maker tail bound

theorem solveFour_iff_spatialMake_le5 (le5 : H ≤ 5) (x : Skeleton (FourConfig H positive)) :
    solveFour x = true ↔ SpatialMake x := ⟨solveFour_sound_le5 le5 x, solveFour_complete_le5 le5 x⟩

def decidableSpatialMake_four_le5 (le5 : H ≤ 5) (x : Skeleton (FourConfig H positive)) : Decidable (SpatialMake x) :=
  if eq : solveFour x = true then .isTrue (solveFour_sound_le5 le5 x eq)
  else .isFalse (fun made => eq (solveFour_complete_le5 le5 x made))

def decidableMake_four_le5 (le5 : H ≤ 5) (x : Shape (FourConfig H positive)) : Decidable (Make x) :=
  letI := decidableSpatialMake_four_le5 le5 (erase x)
  decidable_of_iff (SpatialMake (erase x)) (make_iff_spatialMake x).symm

private theorem pin_material_origin (y : Skeleton c) {p : Site c.n} (inside : p.z < c.H)
    (live : Grid.raw .empty (pin spatial y) p ≠ .empty) :
    ∃ s, (p, s) ∈ settlement (pinInput spatial y) c.H [] ∧
      pinInput spatial y s = Grid.raw .empty (pin spatial y) p := by
  obtain ⟨s, origin⟩ := collapse_has_origin c (pinInput spatial y) c.H ((occupied_iff _ _ _).mpr ⟨inside, live⟩)
  exact ⟨s, origin, (collapse_read_origin c _ c.H origin inside).2.symm⟩

private theorem material_noncrystal_settles (raw : Raw c.n Role) {p : Site c.n} (inside : p.z < c.H)
    (live : raw p ≠ .empty) (normal : raw p ≠ .C) :
    ∃ d, (d, p) ∈ settlement raw c.H [] ∧ Grid.raw .empty (collapse c .empty id raw c.H) d = raw p := by
  obtain ⟨d, placed⟩ := settlement_noncrystal_origin raw c.H [] ((occupied_iff _ _ _).mpr ⟨inside, live⟩) normal (by simp)
  exact ⟨d, placed, (collapse_read_origin c raw c.H placed (Nat.lt_of_le_of_lt
    (settlement_nonascending raw c.H [] placed) inside)).2⟩

private theorem pin_anchor_source (y : Skeleton c) (q : Fin c.n) (z : Nat) (inside : z + 1 < c.H)
    (kept : Grid.raw .empty (pin spatial y) ⟨z + 1, q⟩ = .C) :
    (⟨z + 1,q⟩, ⟨z + 1,q⟩) ∈ settlement (pinInput spatial y) c.H [] := by
  obtain ⟨s, found, value⟩ := pin_material_origin y (p := ⟨z+1,q⟩) inside (by simp [kept])
  have eq := settlement_crystal_fixed _ _ _ found (value.trans kept)
  exact eq ▸ found

private theorem pin_read_old (y : Skeleton c) (z : Nat) (q : Fin c.n)
    (present : pinInput spatial y ⟨z + 1, q⟩ ≠ .empty) :
    pinInput spatial y ⟨z + 1, q⟩ = Grid.raw .empty y ⟨z,q⟩ := by
  let raw := Grid.raw Role.empty y
  change (if z < c.H-1 && !(pinBroken c raw).any (·.contains ⟨z,q⟩) then raw ⟨z,q⟩ else .empty) = raw ⟨z,q⟩
  split
  · rfl
  · exact False.elim (present (ite_eq_right (by assumption)))

private theorem pin_empty_below_ordinary (y : Skeleton c) (good : A y) (q : Fin c.n) (top : Nat)
    (pos : 0 < top) (inside : top < c.H)
    (landed : Grid.raw .empty (pin spatial y) ⟨top,q⟩ = .N)
    (vacant : ∀ z < top, Grid.raw .empty (pin spatial y) ⟨z,q⟩ = .empty)
    (source : ∀ s, (⟨top,q⟩, s) ∈ settlement (pinInput spatial y) c.H [] → s.z = top) :
    Grid.raw .empty y ⟨top - 1,q⟩ = .N ∧ ∀ z < top - 1, Grid.raw .empty y ⟨z,q⟩ = .empty := by
  let out := Grid.raw Role.empty (pin spatial y)
  let input := pinInput spatial y
  obtain ⟨s, found, value⟩ := pin_material_origin y (p := ⟨top,q⟩) inside (by simp [landed])
  have same : s = (⟨top,q⟩ : Site c.n) := by
    cases s
    exact (Site.mk.injEq _ _ _ _).mpr ⟨source _ found, (settlement_column _ _ _ found).symm⟩
  subst s
  obtain ⟨h, rfl⟩ : ∃ h, top = h+1 := ⟨top-1, by omega⟩
  refine ⟨by simpa using (pin_read_old y h q (by rw [value, landed]; decide)).symm.trans (value.trans landed), ?_⟩
  have emptyGround : y ⟨0,c.heightPositive⟩ q = .empty := by
    apply Classical.byContradiction
    intro ne
    have ground := pin_output_of_ground_material y q ne
    exact Role.noConfusion (ground.symm.trans (by simpa [Grid.raw, c.heightPositive] using vacant 0 (by omega)))
  intro z hz
  apply Classical.byContradiction
  intro live
  obtain ⟨t, ht, nt⟩ := ordinary_below_of_ground_empty y good q (by simp [Grid.raw, c.heightPositive, emptyGround]) z
    (by omega) live
  have reads : input ⟨t+1,q⟩ = .N := (pin_input_noncrystal y ⟨t,q⟩ (by change t < c.H - 1; omega)
    (by simp [nt])).trans nt
  obtain ⟨d, placed, normal⟩ := material_noncrystal_settles (c := c) input (p := ⟨t+1,q⟩)
    (by change t+1 < c.H; omega) (by simp [reads]) (by simp [reads])
  have down := settlement_ordered input c.H [] (d, ⟨t+1,q⟩) placed (⟨h+1,q⟩, ⟨h+1,q⟩) found rfl
    (by change t+1 < h+1; omega)
  have col := settlement_column _ _ _ placed
  have empty : out d = .empty := by
    cases d with
    | mk row column =>
      change column = q at col
      subst column
      exact vacant row down
  exact Role.noConfusion (empty.symm.trans (normal.trans reads))

private def fixedIn (raw : Raw n Role) (height : Nat) : List (Site n) :=
  (stationaryGroups (adhesionGroups raw height)).flatten

private theorem pin_anchor_is_fixed (y : Skeleton c) (q : Fin c.n) (z : Nat) (inside : z + 1 < c.H)
    (kept : Grid.raw .empty (pin spatial y) ⟨z+1,q⟩ = .C) : ⟨z+1,q⟩ ∈ fixedIn (pinInput spatial y) c.H := by
  have atPair := pin_anchor_source y q z inside kept
  have atInput := (collapse_read_origin c _ c.H atPair inside).2.symm.trans kept
  exact List.mem_flatten.mpr (settlement_crystal_group_fixed _ _ atPair atInput)

private theorem pin_reads_fixed (y : Skeleton c) {p : Site c.n} (inside : p.z < c.H)
    (fixed : p ∈ fixedIn (pinInput spatial y) c.H) :
    Grid.raw .empty (pin spatial y) p = pinInput spatial y p := by
  obtain ⟨g, hg, hp⟩ := List.mem_flatten.mp fixed
  have inputFixed : g ∈ stationaryGroups (adhesionGroups (removeBroken (pinInput spatial y) []) c.H) := by
    simpa [removeBroken] using hg
  exact (collapse_read_origin c _ c.H (settlement_keeps_fixed _ _ [] inputFixed hp) inside).2

private theorem horizontally_fixed (raw : Raw n Role) (height z : Nat) (inside : z < height) (a b : Fin n)
    (near : ringAdjacent a b = true) (left : raw ⟨z,a⟩ = .N ∨ raw ⟨z,a⟩ = .C)
    (right : raw ⟨z,b⟩ = .N ∨ raw ⟨z,b⟩ = .C) (fixed : ⟨z,a⟩ ∈ fixedIn raw height) :
    ⟨z,b⟩ ∈ fixedIn raw height := by
  obtain ⟨g, hg, ha⟩ := List.mem_flatten.mp fixed
  have belongs : g ∈ adhesionGroups raw height := stationaryGroups_subset _ hg
  have edge : connected raw ⟨z,b⟩ ⟨z,a⟩ = true := by
    have rev : ringAdjacent b a = true := by simpa [ringAdjacent, Bool.or_comm] using near
    rcases left with s | s <;> rcases right with t | t <;> simp [connected, s, t, rev]
  have domainA := adhesionGroups_occupied raw height belongs ha
  have domainB : ⟨z,b⟩ ∈ occupied raw height := (occupied_iff _ _ _).mpr
    ⟨inside, by rcases right with material | material <;> simp [material]⟩
  exact List.mem_flatten.mpr ⟨g, hg, adhesionGroups_closed raw height belongs ha
    (.step domainB edge (.seed domainA (by simp)))⟩

private theorem pin_retains_adjacent_crystal (y : Skeleton c) (a b : Site c.n)
    (capA : a.z + 1 < c.H) (capB : b.z < c.H)
    (hit : Grid.raw .empty (pin spatial y) {a with z := a.z + 1} = .C)
    (adjacent : fused (Grid.raw .empty y) b a = true) :
    b.z + 1 < c.H ∧ Grid.raw .empty (pin spatial y) {b with z := b.z + 1} = .C := by
  let raw := Grid.raw Role.empty y
  let domain := (sites c.n c.H).filter fun p => raw p == .C
  have roles := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp adjacent).1
  have belongs (p : Site c.n) (inside : p.z < c.H) (role : raw p == .C) : p ∈ domain := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_flatMap.mpr ⟨p.z, List.mem_range.mpr inside,
      List.mem_map.mpr ⟨p.q, List.mem_finRange _, by cases p; rfl⟩⟩, role⟩
  have aMem := belongs a (by omega) roles.2
  have bMem := belongs b capB roles.1
  obtain ⟨g, hc, ha⟩ := components_cover domain (fused raw) aMem
  have hf : g ∈ fusionGroups raw c.H := hc
  obtain ⟨seed, _, eq⟩ := components_seed _ _ hc
  have inGroup := ha
  rw [eq] at ha
  have haPath : Reaches domain (fused raw) (fun p => decide (p = seed)) a := (reach_iff _ _ _ _).mp ha
  have hb : b ∈ g := by
    rw [eq]
    exact (reach_iff _ _ _ _).mpr (.step bMem adjacent haPath)
  exact pin_preserves_fusion_component y g hf a inGroup capA hit b hb

private abbrev Five : Config := FourConfig 5 (by decide)

private theorem prefix_agrees_at {D T : Skeleton c} (pref : ColumnPrefix D T) (q : Fin c.n) (z b : Fin c.H)
    (before : z.val ≤ b.val) (crystal : T b q = .C) : D z q = T z q := by
  obtain ⟨cut, _, cells, keeps⟩ := pref q
  rw [cells, ite_eq_left (Nat.lt_of_le_of_lt before (keeps b crystal))]

private theorem prefix_empty_at {D T : Skeleton c} (pref : ColumnPrefix D T) (q : Fin c.n) (z : Fin c.H)
    (vacant : T z q = .empty) : D z q = .empty := by
  obtain ⟨cut, _, cells, _⟩ := pref q
  simp [cells, vacant]

private theorem pin_witness_source_caps (y : Skeleton Five) (good : A y)
    (append : AppendableDelta (pin spatial y) witness5l) :
    Grid.raw .empty y (⟨2,0⟩ : Site 4) = .N ∧
    (∀ z < 2, Grid.raw .empty y (⟨z,0⟩ : Site 4) = .empty) ∧
    Grid.raw .empty y (⟨3,3⟩ : Site 4) = .N ∧
    ∀ z < 3, Grid.raw .empty y (⟨z,3⟩ : Site 4) = .empty := by
  let p := pin spatial y
  let out := Grid.raw Role.empty p
  have crystal : out ⟨4,0⟩ = .C := prefix_agrees_at append.1 0 4 4 (by decide) rfl
  have normal : out ⟨3,0⟩ = .N := prefix_agrees_at append.1 0 3 4 (by decide) rfl
  have vacant (z : Nat) (below : z < 3) : out ⟨z,0⟩ = .empty := by
    have inside : z < 5 := by omega
    have within : z < Five.H := inside
    simpa only [out, Grid.raw, dite_eq_left within] using (prefix_empty_at append.1 0 ⟨z,inside⟩ (by
      have levels : z = 0 ∨ z = 1 ∨ z = 2 := by omega
      rcases levels with rfl | rfl | rfl <;> rfl))
  have known : (⟨4,0⟩, ⟨4,0⟩) ∈ settlement (pinInput spatial y) 5 [] := pin_anchor_source y 0 3 (by decide) crystal
  have exactSource (s : Site 4) (hit : (⟨3,0⟩,s) ∈ settlement (pinInput spatial y) 5 []) : s.z = 3 := by
    have lower := settlement_nonascending _ _ _ hit
    have col : s.q = 0 := (settlement_column _ _ _ hit).symm
    have above : s.z < 4 := by
      apply Nat.lt_of_not_ge
      intro bad
      rcases Nat.eq_or_lt_of_le bad with same | tooHigh
      · have source4 : s = ⟨4,0⟩ := by
          cases s
          exact (Site.mk.injEq _ _ _ _).mpr ⟨same.symm, col⟩
        subst s
        have eq := settlement_unique_destination _ _ _ known hit
        contradiction
      · exact (by decide : ¬ (4 < 3)) (settlement_ordered _ _ _ (⟨4,0⟩,⟨4,0⟩) known (⟨3,0⟩,s) hit col.symm tooHigh)
    change 3 ≤ s.z at lower
    omega
  obtain ⟨normal0, empty0⟩ := pin_empty_below_ordinary y good 0 3 (by decide) (by decide) normal vacant exactSource
  let core := prefixGrid witness5l (crystalCut witness5l)
  let g : Group 4 := [⟨4,3⟩]
  have member : g ∈ adhesionGroups (deltaRaw core witness5l) 5 := by decide +kernel
  have lacks : ∀ v ∈ g, ¬ (v.z = 0 ∨ Grid.raw .empty witness5l {v with z := v.z - 1} ≠ .empty) := by
    intro v single
    simp [g] at single
    subst v
    decide +kernel
  have coreLe (s : Site 4) (hit : Grid.raw .empty core s ≠ .empty) : Grid.raw .empty p s ≠ .empty := by
    by_cases inside : s.z < 5
    · let z : Fin 5 := ⟨s.z,inside⟩
      have kept : s.z < crystalCut witness5l s.q := by
        by_cases lt : s.z < crystalCut witness5l s.q
        · exact lt
        · exact False.elim (hit (by simp [core, Grid.raw, inside, prefixGrid, lt]))
      obtain ⟨t, _, reads, includes⟩ := append.1 s.q
      have over := (crystalCut_le_iff witness5l s.q t).mpr includes
      have same : Grid.raw .empty core s = Grid.raw .empty p s := by
        have within : s.z < Five.H := inside
        simp only [Grid.raw, dite_eq_left within, core, prefixGrid, ite_eq_left kept]
        exact ((reads z).trans (ite_eq_left (show z.val < t from Nat.lt_of_lt_of_le kept over))).symm
      rwa [same] at hit
    · exact False.elim (hit (by simp [Grid.raw, inside]))
  have last := unanchored_delta_forced coreLe append member lacks (p := ⟨4,3⟩) (by simp [g])
  have normal3 : out ⟨4,3⟩ = .N := by
    have v := columnPrefix_keeps append.1 ⟨4,3⟩ last
    exact v.symm
  have vacant3 (z : Nat) (below : z < 4) : out ⟨z,3⟩ = .empty := by
    have inside : z < 5 := by omega
    have within : z < Five.H := inside
    simpa only [out, Grid.raw, dite_eq_left within] using (prefix_empty_at append.1 3 ⟨z,inside⟩ (by
      have levels : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by omega
      rcases levels with rfl | rfl | rfl | rfl <;> rfl))
  have exactSource3 (s : Site 4) (hit : (⟨4,3⟩,s) ∈ settlement (pinInput spatial y) 5 []) : s.z = 4 := by
    have above := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ hit)).1
    have below := settlement_nonascending _ _ _ hit
    change 4 ≤ s.z at below
    omega
  obtain ⟨normal3, empty3⟩ := pin_empty_below_ordinary y good 3 4 (by decide) (by decide) normal3 vacant3 exactSource3
  exact ⟨normal0, empty0, normal3, empty3⟩

set_option maxHeartbeats 2000000 in
private theorem pin_witness_other_columns (y : Skeleton Five) (good : A y)
    (append : AppendableDelta (pin spatial y) witness5l) :
    Grid.raw .empty y (⟨2,1⟩ : Site 4) = .C ∧
    Grid.raw .empty y (⟨3,2⟩ : Site 4) ≠ .N ∧
    (Grid.raw .empty y (⟨3,2⟩ : Site 4) = .C → Grid.raw .empty y (⟨2,2⟩ : Site 4) = .empty) := by
  let p := pin spatial y
  let raw := Grid.raw Role.empty y
  let out := Grid.raw Role.empty p
  let input := pinInput spatial y
  have c1 : out ⟨3,1⟩ = .C := prefix_agrees_at append.1 1 3 3 (by decide) rfl
  have c0 : out ⟨4,0⟩ = .C := prefix_agrees_at append.1 0 4 4 (by decide) rfl
  have lowC : raw ⟨2,1⟩ = .C := (pin_crystal_origin y ⟨3,1⟩ (by decide) c1).2
  have blank23 : out ⟨3,2⟩ = .empty := prefix_empty_at append.1 2 3 rfl
  have blank24 : out ⟨4,2⟩ = .empty := prefix_empty_at append.1 2 4 rfl
  have at1 := pin_anchor_is_fixed y 1 2 (by decide) c1
  have at0 := pin_anchor_is_fixed y 0 3 (by decide) c0
  have read1 : input ⟨3,1⟩ = .C := (pin_reads_fixed y (p := ⟨3,1⟩) (by decide) at1).symm.trans c1
  have read0 : input ⟨4,0⟩ = .C := (pin_reads_fixed y (p := ⟨4,0⟩) (by decide) at0).symm.trans c0
  have noC2 : raw ⟨2,2⟩ ≠ .C := by
    intro crystal
    have adj : fused raw ⟨2,2⟩ ⟨2,1⟩ = true := by
      simp [fused, connected, lowC, crystal, show ringAdjacent (2 : Fin 4) 1 = true by decide]
    have keep := (pin_retains_adjacent_crystal y ⟨2,1⟩ ⟨2,2⟩ (by decide) (by decide) c1 adj).2
    exact Role.noConfusion (blank23.symm.trans keep)
  have noN2 : raw ⟨2,2⟩ ≠ .N := by
    intro normal
    have reads : input ⟨3,2⟩ = .N := (pin_input_noncrystal y ⟨2,2⟩ (by decide) noC2).trans normal
    have fixed := horizontally_fixed input 5 3 (by decide) 1 2 (by decide) (Or.inr read1) (Or.inl reads) at1
    exact Role.noConfusion (blank23.symm.trans ((pin_reads_fixed y (p := ⟨3,2⟩) (by decide) fixed).trans reads))
  have lastN := (pin_witness_source_caps y good append).2.2.1
  have read3 : input ⟨4,3⟩ = .N := (pin_input_noncrystal y ⟨3,3⟩ (by decide) (by simp [lastN])).trans lastN
  have at3 := horizontally_fixed input 5 4 (by decide) 0 3 (by decide) (Or.inr read0) (Or.inl read3) at0
  have noNHigh : raw ⟨3,2⟩ ≠ .N := by
    intro normal
    have reads : input ⟨4,2⟩ = .N := (pin_input_noncrystal y ⟨3,2⟩ (by decide) (fun eq => Role.noConfusion (normal.symm.trans eq))).trans normal
    have fixed := horizontally_fixed input 5 4 (by decide) 3 2 (by decide) (Or.inl read3) (Or.inl reads) at3
    exact Role.noConfusion (blank24.symm.trans ((pin_reads_fixed y (p := ⟨4,2⟩) (by decide) fixed).trans reads))
  refine ⟨lowC, noNHigh, fun auxiliary => ?_⟩
  cases role : raw ⟨2,2⟩ with
  | empty => exact role
  | N => exact False.elim (noN2 role)
  | C => exact False.elim (noC2 role)
  | P =>
    have q := (admissible_iff_column_rules y).mp good |>.2.1
    have lower : ∀ t ≤ 2, raw ⟨t,2⟩ = .P := q 3 (by decide) 2 auxiliary 2 (by decide) role
    have feedPins (t : Nat) (bound : t ≤ 2) : input ⟨t,2⟩ = .P := by
      cases t with
      | zero =>
        change (if raw ⟨0,2⟩ != .empty then Role.P else .empty) = .P
        simp [lower 0 (by decide)]
      | succ t =>
        have needle := lower t (by omega)
        exact (pin_input_noncrystal y ⟨t,2⟩ (by change t < 4; omega) (fun eq => Role.noConfusion (needle.symm.trans eq))).trans needle
    have fixed := ground_pins_fixed input 5 2 2 (by decide) feedPins
    have value := (pin_reads_fixed y (p := ⟨2,2⟩) (by decide) fixed).trans (feedPins 2 (by decide))
    obtain ⟨_, _, reads, _⟩ := append.1 2
    have actual : pin spatial y 2 2 = .P := value
    rw [reads] at actual
    split at actual <;> contradiction

private theorem normal_has_no_bond (raw : Raw n Role) (p b : Site n) (normal : raw p = .N)
    (isolated : ∀ q, ringAdjacent p.q q = true → raw ⟨p.z,q⟩ = .empty ∨ raw ⟨p.z,q⟩ = .P) :
    connected raw p b = false := by
  cases bond : connected raw p b
  · rfl
  · simp [connected, normal, Bool.and_eq_true] at bond
    obtain ⟨⟨⟨notEmpty, notPin⟩, row⟩, near⟩ := bond
    have same : b = ⟨p.z,b.q⟩ := by cases b; cases row; rfl
    rcases isolated b.q near with empty | pin
    · exact False.elim (notEmpty (same.symm ▸ empty))
    · exact False.elim (notPin (same.symm ▸ pin))

private theorem append_keeps_isolated_normal {D T : Skeleton c} (append : AppendableDelta D T)
    (p : Site c.n) (inside : p.z < c.H) (high : p.z ≠ 0)
    (normal : Grid.raw .empty T p = .N) (floor : Grid.raw .empty T {p with z := p.z-1} = .empty)
    (alone : ∀ q, ringAdjacent p.q q = true → Grid.raw .empty T ⟨p.z,q⟩ ≠ .N) : Grid.raw .empty D p = .N := by
  by_cases live : Grid.raw .empty D p ≠ .empty
  · exact (columnPrefix_keeps append.1 p live).symm.trans normal
  have vacant : Grid.raw .empty D p = .empty := Classical.byContradiction live
  let raw := deltaRaw D T
  have old : raw p = .N := by simp [raw, deltaRaw, vacant, normal]
  have present : p ∈ occupied raw c.H := (occupied_iff _ _ _).mpr ⟨inside, by simp [old]⟩
  obtain ⟨g, hg, hp⟩ := adhesionGroups_cover raw c.H present
  obtain ⟨b, hb, support⟩ := append.2.2 g hg
  have path := adhesionGroups_connectedIn raw c.H hg hp hb
  have bondless (v : Site c.n) : connected raw p v = false := normal_has_no_bond raw p v old (fun q near => by
    cases cell : raw ⟨p.z,q⟩ with
    | empty => exact Or.inl rfl
    | P => exact Or.inr rfl
    | C => exact False.elim (append.2.1 _ cell)
    | N =>
      change (if Grid.raw .empty D ⟨p.z,q⟩ = .empty then Grid.raw .empty T ⟨p.z,q⟩ else .empty) = .N at cell
      split at cell
      · exact False.elim (alone q near cell)
      · contradiction)
  cases path with
  | seed _ same =>
    have eq : p = b := of_decide_eq_true same
    subst b
    exact False.elim (support.elim high (fun ne => ne floor))
  | step _ h _ => simp [bondless] at h

private theorem support_blocked (x : Skeleton c) (controls : K x) (blocked : Site c.n → Prop)
    (step : ∀ a b, a ∈ occupied (Grid.raw .empty x) c.H → b ∈ occupied (Grid.raw .empty x) c.H →
      blocked a → supportWalk (Grid.raw .empty x) a b = true → blocked b)
    (noSeed : ∀ p, blocked p → supportSeed (Grid.raw .empty x) true p = false)
    (p : Site c.n) (live : p ∈ occupied (Grid.raw .empty x) c.H) (bad : blocked p) : False := by
  have path := controllable_walk_in x controls (Grid.raw .empty x) c.H (fun _ h => ⟨h,rfl⟩) live
  clear live
  induction path with
  | seed _ hit => simp [noSeed _ bad] at hit
  | step ha bond rest ih => exact ih (step _ _ ha (reaches_domain rest) bad bond)

private theorem isolated_ordinary_cannot_K (x : Skeleton c) (p : Site c.n)
    (inside : p.z < c.H) (high : p.z ≠ 0) (normal : Grid.raw .empty x p = .N)
    (floor : Grid.raw .empty x {p with z := p.z - 1} = .empty)
    (alone : ∀ q, ringAdjacent p.q q = true → Grid.raw .empty x ⟨p.z,q⟩ = .empty ∨ Grid.raw .empty x ⟨p.z,q⟩ = .P) : ¬ K x := by
  intro controls
  let raw := Grid.raw Role.empty x
  apply support_blocked x controls (· = p) _ _ p ((occupied_iff _ _ _).mpr ⟨inside, by simp [normal]⟩) rfl
  · intro a b _ dest eq edge
    subst a
    have no := normal_has_no_bond raw p b normal alone
    change (connected raw p b || lowerStep p b) = true at edge
    simp only [no, Bool.false_or] at edge
    have down := Bool.and_eq_true_iff.mp edge
    have same : b = {p with z := p.z - 1} := by
      unfold lowerStep at down
      cases p with
      | mk pz pq =>
        cases b with
        | mk bz bq =>
          have col : pq = bq := beq_iff_eq.mp down.1
          have lev : pz = bz + 1 := beq_iff_eq.mp down.2
          exact (Site.mk.injEq _ _ _ _).mpr ⟨show bz = pz - 1 from by omega, col.symm⟩
    exact False.elim (((occupied_iff _ _ _).mp dest).2 (same.symm ▸ floor))
  · rintro a rfl
    simp [supportSeed, high, normal]

private theorem above_empty_row_cannot_K (x : Skeleton Five)
    (gap : ∀ q, Grid.raw .empty x ⟨2,q⟩ = .empty)
    (needles : ∀ q, Grid.raw .empty x ⟨3,q⟩ ≠ .P) (q : Fin 4)
    (material : Grid.raw .empty x ⟨3,q⟩ ≠ .empty) : ¬ K x := by
  intro k
  let raw := Grid.raw Role.empty x
  apply support_blocked x k (fun p => 3 ≤ p.z ∧ raw p ≠ .P) _ _ ⟨3,q⟩
    ((occupied_iff _ _ _).mpr ⟨by change 3 < 5; decide, material⟩) ⟨Nat.le_refl 3, needles q⟩
  · intro a b ha hb ⟨low, _⟩ edge
    obtain ⟨haBound, _⟩ := (occupied_iff _ _ _).mp ha
    obtain ⟨_, live⟩ := (occupied_iff _ _ _).mp hb
    have notTwo : b.z ≠ 2 := by
      intro eq
      have site : b = ⟨2,b.q⟩ := by cases b; cases eq; rfl
      exact live (site.symm ▸ gap b.q)
    change a.z < 5 at haBound
    change (connected raw a b || lowerStep a b) = true at edge
    rcases Bool.or_eq_true_iff.mp edge with bond | down
    · simp only [connected, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at bond
      rcases bond with ⟨⟨⟨_, crystal⟩, _⟩, levels⟩ | ⟨⟨⟨⟨⟨_, _⟩, _⟩, noPin⟩, same⟩, _⟩
      · exact ⟨by rcases levels with up | down <;> omega, fun pin => Role.noConfusion (pin.symm.trans crystal)⟩
      · exact ⟨by omega, noPin⟩
    · have same := beq_iff_eq.mp (Bool.and_eq_true_iff.mp down).2
      have row : b.z = 3 := by omega
      have site : b = ⟨3,b.q⟩ := by cases b; cases row; rfl
      exact ⟨by omega, site.symm ▸ needles b.q⟩
  · intro p ⟨height, pin⟩
    change ((p.z == 0) || (true && raw p == .P)) = false
    simp [show p.z ≠ 0 by omega, pin]

private theorem prefix_raw_or_empty {D T : Skeleton c} (pref : ColumnPrefix D T) (p : Site c.n) :
    Grid.raw .empty D p = Grid.raw .empty T p ∨ Grid.raw .empty D p = .empty := by
  by_cases live : Grid.raw .empty D p = .empty
  · exact Or.inr live
  · exact Or.inl (columnPrefix_keeps pref p live).symm

private theorem no_witness_split (y : Skeleton Five) (good : A y) (append : AppendableDelta (pin spatial y) witness5l) :
    ¬ ∃ start ∈ [0,1], ∃ cut, ZeroPinSplitFeasible y start cut := by
  rintro ⟨start, valid, cut, _, _, pref, extra, left, right⟩
  let d := prefixGrid y cut
  let raw := Grid.raw Role.empty y
  let source := Grid.raw Role.empty d
  obtain ⟨n0, low0, n3, low3⟩ := pin_witness_source_caps y good append
  obtain ⟨c1, noN2, cap2⟩ := pin_witness_other_columns y good append
  have below0 : source ⟨1,0⟩ = .empty := (prefix_raw_or_empty pref ⟨1,0⟩).elim
    (fun same => same.trans (low0 1 (by decide))) id
  have below3 (z : Nat) (low : z < 3) : source ⟨z,3⟩ = .empty := (prefix_raw_or_empty pref ⟨z,3⟩).elim
    (fun same => same.trans (low3 z low)) id
  have keep0 : source ⟨2,0⟩ = .N := append_keeps_isolated_normal extra ⟨2,0⟩ (by decide) (by decide) n0 (low0 1 (by decide)) (by
    intro q near
    have casesQ : ∀ q : Fin 4, ringAdjacent 0 q = true → q = 1 ∨ q = 3 := by decide +kernel
    rcases casesQ q near with rfl | rfl
    · rw [c1]; decide
    · rw [low3 2 (by decide)]; decide)
  have keep3 : source ⟨3,3⟩ = .N := append_keeps_isolated_normal extra ⟨3,3⟩ (by decide) (by decide) n3 (low3 2 (by decide)) (by
    intro q near
    have casesQ : ∀ q : Fin 4, ringAdjacent 3 q = true → q = 0 ∨ q = 2 := by decide +kernel
    rcases casesQ q near with rfl | rfl
    · have high : Grid.raw .empty (pin spatial y) (⟨4,0⟩ : Site 4) = .C := prefix_agrees_at append.1 0 4 4 (by decide) rfl
      have c0 : raw ⟨3,0⟩ = .C := (pin_crystal_origin y ⟨4,0⟩ (by decide) high).2
      change raw ⟨3,0⟩ ≠ .N
      rw [c0]; decide
    · exact noN2)
  have both : start = 0 ∨ start = 1 := by simpa using valid
  rcases both with rfl | rfl
  · let half := halfMask d .back
    have k : K half := by
      apply four_confined_stable_K half .back _ (fun z q off => by simp [half, halfMask, off])
      have zero : rotate d 0 = d := by
        have cols : ∀ q : Fin 4, unturnCol (c := Five) q 0 = q := by decide +kernel
        funext z q
        exact congrArg (d z) (cols q)
      change Stable (halfMask (rotate d 0) .back) at right
      rwa [zero] at right
    let h := Grid.raw Role.empty half
    have at3 (z : Nat) (inside : z < 5) : h ⟨z,3⟩ = source ⟨z,3⟩ := by
      simp only [h, source, Grid.raw, dite_eq_left (show z < Five.H from inside), half, halfMask,
        show Side.back.keeps (3 : Fin 4) = true by decide, ite_true]
    have at2 (z : Nat) (inside : z < 5) : h ⟨z,2⟩ = source ⟨z,2⟩ := by
      simp only [h, source, Grid.raw, dite_eq_left (show z < Five.H from inside), half, halfMask,
        show Side.back.keeps (2 : Fin 4) = true by decide, ite_true]
    have off (z : Nat) (inside : z < 5) (q : Fin 4) (no : Side.back.keeps q = false) : h ⟨z,q⟩ = .empty := by
      simp [h, Grid.raw, show z < Five.H from inside, half, halfMask, no]
    have side2 : source ⟨3,2⟩ ≠ .N := fun eq => (prefix_raw_or_empty pref ⟨3,2⟩).elim
      (fun same => noN2 (same.symm.trans eq)) (fun vacant => Role.noConfusion (vacant.symm.trans eq))
    by_cases crystal : source ⟨3,2⟩ = .C
    · have old := (columnPrefix_keeps pref ⟨3,2⟩ (by change source ⟨3,2⟩ ≠ .empty; simp [crystal])).trans crystal
      have gap2 : source ⟨2,2⟩ = .empty := (prefix_raw_or_empty pref ⟨2,2⟩).elim (fun same => same.trans (cap2 old)) id
      apply above_empty_row_cannot_K half _ _ 3 _ k
      · intro q
        have cols : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide +kernel
        rcases cols q with rfl | rfl | rfl | rfl
        · exact off 2 (by decide) 0 (by decide)
        · exact off 2 (by decide) 1 (by decide)
        · exact (at2 2 (by decide)).trans gap2
        · exact (at3 2 (by decide)).trans (below3 2 (by decide))
      · intro q
        have cols : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide +kernel
        rcases cols q with rfl | rfl | rfl | rfl
        · change h ⟨3,0⟩ ≠ .P; rw [off 3 (by decide) 0 (by decide)]; decide
        · change h ⟨3,1⟩ ≠ .P; rw [off 3 (by decide) 1 (by decide)]; decide
        · change h ⟨3,2⟩ ≠ .P; rw [at2 3 (by decide), crystal]; decide
        · change h ⟨3,3⟩ ≠ .P; rw [at3 3 (by decide), keep3]; decide
      · change h ⟨3,3⟩ ≠ .empty; rw [at3 3 (by decide), keep3]; decide
    · apply isolated_ordinary_cannot_K half ⟨3,3⟩ (by decide) (by decide) ((at3 3 (by decide)).trans keep3)
        ((at3 2 (by decide)).trans (below3 2 (by decide))) _ k
      intro q near
      have neighbors : ∀ q : Fin 4, ringAdjacent 3 q = true → q = 0 ∨ q = 2 := by decide +kernel
      rcases neighbors q near with rfl | rfl
      · exact Or.inl (off 3 (by decide) 0 (by decide))
      · change h ⟨3,2⟩ = .empty ∨ h ⟨3,2⟩ = .P
        rw [at2 3 (by decide)]
        cases row : source ⟨3,2⟩
        · exact Or.inl rfl
        · exact False.elim (side2 row)
        · exact False.elim (crystal row)
        · exact Or.inr rfl
  · let half := halfMask (rotate d 1) .front
    have k : K half := four_confined_stable_K half .front left (fun z q off => by simp [half, halfMask, off])
    let h := Grid.raw Role.empty half
    have normal : h ⟨2,1⟩ = .N := keep0
    have below : h ⟨1,1⟩ = .empty := below0
    apply isolated_ordinary_cannot_K half ⟨2,1⟩ (by decide) (by decide) normal below _ k
    intro q near
    have neighbors : ∀ q : Fin 4, ringAdjacent 1 q = true → q = 0 ∨ q = 2 := by decide +kernel
    rcases neighbors q near with rfl | rfl
    · exact Or.inl (below3 2 (by decide))
    · exact Or.inl rfl

theorem witness5l_no_one_pin : ¬ ∃ r, RootFamily r ∧ SpatialMake r ∧ TailForm r witness5l 1 := by
  rintro ⟨r, root, maker, tail⟩
  cases tail with
  | @step y k z before after =>
    have made := tailForm_preserves_spatialMake rfl maker before
    have pinMade : SpatialMake (pin spatial y) := .unary .pin made
      (pin_nonempty_of_K y (four_closure_K rfl y made) (made_nonempty made))
    have append := (stackAppend_iff_appendable _ _ (four_closure_K rfl _ pinMade)).mp after
    have good := spatialMake_implies_A y made
    have high : Grid.raw .empty (pin spatial y) (⟨4,0⟩ : Site 4) = .C := prefix_agrees_at append.1 0 4 4 (by decide) rfl
    have existsC : ∃ z q, y z q = .C := ⟨3, 0, (pin_crystal_origin y ⟨4,0⟩ (by decide) high).2⟩
    exact no_witness_split y good append ((zeroPin_iff_splitFeasible_le5 y (by decide) good existsC).mp ⟨r, root, maker, before⟩)

end TMAM
