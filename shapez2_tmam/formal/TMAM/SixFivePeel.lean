import TMAM.SixFiveCorners
import TMAM.SixFourStripPeel

namespace TMAM

/-- Rule A on a five-layer column written from bottom to top. -/
def admissibleCol65 (col : List Role) : Bool := col.length == 5 && admissible col

private def words65 : Nat → List (List Role)
  | 0 => [[]]
  | n + 1 => [.empty, .N, .C, .P].flatMap fun r => (words65 n).map (r :: ·)

def admissibleColumns65 : List (List Role) := (words65 5).filter admissibleCol65

theorem admissibleColumns65_count_eq_476 : admissibleColumns65.length = 476 := by decide +kernel

theorem admissibleCol65_iff (col : List Role) :
    admissibleCol65 col = true ↔ col.length = 5 ∧ admissible col = true := by
  simp [admissibleCol65, Bool.and_eq_true, beq_iff_eq]

private theorem mem_words65 (col : List Role) : col ∈ words65 col.length := by
  induction col with
  | nil => simp [words65]
  | cons r col ih =>
    apply List.mem_flatMap.mpr
    refine ⟨r, ?_, List.mem_map.mpr ⟨col, ih, rfl⟩⟩
    cases r <;> simp

theorem mem_admissibleColumns65 (col : List Role) :
    col ∈ admissibleColumns65 ↔ admissibleCol65 col = true := by
  constructor
  · exact fun h => (List.mem_filter.mp h).2
  · intro h
    have len := ((admissibleCol65_iff col).mp h).1
    exact List.mem_filter.mpr ⟨len ▸ mem_words65 col, h⟩

theorem admissibleCol65_iff_A (x : Skeleton sixFive) :
    (∀ q : Fin 6, admissibleCol65 ((List.finRange 5).map (fun z => x z q)) = true) ↔ A x := by
  simp only [admissibleCol65_iff, List.length_map, List.length_finRange, true_and, A]

private def material65 (r : Role) : Bool := r != .empty && r != .P

private theorem material65_iff (r : Role) : material65 r = true ↔ r ≠ .empty ∧ r ≠ .P := by
  simp [material65, Bool.and_eq_true, bne_iff_ne]

private theorem material65_of_crystal {r : Role} (h : r = .C) : material65 r = true := h ▸ rfl

private def rawCol65 (x : Skeleton sixFive) (q : Fin 6) (z : Nat) : Role :=
  Grid.raw .empty x ⟨z,q⟩

/-- At a gap, a normal cell can use only its own row. A crystal can use any row in
    the contiguous run of crystals starting there. -/
private def holds65 (mid side : Nat → Role) : Bool :=
  (List.range 5).all fun z =>
    if 0 < z && mid (z - 1) == .empty && material65 (mid z) then
      (List.range 5).any fun w => material65 (side w) &&
        (w == z || (z < w && (List.range 5).all fun i =>
          if z ≤ i && i ≤ w then mid i == .C else true))
    else true

/-- Remove column zero first. Column two must catch every unsupported run in column one. -/
def peelsLeft65 (x : Skeleton sixFive) : Bool := holds65 (rawCol65 x 1) (rawCol65 x 2)

/-- Remove column two first. Column zero must catch every unsupported run in column one. -/
def peelsRight65 (x : Skeleton sixFive) : Bool := holds65 (rawCol65 x 1) (rawCol65 x 0)

def peels65 (x : Skeleton sixFive) : Bool := peelsLeft65 x || peelsRight65 x

theorem peelsRight65_eq_peelsLeft65_mirror (x : Skeleton sixFive) :
    peelsRight65 x = peelsLeft65 (mirror65 x) := rfl

private theorem leftSkeletons65_all_peel : leftSkeletons65.all peelsLeft65 = true := by decide +kernel

theorem nonKSkeletonHalf65_peels {x : Skeleton sixFive} : NonKSkeletonHalf65 x → peels65 x = true := by
  rintro (left | right)
  · exact Bool.or_eq_true_iff.mpr (Or.inl
      (List.all_eq_true.mp leftSkeletons65_all_peel _ ((mem_leftSkeletons65 x).mpr left)))
  · exact Bool.or_eq_true_iff.mpr (Or.inr (peelsRight65_eq_peelsLeft65_mirror x ▸
      List.all_eq_true.mp leftSkeletons65_all_peel _ ((mem_leftSkeletons65 _).mpr right)))

private def NeighborSupport65 (mid side : Nat → Role) : Prop :=
  ∀ z < 5, 0 < z → mid (z - 1) = .empty → material65 (mid z) = true →
    ∃ w < 5, material65 (side w) = true ∧
      (w = z ∨ (z < w ∧ ∀ i, z ≤ i → i ≤ w → mid i = .C))

private theorem holds65_iff (mid side : Nat → Role) :
    holds65 mid side = true ↔ NeighborSupport65 mid side := by
  constructor
  · intro holds z fit pos gap solid
    have h := List.all_eq_true.mp holds z (List.mem_range.mpr fit)
    simp only [pos, gap, solid, decide_true, beq_self_eq_true, Bool.and_self, ite_true] at h
    obtain ⟨w, hw, both⟩ := List.any_eq_true.mp h
    obtain ⟨mat, reach⟩ := Bool.and_eq_true_iff.mp both
    refine ⟨w, List.mem_range.mp hw, mat, ?_⟩
    rcases Bool.or_eq_true_iff.mp reach with same | run
    · exact Or.inl (beq_iff_eq.mp same)
    · obtain ⟨less, all⟩ := Bool.and_eq_true_iff.mp run
      refine Or.inr ⟨of_decide_eq_true less, ?_⟩
      intro i low high
      have hi := List.all_eq_true.mp all i (List.mem_range.mpr (show i < 5 by
        have := List.mem_range.mp hw; omega))
      simpa [low, high, beq_iff_eq] using hi
  · intro support
    apply List.all_eq_true.mpr
    intro z hz
    split
    · rename_i check
      have facts : (0 < z ∧ mid (z - 1) = .empty) ∧ material65 (mid z) = true := by
        simpa only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using check
      obtain ⟨w, hw, mat, hit⟩ := support z (List.mem_range.mp hz) facts.1.1 facts.1.2 facts.2
      apply List.any_eq_true.mpr
      refine ⟨w, List.mem_range.mpr hw, Bool.and_eq_true_iff.mpr ⟨mat, ?_⟩⟩
      apply Bool.or_eq_true_iff.mpr
      rcases hit with rfl | ⟨above, run⟩
      · exact Or.inl (beq_self_eq_true _)
      · refine Or.inr (Bool.and_eq_true_iff.mpr ⟨by simp [above], List.all_eq_true.mpr ?_⟩)
        intro i _
        by_cases low : z ≤ i <;> by_cases high : i ≤ w <;> simp [low, high, run i]
    · rfl

private def three65 (a b c : Fin 5 → Role) : Skeleton sixFive := fun z q =>
  if q = 0 then a z else if q = 1 then b z else if q = 2 then c z else .empty

private def pillar65 (_ : Fin 5) : Role := .N

private theorem peelColumns65 : ∀ q : Fin 6, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by decide

private theorem peelRows65 : ∀ z : Fin 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide

private theorem three65_rules (a b c : Fin 5 → Role)
    (ha : admissible ((List.finRange 5).map a) = true)
    (hb : admissible ((List.finRange 5).map b) = true)
    (hc : admissible ((List.finRange 5).map c) = true) : A (three65 a b c) := by
  intro q
  rcases peelColumns65 q with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc
  all_goals exact (show admissible ((List.finRange 5).map (fun _ => .empty)) = true by decide +kernel)

/-- The ordinary pillar grounds the far column. Gap runs in the near column can
    climb to a contact there, while supported cells can descend immediately. -/
private theorem scaffold65_grounded (a b : Fin 5 → Role)
    (rules : A (three65 a b pillar65))
    (support : NeighborSupport65 (rawCol65 (three65 a b pillar65) 0)
      (rawCol65 (three65 a b pillar65) 1)) : G (three65 a b pillar65) := by
  let x := three65 a b pillar65
  let raw := Grid.raw .empty x
  let Walk (z : Nat) (q : Fin 6) := Reaches (occupied raw 5) (supportWalk raw) (·.z == 0) ⟨z,q⟩
  have live (z : Nat) (q : Fin 6) (fit : z < 5) (mat : material65 (raw ⟨z,q⟩) = true) :
      (⟨z,q⟩ : Site 6) ∈ occupied raw 5 := (occupied_iff _ _ _).mpr ⟨fit, ((material65_iff _).mp mat).1⟩
  have down (z : Nat) (q : Fin 6) : supportWalk raw ⟨z+1,q⟩ ⟨z,q⟩ = true := by
    simp [supportWalk, lowerStep]
  have across (z : Nat) (q v : Fin 6) (hq : material65 (raw ⟨z,q⟩) = true)
      (hv : material65 (raw ⟨z,v⟩) = true) (near : ringAdjacent q v = true) :
      supportWalk raw ⟨z,q⟩ ⟨z,v⟩ = true := by
    obtain ⟨qe, qp⟩ := (material65_iff _).mp hq
    obtain ⟨ve, vp⟩ := (material65_iff _).mp hv
    simp [supportWalk, connected, qe, qp, ve, vp, near]
  have wallMat (z : Nat) (fit : z < 5) : material65 (raw ⟨z,2⟩) = true := by
    change material65 (if h : z < 5 then x ⟨z,h⟩ 2 else .empty) = true
    rw [dite_eq_left fit]
    rfl
  have wall (z : Nat) (fit : z < 5) : Walk z 2 := by
    induction z with
    | zero => exact .seed (live _ _ fit (wallMat _ fit)) rfl
    | succ z ih => exact .step (live _ _ fit (wallMat _ fit)) (down z 2) (ih (by omega))
  have far (z : Nat) (fit : z < 5) (mat : material65 (raw ⟨z,1⟩) = true) : Walk z 1 :=
    .step (live _ _ fit mat) (across z 1 2 mat (wallMat _ fit) (by decide)) (wall z fit)
  have climb (w : Nat) (fit : w < 5) (target : Walk w 0) (z : Nat) (le : z ≤ w)
      (run : ∀ i, z ≤ i → i ≤ w → raw ⟨i,0⟩ = .C) : Walk z 0 := by
    generalize distance : w - z = d
    induction d generalizing z with
    | zero =>
      have same : z = w := by omega
      exact same.symm ▸ target
    | succ d ih =>
      have head := run z (by omega) le
      have next := run (z+1) (by omega) (by omega)
      have edge : supportWalk raw ⟨z,0⟩ ⟨z+1,0⟩ = true := by simp [supportWalk, connected, head, next]
      exact .step (live _ _ (by omega) (material65_of_crystal head)) edge
        (ih (z+1) (by omega) (fun i lo hi => run i (by omega) hi) (by omega))
  have pins := (supportedPins_iff raw 5).mp ((admissible_iff_column_rules x).mp rules).1
  apply grounded_of_walks x
  rintro ⟨z,q⟩ present
  change Walk z q
  induction z using Nat.strongRecOn generalizing q with
  | ind z ih =>
    obtain ⟨fit, nonempty⟩ := (occupied_iff raw 5 _).mp present
    cases z with
    | zero => exact .seed present rfl
    | succ z =>
      change z + 1 < 5 at fit
      by_cases under : raw ⟨z,q⟩ = .empty
      · have notPin : raw ⟨z+1,q⟩ ≠ .P := fun p => pins z (by omega) q p fit under
        have mat := (material65_iff _).mpr ⟨nonempty, notPin⟩
        rcases peelColumns65 q with rfl | rfl | rfl | rfl | rfl | rfl
        · obtain ⟨w, hw, other, hit⟩ := support (z+1) fit (by omega) under mat
          rcases hit with rfl | ⟨higher, run⟩
          · exact .step present (across _ 0 1 mat other (by decide)) (far _ fit other)
          · have contact := material65_of_crystal (run w (by omega) (by omega))
            exact climb w hw (.step (live _ _ hw contact) (across _ 0 1 contact other (by decide))
              (far _ hw other)) (z+1) (by omega) run
        · exact far _ fit mat
        · exact wall _ fit
        all_goals exact (nonempty (dite_eq_left fit)).elim
      · exact .step present (down z q) (ih z (by omega) q
          ((occupied_iff raw 5 _).mpr ⟨by change z < 5; omega, under⟩))

/-- A gap run without a side contact forms its own group, with neither a ground
    contact nor a lower cell outside that group. -/
private theorem scaffold65_neighbor_support (a b : Fin 5 → Role) (fixed : Stable (three65 a b pillar65)) :
    NeighborSupport65 (rawCol65 (three65 a b pillar65) 0) (rawCol65 (three65 a b pillar65) 1) := by
  let x := three65 a b pillar65
  let raw := Grid.raw .empty x
  let groups := adhesionGroups raw 5
  intro z fit pos gap mat
  apply Classical.byContradiction
  intro noContact
  let Run (w : Nat) := w = z ∨ (z < w ∧ ∀ i, z ≤ i → i ≤ w → raw ⟨i,0⟩ = .C)
  have start : (⟨z,0⟩ : Site 6) ∈ occupied raw 5 :=
    (occupied_iff _ _ _).mpr ⟨fit, ((material65_iff _).mp mat).1⟩
  obtain ⟨g, hg, root⟩ := adhesionGroups_cover raw 5 start
  have bound {w : Nat} (run : Run w) : z ≤ w := by
    rcases run with same | ⟨above,_⟩ <;> omega
  have follows {p : Site 6} (path : ConnectedIn (occupied raw 5) (connected raw) p ⟨z,0⟩) :
      p.q = 0 ∧ Run p.z := by
    induction path with
    | @seed p _ same =>
      have eq : p = ⟨z,0⟩ := of_decide_eq_true same
      subst p
      exact ⟨rfl, Or.inl rfl⟩
    | @step p r live edge _ ih =>
      obtain ⟨w,q⟩ := p
      obtain ⟨v,s⟩ := r
      change s = 0 ∧ Run v at ih
      obtain ⟨rfl, run⟩ := ih
      change q = 0 ∧ Run w
      have oriented := connected_symmetric raw ⟨w,q⟩ ⟨v,0⟩ ▸ edge
      change connected raw ⟨v,0⟩ ⟨w,q⟩ = true at oriented
      simp only [connected, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at oriented
      rcases oriented with ⟨⟨⟨cv,cw⟩,same⟩,relation⟩ | ⟨⟨⟨⟨⟨_,nonempty⟩,_⟩,notPin⟩,row⟩,near⟩
      · change (0 : Fin 6) = q at same
        subst q
        change v + 1 = w ∨ w + 1 = v at relation
        change raw ⟨v,0⟩ = .C at cv
        change raw ⟨w,0⟩ = .C at cw
        refine ⟨rfl, ?_⟩
        have low := bound run
        have wz : z ≤ w := by
          apply Classical.byContradiction
          intro h
          have eq : w = z - 1 := by omega
          exact Role.noConfusion (cw.symm.trans (eq.symm ▸ gap))
        by_cases bottom : w = z
        · exact Or.inl bottom
        refine Or.inr ⟨by omega, ?_⟩
        intro i lo hi
        by_cases tail : i = w
        · exact tail.symm ▸ cw
        have iv : i ≤ v := by omega
        rcases run with eq | ⟨_,crystals⟩
        · have same : i = v := by omega
          exact same.symm ▸ cv
        · exact crystals i lo iv
      · have neighbors : ∀ q : Fin 6, ringAdjacent 0 q = true → q = 1 ∨ q = 5 := by decide +kernel
        have hw : w < 5 := ((occupied_iff raw 5 _).mp live).1
        change v = w at row
        subst v
        rcases neighbors q near with rfl | rfl
        · exact (noContact ⟨w, hw, (material65_iff _).mpr ⟨nonempty,notPin⟩, run⟩).elim
        · exact (nonempty (dite_eq_left hw)).elim
  have confined {p : Site 6} (member : p ∈ g) : p.q = 0 ∧ Run p.z :=
    follows (adhesionGroups_connectedIn raw 5 hg member root)
  have gFixed := stationaryGroups_of_stable x fixed g hg
  rcases stationaryGroups_supported groups gFixed with ground | ⟨h, hh, different, stops⟩
  · obtain ⟨p, hp, atGround⟩ := List.any_eq_true.mp ground
    have low := bound (confined hp).2
    have zero : p.z = 0 := beq_iff_eq.mp atGround
    omega
  · obtain ⟨p,hp,below⟩ := List.any_eq_true.mp stops
    obtain ⟨t,ht,contact⟩ := List.any_eq_true.mp below
    obtain ⟨hq,hz⟩ := Bool.and_eq_true_iff.mp contact
    have col := beq_iff_eq.mp hq
    have row := beq_iff_eq.mp hz
    obtain ⟨p0,run⟩ := confined hp
    have t0 : t.q = 0 := col.symm.trans p0
    have hMember := stationaryGroups_subset groups hh
    have tLive := adhesionGroups_occupied raw 5 hMember ht
    obtain ⟨w,q⟩ := p
    obtain ⟨u,s⟩ := t
    change q = 0 at p0
    change s = 0 at t0
    change w = u + 1 at row
    subst q s w
    change Run (u+1) at run
    rcases run with bottom | ⟨higher,crystals⟩
    · have eq : u = z - 1 := by change u + 1 = z at bottom; omega
      exact ((occupied_iff raw 5 _).mp tLive).2 (eq.symm ▸ gap)
    · have lower := crystals u (by change z < u+1 at higher; omega) (by omega)
      have upper := crystals (u+1) (by change z < u+1 at higher; omega) (by omega)
      have bond : connected raw ⟨u,0⟩ ⟨u+1,0⟩ = true := by simp [connected,lower,upper]
      have inG := adhesionGroups_closed raw 5 hg hp (.step tLive bond
        (.seed (adhesionGroups_occupied raw 5 hg hp) (by simp)))
      exact different (adhesionGroups_eq_of_shared raw 5 hg hMember inG ht)

/-- After removing the left column, shift the retained pair left and add a full ordinary pillar. -/
def peelLeftScaffold65 (x : Skeleton sixFive) : Skeleton sixFive :=
  three65 (fun z => x z 1) (fun z => x z 2) pillar65

theorem peelsLeft65_iff_stable_scaffold (x : Skeleton sixFive) (rules : A x) :
    peelsLeft65 x = true ↔ Stable (peelLeftScaffold65 x) := by
  have support : peelsLeft65 x = true ↔ NeighborSupport65 (rawCol65 (peelLeftScaffold65 x) 0)
      (rawCol65 (peelLeftScaffold65 x) 1) := holds65_iff _ _
  rw [support]
  constructor
  · intro held
    have wallRules : admissible ((List.finRange 5).map pillar65) = true := by decide +kernel
    exact grounded_stable _ (scaffold65_grounded _ _ (three65_rules _ _ _ (rules 1) (rules 2) wallRules) held)
  · exact scaffold65_neighbor_support _ _

private theorem rotatePeel65_made {x : Skeleton sixFive} (made : SpatialMake x) (k : Nat) :
    SpatialMake (rotate x k) := by
  apply MakeWith.unary (.rotate k) made
  obtain ⟨z,q,live⟩ := made_nonempty made
  refine ⟨z,turnCol q k,?_⟩
  change x z (unturnCol (turnCol q k) k) ≠ .empty
  rwa [unturn_turn]

private theorem reassemblePeel65 (a b c d helper : Fin 5 → Role)
    (cornerFixed : Stable (corner65 a helper)) (cornerMade : SpatialMake (corner65 a helper))
    (nextFixed : Stable (three65 b c d)) (nextMade : SpatialMake (three65 b c d))
    (helperFree : ∀ z, helper z ≠ .C) (dFree : ∀ z, d z ≠ .C)
    (fixed : Stable (three65 a b c)) (live : NonemptyGrid spatial (three65 a b c)) :
    SpatialMake (three65 a b c) := by
  apply strip_make_peel_step (three65 a b c) (corner65 a helper) (rotate (three65 b c d) 1) 4 0
    cornerMade (rotatePeel65_made nextMade 1) cornerFixed (stable_rotate65 _ 1 nextFixed) _ _ _ _ _ _ fixed live
  · intro z q h
    rcases peelColumns65 q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | contradiction | rfl
  · intro z q h
    rcases peelColumns65 q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | contradiction | rfl
  · intro z q h
    rcases peelColumns65 q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | contradiction | rfl
  · intro z q h
    rcases peelColumns65 q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | contradiction | rfl
  · intro z q h
    rcases peelColumns65 q with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | exact (helperFree z h).elim | exact Role.noConfusion h
  · intro z q h
    rcases peelColumns65 q with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | exact (dFree z h).elim | exact Role.noConfusion h

/-- Every admissible column has a stable, manufacturable corner with a crystal-free helper. -/
def HasCornerDonors65 : Prop :=
  ∀ col ∈ admissibleColumns65, ∃ helper, (∀ z, helper z ≠ .C) ∧
    Stable (corner65 (fun z => col[z.val]?.getD .empty) helper) ∧
    SpatialMake (corner65 (fun z => col[z.val]?.getD .empty) helper)

private theorem cornerDonor65 (donors : HasCornerDonors65) (col : Fin 5 → Role)
    (rules : admissible ((List.finRange 5).map col) = true) :
    ∃ helper, (∀ z, helper z ≠ .C) ∧ Stable (corner65 col helper) ∧ SpatialMake (corner65 col helper) := by
  let word := (List.finRange 5).map col
  have member : word ∈ admissibleColumns65 := (mem_admissibleColumns65 _).mpr
    ((admissibleCol65_iff _).mpr ⟨by simp [word], rules⟩)
  have read : (fun (z : Fin 5) => word[z.val]?.getD .empty) = col := by
    funext z
    change (((List.finRange 5).map col)[z.val]?).getD .empty = col z
    rw [show List.finRange 5 = [0,1,2,3,4] by decide]
    rcases peelRows65 z with rfl | rfl | rfl | rfl | rfl <;> rfl
  simpa only [read] using donors word member

/-- Rebuild the right and middle columns against an ordinary pillar, then restore the left column. -/
theorem sixFive_peelsLeft_spatialMake_of_corners (x : Skeleton sixFive) (half : Half65 x)
    (rules : A x) (fixed : Stable x) (peels : peelsLeft65 x = true) (donors : HasCornerDonors65) :
    SpatialMake x := by
  let a := fun z : Fin 5 => x z 0
  let b := fun z : Fin 5 => x z 1
  let c := fun z : Fin 5 => x z 2
  let base := three65 pillar65 pillar65 pillar65
  let first := three65 c pillar65 pillar65
  let second := three65 b c pillar65
  have wallRules : admissible ((List.finRange 5).map pillar65) = true := by decide +kernel
  have baseFixed : Stable base := grounded_stable _ (solid_columns_grounded base (by
    intro z q _ live
    rcases peelColumns65 q with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact Role.noConfusion | exact (live rfl).elim))
  have baseMade : SpatialMake base := (crystal_free_spatialMake_iff base (by decide +kernel)).mpr
    ⟨baseFixed, ⟨0,0,Role.noConfusion⟩⟩
  have firstFixed : Stable first := grounded_stable _ (scaffold65_grounded c pillar65
    (three65_rules _ _ _ (rules 2) wallRules wallRules) (by
      intro z fit _ _ _
      refine ⟨z, fit, ?_, Or.inl rfl⟩
      change material65 (if h : z < 5 then first ⟨z,h⟩ 1 else .empty) = true
      rw [dite_eq_left fit]
      rfl))
  have secondFixed : Stable second := (peelsLeft65_iff_stable_scaffold x rules).mp peels
  obtain ⟨ha, haFree, haFixed, haMade⟩ := cornerDonor65 donors a (rules 0)
  obtain ⟨hb, hbFree, hbFixed, hbMade⟩ := cornerDonor65 donors b (rules 1)
  obtain ⟨hc, hcFree, hcFixed, hcMade⟩ := cornerDonor65 donors c (rules 2)
  have plain : ∀ z, pillar65 z ≠ .C := fun _ => Role.noConfusion
  have firstMade : SpatialMake first := reassemblePeel65 _ _ _ _ _ hcFixed hcMade baseFixed baseMade
    hcFree plain firstFixed ⟨0,1,Role.noConfusion⟩
  have secondMade : SpatialMake second := reassemblePeel65 _ _ _ _ _ hbFixed hbMade firstFixed firstMade
    hbFree plain secondFixed ⟨0,2,Role.noConfusion⟩
  have eq : three65 a b c = x := by
    funext z q
    rcases peelColumns65 q with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | exact (half.2 z _ (by decide)).symm
  exact eq ▸ reassemblePeel65 _ _ _ _ _ haFixed haMade secondFixed secondMade haFree plain
    (eq.symm ▸ fixed) (eq.symm ▸ half.1)

theorem sixFive_peelsRight_spatialMake_of_corners (x : Skeleton sixFive) (half : Half65 x)
    (rules : A x) (fixed : Stable x) (peels : peelsRight65 x = true) (donors : HasCornerDonors65) :
    SpatialMake x := by
  have made := sixFive_peelsLeft_spatialMake_of_corners (mirror65 x) (half65_mirror half)
    (A_mirror65 rules) (stable_mirror65 fixed) (peelsRight65_eq_peelsLeft65_mirror x ▸ peels) donors
  exact mirror65_twice x ▸ spatialMake_mirror65 made

theorem sixFive_peel_spatialMake_of_corners (x : Skeleton sixFive) (half : Half65 x)
    (rules : A x) (fixed : Stable x) (peels : peels65 x = true) (donors : HasCornerDonors65) :
    SpatialMake x := by
  rcases Bool.or_eq_true_iff.mp peels with left | right
  · exact sixFive_peelsLeft_spatialMake_of_corners x half rules fixed left donors
  · exact sixFive_peelsRight_spatialMake_of_corners x half rules fixed right donors

theorem sixFive_peel_make_of_corners (x : Shape sixFive) (half : Half65 (erase x))
    (rules : A (erase x)) (fixed : Stable (erase x)) (peels : peels65 (erase x) = true)
    (donors : HasCornerDonors65) : Make x :=
  (make_iff_spatialMake x).mpr (sixFive_peel_spatialMake_of_corners _ half rules fixed peels donors)

end TMAM
