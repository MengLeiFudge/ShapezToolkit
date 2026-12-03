import TMAM.SixFiveCutStable
import TMAM.SixFivePeel

namespace TMAM

private def alignProjection65 (x : Skeleton sixFive) (start : Fin 6) : Skeleton sixFive :=
  fun z q => x z (turnCol q start.val)

/-- Read a cyclic three-column window in order, with the other three columns blank. -/
def proj3 (x : Skeleton sixFive) (start : Fin 6) : Skeleton sixFive :=
  fun z q => if q.val < 3 then alignProjection65 x start z q else .empty

/-- These windows need no further reverse search. -/
def ProjTerminal65 (h : Skeleton sixFive) : Prop :=
  peels65 h = true ∨ (∀ z q, h z q ≠ .C) ∨ (∀ z q, h z q = .C → z.val = 0)

/-- Live cells above the new ground have ordered sources in their own column.
    Crystals keep their height after the prescribed lift and before settlement. -/
def ProjOrigins65 (lift : Nat) (prev next : Skeleton sixFive) : Prop :=
  ∃ src : Fin 5 → Fin 6 → Fin 5,
    (∀ z q, q.val < 3 → lift ≤ z.val → next z q ≠ .empty →
      prev (src z q) q = next z q ∧ z.val ≤ (src z q).val + lift ∧
      (src z q).val + lift < 5 ∧ (next z q = .C → z.val = (src z q).val + lift)) ∧
    (∀ z t q, q.val < 3 → lift ≤ z.val → z.val < t.val →
      next z q ≠ .empty → next t q ≠ .empty → (src z q).val < (src t q).val)

/-- Stable stacking adds a crystal-free suffix. Only an ordinary block that
    reaches an edge of the window may rely on support outside the window. -/
def ProjStack65 (prev next : Skeleton sixFive) : Prop :=
  ColumnPrefix prev next ∧
    (∀ z : Fin 5, ∀ q, 0 < z.val → next z q = .P →
      next ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ q ≠ .empty) ∧
    (∀ z : Fin 5, 0 < z.val → prev z 1 = .empty → next z 1 = .N →
      next ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ 1 ≠ .empty ∨
      (prev z 0 = .empty ∧ next z 0 = .N) ∨ (prev z 2 = .empty ∧ next z 2 = .N))

/-- An edge runs from the manufactured projection `next` back to its source `prev`.
    Cut and pin use existential six-column completions to check settlement, including
    outside support and crystal fusion. Rotation just reindexes the window. -/
inductive ProjStep65 (prev next : Skeleton sixFive) : Prop where
  | mirror : Half65 prev → next = mirror65 prev → ProjStep65 prev next
  | cut (x : Skeleton sixFive) (start : Fin 6) (side : Side) :
      prev = proj3 x start → next = proj3 (cut spatial x side) start →
      (∀ q : Fin 6, q.val < 3 → side.keeps (turnCol (c := sixFive) q start.val) = true) →
      A x → Stable next → ProjOrigins65 0 prev next → ProjStep65 prev next
  | stack : ProjStack65 prev next → ProjStep65 prev next
  | pin (x : Skeleton sixFive) (start : Fin 6) :
      prev = proj3 x start → next = proj3 (pin spatial x) start → A x →
      (∀ q, q.val < 3 → (next 0 q = .P ↔ prev 0 q ≠ .empty)) →
      ProjOrigins65 1 prev next → ProjStep65 prev next

/-- A finite reverse path to one of the terminal classes. -/
inductive ProjReachable65 : Skeleton sixFive → Prop where
  | terminal : ProjTerminal65 h → ProjReachable65 h
  | step : ProjStep65 prev next → ProjReachable65 prev → ProjReachable65 next

private theorem proj3_self (x : Skeleton sixFive) (half : Half65 x) : proj3 x 0 = x := by
  funext z q
  by_cases h : q.val < 3
  · rw [proj3, ite_eq_left h]
    have same : turnCol (c := sixFive) q 0 = q := Fin.ext (by
      change (q.val + 0 % 6) % 6 = q.val
      simp [Nat.mod_eq_of_lt q.isLt])
    change x z (turnCol q 0) = x z q
    rw [same]
  · rw [proj3, ite_eq_right h, half.2 z q (by omega)]

private theorem proj3_rotate (x : Skeleton sixFive) (k : Nat) (start : Fin 6) :
    proj3 (rotate x k) start = proj3 x (unturnCol (c := sixFive) start k) := by
  funext z q
  by_cases h : q.val < 3
  · simp only [proj3, ite_eq_left h, alignProjection65]
    apply congrArg (x z)
    apply Fin.ext
    change (((q.val + start.val % 6) % 6) + 6 - k % 6) % 6 =
      (q.val + ((start.val + 6 - k % 6) % 6) % 6) % 6
    have := start.isLt
    omega
  · simp [proj3, h]

private theorem alignProjection_stable (x : Skeleton sixFive) (start : Fin 6) (stable : Stable x) :
    Stable (alignProjection65 x start) := by
  have col : ∀ s q : Fin 6, turnCol (c := sixFive) q s.val = unturnCol q (6 - s.val) := by
    decide +kernel
  have eq : alignProjection65 x start = rotate x (6 - start.val) := by
    funext z q
    exact congrArg (x z) (col start q)
  rw [eq]
  exact stable_rotate65 x _ stable

private theorem projOrigins_of_settlement65 (x result : Skeleton sixFive) (start : Fin 6) (lift : Nat)
    (input : Raw 6 Role) (origins : List (Site 6 × Site 6))
    (reader : ∀ p : Site 6, input p ≠ .empty → lift ≤ p.z →
      ∃ s : Fin 5, s.val + lift = p.z ∧ p.z < 5 ∧ x s p.q = input p)
    (reads : ∀ z q, result z q = select .empty input origins ⟨z.val, q⟩)
    (sameColumn : ∀ {dest p}, (dest, p) ∈ origins → dest.q = p.q)
    (nonascending : ∀ {dest p}, (dest, p) ∈ origins → dest.z ≤ p.z)
    (crystalFixed : ∀ {dest p}, (dest, p) ∈ origins → input p = .C → dest = p)
    (ordered : ∀ {a b u v}, (a, u) ∈ origins → (b, v) ∈ origins →
      a.q = b.q → a.z < b.z → u.z < v.z) :
    ProjOrigins65 lift (proj3 x start) (proj3 result start) := by
  let out := proj3 result start
  let col (q : Fin 6) := turnCol (c := sixFive) q start.val
  let valid (z : Fin 5) (q : Fin 6) := q.val < 3 ∧ lift ≤ z.val ∧ out z q ≠ .empty
  have locate (z : Fin 5) (q : Fin 6) (ok : valid z q) :
      ∃ s : Fin 5, (⟨z.val, col q⟩, ⟨s.val + lift, col q⟩) ∈ origins ∧
        s.val + lift < 5 ∧ x s (col q) = out z q ∧
        input ⟨s.val + lift, col q⟩ = out z q := by
    have outEq : out z q = select .empty input origins ⟨z.val, col q⟩ :=
      (ite_eq_left ok.1).trans (reads z (col q))
    let dest : Site 6 := ⟨z.val, col q⟩
    have live : select .empty input origins dest ≠ .empty := fun h => ok.2.2 (outEq.trans h)
    obtain ⟨p, mem, value⟩ := select_origin .empty input origins (p := dest) live
    have sameCol := (sameColumn mem).symm
    have below := nonascending mem
    change z.val ≤ p.z at below
    have nonempty : input p ≠ .empty := fun h => live (value.trans h)
    obtain ⟨s, height, bound, read⟩ := reader p nonempty (Nat.le_trans ok.2.1 below)
    change p.q = col q at sameCol
    have eq : (⟨s.val + lift, col q⟩ : Site 6) = p := by
      cases p
      simp only [Site.mk.injEq]
      exact ⟨height, sameCol.symm⟩
    have readOut : input p = out z q := (outEq.trans value).symm
    refine ⟨s, ?_, height ▸ bound, ?_, ?_⟩
    · rw [eq]
      exact mem
    · rw [← sameCol]
      exact read.trans readOut
    · rw [eq]
      exact readOut
  classical
  let src (z : Fin 5) (q : Fin 6) : Fin 5 :=
    if h : valid z q then Classical.choose (locate z q h) else 0
  have source (z : Fin 5) (q : Fin 6) (ok : valid z q) :
      (⟨z.val, col q⟩, ⟨(src z q).val + lift, col q⟩) ∈ origins ∧
        (src z q).val + lift < 5 ∧ x (src z q) (col q) = out z q ∧
        input ⟨(src z q).val + lift, col q⟩ = out z q := by
    simpa only [src, dite_eq_left ok] using Classical.choose_spec (locate z q ok)
  refine ⟨src, ?_, ?_⟩
  · intro z q inside high live
    have spec := source z q ⟨inside, high, live⟩
    refine ⟨(ite_eq_left inside).trans spec.2.2.1,
      nonascending spec.1, spec.2.1, ?_⟩
    intro crystal
    exact congrArg Site.z (crystalFixed spec.1 (spec.2.2.2.trans crystal))
  · intro z t q inside high lower liveZ liveT
    have a := (source z q ⟨inside, high, liveZ⟩).1
    have b := (source t q ⟨inside, by omega, liveT⟩).1
    have h := ordered a b rfl lower
    change (src z q).val + lift < (src t q).val + lift at h
    omega

private theorem settledProjOrigins65 (x : Skeleton sixFive) (start : Fin 6) (lift : Nat)
    (input : Raw 6 Role) (fusion : List (Group 6))
    (reader : ∀ p : Site 6, input p ≠ .empty → lift ≤ p.z →
      ∃ s : Fin 5, s.val + lift = p.z ∧ p.z < 5 ∧ x s p.q = input p) :
    ProjOrigins65 lift (proj3 x start) (proj3 (collapse sixFive .empty id input 5 fusion) start) :=
  projOrigins_of_settlement65 x _ start lift input (settlement input 5 fusion) reader (fun _ _ => rfl)
    (settlement_column input 5 fusion) (settlement_nonascending input 5 fusion)
    (settlement_crystal_fixed input 5 fusion) (settlement_reflects_column_order input 5 fusion)

private theorem projStep_cut (x : Skeleton sixFive) (start : Fin 6) (side : Side)
    (good : A x)
    (kept : ∀ q : Fin 6, q.val < 3 → side.keeps (turnCol (c := sixFive) q start.val) = true)
    (stable : Stable (proj3 (cut spatial x side) start)) :
    ProjStep65 (proj3 x start) (proj3 (cut spatial x side) start) := by
  apply ProjStep65.cut x start side rfl rfl kept good stable
  let raw := Grid.raw .empty x
  let input : Raw 6 Role := fun p => if side.keeps p.q then raw p else .empty
  change ProjOrigins65 0 (proj3 x start)
    (proj3 (collapse sixFive .empty id input 5 (fusionGroups raw 5)) start)
  refine settledProjOrigins65 x start 0 input (fusionGroups raw 5) ?_
  intro p live _
  by_cases h : p.z < 5
  · refine ⟨⟨p.z, h⟩, by simp, h, ?_⟩
    by_cases kept : side.keeps p.q = true
    · simp [input, raw, Grid.raw, kept, h]
    · exact (live (by simp [input, kept])).elim
  · exact (live (by simp [input, raw, Grid.raw, h])).elim

private theorem projStep_pin (x : Skeleton sixFive) (start : Fin 6) (good : A x) :
    ProjStep65 (proj3 x start) (proj3 (pin spatial x) start) := by
  apply ProjStep65.pin x start rfl rfl good
  · intro q inside
    have zero : (0 : Fin 5) = ⟨0, by decide⟩ := rfl
    simpa only [proj3, ite_eq_left inside, alignProjection65, zero] using
      pin_ground_pin_iff_of_A x good (turnCol (c := sixFive) q start.val)
  · change ProjOrigins65 1 (proj3 x start)
      (proj3 (collapse sixFive .empty id (pinInput spatial x) 5 []) start)
    refine settledProjOrigins65 x start 1 (pinInput spatial x) [] ?_
    intro p live high
    obtain ⟨z, q⟩ := p
    cases z with
    | zero => exact (Nat.not_succ_le_zero 0 high).elim
    | succ z =>
      change (if z < 4 && !(pinBroken sixFive (Grid.raw .empty x)).any (·.contains ⟨z,q⟩)
        then Grid.raw .empty x ⟨z,q⟩ else .empty) ≠ .empty at live
      split at live
      · rename_i yes
        have old : z < 4 := of_decide_eq_true (Bool.and_eq_true_iff.mp yes).1
        have fit : z < 5 := by omega
        refine ⟨⟨z, fit⟩, rfl, Nat.succ_lt_succ old, ?_⟩
        change x ⟨z, fit⟩ q = (if z < 4 && !(pinBroken sixFive (Grid.raw .empty x)).any
          (·.contains ⟨z,q⟩) then Grid.raw .empty x ⟨z,q⟩ else .empty)
        rw [ite_eq_left yes, Grid.raw, dite_eq_left fit]
      · exact (live rfl).elim

private def projectionRaw65 (x : Skeleton sixFive) (q : Fin 6) (z : Nat) : Role :=
  Grid.raw .empty x ⟨z, q⟩

private def projectionMaterial65 (r : Role) : Bool := r != .empty && r != .P

private theorem projectionMaterial_iff (r : Role) :
    projectionMaterial65 r = true ↔ r ≠ .empty ∧ r ≠ .P := by
  simp [projectionMaterial65, Bool.and_eq_true, bne_iff_ne]

private theorem peelsLeft_of_contact65 (x : Skeleton sixFive)
    (contact : ∀ z < 5, 0 < z → projectionRaw65 x 1 (z - 1) = .empty →
      projectionMaterial65 (projectionRaw65 x 1 z) = true →
      ∃ w < 5, projectionMaterial65 (projectionRaw65 x 2 w) = true ∧
        (w = z ∨ (z < w ∧ ∀ i, z ≤ i → i ≤ w → projectionRaw65 x 1 i = .C))) :
    peelsLeft65 x = true := by
  change ((List.range 5).all fun z =>
    if 0 < z && projectionRaw65 x 1 (z - 1) == .empty &&
      projectionMaterial65 (projectionRaw65 x 1 z) then
      (List.range 5).any fun w => projectionMaterial65 (projectionRaw65 x 2 w) &&
        (w == z || (z < w && (List.range 5).all fun i =>
          if z ≤ i && i ≤ w then projectionRaw65 x 1 i == .C else true))
    else true) = true
  apply List.all_eq_true.mpr
  intro z hz
  split
  · rename_i check
    have facts : (0 < z ∧ projectionRaw65 x 1 (z - 1) = .empty) ∧
        projectionMaterial65 (projectionRaw65 x 1 z) = true := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using check
    obtain ⟨w, fit, material, reach⟩ := contact z (List.mem_range.mp hz) facts.1.1 facts.1.2 facts.2
    refine List.any_eq_true.mpr ⟨w, List.mem_range.mpr fit, Bool.and_eq_true_iff.mpr ⟨material, ?_⟩⟩
    apply Bool.or_eq_true_iff.mpr
    rcases reach with rfl | ⟨above, run⟩
    · exact Or.inl (beq_self_eq_true _)
    · refine Or.inr (Bool.and_eq_true_iff.mpr ⟨decide_eq_true above, List.all_eq_true.mpr ?_⟩)
      intro i _
      by_cases low : z ≤ i <;> by_cases high : i ≤ w <;> simp [low, high, run i]
  · rfl

private theorem middle_neighbors65 :
    ∀ q : Fin 6, ringAdjacent (1 : Fin 6) q = true → q = 0 ∨ q = 2 := by decide +kernel

-- Without a left neighbor, a floating middle run in a stable shape must touch the right.
private theorem peelsLeft_of_stable_blank65 (x : Skeleton sixFive) (fixed : Stable x)
    (blank : ∀ z, x z 0 = .empty) : peelsLeft65 x = true := by
  apply peelsLeft_of_contact65
  let raw := Grid.raw .empty x
  let groups := adhesionGroups raw 5
  intro z fit pos gap mat
  apply Classical.byContradiction
  intro noContact
  let Run (w : Nat) := w = z ∨ (z < w ∧ ∀ i, z ≤ i → i ≤ w → raw ⟨i,1⟩ = .C)
  have start : (⟨z,1⟩ : Site 6) ∈ occupied raw 5 :=
    (occupied_iff _ _ _).mpr ⟨fit, ((projectionMaterial_iff _).mp mat).1⟩
  obtain ⟨g, hg, root⟩ := adhesionGroups_cover raw 5 start
  have bound {w : Nat} (run : Run w) : z ≤ w := by
    rcases run with same | ⟨above, _⟩ <;> omega
  have follows {p : Site 6} (path : ConnectedIn (occupied raw 5) (connected raw) p ⟨z,1⟩) :
      p.q = 1 ∧ Run p.z := by
    induction path with
    | @seed p _ same =>
      have eq : p = ⟨z,1⟩ := of_decide_eq_true same
      subst p
      exact ⟨rfl, Or.inl rfl⟩
    | @step p r live edge _ ih =>
      obtain ⟨w,q⟩ := p
      obtain ⟨v,s⟩ := r
      change s = 1 ∧ Run v at ih
      obtain ⟨rfl, run⟩ := ih
      change q = 1 ∧ Run w
      have oriented := connected_symmetric raw ⟨w,q⟩ ⟨v,1⟩ ▸ edge
      change connected raw ⟨v,1⟩ ⟨w,q⟩ = true at oriented
      simp only [connected, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at oriented
      rcases oriented with ⟨⟨⟨cv,cw⟩,same⟩,relation⟩ | ⟨⟨⟨⟨⟨_,nonempty⟩,_⟩,notPin⟩,row⟩,near⟩
      · change (1 : Fin 6) = q at same
        subst q
        change v + 1 = w ∨ w + 1 = v at relation
        change raw ⟨v,1⟩ = .C at cv
        change raw ⟨w,1⟩ = .C at cw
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
      · have hw : w < 5 := ((occupied_iff raw 5 _).mp live).1
        change v = w at row
        subst v
        rcases middle_neighbors65 q near with rfl | rfl
        · exact (nonempty ((dite_eq_left hw).trans (blank ⟨w,hw⟩))).elim
        · exact (noContact ⟨w, hw, (projectionMaterial_iff _).mpr ⟨nonempty,notPin⟩, run⟩).elim
  have confined {p : Site 6} (member : p ∈ g) : p.q = 1 ∧ Run p.z :=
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
    obtain ⟨p1,run⟩ := confined hp
    have t1 : t.q = 1 := col.symm.trans p1
    have hMember := stationaryGroups_subset groups hh
    have tLive := adhesionGroups_occupied raw 5 hMember ht
    obtain ⟨w,q⟩ := p
    obtain ⟨u,s⟩ := t
    change q = 1 at p1
    change s = 1 at t1
    change w = u + 1 at row
    subst q s w
    change Run (u+1) at run
    rcases run with bottom | ⟨higher,crystals⟩
    · have eq : u = z - 1 := by change u + 1 = z at bottom; omega
      exact ((occupied_iff raw 5 _).mp tLive).2 (eq.symm ▸ gap)
    · have lower := crystals u (by change z < u+1 at higher; omega) (by omega)
      have upper := crystals (u+1) (by change z < u+1 at higher; omega) (by omega)
      have bond : connected raw ⟨u,1⟩ ⟨u+1,1⟩ = true := by simp [connected, lower, upper]
      have inG := adhesionGroups_closed raw 5 hg hp (.step tLive bond
        (.seed (adhesionGroups_occupied raw 5 hg hp) (by simp)))
      exact different (adhesionGroups_eq_of_shared raw 5 hg hMember inG ht)

private theorem peelsLeft_reads65 {x y : Skeleton sixFive}
    (middle : ∀ z, x z 1 = y z 1) (right : ∀ z, x z 2 = y z 2) :
    peelsLeft65 x = peelsLeft65 y := by
  have rawEq (q : Fin 6) (h : ∀ z, x z q = y z q) : projectionRaw65 x q = projectionRaw65 y q := by
    funext z
    by_cases hz : z < 5 <;> simp [projectionRaw65, Grid.raw, hz, h]
  unfold peelsLeft65
  exact congr (congrArg _ (rawEq 1 middle)) (rawEq 2 right)

private theorem peelsRight_reads65 {x y : Skeleton sixFive}
    (middle : ∀ z, x z 1 = y z 1) (left : ∀ z, x z 0 = y z 0) :
    peelsRight65 x = peelsRight65 y := by
  rw [peelsRight65_eq_peelsLeft65_mirror, peelsRight65_eq_peelsLeft65_mirror]
  exact peelsLeft_reads65 middle left

private theorem peelsRight_of_stable_blank65 (x : Skeleton sixFive) (fixed : Stable x)
    (blank : ∀ z, x z 2 = .empty) : peelsRight65 x = true := by
  rw [peelsRight65_eq_peelsLeft65_mirror]
  exact peelsLeft_of_stable_blank65 _ (stable_mirror65 fixed) blank

private theorem projectionSeam65 (start : Fin 6) :
    let front (q : Fin 6) := Side.front.keeps (turnCol (c := sixFive) q start.val)
    (∀ q : Fin 6, q.val < 3 → front q = true) ∨
    (∀ q : Fin 6, q.val < 3 → front q = false) ∨
    (front 0 ≠ front 1 ∧ front 1 = front 2) ∨
    (front 2 ≠ front 1 ∧ front 1 = front 0) := by
  revert start
  decide +kernel

private theorem front_back_keeps65 :
    ∀ q : Fin 6, Side.back.keeps q = !Side.front.keeps q := by decide +kernel

private theorem projCut_complement65 (side : Side) :
    ∀ start q : Fin 6, (∀ t : Fin 6, t.val < 3 → side.keeps (turnCol (c := sixFive) t start.val) = true) →
      3 ≤ q.val → side.keeps (turnCol (c := sixFive) q start.val) = false := by
  cases side <;> decide +kernel

private theorem projCut_stable65 (x : Skeleton sixFive) (start : Fin 6) (side : Side) (good : A x)
    (kept : ∀ q : Fin 6, q.val < 3 → side.keeps (turnCol (c := sixFive) q start.val) = true) :
    Stable (proj3 (cut spatial x side) start) := by
  have eq : proj3 (cut spatial x side) start = alignProjection65 (cut spatial x side) start := by
    funext z q
    by_cases inside : q.val < 3
    · exact ite_eq_left inside
    · exact (ite_eq_right inside).trans
        (cut_spatial_confined x side z _ (projCut_complement65 side start q kept (by omega))).symm
  rw [eq]
  exact alignProjection_stable _ start (sixFive_cut_stable x good side)

private theorem cutWindow65 (side : Side) (start : Fin 6) :
    let kept (q : Fin 6) := side.keeps (turnCol (c := sixFive) q start.val)
    (∀ q : Fin 6, q.val < 3 → kept q = true) ∨ kept 0 = false ∨ kept 2 = false := by
  revert start
  cases side <;> decide +kernel

private theorem projReachable_cut65 (x : Skeleton sixFive) (start : Fin 6) (side : Side)
    (good : A x) (hx : ProjReachable65 (proj3 x start)) :
    ProjReachable65 (proj3 (cut spatial x side) start) := by
  let aligned := alignProjection65 (cut spatial x side) start
  let out := proj3 (cut spatial x side) start
  have stable : Stable aligned := alignProjection_stable _ start (sixFive_cut_stable x good side)
  have read (q : Fin 6) (inside : q.val < 3) (z : Fin 5) : out z q = aligned z q := ite_eq_left inside
  rcases cutWindow65 side start with all | left | right
  · exact .step (projStep_cut x start side good all (projCut_stable65 x start side good all)) hx
  · have blank (z : Fin 5) : aligned z 0 = .empty := cut_spatial_confined x side z _ left
    have peel := (peelsLeft_reads65 (read 1 (by decide)) (read 2 (by decide))).trans
      (peelsLeft_of_stable_blank65 aligned stable blank)
    exact .terminal (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl peel)))
  · have blank (z : Fin 5) : aligned z 2 = .empty := cut_spatial_confined x side z _ right
    have peel := (peelsRight_reads65 (read 1 (by decide)) (read 0 (by decide))).trans
      (peelsRight_of_stable_blank65 aligned stable blank)
    exact .terminal (Or.inl (Bool.or_eq_true_iff.mpr (Or.inr peel)))

-- A split window inherits the middle run and its retained neighbor from one stable cut.
private theorem projReachable_merge_of_stable65 (a b : Skeleton sixFive) (start : Fin 6)
    (stableA : Stable a) (stableB : Stable b)
    (confinedA : ∀ z q, Side.front.keeps q = false → a z q = .empty)
    (confinedB : ∀ z q, Side.back.keeps q = false → b z q = .empty)
    (ha : (∀ q : Fin 6, q.val < 3 → Side.front.keeps (turnCol (c := sixFive) q start.val) = true) →
      ProjReachable65 (proj3 a start))
    (hb : (∀ q : Fin 6, q.val < 3 → Side.back.keeps (turnCol (c := sixFive) q start.val) = true) →
      ProjReachable65 (proj3 b start)) :
    ProjReachable65 (proj3 (mergeHalves a b) start) := by
  let front (q : Fin 6) := Side.front.keeps (turnCol (c := sixFive) q start.val)
  let out := proj3 (mergeHalves a b) start
  have readA (q : Fin 6) (inside : q.val < 3) (kept : front q = true) (z : Fin 5) :
      out z q = alignProjection65 a start z q := by
    change (if q.val < 3 then (if front q then a z _ else b z _) else .empty) = _
    simp only [ite_eq_left inside, kept, ite_true, alignProjection65]
  have readB (q : Fin 6) (inside : q.val < 3) (kept : front q = false) (z : Fin 5) :
      out z q = alignProjection65 b start z q := by
    change (if q.val < 3 then (if front q then a z _ else b z _) else .empty) = _
    simp only [ite_eq_left inside, kept, Bool.false_eq_true, ite_false, alignProjection65]
  have blankA (q : Fin 6) (cutAway : front q = false) (z : Fin 5) :
      alignProjection65 a start z q = .empty := confinedA z _ cutAway
  have blankB (q : Fin 6) (cutAway : front q = true) (z : Fin 5) :
      alignProjection65 b start z q = .empty := by
    apply confinedB z
    rw [front_back_keeps65]
    change (!front q) = false
    simp [cutAway]
  have sa := alignProjection_stable a start stableA
  have sb := alignProjection_stable b start stableB
  have seam : (∀ q : Fin 6, q.val < 3 → front q = true) ∨
      (∀ q : Fin 6, q.val < 3 → front q = false) ∨
      (front 0 ≠ front 1 ∧ front 1 = front 2) ∨
      (front 2 ≠ front 1 ∧ front 1 = front 0) := projectionSeam65 start
  rcases seam with all | all | ⟨splitLeft, same⟩ | ⟨splitRight, same⟩
  · have eq : out = proj3 a start := by
      funext z q
      by_cases h : q.val < 3
      · exact (readA q h (all q h) z).trans (ite_eq_left h).symm
      · exact (ite_eq_right h).trans (ite_eq_right h).symm
    change ProjReachable65 out
    rw [eq]
    exact ha all
  · have eq : out = proj3 b start := by
      funext z q
      by_cases h : q.val < 3
      · exact (readB q h (all q h) z).trans (ite_eq_left h).symm
      · exact (ite_eq_right h).trans (ite_eq_right h).symm
    change ProjReachable65 out
    rw [eq]
    apply hb
    intro q inside
    rw [front_back_keeps65]
    change (!front q) = true
    rw [all q inside]
    rfl
  · apply ProjReachable65.terminal (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl ?_)))
    change peelsLeft65 out = true
    by_cases middle : front 1 = true
    · have left : front 0 = false := by cases h : front 0 <;> simp_all
      rw [peelsLeft_reads65 (readA 1 (by decide) middle) (readA 2 (by decide) (same.symm.trans middle))]
      exact peelsLeft_of_stable_blank65 _ sa (blankA 0 left)
    · have mid : front 1 = false := Bool.eq_false_iff.mpr middle
      have left : front 0 = true := by cases h : front 0 <;> simp_all
      rw [peelsLeft_reads65 (readB 1 (by decide) mid) (readB 2 (by decide) (same.symm.trans mid))]
      exact peelsLeft_of_stable_blank65 _ sb (blankB 0 left)
  · apply ProjReachable65.terminal (Or.inl (Bool.or_eq_true_iff.mpr (Or.inr ?_)))
    change peelsRight65 out = true
    by_cases middle : front 1 = true
    · have right : front 2 = false := by cases h : front 2 <;> simp_all
      rw [peelsRight_reads65 (readA 1 (by decide) middle) (readA 0 (by decide) (same.symm.trans middle))]
      exact peelsRight_of_stable_blank65 _ sa (blankA 2 right)
    · have mid : front 1 = false := Bool.eq_false_iff.mpr middle
      have right : front 2 = true := by cases h : front 2 <;> simp_all
      rw [peelsRight_reads65 (readB 1 (by decide) mid) (readB 0 (by decide) (same.symm.trans mid))]
      exact peelsRight_of_stable_blank65 _ sb (blankB 2 right)

private theorem projReachable_merge65 (x y : Skeleton sixFive) (start : Fin 6)
    (goodX : A x) (goodY : A y) (hx : ProjReachable65 (proj3 x start))
    (hy : ProjReachable65 (proj3 y start)) :
    ProjReachable65 (proj3 (mergeHalves (cut spatial x .front) (cut spatial y .back)) start) :=
  projReachable_merge_of_stable65 _ _ start (sixFive_cut_stable x goodX .front)
    (sixFive_cut_stable y goodY .back) (cut_spatial_confined x .front) (cut_spatial_confined y .back)
    (fun kept => .step (projStep_cut x start .front goodX kept (projCut_stable65 x start .front goodX kept)) hx)
    (fun kept => .step (projStep_cut y start .back goodY kept (projCut_stable65 y start .back goodY kept)) hy)

private theorem projectionNeighbors65 :
    ∀ s q : Fin 6, ringAdjacent q (turnCol (c := sixFive) 1 s.val) = true →
      q = turnCol (c := sixFive) 0 s.val ∨ q = turnCol (c := sixFive) 2 s.val := by
  decide +kernel

private theorem projStack_of_appendable65 (D T : Skeleton sixFive) (start : Fin 6)
    (app : AppendableDelta D T) (good : A T) : ProjStack65 (proj3 D start) (proj3 T start) := by
  let col (q : Fin 6) := turnCol (c := sixFive) q start.val
  let delta := deltaRaw D T
  refine ⟨?_, ?_, ?_⟩
  · intro q
    by_cases inside : q.val < 3
    · simpa only [proj3, ite_eq_left inside, alignProjection65] using app.1 (col q)
    · refine ⟨0, by decide, ?_, ?_⟩ <;> simp [proj3, inside]
  · intro z q pos needle
    by_cases inside : q.val < 3
    · have needles := (admissible_iff_column_rules T).mp good
      have below : z.val - 1 + 1 = z.val := by omega
      have fit : z.val - 1 < 5 := by omega
      have support := (supportedPins_iff _ _).mp needles.1 (z.val - 1) fit (col q)
      simp only [below] at support
      have h := support (by simpa [Grid.raw, z.isLt, proj3, inside, alignProjection65, col] using needle) z.isLt
      simpa [Grid.raw, fit, proj3, inside, alignProjection65, col] using h
    · simp [proj3, inside] at needle
  · intro z pos vacant normal
    apply Classical.byContradiction
    intro excluded
    simp only [not_or] at excluded
    have readDelta (q : Fin 6) :
        delta ⟨z.val,col q⟩ = if D z (col q) = .empty then T z (col q) else .empty := by
      simp [delta, deltaRaw, Grid.raw, z.isLt]
    have atMid : delta ⟨z.val,col 1⟩ = .N := by
      have empty : D z (col 1) = .empty := vacant
      rw [readDelta, ite_eq_left empty]
      exact normal
    have edgeBlank (q : Fin 6) (inside : q.val < 3)
        (h : ¬ (proj3 D start z q = .empty ∧ proj3 T start z q = .N)) :
        delta ⟨z.val,col q⟩ ≠ .N := by
      rw [readDelta]
      split
      · rename_i blank
        intro new
        exact h ⟨(ite_eq_left inside).trans blank, (ite_eq_left inside).trans new⟩
      · decide
    have edgeL := edgeBlank 0 (by decide) excluded.2.1
    have edgeR := edgeBlank 2 (by decide) excluded.2.2
    let p : Site 6 := ⟨z.val,col 1⟩
    have noBond (a : Site 6) : connected delta a p ≠ true := by
      intro bond
      change connected delta a ⟨z.val,col 1⟩ = true at bond
      simp only [connected, atMid, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at bond
      rcases bond with ⟨⟨⟨_, impossible⟩,_⟩,_⟩ | ⟨⟨⟨⟨⟨live,_⟩,notPin⟩,_⟩,row⟩,near⟩
      · exact Role.noConfusion impossible
      · have normalA : delta a = .N := by
          have noCrystal : delta a ≠ .C := app.2.1 a
          cases h : delta a with
          | empty => exact (live h).elim
          | P => exact (notPin h).elim
          | C => exact (noCrystal h).elim
          | N => rfl
        obtain ⟨w,q⟩ := a
        change w = z.val at row
        subst w
        rcases projectionNeighbors65 start q near with eq | eq
        · apply edgeL
          change delta ⟨z.val, q⟩ = .N at normalA
          rwa [eq] at normalA
        · apply edgeR
          change delta ⟨z.val, q⟩ = .N at normalA
          rwa [eq] at normalA
    have follows {a : Site 6} (path : ConnectedIn (occupied delta 5) (connected delta) a p) : a = p := by
      induction path with
      | seed _ same => exact of_decide_eq_true same
      | step _ edge _ ih => exact (noBond _ (ih ▸ edge)).elim
    obtain ⟨g, hg, hp⟩ := adhesionGroups_cover delta 5
      ((occupied_iff _ _ _).mpr ⟨z.isLt, by change delta ⟨z.val,col 1⟩ ≠ .empty; simp [atMid]⟩)
    obtain ⟨a, ha, support⟩ := app.2.2 g hg
    have eq := follows (adhesionGroups_connectedIn delta 5 hg ha hp)
    subst a
    rcases support with ground | below
    · exact Nat.ne_of_gt pos ground
    · apply excluded.1
      have fit : z.val - 1 < 5 := by omega
      simpa [p, Grid.raw, fit, proj3, alignProjection65, col] using below

private theorem crystallize_projTerminal65 (x : Skeleton sixFive) (color : Color) (start : Fin 6) :
    ProjTerminal65 (proj3 (crystallize spatial color x) start) := by
  let raw := Grid.raw .empty x
  let top := occupied raw 5
  let out := crystallize spatial color x
  have filled (z : Nat) (fit : z < 5) (q : Fin 6)
      (high : top.any (fun p => z ≤ p.z) = true) : out ⟨z,fit⟩ q ≠ .empty := by
    change (if top.any (fun p => z ≤ p.z) && (x ⟨z,fit⟩ q == .empty || x ⟨z,fit⟩ q == .P)
      then .C else x ⟨z,fit⟩ q) ≠ .empty
    rw [high]
    cases x ⟨z,fit⟩ q <;> decide
  have below (z : Fin 5) (q : Fin 6) (live : out z q ≠ .empty) :
      top.any (fun p => z.val ≤ p.z) = true := by
    by_cases h : x z q = .empty
    · cases any : top.any (fun p => z.val ≤ p.z)
      · exact (live (by change (if top.any _ && _ then .C else x z q) = .empty; simp [any, h])).elim
      · rfl
    · have mem : (⟨z.val,q⟩ : Site 6) ∈ top :=
        (occupied_iff _ _ _).mpr ⟨z.isLt, by simpa [raw, Grid.raw, z.isLt] using h⟩
      exact List.any_eq_true.mpr ⟨_, mem, by simp⟩
  apply Or.inl (Bool.or_eq_true_iff.mpr (Or.inl (peelsLeft_of_contact65 _ ?_)))
  intro z fit pos gap material
  have live : out ⟨z,fit⟩ (turnCol (c := sixFive) 1 start.val) ≠ .empty := by
    simpa [projectionRaw65, Grid.raw, fit, proj3, alignProjection65] using (projectionMaterial_iff _).mp material |>.1
  obtain ⟨p, hp, high⟩ := List.any_eq_true.mp (below _ _ live)
  have lower : z - 1 < 5 := by omega
  have highBelow : top.any (fun p => z - 1 ≤ p.z) = true :=
    List.any_eq_true.mpr ⟨p, hp, decide_eq_true (Nat.le_trans (Nat.sub_le _ _) (of_decide_eq_true high))⟩
  have full := filled (z - 1) lower (turnCol (c := sixFive) 1 start.val) highBelow
  exact (full (by simpa [projectionRaw65, Grid.raw, lower, proj3, alignProjection65] using gap)).elim

/-- Every window of a real manufacturing tree reaches a terminal by reversing its operations. -/
theorem spatialMake_projReachable65 (x : Skeleton sixFive) (made : SpatialMake x) (start : Fin 6) :
    ProjReachable65 (proj3 x start) := by
  induction made generalizing start with
  | @base x basic =>
    apply ProjReachable65.terminal (Or.inr (Or.inl ?_))
    intro z q
    by_cases inside : q.val < 3
    · rcases basic.2 z (turnCol (c := sixFive) q start.val) with blank | ⟨_, normal⟩
      · change x z (turnCol q start.val) = .empty at blank
        simp [proj3, inside, alignProjection65, blank]
      · change x z (turnCol q start.val) = .N at normal
        simp [proj3, inside, alignProjection65, normal]
    · simp [proj3, inside]
  | @unary x op before _ ih =>
    cases op with
    | rotate k =>
      change ProjReachable65 (proj3 (rotate x k) start)
      rw [proj3_rotate]
      exact ih _
    | cut side => exact projReachable_cut65 x start side (spatialMake_implies_A x before) (ih start)
    | pin => exact .step (projStep_pin x start (spatialMake_implies_A x before)) (ih start)
    | crystallize color => exact .terminal (crystallize_projTerminal65 x color start)
    | paint _ => exact ih start
  | @binary D U op low high live ihD ihU =>
    cases op with
    | swap side =>
      have goodD := spatialMake_implies_A D low
      have goodU := spatialMake_implies_A U high
      cases side with
      | front => exact projReachable_merge65 D U start goodD goodU (ihD start) (ihU start)
      | back => exact projReachable_merge65 U D start goodU goodD (ihU start) (ihD start)
    | stack =>
      rcases sixFive_spatialMake_invariant low with stable | same
      · have good := spatialMake_implies_A _ (.binary .stack low high live)
        have app := appendableDelta_stack_of_stable D U stable.1
        exact .step (.stack (projStack_of_appendable65 D (stack spatial D U) start app good)) (ihD start)
      · apply ProjReachable65.terminal (Or.inr (Or.inr ?_))
        intro z q crystal
        by_cases inside : q.val < 3
        · have value : stack spatial D U z (turnCol q start.val) = .C :=
            (ite_eq_left inside).symm.trans crystal
          have old := stackAppend_crystal_source (sameSpineV3_stackAppend_of_collapse same U) z _ value
          exact sameSpineV3_collapse_ground_crystals same old
        · exact (Role.noConfusion ((ite_eq_right inside : proj3 (stack spatial D U) start z q = .empty).symm.trans crystal))

/-- An unreachable half projection obstructs spatial manufacture. -/
theorem not_spatialMake_of_not_projReachable65 (x : Skeleton sixFive) (half : Half65 x)
    (unreach : ¬ ProjReachable65 x) : ¬ SpatialMake x := by
  intro made
  exact unreach (proj3_self x half ▸ spatialMake_projReachable65 x made 0)

/-- The same obstruction applies before erasing a labeled half. -/
theorem not_make_of_not_projReachable65 (x : Shape sixFive) (half : Half65 (erase x))
    (unreach : ¬ ProjReachable65 (erase x)) : ¬ Make x := by
  intro made
  exact not_spatialMake_of_not_projReachable65 (erase x) half unreach (make_erase x made)

end TMAM
