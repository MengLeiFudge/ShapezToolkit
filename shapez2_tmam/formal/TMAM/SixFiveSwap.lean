import TMAM.SixFiveStacking

namespace TMAM

private theorem rotate_support_walk65 (x : Skeleton sixFive) (turns : Nat) (p : Site 6)
    (path : Reaches (occupied (Grid.raw .empty x) 5) (supportWalk (Grid.raw .empty x))
      (supportSeed (Grid.raw .empty x) true) p) :
    let raw := Grid.raw Role.empty (rotate x turns)
    Reaches (occupied raw 5) (supportWalk raw) (supportSeed raw true)
      {p with q := turnCol (c := sixFive) p.q turns} := by
  let before := Grid.raw Role.empty x
  let after := Grid.raw Role.empty (rotate x turns)
  let move (s : Site 6) : Site 6 := {s with q := turnCol (c := sixFive) s.q turns}
  have point (s : Site 6) : after (move s) = before s := by
    change (if h : s.z < sixFive.H then x ⟨s.z, h⟩ (unturnCol (turnCol s.q turns) turns) else .empty) = before s
    rw [unturn_turn]
    rfl
  have moves (s : Site 6) (hs : s ∈ occupied before 5) : move s ∈ occupied after 5 := by
    obtain ⟨within, present⟩ := (occupied_iff _ _ _).mp hs
    exact (occupied_iff _ _ _).mpr ⟨within, point s ▸ present⟩
  change Reaches (occupied after 5) (supportWalk after) (supportSeed after true) (move p)
  apply reaches_map _ _ _ _ _ _ move moves _ _ path
  · intro a _ b _ edge
    have sameCol : ((move a).q == (move b).q) = (a.q == b.q) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      exact ⟨turnCol_injective (c := sixFive) turns, congrArg (fun q => turnCol (c := sixFive) q turns)⟩
    have adjacent : ringAdjacent (move a).q (move b).q = ringAdjacent a.q b.q := rotate_adjacency _ _ _
    simpa only [supportWalk, connected, lowerStep, point, sameCol, adjacent] using edge
  · intro a _ seed
    exact .seed (moves a ‹a ∈ occupied before 5›) (by simpa only [supportSeed, point] using seed)

/-- Rotating a stable grid preserves the full cap columns of its unsupported groups. -/
theorem sixFiveStableInv_rotate {x : Skeleton sixFive} (inv : SixFiveStableInv x) (turns : Nat) :
    SixFiveStableInv (rotate x turns) := by
  refine ⟨stable_rotate65 x turns inv.1, fun q => inv.2.1 (unturnCol q turns), ?_⟩
  dsimp only
  intro g hg unreachable p hp
  let before := Grid.raw Role.empty x
  let after := Grid.raw Role.empty (rotate x turns)
  let s : Site 6 := {p with q := unturnCol (c := sixFive) p.q turns}
  have back : ({s with q := turnCol (c := sixFive) s.q turns} : Site 6) = p := by cases p; simp [s, turn_unturn]
  obtain ⟨within, present⟩ := (occupied_iff _ _ _).mp (adhesionGroups_occupied after 5 hg hp)
  have old : s ∈ occupied before 5 := (occupied_iff _ _ _).mpr ⟨within, present⟩
  obtain ⟨h, hh, hs⟩ := adhesionGroups_cover before 5 old
  have notReached : ¬ Reaches (adhesionGroups before 5) supportEdge
      (fun b => touchesGround b || touchesPin before b) h := by
    intro reached
    have walk := walk_of_group_reaches before before 5 5 true (adhesionGroups before 5)
      (fun _ m => m) (fun _ member a ha => ⟨adhesionGroups_occupied _ _ member ha, rfl⟩)
      (by simpa only [group_support_seed, Bool.true_and] using reached) hs
    have rotated := rotate_support_walk65 x turns s walk
    dsimp only at rotated
    rw [back] at rotated
    apply unreachable
    simpa only [group_support_seed, Bool.true_and] using
      (group_reaches_of_walk after 5 (supportSeed after true) rotated hg hp)
  exact inv.2.2 h hh notReached s hs

private theorem rotate_sum65 (x : Skeleton sixFive) (a b : Nat) :
    rotate (rotate x a) b = rotate x (a + b) := by
  funext z q
  change x z (unturnCol (unturnCol q b) a) = x z (unturnCol q (a+b))
  congr 1
  apply Fin.ext
  have aq : a % 6 < 6 := Nat.mod_lt _ (by decide)
  have bq : b % 6 < 6 := Nat.mod_lt _ (by decide)
  have qv : q.val < 6 := q.isLt
  change ((q.val + 6 - b % 6) % 6 + 6 - a % 6) % 6 = (q.val + 6 - (a + b) % 6) % 6
  omega

private theorem rotate_mod65 (x : Skeleton sixFive) (a b : Nat) (eq : a % 6 = b % 6) :
    rotate x a = rotate x b := by
  funext z q
  change x z ⟨(q.val + 6 - a % 6) % 6, _⟩ = x z ⟨(q.val + 6 - b % 6) % 6, _⟩
  simp only [eq]

private theorem swap_halves65 (x : Skeleton sixFive) :
    stripMask (rotate x 3) .front = rotate (stripMask x .back) 3 ∧
    rotate (stripMask (rotate x 3) .back) 3 = stripMask x .front := by
  have first : ∀ q : Fin 6, Side.front.keeps q = Side.back.keeps (unturnCol (c := sixFive) q 3) := by decide
  have second : ∀ q : Fin 6, Side.back.keeps (unturnCol (c := sixFive) q 3) = Side.front.keeps q := by decide
  have twice : ∀ q : Fin 6, unturnCol (c := sixFive) (unturnCol q 3) 3 = q := by decide
  constructor <;> funext z q
  · change (if Side.front.keeps q then x z (unturnCol q 3) else .empty) =
      (if Side.back.keeps (unturnCol q 3) then x z (unturnCol q 3) else .empty)
    rw [first]
  · change (if Side.back.keeps (unturnCol q 3) then x z (unturnCol (unturnCol q 3) 3) else .empty) =
      (if Side.front.keeps q then x z q else .empty)
    rw [second, twice]

/-- A rotation changes the seam index and can exchange its two halves. -/
theorem sameSpineV3_rotate {x : Skeleton sixFive} (same : SameSpineV3 x) (turns : Nat) :
    SameSpineV3 (rotate x turns) := by
  obtain ⟨k, pair⟩ := same
  let j : Fin 3 := ⟨(k.val + 6 - turns % 6) % 3, Nat.mod_lt _ (by decide)⟩
  refine ⟨j, ?_⟩
  have choice : (turns + j.val) % 6 = k.val % 6 ∨ (turns + j.val) % 6 = (k.val + 3) % 6 := by
    have hk := k.isLt
    have ht := Nat.mod_lt turns (by decide : 0 < 6)
    dsimp [j]
    omega
  change (NonKSkeletonLeft65 (stripMask (rotate (rotate x turns) j.val) .front) ∧
      NonKSkeletonLeft65 (rotate (stripMask (rotate (rotate x turns) j.val) .back) 3)) ∨
    (NonKSkeletonLeft65 (mirror65 (stripMask (rotate (rotate x turns) j.val) .front)) ∧
      NonKSkeletonLeft65 (mirror65 (rotate (stripMask (rotate (rotate x turns) j.val) .back) 3)))
  rw [rotate_sum65]
  rcases choice with sameSeam | otherSide
  · rw [rotate_mod65 x _ _ sameSeam]
    exact pair
  · rw [rotate_mod65 x _ _ otherSide, ← rotate_sum65]
    rw [(swap_halves65 (rotate x k.val)).1, (swap_halves65 (rotate x k.val)).2]
    exact pair.elim (fun h => Or.inl ⟨h.2, h.1⟩) (fun h => Or.inr ⟨h.2, h.1⟩)

/-- Given the cutting and exchange cases, the other manufacturing operations preserve the classification. -/
theorem sixFive_spatialMake_invariant_of_cut_swap
    (cutStable : ∀ x : Skeleton sixFive, A x → ∀ side, Stable (cut spatial x side))
    (swapInv : ∀ x y : Skeleton sixFive, A x → A y → ∀ side,
      NonemptyGrid spatial (swap spatial x y side) →
      SixFiveStableInv (swap spatial x y side) ∨ SameSpineV3 (swap spatial x y side))
    {x : Skeleton sixFive} (made : SpatialMake x) : SixFiveStableInv x ∨ SameSpineV3 x := by
  induction made with
  | @base x base =>
    have hu : SpatialMake x := .base base
    apply Or.inl (sixFiveStableInv_of_K x (spatialMake_implies_A x hu) (grounded_controllable x ?_))
    apply crystal_free_make_grounded x hu
    intro z q crystal
    simpa [spatial, crystal] using base.2 z q
  | @unary x op mx live ih =>
    have rules := spatialMake_implies_A x mx
    cases op with
    | rotate turns =>
      exact ih.elim (fun h => Or.inl (sixFiveStableInv_rotate h turns))
        (fun h => Or.inr (sameSpineV3_rotate h turns))
    | cut side => exact Or.inl (sixFive_cut_stableInv_of_stable x rules side live (cutStable x rules side))
    | pin => exact Or.inl (sixFiveStableInv_of_K _ (spatialMake_implies_A _ (.unary .pin mx live))
        (sixFive_pin_K_of_A x rules))
    | crystallize tint => exact Or.inl (sixFiveStableInv_of_K _
        (spatialMake_implies_A _ (.unary (.crystallize tint) mx live))
        (grounded_controllable _ (crystallize_grounded x tint)))
    | paint tint => exact ih
  | @binary x y op mx my live ix _ =>
    cases op with
    | stack => exact Or.inl (ix.elim (sixFive_stack_preserves_stableInv x y)
        (fun same => sixFive_stack_preserves_stableInv_of_sameSpine same y))
    | swap side => exact swapInv x y (spatialMake_implies_A x mx) (spatialMake_implies_A y my) side live

theorem sixFive_unstable_iff_of_invariant
    (invariant : ∀ {x : Skeleton sixFive}, SpatialMake x → SixFiveStableInv x ∨ SameSpineV3 x)
    (x : Skeleton sixFive) : (SpatialMake x ∧ ¬ Stable x) ↔ SameSpineV3 x := by
  constructor
  · intro ⟨made, unstable⟩
    rcases invariant made with stable | same
    · exact (unstable stable.1).elim
    · exact same
  · intro same
    exact ⟨sameSpineV3_spatialMake same, sameSpineV3_not_stable same⟩

private theorem transport_component_path65 (raw after : Raw 6 Role) {g : Group 6}
    (group : g ∈ adhesionGroups raw 5)
    (preserve : ∀ p ∈ g, p ∈ occupied after 5 ∧ after p = raw p)
    {p q : Site 6} (hp : p ∈ g) (hq : q ∈ g) :
    ConnectedIn (occupied after 5) (connected after) p q := by
  have route := adhesionGroups_connectedIn raw 5 group hp hq
  change Reaches _ _ _ p at route
  induction route with
  | seed _ seed => exact .seed (preserve _ hp).1 seed
  | @step a b live edge tail ih =>
    have hb : b ∈ g := adhesionGroups_closed raw 5 group hp
      (.step (reaches_domain tail) (connected_symmetric raw a b ▸ edge) (.seed live (by simp)))
    exact .step (preserve _ hp).1 (by simpa only [connected, (preserve a hp).2, (preserve b hb).2] using edge) (ih hb)

private theorem reachable_has_support65 (raw : Raw 6 Role) (pins : supportedPins raw 5 = true)
    {g : Group 6} (reached : Reaches (adhesionGroups raw 5) supportEdge
      (fun h => touchesGround h || touchesPin raw h) g) :
    touchesGround g = true ∨ ∃ h ∈ adhesionGroups raw 5, g ≠ h ∧ supports g h = true := by
  cases reached with
  | step _ edge rest =>
    have pieces := Bool.and_eq_true_iff.mp edge
    exact Or.inr ⟨_,reaches_domain rest,bne_iff_ne.mp pieces.1,pieces.2⟩
  | seed gg verdict =>
    rcases Bool.or_eq_true_iff.mp verdict with ground | pin
    · exact Or.inl ground
    · obtain ⟨p,hp,value⟩ := List.any_eq_true.mp pin
      have role := beq_iff_eq.mp value
      by_cases bottom : p.z = 0
      · exact Or.inl (List.any_eq_true.mpr ⟨p,hp,beq_iff_eq.mpr bottom⟩)
      · have live := adhesionGroups_occupied raw 5 gg hp
        have support := List.all_eq_true.mp pins p live
        let b : Site 6 := {p with z := p.z-1}
        have down : raw b ≠ .empty := by simpa [supportedPins,role,bottom,b] using support
        have bLive := (occupied_iff _ _ b).mpr ⟨by have := ((occupied_iff _ _ _).mp live).1; change p.z-1 < 5; omega,down⟩
        obtain ⟨h,hh,hb⟩ := adhesionGroups_cover _ _ bLive
        have ne : g ≠ h := by
          intro equal
          subst h
          have same := pin_connectedIn_eq raw _ role (adhesionGroups_connectedIn raw 5 gg hp hb)
          have rows := congrArg Site.z same
          change p.z = p.z-1 at rows
          omega
        exact Or.inr ⟨h,hh,ne,List.any_eq_true.mpr ⟨p,hp,List.any_eq_true.mpr ⟨b,hb,by simp [b]; omega⟩⟩⟩

/-- If either half is controllable, every unsupported merged group stays inside the other half. -/
theorem sixFive_merge_stableInv_of_one_K (a b : Skeleton sixFive)
    (front : ∀ z q, Side.front.keeps q = false → a z q = .empty)
    (back : ∀ z q, Side.front.keeps q = true → b z q = .empty)
    (invA : SixFiveStableInv a) (invB : SixFiveStableInv b) (one : K a ∨ K b) :
    SixFiveStableInv (mergeHalves a b) := by
  let x := mergeHalves a b
  let out := Grid.raw Role.empty x
  let groups := adhesionGroups out 5
  let part (front : Bool) := if front then a else b
  let raw (front : Bool) := Grid.raw Role.empty (part front)
  have inv (f : Bool) : SixFiveStableInv (part f) := by cases f <;> assumption
  have value (p : Site 6) : out p = raw (Side.front.keeps p.q) p := by
    cases keep : Side.front.keeps p.q <;> simp [out, x, mergeHalves, Grid.raw, raw, part, keep]
  have origin (f : Bool) (p : Site 6) (site : p ∈ occupied (raw f) 5) : Side.front.keeps p.q = f := by
    obtain ⟨bound, live⟩ := (occupied_iff _ _ _).mp site
    have present : part f ⟨p.z,bound⟩ p.q ≠ .empty := by simpa [raw, Grid.raw, bound] using live
    cases f <;> cases keep : Side.front.keeps p.q
    · rfl
    · exact (present (back _ _ keep)).elim
    · exact (present (front _ _ keep)).elim
    · rfl
  have liftSite (f : Bool) (p : Site 6) (site : p ∈ occupied (raw f) 5) :
      p ∈ occupied out 5 ∧ out p = raw f p := by
    have eq := (value p).trans (congrFun (congrArg raw (origin f p site)) p)
    obtain ⟨bound, live⟩ := (occupied_iff _ _ _).mp site
    exact ⟨(occupied_iff _ _ _).mpr ⟨bound, fun h => live (eq.symm.trans h)⟩, eq⟩
  have pullSite (f : Bool) (p : Site 6) (site : p ∈ occupied out 5) (owner : Side.front.keeps p.q = f) :
      p ∈ occupied (raw f) 5 ∧ raw f p = out p := by
    have eq := (value p).trans (congrFun (congrArg raw owner) p)
    obtain ⟨bound, live⟩ := (occupied_iff _ _ _).mp site
    exact ⟨(occupied_iff _ _ _).mpr ⟨bound, fun h => live (eq.trans h)⟩, eq.symm⟩
  have rules : A x := by
    intro q
    cases keep : Side.front.keeps q
    · simpa [x, mergeHalves, keep] using invB.2.1 q
    · simpa [x, mergeHalves, keep] using invA.2.1 q
  have pins := ((admissible_iff_column_rules x).mp rules).1
  let seed := fun h => touchesGround h || touchesPin out h
  have fromWalk {p : Site 6} {g : Group 6} (group : g ∈ groups) (inside : p ∈ g)
      (route : Reaches (occupied out 5) (supportWalk out) (supportSeed out true) p) :
      Reaches groups supportEdge seed g := by
    simpa only [groups, seed, group_support_seed, Bool.true_and] using
      group_reaches_of_walk out 5 (supportSeed out true) route group inside
  obtain ⟨f, hf⟩ : ∃ f : Bool, K (part f) := one.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
  have oldGroup (g : Group 6) (hg : g ∈ groups) (absent : ¬ Reaches groups supportEdge seed g) :
      ∃ h ∈ adhesionGroups (raw (!f)) 5, (∀ p, p ∈ h ↔ p ∈ g) ∧
        ¬ Reaches (adhesionGroups (raw (!f)) 5) supportEdge (fun b => touchesGround b || touchesPin (raw (!f)) b) h := by
    have owner (p : Site 6) (hp : p ∈ g) : Side.front.keeps p.q = !f := by
      have present := adhesionGroups_occupied out 5 hg hp
      have ne : Side.front.keeps p.q ≠ f := by
        intro eq
        exact absent (fromWalk hg hp (controllable_walk_in (part f) hf out 5 (liftSite f) (pullSite f p present eq).1))
      cases f <;> cases keep : Side.front.keeps p.q <;> simp_all
    have pulled (p : Site 6) (hp : p ∈ g) := pullSite (!f) p (adhesionGroups_occupied out 5 hg hp) (owner p hp)
    obtain ⟨p, present, componentEq⟩ := components_seed (occupied out 5) (connected out) hg
    have hp : p ∈ g := componentEq.symm ▸ component_contains_seed _ _ present
    obtain ⟨h,hh,ph⟩ := adhesionGroups_cover (raw (!f)) 5 (pulled p hp).1
    have copied (s : Site 6) (hs : s ∈ h) := liftSite (!f) s (adhesionGroups_occupied _ _ hh hs)
    refine ⟨h,hh,fun q => ⟨?_,?_⟩,?_⟩
    · intro hq
      exact adhesionGroups_closed out 5 hg hp (transport_component_path65 _ _ hh copied hq ph)
    · intro hq
      exact adhesionGroups_closed _ 5 hh ph (transport_component_path65 _ _ hg pulled hq hp)
    · intro route
      apply absent (fromWalk hg hp _)
      exact walk_of_group_reaches _ out 5 5 true (adhesionGroups (raw (!f)) 5) (fun _ t => t)
        (fun _ member s hs => liftSite (!f) s (adhesionGroups_occupied _ _ member hs))
        (by simpa only [group_support_seed,Bool.true_and] using route) ph
  refine ⟨?_,rules,?_⟩
  · apply spatialF_eq_when_all_fixed
    apply stationaryGroups_greatest groups groups (fun _ h => h)
    intro g hg
    by_cases reached : Reaches groups supportEdge seed g
    · exact reachable_has_support65 out pins reached
    obtain ⟨h,hh,member,_⟩ := oldGroup g hg reached
    have fixed : h ∈ stationaryGroups (adhesionGroups (raw (!f)) 5) :=
      stationaryGroups_of_stable (part (!f)) (inv (!f)).1 h hh
    rcases stationaryGroups_supported _ fixed with ground | ⟨j,hj,different,edge⟩
    · obtain ⟨p,hp,floor⟩ := List.any_eq_true.mp ground
      exact Or.inl (List.any_eq_true.mpr ⟨p,(member p).mp hp,floor⟩)
    · obtain ⟨p,hp,v⟩ := List.any_eq_true.mp edge
      obtain ⟨q,hq,below⟩ := List.any_eq_true.mp v
      have jGroup := stationaryGroups_subset _ hj
      have qLive := (liftSite (!f) q (adhesionGroups_occupied _ _ jGroup hq)).1
      obtain ⟨l,hl,ql⟩ := adhesionGroups_cover out 5 qLive
      refine Or.inr ⟨l,hl,?_,List.any_eq_true.mpr ⟨p,(member p).mp hp,List.any_eq_true.mpr ⟨q,ql,below⟩⟩⟩
      intro eq
      exact different (adhesionGroups_eq_of_shared _ _ hh jGroup ((member q).mpr (eq.symm ▸ ql)) hq)
  · dsimp only
    intro g hg absent p hp
    obtain ⟨h,hh,member,unreachable⟩ := oldGroup g hg absent
    have live := adhesionGroups_occupied _ _ hh ((member p).mpr hp)
    have full := (inv (!f)).2.2 h hh unreachable p ((member p).mpr hp)
    have owns := origin (!f) p live
    change x 4 p.q ≠ .empty
    cases f <;> simpa [x, mergeHalves, part, owns] using full

private theorem cut_rules65 (x : Skeleton sixFive) (rules : A x) (side : Side) : A (cut spatial x side) := by
  have ⟨_,pins,_,bridge⟩ := (admissible_iff_column_rules x).mp rules
  have oldFoot : CrystalFoot (Grid.raw .empty x) 5 := by
    obtain ⟨_,pin,lower,_⟩ := (admissible_iff_column_rules x).mp rules
    intro z hz q crystal positive
    cases role : Grid.raw .empty x ⟨z-1,q⟩ with
    | empty => exact Or.inr (Or.inr (lower z hz q crystal positive role))
    | C => exact Or.inl rfl
    | P => exact Or.inr (Or.inl (fun t ht => pin z hz q crystal (z-1) (by omega) role t (by omega)))
    | N => exact Or.inr (Or.inr ⟨z-1,by omega,role,fun s lower upper => by omega⟩)
  have foot := cut_preserves_crystalFoot x side oldFoot
  apply (admissible_iff_column_rules _).mpr
  refine ⟨cut_supports_pins x side,cut_preserves_Q x pins side,?_,cut_preserves_crystalBridge x side bridge pins⟩
  intro z hz q crystal positive gap
  rcases foot z hz q crystal positive with near | full | stop
  · rw [near] at gap; contradiction
  · rw [full (z-1) (by omega)] at gap; contradiction
  · exact stop

private theorem merge_rules65 {a b : Skeleton sixFive} (rulesA : A a) (rulesB : A b) : A (mergeHalves a b) := by
  intro q
  cases keep : Side.front.keeps q
  · simpa [mergeHalves, keep] using rulesB q
  · simpa [mergeHalves, keep] using rulesA q

private theorem split_merge65 (a b : Skeleton sixFive)
    (front : ∀ z q, Side.front.keeps q = false → a z q = .empty)
    (back : ∀ z q, Side.front.keeps q = true → b z q = .empty) :
    stripMask (mergeHalves a b) .front = a ∧ stripMask (mergeHalves a b) .back = b := by
  have opposite : ∀ q : Fin 6, Side.back.keeps q = !(Side.front.keeps q) := by decide
  constructor <;> funext z q
  · cases keep : Side.front.keeps q <;> simp [stripMask, mergeHalves, keep, front]
  · cases keep : Side.front.keeps q <;> simp [stripMask, mergeHalves, opposite, keep, back]

/-- Two halves with matching orientations give a same-spine exchange at seam zero. -/
theorem sixFive_merge_sameSpine (a b : Skeleton sixFive)
    (front : ∀ z q, Side.front.keeps q = false → a z q = .empty)
    (back : ∀ z q, Side.front.keeps q = true → b z q = .empty)
    (spines : (NonKSkeletonLeft65 a ∧ NonKSkeletonLeft65 (rotate b 3)) ∨
      (NonKSkeletonLeft65 (mirror65 a) ∧ NonKSkeletonLeft65 (mirror65 (rotate b 3)))) :
    SameSpineV3 (mergeHalves a b) := by
  refine ⟨0, ?_⟩
  let x := mergeHalves a b
  change (NonKSkeletonLeft65 (stripMask (rotate x 0) .front) ∧
      NonKSkeletonLeft65 (rotate (stripMask (rotate x 0) .back) 3)) ∨
    (NonKSkeletonLeft65 (mirror65 (stripMask (rotate x 0) .front)) ∧
      NonKSkeletonLeft65 (mirror65 (rotate (stripMask (rotate x 0) .back) 3)))
  have zero : rotate x 0 = x := by
    funext z q
    change x z (unturnCol q 0) = x z q
    rw [show ∀ q : Fin 6, unturnCol (c := sixFive) q 0 = q by decide]
  rw [zero, (split_merge65 a b front back).1, (split_merge65 a b front back).2]
  exact spines

private theorem top_nonpin65 {r : Role} (kind : r = .N ∨ r = .C) : r ≠ .empty ∧ r ≠ .P := by
  rcases kind with rfl | rfl <;> decide

/-- In the opposite orientation, both unbroken bands meet the same frame.
    The inner pair at row three remains separate and supports that frame in return. -/
private theorem opposite_spine_geometry65 (x : Skeleton sixFive) (rules : A x)
    (bands : ∀ q : Fin 6, (x 2 q = .N ∨ x 2 q = .C) ∧ (x 4 q = .N ∨ x 4 q = .C))
    (spine : ∀ z : Fin 5, 2 ≤ z.val → x z 0 = .C)
    (otherSpine : x 3 5 = .C) (rowOne : ∀ q, x 1 q = .empty)
    (middle : x 3 1 = .empty ∧ x 3 4 = .empty)
    (inner : ∀ q : Fin 6, q = 2 ∨ q = 3 → (x 3 q = .N ∨ x 3 q = .C) ∧
      (x 3 q = .C → x 2 q = .N ∧ x 4 q = .N)) : SixFiveStableInv x := by
  let raw := Grid.raw Role.empty x
  let groups := adhesionGroups raw 5
  let frame : Site 6 := ⟨2,2⟩
  let block : Site 6 := ⟨3,2⟩
  let cap : Site 6 := ⟨4,2⟩
  let band (z : Fin 5) := z = 2 ∨ z = 4
  have val (z : Fin 5) (q : Fin 6) : raw ⟨z.val,q⟩ = x z q := by simp [raw, Grid.raw, z.isLt]
  have bandKind (z : Fin 5) (hz : band z) (q : Fin 6) : x z q = .N ∨ x z q = .C :=
    hz.elim (fun e => e.symm ▸ (bands q).1) (fun e => e.symm ▸ (bands q).2)
  have live (z : Fin 5) (q : Fin 6) (value : x z q ≠ .empty) : ⟨z.val,q⟩ ∈ occupied raw 5 :=
    (occupied_iff _ _ _).mpr ⟨z.isLt, (val z q).symm ▸ value⟩
  have bandLive (z : Fin 5) (hz : band z) (q : Fin 6) := live z q (top_nonpin65 (bandKind z hz q)).1
  have hBond (z : Fin 5) (p q : Fin 6) (kp : x z p = .N ∨ x z p = .C)
      (kq : x z q = .N ∨ x z q = .C) (adj : ringAdjacent p q = true) :
      connected raw ⟨z.val,p⟩ ⟨z.val,q⟩ = true := by
    have a := top_nonpin65 kp
    have b := top_nonpin65 kq
    simp [connected, val, a.1, a.2, b.1, b.2, adj]
  have along (z : Fin 5) (hz : band z) (q : Fin 6) :
      ConnectedIn (occupied raw 5) (connected raw) ⟨z.val,q⟩ ⟨z.val,0⟩ := by
    suffices step : ∀ j : Nat, ∀ p : Fin 6, p.val = j →
        ConnectedIn (occupied raw 5) (connected raw) ⟨z.val,p⟩ ⟨z.val,0⟩ from step q.val q rfl
    intro j
    induction j with
    | zero =>
      intro p hp
      have eq : p = 0 := Fin.ext hp
      subst p
      exact .seed (bandLive z hz 0) (by simp)
    | succ j ih =>
      intro p hp
      let q' : Fin 6 := ⟨j,by have := p.isLt; omega⟩
      have adj : ringAdjacent p q' = true := by have := p.isLt; simp [ringAdjacent, q', hp]; omega
      exact .step (bandLive z hz p) (hBond z p q' (bandKind z hz p) (bandKind z hz q') adj) (ih q' rfl)
  have flipped {p q : Site 6} (path : ConnectedIn (occupied raw 5) (connected raw) p q) :=
    connectedIn_symm (fun p q h => connected_symmetric raw p q ▸ h) path
  have spineLink (z z' : Fin 5) (hi : 2 ≤ z.val) (hi' : 2 ≤ z'.val) (succ : z.val + 1 = z'.val) :
      ConnectedIn (occupied raw 5) (connected raw) ⟨z.val,0⟩ ⟨z'.val,0⟩ := by
    apply Reaches.step (b := (⟨z'.val,0⟩ : Site 6)) (live z 0 (by rw [spine z hi]; decide))
    · simp [connected, val, spine z hi, spine z' hi', succ]
    · exact .seed (live z' 0 (by rw [spine z' hi']; decide)) (by simp)
  have capToFrame : ConnectedIn (occupied raw 5) (connected raw) cap frame :=
    connectedIn_trans (along 4 (Or.inr rfl) 2)
      (connectedIn_trans (flipped (spineLink 3 4 (by decide) (by decide) rfl))
        (connectedIn_trans (flipped (spineLink 2 3 (by decide) (by decide) rfl)) (flipped (along 2 (.inl rfl) 2))))
  have separated : ¬ ConnectedIn (occupied raw 5) (connected raw) block frame := by
    intro route
    have closed (a b : Site 6) (ina : a.z = 3 ∧ (a.q = 2 ∨ a.q = 3)) (edge : connected raw a b = true) :
        b.z = 3 ∧ (b.q = 2 ∨ b.q = 3) := by
      rcases a with ⟨row,q⟩
      rcases b with ⟨z,s⟩
      rcases ina with ⟨r,which⟩
      change row = 3 at r
      subst row
      change q = 2 ∨ q = 3 at which
      simp only [connected, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at edge
      rcases edge with ⟨⟨⟨atQ,atS⟩,same⟩,next | prev⟩ | ⟨⟨⟨⟨⟨_,present⟩,_⟩,_⟩,level⟩,adj⟩
      · change q = s at same
        subst s
        have h : z = 4 := next.symm
        subst z
        have law := (inner q which).2 ((val 3 q).symm.trans atQ)
        exact (Role.noConfusion (law.2.symm.trans ((val 4 q).symm.trans atS)))
      · change q = s at same
        subst s
        have h : z = 2 := by change z + 1 = 3 at prev; omega
        subst z
        have law := (inner q which).2 ((val 3 q).symm.trans atQ)
        exact (Role.noConfusion (law.1.symm.trans ((val 2 q).symm.trans atS)))
      · change 3 = z at level
        subst z
        have sides : ∀ a b : Fin 6, a = 2 ∨ a = 3 → ringAdjacent a b = true →
            b = 2 ∨ b = 3 ∨ b = 1 ∨ b = 4 := by decide
        rcases sides q s which adj with h | h | h | h
        · exact ⟨rfl,.inl h⟩
        · exact ⟨rfl,.inr h⟩
        · subst s; exact (present ((val 3 1).trans middle.1)).elim
        · subst s; exact (present ((val 3 4).trans middle.2)).elim
    have terminal {p : Site 6} (path : ConnectedIn (occupied raw 5) (connected raw) p frame)
        (inside : p.z = 3 ∧ (p.q = 2 ∨ p.q = 3)) : False := by
      change Reaches _ _ _ p at path
      induction path with
      | seed _ h =>
        have eq : _ = frame := of_decide_eq_true h
        rw [eq] at inside
        exact (by decide : frame.z ≠ 3) inside.1
      | step _ edge _ ih => exact ih (closed _ _ inside edge)
    exact terminal route ⟨rfl,Or.inl rfl⟩
  obtain ⟨f,hf,ff⟩ := adhesionGroups_cover raw 5 (bandLive 2 (.inl rfl) 2)
  obtain ⟨b,hb,bb⟩ := adhesionGroups_cover raw 5 (live 3 2 (top_nonpin65 (inner 2 (.inl rfl)).1).1)
  have apart : b ≠ f := fun eq => separated (adhesionGroups_connectedIn _ _ hf (eq ▸ bb) ff)
  have capIn := adhesionGroups_closed raw 5 hf ff capToFrame
  have fixed : ∀ g ∈ [f,b], g ∈ stationaryGroups groups := by
    apply stationaryGroups_greatest groups [f,b] (by intro g h; simp at h; rcases h with rfl | rfl <;> assumption)
    intro g h
    simp at h
    rcases h with rfl | rfl
    · exact Or.inr ⟨b,by simp,apart.symm,List.any_eq_true.mpr ⟨cap,capIn,List.any_eq_true.mpr ⟨block,bb,by decide⟩⟩⟩
    · exact Or.inr ⟨f,by simp,apart,List.any_eq_true.mpr ⟨block,bb,List.any_eq_true.mpr ⟨frame,ff,by decide⟩⟩⟩
  have fFixed := fixed f (by simp)
  have bFixed := fixed b (by simp)
  refine ⟨?_, rules, ?_⟩
  · apply spatialF_eq_when_all_fixed
    intro g hg
    obtain ⟨p, po, eq⟩ := components_seed (occupied raw 5) (connected raw) hg
    have pg : p ∈ g := eq.symm ▸ component_contains_seed _ _ po
    obtain ⟨bound, present⟩ := (occupied_iff _ _ _).mp po
    by_cases floor : p.z = 0
    · exact stationaryGroups_ground groups hg (List.any_eq_true.mpr ⟨p,pg,beq_iff_eq.mpr floor⟩)
    have notOne : p.z ≠ 1 := by rintro h; cases p; cases h; exact present ((val 1 _).trans (rowOne _))
    by_cases roof : p.z = 3
    · cases p with
      | mk z q =>
        change z = 3 at roof
        subst z
        have columns : ∀ q : Fin 6, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by decide
        rcases columns q with rfl | rfl | rfl | rfl | rfl | rfl
        · have route := connectedIn_trans (flipped (spineLink 2 3 (by decide) (by decide) rfl)) (flipped (along 2 (.inl rfl) 2))
          exact adhesionGroups_eq_of_shared _ _ hf hg (adhesionGroups_closed _ _ hf ff route) pg ▸ fFixed
        · exact (present ((val 3 1).trans middle.1)).elim
        · exact adhesionGroups_eq_of_shared _ _ hb hg bb pg ▸ bFixed
        · have route : ConnectedIn (occupied raw 5) (connected raw) ⟨3,3⟩ block :=
            .step po (hBond 3 3 2 (inner 3 (.inr rfl)).1 (inner 2 (.inl rfl)).1 (by decide)) (.seed (live 3 2 (top_nonpin65 (inner 2 (.inl rfl)).1).1) (by decide))
          exact adhesionGroups_eq_of_shared _ _ hb hg (adhesionGroups_closed _ _ hb bb route) pg ▸ bFixed
        · exact (present ((val 3 4).trans middle.2)).elim
        · have route : ConnectedIn (occupied raw 5) (connected raw) ⟨3,5⟩ ⟨3,0⟩ :=
            .step po (hBond 3 5 0 (Or.inr otherSpine) (Or.inr (spine 3 (by decide))) (by decide))
              (.seed (live 3 0 (by rw [spine 3 (by decide)]; decide)) (by decide))
          have finish := connectedIn_trans route (connectedIn_trans (flipped (spineLink 2 3 (by decide) (by decide) rfl)) (flipped (along 2 (.inl rfl) 2)))
          exact adhesionGroups_eq_of_shared _ _ hf hg (adhesionGroups_closed _ _ hf ff finish) pg ▸ fFixed
    · let z : Fin 5 := ⟨p.z,bound⟩
      have hz : band z := by
        have split : p.z = 2 ∨ p.z = 4 := by omega
        exact split.elim (fun h => .inl (Fin.ext h)) (fun h => .inr (Fin.ext h))
      have path := connectedIn_trans (along z hz p.q) (flipped (along z hz 2))
      have route : ConnectedIn (occupied raw 5) (connected raw) p frame := by
        change ConnectedIn (occupied raw 5) (connected raw) ⟨z.val,p.q⟩ frame
        rcases hz with h | h
        · rw [h] at path ⊢
          exact path
        · rw [h] at path ⊢
          exact connectedIn_trans path capToFrame
      exact adhesionGroups_eq_of_shared _ _ hf hg (adhesionGroups_closed _ _ hf ff route) pg ▸ fFixed
  · dsimp only
    intro g _ _ p _
    exact (top_nonpin65 (bands p.q).2).1

private theorem merge_opposite_spines65 (a b : Skeleton sixFive)
    (left : NonKSkeletonLeft65 a) (right : NonKSkeletonLeft65 (mirror65 (rotate b 3))) (rules : A b) :
    SixFiveStableInv (mergeHalves a b) := by
  let x := mergeHalves a b
  obtain ⟨_,rulesA,⟨a40,a30,a20,a10,_⟩,⟨a31,a11,a41,a21⟩,⟨a12,a42,a32,a22,a32c⟩⟩ := left
  obtain ⟨_,_,⟨b40,b30,b20,b10,_⟩,⟨b31,b11,b41,b21⟩,⟨b12,b42,b32,b22,b32c⟩⟩ := right
  have columns : ∀ q : Fin 6, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by decide
  apply opposite_spine_geometry65 x (merge_rules65 rulesA rules)
  · intro q
    rcases columns q with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨.inr a20,.inr a40⟩
    · exact ⟨a21,a41⟩
    · exact ⟨a22,a42⟩
    · exact ⟨b22,b42⟩
    · exact ⟨b21,b41⟩
    · exact ⟨.inr b20,.inr b40⟩
  · intro z hi
    have levels : ∀ z : Fin 5, 2 ≤ z.val → z = 2 ∨ z = 3 ∨ z = 4 := by decide
    rcases levels z hi with rfl | rfl | rfl <;> assumption
  · exact b30
  · intro q
    rcases columns q with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · exact ⟨a31,b31⟩
  · intro q whereInner
    rcases whereInner with rfl | rfl
    · exact ⟨a32,a32c⟩
    · exact ⟨b32,b32c⟩

private theorem rotate_merge65 (a b : Skeleton sixFive) :
    rotate (mergeHalves a b) 3 = mergeHalves (rotate b 3) (rotate a 3) := by
  have toggle : ∀ q : Fin 6, Side.front.keeps (unturnCol (c := sixFive) q 3) = !Side.front.keeps q := by decide
  funext z q
  change (if Side.front.keeps (unturnCol (c := sixFive) q 3) then a z (unturnCol q 3) else b z (unturnCol q 3)) =
    (if Side.front.keeps q then b z (unturnCol q 3) else a z (unturnCol q 3))
  rw [toggle]
  cases Side.front.keeps q <;> rfl

private theorem rotate_twice65 (x : Skeleton sixFive) : rotate (rotate x 3) 3 = x := by
  rw [rotate_sum65, rotate_mod65 x (3 + 3) 0 (by decide)]
  funext z q
  change x z (unturnCol q 0) = x z q
  rw [show ∀ q : Fin 6, unturnCol (c := sixFive) q 0 = q by decide]

private theorem not_K_nonempty65 {x : Skeleton sixFive} (outside : ¬ K x) : NonemptyGrid spatial x := by
  apply Classical.byContradiction
  intro no
  apply outside
  let raw := Grid.raw Role.empty x
  have empty (p : Site 6) (present : p ∈ occupied raw 5) : False := by
    obtain ⟨bound,value⟩ := (occupied_iff _ _ _).mp present
    exact no ⟨⟨p.z,bound⟩,p.q,by simpa [raw, Grid.raw, bound, spatial] using value⟩
  apply controllable_of_walks x
  · exact List.all_eq_true.mpr (fun p hp => (empty p hp).elim)
  · exact fun p hp => (empty p hp).elim

private theorem cut_front_skeleton65 (x : Skeleton sixFive) (rules : A x)
    (stable : Stable (cut spatial x .front)) (outside : ¬ K (cut spatial x .front)) :
    NonKSkeletonHalf65 (cut spatial x .front) := by
  have blank : ∀ q : Fin 6, 3 ≤ q.val → Side.front.keeps q = false := by decide
  exact sixFive_half_not_K_implies_skeleton _ ⟨not_K_nonempty65 outside,
    fun z q beyond => cut_spatial_confined x .front z q (blank q beyond)⟩
    (cut_rules65 x rules .front) stable outside

private theorem back_skeleton65 (b : Skeleton sixFive) (rules : A b)
    (confined : ∀ z q, Side.back.keeps q = false → b z q = .empty)
    (stable : Stable b) (outside : ¬ K b) : NonKSkeletonHalf65 (rotate b 3) := by
  have rot : ¬ K (rotate b 3) := by
    intro paths
    have back := controllable_rotate _ 3 paths
    rw [rotate_twice65] at back
    exact outside back
  obtain ⟨z,q,live⟩ := not_K_nonempty65 outside
  have half : Half65 (rotate b 3) := by
    refine ⟨⟨z,turnCol q 3,?_⟩,?_⟩
    · change b z (unturnCol (turnCol q 3) 3) ≠ .empty
      rwa [unturn_turn]
    · intro z' q' beyond
      have blank : ∀ q' : Fin 6, 3 ≤ q'.val → Side.back.keeps (unturnCol (c := sixFive) q' 3) = false := by decide
      exact confined z' (unturnCol q' 3) (blank q' beyond)
  exact sixFive_half_not_K_implies_skeleton _ half (fun q' => rules (unturnCol q' 3))
    (stable_rotate65 b 3 stable) rot

private theorem stable_cut_inv65 (x : Skeleton sixFive) (rules : A x) (side : Side)
    (stable : Stable (cut spatial x side)) : SixFiveStableInv (cut spatial x side) := by
  by_cases paths : K (cut spatial x side)
  · exact sixFiveStableInv_of_K _ (cut_rules65 x rules side) paths
  · exact sixFive_cut_stableInv_of_stable x rules side (not_K_nonempty65 paths) stable

/-- The swap classification follows from stability of its two actual cut outputs. -/
theorem sixFive_swap_invariant_of_stable_cuts (x y : Skeleton sixFive) (rulesX : A x) (rulesY : A y)
    (outlet : Side) (stableX : ∀ s, Stable (cut spatial x s)) (stableY : ∀ s, Stable (cut spatial y s)) :
    SixFiveStableInv (swap spatial x y outlet) ∨ SameSpineV3 (swap spatial x y outlet) := by
  have classify (u v : Skeleton sixFive) (rulesU : A u) (rulesV : A v)
      (sf : Stable (cut spatial u .front)) (sb : Stable (cut spatial v .back)) :
      let a := cut spatial u .front
      let b := cut spatial v .back
      SixFiveStableInv (mergeHalves a b) ∨ SameSpineV3 (mergeHalves a b) := by
    let a := cut spatial u .front
    let b := cut spatial v .back
    have front : ∀ z q, Side.front.keeps q = false → a z q = .empty := cut_spatial_confined u .front
    have back : ∀ z q, Side.front.keeps q = true → b z q = .empty := by
      have flip : ∀ q : Fin 6, Side.front.keeps q = true → Side.back.keeps q = false := by decide
      exact fun z q kept => cut_spatial_confined v .back z q (flip q kept)
    by_cases one : K a ∨ K b
    · exact .inl (sixFive_merge_stableInv_of_one_K a b front back
        (stable_cut_inv65 u rulesU .front sf) (stable_cut_inv65 v rulesV .back sb) one)
    have sa : NonKSkeletonHalf65 a := cut_front_skeleton65 u rulesU sf (fun h => one (.inl h))
    have sb : NonKSkeletonHalf65 (rotate b 3) := back_skeleton65 b (cut_rules65 v rulesV .back) (cut_spatial_confined v .back) sb (fun h => one (.inr h))
    rcases sa with left | right <;> rcases sb with left' | right'
    · exact .inr (sixFive_merge_sameSpine a b front back (.inl ⟨left,left'⟩))
    · exact .inl (merge_opposite_spines65 a b left right' (cut_rules65 v rulesV .back))
    · have rotated : SixFiveStableInv (mergeHalves (rotate b 3) (rotate a 3)) := by
        have aRules := cut_rules65 u rulesU .front
        have other : NonKSkeletonLeft65 (mirror65 (rotate (rotate a 3) 3)) := by
          rw [rotate_twice65]
          exact right
        exact merge_opposite_spines65 (rotate b 3) (rotate a 3) left' other (fun q => aRules (unturnCol q 3))
      rw [← rotate_merge65] at rotated
      have inv := sixFiveStableInv_rotate rotated 3
      rw [rotate_twice65] at inv
      exact .inl inv
    · exact .inr (sixFive_merge_sameSpine a b front back (.inr ⟨right,right'⟩))
  cases outlet with
  | front => exact classify x y rulesX rulesY (stableX .front) (stableY .back)
  | back =>
    change SixFiveStableInv (mergeHalves (cut spatial y .front) (cut spatial x .back)) ∨
      SameSpineV3 (mergeHalves (cut spatial y .front) (cut spatial x .back))
    exact classify y x rulesY rulesX (stableY .front) (stableX .back)

/-- To verify stability after settlement, it suffices to check groups containing surviving fixed sites.
    A group made entirely of newly landed material is single-layer and still has its landing support. -/
theorem spatialF_stable_of_fixed_group_support65 (x : Skeleton sixFive)
    (supported : let raw := Grid.raw Role.empty (spatialF x)
      let groups := adhesionGroups raw 5
      ∀ g ∈ groups, (∃ p ∈ g, p ∈ fixedSites x) →
        touchesGround g = true ∨ ∃ h ∈ groups, g ≠ h ∧ supports g h = true) : Stable (spatialF x) := by
  let raw := Grid.raw Role.empty (spatialF x)
  let groups := adhesionGroups raw 5
  apply spatialF_eq_when_all_fixed
  apply stationaryGroups_greatest groups groups (fun _ h => h)
  intro g hg
  by_cases retained : ∃ p ∈ g, p ∈ fixedSites x
  · exact supported g hg retained
  have noCrystal (p : Site 6) (hp : p ∈ g) : raw p ≠ .C := by
    intro crystal
    obtain ⟨s,origin⟩ := spatialF_has_origin x (adhesionGroups_occupied raw 5 hg hp)
    have role := (spatialF_read_origin x origin).2.symm.trans crystal
    have same := settlement_crystal_fixed (Grid.raw .empty x) 5 [] origin role
    obtain ⟨h,hh,sh⟩ := settlement_crystal_group_fixed _ 5 origin role
    have old : s ∈ fixedSites x := List.mem_flatten.mpr ⟨h,hh,sh⟩
    exact retained ⟨p,hp,by simpa only [same] using old⟩
  obtain ⟨p,hp⟩ := adhesionGroup_has_site raw 5 hg
  by_cases ground : p.z = 0
  · exact .inl (List.any_eq_true.mpr ⟨p,hp,beq_iff_eq.mpr ground⟩)
  obtain ⟨u,v,link,vLive,lower,level⟩ := spatialF_moved_support x
    (adhesionGroups_occupied raw 5 hg hp) (Nat.pos_of_ne_zero ground) (fun h => retained ⟨p,hp,h⟩)
  have hu := adhesionGroups_closed raw 5 hg hp
    (connectedIn_symm (fun a b h => connected_symmetric raw a b ▸ h) link)
  obtain ⟨h,hh,hv⟩ := adhesionGroups_cover raw 5 vLive
  refine .inr ⟨h,hh,?_,List.any_eq_true.mpr ⟨u,hu,List.any_eq_true.mpr ⟨v,hv,lower⟩⟩⟩
  intro eq
  have aligned := adhesionGroup_layer_of_no_crystal raw 5 hg noCrystal u hu v (eq.symm ▸ hv)
  have below := beq_iff_eq.mp (Bool.and_eq_true_iff.mp lower).2
  omega

/-- It suffices to preserve fixed support contacts inside groups without a route to ground or a pin. -/
theorem spatialF_stable_of_unmerged_fixed_support65 (x : Skeleton sixFive)
    (separate : let raw := Grid.raw Role.empty x
      let fixed := stationaryGroups (adhesionGroups raw 5)
      let after := Grid.raw Role.empty (spatialF x)
      let groups := adhesionGroups after 5
      ∀ c ∈ groups, ¬ Reaches groups supportEdge (fun g => touchesGround g || touchesPin after g) c →
        ∀ g ∈ fixed, ∀ h ∈ fixed, g ≠ h → ∀ u ∈ g, ∀ v ∈ h,
          u ∈ c → v ∈ c → lowerStep u v = true → False) :
    Stable (spatialF x) := by
  let raw := Grid.raw Role.empty x
  let after := Grid.raw Role.empty (spatialF x)
  let groups := adhesionGroups after 5
  apply spatialF_stable_of_fixed_group_support65
  dsimp only
  intro g hg retained
  by_cases reached : Reaches groups supportEdge (fun h => touchesGround h || touchesPin after h) g
  · exact reachable_has_support65 after (spatialF_supported_pins x) reached
  obtain ⟨p,hp,old⟩ := retained
  obtain ⟨f,hf,pf⟩ := List.mem_flatten.mp old
  have lifted (s : Site 6) (hs : s ∈ f) := spatialF_fixed_site x (List.mem_flatten.mpr ⟨f,hf,hs⟩)
  have keep (s : Site 6) (hs : s ∈ f) : s ∈ g :=
    adhesionGroups_closed after 5 hg hp (transport_component_path65 raw after
      (stationaryGroups_subset _ hf) lifted hs pf)
  rcases stationaryGroups_supported _ hf with ground | ⟨h,hh,different,contact⟩
  · obtain ⟨u,hu,floor⟩ := List.any_eq_true.mp ground
    exact .inl (List.any_eq_true.mpr ⟨u,keep u hu,floor⟩)
  · obtain ⟨u,hu,contacts⟩ := List.any_eq_true.mp contact
    obtain ⟨v,hv,down⟩ := List.any_eq_true.mp contacts
    have live := (spatialF_fixed_site x (List.mem_flatten.mpr ⟨h,hh,hv⟩)).1
    obtain ⟨other,ho,vo⟩ := adhesionGroups_cover after 5 live
    refine .inr ⟨other,ho,?_,List.any_eq_true.mpr ⟨u,keep u hu,List.any_eq_true.mpr ⟨v,vo,down⟩⟩⟩
    intro eq
    exact separate g hg reached f hf h hh different u hu v hv (keep u hu) (eq.symm ▸ vo) down

private def cut_raw65 (x : Skeleton sixFive) (side : Side) : Raw 6 Role :=
  removeBroken (fun p => if side.keeps p.q then Grid.raw .empty x p else .empty)
    (fusionGroups (Grid.raw .empty x) 5)

/-- The retained half after fusion deletion and before any falling blocks move. -/
def sixFiveCutFeed (x : Skeleton sixFive) (side : Side) : Skeleton sixFive :=
  fun z q => cut_raw65 x side ⟨z.val,q⟩

theorem sixFive_cut_eq_spatialF_feed (x : Skeleton sixFive) (side : Side) :
    cut spatial x side = spatialF (sixFiveCutFeed x side) := by
  change collapse sixFive .empty id
    (fun p => if side.keeps p.q then Grid.raw .empty x p else .empty) 5
    (fusionGroups (Grid.raw .empty x) 5) = _
  rw [collapse_spatial_prepared]
  have raw : Grid.raw .empty (sixFiveCutFeed x side) = cut_raw65 x side := by
    funext p
    have out : 5 ≤ p.z → cut_raw65 x side p = .empty := by
      intro high
      have gone : (if side.keeps p.q then Grid.raw Role.empty x p else .empty) = .empty := by
        have fit : ¬ p.z < sixFive.H := Nat.not_lt_of_ge high
        simp [Grid.raw, fit]
      exact (removeBroken_eq_or_empty _ _ _).elim (·.trans gone) id
    by_cases fit : p.z < 5
    · change (if h : p.z < 5 then cut_raw65 x side ⟨p.z,p.q⟩ else .empty) = cut_raw65 x side p
      rw [dite_eq_left fit]
    · change (if h : p.z < 5 then cut_raw65 x side ⟨p.z,p.q⟩ else .empty) = cut_raw65 x side p
      rw [dite_eq_right fit, out (Nat.le_of_not_gt fit)]
  rw [spatialF, raw]
  rfl

/-- A half-cut with no unanchored cycle in its prepared input is stable. -/
theorem sixFive_cut_stable_of_no_cycle (x : Skeleton sixFive) (side : Side)
    (safe : NoSuspendedPinFreeCycle (sixFiveCutFeed x side)) : Stable (cut spatial x side) := by
  rw [sixFive_cut_eq_spatialF_feed]
  exact (settlement_stable_of_no_cycle _ safe).2

theorem sixFive_cut_stableInv_of_no_cycle (x : Skeleton sixFive) (rules : A x) (side : Side)
    (safe : NoSuspendedPinFreeCycle (sixFiveCutFeed x side)) : SixFiveStableInv (cut spatial x side) :=
  stable_cut_inv65 x rules side (sixFive_cut_stable_of_no_cycle x side safe)

/-- Once half-cut stability is available, every make operation belongs to the two classes. -/
theorem sixFive_spatialMake_invariant_of_cut_stable
    (cutStable : ∀ x : Skeleton sixFive, A x → ∀ side, Stable (cut spatial x side))
    {x : Skeleton sixFive} (made : SpatialMake x) : SixFiveStableInv x ∨ SameSpineV3 x :=
  sixFive_spatialMake_invariant_of_cut_swap cutStable
    (fun a b ra rb s _ => sixFive_swap_invariant_of_stable_cuts a b ra rb s (cutStable a ra) (cutStable b rb)) made

theorem sixFive_unstable_iff_of_cut_stable
    (cutStable : ∀ x : Skeleton sixFive, A x → ∀ side, Stable (cut spatial x side))
    (x : Skeleton sixFive) : (SpatialMake x ∧ ¬ Stable x) ↔ SameSpineV3 x :=
  sixFive_unstable_iff_of_invariant (fun {_} => sixFive_spatialMake_invariant_of_cut_stable cutStable) x

theorem sixFive_unstable_make_iff_of_cut_stable
    (cutStable : ∀ x : Skeleton sixFive, A x → ∀ side, Stable (cut spatial x side))
    (x : Shape sixFive) : (Make x ∧ ¬ Stable (erase x)) ↔ SameSpineV3 (erase x) := by
  rw [make_iff_spatialMake, sixFive_unstable_iff_of_cut_stable cutStable]

end TMAM
