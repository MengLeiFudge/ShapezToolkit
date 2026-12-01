import Std

namespace TMAM

/-- A path follows `edge` towards a seed and stays inside the finite domain. -/
inductive Reaches (domain : List α) (edge : α → α → Bool) (seed : α → Bool) : α → Prop where
  | seed {a} : a ∈ domain → seed a = true → Reaches domain edge seed a
  | step {a b} : a ∈ domain → edge a b = true → Reaches domain edge seed b → Reaches domain edge seed a

private def grow [DecidableEq α] (domain : List α) (edge : α → α → Bool) (seen : List α) :=
  domain.filter fun a => decide (a ∈ seen) || seen.any (edge a)

private def growRounds [DecidableEq α] (domain : List α) (edge : α → α → Bool) :
    Nat → List α → List α
  | 0, seen => seen
  | fuel + 1, seen => growRounds domain edge fuel (grow domain edge seen)

def reach [DecidableEq α] (domain : List α) (edge : α → α → Bool) (seed : α → Bool) :=
  growRounds domain edge domain.length (domain.filter seed)

theorem reaches_domain (path : Reaches domain edge seed a) : a ∈ domain := by
  cases path with
  | seed inside _ | step inside _ _ => exact inside

theorem reach_sublist [DecidableEq α] (domain : List α) (edge : α → α → Bool) (seed : α → Bool) :
    List.Sublist (reach domain edge seed) domain := by
  have run (fuel : Nat) (seen : List α) (inside : List.Sublist seen domain) :
      List.Sublist (growRounds domain edge fuel seen) domain := by
    induction fuel generalizing seen with
    | zero => exact inside
    | succ f ih => exact ih _ List.filter_sublist
  exact run _ _ List.filter_sublist

theorem reach_iff [DecidableEq α] (domain : List α) (edge : α → α → Bool) (seed : α → Bool)
    (a : α) : a ∈ reach domain edge seed ↔ Reaches domain edge seed a := by
  have preserves (seen : List α) (inside : List.Sublist seen domain) {v : α} (mem : v ∈ seen) :
      v ∈ grow domain edge seen :=
    List.mem_filter.mpr ⟨inside.subset mem, by simp [mem]⟩
  have growth (predicate : α → Bool) :
      List.Sublist (domain.filter predicate) (grow domain edge (domain.filter predicate)) := by
    have same : (grow domain edge (domain.filter predicate)).filter predicate = domain.filter predicate := by
      unfold grow
      rw [List.filter_filter]
      apply List.filter_congr
      intro v inside
      cases value : predicate v with
      | false => simp [value]
      | true => simp [value, inside]
    exact Eq.subst (motive := fun xs => List.Sublist xs (grow domain edge (domain.filter predicate)))
      same List.filter_sublist
  have converges (fuel : Nat) (predicate : α → Bool)
      (enough : domain.length ≤ fuel + (domain.filter predicate).length) :
      let final := growRounds domain edge fuel (domain.filter predicate)
      grow domain edge final = final := by
    induction fuel generalizing predicate with
    | zero =>
      have same := (List.filter_sublist (p := predicate) (l := domain)).eq_of_length_le (by simpa using enough)
      simp only [growRounds, same, grow]
      apply List.filter_eq_self.mpr
      intro v inside
      simp [inside]
    | succ fuel ih =>
      let before := domain.filter predicate
      let after := grow domain edge before
      by_cases done : after = before
      · have finish (k : Nat) : growRounds domain edge k before = before := by
          induction k with
          | zero => rfl
          | succ k previous =>
            rw [growRounds, show grow domain edge before = before from done]
            exact previous
        change grow domain edge (growRounds domain edge (fuel + 1) before) = _
        rw [finish]
        exact done
      · have sub : List.Sublist before after := growth predicate
        have lengthLt : before.length < after.length := by
          have le := sub.length_le
          have unequal : before.length ≠ after.length := fun h => done (sub.eq_of_length h).symm
          omega
        change domain.length ≤ fuel + 1 + before.length at enough
        have enough' : domain.length ≤ fuel + after.length := by omega
        exact ih _ enough'
  have fixed : grow domain edge (reach domain edge seed) = reach domain edge seed :=
    converges domain.length seed (by omega)
  have retain (fuel : Nat) (seen : List α) (inside : List.Sublist seen domain) {v : α} (mem : v ∈ seen) :
      v ∈ growRounds domain edge fuel seen := by
    induction fuel generalizing seen with
    | zero => exact mem
    | succ f ih => exact ih _ List.filter_sublist (preserves seen inside mem)
  constructor
  · have sound (fuel : Nat) (seen : List α) (valid : ∀ v ∈ seen, Reaches domain edge seed v) :
        ∀ v ∈ growRounds domain edge fuel seen, Reaches domain edge seed v := by
      induction fuel generalizing seen with
      | zero => exact valid
      | succ f ih =>
        apply ih
        intro v hv
        obtain ⟨inside, found⟩ := List.mem_filter.mp hv
        rcases Bool.or_eq_true_iff.mp found with old | next
        · exact valid v (by simpa using old)
        · obtain ⟨u, hu, adjacent⟩ := List.any_eq_true.mp next
          exact .step inside adjacent (valid u hu)
    exact sound _ _ (fun _ h => .seed (List.mem_filter.mp h).1 (List.mem_filter.mp h).2) a
  · intro path
    induction path with
    | seed inside accepted => exact retain _ _ List.filter_sublist (List.mem_filter.mpr ⟨inside, accepted⟩)
    | step inside adjacent _ ih =>
      rw [← fixed]
      exact List.mem_filter.mpr ⟨inside, Bool.or_eq_true_iff.mpr
        (Or.inr (List.any_eq_true.mpr ⟨_, ih, adjacent⟩))⟩

theorem reach_canonical [DecidableEq α] (domain : List α) (edge : α → α → Bool)
    (seed : α → Bool) : reach domain edge seed = domain.filter (fun v => decide (v ∈ reach domain edge seed)) := by
  have run (fuel : Nat) (pred : α → Bool) :
      ∃ final, growRounds domain edge fuel (domain.filter pred) = domain.filter final := by
    induction fuel generalizing pred with
    | zero => exact ⟨pred, rfl⟩
    | succ f ih => exact ih _
  obtain ⟨predicate, eq⟩ := run domain.length seed
  change reach domain edge seed = domain.filter predicate at eq
  rw [eq]
  apply List.filter_congr
  intro v inside
  simp [inside]

theorem reach_eq_domain_of_all [DecidableEq α] (domain : List α) (edge : α → α → Bool)
    (seed : α → Bool) (paths : ∀ v ∈ domain, Reaches domain edge seed v) :
    reach domain edge seed = domain := by
  rw [reach_canonical]
  apply List.filter_eq_self.mpr
  intro v inside
  exact decide_eq_true ((reach_iff domain edge seed v).mpr (paths v inside))

def ConnectedIn [DecidableEq α] (domain : List α) (edge : α → α → Bool) (a b : α) : Prop :=
  Reaches domain edge (fun v => decide (v = b)) a

theorem connectedIn_trans [DecidableEq α] {domain : List α} {edge : α → α → Bool}
    {a b c : α} (ab : ConnectedIn domain edge a b) (bc : ConnectedIn domain edge b c) :
    ConnectedIn domain edge a c := by
  unfold ConnectedIn at ab bc ⊢
  induction ab with
  | seed inside equal =>
    have same := of_decide_eq_true equal
    exact same.symm ▸ bc
  | step inside link _ previous => exact .step inside link previous

theorem connectedIn_symm [DecidableEq α] {domain : List α} {edge : α → α → Bool}
    (symmetric : ∀ a b, edge a b = true → edge b a = true) {a b : α}
    (ab : ConnectedIn domain edge a b) : ConnectedIn domain edge b a := by
  unfold ConnectedIn at ab ⊢
  induction ab with
  | seed inside equal =>
    have same := of_decide_eq_true equal
    subst b
    exact .seed inside (by simp)
  | @step u v inside link tail opposite =>
    have vu : ConnectedIn domain edge v u :=
      .step (reaches_domain tail) (symmetric u v link) (.seed inside (by simp))
    exact connectedIn_trans opposite vu

theorem reaches_map (source : List α) (to : List β) (edge : α → α → Bool)
    (next : β → β → Bool) (seed : α → Bool) (target : β → Bool) (f : α → β)
    (mem : ∀ a ∈ source, f a ∈ to)
    (step : ∀ a ∈ source, ∀ b ∈ source, edge a b = true → next (f a) (f b) = true)
    (finish : ∀ a ∈ source, seed a = true → Reaches to next target (f a))
    {a : α} (path : Reaches source edge seed a) : Reaches to next target (f a) := by
  induction path with
  | seed inside accepted => exact finish _ inside accepted
  | step inside link tail ih =>
    exact .step (mem _ inside) (step _ inside _ (reaches_domain tail) link) ih

end TMAM
