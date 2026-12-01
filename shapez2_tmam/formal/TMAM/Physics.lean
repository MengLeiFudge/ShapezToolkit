import TMAM.Core
import TMAM.Reach

namespace TMAM

abbrev Group (n : Nat) := List (Site n)

def occupied (x : Raw n Role) (height : Nat) : List (Site n) :=
  (sites n height).filter fun p => x p != .empty

private def component (domain : Group n) (edge : Site n → Site n → Bool)
    (seed : Site n) : Group n :=
  reach domain edge (fun p => decide (p = seed))

private def components (domain : Group n) (edge : Site n → Site n → Bool) : List (Group n) :=
  domain.foldl (fun groups seed =>
    if groups.any (·.contains seed) then groups else groups ++ [component domain edge seed]) []

def adhesionGroups (x : Raw n Role) (height : Nat) : List (Group n) :=
  components (occupied x height) (connected x)

def fusionGroups (x : Raw n Role) (height : Nat) : List (Group n) :=
  components ((sites n height).filter fun p => x p == .C) (fused x)

def supports (upper lower : Group n) : Bool :=
  upper.any fun u => lower.any fun l => u.q == l.q && u.z == l.z + 1

def touchesGround (group : Group n) : Bool := group.any (·.z == 0)

private def prune (active : List (Group n)) : List (Group n) :=
  active.filter fun g => touchesGround g || active.any fun h => g != h && supports g h

private def pruneRounds : Nat → List (Group n) → List (Group n)
  | 0, groups => groups
  | fuel + 1, groups => pruneRounds fuel (prune groups)

def stationaryGroups (groups : List (Group n)) : List (Group n) :=
  pruneRounds groups.length groups

def removeBroken (x : Raw n Role) (originalFusion : List (Group n)) : Raw n Role :=
  let broken := originalFusion.filter fun g => g.any fun p => x p == .empty
  fun p => if broken.any (·.contains p) then .empty else x p

private def landingHeight (block fixed : Group n) (placed : List (Site n × Site n))
    (source : Nat) : Nat :=
  let blockers := fixed.filter (·.z < source) ++
    (placed.filter (fun origin => origin.2.z < source)).map Prod.fst
  blockers.foldl (fun top p =>
    if block.any (·.q == p.q) then max top (p.z + 1) else top) 0

private def land (fixed : Group n) (placed : List (Site n × Site n))
    (block : Group n) : List (Site n × Site n) :=
  match block with
  | [] => placed
  | first :: _ =>
    let landing := landingHeight block fixed placed first.z
    placed ++ block.map fun p => (⟨landing, p.q⟩, p)

private def movingLayers (live : Raw n Role) (height : Nat) (fixed : Group n) : List (Group n) :=
  let moving := (occupied live height).filter fun p => !fixed.contains p && live p != .C
  (List.range height).flatMap fun z =>
    components (moving.filter (·.z == z)) (connected live)

/-- Settlement picks source sites. Label transfer then reads each source once. -/
def settlement (raw : Raw n Role) (height : Nat) (originalFusion : List (Group n)) :
    List (Site n × Site n) :=
  let live := removeBroken raw originalFusion
  let fixed := (stationaryGroups (adhesionGroups live height)).flatten
  (fixed.map fun p => (p, p)) ++ (movingLayers live height fixed).foldl (land fixed) []

def select (empty : α) (x : Raw n α) (origins : List (Site n × Site n)) (p : Site n) : α :=
  match origins.find? (fun entry => entry.1 == p) with
  | none => empty
  | some entry => x entry.2

def collapse (c : Config) (empty : α) (role : α → Role) (x : Raw c.n α)
    (height : Nat) (originalFusion : List (Group c.n) := []) : Grid c α :=
  let origins := settlement (fun p => role (x p)) height originalFusion
  fun z q => select empty x origins ⟨z.val, q⟩

theorem collapse_erase (c : Config) (x : Raw c.n Cell) (height : Nat)
    (originalFusion : List (Group c.n)) :
    erase (collapse c .empty Cell.role x height originalFusion) =
      collapse c .empty id (fun p => (x p).role) height originalFusion := by
  funext z q
  simp only [erase, collapse, id]
  unfold select
  split <;> rfl

def F (x : Shape c) : Shape c := collapse c .empty Cell.role (Grid.raw .empty x) c.H

def spatialF (x : Skeleton c) : Skeleton c := collapse c .empty id (Grid.raw .empty x) c.H

theorem erase_F (x : Shape c) : erase (F x) = spatialF (erase x) := by
  rw [F, collapse_erase, spatialF]
  congr 1
  funext p
  exact erase_raw x p

theorem component_subset (domain : Group n) (edge : Site n → Site n → Bool)
    {seed p : Site n} (_seedMem : seed ∈ domain) (mem : p ∈ component domain edge seed) :
    p ∈ domain := (reach_sublist domain edge _).subset mem

theorem components_subset (domain : Group n) (edge : Site n → Site n → Bool)
    {g : Group n} {p : Site n} (groupMem : g ∈ components domain edge) (mem : p ∈ g) :
    p ∈ domain := by
  have run (seeds : Group n) (groups : List (Group n))
      (insideSeeds : ∀ v ∈ seeds, v ∈ domain)
      (insideGroups : ∀ a ∈ groups, ∀ v ∈ a, v ∈ domain) :
      ∀ a ∈ seeds.foldl (fun acc seed =>
        if acc.any (·.contains seed) then acc else acc ++ [component domain edge seed]) groups,
        ∀ v ∈ a, v ∈ domain := by
    induction seeds generalizing groups with
    | nil => exact insideGroups
    | cons seed rest ih =>
      simp only [List.foldl_cons]
      refine ih _ (fun v h => insideSeeds v (List.mem_cons_of_mem _ h)) ?_
      split
      · exact insideGroups
      · intro a ha v hv
        rw [List.mem_append, List.mem_singleton] at ha
        rcases ha with old | rfl
        · exact insideGroups a old v hv
        · exact component_subset domain edge (insideSeeds seed (by simp)) hv
  exact run domain [] (fun _ h => h) (by simp) g groupMem p mem

theorem adhesionGroups_occupied (raw : Raw n Role) (height : Nat)
    {g : Group n} {p : Site n} (groupMem : g ∈ adhesionGroups raw height) (mem : p ∈ g) :
    p ∈ occupied raw height := components_subset _ _ groupMem mem

theorem stationaryGroups_subset (groups : List (Group n)) {g : Group n}
    (mem : g ∈ stationaryGroups groups) : g ∈ groups := by
  have run (fuel : Nat) (start : List (Group n)) : g ∈ pruneRounds fuel start → g ∈ start := by
    induction fuel generalizing start with
    | zero => exact id
    | succ fuel ih =>
      intro h
      exact (List.mem_filter.mp (ih (prune start) h)).1
  exact run _ _ mem

theorem stationaryGroups_greatest (groups closed : List (Group n))
    (inside : ∀ g ∈ closed, g ∈ groups)
    (supported : ∀ g ∈ closed, touchesGround g = true ∨
      ∃ h ∈ closed, g ≠ h ∧ supports g h = true) :
    ∀ g ∈ closed, g ∈ stationaryGroups groups := by
  have run (fuel : Nat) (start : List (Group n)) (includes : ∀ g ∈ closed, g ∈ start) :
      ∀ g ∈ closed, g ∈ pruneRounds fuel start := by
    induction fuel generalizing start with
    | zero => exact includes
    | succ fuel ih =>
      apply ih (prune start)
      intro g hg
      apply List.mem_filter.mpr
      refine ⟨includes g hg, ?_⟩
      rcases supported g hg with ground | ⟨h, hh, apart, edge⟩
      · simp [ground]
      · exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr
          ⟨h, includes h hh, by simp [apart, edge]⟩))
  exact run _ _ inside

theorem stationaryGroups_supported (groups : List (Group n)) {g : Group n}
    (mem : g ∈ stationaryGroups groups) : touchesGround g = true ∨
      ∃ h ∈ stationaryGroups groups, g ≠ h ∧ supports g h = true := by
  have run (fuel : Nat) (start : List (Group n)) (enough : start.length ≤ fuel) :
      prune (pruneRounds fuel start) = pruneRounds fuel start := by
    induction fuel generalizing start with
    | zero =>
      have empty : start = [] := List.length_eq_zero_iff.mp (by omega)
      simp [empty, pruneRounds, prune]
    | succ fuel ih =>
      by_cases done : prune start = start
      · have finish (moves : Nat) : pruneRounds moves start = start := by
          induction moves with
          | zero => rfl
          | succ m previous => simpa only [pruneRounds, done] using previous
        rw [finish, done]
      · have sub : List.Sublist (prune start) start := List.filter_sublist
        have strict : (prune start).length < start.length := by
          have le := sub.length_le
          have ne : (prune start).length ≠ start.length := fun h => done (sub.eq_of_length h)
          omega
        exact ih (prune start) (by omega)
  have same : prune (stationaryGroups groups) = stationaryGroups groups := run _ _ (Nat.le_refl _)
  have survived : g ∈ prune (stationaryGroups groups) := same.symm ▸ mem
  have support := (List.mem_filter.mp survived).2
  rcases Bool.or_eq_true_iff.mp support with ground | blocked
  · exact Or.inl ground
  · obtain ⟨h, hh, edge⟩ := List.any_eq_true.mp blocked
    exact Or.inr ⟨h, hh, by simpa using edge⟩

theorem stationaryGroups_ground (groups : List (Group n)) {g : Group n}
    (mem : g ∈ groups) (ground : touchesGround g = true) : g ∈ stationaryGroups groups := by
  apply stationaryGroups_greatest groups [g] _ _ g (by simp)
  · intro h hh
    simpa [List.mem_singleton.mp hh] using mem
  · intro h hh
    exact Or.inl (List.mem_singleton.mp hh ▸ ground)

theorem land_source (fixed : Group n) (placed : List (Site n × Site n)) (block : Group n)
    {dest src : Site n} (mem : (dest, src) ∈ land fixed placed block) :
    (dest, src) ∈ placed ∨ (src ∈ block ∧ dest.q = src.q) := by
  cases block with
  | nil => exact Or.inl mem
  | cons p rest =>
    simp only [land, List.mem_append, List.mem_map] at mem
    rcases mem with old | ⟨a, ha, he⟩
    · exact Or.inl old
    · cases he
      exact Or.inr ⟨ha, rfl⟩

theorem landing_source (fixed : Group n) (blocks : List (Group n))
    (placed : List (Site n × Site n)) {dest src : Site n}
    (mem : (dest, src) ∈ blocks.foldl (land fixed) placed) :
    (dest, src) ∈ placed ∨ (dest.q = src.q ∧ ∃ g ∈ blocks, src ∈ g) := by
  induction blocks generalizing placed with
  | nil => exact Or.inl mem
  | cons block rest ih =>
    rcases ih (land fixed placed block) mem with old | ⟨same, g, hg, hs⟩
    · rcases land_source fixed placed block old with prior | ⟨hs, same⟩
      · exact Or.inl prior
      · exact Or.inr ⟨same, block, by simp, hs⟩
    · exact Or.inr ⟨same, g, List.mem_cons_of_mem _ hg, hs⟩

theorem movingLayers_member (live : Raw n Role) (height : Nat) (fixed : Group n)
    {g : Group n} (hg : g ∈ movingLayers live height fixed) :
    ∃ z < height, ∀ p ∈ g, p.z = z ∧
      p ∈ (occupied live height).filter (fun p => !fixed.contains p && live p != .C) := by
  unfold movingLayers at hg
  obtain ⟨z, hz, group⟩ := List.mem_flatMap.mp hg
  refine ⟨z, List.mem_range.mp hz, fun p hp => ?_⟩
  have member := List.mem_filter.mp (components_subset _ _ group hp)
  exact ⟨by simpa using member.2, member.1⟩

theorem settlement_source (raw : Raw n Role) (height : Nat) (fusion : List (Group n))
    {dest src : Site n} (mem : (dest, src) ∈ settlement raw height fusion) :
    dest = src ∨ (dest.q = src.q ∧ raw src ≠ .C) := by
  unfold settlement at mem
  rw [List.mem_append, List.mem_map] at mem
  rcases mem with ⟨p, _, he⟩ | mem
  · cases he
    exact Or.inl rfl
  · rcases landing_source _ _ [] mem with impossible | ⟨same, g, hg, hs⟩
    · simp at impossible
    · obtain ⟨_, _, layer⟩ := movingLayers_member _ _ _ hg
      have member := (layer src hs).2
      have nonempty := (List.mem_filter.mp (List.mem_filter.mp member).1).2
      have notCrystal := (List.mem_filter.mp member).2
      rw [Bool.and_eq_true] at notCrystal
      generalize live : removeBroken raw fusion src = role at nonempty notCrystal
      unfold removeBroken at live
      split at live
      · subst role
        simp at nonempty
      · subst role
        exact Or.inr ⟨same, by simpa using notCrystal.2⟩

theorem settlement_column (raw : Raw n Role) (height : Nat) (fusion : List (Group n))
    {dest src : Site n} (mem : (dest, src) ∈ settlement raw height fusion) : dest.q = src.q := by
  exact (settlement_source raw height fusion mem).elim (congrArg Site.q) And.left

theorem settlement_crystal_fixed (raw : Raw n Role) (height : Nat) (fusion : List (Group n))
    {dest src : Site n} (mem : (dest, src) ∈ settlement raw height fusion)
    (crystal : raw src = .C) : dest = src := by
  rcases settlement_source raw height fusion mem with fixed | ⟨_, h⟩
  · exact fixed
  · exact False.elim (h crystal)

theorem select_origin (empty : α) (x : Raw n α) (origins : List (Site n × Site n))
    {p : Site n} (nonempty : select empty x origins p ≠ empty) :
    ∃ src, (p, src) ∈ origins ∧ select empty x origins p = x src := by
  unfold select at nonempty ⊢
  cases found : origins.find? (fun entry => entry.1 == p) with
  | none => exact False.elim (nonempty (by rw [found]))
  | some entry =>
    have mem := List.mem_of_find?_eq_some found
    have destination : entry.1 = p := by
      simpa using List.find?_some found
    exact ⟨entry.2, by simpa [← destination] using mem, by rfl⟩

theorem landingHeight_bound (block fixed : Group n) (placed : List (Site n × Site n))
    (source : Nat) (bounded : ∀ o ∈ placed, o.1.z ≤ o.2.z) :
    landingHeight block fixed placed source ≤ source := by
  have run (blockers : Group n) (top : Nat) (boundTop : top ≤ source)
      (boundBlockers : ∀ p ∈ blockers, p.z < source) :
      blockers.foldl (fun top p =>
        if block.any (·.q == p.q) then max top (p.z + 1) else top) top ≤ source := by
    induction blockers generalizing top with
    | nil => exact boundTop
    | cons p rest ih =>
      simp only [List.foldl_cons]
      apply ih _ _ (fun q h => boundBlockers q (List.mem_cons_of_mem _ h))
      split
      · exact Nat.max_le_of_le_of_le boundTop (Nat.succ_le_of_lt (boundBlockers p (by simp)))
      · exact boundTop
  apply run _ 0 (Nat.zero_le _)
  intro p hp
  simp only [List.mem_append, List.mem_filter, List.mem_map, decide_eq_true_eq] at hp
  rcases hp with ⟨_, lower⟩ | ⟨origin, ⟨mem, lower⟩, rfl⟩
  · exact lower
  · exact Nat.lt_of_le_of_lt (bounded origin mem) lower

theorem land_bounded (fixed : Group n) (placed : List (Site n × Site n)) (block : Group n)
    (bounded : ∀ o ∈ placed, o.1.z ≤ o.2.z)
    (layer : ∀ a ∈ block, ∀ b ∈ block, a.z = b.z) :
    ∀ o ∈ land fixed placed block, o.1.z ≤ o.2.z := by
  cases block with
  | nil => exact bounded
  | cons p rest =>
    intro origin mem
    simp only [land, List.mem_append, List.mem_map] at mem
    rcases mem with old | ⟨src, hs, rfl⟩
    · exact bounded origin old
    · rw [← layer p (by simp) src hs]
      exact landingHeight_bound _ _ _ _ bounded

theorem settlement_nonascending (raw : Raw n Role) (height : Nat) (fusion : List (Group n))
    {dest src : Site n} (mem : (dest, src) ∈ settlement raw height fusion) : dest.z ≤ src.z := by
  have run (fixed : Group n) (blocks : List (Group n)) (placed : List (Site n × Site n))
      (bounded : ∀ o ∈ placed, o.1.z ≤ o.2.z)
      (layers : ∀ g ∈ blocks, ∀ a ∈ g, ∀ b ∈ g, a.z = b.z) :
      ∀ o ∈ blocks.foldl (land fixed) placed, o.1.z ≤ o.2.z := by
    induction blocks generalizing placed with
    | nil => exact bounded
    | cons g rest ih =>
      exact ih _ (land_bounded _ _ _ bounded (layers g (by simp)))
        (fun g hg => layers g (List.mem_cons_of_mem _ hg))
  unfold settlement at mem
  rw [List.mem_append, List.mem_map] at mem
  rcases mem with ⟨p, _, he⟩ | moved
  · cases he
    exact Nat.le_refl _
  · apply run _ _ [] (by simp) _ (dest, src) moved
    intro g hg a ha b hb
    obtain ⟨_, _, layer⟩ := movingLayers_member _ _ _ hg
    exact (layer a ha).1.trans (layer b hb).1.symm

theorem landingHeight_above (block fixed : Group n) (placed : List (Site n × Site n))
    (source : Nat) (p cell : Site n) (same : p.q = cell.q) (inBlock : cell ∈ block)
    (blocker : (p ∈ fixed ∧ p.z < source) ∨
      ∃ old ∈ placed, old.1 = p ∧ old.2.z < source) :
    p.z < landingHeight block fixed placed source := by
  have matching : block.any (·.q == p.q) = true := by
    apply List.any_eq_true.mpr
    exact ⟨cell, inBlock, by simpa using same.symm⟩
  have stepLe (top : Nat) (v : Site n) :
      top ≤ (if block.any (·.q == v.q) then max top (v.z + 1) else top) := by
    split
    · exact Nat.le_max_left _ _
    · exact Nat.le_refl _
  have run (blockers : Group n) (top : Nat) :
      top ≤ blockers.foldl (fun top v =>
        if block.any (·.q == v.q) then max top (v.z + 1) else top) top := by
    induction blockers generalizing top with
    | nil => exact Nat.le_refl _
    | cons v rest ih => exact Nat.le_trans (stepLe top v) (ih _)
  have locate (blockers : Group n) (mem : p ∈ blockers) (top : Nat) :
      p.z < blockers.foldl (fun top v =>
        if block.any (·.q == v.q) then max top (v.z + 1) else top) top := by
    induction blockers generalizing top with
    | nil => simp at mem
    | cons v rest ih =>
      rcases List.mem_cons.mp mem with rfl | h
      · simp only [List.foldl_cons, matching, ite_true]
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_max_right _ _) (run _ _))
      · exact ih h _
  apply locate _ _ 0
  rcases blocker with ⟨mem, lower⟩ | ⟨old, mem, rfl, lower⟩
  · exact List.mem_append_left _ (List.mem_filter.mpr ⟨mem, by simpa using lower⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨old,
      List.mem_filter.mpr ⟨mem, by simpa using lower⟩, rfl⟩)

theorem movingLayers_ordered (live : Raw n Role) (height : Nat) (fixed : Group n) :
    (movingLayers live height fixed).Pairwise (fun a b => ∀ p ∈ a, ∀ q ∈ b, p.z ≤ q.z) := by
  unfold movingLayers
  rw [List.pairwise_flatMap]
  have row {z : Nat} {g : Group n} {p : Site n} (good : g ∈ components
      (((occupied live height).filter fun p => !fixed.contains p && live p != .C).filter (·.z == z))
      (connected live)) (mem : p ∈ g) : p.z = z := by
    simpa using (List.mem_filter.mp (components_subset _ _ good mem)).2
  constructor
  · intro z _
    apply List.pairwise_of_forall_mem_list
    intro a ha b hb p hp q hq
    rw [row ha hp, row hb hq]
    exact Nat.le_refl _
  · refine List.pairwise_le_range.imp ?_
    intro x y le a ha b hb p hp q hq
    simpa only [row ha hp, row hb hq] using le

def ColumnOrder (origins : List (Site n × Site n)) : Prop :=
  ∀ a ∈ origins, ∀ b ∈ origins, a.2.q = b.2.q → a.2.z < b.2.z → a.1.z < b.1.z

theorem land_ordered (fixed : Group n) (block : Group n) (placed : List (Site n × Site n))
    (ordered : ColumnOrder placed) (columns : ∀ o ∈ placed, o.1.q = o.2.q)
    (before : ∀ o ∈ placed, ∀ p ∈ block, o.2.z ≤ p.z)
    (sameLayer : ∀ p ∈ block, ∀ q ∈ block, p.z = q.z) :
    ColumnOrder (land fixed placed block) := by
  cases block with
  | nil => exact ordered
  | cons head rest =>
    intro a ha b hb same below
    simp only [land, List.mem_append, List.mem_map] at ha hb
    rcases ha with oldA | ⟨a', ha', rfl⟩ <;> rcases hb with oldB | ⟨b', hb', rfl⟩
    · exact ordered a oldA b oldB same below
    · have sameCol : a.1.q = b'.q := (columns a oldA).trans same
      have earlier : a.2.z < head.z := by
        rw [sameLayer head (by simp) b' hb']
        exact below
      exact landingHeight_above _ _ _ _ _ _ sameCol hb' (Or.inr ⟨a, oldA, rfl, earlier⟩)
    · exact False.elim (Nat.not_lt_of_ge (before b oldB a' ha') below)
    · exact False.elim (Nat.ne_of_lt below (sameLayer a' ha' b' hb'))

theorem lands_ordered (fixed : Group n) (blocks : List (Group n))
    (chronological : blocks.Pairwise (fun a b => ∀ p ∈ a, ∀ q ∈ b, p.z ≤ q.z))
    (layers : ∀ g ∈ blocks, ∀ a ∈ g, ∀ b ∈ g, a.z = b.z) :
    ColumnOrder (blocks.foldl (land fixed) []) := by
  have run (blocks : List (Group n)) (placed : List (Site n × Site n))
      (chronological : blocks.Pairwise (fun a b => ∀ p ∈ a, ∀ q ∈ b, p.z ≤ q.z))
      (layers : ∀ g ∈ blocks, ∀ a ∈ g, ∀ b ∈ g, a.z = b.z)
      (ordered : ColumnOrder placed) (columns : ∀ o ∈ placed, o.1.q = o.2.q)
      (earlier : ∀ o ∈ placed, ∀ b ∈ blocks, ∀ p ∈ b, o.2.z ≤ p.z) :
      ColumnOrder (blocks.foldl (land fixed) placed) := by
    induction blocks generalizing placed with
    | nil => exact ordered
    | cons g rest ih =>
      have headBefore := (List.pairwise_cons.mp chronological).1
      apply ih (land fixed placed g) (List.pairwise_cons.mp chronological).2
        (fun b hb => layers b (List.mem_cons_of_mem _ hb))
        (land_ordered _ _ _ ordered columns (fun o ho => earlier o ho g (by simp))
          (layers g (by simp)))
      · intro ⟨dest, src⟩ hm
        rcases land_source fixed placed g hm with previous | ⟨_, col⟩
        · exact columns (dest, src) previous
        · exact col
      · intro ⟨dest, src⟩ hm b hb p hp
        rcases land_source fixed placed g hm with previous | ⟨inGroup, _⟩
        · exact earlier (dest, src) previous b (List.mem_cons_of_mem _ hb) p hp
        · exact headBefore b hb src inGroup p hp
  exact run blocks [] chronological layers (by simp [ColumnOrder]) (by simp) (by simp)

theorem lands_above_fixed (fixed : Group n) (blocks : List (Group n))
    (layers : ∀ g ∈ blocks, ∀ a ∈ g, ∀ b ∈ g, a.z = b.z)
    {dest src p : Site n} (mem : (dest, src) ∈ blocks.foldl (land fixed) [])
    (fixedMem : p ∈ fixed) (same : p.q = src.q) (lower : p.z < src.z) : p.z < dest.z := by
  have run (blocks : List (Group n)) (placed : List (Site n × Site n))
      (layers : ∀ g ∈ blocks, ∀ a ∈ g, ∀ b ∈ g, a.z = b.z)
      (prior : (dest, src) ∈ placed → p.z < dest.z) :
      (dest, src) ∈ blocks.foldl (land fixed) placed → p.z < dest.z := by
    induction blocks generalizing placed with
    | nil => exact prior
    | cons g rest ih =>
      apply ih (land fixed placed g) (fun g hg => layers g (List.mem_cons_of_mem _ hg))
      intro atStep
      cases g with
      | nil => exact prior atStep
      | cons head tail =>
        simp only [land, List.mem_append, List.mem_map] at atStep
        rcases atStep with old | ⟨v, hv, equal⟩
        · exact prior old
        · cases equal
          have underHead : p.z < head.z := by
            rw [layers (head :: tail) (by simp) head (by simp) src hv]
            exact lower
          exact landingHeight_above _ _ _ _ _ _ same hv (Or.inl ⟨fixedMem, underHead⟩)
  exact run blocks [] layers (by simp) mem

theorem settlement_ordered (raw : Raw n Role) (height : Nat) (fusion : List (Group n)) :
    ColumnOrder (settlement raw height fusion) := by
  let live := removeBroken raw fusion
  let fixed := (stationaryGroups (adhesionGroups live height)).flatten
  let blocks := movingLayers live height fixed
  have layers : ∀ g ∈ blocks, ∀ a ∈ g, ∀ b ∈ g, a.z = b.z := by
    intro g hg a ha b hb
    obtain ⟨_, _, layer⟩ := movingLayers_member _ _ _ hg
    exact (layer a ha).1.trans (layer b hb).1.symm
  intro ⟨destA, srcA⟩ ha ⟨destB, srcB⟩ hb same lower
  change (destA, srcA) ∈ fixed.map (fun p => (p, p)) ++ blocks.foldl (land fixed) [] at ha
  change (destB, srcB) ∈ fixed.map (fun p => (p, p)) ++ blocks.foldl (land fixed) [] at hb
  simp only [List.mem_append, List.mem_map] at ha hb
  rcases ha with ⟨a, fixedA, equalA⟩ | movingA <;> rcases hb with ⟨b, _, equalB⟩ | movingB
  · cases equalA
    cases equalB
    exact lower
  · cases equalA
    exact lands_above_fixed fixed blocks layers movingB fixedA same lower
  · cases equalB
    exact Nat.lt_of_le_of_lt (settlement_nonascending raw height fusion (by
      change (destA, srcA) ∈ fixed.map (fun p => (p, p)) ++ blocks.foldl (land fixed) []
      exact List.mem_append_right _ movingA)) lower
  · exact lands_ordered fixed blocks (movingLayers_ordered live height fixed) layers
      _ movingA _ movingB same lower

theorem component_contains_seed (domain : Group n) (edge : Site n → Site n → Bool)
    {seed : Site n} (mem : seed ∈ domain) : seed ∈ component domain edge seed :=
  (reach_iff domain edge _ seed).mpr (.seed mem (by simp))

theorem components_cover (domain : Group n) (edge : Site n → Site n → Bool)
    {p : Site n} (mem : p ∈ domain) : ∃ g ∈ components domain edge, p ∈ g := by
  let step := fun (groups : List (Group n)) seed =>
    if groups.any (·.contains seed) then groups else groups ++ [component domain edge seed]
  have keeps (groups : List (Group n)) (seed : Site n) {g : Group n} (hg : g ∈ groups) :
      g ∈ step groups seed := by
    unfold step
    split
    · exact hg
    · exact List.mem_append_left _ hg
  have run (seeds : Group n) (groups : List (Group n)) (within : ∀ a ∈ seeds, a ∈ domain)
      (hits : p ∈ seeds ∨ ∃ g ∈ groups, p ∈ g) :
      ∃ g ∈ seeds.foldl step groups, p ∈ g := by
    induction seeds generalizing groups with
    | nil => simpa using hits
    | cons seed rest ih =>
      apply ih (step groups seed) (fun a ha => within a (List.mem_cons_of_mem _ ha))
      rcases hits with seen | ⟨g, hg, hp⟩
      · rcases List.mem_cons.mp seen with rfl | tail
        · right
          unfold step
          split
          · rename_i found
            obtain ⟨g, hg, hp⟩ := List.any_eq_true.mp found
            exact ⟨g, hg, by simpa using hp⟩
          · exact ⟨component domain edge p, List.mem_append_right _ (by simp),
              component_contains_seed domain edge (within p (by simp))⟩
        · exact Or.inl tail
      · exact Or.inr ⟨g, keeps groups seed hg, hp⟩
  exact run domain [] (fun _ h => h) (Or.inl mem)

theorem adhesionGroups_cover (raw : Raw n Role) (height : Nat)
    {p : Site n} (mem : p ∈ occupied raw height) :
    ∃ g ∈ adhesionGroups raw height, p ∈ g := components_cover _ _ mem

theorem land_all_sources (fixed : Group n) (blocks : List (Group n))
    (placed : List (Site n × Site n)) {p : Site n}
    (mem : (∃ a, (a, p) ∈ placed) ∨ ∃ g ∈ blocks, p ∈ g) :
    ∃ dest, (dest, p) ∈ blocks.foldl (land fixed) placed := by
  induction blocks generalizing placed with
  | nil => simpa using mem
  | cons block rest ih =>
    apply ih
    rcases mem with ⟨a, ha⟩ | ⟨g, hg, hp⟩
    · left
      refine ⟨a, ?_⟩
      cases block with
      | nil => exact ha
      | cons v vs => exact List.mem_append_left _ ha
    · rcases List.mem_cons.mp hg with equal | later
      · subst g
        left
        cases block with
        | nil => simp at hp
        | cons v vs =>
          exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)⟩
      · exact Or.inr ⟨g, later, hp⟩

theorem settlement_noncrystal_origin (raw : Raw n Role) (height : Nat) (fusion : List (Group n))
    {p : Site n} (present : p ∈ occupied raw height) (notCrystal : raw p ≠ .C)
    (unaffected : ∀ g ∈ fusion, p ∉ g) :
    ∃ dest, (dest, p) ∈ settlement raw height fusion := by
  let live := removeBroken raw fusion
  let fixed := (stationaryGroups (adhesionGroups live height)).flatten
  have intact : live p = raw p := by
    simp only [live, removeBroken]
    split
    · rename_i destroyed
      obtain ⟨g, hg, includes⟩ := List.any_eq_true.mp destroyed
      exact False.elim (unaffected g (List.mem_filter.mp hg).1 (by simpa using includes))
    · rfl
  have siteMem := (List.mem_filter.mp present).1
  have liveMem : p ∈ occupied live height := List.mem_filter.mpr
    ⟨siteMem, by rw [intact]; exact (List.mem_filter.mp present).2⟩
  by_cases hf : p ∈ fixed
  · exact ⟨p, List.mem_append_left _ (List.mem_map.mpr ⟨p, hf, rfl⟩)⟩
  · have heightBound : p.z < height := by
      simp only [sites, List.mem_flatMap, List.mem_range, List.mem_map] at siteMem
      obtain ⟨z, hz, q, _, he⟩ := siteMem
      cases he
      exact hz
    let row := ((occupied live height).filter (fun p => !fixed.contains p && live p != .C)).filter
      (·.z == p.z)
    have hp : p ∈ row := by
      simp [row, liveMem, hf, intact, notCrystal]
    obtain ⟨group, hg, hm⟩ := components_cover row (connected live) hp
    have inLayer : group ∈ movingLayers live height fixed :=
      List.mem_flatMap.mpr ⟨p.z, List.mem_range.mpr heightBound, hg⟩
    obtain ⟨dest, lands⟩ := land_all_sources fixed _ [] (Or.inr ⟨group, inLayer, hm⟩)
    exact ⟨dest, List.mem_append_right _ lands⟩

theorem settlement_unique_origin (raw : Raw n Role) (height : Nat) (fusion : List (Group n))
    {dest a b : Site n} (fromA : (dest, a) ∈ settlement raw height fusion)
    (fromB : (dest, b) ∈ settlement raw height fusion) : a = b := by
  have same := (settlement_column _ _ _ fromA).symm.trans (settlement_column _ _ _ fromB)
  have level : a.z = b.z := by
    rcases Nat.lt_trichotomy a.z b.z with ab | eq | ba
    · exact False.elim (Nat.lt_irrefl _ (settlement_ordered raw height fusion (dest, a) fromA (dest, b) fromB same ab))
    · exact eq
    · exact False.elim (Nat.lt_irrefl _ (settlement_ordered raw height fusion (dest, b) fromB (dest, a) fromA same.symm ba))
  cases a
  cases b
  cases same
  cases level
  rfl

theorem select_settlement_source (empty : α) (role : α → Role) (raw : Raw n α)
    (height : Nat) (fusion : List (Group n)) {dest src : Site n}
    (present : (dest, src) ∈ settlement (fun p => role (raw p)) height fusion) :
    select empty raw (settlement (fun p => role (raw p)) height fusion) dest = raw src := by
  unfold select
  split
  · rename_i absent
    exact False.elim ((List.find?_eq_none.mp absent) _ present (by simp))
  · rename_i found he
    have onDest : found.1 = dest := by simpa using List.find?_some he
    have present' : (dest, found.2) ∈ settlement (fun p => role (raw p)) height fusion := by
      rw [← onDest]
      exact List.mem_of_find?_eq_some he
    rw [settlement_unique_origin _ _ _ present' present]

theorem collapse_keeps_noncrystal (c : Config) (empty : α) (role : α → Role) (raw : Raw c.n α)
    (height : Nat) (fusion : List (Group c.n)) {p : Site c.n}
    (present : p ∈ occupied (fun a => role (raw a)) height) (within : p.z < c.H)
    (notCrystal : role (raw p) ≠ .C) (unaffected : ∀ g ∈ fusion, p ∉ g) :
    ∃ z : Fin c.H, z.val ≤ p.z ∧ collapse c empty role raw height fusion z p.q = raw p := by
  obtain ⟨dest, origin⟩ := settlement_noncrystal_origin _ _ _ present notCrystal unaffected
  have below := settlement_nonascending _ _ _ origin
  have same := settlement_column _ _ _ origin
  refine ⟨⟨dest.z, Nat.lt_of_le_of_lt below within⟩, below, ?_⟩
  exact select_settlement_source _ _ _ _ _ (by simpa [← same] using origin)

theorem settlement_keeps_fixed (raw : Raw n Role) (height : Nat) (fusion : List (Group n))
    {g : Group n} {p : Site n}
    (fixed : g ∈ stationaryGroups (adhesionGroups (removeBroken raw fusion) height))
    (mem : p ∈ g) : (p, p) ∈ settlement raw height fusion := by
  unfold settlement
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨p, List.mem_flatten.mpr ⟨g, fixed, mem⟩, rfl⟩

theorem collapse_eq_raw_when_all_fixed (c : Config) (empty : α) (role : α → Role)
    (x : Raw c.n α) (height : Nat) (cap : c.H ≤ height)
    (emptyRole : ∀ cell, role cell = .empty ↔ cell = empty)
    (allFixed : ∀ g ∈ adhesionGroups (role ∘ x) height,
      g ∈ stationaryGroups (adhesionGroups (role ∘ x) height)) :
    collapse c empty role x height = fun z q => x ⟨z.val, q⟩ := by
  let raw := role ∘ x
  let fixed := (stationaryGroups (adhesionGroups raw height)).flatten
  have fixedCover {p : Site c.n} (live : p ∈ occupied raw height) : p ∈ fixed := by
    obtain ⟨g, group, mem⟩ := adhesionGroups_cover raw height live
    exact List.mem_flatten.mpr ⟨g, allFixed g group, mem⟩
  have origin {dest src : Site c.n} (mem : (dest, src) ∈ settlement raw height []) :
      dest = src ∧ src ∈ occupied raw height := by
    unfold settlement at mem
    change (dest, src) ∈ fixed.map (fun p => (p, p)) ++
      (movingLayers raw height fixed).foldl (land fixed) [] at mem
    simp only [List.mem_append, List.mem_map] at mem
    rcases mem with ⟨p, inFixed, same⟩ | moved
    · cases same
      obtain ⟨g, hg, hp⟩ := List.mem_flatten.mp inFixed
      exact ⟨rfl, adhesionGroups_occupied _ _ (stationaryGroups_subset _ hg) hp⟩
    · rcases landing_source _ _ [] moved with no | ⟨_, g, hg, hp⟩
      · simp at no
      · obtain ⟨_, _, row⟩ := movingLayers_member _ _ _ hg
        have h := List.mem_filter.mp (row src hp).2
        have covered := fixedCover h.1
        simp [covered] at h
  funext z q
  let p : Site c.n := ⟨z.val, q⟩
  have within : z.val < height := Nat.lt_of_lt_of_le z.isLt cap
  have inSites : p ∈ sites c.n height :=
    List.mem_flatMap.mpr ⟨z.val, List.mem_range.mpr within, List.mem_map.mpr ⟨q, by simp, rfl⟩⟩
  change select empty x (settlement raw height []) p = x p
  by_cases absent : x p = empty
  · by_cases outcome : select empty x (settlement raw height []) p = empty
    · exact outcome.trans absent.symm
    · obtain ⟨src, mem, _⟩ := select_origin _ _ _ outcome
      obtain ⟨same, source⟩ := origin mem
      rw [← same] at source
      have present := (List.mem_filter.mp source).2
      have gone := (emptyRole (x p)).mpr absent
      change (role (x p) != .empty) = true at present
      simp [gone] at present
  · have live : p ∈ occupied raw height := List.mem_filter.mpr
      ⟨inSites, by simpa [raw, emptyRole] using absent⟩
    obtain ⟨g, stationary, inGroup⟩ := List.mem_flatten.mp (fixedCover live)
    exact select_settlement_source empty role x height [] (settlement_keeps_fixed raw height [] stationary inGroup)

theorem spatialF_eq_when_all_fixed (x : Skeleton c)
    (allFixed : ∀ g ∈ adhesionGroups (Grid.raw .empty x) c.H,
      g ∈ stationaryGroups (adhesionGroups (Grid.raw .empty x) c.H)) : spatialF x = x := by
  unfold spatialF
  simpa only [Grid.raw, Fin.isLt, dite_true, Fin.eta] using
    collapse_eq_raw_when_all_fixed c .empty id (Grid.raw .empty x) c.H (Nat.le_refl _) (fun _ => Iff.rfl) allFixed

theorem adhesionGroups_crystal_free_single_layer (raw : Raw n Role) (height : Nat)
    (noCrystal : ∀ p ∈ occupied raw height, raw p ≠ .C) {g : Group n}
    (inGroups : g ∈ adhesionGroups raw height) : ∀ a ∈ g, ∀ b ∈ g, a.z = b.z := by
  let domain := occupied raw height
  have stays (seed : Site n) {p : Site n}
      (mem : p ∈ component domain (connected raw) seed) : p.z = seed.z := by
    have path := (reach_iff domain (connected raw) (fun p => decide (p = seed)) p).mp mem
    clear mem
    induction path with
    | seed _ same => exact congrArg Site.z (of_decide_eq_true same)
    | @step a b inDomain edge _ tail =>
      have different : raw a ≠ .C := noCrystal a inDomain
      have same : a.z = b.z := by
        simp [connected, different] at edge
        exact edge.1.2
      exact same.trans tail
  let step := fun (groups : List (Group n)) p =>
    if groups.any (·.contains p) then groups else groups ++ [component domain (connected raw) p]
  have run (seeds : Group n) (groups : List (Group n))
      (inside : ∀ p ∈ seeds, p ∈ domain)
      (rows : ∀ g ∈ groups, ∀ a ∈ g, ∀ b ∈ g, a.z = b.z) :
      ∀ g ∈ seeds.foldl step groups, ∀ a ∈ g, ∀ b ∈ g, a.z = b.z := by
    induction seeds generalizing groups with
    | nil => exact rows
    | cons p rest ih =>
      apply ih (step groups p) (fun q h => inside q (List.mem_cons_of_mem _ h))
      unfold step
      split
      · exact rows
      · intro g hg a ha b hb
        simp only [List.mem_append, List.mem_singleton] at hg
        rcases hg with old | rfl
        · exact rows g old a ha b hb
        · exact (stays p ha).trans (stays p hb).symm
  exact run domain [] (fun _ h => h) (by simp) g inGroups

theorem supports_descends_single_layers {a b : Group n}
    (sameA : ∀ p ∈ a, ∀ q ∈ a, p.z = q.z)
    (sameB : ∀ p ∈ b, ∀ q ∈ b, p.z = q.z) (edge : supports a b = true) :
    ∀ p ∈ a, ∀ q ∈ b, q.z + 1 = p.z := by
  obtain ⟨u, hu, below⟩ := List.any_eq_true.mp edge
  obtain ⟨v, hv, contact⟩ := List.any_eq_true.mp below
  have h : u.z = v.z + 1 := by simpa using (Bool.and_eq_true_iff.mp contact).2
  intro p hp q hq
  rw [sameA p hp u hu, sameB q hq v hv, h]

theorem components_seed (domain : Group n) (edge : Site n → Site n → Bool)
    {g : Group n} (member : g ∈ components domain edge) :
    ∃ seed ∈ domain, g = component domain edge seed := by
  let step := fun (groups : List (Group n)) p =>
    if groups.any (·.contains p) then groups else groups ++ [component domain edge p]
  have run (seeds : Group n) (acc : List (Group n))
      (inside : ∀ p ∈ seeds, p ∈ domain)
      (known : ∀ g ∈ acc, ∃ seed ∈ domain, g = component domain edge seed) :
      ∀ g ∈ seeds.foldl step acc, ∃ seed ∈ domain, g = component domain edge seed := by
    induction seeds generalizing acc with
    | nil => exact known
    | cons p rest ih =>
      apply ih (step acc p) (fun q h => inside q (List.mem_cons_of_mem _ h))
      unfold step
      split
      · exact known
      · intro g mem
        rw [List.mem_append, List.mem_singleton] at mem
        rcases mem with old | rfl
        · exact known g old
        · exact ⟨p, inside p (by simp), rfl⟩
  exact run domain [] (fun _ h => h) (by simp) g member

theorem component_eq_of_shared (domain : Group n) (edge : Site n → Site n → Bool)
    (symmetric : ∀ a b, edge a b = true → edge b a = true) {p a b : Site n}
    (inA : p ∈ component domain edge a) (inB : p ∈ component domain edge b) :
    component domain edge a = component domain edge b := by
  have pa : ConnectedIn domain edge p a := (reach_iff _ _ _ _).mp inA
  have pb : ConnectedIn domain edge p b := (reach_iff _ _ _ _).mp inB
  have ab := connectedIn_trans (connectedIn_symm symmetric pa) pb
  have ba := connectedIn_symm symmetric ab
  unfold component
  rw [reach_canonical domain edge (fun v => decide (v = a)),
    reach_canonical domain edge (fun v => decide (v = b))]
  apply List.filter_congr
  intro v _
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · intro va
    exact (reach_iff _ _ _ _).mpr (connectedIn_trans ((reach_iff _ _ _ _).mp va) ab)
  · intro vb
    exact (reach_iff _ _ _ _).mpr (connectedIn_trans ((reach_iff _ _ _ _).mp vb) ba)

theorem components_disjoint (domain : Group n) (edge : Site n → Site n → Bool)
    (symmetric : ∀ a b, edge a b = true → edge b a = true) :
    (components domain edge).Pairwise (fun a b => ∀ p ∈ a, p ∉ b) := by
  let step := fun (groups : List (Group n)) p =>
    if groups.any (·.contains p) then groups else groups ++ [component domain edge p]
  have run (seeds : Group n) (acc : List (Group n))
      (inside : ∀ p ∈ seeds, p ∈ domain)
      (known : ∀ g ∈ acc, ∃ seed ∈ domain, g = component domain edge seed)
      (disjoint : acc.Pairwise (fun a b => ∀ p ∈ a, p ∉ b)) :
      (seeds.foldl step acc).Pairwise (fun a b => ∀ p ∈ a, p ∉ b) := by
    induction seeds generalizing acc with
    | nil => exact disjoint
    | cons p rest ih =>
      apply ih (step acc p) (fun q h => inside q (List.mem_cons_of_mem _ h))
      · unfold step
        split
        · exact known
        · intro g mem
          rw [List.mem_append, List.mem_singleton] at mem
          rcases mem with old | rfl
          · exact known g old
          · exact ⟨p, inside p (by simp), rfl⟩
      · unfold step
        split
        · exact disjoint
        · rename_i fresh
          rw [List.pairwise_append]
          refine ⟨disjoint, by simp, ?_⟩
          intro a ha b hb v hv other
          obtain ⟨seed, _, rfl⟩ := known a ha
          rw [List.mem_singleton] at hb
          subst b
          have equal := component_eq_of_shared domain edge symmetric hv other
          have included : p ∈ component domain edge seed := by
            rw [equal]
            exact component_contains_seed _ _ (inside p (by simp))
          exact fresh (List.any_eq_true.mpr ⟨_, ha, by simpa using included⟩)
  exact run domain [] (fun _ h => h) (by simp) (by simp)

theorem adhesionGroups_connectedIn (raw : Raw n Role) (height : Nat) {g : Group n}
    (group : g ∈ adhesionGroups raw height) {a b : Site n} (aMem : a ∈ g) (bMem : b ∈ g) :
    ConnectedIn (occupied raw height) (connected raw) a b := by
  obtain ⟨seed, _, rfl⟩ := components_seed _ _ group
  have aPath : ConnectedIn (occupied raw height) (connected raw) a seed := (reach_iff _ _ _ _).mp aMem
  have bPath : ConnectedIn (occupied raw height) (connected raw) b seed := (reach_iff _ _ _ _).mp bMem
  exact connectedIn_trans aPath (connectedIn_symm (fun a b h => connected_symmetric raw a b ▸ h) bPath)

theorem adhesionGroups_closed (raw : Raw n Role) (height : Nat) {g : Group n}
    (group : g ∈ adhesionGroups raw height) {a b : Site n} (aMem : a ∈ g)
    (path : ConnectedIn (occupied raw height) (connected raw) b a) : b ∈ g := by
  obtain ⟨seed, _, rfl⟩ := components_seed _ _ group
  have aPath : ConnectedIn (occupied raw height) (connected raw) a seed := (reach_iff _ _ _ _).mp aMem
  exact (reach_iff _ _ _ _).mpr (connectedIn_trans path aPath)

theorem movingLayers_disjoint (raw : Raw n Role) (height : Nat) (fixed : Group n) :
    (movingLayers raw height fixed).Pairwise (fun a b => ∀ p ∈ a, p ∉ b) := by
  unfold movingLayers
  rw [List.pairwise_flatMap]
  constructor
  · intro z _
    exact components_disjoint _ _ (fun a b h => connected_symmetric raw a b ▸ h)
  · refine List.pairwise_lt_range.imp ?_
    intro x y order ga aMem gb bMem p ha hb
    have atX : p.z = x := by simpa using (List.mem_filter.mp (components_subset _ _ aMem ha)).2
    have atY : p.z = y := by simpa using (List.mem_filter.mp (components_subset _ _ bMem hb)).2
    omega

theorem lands_unique_destination (fixed : Group n) (blocks : List (Group n))
    (disjoint : blocks.Pairwise (fun a b => ∀ p ∈ a, p ∉ b))
    {a b src : Site n} (first : (a, src) ∈ blocks.foldl (land fixed) [])
    (second : (b, src) ∈ blocks.foldl (land fixed) []) : a = b := by
  have run (blocks : List (Group n)) (placed : List (Site n × Site n))
      (disjoint : blocks.Pairwise (fun a b => ∀ p ∈ a, p ∉ b))
      (fresh : ∀ g ∈ blocks, ∀ dest p, (dest, p) ∈ placed → p ∉ g)
      (unique : ∀ a b p, (a, p) ∈ placed → (b, p) ∈ placed → a = b) :
      ∀ a b p, (a, p) ∈ blocks.foldl (land fixed) placed →
        (b, p) ∈ blocks.foldl (land fixed) placed → a = b := by
    induction blocks generalizing placed with
    | nil => exact unique
    | cons g rest ih =>
      obtain ⟨head, tail⟩ := List.pairwise_cons.mp disjoint
      apply ih (land fixed placed g) tail
      · intro h hh dest p out
        rcases land_source fixed placed g out with old | ⟨inBlock, _⟩
        · exact fresh h (List.mem_cons_of_mem _ hh) dest p old
        · exact head h hh p inBlock
      · intro a b p ha hb
        cases g with
        | nil => exact unique a b p ha hb
        | cons v vs =>
          simp only [land, List.mem_append, List.mem_map] at ha hb
          rcases ha with oldA | ⟨pa, hp, eqA⟩ <;> rcases hb with oldB | ⟨pb, hq, eqB⟩
          · exact unique a b p oldA oldB
          · cases eqB
            exact False.elim (fresh (v :: vs) (by simp) a p oldA hq)
          · cases eqA
            exact False.elim (fresh (v :: vs) (by simp) b p oldB hp)
          · cases eqA
            cases eqB
            rfl
  exact run blocks [] disjoint (by simp) (by simp) a b src first second

theorem settlement_unique_destination (raw : Raw n Role) (height : Nat) (fusion : List (Group n))
    {a b src : Site n} (first : (a, src) ∈ settlement raw height fusion)
    (second : (b, src) ∈ settlement raw height fusion) : a = b := by
  let live := removeBroken raw fusion
  let fixed := (stationaryGroups (adhesionGroups live height)).flatten
  let blocks := movingLayers live height fixed
  have avoids (dest : Site n) (moved : (dest, src) ∈ blocks.foldl (land fixed) []) : src ∉ fixed := by
    rcases landing_source fixed blocks [] moved with impossible | ⟨_, g, hg, hp⟩
    · simp at impossible
    · obtain ⟨_, _, row⟩ := movingLayers_member live height fixed hg
      have geom := (List.mem_filter.mp (row src hp).2).2
      intro h
      simp [h] at geom
  change (a, src) ∈ fixed.map (fun p => (p, p)) ++ blocks.foldl (land fixed) [] at first
  change (b, src) ∈ fixed.map (fun p => (p, p)) ++ blocks.foldl (land fixed) [] at second
  simp only [List.mem_append, List.mem_map] at first second
  rcases first with ⟨p, hp, ea⟩ | ma <;> rcases second with ⟨q, hq, eb⟩ | mb
  · cases ea
    cases eb
    rfl
  · cases ea
    exact False.elim (avoids b mb hp)
  · cases eb
    exact False.elim (avoids a ma hq)
  · exact lands_unique_destination fixed blocks (movingLayers_disjoint live height fixed) ma mb

theorem landingHeight_blocker (block fixed : Group n) (placed : List (Site n × Site n))
    (source : Nat) (positive : 0 < landingHeight block fixed placed source) :
    ∃ u ∈ block, ∃ v, u.q = v.q ∧ v.z + 1 = landingHeight block fixed placed source ∧
      (v ∈ fixed ∨ ∃ origin, (v, origin) ∈ placed) := by
  let blockers := fixed.filter (·.z < source) ++
    (placed.filter (fun origin => origin.2.z < source)).map Prod.fst
  let next := fun top (p : Site n) =>
    if block.any (·.q == p.q) then max top (p.z + 1) else top
  have witness (xs : Group n) (top : Nat) : top < xs.foldl next top →
      ∃ u ∈ block, ∃ v ∈ xs, u.q = v.q ∧ v.z + 1 = xs.foldl next top := by
    induction xs generalizing top with
    | nil => simp
    | cons p rest ih =>
      intro increase
      change top < rest.foldl next (next top p) at increase
      by_cases later : next top p < rest.foldl next (next top p)
      · obtain ⟨u, hu, v, hv, same, ht⟩ := ih _ later
        exact ⟨u, hu, v, List.mem_cons_of_mem _ hv, same, ht⟩
      · have rises : top < next top p := Nat.lt_of_lt_of_le increase (Nat.le_of_not_gt later)
        have monotone : next top p ≤ rest.foldl next (next top p) := by
          have run (ps : Group n) (h : Nat) : h ≤ ps.foldl next h := by
            induction ps generalizing h with
            | nil => exact Nat.le_refl _
            | cons v tail ih' =>
              exact Nat.le_trans (by dsimp [next]; split <;> omega) (ih' (next h v))
          exact run _ _
        have sameHeight := Nat.le_antisymm monotone (Nat.le_of_not_gt later)
        by_cases hit : (block.any (·.q == p.q)) = true
        · have value : next top p = max top (p.z + 1) := ite_eq_left hit
          rw [value] at rises
          obtain ⟨u, hu, col⟩ := List.any_eq_true.mp hit
          refine ⟨u, hu, p, by simp, by simpa using col, ?_⟩
          change p.z + 1 = rest.foldl next (next top p)
          rw [← sameHeight, value]
          omega
        · have value : next top p = top := ite_eq_right hit
          omega
  obtain ⟨u, hu, v, hv, hq, hz⟩ := witness blockers 0 positive
  refine ⟨u, hu, v, hq, hz, ?_⟩
  rcases List.mem_append.mp hv with fixedMem | placedMem
  · exact Or.inl (List.mem_filter.mp fixedMem).1
  · obtain ⟨entry, hm, eq⟩ := List.mem_map.mp placedMem
    exact Or.inr ⟨entry.2, by simpa [← eq] using (List.mem_filter.mp hm).1⟩

theorem settlement_preserves_occupied_source (raw : Raw n Role) (height : Nat)
    {dest src : Site n} (mem : (dest, src) ∈ settlement raw height []) :
    src ∈ occupied raw height := by
  unfold settlement at mem
  rw [List.mem_append, List.mem_map] at mem
  rcases mem with ⟨p, hp, equal⟩ | moved
  · cases equal
    obtain ⟨g, hg, hs⟩ := List.mem_flatten.mp hp
    exact adhesionGroups_occupied _ _ (stationaryGroups_subset _ hg) hs
  · rcases landing_source _ _ [] moved with empty | ⟨_, g, hg, hs⟩
    · simp at empty
    · obtain ⟨_, _, row⟩ := movingLayers_member _ _ _ hg
      exact (List.mem_filter.mp (row src hs).2).1

theorem settlement_identity_of_stable (x : Skeleton c) (stable : spatialF x = x)
    {dest src : Site c.n} (mem : (dest, src) ∈ settlement (Grid.raw .empty x) c.H []) :
    dest = src := by
  let raw := Grid.raw Role.empty x
  let origins := settlement raw c.H []
  have identity (k : Nat) : ∀ dest src, (dest, src) ∈ origins → c.H - src.z = k → dest = src := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro dest src origin remaining
      have occupied := settlement_preserves_occupied_source raw c.H origin
      have inSites := (List.mem_filter.mp occupied).1
      have within : src.z < c.H := by
        simp only [sites, List.mem_flatMap, List.mem_map, List.mem_range] at inSites
        obtain ⟨z, hz, q, _, equal⟩ := inSites
        cases equal
        exact hz
      have value : select .empty raw origins src = raw src := by
        have eq := congrFun (congrFun stable ⟨src.z, within⟩) src.q
        cases src
        change select .empty raw origins _ = x _ _ at eq
        rwa [show raw _ = x _ _ from dite_eq_left within]
      have nonempty : select .empty raw origins src ≠ .empty := by
        rw [value]
        simpa using (List.mem_filter.mp occupied).2
      obtain ⟨higher, next, _⟩ := select_origin _ _ _ nonempty
      have below := settlement_nonascending raw c.H [] next
      have col := settlement_column raw c.H [] next
      have equal : src = higher := by
        by_cases same : src.z = higher.z
        · cases src
          cases higher
          cases same
          cases col
          rfl
        · have within' : higher.z < c.H := by
            have live := (List.mem_filter.mp (settlement_preserves_occupied_source raw c.H next)).1
            simp only [sites, List.mem_flatMap, List.mem_map, List.mem_range] at live
            obtain ⟨z, hz, q, _, eq⟩ := live
            cases eq
            exact hz
          exact ih (c.H - higher.z) (by omega) src higher next rfl
      exact settlement_unique_destination raw c.H [] origin (equal ▸ next)
  exact identity _ dest src mem rfl

theorem lands_retains (fixed : Group n) (blocks : List (Group n))
    (placed : List (Site n × Site n)) {entry : Site n × Site n} (h : entry ∈ placed) :
    entry ∈ blocks.foldl (land fixed) placed := by
  induction blocks generalizing placed with
  | nil => exact h
  | cons block rest ih =>
    apply ih
    cases block with
    | nil => exact h
    | cons _ _ => exact List.mem_append_left _ h

theorem lands_support (fixed : Group n) (blocks : List (Group n))
    (placed : List (Site n × Site n)) {dest src : Site n}
    (mem : (dest, src) ∈ blocks.foldl (land fixed) placed) (above : 0 < dest.z) :
    (dest, src) ∈ placed ∨ ∃ g ∈ blocks, src ∈ g ∧
      (∀ p ∈ g, (⟨dest.z, p.q⟩, p) ∈ blocks.foldl (land fixed) placed) ∧
      ∃ u ∈ g, ∃ v, u.q = v.q ∧ v.z + 1 = dest.z ∧
        (v ∈ fixed ∨ ∃ origin, (v, origin) ∈ blocks.foldl (land fixed) placed) := by
  induction blocks generalizing placed with
  | nil => exact Or.inl mem
  | cons block rest ih =>
    rcases ih (land fixed placed block) mem with here | ⟨g, hg, hs, row, u, hu, v, hq, hz, hv⟩
    · cases block with
      | nil => exact Or.inl here
      | cons p tail =>
        simp only [land, List.mem_append, List.mem_map] at here
        rcases here with previous | ⟨w, hw, eq⟩
        · exact Or.inl previous
        · cases eq
          obtain ⟨u, hu, v, hq, hz, hv⟩ := landingHeight_blocker (p :: tail) fixed placed p.z above
          refine Or.inr ⟨p :: tail, by simp, hw, ?_, u, hu, v, hq, hz, hv.imp_right ?_⟩
          · intro site inside
            exact lands_retains fixed rest _ (List.mem_append_right _ (List.mem_map.mpr ⟨site, inside, rfl⟩))
          · intro ⟨origin, pair⟩
            exact ⟨origin, lands_retains fixed rest _ (List.mem_append_left _ pair)⟩
    · exact Or.inr ⟨g, List.mem_cons_of_mem _ hg, hs, row, u, hu, v, hq, hz, hv⟩

theorem crystal_free_all_fixed_of_stable (x : Skeleton c) (stable : spatialF x = x)
    (noCrystal : ∀ z q, x z q ≠ .C) :
    let groups := adhesionGroups (Grid.raw .empty x) c.H
    ∀ g ∈ groups, g ∈ stationaryGroups groups := by
  let raw := Grid.raw Role.empty x
  let groups := adhesionGroups raw c.H
  let fixed := (stationaryGroups groups).flatten
  let blocks := movingLayers raw c.H fixed
  have projection {g : Group c.n} (hg : g ∈ blocks) {p u : Site c.n} (hp : p ∈ g) (hu : u ∈ g) :
      ConnectedIn (occupied raw c.H) (connected raw) u p := by
    obtain ⟨z, _, row⟩ := List.mem_flatMap.mp hg
    obtain ⟨seed, _, rfl⟩ := components_seed _ _ row
    have up := connectedIn_trans ((reach_iff _ _ _ _).mp hu)
      (connectedIn_symm (fun a b h => connected_symmetric raw a b ▸ h) ((reach_iff _ _ _ _).mp hp))
    clear hp hu
    unfold ConnectedIn at up ⊢
    induction up with
    | seed mem yes => exact .seed (List.mem_filter.mp (List.mem_filter.mp mem).1).1 yes
    | step mem edge _ ih => exact .step (List.mem_filter.mp (List.mem_filter.mp mem).1).1 edge ih
  have closure : ∀ g ∈ groups, touchesGround g = true ∨
      ∃ h ∈ groups, g ≠ h ∧ supports g h = true := by
    intro g hg
    by_cases stationary : g ∈ stationaryGroups groups
    · exact (stationaryGroups_supported groups stationary).imp_right fun ⟨h, hh, ne, hs⟩ =>
        ⟨h, stationaryGroups_subset groups hh, ne, hs⟩
    · obtain ⟨p, hp, shape⟩ := components_seed _ _ hg
      have inside : p ∈ g := shape ▸ component_contains_seed _ _ hp
      by_cases ground : p.z = 0
      · exact Or.inl (List.any_eq_true.mpr ⟨p, inside, by simpa using ground⟩)
      have notCrystal : raw p ≠ .C := by
        by_cases within : p.z < c.H
        · simpa [raw, Grid.raw, within] using noCrystal ⟨p.z, within⟩ p.q
        · simp [raw, Grid.raw, within]
      obtain ⟨dest, origin⟩ := settlement_noncrystal_origin raw c.H [] hp notCrystal (by simp)
      have same := settlement_identity_of_stable x stable origin
      subst dest
      change (p, p) ∈ fixed.map (fun s => (s, s)) ++ blocks.foldl (land fixed) [] at origin
      have moved : (p, p) ∈ blocks.foldl (land fixed) [] := by
        rcases List.mem_append.mp origin with stayed | moved
        · obtain ⟨v, hv, eq⟩ := List.mem_map.mp stayed
          cases eq
          obtain ⟨h, hh, inH⟩ := List.mem_flatten.mp hv
          have eq : h = g := by
            obtain ⟨other, _, otherShape⟩ := components_seed _ _ (stationaryGroups_subset groups hh)
            rw [otherShape, shape]
            exact component_eq_of_shared _ _ (fun a b h => connected_symmetric raw a b ▸ h)
              (otherShape ▸ inH) (shape ▸ inside)
          exact False.elim (stationary (eq ▸ hh))
        · exact moved
      rcases lands_support fixed blocks [] moved (Nat.pos_of_ne_zero ground) with impossible | lift
      · simp at impossible
      · obtain ⟨block, hb, pMem, _, u, hu, v, aligned, level, lower⟩ := lift
        have inG := adhesionGroups_closed raw c.H hg inside (projection hb pMem hu)
        have vLive : v ∈ occupied raw c.H := by
          rcases lower with fixedMem | ⟨src, pair⟩
          · obtain ⟨h, hh, vMem⟩ := List.mem_flatten.mp fixedMem
            exact adhesionGroups_occupied raw c.H (stationaryGroups_subset groups hh) vMem
          · have origin : (v, src) ∈ settlement raw c.H [] := List.mem_append_right _ pair
            have same := settlement_identity_of_stable x stable origin
            subst src
            exact settlement_preserves_occupied_source raw c.H origin
        obtain ⟨h, hh, vMem⟩ := adhesionGroups_cover raw c.H vLive
        obtain ⟨_, _, layer⟩ := movingLayers_member raw c.H fixed hb
        have uLevel : u.z = p.z := (layer u hu).1.trans (layer p pMem).1.symm
        have apart : g ≠ h := by
          intro eq
          subst h
          have single := adhesionGroups_crystal_free_single_layer raw c.H (fun site _ => by
            by_cases within : site.z < c.H
            · simpa [raw, Grid.raw, within] using noCrystal ⟨site.z, within⟩ site.q
            · simp [raw, Grid.raw, within]) hg u inG v vMem
          omega
        exact Or.inr ⟨h, hh, apart, List.any_eq_true.mpr ⟨u, inG, List.any_eq_true.mpr
          ⟨v, vMem, by simp [aligned, uLevel, level]⟩⟩⟩
  exact stationaryGroups_greatest groups groups (fun _ h => h) closure

theorem occupied_iff (raw : Raw n Role) (height : Nat) (p : Site n) :
    p ∈ occupied raw height ↔ p.z < height ∧ raw p ≠ .empty := by
  rcases p with ⟨z, q⟩
  have site : (⟨z, q⟩ : Site n) ∈ sites n height ↔ z < height := by
    constructor
    · intro hm
      simp only [sites, List.mem_flatMap, List.mem_range, List.mem_map] at hm
      obtain ⟨layer, hl, col, _, equal⟩ := hm
      cases equal
      exact hl
    · intro hz
      exact List.mem_flatMap.mpr ⟨z, List.mem_range.mpr hz, List.mem_map.mpr ⟨q, by simp, rfl⟩⟩
  simp [occupied, site]

theorem collapse_read_origin (c : Config) (raw : Raw c.n Role) (height : Nat) {d s : Site c.n}
    (pair : (d, s) ∈ settlement raw height []) (within : d.z < c.H) :
    d ∈ occupied (Grid.raw .empty (collapse c .empty id raw height)) c.H ∧
      Grid.raw .empty (collapse c .empty id raw height) d = raw s := by
  have source := (occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ pair)
  have read : Grid.raw .empty (collapse c .empty id raw height) d = raw s := by
    unfold Grid.raw
    rw [dite_eq_left within]
    exact select_settlement_source .empty id raw height [] pair
  exact ⟨(occupied_iff _ _ _).mpr ⟨within, read ▸ source.2⟩, read⟩

theorem spatialF_read_origin (x : Skeleton c) {d s : Site c.n}
    (pair : (d, s) ∈ settlement (Grid.raw .empty x) c.H []) :
    d ∈ occupied (Grid.raw .empty (spatialF x)) c.H ∧
      Grid.raw .empty (spatialF x) d = Grid.raw .empty x s := by
  have source := (occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ pair)
  exact collapse_read_origin c _ c.H pair (Nat.lt_of_le_of_lt (settlement_nonascending _ _ _ pair) source.1)

theorem collapse_has_origin (c : Config) (raw : Raw c.n Role) (height : Nat) {d : Site c.n}
    (present : d ∈ occupied (Grid.raw .empty (collapse c .empty id raw height)) c.H) :
    ∃ s, (d, s) ∈ settlement raw height [] := by
  obtain ⟨within, live⟩ := (occupied_iff _ _ _).mp present
  have selected : select .empty raw (settlement raw height []) d ≠ .empty := by
    unfold Grid.raw at live
    rwa [dite_eq_left within] at live
  obtain ⟨s, pair, _⟩ := select_origin _ _ _ selected
  exact ⟨s, pair⟩

theorem spatialF_has_origin (x : Skeleton c) {d : Site c.n}
    (present : d ∈ occupied (Grid.raw .empty (spatialF x)) c.H) :
    ∃ s, (d, s) ∈ settlement (Grid.raw .empty x) c.H [] :=
  collapse_has_origin c _ c.H present

def lowerStep (a b : Site n) : Bool := a.q == b.q && a.z == b.z + 1

def supportWalk (raw : Raw n Role) (a b : Site n) : Bool :=
  connected raw a b || lowerStep a b

theorem movingLayers_path (live : Raw n Role) (height : Nat) (fixed : Group n)
    {g : Group n} (hg : g ∈ movingLayers live height fixed) {a b : Site n}
    (ha : a ∈ g) (hb : b ∈ g) : ConnectedIn g (connected live) a b := by
  obtain ⟨z, _, row⟩ := List.mem_flatMap.mp hg
  let domain := ((occupied live height).filter fun p => !fixed.contains p && live p != .C).filter (·.z == z)
  have inComponents : g ∈ components domain (connected live) := row
  obtain ⟨seed, _, same⟩ := components_seed _ _ inComponents
  have ar := same ▸ ha
  have br := same ▸ hb
  have path : ConnectedIn domain (connected live) a seed := (reach_iff _ _ _ _).mp ar
  have other : ConnectedIn domain (connected live) b seed := (reach_iff _ _ _ _).mp br
  have restrict {p : Site n} (r : Reaches domain (connected live) (fun v => decide (v = seed)) p) :
      Reaches g (connected live) (fun v => decide (v = seed)) p := by
    induction r with
    | seed inner finish =>
      exact .seed (same.symm ▸ ((reach_iff _ _ _ _).mpr (.seed inner finish))) finish
    | step inner edge rest ih =>
      exact .step (same.symm ▸ ((reach_iff _ _ _ _).mpr (.step inner edge rest))) edge ih
  exact connectedIn_trans (restrict path)
    (connectedIn_symm (fun u v h => connected_symmetric live u v ▸ h) (restrict other))

def fixedSites (x : Skeleton c) : Group c.n :=
  (stationaryGroups (adhesionGroups (Grid.raw .empty x) c.H)).flatten

theorem spatialF_fixed_site (x : Skeleton c) {p : Site c.n} (fixed : p ∈ fixedSites x) :
    p ∈ occupied (Grid.raw .empty (spatialF x)) c.H ∧
      Grid.raw .empty (spatialF x) p = Grid.raw .empty x p := by
  obtain ⟨g, hg, hp⟩ := List.mem_flatten.mp fixed
  exact spatialF_read_origin x (settlement_keeps_fixed _ _ [] hg hp)

theorem collapse_at_row_moved_support (c : Config) (raw : Raw c.n Role) (height : Nat)
    (view : Raw c.n Role) {d : Site c.n}
    (live : d ∈ occupied (Grid.raw .empty (collapse c .empty id raw height)) c.H) (above : 0 < d.z)
    (moving : d ∉ (stationaryGroups (adhesionGroups raw height)).flatten)
    (keeps : ∀ a b : Site c.n, (a, b) ∈ settlement raw height [] → a.z = d.z →
      b ∉ (stationaryGroups (adhesionGroups raw height)).flatten →
      view a = Grid.raw .empty (collapse c .empty id raw height) a) :
    ∃ u v, ConnectedIn (occupied view c.H) (connected view) d u ∧
      v ∈ occupied (Grid.raw .empty (collapse c .empty id raw height)) c.H ∧ lowerStep u v = true ∧ u.z = d.z := by
  let after := Grid.raw Role.empty (collapse c .empty id raw height)
  let fixed := (stationaryGroups (adhesionGroups raw height)).flatten
  let blocks := movingLayers raw height fixed
  have within := (occupied_iff _ _ _).mp live |>.1
  obtain ⟨src, origin⟩ := collapse_has_origin c raw height live
  change (d, src) ∈ fixed.map (fun p => (p, p)) ++ blocks.foldl (land fixed) [] at origin
  rcases List.mem_append.mp origin with stays | moves
  · obtain ⟨p, hp, equal⟩ := List.mem_map.mp stays
    cases equal
    exact False.elim (moving hp)
  · rcases lands_support fixed blocks [] moves above with impossible | supported
    · simp at impossible
    obtain ⟨g, hg, hs, row, u, hu, v, same, level, blocker⟩ := supported
    let place := fun p : Site c.n => (⟨d.z, p.q⟩ : Site c.n)
    have stays (p : Site c.n) (hp : p ∈ g) : place p ∈ occupied view c.H ∧ view (place p) = raw p := by
      have pair : (place p, p) ∈ settlement raw height [] := List.mem_append_right _ (row p hp)
      have ⟨occupiedAfter, valueAfter⟩ := collapse_read_origin c raw height pair within
      obtain ⟨_, _, layer⟩ := movingLayers_member raw height fixed hg
      have unfixed : p ∉ fixed := by
        have test := (List.mem_filter.mp (layer p hp).2).2
        have h := Bool.and_eq_true_iff.mp test
        simpa using h.1
      have value := keeps (place p) p pair rfl unfixed
      exact ⟨(occupied_iff _ _ _).mpr ⟨within, fun empty =>
        ((occupied_iff _ _ _).mp occupiedAfter).2 (value.symm.trans empty)⟩, value.trans valueAfter⟩
    have liftEdge (p : Site c.n) (hp : p ∈ g) (q : Site c.n) (hq : q ∈ g)
        (edge : connected raw p q = true) : connected view (place p) (place q) = true := by
      obtain ⟨_, _, layer⟩ := movingLayers_member raw height fixed hg
      have sameLayer := (layer p hp).1.trans (layer q hq).1.symm
      have pr : view (place p) = raw p := (stays p hp).2
      have qr : view (place q) = raw q := (stays q hq).2
      simp only [connected] at edge ⊢
      rw [pr, qr]
      have noVertical : (p.z + 1 == q.z || q.z + 1 == p.z) = false := by simp [sameLayer]
      simpa [noVertical, sameLayer, place] using edge
    have path := movingLayers_path raw height fixed hg hs hu
    have movedPath : ConnectedIn (occupied view c.H) (connected view) (place src) (place u) := by
      apply reaches_map g (occupied view c.H) (connected raw) (connected view)
        (fun p => decide (p = u)) (fun p => decide (p = place u)) place
        (fun p hp => (stays p hp).1) liftEdge _ path
      intro p hp finish
      have equal : p = u := of_decide_eq_true finish
      subst p
      exact .seed (stays u hp).1 (by simp)
    have atDest : place src = d := by
      have col := settlement_column raw height [] (List.mem_append_right _ moves)
      cases d
      exact congrArg (Site.mk _) col.symm
    have vLive : v ∈ occupied after c.H := by
      have vWithin : v.z < c.H := by omega
      rcases blocker with member | ⟨s, placed⟩
      · obtain ⟨h, hh, hm⟩ := List.mem_flatten.mp member
        exact (collapse_read_origin c raw height (settlement_keeps_fixed _ _ [] hh hm) vWithin).1
      · exact (collapse_read_origin c raw height (List.mem_append_right _ placed) vWithin).1
    exact ⟨place u, v, atDest ▸ movedPath, vLive, by simp [lowerStep, place, same, level], rfl⟩

theorem collapse_projected_moved_support (c : Config) (raw : Raw c.n Role) (height : Nat)
    (view : Raw c.n Role) {d : Site c.n}
    (live : d ∈ occupied (Grid.raw .empty (collapse c .empty id raw height)) c.H) (above : 0 < d.z)
    (moving : d ∉ (stationaryGroups (adhesionGroups raw height)).flatten)
    (keeps : ∀ a b : Site c.n, (a, b) ∈ settlement raw height [] → a.z < c.H →
      b ∉ (stationaryGroups (adhesionGroups raw height)).flatten →
      view a = Grid.raw .empty (collapse c .empty id raw height) a) :
    ∃ u v, ConnectedIn (occupied view c.H) (connected view) d u ∧
      v ∈ occupied (Grid.raw .empty (collapse c .empty id raw height)) c.H ∧ lowerStep u v = true ∧ u.z = d.z :=
  collapse_at_row_moved_support c raw height view live above moving
    (fun a b pair same active => keeps a b pair (same.symm ▸ ((occupied_iff _ _ _).mp live).1) active)

theorem collapse_moved_support (c : Config) (raw : Raw c.n Role) (height : Nat) {d : Site c.n}
    (live : d ∈ occupied (Grid.raw .empty (collapse c .empty id raw height)) c.H) (above : 0 < d.z)
    (moving : d ∉ (stationaryGroups (adhesionGroups raw height)).flatten) :
    ∃ u v, ConnectedIn (occupied (Grid.raw .empty (collapse c .empty id raw height)) c.H)
      (connected (Grid.raw .empty (collapse c .empty id raw height))) d u ∧
      v ∈ occupied (Grid.raw .empty (collapse c .empty id raw height)) c.H ∧ lowerStep u v = true ∧ u.z = d.z :=
  collapse_projected_moved_support c raw height _ live above moving (fun _ _ _ _ _ => rfl)

theorem spatialF_moved_support (x : Skeleton c) {d : Site c.n}
    (live : d ∈ occupied (Grid.raw .empty (spatialF x)) c.H) (above : 0 < d.z)
    (moving : d ∉ fixedSites x) :
    ∃ u v, ConnectedIn (occupied (Grid.raw .empty (spatialF x)) c.H)
      (connected (Grid.raw .empty (spatialF x))) d u ∧
      v ∈ occupied (Grid.raw .empty (spatialF x)) c.H ∧ lowerStep u v = true ∧ u.z = d.z :=
  collapse_moved_support c _ c.H live above moving

theorem adhesionGroup_has_site (raw : Raw n Role) (height : Nat) {g : Group n}
    (member : g ∈ adhesionGroups raw height) : ∃ p, p ∈ g := by
  obtain ⟨seed, live, same⟩ := components_seed _ _ member
  exact ⟨seed, same ▸ component_contains_seed _ _ live⟩

theorem solid_columns_fixed (raw : Raw n Role) (height : Nat)
    (solid : ∀ p ∈ occupied raw height, p.z > 0 → raw {p with z := p.z - 1} ≠ .empty) :
    ∀ g ∈ adhesionGroups raw height, g ∈ stationaryGroups (adhesionGroups raw height) := by
  let groups := adhesionGroups raw height
  apply stationaryGroups_greatest groups groups (fun _ h => h)
  intro g hg
  by_cases supported : ∃ h ∈ groups, g ≠ h ∧ supports g h = true
  · exact Or.inr supported
  apply Or.inl
  have preb (p : Site n) (hp : p ∈ g) (above : p.z > 0) : {p with z := p.z - 1} ∈ g := by
    let lower : Site n := {p with z := p.z - 1}
    have live := adhesionGroups_occupied raw height hg hp
    have under := (occupied_iff raw height p).mp live |>.1
    have within : lower.z < height := by dsimp [lower]; omega
    obtain ⟨h, hh, hm⟩ := adhesionGroups_cover raw height
      ((occupied_iff _ _ _).mpr ⟨within, solid p live above⟩)
    by_cases equal : g = h
    · exact equal.symm ▸ hm
    · have edge : supports g h = true := List.any_eq_true.mpr
        ⟨p, hp, List.any_eq_true.mpr ⟨lower, hm, by simp [lower]; omega⟩⟩
      exact False.elim (supported ⟨h, hh, equal, edge⟩)
  have base (z : Nat) : ∀ p ∈ g, p.z = z → touchesGround g = true := by
    induction z with
    | zero =>
      intro p hp flat
      exact List.any_eq_true.mpr ⟨p, hp, by simpa using flat⟩
    | succ z ih =>
      intro p hp atLevel
      exact ih {p with z := p.z - 1} (preb p hp (by omega)) (by simp [atLevel])
  obtain ⟨p, hp⟩ := adhesionGroup_has_site raw height hg
  exact base p.z p hp rfl

theorem collapse_eq_of_solid_columns (c : Config) (empty : α) (role : α → Role)
    (raw : Raw c.n α) (height : Nat) (cap : c.H ≤ height)
    (emptyRole : ∀ cell, role cell = .empty ↔ cell = empty)
    (solid : ∀ p ∈ occupied (role ∘ raw) height, p.z > 0 → role (raw {p with z := p.z - 1}) ≠ .empty) :
    collapse c empty role raw height = fun z q => raw ⟨z.val, q⟩ :=
  collapse_eq_raw_when_all_fixed c empty role raw height cap emptyRole
    (solid_columns_fixed (role ∘ raw) height solid)

theorem fusionGroups_sites_crystal (raw : Raw n Role) (height : Nat)
    {g : Group n} (group : g ∈ fusionGroups raw height) {p : Site n} (mem : p ∈ g) : raw p = .C := by
  have present := components_subset _ _ group mem
  simpa using (List.mem_filter.mp present).2

theorem fusionGroups_empty_of_no_crystal (raw : Raw n Role) (height : Nat)
    (condition : ∀ p, raw p ≠ .C) : fusionGroups raw height = [] := by
  have empty : ((sites n height).filter fun p => raw p == .C) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p _
    simp [condition p]
  simp [fusionGroups, empty, components]

theorem fusionGroup_covers_vertical_run (raw : Raw n Role) (height : Nat) (q : Fin n)
    (allCrystal : ∀ z < height, raw ⟨z, q⟩ = .C) {z : Nat} (within : z < height) :
    ∃ g ∈ fusionGroups raw height, (⟨z, q⟩ : Site n) ∈ g ∧ (⟨height - 1, q⟩ : Site n) ∈ g := by
  let domain := (sites n height).filter fun p => raw p == .C
  have live (k : Nat) (hk : k < height) : (⟨k, q⟩ : Site n) ∈ domain := by
    have inSites := (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, List.mem_map.mpr ⟨q, by simp, rfl⟩⟩ :
      (⟨k, q⟩ : Site n) ∈ sites n height)
    exact List.mem_filter.mpr ⟨inSites, by simp [allCrystal k hk]⟩
  obtain ⟨g, hg, hp⟩ := components_cover domain (fused raw) (live z within)
  refine ⟨g, hg, hp, ?_⟩
  obtain ⟨seed, _, same⟩ := components_seed _ _ hg
  have atSeed : (⟨z, q⟩ : Site n) ∈ component domain (fused raw) seed := same ▸ hp
  have path : ConnectedIn domain (fused raw) (⟨z, q⟩ : Site n) seed :=
    (reach_iff _ _ _ _).mp atSeed
  have chain (k : Nat) (hk : k < height) (above : z ≤ k) :
      ConnectedIn domain (fused raw) (⟨k, q⟩ : Site n) seed := by
    induction k with
    | zero =>
      have eq : z = 0 := by omega
      simpa [eq] using path
    | succ k ih =>
      by_cases sameLayer : z = k + 1
      · simpa [sameLayer] using path
      · have prev : k < height := by omega
        have bond : fused raw ⟨k + 1, q⟩ ⟨k, q⟩ = true := by
          simp [fused, connected, allCrystal _ hk, allCrystal _ prev]
        exact .step (live _ hk) bond (ih prev (by omega))
  have top : (⟨height - 1, q⟩ : Site n) ∈ component domain (fused raw) seed :=
    (reach_iff _ _ _ _).mpr (chain (height - 1) (by omega) (by omega))
  exact same.symm ▸ top

theorem removeBroken_eq_or_empty (raw : Raw n Role) (fusion : List (Group n)) (p : Site n) :
    removeBroken raw fusion p = raw p ∨ removeBroken raw fusion p = .empty := by
  unfold removeBroken
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem removeBroken_eq_of_not_member (raw : Raw n Role) (fusion : List (Group n)) (p : Site n)
    (untouched : ∀ g ∈ fusion, p ∉ g) : removeBroken raw fusion p = raw p := by
  unfold removeBroken
  split
  · rename_i deleted
    obtain ⟨g, hg, includes⟩ := List.any_eq_true.mp deleted
    exact False.elim (untouched g (List.mem_filter.mp hg).1 (by simpa using includes))
  · rfl

theorem collapse_spatial_prepared (c : Config) (raw : Raw c.n Role) (height : Nat)
    (fusion : List (Group c.n)) : collapse c .empty id raw height fusion =
      collapse c .empty id (removeBroken raw fusion) height := by
  let live := removeBroken raw fusion
  funext z q
  change select .empty raw (settlement live height []) ⟨z.val, q⟩ =
    select .empty live (settlement live height []) ⟨z.val, q⟩
  unfold select
  split
  · rfl
  · rename_i entry hit
    have origin := List.mem_of_find?_eq_some hit
    have present := settlement_preserves_occupied_source live height origin
    have material := (occupied_iff _ _ _).mp present |>.2
    exact ((removeBroken_eq_or_empty raw fusion entry.2).resolve_right material).symm

theorem collapse_spatial_exists_F (c : Config) (raw : Raw c.n Role) (fusion : List (Group c.n))
    (bounded : ∀ p, c.H ≤ p.z → raw p = .empty) :
    ∃ input : Skeleton c, collapse c .empty id raw c.H fusion = spatialF input := by
  let live := removeBroken raw fusion
  let input : Skeleton c := fun z q => live ⟨z.val, q⟩
  have liveRaw : Grid.raw .empty input = live := by
    funext p
    rcases p with ⟨z, q⟩
    by_cases inside : z < c.H
    · simp [Grid.raw, input, inside]
    · simp only [Grid.raw, live, removeBroken, dite_eq_right inside]
      rw [bounded _ (Nat.le_of_not_gt inside)]
      split <;> rfl
  refine ⟨input, ?_⟩
  rw [collapse_spatial_prepared, spatialF, liveRaw]

theorem collapse_mask_of_separate_fusion (c : Config) (empty : α) (role : α → Role)
    (raw : Raw c.n α) (mask : Site c.n → Bool) (emptyRole : role empty = .empty)
    (separate : ∀ g ∈ fusionGroups (role ∘ raw) c.H,
      (∀ p ∈ g, mask p = true) ∨ (∀ p ∈ g, mask p = false)) :
    let kept : Raw c.n α := fun p => if mask p then raw p else empty
    collapse c empty role kept c.H (fusionGroups (role ∘ raw) c.H) =
      collapse c empty role kept c.H := by
  let kept : Raw c.n α := fun p => if mask p then raw p else empty
  let fusion := fusionGroups (role ∘ raw) c.H
  have noChange : removeBroken (role ∘ kept) fusion = role ∘ kept := by
    funext p
    unfold removeBroken
    split
    · rename_i deleted
      obtain ⟨g, hg, hasP⟩ := List.any_eq_true.mp deleted
      obtain ⟨included, incomplete⟩ := List.mem_filter.mp hg
      rcases separate g included with keptAll | discardedAll
      · obtain ⟨u, hu, gone⟩ := List.any_eq_true.mp incomplete
        have keptU := keptAll u hu
        have live := fusionGroups_sites_crystal (role ∘ raw) c.H included hu
        change (role (raw u)) = .C at live
        change (role (kept u) == .empty) = true at gone
        simp [kept, keptU, live] at gone
      · have rejected := discardedAll p (by simpa using hasP)
        simp [kept, rejected, emptyRole]
    · rfl
  let finish (live : Raw c.n Role) : Grid c α := fun z q =>
    let fixed := (stationaryGroups (adhesionGroups live c.H)).flatten
    select empty kept ((fixed.map fun p => (p, p)) ++ (movingLayers live c.H fixed).foldl (land fixed) []) ⟨z.val, q⟩
  change finish (removeBroken (role ∘ kept) fusion) = finish (role ∘ kept)
  exact congrArg finish noChange

theorem adhesionGroup_constant (raw : Raw n Role) (height : Nat) (f : Site n → α)
    (onEdge : ∀ a ∈ occupied raw height, ∀ b ∈ occupied raw height, connected raw a b = true → f a = f b)
    {g : Group n} (hg : g ∈ adhesionGroups raw height) {p q : Site n} (hp : p ∈ g) (hq : q ∈ g) :
    f p = f q := by
  have path := adhesionGroups_connectedIn raw height hg hp hq
  unfold ConnectedIn at path
  clear hp hq
  induction path with
  | seed _ equal => exact congrArg f (of_decide_eq_true equal)
  | step aLive edge tail ih => exact (onEdge _ aLive _ (reaches_domain tail) edge).trans ih

theorem adhesionGroup_layer_of_no_crystal (raw : Raw n Role) (height : Nat)
    {g : Group n} (hg : g ∈ adhesionGroups raw height) (noCrystal : ∀ p ∈ g, raw p ≠ .C) :
    ∀ a ∈ g, ∀ b ∈ g, a.z = b.z := by
  intro a ha b hb
  have path := adhesionGroups_connectedIn raw height hg ha hb
  unfold ConnectedIn at path
  clear hb
  induction path with
  | seed _ equal => exact congrArg Site.z (of_decide_eq_true equal)
  | @step p q pLive edge tail ih =>
    have qLive := reaches_domain tail
    have back : ConnectedIn (occupied raw height) (connected raw) q p :=
      .step qLive (connected_symmetric raw p q ▸ edge) (.seed pLive (by simp))
    have hq := adhesionGroups_closed raw height hg ha back
    have noncrystal := noCrystal p ha
    have atLevel : p.z = q.z := by
      simp [connected, noncrystal] at edge
      exact edge.1.2
    exact atLevel.trans (ih hq)

theorem adhesionGroup_gap (raw : Raw n Role) (height gap : Nat)
    (blank : ∀ q, raw ⟨gap, q⟩ = .empty)
    {g : Group n} (hg : g ∈ adhesionGroups raw height) {p q : Site n} (hp : p ∈ g) (hq : q ∈ g) :
    p.z < gap ↔ q.z < gap := by
  have cut := adhesionGroup_constant raw height (fun p => decide (p.z < gap)) (by
    intro a ha b hb edge
    have liveA := (occupied_iff raw height a).mp ha |>.2
    have liveB := (occupied_iff raw height b).mp hb |>.2
    have awayA : a.z ≠ gap := fun eq => liveA (by cases a; cases eq; exact blank _)
    have awayB : b.z ≠ gap := fun eq => liveB (by cases b; cases eq; exact blank _)
    simp only [connected, Bool.or_eq_true_iff, Bool.and_eq_true_iff, beq_iff_eq] at edge
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rcases edge with vertical | horizontal
    · rcases vertical.2 with up | down <;> omega
    · have equal := horizontal.1.2
      omega) hg hp hq
  exact ⟨fun h => of_decide_eq_true (cut ▸ decide_eq_true h),
    fun h => of_decide_eq_true (cut.symm ▸ decide_eq_true h)⟩

theorem lands_same_row (fixed : Group n) (blocks : List (Group n)) (source target : Nat)
    (row : ∀ g ∈ blocks, ∀ p ∈ g, p.z = source)
    (clear : ∀ g ∈ blocks, ∀ p ∈ g, ∀ b ∈ fixed, b.q = p.q → b.z < target)
    (floor : ∀ g ∈ blocks, g ≠ [] → target = 0 ∨
      ∃ p ∈ g, ∃ b ∈ fixed, b.q = p.q ∧ b.z + 1 = target ∧ b.z < source)
    (placed : List (Site n × Site n)) (earlier : ∀ e ∈ placed, e.2.z = source) {dest src : Site n} :
    (dest, src) ∈ blocks.foldl (land fixed) placed ↔
      (dest, src) ∈ placed ∨ (dest = ⟨target, src.q⟩ ∧ ∃ g ∈ blocks, src ∈ g) := by
  have atHeight (history : List (Site n × Site n)) (histRow : ∀ e ∈ history, e.2.z = source)
      (g : Group n) (safe : ∀ p ∈ g, ∀ b ∈ fixed, b.q = p.q → b.z < target)
      (hasFloor : target = 0 ∨ ∃ p ∈ g, ∃ b ∈ fixed, b.q = p.q ∧ b.z + 1 = target ∧ b.z < source) :
      landingHeight g fixed history source = target := by
    have ignored : (history.filter (fun o => o.2.z < source)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro e he
      simp [histRow e he]
    have sameHeight : landingHeight g fixed history source = landingHeight g fixed [] source := by
      simp only [landingHeight, ignored, List.filter_nil]
    rw [sameHeight]
    apply Nat.le_antisymm
    · by_cases bound : landingHeight g fixed [] source ≤ target
      · exact bound
      · obtain ⟨p, hp, b, same, level, old⟩ := landingHeight_blocker g fixed [] source (by omega)
        rcases old with hb | ⟨_, impossible⟩
        · have below := safe p hp b hb same.symm
          omega
        · simp at impossible
    · rcases hasFloor with zero | ⟨p, hp, b, hb, col, top, below⟩
      · simp [zero]
      · have height := landingHeight_above g fixed [] source b p col hp (Or.inl ⟨hb, below⟩)
        omega
  induction blocks generalizing placed with
  | nil => simp
  | cons g rest ih =>
    have restRow : ∀ b ∈ rest, ∀ p ∈ b, p.z = source := fun b hb => row b (List.mem_cons_of_mem _ hb)
    have restClear : ∀ b ∈ rest, ∀ p ∈ b, ∀ v ∈ fixed, v.q = p.q → v.z < target :=
      fun b hb => clear b (List.mem_cons_of_mem _ hb)
    have restFloor : ∀ b ∈ rest, b ≠ [] → target = 0 ∨
        ∃ p ∈ b, ∃ v ∈ fixed, v.q = p.q ∧ v.z + 1 = target ∧ v.z < source :=
      fun b hb => floor b (List.mem_cons_of_mem _ hb)
    have newRow : ∀ e ∈ land fixed placed g, e.2.z = source := by
      intro e mem
      rcases land_source fixed placed g mem with past | ⟨new, _⟩
      · exact earlier e past
      · exact row g (by simp) e.2 new
    change (dest, src) ∈ rest.foldl (land fixed) (land fixed placed g) ↔ _
    refine (ih restRow restClear restFloor (land fixed placed g) newRow).trans ?_
    cases g with
    | nil => simp [land]
    | cons first tail =>
      have sourceRow : first.z = source := row (first :: tail) (by simp) first (by simp)
      have landed := atHeight placed earlier (first :: tail) (clear _ (by simp)) (floor _ (by simp) (by simp))
      simp only [land, sourceRow, landed, List.mem_append, List.mem_map, Prod.mk.injEq, List.mem_cons]
      grind

def occupiedRow (raw : Raw n Role) (height z : Nat) : Group n :=
  (occupied raw height).filter (·.z == z)

def hasFloor (fixed : Group n) (target source : Nat) (p : Site n) : Bool :=
  fixed.any fun b => (b.q == p.q) && (b.z + 1 == target) && (b.z < source)

theorem settlement_place_row (raw : Raw n Role) (height source target : Nat)
    (fixedSpec : ∀ p, p ∈ (stationaryGroups (adhesionGroups raw height)).flatten ↔
      p ∈ occupied raw height ∧ p.z ≠ source)
    (noncrystal : ∀ p ∈ occupiedRow raw height source, raw p ≠ .C)
    (clear : ∀ p ∈ occupiedRow raw height source, ∀ b ∈ occupied raw height, b.z ≠ source →
      b.q = p.q → b.z < target)
    (support : target = 0 ∨ ∀ p ∈ occupiedRow raw height source,
      Reaches (occupiedRow raw height source) (connected raw)
        (hasFloor (stationaryGroups (adhesionGroups raw height)).flatten target source) p)
    {d s : Site n} :
    (d, s) ∈ settlement raw height [] ↔
      (d = s ∧ s ∈ occupied raw height ∧ s.z ≠ source) ∨
      (d = ⟨target, s.q⟩ ∧ s ∈ occupiedRow raw height source) := by
  let fixed := (stationaryGroups (adhesionGroups raw height)).flatten
  let moving := (occupied raw height).filter (fun p => !fixed.contains p && raw p != .C)
  let row := occupiedRow raw height source
  let blocks := movingLayers raw height fixed
  have movingEq : moving = row := by
    apply List.filter_congr
    intro p hp
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true_iff, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
      bne_iff_ne, beq_iff_eq]
    have fixedAt : p ∈ fixed ↔ p.z ≠ source := (fixedSpec p).trans (by simp [hp])
    rw [fixedAt]
    constructor
    · intro h
      by_cases eq : p.z = source
      · exact eq
      · exact False.elim (h.1 eq)
    · intro atRow
      exact ⟨fun h => h atRow, noncrystal p (List.mem_filter.mpr ⟨hp, by simpa using atRow⟩)⟩
  have blockRow {g : Group n} (hg : g ∈ blocks) {p : Site n} (hp : p ∈ g) : p ∈ row := by
    obtain ⟨_, _, layer⟩ := movingLayers_member raw height fixed hg
    have live : p ∈ moving := (layer p hp).2
    rwa [movingEq] at live
  have blockPath {g : Group n} (hg : g ∈ blocks) (nonempty : g ≠ []) : g ∈ components row (connected raw) := by
    obtain ⟨layer, _, hm⟩ := List.mem_flatMap.mp hg
    change g ∈ components (moving.filter (·.z == layer)) (connected raw) at hm
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil g nonempty
    have pLayer := (List.mem_filter.mp (components_subset _ _ hm hp)).2
    have pRow := (List.mem_filter.mp (blockRow hg hp)).2
    have equal : layer = source := by simpa using (of_decide_eq_true pLayer).symm.trans (of_decide_eq_true pRow)
    have filterRow : row.filter (·.z == source) = row := List.filter_eq_self.mpr fun a ha => (List.mem_filter.mp ha).2
    rwa [movingEq, equal, filterRow] at hm
  have allSources : (∃ g ∈ blocks, s ∈ g) ↔ s ∈ row := by
    constructor
    · exact fun ⟨g, hg, hp⟩ => blockRow hg hp
    · intro live
      have sourceIn : source < height := by
        have inside := (occupied_iff _ _ _).mp (List.mem_filter.mp live).1 |>.1
        have equal : s.z = source := by simpa using (List.mem_filter.mp live).2
        omega
      have isRow : s ∈ moving.filter (·.z == source) := List.mem_filter.mpr
        ⟨movingEq.symm ▸ live, (List.mem_filter.mp live).2⟩
      obtain ⟨g, hg, mem⟩ := components_cover _ (connected raw) isRow
      exact ⟨g, List.mem_flatMap.mpr ⟨source, List.mem_range.mpr sourceIn, hg⟩, mem⟩
  have floor : ∀ g ∈ blocks, g ≠ [] → target = 0 ∨
      ∃ p ∈ g, ∃ b ∈ fixed, b.q = p.q ∧ b.z + 1 = target ∧ b.z < source := by
    intro g hg nonempty
    rcases support with zero | paths
    · exact Or.inl zero
    · obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil g nonempty
      obtain ⟨seed, _, equal⟩ := components_seed _ _ (blockPath hg nonempty)
      have into : p ∈ component row (connected raw) seed := equal ▸ hp
      have link : ConnectedIn row (connected raw) p seed := (reach_iff _ _ _ _).mp into
      have path := paths p (blockRow hg hp)
      have witness : ∃ q ∈ g, hasFloor fixed target source q = true := by
        clear hp into
        induction path with
        | seed _ f =>
          apply Exists.intro _
          exact ⟨equal.symm ▸ (show _ ∈ component row (connected raw) seed from (reach_iff _ _ _ _).mpr link), f⟩
        | @step a b aLive edge tail ih =>
          have back : ConnectedIn row (connected raw) b a :=
            .step (reaches_domain tail) (connected_symmetric raw a b ▸ edge) (.seed aLive (by simp))
          exact ih (connectedIn_trans back link)
      obtain ⟨q, hq, supported⟩ := witness
      obtain ⟨b, hb, eq⟩ := List.any_eq_true.mp supported
      simp only [Bool.and_eq_true_iff, beq_iff_eq, decide_eq_true_eq] at eq
      exact Or.inr ⟨q, hq, b, hb, eq.1.1, eq.1.2, eq.2⟩
  have landed := lands_same_row fixed blocks source target
    (fun g hg p hp => by simpa using (List.mem_filter.mp (blockRow hg hp)).2)
    (fun g hg p hp b hb col => clear p (blockRow hg hp) b ((fixedSpec b).mp hb).1 ((fixedSpec b).mp hb).2 col)
    floor [] (by simp) (dest := d) (src := s)
  change (d, s) ∈ fixed.map (fun p => (p, p)) ++ blocks.foldl (land fixed) [] ↔ _
  have fixedPairs : (d, s) ∈ fixed.map (fun p => (p, p)) ↔ d = s ∧ s ∈ occupied raw height ∧ s.z ≠ source := by
    constructor
    · intro mem
      obtain ⟨p, hp, eq⟩ := List.mem_map.mp mem
      have same := Prod.mk.inj eq
      exact ⟨same.1.symm.trans same.2, (fixedSpec s).mp (same.2 ▸ hp)⟩
    · rintro ⟨same, live, alt⟩
      exact List.mem_map.mpr ⟨s, (fixedSpec s).mpr ⟨live, alt⟩, by rw [same]⟩
  simp only [List.mem_append, fixedPairs, landed, List.not_mem_nil, false_or, allSources]
  rfl

theorem adhesionGroups_eq_of_shared (raw : Raw n Role) (height : Nat) {g h : Group n}
    (hg : g ∈ adhesionGroups raw height) (hh : h ∈ adhesionGroups raw height)
    {p : Site n} (inG : p ∈ g) (inH : p ∈ h) : g = h := by
  obtain ⟨a, _, rfl⟩ := components_seed _ _ hg
  obtain ⟨b, _, rfl⟩ := components_seed _ _ hh
  exact component_eq_of_shared _ _ (fun u v edge => connected_symmetric raw u v ▸ edge) inG inH

theorem adhesionGroup_crosses_level (raw : Raw n Role) (height level : Nat) {g : Group n}
    (hg : g ∈ adhesionGroups raw height) {a b : Site n} (ha : a ∈ g) (hb : b ∈ g)
    (low : a.z ≤ level) (high : level < b.z) :
    ∃ q : Fin n, (⟨level, q⟩ : Site n) ∈ g ∧ (⟨level + 1, q⟩ : Site n) ∈ g ∧
      raw ⟨level, q⟩ = .C ∧ raw ⟨level + 1, q⟩ = .C := by
  have path := adhesionGroups_connectedIn raw height hg ha hb
  unfold ConnectedIn at path
  clear hb
  induction path with
  | seed _ equal =>
    have same := congrArg Site.z (of_decide_eq_true equal)
    omega
  | @step p q pLive edge tail ih =>
    have qLive := reaches_domain tail
    have inG := adhesionGroups_closed raw height hg ha
      (.step qLive (connected_symmetric raw p q ▸ edge) (.seed pLive (by simp)))
    by_cases qLow : q.z ≤ level
    · exact ih inG qLow
    · have crosses : raw p = .C ∧ raw q = .C ∧ p.q = q.q ∧ q.z = p.z + 1 := by
        simp only [connected, Bool.or_eq_true_iff, Bool.and_eq_true_iff, beq_iff_eq] at edge
        rcases edge with vertical | horizontal
        · have ⟨⟨⟨rp, rq⟩, same⟩, steps⟩ := vertical
          rcases steps with upward | downward
          · exact ⟨rp, rq, same, upward.symm⟩
          · omega
        · have equal := horizontal.1.2
          omega
      obtain ⟨rp, rq, col, step⟩ := crosses
      have atLevel : p.z = level := by omega
      have atNext : q.z = level + 1 := by omega
      have aEq : p = (⟨level, p.q⟩ : Site n) := by cases p; exact congrArg (fun z => Site.mk z _) atLevel
      have bEq : q = (⟨level + 1, p.q⟩ : Site n) := by
        cases q
        exact (congrArg (fun z => Site.mk z _) atNext).trans (congrArg (Site.mk _) col.symm)
      exact ⟨p.q, aEq ▸ ha, bEq ▸ inG, aEq ▸ rp, bEq ▸ rq⟩

theorem settlement_reflects_column_order (raw : Raw n Role) (height : Nat) (fusion : List (Group n))
    {a b u v : Site n} (left : (a, u) ∈ settlement raw height fusion)
    (right : (b, v) ∈ settlement raw height fusion) (same : a.q = b.q) (below : a.z < b.z) : u.z < v.z := by
  have col := ((settlement_column _ _ _ left).symm.trans same).trans (settlement_column _ _ _ right)
  rcases Nat.lt_trichotomy u.z v.z with okay | equal | wrong
  · exact okay
  · have sitesEq : u = v := by cases u; cases v; cases equal; cases col; rfl
    have landsEq := settlement_unique_destination _ _ _ left (sitesEq.symm ▸ right)
    exact False.elim ((Nat.ne_of_lt below) (congrArg Site.z landsEq))
  · have reverse := settlement_ordered raw height fusion (b, v) right (a, u) left col.symm wrong
    exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt below) reverse)

theorem settlement_crystal_group_fixed (raw : Raw n Role) (height : Nat) {p d : Site n}
    (origin : (d, p) ∈ settlement raw height []) (crystal : raw p = .C) :
    ∃ g ∈ stationaryGroups (adhesionGroups raw height), p ∈ g := by
  let fixed := (stationaryGroups (adhesionGroups raw height)).flatten
  change (d, p) ∈ fixed.map (fun q => (q, q)) ++ (movingLayers raw height fixed).foldl (land fixed) [] at origin
  rcases List.mem_append.mp origin with stationary | moved
  · obtain ⟨q, fixedQ, equals⟩ := List.mem_map.mp stationary
    cases equals
    exact List.mem_flatten.mp fixedQ
  · rcases landing_source _ _ [] moved with impossible | ⟨_, g, hg, hp⟩
    · simp at impossible
    · obtain ⟨_, _, row⟩ := movingLayers_member raw height fixed hg
      have role := (List.mem_filter.mp (row p hp).2).2
      simp [crystal] at role

/-- An occupied cell directly above a stationary cell is stationary as well. -/
theorem stationary_cell_above (raw : Raw n Role) (height z : Nat) (q : Fin n)
    (below : (⟨z, q⟩ : Site n) ∈ (stationaryGroups (adhesionGroups raw height)).flatten)
    (above : (⟨z + 1, q⟩ : Site n) ∈ occupied raw height) :
    (⟨z + 1, q⟩ : Site n) ∈ (stationaryGroups (adhesionGroups raw height)).flatten := by
  let groups := adhesionGroups raw height
  obtain ⟨g, fixed, hp⟩ := List.mem_flatten.mp below
  obtain ⟨h, hh, hq⟩ := adhesionGroups_cover raw height above
  by_cases same : h = g
  · exact List.mem_flatten.mpr ⟨h, same.symm ▸ fixed, hq⟩
  have member : h ∈ stationaryGroups groups := by
    apply stationaryGroups_greatest groups (h :: stationaryGroups groups) _ _ h (by simp)
    · intro a inside
      rcases List.mem_cons.mp inside with rfl | present
      · exact hh
      · exact stationaryGroups_subset groups present
    · intro a inside
      rcases List.mem_cons.mp inside with rfl | present
      · exact Or.inr ⟨g, List.mem_cons_of_mem _ fixed, same, List.any_eq_true.mpr
          ⟨_, hq, List.any_eq_true.mpr ⟨_, hp, by simp⟩⟩⟩
      · rcases stationaryGroups_supported groups present with ground | ⟨b, hb, apart, supporting⟩
        · exact Or.inl ground
        · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, apart, supporting⟩
  exact List.mem_flatten.mpr ⟨h, member, hq⟩

theorem fusionGroups_closed_at_edge (raw : Raw n Role) (height : Nat) {g : Group n}
    (hg : g ∈ fusionGroups raw height) {a b : Site n} (ha : a ∈ g)
    (hBound : b.z < height) (bond : fused raw b a = true) : b ∈ g := by
  let domain := (sites n height).filter (fun p => raw p == .C)
  obtain ⟨seed, _, eq⟩ := components_seed domain _ hg
  have live : b ∈ domain := by
    apply List.mem_filter.mpr
    have role := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp bond).1).1
    have siteMem : b ∈ sites n height := by
      cases b
      exact List.mem_flatMap.mpr ⟨_, List.mem_range.mpr hBound, List.mem_map.mpr ⟨_, by simp, rfl⟩⟩
    exact ⟨siteMem, role⟩
  have starts : a ∈ component domain (fused raw) seed := eq ▸ ha
  have path : Reaches domain (fused raw) (fun p => decide (p = seed)) a := (reach_iff _ _ _ _).mp starts
  have enters : b ∈ component domain (fused raw) seed := (reach_iff _ _ _ _).mpr (.step live bond path)
  exact eq.symm ▸ enters

/-- A bijection of columns that preserves the adjacency used by adhesion and fusion. -/
structure ColumnRelabel (n : Nat) where
  forward : Fin n → Fin n
  backward : Fin n → Fin n
  left : ∀ q, backward (forward q) = q
  right : ∀ q, forward (backward q) = q
  adjacent : ∀ a b, ringAdjacent (forward a) (forward b) = ringAdjacent a b

namespace ColumnRelabel

def site (shift : ColumnRelabel n) (p : Site n) : Site n := ⟨p.z, shift.forward p.q⟩

private def symm (shift : ColumnRelabel n) : ColumnRelabel n where
  forward := shift.backward
  backward := shift.forward
  left := shift.right
  right := shift.left
  adjacent := fun a b => by
    have eq := shift.adjacent (shift.backward a) (shift.backward b)
    rw [shift.right, shift.right] at eq
    exact eq.symm

private theorem site_left (shift : ColumnRelabel n) (p : Site n) : shift.symm.site (shift.site p) = p := by
  cases p
  simp [site, symm, shift.left]

private theorem site_right (shift : ColumnRelabel n) (p : Site n) : shift.site (shift.symm.site p) = p := by
  cases p
  simp [site, symm, shift.right]

private theorem col_eq (shift : ColumnRelabel n) {a b : Fin n} :
    shift.forward a = shift.forward b ↔ a = b := by
  constructor
  · intro eq
    simpa only [shift.left] using congrArg shift.backward eq
  · exact congrArg shift.forward

private theorem connected_eq (shift : ColumnRelabel n) (a b : Raw n Role)
    (roles : ∀ p, b (shift.site p) = a p) (p q : Site n) :
    connected b (shift.site p) (shift.site q) = connected a p q := by
  have cols : (shift.forward p.q == shift.forward q.q) = (p.q == q.q) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, shift.col_eq]
  unfold connected
  rw [roles p, roles q]
  simp only [site, cols, shift.adjacent]

private theorem occupied_eq (shift : ColumnRelabel n) (a b : Raw n Role) (H : Nat)
    (roles : ∀ p, b (shift.site p) = a p) (p : Site n) :
    shift.site p ∈ occupied b H ↔ p ∈ occupied a H := by
  rw [occupied_iff, occupied_iff, roles]
  rfl

private theorem connectedIn_map (shift : ColumnRelabel n) {A B : Group n} {e₁ e₂ : Site n → Site n → Bool}
    (domain : ∀ p, shift.site p ∈ B ↔ p ∈ A) (edges : ∀ p q, e₂ (shift.site p) (shift.site q) = e₁ p q)
    {p q : Site n} (path : ConnectedIn A e₁ p q) : ConnectedIn B e₂ (shift.site p) (shift.site q) := by
  apply reaches_map A B e₁ e₂ (fun v => decide (v = q)) (fun v => decide (v = shift.site q)) shift.site
    (fun v hv => (domain v).mpr hv) (fun a _ b _ next => (edges a b).trans next) _ path
  intro v hv same
  have eq : v = q := of_decide_eq_true same
  subst v
  exact .seed ((domain _).mpr hv) (by simp)

private theorem component_at {A : Group n} {e : Site n → Site n → Bool}
    (symmetric : ∀ a b, e a b = true → e b a = true) {g : Group n}
    (group : g ∈ components A e) {p : Site n} (inside : p ∈ g) : g = component A e p := by
  obtain ⟨seed, _, shape⟩ := components_seed _ _ group
  rw [shape]
  exact component_eq_of_shared _ _ symmetric (shape ▸ inside)
    (component_contains_seed A e (components_subset A e group inside))

private theorem components_map (shift : ColumnRelabel n) {A B : Group n} {e₁ e₂ : Site n → Site n → Bool}
    (domain : ∀ p, shift.site p ∈ B ↔ p ∈ A) (edges : ∀ p q, e₂ (shift.site p) (shift.site q) = e₁ p q)
    (symB : ∀ a b, e₂ a b = true → e₂ b a = true)
    {g : Group n} (group : g ∈ components A e₁) :
    ∃ h ∈ components B e₂, ∀ p, shift.site p ∈ h ↔ p ∈ g := by
  obtain ⟨seed, source, shape⟩ := components_seed A e₁ group
  obtain ⟨h, hh, hit⟩ := components_cover B e₂ ((domain seed).mpr source)
  refine ⟨h, hh, fun p => ?_⟩
  have target := component_at symB hh hit
  simp only [shape, target, component, reach_iff]
  constructor
  · intro path
    have backDomain (q : Site n) : shift.symm.site q ∈ A ↔ q ∈ B := by
      rw [← domain, shift.site_right]
    have backEdges (q s : Site n) : e₁ (shift.symm.site q) (shift.symm.site s) = e₂ q s := by
      rw [← edges, shift.site_right, shift.site_right]
    have back := shift.symm.connectedIn_map backDomain backEdges path
    simpa only [ConnectedIn, shift.site_left] using back
  · intro path
    exact shift.connectedIn_map domain edges (show ConnectedIn A e₁ p seed from path)

private theorem adhesion_map (shift : ColumnRelabel n) (a b : Raw n Role) (H : Nat)
    (roles : ∀ p, b (shift.site p) = a p) {g : Group n} (group : g ∈ adhesionGroups a H) :
    ∃ h ∈ adhesionGroups b H, ∀ p, shift.site p ∈ h ↔ p ∈ g :=
  shift.components_map (shift.occupied_eq a b H roles) (shift.connected_eq a b roles)
    (fun x y h => connected_symmetric b x y ▸ h) group

private theorem supports_map (shift : ColumnRelabel n) {g h u v : Group n}
    (upper : ∀ p, shift.site p ∈ u ↔ p ∈ g) (lower : ∀ p, shift.site p ∈ v ↔ p ∈ h)
    (edge : supports g h = true) : supports u v = true := by
  obtain ⟨a, ha, rest⟩ := List.any_eq_true.mp edge
  obtain ⟨b, hb, contact⟩ := List.any_eq_true.mp rest
  have col := beq_iff_eq.mp (Bool.and_eq_true_iff.mp contact).1
  have level := (Bool.and_eq_true_iff.mp contact).2
  exact List.any_eq_true.mpr ⟨shift.site a, (upper a).mpr ha, List.any_eq_true.mpr
    ⟨shift.site b, (lower b).mpr hb, Bool.and_eq_true_iff.mpr
      ⟨beq_iff_eq.mpr (congrArg shift.forward col), level⟩⟩⟩

private theorem fixed_forward (shift : ColumnRelabel n) (a b : Raw n Role) (H : Nat)
    (roles : ∀ p, b (shift.site p) = a p) {p : Site n}
    (fixed : p ∈ (stationaryGroups (adhesionGroups a H)).flatten) :
    shift.site p ∈ (stationaryGroups (adhesionGroups b H)).flatten := by
  let A := adhesionGroups a H
  let B := adhesionGroups b H
  classical
  let image := B.filter fun h => decide (∃ g ∈ stationaryGroups A, ∀ v, shift.site v ∈ h ↔ v ∈ g)
  have member (h : Group n) : h ∈ image ↔
      h ∈ B ∧ ∃ g ∈ stationaryGroups A, ∀ v, shift.site v ∈ h ↔ v ∈ g := by
    simp [image]
  have closed (h : Group n) (inside : h ∈ image) : touchesGround h = true ∨
      ∃ j ∈ image, h ≠ j ∧ supports h j = true := by
    obtain ⟨hB, g, gFixed, maps⟩ := (member h).mp inside
    rcases stationaryGroups_supported A gFixed with ground | ⟨w, wFixed, apart, holds⟩
    · obtain ⟨v, hv, zero⟩ := List.any_eq_true.mp ground
      exact Or.inl (List.any_eq_true.mpr ⟨_, (maps v).mpr hv, zero⟩)
    · obtain ⟨j, jB, cross⟩ := shift.adhesion_map a b H roles (stationaryGroups_subset A wFixed)
      have diff : h ≠ j := by
        intro same
        obtain ⟨v, hv, _⟩ := List.any_eq_true.mp holds
        have inW := (cross v).mp (same ▸ (maps v).mpr hv)
        exact apart (adhesionGroups_eq_of_shared a H (stationaryGroups_subset A gFixed)
          (stationaryGroups_subset A wFixed) hv inW)
      exact Or.inr ⟨j, (member j).mpr ⟨jB, w, wFixed, cross⟩, diff, shift.supports_map maps cross holds⟩
  obtain ⟨g, hg, hp⟩ := List.mem_flatten.mp fixed
  obtain ⟨h, hh, maps⟩ := shift.adhesion_map a b H roles (stationaryGroups_subset A hg)
  exact List.mem_flatten.mpr ⟨h, stationaryGroups_greatest B image (fun x hx => ((member x).mp hx).1)
    closed h ((member h).mpr ⟨hh, g, hg, maps⟩), (maps p).mpr hp⟩

private theorem fixed_eq (shift : ColumnRelabel n) (a b : Raw n Role) (H : Nat)
    (roles : ∀ p, b (shift.site p) = a p) (p : Site n) :
    shift.site p ∈ (stationaryGroups (adhesionGroups b H)).flatten ↔
      p ∈ (stationaryGroups (adhesionGroups a H)).flatten := by
  constructor
  · intro hit
    have back (q : Site n) : a (shift.symm.site q) = b q := by rw [← roles, shift.site_right]
    simpa only [shift.site_left] using shift.symm.fixed_forward b a H back hit
  · exact shift.fixed_forward a b H roles

private theorem moving_map (shift : ColumnRelabel n) (a b : Raw n Role) (H : Nat)
    (roles : ∀ p, b (shift.site p) = a p) {g : Group n}
    (group : g ∈ movingLayers a H (stationaryGroups (adhesionGroups a H)).flatten) :
    ∃ h ∈ movingLayers b H (stationaryGroups (adhesionGroups b H)).flatten,
      ∀ p, shift.site p ∈ h ↔ p ∈ g := by
  obtain ⟨z, hz, row⟩ := List.mem_flatMap.mp group
  let band (raw : Raw n Role) := (((occupied raw H).filter fun p =>
    !(stationaryGroups (adhesionGroups raw H)).flatten.contains p && raw p != .C).filter (·.z == z))
  change g ∈ components (band a) (connected a) at row
  have domain (p : Site n) : shift.site p ∈ band b ↔ p ∈ band a := by
    simp only [band, List.mem_filter, Bool.and_eq_true_iff, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, bne_iff_ne, shift.occupied_eq a b H roles, shift.fixed_eq a b H roles, roles]
    rfl
  obtain ⟨h, hh, mapped⟩ := shift.components_map domain (shift.connected_eq a b roles)
    (fun x y h => connected_symmetric b x y ▸ h) row
  exact ⟨h, List.mem_flatMap.mpr ⟨z, hz, hh⟩, mapped⟩

private theorem landed_block (fixed : Group n) (blocks : List (Group n))
    (placed : List (Site n × Site n)) {g : Group n} (group : g ∈ blocks) (nonempty : g ≠ []) :
    ∃ z, ∀ p ∈ g, (⟨z, p.q⟩, p) ∈ blocks.foldl (land fixed) placed := by
  induction blocks generalizing placed with
  | nil => simp at group
  | cons b rest ih =>
    rcases List.mem_cons.mp group with rfl | later
    · cases g with
      | nil => exact False.elim (nonempty rfl)
      | cons head tail =>
        exact ⟨landingHeight (head :: tail) fixed placed head.z, fun p hp =>
          lands_retains fixed rest _ (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))⟩
    · exact ih _ later

private theorem fixed_pair (raw : Raw n Role) (H : Nat) {p : Site n}
    (fixed : p ∈ (stationaryGroups (adhesionGroups raw H)).flatten) : (p, p) ∈ settlement raw H [] := by
  obtain ⟨g, hg, hp⟩ := List.mem_flatten.mp fixed
  exact settlement_keeps_fixed raw H [] hg hp

private theorem moving_pair (raw : Raw n Role) (H : Nat) {d p : Site n}
    (placed : (d, p) ∈ settlement raw H [])
    (moving : p ∉ (stationaryGroups (adhesionGroups raw H)).flatten) :
    (d, p) ∈ (movingLayers raw H (stationaryGroups (adhesionGroups raw H)).flatten).foldl
      (land (stationaryGroups (adhesionGroups raw H)).flatten) [] := by
  change (d, p) ∈ _ ++ _ at placed
  rcases List.mem_append.mp placed with stationary | hit
  · obtain ⟨v, hv, he⟩ := List.mem_map.mp stationary
    cases he
    exact False.elim (moving hv)
  · exact hit

private theorem landing_le (shift : ColumnRelabel n) (a b : Raw n Role) (H : Nat)
    (roles : ∀ p, b (shift.site p) = a p) {d e p : Site n}
    (first : (d, p) ∈ settlement a H []) (second : (e, shift.site p) ∈ settlement b H [])
    (moving : p ∉ (stationaryGroups (adhesionGroups a H)).flatten)
    (earlier : ∀ v w : Site n, w.z < p.z → (v, w) ∈ settlement a H [] →
      (shift.site v, shift.site w) ∈ settlement b H []) : d.z ≤ e.z := by
  by_cases positive : 0 < d.z
  · let A := (stationaryGroups (adhesionGroups a H)).flatten
    let B := (stationaryGroups (adhesionGroups b H)).flatten
    let bs := movingLayers b H B
    rcases lands_support A (movingLayers a H A) [] (moving_pair a H first moving) positive with none | witnessed
    · simp at none
    obtain ⟨g, hg, inG, aRows, u, hu, floor, aligned, level, blocker⟩ := witnessed
    obtain ⟨h, hh, maps⟩ := shift.moving_map a b H roles hg
    have hSource : shift.site p ∈ h := (maps p).mpr inG
    have notEmpty : h ≠ [] := by intro gone; simp [gone] at hSource
    obtain ⟨z, rows⟩ := landed_block B bs [] hh notEmpty
    have pair : (⟨z, (shift.site p).q⟩, shift.site p) ∈ settlement b H [] := List.mem_append_right _ (rows _ hSource)
    have sameDest := settlement_unique_destination b H [] pair second
    have sameZ : z = e.z := congrArg Site.z sameDest
    have uRow := rows (shift.site u) ((maps u).mpr hu)
    obtain ⟨_, _, layer⟩ := movingLayers_member a H A hg
    have sameSource : u.z = p.z := (layer u hu).1.trans (layer p inG).1.symm
    have staysBelow : floor.z < z := by
      rcases blocker with atFixed | ⟨w, landed⟩
      · have floorLow : floor.z < (shift.site u).z := by
          change floor.z < u.z
          have descending := settlement_nonascending a H [] first
          omega
        exact lands_above_fixed B bs (p := shift.site floor) (fun g hg x hx y hy => by
          obtain ⟨_, _, layer⟩ := movingLayers_member b H B hg
          exact (layer x hx).1.trans (layer y hy).1.symm) uRow
          ((shift.fixed_eq a b H roles floor).mpr atFixed) (congrArg shift.forward aligned.symm) floorLow
      · have floorPair : (floor, w) ∈ settlement a H [] := List.mem_append_right _ landed
        have uPair : (⟨d.z, u.q⟩, u) ∈ settlement a H [] := List.mem_append_right _ (aRows u hu)
        have wLow : w.z < p.z := by
          rw [← sameSource]
          exact settlement_reflects_column_order a H [] floorPair uPair aligned.symm (by dsimp; omega)
        have shiftedFloor := earlier floor w wLow floorPair
        have uPlaced : (⟨z, (shift.site u).q⟩, shift.site u) ∈ settlement b H [] := List.mem_append_right _ uRow
        have wCol := (settlement_column a H [] floorPair).symm.trans aligned.symm
        exact settlement_ordered b H [] _ shiftedFloor _ uPlaced (congrArg shift.forward wCol)
          (by change w.z < u.z; omega)
    omega
  · omega

/-- Settlement depends on the lower blockers of each moving block, up to column relabeling. -/
private theorem settlement_map (shift : ColumnRelabel n) (a b : Raw n Role) (H : Nat)
    (roles : ∀ p, b (shift.site p) = a p) (dest src : Site n) :
    (shift.site dest, shift.site src) ∈ settlement b H [] ↔ (dest, src) ∈ settlement a H [] := by
  have back (p : Site n) : a (shift.symm.site p) = b p := by rw [← roles, shift.site_right]
  have transfer (k : Nat) : ∀ d p : Site n, p.z = k →
      ((shift.site d, shift.site p) ∈ settlement b H [] ↔ (d, p) ∈ settlement a H []) := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro d p source
      have earlier (v w : Site n) (low : w.z < p.z) := ih w.z (by omega) v w rfl
      have backEarlier (v w : Site n) (low : w.z < (shift.site p).z)
          (placed : (v, w) ∈ settlement b H []) : (shift.symm.site v, shift.symm.site w) ∈ settlement a H [] := by
        apply (earlier (shift.symm.site v) (shift.symm.site w) low).mp
        simpa only [shift.site_right] using placed
      have compare (d e : Site n) (first : (d, p) ∈ settlement a H [])
          (second : (e, shift.site p) ∈ settlement b H []) : shift.site d = e := by
        have col1 := settlement_column a H [] first
        have col2 := settlement_column b H [] second
        by_cases fixed : p ∈ (stationaryGroups (adhesionGroups a H)).flatten
        · have old := settlement_unique_destination a H [] first (fixed_pair a H fixed)
          have new := settlement_unique_destination b H [] second
            (fixed_pair b H ((shift.fixed_eq a b H roles p).mpr fixed))
          rw [old, new]
        · have moved := fun h => fixed ((shift.fixed_eq a b H roles p).mp h)
          have le := shift.landing_le a b H roles first second fixed (fun v w h => (earlier v w h).mpr)
          have old : (shift.symm.site (shift.site d), shift.symm.site (shift.site p)) ∈ settlement a H [] := by
            simpa only [shift.site_left] using first
          have ge := shift.symm.landing_le b a H back second old moved backEarlier
          have vertical : d.z = e.z := Nat.le_antisymm le ge
          have columns : (shift.site d).q = e.q := (congrArg shift.forward col1).trans col2.symm
          cases d
          cases e
          simp only [site, Site.mk.injEq] at vertical columns ⊢
          exact ⟨vertical, columns⟩
      have existsMapped (x y : Raw n Role) (shift : ColumnRelabel n) (maps : ∀ v, y (shift.site v) = x v)
          {e p : Site n} (pair : (e, p) ∈ settlement x H []) : ∃ v, (v, shift.site p) ∈ settlement y H [] := by
        by_cases fixed : p ∈ (stationaryGroups (adhesionGroups x H)).flatten
        · exact ⟨_, fixed_pair y H ((shift.fixed_eq x y H maps p).mpr fixed)⟩
        · have alive := (shift.occupied_eq x y H maps p).mpr (settlement_preserves_occupied_source x H pair)
          have notCrystal : y (shift.site p) ≠ .C := by
            intro crystal
            obtain ⟨g, hg, hp⟩ := settlement_crystal_group_fixed x H pair ((maps p).symm.trans crystal)
            exact fixed (List.mem_flatten.mpr ⟨g, hg, hp⟩)
          exact settlement_noncrystal_origin y H [] alive notCrystal (by simp)
      constructor
      · intro newest
        obtain ⟨e, original⟩ := existsMapped b a shift.symm back newest
        rw [shift.site_left] at original
        have aligned := compare e (shift.site d) original newest
        have equal := congrArg shift.symm.site aligned
        simp only [shift.site_left] at equal
        exact equal ▸ original
      · intro original
        obtain ⟨e, newest⟩ := existsMapped a b shift roles original
        exact (compare d e original newest).symm ▸ newest
  exact transfer src.z dest src rfl

private theorem select_map (shift : ColumnRelabel n) (a b : Raw n Role) (H : Nat)
    (roles : ∀ p, b (shift.site p) = a p) (dest : Site n) :
    select .empty b (settlement b H []) (shift.site dest) = select .empty a (settlement a H []) dest := by
  by_cases live : select .empty a (settlement a H []) dest ≠ .empty
  · obtain ⟨src, pair, read⟩ := select_origin _ _ _ live
    have mapped := (shift.settlement_map a b H roles dest src).mpr pair
    exact (select_settlement_source .empty id b H [] mapped).trans ((roles src).trans read.symm)
  · have vacant := Classical.not_not.mp live
    by_cases hit : select .empty b (settlement b H []) (shift.site dest) ≠ .empty
    · obtain ⟨src, pair, read⟩ := select_origin _ _ _ hit
      have original := (shift.settlement_map a b H roles dest (shift.symm.site src)).mp
        (by simpa only [shift.site_right] using pair)
      have value := select_settlement_source .empty id a H [] original
      have role := roles (shift.symm.site src)
      rw [shift.site_right] at role
      exact read.trans (role.trans value.symm)
    · exact (Classical.not_not.mp hit).trans vacant.symm

end ColumnRelabel

/-- A column relabeling preserves collapse output at corresponding sites. -/
theorem collapse_relabel (shift : ColumnRelabel c.n) (a b : Raw c.n Role) (height : Nat)
    (roles : ∀ p, b (shift.site p) = a p) (z : Fin c.H) (q : Fin c.n) :
    collapse c .empty id b height [] z (shift.forward q) = collapse c .empty id a height [] z q :=
  shift.select_map a b height roles ⟨z.val, q⟩

private theorem fusion_filter_relabel (shift : ColumnRelabel n) (a b : Raw n Role) (H : Nat)
    (roles : ∀ p, b (shift.site p) = a p) (keepA keepB : Site n → Bool)
    (keeps : ∀ p, keepB (shift.site p) = keepA p) (p : Site n) :
    ((fusionGroups b H).filter (fun g => g.any keepB)).any (·.contains (shift.site p)) =
      ((fusionGroups a H).filter (fun g => g.any keepA)).any (·.contains p) := by
  have forward (x y : Raw n Role) (shift : ColumnRelabel n) (maps : ∀ p, y (shift.site p) = x p)
      (left right : Site n → Bool) (keep : ∀ p, right (shift.site p) = left p)
      (seed : Site n) (hit : ((fusionGroups x H).filter (fun g => g.any left)).any (·.contains seed) = true) :
      ((fusionGroups y H).filter (fun g => g.any right)).any (·.contains (shift.site seed)) = true := by
    obtain ⟨g, hg, inside⟩ := List.any_eq_true.mp hit
    obtain ⟨inFusion, onLayer⟩ := List.mem_filter.mp hg
    let crystals (raw : Raw n Role) := (sites n H).filter (fun p => raw p == .C)
    have domain (v : Site n) : shift.site v ∈ crystals y ↔ v ∈ crystals x := by
      have siteAt (p : Site n) : p ∈ sites n H ↔ p.z < H := by
        have eq := occupied_iff (fun _ : Site n => Role.C) H p
        simpa [occupied] using eq
      simp only [crystals, List.mem_filter, siteAt, maps]
      rfl
    have edges (p q : Site n) : fused y (shift.site p) (shift.site q) = fused x p q := by
      simp only [fused, maps, shift.connected_eq x y maps]
    have symmetric (raw : Raw n Role) (p q : Site n) (h : fused raw p q = true) : fused raw q p = true := by
      simp only [fused, Bool.and_eq_true_iff] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, connected_symmetric raw p q ▸ h.2⟩
    obtain ⟨v, hv, related⟩ := shift.components_map domain edges (symmetric y) inFusion
    obtain ⟨s, hs, level⟩ := List.any_eq_true.mp onLayer
    exact List.any_eq_true.mpr ⟨v, List.mem_filter.mpr ⟨hv, List.any_eq_true.mpr
      ⟨shift.site s, (related s).mpr hs, (keep s).trans level⟩⟩,
      by simpa using (related seed).mpr (by simpa using inside)⟩
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro seen
    have back (p : Site n) : a (shift.symm.site p) = b p := by rw [← roles, shift.site_right]
    have backKeep (p : Site n) : keepA (shift.symm.site p) = keepB p := by
      rw [← keeps, shift.site_right]
    simpa only [shift.site_left] using forward b a shift.symm back keepB keepA backKeep (shift.site p) seen
  · exact forward a b shift roles keepA keepB keeps p

/-- Relabeling preserves whether the fusion component of a site meets a given layer. -/
theorem fusion_touches_relabel (shift : ColumnRelabel n) (a b : Raw n Role) (H layer : Nat)
    (roles : ∀ p, b (shift.site p) = a p) (p : Site n) :
    ((fusionGroups b H).filter (fun g => g.any (·.z == layer))).any (·.contains (shift.site p)) =
      ((fusionGroups a H).filter (fun g => g.any (·.z == layer))).any (·.contains p) :=
  fusion_filter_relabel shift a b H roles _ _ (fun _ => rfl) p

theorem removeBroken_relabel (shift : ColumnRelabel n) (a b lower upper : Raw n Role) (H : Nat)
    (roles : ∀ p, b (shift.site p) = a p) (masked : ∀ p, upper (shift.site p) = lower p) (p : Site n) :
    removeBroken upper (fusionGroups b H) (shift.site p) = removeBroken lower (fusionGroups a H) p := by
  have filters := fusion_filter_relabel shift a b H roles (fun p => lower p == .empty)
    (fun p => upper p == .empty) (fun p => by rw [masked]) p
  unfold removeBroken
  rw [filters, masked]

end TMAM
