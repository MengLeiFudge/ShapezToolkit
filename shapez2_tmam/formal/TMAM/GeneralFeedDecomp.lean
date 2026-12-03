import TMAM.GeneralClosure
import TMAM.StackInverse
import TMAM.SixFiveStacking

namespace TMAM

local macro "feedCore%" id:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.Physics 0 |>.str "TMAM") id.getId.toString)

local macro "feedStack%" id:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.SixFiveStacking 0 |>.str "TMAM") id.getId.toString)

set_option backward.isDefEq.respectTransparency true

variable {c : Config}

private def feedHeight (c : Config) : Nat := 2 * c.H + 1
private def feedRaw (D U : Skeleton c) := stackInput spatial D U
private def feedTable (D U : Skeleton c) := settlement (feedRaw D U) (feedHeight c) []
private def feedFixed (D U : Skeleton c) :=
  (stationaryGroups (adhesionGroups (feedRaw D U) (feedHeight c))).flatten
private def feedGroups (D U : Skeleton c) (z : Nat) :=
  (feedStack% movingRowStack) (feedRaw D U) (feedHeight c) (feedFixed D U) z
private def blankLower (c : Config) : Skeleton c := fun _ _ => .empty

/-- The columns and roles of one falling block. -/
abbrev FeedBlock (n : Nat) := List (Fin n × Role)

/-- A row of independent attachments. A blocked attachment is represented by a
    ceiling-height contribution to the column tops, with no visible material. -/
structure FeedRow (n : Nat) where
  blocked : List (Fin n)
  blocks : List (FeedBlock n)
  deriving Inhabited, DecidableEq

private def feedBlock (U : Skeleton c) (g : Group c.n) : FeedBlock c.n :=
  g.map fun p => (p.q, feedRaw (blankLower c) U p)

/-- Compile each upper row. A stationary site becomes a barrier after its own
    row. Moving crystals contribute no block. -/
private def feedRowAt (U : Skeleton c) (z : Nat) : FeedRow c.n :=
  ⟨((feedFixed (blankLower c) U).filter (·.z == z)).map Site.q,
    (feedGroups (blankLower c) U z).map (feedBlock U)⟩

private def blockHits (b : FeedBlock n) (q : Fin n) : Bool := b.any (fun e => e.1 == q)

private def feedMax (xs : List Nat) : Nat := xs.foldl max 0

private theorem feedMax_le {xs : List Nat} {b : Nat} :
    feedMax xs ≤ b ↔ ∀ x ∈ xs, x ≤ b := by
  have aux (ys : List Nat) (a : Nat) : ys.foldl max a ≤ b ↔ a ≤ b ∧ ∀ x ∈ ys, x ≤ b := by
    induction ys generalizing a with
    | nil => simp
    | cons x rest ih => simp [ih, Nat.max_le, and_assoc]
  simp [feedMax, aux]

private theorem feed_all_map {xs : List α} {f : α → β} {P : β → Prop} :
    (∀ x ∈ xs.map f, P x) ↔ ∀ a ∈ xs, P (f a) := by
  constructor
  · intro h a ha; exact h _ (List.mem_map.mpr ⟨a,ha,rfl⟩)
  · intro h x hx; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx; exact h a ha

private theorem feed_all_cons {xs : List α} {a : α} {P : α → Prop} :
    (∀ x ∈ a :: xs, P x) ↔ P a ∧ ∀ x ∈ xs, P x := by simp

private theorem feed_all_append {xs ys : List α} {P : α → Prop} :
    (∀ x ∈ xs ++ ys, P x) ↔ (∀ x ∈ xs, P x) ∧ ∀ x ∈ ys, P x := by
  simp only [List.mem_append, or_imp, forall_and]

private theorem feed_min_le {cap a b : Nat} (below : b < cap) : min cap a ≤ b ↔ a ≤ b := by omega

private def lowerTops (lower : Skeleton c) (q : Fin c.n) : Nat :=
  feedMax ((List.finRange c.H).filterMap fun z => if lower z q != .empty then some (z.val + 1) else none)

def feedLanding (tops : Fin n → Nat) (b : FeedBlock n) : Nat :=
  feedMax (b.map fun e => tops e.1)

private def advanceFeed (cap : Nat) (row : FeedRow n) (tops : Fin n → Nat) (q : Fin n) : Nat :=
  feedMax (tops q :: (if row.blocked.contains q then [cap] else []) ++
    (row.blocks.filter (blockHits · q)).map fun b => min cap (feedLanding tops b + 1))

/-- Tops are the next vacant levels, clamped at the first invisible row. -/
def feedTops (cap : Nat) (rows : Nat → FeedRow n) (initial : Fin n → Nat) : Nat → Fin n → Nat
  | 0 => initial
  | z + 1 => advanceFeed cap (rows z) (feedTops cap rows initial z)

private def feedOutput (cap : Nat) (rows : Nat → FeedRow n) (initial : Fin n → Nat)
    (z : Nat) : List (Site n × Role) :=
  ((rows z).blocks).flatMap fun block =>
    let dst := feedLanding (feedTops cap rows initial z) block
    if dst < cap then block.map (fun e => (⟨dst,e.1⟩, e.2)) else []

/-- Evaluate using the once-settled lower grid and the compiled upper rows. -/
def evalFeedSummary (lower : Skeleton c) (rows : Nat → FeedRow c.n) : Skeleton c :=
  let additions := (List.range c.H).flatMap (feedOutput c.H rows (lowerTops lower))
  fun z q => match additions.find? (fun e => e.1 == ⟨z.val,q⟩) with
    | some e => e.2
    | none => lower z q

/-- The indexed summaries start with the first lifted upper row. -/
def feedSummary (U : Skeleton c) (r : Nat) : FeedRow c.n := feedRowAt U (c.H + 1 + r)

private theorem feedSummary_groups (D U : Skeleton c) (z : Nat) (high : c.H < z) :
    (feedRowAt U z).blocks = (feedGroups D U z).map (feedBlock U) := by
  unfold feedRowAt
  rw [show feedGroups (blankLower c) U z = feedGroups D U z from
    (feedStack% stack_upper_row) _ _ U z high]

private theorem feedSummary_fixed (D U : Skeleton c) (z : Nat) (high : c.H < z) (q : Fin c.n) :
    q ∈ (feedRowAt U z).blocked ↔ (⟨z,q⟩ : Site c.n) ∈ feedFixed D U := by
  unfold feedRowAt
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨r,t⟩, h, rfl⟩
    obtain ⟨hf, hz⟩ := List.mem_filter.mp h
    have same : r = z := beq_iff_eq.mp hz
    subst r
    exact ((feedStack% stack_upper_fixed_iff) (blankLower c) D U high).mp hf
  · intro h
    exact ⟨⟨z,q⟩,List.mem_filter.mpr
      ⟨((feedStack% stack_upper_fixed_iff) (blankLower c) D U high).mpr h, by simp⟩,rfl⟩

private theorem feedPair_source (D U : Skeleton c) {p s : Site c.n}
    (h : (p,s) ∈ feedTable D U) : s.z < c.H ∨ c.H < s.z := by
  obtain ⟨fit, live⟩ := (occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ h)
  by_cases gap : s.z = c.H
  · obtain ⟨z,q⟩ := s
    change z = c.H at gap
    subst z
    exact (live ((feedStack% stack_gap) D U q)).elim
  · omega

private theorem feedBlock_value (D U : Skeleton c) (z : Nat) (high : c.H < z)
    {g : Group c.n} (hg : g ∈ feedGroups D U z) {s : Site c.n} (hs : s ∈ g) :
    (s.q, feedRaw D U s) ∈ feedBlock U g := by
  have row : s.z = z := (feedStack% movingRowStack_level) _ _ _ hg hs
  exact List.mem_map.mpr ⟨s,hs,congrArg (s.q, ·) ((feedStack% stack_read_upper) (blankLower c) D U s (by omega))⟩

private theorem feedBlock_column {U : Skeleton c} {g : Group c.n} {q : Fin c.n} :
    blockHits (feedBlock U g) q = true ↔ ∃ s ∈ g, s.q = q := by
  simp [blockHits, feedBlock, List.any_eq_true, beq_iff_eq]

private theorem feedPair_at_row (D U : Skeleton c) (z : Nat)
    {p s : Site c.n} (hs : s.z = z) (h : (p,s) ∈ feedTable D U) :
    (p = s ∧ s ∈ feedFixed D U) ∨
      ∃ g ∈ feedGroups D U z, s ∈ g ∧
        p = ⟨(feedCore% landingHeight) g (feedFixed D U) (feedTable D U) z,s.q⟩ := by
  have split : (p,s) ∈ (feedFixed D U).map (fun a => (a,a)) ++
        ((feedCore% movingLayers) (feedRaw D U) (feedHeight c) (feedFixed D U)).foldl
          ((feedCore% land) (feedFixed D U)) [] := h
  rcases List.mem_append.mp split with fixed | moved
  · obtain ⟨a,inFixed,eq⟩ := List.mem_map.mp fixed
    cases eq
    exact Or.inl ⟨rfl,inFixed⟩
  · rcases landing_source (feedFixed D U) _ [] moved with impossible | ⟨_,g,hg,inside⟩
    · simp at impossible
    change g ∈ (List.range (feedHeight c)).flatMap (feedGroups D U) at hg
    obtain ⟨r,within,group⟩ := List.mem_flatMap.mp hg
    have level : s.z = r := (feedStack% movingRowStack_level) _ _ _ group inside
    subst z
    subst r
    have same := (feedStack% stack_block_origin) D U group inside (List.mem_range.mp within)
    exact Or.inr ⟨g,group,inside,settlement_unique_destination _ _ _ h same⟩

private theorem feedLanding_le (D U : Skeleton c) (z : Nat) (g : Group c.n) (bound : Nat) :
    (feedCore% landingHeight) g (feedFixed D U) (feedTable D U) z ≤ bound ↔
      ∀ p s : Site c.n, (p,s) ∈ feedTable D U → s.z < z →
        (∃ cell ∈ g, cell.q = p.q) → p.z + 1 ≤ bound := by
  constructor
  · intro le p s pair earlier ⟨cell,mem,col⟩
    exact Nat.le_trans (landingHeight_above _ _ _ _ p cell col.symm mem
      (Or.inr ⟨(p,s),pair,rfl,earlier⟩)) le
  · intro boundAll
    change ((feedFixed D U).filter (·.z < z) ++
      ((feedTable D U).filter (fun e => e.2.z < z)).map Prod.fst).foldl
        (fun top p => if g.any (·.q == p.q) then max top (p.z + 1) else top) 0 ≤ bound
    rw [show ∀ (points : Group c.n) (top : Nat),
      points.foldl (fun top p => if g.any (·.q == p.q) then max top (p.z + 1) else top) top =
        (points.map (fun p => if g.any (·.q == p.q) then p.z + 1 else 0)).foldl max top by
      intro points top
      induction points generalizing top with
      | nil => rfl
      | cons p rest ih => simp only [List.foldl_cons,List.map_cons,ih]; split <;> simp_all]
    apply feedMax_le.mpr
    intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    split
    · rename_i hit
      have cols := List.any_eq_true.mp hit
      have same : ∃ s ∈ g, s.q = p.q := by simpa only [beq_iff_eq] using cols
      rcases List.mem_append.mp hp with fixed | falling
      · obtain ⟨stable,before⟩ := List.mem_filter.mp fixed
        obtain ⟨group,hg,inside⟩ := List.mem_flatten.mp stable
        exact boundAll p p (settlement_keeps_fixed _ _ [] hg inside) (by simpa using before) same
      · obtain ⟨⟨dest,src⟩,hm,rfl⟩ := List.mem_map.mp falling
        obtain ⟨pair,before⟩ := List.mem_filter.mp hm
        exact boundAll dest src pair (by simpa using before) same
    · exact Nat.zero_le _

private theorem feedLower_le (D U : Skeleton c) (q : Fin c.n) (b : Nat) :
    lowerTops (spatialF D) q ≤ b ↔
      ∀ p s : Site c.n, (p,s) ∈ feedTable D U → s.z < c.H → p.q = q → p.z + 1 ≤ b := by
  rw [lowerTops, feedMax_le]
  constructor
  · intro tops p s pair low col
    have before := (feedStack% stack_lower_pairs) D U low |>.mp pair
    have fits : p.z < c.H := Nat.lt_of_le_of_lt (settlement_nonascending _ _ _ before) low
    have live := (collapse_read_origin c _ _ before fits).1
    have active : spatialF D ⟨p.z,fits⟩ q ≠ .empty := by
      simpa [Grid.raw, spatialF, fits, col] using (occupied_iff _ _ _).mp live |>.2
    exact tops _ (List.mem_filterMap.mpr ⟨⟨p.z,fits⟩,by simp,by simp [active]⟩)
  · intro lower h hh
    obtain ⟨z,_,he⟩ := List.mem_filterMap.mp hh
    split at he
    · rename_i live
      cases he
      have existsSrc := (feedStack% stack_lower_dests) D U ⟨z.val,q⟩
      have occupied : (⟨z.val,q⟩ : Site c.n) ∈ occupied (Grid.raw .empty (spatialF D)) c.H :=
        (occupied_iff _ _ _).mpr ⟨z.isLt,by simpa [Grid.raw,z.isLt] using live⟩
      obtain ⟨s,hs,hp⟩ := existsSrc.mpr occupied
      exact lower _ s hp hs rfl
    · contradiction

private theorem advanceFeed_le {cap b : Nat} (below : b < cap) (row : FeedRow n)
    (tops : Fin n → Nat) (q : Fin n) : advanceFeed cap row tops q ≤ b ↔
    tops q ≤ b ∧ q ∉ row.blocked ∧
      ∀ g ∈ row.blocks, blockHits g q = true → feedLanding tops g + 1 ≤ b := by
  simp only [advanceFeed, feedMax_le, feed_all_cons, feed_all_append, feed_all_map, List.mem_filter, and_imp]
  have barrier : (∀ x ∈ (if row.blocked.contains q then [cap] else []), x ≤ b) ↔ q ∉ row.blocked := by
    by_cases h : q ∈ row.blocked <;> simp [h, Nat.not_le_of_lt below]
  rw [barrier]
  simp only [feed_min_le below, and_assoc]

private theorem feedTop_spec (D U : Skeleton c) (r : Nat) (q : Fin c.n) (b : Nat) (below : b < c.H) :
    feedTops c.H (feedSummary U) (lowerTops (spatialF D)) r q ≤ b ↔
      ∀ p s : Site c.n, (p,s) ∈ feedTable D U → s.z < c.H + 1 + r → p.q = q → p.z + 1 ≤ b := by
  induction r generalizing q b with
  | zero =>
    rw [feedTops, feedLower_le]
    constructor
    · intro h p s pair before col
      exact h p s pair ((feedPair_source D U pair).resolve_right (by omega)) col
    · intro h p s pair low col
      exact h p s pair (by omega) col
  | succ r ih =>
    let z := c.H + 1 + r
    let tops := feedTops c.H (feedSummary U) (lowerTops (spatialF D)) r
    have high : c.H < z := by dsimp [z]; omega
    have landing (g : Group c.n) (v : Nat) (vb : v < c.H) :
        feedLanding tops (feedBlock U g) ≤ v ↔
          (feedCore% landingHeight) g (feedFixed D U) (feedTable D U) z ≤ v := by
      rw [feedLanding_le, feedLanding, feedMax_le]
      simp only [feedBlock, List.map_map, feed_all_map, Function.comp_apply]
      constructor
      · intro h p s pair earlier ⟨a,ha,col⟩
        exact (ih a.q v vb).mp (h a ha) p s pair earlier col.symm
      · intro h a ha
        exact (ih a.q v vb).mpr (fun p s pair earlier col => h p s pair earlier ⟨a,ha,col.symm⟩)
    have plusOne (g : Group c.n) : feedLanding tops (feedBlock U g) + 1 ≤ b ↔
        (feedCore% landingHeight) g (feedFixed D U) (feedTable D U) z + 1 ≤ b := by
      cases b with
      | zero => simp
      | succ k => simpa using landing g k (by omega)
    rw [feedTops, advanceFeed_le below, ih q b below]
    change (_ ∧ q ∉ (feedRowAt U z).blocked ∧ ∀ g ∈ (feedRowAt U z).blocks, _) ↔ _
    rw [feedSummary_groups D U z high, feed_all_map]
    constructor
    · rintro ⟨earlier,noFixed,placed⟩ p s pair before col
      by_cases old : s.z < z
      · exact earlier p s pair old col
      have row : s.z = z := by dsimp [z] at *; omega
      rcases feedPair_at_row D U z row pair with ⟨eq,fixed⟩ | ⟨g,hg,hs,eq⟩
      · have source : s = ⟨z,q⟩ := by
          have cq : s.q = q := eq ▸ col
          cases s
          simp_all
        exact (noFixed ((feedSummary_fixed D U z high q).mpr (source ▸ fixed))).elim
      · have matchCol : blockHits (feedBlock U g) q = true := feedBlock_column.mpr
          ⟨s,hs,by simpa [eq] using col⟩
        simpa [eq] using (plusOne g).mp (placed g hg matchCol)
    · intro all
      refine ⟨fun p s pair earlier col => all p s pair (by dsimp [z] at *; omega) col, ?_, ?_⟩
      · intro h
        have fixed := (feedSummary_fixed D U z high q).mp h
        obtain ⟨g,hg,hp⟩ := List.mem_flatten.mp fixed
        have stop := all ⟨z,q⟩ ⟨z,q⟩ (settlement_keeps_fixed _ _ [] hg hp) (by dsimp [z]; omega) rfl
        dsimp [z] at stop
        omega
      · intro g hg hits
        obtain ⟨s,hs,col⟩ := feedBlock_column.mp hits
        have row : s.z = z := (feedStack% movingRowStack_level) _ _ _ hg hs
        have inRange : s.z < feedHeight c := by
          have dom := components_subset _ _ hg hs
          exact ((occupied_iff _ _ _).mp (List.mem_filter.mp (List.mem_filter.mp dom).1).1).1
        have pair := (feedStack% stack_block_origin) D U (row ▸ hg) hs inRange
        apply (plusOne g).mpr
        have result := all _ s pair (by dsimp [z] at *; omega) col
        change (feedCore% landingHeight) g (feedFixed D U) (feedTable D U) s.z + 1 ≤ b at result
        simpa only [row] using result

private theorem feedLanding_spec (D U : Skeleton c) (r : Nat) (g : Group c.n) :
    let z := c.H + 1 + r
    let actual := (feedCore% landingHeight) g (feedFixed D U) (feedTable D U) z
    feedLanding (feedTops c.H (feedSummary U) (lowerTops (spatialF D)) r) (feedBlock U g) =
      min c.H actual := by
  dsimp only
  have le_iff (b : Nat) (below : b < c.H) :
      feedLanding (feedTops c.H (feedSummary U) (lowerTops (spatialF D)) r) (feedBlock U g) ≤ b ↔
        (feedCore% landingHeight) g (feedFixed D U) (feedTable D U) (c.H + 1 + r) ≤ b := by
    rw [feedLanding_le, feedLanding, feedMax_le]
    simp only [feedBlock, List.map_map, feed_all_map, Function.comp_apply]
    constructor
    · intro h p s pair earlier ⟨a,ha,col⟩
      exact (feedTop_spec D U r a.q b below).mp (h a ha) p s pair earlier col.symm
    · intro h a ha
      exact (feedTop_spec D U r a.q b below).mpr
        (fun p s pair earlier col => h p s pair earlier ⟨a,ha,col.symm⟩)
  have tops : ∀ i q, feedTops c.H (feedSummary U) (lowerTops (spatialF D)) i q ≤ c.H := by
    intro i
    induction i with
    | zero =>
      intro q
      apply feedMax_le.mpr
      intro a ha
      obtain ⟨z,_,hz⟩ := List.mem_filterMap.mp ha
      split at hz
      · cases hz; exact z.isLt
      · contradiction
    | succ i ih =>
      intro q
      simp only [feedTops, advanceFeed, feedMax_le, feed_all_cons, feed_all_append, feed_all_map]
      refine ⟨⟨ih q, ?_⟩, fun _ _ => Nat.min_le_left _ _⟩
      split <;> simp
  have capped : feedLanding (feedTops c.H (feedSummary U) (lowerTops (spatialF D)) r) (feedBlock U g) ≤ c.H := by
    simp only [feedLanding, feedMax_le, feed_all_map]
    intro e _
    exact tops r e.1
  have same (x y : Nat) (bound : x ≤ c.H)
      (test : ∀ b < c.H, x ≤ b ↔ y ≤ b) : x = min c.H y := by
    apply Nat.le_antisymm
    · apply Nat.le_min.mpr
      refine ⟨bound, ?_⟩
      by_cases h : x ≤ y
      · exact h
      · exact (test y (by omega)).mpr (Nat.le_refl _)
    · by_cases h : min c.H y ≤ x
      · exact h
      · have yy := (test x (by omega)).mp (Nat.le_refl _)
        omega
  exact same _ _ capped le_iff

private theorem feedOutput_iff (D U : Skeleton c) (p : Site c.n) (fit : p.z < c.H) (value : Role) :
    (p,value) ∈ (List.range c.H).flatMap (feedOutput c.H (feedSummary U) (lowerTops (spatialF D))) ↔
      ∃ s : Site c.n, c.H < s.z ∧ (p,s) ∈ feedTable D U ∧ value = feedRaw D U s := by
  have locate (r : Nat) (g : Group c.n) :
      feedLanding (feedTops c.H (feedSummary U) (lowerTops (spatialF D)) r) (feedBlock U g) =
        min c.H ((feedCore% landingHeight) g (feedFixed D U) (feedTable D U) (c.H + 1 + r)) :=
    feedLanding_spec D U r g
  constructor
  · intro mem
    obtain ⟨r,hr,output⟩ := List.mem_flatMap.mp mem
    have high : c.H < c.H + 1 + r := by omega
    obtain ⟨block,hb,hit⟩ := List.mem_flatMap.mp output
    change block ∈ (feedRowAt U (c.H + 1 + r)).blocks at hb
    rw [feedSummary_groups D U _ high] at hb
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hb
    dsimp only at hit
    split at hit
    · rename_i lands
      obtain ⟨entry,he,eq⟩ := List.mem_map.mp hit
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp he
      obtain ⟨dest,label⟩ := Prod.mk.inj eq
      have row : s.z = c.H + 1 + r := (feedStack% movingRowStack_level) _ _ _ hg hs
      have hr' := List.mem_range.mp hr
      have rowGroup : g ∈ feedGroups D U s.z := row ▸ hg
      have pair := (feedStack% stack_block_origin) D U rowGroup hs (show s.z < feedHeight c by
        unfold feedHeight; omega)
      refine ⟨s,by omega, ?_,label.symm.trans ((feedStack% stack_read_upper) (blankLower c) D U s (by omega))⟩
      rw [locate r g] at dest lands
      change min c.H _ < c.H at lands
      have clamped : min c.H ((feedCore% landingHeight) g (feedFixed D U) (feedTable D U) (c.H + 1 + r)) =
          (feedCore% landingHeight) g (feedFixed D U) (feedTable D U) (c.H + 1 + r) := by omega
      rw [clamped] at dest
      rw [← dest]
      change (⟨(feedCore% landingHeight) g (feedFixed D U) (feedTable D U) s.z,s.q⟩,s) ∈ feedTable D U at pair
      simpa only [row] using pair
    · simp at hit
  · rintro ⟨s,high,pair,rfl⟩
    let r := s.z - (c.H + 1)
    have row : s.z = c.H + 1 + r := by dsimp [r]; omega
    have sourceFit := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ pair)).1
    have bound : r < c.H := by change s.z < 2 * c.H + 1 at sourceFit; dsimp [r]; omega
    refine List.mem_flatMap.mpr ⟨r,List.mem_range.mpr bound,?_⟩
    rcases feedPair_at_row D U _ row pair with ⟨eq,_⟩ | ⟨g,hg,hs,eq⟩
    · have level := congrArg Site.z eq
      omega
    refine List.mem_flatMap.mpr ⟨feedBlock U g, ?_, ?_⟩
    · change feedBlock U g ∈ (feedRowAt U (c.H + 1 + r)).blocks
      rw [feedSummary_groups D U _ (by omega)]
      exact List.mem_map.mpr ⟨g,hg,rfl⟩
    · have level := congrArg Site.z eq
      have actual : (feedCore% landingHeight) g (feedFixed D U) (feedTable D U) (c.H + 1 + r) < c.H := by
        change p.z = (feedCore% landingHeight) g (feedFixed D U) (feedTable D U) (c.H + 1 + r) at level
        omega
      have height := (locate r g).trans (Nat.min_eq_right (Nat.le_of_lt actual))
      dsimp only
      rw [height, ite_eq_left actual]
      exact List.mem_map.mpr ⟨(s.q,feedRaw D U s),feedBlock_value D U _ (by omega) hg hs,
        Prod.ext eq.symm rfl⟩

/-- Paper V, Theorem 4.1, at the spatial-role level. The lower grid is settled
    exactly once, including for unstable inputs. -/
theorem general_feed_decomp (D U : Skeleton c) :
    stack spatial D U = evalFeedSummary (spatialF D) (feedSummary U) := by
  funext z q
  let p : Site c.n := ⟨z.val,q⟩
  let out := (List.range c.H).flatMap (feedOutput c.H (feedSummary U) (lowerTops (spatialF D)))
  let test := fun e : Site c.n × Role => e.1 == p
  change stack spatial D U z q = match out.find? test with
    | some e => e.2
    | none => spatialF D z q
  have read (s : Site c.n) (pair : (p,s) ∈ feedTable D U) :
      stack spatial D U z q = feedRaw D U s := by
    change collapse c .empty id (feedRaw D U) (feedHeight c) [] z q = _
    simpa only [Grid.raw, p, z.isLt, dite_true] using (collapse_read_origin c _ _ pair z.isLt).2
  have readLower (s : Site c.n) (low : s.z < c.H) (pair : (p,s) ∈ feedTable D U) :
      spatialF D z q = feedRaw D U s := by
    have origin := (feedStack% stack_lower_pairs) D U low |>.mp pair
    have lowRead := (collapse_read_origin c _ c.H origin z.isLt).2
    have same := (feedStack% stack_read_lower) D U s (Nat.le_of_lt low)
    exact (show spatialF D z q = Grid.raw .empty D s by
      simpa only [spatialF, Grid.raw, p, z.isLt, dite_true] using lowRead).trans same.symm
  cases chosen : out.find? test with
  | some e =>
    have found : test e = true := List.find?_some chosen
    have matchSite : e.1 = p := beq_iff_eq.mp found
    have entry := List.mem_of_find?_eq_some chosen
    have sameEntry : (p,e.2) = e := Prod.ext matchSite.symm rfl
    obtain ⟨s,_,pair,eq⟩ := (feedOutput_iff D U p z.isLt e.2).mp (sameEntry ▸ entry)
    exact (read s pair).trans eq.symm
  | none =>
    by_cases live : stack spatial D U z q ≠ .empty
    · change select .empty (feedRaw D U) (feedTable D U) p ≠ .empty at live
      obtain ⟨s,pair,eq⟩ := select_origin .empty (feedRaw D U) (feedTable D U) (p := p) live
      rcases feedPair_source D U pair with low | high
      · exact eq.trans (readLower s low pair).symm
      · have hit := (feedOutput_iff D U p z.isLt (feedRaw D U s)).mpr ⟨s,high,pair,rfl⟩
        have absent := List.find?_eq_none.mp chosen _ hit
        simp [test] at absent
    · by_cases base : spatialF D z q = .empty
      · exact (Classical.not_not.mp live).trans base.symm
      · change select .empty (Grid.raw .empty D) (settlement (Grid.raw .empty D) c.H []) p ≠ .empty at base
        obtain ⟨s,pair,_⟩ := select_origin .empty (Grid.raw .empty D)
          (settlement (Grid.raw .empty D) c.H []) (p := p) base
        have low := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ pair)).1
        have origin := (feedStack% stack_lower_pairs) D U low |>.mpr pair
        exact (read s origin).trans (readLower s low origin).symm

/-- For the lower port, equality of once-settled grids is necessary as well. -/
theorem general_lowers_contextual_iff (D E : Skeleton c) :
    (∀ U : Skeleton c, stack spatial D U = stack spatial E U) ↔ spatialF D = spatialF E := by
  constructor
  · intro same
    let trigger : Skeleton c := fun _ _ => .C
    have pure : ∀ z q, trigger z q = .empty ∨ trigger z q = .C := fun _ _ => Or.inr rfl
    simpa only [stack_eq_spatialF_of_crystal_feed _ trigger pure] using same trigger
  · exact fun same U => stack_eq_of_lower_settlement D E U same

private def blockClear (dead : List (Fin n)) (g : FeedBlock n) : Bool :=
  !g.any (fun e => dead.contains e.1)

private def feedDead (rows : Nat → FeedRow n) : Nat → List (Fin n)
  | 0 => []
  | r + 1 =>
    let dead := feedDead rows r
    dead ++ (rows r).blocked ++ ((rows r).blocks.filter (fun g => !blockClear dead g)).flatMap (List.map Prod.fst)

/-- The compact summary drops fixed obstacles and all connected-through-lower-row
    moving blocks that those obstacles force past the ceiling. -/
def pruneFeedSummary (rows : Nat → FeedRow n) (r : Nat) : FeedRow n :=
  ⟨[], (rows r).blocks.filter (blockClear (feedDead rows r))⟩

private theorem clear_iff (dead : List (Fin n)) (g : FeedBlock n) :
    blockClear dead g = true ↔ ∀ e ∈ g, e.1 ∉ dead := by
  simp [blockClear, List.contains_eq_mem]

private theorem dead_next_iff (rows : Nat → FeedRow n) (r : Nat) (q : Fin n) :
    q ∈ feedDead rows (r+1) ↔ q ∈ feedDead rows r ∨ q ∈ (rows r).blocked ∨
      ∃ g ∈ (rows r).blocks, blockClear (feedDead rows r) g = false ∧ blockHits g q = true := by
  simp [feedDead, List.mem_flatMap, List.mem_filter, blockHits, List.any_eq_true, beq_iff_eq, and_assoc]

private theorem feed_prune_tops (cap : Nat) (rows : Nat → FeedRow n) (initial : Fin n → Nat) (r : Nat) :
    let original := feedTops cap rows initial r
    let compact := feedTops cap (pruneFeedSummary rows) initial r
    (∀ q ∈ feedDead rows r, cap ≤ original q) ∧
    (∀ q, q ∉ feedDead rows r → original q = compact q) := by
  dsimp only
  induction r with
  | zero => simp [feedDead,feedTops]
  | succ r ih =>
    let original := feedTops cap rows initial r
    let compact := feedTops cap (pruneFeedSummary rows) initial r
    have clearEq (g : FeedBlock n) (clear : blockClear (feedDead rows r) g = true) :
        feedLanding original g = feedLanding compact g := by
      unfold feedLanding
      congr 1
      exact List.map_congr_left (fun e he => ih.2 e.1 (clear_iff _ _ |>.mp clear e he))
    have blocked (g : FeedBlock n) (bad : blockClear (feedDead rows r) g = false) :
        cap ≤ feedLanding original g := by
      by_cases le : cap ≤ feedLanding original g
      · exact le
      · have all := (feedMax_le.mp (Nat.le_refl (feedLanding original g)))
        have clear := (clear_iff (feedDead rows r) g).mpr fun e he hd =>
          le (Nat.le_trans (ih.1 _ hd) (all _ (List.mem_map.mpr ⟨e,he,rfl⟩)))
        simp [clear] at bad
    constructor
    · intro q hq
      by_cases le : cap ≤ advanceFeed cap (rows r) original q
      · exact le
      have bounds := (advanceFeed_le (Nat.lt_of_not_ge le) (rows r) original q).mp (Nat.le_refl _)
      rcases (dead_next_iff _ _ _).mp hq with earlier | barrier | ⟨g,mem,bad,hit⟩
      · exact (le (Nat.le_trans (ih.1 q earlier) bounds.1)).elim
      · exact (bounds.2.1 barrier).elim
      · have h := bounds.2.2 g mem hit
        have elevated := blocked g bad
        omega
    · intro q hq
      have previous : q ∉ feedDead rows r := fun h => hq ((dead_next_iff _ _ _).mpr (Or.inl h))
      have unblocked : q ∉ (rows r).blocked := fun h => hq ((dead_next_iff _ _ _).mpr (Or.inr (Or.inl h)))
      have relevant (g : FeedBlock n) (mem : g ∈ (rows r).blocks) (hit : blockHits g q = true) :
          blockClear (feedDead rows r) g = true := by
        cases check : blockClear (feedDead rows r) g
        · exact (hq ((dead_next_iff _ _ _).mpr (Or.inr (Or.inr ⟨g,mem,check,hit⟩)))).elim
        · rfl
      change advanceFeed cap (rows r) original q = advanceFeed cap (pruneFeedSummary rows r) compact q
      unfold advanceFeed
      have oldTop : original q = compact q := ih.2 q previous
      simp only [pruneFeedSummary, List.contains_eq_mem, unblocked, List.not_mem_nil,
        decide_false, Bool.false_eq_true, ite_false, oldTop, List.filter_filter]
      have hits : ((rows r).blocks.filter (fun g => blockHits g q && blockClear (feedDead rows r) g)) =
          (rows r).blocks.filter (blockHits · q) := by
        apply List.filter_congr
        intro g hg
        cases hit : blockHits g q
        · simp
        · simp [relevant g hg hit]
      rw [hits]
      congr 2
      apply List.map_congr_left
      intro g hg
      obtain ⟨mem,hit⟩ := List.mem_filter.mp hg
      rw [clearEq g (relevant g mem hit)]

private theorem feed_prune_output (cap : Nat) (rows : Nat → FeedRow n) (initial : Fin n → Nat) (r : Nat) :
    feedOutput cap rows initial r = feedOutput cap (pruneFeedSummary rows) initial r := by
  let original := feedTops cap rows initial r
  let compact := feedTops cap (pruneFeedSummary rows) initial r
  have inv := feed_prune_tops cap rows initial r
  unfold feedOutput
  let emit (top : Fin n → Nat) (g : FeedBlock n) : List (Site n × Role) :=
    if feedLanding top g < cap then g.map (fun e => (⟨feedLanding top g,e.1⟩,e.2)) else []
  change (rows r).blocks.flatMap (emit original) =
    ((rows r).blocks.filter (blockClear (feedDead rows r))).flatMap (emit compact)
  induction (rows r).blocks with
  | nil => rfl
  | cons g rest ih =>
    cases check : blockClear (feedDead rows r) g
    · have dead : cap ≤ feedLanding original g := by
        by_cases le : cap ≤ feedLanding original g
        · exact le
        · have all := feedMax_le.mp (Nat.le_refl (feedLanding original g))
          have clear := (clear_iff (feedDead rows r) g).mpr fun e he hd =>
            le (Nat.le_trans (inv.1 _ hd) (all _ (List.mem_map.mpr ⟨e,he,rfl⟩)))
          simp [clear] at check
      simp [emit, check, Nat.not_lt_of_ge dead, ih]
    · have landing : feedLanding original g = feedLanding compact g := by
        unfold feedLanding
        congr 1
        exact List.map_congr_left (fun e he => inv.2 e.1 ((clear_iff _ _).mp check e he))
      simp [emit, check, landing, ih]

/-- Discarding fixed obstacles and the blocks they permanently occlude preserves
    the result for every lower input. Dynamic overflow still updates column tops. -/
theorem evalFeedSummary_prune (lower : Skeleton c) (rows : Nat → FeedRow c.n) :
    evalFeedSummary lower (pruneFeedSummary rows) = evalFeedSummary lower rows := by
  unfold evalFeedSummary
  have same : feedOutput c.H (pruneFeedSummary rows) (lowerTops lower) =
      feedOutput c.H rows (lowerTops lower) := funext fun r => (feed_prune_output c.H rows (lowerTops lower) r).symm
  rw [same]

theorem general_feed_decomp_compact (D U : Skeleton c) :
    stack spatial D U = evalFeedSummary (spatialF D) (pruneFeedSummary (feedSummary U)) := by
  rw [evalFeedSummary_prune, general_feed_decomp]

/-- Equality of the two compiled inputs allows reuse of their original recipes. -/
theorem general_stack_eq_of_feed_summaries {D E U V : Skeleton c}
    (lower : spatialF D = spatialF E) (upper : pruneFeedSummary (feedSummary U) = pruneFeedSummary (feedSummary V)) :
    stack spatial D U = stack spatial E V := by
  rw [general_feed_decomp_compact, general_feed_decomp_compact, lower, upper]

theorem general_feeds_contextual_iff (U V : Skeleton c) :
    (∀ D : Skeleton c, stack spatial D U = stack spatial D V) ↔
      ∀ D : Skeleton c, evalFeedSummary (spatialF D) (pruneFeedSummary (feedSummary U)) =
        evalFeedSummary (spatialF D) (pruneFeedSummary (feedSummary V)) := by
  simp only [general_feed_decomp_compact]

/-- With an empty floor every retained block fits. The proof uses one unit of
    headroom per source row, independently of width and block geometry. -/
theorem compactFeed_landing_lt_height (U : Skeleton c) (r : Nat) (fit : r < c.H) (g : FeedBlock c.n) :
    feedLanding (feedTops c.H (pruneFeedSummary (feedSummary U)) (fun _ => 0) r) g < c.H := by
  let rows := pruneFeedSummary (feedSummary U)
  have landingBound (tops : Fin c.n → Nat) (k : Nat) (bounds : ∀ q, tops q ≤ k) (b : FeedBlock c.n) :
      feedLanding tops b ≤ k := by
    simp only [feedLanding, feedMax_le, feed_all_map]
    exact fun e _ => bounds e.1
  have topsBound (k : Nat) : ∀ q, feedTops c.H rows (fun _ => 0) k q ≤ k := by
    induction k with
    | zero => simp [feedTops]
    | succ k ih =>
      intro q
      have empty : (rows k).blocked = [] := rfl
      simp only [feedTops, advanceFeed, empty, List.contains_nil, Bool.false_eq_true, ite_false,
        List.singleton_append, feedMax_le, feed_all_cons, feed_all_map]
      exact ⟨Nat.le_succ_of_le (ih q), fun b _ =>
        Nat.le_trans (Nat.min_le_right _ _) (Nat.succ_le_succ (landingBound _ k ih b))⟩
  exact Nat.lt_of_le_of_lt (landingBound _ r (topsBound r) g) fit

/-- Equality on the actual upper rows suffices for representative reuse. -/
theorem evalFeedSummary_congr (lower : Skeleton c) {a b : Nat → FeedRow c.n}
    (same : ∀ r < c.H, a r = b r) : evalFeedSummary lower a = evalFeedSummary lower b := by
  have tops (r : Nat) (bound : r ≤ c.H) :
      feedTops c.H a (lowerTops lower) r = feedTops c.H b (lowerTops lower) r := by
    induction r with
    | zero => rfl
    | succ r ih => rw [feedTops, feedTops, same r (by omega), ih (by omega)]
  have outputs : (List.range c.H).flatMap (feedOutput c.H a (lowerTops lower)) =
      (List.range c.H).flatMap (feedOutput c.H b (lowerTops lower)) := by
    simp only [List.flatMap_def]
    congr 1
    apply List.map_congr_left
    intro r hr
    have fit := List.mem_range.mp hr
    simp only [feedOutput, same r fit, tops r (Nat.le_of_lt fit)]
  unfold evalFeedSummary
  rw [outputs]

/-- Core accounting for Paper V, Theorem 3.1. A stack contributes its retained
    upper cells and lost lower crystals. A pin loses at most one row of ordinary
    cells and inserts at least one pin. -/
theorem general_tail_potential_steps (width : Nat) (ordinary crystal added lost lifted clipped : Nat)
    (pinAdds : 0 < lifted) (clips : clipped ≤ width) (stackChanges : 0 < added + lost) :
    ((ordinary : Int) - crystal) + 1 ≤ (ordinary : Int) + added - (crystal - (lost : Int)) ∧
    ((ordinary : Int) - crystal) + 1 ≤
      (ordinary : Int) + lifted - clipped - (crystal - (lost : Int)) + width := by omega

/-- The terminal potential and the lowest surviving crystal bound the paid tail. -/
theorem general_tail_potential_bound (width height pins stacks : Nat) (start finish : Int)
    (heightPositive : 0 < height) (pinHeight : pins < height)
    (startBound : -((width : Int) * height) ≤ start) (finishBound : finish ≤ (width : Int) * height)
    (gain : (stacks : Int) + pins ≤ finish - start + (width : Int) * pins) :
    stacks + pins ≤ width * (3 * height - 1) := by
  have h := Nat.le_of_lt_succ (show pins < (height - 1) + 1 by omega)
  have scaled := Nat.mul_le_mul_left width h
  have total : width * (3 * height - 1) = 2 * (width * height) + width * (height - 1) := by
    rw [show 3 * height - 1 = 2 * height + (height - 1) by omega, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm width 2, Nat.mul_assoc 2 width height]
  omega

private def feedExample : Config := ⟨2, 2, by decide, by decide⟩
private def leftOrdinary : Skeleton feedExample := fun z q => if z.val = 0 ∧ q.val = 0 then .N else .empty
private def ordinaryCrystal : Skeleton feedExample := fun z q =>
  if z.val = 0 then if q.val = 0 then .N else .C else .empty
private def rightOrdinary : Skeleton feedExample := fun z q => if z.val = 0 ∧ q.val = 1 then .N else .empty

/-- In the cooperation notes, `Cc` and `C.` are interchangeable as upper feeds. -/
theorem general_feed_cc_upper_equiv (D : Skeleton feedExample) :
    stack spatial D ordinaryCrystal = stack spatial D leftOrdinary := by
  rw [general_feed_decomp_compact, general_feed_decomp_compact]
  apply evalFeedSummary_congr
  intro r fit
  have cases : r = 0 ∨ r = 1 := by change r < 2 at fit; omega
  rcases cases with rfl | rfl <;> decide +kernel

/-- Putting `.C` above the same two inputs distinguishes them in the lower port.
    The resulting feeds are still distinguishable when stacked again. -/
theorem general_feed_cc_lower_distinguishable :
    stack spatial leftOrdinary (stack spatial ordinaryCrystal rightOrdinary) ≠
      stack spatial leftOrdinary (stack spatial leftOrdinary rightOrdinary) := by
  intro equal
  let z : Fin feedExample.H := ⟨0,by decide⟩
  let q : Fin feedExample.n := ⟨1,by decide⟩
  have distinct : stack spatial leftOrdinary (stack spatial ordinaryCrystal rightOrdinary) z q ≠
      stack spatial leftOrdinary (stack spatial leftOrdinary rightOrdinary) z q := by decide +kernel
  exact distinct (congrFun (congrFun equal z) q)

/-- The strict potential argument needs a manufacturing invariant. A floating
    ordinary cell can move under a pure crystal trigger without changing inventory. -/
theorem general_feed_unrestricted_stack_can_move_without_inventory_change :
    let floating : Skeleton feedExample := fun z q => if z.val = 1 ∧ q.val = 0 then .N else .empty
    let trigger : Skeleton feedExample := fun z q => if z.val = 0 ∧ q.val = 0 then .C else .empty
    A floating ∧ stack spatial floating trigger = leftOrdinary ∧ floating ≠ leftOrdinary := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · unfold A
    decide +kernel
  · rw [stack_eq_spatialF_of_crystal_feed _ _ (by
      intro z q
      split <;> simp)]
    funext z q
    have bits (x : Fin 2) : x = 0 ∨ x = 1 := by
      have h := x.isLt
      by_cases zero : x.val = 0
      · exact Or.inl (Fin.ext zero)
      · exact Or.inr (Fin.ext (by change x.val = 1; omega))
    rcases bits z with rfl | rfl <;> rcases bits q with rfl | rfl <;> decide
  · intro eq
    have atFloor := congrFun (congrFun eq ⟨0,by decide⟩) ⟨0,by decide⟩
    exact Role.noConfusion (show Role.empty = Role.N from atFloor)

end TMAM
