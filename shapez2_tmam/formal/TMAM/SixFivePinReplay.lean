import TMAM.SixFivePrelift
import TMAM.SixFiveColumnDonors

namespace TMAM

private theorem replay_raw_read (x : Skeleton sixFive) (z : Fin 5) (q : Fin 6) :
    Grid.raw .empty x ⟨z.val,q⟩ = x z q := dite_eq_left z.isLt

private theorem replay_deletes_along {x : Skeleton sixFive} {p v : Site 6} (within : v.z < 5)
    (edge : fused (Grid.raw .empty x) v p = true) (deleted : pinDeletes x p) : pinDeletes x v := by
  obtain ⟨g,hg,inGroup⟩ := deleted
  exact ⟨g,hg,fusionGroups_closed_at_edge _ _ (List.mem_filter.mp hg).1 inGroup within edge⟩

private def replay_crystals (raw : Raw 6 Role) : List (Site 6) :=
  (sites 6 5).filter fun p => raw p == .C

private theorem replay_fusion_path (raw : Raw 6 Role) {g : Group 6} (hg : g ∈ fusionGroups raw 5)
    {a b : Site 6} (ha : a ∈ g) (hb : b ∈ g) : ConnectedIn (replay_crystals raw) (fused raw) a b := by
  obtain ⟨seed,_,identity⟩ := components_seed (replay_crystals raw) (fused raw) hg
  subst g
  have ap : ConnectedIn (replay_crystals raw) (fused raw) a seed := (reach_iff _ _ _ _).mp ha
  have bp : ConnectedIn (replay_crystals raw) (fused raw) b seed := (reach_iff _ _ _ _).mp hb
  exact connectedIn_trans ap (connectedIn_symm (fun p q h => fused_symmetric raw p q ▸ h) bp)

private theorem replay_crystal_domain {raw : Raw 6 Role} {p : Site 6} (mem : p ∈ replay_crystals raw) :
    p.z < 5 ∧ raw p = .C := by
  obtain ⟨site,role⟩ := List.mem_filter.mp mem
  obtain ⟨z,hz,r⟩ := List.mem_flatMap.mp site
  obtain ⟨q,_,eq⟩ := List.mem_map.mp r
  exact ⟨(congrArg Site.z eq) ▸ List.mem_range.mp hz, beq_iff_eq.mp role⟩

private theorem replay_fused_up {raw : Raw 6 Role} {a b : Site 6} (edge : fused raw a b = true)
    (up : a.z < b.z) : b.z = a.z + 1 ∧ b.q = a.q := by
  have bond := fused_connected raw a b edge
  simp only [connected, Bool.or_eq_true_iff, Bool.and_eq_true_iff, beq_iff_eq] at bond
  rcases bond with ⟨⟨⟨_,_⟩,same⟩,next|next⟩ | ⟨⟨_,same⟩,_⟩
  · exact ⟨next.symm,same.symm⟩
  · omega
  · omega

private theorem replay_pinInput_floor (x : Skeleton sixFive) (q : Fin 6) :
    pinInput spatial x ⟨0,q⟩ = if x 0 q = .empty then .empty else .P := by
  change (if Grid.raw .empty x ⟨0,q⟩ != .empty then Role.P else .empty) = _
  rw [show Grid.raw .empty x ⟨0,q⟩ = x 0 q from replay_raw_read x 0 q]
  cases x 0 q <;> rfl

private theorem replay_pinInput_lift (x : Skeleton sixFive) (row : Nat) (q : Fin 6) (h : row < 4) :
    pinInput spatial x ⟨row+1,q⟩ =
      if (pinBroken sixFive (Grid.raw .empty x)).any (·.contains ⟨row,q⟩) then .empty
      else Grid.raw .empty x ⟨row,q⟩ := by
  change (if row < 4 && !(pinBroken sixFive (Grid.raw .empty x)).any (·.contains ⟨row,q⟩)
      then Grid.raw .empty x ⟨row,q⟩ else .empty) = _
  cases (pinBroken sixFive (Grid.raw .empty x)).any (·.contains ⟨row,q⟩) <;> simp [h]

private theorem replay_delete_test (x : Skeleton sixFive) (p : Site 6) :
    (pinBroken sixFive (Grid.raw .empty x)).any (·.contains p) = true ↔ pinDeletes x p := by
  simp only [pinDeletes, List.any_eq_true, List.contains_iff_mem]

private theorem replay_top_deleted {x : Skeleton sixFive} (q : Fin 6)
    (hit : Grid.raw .empty x ⟨4,q⟩ = .C) : pinDeletes x ⟨4,q⟩ := by
  let raw := Grid.raw .empty x
  have live : (⟨4,q⟩ : Site 6) ∈ replay_crystals raw := List.mem_filter.mpr
    ⟨List.mem_flatMap.mpr ⟨4,by decide,List.mem_map.mpr ⟨q,by simp,rfl⟩⟩,beq_iff_eq.mpr hit⟩
  obtain ⟨g,hg,mem⟩ := components_cover (replay_crystals raw) (fused raw) live
  exact ⟨g,List.mem_filter.mpr ⟨hg,List.any_eq_true.mpr ⟨_,mem,rfl⟩⟩,mem⟩

private theorem replay_fused_vertical (raw : Raw 6 Role) (row : Nat) (q : Fin 6)
    (lo : raw ⟨row,q⟩ = .C) (hi : raw ⟨row+1,q⟩ = .C) : fused raw ⟨row,q⟩ ⟨row+1,q⟩ = true := by
  simp [fused, connected, lo, hi]

/-- Retain rows zero through two and replace the upper rows with one trigger tower. -/
def sixFiveReplayTower (x : Skeleton sixFive) (late : Fin 6) : Skeleton sixFive := fun z q =>
  if z.val < 3 then x z q else if q = late then .C else .empty

private theorem replay_tower_raw (x : Skeleton sixFive) (late : Fin 6) (p : Site 6)
    (inGrid : p.z < 5) :
    Grid.raw .empty (sixFiveReplayTower x late) p =
      if p.z < 3 then Grid.raw .empty x p else if p.q = late then .C else .empty := by
  simp [Grid.raw,sixFiveReplayTower,inGrid]

private theorem replay_pair_deleted {x : Skeleton sixFive} (late : Fin 6) (tower : x 2 late = .C) :
    pinDeletes (sixFiveReplayTower x late) ⟨2,late⟩ := by
  let view := Grid.raw .empty (sixFiveReplayTower x late)
  have low : view ⟨2,late⟩ = .C := (replay_raw_read _ 2 late).trans tower
  have mid : view ⟨3,late⟩ = .C := by
    change Grid.raw .empty (sixFiveReplayTower x late) ⟨3,late⟩ = .C
    rw [replay_tower_raw x late ⟨3,late⟩ (by change 3 < 5; decide)]
    simp
  have high : view ⟨4,late⟩ = .C := by
    change Grid.raw .empty (sixFiveReplayTower x late) ⟨4,late⟩ = .C
    rw [replay_tower_raw x late ⟨4,late⟩ (by change 4 < 5; decide)]
    simp
  have midDeleted := replay_deletes_along (show 3 < 5 by decide)
    (replay_fused_vertical view 3 late mid high) (replay_top_deleted late high)
  exact replay_deletes_along (show 2 < 5 by decide)
    (replay_fused_vertical view 2 late low mid) midDeleted

private theorem replay_deletes_transfer {a b : Skeleton sixFive} {late : Fin 6} (p : Site 6)
    (agrees : ∀ p : Site 6, p.z < 3 → Grid.raw .empty a p = Grid.raw .empty b p)
    (onlyBridge : ∀ q, a 2 q = .C → a 3 q = .C → q = late)
    (targetDeleted : pinDeletes b ⟨2,late⟩) (low : p.z < 3) (sourceDeleted : pinDeletes a p) :
    pinDeletes b p := by
  let raw := Grid.raw Role.empty a
  obtain ⟨g,hg,hp⟩ := sourceDeleted
  obtain ⟨group,trigger⟩ := List.mem_filter.mp hg
  obtain ⟨t,ht,level⟩ := List.any_eq_true.mp trigger
  have top : t.z = 4 := beq_iff_eq.mp level
  have path := replay_fusion_path raw group hp ht
  clear hp ht
  unfold ConnectedIn at path
  induction path with
  | seed _ stop =>
    have same := congrArg Site.z (of_decide_eq_true stop)
    omega
  | @step u v hu edge rest ih =>
    obtain ⟨inGrid,cu⟩ := replay_crystal_domain hu
    have cv := (replay_crystal_domain (reaches_domain rest)).2
    by_cases under : v.z < 3
    · have bond : fused (Grid.raw .empty b) u v = true := by
        simpa only [fused,connected,← agrees u low,← agrees v under] using edge
      exact replay_deletes_along inGrid bond (ih under)
    · obtain ⟨rise,col⟩ := replay_fused_up edge (by omega)
      have u2 : u.z = 2 := by omega
      have v3 : v.z = 3 := by omega
      have eqU : u = ⟨2,u.q⟩ := by cases u; exact congrArg (fun z => Site.mk z _) u2
      have eqV : v = ⟨3,u.q⟩ := by cases v; exact Site.mk.injEq .. |>.mpr ⟨v3,col⟩
      rw [eqU] at cu ⊢
      rw [eqV] at cv
      rw [onlyBridge u.q ((replay_raw_read a 2 u.q).symm.trans cu)
        ((replay_raw_read a 3 u.q).symm.trans cv)]
      exact targetDeleted

/-- Replacing the upper material by a tower at the only live bridge preserves every low deletion. -/
theorem sixFiveReplayTower_preserves_low_deletions {x : Skeleton sixFive} {late : Fin 6}
    (tower : x 2 late = .C) (deleted : pinDeletes x ⟨2,late⟩)
    (onlyBridge : ∀ q, x 2 q = .C → x 3 q = .C → q = late)
    (p : Site 6) (low : p.z < 3) :
    pinDeletes (sixFiveReplayTower x late) p ↔ pinDeletes x p := by
  have agrees (u : Site 6) (hu : u.z < 3) :
      Grid.raw .empty (sixFiveReplayTower x late) u = Grid.raw .empty x u :=
    (replay_tower_raw x late u (by omega)).trans (ite_eq_left hu)
  constructor
  · apply replay_deletes_transfer p agrees _ deleted low
    intro q _ top
    by_cases eq : q = late
    · exact eq
    · have blank : sixFiveReplayTower x late 3 q = .empty := by
        change (if (3 : Nat) < 3 then x 3 q else if q = late then .C else .empty) = .empty
        simp [eq]
      exact Role.noConfusion (blank.symm.trans top)
  · exact replay_deletes_transfer p (fun u hu => (agrees u hu).symm) onlyBridge
      (replay_pair_deleted late tower) low

/-- The standardized second pin has the original raw input through row three. -/
theorem sixFiveReplayTower_pin_input {x : Skeleton sixFive} {late : Fin 6}
    (tower : x 2 late = .C) (deleted : pinDeletes x ⟨2,late⟩)
    (onlyBridge : ∀ q, x 2 q = .C → x 3 q = .C → q = late)
    (p : Site 6) (low : p.z < 4) :
    pinInput spatial (sixFiveReplayTower x late) p = pinInput spatial x p := by
  obtain ⟨z,q⟩ := p
  cases z with
  | zero => rw [replay_pinInput_floor,replay_pinInput_floor]; rfl
  | succ z =>
    change z+1 < 4 at low
    rw [replay_pinInput_lift _ _ _ (by omega),replay_pinInput_lift _ _ _ (by omega),
      replay_tower_raw x late ⟨z,q⟩ (by change z < 5; omega),ite_eq_left (show z < 3 by omega)]
    have same : (pinBroken sixFive (Grid.raw .empty (sixFiveReplayTower x late))).any (·.contains ⟨z,q⟩) =
        (pinBroken sixFive (Grid.raw .empty x)).any (·.contains ⟨z,q⟩) := by
      apply Bool.eq_iff_iff.mpr
      rw [replay_delete_test,replay_delete_test]
      exact sixFiveReplayTower_preserves_low_deletions tower deleted onlyBridge ⟨z,q⟩ (by change z < 3; omega)
    rw [same]

/-- The normalized trigger tower is entirely discarded from the pin input above row three. -/
theorem sixFiveReplayTower_pin_input_empty_top (x : Skeleton sixFive) (late q : Fin 6) :
    pinInput spatial (sixFiveReplayTower x late) ⟨4,q⟩ = .empty := by
  let v := sixFiveReplayTower x late
  rw [replay_pinInput_lift v 3 q (by decide)]
  by_cases h : q = late
  · subst q
    have high : Grid.raw .empty v ⟨4,late⟩ = .C := by
      change Grid.raw .empty (sixFiveReplayTower x late) ⟨4,late⟩ = .C
      rw [replay_tower_raw x late ⟨4,late⟩ (by change 4 < 5; decide)]
      simp
    have mid : Grid.raw .empty v ⟨3,late⟩ = .C := by
      change Grid.raw .empty (sixFiveReplayTower x late) ⟨3,late⟩ = .C
      rw [replay_tower_raw x late ⟨3,late⟩ (by change 3 < 5; decide)]
      simp
    rw [ite_eq_left ((replay_delete_test v ⟨3,late⟩).mpr (replay_deletes_along (show 3 < 5 by decide)
      (replay_fused_vertical (Grid.raw .empty v) 3 late mid high) (replay_top_deleted late high)))]
  · have blank : Grid.raw .empty v ⟨3,q⟩ = .empty := by
      rw [replay_tower_raw x late ⟨3,q⟩ (by change 3 < 5; decide)]
      simp [h]
    rw [blank]
    split <;> rfl


local macro "physics%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.Physics 0 |>.str "TMAM") name.getId.toString)

private theorem stack_read_lower (D U : Skeleton c) (p : Site c.n) (low : p.z ≤ c.H) :
    stackInput spatial D U p = Grid.raw .empty D p := by
  simp [stackInput, spatial, show p.z < c.H + 1 by omega]

private theorem replay_group_filter (raw : Raw n Role) (height : Nat) {g : Group n}
    (hg : g ∈ adhesionGroups raw height) : g = (sites n height).filter (fun p => decide (p ∈ g)) := by
  obtain ⟨p,_,rfl⟩ := components_seed (occupied raw height) (connected raw) hg
  change reach (occupied raw height) (connected raw) _ = _
  refine (reach_canonical _ _ _).trans ?_
  rw [show occupied raw height = (sites n height).filter (fun a => raw a != .empty) from rfl,List.filter_filter]
  apply List.filter_congr
  intro a _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq]
  exact ⟨And.left, fun reach => ⟨reach, by
    have live := (reach_iff _ _ _ _).mp reach
    exact bne_iff_ne.mpr ((occupied_iff _ _ _).mp (reaches_domain live)).2⟩⟩

private def replay_moving_row (raw : Raw n Role) (height : Nat) (fixed : Group n) (z : Nat) : List (Group n) :=
  (physics% components) (((occupied raw height).filter (fun p => !fixed.contains p && raw p != .C)).filter (·.z == z))
    (connected raw)

private theorem replay_moving_row_level (raw : Raw n Role) (height : Nat) (fixed : Group n) {z : Nat}
    {g : Group n} (hg : g ∈ replay_moving_row raw height fixed z) {p : Site n} (hp : p ∈ g) : p.z = z :=
  beq_iff_eq.mp (List.mem_filter.mp (components_subset _ _ hg hp)).2

private theorem replay_components_congr (domain : Group n) (a b : Site n → Site n → Bool)
    (same : ∀ p ∈ domain, ∀ q ∈ domain, a p q = b p q) :
    (physics% components) domain a = (physics% components) domain b := by
  have path {edge next : Site n → Site n → Bool}
      (links : ∀ p ∈ domain, ∀ q ∈ domain, edge p q = next p q) {s p : Site n}
      (route : ConnectedIn domain edge p s) : ConnectedIn domain next p s := by
    induction route with
    | seed live selected => exact .seed live selected
    | step live link tail ih => exact .step live ((links _ live _ (reaches_domain tail)) ▸ link) ih
  have comp (s : Site n) : reach domain a (fun p => decide (p = s)) = reach domain b (fun p => decide (p = s)) := by
    refine (reach_canonical _ _ _).trans (?_ : _ = reach domain b _)
    refine Eq.trans ?_ (reach_canonical domain b _).symm
    apply List.filter_congr
    intro p _
    simp only [decide_eq_decide,reach_iff]
    exact ⟨path same,path (fun p hp q hq => (same p hp q hq).symm)⟩
  let step (edge : Site n → Site n → Bool) (gs : List (Group n)) (p : Site n) :=
    if gs.any (·.contains p) then gs else gs ++ [reach domain edge (fun q => decide (q = p))]
  change domain.foldl (step a) [] = domain.foldl (step b) []
  suffices run : ∀ (xs : Group n) (acc : List (Group n)), xs.foldl (step a) acc = xs.foldl (step b) acc from run domain []
  intro xs
  induction xs with
  | nil => exact fun _ => rfl
  | cons p ps ih =>
    intro acc
    simp only [List.foldl_cons,step,comp]

private theorem replay_land_congr (a b : Group n) (z : Nat)
    (same : ∀ p : Site n, p.z < z → (p ∈ a ↔ p ∈ b)) (blocks : List (Group n))
    (rows : ∀ g ∈ blocks, ∀ p ∈ g, p.z < z) (placed : List (Site n × Site n)) :
    blocks.foldl ((physics% land) a) placed = blocks.foldl ((physics% land) b) placed := by
  induction blocks generalizing placed with
  | nil => rfl
  | cons g rest ih =>
    have one : (physics% land) a placed g = (physics% land) b placed g := by
      cases g with
      | nil => rfl
      | cons p tail =>
        have source := rows (p::tail) (by simp) p (by simp)
        have eq := landingHeight_eq_of_blocker_membership (p::tail) (p::tail) a b placed placed p.z p.z (fun q => by
          rw [List.mem_append,List.mem_append]
          simp only [List.mem_filter,decide_eq_true_eq]
          by_cases low : q.z < p.z
          · rw [same q (Nat.lt_trans low source)]
          · simp [low])
        change placed ++ (p::tail).map (fun s => (⟨(physics% landingHeight) (p::tail) a placed p.z,s.q⟩,s)) =
          placed ++ (p::tail).map (fun s => (⟨(physics% landingHeight) (p::tail) b placed p.z,s.q⟩,s))
        rw [eq]
    rw [List.foldl_cons,List.foldl_cons,one]
    exact ih (fun g hg => rows g (List.mem_cons_of_mem _ hg)) _


private theorem replay_group_stays_low (raw : Raw 6 Role)
    (noCross : ∀ a b : Site 6, a.z < 4 → 4 ≤ b.z → connected raw a b = false)
    {g : Group 6} (group : g ∈ adhesionGroups raw 5) {p q : Site 6}
    (hp : p ∈ g) (hq : q ∈ g) (low : p.z < 4) : q.z < 4 := by
  have path := adhesionGroups_connectedIn raw 5 group hp hq
  unfold ConnectedIn at path
  induction path with
  | seed _ stop => exact (of_decide_eq_true stop) ▸ low
  | @step a b _ edge rest ih =>
    apply ih (adhesionGroups_closed raw 5 group hq rest)
    by_cases below : b.z < 4
    · exact below
    · rw [noCross a b low (by omega)] at edge
      contradiction

private theorem replay_group_same (a b : Raw 6 Role)
    (reads : ∀ p : Site 6, p.z < 4 → a p = b p)
    (noCrossA : ∀ p q : Site 6, p.z < 4 → 4 ≤ q.z → connected a p q = false)
    (noCrossB : ∀ p q : Site 6, p.z < 4 → 4 ≤ q.z → connected b p q = false)
    {g h : Group 6} (ga : g ∈ adhesionGroups a 5) (hb : h ∈ adhesionGroups b 5)
    {p : Site 6} (pg : p ∈ g) (ph : p ∈ h) (low : p.z < 4) : g = h := by
  have transfer {r s : Raw 6 Role} (eq : ∀ u : Site 6, u.z < 4 → r u = s u)
      (barrier : ∀ u v : Site 6, u.z < 4 → 4 ≤ v.z → connected r u v = false)
      {m n : Group 6} (mr : m ∈ adhesionGroups r 5) (ns : n ∈ adhesionGroups s 5)
      (pm : p ∈ m) (pn : p ∈ n) {q : Site 6} (qm : q ∈ m) : q ∈ n := by
    have path := adhesionGroups_connectedIn r 5 mr qm pm
    have live {u : Site 6} (hu : u ∈ occupied r 5) (lo : u.z < 4) : u ∈ occupied s 5 := by
      obtain ⟨fit,role⟩ := (occupied_iff _ _ _).mp hu
      exact (occupied_iff _ _ _).mpr ⟨fit,fun h => role ((eq u lo).trans h)⟩
    apply adhesionGroups_closed s 5 ns pn
    unfold ConnectedIn at path ⊢
    induction path with
    | seed present atP => exact .seed (live present (replay_group_stays_low r barrier mr pm qm low)) atP
    | @step u v present edge rest ih =>
      have vm := adhesionGroups_closed r 5 mr pm rest
      have ul := replay_group_stays_low r barrier mr pm qm low
      have vl := replay_group_stays_low r barrier mr pm vm low
      exact .step (live present ul) (by simpa only [connected,← eq u ul,← eq v vl] using edge) (ih vm)
  rw [replay_group_filter a 5 ga,replay_group_filter b 5 hb]
  apply List.filter_congr
  intro q _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨transfer reads noCrossA ga hb pg ph,transfer (fun u h => (reads u h).symm) noCrossB hb ga ph pg⟩

private theorem replay_fixed_congr (a b : Raw 6 Role)
    (reads : ∀ p : Site 6, p.z < 4 → a p = b p)
    (noCrossA : ∀ p q : Site 6, p.z < 4 → 4 ≤ q.z → connected a p q = false)
    (noCrossB : ∀ p q : Site 6, p.z < 4 → 4 ≤ q.z → connected b p q = false)
    (p : Site 6) (low : p.z < 4) :
    p ∈ (stationaryGroups (adhesionGroups a 5)).flatten ↔
      p ∈ (stationaryGroups (adhesionGroups b 5)).flatten := by
  have transfer {r s : Raw 6 Role} (eq : ∀ u : Site 6, u.z < 4 → r u = s u)
      (barrierR : ∀ u v : Site 6, u.z < 4 → 4 ≤ v.z → connected r u v = false)
      (barrierS : ∀ u v : Site 6, u.z < 4 → 4 ≤ v.z → connected s u v = false)
      (fixed : p ∈ (stationaryGroups (adhesionGroups r 5)).flatten) :
      p ∈ (stationaryGroups (adhesionGroups s 5)).flatten := by
    let groups := adhesionGroups r 5
    let sub := (stationaryGroups groups).filter fun g => g.any (fun p => p.z < 4)
    have info {g : Group 6} (mem : g ∈ sub) :
        g ∈ stationaryGroups groups ∧ ∃ u ∈ g, u.z < 4 := by
      obtain ⟨fixed,hit⟩ := List.mem_filter.mp mem
      exact ⟨fixed,by simpa only [List.any_eq_true,decide_eq_true_eq] using hit⟩
    have inBoth (g : Group 6) (member : g ∈ sub) : g ∈ adhesionGroups s 5 := by
      obtain ⟨gFixed,u,hu,uLow⟩ := info member
      have gGroup := stationaryGroups_subset groups gFixed
      obtain ⟨height,live⟩ := (occupied_iff _ _ _).mp (adhesionGroups_occupied r 5 gGroup hu)
      obtain ⟨h,hs,hit⟩ := adhesionGroups_cover s 5 ((occupied_iff _ _ _).mpr
        ⟨height,fun blank => live ((eq u uLow).trans blank)⟩)
      exact (replay_group_same r s eq barrierR barrierS gGroup hs hu hit uLow).symm ▸ hs
    obtain ⟨g,gg,hp⟩ := List.mem_flatten.mp fixed
    have gIn : g ∈ sub := List.mem_filter.mpr ⟨gg,List.any_eq_true.mpr ⟨p,hp,decide_eq_true low⟩⟩
    refine List.mem_flatten.mpr ⟨g,stationaryGroups_greatest _ sub inBoth ?_ g gIn,hp⟩
    intro h hh
    obtain ⟨hf,u,hu,uLow⟩ := info hh
    rcases stationaryGroups_supported groups hf with ground | ⟨j,jf,apart,holds⟩
    · exact Or.inl ground
    · obtain ⟨v,hv,hits⟩ := List.any_eq_true.mp holds
      obtain ⟨w,hw,edge⟩ := List.any_eq_true.mp hits
      have vLow := replay_group_stays_low r barrierR (stationaryGroups_subset groups hf) hu hv uLow
      have step := beq_iff_eq.mp (Bool.and_eq_true_iff.mp edge).2
      exact Or.inr ⟨j,List.mem_filter.mpr ⟨jf,List.any_eq_true.mpr ⟨w,hw,decide_eq_true (by omega)⟩⟩,apart,holds⟩
  exact ⟨transfer reads noCrossA noCrossB,transfer (fun u h => (reads u h).symm) noCrossB noCrossA⟩


private theorem replay_low_settlement (a b : Raw 6 Role)
    (reads : ∀ p : Site 6, p.z < 4 → a p = b p)
    (noCrossA : ∀ p q : Site 6, p.z < 4 → 4 ≤ q.z → connected a p q = false)
    (noCrossB : ∀ p q : Site 6, p.z < 4 → 4 ≤ q.z → connected b p q = false)
    {d s : Site 6} (low : s.z < 4) :
    (d,s) ∈ settlement a 5 [] ↔ (d,s) ∈ settlement b 5 [] := by
  let fa := (stationaryGroups (adhesionGroups a 5)).flatten
  let fb := (stationaryGroups (adhesionGroups b 5)).flatten
  have fixed := replay_fixed_congr a b reads noCrossA noCrossB
  have rowEq (z : Nat) (zl : z < 4) : replay_moving_row a 5 fa z = replay_moving_row b 5 fb z := by
    let row (raw : Raw 6 Role) (f : Group 6) : Group 6 :=
      (((occupied raw 5).filter (fun p => !f.contains p && raw p != .C)).filter (·.z == z))
    have members : row a fa = row b fb := by
      simp only [row,occupied,List.filter_filter]
      apply List.filter_congr
      intro p _
      by_cases atRow : p.z = z
      · have same : p ∈ fa ↔ p ∈ fb := fixed p (by omega)
        simp [atRow,reads p (by omega),List.contains_eq_mem,same]
      · simp [Bool.eq_false_iff.mpr (fun h => atRow (beq_iff_eq.mp h))]
    change (physics% components) (row a fa) (connected a) = (physics% components) (row b fb) (connected b)
    rw [members]
    apply replay_components_congr
    intro p hp q hq
    have pz := beq_iff_eq.mp (List.mem_filter.mp hp).2
    have qz := beq_iff_eq.mp (List.mem_filter.mp hq).2
    simp only [connected,reads p (by omega),reads q (by omega)]
  let common := (List.range 4).flatMap (replay_moving_row a 5 fa)
  have layerSplit (raw : Raw 6 Role) (f : Group 6) :
      (physics% movingLayers) raw 5 f = (List.range 4).flatMap (replay_moving_row raw 5 f) ++
        replay_moving_row raw 5 f 4 := by
    change (List.range 5).flatMap (replay_moving_row raw 5 f) = _
    rw [show List.range 5 = List.range 4 ++ [4] from List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have layerA : (physics% movingLayers) a 5 fa = common ++ replay_moving_row a 5 fa 4 := layerSplit a fa
  have layerB : (physics% movingLayers) b 5 fb = common ++ replay_moving_row b 5 fb 4 := by
    rw [layerSplit]
    apply congrArg (fun lower => lower ++ replay_moving_row b 5 fb 4)
    simp only [common,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    exact fun z hz => (rowEq z (List.mem_range.mp hz)).symm
  have folded : common.foldl ((physics% land) fa) [] = common.foldl ((physics% land) fb) [] := by
    apply replay_land_congr fa fb 4 (fun p hp => fixed p hp)
    intro g hg p hp
    obtain ⟨z,hz,row⟩ := List.mem_flatMap.mp hg
    rw [replay_moving_row_level a 5 fa row hp]
    exact List.mem_range.mp hz
  have noNew (raw : Raw 6 Role) (f : Group 6) (placed : List (Site 6 × Site 6)) :
      (d,s) ∈ (replay_moving_row raw 5 f 4).foldl ((physics% land) f) placed ↔ (d,s) ∈ placed := by
    constructor
    · intro hit
      rcases landing_source f (replay_moving_row raw 5 f 4) placed hit with stay | ⟨_,g,hg,hs⟩
      · exact stay
      · have eq := replay_moving_row_level raw 5 f hg hs
        omega
    · exact lands_retains f _ _
  have fixedPairs (f : Group 6) : (d,s) ∈ f.map (fun p => (p,p)) ↔ d = s ∧ s ∈ f := by
    constructor
    · intro h
      obtain ⟨p,hp,eq⟩ := List.mem_map.mp h
      cases eq
      exact ⟨rfl,hp⟩
    · rintro ⟨eq,h⟩
      subst d
      exact List.mem_map.mpr ⟨s,h,rfl⟩
  change (d,s) ∈ fa.map (fun p => (p,p)) ++ ((physics% movingLayers) a 5 fa).foldl ((physics% land) fa) [] ↔
    (d,s) ∈ fb.map (fun p => (p,p)) ++ ((physics% movingLayers) b 5 fb).foldl ((physics% land) fb) []
  rw [layerA,layerB,List.foldl_append,List.foldl_append,List.mem_append,List.mem_append,
    noNew,noNew,fixedPairs,fixedPairs,folded,fixed s low]


private theorem columnPrefix_of_arrivals {D T : Skeleton c}
    (keeps : ∀ z q, D z q ≠ .empty → T z q = D z q)
    (crystals : ∀ z q, T z q = .C → D z q ≠ .empty)
    (above : ∀ z w q, D z q = .empty → T z q ≠ .empty → D w q ≠ .empty → w.val < z.val) :
    ColumnPrefix D T := by
  intro q
  let rows := (List.finRange c.H).filter (fun z => D z q != .empty)
  have inRows (z : Fin c.H) (live : D z q ≠ .empty) : z.val ∈ rows.map Fin.val :=
    List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨by simp, by simpa using live⟩, rfl⟩
  cases highest : (rows.map Fin.val).max? with
  | none =>
    have empty (z : Fin c.H) : D z q = .empty := by
      by_cases live : D z q = .empty
      · exact live
      · have mem := inRows z live
        rw [List.max?_eq_none_iff.mp highest] at mem
        simp at mem
    exact ⟨0, Nat.zero_le _, fun z => by simp [empty z], fun z role => (crystals z q role (empty z)).elim⟩
  | some top =>
    obtain ⟨w, member, eq⟩ := List.mem_map.mp (List.max?_eq_some_iff.mp highest).1
    have wLive : D w q ≠ .empty := by simpa using (List.mem_filter.mp member).2
    have bound (z : Fin c.H) (live : D z q ≠ .empty) : z.val ≤ top :=
      (List.max?_eq_some_iff.mp highest).2 _ (inRows z live)
    refine ⟨top + 1, by rw [← eq]; exact w.isLt, ?_, fun z role => Nat.lt_succ_of_le (bound z (crystals z q role))⟩
    intro z
    by_cases live : D z q = .empty
    · by_cases low : z.val < top + 1
      · have empty : T z q = .empty := by
          by_cases material : T z q = .empty
          · exact material
          · have := above z w q live material wLive
            omega
        simp [live, low, empty]
      · simp [live, low]
    · simp [Nat.lt_succ_of_le (bound z live), keeps z q live]


private theorem replay_from_low_input (a b : Raw 6 Role)
    (reads : ∀ p : Site 6, p.z < 4 → a p = b p)
    (blank : ∀ p : Site 6, 4 ≤ p.z → a p = .empty)
    (noCross : ∀ p q : Site 6, p.z < 4 → 4 ≤ q.z → connected b p q = false)
    (noTop : ∀ q, collapse sixFive .empty id b 5 [] 4 q ≠ .C) :
    AppendableDelta (collapse sixFive .empty id a 5 []) (collapse sixFive .empty id b 5 []) := by
  let D := collapse sixFive .empty id a 5 []
  let T := collapse sixFive .empty id b 5 []
  let delta := deltaRaw D T
  let f := (stationaryGroups (adhesionGroups b 5)).flatten
  let blocks := (physics% movingLayers) b 5 f
  have paired {d s : Site 6} (low : s.z < 4) : (d,s) ∈ settlement a 5 [] ↔ (d,s) ∈ settlement b 5 [] :=
    replay_low_settlement a b reads (fun p q _ qh => by simp [connected,blank q qh]) noCross low
  have before {d : Site 6} (fit : d.z < 5) (live : Grid.raw .empty D d ≠ .empty) :
      ∃ s, s.z < 4 ∧ (d,s) ∈ settlement b 5 [] ∧ Grid.raw .empty D d = b s := by
    obtain ⟨s,origin⟩ := collapse_has_origin sixFive a 5 ((occupied_iff _ _ _).mpr ⟨fit,live⟩)
    have alive := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source a 5 origin)).2
    have low : s.z < 4 := by
      by_cases under : s.z < 4
      · exact under
      · exact (alive (blank s (by omega))).elim
    exact ⟨s,low,(paired low).mp origin,(collapse_read_origin sixFive a 5 origin fit).2.trans (reads s low)⟩
  have arrival {d s : Site 6} (fit : d.z < 5) (vacant : Grid.raw .empty D d = .empty)
      (pair : (d,s) ∈ settlement b 5 []) : s.z = 4 := by
    have ⟨high,alive⟩ := (occupied_iff _ _ _).mp (settlement_preserves_occupied_source b 5 pair)
    by_cases low : s.z < 4
    · have value := (collapse_read_origin sixFive a 5 ((paired low).mpr pair) fit).2
      exact (alive ((reads s low).symm.trans (value.symm.trans vacant))).elim
    · omega
  have arrive {d : Site 6} (fit : d.z < 5) (vacant : Grid.raw .empty D d = .empty)
      (live : Grid.raw .empty T d ≠ .empty) : ∃ s, s.z = 4 ∧ (d,s) ∈ settlement b 5 [] := by
    obtain ⟨s,pair⟩ := collapse_has_origin sixFive b 5 ((occupied_iff _ _ _).mpr ⟨fit,live⟩)
    exact ⟨s,arrival fit vacant pair,pair⟩
  have pref : ColumnPrefix D T := by
    apply columnPrefix_of_arrivals
    · intro z q live
      obtain ⟨s,low,pair,read⟩ := before (d := ⟨z.val,q⟩) z.isLt (fun h => live ((replay_raw_read D z q).symm.trans h))
      exact (replay_raw_read T z q).symm.trans ((collapse_read_origin sixFive b 5 pair z.isLt).2.trans
        (read.symm.trans (replay_raw_read D z q)))
    · intro z q crystal vacant
      have value := (replay_raw_read T z q).trans crystal
      obtain ⟨s,high,pair⟩ := arrive (d := ⟨z.val,q⟩) z.isLt ((replay_raw_read D z q).trans vacant)
        (fun h => Role.noConfusion (h.symm.trans value))
      have fixed := settlement_crystal_fixed b 5 [] pair ((collapse_read_origin sixFive b 5 pair z.isLt).2.symm.trans value)
      have row : z = (4 : Fin 5) := Fin.ext ((congrArg Site.z fixed).trans high)
      subst z
      exact noTop q crystal
    · intro z w q vacant live old
      obtain ⟨s,high,pair⟩ := arrive (d := ⟨z.val,q⟩) z.isLt ((replay_raw_read D z q).trans vacant)
        (fun h => live ((replay_raw_read T z q).symm.trans h))
      obtain ⟨t,low,prior,_⟩ := before (d := ⟨w.val,q⟩) w.isLt (fun h => old ((replay_raw_read D w q).symm.trans h))
      have oldCol : q = t.q := settlement_column b 5 [] prior
      have newCol : q = s.q := settlement_column b 5 [] pair
      exact settlement_ordered b 5 [] _ prior _ pair (oldCol.symm.trans newCol) (show t.z < s.z by omega)
  refine ⟨pref,columnPrefix_delta_crystal_free pref,?_⟩
  intro h hg
  obtain ⟨d,hd⟩ := adhesionGroup_has_site delta 5 hg
  by_cases ground : d.z = 0
  · exact ⟨d,hd,Or.inl ground⟩
  obtain ⟨fit,live⟩ := (occupied_iff _ _ _).mp (adhesionGroups_occupied delta 5 hg hd)
  have empty : Grid.raw .empty D d = .empty := by
    by_cases old : Grid.raw .empty D d = .empty
    · exact old
    · exact (live (by simp [delta,deltaRaw,old])).elim
  have placed : Grid.raw .empty T d ≠ .empty := fun zero => live (by simp [delta,deltaRaw,zero])
  obtain ⟨s,high,pair⟩ := arrive fit empty placed
  have fresh {u v : Site 6} (fitU : u.z < 5) (upper : v.z = 4) (entry : (u,v) ∈ settlement b 5 []) :
      u ∈ occupied delta 5 ∧ delta u = b v := by
    have vacant : Grid.raw .empty D u = .empty := by
      by_cases old : Grid.raw .empty D u = .empty
      · exact old
      · obtain ⟨w,lower,prior,_⟩ := before fitU old
        have eq := congrArg Site.z (settlement_unique_origin b 5 [] entry prior)
        omega
    have read := collapse_read_origin sixFive b 5 entry fitU
    have value : delta u = b v := by simpa [delta,deltaRaw,vacant] using read.2
    exact ⟨(occupied_iff _ _ _).mpr ⟨fitU,fun zero => ((occupied_iff _ _ _).mp read.1).2
      (read.2.trans (value.symm.trans zero))⟩,value⟩
  have atSupport {u v : Site 6} (inGroup : u ∈ h) (col : u.q = v.q) (below : v.z + 1 = u.z)
      (live : Grid.raw .empty T v ≠ .empty) : ∃ p ∈ h, p.z = 0 ∨ Grid.raw .empty T {p with z := p.z - 1} ≠ .empty := by
    have eq : ({u with z := u.z - 1} : Site 6) = v := by cases u; cases v; simp_all; omega
    exact ⟨u,inGroup,Or.inr (eq.symm ▸ live)⟩
  change (d,s) ∈ f.map (fun p => (p,p)) ++ blocks.foldl ((physics% land) f) [] at pair
  rcases List.mem_append.mp pair with stays | moving
  · obtain ⟨p,hp,eq⟩ := List.mem_map.mp stays
    have dp : p = d := congrArg Prod.fst eq
    have ps : p = s := congrArg Prod.snd eq
    subst p
    subst s
    obtain ⟨g,gf,pg⟩ := List.mem_flatten.mp hp
    have gh := stationaryGroups_subset _ gf
    have row (v : Site 6) (hv : v ∈ g) : v.z = 4 := by
      have bound := ((occupied_iff _ _ _).mp (adhesionGroups_occupied b 5 gh hv)).1
      by_cases under : v.z < 4
      · have := replay_group_stays_low b noCross gh hv pg under
        omega
      · omega
    have atSite (v : Site 6) (hv : v ∈ g) : v ∈ occupied delta 5 ∧ delta v = b v :=
      fresh (by rw [row v hv]; decide) (row v hv) (settlement_keeps_fixed b 5 [] gf hv)
    rcases stationaryGroups_supported _ gf with onGround | ⟨j,jf,_,holds⟩
    · obtain ⟨u,mem,atZero⟩ := List.any_eq_true.mp onGround
      have hz := row u mem
      simp [hz] at atZero
    · obtain ⟨u,hu,edge⟩ := List.any_eq_true.mp holds
      obtain ⟨v,hv,below⟩ := List.any_eq_true.mp edge
      have lo := Bool.and_eq_true_iff.mp below
      have step := beq_iff_eq.mp lo.2
      have target := (collapse_read_origin sixFive b 5 (settlement_keeps_fixed b 5 [] jf hv)
        (by change v.z < 5; have := row u hu; omega)).1
      apply atSupport (v := v) _ (beq_iff_eq.mp lo.1) step.symm ((occupied_iff _ _ _).mp target).2
      apply adhesionGroups_closed delta 5 hg hd
      clear target step lo below edge
      have route := adhesionGroups_connectedIn b 5 gh hu pg
      unfold ConnectedIn at route ⊢
      induction route with
      | seed live target => exact .seed (atSite _ hu).1 target
      | @step a c live bond rest ih =>
        have hc := adhesionGroups_closed b 5 gh pg rest
        exact .step (atSite a hu).1
          (by simpa only [connected,(atSite a hu).2,(atSite c hc).2] using bond) (ih hc)
  · rcases lands_support f blocks [] moving (Nat.pos_of_ne_zero ground) with impossible | ⟨g,hg',src,row,u,hu,v,col,below,blocker⟩
    · simp at impossible
    have level (w : Site 6) (hw : w ∈ g) : w.z = 4 := by
      obtain ⟨z,_,facts⟩ := movingLayers_member b 5 f hg'
      exact ((facts w hw).1.trans (facts s src).1.symm).trans high
    let atDest (w : Site 6) : Site 6 := ⟨d.z,w.q⟩
    have view (w : Site 6) (hw : w ∈ g) : atDest w ∈ occupied delta 5 ∧ delta (atDest w) = b w :=
      fresh fit (level w hw) (List.mem_append_right _ (row w hw))
    have sourceHere : atDest s = d := by
      have same := settlement_column b 5 [] (List.mem_append_right _ moving)
      cases d
      exact congrArg (Site.mk _) same.symm
    have connectedDest : ConnectedIn (occupied delta 5) (connected delta) (atDest u) d := by
      rw [← sourceHere]
      apply reaches_map g (occupied delta 5) (connected b) (connected delta) _ _ atDest
        (fun w hw => (view w hw).1) _ _ (movingLayers_path b 5 f hg' hu src)
      · intro a ha c hc edge
        simp only [connected] at edge ⊢
        rw [(view a ha).2,(view c hc).2]
        simpa [atDest,level a ha,level c hc] using edge
      · intro w hw eq
        have same := of_decide_eq_true eq
        subst w
        exact .seed (view s src).1 (by simp)
    have vFit : v.z < 5 := by omega
    have bottom : v ∈ occupied (Grid.raw .empty T) 5 := by
      rcases blocker with stationary | ⟨origin,placed⟩
      · obtain ⟨j,jf,mem⟩ := List.mem_flatten.mp stationary
        exact (collapse_read_origin sixFive b 5 (settlement_keeps_fixed b 5 [] jf mem) vFit).1
      · exact (collapse_read_origin sixFive b 5 (List.mem_append_right _ placed) vFit).1
    exact atSupport (adhesionGroups_closed delta 5 hg hd connectedDest) col below ((occupied_iff _ _ _).mp bottom).2


/-- Replacing both high parts with the same tower preserves low appendability. -/
theorem sixFiveReplayTower_append {a b : Skeleton sixFive} {late : Fin 6}
    (append : AppendableDelta a b) (tower : b 2 late = .C) :
    AppendableDelta (sixFiveReplayTower a late) (sixFiveReplayTower b late) := by
  let d := sixFiveReplayTower a late
  let t := sixFiveReplayTower b late
  let d0 := prefixGrid a (fun _ => 3)
  let t0 := prefixGrid b (fun _ => 3)
  have clipped : AppendableDelta d0 t0 := appendableDelta_truncate append 3
  have col (z : Fin 5) (low : z.val < 3) : a z late = b z late := by
    obtain ⟨cut,_,reads,bound⟩ := append.1 late
    have top := bound 2 tower
    have small : z.val < cut := by change 2 < cut at top; omega
    simpa only [small,ite_true] using reads z
  have pref : ColumnPrefix d t := by
    intro q
    by_cases atTower : q = late
    · subst q
      refine ⟨5,Nat.le_refl _,fun z => ?_,fun z _ => z.isLt⟩
      have fit := z.isLt
      by_cases low : z.val < 3
      · simp [d,t,sixFiveReplayTower,fit,low,col z low]
      · simp [d,t,sixFiveReplayTower,fit,low]
    · obtain ⟨cut,room,reads,keeps⟩ := clipped.1 q
      refine ⟨cut,room,fun z => ?_,fun z material => ?_⟩
      · simpa only [d,t,sixFiveReplayTower,atTower,ite_false,d0,t0,prefixGrid] using reads z
      · exact keeps z (by simpa only [t,sixFiveReplayTower,atTower,ite_false,t0,prefixGrid] using material)
  have delta : deltaRaw d t = deltaRaw d0 t0 := by
    funext p
    by_cases fits : p.z < 5
    · by_cases lower : p.z < 3
      · simp [deltaRaw,d,t,d0,t0,Grid.raw,prefixGrid,sixFiveReplayTower,fits,lower]
      · by_cases atTower : p.q = late <;>
          simp [deltaRaw,d,t,d0,t0,Grid.raw,prefixGrid,sixFiveReplayTower,fits,lower,atTower]
    · simp [deltaRaw,Grid.raw,fits]
  refine ⟨pref,columnPrefix_delta_crystal_free pref,?_⟩
  intro g hg
  rw [delta] at hg
  obtain ⟨p,hp,base⟩ := clipped.2.2 g hg
  refine ⟨p,hp,?_⟩
  rcases base with ground | live
  · exact Or.inl ground
  · right
    have pos : p.z - 1 < 5 := Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      ((occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ hg hp)).1
    have low : p.z - 1 < 3 := by
      by_cases h : p.z - 1 < 3
      · exact h
      · exact (live (by simp [t0,Grid.raw,prefixGrid,pos,h])).elim
    simpa [t,t0,Grid.raw,prefixGrid,sixFiveReplayTower,pos,low] using live

private theorem replay_pin_above_cap (x : Skeleton sixFive) (p : Site 6) (high : 5 ≤ p.z) :
    pinInput spatial x p = .empty := by
  cases p with
  | mk z q =>
    cases z with
    | zero => change 5 ≤ 0 at high; omega
    | succ z =>
      have large : ¬ z < 4 := by change 5 ≤ z + 1 at high; omega
      change (if z < 4 && _ then _ else Role.empty) = .empty
      simp [large]

/-- The normalized second pin recovers the original output by ordinary appends. -/
theorem sixFiveReplayTower_pin_append {x : Skeleton sixFive} {late : Fin 6}
    (tower : x 2 late = .C) (deleted : pinDeletes x ⟨2,late⟩)
    (crystals : ∀ q, x 2 q = .C → q = 0 ∨ q = late) (anchorTop : x 3 0 ≠ .C)
    (noTop : ∀ q, pin spatial x 4 q ≠ .C) :
    AppendableDelta (pin spatial (sixFiveReplayTower x late)) (pin spatial x) := by
  have onlyBridge (q : Fin 6) (lo : x 2 q = .C) (hi : x 3 q = .C) : q = late := by
    rcases crystals q lo with rfl | h
    · exact (anchorTop hi).elim
    · exact h
  apply replay_from_low_input (pinInput spatial (sixFiveReplayTower x late)) (pinInput spatial x)
  · exact sixFiveReplayTower_pin_input tower deleted onlyBridge
  · intro p hi
    by_cases atFour : p.z = 4
    · cases p with
      | mk z q =>
        change z = 4 at atFour
        subst z
        exact sixFiveReplayTower_pin_input_empty_top x late q
    · exact replay_pin_above_cap _ _ (by omega)
  · intro p q low high
    cases h : connected (pinInput spatial x) p q
    · rfl
    · have facts := h
      simp only [connected,Bool.or_eq_true_iff,Bool.and_eq_true_iff,beq_iff_eq] at facts
      rcases facts with ⟨⟨⟨pc,qc⟩,col⟩,rise|fall⟩ | ⟨⟨_,same⟩,_⟩
      · have zp : p.z = 3 := by omega
        have zq : q.z = 4 := by omega
        let c := p.q
        have hp : p = ⟨3,c⟩ := by cases p; exact congrArg (fun z => Site.mk z _) zp
        have hq : q = ⟨4,c⟩ := by cases q; exact Site.mk.injEq .. |>.mpr ⟨zq,col.symm⟩
        rw [hp,replay_pinInput_lift x 2 c (by decide)] at pc
        rw [hq,replay_pinInput_lift x 3 c (by decide)] at qc
        split at pc
        · contradiction
        · rename_i kept
          rcases crystals c ((replay_raw_read x 2 c).symm.trans pc) with eq | eq
          · rw [eq] at qc
            split at qc
            · contradiction
            · exact (anchorTop ((replay_raw_read x 3 0).symm.trans qc)).elim
          · have hit := (replay_delete_test x ⟨2,late⟩).mpr deleted
            exact (kept (eq.symm ▸ hit)).elim
      · omega
      · omega
  · exact noTop


/-- Once the normalized first-pin grid is a stable root, the rest of the D2 trace uses one pin. -/
theorem sixFive_twoTrace_reduce_double_slot_of_root {r x first second : Skeleton sixFive}
    (trace : SixFiveTwoTrace r x first second) (root : SixFiveRoot r)
    (anchor : x 3 0 = .C) (noTop : ∀ q, x 4 q ≠ .C) {early late : Fin 6}
    (deletedFirst : pinDeletes first ⟨1,early⟩) (deletedSecond : pinDeletes second ⟨2,late⟩)
    (rebuilt : SixFiveRoot (sixFiveReplayTower (pin spatial first) late)) :
    ∃ r', SixFiveRoot r' ∧ SpatialMake r' ∧ TailForm r' x 1 := by
  have madeFirst := stackAppend_preserves_spatialMake root.made_and_inv.1 trace.before
  have firstRules := spatialMake_implies_A first madeFirst
  have geometry := sixFive_twoTrace_double_slot_geometry trace firstRules anchor deletedFirst deletedSecond
  have lateCrystal := (geometry.secondCrystals late).mpr (Or.inr rfl)
  have anchorSecond := (geometry.secondCrystals 0).mpr (Or.inl rfl)
  have carried := stackAppend_crystal_source trace.between 2 0 anchorSecond
  have live : NonemptyGrid spatial (pin spatial first) := ⟨2,0,by rw [carried]; decide⟩
  have builtPin : SpatialMake (pin spatial first) := MakeWith.unary .pin madeFirst live
  have madeSecond := stackAppend_preserves_spatialMake builtPin trace.between
  have secondRules := spatialMake_implies_A second madeSecond
  have anchorTop := sixFive_twoTrace_double_slot_anchor_top trace firstRules secondRules anchor noTop deletedFirst deletedSecond
  have firstK := sixFive_pin_K_of_A first firstRules
  have beforeAppend := (stackAppend_iff_appendable _ _ firstK).mp trace.between
  have beforeReplay := sixFiveReplayTower_append beforeAppend lateCrystal
  have chain := (sixFive_stackAppend_iff_appendable _ _ rebuilt.stableInv).mpr beforeReplay
  have changedMade := stackAppend_preserves_spatialMake rebuilt.made_and_inv.1 chain
  have changedK := sixFive_pin_K_of_A _ (spatialMake_implies_A _ changedMade)
  have pinAppend := sixFiveReplayTower_pin_append lateCrystal deletedSecond
    (fun q => (geometry.secondCrystals q).mp) anchorTop
    (fun q hit => noTop q (by
      have kept := stackAppend_columnPrefix (sixFive_pin_K_of_A second secondRules) trace.after
      have liveCell : Grid.raw .empty (pin spatial second) ⟨4,q⟩ ≠ .empty :=
        fun h => Role.noConfusion (h.symm.trans ((replay_raw_read (pin spatial second) 4 q).trans hit))
      exact (replay_raw_read x 4 q).symm.trans ((columnPrefix_keeps kept ⟨4,q⟩ liveCell).trans
        ((replay_raw_read (pin spatial second) 4 q).trans hit))))
  have after := (stackAppend_iff_appendable _ _ (sixFive_pin_K_of_A second secondRules)).mp trace.after
  have replay := (stackAppend_iff_appendable _ _ changedK).mpr (appendableDelta_trans pinAppend after)
  exact ⟨_,rebuilt,rebuilt.made_and_inv.1,.step (.zero chain) replay⟩


private def replayRoles : List Role := [.empty,.N,.C,.P]

private theorem replayRoles_mem (r : Role) : r ∈ replayRoles := by
  cases r <;> decide

private theorem replay_column_truncate (a b c d e : Role) :
    admissible [a,b,c,d,e] = true → admissible [a,b,c,.empty,.empty] = true := by
  have test : (replayRoles.all fun a => replayRoles.all fun b => replayRoles.all fun c =>
      replayRoles.all fun d => replayRoles.all fun e =>
        decide (admissible [a,b,c,d,e] = true → admissible [a,b,c,.empty,.empty] = true)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp test _ (replayRoles_mem a)) _ (replayRoles_mem b))
    _ (replayRoles_mem c)) _ (replayRoles_mem d)) _ (replayRoles_mem e))

private theorem replay_column_extend_crystal (a b d e : Role) :
    admissible [a,b,.C,d,e] = true → admissible [a,b,.C,.C,.C] = true := by
  have test : (replayRoles.all fun a => replayRoles.all fun b => replayRoles.all fun d =>
      replayRoles.all fun e =>
        decide (admissible [a,b,.C,d,e] = true → admissible [a,b,.C,.C,.C] = true)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp test _ (replayRoles_mem a)) _ (replayRoles_mem b))
    _ (replayRoles_mem d)) _ (replayRoles_mem e))

/-- Standardizing the trigger tower retains rule A. -/
theorem sixFiveReplayTower_A (x : Skeleton sixFive) (late : Fin 6)
    (rules : A x) (tower : x 2 late = .C) : A (sixFiveReplayTower x late) := by
  intro q
  have rows : List.finRange 5 = [0,1,2,3,4] := by decide
  have old := rules q
  change admissible ((List.finRange 5).map (fun z => x z q)) = true at old
  change admissible ((List.finRange 5).map (fun z => sixFiveReplayTower x late z q)) = true
  rw [rows] at old ⊢
  change admissible [x 0 q,x 1 q,x 2 q,x 3 q,x 4 q] = true at old
  change admissible [x 0 q,x 1 q,x 2 q,if q = late then .C else .empty,if q = late then .C else .empty] = true
  by_cases same : q = late
  · subst q
    simp only [tower,ite_true] at old ⊢
    exact replay_column_extend_crystal _ _ _ _ old
  · simp only [same,ite_false]
    exact replay_column_truncate _ _ _ _ _ old

private theorem replay_live_rotate (x : Skeleton sixFive) (k : Nat) (live : NonemptyGrid spatial x) :
    NonemptyGrid spatial (rotate x k) := by
  obtain ⟨z,q,h⟩ := live
  exact ⟨z,turnCol q k,by change x z (unturnCol (turnCol q k) k) ≠ .empty; rwa [unturn_turn]⟩

private theorem replay_mask_A (x : Skeleton sixFive) (side : Side) (rules : A x) : A (stripMask x side) := by
  intro q
  cases keeps : side.keeps q
  · have blank : admissible ((List.finRange 5).map (fun _ => Role.empty)) = true := by decide
    simpa only [stripMask,keeps,Bool.false_eq_true,ite_false] using blank
  · simpa only [stripMask,keeps,ite_true] using rules q

/-- A stable, peelable seam of the normalized first-pin grid gives a donor-free root certificate. -/
theorem sixFiveReplayTower_root_of_seam (x : Skeleton sixFive) (late : Fin 6)
    (rules : A x) (crystal : x 2 late = .C) (k : Nat)
    (steady : Stable (sixFiveReplayTower x late))
    (front : let a := stripMask (rotate (sixFiveReplayTower x late) k) .front; Stable a ∧ peels65 a = true)
    (back : let b := rotate (stripMask (rotate (sixFiveReplayTower x late) k) .back) 3;
      Stable b ∧ peels65 b = true) : SixFiveRoot (sixFiveReplayTower x late) := by
  let start := sixFiveReplayTower x late
  let aligned := rotate start k
  have live : NonemptyGrid spatial start := ⟨2,late,by change x 2 late ≠ .empty; rw [crystal]; decide⟩
  have legal := sixFiveReplayTower_A x late rules crystal
  have alignedLegal : A aligned := fun q => legal (unturnCol q k)
  have rightLegal : A (rotate (stripMask aligned .back) 3) :=
    fun q => replay_mask_A aligned .back alignedLegal (unturnCol q 3)
  have root := sixFive_root_of_peeling_seam aligned hasCornerDonors65 (replay_live_rotate start k live)
    (stable_rotate65 start k steady) ⟨replay_mask_A aligned .front alignedLegal,front⟩ ⟨rightLegal,back⟩
  have returned := SixFiveRoot.rotate root (sixFive.n - k % sixFive.n)
  change SixFiveRoot (rotate (rotate start k) (sixFive.n - k % sixFive.n)) at returned
  rw [rotate_cancel] at returned
  exact returned


/-- A certificate for both peelable halves of the normalized first-pin state. -/
def SixFiveReplaySeam (x : Skeleton sixFive) : Prop :=
  Stable x ∧ ∃ k : Nat,
    let a := stripMask (rotate x k) .front
    let b := rotate (stripMask (rotate x k) .back) 3
    (Stable a ∧ peels65 a = true) ∧ (Stable b ∧ peels65 b = true)

/-- Once its normalized first-pin state has a peelable seam, a D2 trace replays with one pin. -/
theorem sixFive_twoTrace_reduce_double_slot_of_seam {r x first second : Skeleton sixFive}
    (trace : SixFiveTwoTrace r x first second) (root : SixFiveRoot r)
    (anchor : x 3 0 = .C) (noTop : ∀ q, x 4 q ≠ .C) {early late : Fin 6}
    (deletedFirst : pinDeletes first ⟨1,early⟩) (deletedSecond : pinDeletes second ⟨2,late⟩)
    (seam : SixFiveReplaySeam (sixFiveReplayTower (pin spatial first) late)) :
    ∃ r', SixFiveRoot r' ∧ SpatialMake r' ∧ TailForm r' x 1 := by
  have madeFirst := stackAppend_preserves_spatialMake root.made_and_inv.1 trace.before
  have firstRules := spatialMake_implies_A first madeFirst
  have geometry := sixFive_twoTrace_double_slot_geometry trace firstRules anchor deletedFirst deletedSecond
  have carry := stackAppend_crystal_source trace.between 2 late ((geometry.secondCrystals late).mpr (Or.inr rfl))
  have live : NonemptyGrid spatial (pin spatial first) := ⟨2,late,by rw [carry]; decide⟩
  have pinMade : SpatialMake (pin spatial first) := MakeWith.unary .pin madeFirst live
  obtain ⟨steady,k,front,back⟩ := seam
  have rebuilt := sixFiveReplayTower_root_of_seam (pin spatial first) late
    (spatialMake_implies_A _ pinMade) carry k steady front back
  exact sixFive_twoTrace_reduce_double_slot_of_root trace root anchor noTop deletedFirst deletedSecond rebuilt

/-- The remaining D2 root obligation, with both low deletion columns already classified. -/
def SixFiveDoubleSlotSeam : Prop :=
  ∀ {r x first second : Skeleton sixFive} {early late : Fin 6},
    SixFiveTwoTrace r x first second → SixFiveRoot r → x 3 0 = .C → (∀ q, x 4 q ≠ .C) →
    pinDeletes first ⟨1,early⟩ → pinDeletes second ⟨2,late⟩ →
    SixFiveReplaySeam (sixFiveReplayTower (pin spatial first) late)

/-- A clean slot is the only alternative to the double-deletion root obligation. -/
def SixFiveCleanSlotReduce : Prop :=
  ∀ {r x first second : Skeleton sixFive}, SixFiveTwoTrace r x first second →
    SixFiveRoot r → x 3 0 = .C → (∀ q, x 4 q ≠ .C) →
    (¬ SixFiveLowSlot first 1 ∨ ¬ SixFiveLowSlot second 2) →
    ∃ r' p, SixFiveRoot r' ∧ SpatialMake r' ∧ TailForm r' x p ∧ p ≤ 1

private theorem replay_rotate_stack (x y : Skeleton sixFive) (turns : Nat) :
    rotate (stack spatial x y) turns = stack spatial (rotate x turns) (rotate y turns) := by
  change rotate (collapse sixFive .empty id (stackInput spatial x y) (2*5+1)) turns = _
  apply collapse_rotate
  intro p
  rcases p with ⟨z,q⟩
  have point (a : Skeleton sixFive) (row : Nat) :
      Grid.raw .empty (rotate a turns) ⟨row,turnCol q turns⟩ = Grid.raw .empty a ⟨row,q⟩ := by
    by_cases fit : row < 5
    · change (if h : row < 5 then a ⟨row,h⟩ (unturnCol (turnCol q turns) turns) else .empty) = _
      rw [unturn_turn]
      rfl
    · simp [Grid.raw,fit]
  change (if z < 6 then Grid.raw .empty (rotate x turns) ⟨z,turnCol q turns⟩
    else Grid.raw .empty (rotate y turns) ⟨z-6,turnCol q turns⟩) =
      (if z < 6 then Grid.raw .empty x ⟨z,q⟩ else Grid.raw .empty y ⟨z-6,q⟩)
  rw [point,point]

private theorem replay_rotate_append {a b : Skeleton sixFive} (append : StackAppend a b) (turns : Nat) :
    StackAppend (rotate a turns) (rotate b turns) := by
  induction append with
  | refl => exact .refl
  | @step y stock prior feed live ih =>
    rw [replay_rotate_stack]
    apply StackAppend.step ih
    · obtain ⟨made,z,noc,rows⟩ := feed
      have built : SpatialMake (rotate stock turns) := MakeWith.unary (.rotate turns) made (replay_live_rotate _ _ (made_nonempty made))
      exact ⟨built,z,fun t q => noc t (unturnCol q turns),fun t q h => rows t (unturnCol q turns) h⟩
    · rw [← replay_rotate_stack]
      exact replay_live_rotate _ _ live

private theorem replay_rotate_tail {r x : Skeleton sixFive} {k : Nat} (tail : TailForm r x k) (turns : Nat) :
    TailForm (rotate r turns) (rotate x turns) k := by
  induction tail with
  | zero chain => exact .zero (replay_rotate_append chain turns)
  | step _ chain ih =>
    have rotated := replay_rotate_append chain turns
    rw [rotate_pin] at rotated
    exact .step ih rotated

/-- The no-top-crystal bound reduces to the D2 seam certificate and clean-slot replay. -/
theorem six_5l_no_top_crystal_le_one_of_replay (doubleSeam : SixFiveDoubleSlotSeam)
    (cleanSlot : SixFiveCleanSlotReduce) (x : Skeleton sixFive) (made : SpatialMake x)
    (stable : Stable x) (noTop : ∀ q, x 4 q ≠ .C) :
    ∃ r p, SixFiveRoot r ∧ SpatialMake r ∧ TailForm r x p ∧ p ≤ 1 := by
  obtain ⟨r,p,root,built,tail,bound,anchor⟩ := sixFive_tail_le_two_of_no_top_crystal x made stable noTop
  by_cases small : p ≤ 1
  · exact ⟨r,p,root,built,tail,small⟩
  have two : p = 2 := by omega
  subst p
  obtain ⟨q,crystal,_⟩ := anchor rfl
  let k := 6 - q.val
  have aligns : unturnCol (c := sixFive) 0 k = q := by
    have test : ∀ q : Fin 6, unturnCol (c := sixFive) 0 (6 - q.val) = q := by decide
    exact test q
  have hit : rotate x k 3 0 = .C := by change x 3 (unturnCol 0 k) = .C; rwa [aligns]
  have absent : ∀ q, rotate x k 4 q ≠ .C := fun q => noTop (unturnCol q k)
  obtain ⟨first,second,trace⟩ := sixFive_two_trace (replay_rotate_tail tail k)
  have start := SixFiveRoot.rotate root k
  have reduced : ∃ s count, SixFiveRoot s ∧ SpatialMake s ∧ TailForm s (rotate x k) count ∧ count ≤ 1 := by
    classical
    by_cases early : SixFiveLowSlot first 1
    · by_cases late : SixFiveLowSlot second 2
      · obtain ⟨e,he⟩ := (sixFive_lowSlot_iff_row first 1 (by decide)).mp early
        obtain ⟨l,hl⟩ := (sixFive_lowSlot_iff_row second 2 (by decide)).mp late
        obtain ⟨s,sroot,smade,stail⟩ := sixFive_twoTrace_reduce_double_slot_of_seam trace start hit absent he hl
          (doubleSeam trace start hit absent he hl)
        exact ⟨s,1,sroot,smade,stail,Nat.le_refl 1⟩
      · exact cleanSlot trace start hit absent (Or.inr late)
    · exact cleanSlot trace start hit absent (Or.inl early)
  obtain ⟨s,count,sroot,_,stail,le⟩ := reduced
  let undo := sixFive.n - k % sixFive.n
  have result := replay_rotate_tail stail undo
  change TailForm (rotate s undo) (rotate (rotate x k) (sixFive.n - k % sixFive.n)) count at result
  rw [rotate_cancel] at result
  have back := SixFiveRoot.rotate sroot undo
  exact ⟨rotate s undo,count,back,back.made_and_inv.1,result,le⟩

end TMAM
