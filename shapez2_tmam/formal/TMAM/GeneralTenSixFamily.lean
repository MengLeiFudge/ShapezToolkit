import TMAM.GeneralTenSixWitness

namespace TMAM

local macro "family%" mod:ident name:ident : term =>
  return Lean.mkIdent ((Lean.Name.num (Lean.Name.str `_private.TMAM mod.getId.toString) 0 |>.str "TMAM").append name.getId)

local macro "family_unfold" mod:ident name:ident : tactic => do
  let id := Lean.mkIdent ((Lean.Name.num (Lean.Name.str `_private.TMAM mod.getId.toString) 0 |>.str "TMAM").append name.getId)
  `(tactic| unfold $id:ident)

private theorem embedding_beq {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (inj : ∀ {a b}, f a = f b → a = b) (a b : α) :
    (f a == f b) = (a == b) :=
  Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact ⟨inj, congrArg f⟩)

private theorem filter_embedded {α β : Type} (f : α → β) (xs : List α)
    (p : α → Bool) (q : β → Bool) (eq : ∀ a ∈ xs, q (f a) = p a) :
    (xs.map f).filter q = (xs.filter p).map f := by
  rw [List.filter_map]
  congr 1
  exact List.filter_congr eq

private theorem any_embedded {α β : Type} (f : α → β) (xs : List α)
    (p : α → Bool) (q : β → Bool) (eq : ∀ a ∈ xs, q (f a) = p a) :
    (xs.map f).any q = xs.any p := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_map]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hit⟩
    exact ⟨a, ha, eq a ha ▸ hit⟩
  · rintro ⟨a, ha, hit⟩
    exact ⟨f a, ⟨a, ha, rfl⟩, (eq a ha).symm ▸ hit⟩

private theorem reach_embedded {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (inj : ∀ {a b}, f a = f b → a = b) (domain : List α) (edge : α → α → Bool) (edge' : β → β → Bool)
    (edges : ∀ a ∈ domain, ∀ b ∈ domain, edge' (f a) (f b) = edge a b)
    (seed : α → Bool) (seed' : β → Bool) (seeds : ∀ a ∈ domain, seed' (f a) = seed a) :
    reach (domain.map f) edge' seed' = (reach domain edge seed).map f := by
  have rounds (k : Nat) (seen : List α) (sub : ∀ b ∈ seen, b ∈ domain) :
      (family% Reach growRounds) (domain.map f) edge' k (seen.map f) =
        ((family% Reach growRounds) domain edge k seen).map f := by
    induction k generalizing seen with
    | zero => rfl
    | succ k ih =>
      have step : (family% Reach grow) (domain.map f) edge' (seen.map f) =
          ((family% Reach grow) domain edge seen).map f := by
        family_unfold Reach grow
        apply filter_embedded
        intro a ha
        have eq := any_embedded f seen (edge a) (edge' (f a)) (fun b hb => edges a ha b (sub b hb))
        rw [eq]
        have mem : f a ∈ seen.map f ↔ a ∈ seen := by
          simp only [List.mem_map]
          exact ⟨fun ⟨b, hb, eq⟩ => inj eq ▸ hb, fun h => ⟨a, h, rfl⟩⟩
        simp only [mem]
      family_unfold Reach growRounds
      rw [step]
      exact ih _ fun b hb => (List.mem_filter.mp hb).1
  unfold reach
  rw [List.length_map, filter_embedded f domain seed seed' seeds]
  exact rounds _ _ fun b hb => (List.mem_filter.mp hb).1

private theorem components_embedded {n m : Nat} (f : Site n → Site m)
    (inj : ∀ {a b}, f a = f b → a = b) (domain : Group n)
    (edge : Site n → Site n → Bool) (edge' : Site m → Site m → Bool)
    (edges : ∀ a ∈ domain, ∀ b ∈ domain, edge' (f a) (f b) = edge a b) :
    (family% Physics components) (domain.map f) edge' =
      ((family% Physics components) domain edge).map (List.map f) := by
  have fold (seeds : Group n) (subset : ∀ a ∈ seeds, a ∈ domain) (groups : List (Group n)) :
      (seeds.map f).foldl (fun gs seed => if gs.any (·.contains seed) then gs else
        gs ++ [(family% Physics component) (domain.map f) edge' seed]) (groups.map (List.map f)) =
      (seeds.foldl (fun gs seed => if gs.any (·.contains seed) then gs else
        gs ++ [(family% Physics component) domain edge seed]) groups).map (List.map f) := by
    induction seeds generalizing groups with
    | nil => rfl
    | cons a rest ih =>
      have hit := any_embedded (List.map f) groups (·.contains a) (·.contains (f a)) fun g _ => by
        apply Bool.eq_iff_iff.mpr
        simp only [List.contains_iff_mem, List.mem_map]
        exact ⟨fun ⟨b, hb, eq⟩ => inj eq ▸ hb, fun h => ⟨a, h, rfl⟩⟩
      have comp : (family% Physics component) (domain.map f) edge' (f a) =
          ((family% Physics component) domain edge a).map f := by
        family_unfold Physics component
        exact reach_embedded f inj domain edge edge' edges _ _ fun b _ =>
          Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact ⟨inj, congrArg f⟩)
      simp only [List.map_cons, List.foldl_cons, hit, comp]
      split
      · exact ih (fun b hb => subset b (List.mem_cons_of_mem _ hb)) groups
      · simpa only [List.map_append, List.map_cons, List.map_nil] using
          ih (fun b hb => subset b (List.mem_cons_of_mem _ hb))
            (groups ++ [(family% Physics component) domain edge a])
  exact fold domain (fun _ h => h) []

private def shiftCol (offset : Nat) (room : offset + 10 ≤ n) (q : Fin 10) : Fin n :=
  ⟨offset + q.val, by omega⟩

private def shiftSite (offset : Nat) (room : offset + 10 ≤ n) (p : Site 10) : Site n :=
  ⟨p.z, shiftCol offset room p.q⟩

private theorem shiftCol_inj {offset : Nat} {room : offset + 10 ≤ n} {p q : Fin 10}
    (eq : shiftCol offset room p = shiftCol offset room q) : p = q := by
  apply Fin.ext
  have := congrArg Fin.val eq
  change offset + p.val = offset + q.val at this
  omega

private theorem shiftSite_inj {offset : Nat} {room : offset + 10 ≤ n} {p q : Site 10}
    (eq : shiftSite offset room p = shiftSite offset room q) : p = q := by
  cases p; cases q
  cases Site.mk.inj eq with
  | intro z col => cases z; cases shiftCol_inj col; rfl

private theorem stationary_embedded {n m : Nat} (f : Fin n → Fin m)
    (inj : ∀ {a b}, f a = f b → a = b) (groups : List (Group n)) :
    let site : Site n → Site m := fun p => ⟨p.z, f p.q⟩
    stationaryGroups (groups.map (List.map site)) = (stationaryGroups groups).map (List.map site) := by
  let site : Site n → Site m := fun p => ⟨p.z, f p.q⟩
  have siteInj {a b : Site n} (eq : site a = site b) : a = b := by
    cases a; cases b
    cases Site.mk.inj eq with
    | intro z col => cases z; cases inj col; rfl
  have groupInj {a b : Group n} (eq : a.map site = b.map site) : a = b :=
    (List.map_inj_right (fun _ _ h => siteInj h)).mp eq
  have preserves (g h : Group n) : supports (g.map site) (h.map site) = supports g h := by
    unfold supports
    apply any_embedded
    intro u _
    apply any_embedded
    intro l _
    simp only [site, embedding_beq f inj]
  have prune (gs : List (Group n)) : (family% Physics prune) (gs.map (List.map site)) =
      ((family% Physics prune) gs).map (List.map site) := by
    family_unfold Physics prune
    apply filter_embedded
    intro g _
    have ground : touchesGround (g.map site) = touchesGround g := by
      unfold touchesGround
      exact any_embedded _ _ _ _ fun _ _ => rfl
    rw [ground]
    congr 1
    exact any_embedded _ _ _ _ fun h _ => by
      simp only [preserves, bne, embedding_beq (List.map site) groupInj]
  have run (k : Nat) (gs : List (Group n)) :
      (family% Physics pruneRounds) k (gs.map (List.map site)) =
        ((family% Physics pruneRounds) k gs).map (List.map site) := by
    induction k generalizing gs with
    | zero => rfl
    | succ k ih =>
      family_unfold Physics pruneRounds
      rw [prune, ih]
  change stationaryGroups (groups.map (List.map site)) = _
  unfold stationaryGroups
  rw [List.length_map]
  exact run _ _

private def embedRaw {n : Nat} (offset : Nat) (raw : Raw 10 Role) : Raw n Role := fun p =>
  if h : offset ≤ p.q.val ∧ p.q.val < offset + 10 then raw ⟨p.z, ⟨p.q.val - offset, by omega⟩⟩
  else .empty

private theorem embedRaw_shift {offset : Nat} {room : offset + 10 ≤ n} (raw : Raw 10 Role) (p : Site 10) :
    embedRaw offset raw (shiftSite offset room p) = raw p := by
  have inRange : offset ≤ offset + p.q.val ∧ offset + p.q.val < offset + 10 := by omega
  simp [embedRaw, shiftSite, shiftCol, inRange]

private theorem range_add_offset (a b : Nat) : List.range (a+b) =
    List.range a ++ (List.range b).map (a + ·) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    by_cases left : i < a
    · simp [List.getElem_append_left, left]
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt left)]
      simp
      omega

private theorem embedded_domain {n : Nat} (offset : Nat) (room : offset + 10 ≤ n)
    (raw : Raw 10 Role) (pred : Role → Bool) (empty : pred .empty = false)
    (h H : Nat) (tall : h ≤ H) (above : ∀ p : Site 10, h ≤ p.z → raw p = .empty) :
    (sites n H).filter (fun p => pred (embedRaw offset raw p)) =
      ((sites 10 h).filter (fun p => pred (raw p))).map (shiftSite offset room) := by
  have row (z : Nat) : ((List.finRange n).map (Site.mk z)).filter (fun p => pred (embedRaw offset raw p)) =
      (((List.finRange 10).map (Site.mk z)).filter (fun p => pred (raw p))).map (shiftSite offset room) := by
    let mid := (List.finRange 10).map (shiftCol offset room)
    let before := (List.finRange offset).map fun q => (⟨q.val, by omega⟩ : Fin n)
    let after := (List.finRange (n - (offset + 10))).map fun q => (⟨offset + 10 + q.val, by omega⟩ : Fin n)
    have cols : List.finRange n = before ++ mid ++ after := by
      apply List.ext_getElem
      · simp [before, mid, after]; omega
      · intro i hi hj
        by_cases l : i < offset
        · rw [List.getElem_append_left (by simp [before, mid]; omega),
            List.getElem_append_left (by simpa [before] using l)]
          apply Fin.ext; simp [before]
        · by_cases r : i < offset + 10
          · rw [List.getElem_append_left (by simpa [before, mid] using r),
              List.getElem_append_right (by simpa [before] using Nat.le_of_not_gt l)]
            apply Fin.ext
            simp [mid, before, shiftCol]
            omega
          · rw [List.getElem_append_right (by simpa [before, mid] using Nat.le_of_not_gt r)]
            apply Fin.ext
            simp [after, before, mid]
            omega
    rw [cols]
    simp only [List.map_append, List.filter_append]
    have skipLeft : (before.map (Site.mk z)).filter (fun p => pred (embedRaw offset raw p)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro p ha
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hu
      have no : ¬ (offset ≤ q.val ∧ q.val < offset + 10) := by omega
      simp [embedRaw, no, empty]
    have skipRight : (after.map (Site.mk z)).filter (fun p => pred (embedRaw offset raw p)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro p ha
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hu
      have no : ¬ (offset ≤ offset + 10 + q.val ∧ offset + 10 + q.val < offset + 10) := by omega
      simp [embedRaw, no, empty]
    rw [skipLeft, skipRight, List.nil_append, List.append_nil]
    have mapEq : mid.map (Site.mk z) = ((List.finRange 10).map (Site.mk z)).map (shiftSite offset room) := by
      simp only [mid, List.map_map]; rfl
    rw [mapEq]
    exact filter_embedded _ _ _ _ fun p _ => congrArg pred (embedRaw_shift raw p)
  simp only [sites, List.filter_flatMap, row, List.map_flatMap]
  have e : H = h + (H - h) := by omega
  conv => lhs; rw [e, range_add_offset, List.flatMap_append]
  apply List.append_right_eq_self.mpr
  apply List.flatMap_eq_nil_iff.mpr
  intro z hz
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
  rw [List.map_eq_nil_iff]
  apply List.filter_eq_nil_iff.mpr
  rintro p hp
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
  simp [above ⟨h+i,q⟩ (Nat.le_add_right h i), empty]

private theorem embedded_connected {n : Nat} (offset : Nat) (room : offset + 10 ≤ n)
    (raw : Raw 10 Role) (p q : Site 10) (hp : p.q.val < 9) (hq : q.q.val < 9) :
    connected (embedRaw offset raw) (shiftSite offset room p) (shiftSite offset room q) = connected raw p q := by
  have edge (a b : Fin 10) (ha : a.val < 9) :
      (((shiftCol offset room a).val + 1) % n == (shiftCol offset room b).val) = ((a.val + 1) % 10 == b.val) := by
    change ((offset + a.val + 1) % n == offset + b.val) = _
    rw [Nat.mod_eq_of_lt (show offset + a.val + 1 < n by omega),
      Nat.mod_eq_of_lt (show a.val + 1 < 10 by omega)]
    exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; omega)
  unfold connected ringAdjacent
  rw [embedRaw_shift, embedRaw_shift]
  simp only [shiftSite, embedding_beq (shiftCol offset room) shiftCol_inj, edge _ _ hp, edge _ _ hq]

private theorem embedded_adhesion {n : Nat} (offset : Nat) (room : offset + 10 ≤ n)
    (raw : Raw 10 Role) (h H : Nat) (tall : h ≤ H)
    (above : ∀ p : Site 10, h ≤ p.z → raw p = .empty)
    (outside : ∀ p : Site 10, 9 ≤ p.q.val → raw p = .empty) :
    adhesionGroups (embedRaw offset raw) H = (adhesionGroups raw h).map (List.map (shiftSite offset room)) := by
  unfold adhesionGroups occupied
  rw [embedded_domain offset room raw (· != .empty) rfl h H tall above]
  apply components_embedded _ shiftSite_inj
  intro p hp q hq
  apply embedded_connected
  · exact Nat.lt_of_not_ge fun far => by simpa [outside p far] using (List.mem_filter.mp hp).2
  · exact Nat.lt_of_not_ge fun far => by simpa [outside q far] using (List.mem_filter.mp hq).2

private theorem embedded_fusion {n : Nat} (offset : Nat) (room : offset + 10 ≤ n)
    (raw : Raw 10 Role) (h H : Nat) (tall : h ≤ H)
    (above : ∀ p : Site 10, h ≤ p.z → raw p = .empty)
    (outside : ∀ p : Site 10, 9 ≤ p.q.val → raw p = .empty) :
    fusionGroups (embedRaw offset raw) H = (fusionGroups raw h).map (List.map (shiftSite offset room)) := by
  unfold fusionGroups
  rw [embedded_domain offset room raw (· == .C) rfl h H tall above]
  apply components_embedded _ shiftSite_inj
  intro p hp q hq
  have colP : p.q.val < 9 := Nat.lt_of_not_ge fun far => by simpa [outside p far] using (List.mem_filter.mp hp).2
  have colQ : q.q.val < 9 := Nat.lt_of_not_ge fun far => by simpa [outside q far] using (List.mem_filter.mp hq).2
  unfold fused
  rw [embedRaw_shift, embedRaw_shift, embedded_connected offset room raw p q colP colQ]

private theorem embedRaw_removeBroken {n : Nat} (offset : Nat) (room : offset + 10 ≤ n)
    (raw : Raw 10 Role) (gs : List (Group 10)) :
    removeBroken (embedRaw offset raw) (gs.map (List.map (shiftSite offset room))) =
      embedRaw offset (removeBroken raw gs) := by
  have broken : (gs.map (List.map (shiftSite offset room))).filter (fun g =>
      g.any fun p => embedRaw offset raw p == .empty) =
      (gs.filter fun g => g.any fun p => raw p == .empty).map (List.map (shiftSite offset room)) := by
    apply filter_embedded
    intro g _
    exact any_embedded _ _ _ _ fun p _ => congrArg (· == .empty) (embedRaw_shift raw p)
  funext p
  unfold removeBroken
  rw [broken]
  by_cases inside : offset ≤ p.q.val ∧ p.q.val < offset + 10
  · let orig : Site 10 := ⟨p.z, ⟨p.q.val - offset, by omega⟩⟩
    have siteEq : shiftSite offset room orig = p := by
      cases p with
      | mk z q =>
        apply congrArg (Site.mk z)
        apply Fin.ext
        change offset + (q.val - offset) = q.val
        change offset ≤ q.val ∧ q.val < offset + 10 at inside
        omega
    rw [← siteEq, embedRaw_shift, embedRaw_shift]
    have hit := any_embedded (List.map (shiftSite offset room))
      (gs.filter fun g => g.any fun p => raw p == .empty) (·.contains orig)
      (·.contains (shiftSite offset room orig)) fun g _ => by
        simp only [List.contains_eq_any_beq]
        exact any_embedded _ _ _ _ fun q _ => embedding_beq _ shiftSite_inj orig q
    rw [hit]
  · have gone : embedRaw offset raw p = .empty := by simp [embedRaw, inside]
    rw [gone]
    simp [embedRaw, inside]

private theorem embedded_land {n : Nat} (offset : Nat) (room : offset + 10 ≤ n)
    (fixed block : Group 10) (placed : List (Site 10 × Site 10)) :
    let f := shiftSite offset room
    let pair := Prod.map f f
    (family% Physics land) (fixed.map f) (placed.map pair) (block.map f) =
      ((family% Physics land) fixed placed block).map pair := by
  intro f pair
  cases block with
  | nil => rfl
  | cons first rest =>
    have height : (family% Physics landingHeight) ((first :: rest).map f) (fixed.map f)
        (placed.map pair) first.z = (family% Physics landingHeight) (first :: rest) fixed placed first.z := by
      family_unfold Physics landingHeight
      rw [filter_embedded f fixed (·.z < first.z) (·.z < first.z) (fun _ _ => rfl),
        filter_embedded pair placed (fun o => o.2.z < first.z) (fun o => o.2.z < first.z) (fun _ _ => rfl)]
      rw [show ((placed.filter fun o => o.2.z < first.z).map pair).map Prod.fst =
        ((placed.filter fun o => o.2.z < first.z).map Prod.fst).map f from by simp only [List.map_map]; rfl,
        ← List.map_append, List.foldl_map]
      congr 1
      funext top p
      have col : ((first :: rest).map f).any (fun x => x.q == (f p).q) =
          (first :: rest).any (fun x => x.q == p.q) := by
        exact any_embedded _ _ _ _ fun x _ => embedding_beq (shiftCol offset room) shiftCol_inj x.q p.q
      rw [col]
      rfl
    family_unfold Physics land
    simp only [List.map_cons, List.map_append, List.map_map]
    rw [show (family% Physics landingHeight) (f first :: rest.map f) (fixed.map f) (placed.map pair) (f first).z = _ from height]
    rfl

private theorem embedded_moving {n : Nat} (offset : Nat) (room : offset + 10 ≤ n)
    (raw : Raw 10 Role) (h H : Nat) (tall : h ≤ H) (fixed : Group 10)
    (above : ∀ p : Site 10, h ≤ p.z → raw p = .empty)
    (outside : ∀ p : Site 10, 9 ≤ p.q.val → raw p = .empty) :
    (family% Physics movingLayers) (embedRaw offset raw) H (fixed.map (shiftSite offset room)) =
      ((family% Physics movingLayers) raw h fixed).map (List.map (shiftSite offset room)) := by
  family_unfold Physics movingLayers
  simp only [occupied]
  rw [embedded_domain offset room raw (· != .empty) rfl h H tall above]
  let f := shiftSite offset room
  let m := ((sites 10 h).filter fun p => raw p != .empty).filter fun p => !fixed.contains p && raw p != .C
  have filtered : (((sites 10 h).filter (fun p => raw p != .empty)).map f).filter
      (fun p => !(fixed.map f).contains p && embedRaw offset raw p != .C) = m.map f := by
    apply filter_embedded
    intro p _
    rw [embedRaw_shift]
    have mem : (fixed.map f).contains (f p) = fixed.contains p := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem, List.mem_map]
      exact ⟨fun ⟨q, hq, e⟩ => shiftSite_inj e ▸ hq, fun hp => ⟨p,hp,rfl⟩⟩
    rw [mem]
  change (List.range H).flatMap (fun z => _) = ((List.range h).flatMap (fun z => _)).map (List.map f)
  rw [filtered, List.map_flatMap]
  have step (z : Nat) :
      (family% Physics components) ((m.map f).filter (·.z == z)) (connected (embedRaw offset raw)) =
      ((family% Physics components) (m.filter (·.z == z)) (connected raw)).map (List.map f) := by
    rw [filter_embedded f m (·.z == z) (·.z == z) (fun _ _ => rfl)]
    apply components_embedded _ shiftSite_inj
    intro p hp q hq
    have bound (p : Site 10) (hp : p ∈ m.filter (·.z == z)) : p.q.val < 9 := by
      have present := (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp hp).1).1).2
      exact Nat.lt_of_not_ge fun far => by simp [outside p far] at present
    exact embedded_connected offset room raw p q (bound p hp) (bound q hq)
  simp only [step]
  have eq : H = h + (H-h) := by omega
  conv => lhs; rw [eq, range_add_offset, List.flatMap_append]
  suffices more : ((List.range (H-h)).map (h+·)).flatMap (fun z =>
      ((family% Physics components) (m.filter (·.z == z)) (connected raw)).map (List.map f)) = [] by
    rw [more, List.append_nil]
  apply List.flatMap_eq_nil_iff.mpr
  rintro z hz
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
  have no : m.filter (·.z == h + i) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp equal
    have present := (List.mem_filter.mp (List.mem_filter.mp hp).1).2
    have high : h ≤ p.z := by have := beq_iff_eq.mp equal; omega
    simp [above p high] at present
  rw [no]
  rfl

private theorem embedded_settlement {n : Nat} (offset : Nat) (room : offset + 10 ≤ n)
    (raw : Raw 10 Role) (h H : Nat) (tall : h ≤ H) (fusion : List (Group 10))
    (above : ∀ p : Site 10, h ≤ p.z → raw p = .empty)
    (outside : ∀ p : Site 10, 9 ≤ p.q.val → raw p = .empty) :
    let f := shiftSite offset room
    settlement (embedRaw offset raw) H (fusion.map (List.map f)) =
      (settlement raw h fusion).map (Prod.map f f) := by
  intro f
  have gone (p : Site 10) (empty : raw p = .empty) : removeBroken raw fusion p = .empty := by
    simp [removeBroken, empty]
  have high p bound := gone p (above p bound)
  have far p bound := gone p (outside p bound)
  simp only [settlement]
  rw [embedRaw_removeBroken, embedded_adhesion offset room _ h H tall high far]
  rw [show stationaryGroups ((adhesionGroups (removeBroken raw fusion) h).map (List.map f)) =
    (stationaryGroups (adhesionGroups (removeBroken raw fusion) h)).map (List.map f) from
      stationary_embedded (shiftCol offset room) shiftCol_inj _]
  rw [← List.map_flatten, embedded_moving offset room _ h H tall _ high far]
  simp only [List.map_append, List.map_map]
  congr 1
  · generalize (stationaryGroups (adhesionGroups (removeBroken raw fusion) h)).flatten = fixed
    generalize (family% Physics movingLayers) (removeBroken raw fusion) h fixed = blocks
    have step (bs : List (Group 10)) (ps : List (Site 10 × Site 10)) :
        (bs.map (List.map f)).foldl ((family% Physics land) (fixed.map f)) (ps.map (Prod.map f f)) =
          (bs.foldl ((family% Physics land) fixed) ps).map (Prod.map f f) := by
      induction bs generalizing ps with
      | nil => rfl
      | cons b bs ih =>
      simp only [List.map_cons, List.foldl_cons]
      rw [embedded_land offset room fixed b ps]
      exact ih _
    exact step blocks []

private theorem select_embedded {n : Nat} (offset : Nat) (room : offset + 10 ≤ n)
    (raw : Raw 10 Role) (origins : List (Site 10 × Site 10)) :
    select .empty (embedRaw offset raw) (origins.map (Prod.map (shiftSite offset room) (shiftSite offset room))) =
      embedRaw offset (select .empty raw origins) := by
  funext p
  induction origins with
  | nil => simp [select, embedRaw]
  | cons a origins ih =>
    by_cases inside : offset ≤ p.q.val ∧ p.q.val < offset + 10
    · let orig : Site 10 := ⟨p.z, ⟨p.q.val - offset, by omega⟩⟩
      have eq : shiftSite offset room orig = p := by
        cases p with
        | mk z q =>
          apply congrArg (Site.mk z)
          apply Fin.ext
          change offset + (q.val - offset) = q.val
          change offset ≤ q.val ∧ q.val < offset + 10 at inside
          omega
      rw [← eq] at ih ⊢
      rw [embedRaw_shift] at ih ⊢
      have cmp := embedding_beq (shiftSite offset room) shiftSite_inj a.1 orig
      cases hit : (a.1 == orig) with
      | false => simpa only [select, List.map_cons, List.find?_cons, Prod.map_fst, cmp, hit, Bool.false_eq_true, ite_false] using ih
      | true => simp [select, cmp, hit, embedRaw_shift]
    · have no : shiftSite offset room a.1 ≠ p := fun e => by
        apply inside
        rw [← e]
        change offset ≤ offset + a.1.q.val ∧ offset + a.1.q.val < offset + 10
        omega
      simpa [select, embedRaw, inside, no] using ih

private def padGrid (c : Config) (offset : Nat) (x : Skeleton tenSix) : Skeleton c :=
  fun z q => embedRaw offset (Grid.raw .empty x) ⟨z.val,q⟩

private theorem padGrid_raw (c : Config) (offset : Nat) (x : Skeleton tenSix) (high : 6 ≤ c.H) :
    Grid.raw .empty (padGrid c offset x) = embedRaw offset (Grid.raw .empty x) := by
  funext p
  by_cases inside : p.z < c.H
  · simp [Grid.raw, padGrid, inside]
  · have beyond : ¬ p.z < 6 := by omega
    simp [Grid.raw, embedRaw, inside, beyond]

private theorem raw_six_above (x : Skeleton tenSix) (p : Site 10) (h : 6 ≤ p.z) :
    Grid.raw .empty x p = .empty := by simp [Grid.raw, show ¬ p.z < 6 by omega]

private theorem padGrid_collapse (c : Config) (offset : Nat) (room : offset + 10 ≤ c.n)
    (high : 6 ≤ c.H) (raw : Raw 10 Role) (fusion : List (Group 10))
    (above : ∀ p : Site 10, 6 ≤ p.z → raw p = .empty)
    (outside : ∀ p : Site 10, 9 ≤ p.q.val → raw p = .empty) :
    collapse c .empty id (embedRaw offset raw) c.H (fusion.map (List.map (shiftSite offset room))) =
      padGrid c offset (collapse tenSix .empty id raw 6 fusion) := by
  funext z q
  simp only [collapse, id_eq]
  rw [embedded_settlement offset room raw 6 c.H high fusion above outside, select_embedded offset room]
  unfold padGrid embedRaw
  split
  · rename_i inside
    change offset ≤ q.val ∧ q.val < offset + 10 at inside
    by_cases hz : z.val < 6
    · simp [Grid.raw, hz]
    · have empty : select .empty raw (settlement raw 6 fusion)
          ⟨z.val, ⟨q.val - offset, by omega⟩⟩ = .empty := by
        by_cases hit : select .empty raw (settlement raw 6 fusion) ⟨z.val, ⟨q.val - offset, by omega⟩⟩ = .empty
        · exact hit
        · obtain ⟨s, hs, reads⟩ := select_origin _ _ _ hit
          have le : z.val ≤ s.z := settlement_nonascending _ _ _ hs
          exact reads.trans (above s (by omega))
      simpa [Grid.raw, hz] using empty
  · rfl

private theorem padGrid_spatial (c : Config) (offset : Nat) (room : offset + 10 ≤ c.n)
    (high : 6 ≤ c.H) (x : Skeleton tenSix) (far : ∀ z q, 9 ≤ q.val → x z q = .empty) :
    spatialF (padGrid c offset x) = padGrid c offset (spatialF x) := by
  have outside (p : Site 10) (h : 9 ≤ p.q.val) : Grid.raw .empty x p = .empty := by
    unfold Grid.raw
    split
    · exact far _ _ h
    · rfl
  unfold spatialF
  rw [padGrid_raw c offset x high]
  exact padGrid_collapse c offset room high _ [] (raw_six_above x) outside

private theorem padGrid_read (c : Config) (offset : Nat) (room : offset + 10 ≤ c.n)
    (high : 6 ≤ c.H) (x : Skeleton tenSix) (z : Fin 6) (q : Fin 10) :
    padGrid c offset x (z.castLE high) (shiftCol offset room q) = x z q := by
  change embedRaw offset (Grid.raw .empty x) (shiftSite offset room ⟨z.val,q⟩) = _
  rw [embedRaw_shift]
  simp [Grid.raw, z.isLt]

private abbrev seamStart (c : Config) := c.n / 2 - 5

private theorem seamRoom (c : Config) (wide : 10 ≤ c.n) : seamStart c + 10 ≤ c.n := by
  dsimp [seamStart]
  omega

private theorem pad_preCut (c : Config) : generalTenSixPreCut c = padGrid c (seamStart c) tenSixPreCut := by
  have table (z : Fin 6) (q : Fin 10) : (family% GeneralTenSixWitness witnessCell10) z.val q.val = tenSixPreCut z q := by
    revert z q
    decide +kernel
  funext z q
  unfold generalTenSixPreCut padGrid embedRaw
  by_cases start : seamStart c ≤ q.val
  · by_cases endQ : q.val < seamStart c + 10
    · rw [ite_eq_left start, dite_eq_left ⟨start,endQ⟩]
      by_cases zIn : z.val < 6
      · exact (table ⟨z.val,zIn⟩ ⟨q.val-seamStart c,by omega⟩).trans (by simp [Grid.raw, zIn])
      · rw [(family% GeneralTenSixWitness witnessCell10_above) _ _ (by omega)]
        simp [Grid.raw, zIn]
    · rw [ite_eq_left start, dite_eq_right (fun h => endQ h.2)]
      have cols : 6 ≤ q.val - (c.n / 2 - 5) := by
        change ¬ q.val < c.n / 2 - 5 + 10 at endQ
        omega
      exact (family% GeneralTenSixWitness witnessCell10_outside) _ _ cols
  · rw [ite_eq_right start, dite_eq_right (fun h => start h.1)]

/-- The embedded frame and its seam trigger are stationary before cutting. -/
theorem generalTenSixPreCut_stable (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H) :
    Stable (generalTenSixPreCut c) := by
  have far : ∀ (z : Fin 6) (q : Fin 10), 9 ≤ q.val → tenSixPreCut z q = .empty := by decide +kernel
  rw [pad_preCut]
  unfold Stable
  rw [padGrid_spatial c _ (seamRoom c wide) high _ far, tenSixPreCut_stable]

private theorem padGrid_cut (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H)
    (x : Skeleton tenSix) (far : ∀ z q, 9 ≤ q.val → x z q = .empty) :
    cut spatial (padGrid c (seamStart c) x) .front = padGrid c (seamStart c) (cut spatial x .front) := by
  let offset := seamStart c
  let raw := Grid.raw .empty x
  let kept : Raw 10 Role := fun p => if Side.front.keeps p.q then raw p else .empty
  have offsetEq : offset + 5 = c.n / 2 := by dsimp [offset, seamStart]; omega
  have outside (p : Site 10) (h : 9 ≤ p.q.val) : raw p = .empty := by
    unfold raw Grid.raw
    split
    · exact far _ _ h
    · rfl
  have mask : (fun p : Site c.n => if Side.front.keeps p.q then embedRaw offset raw p else .empty) =
      embedRaw offset kept := by
    funext p
    by_cases inside : offset ≤ p.q.val ∧ p.q.val < offset + 10
    · have eq : (p.q.val < c.n / 2) = (p.q.val - offset < 5) := propext (by omega)
      simp [embedRaw, inside, kept, Side.keeps, eq]
    · simp [embedRaw, inside]
  simp only [cut, spatial, id_eq, padGrid_raw c _ _ high]
  rw [mask, embedded_fusion offset (seamRoom c wide) raw 6 c.H high (raw_six_above x) outside]
  exact padGrid_collapse c offset (seamRoom c wide) high kept _
    (fun p h => by simp [kept, raw, raw_six_above x p h]) (fun p h => by simp [kept, outside p h])

/-- The first cut follows the same settlement as the ten-column witness. -/
theorem generalTenSix_cut_nonempty (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H) :
    NonemptyGrid spatial (cut spatial (generalTenSixPreCut c) .front) := by
  have far : ∀ (z : Fin 6) (q : Fin 10), 9 ≤ q.val → tenSixPreCut z q = .empty := by decide +kernel
  rw [pad_preCut, padGrid_cut c wide high _ far]
  obtain ⟨z,q,live⟩ := tenSix_cut_nonempty
  exact ⟨z.castLE high,shiftCol _ (seamRoom c wide) q,by
    exact (padGrid_read c _ (seamRoom c wide) high _ z q).symm ▸ live⟩

theorem generalTenSix_cut_not_stable (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H) :
    ¬ Stable (cut spatial (generalTenSixPreCut c) .front) := by
  have far : ∀ (z : Fin 6) (q : Fin 10), 9 ≤ q.val → tenSixPreCut z q = .empty := by decide +kernel
  have cutFar : ∀ (z : Fin 6) (q : Fin 10), 9 ≤ q.val → cut spatial tenSixPreCut .front z q = .empty := by
    rw [tenSix_cut_eq]
    decide +kernel
  rw [pad_preCut, padGrid_cut c wide high _ far]
  unfold Stable
  rw [padGrid_spatial c _ (seamRoom c wide) high _ cutFar]
  intro eq
  apply tenSix_cut_not_stable
  funext z q
  have cell := congrFun (congrFun eq (z.castLE high)) (shiftCol _ (seamRoom c wide) q)
  exact (padGrid_read c _ (seamRoom c wide) high _ z q).symm.trans
    (cell.trans (padGrid_read c _ (seamRoom c wide) high _ z q))

private theorem preCut_halves_stable (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H)
    (side : Side) : Stable (stripMask (generalTenSixPreCut c) side) := by
  have offsetEq : seamStart c + 5 = c.n / 2 := by dsimp [seamStart]; omega
  have eq : stripMask (generalTenSixPreCut c) side = padGrid c (seamStart c) (stripMask tenSixPreCut side) := by
    rw [pad_preCut]
    funext z q
    unfold stripMask padGrid embedRaw
    by_cases inside : seamStart c ≤ q.val ∧ q.val < seamStart c + 10
    · have bound : (q.val < c.n / 2) = (q.val - seamStart c < 5) := propext (by omega)
      have reversed : (c.n / 2 ≤ q.val) = (5 ≤ q.val - seamStart c) := propext (by omega)
      by_cases hz : z.val < 6 <;> cases side <;> simp [inside, Side.keeps, Grid.raw, hz, bound, reversed]
    · simp only [dite_eq_right inside, ite_self]
  have far : ∀ (z : Fin 6) (q : Fin 10), 9 ≤ q.val → stripMask tenSixPreCut side z q = .empty := by
    cases side <;> decide +kernel
  have stable : ∀ z q, spatialF (stripMask tenSixPreCut side) z q = stripMask tenSixPreCut side z q := by
    cases side <;> decide +kernel
  rw [eq]
  unfold Stable
  rw [padGrid_spatial c _ (seamRoom c wide) high _ far, funext fun z => funext (stable z)]

/-- The seam exchange assembles the witness from its two manufactured projections. -/
theorem generalTenSixPreCut_spatialMake_of_halves (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H)
    (front : SpatialMake (stripMask (generalTenSixPreCut c) .front))
    (back : SpatialMake (stripMask (generalTenSixPreCut c) .back)) :
    SpatialMake (generalTenSixPreCut c) := by
  have eq : mergeHalves (stripMask (generalTenSixPreCut c) .front)
      (stripMask (generalTenSixPreCut c) .back) = generalTenSixPreCut c := by
    funext z q
    by_cases kept : q.val < c.n / 2
    · simp [mergeHalves, stripMask, Side.keeps, kept]
    · simp [mergeHalves, stripMask, Side.keeps, kept, Nat.le_of_not_gt kept]
  rw [← eq]
  exact strip_make_merge_stable _ _ front back (preCut_halves_stable c wide high .front)
    (preCut_halves_stable c wide high .back) (by intros; simp_all [stripMask]) (by intros; simp_all [stripMask])

/-- The geometric part of Proposition 1.2 requires only a construction of the input. -/
theorem general_ten_six_unstable_cut_of_make (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H)
    (made : SpatialMake (generalTenSixPreCut c)) :
    A (generalTenSixPreCut c) ∧ Stable (generalTenSixPreCut c) ∧
      NonemptyGrid spatial (cut spatial (generalTenSixPreCut c) .front) ∧
      SpatialMake (cut spatial (generalTenSixPreCut c) .front) ∧
      ¬ Stable (cut spatial (generalTenSixPreCut c) .front) := by
  have live := generalTenSix_cut_nonempty c wide high
  exact ⟨generalTenSixPreCut_A c high, generalTenSixPreCut_stable c wide high, live,
    .unary (.cut .front) made live, generalTenSix_cut_not_stable c wide high⟩

end TMAM
