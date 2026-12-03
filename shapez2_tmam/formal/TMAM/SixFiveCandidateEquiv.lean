import TMAM.SixFiveCandidateCount

namespace TMAM

local macro "count%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.SixFiveCandidateCount 0 |>.str "TMAM") name.getId.toString)

private abbrev Profile65 := List Nat × List Nat × List Nat × (count% Interface65)
private abbrev Key65 := List Role × List Role × List Role

private def flankProfile65 (a b solid : List Nat) (word : List Role) :
    Option (count% Interface65) :=
  (count% flankInterface65) a b solid ((count% materialRows65) word, (count% columnRuns65) word)

private def acceptsProfiles65 (profile : Profile65) (l r : List Role) : Bool :=
  let (a,b,solid,middle) := profile
  match flankProfile65 a b solid l, flankProfile65 b a solid r with
  | some left, some right => (count% checkInterface65) (left ++ middle ++ right)
  | _, _ => false

/-- Unweighted test on individual normalized word triples. -/
def interfaceCandidate65 (l m r : List Role) : Bool :=
  admissibleColumns65.contains l && admissibleColumns65.contains r &&
    bidirectionalFailMiddle65.contains m &&
    ((count% middleProfile65) m).any (fun profile => acceptsProfiles65 profile l r)

/-- The uncompressed list underlying the weighted interface count. -/
def interfaceCandidates65 : List Key65 :=
  bidirectionalFailMiddle65.flatMap fun m =>
    match (count% middleProfile65) m with
    | none => []
    | some profile => admissibleColumns65.flatMap fun l =>
        (admissibleColumns65.filter (acceptsProfiles65 profile l)).map fun r => (l,m,r)

theorem mem_interfaceCandidates65 (l m r : List Role) :
    (l,m,r) ∈ interfaceCandidates65 ↔ interfaceCandidate65 l m r = true := by
  simp only [interfaceCandidates65, interfaceCandidate65, List.mem_flatMap, Bool.and_eq_true,
    List.contains_iff_mem]
  constructor
  · rintro ⟨m', hm, hs⟩
    cases profile : (count% middleProfile65) m' with
    | none => simp [profile] at hs
    | some key =>
      simp only [profile, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq] at hs
      obtain ⟨l', hl, r', ⟨hr, pass⟩, rfl, rfl, rfl⟩ := hs
      simp [hl, hr, hm, profile, pass]
  · rintro ⟨⟨⟨hl, hr⟩, hm⟩, pass⟩
    refine ⟨m, hm, ?_⟩
    cases profile : (count% middleProfile65) m with
    | none => simp [profile] at pass
    | some key =>
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq]
      exact ⟨l, hl, r, ⟨hr, by simpa [profile] using pass⟩, by simp⟩

private theorem foldWeights_sum [BEq α] [LawfulBEq α] (score : α → Nat) (xs : List α) :
    (((xs.foldr (count% addWeight65) []).map fun (a,n) => n * score a).sum) =
      (xs.map score).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    rw [(count% addWeight65_sum), ih, Nat.add_comm]

private theorem sum_filterMap_map (xs : List α) (f : α → Option β) (score : β → Nat) :
    ((xs.filterMap f).map score).sum = (xs.map fun x => ((f x).map score).getD 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [h, ih]

private theorem length_filter_sum (xs : List α) (test : α → Bool) :
    (xs.filter test).length = (xs.map fun x => if test x then 1 else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : test x <;> simp [h, ih, Nat.add_comm]

private theorem flanks_eq : (count% candidateFlanks65) =
    admissibleColumns65.map (fun word => ((count% materialRows65) word, (count% columnRuns65) word)) := rfl

private theorem countProfile_eq_length (m : List Role) (profile : Profile65) :
    (count% countProfile65) (count% candidateFlanks65) profile =
    (admissibleColumns65.flatMap fun l =>
      (admissibleColumns65.filter (acceptsProfiles65 profile l)).map fun r => (l,m,r)).length := by
  obtain ⟨a,b,solid,middle⟩ := profile
  change (count% withBuckets65) (fun right =>
    (((count% bucketBy65) a b solid (count% candidateFlanks65)).map fun (l,n) =>
      n * (right.map fun (r,k) => if (count% checkInterface65) (l ++ middle ++ r) then k else 0).sum).sum)
      ((count% bucketBy65) b a solid (count% candidateFlanks65)) = _
  rw [(count% withBuckets65_eq)]
  have score (l : count% Interface65) :
      (((count% bucketBy65) b a solid (count% candidateFlanks65)).map fun (r,k) =>
        if (count% checkInterface65) (l ++ middle ++ r) then k else 0).sum =
      (admissibleColumns65.map fun r => ((flankProfile65 b a solid r).map fun profile =>
        if (count% checkInterface65) (l ++ middle ++ profile) then 1 else 0).getD 0).sum := by
    have move (p : (count% Interface65) × Nat) :
        (if (count% checkInterface65) (l ++ middle ++ p.1) then p.2 else 0) =
        p.2 * (if (count% checkInterface65) (l ++ middle ++ p.1) then 1 else 0) := by
      split <;> simp
    simp only [move]
    rw [(count% bucketBy65_sum) b a solid _ (fun profile =>
      if (count% checkInterface65) (l ++ middle ++ profile) then 1 else 0), sum_filterMap_map, flanks_eq]
    simp only [List.map_map, Function.comp_def, flankProfile65]
  rw [(count% bucketBy65_sum) a b solid _ (fun l =>
    ((((count% bucketBy65) b a solid (count% candidateFlanks65)).map fun (r,k) =>
      if (count% checkInterface65) (l ++ middle ++ r) then k else 0).sum))]
  simp only [flanks_eq] at score
  simp only [sum_filterMap_map, flanks_eq,
    List.map_map, Function.comp_def, List.length_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro l _
  simp only [List.length_map]
  cases h : flankProfile65 a b solid l with
  | none =>
    simp only [flankProfile65] at h
    have reject : acceptsProfiles65 (a,b,solid,middle) l = fun _ => false := by
      funext r
      simp [acceptsProfiles65, flankProfile65, h]
    simp only [reject, h, Option.map_none, Option.getD_none]
    have empty : admissibleColumns65.filter (fun _ => false) = [] :=
      List.eq_nil_iff_forall_not_mem.mpr (by simp)
    rw [empty]
    rfl
  | some profile =>
    simp only [flankProfile65] at h
    simp only [h, Option.map_some, Option.getD_some]
    rw [score profile, length_filter_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro r _
    have h' := h
    change flankProfile65 a b solid l = some profile at h'
    cases e : flankProfile65 b a solid r <;> simp [acceptsProfiles65, h', e]

/-- Expanding the interface buckets preserves the exact count of word triples. -/
theorem interfaceCandidates65_length : interfaceCandidates65.length = 69744 := by
  rw [← bidirectionalFail65_count_eq_69744]
  rw [show bidirectionalFail65Count =
      ((((bidirectionalFailMiddle65.filterMap (count% middleProfile65)).foldr (count% addWeight65) []).map
        fun (key,weight) => weight * (count% countProfile65) (count% candidateFlanks65) key).sum) from rfl]
  simp only [interfaceCandidates65, List.length_flatMap, foldWeights_sum, sum_filterMap_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m _
  cases h : (count% middleProfile65) m with
  | none => rfl
  | some profile => exact (countProfile_eq_length m profile).symm

private theorem middleProfile_of_gaps {m : List Role} {a b : Nat}
    (gaps : (count% gaps65) m = [a,b]) :
    (count% middleProfile65) m =
      (((count% summarize65) ((count% materialRows65) m) ((count% columnRuns65) m)).map
        fun links => ((List.range 5).filter ((count% run65) m a),
          (List.range 5).filter ((count% run65) m b), (count% materialRows65) m, links)) := by
  change (match (count% gaps65) m with
    | [a,b] => _
    | _ => none) = _
  rw [gaps]
  dsimp only
  cases (count% summarize65) ((count% materialRows65) m) ((count% columnRuns65) m) <;> rfl

/-- Every accepted interface triple satisfies the normalized directional tests. -/
theorem interfaceCandidate65_direction {l m r : List Role}
    (pass : interfaceCandidate65 l m r = true) :
    l ∈ admissibleColumns65 ∧ m ∈ admissibleColumns65 ∧ r ∈ admissibleColumns65 ∧
    ∃ a b, (count% gaps65) m = [a,b] ∧
      (count% only65) m l a b = true ∧ (count% only65) m r b a = true := by
  simp only [interfaceCandidate65, Bool.and_eq_true, List.contains_iff_mem] at pass
  obtain ⟨⟨⟨hl,hr⟩,hm⟩,pass⟩ := pass
  obtain ⟨hm,a,b,_,gaps⟩ := (mem_bidirectionalFailMiddle65 m).mp hm
  rw [middleProfile_of_gaps gaps] at pass
  let solid := (count% materialRows65) m
  change (((count% summarize65) solid ((count% columnRuns65) m)).map _).any _ = true at pass
  cases middle : (count% summarize65) solid ((count% columnRuns65) m) with
  | none => simp [middle] at pass
  | some links =>
    simp only [middle, Option.map_some, Option.any_some, acceptsProfiles65, flankProfile65,
      (count% flankInterface65_eq)] at pass
    refine ⟨hl,hm,hr,a,b,gaps,?_,?_⟩
    · cases h : (count% only65) m l a b <;> simp [h] at pass ⊢
    · cases h : (count% only65) m r b a <;> simp [h] at pass ⊢

theorem interfaceCandidate65_disjoint {l m r : List Role}
    (pass : interfaceCandidate65 l m r = true) : interfaceCandidate65 r m l = false := by
  cases swapped : interfaceCandidate65 r m l with
  | false => rfl
  | true =>
    obtain ⟨_,_,_,a,b,gaps,left,_⟩ := interfaceCandidate65_direction pass
    obtain ⟨_,_,_,c,d,gaps',_,right⟩ := interfaceCandidate65_direction swapped
    rw [gaps] at gaps'
    obtain ⟨rfl,rfl⟩ := List.cons.inj gaps' |>.imp_right (fun eq => (List.cons.inj eq).1)
    change ((count% joins65) m l a && !(count% joins65) m l b) = true at left
    change ((count% joins65) m l b && !(count% joins65) m l a) = true at right
    simp [(Bool.and_eq_true_iff.mp left).1] at right

/-- The interface list in both orientations. -/
def orientedInterfaceCandidates65 : List Key65 :=
  interfaceCandidates65 ++ interfaceCandidates65.map (fun (l,m,r) => (r,m,l))

theorem orientedInterfaceCandidates65_length : orientedInterfaceCandidates65.length = 139488 := by
  simp [orientedInterfaceCandidates65, interfaceCandidates65_length]

private theorem shares_iff (a b : List Nat) : (count% sharesRow65) a b = true ↔
    ∃ z, z ∈ a ∧ z ∈ b := by
  change a.any b.contains = true ↔ _
  simp only [List.any_eq_true, List.contains_iff_mem]

private theorem merge_eq (parts : List (List Nat)) (rows : List Nat) :
    (count% mergeContacts65) parts rows =
      (rows ++ (parts.filter ((count% sharesRow65) rows)).flatten) ::
        parts.filter (fun part => !(count% sharesRow65) rows part) := by
  change (let (hits, rest) := parts.partition ((count% sharesRow65) rows)
    (rows ++ hits.flatten) :: rest) = _
  rw [List.partition_eq_filter_filter]
  rfl

private theorem merge_contains (parts : List (List Nat)) (rows : List Nat) :
    ∃ part ∈ (count% mergeContacts65) parts rows, ∀ z ∈ rows, z ∈ part := by
  rw [merge_eq]
  exact ⟨_, List.mem_cons_self, fun z hz => List.mem_append_left _ hz⟩

private theorem merge_retains {parts : List (List Nat)} {old : List Nat}
    (h : old ∈ parts) (rows : List Nat) :
    ∃ part ∈ (count% mergeContacts65) parts rows, ∀ z ∈ old, z ∈ part := by
  rw [merge_eq]
  cases eq : (count% sharesRow65) rows old with
  | false => exact ⟨old, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨h, by simp [eq]⟩), fun _ => id⟩
  | true =>
    refine ⟨_, List.mem_cons_self, fun z hz => List.mem_append_right _ ?_⟩
    exact List.mem_flatten.mpr ⟨old, List.mem_filter.mpr ⟨h,eq⟩, hz⟩

private theorem merge_respects {R : Nat → Nat → Prop} (symm : ∀ {a b}, R a b → R b a) (trans : ∀ {a b c}, R a b → R b c → R a c)
    (parts : List (List Nat)) (rows : List Nat) (before : ∀ part ∈ parts, ∀ a ∈ part, ∀ b ∈ part, R a b)
    (added : ∀ a ∈ rows, ∀ b ∈ rows, R a b) :
    ∀ part ∈ (count% mergeContacts65) parts rows, ∀ a ∈ part, ∀ b ∈ part, R a b := by
  rw [merge_eq]
  intro part hp a ha b hb
  rcases List.mem_cons.mp hp with rfl | hp
  · have attached {v : Nat} (hv : v ∈ rows ++ (parts.filter ((count% sharesRow65) rows)).flatten) :
        ∃ w ∈ rows, R v w := by
      rcases List.mem_append.mp hv with member | member
      · exact ⟨v, member, added _ member _ member⟩
      · obtain ⟨old, hit, hv⟩ := List.mem_flatten.mp member
        obtain ⟨oldIn, shared⟩ := List.mem_filter.mp hit
        obtain ⟨w, hw, hwOld⟩ := (shares_iff _ _).mp shared
        exact ⟨w, hw, before old oldIn v hv w hwOld⟩
    obtain ⟨u, hu, au⟩ := attached ha
    obtain ⟨v, hv, bv⟩ := attached hb
    exact trans au (trans (added u hu v hv) (symm bv))
  · exact before part (List.mem_filter.mp hp).1 a ha b hb

/-- Connected contact rows are represented by the fold's merged parts. -/
def contactParts65 (links : List (List Nat × Option (List Nat))) : List (List Nat) :=
  links.foldl (fun parts link => (count% mergeContacts65) parts link.1) []

/-- Each original contact is still contained in a single merged part. -/
theorem contactParts65_contains (links : List (List Nat × Option (List Nat)))
    (link : List Nat × Option (List Nat)) (present : link ∈ links) :
    ∃ part ∈ contactParts65 links, ∀ z ∈ link.1, z ∈ part := by
  have retain (todo : List (List Nat × Option (List Nat))) (parts : List (List Nat)) :
      (link ∈ todo ∨ ∃ part ∈ parts, ∀ z ∈ link.1, z ∈ part) →
        ∃ part ∈ todo.foldl (fun parts link => (count% mergeContacts65) parts link.1) parts,
          ∀ z ∈ link.1, z ∈ part := by
    induction todo generalizing parts with
    | nil => simp
    | cons head tail ih =>
      intro h
      apply ih
      rcases h with inTodo | ⟨p,hp,cover⟩
      · rcases List.mem_cons.mp inTodo with rfl | later
        · exact .inr (merge_contains _ _)
        · exact .inl later
      · obtain ⟨part, hp', sub⟩ := merge_retains hp head.1
        exact .inr ⟨part, hp', fun z hz => sub z (cover z hz)⟩
  exact retain links [] (.inl present)

/-- Merging does not identify rows across any equivalence respecting each contact. -/
theorem contactParts65_respects (links : List (List Nat × Option (List Nat)))
    {R : Nat → Nat → Prop} (symm : ∀ {a b}, R a b → R b a) (trans : ∀ {a b c}, R a b → R b c → R a c)
    (agrees : ∀ link ∈ links, ∀ a ∈ link.1, ∀ b ∈ link.1, R a b) :
    ∀ part ∈ contactParts65 links, ∀ a ∈ part, ∀ b ∈ part, R a b := by
  suffices ∀ parts : List (List Nat), (∀ part ∈ parts, ∀ a ∈ part, ∀ b ∈ part, R a b) →
      ∀ part ∈ links.foldl (fun parts link => (count% mergeContacts65) parts link.1) parts,
        ∀ a ∈ part, ∀ b ∈ part, R a b from this [] (by simp)
  induction links with
  | nil => exact fun _ h => h
  | cons link rest ih =>
    intro parts h
    exact ih (fun entry inRest => agrees entry (List.mem_cons_of_mem _ inRest)) _
      (merge_respects (R := R) (@symm) (@trans) parts link.1 h (agrees link List.mem_cons_self))

private def DisjointParts65 (parts : List (List Nat)) : Prop :=
  ∀ p ∈ parts, ∀ q ∈ parts, ∀ z ∈ p, z ∈ q → p = q

private theorem merge_disjoint (parts : List (List Nat)) (rows : List Nat)
    (disjoint : DisjointParts65 parts) : DisjointParts65 ((count% mergeContacts65) parts rows) := by
  rw [merge_eq]
  intro p hp q hq z hzP hzQ
  have separate {part : List Nat}
      (hp : part ∈ parts.filter (fun part => !(count% sharesRow65) rows part))
      (hz : z ∈ part) (merged : z ∈ rows ++ (parts.filter ((count% sharesRow65) rows)).flatten) : False := by
    have hp' := List.mem_filter.mp hp
    have no : (count% sharesRow65) rows part = false := by simpa using hp'.2
    rcases List.mem_append.mp merged with base | joined
    · exact Bool.noConfusion (no.symm.trans ((shares_iff _ _).mpr ⟨z, base, hz⟩))
    · obtain ⟨old, oldHit, hzOld⟩ := List.mem_flatten.mp joined
      obtain ⟨oldIn, yes⟩ := List.mem_filter.mp oldHit
      rw [disjoint part hp'.1 old oldIn z hz hzOld] at no
      exact Bool.noConfusion (no.symm.trans yes)
  rcases List.mem_cons.mp hp with rfl | hp <;> rcases List.mem_cons.mp hq with rfl | hq
  · rfl
  · exact (separate hq hzQ hzP).elim
  · exact (separate hp hzP hzQ).elim
  · exact disjoint p (List.mem_filter.mp hp).1 q (List.mem_filter.mp hq).1 z hzP hzQ

/-- Distinct parts produced by the interface fold have no row in common. -/
theorem contactParts65_disjoint (links : List (List Nat × Option (List Nat))) :
    DisjointParts65 (contactParts65 links) := by
  suffices ∀ parts, DisjointParts65 parts →
      DisjointParts65 (links.foldl (fun parts link => (count% mergeContacts65) parts link.1) parts)
    from this [] (by simp [DisjointParts65])
  induction links with
  | nil => exact fun _ h => h
  | cons link rest ih => exact fun parts h => ih _ (merge_disjoint parts link.1 h)

/-- The merge fold computes the equivalence generated by the input contacts. -/
theorem contactParts65_connected_iff (links : List (List Nat × Option (List Nat))) (a b : Nat)
    (aPresent : ∃ link ∈ links, a ∈ link.1) :
    (∃ part ∈ contactParts65 links, a ∈ part ∧ b ∈ part) ↔
      ∀ R : Nat → Nat → Prop, (∀ {x y}, R x y → R y x) →
        (∀ {x y z}, R x y → R y z → R x z) →
        (∀ link ∈ links, ∀ x ∈ link.1, ∀ y ∈ link.1, R x y) → R a b := by
  constructor
  · rintro ⟨part, hp, ha, hb⟩ R symm trans covers
    exact contactParts65_respects links (@symm) (@trans) covers part hp a ha b hb
  · intro universal
    let R := fun x y => x = y ∨ ∃ part ∈ contactParts65 links, x ∈ part ∧ y ∈ part
    have symm {x y} : R x y → R y x := by
      rintro (same | ⟨p,hp,hx,hy⟩)
      · exact .inl same.symm
      · exact .inr ⟨p,hp,hy,hx⟩
    have trans {x y z} : R x y → R y z → R x z := by
      rintro (rfl | ⟨p,hp,hx,hy⟩) h
      · exact h
      · rcases h with rfl | ⟨q,hq,hy',hz⟩
        · exact .inr ⟨p,hp,hx,hy⟩
        · have same := contactParts65_disjoint links p hp q hq y hy hy'
          exact .inr ⟨p,hp,hx,same.symm ▸ hz⟩
    have covers (link) (h : link ∈ links) (x) (hx : x ∈ link.1) (y) (hy : y ∈ link.1) : R x y := by
      obtain ⟨part,hp,sub⟩ := contactParts65_contains links link h
      exact .inr ⟨part,hp,sub x hx,sub y hy⟩
    rcases universal R (@symm) (@trans) covers with rfl | found
    · obtain ⟨link,h,ha⟩ := aPresent
      obtain ⟨part,hp,sub⟩ := contactParts65_contains links link h
      exact ⟨part,hp,sub a ha,sub a ha⟩
    · exact found

private theorem nodup_flatMap_projection {α β : Type} {xs : List α}
    (h : xs.Nodup) (f : α → List β) (proj : β → α)
    (nodup : ∀ x ∈ xs, (f x).Nodup) (keys : ∀ x ∈ xs, ∀ y ∈ f x, proj y = x) :
    (xs.flatMap f).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨nodup, ?_⟩
  apply List.Pairwise.imp_of_mem (l := xs) _ h
  intro a b ha hb ne u hu v hv eq
  exact ne ((keys a ha u hu).symm.trans ((congrArg proj eq).trans (keys b hb v hv)))

local macro "peel%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.SixFivePeel 0 |>.str "TMAM") name.getId.toString)

private theorem nodup_words65 (n : Nat) : ((peel% words65) n).Nodup := by
  induction n with
  | zero => simp [show (peel% words65) 0 = [[]] from rfl]
  | succ n ih =>
    change ([Role.empty, .N, .C, .P].flatMap (fun r => ((peel% words65) n).map (r :: ·))).Nodup
    refine nodup_flatMap_projection (by decide) _ (fun w => w.headD .empty) ?_ ?_
    · intro r _
      exact List.Pairwise.map (r :: ·) (by simp) ih
    · intro r _ w hw
      obtain ⟨tail,_,rfl⟩ := List.mem_map.mp hw
      rfl

private theorem nodup_columns65 : admissibleColumns65.Nodup := (nodup_words65 5).filter _

private theorem nodup_middle65 : bidirectionalFailMiddle65.Nodup := nodup_columns65.filter _

/-- Expanding the weighted count does not introduce duplicate triples. -/
theorem interfaceCandidates65_nodup : interfaceCandidates65.Nodup := by
  unfold interfaceCandidates65
  refine nodup_flatMap_projection nodup_middle65 _ (fun key => key.2.1) ?_ ?_
  · intro m _
    split
    · simp
    · rename_i profile
      refine nodup_flatMap_projection nodup_columns65 _ Prod.fst ?_ ?_
      · intro l _
        exact List.Pairwise.map (fun r => (l,m,r)) (by simp) (nodup_columns65.filter _)
      · intro l _ key hk
        obtain ⟨r,_,rfl⟩ := List.mem_map.mp hk
        rfl
  · intro m _ key hk
    split at hk
    · simp at hk
    · obtain ⟨l,_,hk⟩ := List.mem_flatMap.mp hk
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp hk
      rfl

/-- Reflecting the normalized interface list yields no duplicates. -/
theorem orientedInterfaceCandidates65_nodup : orientedInterfaceCandidates65.Nodup := by
  apply List.nodup_append.mpr
  refine ⟨interfaceCandidates65_nodup, ?_, ?_⟩
  · apply List.Pairwise.map _ _ interfaceCandidates65_nodup
    rintro ⟨l,m,r⟩ ⟨l',m',r'⟩ ne e
    simp_all
  · rintro ⟨l,m,r⟩ left _ right rfl
    obtain ⟨⟨r',m',l'⟩,right,eq⟩ := List.mem_map.mp right
    change (l',m',r') = (l,m,r) at eq
    simp only [Prod.mk.injEq] at eq
    have pass := (mem_interfaceCandidates65 l m r).mp left
    have swapped := (mem_interfaceCandidates65 r' m' l').mp right
    obtain ⟨rfl,rfl,rfl⟩ := eq
    exact Bool.noConfusion ((interfaceCandidate65_disjoint pass).symm.trans swapped)

theorem mem_orientedInterfaceCandidates65 (l m r : List Role) :
    (l,m,r) ∈ orientedInterfaceCandidates65 ↔
      interfaceCandidate65 l m r = true ∨ interfaceCandidate65 r m l = true := by
  rw [orientedInterfaceCandidates65, List.mem_append, mem_interfaceCandidates65]
  apply or_congr_right
  constructor
  · intro hm
    obtain ⟨⟨r',m',l'⟩,hr,eq⟩ := List.mem_map.mp hm
    change (l',m',r') = (l,m,r) at eq
    simp only [Prod.mk.injEq] at eq
    obtain ⟨hl,hm,hr'⟩ := eq
    exact (mem_interfaceCandidates65 _ _ _).mp (by simpa only [hl,hm,hr'] using hr)
  · intro hm
    exact List.mem_map.mpr ⟨(r,m,l), (mem_interfaceCandidates65 _ _ _).mpr hm, rfl⟩

/-- The unweighted interface count transfers once the interface is linked to physical stability. -/
theorem bidirectionalFailLeft65_exact_card_of_interface
    (bridge : ∀ l m r, interfaceCandidate65 l m r = true ↔ BidirectionalFailLeft65 l m r) :
    ∃ keys : List Key65, keys.Nodup ∧ keys.length = 69744 ∧
      ∀ l m r, (l,m,r) ∈ keys ↔ BidirectionalFailLeft65 l m r :=
  ⟨interfaceCandidates65, interfaceCandidates65_nodup, interfaceCandidates65_length,
    fun l m r => (mem_interfaceCandidates65 l m r).trans (bridge l m r)⟩

/-- The same transfer counts both orientations, without identifying a half with its mirror. -/
theorem bidirectionalFail65_oriented_exact_card_of_interface
    (bridge : ∀ l m r, interfaceCandidate65 l m r = true ↔ BidirectionalFailLeft65 l m r) :
    ∃ keys : List Key65, keys.Nodup ∧ keys.length = 139488 ∧
      ∀ l m r, (l,m,r) ∈ keys ↔ BidirectionalFailLeft65 l m r ∨ BidirectionalFailLeft65 r m l :=
  ⟨orientedInterfaceCandidates65, orientedInterfaceCandidates65_nodup,
    orientedInterfaceCandidates65_length, fun l m r =>
    (mem_orientedInterfaceCandidates65 l m r).trans (or_congr (bridge l m r) (bridge r m l))⟩

/-- Each merged part needs a ground contact or a support owned by another part. -/
theorem checksContacts65_iff (links : List (List Nat × Option (List Nat))) :
    (count% checkInterface65) links = true ↔
      ∀ part ∈ contactParts65 links, ∃ rows owner,
        (rows, some owner) ∈ links ∧ (∃ z ∈ rows, z ∈ part) ∧ ∀ z ∈ owner, z ∉ part := by
  change (contactParts65 links).all (fun part => links.any fun link =>
    (count% sharesRow65) link.1 part && match link.2 with
    | none => false
    | some owner => !(count% sharesRow65) owner part) = true ↔ _
  simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, shares_iff]
  constructor
  · intro checks part hp
    obtain ⟨⟨rows, stop⟩, inLinks, shares, pass⟩ := checks part hp
    cases stop with
    | none => simp at pass
    | some owner =>
      refine ⟨rows,owner,inLinks,shares,?_⟩
      intro z hz inside
      have hit := (shares_iff owner part).mpr ⟨z,hz,inside⟩
      simp [hit] at pass
  · intro supports part hp
    obtain ⟨rows,owner,inLinks,shares,separate⟩ := supports part hp
    refine ⟨(rows,some owner),inLinks,shares,?_⟩
    have misses : (count% sharesRow65) owner part = false := by
      cases e : (count% sharesRow65) owner part with
      | false => rfl
      | true =>
        obtain ⟨z,hz,inside⟩ := (shares_iff owner part).mp e
        exact (separate z hz inside).elim
    simp [misses]

end TMAM
