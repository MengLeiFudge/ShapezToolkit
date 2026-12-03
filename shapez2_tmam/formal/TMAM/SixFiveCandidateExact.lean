import TMAM.SixFiveCandidateCard

namespace TMAM

local macro "count%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.SixFiveCandidateCount 0 |>.str "TMAM") name.getId.toString)
local macro "card%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.SixFiveCandidateCard 0 |>.str "TMAM") name.getId.toString)
local macro "equiv%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.SixFiveCandidateEquiv 0 |>.str "TMAM") name.getId.toString)

private abbrev Run65 := Nat × List Nat
private abbrev Link65 := List Nat × Option (List Nat)
private abbrev Tag65 := Run65 × Link65
private abbrev Rows65 := List Role × List Role × List Role

private def wordAt65 (words : Rows65) (q : Fin 6) : List Role :=
  if q = 0 then words.1 else if q = 1 then words.2.1 else if q = 2 then words.2.2 else
    [.empty,.empty,.empty,.empty,.empty]

private def raw65 (words : Rows65) : Raw 6 Role :=
  Grid.raw .empty ((count% triple65) words.1 words.2.1 words.2.2)

private def contacts65 (words : Rows65) (q : Fin 6) : List Nat :=
  ((count% materialRows65) words.2.1).filter ((count% materialRows65) (wordAt65 words q)).contains

private def tags65 (words : Rows65) (q : Fin 6) : List Tag65 :=
  (card% taggedRuns65) (contacts65 words q) (0,[]) ((count% columnRuns65) (wordAt65 words q))

private def links65 (words : Rows65) : List Link65 :=
  (card% visibleLinks65) (tags65 words 0) ++ (card% visibleLinks65) (tags65 words 1) ++
    (card% visibleLinks65) (tags65 words 2)

private def WordsOK65 (words : Rows65) : Prop :=
  words.1 ∈ admissibleColumns65 ∧ words.2.1 ∈ admissibleColumns65 ∧ words.2.2 ∈ admissibleColumns65

private theorem wordAt65_ok {words : Rows65} (ok : WordsOK65 words) (q : Fin 6) :
    wordAt65 words q ∈ admissibleColumns65 := by
  unfold wordAt65
  split
  · exact ok.1
  split
  · exact ok.2.1
  split
  · exact ok.2.2
  exact (mem_admissibleColumns65 _).mpr (by decide)

private theorem raw65_apply {words : Rows65} (ok : WordsOK65 words) (q : Fin 6) (z : Nat) :
    raw65 words ⟨z,q⟩ = (count% cell65) (wordAt65 words q) z := by
  apply (card% extend_read65) (wordAt65_ok ok q)
  intro w fit
  change dite (w < 5) (fun _ => _) (fun _ => Role.empty) = _
  rw [dite_eq_left fit]
  unfold wordAt65
  split <;> rename_i h0
  · subst q; rfl
  split <;> rename_i h1
  · subst q; rfl
  split <;> rename_i h2
  · subst q; rfl
  change (if q = 0 then _ else if q = 1 then _ else if q = 2 then _ else Role.empty) = _
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]
  have emptyWord : ∀ i : Fin 5, (count% cell65) [.empty,.empty,.empty,.empty,.empty] i.val = .empty := by decide
  exact (emptyWord ⟨w,fit⟩).symm

private theorem tag_row {words : Rows65} {q : Fin 6} {tag : Tag65}
    (h : tag ∈ tags65 words q) : tag.1 ∈ (count% columnRuns65) (wordAt65 words q) :=
  (card% tagged_column_hits) h

private theorem tag_exposed {words : Rows65} {q : Fin 6} {tag : Tag65}
    (h : tag ∈ tags65 words q) : tag.2.1 = tag.1.2.filter (contacts65 words q).contains :=
  (card% taggedRuns_exposed) _ _ _ h

private theorem tag_cover (words : Rows65) (q : Fin 6) {run : Run65}
    (h : run ∈ (count% columnRuns65) (wordAt65 words q)) :
    ∃ link, (run,link) ∈ tags65 words q := by
  rw [← (card% taggedRuns_projects) (contacts65 words q) (0,[]) ((count% columnRuns65) (wordAt65 words q))] at h
  obtain ⟨⟨r,link⟩, mem,eq⟩ := List.mem_map.mp h
  exact ⟨link, eq ▸ mem⟩

private theorem tags_cover65 {words : Rows65} (ok : WordsOK65 words) {p : Site 6}
    (live : p ∈ occupied (raw65 words) 5) : ∃ tag ∈ tags65 words p.q, p.z ∈ tag.1.2 := by
  obtain ⟨z,q⟩ := p
  have mat := ((occupied_iff _ _ _).mp live).2
  rw [raw65_apply ok] at mat
  obtain ⟨run,h,atRow⟩ := (columnRuns65_cover (wordAt65 words q) z).mpr mat
  obtain ⟨link,linkMem⟩ := tag_cover words q h
  exact ⟨(run,link),linkMem,atRow⟩

private theorem tag_live65 {words : Rows65} (ok : WordsOK65 words) {p : Site 6} {tag : Tag65}
    (h : tag ∈ tags65 words p.q) (atRow : p.z ∈ tag.1.2) : p ∈ occupied (raw65 words) 5 := by
  obtain ⟨z,q⟩ := p
  exact (card% runRow_live65) (wordAt65_ok ok q) (raw65_apply ok q) (tag_row h) atRow

private theorem liveCols65 {words : Rows65} (ok : WordsOK65 words) {p : Site 6}
    (live : p ∈ occupied (raw65 words) 5) : p.q = 0 ∨ p.q = 1 ∨ p.q = 2 := by
  rcases (count% columns65) p.q with h | h | h | outside
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  have avoid : ∀ q : Fin 6, 3 ≤ q.val → q ≠ 0 ∧ q ≠ 1 ∧ q ≠ 2 := by decide
  obtain ⟨a,b,c⟩ := avoid p.q outside
  obtain ⟨z,q⟩ := p
  have eq : ∀ i : Fin 5, (count% cell65) [.empty,.empty,.empty,.empty,.empty] i.val = .empty := by decide
  obtain ⟨fit,mat⟩ := (occupied_iff _ _ _).mp live
  exact (mat ((raw65_apply ok q z).trans (by simpa [wordAt65,a,b,c] using eq ⟨z,fit⟩))).elim

private theorem tag_link65 {words : Rows65} {q : Fin 6} {tag : Tag65}
    (h : tag ∈ tags65 words q) (front : q = 0 ∨ q = 1 ∨ q = 2) (nonempty : tag.2.1 ≠ []) :
    tag.2 ∈ links65 words := by
  have visible : tag.2 ∈ (card% visibleLinks65) (tags65 words q) :=
    List.mem_map.mpr ⟨tag, List.mem_filter.mpr ⟨h,by simpa using nonempty⟩, rfl⟩
  rcases front with rfl | rfl | rfl <;> simp [links65,visible]

private def PartHas65 (words : Rows65) (part : List Nat) (p : Site 6) : Prop :=
  ∃ tag ∈ tags65 words p.q, p.z ∈ tag.1.2 ∧ ∃ z ∈ tag.2.1, z ∈ part

private theorem part_has_rows65 {words : Rows65} (ok : WordsOK65 words)
    {part : List Nat} (hp : part ∈ contactParts65 (links65 words)) {p : Site 6} {tag : Tag65}
    (h : tag ∈ tags65 words p.q) (pRow : p.z ∈ tag.1.2) (touch : ∃ z ∈ tag.2.1, z ∈ part) :
    ∀ z ∈ tag.2.1, z ∈ part := by
  obtain ⟨z,hz,inPart⟩ := touch
  have ne : tag.2.1 ≠ [] := by intro eq; rw [eq] at hz; exact List.not_mem_nil hz
  have inLinks := tag_link65 h (liveCols65 ok (tag_live65 ok h pRow)) ne
  obtain ⟨part',hp',cover⟩ := contactParts65_contains _ _ inLinks
  have same := contactParts65_disjoint _ part hp part' hp' z inPart (cover z hz)
  exact same ▸ cover

private theorem no_mid_gap65 {words : Rows65} {q : Fin 6} {z : Nat}
    (fit : z < 5) (mid : (count% material65) ((count% cell65) words.2.1 z) = true)
    (side : (count% material65) ((count% cell65) (wordAt65 words q) z) = true) :
    z ∈ contacts65 words q :=
  List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr fit,mid⟩,
    List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr fit,side⟩)⟩

private theorem tag_middle65 {words : Rows65} (ok : WordsOK65 words) {p : Site 6} {tag : Tag65}
    (h : tag ∈ tags65 words p.q) (row : p.z ∈ tag.1.2) {z : Nat} (exposed : z ∈ tag.2.1) :
    ConnectedIn (occupied (raw65 words) 5) (connected (raw65 words)) p ⟨z,1⟩ := by
  rw [tag_exposed h] at exposed
  obtain ⟨zr,hc⟩ := List.mem_filter.mp exposed
  obtain ⟨mid,side⟩ := List.mem_filter.mp (List.contains_iff_mem.mp hc)
  obtain ⟨u,q⟩ := p
  have vert := columnRuns65_connectedIn (wordAt65_ok ok q) (raw65 words) q (raw65_apply ok q)
    (tag_row h) row zr
  have live := tag_live65 (p := ⟨z,q⟩) ok h zr
  have adjacent : ∀ q : Fin 6, q = 0 ∨ q = 1 ∨ q = 2 → q = 1 ∨ ringAdjacent 1 q = true := by decide
  rcases adjacent q (liveCols65 ok live) with rfl | adj
  · exact vert
  · have hop : ConnectedIn (occupied (raw65 words) 5) (connected (raw65 words)) ⟨z,1⟩ ⟨z,q⟩ :=
      (card% middle_hop65) adj ((occupied_iff _ _ _).mp live).1
        (by rw [raw65_apply ok]; exact (List.mem_filter.mp mid).2)
        (by rw [raw65_apply ok]; exact (List.mem_filter.mp (List.contains_iff_mem.mp side)).2)
    exact connectedIn_trans vert (connectedIn_symm (fun a b h => connected_symmetric _ a b ▸ h) hop)

private theorem link_tag65 {words : Rows65} {link : Link65} (h : link ∈ links65 words) :
    ∃ (q : Fin 6) (run : Run65), (run,link) ∈ tags65 words q ∧ link.1 ≠ [] := by
  have go (q : Fin 6) (hit : link ∈ (card% visibleLinks65) (tags65 words q)) :
      ∃ (q : Fin 6) (run : Run65), (run,link) ∈ tags65 words q ∧ link.1 ≠ [] := by
    obtain ⟨⟨run,entry⟩,mem,eq⟩ := List.mem_map.mp hit
    change entry = link at eq
    subst entry
    obtain ⟨tagged,ne⟩ := List.mem_filter.mp mem
    exact ⟨q,run,tagged,by simpa using ne⟩
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · exact go 0 h
    · exact go 1 h
  · exact go 2 h

private theorem part_paths65 {words : Rows65} (ok : WordsOK65 words)
    {part : List Nat} (hp : part ∈ contactParts65 (links65 words)) {u v : Nat} (hu : u ∈ part) (hv : v ∈ part) :
    ConnectedIn (occupied (raw65 words) 5) (connected (raw65 words)) ⟨u,1⟩ ⟨v,1⟩ := by
  refine contactParts65_connectedIn (fun link mem a ha b hb => ?_) part hp u hu v hv
  obtain ⟨q,run,tagged,_⟩ := link_tag65 mem
  have ar : a ∈ run.2 := (List.mem_filter.mp (tag_exposed tagged ▸ ha)).1
  have left := tag_middle65 (p := ⟨a,q⟩) ok tagged ar ha
  have right := tag_middle65 (p := ⟨a,q⟩) ok tagged ar hb
  exact connectedIn_trans (connectedIn_symm (fun p r h => connected_symmetric _ p r ▸ h) left) right

private theorem parts_step65 {words : Rows65} (ok : WordsOK65 words)
    {part : List Nat} (hp : part ∈ contactParts65 (links65 words)) {p s : Site 6}
    (pLive : p ∈ occupied (raw65 words) 5) (sLive : s ∈ occupied (raw65 words) 5)
    (edge : connected (raw65 words) p s = true) (inside : PartHas65 words part s) : PartHas65 words part p := by
  obtain ⟨tag,ht,hs,touch⟩ := inside
  obtain ⟨u,q⟩ := p
  obtain ⟨v,r⟩ := s
  have edge' := edge
  simp only [connected, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,bne_iff_ne] at edge'
  rcases edge' with ⟨⟨⟨cu,cv⟩,same⟩,rows⟩ | ⟨⟨⟨⟨⟨pu,sv⟩,np⟩,ns⟩,same⟩,adj⟩
  · change q = r at same
    subst r
    change u+1 = v ∨ v+1 = u at rows
    change raw65 words ⟨u,q⟩ = .C at cu
    change raw65 words ⟨v,q⟩ = .C at cv
    rw [raw65_apply ok] at cu cv
    have vu := ((occupied_iff _ _ _).mp pLive).1
    have vv := ((occupied_iff _ _ _).mp sLive).1
    change u < 5 at vu
    change v < 5 at vv
    have both : ∃ run ∈ (count% columnRuns65) (wordAt65 words q), u ∈ run.2 ∧ v ∈ run.2 := by
      rcases rows with eq | eq
      · subst v
        exact columnRuns65_crystal_bond (wordAt65_ok ok q) (by omega) cu cv
      · subst u
        obtain ⟨run,hr,l,h⟩ := columnRuns65_crystal_bond (wordAt65_ok ok q) (by omega) cv cu
        exact ⟨run,hr,h,l⟩
    obtain ⟨run,hr,hu,hv⟩ := both
    have same := columnRuns65_unique hr (tag_row ht) hv hs
    exact ⟨tag,ht,same ▸ hu,touch⟩
  · change u = v at same
    subst v
    have middle : ∀ q r : Fin 6, (q = 0 ∨ q = 1 ∨ q = 2) → (r = 0 ∨ r = 1 ∨ r = 2) →
        ringAdjacent q r = true → q = (1 : Fin 6) ∨ r = (1 : Fin 6) := by decide
    have matP := ((count% material65_iff) _).mpr ⟨pu,np⟩
    have matS := ((count% material65_iff) _).mpr ⟨sv,ns⟩
    change (count% material65) (raw65 words ⟨u,q⟩) = true at matP
    change (count% material65) (raw65 words ⟨u,r⟩) = true at matS
    rw [raw65_apply ok] at matP matS
    have matM : (count% material65) ((count% cell65) words.2.1 u) = true := by
      rcases middle q r (liveCols65 ok pLive) (liveCols65 ok sLive) adj with rfl | rfl
      · simpa [wordAt65] using matP
      · simpa [wordAt65] using matS
    have fit := ((occupied_iff _ _ _).mp pLive).1
    have sr : u ∈ tag.2.1 := (tag_exposed ht).symm ▸ List.mem_filter.mpr
      ⟨hs,List.contains_iff_mem.mpr (no_mid_gap65 fit matM matS)⟩
    obtain ⟨tag',ht',hr⟩ := tags_cover65 ok pLive
    have pr : u ∈ tag'.2.1 := (tag_exposed ht').symm ▸ List.mem_filter.mpr
      ⟨hr,List.contains_iff_mem.mpr (no_mid_gap65 fit matM matP)⟩
    exact ⟨tag',ht',hr,u,pr,part_has_rows65 ok hp ht hs touch u sr⟩

/-- Following an adhesion path cannot leave its compressed contact part. -/
theorem partHas65_of_connectedIn {words : Rows65} (ok : WordsOK65 words) {part : List Nat}
    (hp : part ∈ contactParts65 (links65 words)) {s p : Site 6}
    (inside : PartHas65 words part s)
    (path : ConnectedIn (occupied (raw65 words) 5) (connected (raw65 words)) p s) : PartHas65 words part p := by
  induction path with
  | @seed p _ same => exact (of_decide_eq_true same : p = s).symm ▸ inside
  | @step p t live edge path ih =>
    have other : t ∈ occupied (raw65 words) 5 := by cases path <;> assumption
    exact parts_step65 ok hp live other edge ih

private theorem partHas_tag_iff {words : Rows65} {part : List Nat} {p : Site 6} {tag : Tag65}
    (ht : tag ∈ tags65 words p.q) (row : p.z ∈ tag.1.2) :
    PartHas65 words part p ↔ ∃ z ∈ tag.2.1, z ∈ part := by
  constructor
  · rintro ⟨other,ho,ro,touch⟩
    have same := columnRuns65_unique (tag_row ho) (tag_row ht) ro row
    rw [tag_exposed ho, same, ← tag_exposed ht] at touch
    exact touch
  · exact fun touch => ⟨tag,ht,row,touch⟩

private theorem partHas_path65 {words : Rows65} (ok : WordsOK65 words) {part : List Nat}
    (hp : part ∈ contactParts65 (links65 words)) {s p : Site 6}
    (hs : PartHas65 words part s) (ht : PartHas65 words part p) :
    ConnectedIn (occupied (raw65 words) 5) (connected (raw65 words)) p s := by
  obtain ⟨st,hm,sRow,a,ha,ap⟩ := hs
  obtain ⟨pt,hn,pRow,b,hb,bp⟩ := ht
  have toA := tag_middle65 ok hm sRow ha
  exact connectedIn_trans (tag_middle65 ok hn pRow hb) (connectedIn_trans (part_paths65 ok hp bp ap)
    (connectedIn_symm (fun u v h => connected_symmetric _ u v ▸ h) toA))

/-- A represented physical group consists exactly of the sites of its contact part. -/
theorem partHas65_iff_adhesionGroup {words : Rows65} (ok : WordsOK65 words) {part : List Nat}
    (hp : part ∈ contactParts65 (links65 words)) {g : Group 6}
    (hg : g ∈ adhesionGroups (raw65 words) 5) {s : Site 6} (hs : s ∈ g)
    (inside : PartHas65 words part s) (p : Site 6) : p ∈ g ↔ PartHas65 words part p :=
  ⟨fun h => partHas65_of_connectedIn ok hp inside (adhesionGroups_connectedIn _ _ hg h hs),
    fun h => adhesionGroups_closed _ _ hg hs (partHas_path65 ok hp inside h)⟩

private theorem tag_bounds65 {words : Rows65} (ok : WordsOK65 words) {q : Fin 6} {tag : Tag65}
    (h : tag ∈ tags65 words q) : tag.1.1 ∈ tag.1.2 ∧
      ∀ z, z ∈ tag.1.2 ↔ tag.1.1 ≤ z ∧ z < tag.1.1+tag.1.2.length := by
  obtain ⟨ne,range,_⟩ := columnRuns65_interval (wordAt65_ok ok q) (tag_row h)
  have pos := List.length_pos_iff.mpr ne
  refine ⟨range ▸ List.mem_range'_1.mpr ⟨Nat.le_refl _, by omega⟩, fun z => ?_⟩
  exact (Iff.of_eq (congrArg (fun rows => z ∈ rows) range)).trans List.mem_range'_1

private theorem group_run65 {words : Rows65} (ok : WordsOK65 words) {g : Group 6}
    (hg : g ∈ adhesionGroups (raw65 words) 5) {q : Fin 6} {tag : Tag65}
    (ht : tag ∈ tags65 words q) {a b : Nat} (ha : (⟨a,q⟩ : Site 6) ∈ g)
    (ar : a ∈ tag.1.2) (br : b ∈ tag.1.2) : (⟨b,q⟩ : Site 6) ∈ g :=
  adhesionGroups_closed _ _ hg ha (columnRuns65_connectedIn (wordAt65_ok ok q) _ q
    (raw65_apply ok q) (tag_row ht) br ar)

private def RunSupports65 (words : Rows65) (g : Group 6) (q : Fin 6) (tag : Tag65) : Prop :=
  tag.1.1 = 0 ∨ (⟨tag.1.1-1,q⟩ : Site 6) ∈ occupied (raw65 words) 5 ∧
    (⟨tag.1.1-1,q⟩ : Site 6) ∉ g

/-- Ground and cross-group support edges are exactly the external supports of run bottoms. -/
theorem group_support_iff_tag65 {words : Rows65} (ok : WordsOK65 words) {g : Group 6}
    (hg : g ∈ adhesionGroups (raw65 words) 5) :
    (touchesGround g = true ∨ ∃ h ∈ adhesionGroups (raw65 words) 5, g ≠ h ∧ supports g h = true) ↔
      ∃ (q : Fin 6) (tag : Tag65), tag ∈ tags65 words q ∧ (⟨tag.1.1,q⟩ : Site 6) ∈ g ∧
        RunSupports65 words g q tag := by
  constructor
  · rintro (ground | ⟨h,hh,diff,supported⟩)
    · obtain ⟨⟨z,q⟩,member,atGround⟩ := List.any_eq_true.mp ground
      have zero : z = 0 := beq_iff_eq.mp atGround
      obtain ⟨tag,ht,hz⟩ := tags_cover65 ok (adhesionGroups_occupied _ _ hg member)
      have le := ((tag_bounds65 ok ht).2 z |>.mp hz).1
      have bot : tag.1.1 = 0 := by omega
      exact ⟨q,tag,ht,group_run65 ok hg ht member hz (tag_bounds65 ok ht).1,.inl bot⟩
    · obtain ⟨⟨a,q⟩,ha,below⟩ := List.any_eq_true.mp supported
      obtain ⟨⟨b,r⟩,hb,bond⟩ := List.any_eq_true.mp below
      obtain ⟨col,z⟩ := Bool.and_eq_true_iff.mp bond
      have same : q = r := beq_iff_eq.mp col
      have level : a = b+1 := beq_iff_eq.mp z
      subst r a
      have outside (mem : (⟨b,q⟩ : Site 6) ∈ g) : False :=
        diff (adhesionGroups_eq_of_shared _ _ hg hh mem hb)
      obtain ⟨tag,ht,ha'⟩ := tags_cover65 ok (adhesionGroups_occupied _ _ hg ha)
      obtain ⟨bottom,bounds⟩ := tag_bounds65 ok ht
      obtain ⟨lo,hi⟩ := (bounds (b+1)).mp ha'
      have atBottom : tag.1.1 = b+1 := by
        apply Classical.byContradiction
        intro ne
        exact outside (group_run65 ok hg ht ha ha' ((bounds b).mpr ⟨by omega,by omega⟩))
      refine ⟨q,tag,ht,group_run65 ok hg ht ha ha' bottom,.inr ⟨?_,?_⟩⟩
      · simpa [atBottom] using adhesionGroups_occupied _ _ hh hb
      · simpa [atBottom] using outside
  · rintro ⟨q,tag,ht,bottom,zero | ⟨live,outside⟩⟩
    · exact .inl (List.any_eq_true.mpr ⟨_,bottom,beq_iff_eq.mpr zero⟩)
    · obtain ⟨h,hh,below⟩ := adhesionGroups_cover _ _ live
      have pos : 0 < tag.1.1 := by
        apply Classical.byContradiction
        intro no
        have eq : tag.1.1-1 = tag.1.1 := by omega
        exact outside (eq.symm ▸ bottom)
      exact .inr ⟨h,hh,fun eq => outside (eq.symm ▸ below),
        List.any_eq_true.mpr ⟨_,bottom,List.any_eq_true.mpr ⟨_,below,by simp; omega⟩⟩⟩

private theorem hiddenGroup65 {words : Rows65} (ok : WordsOK65 words) {q : Fin 6} {tag : Tag65}
    (ht : tag ∈ tags65 words q) (hidden : tag.2.1 = []) :
    ∃ g ∈ adhesionGroups (raw65 words) 5, ∀ p : Site 6, p ∈ g ↔ p.q = q ∧ p.z ∈ tag.1.2 := by
  apply columnRuns65_isolated_group (wordAt65_ok ok q) _ q (raw65_apply ok q) (tag_row ht)
  intro z hz p live ne
  cases edge : connected (raw65 words) p ⟨z,q⟩ with
  | false => rfl
  | true =>
    have present := tag_live65 (p := ⟨z,q⟩) ok ht hz
    have e := edge
    simp only [connected,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at e
    rcases e with ⟨⟨_,same⟩,_⟩ | ⟨⟨⟨⟨⟨pl,ql⟩,pp⟩,qp⟩,row⟩,adj⟩
    · exact (ne same).elim
    · rcases p with ⟨u,r⟩
      change u = z at row
      subst u
      have middle : ∀ a b : Fin 6, (a = 0 ∨ a = 1 ∨ a = 2) → (b = 0 ∨ b = 1 ∨ b = 2) →
          ringAdjacent a b = true → a = (1 : Fin 6) ∨ b = (1 : Fin 6) := by decide
      have matP := ((count% material65_iff) _).mpr ⟨pl,pp⟩
      have matQ := ((count% material65_iff) _).mpr ⟨ql,qp⟩
      change (count% material65) (raw65 words ⟨z,r⟩) = true at matP
      change (count% material65) (raw65 words ⟨z,q⟩) = true at matQ
      rw [raw65_apply ok] at matP matQ
      have matM : (count% material65) ((count% cell65) words.2.1 z) = true := by
        rcases middle r q (liveCols65 ok live) (liveCols65 ok present) adj with rfl | rfl
        · simpa [wordAt65] using matP
        · simpa [wordAt65] using matQ
      have contact := no_mid_gap65 ((occupied_iff _ _ _).mp live).1 matM matQ
      have exposure : z ∈ tag.2.1 := (tag_exposed ht).symm ▸ List.mem_filter.mpr
        ⟨hz,List.contains_iff_mem.mpr contact⟩
      exact (List.not_mem_nil (hidden ▸ exposure)).elim

private theorem tag_stop65 {words : Rows65} (ok : WordsOK65 words) {q : Fin 6} {tag : Tag65}
    (ht : tag ∈ tags65 words q) (owner : List Nat) : tag.2.2 = some owner ↔
    (tag.1.1 = 0 ∧ owner = []) ∨ (0 < tag.1.1 ∧ ∃ prev ∈ tags65 words q,
      tag.1.1-1 ∈ prev.1.2 ∧ owner = prev.2.1) := by
  rw [taggedColumn65_stop_iff (wordAt65_ok ok q) ht]
  apply or_congr_right
  constructor
  · rintro ⟨pos,run,h,hr,rfl⟩
    obtain ⟨link,hl⟩ := tag_cover words q h
    exact ⟨pos,(run,link),hl,hr,(tag_exposed hl).symm⟩
  · rintro ⟨pos,prev,h,hr,rfl⟩
    exact ⟨pos,prev.1,tag_row h,hr,tag_exposed h⟩

private abbrev Groups65 (words : Rows65) := adhesionGroups (raw65 words) 5
private def HasSupport65 (words : Rows65) (g : Group 6) : Prop :=
  touchesGround g = true ∨ ∃ h ∈ Groups65 words, g ≠ h ∧ supports g h = true

private theorem hidden_stop_iff65 {words : Rows65} (ok : WordsOK65 words) {q : Fin 6} {tag : Tag65}
    (ht : tag ∈ tags65 words q) {g : Group 6} (hg : g ∈ Groups65 words)
    (exactG : ∀ p : Site 6, p ∈ g ↔ p.q = q ∧ p.z ∈ tag.1.2) :
    HasSupport65 words g ↔ tag.2.2 ≠ none := by
  have bottom := (tag_bounds65 ok ht).1
  have botMem : (⟨tag.1.1,q⟩ : Site 6) ∈ g := (exactG _).mpr ⟨rfl,bottom⟩
  constructor
  · intro supported
    obtain ⟨side,other,ho,hBot,stop⟩ := (group_support_iff_tag65 ok hg).mp supported
    obtain ⟨sideEq,row⟩ := (exactG _).mp hBot
    change side = q at sideEq
    subst side
    have sameRun := columnRuns65_unique (tag_row ho) (tag_row ht) (tag_bounds65 ok ho).1 row
    rcases stop with ground | ⟨live,outside⟩
    · have eq := congrArg Prod.fst sameRun
      intro absent
      rw [(tag_stop65 ok ht []).mpr (.inl ⟨eq.symm.trans ground,rfl⟩)] at absent
      cases absent
    · have sameBot := congrArg Prod.fst sameRun
      rw [sameBot] at live outside
      have pos : 0 < tag.1.1 := by
        apply Classical.byContradiction
        intro no
        have eq : tag.1.1-1 = tag.1.1 := by omega
        exact outside (eq.symm ▸ botMem)
      obtain ⟨prev,hp,hr⟩ := tags_cover65 ok live
      intro absent
      rw [(tag_stop65 ok ht _).mpr (.inr ⟨pos,prev,hp,hr,rfl⟩)] at absent
      cases absent
  · intro nonempty
    cases h : tag.2.2 with
    | none => exact (nonempty h).elim
    | some owner =>
      apply (group_support_iff_tag65 ok hg).mpr
      refine ⟨q,tag,ht,botMem,?_⟩
      rcases (tag_stop65 ok ht owner).mp h with ⟨zero,_⟩ | ⟨pos,prev,hp,hr,_⟩
      · exact .inl zero
      · refine .inr ⟨tag_live65 (p := ⟨tag.1.1-1,q⟩) ok hp hr,?_⟩
        intro mem
        have le := ((tag_bounds65 ok ht).2 _ |>.mp ((exactG _).mp mem).2).1
        change tag.1.1 ≤ tag.1.1 - 1 at le
        omega

private theorem parts_seed65 {words : Rows65} {part : List Nat}
    (hp : part ∈ contactParts65 (links65 words)) : ∃ p, PartHas65 words part p := by
  let Good := fun part => ∃ p, PartHas65 words part p
  have go (todo : List Link65) (all : ∀ l ∈ todo, l ∈ links65 words) (parts : List (List Nat))
      (good : ∀ p ∈ parts, Good p) :
      ∀ p ∈ todo.foldl (fun ps l => (count% mergeContacts65) ps l.1) parts, Good p := by
    induction todo generalizing parts with
    | nil => exact good
    | cons l todo ih =>
      apply ih (fun s h => all s (List.mem_cons_of_mem _ h))
      intro p h
      change p ∈ (count% mergeContacts65) parts l.1 at h
      rw [(equiv% merge_eq)] at h
      rcases List.mem_cons.mp h with rfl | rest
      · obtain ⟨q,run,tagged,ne⟩ := link_tag65 (all l List.mem_cons_self)
        obtain ⟨z,hz⟩ : ∃ z, z ∈ l.1 := by
          cases hl : l.1 with
          | nil => exact (ne hl).elim
          | cons z rest => exact ⟨z,List.mem_cons_self⟩
        have zrun := (List.mem_filter.mp (tag_exposed tagged ▸ hz)).1
        exact ⟨⟨z,q⟩,(run,l),tagged,zrun,z,hz,List.mem_append_left _ hz⟩
      · exact good p (List.mem_filter.mp rest).1
  exact go (links65 words) (fun _ => id) [] (by simp) part hp

private def PartSupports65 (words : Rows65) (part : List Nat) : Prop :=
  ∃ rows owner, (rows,some owner) ∈ links65 words ∧
    (∃ z ∈ rows, z ∈ part) ∧ ∀ z ∈ owner, z ∉ part

/-- The visible support check agrees with physical group support. -/
theorem part_support_iff_group65 {words : Rows65} (ok : WordsOK65 words) {part : List Nat}
    {g : Group 6} (hg : g ∈ Groups65 words)
    (same : ∀ p, p ∈ g ↔ PartHas65 words part p) :
    PartSupports65 words part ↔ HasSupport65 words g := by
  constructor
  · rintro ⟨rows,owner,hl,touch,disjoint⟩
    obtain ⟨q,run,ht,_⟩ := link_tag65 hl
    let tag : Tag65 := (run,rows,some owner)
    have bot := (tag_bounds65 ok ht).1
    have inG : (⟨run.1,q⟩ : Site 6) ∈ g :=
      (same _).mpr ⟨tag,ht,bot,touch⟩
    apply (group_support_iff_tag65 ok hg).mpr
    refine ⟨q,tag,ht,inG,?_⟩
    rcases (tag_stop65 ok ht owner).mp rfl with ⟨zero,_⟩ | ⟨_,prev,hp,below,eq⟩
    · exact .inl zero
    · refine .inr ⟨tag_live65 (p := ⟨run.1-1,q⟩) ok hp below,?_⟩
      intro member
      obtain ⟨z,hz,inPart⟩ := (partHas_tag_iff (part := part) (p := ⟨run.1-1,q⟩) hp below).mp
        ((same ⟨run.1-1,q⟩).mp member)
      exact disjoint z (eq.symm ▸ hz) inPart
  · intro supported
    obtain ⟨q,tag,ht,inG,stop⟩ := (group_support_iff_tag65 ok hg).mp supported
    have bottom := (tag_bounds65 ok ht).1
    have touch := (partHas_tag_iff (part := part) (p := ⟨tag.1.1,q⟩) ht bottom).mp
      ((same ⟨tag.1.1,q⟩).mp inG)
    have ne : tag.2.1 ≠ [] := by
      obtain ⟨z,hz,_⟩ := touch
      intro empty
      exact List.not_mem_nil (empty ▸ hz)
    have inLinks := tag_link65 ht (liveCols65 ok (tag_live65 (p := ⟨tag.1.1,q⟩) ok ht bottom)) ne
    rcases stop with zero | ⟨live,outside⟩
    · have eq := (tag_stop65 ok ht []).mpr (.inl ⟨zero,rfl⟩)
      have linkEq : tag.2 = (tag.2.1,some []) := Prod.ext rfl eq
      exact ⟨tag.2.1,[],linkEq ▸ inLinks,touch,by simp⟩
    · have pos : 0 < tag.1.1 := by
        apply Classical.byContradiction
        intro no
        have eq : tag.1.1-1 = tag.1.1 := by omega
        exact outside (eq.symm ▸ inG)
      obtain ⟨prev,hp,hr⟩ := tags_cover65 ok live
      have eq := (tag_stop65 ok ht _).mpr (.inr ⟨pos,prev,hp,hr,rfl⟩)
      have linkEq : tag.2 = (tag.2.1,some prev.2.1) := Prod.ext rfl eq
      refine ⟨tag.2.1,prev.2.1,linkEq ▸ inLinks,touch,?_⟩
      intro z hz inPart
      exact outside ((same _).mpr ⟨prev,hp,hr,z,hz,inPart⟩)

private def HiddenOK65 (words : Rows65) : Prop :=
  ∀ q, (card% hiddenRunsSupported65) (tags65 words q)

/-- A half is stable exactly when hidden runs and visible contact parts all have support. -/
theorem triple65_stable_iff_links {words : Rows65} (ok : WordsOK65 words) :
    Stable ((count% triple65) words.1 words.2.1 words.2.2) ↔
      HiddenOK65 words ∧ (count% checkInterface65) (links65 words) = true := by
  refine (stable65_iff_group_support _).trans ?_
  rw [checksContacts65_iff]
  change (∀ g ∈ Groups65 words, HasSupport65 words g) ↔
    HiddenOK65 words ∧ ∀ part ∈ contactParts65 (links65 words), PartSupports65 words part
  constructor
  · intro supported
    constructor
    · intro q tag ht hidden
      obtain ⟨g,hg,exactG⟩ := hiddenGroup65 ok ht hidden
      exact (hidden_stop_iff65 ok ht hg exactG).mp (supported g hg)
    · intro part hp
      obtain ⟨p,inside⟩ := parts_seed65 hp
      have ⟨tag,ht,hr,_⟩ := inside
      obtain ⟨g,hg,hp'⟩ := adhesionGroups_cover _ _ (tag_live65 ok ht hr)
      exact (part_support_iff_group65 ok hg (partHas65_iff_adhesionGroup ok hp hg hp' inside)).mpr
        (supported g hg)
  · rintro ⟨hidden,visible⟩ g hg
    obtain ⟨p,live,eq⟩ := components_seed (occupied (raw65 words) 5) (connected (raw65 words)) hg
    have inG := eq.symm ▸ component_contains_seed _ _ live
    obtain ⟨tag,ht,hr⟩ := tags_cover65 ok live
    by_cases blank : tag.2.1 = []
    · obtain ⟨h,hh,exactH⟩ := hiddenGroup65 ok ht blank
      have same := adhesionGroups_eq_of_shared _ _ hg hh inG ((exactH p).mpr ⟨rfl,hr⟩)
      exact same.symm ▸ (hidden_stop_iff65 ok ht hh exactH).mpr (hidden p.q tag ht blank)
    · have link := tag_link65 ht (liveCols65 ok live) blank
      obtain ⟨part,hpart,cover⟩ := contactParts65_contains _ _ link
      obtain ⟨z,hz⟩ : ∃ z, z ∈ tag.2.1 := by
        cases e : tag.2.1 with
        | nil => exact (blank e).elim
        | cons z rest => exact ⟨z,List.mem_cons_self⟩
      have inside : PartHas65 words part p := ⟨tag,ht,hr,z,hz,cover z hz⟩
      exact (part_support_iff_group65 ok hg (partHas65_iff_adhesionGroup ok hpart hg inG inside)).mp (visible part hpart)

private def summary65 (words : Rows65) (q : Fin 6) : Option (List Link65) :=
  (count% summarize65) (contacts65 words q) ((count% columnRuns65) (wordAt65 words q))

private theorem summary65_iff (words : Rows65) (q : Fin 6) (out : List Link65) :
    summary65 words q = some out ↔ (card% hiddenRunsSupported65) (tags65 words q) ∧
      out = (card% visibleLinks65) (tags65 words q) :=
  summarize65_some_iff _ _ _

private theorem hiddenOK65_of_columns {words : Rows65} (ok : WordsOK65 words)
    (h0 : (card% hiddenRunsSupported65) (tags65 words 0))
    (h1 : (card% hiddenRunsSupported65) (tags65 words 1))
    (h2 : (card% hiddenRunsSupported65) (tags65 words 2)) : HiddenOK65 words := by
  intro q tag ht hidden
  have live := tag_live65 (p := ⟨tag.1.1,q⟩) ok ht (tag_bounds65 ok ht).1
  rcases liveCols65 ok live with h | h | h
  · change q = 0 at h; subst q; exact h0 tag ht hidden
  · change q = 1 at h; subst q; exact h1 tag ht hidden
  · change q = 2 at h; subst q; exact h2 tag ht hidden

private theorem contacts_mid65 (words : Rows65) : contacts65 words 1 = (count% materialRows65) words.2.1 := by
  unfold contacts65
  have read : wordAt65 words 1 = words.2.1 := rfl
  rw [read]
  exact List.filter_eq_self.mpr (fun z hz => List.contains_iff_mem.mpr hz)

private def interfaceSummaries65 (words : Rows65) : Bool :=
  match summary65 words 0, summary65 words 1, summary65 words 2 with
  | some left, some mid, some right => (count% checkInterface65) (left ++ mid ++ right)
  | _, _, _ => false

private theorem interfaceSummaries65_iff {words : Rows65} (ok : WordsOK65 words) :
    interfaceSummaries65 words = true ↔
      HiddenOK65 words ∧ (count% checkInterface65) (links65 words) = true := by
  constructor
  · intro pass
    cases e0 : summary65 words 0 <;> cases e1 : summary65 words 1 <;> cases e2 : summary65 words 2 <;>
      simp only [interfaceSummaries65,e0,e1,e2,Bool.false_eq_true] at pass
    obtain ⟨h0,rfl⟩ := (summary65_iff words 0 _).mp e0
    obtain ⟨h1,rfl⟩ := (summary65_iff words 1 _).mp e1
    obtain ⟨h2,rfl⟩ := (summary65_iff words 2 _).mp e2
    exact ⟨hiddenOK65_of_columns ok h0 h1 h2,pass⟩
  · rintro ⟨hidden,pass⟩
    unfold interfaceSummaries65
    rw [(summary65_iff words 0 _).mpr ⟨hidden 0,rfl⟩,
      (summary65_iff words 1 _).mpr ⟨hidden 1,rfl⟩,(summary65_iff words 2 _).mpr ⟨hidden 2,rfl⟩]
    exact pass

private theorem candidate65_test {l m r : List Role} (ok : WordsOK65 (l,m,r)) {a b : Nat}
    (gaps : (count% gaps65) m = [a,b]) (left : (count% only65) m l a b = true)
    (right : (count% only65) m r b a = true) :
    interfaceCandidate65 l m r = interfaceSummaries65 (l,m,r) := by
  have midMem : m ∈ bidirectionalFailMiddle65 := by
    simp [bidirectionalFailMiddle65, ok.2.1, gaps]
  have hl : admissibleColumns65.contains l = true := List.contains_iff_mem.mpr ok.1
  have hr : admissibleColumns65.contains r = true := List.contains_iff_mem.mpr ok.2.2
  have hm : bidirectionalFailMiddle65.contains m = true := List.contains_iff_mem.mpr midMem
  simp only [interfaceCandidate65,hl,hr,hm,Bool.true_and,(equiv% middleProfile_of_gaps) gaps]
  have e0 : summary65 (l,m,r) 0 = (count% summarize65)
      (((count% materialRows65) m).filter ((count% materialRows65) l).contains) ((count% columnRuns65) l) := rfl
  have e1 : summary65 (l,m,r) 1 = (count% summarize65) ((count% materialRows65) m) ((count% columnRuns65) m) := by
    unfold summary65
    rw [contacts_mid65]
    rfl
  have e2 : summary65 (l,m,r) 2 = (count% summarize65)
      (((count% materialRows65) m).filter ((count% materialRows65) r).contains) ((count% columnRuns65) r) := rfl
  rw [← e1]
  cases mid : summary65 (l,m,r) 1 with
  | none => simp [interfaceSummaries65,mid]
  | some links =>
    let aRows := (List.range 5).filter ((count% run65) m a)
    let bRows := (List.range 5).filter ((count% run65) m b)
    let solid := (count% materialRows65) m
    change (match (count% flankInterface65) aRows bRows solid ((count% materialRows65) l,(count% columnRuns65) l),
      (count% flankInterface65) bRows aRows solid ((count% materialRows65) r,(count% columnRuns65) r) with
      | some x,some y => (count% checkInterface65) (x ++ links ++ y)
      | _,_ => false) = _
    have lEq : (count% flankInterface65) aRows bRows solid ((count% materialRows65) l,(count% columnRuns65) l) =
        summary65 (l,m,r) 0 := by
      dsimp only [aRows,bRows,solid]
      rw [(count% flankInterface65_eq),left,ite_eq_left rfl,e0]
    have rEq : (count% flankInterface65) bRows aRows solid ((count% materialRows65) r,(count% columnRuns65) r) =
        summary65 (l,m,r) 2 := by
      dsimp only [aRows,bRows,solid]
      rw [(count% flankInterface65_eq),right,ite_eq_left rfl,e2]
    rw [lEq,rEq]
    simp only [interfaceSummaries65,mid]
    cases summary65 (l,m,r) 0 <;> cases summary65 (l,m,r) 2 <;> rfl

/-- The compressed test recognizes exactly the stable normalized double peeling failures. -/
theorem interfaceStable_iff_bidirectionalFailLeft65 (l m r : List Role) :
    interfaceCandidate65 l m r = true ↔ BidirectionalFailLeft65 l m r := by
  constructor
  · intro pass
    obtain ⟨hl,hm,hr,a,b,gaps,left,right⟩ := interfaceCandidate65_direction pass
    have ok : WordsOK65 (l,m,r) := ⟨hl,hm,hr⟩
    rw [candidate65_test ok gaps left right] at pass
    exact ⟨hl,hm,hr,⟨a,b,gaps,left,right⟩,
      ((interfaceSummaries65_iff ok).trans (triple65_stable_iff_links ok).symm).mp pass⟩
  · rintro ⟨hl,hm,hr,⟨a,b,gaps,left,right⟩,fixed⟩
    have ok : WordsOK65 (l,m,r) := ⟨hl,hm,hr⟩
    rw [candidate65_test ok gaps left right]
    exact ((triple65_stable_iff_links ok).trans (interfaceSummaries65_iff ok).symm).mp fixed

/-- The normalized double peeling failures have exactly 69,744 distinct keys. -/
theorem bidirectionalFailLeft65_exact_card_69744 :
    ∃ keys : List (List Role × List Role × List Role), keys.Nodup ∧ keys.length = 69744 ∧
      ∀ l m r, (l,m,r) ∈ keys ↔ BidirectionalFailLeft65 l m r :=
  bidirectionalFailLeft65_exact_card_of_interface interfaceStable_iff_bidirectionalFailLeft65

/-- Keeping both orientations gives exactly 139,488 distinct keys. -/
theorem bidirectionalFail65_oriented_exact_card_139488 :
    ∃ keys : List (List Role × List Role × List Role), keys.Nodup ∧ keys.length = 139488 ∧
      ∀ l m r, (l,m,r) ∈ keys ↔ BidirectionalFailLeft65 l m r ∨ BidirectionalFailLeft65 r m l :=
  bidirectionalFail65_oriented_exact_card_of_interface interfaceStable_iff_bidirectionalFailLeft65

end TMAM
