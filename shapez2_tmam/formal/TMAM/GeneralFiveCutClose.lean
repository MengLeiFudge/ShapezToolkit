import TMAM.GeneralFiveCutStable

namespace TMAM

private theorem prepared_cut (x : Skeleton c) (side : Side) :
    cut spatial x side = collapse c .empty id (fiveCutPrepared x side) c.H :=
  collapse_spatial_prepared c _ c.H _

private theorem kept_interval {side : Side} {a b q : Fin n}
    (ha : side.keeps a = true) (hb : side.keeps b = true)
    (lo : a.val ≤ q.val) (hi : q.val ≤ b.val) : side.keeps q = true := by
  cases side <;> simp [Side.keeps] at ha hb ⊢ <;> omega

private theorem ring_cases {a b : Fin n} (edge : ringAdjacent a b = true) :
    a.val + 1 = b.val ∨ b.val + 1 = a.val ∨
      (a.val + 1 = n ∧ b.val = 0) ∨ (b.val + 1 = n ∧ a.val = 0) := by
  rcases Bool.or_eq_true_iff.mp edge with h | h
  · have e := beq_iff_eq.mp h
    by_cases bound : a.val + 1 < n
    · exact Or.inl (by rwa [Nat.mod_eq_of_lt bound] at e)
    · have eq : a.val + 1 = n := by omega
      exact Or.inr (Or.inr (Or.inl ⟨eq, by simpa [eq] using e.symm⟩))
  · have e := beq_iff_eq.mp h
    by_cases bound : b.val + 1 < n
    · exact Or.inr (Or.inl (by rwa [Nat.mod_eq_of_lt bound] at e))
    · have eq : b.val + 1 = n := by omega
      exact Or.inr (Or.inr (Or.inr ⟨eq, by simpa [eq] using e.symm⟩))

private theorem column_step {a b q r : Fin n} (lo : a.val < q.val) (hi : q.val < b.val)
    (edge : ringAdjacent q r = true) : a.val ≤ r.val ∧ r.val ≤ b.val := by
  rcases ring_cases edge with h | h | ⟨h,z⟩ | ⟨h,z⟩ <;> omega

private theorem bond_geometry {raw : Raw n Role} {p q : Site n} (edge : connected raw p q = true) :
    (p.q = q.q ∧ (p.z + 1 = q.z ∨ q.z + 1 = p.z) ∧ raw p = .C ∧ raw q = .C) ∨
    (p.z = q.z ∧ ringAdjacent p.q q.q = true ∧ raw p ≠ .empty ∧ raw q ≠ .empty ∧
      raw p ≠ .P ∧ raw q ≠ .P) := by
  simp only [connected, Bool.or_eq_true_iff, Bool.and_eq_true_iff, beq_iff_eq] at edge
  rcases edge with ⟨⟨⟨hp,hq⟩,same⟩,z⟩ | ⟨⟨⟨⟨⟨hp,hq⟩,np⟩,nq⟩,same⟩,adj⟩
  · exact Or.inl ⟨same,z,hp,hq⟩
  · exact Or.inr ⟨same,adj,fun x => by simp [x] at hp,fun x => by simp [x] at hq,
      fun x => by simp [x] at np,fun x => by simp [x] at nq⟩

private theorem fusion_not_broken_at {raw mask : Raw n Role} {height : Nat}
    {g : Group n} (hg : g ∈ fusionGroups raw height) {p : Site n} (hp : p ∈ g)
    (live : removeBroken mask (fusionGroups raw height) p ≠ .empty) :
    ∀ q ∈ g, mask q ≠ .empty := by
  intro q hq gone
  have broken : g ∈ (fusionGroups raw height).filter (fun h => h.any (fun r => mask r == .empty)) :=
    List.mem_filter.mpr ⟨hg, List.any_eq_true.mpr ⟨q,hq,by simp [gone]⟩⟩
  exact live (by
    unfold removeBroken
    have hit := List.any_eq_true.mpr ⟨g,broken,(show g.contains p = true by simpa using hp)⟩
    rw [hit]
    rfl)

private theorem fusion_membrane (raw mask : Raw n Role) (height : Nat)
    (inside wall : Site n → Prop) (present : ∀ p, inside p → mask p = raw p)
    (good : ∀ p, wall p → removeBroken mask (fusionGroups raw height) p ≠ .empty)
    (boundary : ∀ p q, inside p → q.z < height → fused raw p q = true → inside q ∨ wall q)
    {p : Site n} (hp : inside p) : removeBroken mask (fusionGroups raw height) p = raw p := by
  rw [← present p hp]
  unfold removeBroken
  split
  · rename_i broken
    obtain ⟨g,hg,hpG⟩ := List.any_eq_true.mp broken
    obtain ⟨hg,hit⟩ := List.mem_filter.mp hg
    obtain ⟨d,hd,empty⟩ := List.any_eq_true.mp hit
    have pIn : p ∈ g := by simpa using hpG
    have noProtected (q : Site n) (hq : q ∈ g) : ¬ wall q := fun wall =>
      fusion_not_broken_at hg hq (good q wall) d hd (beq_iff_eq.mp empty)
    let domain := (sites n height).filter (fun q => raw q == .C)
    obtain ⟨s,_,shape⟩ := components_seed domain (fused raw) hg
    have ps : ConnectedIn domain (fused raw) p s := (reach_iff _ _ _ _).mp (by rw [shape] at pIn; exact pIn)
    have ds : ConnectedIn domain (fused raw) d s := (reach_iff _ _ _ _).mp (by rw [shape] at hd; exact hd)
    have dp : ConnectedIn domain (fused raw) d p := connectedIn_trans ds
      (connectedIn_symm (fun a b h => fused_symmetric raw a b ▸ h) ps)
    have allInside {q : Site n} (path : ConnectedIn domain (fused raw) q p) : inside q := by
      induction path with
      | seed _ done => exact (of_decide_eq_true done).symm ▸ hp
      | @step a b ha edge tail ih =>
        have asPath := connectedIn_trans (.step ha edge tail) ps
        have ag : a ∈ g := shape.symm ▸ (reach_iff _ _ _ _).mpr asPath
        have bound : a.z < height := by
          have hs := (List.mem_filter.mp ha).1
          simp only [sites, List.mem_flatMap, List.mem_map, List.mem_range] at hs
          obtain ⟨z,hz,q,_,eq⟩ := hs
          exact (congrArg Site.z eq) ▸ hz
        exact (boundary b a ih bound (fused_symmetric raw a b ▸ edge)).resolve_right (noProtected a ag)
    have impossible : Role.C = .empty := (fusionGroups_sites_crystal raw height hg hd).symm.trans
      ((present d (allInside dp)).symm.trans (beq_iff_eq.mp empty))
    cases impossible
  · rfl

private theorem kept_prepared_value {x : Skeleton c} {side : Side} {p : Site c.n}
    (live : fiveCutPrepared x side p ≠ .empty) : fiveCutPrepared x side p = Grid.raw .empty x p := by
  have alternatives := removeBroken_eq_or_empty
    (fun q : Site c.n => if side.keeps q.q then Grid.raw .empty x q else .empty)
    (fusionGroups (Grid.raw .empty x) c.H) p
  unfold fiveCutPrepared at live ⊢
  rcases alternatives with kept | gone
  · split at kept
    · exact kept
    · exact (live kept).elim
  · exact (live gone).elim

private theorem crystal_above_survives {x : Skeleton c} {side : Side} {q : Fin c.n}
    (fit : 4 < c.H) (kept : side.keeps q = true)
    (lower : fiveCutPrepared x side ⟨3,q⟩ = .C) (upper : Grid.raw .empty x ⟨4,q⟩ = .C) :
    fiveCutPrepared x side ⟨4,q⟩ = .C := by
  let raw := Grid.raw Role.empty x
  let mask : Raw c.n Role := fun p => if side.keeps p.q then raw p else .empty
  let d : Site c.n := ⟨3,q⟩
  let u : Site c.n := ⟨4,q⟩
  have dCrystal : raw d = .C := (kept_prepared_value (by simp [d,lower])).symm.trans lower
  have du : fused raw u d = true := by simp [fused,connected,dCrystal,show raw u = .C from upper,u,d]
  change removeBroken mask (fusionGroups raw c.H) u = .C
  unfold removeBroken
  split
  · rename_i bad
    obtain ⟨g,hg,hit⟩ := List.any_eq_true.mp bad
    obtain ⟨hg,breaks⟩ := List.mem_filter.mp hg
    obtain ⟨r,hr,gone⟩ := List.any_eq_true.mp breaks
    have bound : d.z < c.H := by change 3 < c.H; omega
    have inG : d ∈ g := fusionGroups_closed_at_edge raw c.H hg (by simpa using hit) bound
      (fused_symmetric raw u d ▸ du)
    have survives : removeBroken mask (fusionGroups raw c.H) d ≠ .empty := by
      change fiveCutPrepared x side d ≠ .empty
      simp [d,lower]
    exact (fusion_not_broken_at hg inG survives r hr (beq_iff_eq.mp gone)).elim
  · simpa [mask,u,kept] using upper

private theorem identity_value {x : Skeleton c} {side : Side} {p : Site c.n}
    (origin : (p,p) ∈ settlement (fiveCutPrepared x side) c.H []) :
    fiveCutPrepared x side p = Grid.raw .empty (cut spatial x side) p := by
  have bound := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ origin)).1
  rw [prepared_cut]
  exact (collapse_read_origin c _ _ origin bound).2.symm

private theorem top_origin (h5 : c.H ≤ 5) (x : Skeleton c) (side : Side) {q : Fin c.n}
    (live : (⟨4,q⟩ : Site c.n) ∈ occupied (Grid.raw .empty (cut spatial x side)) c.H) :
    ((⟨4,q⟩ : Site c.n),⟨4,q⟩) ∈ settlement (fiveCutPrepared x side) c.H [] := by
  rw [prepared_cut] at live
  obtain ⟨s,hs⟩ := collapse_has_origin c (fiveCutPrepared x side) c.H live
  have hi := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ hs)).1
  have lo : 4 ≤ s.z := settlement_nonascending _ _ _ hs
  have col : q = s.q := settlement_column _ _ _ hs
  have row : s.z = 4 := by omega
  have eq : s = ⟨4,q⟩ := by cases s; exact Site.mk.injEq .. |>.mpr ⟨row,col.symm⟩
  exact eq ▸ hs

/-- A marked interval with a filled row two protects its interior top rows
    against fusion deletion. -/
theorem fiveCut_marked_interval_retains (h5 : c.H ≤ 5) {x : Skeleton c} {side : Side}
    (bad : FiveLayerCutObstruction x side) {a b : Fin c.n}
    (endpoints : ∀ q : Fin c.n, q = a ∨ q = b → (⟨3,q⟩ : Site c.n) ∈ bad.group ∧
      (Grid.raw .empty (cut spatial x side) ⟨3,q⟩ = .C ∨ (⟨4,q⟩ : Site c.n) ∈ bad.group))
    (base : ∀ q : Fin c.n, a.val < q.val → q.val < b.val → (⟨2,q⟩ : Site c.n) ∈ bad.group)
    {p : Site c.n} (left : a.val < p.q.val) (right : p.q.val < b.val) (row : p.z = 3 ∨ p.z = 4) :
    fiveCutPrepared x side p = Grid.raw .empty x p := by
  let raw := Grid.raw Role.empty x
  let mask : Raw c.n Role := fun q => if side.keeps q.q then raw q else .empty
  let inside := fun q : Site c.n => a.val < q.q.val ∧ q.q.val < b.val ∧ (q.z = 3 ∨ q.z = 4)
  let wall := fun q : Site c.n =>
    (a.val < q.q.val ∧ q.q.val < b.val ∧ q.z = 2) ∨
    ((q.q = a ∨ q.q = b) ∧ (q.z = 3 ∨ q.z = 4) ∧ raw q = .C ∧ q.z < c.H)
  have ha := (bad.confined _ (endpoints a (Or.inl rfl)).1).2.2.1
  have hb := (bad.confined _ (endpoints b (Or.inr rfl)).1).2.2.1
  change removeBroken mask (fusionGroups raw c.H) p = raw p
  apply fusion_membrane raw mask c.H inside wall _ _ _ ⟨left,right,row⟩
  · intro q hq
    simp [mask,kept_interval ha hb (Nat.le_of_lt hq.1) (Nat.le_of_lt hq.2.1)]
  · intro s hs
    change fiveCutPrepared x side s ≠ .empty
    rcases hs with ⟨lo,hi,row⟩ | ⟨ends,row,crystal,bound⟩
    · obtain ⟨q,hq⟩ := List.mem_flatten.mp (bad.lowFixed s.q (base s.q lo hi))
      have eq : s = ⟨2,s.q⟩ := by cases s; exact Site.mk.injEq .. |>.mpr ⟨row,rfl⟩
      exact eq ▸ ((occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ (stationaryGroups_subset _ hq.1) hq.2)).2
    · obtain ⟨h3,mark⟩ := endpoints s.q ends
      have origin := bad.marked s.q h3 mark
      rcases row with row | row
      · have eq : s = ⟨3,s.q⟩ := by cases s; exact Site.mk.injEq .. |>.mpr ⟨row,rfl⟩
        exact eq ▸ ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ origin)).2
      · have eq : s = ⟨4,s.q⟩ := by cases s; exact Site.mk.injEq .. |>.mpr ⟨row,rfl⟩
        rcases mark with lower | roof
        · have keep := (bad.confined _ h3).2.2.1
          have cap : 4 < c.H := by omega
          have retained := crystal_above_survives cap keep ((identity_value origin).trans lower) (eq ▸ crystal)
          exact eq ▸ (by simp [retained] : fiveCutPrepared x side ⟨4,s.q⟩ ≠ .empty)
        · have source := top_origin h5 x side (adhesionGroups_occupied _ _ bad.maximal roof)
          exact eq ▸ ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ source)).2
  · intro u v hu hv edge
    have vc : raw v = .C := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp edge).1).2
    rcases bond_geometry (fused_connected raw u v edge) with ⟨col,step,_,_⟩ | ⟨same,adj,_,_,_,_⟩
    · have lo : a.val < v.q.val := col ▸ hu.1
      have hi : v.q.val < b.val := col ▸ hu.2.1
      rcases hu.2.2 with h | h <;> rcases step with hz | hz
      · exact Or.inl ⟨lo,hi,Or.inr (by omega)⟩
      · exact Or.inr (Or.inl ⟨lo,hi,by omega⟩)
      · omega
      · exact Or.inl ⟨lo,hi,Or.inl (by omega)⟩
    · have row : v.z = 3 ∨ v.z = 4 := same ▸ hu.2.2
      obtain ⟨lo,hi⟩ := column_step hu.1 hu.2.1 adj
      by_cases ends : v.q = a ∨ v.q = b
      · exact Or.inr (Or.inr ⟨ends,row,vc,hv⟩)
      · exact Or.inl ⟨Nat.lt_of_le_of_ne lo (fun e => ends (Or.inl (Fin.ext e.symm))),
          Nat.lt_of_le_of_ne hi (fun e => ends (Or.inr (Fin.ext e))),row⟩

private abbrev OldFixed (x : Skeleton c) (side : Side) : Group c.n :=
  (stationaryGroups (adhesionGroups (fiveCutPrepared x side) c.H)).flatten

private theorem transported_support (x : Skeleton c) (side : Side) {p : Site c.n}
    (origin : (p,p) ∈ settlement (fiveCutPrepared x side) c.H []) (above : 0 < p.z)
    (moving : p ∉ OldFixed x side) :
    ∃ u v, u.z = p.z ∧ u.q = v.q ∧ v.z + 1 = u.z ∧
      (u,u) ∈ settlement (fiveCutPrepared x side) c.H [] ∧
      v ∈ occupied (Grid.raw .empty (cut spatial x side)) c.H ∧
      ConnectedIn (occupied (fiveCutPrepared x side) c.H) (connected (fiveCutPrepared x side)) p u ∧
      ConnectedIn (occupied (Grid.raw .empty (cut spatial x side)) c.H)
        (connected (Grid.raw .empty (cut spatial x side))) p u := by
  let raw := fiveCutPrepared x side
  let fixed := OldFixed x side
  have fit := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ origin)).1
  have pair := origin
  unfold settlement at pair
  simp only [removeBroken, List.filter_nil, List.any_nil, Bool.false_eq_true, ↓reduceIte] at pair
  rcases List.mem_append.mp pair with still | falls
  · obtain ⟨s,hs,eq⟩ := List.mem_map.mp still
    have same : s = p := congrArg Prod.fst eq
    exact (moving (same ▸ hs)).elim
  · rcases lands_support _ _ [] falls above with none | ⟨g,hg,pg,arrives,u,ug,v,col,level,blocker⟩
    · simp at none
    obtain ⟨_,_,levelOf⟩ := movingLayers_member _ _ _ hg
    have uz : u.z = p.z := (levelOf u ug).1.trans (levelOf p pg).1.symm
    have transfer (a : Site c.n) (ha : a ∈ g) : (a,a) ∈ settlement raw c.H [] := by
      have height : a.z = p.z := (levelOf a ha).1.trans (levelOf p pg).1.symm
      have ap : (⟨p.z,a.q⟩ : Site c.n) = a := by cases a; exact Site.mk.injEq .. |>.mpr ⟨height.symm,rfl⟩
      unfold settlement
      simp only [removeBroken, List.filter_nil, List.any_nil, Bool.false_eq_true, ↓reduceIte]
      exact List.mem_append_right _ (ap ▸ arrives a ha)
    have vPair : ∃ s, (v,s) ∈ settlement raw c.H [] := by
      rcases blocker with hv | ⟨s,hs⟩
      · obtain ⟨f,hf,vf⟩ := List.mem_flatten.mp hv
        exact ⟨v,settlement_keeps_fixed _ _ [] hf vf⟩
      · refine ⟨s,?_⟩
        unfold settlement
        simp only [removeBroken, List.filter_nil, List.any_nil, Bool.false_eq_true, ↓reduceIte]
        exact List.mem_append_right _ hs
    obtain ⟨s,sv⟩ := vPair
    have vFit : v.z < c.H := by omega
    have vLive := (collapse_read_origin c raw c.H sv vFit).1
    have fromPath := movingLayers_path _ _ _ hg pg ug
    have toRaw : ConnectedIn (occupied raw c.H) (connected raw) p u := by
      apply reaches_map _ _ _ _ (fun a => decide (a = u)) _ id
        (fun a ha => settlement_preserves_occupied_source _ _ (transfer a ha))
        (fun _ _ _ _ edge => edge) _ fromPath
      exact fun a ha done => .seed (settlement_preserves_occupied_source _ _ (transfer a ha)) done
    have toCut : ConnectedIn (occupied (Grid.raw .empty (cut spatial x side)) c.H)
        (connected (Grid.raw .empty (cut spatial x side))) p u := by
      apply reaches_map _ _ _ _ (fun a => decide (a = u)) _ id _ _ _ fromPath
      · intro a ha
        rw [prepared_cut]
        exact (collapse_read_origin c raw c.H (transfer a ha) ((occupied_iff _ _ _).mp
          (settlement_preserves_occupied_source _ _ (transfer a ha))).1).1
      · intro a ha b hb edge
        have av := identity_value (transfer a ha)
        have bv := identity_value (transfer b hb)
        simpa only [id,connected,← av,← bv] using edge
      · intro a ha done
        exact .seed (by
          rw [prepared_cut]
          exact (collapse_read_origin c raw c.H (transfer a ha) ((occupied_iff _ _ _).mp
            (settlement_preserves_occupied_source _ _ (transfer a ha))).1).1) done
    rw [← prepared_cut x side] at vLive
    exact ⟨u,v,uz,col,by omega,transfer u ug,vLive,toRaw,toCut⟩

private theorem obstruction_identity_fixed {x : Skeleton c} {side : Side}
    (bad : FiveLayerCutObstruction x side) {p : Site c.n} (hp : p ∈ bad.group)
    (origin : (p,p) ∈ settlement (fiveCutPrepared x side) c.H []) : p ∈ OldFixed x side := by
  let raw := fiveCutPrepared x side
  have prove (k : Nat) (ih : ∀ l < k, ∀ p : Site c.n, p.z = l → p ∈ bad.group →
      (p,p) ∈ settlement raw c.H [] → p ∈ OldFixed x side) (p : Site c.n) (row : p.z = k)
      (hp : p ∈ bad.group) (identity : (p,p) ∈ settlement raw c.H []) : p ∈ OldFixed x side := by
    have low := (bad.confined _ hp).1
    apply Classical.byContradiction
    intro moving
    obtain ⟨u,v,uz,same,down,uId,vLive,oldPath,newPath⟩ := transported_support x side identity (by omega) moving
    let out := Grid.raw Role.empty (cut spatial x side)
    have ug : u ∈ bad.group := adhesionGroups_closed out c.H bad.maximal hp
      (connectedIn_symm (fun a b h => connected_symmetric out a b ▸ h) newPath)
    have vg : v ∈ bad.group := bad.closedBelow u ug v vLive (by simp [lowerStep,same,down])
    have vLow := (bad.confined _ vg).1
    have pHigh := (bad.confined _ hp).2.1
    have vId : (v,v) ∈ settlement raw c.H [] := by
      rcases (show v.z = 2 ∨ v.z = 3 by omega) with row2 | row3
      · have eq : v = ⟨2,v.q⟩ := by cases v; exact Site.mk.injEq .. |>.mpr ⟨row2,rfl⟩
        obtain ⟨f,hf,hv⟩ := List.mem_flatten.mp (bad.lowFixed v.q (eq ▸ vg))
        exact eq ▸ settlement_keeps_fixed raw c.H [] hf hv
      · have eq : v = ⟨3,v.q⟩ := by cases v; exact Site.mk.injEq .. |>.mpr ⟨row3,rfl⟩
        have up : u.z = 4 := by omega
        have eqU : u = ⟨4,v.q⟩ := by cases u; exact Site.mk.injEq .. |>.mpr ⟨up,same⟩
        exact eq ▸ bad.marked v.q (eq ▸ vg) (Or.inr (eqU ▸ ug))
    have vFix := ih v.z (by omega) v rfl vg vId
    have uEq : u = ⟨v.z + 1,v.q⟩ := by cases u; exact Site.mk.injEq .. |>.mpr ⟨down.symm,same⟩
    have vEq : v = ⟨v.z,v.q⟩ := by cases v; rfl
    have uLive := settlement_preserves_occupied_source _ _ uId
    have fixU : u ∈ OldFixed x side := uEq ▸ stationary_cell_above raw c.H v.z v.q
      (vEq ▸ vFix) (uEq ▸ uLive)
    obtain ⟨g,hg,hu⟩ := List.mem_flatten.mp fixU
    exact moving (List.mem_flatten.mpr ⟨g,hg,adhesionGroups_closed raw c.H
      (stationaryGroups_subset _ hg) hu oldPath⟩)
  let goal := fun k => ∀ a : Site c.n, a.z = k → a ∈ bad.group →
    (a,a) ∈ settlement raw c.H [] → a ∈ OldFixed x side
  have all : ∀ k, goal k := fun k => Nat.strongRecOn (motive := goal) k prove
  exact all p.z p rfl hp origin

private theorem fixed_path {raw : Raw n Role} {height : Nat} {p q : Site n}
    (hq : q ∈ (stationaryGroups (adhesionGroups raw height)).flatten)
    (path : ConnectedIn (occupied raw height) (connected raw) p q) :
    p ∈ (stationaryGroups (adhesionGroups raw height)).flatten := by
  obtain ⟨g,hg,qIn⟩ := List.mem_flatten.mp hq
  exact List.mem_flatten.mpr ⟨g,hg,adhesionGroups_closed raw height (stationaryGroups_subset _ hg) qIn path⟩

private theorem kept_noncrystal {x : Skeleton c} {side : Side} {p : Site c.n}
    (keep : side.keeps p.q = true) (normal : Grid.raw .empty x p ≠ .C) :
    fiveCutPrepared x side p = Grid.raw .empty x p := by
  unfold fiveCutPrepared
  rw [removeBroken_eq_of_not_member]
  · simp [keep]
  · intro g hg hp
    exact normal (fusionGroups_sites_crystal _ _ hg hp)

private theorem top_endpoint_fixed (h5 : c.H ≤ 5) {x : Skeleton c} {side : Side}
    (bad : FiveLayerCutObstruction x side) {q : Fin c.n}
    (h3 : (⟨3,q⟩ : Site c.n) ∈ bad.group)
    (mark : Grid.raw .empty (cut spatial x side) ⟨3,q⟩ = .C ∨ (⟨4,q⟩ : Site c.n) ∈ bad.group)
    (fit : 4 < c.H) (nonempty : Grid.raw .empty x ⟨4,q⟩ ≠ .empty) :
    fiveCutPrepared x side ⟨4,q⟩ = Grid.raw .empty x ⟨4,q⟩ ∧ (⟨4,q⟩ : Site c.n) ∈ OldFixed x side := by
  rcases mark with crystal | roof
  · have origin := bad.marked q h3 (Or.inl crystal)
    have lower := (identity_value origin).trans crystal
    have reads : fiveCutPrepared x side ⟨4,q⟩ = Grid.raw .empty x ⟨4,q⟩ := by
      by_cases upper : Grid.raw .empty x ⟨4,q⟩ = .C
      · exact (crystal_above_survives fit (bad.confined _ h3).2.2.1 lower upper).trans upper.symm
      · exact kept_noncrystal (bad.confined _ h3).2.2.1 upper
    exact ⟨reads,stationary_cell_above _ _ 3 q (obstruction_identity_fixed bad h3 origin)
      ((occupied_iff _ _ _).mpr ⟨fit,reads ▸ nonempty⟩)⟩
  · have top := top_origin h5 x side (adhesionGroups_occupied _ _ bad.maximal roof)
    exact ⟨kept_prepared_value ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ top)).2,
      obstruction_identity_fixed bad roof top⟩

/-- Between marked endpoints a new landing requires a missing row-two member. -/
theorem fiveCut_marked_interval_gap (h5 : c.H ≤ 5) {x : Skeleton c} (made : SpatialMake x) {side : Side}
    (bad : FiveLayerCutObstruction x side) {a b q : Fin c.n}
    (ends : ∀ w : Fin c.n, w = a ∨ w = b → (⟨3,w⟩ : Site c.n) ∈ bad.group ∧
      (Grid.raw .empty (cut spatial x side) ⟨3,w⟩ = .C ∨ (⟨4,w⟩ : Site c.n) ∈ bad.group))
    (lo : a.val < q.val) (hi : q.val < b.val)
    (fall : ((⟨3,q⟩ : Site c.n),⟨4,q⟩) ∈ settlement (fiveCutPrepared x side) c.H []) :
    ∃ w : Fin c.n, a.val < w.val ∧ w.val < b.val ∧ (⟨2,w⟩ : Site c.n) ∉ bad.group := by
  apply Classical.byContradiction
  intro noGap
  have base (w : Fin c.n) (lo : a.val < w.val) (hi : w.val < b.val) : (⟨2,w⟩ : Site c.n) ∈ bad.group :=
    Classical.byContradiction (fun miss => noGap ⟨w,lo,hi,miss⟩)
  let raw := Grid.raw Role.empty x
  let pre := fiveCutPrepared x side
  let src : Site c.n := ⟨4,q⟩
  have source := settlement_preserves_occupied_source pre c.H fall
  have cap : 4 < c.H := ((occupied_iff _ _ _).mp source).1
  have sourceRaw : src ∈ occupied raw c.H := (occupied_iff _ _ _).mpr
    ⟨cap,fun zero => ((occupied_iff _ _ _).mp source).2
      ((fiveCut_marked_interval_retains h5 bad ends base lo hi (Or.inr rfl)).trans zero)⟩
  have moving : src ∉ OldFixed x side := by
    intro stay
    obtain ⟨f,hf,hmem⟩ := List.mem_flatten.mp stay
    have eq := settlement_unique_destination pre c.H [] fall (settlement_keeps_fixed _ _ [] hf hmem)
    have absurd : (3 : Nat) = 4 := congrArg Site.z eq
    omega
  let inside := fun p : Site c.n => a.val < p.q.val ∧ p.q.val < b.val ∧ p.z = 4
  have read (p : Site c.n) (lo : a.val < p.q.val) (hi : p.q.val < b.val) (row : p.z = 3 ∨ p.z = 4) :
      pre p = raw p := fiveCut_marked_interval_retains h5 bad ends base lo hi row
  have live (p : Site c.n) (source : p ∈ occupied raw c.H) (same : pre p = raw p) : p ∈ occupied pre c.H := by
    obtain ⟨fit,mat⟩ := (occupied_iff _ _ _).mp source
    exact (occupied_iff _ _ _).mpr ⟨fit,same ▸ mat⟩
  have liftBond (p r : Site c.n) (pr : pre p = raw p) (rr : pre r = raw r)
      (edge : connected raw p r = true) : connected pre p r = true := by
    simpa only [connected,pr,rr] using edge
  have supportedBelow (w : Fin c.n) (lo : a.val < w.val) (hi : w.val < b.val)
      (material : raw ⟨3,w⟩ ≠ .empty) : (⟨3,w⟩ : Site c.n) ∈ OldFixed x side :=
    stationary_cell_above pre c.H 2 w (bad.lowFixed w (base w lo hi))
      ((occupied_iff pre c.H ⟨3,w⟩).mpr ⟨by change 3 < c.H; omega,
        (read ⟨3,w⟩ lo hi (Or.inl rfl)) ▸ material⟩)
  have pathInvariant (p : Site c.n) (path : ConnectedIn (occupied raw c.H) (connected raw) p src) :
      inside p ∧ ConnectedIn (occupied pre c.H) (connected pre) p src := by
    induction path with
    | @seed u _ finish =>
      have eq : u = src := of_decide_eq_true finish
      rw [eq]
      exact ⟨⟨lo,hi,rfl⟩,.seed source (by simp)⟩
    | @step p r pLive edge _ ih =>
      obtain ⟨⟨rLo,rHi,rZ⟩,path⟩ := ih
      have rRead := read r rLo rHi (Or.inr rZ)
      have pFit := ((occupied_iff _ _ _).mp pLive).1
      have pm := ((occupied_iff _ _ _).mp pLive).2
      rcases bond_geometry edge with ⟨col,rows,_,_⟩ | ⟨row,adj,_,_,_,_⟩
      · have pLo : a.val < p.q.val := col ▸ rLo
        have pHi : p.q.val < b.val := col ▸ rHi
        have pZ : p.z = 3 := by rcases rows <;> omega
        have pRead := read p pLo pHi (Or.inl pZ)
        have eq : p = ⟨3,p.q⟩ := by cases p; exact Site.mk.injEq .. |>.mpr ⟨pZ,rfl⟩
        have stays : p ∈ OldFixed x side := eq ▸ supportedBelow p.q pLo pHi (eq ▸ pm)
        have full := Reaches.step (live p pLive pRead) (liftBond p r pRead rRead edge) path
        exact (moving (fixed_path stays (connectedIn_symm (fun a b h => connected_symmetric pre a b ▸ h) full))).elim
      · have pZ := row.trans rZ
        obtain ⟨pLo,pHi⟩ := column_step rLo rHi (by simpa [ringAdjacent, Bool.or_comm] using adj)
        by_cases boundary : p.q = a ∨ p.q = b
        · obtain ⟨h3,mark⟩ := ends p.q boundary
          have eq : p = ⟨4,p.q⟩ := by cases p; exact Site.mk.injEq .. |>.mpr ⟨pZ,rfl⟩
          obtain ⟨pRead,stays⟩ := top_endpoint_fixed h5 bad h3 mark cap (eq ▸ pm)
          have full := Reaches.step (live p pLive (eq ▸ pRead)) (liftBond p r (eq ▸ pRead) rRead edge) path
          exact (moving (fixed_path (eq ▸ stays)
            (connectedIn_symm (fun a b h => connected_symmetric pre a b ▸ h) full))).elim
        · have plo := Nat.lt_of_le_of_ne pLo (fun h => boundary (Or.inl (Fin.ext h.symm)))
          have phi := Nat.lt_of_le_of_ne pHi (fun h => boundary (Or.inr (Fin.ext h)))
          have pRead := read p plo phi (Or.inr pZ)
          exact ⟨⟨plo,phi,pZ⟩,.step (live p pLive pRead) (liftBond p r pRead rRead edge) path⟩
  obtain ⟨g,hg,srcG⟩ := adhesionGroups_cover raw c.H sourceRaw
  have every (p : Site c.n) (hp : p ∈ g) := pathInvariant p
    (adhesionGroups_connectedIn raw c.H hg hp srcG)
  obtain ⟨p,hp,support⟩ := spatialMake_singleLayer_supported x made g hg
    (fun a ha b hb => (every a ha).1.2.2.trans (every b hb).1.2.2.symm)
  obtain ⟨⟨pLo,pHi,pZ⟩,path⟩ := every p hp
  have below : raw ⟨3,p.q⟩ ≠ .empty := by
    rcases support with floor | below
    · omega
    · cases p with
      | mk z w =>
        change z = 4 at pZ
        subst z
        exact below
  have eq : p = ⟨4,p.q⟩ := by cases p; exact Site.mk.injEq .. |>.mpr ⟨pZ,rfl⟩
  have fit := adhesionGroups_occupied raw c.H hg hp
  have stays : p ∈ OldFixed x side := eq ▸ stationary_cell_above pre c.H 3 p.q
    (supportedBelow p.q pLo pHi below) (eq ▸ live p fit (read p pLo pHi (Or.inr pZ)))
  exact moving (fixed_path stays (connectedIn_symm (fun a b h => connected_symmetric pre a b ▸ h) path))

private theorem kept_step {side : Side} {a b : Fin n} (ha : side.keeps a = true)
    (hb : side.keeps b = true) (edge : ringAdjacent a b = true) :
    a.val + 1 = b.val ∨ b.val + 1 = a.val ∨ a = b := by
  rcases ring_cases edge with h | h | ⟨h,z⟩ | ⟨h,z⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · right; right; apply Fin.ext
    cases side <;> simp [Side.keeps] at ha hb <;> omega
  · right; right; apply Fin.ext
    cases side <;> simp [Side.keeps] at ha hb <;> omega

private abbrev CutRaw (x : Skeleton c) (side : Side) := Grid.raw .empty (cut spatial x side)

private def port {x : Skeleton c} {side : Side} (bad : FiveLayerCutObstruction x side) (p : Site c.n) : Prop :=
  p.z ≠ 3 ∨ CutRaw x side p = .C ∨ (⟨4,p.q⟩ : Site c.n) ∈ bad.group

private theorem port_fixed (h5 : c.H ≤ 5) {x : Skeleton c} {side : Side}
    (bad : FiveLayerCutObstruction x side) {p : Site c.n} (hp : p ∈ bad.group) (mark : port bad p) :
    p ∈ OldFixed x side := by
  have low := (bad.confined _ hp).1
  have hi := (bad.confined _ hp).2.1
  rcases (show p.z = 2 ∨ p.z = 3 ∨ p.z = 4 by omega) with low | mid | top
  · have eq : p = ⟨2,p.q⟩ := by cases p; exact Site.mk.injEq .. |>.mpr ⟨low,rfl⟩
    exact eq ▸ bad.lowFixed p.q (eq ▸ hp)
  · have eq : p = ⟨3,p.q⟩ := by cases p; exact Site.mk.injEq .. |>.mpr ⟨mid,rfl⟩
    exact eq ▸ obstruction_identity_fixed bad (eq ▸ hp) (bad.marked p.q (eq ▸ hp)
      (mark.resolve_left (fun h => h mid) |>.imp_left (fun h => eq ▸ h)))
  · have eq : p = ⟨4,p.q⟩ := by cases p; exact Site.mk.injEq .. |>.mpr ⟨top,rfl⟩
    have htop := top_origin h5 x side (adhesionGroups_occupied _ _ bad.maximal (eq ▸ hp))
    exact eq ▸ obstruction_identity_fixed bad (eq ▸ hp) htop

private theorem nonport_row {x : Skeleton c} {side : Side} {bad : FiveLayerCutObstruction x side}
    {p : Site c.n} (h : ¬ port bad p) : p.z = 3 :=
  Classical.byContradiction (fun hn => h (Or.inl hn))

private theorem nonport_step {x : Skeleton c} {side : Side} {bad : FiveLayerCutObstruction x side}
    {p q : Site c.n} (hp : p ∈ bad.group) (hq : q ∈ bad.group) (np : ¬ port bad p)
    (edge : connected (CutRaw x side) p q = true) : q.z = 3 ∧
      (p.q.val + 1 = q.q.val ∨ q.q.val + 1 = p.q.val ∨ p = q) := by
  rcases bond_geometry edge with ⟨_,_,crystal,_⟩ | ⟨z,adj,_,_,_,_⟩
  · exact (np (Or.inr (Or.inl crystal))).elim
  · refine ⟨z.symm.trans (nonport_row np),?_⟩
    rcases kept_step (bad.confined _ hp).2.2.1 (bad.confined _ hq).2.2.1 adj with f | b | same
    · exact Or.inl f
    · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr (by cases p; cases q; exact Site.mk.injEq .. |>.mpr ⟨z,same⟩))

private theorem nonfixed_fall (h5 : c.H ≤ 5) {x : Skeleton c} {side : Side}
    (bad : FiveLayerCutObstruction x side) {p : Site c.n} (hp : p ∈ bad.group) (nf : p ∉ OldFixed x side) :
    ¬ port bad p ∧ ((⟨3,p.q⟩ : Site c.n),⟨4,p.q⟩) ∈ settlement (fiveCutPrepared x side) c.H [] := by
  have np : ¬port bad p := fun h => nf (port_fixed h5 bad hp h)
  refine ⟨np,?_⟩
  have live := adhesionGroups_occupied _ _ bad.maximal hp
  rw [prepared_cut] at live
  obtain ⟨s,hs⟩ := collapse_has_origin c (fiveCutPrepared x side) c.H live
  have ne : p ≠ s := fun eq => nf (obstruction_identity_fixed bad hp (eq ▸ hs))
  have col := settlement_column _ _ _ hs
  have lo := settlement_nonascending _ _ _ hs
  have hi := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ hs)).1
  have pz := nonport_row np
  have sz : s.z = 4 := by
    have different : p.z ≠ s.z := fun eq => ne (by cases p; cases s; exact Site.mk.injEq .. |>.mpr ⟨eq,col⟩)
    omega
  generalize eq : p.q = q at *
  have pe : p = ⟨3,q⟩ := by cases p; exact Site.mk.injEq .. |>.mpr ⟨pz,eq⟩
  have se : s = ⟨4,q⟩ := by cases s; exact Site.mk.injEq .. |>.mpr ⟨sz,col.symm⟩
  exact pe ▸ se ▸ hs

private theorem minimum_list {α : Type} (P : List α → Prop) (existsP : ∃ f, P f) :
    ∃ f, P f ∧ ∀ g, P g → f.length ≤ g.length := by
  let goal := fun k => ∀ f : List α, f.length = k → P f → ∃ f, P f ∧ ∀ g, P g → f.length ≤ g.length
  have all (k : Nat) : goal k := Nat.strongRecOn (motive := goal) k (fun k ih f eq hf => by
    by_cases smaller : ∃ g, P g ∧ g.length < k
    · obtain ⟨g,hg,lt⟩ := smaller
      exact ih g.length lt g rfl hg
    · exact ⟨f,hf,fun g hg => Nat.le_of_not_gt (fun lt => smaller ⟨g,hg,eq ▸ lt⟩)⟩)
  obtain ⟨f,hf⟩ := existsP
  exact all f.length f rfl hf

private inductive CutTrace {α : Type} (live : α → Prop) (edge : α → α → Prop) :
    α → List α → α → Prop where
  | stop {p} : live p → CutTrace live edge p [p] p
  | go {p q r tail} : live p → edge p q → CutTrace live edge q (q :: tail) r →
      CutTrace live edge p (p :: q :: tail) r

private theorem CutTrace.head {D : α → Prop} {E : α → α → Prop} {p r xs}
    (run : CutTrace D E p xs r) : ∃ tail, xs = p :: tail := by cases run <;> exact ⟨_,rfl⟩

private theorem CutTrace.all {D : α → Prop} {E : α → α → Prop} {p r xs}
    (run : CutTrace D E p xs r) : ∀ q ∈ xs, D q := by
  induction run with
  | stop hp => simpa using hp
  | go hp _ _ ih => exact fun q hq => (List.mem_cons.mp hq).elim (fun e => e ▸ hp) (ih q)

private theorem CutTrace.snoc {D : α → Prop} {E : α → α → Prop} {p q r xs}
    (run : CutTrace D E p xs q) (edge : E q r) (hr : D r) : CutTrace D E p (xs ++ [r]) r := by
  induction run with
  | stop hp => exact .go hp edge (.stop hr)
  | go hp first _ ih => exact .go hp first (ih edge)

private theorem CutTrace.rev {D : α → Prop} {E : α → α → Prop} {p q xs}
    (symmetric : ∀ a b, E a b → E b a) (run : CutTrace D E p xs q) : CutTrace D E q xs.reverse p := by
  induction run with
  | stop hp => exact .stop hp
  | go hp first _ ih => simpa using ih.snoc (symmetric _ _ first) hp

private theorem CutTrace.splitAt {D : α → Prop} {E : α → α → Prop} {p r t xs}
    (run : CutTrace D E p xs r) (ht : t ∈ xs) :
    ∃ l s, xs = l ++ t :: s ∧ CutTrace D E p (l ++ [t]) t ∧ CutTrace D E t (t :: s) r := by
  induction run with
  | @stop p hp =>
    have eq : t = p := by simpa using ht
    subst t
    exact ⟨[],[],rfl,.stop hp,.stop hp⟩
  | @go p q r tail hp first run ih =>
    rcases List.mem_cons.mp ht with same | later
    · subst t
      exact ⟨[],q::tail,rfl,.stop hp,.go hp first run⟩
    · obtain ⟨l,s,shape,front,back⟩ := ih later
      refine ⟨p::l,s,congrArg (p :: ·) shape,?_,back⟩
      obtain ⟨rest,hasHead⟩ := front.head
      rw [List.cons_append,hasHead]
      exact .go hp first (hasHead ▸ front)

private theorem simple_trace {D : List α} [DecidableEq α] {E : α → α → Bool} {p q : α}
    (path : ConnectedIn D E p q) : ∃ xs, xs.Nodup ∧ CutTrace (· ∈ D) (fun a b => E a b = true) p xs q := by
  induction path with
  | @seed p hp eq =>
    have same : p = q := of_decide_eq_true eq
    subst p
    exact ⟨[q],by simp,.stop hp⟩
  | @step p u hp edge _ ih =>
    obtain ⟨xs,unique,tail⟩ := ih
    by_cases hit : p ∈ xs
    · obtain ⟨l,s,shape,_,back⟩ := tail.splitAt hit
      exact ⟨p::s,(List.nodup_append.mp (shape ▸ unique)).2.1,back⟩
    · obtain ⟨s,eq⟩ := tail.head
      subst xs
      exact ⟨p::u::s,List.nodup_cons.mpr ⟨hit,unique⟩,.go hp edge tail⟩

private theorem CutTrace.constant {D : α → Prop} {E : α → α → Prop} {p q xs} {label : α → β}
    (run : CutTrace D E p xs q)
    (preserves : ∀ a ∈ xs, ∀ b ∈ xs, E a b → label a = label b) : label p = label q := by
  induction run with
  | stop _ => rfl
  | @go p u _ _ _ edge _ ih =>
    exact (preserves p (by simp) u (by simp) edge).trans
      (ih (fun a ha b hb e => preserves a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) e))

private abbrev ObstructionTrace {x : Skeleton c} {side : Side} (bad : FiveLayerCutObstruction x side) :=
  CutTrace (· ∈ bad.group) (fun p q => connected (CutRaw x side) p q = true)

private def direction (forward : Bool) (q : Fin n) : Int :=
  if forward then q.val else -(q.val : Int)

private theorem mark_along_trace {x : Skeleton c} {side : Side} (bad : FiveLayerCutObstruction x side)
    (forward : Bool) {p r xs} (walk : ObstructionTrace bad p xs r) (unique : xs.Nodup) (last : port bad r)
    {previous : Site c.n} (prev : previous ∉ xs) (rowPrev : previous.z = 3) (row : p.z = 3)
    (increase : direction forward previous.q + 1 = direction forward p.q) :
    ∃ m : Fin c.n, (⟨3,m⟩ : Site c.n) ∈ bad.group ∧ port bad ⟨3,m⟩ ∧
      direction forward p.q ≤ direction forward m ∧
      ∀ w : Fin c.n, direction forward p.q ≤ direction forward w → direction forward w < direction forward m →
        (⟨3,w⟩ : Site c.n) ∈ bad.group ∧ ¬ port bad ⟨3,w⟩ := by
  have atMark (p : Site c.n) (hp : p ∈ bad.group) (row : p.z = 3) (mark : port bad p) :
      ∃ m : Fin c.n, (⟨3,m⟩ : Site c.n) ∈ bad.group ∧ port bad ⟨3,m⟩ ∧
        direction forward p.q ≤ direction forward m ∧
        ∀ w : Fin c.n, direction forward p.q ≤ direction forward w → direction forward w < direction forward m →
          (⟨3,w⟩ : Site c.n) ∈ bad.group ∧ ¬ port bad ⟨3,w⟩ := by
    have eq : p = ⟨3,p.q⟩ := by cases p; exact Site.mk.injEq .. |>.mpr ⟨row,rfl⟩
    exact ⟨p.q,eq ▸ hp,eq ▸ mark,Int.le_refl _,fun _ lo hi => by omega⟩
  induction walk generalizing previous with
  | stop hp => exact atMark _ hp row last
  | @go p q r tail hp edge walk ih =>
    by_cases mark : port bad p
    · exact atMark p hp row mark
    have hq := walk.all q (by simp)
    obtain ⟨z,step⟩ := nonport_step hp hq mark edge
    obtain ⟨noLoop,noRepeat⟩ := List.nodup_cons.mp unique
    have different : p ≠ q := fun eq => noLoop (eq.symm ▸ (by simp : q ∈ q::tail))
    have noBack : previous ≠ q := fun eq => prev (eq.symm ▸ (by simp : q ∈ p::q::tail))
    have inc : direction forward p.q + 1 = direction forward q.q := by
      have differentCol : previous.q.val ≠ q.q.val := fun e => noBack (by
        cases previous
        cases q
        exact Site.mk.injEq .. |>.mpr ⟨rowPrev.trans z.symm,Fin.ext e⟩)
      rcases step with h | h | eq
      · cases forward <;> simp [direction] at increase ⊢ <;> omega
      · cases forward <;> simp [direction] at increase ⊢ <;> omega
      · exact (different eq).elim
    obtain ⟨m,hm,markM,order,interior⟩ := ih noRepeat last noLoop row z inc
    refine ⟨m,hm,markM,by omega,fun w lo hi => ?_⟩
    by_cases eq : w = p.q
    · subst w
      have e : p = ⟨3,p.q⟩ := by cases p; exact Site.mk.injEq .. |>.mpr ⟨row,rfl⟩
      exact ⟨e ▸ hp,e ▸ mark⟩
    · have diff : direction forward w ≠ direction forward p.q := fun h => eq (Fin.ext (by
        cases forward <;> simp [direction] at h <;> omega))
      exact interior w (by omega) hi

/-- The gap separates rows two and four. On row three the division can move
    anywhere between the same marks because vertical glue meets only marks. -/
private def cutLabel (gap hole : Fin n) (p : Site n) : Bool :=
  if p.z = 3 then decide (p.q.val < hole.val) else decide (p.q.val ≤ gap.val)

private theorem labels_at_port {x : Skeleton c} {side : Side} (bad : FiveLayerCutObstruction x side)
    {a b gap hole : Fin c.n} (ag : a.val < gap.val) (gb : gap.val < b.val)
    (ah : a.val < hole.val) (hb : hole.val < b.val)
    (interior : ∀ w : Fin c.n, a.val < w.val → w.val < b.val → ¬ port bad ⟨3,w⟩)
    {p : Site c.n} (hp : port bad p) : cutLabel gap hole p = decide (p.q.val ≤ gap.val) := by
  by_cases row : p.z = 3
  · have eq : p = ⟨3,p.q⟩ := by cases p; exact Site.mk.injEq .. |>.mpr ⟨row,rfl⟩
    have outside : p.q.val ≤ a.val ∨ b.val ≤ p.q.val := Classical.byContradiction fun none => by
      have lo : a.val < p.q.val := Nat.lt_of_not_ge (fun e => none (Or.inl e))
      have hi : p.q.val < b.val := Nat.lt_of_not_ge (fun e => none (Or.inr e))
      exact interior p.q lo hi (eq ▸ hp)
    rcases outside with left | right
    · simp [cutLabel,row,show p.q.val < hole.val by omega,show p.q.val ≤ gap.val by omega]
    · simp [cutLabel,row,show ¬ p.q.val < hole.val by omega,show ¬ p.q.val ≤ gap.val by omega]
  · simp [cutLabel,row]

private theorem label_preserves_glue {x : Skeleton c} {side : Side} (bad : FiveLayerCutObstruction x side)
    {a b gap hole : Fin c.n} (ag : a.val < gap.val) (gb : gap.val < b.val)
    (ah : a.val < hole.val) (hb : hole.val < b.val)
    (interior : ∀ w : Fin c.n, a.val < w.val → w.val < b.val → ¬ port bad ⟨3,w⟩)
    (gap2 : (⟨2,gap⟩ : Site c.n) ∉ bad.group) (gap4 : (⟨4,gap⟩ : Site c.n) ∉ bad.group)
    {p q : Site c.n} (hp : p ∈ bad.group) (hq : q ∈ bad.group)
    (ph : p ≠ ⟨3,hole⟩) (qh : q ≠ ⟨3,hole⟩)
    (edge : connected (CutRaw x side) p q = true) : cutLabel gap hole p = cutLabel gap hole q := by
  rcases bond_geometry edge with ⟨col,_,cp,cq⟩ | ⟨row,adj,_,_,_,_⟩
  · rw [labels_at_port bad ag gb ah hb interior (Or.inr (Or.inl cp)),
      labels_at_port bad ag gb ah hb interior (Or.inr (Or.inl cq)),col]
  · have pLo := (bad.confined _ hp).1
    have pHi := (bad.confined _ hp).2.1
    have step := kept_step (bad.confined _ hp).2.2.1 (bad.confined _ hq).2.2.1 adj
    by_cases middle : p.z = 3
    · have hyp {r : Site c.n} (rz : r.z = 3) (rh : r ≠ ⟨3,hole⟩) : r.q.val ≠ hole.val :=
        fun e => rh (by cases r; exact Site.mk.injEq .. |>.mpr ⟨rz,Fin.ext e⟩)
      have pNe := hyp middle ph
      have qNe := hyp (row.symm.trans middle) qh
      simp only [cutLabel,middle,row.symm.trans middle,ite_true,decide_eq_decide]
      rcases step with h | h | h <;> first | omega | simp [h]
    · have off {r : Site c.n} (hr : r ∈ bad.group) (z : r.z = p.z) : r.q.val ≠ gap.val := by
        intro e
        rcases (show r.z = 2 ∨ r.z = 4 by omega) with low | top
        · have eq : r = ⟨2,gap⟩ := by cases r; exact Site.mk.injEq .. |>.mpr ⟨low,Fin.ext e⟩
          exact gap2 (eq ▸ hr)
        · have eq : r = ⟨4,gap⟩ := by cases r; exact Site.mk.injEq .. |>.mpr ⟨top,Fin.ext e⟩
          exact gap4 (eq ▸ hr)
      have pNe := off hp rfl
      have qNe := off hq row.symm
      simp only [cutLabel,middle,show q.z ≠ 3 from fun e => middle (row.trans e),ite_false,decide_eq_decide]
      rcases step with h | h | h <;> first | omega | simp [h]

/-- A support edge that crosses the shifted division always enters the side
    selected by the relative order of the gap and the landing column. -/
private theorem label_support {x : Skeleton c} {side : Side} (bad : FiveLayerCutObstruction x side)
    {a b gap hole : Fin c.n} (ag : a.val < gap.val) (gb : gap.val < b.val)
    (ah : a.val < hole.val) (hb : hole.val < b.val)
    (interior : ∀ w : Fin c.n, a.val < w.val → w.val < b.val → ¬ port bad ⟨3,w⟩)
    {p q : Site c.n} (hp : p ∈ bad.group) (hq : q ∈ bad.group) (down : lowerStep p q = true)
    (top : cutLabel gap hole p = decide (hole.val ≤ gap.val)) :
    cutLabel gap hole q = decide (hole.val ≤ gap.val) := by
  obtain ⟨col,z⟩ := Bool.and_eq_true_iff.mp down
  have same : p.q = q.q := beq_iff_eq.mp col
  have row : p.z = q.z + 1 := beq_iff_eq.mp z
  have lo := (bad.confined _ hq).1
  have hi := (bad.confined _ hp).2.1
  rcases (show q.z = 2 ∨ q.z = 3 by omega) with low | high
  · have pr : p.z = 3 := by omega
    simp only [cutLabel,pr,ite_true,decide_eq_decide] at top
    simp only [cutLabel,show q.z ≠ 3 by omega,ite_false,← same,decide_eq_decide]
    omega
  · have pr : p.z = 4 := by omega
    have eq : p = ⟨4,q.q⟩ := by cases p; exact Site.mk.injEq .. |>.mpr ⟨pr,same⟩
    rw [labels_at_port bad ag gb ah hb interior (Or.inr (Or.inr (eq ▸ hp)))]
    simpa only [cutLabel,show p.z ≠ 3 by omega,ite_false,same] using top

private structure CutSeparator {x : Skeleton c} {side : Side} (bad : FiveLayerCutObstruction x side)
    (p r : Site c.n) where
  a : Fin c.n
  b : Fin c.n
  gap : Fin c.n
  hole : Fin c.n
  ag : a.val < gap.val
  gb : gap.val < b.val
  ah : a.val < hole.val
  hb : hole.val < b.val
  interior : ∀ w : Fin c.n, a.val < w.val → w.val < b.val → ¬ port bad ⟨3,w⟩
  gap2 : (⟨2,gap⟩ : Site c.n) ∉ bad.group
  gap4 : (⟨4,gap⟩ : Site c.n) ∉ bad.group
  separates : cutLabel gap hole p ≠ cutLabel gap hole r
  falls : ((⟨3,hole⟩ : Site c.n),⟨4,hole⟩) ∈ settlement (fiveCutPrepared x side) c.H []

private theorem trace_separator (h5 : c.H ≤ 5) {x : Skeleton c} (made : SpatialMake x) {side : Side}
    (bad : FiveLayerCutObstruction x side) {p r t xs} (walk : ObstructionTrace bad p xs r)
    (unique : xs.Nodup) (hp : port bad p) (hr : port bad r) (ht : t ∈ xs) (nf : t ∉ OldFixed x side) :
    Nonempty (CutSeparator bad p r) := by
  have inG := walk.all t ht
  obtain ⟨noMark,fall⟩ := nonfixed_fall h5 bad inG nf
  have tz := nonport_row noMark
  have tEq : t = ⟨3,t.q⟩ := by cases t; exact Site.mk.injEq .. |>.mpr ⟨tz,rfl⟩
  obtain ⟨l,s,shape,front,back⟩ := walk.splitAt ht
  have halves := List.nodup_append.mp (shape ▸ unique)
  have flipped : ObstructionTrace bad t (t :: l.reverse) p := by
    simpa using front.rev (fun a b h => connected_symmetric (CutRaw x side) a b ▸ h)
  have lf : (t :: l.reverse).Nodup := by simpa using (show ((l ++ [t]).reverse).Nodup from by
    have nd := List.nodup_append.mpr ⟨halves.1,(by simp : [t].Nodup),fun a ha b hb eq =>
      halves.2.2 a ha b (List.mem_cons.mpr (Or.inl (by simpa using hb))) eq⟩
    simpa only [List.Nodup,List.pairwise_reverse,ne_comm] using nd)
  have construct {u v e₁ e₂ : Site c.n} {ys zs}
      (left : ObstructionTrace bad u ys e₁) (right : ObstructionTrace bad v zs e₂)
      (yUnique : ys.Nodup) (zUnique : zs.Nodup) (yt : t ∉ ys) (zt : t ∉ zs)
      (eMark : port bad e₁) (fMark : port bad e₂) (uz : u.z = 3) (vz : v.z = 3)
      (lt : u.q.val + 1 = t.q.val) (rt : t.q.val + 1 = v.q.val) : Nonempty (CutSeparator bad e₁ e₂) := by
    obtain ⟨a,ha,ma,al,betweenA⟩ := mark_along_trace bad false left yUnique eMark yt tz uz
      (by simp [direction]; omega)
    obtain ⟨b,hb,mb,br,betweenB⟩ := mark_along_trace bad true right zUnique fMark zt tz vz
      (by simp [direction]; omega)
    simp [direction] at al br betweenA betweenB
    have ah : a.val < t.q.val := by omega
    have hb' : t.q.val < b.val := by omega
    have interior (w : Fin c.n) (aw : a.val < w.val) (wb : w.val < b.val) : ¬ port bad ⟨3,w⟩ := by
      by_cases e : w = t.q
      · subst w
        exact tEq ▸ noMark
      · have neq : w.val ≠ t.q.val := fun k => e (Fin.ext k)
        by_cases order : w.val < t.q.val
        · exact (betweenA w (by omega) (by omega)).2
        · exact (betweenB w (by omega) (by omega)).2
    have marks (w : Fin c.n) (h : w = a ∨ w = b) : (⟨3,w⟩ : Site c.n) ∈ bad.group ∧
        (CutRaw x side ⟨3,w⟩ = .C ∨ (⟨4,w⟩ : Site c.n) ∈ bad.group) := by
      rcases h with rfl | rfl
      · exact ⟨ha,ma.resolve_left (fun no => no rfl)⟩
      · exact ⟨hb,mb.resolve_left (fun no => no rfl)⟩
    obtain ⟨gap,ag,gb,gap2⟩ := fiveCut_marked_interval_gap h5 made bad marks ah hb' fall
    have gap4 : (⟨4,gap⟩ : Site c.n) ∉ bad.group := fun roof => interior gap ag gb (Or.inr (Or.inr roof))
    have const {i j ws} (run : ObstructionTrace bad i ws j) (avoids : t ∉ ws) :
        cutLabel gap t.q i = cutLabel gap t.q j := run.constant (fun a ia b ib bond =>
      label_preserves_glue bad ag gb ah hb' interior gap2 gap4 (run.all a ia) (run.all b ib)
        (fun eq => avoids ((eq.trans tEq.symm) ▸ ia)) (fun eq => avoids ((eq.trans tEq.symm) ▸ ib)) bond)
    have le := const left yt
    have ri := const right zt
    have lval : cutLabel gap t.q u = true := by simp [cutLabel,uz,show u.q.val < t.q.val by omega]
    have rval : cutLabel gap t.q v = false := by simp [cutLabel,vz,show ¬ v.q.val < t.q.val by omega]
    exact ⟨⟨a,b,gap,t.q,ag,gb,ah,hb',interior,gap2,gap4,by rw [← le,← ri,lval,rval]; decide,fall⟩⟩
  have tails {start finish : Site c.n} {nodes} (walk : ObstructionTrace bad start nodes finish)
      (ne : start ≠ finish) : ∃ u ys, nodes = start :: u :: ys ∧
        connected (CutRaw x side) start u = true ∧ ObstructionTrace bad u (u :: ys) finish := by
    cases walk with
    | stop => exact (ne rfl).elim
    | go _ e walk => exact ⟨_,_,rfl,e,walk⟩
  obtain ⟨u,ys,lEq,eLeft,left⟩ := tails flipped (fun e => noMark (e.symm ▸ hp))
  obtain ⟨v,zs,rEq,eRight,right⟩ := tails back (fun e => noMark (e.symm ▸ hr))
  have lTail := List.cons.inj lEq |>.2
  have rTail := List.cons.inj rEq |>.2
  have un := List.nodup_cons.mp (lEq ▸ lf)
  have vn := List.nodup_cons.mp (rEq ▸ halves.2.1)
  have uL : u ∈ l := List.mem_reverse.mp (lTail.symm ▸ (by simp : u ∈ u :: ys))
  have distinct : u ≠ v := halves.2.2 u uL v (List.mem_cons_of_mem _ (rTail.symm ▸ (by simp : v ∈ v :: zs)))
  obtain ⟨uz,us⟩ := nonport_step inG (left.all u (by simp)) noMark eLeft
  obtain ⟨vz,vs⟩ := nonport_step inG (right.all v (by simp)) noMark eRight
  have ud : t ≠ u := fun eq => un.1 (eq.symm ▸ (by simp : u ∈ u::ys))
  have vd : t ≠ v := fun eq => vn.1 (eq.symm ▸ (by simp : v ∈ v::zs))
  have uv : u.q.val ≠ v.q.val := fun eq => distinct (by
    cases u
    cases v
    exact Site.mk.injEq .. |>.mpr ⟨uz.trans vz.symm,Fin.ext eq⟩)
  have us' := us.imp_right (fun h => h.resolve_right ud)
  have vs' := vs.imp_right (fun h => h.resolve_right vd)
  rcases us' with uR | uL <;> rcases vs' with vR | vL
  · omega
  · obtain ⟨sep⟩ := construct right left vn.2 un.2 vn.1 un.1 hr hp vz uz vL uR
    exact ⟨⟨sep.a,sep.b,sep.gap,sep.hole,sep.ag,sep.gb,sep.ah,sep.hb,sep.interior,
      sep.gap2,sep.gap4,Ne.symm sep.separates,sep.falls⟩⟩
  · exact construct left right un.2 vn.2 un.1 vn.1 hp hr uz vz uL vR
  · omega

private theorem adhesion_trace (raw : Raw n Role) (height : Nat) {g : Group n}
    (hg : g ∈ adhesionGroups raw height) {p q : Site n} (hp : p ∈ g) (hq : q ∈ g) :
    ∃ xs, xs.Nodup ∧ CutTrace (· ∈ g) (fun a b => connected raw a b = true) p xs q := by
  have restrict {a : Site n} (path : ConnectedIn (occupied raw height) (connected raw) a q) :
      ConnectedIn g (connected raw) a q := by
    induction path with
    | @seed b _ eq => exact .seed ((show b = q from of_decide_eq_true eq) ▸ hq) eq
    | step live edge tail ih => exact .step (adhesionGroups_closed raw height hg hq (.step live edge tail)) edge ih
  exact simple_trace (restrict (adhesionGroups_connectedIn raw height hg hp hq))

private theorem fixed_read_origin {x : Skeleton c} {side : Side} {p : Site c.n} (hp : p ∈ OldFixed x side) :
    p ∈ occupied (fiveCutPrepared x side) c.H ∧ fiveCutPrepared x side p = CutRaw x side p := by
  obtain ⟨g,hg,mem⟩ := List.mem_flatten.mp hp
  have pair := settlement_keeps_fixed (fiveCutPrepared x side) c.H [] hg mem
  exact ⟨settlement_preserves_occupied_source _ _ pair,identity_value pair⟩

private theorem support_contact {f g : Group n} (edge : supports f g = true) :
    ∃ p ∈ f, ∃ q ∈ g, lowerStep p q = true := by
  obtain ⟨p,hp,step⟩ := List.any_eq_true.mp edge
  obtain ⟨q,hq,down⟩ := List.any_eq_true.mp step
  exact ⟨p,hp,q,hq,down⟩

private theorem receiving_port {x : Skeleton c} {side : Side} (bad : FiveLayerCutObstruction x side)
    {p q : Site c.n} (hp : p ∈ bad.group) (down : lowerStep p q = true) : port bad q := by
  by_cases row : q.z = 3
  · obtain ⟨cols,levels⟩ := Bool.and_eq_true_iff.mp down
    have up := beq_iff_eq.mp levels
    have z : p.z = 4 := by omega
    have eq : p = ⟨4,q.q⟩ := by cases p; exact Site.mk.injEq .. |>.mpr ⟨z,beq_iff_eq.mp cols⟩
    exact Or.inr (Or.inr (eq ▸ hp))
  · exact Or.inl row

/-- At height at most five, one settlement after a true half-cut of a
    manufacturable shape is already stable. -/
theorem general_five_layer_cut_stable (c : Config) (h5 : c.H ≤ 5) (x : Skeleton c)
    (made : SpatialMake x) (side : Side) : Stable (cut spatial x side) := by
  apply Classical.byContradiction
  intro unstable
  obtain ⟨bad⟩ := general_five_layer_cut_obstruction h5 x made side unstable
  let raw := fiveCutPrepared x side
  let fixed := stationaryGroups (adhesionGroups raw c.H)
  let closed := fun family : List (Group c.n) => family ≠ [] ∧
    (∀ f ∈ family, f ∈ fixed ∧ ∀ p ∈ f, p ∈ bad.group) ∧
    ∀ f ∈ family, ∃ g ∈ family, f ≠ g ∧ supports f g = true
  obtain ⟨family,⟨nonempty,inside,next⟩,minimal⟩ := minimum_list closed bad.fixedSupports
  obtain ⟨seed,hs⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨f,hf,_,sf⟩ := next seed hs
  obtain ⟨g,hg,fg,fgEdge⟩ := next f hf
  obtain ⟨s,sSeed,p,pf,sp⟩ := support_contact sf
  obtain ⟨u,uf,r,rg,ur⟩ := support_contact fgEdge
  have pm := (inside f hf).2 p pf
  have rm := (inside g hg).2 r rg
  have pp := receiving_port bad ((inside seed hs).2 s sSeed) sp
  have rp := receiving_port bad ((inside f hf).2 u uf) ur
  obtain ⟨xs,unique,path⟩ := adhesion_trace (CutRaw x side) c.H bad.maximal pm rm
  have rwOld {a b : Site c.n} (af : a ∈ OldFixed x side) (bf : b ∈ OldFixed x side) :
      connected (CutRaw x side) a b = connected raw a b := by
    have ar := (fixed_read_origin af).2
    have br := (fixed_read_origin bf).2
    simp only [connected,← ar,← br,raw]
  have existsNonfixed : ∃ t ∈ xs, t ∉ OldFixed x side := by
    apply Classical.byContradiction
    intro none
    have allFixed (v : Site c.n) (hv : v ∈ xs) : v ∈ OldFixed x side :=
      Classical.byContradiction (fun nf => none ⟨v,hv,nf⟩)
    have fOld := stationaryGroups_subset _ (inside f hf).1
    have oldSame : decide (p ∈ f) = decide (r ∈ f) := path.constant (label := fun v => decide (v ∈ f)) (fun a ha b hb bond => by
      have ab : connected raw a b = true := (rwOld (allFixed a ha) (allFixed b hb)).symm.trans bond
      have aliveA := (fixed_read_origin (allFixed a ha)).1
      have aliveB := (fixed_read_origin (allFixed b hb)).1
      have ab' := connected_symmetric raw a b ▸ ab
      simp only [decide_eq_decide]
      exact ⟨fun ha => adhesionGroups_closed raw c.H fOld ha (.step aliveB ab' (.seed aliveA (by simp))),
        fun hb => adhesionGroups_closed raw c.H fOld hb (.step aliveA ab (.seed aliveB (by simp)))⟩)
    have rf : r ∈ f := of_decide_eq_true (oldSame.symm.trans (decide_eq_true pf))
    exact fg (adhesionGroups_eq_of_shared raw c.H fOld (stationaryGroups_subset _ (inside g hg).1) rf rg)
  obtain ⟨t,ht,nf⟩ := existsNonfixed
  obtain ⟨sep⟩ := trace_separator h5 made bad path unique pp rp ht nf
  let label := cutLabel sep.gap sep.hole
  let sink := decide (sep.hole.val ≤ sep.gap.val)
  have labelConst (a : Group c.n) (ha : a ∈ family) {i j : Site c.n} (hi : i ∈ a) (hj : j ∈ a) :
      label i = label j := by
    have ⟨af,aIn⟩ := inside a ha
    obtain ⟨ws,_,oldPath⟩ := adhesion_trace raw c.H (stationaryGroups_subset _ af) hi hj
    exact oldPath.constant (fun i mi j mj edge => by
      have iA := oldPath.all i mi
      have jA := oldPath.all j mj
      have iF : i ∈ OldFixed x side := List.mem_flatten.mpr ⟨a,af,iA⟩
      have jF : j ∈ OldFixed x side := List.mem_flatten.mpr ⟨a,af,jA⟩
      have avoids {v : Site c.n} (hv : v ∈ OldFixed x side) : v ≠ ⟨3,sep.hole⟩ := by
        intro eq
        obtain ⟨group,hGroup,hMem⟩ := List.mem_flatten.mp (eq ▸ hv)
        have read := settlement_keeps_fixed raw c.H [] hGroup hMem
        have impossible : (3 : Nat) = 4 := congrArg Site.z (settlement_unique_origin raw c.H [] read sep.falls)
        omega
      exact label_preserves_glue bad sep.ag sep.gb sep.ah sep.hb sep.interior sep.gap2 sep.gap4
        (aIn i iA) (aIn j jA) (avoids iF) (avoids jF) ((rwOld iF jF).trans edge))
  let keep := fun a : Group c.n => a.any (fun i => label i == sink)
  let subset := family.filter keep
  have member (a : Group c.n) : a ∈ subset ↔ a ∈ family ∧ ∃ i ∈ a, label i = sink := by
    simp [subset,keep,List.any_eq_true]
  have keepLabel (a : Group c.n) (ha : a ∈ family) {v : Site c.n} (hv : v ∈ a) :
      keep a = (label v == sink) := by
    cases h : label v == sink
    · apply Bool.eq_false_iff.mpr
      intro hit
      obtain ⟨i,hi,e⟩ := List.any_eq_true.mp hit
      exact Bool.noConfusion (h.symm.trans ((congrArg (· == sink) (labelConst a ha hv hi)).trans e))
    · exact List.any_eq_true.mpr ⟨v,hv,h⟩
  have apart : keep f ≠ keep g := by
    have separated : label p ≠ label r := sep.separates
    rw [keepLabel f hf pf,keepLabel g hg rg]
    cases sink <;> cases hp : label p <;> cases hr : label r <;> simp_all
  have keptOut : (∃ a ∈ family, keep a = true) ∧ (∃ a ∈ family, keep a = false) := by
    cases e : keep f <;> cases d : keep g
    · exact (apart (e.trans d.symm)).elim
    · exact ⟨⟨g,hg,d⟩,⟨f,hf,e⟩⟩
    · exact ⟨⟨f,hf,e⟩,⟨g,hg,d⟩⟩
    · exact (apart (e.trans d.symm)).elim
  obtain ⟨⟨kept,hKept,keeps⟩,⟨lost,hLost,drops⟩⟩ := keptOut
  have hit : kept ∈ subset := List.mem_filter.mpr ⟨hKept,keeps⟩
  have allClosed : closed subset := by
    refine ⟨fun zero => by simp [zero] at hit,fun a ha => inside a ((member a).1 ha).1,?_⟩
    intro a ha
    obtain ⟨aFamily,i,ia,tag⟩ := (member a).1 ha
    obtain ⟨b,bFamily,ab,edge⟩ := next a aFamily
    obtain ⟨j,ja,k,kb,down⟩ := support_contact edge
    have jTag := (labelConst a aFamily ja ia).trans tag
    have kTag := label_support bad sep.ag sep.gb sep.ah sep.hb sep.interior
      ((inside a aFamily).2 j ja) ((inside b bFamily).2 k kb) down jTag
    exact ⟨b,(member b).2 ⟨bFamily,k,kb,kTag⟩,ab,edge⟩
  have smaller : subset.length < family.length := List.length_filter_lt_length_iff_exists.mpr
    ⟨lost,hLost,by simp [drops]⟩
  exact (Nat.not_lt_of_ge (minimal subset allClosed)) smaller

/-- The same stability guarantee for the erased output of a labeled half-cut. -/
theorem general_five_layer_cut_stable_of_make (c : Config) (h5 : c.H ≤ 5) (x : Shape c)
    (made : Make x) (side : Side) : Stable (erase (cut labeled x side)) := by
  rw [erase_cut]
  exact general_five_layer_cut_stable c h5 (erase x) ((make_iff_spatialMake x).mp made) side

end TMAM
