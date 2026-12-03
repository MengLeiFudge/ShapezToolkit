import TMAM.SixFiveSwap

namespace TMAM

private def cutCenter65 : Side → Fin 6
  | .front => 1
  | .back => 4

private theorem cut_line_geometry65 (side : Side) :
    (∀ a b : Fin 6, side.keeps a = true → side.keeps b = true → a ≠ b →
      ringAdjacent a b ≠ true →
      ringAdjacent a (cutCenter65 side) = true ∧
      (∀ q : Fin 6, side.keeps q = true → ringAdjacent b q = true → q = cutCenter65 side) ∧
      (∀ q : Fin 6, side.keeps q = true → q ≠ a → q ≠ b →
        ringAdjacent q a = true ∧ ringAdjacent q b = true)) ∧
    (∀ a b d : Fin 6, side.keeps a = true → side.keeps b = true → side.keeps d = true →
      a ≠ b → d ≠ b → ringAdjacent a b ≠ true → ringAdjacent d b ≠ true → a = d) := by
  have direct : ∀ a b : Fin 6, side.keeps a = true → side.keeps b = true → a ≠ b →
      ringAdjacent a b ≠ true → ringAdjacent a (cutCenter65 side) = true := by cases side <;> decide +kernel
  have neighbor : ∀ a b q : Fin 6, side.keeps a = true → side.keeps b = true → a ≠ b →
      ringAdjacent a b ≠ true → side.keeps q = true → ringAdjacent b q = true → q = cutCenter65 side := by
    cases side <;> decide +kernel
  have third : ∀ a b q : Fin 6, side.keeps a = true → side.keeps b = true → a ≠ b →
      ringAdjacent a b ≠ true → side.keeps q = true → q ≠ a → q ≠ b →
        ringAdjacent q a = true ∧ ringAdjacent q b = true := by cases side <;> decide +kernel
  refine ⟨fun a b ha hb ne far => ⟨direct a b ha hb ne far, fun q => neighbor a b q ha hb ne far,
    fun q => third a b q ha hb ne far⟩, ?_⟩
  cases side <;> decide +kernel

private theorem cross_cut_feed65 (x : Skeleton sixFive) (rules : A x) (side : Side) :
    let raw := Grid.raw Role.empty (sixFiveCutFeed x side)
    (∀ p ∈ occupied raw 5, side.keeps p.q = true) ∧
      (∀ q, raw ⟨1,q⟩ = .C → raw ⟨0,q⟩ ≠ .empty) := by
  let before := Grid.raw Role.empty x
  let kept : Raw 6 Role := fun p => if side.keeps p.q then before p else .empty
  let fusion := fusionGroups before 5
  let raw := Grid.raw Role.empty (sixFiveCutFeed x side)
  have reads (p : Site 6) (fit : p.z < 5) : raw p = removeBroken kept fusion p := by
    change (if h : p.z < 5 then removeBroken kept fusion ⟨p.z,p.q⟩ else .empty) = _
    rw [dite_eq_left fit]
  have original (p : Site 6) (fit : p.z < 5) (live : raw p ≠ .empty) :
      side.keeps p.q = true ∧ raw p = before p := by
    have same := ((removeBroken_eq_or_empty kept fusion p).resolve_right (fun h => live ((reads p fit).trans h)))
    cases keep : side.keeps p.q
    · exact (live ((reads p fit).trans (same.trans (by simp [kept, keep])))).elim
    · exact ⟨rfl,(reads p fit).trans (same.trans (by simp [kept, keep]))⟩
  refine ⟨fun p hp => (original p ((occupied_iff _ _ _).mp hp).1 ((occupied_iff _ _ _).mp hp).2).1, ?_⟩
  intro q crystal
  change raw ⟨1,q⟩ = .C at crystal
  change raw ⟨0,q⟩ ≠ .empty
  have ⟨keep, same⟩ := original ⟨1,q⟩ (by change 1 < 5; decide) (by rw [crystal]; decide)
  have top := same.symm.trans crystal
  have floor : before ⟨0,q⟩ ≠ .empty := by
    intro gap
    obtain ⟨t,lt,ordinary,_⟩ := ((admissible_iff_column_rules x).mp rules).2.2.1 1 (by decide) q top (by decide) gap
    have zero : t = 0 := by omega
    subst t
    exact Role.noConfusion (gap.symm.trans ordinary)
  rw [reads ⟨0,q⟩ (by change 0 < 5; decide)]
  by_cases c : before ⟨0,q⟩ = .C
  · intro empty
    unfold removeBroken at empty
    split at empty
    · rename_i hit
      obtain ⟨g,hg,inside⟩ := List.any_eq_true.mp hit
      have edge : fused before ⟨1,q⟩ ⟨0,q⟩ = true := by simp [fused, connected, c, top]
      have covered := fusionGroups_closed_at_edge before 5 (List.mem_filter.mp hg).1
        (by simpa using inside) (by decide : 1 < 5) edge
      have erased : removeBroken kept fusion ⟨1,q⟩ = .empty := by
        unfold removeBroken
        rw [ite_eq_left (List.any_eq_true.mpr ⟨g,hg,by simpa using covered⟩)]
      exact Role.noConfusion (crystal.symm.trans ((reads ⟨1,q⟩ (by change 1 < 5; decide)).trans erased))
    · exact floor (by simpa [kept,keep] using empty)
  · rw [removeBroken_eq_of_not_member kept fusion _ (fun g hg hp =>
      c (fusionGroups_sites_crystal before 5 hg hp))]
    simpa [kept,keep] using floor

private theorem ordinary_bond65 {raw : Raw 6 Role} {p q : Site 6}
    (pKind : raw p = .N ∨ raw p = .C) (qKind : raw q = .N ∨ raw q = .C)
    (row : p.z = q.z) (adj : ringAdjacent p.q q.q = true) : connected raw p q = true := by
  rcases pKind with h | h <;> rcases qKind with j | j <;> simp [connected,h,j,row,adj]

/-- A closed stationary family confined above row one contains the outer frame and inner block. -/
private theorem cut_frame65 (raw : Raw 6 Role) (side : Side) (U : Group 6 → Prop)
    (someMember : ∃ g, U g) (groups : ∀ g, U g → g ∈ adhesionGroups raw 5)
    (region : ∀ g, U g → ∀ p ∈ g, 2 ≤ p.z ∧ p.z < 5 ∧ side.keeps p.q = true ∧ (raw p = .N ∨ raw p = .C))
    (next : ∀ g, U g → ∃ h, U h ∧ supportEdge g h = true) :
    ∃ f b w, U f ∧ U b ∧ f ≠ b ∧ side.keeps w = true ∧
      (⟨4,cutCenter65 side⟩ : Site 6) ∈ f ∧ (⟨2,w⟩ : Site 6) ∈ f ∧
      (⟨4,w⟩ : Site 6) ∈ f ∧ (⟨3,w⟩ : Site 6) ∈ b ∧
      ∃ a, (⟨3,a⟩ : Site 6) ∈ f ∧ a ≠ w ∧ ringAdjacent a w ≠ true := by
  have share {g h : Group 6} (hg : U g) (hh : U h) {p : Site 6} (gp : p ∈ g) (hp : p ∈ h) : g = h :=
    adhesionGroups_eq_of_shared raw 5 (groups _ hg) (groups _ hh) gp hp
  have near {g h : Group 6} (hg : U g) (hh : U h) {p q : Site 6}
      (gp : p ∈ g) (hq : q ∈ h) (same : p.z = q.z) (adj : ringAdjacent p.q q.q = true) : g = h := by
    have link := ordinary_bond65 (region _ hg _ gp).2.2.2 (region _ hh _ hq).2.2.2 same adj
    exact share hg hh gp (adhesionGroups_closed raw 5 (groups _ hh) hq
      (.step (adhesionGroups_occupied _ _ (groups _ hg) gp) link
        (.seed (adhesionGroups_occupied _ _ (groups _ hh) hq) (by simp))))
  let Cross (g : Group 6) (z : Nat) := ∃ q : Fin 6, (⟨z,q⟩ : Site 6) ∈ g ∧ (⟨z+1,q⟩ : Site 6) ∈ g
  have cross {g : Group 6} (hg : U g) {p q : Site 6} (hp : p ∈ g) (hq : q ∈ g) {z : Nat}
      (low : p.z ≤ z) (high : z < q.z) : Cross g z := by
    obtain ⟨w,l,r,_,_⟩ := adhesionGroup_crosses_level raw 5 z (groups _ hg) hp hq low high
    exact ⟨w,l,r⟩
  have contact {g h : Group 6} (hg : U g) (hh : U h) (edge : supportEdge g h = true) :
      ∃ z : Nat, (z = 2 ∨ z = 3) ∧ ∃ q : Fin 6, (⟨z+1,q⟩ : Site 6) ∈ g ∧ (⟨z,q⟩ : Site 6) ∈ h := by
    obtain ⟨p,hp,ps⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp edge).2
    obtain ⟨q,hq,pq⟩ := List.any_eq_true.mp ps
    have ⟨col,row⟩ := Bool.and_eq_true_iff.mp pq
    have eq : p = ⟨q.z+1,q.q⟩ := by cases p; exact Site.mk.injEq .. |>.mpr ⟨beq_iff_eq.mp row,beq_iff_eq.mp col⟩
    have pHigh := (region _ hg _ hp).2.1
    have qLow := (region _ hh _ hq).1
    have step := beq_iff_eq.mp row
    exact ⟨q.z,by omega,q.q,eq ▸ hp,by cases q; exact hq⟩
  have neEdge {a b : Group 6} (e : supportEdge a b = true) : a ≠ b := bne_iff_ne.mp (Bool.and_eq_true_iff.mp e).1
  have unique {g h a b : Group 6} (hg : U g) (hh : U h) (ha : U a) (hb : U b) (apart : a ≠ b)
      {z : Nat} {q : Fin 6} (p : (⟨z+1,q⟩ : Site 6) ∈ a) (r : (⟨z,q⟩ : Site 6) ∈ b)
      (cg : Cross g z) (ch : Cross h z) : g = h := by
    obtain ⟨u,ul,uh⟩ := cg
    obtain ⟨v,vl,vh⟩ := ch
    by_cases eq : u = v
    · subst v; exact share hg hh ul vl
    by_cases adj : ringAdjacent u v = true
    · exact near hg hh ul vl rfl adj
    have uq : q ≠ u := by rintro rfl; exact apart ((share ha hg p uh).trans (share hb hg r ul).symm)
    have vq : q ≠ v := by rintro rfl; exact apart ((share ha hh p vh).trans (share hb hh r vl).symm)
    have third := (cut_line_geometry65 side).1 u v (region _ hg _ ul).2.2.1
      (region _ hh _ vl).2.2.1 eq adj |>.2.2 q (region _ hb _ r).2.2.1 uq vq
    exact (near hb hg r ul rfl third.1).symm.trans (near hb hh r vl rfl third.2)
  have lowContact : ∃ a g q, U a ∧ U g ∧ a ≠ g ∧ (⟨3,q⟩ : Site 6) ∈ a ∧ (⟨2,q⟩ : Site 6) ∈ g := by
    by_cases has : ∃ a g q, U a ∧ U g ∧ a ≠ g ∧ (⟨3,q⟩ : Site 6) ∈ a ∧ (⟨2,q⟩ : Site 6) ∈ g
    · exact has
    · have high {g h : Group 6} (hg : U g) (hh : U h) (e : supportEdge g h = true) :
          ∃ q : Fin 6, (⟨4,q⟩ : Site 6) ∈ g ∧ (⟨3,q⟩ : Site 6) ∈ h := by
        obtain ⟨z,rows,q,p,r⟩ := contact hg hh e
        rcases rows with rfl | rfl
        · exact (has ⟨g,h,q,hg,hh,neEdge e,p,r⟩).elim
        · exact ⟨q,p,r⟩
      obtain ⟨a,ha⟩ := someMember
      obtain ⟨g,hg,ag⟩ := next a ha
      obtain ⟨h,hh,gh⟩ := next g hg
      obtain ⟨j,hj,hjEdge⟩ := next h hh
      obtain ⟨_,_,g3⟩ := high ha hg ag
      obtain ⟨_,g4,h3⟩ := high hg hh gh
      obtain ⟨_,h4,_⟩ := high hh hj hjEdge
      exact (neEdge gh (unique hg hh hg hh (neEdge gh) g4 h3 (cross hg g3 g4 (by change 3 ≤ 3; decide) (by change 3 < 4; decide))
        (cross hh h3 h4 (by change 3 ≤ 3; decide) (by change 3 < 4; decide)))).elim
  obtain ⟨a,f,t,ha,hf,af,a3,f2⟩ := lowContact
  have bottomCross {g : Group 6} (hg : U g) {q : Fin 6} (p : (⟨2,q⟩ : Site 6) ∈ g) : Cross g 2 := by
    obtain ⟨h,hh,e⟩ := next g hg
    obtain ⟨z,rows,_,above,_⟩ := contact hg hh e
    exact cross hg p above (by change 2 ≤ 2; decide) (by change 2 < z + 1; omega)
  have bottomUnique {g : Group 6} (hg : U g) {q : Fin 6} (p : (⟨2,q⟩ : Site 6) ∈ g) : g = f :=
    unique hg hf ha hf af a3 f2 (bottomCross hg p) (bottomCross hf f2)
  obtain ⟨b,hb,fb⟩ := next f hf
  obtain ⟨z,rows,w,top,inner⟩ := contact hf hb fb
  have high : z = 3 := rows.resolve_left (fun h => by subst z; exact neEdge fb (bottomUnique hb inner).symm)
  subst z
  obtain ⟨h,hh,bh⟩ := next b hb
  obtain ⟨z,rows,v,bTop,hLow⟩ := contact hb hh bh
  have low : z = 2 := rows.resolve_right (fun e => by
    subst z
    exact neEdge fb (unique hf hb hf hb (neEdge fb) top inner
      (cross hf f2 top (by change 2 ≤ 3; decide) (by change 3 < 4; decide))
      (cross hb inner bTop (by change 3 ≤ 3; decide) (by change 3 < 4; decide))))
  subst z
  have bottom : (⟨2,v⟩ : Site 6) ∈ f := bottomUnique hh hLow ▸ hLow
  obtain ⟨u,_,u3⟩ := cross hf bottom top (z := 2) (by change 2 ≤ 2; decide) (by change 2 < 4; decide)
  have apart {q : Fin 6} (g3 : (⟨3,u⟩ : Site 6) ∈ f) (b3 : (⟨3,q⟩ : Site 6) ∈ b) :
      u ≠ q ∧ ringAdjacent u q ≠ true := by
    refine ⟨fun eq => ?_,fun edge => neEdge fb (near hf hb g3 b3 rfl edge)⟩
    subst q; exact neEdge fb (share hf hb g3 b3)
  have inU := (region _ hf _ u3).2.2.1
  have inW := (region _ hb _ inner).2.2.1
  have inV := (region _ hb _ bTop).2.2.1
  have uw := apart u3 inner
  have uv := apart u3 bTop
  have vw : v = w := (cut_line_geometry65 side).2 v u w inV inU inW uv.1.symm uw.1.symm
    (by rw [show ringAdjacent v u = ringAdjacent u v by simp [ringAdjacent,Bool.or_comm]]; exact uv.2)
    (by rw [show ringAdjacent w u = ringAdjacent u w by simp [ringAdjacent,Bool.or_comm]]; exact uw.2)
  subst v
  obtain ⟨d,d3,d4⟩ := cross hf bottom top (z := 3) (by change 2 ≤ 3; decide) (by change 3 < 4; decide)
  have dw : d ≠ w := fun eq => by subst d; exact neEdge fb (share hf hb d3 inner)
  have dAdj : ringAdjacent d w ≠ true := fun e => neEdge fb (near hf hb d3 inner rfl e)
  have path := adhesionGroups_connectedIn raw 5 (groups _ hf) top d4
  have mid : (⟨4,cutCenter65 side⟩ : Site 6) ∈ f := by
    cases path with
    | seed _ eq => exact (dw (congrArg Site.q (of_decide_eq_true eq)).symm).elim
    | @step _ p _ edge tail =>
      have mem := adhesionGroups_closed raw 5 (groups _ hf) d4 tail
      have lim := region _ hf _ mem
      change connected raw ⟨4,w⟩ p = true at edge
      simp only [connected, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at edge
      rcases edge with ⟨⟨_,col⟩,row | row⟩ | ⟨⟨_,row⟩,adj⟩
      · change 4 + 1 = p.z at row
        have cap := lim.2.1
        omega
      · change p.z + 1 = 4 at row
        have z3 : p.z = 3 := by omega
        have eq : p = ⟨3,w⟩ := by cases p; exact Site.mk.injEq .. |>.mpr ⟨z3,col.symm⟩
        exact (neEdge fb (share hf hb (eq ▸ mem) inner)).elim
      · have col := ((cut_line_geometry65 side).1 d w (region _ hf _ d3).2.2.1 inW dw dAdj).2.1 p.q lim.2.2.1 adj
        have eq : p = ⟨4,cutCenter65 side⟩ := by cases p; exact Site.mk.injEq .. |>.mpr ⟨row.symm,col⟩
        exact eq ▸ mem
  exact ⟨f,b,w,hf,hb,neEdge fb,inW,mid,bottom,top,inner,u,u3,uw.1,uw.2⟩

private theorem cut_feed_stable65 (feed : Skeleton sixFive) (side : Side)
    (inside : ∀ p ∈ occupied (Grid.raw .empty feed) 5, side.keeps p.q = true)
    (foot : ∀ q, Grid.raw .empty feed ⟨1,q⟩ = .C → Grid.raw .empty feed ⟨0,q⟩ ≠ .empty) :
    Stable (spatialF feed) := by
  let raw := Grid.raw Role.empty feed
  let after := Grid.raw Role.empty (spatialF feed)
  let fixed := stationaryGroups (adhesionGroups raw 5)
  apply spatialF_stable_of_fixed_group_support65
  dsimp only
  intro g hg hasFixed
  by_cases supported : touchesGround g = true ∨
      ∃ h ∈ adhesionGroups after 5, g ≠ h ∧ supports g h = true
  · exact supported
  exfalso
  have ground {p : Site 6} (hp : p ∈ g) : p.z ≠ 0 := fun zero =>
    supported (.inl (List.any_eq_true.mpr ⟨p,hp,beq_iff_eq.mpr zero⟩))
  have closed {p q : Site 6} (hp : p ∈ g) (hq : q ∈ occupied after 5)
      (step : lowerStep p q = true) : q ∈ g := by
    obtain ⟨h,hh,hmem⟩ := adhesionGroups_cover after 5 hq
    by_cases eq : g = h
    · exact eq.symm ▸ hmem
    · exact (supported (.inr ⟨h,hh,eq,List.any_eq_true.mpr ⟨p,hp,List.any_eq_true.mpr ⟨q,hmem,step⟩⟩⟩)).elim
  have fixedValue {h : Group 6} (hh : h ∈ fixed) {p : Site 6} (hp : p ∈ h) :
      p ∈ occupied after 5 ∧ after p = raw p :=
    spatialF_fixed_site feed (List.mem_flatten.mpr ⟨h,hh,hp⟩)
  have whole {h : Group 6} (hh : h ∈ fixed) {p : Site 6} (hp : p ∈ h) (pg : p ∈ g) :
      ∀ q ∈ h, q ∈ g := by
    intro q hq
    apply adhesionGroups_closed after 5 hg pg
    have hh' := stationaryGroups_subset _ hh
    have path := adhesionGroups_connectedIn raw 5 hh' hq hp
    change Reaches _ _ _ q at path
    induction path with
    | seed _ done => exact .seed (fixedValue hh hq).1 done
    | @step u v uLive bond tail ih =>
      have hv := adhesionGroups_closed raw 5 hh' hq
        (.step (reaches_domain tail) (connected_symmetric raw u v ▸ bond) (.seed uLive (by simp)))
      exact .step (fixedValue hh hq).1
        (by simpa only [connected,(fixedValue hh hq).2,(fixedValue hh hv).2] using bond) (ih hv)
  let U (h : Group 6) := h ∈ fixed ∧ ∀ p ∈ h, p ∈ g
  have existsU : ∃ h, U h := by
    obtain ⟨p,pg,pf⟩ := hasFixed
    obtain ⟨h,hh,hp⟩ := List.mem_flatten.mp pf
    exact ⟨h,hh,whole hh hp pg⟩
  have groups (h : Group 6) (hh : U h) := stationaryGroups_subset _ hh.1
  have next (h : Group 6) (hh : U h) : ∃ j, U j ∧ supportEdge h j = true := by
    rcases stationaryGroups_supported _ hh.1 with floor | ⟨j,hj,ne,edge⟩
    · obtain ⟨p,hp,z⟩ := List.any_eq_true.mp floor
      exact (ground (hh.2 p hp) (beq_iff_eq.mp z)).elim
    · obtain ⟨p,hp,s⟩ := List.any_eq_true.mp edge
      obtain ⟨q,hq,pq⟩ := List.any_eq_true.mp s
      have qg := closed (hh.2 p hp) (fixedValue hj hq).1 pq
      exact ⟨j,⟨hj,whole hj hq qg⟩,Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr ne,edge⟩⟩
  have region (h : Group 6) (hh : U h) (p : Site 6) (hp : p ∈ h) :
      2 ≤ p.z ∧ p.z < 5 ∧ side.keeps p.q = true ∧ (raw p = .N ∨ raw p = .C) := by
    have old := adhesionGroups_occupied raw 5 (groups h hh) hp
    have pg := hh.2 p hp
    have ⟨within,live⟩ := (occupied_iff _ _ _).mp old
    refine ⟨?_,within,inside p old,?_⟩
    · by_cases row : p.z ≤ 1
      · by_cases tall : ∃ q ∈ h, 1 < q.z
        · obtain ⟨q,hq,hi⟩ := tall
          obtain ⟨c,h1,_,crystal,_⟩ := adhesionGroup_crosses_level raw 5 1 (groups h hh) hp hq row hi
          have bottom : (⟨0,c⟩ : Site 6) ∈ occupied raw 5 := (occupied_iff _ _ _).mpr ⟨by change 0 < 5; decide,foot c crystal⟩
          obtain ⟨j,hj,base⟩ := adhesionGroups_cover raw 5 bottom
          have fj := stationaryGroups_ground (adhesionGroups raw 5) hj (List.any_eq_true.mpr ⟨_,base,rfl⟩)
          exact (ground (closed (hh.2 _ h1) (fixedValue fj base).1 (by simp [lowerStep])) rfl).elim
        · obtain ⟨j,hj,edge⟩ := next h hh
          obtain ⟨a,ha,c⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp edge).2
          obtain ⟨b,hb,down⟩ := List.any_eq_true.mp c
          have lea : a.z ≤ 1 := Nat.le_of_not_gt (fun gt => tall ⟨a,ha,gt⟩)
          have ab := beq_iff_eq.mp (Bool.and_eq_true_iff.mp down).2
          exact (ground (hj.2 b hb) (by omega)).elim
      · omega
    · cases role : raw p with
      | empty => exact (live role).elim
      | N => exact .inl rfl
      | C => exact .inr rfl
      | P =>
        have atPin := (fixedValue hh.1 hp).2.trans role
        let below : Site 6 := {p with z := p.z - 1}
        have pins := List.all_eq_true.mp (spatialF_supported_pins feed) p (fixedValue hh.1 hp).1
        change (after p != .P || p.z == 0 || after below != .empty) = true at pins
        have solid : after below ≠ .empty := by simpa [atPin,ground pg] using pins
        have liveBelow : below ∈ occupied after 5 := (occupied_iff _ _ _).mpr ⟨by dsimp [below]; omega,solid⟩
        have step : lowerStep p below = true := by simp [lowerStep,below]; have := ground pg; omega
        have same := pin_connectedIn_eq after _ atPin (adhesionGroups_connectedIn after 5 hg pg (closed pg liveBelow step))
        exact False.elim (by have eq := congrArg Site.z same; dsimp [below] at eq; have := ground pg; omega)
  obtain ⟨f,b,w,hf,hb,apart,inW,roof,bottom,top,inner,a,spine,diff,far⟩ := cut_frame65 raw side U existsU groups region next
  let mid := cutCenter65 side
  have inA := (region f hf _ spine).2.2.1
  obtain ⟨aMid,wNeighbor,_⟩ := (cut_line_geometry65 side).1 a w inA inW diff far
  have midW : ringAdjacent mid w = true := by
    have test : ∀ a b : Fin 6, side.keeps a = true → side.keeps b = true → a ≠ b →
        ringAdjacent a b ≠ true → ringAdjacent (cutCenter65 side) b = true := by cases side <;> decide +kernel
    exact test a w inA inW diff far
  have midNotOrdinary (kind : raw ⟨3,mid⟩ = .N ∨ raw ⟨3,mid⟩ = .C) : False := by
    have active : (⟨3,mid⟩ : Site 6) ∈ occupied raw 5 := (occupied_iff _ _ _).mpr
      ⟨by change 3 < 5; decide, by rcases kind with e | e <;> simp [e]⟩
    have bind {j : Group 6} (hj : U j) {q : Fin 6} (hq : (⟨3,q⟩ : Site 6) ∈ j)
        (adj : ringAdjacent mid q = true) : (⟨3,mid⟩ : Site 6) ∈ j := by
      apply adhesionGroups_closed raw 5 (groups j hj) hq
      exact .step active (ordinary_bond65 kind (region j hj _ hq).2.2.2 rfl adj)
        (.seed (adhesionGroups_occupied _ _ (groups j hj) hq) (by simp))
    have midA : ringAdjacent mid a = true := by simpa [ringAdjacent,Bool.or_comm] using aMid
    exact apart (adhesionGroups_eq_of_shared raw 5 (groups f hf) (groups b hb)
      (bind hf spine midA) (bind hb inner midW))
  have midOut (kind : after ⟨3,mid⟩ = .N ∨ after ⟨3,mid⟩ = .C) : False := by
    have active : (⟨3,mid⟩ : Site 6) ∈ occupied after 5 := (occupied_iff _ _ _).mpr
      ⟨by change 3 < 5; decide, by rcases kind with e | e <;> simp [e]⟩
    obtain ⟨s,origin⟩ := spatialF_has_origin feed active
    have hi : s.z < 5 := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ origin)).1
    have lo := settlement_nonascending raw 5 [] origin
    have col := settlement_column raw 5 [] origin
    have two : s = ⟨3,mid⟩ ∨ s = ⟨4,mid⟩ := by
      have rows : s.z = 3 ∨ s.z = 4 := by change 3 ≤ s.z at lo; omega
      cases s
      exact rows.elim (fun e => .inl (Site.mk.injEq .. |>.mpr ⟨e,col.symm⟩))
        (fun e => .inr (Site.mk.injEq .. |>.mpr ⟨e,col.symm⟩))
    rcases two with rfl | eq
    · have value : after ⟨3,mid⟩ = raw ⟨3,mid⟩ := (spatialF_read_origin feed origin).2
      rw [value] at kind
      exact midNotOrdinary kind
    · rw [eq] at origin
      have same := settlement_unique_destination raw 5 [] origin (settlement_keeps_fixed _ _ [] hf.1 roof)
      exact (by have eq := congrArg Site.z same; change 3 = 4 at eq; omega)
  have isolated (s : Site 6) (live : s ∈ occupied after 5) (edge : connected after ⟨3,w⟩ s = true) : False := by
    simp only [connected,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at edge
    rcases edge with ⟨⟨⟨ic,jc⟩,col⟩,row | row⟩ | ⟨⟨⟨⟨⟨_,mat⟩,_⟩,np⟩,row⟩,adj⟩
    · have eq : s = ⟨4,w⟩ := by cases s; exact Site.mk.injEq .. |>.mpr ⟨row.symm,col.symm⟩
      have link : connected raw ⟨3,w⟩ ⟨4,w⟩ = true := by
        have i := (fixedValue hb.1 inner).2.symm.trans ic
        have j := (fixedValue hf.1 top).2.symm.trans (eq ▸ jc)
        simp [connected,i,j]
      have path : ConnectedIn (occupied raw 5) (connected raw) ⟨3,w⟩ ⟨4,w⟩ :=
        .step (adhesionGroups_occupied _ _ (groups b hb) inner) link
          (.seed (adhesionGroups_occupied _ _ (groups f hf) top) (by simp))
      exact apart (adhesionGroups_eq_of_shared raw 5 (groups f hf) (groups b hb)
        (adhesionGroups_closed raw 5 (groups f hf) top path) inner)
    · have eq : s = ⟨2,w⟩ := by
        change s.z + 1 = 3 at row
        have row2 : s.z = 2 := by omega
        cases s; exact Site.mk.injEq .. |>.mpr ⟨row2,col.symm⟩
      have link : connected raw ⟨3,w⟩ ⟨2,w⟩ = true := by
        have i := (fixedValue hb.1 inner).2.symm.trans ic
        have j := (fixedValue hf.1 bottom).2.symm.trans (eq ▸ jc)
        simp [connected,i,j]
      have path : ConnectedIn (occupied raw 5) (connected raw) ⟨3,w⟩ ⟨2,w⟩ :=
        .step (adhesionGroups_occupied _ _ (groups b hb) inner) link
          (.seed (adhesionGroups_occupied _ _ (groups f hf) bottom) (by simp))
      exact apart (adhesionGroups_eq_of_shared raw 5 (groups f hf) (groups b hb)
        (adhesionGroups_closed raw 5 (groups f hf) bottom path) inner)
    · obtain ⟨src,origin⟩ := spatialF_has_origin feed live
      have col := settlement_column raw 5 [] origin
      have kept := inside src (settlement_preserves_occupied_source _ _ origin)
      have eq : s = ⟨3,mid⟩ := by
        have same := wNeighbor s.q (col.symm ▸ kept) adj
        cases s; exact Site.mk.injEq .. |>.mpr ⟨row.symm,same⟩
      apply midOut
      cases role : after s with
      | empty => exact (mat role).elim
      | P => exact (np role).elim
      | N => exact .inl (eq ▸ role)
      | C => exact .inr (eq ▸ role)
  have path := adhesionGroups_connectedIn after 5 hg (hb.2 _ inner) (hf.2 _ bottom)
  cases path with
  | seed _ same => exact (by have eq := congrArg Site.z (of_decide_eq_true same); change 3 = 2 at eq; omega)
  | step _ edge tail => exact isolated _ (reaches_domain tail) edge

theorem sixFive_cut_stable (x : Skeleton sixFive) (rules : A x) (side : Side) : Stable (cut spatial x side) := by
  rw [sixFive_cut_eq_spatialF_feed]
  exact cut_feed_stable65 _ side (cross_cut_feed65 x rules side).1 (cross_cut_feed65 x rules side).2

theorem sixFive_cut_stableInv (x : Skeleton sixFive) (rules : A x) (side : Side)
    (live : NonemptyGrid spatial (cut spatial x side)) : SixFiveStableInv (cut spatial x side) :=
  sixFive_cut_stableInv_of_stable x rules side live (sixFive_cut_stable x rules side)

theorem sixFive_swap_invariant (x y : Skeleton sixFive) (rulesX : A x) (rulesY : A y) (outlet : Side) :
    SixFiveStableInv (swap spatial x y outlet) ∨ SameSpineV3 (swap spatial x y outlet) :=
  sixFive_swap_invariant_of_stable_cuts x y rulesX rulesY outlet (sixFive_cut_stable x rulesX) (sixFive_cut_stable y rulesY)

theorem sixFive_spatialMake_invariant {x : Skeleton sixFive} (made : SpatialMake x) :
    SixFiveStableInv x ∨ SameSpineV3 x := sixFive_spatialMake_invariant_of_cut_stable sixFive_cut_stable made

theorem sixFive_unstable_iff (x : Skeleton sixFive) : (SpatialMake x ∧ ¬ Stable x) ↔ SameSpineV3 x :=
  sixFive_unstable_iff_of_cut_stable sixFive_cut_stable x

theorem sixFive_unstable_make_iff (x : Shape sixFive) : (Make x ∧ ¬ Stable (erase x)) ↔ SameSpineV3 (erase x) :=
  sixFive_unstable_make_iff_of_cut_stable sixFive_cut_stable x

end TMAM
