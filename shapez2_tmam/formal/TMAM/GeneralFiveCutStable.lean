import TMAM.GeneralClosure

namespace TMAM

set_option backward.isDefEq.respectTransparency true

variable {c : Config} {n : Nat}

private def below (p : Site n) : Site n := {p with z := p.z - 1}

/-- A cell in each single-layer adhesion group stands on the ground or on an occupied cell below. -/
def SingleLayerSupported (x : Skeleton c) : Prop :=
  let raw := Grid.raw Role.empty x
  ∀ g ∈ adhesionGroups raw c.H, (∀ a ∈ g, ∀ b ∈ g, a.z = b.z) →
    ∃ p ∈ g, p.z = 0 ∨ raw (below p) ≠ .empty

private theorem below_of_contact {p q : Site n} (edge : lowerStep p q = true) : below p = q := by
  obtain ⟨same,lower⟩ := Bool.and_eq_true_iff.mp edge
  have z : p.z = q.z + 1 := beq_iff_eq.mp lower
  have diff : p.z - 1 = q.z := by omega
  have col : p.q = q.q := beq_iff_eq.mp same
  cases p; cases q
  exact Site.mk.injEq .. |>.mpr ⟨diff,col⟩

private theorem group_path_transfer (raw after : Raw n Role) (height cap : Nat) {g : Group n}
    (hg : g ∈ adhesionGroups raw height) (read : ∀ q ∈ g, q ∈ occupied after cap ∧ after q = raw q)
    {p q : Site n} (hp : p ∈ g) (hq : q ∈ g) : ConnectedIn (occupied after cap) (connected after) p q := by
  have all := adhesionGroups_connectedIn raw height hg hp hq
  have restricted : ConnectedIn g (connected raw) p q := by
    change Reaches _ _ _ p at all
    induction all with
    | seed _ equal => exact .seed hp equal
    | @step a b ah edge path ih =>
      have bh := adhesionGroups_closed raw height hg hp
        (.step (reaches_domain path) (connected_symmetric raw a b ▸ edge) (.seed ah (by simp)))
      exact .step hp edge (ih bh)
  apply reaches_map g (occupied after cap) (connected raw) (connected after)
    (fun v => decide (v = q)) (fun v => decide (v = q)) id (fun v hv => (read v hv).1) ?_ ?_ restricted
  · intro a ha b hb edge
    simpa only [id,connected,(read a ha).2,(read b hb).2] using edge
  · exact fun a ha accepted => .seed (read a ha).1 accepted

private theorem fixed_read (raw : Raw c.n Role) (height : Nat) {g : Group c.n}
    (fixed : g ∈ stationaryGroups (adhesionGroups raw height)) {p : Site c.n}
    (hp : p ∈ g) (inside : p.z < c.H) :
    p ∈ occupied (Grid.raw .empty (collapse c .empty id raw height)) c.H ∧
      Grid.raw .empty (collapse c .empty id raw height) p = raw p :=
  collapse_read_origin c raw height (settlement_keeps_fixed raw height [] fixed hp) inside

private theorem collapse_singleLayerSupported (raw : Raw c.n Role) (height : Nat)
    (unclipped : ∀ g ∈ adhesionGroups raw height, ∀ p ∈ g, p.z < c.H → ∀ q ∈ g, q.z < c.H) :
    SingleLayerSupported (collapse c .empty id raw height) := by
  let after := Grid.raw Role.empty (collapse c .empty id raw height)
  let groups := adhesionGroups raw height
  let fixed := stationaryGroups groups
  intro g hg _
  obtain ⟨p,hp⟩ := adhesionGroup_has_site after c.H hg
  have live := adhesionGroups_occupied after c.H hg hp
  by_cases floor : p.z = 0
  · exact ⟨p,hp,Or.inl floor⟩
  by_cases old : p ∈ fixed.flatten
  · obtain ⟨f,hf,pf⟩ := List.mem_flatten.mp old
    have member := stationaryGroups_subset groups hf
    have read (q : Site c.n) (hq : q ∈ f) := fixed_read raw height hf hq
      (unclipped f member p pf ((occupied_iff _ _ _).mp live).1 q hq)
    have keep (q : Site c.n) (hq : q ∈ f) : q ∈ g :=
      adhesionGroups_closed after c.H hg hp (group_path_transfer raw after height c.H member read hq pf)
    rcases stationaryGroups_supported groups hf with ground | ⟨h,hh,_,support⟩
    · obtain ⟨a,ha,zero⟩ := List.any_eq_true.mp ground
      exact ⟨a,keep a ha,Or.inl (beq_iff_eq.mp zero)⟩
    · obtain ⟨a,ha,link⟩ := List.any_eq_true.mp support
      obtain ⟨b,hb,step⟩ := List.any_eq_true.mp link
      have az := ((occupied_iff _ _ _).mp (read a ha).1).1
      have bz : b.z < c.H := by
        have row := beq_iff_eq.mp (Bool.and_eq_true_iff.mp step).2
        omega
      exact ⟨a,keep a ha,Or.inr (by
        rw [below_of_contact step]
        exact ((occupied_iff _ _ _).mp (fixed_read raw height hh hb bz).1).2)⟩
  · obtain ⟨u,v,path,stop,step,_⟩ := collapse_moved_support c raw height live (Nat.pos_of_ne_zero floor) old
    have hu := adhesionGroups_closed after c.H hg hp
      (connectedIn_symm (fun a b h => connected_symmetric after a b ▸ h) path)
    exact ⟨u,hu,Or.inr (by rw [below_of_contact step]; exact ((occupied_iff _ _ _).mp stop).2)⟩

private theorem supportOfGrounded (x : Skeleton c) (grounded : G x) : SingleLayerSupported x := by
  let raw := Grid.raw Role.empty x
  let groups := adhesionGroups raw c.H
  intro g hg _
  rcases stationaryGroups_supported groups (grounded_groups_stationary x grounded g hg) with floor | ⟨h,hh,_,support⟩
  · obtain ⟨a,ha,zero⟩ := List.any_eq_true.mp floor
    exact ⟨a,ha,Or.inl (beq_iff_eq.mp zero)⟩
  · obtain ⟨a,ha,link⟩ := List.any_eq_true.mp support
    obtain ⟨b,hb,step⟩ := List.any_eq_true.mp link
    have live := ((occupied_iff _ _ _).mp (adhesionGroups_occupied raw c.H (stationaryGroups_subset groups hh) hb)).2
    exact ⟨a,ha,Or.inr (by rw [below_of_contact step]; exact live)⟩

private theorem cut_singleLayerSupported (x : Skeleton c) (side : Side) : SingleLayerSupported (cut spatial x side) := by
  let raw := Grid.raw Role.empty x
  let mask : Raw c.n Role := fun p => if side.keeps p.q then raw p else .empty
  let fusion := fusionGroups raw c.H
  change SingleLayerSupported (collapse c .empty id mask c.H fusion)
  rw [collapse_spatial_prepared]
  exact collapse_singleLayerSupported _ _ (fun g hg _ _ _ q hq =>
    ((occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ hg hq)).1)

private theorem pin_singleLayerSupported (x : Skeleton c) : SingleLayerSupported (pin spatial x) :=
  collapse_singleLayerSupported _ _ (fun _g hg _ _ _ _q hq =>
    ((occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ hg hq)).1)

private theorem stack_singleLayerSupported (x y : Skeleton c) : SingleLayerSupported (stack spatial x y) := by
  let raw := stackInput spatial x y
  exact collapse_singleLayerSupported raw (2*c.H+1) (fun g hg p hp fit q hq =>
    (adhesionGroup_gap raw (2*c.H+1) c.H (fun col => by simp [raw,stackInput,Grid.raw,spatial]) hg hp hq).mp fit)

private theorem rotate_singleLayerSupported (x : Skeleton c) (turns : Nat) (supports : SingleLayerSupported x) :
    SingleLayerSupported (rotate x turns) := by
  let raw := Grid.raw Role.empty x
  let after := Grid.raw Role.empty (rotate x turns)
  let move (p : Site c.n) : Site c.n := {p with q := turnCol p.q turns}
  let undo (p : Site c.n) : Site c.n := {p with q := unturnCol p.q turns}
  have back (p : Site c.n) : move (undo p) = p := by cases p; simp [move,undo,turn_unturn]
  have read (p : Site c.n) : after (move p) = raw p := by
    change (if fit : p.z < c.H then x ⟨p.z,fit⟩ (unturnCol (turnCol p.q turns) turns) else .empty) = raw p
    rw [unturn_turn]
    rfl
  have stays (p : Site c.n) (hp : p ∈ occupied raw c.H) : move p ∈ occupied after c.H := by
    obtain ⟨fit,live⟩ := (occupied_iff _ _ _).mp hp
    exact (occupied_iff _ _ _).mpr ⟨fit,read p ▸ live⟩
  intro g hg thin
  obtain ⟨p,hp⟩ := adhesionGroup_has_site after c.H hg
  have ⟨fit,live⟩ := (occupied_iff _ _ _).mp (adhesionGroups_occupied after c.H hg hp)
  have original : undo p ∈ occupied raw c.H := (occupied_iff _ _ _).mpr ⟨fit, by
    rw [← read (undo p),back]; exact live⟩
  obtain ⟨f,hf,hpOld⟩ := adhesionGroups_cover raw c.H original
  have keep (a : Site c.n) (ha : a ∈ f) : move a ∈ g := by
    apply adhesionGroups_closed after c.H hg hp
    rw [← back p]
    have path := adhesionGroups_connectedIn raw c.H hf ha hpOld
    apply reaches_map (occupied raw c.H) (occupied after c.H) (connected raw) (connected after)
      (fun b => decide (b = undo p)) (fun b => decide (b = move (undo p))) move stays ?_ ?_ path
    · intro a _ b _ edge
      have sameCol : ((move a).q == (move b).q) = (a.q == b.q) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq]
        exact ⟨turnCol_injective turns,fun eq => congrArg (fun q => turnCol q turns) eq⟩
      have near : ringAdjacent (move a).q (move b).q = ringAdjacent a.q b.q := rotate_adjacency _ _ _
      simpa only [connected,read,sameCol,near] using edge
    · intro a ha ends
      have eq := of_decide_eq_true ends
      subst a
      exact .seed (stays _ ha) (by simp)
  obtain ⟨q,hq,base⟩ := supports f hf (fun a ha b hb => thin (move a) (keep a ha) (move b) (keep b hb))
  refine ⟨move q,keep q hq,base.imp id ?_⟩
  change raw (below q) ≠ .empty → after (move (below q)) ≠ .empty
  rw [read]
  exact id

private theorem merge_singleLayerSupported (left right : Skeleton c) :
    SingleLayerSupported (mergeHalves (cut spatial left .front) (cut spatial right .back)) := by
  let a := cut spatial left .front
  let b := cut spatial right .back
  let out := mergeHalves a b
  let after := Grid.raw Role.empty out
  let part (q : Fin c.n) := if Side.front.keeps q then a else b
  have supported (q : Fin c.n) : SingleLayerSupported (part q) := by
    cases keep : Side.front.keeps q
    · simpa [part,keep,b] using cut_singleLayerSupported right .back
    · simpa [part,keep,a] using cut_singleLayerSupported left .front
  have value (p : Site c.n) : after p = Grid.raw .empty (part p.q) p := by
    cases keep : Side.front.keeps p.q <;> simp [after,out,Grid.raw,mergeHalves,part,keep]
  have kept (q : Fin c.n) (p : Site c.n) (live : p ∈ occupied (Grid.raw .empty (part q)) c.H) :
      part p.q = part q := by
    obtain ⟨fit,present⟩ := (occupied_iff _ _ _).mp live
    have cell : part q ⟨p.z,fit⟩ p.q ≠ .empty := fun h => present ((dite_eq_left fit).trans h)
    cases first : Side.front.keeps p.q <;> cases second : Side.front.keeps q
    · simp [part,first,second]
    · exact (cell (by simpa [part,second,a] using cut_spatial_confined left .front ⟨p.z,fit⟩ p.q first)).elim
    · have low : p.q.val < c.n / 2 := of_decide_eq_true first
      have off : Side.back.keeps p.q = false := by simp [Side.keeps,Nat.not_le_of_gt low]
      exact (cell (by simpa [part,second,b] using cut_spatial_confined right .back ⟨p.z,fit⟩ p.q off)).elim
    · simp [part,first,second]
  intro g hg thin
  obtain ⟨p,hp⟩ := adhesionGroup_has_site after c.H hg
  let raw := Grid.raw Role.empty (part p.q)
  obtain ⟨fit,live⟩ := (occupied_iff _ _ _).mp (adhesionGroups_occupied after c.H hg hp)
  have inside : p ∈ occupied raw c.H := (occupied_iff _ _ _).mpr ⟨fit,fun blank => live ((value p).trans blank)⟩
  obtain ⟨f,hf,old⟩ := adhesionGroups_cover raw c.H inside
  have source (u : Site c.n) (hu : u ∈ f) := adhesionGroups_occupied raw c.H hf hu
  have matching (u : Site c.n) (hu : u ∈ f) : after u = raw u := by
    rw [value,kept p.q u (source u hu)]
  have remains (u : Site c.n) (hu : u ∈ f) : u ∈ g := by
    apply adhesionGroups_closed after c.H hg hp
    apply group_path_transfer raw after c.H c.H hf _ hu old
    intro v hv
    have ⟨fit,live⟩ := (occupied_iff _ _ _).mp (source v hv)
    exact ⟨(occupied_iff _ _ _).mpr ⟨fit,(matching v hv).symm ▸ live⟩,matching v hv⟩
  obtain ⟨u,hu,base⟩ := supported p.q f hf (fun a ha b hb => thin a (remains a ha) b (remains b hb))
  have sameBelow : after (below u) = raw (below u) := by
    rw [value]
    change Grid.raw .empty (part u.q) (below u) = raw (below u)
    rw [kept p.q u (source u hu)]
  exact ⟨u,remains u hu,base.imp id (fun live blank => live (sameBelow.symm.trans blank))⟩

/-- Every single-layer adhesion group in a manufacturing output has direct support. -/
theorem spatialMake_singleLayer_supported (x : Skeleton c) (made : SpatialMake x) : SingleLayerSupported x := by
  induction made with
  | @base x base =>
    apply supportOfGrounded
    apply crystal_free_make_grounded x (.base base)
    intro z q c
    rcases base.2 z q with blank | ground
    · exact Role.noConfusion (c.symm.trans blank)
    · exact Role.noConfusion (c.symm.trans ground.2)
  | @unary x op _ _ ih =>
    cases op with
    | rotate k => exact rotate_singleLayerSupported x k ih
    | paint _ => exact ih
    | cut side => exact cut_singleLayerSupported x side
    | pin => exact pin_singleLayerSupported x
    | crystallize color => exact supportOfGrounded _ (crystallize_grounded x color)
  | @binary a b op _ _ _ _ _ =>
    cases op with
    | stack => exact stack_singleLayerSupported a b
    | swap side =>
      cases side
      · exact merge_singleLayerSupported a b
      · exact merge_singleLayerSupported b a

/-- The raw retained half after deleting broken fusion groups and before settlement. -/
def fiveCutPrepared (x : Skeleton c) (side : Side) : Raw c.n Role :=
  removeBroken (fun p => if side.keeps p.q then Grid.raw .empty x p else .empty)
    (fusionGroups (Grid.raw .empty x) c.H)

private theorem cut_eq_collapse_prepared (x : Skeleton c) (side : Side) :
    cut spatial x side = collapse c .empty id (fiveCutPrepared x side) c.H :=
  collapse_spatial_prepared c _ c.H _

private theorem lowest_site (cells : List (Site n)) (nonempty : cells ≠ []) :
    ∃ p ∈ cells, ∀ q ∈ cells, p.z ≤ q.z := by
  induction cells with
  | nil => exact (nonempty rfl).elim
  | cons a tail ih =>
    by_cases minimal : ∀ q ∈ tail, a.z ≤ q.z
    · refine ⟨a,by simp,fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Nat.le_refl _
      · exact minimal q hq
    · have witness : ∃ b ∈ tail, b.z < a.z := by
        apply Classical.byContradiction
        intro none
        exact minimal (fun b hb => Nat.le_of_not_gt (fun lt => none ⟨b,hb,lt⟩))
      obtain ⟨b,hb,lt⟩ := witness
      obtain ⟨p,hp,low⟩ := ih (fun h => by simp [h] at hb)
      refine ⟨p,List.mem_cons_of_mem _ hp,fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Nat.le_trans (low b hb) (Nat.le_of_lt lt)
      · exact low q hq

/-- Necessary geometry of any unsupported group in a five-layer cut output. -/
structure FiveLayerCutObstruction (x : Skeleton c) (side : Side) where
  group : Group c.n
  maximal : group ∈ adhesionGroups (Grid.raw .empty (cut spatial x side)) c.H
  confined : ∀ p ∈ group, 2 ≤ p.z ∧ p.z ≤ 4 ∧ side.keeps p.q = true ∧
    (Grid.raw .empty (cut spatial x side) p = .N ∨ Grid.raw .empty (cut spatial x side) p = .C)
  closedBelow : ∀ p ∈ group, ∀ q ∈ occupied (Grid.raw .empty (cut spatial x side)) c.H,
    lowerStep p q = true → q ∈ group
  fall : ∃ q : Fin c.n, (⟨3,q⟩ : Site c.n) ∈ group ∧
    (⟨3,q⟩,⟨4,q⟩) ∈ settlement (fiveCutPrepared x side) c.H [] ∧
    Grid.raw .empty (cut spatial x side) ⟨3,q⟩ = .N
  marked : ∀ q : Fin c.n, (⟨3,q⟩ : Site c.n) ∈ group →
    (Grid.raw .empty (cut spatial x side) ⟨3,q⟩ = .C ∨ (⟨4,q⟩ : Site c.n) ∈ group) →
    ((⟨3,q⟩ : Site c.n),⟨3,q⟩) ∈ settlement (fiveCutPrepared x side) c.H []
  fixedSupports : ∃ family : List (Group c.n), family ≠ [] ∧
    (∀ f ∈ family, f ∈ stationaryGroups (adhesionGroups (fiveCutPrepared x side) c.H) ∧
      ∀ p ∈ f, p ∈ group) ∧
    ∀ f ∈ family, ∃ h ∈ family, f ≠ h ∧ supports f h = true
  lowFixed : ∀ q : Fin c.n, (⟨2,q⟩ : Site c.n) ∈ group →
    (⟨2,q⟩ : Site c.n) ∈ (stationaryGroups (adhesionGroups (fiveCutPrepared x side) c.H)).flatten

/-- A five-layer instability requires a row-four ordinary cell to land in an
    unsupported group at row three. Crystals and cells under row-four members
    of this group are original at their row-three positions. Row-two members
    and a nonempty support-closed family belong to the old stationary groups. -/
theorem general_five_layer_cut_obstruction (h5 : c.H ≤ 5) (x : Skeleton c) (made : SpatialMake x) (side : Side)
    (unstable : ¬ Stable (cut spatial x side)) : Nonempty (FiveLayerCutObstruction x side) := by
  let raw := fiveCutPrepared x side
  let output := cut spatial x side
  let after := Grid.raw Role.empty output
  let groups := adhesionGroups after c.H
  let oldGroups := adhesionGroups raw c.H
  let fixed := stationaryGroups oldGroups
  have exactCut : output = collapse c .empty id raw c.H := cut_eq_collapse_prepared x side
  have bad : ∃ g ∈ groups, ¬ (touchesGround g = true ∨ ∃ h ∈ groups, g ≠ h ∧ supports g h = true) := by
    apply Classical.byContradiction
    intro no
    apply unstable
    apply spatialF_eq_when_all_fixed
    apply stationaryGroups_greatest groups groups (fun _ h => h)
    intro g hg
    exact Classical.byContradiction (fun miss => no ⟨g,hg,miss⟩)
  obtain ⟨g,hg,unsupported⟩ := bad
  have live (p : Site c.n) (hp : p ∈ g) : p ∈ occupied after c.H := adhesionGroups_occupied after c.H hg hp
  have noFloor {p : Site c.n} (hp : p ∈ g) : p.z ≠ 0 := fun atFloor =>
    unsupported (Or.inl (List.any_eq_true.mpr ⟨p,hp,beq_iff_eq.mpr atFloor⟩))
  have closed {p q : Site c.n} (hp : p ∈ g) (hq : q ∈ occupied after c.H) (step : lowerStep p q = true) : q ∈ g := by
    obtain ⟨u,hu,qu⟩ := adhesionGroups_cover after c.H hq
    by_cases eq : g = u
    · exact eq.symm ▸ qu
    · exact (unsupported (Or.inr ⟨u,hu,eq,List.any_eq_true.mpr ⟨p,hp,List.any_eq_true.mpr ⟨q,qu,step⟩⟩⟩)).elim
  have notThin (thin : ∀ a ∈ g, ∀ b ∈ g, a.z = b.z) : False := by
    obtain ⟨p,hp,stop⟩ := cut_singleLayerSupported x side g hg thin
    rcases stop with floor | under
    · exact noFloor hp floor
    · have fit := ((occupied_iff _ _ _).mp (live p hp)).1
      have lower : below p ∈ occupied after c.H := (occupied_iff _ _ _).mpr ⟨by dsimp [below]; omega,under⟩
      have edge : lowerStep p (below p) = true := by simp [lowerStep,below]; have := noFloor hp; omega
      have aligned := thin p hp _ (closed hp lower edge)
      dsimp [below] at aligned
      have := noFloor hp
      omega
  have outputLive : NonemptyGrid spatial output := by
    obtain ⟨p,hp⟩ := adhesionGroup_has_site after c.H hg
    obtain ⟨fit,visible⟩ := (occupied_iff _ _ _).mp (live p hp)
    exact ⟨⟨p.z,fit⟩,p.q,fun blank => visible ((dite_eq_left fit).trans blank)⟩
  have outputMade : SpatialMake output := MakeWith.unary (m := spatial) (.cut side) made outputLive
  have lowCrystal (q : Fin c.n) (hi : 1 < c.H) (crystal : after ⟨1,q⟩ = .C) : after ⟨0,q⟩ ≠ .empty := by
    intro blank
    have admissible := (admissible_iff_column_rules output).mp (spatialMake_implies_A output outputMade)
    obtain ⟨z,bound,role,_⟩ := admissible.2.2.1 1 hi q crystal (by decide) blank
    have atFloor : z = 0 := by omega
    subst z
    exact Role.noConfusion (blank.symm.trans role)
  have high {p : Site c.n} (hp : p ∈ g) : 2 ≤ p.z := by
    apply Nat.le_of_not_gt
    intro low
    by_cases taller : ∃ q ∈ g, 1 < q.z
    · obtain ⟨q,hq,up⟩ := taller
      obtain ⟨w,one,_,crystal,_⟩ := adhesionGroup_crosses_level after c.H 1 hg hp hq (by omega) up
      have fit : 1 < c.H := ((occupied_iff _ _ _).mp (live _ one)).1
      have ground : (⟨0,w⟩ : Site c.n) ∈ occupied after c.H := (occupied_iff _ _ _).mpr
        ⟨c.heightPositive,lowCrystal w fit crystal⟩
      exact noFloor (closed one ground (by simp [lowerStep])) rfl
    · apply notThin
      intro a ha b hb
      have alo : a.z ≤ 1 := Nat.le_of_not_gt (fun e => taller ⟨a,ha,e⟩)
      have blo : b.z ≤ 1 := Nat.le_of_not_gt (fun e => taller ⟨b,hb,e⟩)
      have := noFloor ha
      have := noFloor hb
      omega
  have notPin {p : Site c.n} (hp : p ∈ g) : after p ≠ .P := by
    intro pin
    apply notThin
    intro a ha b hb
    have left := pin_connectedIn_eq after _ pin (adhesionGroups_connectedIn after c.H hg hp ha)
    have right := pin_connectedIn_eq after _ pin (adhesionGroups_connectedIn after c.H hg hp hb)
    exact congrArg Site.z (left.symm.trans right)
  have getOrigin {p : Site c.n} (hp : p ∈ g) : ∃ src, (p,src) ∈ settlement raw c.H [] := by
    have present := live p hp
    change p ∈ occupied (Grid.raw .empty output) c.H at present
    rw [exactCut] at present
    exact collapse_has_origin c raw c.H present
  have value {p s : Site c.n} (hp : p ∈ g) (origin : (p,s) ∈ settlement raw c.H []) : after p = raw s := by
    have fit := ((occupied_iff _ _ _).mp (live p hp)).1
    show Grid.raw .empty output p = raw s
    rw [exactCut]
    exact (collapse_read_origin c raw c.H origin fit).2
  have kept {s : Site c.n} (present : s ∈ occupied raw c.H) : side.keeps s.q = true := by
    cases retain : side.keeps s.q
    · have blank : raw s = .empty := (removeBroken_eq_or_empty _ _ _).elim (fun e => e.trans (by simp [retain])) id
      exact (((occupied_iff _ _ _).mp present).2 blank).elim
    · rfl
  have presentFixed {f : Group c.n} (hf : f ∈ fixed) {p : Site c.n} (hp : p ∈ f) :
      p ∈ occupied after c.H ∧ after p = raw p := by
    have fit := ((occupied_iff _ _ _).mp (adhesionGroups_occupied raw c.H (stationaryGroups_subset _ hf) hp)).1
    change p ∈ occupied (Grid.raw .empty output) c.H ∧ Grid.raw .empty output p = raw p
    rw [exactCut]
    exact fixed_read raw c.H hf hp fit
  have transported {f : Group c.n} (hf : f ∈ fixed) {p : Site c.n} (hp : p ∈ f) (pOut : p ∈ g) :
      ∀ q ∈ f, q ∈ g := fun q hq => adhesionGroups_closed after c.H hg pOut
        (group_path_transfer raw after c.H c.H (stationaryGroups_subset _ hf) (fun _ h => presentFixed hf h) hq hp)
  have displaced : ∃ p ∈ g, ∃ s, (p,s) ∈ settlement raw c.H [] ∧ p ≠ s := by
    apply Classical.byContradiction
    intro allStill
    have identity (p : Site c.n) (hp : p ∈ g) : (p,p) ∈ settlement raw c.H [] := by
      obtain ⟨s,origin⟩ := getOrigin hp
      have eq : p = s := Classical.byContradiction (fun ne => allStill ⟨p,hp,s,origin,ne⟩)
      exact eq.symm ▸ origin
    have reads (p : Site c.n) (hp : p ∈ g) : p ∈ occupied raw c.H ∧ raw p = after p :=
      ⟨settlement_preserves_occupied_source raw c.H (identity p hp),(value hp (identity p hp)).symm⟩
    have someCrystal : ∃ p ∈ g, after p = .C := by
      apply Classical.byContradiction
      intro none
      exact notThin (adhesionGroup_layer_of_no_crystal after c.H hg (fun p hp crystal => none ⟨p,hp,crystal⟩))
    obtain ⟨p,hp,crystal⟩ := someCrystal
    obtain ⟨f,hf,old⟩ := settlement_crystal_group_fixed raw c.H (identity p hp) ((reads p hp).2.trans crystal)
    have fixedAll (q : Site c.n) (hq : q ∈ g) : q ∈ f := adhesionGroups_closed raw c.H
      (stationaryGroups_subset oldGroups hf) old (group_path_transfer after raw c.H c.H hg reads hq hp)
    rcases stationaryGroups_supported oldGroups hf with ground | ⟨h,hh,different,edge⟩
    · obtain ⟨q,hq,floor⟩ := List.any_eq_true.mp ground
      exact noFloor (transported hf old hp q hq) (beq_iff_eq.mp floor)
    · obtain ⟨q,hq,link⟩ := List.any_eq_true.mp edge
      obtain ⟨r,hr,down⟩ := List.any_eq_true.mp link
      have remains := closed (transported hf old hp q hq) (presentFixed hh hr).1 down
      exact different (adhesionGroups_eq_of_shared raw c.H (stationaryGroups_subset oldGroups hf)
        (stationaryGroups_subset oldGroups hh) (fixedAll r remains) hr)
  have supportBelow (p : Site c.n) (hp : p ∈ g) (moving : p ∉ fixed.flatten) :
      ∃ v ∈ g, v.z + 1 = p.z := by
    have placed := live p hp
    change p ∈ occupied (Grid.raw .empty output) c.H at placed
    rw [exactCut] at placed
    obtain ⟨u,v,path,hv,edge,level⟩ := collapse_moved_support c raw c.H placed (Nat.pos_of_ne_zero (noFloor hp)) moving
    have pathOut : ConnectedIn (occupied after c.H) (connected after) p u := by
      change ConnectedIn (occupied (Grid.raw .empty output) c.H) (connected (Grid.raw .empty output)) p u
      rw [exactCut]
      exact path
    have hu := adhesionGroups_closed after c.H hg hp (connectedIn_symm (fun a b h => connected_symmetric after a b ▸ h) pathOut)
    have vOut : v ∈ occupied after c.H := by
      change v ∈ occupied (Grid.raw .empty output) c.H
      rw [exactCut]
      exact hv
    have order := beq_iff_eq.mp (Bool.and_eq_true_iff.mp edge).2
    exact ⟨v,closed hu vOut edge,by omega⟩
  have movedAt (p : Site c.n) (hp : p ∈ g) (s : Site c.n) (origin : (p,s) ∈ settlement raw c.H []) (ne : p ≠ s) :
      p.z = 3 ∧ s.z = 4 ∧ after p = .N := by
    have before : s ∈ occupied raw c.H := settlement_preserves_occupied_source _ _ origin
    have cap : s.z < c.H := ((occupied_iff _ _ _).mp before).1
    have col : p.q = s.q := settlement_column _ _ _ origin
    have lo := settlement_nonascending _ _ _ origin
    have drop : p.z < s.z := by
      apply Nat.lt_of_le_of_ne lo
      intro same
      exact ne (by cases p; cases s; exact Site.mk.injEq .. |>.mpr ⟨same,col⟩)
    have moving : p ∉ fixed.flatten := by
      intro h
      obtain ⟨f,hf,mem⟩ := List.mem_flatten.mp h
      exact ne (settlement_unique_origin raw c.H [] (settlement_keeps_fixed raw c.H [] hf mem) origin)
    obtain ⟨v,hv,order⟩ := supportBelow p hp moving
    have low := high hv
    refine ⟨by omega,by omega,?_⟩
    cases material : after p with
    | empty => exact (((occupied_iff _ _ _).mp (live p hp)).2 material).elim
    | P => exact (notPin hp material).elim
    | C => exact (ne (settlement_crystal_fixed _ _ _ origin ((value hp origin).symm.trans material))).elim
    | N => rfl
  refine ⟨⟨g,hg,?_,fun _ hp _ hq edge => closed hp hq edge,?_,?_,?_,?_⟩⟩
  · intro p hp
    obtain ⟨s,origin⟩ := getOrigin hp
    have fit := ((occupied_iff _ _ _).mp (live p hp)).1
    have sideEq := settlement_column _ _ _ origin
    refine ⟨high hp,by omega,sideEq ▸ kept (settlement_preserves_occupied_source _ _ origin),?_⟩
    cases read : after p with
    | empty => exact (((occupied_iff _ _ _).mp (live p hp)).2 read).elim
    | P => exact (notPin hp read).elim
    | N => exact Or.inl read
    | C => exact Or.inr read
  · obtain ⟨p,hp,s,origin,ne⟩ := displaced
    obtain ⟨row,source,normal⟩ := movedAt p hp s origin ne
    have col := settlement_column _ _ _ origin
    generalize columnEq : p.q = q at *
    have pEq : p = ⟨3,q⟩ := by cases p; exact Site.mk.injEq .. |>.mpr ⟨row,columnEq⟩
    have sEq : s = ⟨4,q⟩ := by cases s; exact Site.mk.injEq .. |>.mpr ⟨source,col.symm⟩
    exact ⟨q,pEq ▸ hp,pEq ▸ sEq ▸ origin,pEq ▸ normal⟩
  · intro q h3 marker
    obtain ⟨s,origin⟩ := getOrigin h3
    have eq : (⟨3,q⟩ : Site c.n) = s := by
      rcases marker with crystal | roof
      · exact settlement_crystal_fixed _ _ _ origin ((value h3 origin).symm.trans crystal)
      · apply Classical.byContradiction
        intro ne
        have source := (movedAt _ h3 s origin ne).2.1
        have col := settlement_column _ _ _ origin
        have sEq : s = ⟨4,q⟩ := by cases s; exact Site.mk.injEq .. |>.mpr ⟨source,col.symm⟩
        obtain ⟨t,top⟩ := getOrigin roof
        have fit := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ top)).1
        have le := settlement_nonascending _ _ _ top
        have z : t.z = 4 := by change 4 ≤ t.z at le; omega
        have qt := settlement_column _ _ _ top
        have tEq : t = ⟨4,q⟩ := by cases t; exact Site.mk.injEq .. |>.mpr ⟨z,qt.symm⟩
        have same := settlement_unique_destination raw c.H [] (sEq ▸ origin) (tEq ▸ top)
        have impossible : (3 : Nat) = 4 := congrArg Site.z same
        omega
    exact eq.symm ▸ origin
  · let family := fixed.filter (fun f => f.all (fun p => g.contains p))
    have memFamily (f : Group c.n) : f ∈ family ↔ f ∈ fixed ∧ ∀ p ∈ f, p ∈ g := by
      simp [family, List.all_eq_true]
    have nonempty : g ≠ [] := by
      obtain ⟨p,hp,_,_,_⟩ := displaced
      exact fun blank => by simp [blank] at hp
    obtain ⟨p,hp,lowest⟩ := lowest_site g nonempty
    have pFixed : p ∈ fixed.flatten := Classical.byContradiction fun move => by
      obtain ⟨v,hv,down⟩ := supportBelow p hp move
      have := lowest v hv
      omega
    obtain ⟨f,hf,member⟩ := List.mem_flatten.mp pFixed
    have ff : f ∈ family := (memFamily f).2 ⟨hf,transported hf member hp⟩
    refine ⟨family,fun blank => by simp [blank] at ff,fun h hh => (memFamily h).1 hh,?_⟩
    intro a ha
    obtain ⟨haFixed,haIn⟩ := (memFamily a).1 ha
    rcases stationaryGroups_supported oldGroups haFixed with ground | ⟨b,hb,different,edge⟩
    · obtain ⟨q,hq,floor⟩ := List.any_eq_true.mp ground
      exact (noFloor (haIn q hq) (beq_iff_eq.mp floor)).elim
    · obtain ⟨q,hq,link⟩ := List.any_eq_true.mp edge
      obtain ⟨r,hr,down⟩ := List.any_eq_true.mp link
      have rIn := closed (haIn q hq) (presentFixed hb hr).1 down
      exact ⟨b,(memFamily b).2 ⟨hb,transported hb hr rIn⟩,different,edge⟩
  · intro q hq
    apply Classical.byContradiction
    intro move
    obtain ⟨v,hv,edge⟩ := supportBelow _ hq move
    have := high hv
    change v.z + 1 = 2 at edge
    omega

/-- If the prepared half has no ordinary landing from row four to row three,
    the five-layer cut cannot produce an unsupported group. -/
theorem general_five_layer_cut_stable_of_no_row_four_landing (h5 : c.H ≤ 5) (x : Skeleton c)
    (made : SpatialMake x) (side : Side)
    (noFall : ∀ q : Fin c.n, ((⟨3,q⟩ : Site c.n),⟨4,q⟩) ∉ settlement (fiveCutPrepared x side) c.H []) :
    Stable (cut spatial x side) := by
  apply Classical.byContradiction
  intro unstable
  obtain ⟨bad⟩ := general_five_layer_cut_obstruction h5 x made side unstable
  obtain ⟨q,_,fall,_⟩ := bad.fall
  exact noFall q fall

end TMAM
