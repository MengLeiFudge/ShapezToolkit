import TMAM.SixFivePinReplay

namespace TMAM

local macro "prelift%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.SixFivePrelift 0 |>.str "TMAM")
    ("prelift_" ++ n.getId.toString))

private theorem seam_fused_vertical (raw : Raw 6 Role) (row : Nat) (q : Fin 6)
    (lo : raw ⟨row,q⟩ = .C) (hi : raw ⟨row+1,q⟩ = .C) : fused raw ⟨row,q⟩ ⟨row+1,q⟩ = true := by
  simp [fused, connected, lo, hi]



private abbrev seam_fixed (raw : Raw 6 Role) : List (Site 6) :=
  (stationaryGroups (adhesionGroups raw 5)).flatten

private theorem seam_crystal_keeps {x : Skeleton sixFive} (row : Nat) (q : Fin 6) (low : row < 4)
    (hit : pinInput spatial x ⟨row+1,q⟩ = .C) :
    Grid.raw .empty x ⟨row,q⟩ = .C ∧ ¬ pinDeletes x ⟨row,q⟩ := by
  rw [(prelift% pinInput_lift) x row q low] at hit
  split at hit
  · contradiction
  · rename_i keep
    exact ⟨hit,fun bad => keep (((prelift% delete_test) x ⟨row,q⟩).mpr bad)⟩

private theorem seam_spine {first second : Skeleton sixFive} {early late : Fin 6}
    (g : SixFiveDoubleSlotGeometry first second early late) (q : Fin 6) (spine : q = 0 ∨ q = late) :
    ∀ z < 3, (⟨z,q⟩ : Site 6) ∈ seam_fixed (pinInput spatial first) := by
  let raw := pinInput spatial first
  have ⟨floor,foot,top⟩ : raw ⟨0,q⟩ = .P ∧ raw ⟨1,q⟩ ≠ .empty ∧ raw ⟨2,q⟩ = .C := by
    rcases spine with rfl | rfl
    · exact g.anchor
    · exact ⟨g.tower.1,g.tower.2.1,g.tower.2.2.1⟩
  have f0 := (prelift% ground_fixed) raw q (by rw [floor]; decide)
  have f1 := (prelift% above_fixed) raw 0 q (by decide) f0 foot
  have f2 := (prelift% above_fixed) raw 1 q (by decide) f1 (by rw [top]; decide)
  intro z fit
  have rows : z = 0 ∨ z = 1 ∨ z = 2 := by omega
  rcases rows with rfl | rfl | rfl
  · exact f0
  · exact f1
  · exact f2

private theorem seam_first_anchor_top {first second : Skeleton sixFive} {early late : Fin 6}
    (g : SixFiveDoubleSlotGeometry first second early late) (rules : A first)
    (between : StackAppend (pin spatial first) second) (anchorTop : second 3 0 ≠ .C) :
    Grid.raw .empty first ⟨2,0⟩ ≠ .C := by
  intro crystal
  obtain ⟨one,safe⟩ := seam_crystal_keeps (x := first) 1 0 (by decide) g.anchor.2.2
  have keep : ¬ pinDeletes first ⟨2,0⟩ := fun gone => safe ((prelift% deletes_along) (show 1 < 5 by decide)
    (seam_fused_vertical _ 1 0 one crystal) gone)
  let raw := pinInput spatial first
  have high : raw ⟨3,0⟩ = .C := ((prelift% input_keeps) first 2 0 (by decide) keep).trans crystal
  have isFixed := (prelift% above_fixed) raw 2 0 (by decide) (seam_spine g 0 (.inl rfl) 2 (by decide))
    (by rw [high]; decide)
  have value : Grid.raw .empty (pin spatial first) ⟨3,0⟩ = .C :=
    ((prelift% at_fixed) raw ⟨3,0⟩ (by change 3 < 5; decide) isFixed).trans high
  have pref := stackAppend_columnPrefix (sixFive_pin_K_of_A first rules) between
  have picked := columnPrefix_keeps pref ⟨3,0⟩ (fun h => Role.noConfusion (h.symm.trans value))
  exact anchorTop (((prelift% raw_read) second 3 0).symm.trans (picked.trans value))

private abbrev seam_earlyNeighbor (early : Fin 6) : Fin 6 := if early = 2 then 1 else 5

/-- The early tower occupies at least one of the two columns of the only exposed seam edge. -/
theorem sixFive_doubleSlot_first_bridge {r x first second : Skeleton sixFive} {early late : Fin 6}
    (trace : SixFiveTwoTrace r x first second) (rules : A first) (anchor : x 3 0 = .C)
    (anchorTop : second 3 0 ≠ .C) (earlyDeleted : pinDeletes first ⟨1,early⟩)
    (lateDeleted : pinDeletes second ⟨2,late⟩) :
    pinInput spatial first ⟨4,early⟩ = .empty ∨
      pinInput spatial first ⟨4,seam_earlyNeighbor early⟩ = .empty := by
  have g := sixFive_twoTrace_double_slot_geometry trace rules anchor earlyDeleted lateDeleted
  have anchorBlank := seam_first_anchor_top g rules trace.between anchorTop
  obtain ⟨lateCrystal,lateSafe⟩ := seam_crystal_keeps (x := first) 2 late (by decide) g.tower.2.2.2
  obtain ⟨cluster,broken,low⟩ := earlyDeleted
  obtain ⟨q,atTwo,atThree⟩ := (prelift% broken_bridge) first broken low 2 (by change 1 ≤ 2; decide) (by decide)
  have removed : pinDeletes first ⟨2,q⟩ := ⟨cluster,broken,atTwo⟩
  have noNeighbor (near : ringAdjacent q late = true) : False := by
    have edge := (prelift% fused_horizontal) (Grid.raw .empty first) 2 near ((prelift% deleted_role) removed) lateCrystal
    exact lateSafe ((prelift% deletes_along) (show 2 < 5 by decide) (fused_symmetric _ _ _ ▸ edge) removed)
  have casesAt : ∀ e l q : Fin 6, ((e = 2 ∧ l = 4) ∨ (e = 4 ∧ l = 2)) →
      q = 0 ∨ q = l ∨ ringAdjacent q l = true ∨ q = e ∨ q = seam_earlyNeighbor e := by decide +kernel
  have blank := (prelift% input_deleted) first 3 q (by decide) ⟨cluster,broken,atThree⟩
  rcases casesAt early late q g.columns with rfl | rfl | neighbor | rfl | rfl
  · exact (anchorBlank ((prelift% deleted_role) removed)).elim
  · exact (lateSafe removed).elim
  · exact (noNeighbor neighbor).elim
  · exact Or.inl blank
  · exact Or.inr blank


private def seam_side (q : Fin 6) : Bool := Side.front.keeps (turnCol (c := sixFive) q 1)

private theorem seam_fixed_from_edge (raw : Raw 6 Role) {p a : Site 6}
    (still : a ∈ seam_fixed raw) (live : p ∈ occupied raw 5) (edge : connected raw p a = true) :
    p ∈ seam_fixed raw := by
  obtain ⟨g,gg,ha⟩ := List.mem_flatten.mp still
  have group := stationaryGroups_subset _ gg
  have path : ConnectedIn (occupied raw 5) (connected raw) p a :=
    .step live edge (.seed (adhesionGroups_occupied raw 5 group ha) (by simp))
  exact List.mem_flatten.mpr ⟨g,gg,adhesionGroups_closed raw 5 group ha path⟩

private theorem seam_first_row_one (x : Skeleton sixFive) (q : Fin 6)
    (live : pinInput spatial x ⟨1,q⟩ ≠ .empty) : pinInput spatial x ⟨0,q⟩ = .P := by
  have foot : x 0 q ≠ .empty := by
    intro gap
    apply live
    rw [(prelift% pinInput_lift) x 0 q (by decide),show Grid.raw .empty x ⟨0,q⟩ = x 0 q from (prelift% raw_read) x 0 q,gap]
    split <;> rfl
  simp [(prelift% pinInput_floor),foot]

private theorem seam_base_crystal {first second : Skeleton sixFive} {early late : Fin 6}
    (g : SixFiveDoubleSlotGeometry first second early late) (q : Fin 6) (spine : q = 0 ∨ q = late) :
    pinInput spatial first ⟨2,q⟩ = .C := by
  rcases spine with rfl | rfl
  · exact g.anchor.2.2
  · exact g.tower.2.2.1

private theorem seam_odd_neighbor : ∀ (e l q : Fin 6),
    ((e = 2 ∧ l = 4) ∨ (e = 4 ∧ l = 2)) → q ≠ 0 → q ≠ e → q ≠ l →
    ∃ t : Fin 6, (t = 0 ∨ t = l) ∧ ringAdjacent q t = true ∧ seam_side q = seam_side t := by decide +kernel

private theorem seam_row_two_fixed {first second : Skeleton sixFive} {early late : Fin 6}
    (g : SixFiveDoubleSlotGeometry first second early late) (q : Fin 6)
    (role : pinInput spatial first ⟨2,q⟩ = .N) : (⟨2,q⟩ : Site 6) ∈ seam_fixed (pinInput spatial first) := by
  by_cases anchor : q = 0 ∨ q = late
  · exact seam_spine g q anchor 2 (by decide)
  by_cases e : q = early
  · exact Role.noConfusion (role.symm.trans (e.symm ▸ g.earlyBlank.1))
  obtain ⟨t,spine,near,_⟩ := seam_odd_neighbor early late q g.columns (fun h => anchor (.inl h)) e (fun h => anchor (.inr h))
  exact seam_fixed_from_edge _ (seam_spine g t spine 2 (by decide))
    ((occupied_iff _ _ _).mpr ⟨by change 2 < 5; decide,by rw [role]; decide⟩)
    (by simp [connected,role,seam_base_crystal g t spine,near])

private theorem seam_mobile_stays {first second : Skeleton sixFive} {early late : Fin 6}
    (g : SixFiveDoubleSlotGeometry first second early late)
    (gap : pinInput spatial first ⟨4,early⟩ = .empty ∨
      pinInput spatial first ⟨4,seam_earlyNeighbor early⟩ = .empty)
    (z : Nat) (q t : Fin 6) (fit : z < 5) (adj : ringAdjacent q t = true)
    (left : pinInput spatial first ⟨z,q⟩ = .N)
    (right : pinInput spatial first ⟨z,t⟩ = .N)
    (moveQ : (⟨z,q⟩ : Site 6) ∉ seam_fixed (pinInput spatial first))
    (moveT : (⟨z,t⟩ : Site 6) ∉ seam_fixed (pinInput spatial first)) : seam_side q = seam_side t := by
  let raw := pinInput spatial first
  have lateFixed (value : raw ⟨z,late⟩ = .N) : (⟨z,late⟩ : Site 6) ∈ seam_fixed raw := by
    by_cases low : z < 3
    · exact seam_spine g late (.inr rfl) z low
    have f3 := (prelift% above_fixed) raw 2 late (by decide) (seam_spine g late (.inr rfl) 2 (by decide))
      (by change pinInput spatial first ⟨3,late⟩ ≠ .empty; rw [g.tower.2.2.2]; decide)
    have rows : z = 3 ∨ z = 4 := by omega
    rcases rows with rfl | rfl
    · exact f3
    · exact (prelift% above_fixed) raw 3 late (by decide) f3 (by rw [value]; decide)
  have rows : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega
  rcases rows with rfl | rfl | rfl | rfl | rfl
  · exact (moveQ ((prelift% ground_fixed) raw q (fun h => Role.noConfusion (h.symm.trans left)))).elim
  · have qLive : raw ⟨1,q⟩ ≠ .empty := fun h => Role.noConfusion (h.symm.trans left)
    have foot := seam_first_row_one first q qLive
    exact (moveQ ((prelift% above_fixed) raw 0 q (by decide)
      ((prelift% ground_fixed) raw q (fun h => Role.noConfusion (h.symm.trans foot))) qLive)).elim
  · exact (moveQ (seam_row_two_fixed g q left)).elim
  all_goals
    by_cases same : seam_side q = seam_side t
    · exact same
    · exfalso
      have edgeCases : ∀ e l q t : Fin 6, ((e = 2 ∧ l = 4) ∨ (e = 4 ∧ l = 2)) →
          ringAdjacent q t = true → seam_side q ≠ seam_side t →
          q = l ∨ t = l ∨ (q = e ∧ t = seam_earlyNeighbor e) ∨ (t = e ∧ q = seam_earlyNeighbor e) := by decide +kernel
      rcases edgeCases early late q t g.columns adj same with eq | eq | ⟨eq,partner⟩ | ⟨eq,partner⟩
      · exact moveQ (eq.symm ▸ lateFixed (eq ▸ left))
      · exact moveT (eq.symm ▸ lateFixed (eq ▸ right))
      · subst q; subst t
        first | exact Role.noConfusion (left.symm.trans g.earlyBlank.2) |
          exact gap.elim (fun h => Role.noConfusion (left.symm.trans h)) (fun h => Role.noConfusion (right.symm.trans h))
      · subst q; subst t
        first | exact Role.noConfusion (right.symm.trans g.earlyBlank.2) |
          exact gap.elim (fun h => Role.noConfusion (right.symm.trans h)) (fun h => Role.noConfusion (left.symm.trans h))


local macro "physics%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.Physics 0 |>.str "TMAM") n.getId.toString)

private theorem seam_moved_support {first second : Skeleton sixFive} {early late : Fin 6}
    (g : SixFiveDoubleSlotGeometry first second early late)
    (gap : pinInput spatial first ⟨4,early⟩ = .empty ∨
      pinInput spatial first ⟨4,seam_earlyNeighbor early⟩ = .empty)
    (view : Raw 6 Role) (d : Site 6)
    (live : d ∈ occupied (Grid.raw .empty (pin spatial first)) 5) (above : 0 < d.z)
    (moving : d ∉ seam_fixed (pinInput spatial first))
    (reads : ∀ q : Fin 6, seam_side q = seam_side d.q →
      view ⟨d.z,q⟩ = Grid.raw .empty (pin spatial first) ⟨d.z,q⟩) :
    ∃ u v, ConnectedIn (occupied view 5) (connected view) d u ∧
      v ∈ occupied (Grid.raw .empty (pin spatial first)) 5 ∧ lowerStep u v = true ∧
      u.z = d.z ∧ seam_side v.q = seam_side d.q := by
  let raw := pinInput spatial first
  let fixed := seam_fixed raw
  let blocks := (physics% movingLayers) raw 5 fixed
  have fits := ((occupied_iff _ _ _).mp live).1
  obtain ⟨src,origin⟩ := collapse_has_origin sixFive raw 5 live
  have column := settlement_column raw 5 [] origin
  change (_,_) ∈ fixed.map (fun p => (p,p)) ++ blocks.foldl ((physics% land) fixed) [] at origin
  rcases List.mem_append.mp origin with stay | drop
  · obtain ⟨p,hp,eq⟩ := List.mem_map.mp stay
    cases eq
    exact (moving hp).elim
  rcases lands_support fixed blocks [] drop above with impossible | ⟨block,bm,sm,row,u,um,v,uv,step,blocker⟩
  · simp at impossible
  obtain ⟨z,zFits,layer⟩ := movingLayers_member raw 5 fixed bm
  have member (p : Site 6) (hp : p ∈ block) : p.z = z ∧ p ∉ fixed ∧ raw p ≠ .C ∧ raw p ≠ .empty := by
    obtain ⟨atRow,hp'⟩ := layer p hp
    obtain ⟨occ,test⟩ := List.mem_filter.mp hp'
    obtain ⟨notFixed,notC⟩ := Bool.and_eq_true_iff.mp test
    exact ⟨atRow,by simpa using notFixed,bne_iff_ne.mp notC,((occupied_iff _ _ _).mp occ).2⟩
  have across (a b : Site 6) (ha : a ∈ block) (hb : b ∈ block) (bond : connected raw a b = true) :
      seam_side a.q = seam_side b.q := by
    obtain ⟨haZ,haF,haC,_⟩ := member a ha
    obtain ⟨hbZ,hbF,hbC,_⟩ := member b hb
    have roles : raw a = .N ∧ raw b = .N ∧ ringAdjacent a.q b.q = true := by
      have material (u : Site 6) (hu : u ∈ block) (notPin : raw u ≠ .P) : raw u = .N := by
        obtain ⟨_,_,notC,live⟩ := member u hu
        cases h : raw u
        · exact (live h).elim
        · rfl
        · exact (notC h).elim
        · exact (notPin h).elim
      have flat : (raw a != .empty && raw b != .empty && raw a != .P && raw b != .P &&
          a.z == b.z && ringAdjacent a.q b.q) = true := by
        simpa only [connected,bne_iff_ne, Bool.or_eq_true_iff, Bool.and_eq_true_iff,beq_iff_eq,haC,false_and,false_or] using bond
      have h := Bool.and_eq_true_iff.mp flat
      have guards := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.1).1)
      exact ⟨material a ha (bne_iff_ne.mp (Bool.and_eq_true_iff.mp guards.1).2),
        material b hb (bne_iff_ne.mp guards.2),h.2⟩
    have ap : a = ⟨z,a.q⟩ := by cases a; exact congrArg (fun k => Site.mk k _) haZ
    have bp : b = ⟨z,b.q⟩ := by cases b; exact congrArg (fun k => Site.mk k _) hbZ
    exact seam_mobile_stays g gap z a.q b.q zFits roles.2.2
      (ap ▸ roles.1) (bp ▸ roles.2.1) (ap ▸ haF) (bp ▸ hbF)
  have same (p : Site 6) (hp : p ∈ block) : seam_side p.q = seam_side src.q := by
    have walk := movingLayers_path raw 5 fixed bm hp sm
    unfold ConnectedIn at walk
    induction walk with
    | seed _ equal => exact congrArg (fun s : Site 6 => seam_side s.q) (of_decide_eq_true equal)
    | step a edge rest ih => exact (across _ _ a (reaches_domain rest) edge).trans (ih (reaches_domain rest))
  let atDest (p : Site 6) : Site 6 := ⟨d.z,p.q⟩
  have atView (p : Site 6) (hp : p ∈ block) : atDest p ∈ occupied view 5 ∧ view (atDest p) = raw p := by
    have read := reads p.q ((same p hp).trans (congrArg seam_side column.symm))
    have role := (collapse_read_origin sixFive raw 5 (List.mem_append_right _ (row p hp)) fits).2
    exact ⟨(occupied_iff _ _ _).mpr ⟨fits,fun h => (member p hp).2.2.2 ((read.trans role).symm.trans h)⟩,read.trans role⟩
  have projected : ConnectedIn (occupied view 5) (connected view) (atDest src) (atDest u) := by
    apply reaches_map block (occupied view 5) (connected raw) (connected view) _ _ atDest
      (fun p hp => (atView p hp).1) _ _ (movingLayers_path raw 5 fixed bm sm um)
    · intro a ha b hb edge
      simp only [connected] at edge ⊢
      rw [(atView a ha).2,(atView b hb).2]
      simpa [atDest,(member a ha).1,(member b hb).1] using edge
    · intro p hp hit
      have eq := of_decide_eq_true hit
      subst p
      exact .seed (atView u um).1 (by simp)
  have sourceHere : atDest src = d := by cases d; exact congrArg (Site.mk _) column.symm
  have vFits : v.z < 5 := by omega
  have bottom : v ∈ occupied (Grid.raw .empty (pin spatial first)) 5 := by
    rcases blocker with held | ⟨source,landed⟩
    · obtain ⟨h,hf,hp⟩ := List.mem_flatten.mp held
      exact (collapse_read_origin sixFive raw 5 (settlement_keeps_fixed raw 5 [] hf hp) vFits).1
    · exact (collapse_read_origin sixFive raw 5 (List.mem_append_right _ landed) vFits).1
  exact ⟨atDest u,v,sourceHere ▸ projected,bottom,by simp [atDest,lowerStep,uv,step],rfl,
    (congrArg seam_side uv.symm).trans ((same u um).trans (congrArg seam_side column.symm))⟩


private def seam_projection (x : Skeleton sixFive) (keep : Fin 6 → Bool) : Skeleton sixFive :=
  fun z q => if keep q then x z q else .empty

private theorem seam_normalized_grounded {first second : Skeleton sixFive} {early late : Fin 6}
    (g : SixFiveDoubleSlotGeometry first second early late) (rules : A first)
    (between : StackAppend (pin spatial first) second)
    (gap : pinInput spatial first ⟨4,early⟩ = .empty ∨
      pinInput spatial first ⟨4,seam_earlyNeighbor early⟩ = .empty)
    (keep : Fin 6 → Bool) (region : ∀ q t, seam_side q = seam_side t → keep q = keep t) :
    G (seam_projection (sixFiveReplayTower (pin spatial first) late) keep) := by
  let raw := pinInput spatial first
  let out := Grid.raw Role.empty (pin spatial first)
  let x := seam_projection (sixFiveReplayTower (pin spatial first) late) keep
  let view := Grid.raw Role.empty x
  let path (p : Site 6) := Reaches (occupied view 5) (supportWalk view) (·.z == 0) p
  have role (p : Site 6) (fit : p.z < 5) : view p =
      if keep p.q then (if p.z < 3 then out p else if p.q = late then .C else .empty) else .empty := by
    by_cases low : p.z < 3 <;> simp [view,x,seam_projection,sixFiveReplayTower,out,Grid.raw,fit,low]
  have keeps (p : Site 6) (fit : p.z < 5) (live : view p ≠ .empty) : keep p.q = true := by
    cases eq : keep p.q
    · exact (live ((role p fit).trans (by simp [eq]))).elim
    · rfl
  have lowRead (p : Site 6) (low : p.z < 3) (yes : keep p.q = true) : view p = out p := by
    rw [role p (by omega)]; simp [yes,low]
  have base (q : Fin 6) (spine : q = 0 ∨ q = late) : out ⟨2,q⟩ = .C :=
    ((prelift% at_fixed) raw ⟨2,q⟩ (by change 2 < 5; decide) (seam_spine g q spine 2 (by decide))).trans (seam_base_crystal g q spine)
  have ctrl := sixFive_pin_K_of_A first rules
  have pref := stackAppend_columnPrefix ctrl between
  have pathAll : ∀ z : Nat, ∀ p : Site 6, p.z = z → p ∈ occupied view 5 → path p := by
    intro z
    induction z using Nat.strongRecOn with
    | ind z prev =>
      intro p atZ hp
      obtain ⟨fit,inView⟩ := (occupied_iff _ _ _).mp hp
      have yes := keeps p fit inView
      by_cases atFloor : p.z = 0
      · exact .seed hp (by simp [atFloor])
      have down (u v : Site 6) (hu : u ∈ occupied view 5) (same : u.z = z)
          (vLive : view v ≠ .empty) (edge : lowerStep u v = true) : path u := by
        have heights := beq_iff_eq.mp (Bool.and_eq_true_iff.mp edge).2
        exact .step hu (by simp [supportWalk,edge]) (prev v.z (by omega) v rfl
          ((occupied_iff _ _ _).mpr ⟨by omega,vLive⟩))
      have directly (u : Site 6) (hu : u ∈ occupied view 5) (same : u.z = z)
          (foot : view {u with z := u.z - 1} ≠ .empty) : path u := by
        have rise : u.z = u.z - 1 + 1 := by omega
        exact down u _ hu same foot (by simp [lowerStep,rise.symm])
      by_cases low : p.z < 3
      · have here := lowRead p low yes
        by_cases still : p ∈ seam_fixed raw
        · have value := ((prelift% at_fixed) raw p fit still)
          obtain ⟨row,q⟩ := p
          change row < 3 at low
          change row ≠ 0 at atFloor
          have rows : row = 1 ∨ row = 2 := by omega
          rcases rows with rfl | rfl
          · have live : raw ⟨1,q⟩ ≠ .empty := fun h => inView (here.trans (value.trans h))
            have floor := seam_first_row_one first q live
            have below := (prelift% ground_fixed) raw q (fun h => Role.noConfusion (h.symm.trans floor))
            apply directly _ hp atZ
            change view ⟨0,q⟩ ≠ .empty
            exact fun h => Role.noConfusion (h.symm.trans ((lowRead ⟨0,q⟩ (by change 0 < 3; decide) yes).trans
              (((prelift% at_fixed) raw ⟨0,q⟩ (by change 0 < 5; decide) below).trans floor)))
          · have packed (t : Fin 6) (spine : t = 0 ∨ t = late) (kept : keep t = true) : view ⟨1,t⟩ ≠ .empty := by
              have floor : raw ⟨1,t⟩ ≠ .empty := by rcases spine with rfl | rfl; exact g.anchor.2.1; exact g.tower.2.1
              exact fun h => floor (((lowRead ⟨1,t⟩ (by change 1 < 3; decide) kept).trans
                ((prelift% at_fixed) raw ⟨1,t⟩ (by change 1 < 5; decide) (seam_spine g t spine 1 (by decide)))).symm.trans h)
            by_cases spine : q = 0 ∨ q = late
            · exact directly _ hp atZ (packed q spine yes)
            by_cases needle : out ⟨2,q⟩ = .P
            · have supported := (Bool.and_eq_true_iff.mp ctrl).1
              exact directly _ hp atZ (fun h => (supportedPins_iff _ _).mp supported 1 (by decide) q needle (by decide)
                ((lowRead ⟨1,q⟩ (by change 1 < 3; decide) yes).symm.trans h))
            by_cases qe : q = early
            · exact (inView (here.trans (value.trans (qe.symm ▸ g.earlyBlank.1)))).elim
            have noCrystal : out ⟨2,q⟩ ≠ .C := by
              intro crystal
              have eq := columnPrefix_keeps pref ⟨2,q⟩ (fun h => Role.noConfusion (h.symm.trans crystal))
              exact spine ((g.secondCrystals q).mp (((prelift% raw_read) second 2 q).symm.trans (eq.trans crystal)))
            have ordinary : out ⟨2,q⟩ = .N := by
              have live : out ⟨2,q⟩ ≠ .empty := fun h => inView (here.trans h)
              cases h : out ⟨2,q⟩
              · exact (live h).elim
              · rfl
              · exact (noCrystal h).elim
              · exact (needle h).elim
            obtain ⟨t,type,near,same⟩ := seam_odd_neighbor early late q g.columns
              (fun h => spine (.inl h)) qe (fun h => spine (.inr h))
            have kept : keep t = true := (region q t same).symm.trans yes
            have crystal := (lowRead ⟨2,t⟩ (by change 2 < 3; decide) kept).trans (base t type)
            have ht : (⟨2,t⟩ : Site 6) ∈ occupied view 5 :=
              (occupied_iff _ _ _).mpr ⟨by change 2 < 5; decide,fun h => Role.noConfusion (h.symm.trans crystal)⟩
            exact .step hp (by simp [supportWalk,connected,here.trans ordinary,crystal,near])
              (directly ⟨2,t⟩ ht atZ (packed t type kept))
        · have present : p ∈ occupied out 5 := (occupied_iff _ _ _).mpr ⟨fit,here ▸ inView⟩
          obtain ⟨u,v,route,live,edge,same,inside⟩ := seam_moved_support g gap view p present
            (Nat.pos_of_ne_zero atFloor) still (fun q eq => lowRead ⟨p.z,q⟩ low ((region q p.q eq).trans yes))
          have vLow : v.z < 3 := by have := beq_iff_eq.mp (Bool.and_eq_true_iff.mp edge).2; omega
          have vRead := lowRead v vLow ((region v.q p.q inside).trans yes)
          have step := down u v (reaches_domain (connectedIn_symm (fun a b h => connected_symmetric _ _ _ ▸ h) route))
            (same.trans atZ) (fun h => ((occupied_iff _ _ _).mp live).2 (vRead.symm.trans h)) edge
          exact reaches_map (occupied view 5) (occupied view 5) (connected view) (supportWalk view) (fun t => decide (t = u)) (·.z == 0) id
            (fun _ h => h) (fun _ _ _ _ h => Bool.or_eq_true_iff.mpr (.inl h))
            (fun t _ h => (of_decide_eq_true h).symm ▸ step) route
      · have tag : p.q = late := by
          by_cases h : p.q = late
          · exact h
          · exact (inView ((role p fit).trans (by simp [yes,low,h]))).elim
        apply directly _ hp atZ
        intro empty
        have rows : p.z = 3 ∨ p.z = 4 := by omega
        rcases rows with row | row
        · have lowSite : ({p with z := p.z-1} : Site 6) = ⟨2,late⟩ := by
            cases p
            exact Site.mk.injEq .. |>.mpr ⟨by omega,tag⟩
          rw [lowSite,(lowRead ⟨2,late⟩ (by change 2 < 3; decide) (tag ▸ yes)).trans (base late (.inr rfl))] at empty
          exact Role.noConfusion empty
        · have lower : ({p with z := p.z-1} : Site 6) = ⟨3,late⟩ := by
            cases p
            exact Site.mk.injEq .. |>.mpr ⟨by omega,tag⟩
          rw [lower,role ⟨3,late⟩ (by change 3 < 5; decide)] at empty
          simp [tag ▸ yes] at empty
  exact grounded_of_walks x (fun p hp => pathAll p.z p rfl hp)


local macro "peel%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.SixFivePeel 0 |>.str "TMAM") n.getId.toString)

private theorem seam_peels_of_low_gaps (x : Skeleton sixFive) (ground : G x)
    (gaps : ∀ z < 5, 0 < z → Grid.raw .empty x ⟨z-1,1⟩ = .empty →
      (peel% material65) (Grid.raw .empty x ⟨z,1⟩) = true →
      (z = 1 ∨ z = 2) ∧ Grid.raw .empty x ⟨z,1⟩ = .N) : peels65 x = true := by
  let raw := Grid.raw Role.empty x
  let bad (z : Nat) := z < 5 ∧ 0 < z ∧ raw ⟨z-1,1⟩ = .empty ∧ (peel% material65) (raw ⟨z,1⟩) = true
  have passes (q : Fin 6) (supports : ∀ z, bad z → (peel% material65) (raw ⟨z,q⟩) = true) :
      (peel% holds65) (fun z => raw ⟨z,1⟩) (fun z => raw ⟨z,q⟩) = true := by
    apply ((peel% holds65_iff) _ _).mpr
    intro z fit pos gap live
    exact ⟨z,fit,supports z ⟨fit,pos,gap,live⟩,Or.inl rfl⟩
  classical
  by_cases has : ∃ z, bad z
  · obtain ⟨row,hit⟩ := has
    have ⟨which,ordinary⟩ := gaps row hit.1 hit.2.1 hit.2.2.1 hit.2.2.2
    have unique (z : Nat) (other : bad z) : z = row := by
      have ⟨oneOrTwo,n⟩ := gaps z other.1 other.2.1 other.2.2.1 other.2.2.2
      rcases which with rfl | rfl <;> rcases oneOrTwo with rfl | rfl
      · rfl
      · exact Role.noConfusion (ordinary.symm.trans other.2.2.1)
      · exact Role.noConfusion (n.symm.trans hit.2.2.1)
      · rfl
    have occupiedCell : (⟨row,1⟩ : Site 6) ∈ occupied raw 5 :=
      (occupied_iff _ _ _).mpr ⟨hit.1,fun h => Role.noConfusion (h.symm.trans ordinary)⟩
    have route := grounded_walk_in x ground raw 5 (fun _ h => ⟨h,rfl⟩) occupiedCell
    cases route with
    | seed _ stop => have zero : row = 0 := beq_iff_eq.mp stop; omega
    | @step _ v _ edge rest =>
      rcases Bool.or_eq_true_iff.mp edge with bond | below
      · have read : Grid.raw .empty x ⟨row,1⟩ = .N := ordinary
        have contact : (raw v != .empty && raw v != .P && row == v.z && ringAdjacent (1 : Fin 6) v.q) = true := by
          change connected raw ⟨row,1⟩ v = true at bond
          have exactRole : raw ⟨row,1⟩ = .N := ordinary
          simp only [connected] at bond
          rw [exactRole] at bond
          simpa using bond
        have facts := Bool.and_eq_true_iff.mp contact
        have height : v.z = row := (beq_iff_eq.mp (Bool.and_eq_true_iff.mp facts.1).2).symm
        have eq : v = ⟨row,v.q⟩ := by cases v; exact congrArg (fun z => Site.mk z _) height
        have material : (peel% material65) (raw ⟨row,v.q⟩) = true := by
          rw [← eq]
          exact (Bool.and_eq_true_iff.mp facts.1).1
        have columns : ∀ q : Fin 6, ringAdjacent 1 q = true → q = 0 ∨ q = 2 := by decide
        have pass := passes v.q (fun z other => (unique z other).symm ▸ material)
        apply Bool.or_eq_true_iff.mpr
        rcases columns v.q facts.2 with h | h
        · right
          change (peel% holds65) (fun z => raw ⟨z,1⟩) (fun z => raw ⟨z,0⟩) = true
          rw [← h]; exact pass
        · left
          change (peel% holds65) (fun z => raw ⟨z,1⟩) (fun z => raw ⟨z,2⟩) = true
          rw [← h]; exact pass
      · obtain ⟨col,lower⟩ := Bool.and_eq_true_iff.mp below
        have heights : row = v.z + 1 := beq_iff_eq.mp lower
        have vRow : v.z = row - 1 := by omega
        have eq : v = ⟨row-1,1⟩ := by
          cases v
          exact Site.mk.injEq .. |>.mpr ⟨vRow,(beq_iff_eq.mp col).symm⟩
        exact (((occupied_iff _ _ _).mp (reaches_domain rest)).2 (eq.symm ▸ hit.2.2.1)).elim
  · exact Bool.or_eq_true_iff.mpr (.inl (passes 2 (fun z h => (has ⟨z,h⟩).elim)))


private theorem seam_gaps (x : Skeleton sixFive) (rules : A x)
    (rowTwoFeet : x 2 1 = .C → x 1 1 ≠ .empty)
    (blankThree : x 3 1 = .empty) (blankFour : x 4 1 = .empty)
    (z : Nat) (fits : z < 5) (pos : 0 < z) (gap : Grid.raw .empty x ⟨z-1,1⟩ = .empty)
    (solid : (peel% material65) (Grid.raw .empty x ⟨z,1⟩) = true) :
    (z = 1 ∨ z = 2) ∧ Grid.raw .empty x ⟨z,1⟩ = .N := by
  let raw := Grid.raw Role.empty x
  obtain ⟨blank,notPin⟩ := ((peel% material65_iff) (raw ⟨z,1⟩)).mp solid
  have below : z = 1 ∨ z = 2 := by
    have casesZ : z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega
    rcases casesZ with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (blank (((prelift% raw_read) x 3 1).trans blankThree)).elim
    · exact (blank (((prelift% raw_read) x 4 1).trans blankFour)).elim
  have notCrystal : raw ⟨z,1⟩ ≠ .C := by
    intro crystal
    rcases below with rfl | rfl
    · obtain ⟨j,hj,value,_⟩ := ((admissible_iff_column_rules x).mp rules).2.2.1 1 (by decide) 1 crystal (by decide) gap
      have zero : j = 0 := by omega
      subst j
      exact Role.noConfusion (gap.symm.trans value)
    · exact rowTwoFeet (((prelift% raw_read) x 2 1).symm.trans crystal)
        (((prelift% raw_read) x 1 1).symm.trans gap)
  refine ⟨below,?_⟩
  change raw ⟨z,1⟩ = .N
  cases h : raw ⟨z,1⟩
  · exact (blank h).elim
  · rfl
  · exact (notCrystal h).elim
  · exact (notPin h).elim

private theorem seam_rules_mask (x : Skeleton sixFive) (side : Side) (rules : A x) : A (stripMask x side) := by
  intro q
  cases h : side.keeps q
  · simp only [stripMask,h,Bool.false_eq_true,ite_false]
    decide
  · simpa only [stripMask,h,ite_true] using rules q

private theorem seam_certificate (start : Skeleton sixFive) (legal : A start)
    (ground : ∀ keep : Fin 6 → Bool, (∀ q t, seam_side q = seam_side t → keep q = keep t) →
      G (seam_projection start keep))
    (above : ∀ q : Fin 6, q = 0 ∨ q = 3 → start 3 q = .empty ∧ start 4 q = .empty)
    (foot : start 1 0 ≠ .empty) (noCrystal : start 2 3 ≠ .C) : SixFiveReplaySeam start := by
  have full : seam_projection start (fun _ => true) = start := rfl
  change SixFiveReplaySeam start
  have globalGround : G start := full ▸ ground _ (fun _ _ _ => rfl)
  refine ⟨grounded_stable start globalGround,1,?_⟩
  let front := stripMask (rotate start 1) .front
  let back := rotate (stripMask (rotate start 1) .back) 3
  have frontEq : front = rotate (seam_projection start seam_side) 1 := by
    funext z q
    have test : ∀ q : Fin 6, seam_side (unturnCol (c := sixFive) q 1) = Side.front.keeps q := by decide
    change (if Side.front.keeps q then start z (unturnCol q 1) else .empty) =
      (if seam_side (unturnCol (c := sixFive) q 1) then start z (unturnCol q 1) else .empty)
    rw [test]
  have backEq : back = rotate (seam_projection start (fun q => !seam_side q)) 4 := by
    funext z q
    have cols : ∀ q : Fin 6, unturnCol (c := sixFive) (unturnCol q 3) 1 = unturnCol (c := sixFive) q 4 := by decide
    have tags : ∀ q : Fin 6, Side.back.keeps (unturnCol (c := sixFive) q 3) = !seam_side (unturnCol (c := sixFive) q 4) := by decide
    change (if Side.back.keeps (unturnCol (c := sixFive) q 3) then start z (unturnCol (unturnCol q 3) 1) else .empty) =
      (if !seam_side (unturnCol (c := sixFive) q 4) then start z (unturnCol q 4) else .empty)
    rw [cols,tags]
  have gFront : G front := frontEq.symm ▸ grounded_rotate _ 1 (ground seam_side (fun _ _ eq => eq))
  have gBack : G back := backEq.symm ▸ grounded_rotate _ 4 (ground _ (fun _ _ eq => congrArg Bool.not eq))
  have rotateA (u : Skeleton sixFive) (ok : A u) (k : Nat) : A (rotate u k) := fun q => ok (unturnCol q k)
  have aFront : A front := seam_rules_mask _ .front (rotateA start legal 1)
  have aBack : A back := rotateA _ (seam_rules_mask _ .back (rotateA start legal 1)) 3
  have frontFoot : front 1 1 ≠ .empty := foot
  have ⟨frontThree,frontFour⟩ := above 0 (.inl rfl)
  have ⟨backThree,backFour⟩ := above 3 (.inr rfl)
  have backFoot : back 2 1 = .C → back 1 1 ≠ .empty := fun h => (noCrystal h).elim
  have frontPeel := seam_peels_of_low_gaps front gFront (seam_gaps front aFront (fun _ => frontFoot) frontThree frontFour)
  have backPeel := seam_peels_of_low_gaps back gBack (seam_gaps back aBack backFoot backThree backFour)
  change (Stable front ∧ peels65 front = true) ∧ (Stable back ∧ peels65 back = true)
  exact ⟨⟨grounded_stable front gFront,frontPeel⟩,⟨grounded_stable back gBack,backPeel⟩⟩

private theorem seam_pin_eq (x : Skeleton sixFive) :
    pin spatial x = collapse sixFive .empty id (pinInput spatial x) 5 [] := rfl

-- Keep settlement opaque during elaboration of the trace certificate.
attribute [local irreducible] pin

private theorem seam_of_trace {r x first second : Skeleton sixFive} {early late : Fin 6}
    (trace : SixFiveTwoTrace r x first second) (root : SixFiveRoot r) (anchor : x 3 0 = .C)
    (noTop : ∀ q, x 4 q ≠ .C) (earlyDeleted : pinDeletes first ⟨1,early⟩)
    (lateDeleted : pinDeletes second ⟨2,late⟩) :
    SixFiveReplaySeam (sixFiveReplayTower (pin spatial first) late) := by
  have mf := stackAppend_preserves_spatialMake root.made_and_inv.1 trace.before
  have rules := spatialMake_implies_A first mf
  have g := sixFive_twoTrace_double_slot_geometry trace rules anchor earlyDeleted lateDeleted
  have carried (q : Fin 6) (tag : q = 0 ∨ q = late) : pin spatial first 2 q = .C :=
    stackAppend_crystal_source trace.between 2 q ((g.secondCrystals q).mpr tag)
  have live : NonemptyGrid spatial (pin spatial first) :=
    ⟨2,0,fun h => Role.noConfusion (h.symm.trans (carried 0 (.inl rfl)))⟩
  have mp : SpatialMake (pin spatial first) := MakeWith.unary .pin mf live
  have ms := stackAppend_preserves_spatialMake mp trace.between
  have anchorTop := sixFive_twoTrace_double_slot_anchor_top trace rules (spatialMake_implies_A second ms)
    anchor noTop earlyDeleted lateDeleted
  have gap := sixFive_doubleSlot_first_bridge trace rules anchor anchorTop earlyDeleted lateDeleted
  let start := sixFiveReplayTower (pin spatial first) late
  have legal : A start := sixFiveReplayTower_A (pin spatial first) late (spatialMake_implies_A (pin spatial first) mp) (carried late (.inr rfl))
  have ground (keep : Fin 6 → Bool) (region : ∀ q t, seam_side q = seam_side t → keep q = keep t) :
      G (seam_projection start keep) := seam_normalized_grounded g rules trace.between gap keep region
  have casesLate : ∀ e l : Fin 6, (e = 2 ∧ l = 4) ∨ (e = 4 ∧ l = 2) → l ≠ 0 ∧ l ≠ 3 := by decide
  have lateOther := casesLate early late g.columns
  have above (q : Fin 6) (col : q = 0 ∨ q = 3) : start 3 q = .empty ∧ start 4 q = .empty := by
    have apart : q ≠ late := fun h => col.elim (fun e => lateOther.1 (h.symm.trans e)) (fun e => lateOther.2 (h.symm.trans e))
    have eq : (if q = late then Role.C else .empty) = .empty := ite_eq_right apart
    exact ⟨eq,eq⟩
  have foot : start 1 0 ≠ .empty := by
    have rawFoot : Grid.raw .empty (pin spatial first) ⟨1,0⟩ = pinInput spatial first ⟨1,0⟩ := by
      rw [seam_pin_eq]
      exact (prelift% at_fixed) (pinInput spatial first) ⟨1,0⟩ (by decide) (seam_spine g 0 (.inl rfl) 1 (by decide))
    exact fun h => g.anchor.2.1 (rawFoot.symm.trans (((prelift% raw_read) (pin spatial first) 1 0).trans h))
  have noCrystal : start 2 3 ≠ .C := by
    intro crystal
    have rawValue : Grid.raw .empty (pin spatial first) ⟨2,3⟩ = .C := ((prelift% raw_read) (pin spatial first) 2 3).trans crystal
    have later := columnPrefix_keeps (stackAppend_columnPrefix (sixFive_pin_K_of_A first rules) trace.between)
      ⟨2,3⟩ (fun empty => Role.noConfusion (empty.symm.trans rawValue))
    have col := (g.secondCrystals 3).mp (((prelift% raw_read) second 2 3).symm.trans (later.trans rawValue))
    exact col.elim (show (3 : Fin 6) ≠ 0 by decide) (Ne.symm lateOther.2)
  exact seam_certificate start legal ground above foot noCrystal

/-- Every D2 trace admits the normalized seam required by one-pin replay. -/
theorem sixFive_doubleSlot_seam : SixFiveDoubleSlotSeam := @seam_of_trace

theorem sixFive_twoTrace_reduce_double_slot {r x first second : Skeleton sixFive}
    (trace : SixFiveTwoTrace r x first second) (root : SixFiveRoot r) (anchor : x 3 0 = .C)
    (noTop : ∀ q, x 4 q ≠ .C) (dirtyFirst : SixFiveLowSlot first 1) (dirtySecond : SixFiveLowSlot second 2) :
    ∃ r', SixFiveRoot r' ∧ SpatialMake r' ∧ TailForm r' x 1 := by
  obtain ⟨e,he⟩ := (sixFive_lowSlot_iff_row first 1 (by decide)).mp dirtyFirst
  obtain ⟨l,hl⟩ := (sixFive_lowSlot_iff_row second 2 (by decide)).mp dirtySecond
  exact sixFive_twoTrace_reduce_double_slot_of_seam trace root anchor noTop he hl
    (sixFive_doubleSlot_seam trace root anchor noTop he hl)

theorem six_5l_no_top_crystal_le_one_of_clean (clean : SixFiveCleanSlotReduce)
    (x : Skeleton sixFive) (made : SpatialMake x) (stable : Stable x) (noTop : ∀ q, x 4 q ≠ .C) :
    ∃ r p, SixFiveRoot r ∧ SpatialMake r ∧ TailForm r x p ∧ p ≤ 1 :=
  six_5l_no_top_crystal_le_one_of_replay sixFive_doubleSlot_seam clean x made stable noTop

end TMAM
