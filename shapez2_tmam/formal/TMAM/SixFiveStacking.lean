import TMAM.SixFiveClosure

namespace TMAM

-- Canonical component lists let the lower groups retain their identities across the empty row.
local macro "physics%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.Physics 0 |>.str "TMAM") name.getId.toString)

private theorem stack_read_lower (D U : Skeleton c) (p : Site c.n) (low : p.z ≤ c.H) :
    stackInput spatial D U p = Grid.raw .empty D p := by
  simp [stackInput, spatial, show p.z < c.H + 1 by omega]

private theorem stack_gap (D U : Skeleton c) (q : Fin c.n) :
    stackInput spatial D U ⟨c.H,q⟩ = .empty := by
  rw [stack_read_lower D U _ (by simp)]
  simp [Grid.raw]

private theorem stack_lower_occupied (D U : Skeleton c) (p : Site c.n) :
    p ∈ occupied (Grid.raw .empty D) c.H ↔
      p ∈ occupied (stackInput spatial D U) (2 * c.H + 1) ∧ p.z < c.H := by
  rw [occupied_iff,occupied_iff]
  constructor
  · rintro ⟨low,live⟩
    refine ⟨⟨by omega,?_⟩,low⟩
    rwa [stack_read_lower D U p (by omega)]
  · rintro ⟨⟨_,live⟩,low⟩
    refine ⟨low,?_⟩
    rwa [stack_read_lower D U p (by omega)] at live

private theorem stack_group_below_gap (D U : Skeleton c) {g : Group c.n}
    (hg : g ∈ adhesionGroups (stackInput spatial D U) (2 * c.H + 1))
    {p : Site c.n} (hp : p ∈ g) (low : p.z < c.H) : ∀ q ∈ g, q.z < c.H := by
  intro q hq
  exact (adhesionGroup_gap _ _ c.H (stack_gap D U) hg hp hq).mp low

private theorem group_filter_sites (raw : Raw n Role) (height : Nat) {g : Group n}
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

private theorem sites_prefix (n height extra : Nat) : ∃ tail,
    sites n (height + extra) = sites n height ++ tail ∧ ∀ p ∈ tail, height ≤ p.z := by
  induction extra with
  | zero => exact ⟨[],by simp,by simp⟩
  | succ extra ih =>
    obtain ⟨tail,eq,high⟩ := ih
    refine ⟨tail ++ (List.finRange n).map (Site.mk (height + extra)),?_,?_⟩
    · rw [Nat.add_succ]
      change (List.range (height+extra+1)).flatMap _ = _
      rw [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      change sites n (height+extra) ++ _ = _
      rw [eq,List.append_assoc]
    · intro p hp
      rcases List.mem_append.mp hp with old | fresh
      · exact high p old
      · obtain ⟨q,_,rfl⟩ := List.mem_map.mp fresh
        simp

private theorem stack_group_eq (D U : Skeleton c) {g h : Group c.n} {p : Site c.n}
    (small : g ∈ adhesionGroups (Grid.raw .empty D) c.H)
    (big : h ∈ adhesionGroups (stackInput spatial D U) (2*c.H+1)) (pg : p ∈ g) (ph : p ∈ h) : g = h := by
  let raw := Grid.raw .empty D
  let input := stackInput spatial D U
  have plow := ((occupied_iff raw c.H p).mp (adhesionGroups_occupied raw c.H small pg)).1
  have low := stack_group_below_gap D U big ph plow
  have forward {a : Site c.n} (ha : a ∈ g) : a ∈ h := by
    have path := adhesionGroups_connectedIn raw c.H small ha pg
    apply adhesionGroups_closed input (2*c.H+1) big ph
    apply reaches_map (occupied raw c.H) (occupied input (2*c.H+1)) (connected raw) (connected input) _ _ id
      (fun b hb => ((stack_lower_occupied D U b).mp hb).1) _ _ path
    · intro b hb d hd edge
      have tb := ((occupied_iff _ _ _).mp hb).1
      have td := ((occupied_iff _ _ _).mp hd).1
      change connected (stackInput spatial D U) b d = true
      simpa only [connected,stack_read_lower D U b (by omega),stack_read_lower D U d (by omega)] using edge
    · exact fun b hb atEnd => .seed ((stack_lower_occupied D U b).mp hb).1 atEnd
  have backward {a : Site c.n} (ha : a ∈ h) : a ∈ g := by
    have path := adhesionGroups_connectedIn input (2*c.H+1) big ha ph
    apply adhesionGroups_closed raw c.H small pg
    induction path with
    | seed alive atEnd => exact .seed ((stack_lower_occupied D U _).mpr ⟨alive,low _ ha⟩) atEnd
    | @step b d alive edge route ih =>
      have dh := adhesionGroups_closed input (2*c.H+1) big ph route
      have tb := low b ha
      have td := low d dh
      refine .step ((stack_lower_occupied D U b).mpr ⟨alive,tb⟩) ?_ (ih dh)
      change connected (stackInput spatial D U) b d = true at edge
      simpa only [connected,stack_read_lower D U b (by omega),stack_read_lower D U d (by omega)] using edge
  obtain ⟨tail,eq,high⟩ := sites_prefix c.n c.H (c.H+1)
  have domain : sites c.n (2*c.H+1) = sites c.n c.H ++ tail := by
    rw [show 2*c.H+1 = c.H+(c.H+1) by omega,eq]
  have extra : tail.filter (fun a => decide (a ∈ h)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a atTail
    intro present
    have ah : a ∈ h := of_decide_eq_true present
    exact (Nat.not_lt_of_ge (high a atTail)) (low a ah)
  rw [group_filter_sites _ _ small,group_filter_sites _ _ big,domain,List.filter_append,extra,List.append_nil]
  apply List.filter_congr
  intro a _
  exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using (Iff.intro forward backward))

private theorem stack_group_lower (D U : Skeleton c) {g : Group c.n}
    (member : g ∈ adhesionGroups (Grid.raw .empty D) c.H) :
    g ∈ adhesionGroups (stackInput spatial D U) (2*c.H+1) := by
  obtain ⟨p,ph⟩ := adhesionGroup_has_site _ _ member
  have live := (stack_lower_occupied D U p).mp (adhesionGroups_occupied _ _ member ph)
  obtain ⟨h,hh,hp⟩ := adhesionGroups_cover _ _ live.1
  exact stack_group_eq D U member hh ph hp ▸ hh

private theorem stack_group_restrict (D U : Skeleton c) {h : Group c.n} {p : Site c.n}
    (member : h ∈ adhesionGroups (stackInput spatial D U) (2*c.H+1)) (hp : p ∈ h) (low : p.z < c.H) :
    h ∈ adhesionGroups (Grid.raw .empty D) c.H := by
  have live := (stack_lower_occupied D U p).mpr ⟨adhesionGroups_occupied _ _ member hp,low⟩
  obtain ⟨g,gg,pg⟩ := adhesionGroups_cover _ _ live
  exact stack_group_eq D U gg member pg hp ▸ gg

private theorem stack_stationary_lower (D U : Skeleton c) {g : Group c.n}
    (member : g ∈ stationaryGroups (adhesionGroups (Grid.raw .empty D) c.H)) :
    g ∈ stationaryGroups (adhesionGroups (stackInput spatial D U) (2*c.H+1)) := by
  apply stationaryGroups_greatest _ (stationaryGroups (adhesionGroups (Grid.raw .empty D) c.H)) _ _ g member
  · intro h hh
    exact stack_group_lower D U (stationaryGroups_subset _ hh)
  · exact fun _ hh => stationaryGroups_supported _ hh

private theorem stack_stationary_restrict (D U : Skeleton c) {g : Group c.n} {p : Site c.n}
    (member : g ∈ stationaryGroups (adhesionGroups (stackInput spatial D U) (2*c.H+1)))
    (hp : p ∈ g) (low : p.z < c.H) : g ∈ stationaryGroups (adhesionGroups (Grid.raw .empty D) c.H) := by
  let groups := adhesionGroups (stackInput spatial D U) (2*c.H+1)
  let keep := (stationaryGroups groups).filter fun g => g.any (fun p => p.z < c.H)
  have source {g : Group c.n} (hg : g ∈ keep) : g ∈ stationaryGroups groups ∧ ∃ p ∈ g, p.z < c.H := by
    obtain ⟨hg,below⟩ := List.mem_filter.mp hg
    exact ⟨hg,by simpa only [List.any_eq_true,decide_eq_true_eq] using below⟩
  have inside : g ∈ keep := List.mem_filter.mpr ⟨member,List.any_eq_true.mpr ⟨p,hp,by simpa using low⟩⟩
  apply stationaryGroups_greatest _ keep _ _ g inside
  · intro h hh
    obtain ⟨fixed,q,hq,qLow⟩ := source hh
    exact stack_group_restrict D U (stationaryGroups_subset groups fixed) hq qLow
  · intro h hh
    obtain ⟨fixed,q,hq,qLow⟩ := source hh
    rcases stationaryGroups_supported groups fixed with ground | ⟨j,hj,ne,holds⟩
    · exact Or.inl ground
    · obtain ⟨a,ha,edge⟩ := List.any_eq_true.mp holds
      obtain ⟨b,hb,touch⟩ := List.any_eq_true.mp edge
      have aLow := stack_group_below_gap D U (stationaryGroups_subset groups fixed) hq qLow a ha
      have heights : a.z = b.z + 1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp touch).2
      exact Or.inr ⟨j,List.mem_filter.mpr ⟨hj,List.any_eq_true.mpr ⟨b,hb,by simpa using (show b.z < c.H by omega)⟩⟩,ne,holds⟩

private theorem stack_fixed_sites_lower_iff (D U : Skeleton c) (p : Site c.n) (low : p.z < c.H) :
    p ∈ (stationaryGroups (adhesionGroups (stackInput spatial D U) (2*c.H+1))).flatten ↔ p ∈ fixedSites D := by
  simp only [fixedSites,List.mem_flatten]
  constructor
  · rintro ⟨g,hg,hp⟩
    exact ⟨g,stack_stationary_restrict D U hg hp low,hp⟩
  · rintro ⟨g,hg,hp⟩
    exact ⟨g,stack_stationary_lower D U hg,hp⟩

/-- An empty row separates the feed from every stationary group of the lower input. -/
theorem stack_keeps_stable_lower (D U : Skeleton c) (stable : Stable D) {p : Site c.n}
    (live : p ∈ occupied (Grid.raw .empty D) c.H) :
    p ∈ (stationaryGroups (adhesionGroups (stackInput spatial D U) (2*c.H+1))).flatten := by
  obtain ⟨g,hg,hp⟩ := adhesionGroups_cover _ _ live
  exact List.mem_flatten.mpr ⟨g,stack_stationary_lower D U (stationaryGroups_of_stable D stable g hg),hp⟩

private theorem stack_stable_lower_origin (D U : Skeleton c) (stable : Stable D) {p : Site c.n}
    (live : p ∈ occupied (Grid.raw .empty D) c.H) :
    (p,p) ∈ settlement (stackInput spatial D U) (2*c.H+1) [] := by
  obtain ⟨g,hg,hp⟩ := List.mem_flatten.mp (stack_keeps_stable_lower D U stable live)
  exact settlement_keeps_fixed _ _ [] hg hp

private theorem stack_fresh_origin (D U : Skeleton c) (stable : Stable D) {p s : Site c.n}
    (hit : (p,s) ∈ settlement (stackInput spatial D U) (2*c.H+1) [])
    (vacant : Grid.raw .empty D p = .empty) : c.H ≤ s.z := by
  apply Classical.byContradiction
  intro high
  have live := settlement_preserves_occupied_source _ _ hit
  have old := (stack_lower_occupied D U s).mpr ⟨live,by omega⟩
  have same := settlement_unique_destination _ _ _ hit (stack_stable_lower_origin D U stable old)
  exact ((occupied_iff _ _ _).mp old).2 (same ▸ vacant)

/-- Real stacking preserves every stable lower column up to its top occupied cell. -/
theorem columnPrefix_stack_of_stable (D U : Skeleton c) (stable : Stable D) :
    ColumnPrefix D (stack spatial D U) := by
  let T := stack spatial D U
  intro q
  let rows := (List.finRange c.H).filter fun z => D z q != .empty
  have old (z : Fin c.H) (live : D z q ≠ .empty) : (⟨z.val,q⟩ : Site c.n) ∈ occupied (Grid.raw .empty D) c.H := by
    exact (occupied_iff _ _ _).mpr ⟨z.isLt,by simpa [Grid.raw,z.isLt] using live⟩
  have retains (z : Fin c.H) (live : D z q ≠ .empty) : T z q = D z q := by
    have value := (collapse_read_origin c _ (2*c.H+1) (stack_stable_lower_origin D U stable (old z live)) z.isLt).2
    rw [stack_read_lower D U ⟨z.val,q⟩ (Nat.le_of_lt z.isLt)] at value
    simpa [Grid.raw,z.isLt,T,stack,spatial] using value
  cases top : (rows.map Fin.val).max? with
  | none =>
    have empty (z : Fin c.H) : D z q = .empty := by
      apply Classical.byContradiction
      intro live
      have atRow : z ∈ rows := List.mem_filter.mpr ⟨by simp,by simpa using live⟩
      have atValue : z.val ∈ rows.map Fin.val := List.mem_map.mpr ⟨z,atRow,rfl⟩
      rw [List.max?_eq_none_iff.mp top] at atValue
      simp at atValue
    refine ⟨0,Nat.zero_le _,fun z => by simp [empty z],?_⟩
    intro z crystal
    have equal := stack_crystal_from_lower spatial (by decide) D U z q crystal
    change T z q = D z q at equal
    change T z q = .C at crystal
    rw [crystal,empty z] at equal
    contradiction
  | some last =>
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.max?_eq_some_iff.mp top).1
    have liveU : D u q ≠ .empty := by simpa using (List.mem_filter.mp hu).2
    have within (z : Fin c.H) (live : D z q ≠ .empty) : z.val < u.val+1 := by
      have hz : z ∈ rows := List.mem_filter.mpr ⟨by simp,by simpa using live⟩
      exact Nat.lt_succ_of_le ((List.max?_eq_some_iff.mp top).2 _ (List.mem_map.mpr ⟨z,hz,rfl⟩))
    refine ⟨u.val+1,u.isLt,?_,?_⟩
    · intro z
      by_cases live : D z q ≠ .empty
      · rw [ite_eq_left (within z live)]
        exact (retains z live).symm
      · have vacant : D z q = .empty := Classical.not_not.mp live
        rw [vacant]
        by_cases below : z.val < u.val+1
        · rw [ite_eq_left below]
          apply Classical.byContradiction
          intro new
          have active : (⟨z.val,q⟩ : Site c.n) ∈ occupied (Grid.raw .empty T) c.H :=
            (occupied_iff _ _ _).mpr ⟨z.isLt,by simpa [Grid.raw,z.isLt] using Ne.symm new⟩
          obtain ⟨s,origin⟩ := collapse_has_origin c (stackInput spatial D U) (2*c.H+1) active
          have high := stack_fresh_origin D U stable origin (by simp [Grid.raw,z.isLt,vacant])
          let p : Site c.n := ⟨z.val,q⟩
          let topSite : Site c.n := ⟨u.val,q⟩
          have col : q = s.q := settlement_column (stackInput spatial D U) (2*c.H+1) [] origin
          have depth := settlement_ordered (stackInput spatial D U) (2*c.H+1) []
            (topSite,topSite) (stack_stable_lower_origin D U stable (old u liveU)) (p,s) origin col
            (by change u.val < s.z; have := u.isLt; omega)
          change u.val < z.val at depth
          omega
        · rw [ite_eq_right below]
    · intro z crystal
      have role := (stack_crystal_from_lower spatial (by decide) D U z q crystal).symm.trans crystal
      exact within z (by simp [role])

theorem appendableDelta_stack_of_stable (D U : Skeleton c) (stable : Stable D) :
    AppendableDelta D (stack spatial D U) := by
  let T := stack spatial D U
  let raw := stackInput spatial D U
  let low := Grid.raw .empty D
  let after := Grid.raw .empty T
  let delta := deltaRaw D T
  let height := 2*c.H+1
  have pref := columnPrefix_stack_of_stable D U stable
  refine ⟨pref,columnPrefix_delta_crystal_free pref,?_⟩
  intro g hg
  obtain ⟨p,hp⟩ := adhesionGroup_has_site _ _ hg
  obtain ⟨bound,live⟩ := (occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ hg hp)
  by_cases ground : p.z = 0
  · exact ⟨p,hp,Or.inl ground⟩
  have lowEmpty : low p = .empty := by
    apply Classical.byContradiction
    intro filled
    exact live (by simp [deltaRaw,show Grid.raw .empty D p ≠ .empty from filled])
  have liveAfter : p ∈ occupied after c.H := by
    refine (occupied_iff _ _ _).mpr ⟨bound,?_⟩
    simpa [delta,deltaRaw,show Grid.raw .empty D p = .empty from lowEmpty,after] using live
  have moving : p ∉ (stationaryGroups (adhesionGroups raw height)).flatten := by
    intro fixed
    obtain ⟨h,hh,inside⟩ := List.mem_flatten.mp fixed
    have active := adhesionGroups_occupied raw height (stationaryGroups_subset _ hh) inside
    have nonempty := ((occupied_iff _ _ _).mp active).2
    exact nonempty ((stack_read_lower D U p (by omega)).trans lowEmpty)
  have keeps (a b : Site c.n) (pair : (a,b) ∈ settlement raw height []) (within : a.z < c.H)
      (unfixed : b ∉ (stationaryGroups (adhesionGroups raw height)).flatten) : delta a = after a := by
    have empty : low a = .empty := by
      apply Classical.byContradiction
      intro active
      have oa : a ∈ occupied low c.H := (occupied_iff _ _ _).mpr ⟨within,active⟩
      have retained := stack_stable_lower_origin D U stable oa
      have same := settlement_unique_origin raw height [] pair retained
      exact unfixed (same.symm ▸ stack_keeps_stable_lower D U stable oa)
    simp [delta,deltaRaw,show Grid.raw .empty D a = .empty from empty,after]
  obtain ⟨a,b,path,bLive,edge,_⟩ := collapse_projected_moved_support c raw height delta liveAfter
    (Nat.pos_of_ne_zero ground) moving keeps
  have back := connectedIn_symm (fun s t h => connected_symmetric delta s t ▸ h) path
  have part := adhesionGroups_closed delta c.H hg hp back
  have col := beq_iff_eq.mp (Bool.and_eq_true_iff.mp edge).1
  have depth := beq_iff_eq.mp (Bool.and_eq_true_iff.mp edge).2
  have below : ({a with z := a.z-1} : Site c.n) = b := by cases a; cases b; simp_all
  exact ⟨a,part,Or.inr (below.symm ▸ ((occupied_iff _ _ _).mp bLive).2)⟩

private theorem crystalFoot_of_A (D : Skeleton c) (rules : A D) : CrystalFoot (Grid.raw .empty D) c.H := by
  obtain ⟨_,pin,lower,_⟩ := (admissible_iff_column_rules D).mp rules
  intro z hz q crystal positive
  cases role : Grid.raw .empty D ⟨z-1,q⟩ with
  | empty => exact Or.inr (Or.inr (lower z hz q crystal positive role))
  | C => exact Or.inl rfl
  | P => exact Or.inr (Or.inl (fun t ht => pin z hz q crystal (z-1) (by omega) role t (by omega)))
  | N => exact Or.inr (Or.inr ⟨z-1,by omega,role,fun s lower upper => by omega⟩)

private theorem stack_preserves_A (D U : Skeleton c) (rules : A D) : A (stack spatial D U) := by
  have ⟨_,pins,_,bridge⟩ := (admissible_iff_column_rules D).mp rules
  have foot := stack_preserves_crystalFoot D U (crystalFoot_of_A D rules)
  apply (admissible_iff_column_rules _).mpr
  refine ⟨collapse_supported_pins c (stackInput spatial D U) _,stack_preserves_Q D U pins,?_,
    stack_preserves_crystalBridge D U bridge pins⟩
  intro z hz q crystal positive gap
  rcases foot z hz q crystal positive with near | full | stop
  · rw [near] at gap; contradiction
  · rw [full (z-1) (by omega)] at gap; contradiction
  · exact stop

private theorem cut_preserves_A (D : Skeleton c) (rules : A D) (side : Side) : A (cut spatial D side) := by
  have ⟨_,pins,_,bridge⟩ := (admissible_iff_column_rules D).mp rules
  have foot := cut_preserves_crystalFoot D side (crystalFoot_of_A D rules)
  apply (admissible_iff_column_rules _).mpr
  refine ⟨cut_supports_pins D side,cut_preserves_Q D pins side,?_,cut_preserves_crystalBridge D side bridge pins⟩
  intro z hz q crystal positive gap
  rcases foot z hz q crystal positive with near | full | stop
  · rw [near] at gap; contradiction
  · rw [full (z-1) (by omega)] at gap; contradiction
  · exact stop

private theorem old_below_fresh {D T : Skeleton c} (pref : ColumnPrefix D T) (p : Site c.n)
    (pLive : p ∈ occupied (deltaRaw D T) c.H) {s : Site c.n} (old : Grid.raw .empty D s ≠ .empty)
    (col : s.q = p.q) : s.z < p.z := by
  obtain ⟨z,q⟩ := p
  obtain ⟨w,r⟩ := s
  change r = q at col
  subst r
  obtain ⟨pFit,active⟩ := (occupied_iff _ _ _).mp pLive
  change z < c.H at pFit
  have sFit : w < c.H := by
    apply Nat.lt_of_not_ge
    intro high
    exact old (by simp [Grid.raw,Nat.not_lt_of_ge high])
  obtain ⟨cap,_,keeps,_⟩ := pref q
  have fresh : cap ≤ z := by
    apply Nat.le_of_not_gt
    intro low
    have same : D ⟨z,pFit⟩ q = T ⟨z,pFit⟩ q := by simpa [low] using keeps ⟨z,pFit⟩
    exact active (by simp [deltaRaw,Grid.raw,pFit,same])
  have retained : w < cap := by
    apply Classical.byContradiction
    intro high
    exact old (by simpa [Grid.raw,sFit,high] using keeps ⟨w,sFit⟩)
  change w < z
  omega

private theorem new_sites_have_paths65 (D T : Skeleton sixFive) (inv : SixFiveStableInv D)
    (growth : AppendableDelta D T) {p : Site 6} (fresh : p ∈ occupied (deltaRaw D T) 5) :
    Reaches (occupied (Grid.raw .empty T) 5) (supportWalk (Grid.raw .empty T))
      (supportSeed (Grid.raw .empty T) true) p := by
  let a := Grid.raw .empty D
  let b := Grid.raw .empty T
  let delta := deltaRaw D T
  let groups := adhesionGroups a 5
  let seed := supportSeed b true
  have oldCopy (s : Site 6) (h : s ∈ occupied a 5) : s ∈ occupied b 5 ∧ b s = a s := by
    have ⟨fit,live⟩ := (occupied_iff _ _ _).mp h
    have reads : b s = a s := columnPrefix_keeps growth.1 s live
    exact ⟨(occupied_iff _ _ _).mpr ⟨fit,fun gone => live (reads.symm.trans gone)⟩,reads⟩
  have freshCopy (s : Site 6) (h : s ∈ occupied delta 5) : s ∈ occupied b 5 ∧ b s = delta s := by
    have ⟨fit,live⟩ := (occupied_iff _ _ _).mp h
    have empty : a s = .empty := by
      cases r : a s <;> first | rfl | exact (live (by simp [delta,deltaRaw,show Grid.raw .empty D s = _ from r])).elim
    have reads : b s = delta s := by simp [delta,deltaRaw,b,show Grid.raw .empty D s = .empty from empty]
    exact ⟨(occupied_iff _ _ _).mpr ⟨fit,fun gone => live (reads.symm.trans gone)⟩,reads⟩
  suffices builds : ∀ (z : Nat) (s : Site 6), s.z = z → s ∈ occupied delta 5 →
      Reaches (occupied b 5) (supportWalk b) seed s from builds p.z p rfl fresh
  intro z
  induction z using Nat.strongRecOn with
  | ind z smaller =>
    intro s row live
    obtain ⟨g,hg,hs⟩ := adhesionGroups_cover _ _ live
    obtain ⟨u,hu,floor | support⟩ := growth.2.2 g hg
    · exact walk_of_group_connection delta b 5 5 seed hg (fun v hv => freshCopy v (adhesionGroups_occupied _ _ hg hv))
        hs hu (.seed (freshCopy u (adhesionGroups_occupied _ _ hg hu)).1 (by simp [seed,supportSeed,floor]))
    · have same := adhesionGroups_crystal_free_single_layer delta 5 (fun v _ => growth.2.1 v) hg u hu s hs
      by_cases zero : z = 0
      · have ground : u.z = 0 := same.trans (row.trans zero)
        exact walk_of_group_connection delta b 5 5 seed hg (fun v hv => freshCopy v (adhesionGroups_occupied _ _ hg hv))
          hs hu (.seed (freshCopy u (adhesionGroups_occupied _ _ hg hu)).1 (by simp [seed,supportSeed,ground]))
      let v : Site 6 := {u with z := u.z-1}
      have fit : v.z < 5 := by
        have := ((occupied_iff _ _ _).mp live).1
        change u.z-1 < 5
        omega
      have vLive : v ∈ occupied b 5 := (occupied_iff _ _ _).mpr ⟨fit,support⟩
      have tail : Reaches (occupied b 5) (supportWalk b) seed v := by
        by_cases vacant : a v = .empty
        · have new : v ∈ occupied delta 5 := (occupied_iff _ _ _).mpr ⟨fit,by
            simpa [delta,deltaRaw,show Grid.raw .empty D v = .empty from vacant,b] using support⟩
          exact smaller v.z (by change u.z-1 < z; omega) v rfl new
        · have before : v ∈ occupied a 5 := (occupied_iff _ _ _).mpr ⟨fit,vacant⟩
          obtain ⟨h,hh,hv⟩ := adhesionGroups_cover a 5 before
          have reached : Reaches groups supportEdge (fun g => touchesGround g || touchesPin a g) h := by
            apply Classical.byContradiction
            intro absent
            have full := inv.2.2 h hh absent v hv
            have topLive : Grid.raw .empty D ⟨4,u.q⟩ ≠ .empty := by
              change D 4 u.q ≠ .empty at full
              exact full
            have below := old_below_fresh growth.1 u (adhesionGroups_occupied _ _ hg hu) topLive rfl
            have height := ((occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ hg hu)).1
            change 4 < u.z at below
            omega
          have route : Reaches groups supportEdge (fun g => g.any (supportSeed a true)) h := by
            simpa only [group_support_seed,Bool.true_and] using reached
          exact walk_of_group_reaches a b 5 5 true groups (fun _ h => h)
            (fun g gg t ht => oldCopy t (adhesionGroups_occupied _ _ gg ht)) route hv
      have edge : lowerStep u v = true := by simp [lowerStep,v] <;> omega
      exact walk_of_group_connection delta b 5 5 seed hg (fun t ht => freshCopy t (adhesionGroups_occupied _ _ hg ht))
        hs hu (.step (freshCopy u (adhesionGroups_occupied _ _ hg hu)).1 (Bool.or_eq_true_iff.mpr (Or.inr edge)) tail)

private theorem reached_group_has_support (raw : Raw n Role) (height : Nat)
    (pins : supportedPins raw height = true) {g : Group n}
    (reached : Reaches (adhesionGroups raw height) supportEdge (fun h => touchesGround h || touchesPin raw h) g) :
    touchesGround g = true ∨ ∃ h ∈ adhesionGroups raw height, g ≠ h ∧ supports g h = true := by
  cases reached with
  | step _ edge rest =>
    have pieces := Bool.and_eq_true_iff.mp edge
    exact Or.inr ⟨_,reaches_domain rest,bne_iff_ne.mp pieces.1,pieces.2⟩
  | seed gg verdict =>
    rcases Bool.or_eq_true_iff.mp verdict with ground | pin
    · exact Or.inl ground
    · obtain ⟨p,hp,value⟩ := List.any_eq_true.mp pin
      have role := beq_iff_eq.mp value
      by_cases bottom : p.z = 0
      · exact Or.inl (List.any_eq_true.mpr ⟨p,hp,beq_iff_eq.mpr bottom⟩)
      · have live := adhesionGroups_occupied raw height gg hp
        have support := List.all_eq_true.mp pins p live
        let b : Site n := {p with z := p.z-1}
        have down : raw b ≠ .empty := by simpa [supportedPins,role,bottom,b] using support
        have bLive := (occupied_iff _ _ b).mpr ⟨by have := ((occupied_iff _ _ _).mp live).1; change p.z-1 < height; omega,down⟩
        obtain ⟨h,hh,hb⟩ := adhesionGroups_cover _ _ bLive
        have ne : g ≠ h := by
          intro equal
          subst h
          have same := pin_connectedIn_eq raw _ role (adhesionGroups_connectedIn raw height gg hp hb)
          have rows := congrArg Site.z same
          change p.z = p.z-1 at rows
          omega
        exact Or.inr ⟨h,hh,ne,List.any_eq_true.mpr ⟨p,hp,List.any_eq_true.mpr ⟨b,hb,by simp [b]; omega⟩⟩⟩

private theorem stableInv_of_appendable (D T : Skeleton sixFive) (inv : SixFiveStableInv D)
    (growth : AppendableDelta D T) (rules : A T) : SixFiveStableInv T := by
  let a := Grid.raw .empty D
  let b := Grid.raw .empty T
  let old := adhesionGroups a 5
  let now := adhesionGroups b 5
  let anchor := fun (raw : Raw 6 Role) (h : Group 6) => touchesGround h || touchesPin raw h
  have retains (p : Site 6) (hp : p ∈ occupied a 5) : p ∈ occupied b 5 ∧ b p = a p := by
    obtain ⟨fit,live⟩ := (occupied_iff _ _ _).mp hp
    have eq : b p = a p := columnPrefix_keeps growth.1 p live
    exact ⟨(occupied_iff _ _ _).mpr ⟨fit,fun gone => live (eq.symm.trans gone)⟩,eq⟩
  have includes {g h : Group 6} (gg : g ∈ old) (hh : h ∈ now) {p : Site 6} (pg : p ∈ g) (ph : p ∈ h) :
      ∀ s ∈ g, s ∈ h := by
    intro s hs
    apply adhesionGroups_closed b 5 hh ph
    apply reaches_map (occupied a 5) (occupied b 5) (connected a) (connected b) _ _ id
      (fun t ht => (retains t ht).1) _ _ (adhesionGroups_connectedIn a 5 gg hs pg)
    · intro u hu v hv unit
      change connected b u v = true
      simpa only [connected,(retains u hu).2,(retains v hv).2] using unit
    · exact fun t ht hit => .seed (retains t ht).1 hit
  have blocked {g : Group 6} (hg : g ∈ now) (miss : ¬ Reaches now supportEdge (anchor b) g) :
      ∃ h ∈ old, (∀ p, p ∈ g ↔ p ∈ h) ∧ ¬ Reaches old supportEdge (anchor a) h := by
    have fromOld (p : Site 6) (hp : p ∈ g) : p ∈ occupied a 5 := by
      obtain ⟨fit,live⟩ := (occupied_iff _ _ _).mp (adhesionGroups_occupied b 5 hg hp)
      apply (occupied_iff _ _ _).mpr
      refine ⟨fit,?_⟩
      intro empty
      have added : p ∈ occupied (deltaRaw D T) 5 := (occupied_iff _ _ _).mpr ⟨fit,by
        simpa [deltaRaw,show Grid.raw .empty D p = .empty from empty,b] using live⟩
      have path := group_reaches_of_walk b 5 _ (new_sites_have_paths65 D T inv growth added) hg hp
      exact miss (by simpa only [group_support_seed,Bool.true_and,anchor] using path)
    obtain ⟨p,hp⟩ := adhesionGroup_has_site _ _ hg
    obtain ⟨h,hh,ph⟩ := adhesionGroups_cover a 5 (fromOld p hp)
    refine ⟨h,hh,fun s => ⟨?_,includes hh hg ph hp s⟩,?_⟩
    · intro hs
      have path := adhesionGroups_connectedIn b 5 hg hs hp
      apply adhesionGroups_closed a 5 hh ph
      induction path with
      | seed _ accepted => exact .seed (fromOld _ hs) accepted
      | @step u v _ unit sub ih =>
        have vg := adhesionGroups_closed b 5 hg hp sub
        refine .step (fromOld _ hs) ?_ (ih vg)
        simpa only [connected,(retains u (fromOld u hs)).2,(retains v (fromOld v vg)).2] using unit
    · intro path
      have native : Reaches old supportEdge (fun h => h.any (supportSeed a true)) h := by
        simpa only [group_support_seed,Bool.true_and,anchor] using path
      have moved := walk_of_group_reaches a b 5 5 true old (fun _ hx => hx)
        (fun j hj q hq => retains q (adhesionGroups_occupied _ _ hj hq)) native ph
      have final := group_reaches_of_walk b 5 _ moved hg hp
      exact miss (by simpa only [group_support_seed,Bool.true_and,anchor] using final)
  refine ⟨?_,rules,?_⟩
  · apply spatialF_eq_when_all_fixed T
    apply stationaryGroups_greatest now now (fun _ h => h)
    intro g hg
    by_cases reached : Reaches now supportEdge (anchor b) g
    · exact reached_group_has_support b 5 ((admissible_iff_column_rules T).mp rules).1 reached
    · obtain ⟨h,hh,same,_⟩ := blocked hg reached
      rcases stationaryGroups_supported old (stationaryGroups_of_stable D inv.1 h hh) with ground | ⟨j,hj,ne,holds⟩
      · obtain ⟨p,hp,floor⟩ := List.any_eq_true.mp ground
        exact Or.inl (List.any_eq_true.mpr ⟨p,(same p).mpr hp,floor⟩)
      · obtain ⟨p,hp,edge⟩ := List.any_eq_true.mp holds
        obtain ⟨q,hq,under⟩ := List.any_eq_true.mp edge
        have jj := stationaryGroups_subset old hj
        obtain ⟨k,kk,qk⟩ := adhesionGroups_cover b 5 (retains q (adhesionGroups_occupied a 5 jj hq)).1
        have different : g ≠ k := by
          intro equal
          subst k
          exact ne (adhesionGroups_eq_of_shared a 5 hh jj ((same q).mp qk) hq)
        exact Or.inr ⟨k,kk,different,List.any_eq_true.mpr ⟨p,(same p).mpr hp,List.any_eq_true.mpr ⟨q,qk,under⟩⟩⟩
  · change ∀ g ∈ now, ¬ Reaches now supportEdge (anchor b) g → ∀ p ∈ g, T 4 p.q ≠ .empty
    intro g hg miss p hp
    obtain ⟨h,hh,same,unreached⟩ := blocked hg miss
    have full := inv.2.2 h hh unreached p ((same p).mp hp)
    have equal := columnPrefix_keeps growth.1 (⟨4,p.q⟩ : Site 6) (show Grid.raw .empty D ⟨4,p.q⟩ ≠ .empty from full)
    exact (show T 4 p.q = D 4 p.q from equal).symm ▸ full

theorem sixFive_stack_preserves_stableInv (D U : Skeleton sixFive) (inv : SixFiveStableInv D) :
    SixFiveStableInv (stack spatial D U) :=
  stableInv_of_appendable D _ inv (appendableDelta_stack_of_stable D U inv.1) (stack_preserves_A D U inv.2.1)

theorem sixFive_stackAppend_preserves_stableInv {D T : Skeleton sixFive} (inv : SixFiveStableInv D)
    (chain : StackAppend D T) : SixFiveStableInv T := by
  induction chain with
  | refl => exact inv
  | step _ _ _ prior => exact sixFive_stack_preserves_stableInv _ _ prior

private def appendBelow65 (D T : Skeleton sixFive) (height : Nat) : Skeleton sixFive :=
  fun z q => if z.val < height then T z q else D z q

private theorem append_layer65 (D T : Skeleton sixFive) (possible : AppendableDelta D T) (z : Fin 5)
    (stable : Stable (appendBelow65 D T z.val)) :
    StackAppend (appendBelow65 D T z.val) (appendBelow65 D T (z.val+1)) := by
  let before := appendBelow65 D T z.val
  let next := appendBelow65 D T (z.val+1)
  let delta := deltaRaw D T
  let feed (q : Fin 6) := delta ⟨z.val,q⟩
  let layer := floorLayer sixFive Role.empty feed
  have feedNoC (q : Fin 6) : feed q ≠ .C := possible.2.1 _
  have new (q : Fin 6) : feed q = if D z q = .empty then T z q else .empty := by
    simp [feed,delta,deltaRaw,Grid.raw,show z.val < sixFive.H from z.isLt]
  have columnRole (q : Fin 6) (hf : feed q ≠ .empty) : D z q = .empty ∧ T z q = feed q := by
    rw [new] at hf
    split at hf
    · rename_i empty
      exact ⟨empty,by simp [new,empty]⟩
    · contradiction
  have clearance (t : Fin 5) (q : Fin 6) (high : z.val ≤ t.val) (hf : feed q ≠ .empty) :
      before t q = .empty := by
    obtain ⟨cut,_,slots,_⟩ := possible.1 q
    have upper : cut ≤ z.val := by
      apply Nat.le_of_not_gt
      intro lower
      have empty := (columnRole q hf).1
      rw [slots z,ite_eq_left lower] at empty
      exact hf ((columnRole q hf).2.symm.trans empty)
    have outside : ¬ t.val < cut := by omega
    have atBefore : ¬ t.val < z.val := by omega
    simp [before,appendBelow65,atBefore,slots t,outside]
  have cells (t : Fin 5) (q : Fin 6) : next t q =
      if t = z ∧ feed q ≠ .empty then feed q else before t q := by
    by_cases eq : t = z
    · subst t
      have old : before z q = D z q := by simp [before,appendBelow65]
      have later : next z q = T z q := by simp [next,appendBelow65]
      rw [old,later]
      by_cases empty : D z q = .empty
      · simp [new,empty]
      · obtain ⟨cut,_,slots,_⟩ := possible.1 q
        have keeps : z.val < cut := by
          by_cases h : z.val < cut
          · exact h
          · exact False.elim (empty (by simp [slots z,h]))
        simp [new,slots z,keeps]
    · have unequal : t.val ≠ z.val := fun h => eq (Fin.ext h)
      by_cases lo : t.val < z.val
      · have hi : t.val < z.val+1 := by omega
        simp [next,before,appendBelow65,lo,hi,eq]
      · have hi : ¬ t.val < z.val+1 := by omega
        simp [next,before,appendBelow65,lo,hi,eq]
  by_cases nonempty : ∃ q, feed q ≠ .empty
  · obtain ⟨q0,live0⟩ := nonempty
    have noCrystal (t : Fin 5) (q : Fin 6) : layer t q ≠ .C := by
      by_cases bottom : t.val = 0
      · simpa [layer,floorLayer,bottom] using feedNoC q
      · simp [layer,floorLayer,bottom]
    have made : SpatialMake layer := by
      apply (crystal_free_spatialMake_iff layer noCrystal).mpr
      refine ⟨grounded_stable _ (solid_columns_grounded _ ?_),⟨0,q0,?_⟩⟩
      · intro t q positive live
        exact False.elim (live (by simp [layer,floorLayer,Nat.ne_of_gt positive]))
      · simpa [layer,floorLayer,spatial] using live0
    have oneLayer : SingleLayerFeed layer := by
      refine ⟨made,0,noCrystal,?_⟩
      intro t q live
      apply Fin.ext
      by_cases h : t.val = 0
      · exact h
      · exact False.elim (live (by simp [layer,floorLayer,h]))
    have contact : z.val = 0 ∨ ∀ q ∈ layerColumns spatial feed,
        Reaches (layerColumns spatial feed) (layerAdhesion spatial feed)
          (fun q => before ⟨z.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ q != .empty) q := by
      by_cases bottom : z.val = 0
      · exact Or.inl bottom
      apply Or.inr
      intro q col
      let p : Site 6 := ⟨z.val,q⟩
      have pLive : p ∈ occupied delta 5 := (occupied_iff _ _ _).mpr
        ⟨z.isLt,by simpa [layerColumns,spatial,feed,p] using col⟩
      obtain ⟨g,hg,hp⟩ := adhesionGroups_cover _ _ pLive
      obtain ⟨a,ha,supported⟩ := possible.2.2 g hg
      have row (s : Site 6) (hs : s ∈ g) : s.z = z.val :=
        adhesionGroups_crystal_free_single_layer delta 5 (fun p _ => possible.2.1 p) hg s hs p hp
      have aDown : Grid.raw .empty T {a with z := a.z-1} ≠ .empty := supported.resolve_left (by rw [row a ha]; exact bottom)
      have atRow (s : Site 6) (hs : s ∈ g) : (⟨z.val,s.q⟩ : Site 6) = s := by
        cases s; exact congrArg (fun n => Site.mk n _) (row _ hs).symm
      have cols (s : Site 6) (hs : s ∈ g) : s.q ∈ layerColumns spatial feed := by
        have active := ((occupied_iff _ _ _).mp (adhesionGroups_occupied delta 5 hg hs)).2
        simpa [layerColumns,spatial,feed,atRow s hs] using active
      have baseSupport : (before ⟨z.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ a.q != .empty) = true := by
        have under : z.val-1 < z.val := by omega
        have within : z.val-1 < sixFive.H := by change z.val-1 < 5; have := z.isLt; omega
        have eq : ({a with z := a.z-1} : Site 6) = ⟨z.val-1,a.q⟩ := by rw [row a ha]
        rw [eq] at aDown
        simpa [before,appendBelow65,under,Grid.raw,within] using aDown
      have follows {s : Site 6} (path : ConnectedIn (occupied delta 5) (connected delta) s a)
          (hs : s ∈ g) : Reaches (layerColumns spatial feed) (layerAdhesion spatial feed)
            (fun q => before ⟨z.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ q != .empty) s.q := by
        induction path with
        | seed alive eq =>
          have equal := of_decide_eq_true eq
          rw [equal]
          exact .seed (cols a ha) baseSupport
        | @step s t alive edge rest ih =>
          have ht := adhesionGroups_closed delta 5 hg ha rest
          have sRole : delta s ≠ .C := possible.2.1 s
          have tRole : delta t ≠ .C := possible.2.1 t
          have level : s.z = t.z := (row s hs).trans (row t ht).symm
          have sOrd : delta s = .N := by cases h : delta s <;> simp_all [connected]
          have tOrd : delta t = .N := by cases h : delta t <;> simp_all [connected]
          have adj : ringAdjacent s.q t.q = true := by simpa [connected,level,sOrd,tOrd] using edge
          exact .step (cols s hs) (by simp [layerAdhesion,spatial,feed,atRow s hs,atRow t ht,sOrd,tOrd,adj]) (ih ht)
      exact follows (adhesionGroups_connectedIn delta 5 hg hp ha) hp
    have result := stack_layer_on_fixed_lower spatial (fun _ => Iff.rfl) before z feed feedNoC (by
      dsimp only
      intro p present under
      change p ∈ occupied (stackInput spatial before layer) 11 at present
      exact stack_keeps_stable_lower before layer stable ((stack_lower_occupied before layer p).mpr ⟨present,under⟩))
      clearance contact
    have asNext : stack spatial before layer = next := result.trans (funext fun t => funext fun q => (cells t q).symm)
    have finalLive : NonemptyGrid spatial (stack spatial before layer) := by
      rw [asNext]
      refine ⟨z,q0,?_⟩
      simp [cells z q0,live0,spatial]
    change StackAppend before next
    rw [← asNext]
    exact .step .refl oneLayer finalLive
  · have equal : next = before := by
      funext t q
      rw [cells t q,ite_eq_right (fun inserted => nonempty ⟨q,inserted.2⟩)]
    change StackAppend before next
    rw [equal]
    exact .refl

theorem sixFive_stackAppend_iff_appendable (D T : Skeleton sixFive) (inv : SixFiveStableInv D) :
    StackAppend D T ↔ AppendableDelta D T := by
  constructor
  · intro chain
    induction chain with
    | refl =>
      have pref := columnPrefix_refl D
      refine ⟨pref,columnPrefix_delta_crystal_free pref,?_⟩
      intro g hg
      obtain ⟨p,hp⟩ := adhesionGroup_has_site _ _ hg
      have live := ((occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ hg hp)).2
      exact (live (by unfold deltaRaw; split <;> simp_all)).elim
    | step before _ _ ih =>
      exact appendableDelta_trans ih (appendableDelta_stack_of_stable _ _ (sixFive_stackAppend_preserves_stableInv inv before).1)
  · intro possible
    have combine {a b d : Skeleton sixFive} (left : StackAppend a b) (right : StackAppend b d) : StackAppend a d := by
      induction right with
      | refl => exact left
      | step _ one live ih => exact .step ih one live
    have up (i : Nat) (bounds : i ≤ 5) : StackAppend D (appendBelow65 D T i) := by
      induction i with
      | zero => exact .refl
      | succ i ih =>
        have before := ih (by omega)
        have invBefore := sixFive_stackAppend_preserves_stableInv inv before
        exact combine before (append_layer65 D T possible ⟨i,by omega⟩ invBefore.1)
    have equal : appendBelow65 D T 5 = T := by funext z q; simp [appendBelow65,show z.val < 5 from z.isLt]
    exact equal ▸ up 5 (by decide)

theorem sixFive_stackAppend_of_stable (D U : Skeleton sixFive) (inv : SixFiveStableInv D) :
    StackAppend D (stack spatial D U) :=
  (sixFive_stackAppend_iff_appendable D _ inv).mpr (appendableDelta_stack_of_stable D U inv.1)

private def movingRowStack (raw : Raw n Role) (height : Nat) (fixed : Group n) (z : Nat) : List (Group n) :=
  (physics% components) (((occupied raw height).filter (fun p => !fixed.contains p && raw p != .C)).filter (·.z == z))
    (connected raw)

private theorem movingRowStack_level (raw : Raw n Role) (height : Nat) (fixed : Group n) {z : Nat}
    {g : Group n} (hg : g ∈ movingRowStack raw height fixed z) {p : Site n} (hp : p ∈ g) : p.z = z :=
  beq_iff_eq.mp (List.mem_filter.mp (components_subset _ _ hg hp)).2

private theorem stack_components_congr (domain : Group n) (a b : Site n → Site n → Bool)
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

private theorem lower_moving_row (D U : Skeleton c) (z : Nat) (low : z < c.H) :
    let raw := stackInput spatial D U
    let fixed := (stationaryGroups (adhesionGroups raw (2*c.H+1))).flatten
    movingRowStack raw (2*c.H+1) fixed z = movingRowStack (Grid.raw .empty D) c.H (fixedSites D) z := by
  dsimp only
  let raw := stackInput spatial D U
  let a := Grid.raw .empty D
  let fixed := (stationaryGroups (adhesionGroups raw (2*c.H+1))).flatten
  let row (r : Raw c.n Role) (cap : Nat) (fs : Group c.n) : Group c.n :=
    (((occupied r cap).filter (fun p => !fs.contains p && r p != .C)).filter (·.z == z))
  have roles (p : Site c.n) (h : p.z = z) : raw p = a p := stack_read_lower D U p (by omega)
  have rowEq : row raw (2*c.H+1) fixed = row a c.H (fixedSites D) := by
    obtain ⟨tail,eq,high⟩ := sites_prefix c.n c.H (c.H+1)
    have shape : sites c.n (2*c.H+1) = sites c.n c.H ++ tail := by
      rw [show 2*c.H+1 = c.H+(c.H+1) by omega,eq]
    simp only [row,occupied,List.filter_filter,shape,List.filter_append]
    have none : tail.filter (fun p => (p.z == z) && ((!fixed.contains p && raw p != .C) && raw p != .empty)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro p hp
      have different : p.z ≠ z := by have := high p hp; omega
      simp [Bool.eq_false_iff.mpr (fun h => different (beq_iff_eq.mp h))]
    rw [none,List.append_nil]
    apply List.filter_congr
    intro p _
    by_cases h : p.z = z
    · have hit := stack_fixed_sites_lower_iff D U p (by omega)
      change p ∈ fixed ↔ p ∈ fixedSites D at hit
      simp [h,roles p h,List.contains_eq_mem,hit]
    · simp [Bool.eq_false_iff.mpr (fun e => h (beq_iff_eq.mp e))]
  change (physics% components) (row raw (2*c.H+1) fixed) (connected raw) =
    (physics% components) (row a c.H (fixedSites D)) (connected a)
  rw [rowEq]
  apply stack_components_congr
  intro p hp q hq
  have pl : p.z = z := beq_iff_eq.mp (List.mem_filter.mp hp).2
  have ql : q.z = z := beq_iff_eq.mp (List.mem_filter.mp hq).2
  simp only [connected,roles p pl,roles q ql]

private theorem same_land_of_fixed_below (a b : Group n) (z : Nat)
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

private theorem stack_lower_pairs (D U : Skeleton c) {d s : Site c.n} (source : s.z < c.H) :
    (d,s) ∈ settlement (stackInput spatial D U) (2*c.H+1) [] ↔
      (d,s) ∈ settlement (Grid.raw .empty D) c.H [] := by
  let raw := stackInput spatial D U
  let base := Grid.raw .empty D
  let fixed := (stationaryGroups (adhesionGroups raw (2*c.H+1))).flatten
  let stable := fixedSites D
  let lower := (List.range c.H).flatMap (movingRowStack base c.H stable)
  let upper := ((List.range (c.H+1)).map (c.H + ·)).flatMap (movingRowStack raw (2*c.H+1) fixed)
  have blocks : (physics% movingLayers) raw (2*c.H+1) fixed = lower ++ upper := by
    change (List.range (2*c.H+1)).flatMap (movingRowStack raw (2*c.H+1) fixed) = lower ++ upper
    have rows : List.range (2*c.H+1) = List.range c.H ++ (List.range (c.H+1)).map (c.H + ·) := by
      rw [show 2*c.H+1 = c.H+(c.H+1) by omega,List.range_add]
    rw [rows,List.flatMap_append]
    suffices (List.range c.H).flatMap (movingRowStack raw (2*c.H+1) fixed) = lower from
      congrArg (· ++ upper) this
    simp only [lower,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro z hz
    exact lower_moving_row D U z (List.mem_range.mp hz)
  have lands : lower.foldl ((physics% land) fixed) [] = lower.foldl ((physics% land) stable) [] := by
    apply same_land_of_fixed_below fixed stable c.H (fun p hp => stack_fixed_sites_lower_iff D U p hp)
    intro g hg p hp
    obtain ⟨z,hz,gz⟩ := List.mem_flatMap.mp hg
    rw [movingRowStack_level base c.H stable gz hp]
    exact List.mem_range.mp hz
  have noUpper {g : Group c.n} (hg : g ∈ upper) : s ∉ g := by
    intro hs
    obtain ⟨z,hz,gz⟩ := List.mem_flatMap.mp hg
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
    have high := movingRowStack_level raw (2*c.H+1) fixed gz hs
    omega
  have upperFold (placed : List (Site c.n × Site c.n)) :
      (d,s) ∈ upper.foldl ((physics% land) fixed) placed ↔ (d,s) ∈ placed := by
    constructor
    · intro h
      rcases landing_source fixed upper placed h with old | ⟨_,g,hg,hs⟩
      · exact old
      · exact (noUpper hg hs).elim
    · intro h
      induction upper generalizing placed with
      | nil => exact h
      | cons g rest ih =>
        rw [List.foldl_cons]
        apply ih
        cases g
        · exact h
        · exact List.mem_append_left _ h
  have fixedPairs (fs : Group c.n) : (d,s) ∈ fs.map (fun p => (p,p)) ↔ d = s ∧ s ∈ fs := by
    constructor
    · intro h
      obtain ⟨p,hp,eq⟩ := List.mem_map.mp h
      cases eq
      exact ⟨rfl,hp⟩
    · rintro ⟨rfl,h⟩
      exact List.mem_map.mpr ⟨_,h,rfl⟩
  simp only [settlement,removeBroken,List.filter_nil,List.any_nil,Bool.false_eq_true,ite_false]
  change (d,s) ∈ fixed.map (fun p => (p,p)) ++ ((physics% movingLayers) raw (2*c.H+1) fixed).foldl ((physics% land) fixed) [] ↔
    (d,s) ∈ stable.map (fun p => (p,p)) ++ lower.foldl ((physics% land) stable) []
  rw [blocks,List.foldl_append,List.mem_append,List.mem_append,upperFold,lands,fixedPairs,fixedPairs]
  exact or_congr (and_congr_right (fun _ => stack_fixed_sites_lower_iff D U s source)) Iff.rfl

/-- A pure-crystal feed triggers settlement and contributes no cells at output height. -/
theorem stack_eq_spatialF_of_crystal_feed (D U : Skeleton c)
    (pure : ∀ z q, U z q = .empty ∨ U z q = .C) : stack spatial D U = spatialF D := by
  funext z q
  let p : Site c.n := ⟨z.val,q⟩
  let raw := stackInput spatial D U
  let a := Grid.raw .empty D
  let l := settlement raw (2*c.H+1) []
  let r := settlement a c.H []
  change select .empty raw l p = select .empty a r p
  have fromLeft (live : select .empty raw l p ≠ .empty) : select .empty raw l p = select .empty a r p := by
    obtain ⟨s,hs,eq⟩ := select_origin .empty raw l live
    have source : s.z < c.H := by
      apply Nat.lt_of_not_ge
      intro upper
      have above : c.H+1 ≤ s.z := by
        by_cases h : s.z = c.H
        · have blank : raw s = .empty := by cases s; subst_vars; exact stack_gap D U _
          exact (live (eq.trans blank)).elim
        · omega
      have crystal : raw s = .C := by
        have nz : raw s ≠ .empty := fun blank => live (eq.trans blank)
        change stackInput spatial D U s = .C
        unfold stackInput
        rw [ite_eq_right (Nat.not_lt_of_ge above)]
        by_cases fit : s.z-(c.H+1) < c.H
        · rcases pure ⟨s.z-(c.H+1),fit⟩ s.q with empty | crystal
          · exact (nz (by simpa [raw,stackInput,spatial,Nat.not_lt_of_ge above,Grid.raw,fit] using empty)).elim
          · simpa [spatial,Grid.raw,fit] using crystal
        · exact (nz (by simp [raw,stackInput,spatial,Nat.not_lt_of_ge above,Grid.raw,fit])).elim
      have pinned := settlement_crystal_fixed raw (2*c.H+1) [] hs crystal
      have depth := congrArg Site.z pinned
      change z.val = s.z at depth
      have := z.isLt
      omega
    have hs' : (p,s) ∈ r := (stack_lower_pairs D U source).mp hs
    have role := (collapse_read_origin c a c.H hs' z.isLt).2
    simp only [Grid.raw,p,z.isLt,dite_true] at role
    change select .empty a r p = a s at role
    rw [eq,role]
    exact stack_read_lower D U s (by omega)
  by_cases left : select .empty raw l p = .empty
  · by_cases right : select .empty a r p = .empty
    · rw [left,right]
    · obtain ⟨s,hs,eq⟩ := select_origin .empty a r right
      have low := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ hs)).1
      have hs' : (p,s) ∈ l := (stack_lower_pairs D U low).mpr hs
      have role := (collapse_read_origin c raw (2*c.H+1) hs' z.isLt).2
      simp only [Grid.raw,p,z.isLt,dite_true] at role
      change select .empty raw l p = raw s at role
      have read : raw s = a s := stack_read_lower D U s (by omega)
      rw [left,read,← eq] at role
      exact (right role.symm).elim
  · exact fromLeft left

def pureCrystalTrigger65 : Skeleton sixFive := floorLayer sixFive .empty (fun _ => .C)

theorem pureCrystalTrigger65_spatialMake : SpatialMake pureCrystalTrigger65 := by
  apply strip_make_rectangular pureCrystalTrigger65 0
  · intro z q low
    have atZero : z.val = 0 := by change z.val ≤ 0 at low; omega
    right; simp [pureCrystalTrigger65,floorLayer,atZero]
  · intro z q high
    have notZero : z.val ≠ 0 := by change 0 < z.val at high; omega
    simp [pureCrystalTrigger65,floorLayer,notZero]

theorem stack65_pure_trigger (D : Skeleton sixFive) : stack spatial D pureCrystalTrigger65 = spatialF D := by
  apply stack_eq_spatialF_of_crystal_feed
  intro z q
  by_cases ground : z.val = 0 <;> simp [pureCrystalTrigger65,floorLayer,ground]

theorem sameSpineV3_collapse_spatialMake {D : Skeleton sixFive} (same : SameSpineV3 D) : SpatialMake (spatialF D) := by
  rw [← stack65_pure_trigger D]
  apply MakeWith.binary .stack (sameSpineV3_spatialMake same) pureCrystalTrigger65_spatialMake
  change NonemptyGrid spatial (stack spatial D pureCrystalTrigger65)
  rw [stack65_pure_trigger]
  exact (sameSpineV3_collapse_K same).2

private theorem stack_read_upper (D E U : Skeleton c) (p : Site c.n) (high : c.H < p.z) :
    stackInput spatial D U p = stackInput spatial E U p := by
  simp [stackInput,Nat.not_lt_of_ge (show c.H+1 ≤ p.z by omega)]

private theorem stack_upper_group_eq (D E U : Skeleton c) {g h : Group c.n} {p : Site c.n}
    (gg : g ∈ adhesionGroups (stackInput spatial D U) (2*c.H+1))
    (hh : h ∈ adhesionGroups (stackInput spatial E U) (2*c.H+1)) (pg : p ∈ g) (ph : p ∈ h)
    (high : c.H < p.z) : g = h := by
  let height := 2*c.H+1
  have carries (X Y : Skeleton c) {G H : Group c.n}
      (hG : G ∈ adhesionGroups (stackInput spatial X U) height)
      (hH : H ∈ adhesionGroups (stackInput spatial Y U) height) (pG : p ∈ G) (pH : p ∈ H) :
      ∀ s ∈ G, s ∈ H := by
    let a := stackInput spatial X U
    let b := stackInput spatial Y U
    have above (s : Site c.n) (hs : s ∈ G) : c.H < s.z := by
      have gap := adhesionGroup_gap a height c.H (stack_gap X U) hG pG hs
      have notBelow : ¬ s.z < c.H := fun low => (Nat.not_lt_of_ge (Nat.le_of_lt high)) (gap.mpr low)
      by_cases exactGap : s.z = c.H
      · obtain ⟨z,q⟩ := s
        change z = c.H at exactGap
        subst z
        exact (((occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ hG hs)).2 (stack_gap X U q)).elim
      · omega
    have live (s : Site c.n) (hs : s ∈ G) : s ∈ occupied b height := by
      obtain ⟨fit,on⟩ := (occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ hG hs)
      exact (occupied_iff _ _ _).mpr ⟨fit,fun blank => on ((stack_read_upper X Y U s (above s hs)).trans blank)⟩
    intro s hs
    have path := adhesionGroups_connectedIn a height hG hs pG
    apply adhesionGroups_closed b height hH pH
    induction path with
    | seed _ accepted => exact .seed (live _ hs) accepted
    | @step a' b' _ edge tail ih =>
      have bG := adhesionGroups_closed a height hG pG tail
      refine .step (live _ hs) ?_ (ih bG)
      change connected (stackInput spatial X U) a' b' = true at edge
      simpa only [connected,stack_read_upper X Y U a' (above a' hs),stack_read_upper X Y U b' (above b' bG)] using edge
  rw [group_filter_sites _ _ gg,group_filter_sites _ _ hh]
  apply List.filter_congr
  intro s _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨carries D E gg hh pg ph s,carries E D hh gg ph pg s⟩

private theorem stack_upper_stationary (D E U : Skeleton c) {g : Group c.n} {p : Site c.n}
    (fixed : g ∈ stationaryGroups (adhesionGroups (stackInput spatial D U) (2*c.H+1)))
    (hp : p ∈ g) (high : c.H < p.z) : g ∈ stationaryGroups (adhesionGroups (stackInput spatial E U) (2*c.H+1)) := by
  let height := 2*c.H+1
  let ga := adhesionGroups (stackInput spatial D U) height
  let gb := adhesionGroups (stackInput spatial E U) height
  let keep := (stationaryGroups ga).filter fun h => h.any (fun q => c.H < q.z)
  have slot : g ∈ keep := List.mem_filter.mpr ⟨fixed,List.any_eq_true.mpr ⟨p,hp,by simpa using high⟩⟩
  have source {h : Group c.n} (hh : h ∈ keep) : h ∈ stationaryGroups ga ∧ ∃ p ∈ h, c.H < p.z := by
    obtain ⟨hh,up⟩ := List.mem_filter.mp hh
    exact ⟨hh,by simpa only [List.any_eq_true,decide_eq_true_eq] using up⟩
  apply stationaryGroups_greatest gb keep _ _ g slot
  · intro h hh
    obtain ⟨fixed,q,hq,low⟩ := source hh
    have member := stationaryGroups_subset ga fixed
    obtain ⟨fit,nonempty⟩ := (occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ member hq)
    have same := stack_read_upper D E U q low
    have live : q ∈ occupied (stackInput spatial E U) height := (occupied_iff _ _ _).mpr ⟨fit,fun gone => nonempty (same.trans gone)⟩
    obtain ⟨k,kk,qk⟩ := adhesionGroups_cover _ _ live
    exact stack_upper_group_eq D E U member kk hq qk low ▸ kk
  · intro h hh
    obtain ⟨fixed,q,hq,upper⟩ := source hh
    rcases stationaryGroups_supported ga fixed with ground | ⟨k,kk,ne,holds⟩
    · exact Or.inl ground
    · obtain ⟨a,ha,near⟩ := List.any_eq_true.mp holds
      obtain ⟨b,hb,touches⟩ := List.any_eq_true.mp near
      have above : c.H ≤ a.z := by
        apply Nat.le_of_not_gt
        intro low
        have both := adhesionGroup_gap _ _ c.H (stack_gap D U) (stationaryGroups_subset ga fixed) ha hq
        exact (Nat.not_lt_of_ge (Nat.le_of_lt upper)) (both.mp low)
      have notGap {j : Group c.n} (jh : j ∈ stationaryGroups ga) {s : Site c.n} (hs : s ∈ j) : s.z ≠ c.H := by
        intro eq
        obtain ⟨z,w⟩ := s
        change z = c.H at eq
        subst z
        exact ((occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ (stationaryGroups_subset ga jh) hs)).2 (stack_gap D U w)
      have depth : a.z = b.z+1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp touches).2
      have highA := notGap fixed ha
      have highB := notGap kk hb
      exact Or.inr ⟨k,List.mem_filter.mpr ⟨kk,List.any_eq_true.mpr ⟨b,hb,by simpa using (show c.H < b.z by omega)⟩⟩,ne,holds⟩

private theorem stack_upper_fixed_iff (D E U : Skeleton c) {p : Site c.n} (high : c.H < p.z) :
    p ∈ (stationaryGroups (adhesionGroups (stackInput spatial D U) (2*c.H+1))).flatten ↔
      p ∈ (stationaryGroups (adhesionGroups (stackInput spatial E U) (2*c.H+1))).flatten := by
  constructor
  · intro member
    obtain ⟨g,gg,hp⟩ := List.mem_flatten.mp member
    exact List.mem_flatten.mpr ⟨g,stack_upper_stationary D E U gg hp high,hp⟩
  · intro member
    obtain ⟨g,gg,hp⟩ := List.mem_flatten.mp member
    exact List.mem_flatten.mpr ⟨g,stack_upper_stationary E D U gg hp high,hp⟩

private theorem stack_upper_row (D E U : Skeleton c) (z : Nat) (high : c.H < z) :
    let a := stackInput spatial D U
    let b := stackInput spatial E U
    let height := 2*c.H+1
    movingRowStack a height (stationaryGroups (adhesionGroups a height)).flatten z =
      movingRowStack b height (stationaryGroups (adhesionGroups b height)).flatten z := by
  dsimp only
  let a := stackInput spatial D U
  let b := stackInput spatial E U
  let height := 2*c.H+1
  let fa := (stationaryGroups (adhesionGroups a height)).flatten
  let fb := (stationaryGroups (adhesionGroups b height)).flatten
  let row (r : Raw c.n Role) (f : Group c.n) := ((occupied r height).filter (fun p => !f.contains p && r p != .C)).filter (·.z == z)
  have equal : row a fa = row b fb := by
    simp only [row,occupied,List.filter_filter]
    apply List.filter_congr
    intro p _
    by_cases fits : p.z = z
    · have role : a p = b p := stack_read_upper D E U p (by omega)
      have fixed : p ∈ fa ↔ p ∈ fb := stack_upper_fixed_iff D E U (by omega)
      simp [fits,role,List.contains_eq_mem,fixed]
    · simp [Bool.eq_false_iff.mpr (fun h => fits (beq_iff_eq.mp h))]
  change (physics% components) (row a fa) (connected a) = (physics% components) (row b fb) (connected b)
  rw [equal]
  apply stack_components_congr
  intro p hp q hq
  have pl : p.z = z := beq_iff_eq.mp (List.mem_filter.mp hp).2
  have ql : q.z = z := beq_iff_eq.mp (List.mem_filter.mp hq).2
  change connected (stackInput spatial D U) p q = connected (stackInput spatial E U) p q
  simp only [connected,stack_read_upper D E U p (by omega),stack_read_upper D E U q (by omega)]

private theorem stack_lower_dests (D U : Skeleton c) (p : Site c.n) :
    (∃ s : Site c.n, s.z < c.H ∧ (p,s) ∈ settlement (stackInput spatial D U) (2*c.H+1) []) ↔
      p ∈ occupied (Grid.raw .empty (spatialF D)) c.H := by
  constructor
  · rintro ⟨s,low,h⟩
    have origin := (stack_lower_pairs D U low).mp h
    have depth := settlement_nonascending _ _ _ origin
    exact (collapse_read_origin c _ c.H origin (by omega)).1
  · intro live
    obtain ⟨s,h⟩ := spatialF_has_origin D live
    have low := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ h)).1
    exact ⟨s,low,(stack_lower_pairs D U low).mpr h⟩

private theorem stack_block_origin (D U : Skeleton c) {g : Group c.n} {s : Site c.n}
    (member : g ∈ movingRowStack (stackInput spatial D U) (2*c.H+1)
      (stationaryGroups (adhesionGroups (stackInput spatial D U) (2*c.H+1))).flatten s.z) (inside : s ∈ g)
    (fit : s.z < 2*c.H+1) :
    let a := stackInput spatial D U
    let h := 2*c.H+1
    let f := (stationaryGroups (adhesionGroups a h)).flatten
    let t := settlement a h []
    (⟨(physics% landingHeight) g f t s.z,s.q⟩,s) ∈ t := by
  let envelope : Config := ⟨c.n,2*c.H+1,c.widthPositive,by omega⟩
  let a := stackInput spatial D U
  let x : Skeleton envelope := fun z q => a ⟨z.val,q⟩
  have agreement : Grid.raw (c := envelope) .empty x = a := by
    funext p
    by_cases fit : p.z < envelope.H
    · exact dite_eq_left fit
    · have far : 2*c.H+1 ≤ p.z := Nat.le_of_not_gt fit
      have up : c.H+1 ≤ p.z := by omega
      have past : ¬ p.z-(c.H+1) < c.H := by omega
      simp [Grid.raw,fit,a,stackInput,spatial,Nat.not_lt_of_ge up,past]
  have row : g ∈ movingRowStack (Grid.raw (c := envelope) .empty x) envelope.H (fixedSites x) s.z := by
    change g ∈ movingRowStack (Grid.raw (c := envelope) .empty x) envelope.H
      (stationaryGroups (adhesionGroups (Grid.raw (c := envelope) .empty x) envelope.H)).flatten s.z
    rw [agreement]
    exact member
  have falls := movingRow_lands_from_settlement x (z := s.z) fit row inside
  change (⟨(physics% landingHeight) g (stationaryGroups (adhesionGroups (Grid.raw (c := envelope) .empty x) envelope.H)).flatten
      (settlement (Grid.raw (c := envelope) .empty x) envelope.H []) s.z,s.q⟩,s) ∈ settlement (Grid.raw (c := envelope) .empty x) envelope.H [] at falls
  rw [agreement] at falls
  exact falls

private theorem stack_upper_pairs (D E U : Skeleton c) (equal : spatialF D = spatialF E)
    {p s : Site c.n} (high : c.H < s.z) :
    (p,s) ∈ settlement (stackInput spatial D U) (2*c.H+1) [] ↔
      (p,s) ∈ settlement (stackInput spatial E U) (2*c.H+1) [] := by
  let height := 2*c.H+1
  let raw (X : Skeleton c) := stackInput spatial X U
  let table (X : Skeleton c) := settlement (raw X) height []
  let fixed (X : Skeleton c) := (stationaryGroups (adhesionGroups (raw X) height)).flatten
  suffices transport : ∀ (z : Nat) (X Y : Skeleton c), spatialF X = spatialF Y →
      ∀ (s : Site c.n), s.z = z → c.H < s.z → ∀ (p : Site c.n), (p,s) ∈ table X → (p,s) ∈ table Y from
    ⟨transport s.z D E equal s rfl high p,transport s.z E D equal.symm s rfl high p⟩
  intro z
  induction z using Nat.strongRecOn with
  | ind z ih =>
    intro X Y agrees s row high p origin
    have source := settlement_preserves_occupied_source _ _ origin
    have fit := ((occupied_iff _ _ _).mp source).1
    have decomposed : (p,s) ∈ (fixed X).map (fun u => (u,u)) ++
        ((physics% movingLayers) (raw X) height (fixed X)).foldl ((physics% land) (fixed X)) [] := origin
    rcases List.mem_append.mp decomposed with stationary | moving
    · obtain ⟨u,hu,eq⟩ := List.mem_map.mp stationary
      obtain ⟨atP,atS⟩ := Prod.mk.inj eq
      subst p
      subst s
      have stable := (stack_upper_fixed_iff X Y U high).mp hu
      obtain ⟨g,hg,inside⟩ := List.mem_flatten.mp stable
      exact settlement_keeps_fixed _ _ [] hg inside
    · rcases landing_source (fixed X) _ [] moving with nothing | ⟨_,g,hg,inside⟩
      · cases nothing
      have flat : g ∈ (List.range height).flatMap (movingRowStack (raw X) height (fixed X)) := hg
      obtain ⟨level,_,hrow⟩ := List.mem_flatMap.mp flat
      have levelEq := movingRowStack_level (raw X) height (fixed X) hrow inside
      subst level
      have old := stack_block_origin X U hrow inside fit
      have moved : g ∈ movingRowStack (raw Y) height (fixed Y) s.z := by
        rw [← stack_upper_row X Y U s.z high]
        exact hrow
      have precedes (q : Site c.n) :
          (∃ t : Site c.n, t.z < s.z ∧ (q,t) ∈ table X) ↔
            (∃ t : Site c.n, t.z < s.z ∧ (q,t) ∈ table Y) := by
        have carry (A B : Skeleton c) (settled : spatialF A = spatialF B) :
            (∃ t : Site c.n, t.z < s.z ∧ (q,t) ∈ table A) →
            (∃ t : Site c.n, t.z < s.z ∧ (q,t) ∈ table B) := by
          rintro ⟨t,earlier,hit⟩
          by_cases low : t.z < c.H
          · have settledQ := (stack_lower_dests A U q).mp ⟨t,low,hit⟩
            rw [settled] at settledQ
            obtain ⟨u,lowU,arrives⟩ := (stack_lower_dests B U q).mpr settledQ
            exact ⟨u,by omega,arrives⟩
          · have upper : c.H < t.z := by
              by_cases gap : t.z = c.H
              · obtain ⟨z,q⟩ := t
                change z = c.H at gap
                subst z
                exact (((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ hit)).2 (stack_gap A U q)).elim
              · omega
            exact ⟨t,earlier,ih t.z (row ▸ earlier) A B settled t rfl upper q hit⟩
        exact ⟨carry X Y agrees,carry Y X agrees.symm⟩
      have blockers (A : Skeleton c) (q : Site c.n) :
          q ∈ (fixed A).filter (·.z < s.z) ++ ((table A).filter (fun e => e.2.z < s.z)).map Prod.fst ↔
          ∃ t : Site c.n, t.z < s.z ∧ (q,t) ∈ table A := by
        constructor
        · intro hs
          rcases List.mem_append.mp hs with before | landed
          · obtain ⟨f,below⟩ := List.mem_filter.mp before
            obtain ⟨g,hg,hq⟩ := List.mem_flatten.mp f
            exact ⟨q,by simpa using below,settlement_keeps_fixed _ _ [] hg hq⟩
          · obtain ⟨⟨d,t⟩,ht,rfl⟩ := List.mem_map.mp landed
            obtain ⟨hit,below⟩ := List.mem_filter.mp ht
            exact ⟨t,by simpa using below,hit⟩
        · rintro ⟨t,before,ht⟩
          exact List.mem_append_right _ (List.mem_map.mpr ⟨(q,t),List.mem_filter.mpr ⟨ht,by simpa using before⟩,rfl⟩)
      have levels := landingHeight_eq_of_blocker_membership g g (fixed X) (fixed Y) (table X) (table Y) s.z s.z
        (fun q => and_congr_left' ((blockers X q).trans ((precedes q).trans (blockers Y q).symm)))
      have eq := settlement_unique_destination _ _ _ origin old
      have new := stack_block_origin Y U moved inside fit
      change (⟨(physics% landingHeight) g (fixed Y) (table Y) s.z,s.q⟩,s) ∈ table Y at new
      rw [← levels,← eq] at new
      exact new

/-- The lower contribution to a stack is determined by its once-settled grid. -/
theorem stack_eq_of_lower_settlement (D E U : Skeleton c) (settled : spatialF D = spatialF E) :
    stack spatial D U = stack spatial E U := by
  funext z q
  let p : Site c.n := ⟨z.val,q⟩
  let h := 2*c.H+1
  let raw (X : Skeleton c) := stackInput spatial X U
  let table (X : Skeleton c) := settlement (raw X) h []
  let result (X : Skeleton c) := select .empty (raw X) (table X) p
  change result D = result E
  have read (X : Skeleton c) (s : Site c.n) (pair : (p,s) ∈ table X) : result X = raw X s := by
    have value := (collapse_read_origin c (raw X) h pair z.isLt).2
    simp only [Grid.raw,p,z.isLt,dite_true] at value
    change select .empty (raw X) (table X) p = raw X s at value
    exact value
  have readLower (X : Skeleton c) (s : Site c.n) (low : s.z < c.H) (pair : (p,s) ∈ table X) :
      result X = spatialF X z q := by
    have origin := (stack_lower_pairs X U low).mp pair
    have value := (collapse_read_origin c (Grid.raw .empty X) c.H origin z.isLt).2
    change Grid.raw .empty (spatialF X) p = Grid.raw .empty X s at value
    have role : spatialF X z q = Grid.raw .empty X s := by simpa only [Grid.raw,p,z.isLt,dite_true] using value
    exact (read X s pair).trans ((stack_read_lower X U s (Nat.le_of_lt low)).trans role.symm)
  have compare (X Y : Skeleton c) (same : spatialF X = spatialF Y) (live : result X ≠ .empty) : result X = result Y := by
    obtain ⟨s,origin,value⟩ := select_origin .empty (raw X) (table X) live
    by_cases low : s.z < c.H
    · have hp := (stack_lower_dests X U p).mp ⟨s,low,origin⟩
      rw [same] at hp
      obtain ⟨t,lowT,lands⟩ := (stack_lower_dests Y U p).mpr hp
      rw [readLower X s low origin,readLower Y t lowT lands,same]
    · have high : c.H < s.z := by
        by_cases gap : s.z = c.H
        · obtain ⟨r,w⟩ := s
          change r = c.H at gap
          subst r
          exact (live (value.trans (stack_gap X U w))).elim
        · omega
      have pair := (stack_upper_pairs X Y U same high).mp origin
      exact value.trans ((stack_read_upper X Y U s high).trans (read Y s pair).symm)
  by_cases d : result D = .empty
  · by_cases e : result E = .empty
    · rw [d,e]
    · exact (compare E D settled.symm e).symm
  · exact compare D E settled d

theorem sameSpineV3_stack_eq_collapse_stack {D : Skeleton sixFive} (same : SameSpineV3 D) (U : Skeleton sixFive) :
    stack spatial D U = stack spatial (spatialF D) U :=
  stack_eq_of_lower_settlement D (spatialF D) U (controllable_stable _ (sameSpineV3_collapse_K same).1).symm

/-- An unstable same-spine lower input needs one trigger and then only layer appends. -/
theorem sameSpineV3_stackAppend_of_collapse {D : Skeleton sixFive} (same : SameSpineV3 D) (U : Skeleton sixFive) :
    StackAppend (spatialF D) (stack spatial D U) := by
  rw [sameSpineV3_stack_eq_collapse_stack same U]
  have made := sameSpineV3_collapse_spatialMake same
  have controlled := (sameSpineV3_collapse_K same).1
  exact sixFive_stackAppend_of_stable _ U (sixFiveStableInv_of_K _ (spatialMake_implies_A _ made) controlled)

theorem sixFive_stack_preserves_stableInv_of_sameSpine {D : Skeleton sixFive} (same : SameSpineV3 D) (U : Skeleton sixFive) :
    SixFiveStableInv (stack spatial D U) := by
  rw [sameSpineV3_stack_eq_collapse_stack same U]
  exact sixFive_stack_preserves_stableInv _ U (sixFiveStableInv_of_K _
    (spatialMake_implies_A _ (sameSpineV3_collapse_spatialMake same)) (sameSpineV3_collapse_K same).1)

private theorem left_spine_full_column {x : Skeleton sixFive} (spine : NonKSkeletonLeft65 x)
    (z : Fin 5) (q : Fin 6) (live : x z q ≠ .empty) : x 4 q ≠ .empty := by
  have slots : ∀ q : Fin 6, q = 0 ∨ q = 1 ∨ q = 2 ∨ 3 ≤ q.val := by decide
  rcases slots q with rfl | rfl | rfl | off
  · exact fun blank => Role.noConfusion (spine.2.2.1.1.symm.trans blank)
  · rcases spine.2.2.2.1.2.2.1 with ordinary | crystal
    · exact fun blank => Role.noConfusion (ordinary.symm.trans blank)
    · exact fun blank => Role.noConfusion (crystal.symm.trans blank)
  · rcases spine.2.2.2.2.2.1 with ordinary | crystal
    · exact fun blank => Role.noConfusion (ordinary.symm.trans blank)
    · exact fun blank => Role.noConfusion (crystal.symm.trans blank)
  · exact (live (spine.1.2 z q off)).elim

private theorem front_full_columns {x : Skeleton sixFive} (half : Half65 x) (rules : A x) (stable : Stable x)
    (outside : ¬ K x) (z : Fin 5) (q : Fin 6) (live : x z q ≠ .empty) : x 4 q ≠ .empty := by
  rcases sixFive_half_not_K_implies_skeleton x half rules stable outside with left | right
  · exact left_spine_full_column left z q live
  · have onMirror : mirror65 (mirror65 x) z q ≠ .empty := by rwa [mirror65_twice]
    have full := left_spine_full_column right z (mirrorCol6 q) onMirror
    change mirror65 (mirror65 x) 4 q ≠ .empty at full
    rwa [mirror65_twice] at full

private theorem stable_confined_inv65 (D : Skeleton sixFive) (rules : A D) (side : Side)
    (confined : ∀ z q, side.keeps q = false → D z q = .empty) (live : NonemptyGrid spatial D)
    (stable : Stable D) : SixFiveStableInv D := by
  by_cases controls : K D
  · exact sixFiveStableInv_of_K D rules controls
  refine ⟨stable,rules,?_⟩
  change ∀ g ∈ adhesionGroups (Grid.raw .empty D) 5, _ → ∀ p ∈ g, D 4 p.q ≠ .empty
  intro g hg _ p hp
  obtain ⟨fit,active⟩ := (occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ hg hp)
  let z : Fin 5 := ⟨p.z,fit⟩
  have atSite : D z p.q ≠ .empty := by simpa only [Grid.raw,fit,dite_true,z] using active
  cases side with
  | front =>
    have half : Half65 D := ⟨live,fun z q off => confined z q (by simpa [Side.keeps,sixFive] using off)⟩
    exact front_full_columns half rules stable controls z p.q atSite
  | back =>
    let y : Skeleton sixFive := rotate D 3
    have oriented : Half65 y := by
      obtain ⟨t,q,present⟩ := live
      refine ⟨⟨t,turnCol q 3,?_⟩,?_⟩
      · change D t (unturnCol (turnCol q 3) 3) ≠ .empty
        rwa [unturn_turn]
      · intro t q off
        have opposite : ∀ q : Fin 6, 3 ≤ q.val → Side.back.keeps (unturnCol (c := sixFive) q 3) = false := by decide
        exact confined t (unturnCol q 3) (opposite q off)
    have yRules : A y := fun q => rules (unturnCol q 3)
    have yNoK : ¬ K y := by
      intro paths
      have back : K (rotate (rotate D 3) (sixFive.n - 3 % sixFive.n)) := controllable_rotate y _ paths
      rw [rotate_cancel D 3] at back
      exact controls back
    have atMirror : y z (turnCol p.q 3) ≠ .empty := by
      change D z (unturnCol (turnCol p.q 3) 3) ≠ .empty
      rwa [unturn_turn]
    have high := front_full_columns oriented yRules (stable_rotate65 D 3 stable) yNoK z (turnCol p.q 3) atMirror
    change D 4 (unturnCol (turnCol p.q 3) 3) ≠ .empty at high
    rwa [unturn_turn] at high

/-- The noncontrollable branch of a stable cut is full in every occupied column. -/
theorem sixFive_cut_stableInv_of_stable (x : Skeleton sixFive) (rules : A x) (side : Side)
    (live : NonemptyGrid spatial (cut spatial x side)) (stable : Stable (cut spatial x side)) :
    SixFiveStableInv (cut spatial x side) :=
  stable_confined_inv65 _ (cut_preserves_A x rules side) side (cut_spatial_confined x side) live stable

end TMAM
