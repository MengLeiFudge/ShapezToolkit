import TMAM.SixFiveCorners

namespace TMAM

private def SixFar (a b : Fin 6) : Prop := a ≠ b ∧ ringAdjacent a b ≠ true

private theorem sixFar_unique_contact : ∀ a b p q : Fin 6,
    SixFar a b → SixFar a p → SixFar b p → SixFar a q → SixFar b q → p = q := by
  unfold SixFar
  decide +kernel

private theorem cycleColumns_far (raw : Raw 6 Role) (height : Nat) {g h : Group 6}
    (gg : g ∈ adhesionGroups raw height) (hh : h ∈ adhesionGroups raw height) (distinct : g ≠ h)
    {z : Nat} {a b : Fin 6} (ga : (⟨z,a⟩ : Site 6) ∈ g) (hb : (⟨z,b⟩ : Site 6) ∈ h)
    (noPinA : raw ⟨z,a⟩ ≠ .P) (noPinB : raw ⟨z,b⟩ ≠ .P) : SixFar a b := by
  refine ⟨?_,?_⟩
  · intro same; subst b; exact distinct (adhesionGroups_eq_of_shared raw height gg hh ga hb)
  · intro neighbor
    have aOcc := adhesionGroups_occupied raw height gg ga
    have bOcc := adhesionGroups_occupied raw height hh hb
    have aLive := ((occupied_iff raw height _).mp aOcc).2
    have bLive := ((occupied_iff raw height _).mp bOcc).2
    have edge : connected raw ⟨z,a⟩ ⟨z,b⟩ = true := by simp [connected,aLive,bLive,noPinA,noPinB,neighbor]
    have shared : (⟨z,a⟩ : Site 6) ∈ h := adhesionGroups_closed raw height hh hb (.step aOcc edge (.seed bOcc (by simp)))
    exact distinct (adhesionGroups_eq_of_shared raw height gg hh ga shared)

/-- A closed family of unsupported groups cannot fit across just two adjacent rows of a six-column ring. -/
theorem six_two_layer_no_needle_free_cycle (raw : Raw 6 Role) (height base : Nat) (family : List (Group 6))
    (nonempty : family ≠ []) (maximal : ∀ g ∈ family, g ∈ adhesionGroups raw height)
    (region : ∀ g ∈ family, ∀ p ∈ g, (p.z = base ∨ p.z = base+1) ∧ raw p ≠ .P)
    (next : ∀ g ∈ family, ∃ h ∈ family, supportEdge g h = true) : False := by
  have neq {g h : Group 6} (edge : supportEdge g h = true) : g ≠ h :=
    bne_iff_ne.mp (Bool.and_eq_true_iff.mp edge).1
  have contact {g h : Group 6} (gg : g ∈ family) (hh : h ∈ family) (edge : supportEdge g h = true) :
      ∃ q : Fin 6, (⟨base+1,q⟩ : Site 6) ∈ g ∧ (⟨base,q⟩ : Site 6) ∈ h := by
    obtain ⟨a,ha,bHit⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp edge).2
    obtain ⟨b,hb,over⟩ := List.any_eq_true.mp bHit
    have heights : a.z = b.z + 1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp over).2
    have columns : a.q = b.q := beq_iff_eq.mp (Bool.and_eq_true_iff.mp over).1
    have az := (region g gg a ha).1
    have bz := (region h hh b hb).1
    have rowA : a.z = base+1 := by omega
    have rowB : b.z = base := by omega
    have aEq : a = ⟨base+1,b.q⟩ := by cases a; rw [Site.mk.injEq]; exact ⟨rowA,columns⟩
    have bEq : b = ⟨base,b.q⟩ := by cases b; rw [Site.mk.injEq]; exact ⟨rowB,rfl⟩
    exact ⟨b.q,aEq ▸ ha,bEq ▸ hb⟩
  have bridge {g : Group 6} (gg : g ∈ family) {a b : Fin 6}
      (above : (⟨base+1,a⟩ : Site 6) ∈ g) (below : (⟨base,b⟩ : Site 6) ∈ g) :
      ∃ q : Fin 6, (⟨base,q⟩ : Site 6) ∈ g ∧ (⟨base+1,q⟩ : Site 6) ∈ g := by
    obtain ⟨q,low,high,_,_⟩ := adhesionGroup_crosses_level raw height base (maximal g gg) below above
      (by change base ≤ base; omega) (by change base < base+1; omega)
    exact ⟨q,low,high⟩
  have far {g h : Group 6} (gg : g ∈ family) (hh : h ∈ family) (diff : g ≠ h)
      {z : Nat} {a b : Fin 6} (atA : (⟨z,a⟩ : Site 6) ∈ g) (atB : (⟨z,b⟩ : Site 6) ∈ h) : SixFar a b :=
    cycleColumns_far raw height (maximal g gg) (maximal h hh) diff atA atB
      (region g gg _ atA).2 (region h hh _ atB).2
  obtain ⟨start,hs⟩ := List.exists_mem_of_ne_nil family nonempty
  obtain ⟨g,gg,startG⟩ := next start hs
  obtain ⟨h,hh,gh⟩ := next g gg
  obtain ⟨i,ii,hi⟩ := next h hh
  obtain ⟨last,ll,il⟩ := next i ii
  obtain ⟨_,_,gLow⟩ := contact hs gg startG
  obtain ⟨p,gHigh,hLow⟩ := contact gg hh gh
  obtain ⟨q,hHigh,iLow⟩ := contact hh ii hi
  obtain ⟨_,iHigh,_⟩ := contact ii ll il
  obtain ⟨a,aLow,aHigh⟩ := bridge gg gHigh gLow
  obtain ⟨b,bLow,bHigh⟩ := bridge hh hHigh hLow
  have ab := far gg hh (neq gh) aLow bLow
  have ap := far gg hh (neq gh) aLow hLow
  have bp := far hh gg (Ne.symm (neq gh)) bHigh gHigh
  by_cases same : i = g
  · subst i
    have aq := far gg hh (neq gh) aHigh hHigh
    have bq := far hh gg (Ne.symm (neq gh)) bLow iLow
    have eq := sixFar_unique_contact a b p q ab ap bp aq bq
    exact neq gh (adhesionGroups_eq_of_shared raw height (maximal g gg) (maximal h hh) gHigh (eq.symm ▸ hHigh))
  · obtain ⟨c,cLow,cHigh⟩ := bridge ii iHigh iLow
    have ac := far gg ii (Ne.symm same) aLow cLow
    have bc := far hh ii (neq hi) bLow cLow
    have eq := sixFar_unique_contact a b p c ab ap bp ac bc
    exact (Ne.symm same) (adhesionGroups_eq_of_shared raw height (maximal g gg) (maximal i ii) gHigh (eq.symm ▸ cHigh))

private theorem pinInput_low65 (x : Skeleton sixFive) (good : A x) :
    (∀ q, pinInput spatial x ⟨1,q⟩ ≠ .empty → pinInput spatial x ⟨0,q⟩ = .P) ∧
    (∀ q, pinInput spatial x ⟨2,q⟩ = .C → pinInput spatial x ⟨1,q⟩ ≠ .empty) := by
  let raw := Grid.raw .empty x
  let broken := pinBroken sixFive raw
  let pre := pinInput spatial x
  have high (z : Nat) (q : Fin 6) (hz : z < 4) : pre ⟨z+1,q⟩ =
      if broken.any (·.contains ⟨z,q⟩) then .empty else raw ⟨z,q⟩ := by
    change (if z < 4 && !(broken.any (·.contains ⟨z,q⟩)) then raw ⟨z,q⟩ else .empty) = _
    cases broken.any (·.contains ⟨z,q⟩) <;> simp [hz]
  constructor
  · intro q live
    change pre ⟨1,q⟩ ≠ .empty at live
    have old : raw ⟨0,q⟩ ≠ .empty := by
      intro blank; rw [high 0 q (by decide),blank] at live; exact live (by split <;> rfl)
    change (if raw ⟨0,q⟩ != .empty then Role.P else .empty) = .P
    simp [old]
  · intro q crystal
    change pre ⟨2,q⟩ = .C at crystal
    change pre ⟨1,q⟩ ≠ .empty
    rw [high 1 q (by decide)] at crystal
    have intact : broken.any (·.contains ⟨1,q⟩) = false := by
      cases hit : broken.any (·.contains ⟨1,q⟩)
      · rfl
      · rw [ite_eq_left hit] at crystal
        cases crystal
    have old : raw ⟨1,q⟩ = .C := by
      rw [ite_eq_right (fun h => Bool.noConfusion (intact.symm.trans h))] at crystal
      exact crystal
    have occupiedBelow : raw ⟨0,q⟩ ≠ .empty := by
      intro blank
      have lower := ((admissible_iff_column_rules x).mp good).2.2.1
      obtain ⟨z,hz,ordinary,_⟩ := lower 1 (by decide) q old (by decide) blank
      have eq : z = 0 := by omega
      subst z
      exact Role.noConfusion (blank.symm.trans ordinary)
    have keep : broken.any (·.contains ⟨0,q⟩) = false := by
      cases hit : broken.any (·.contains ⟨0,q⟩)
      · rfl
      · obtain ⟨g,hg,hp⟩ := List.any_eq_true.mp hit
        have at0 : (⟨0,q⟩ : Site 6) ∈ g := by simpa using hp
        have fusedG : g ∈ fusionGroups raw 5 := (List.mem_filter.mp hg).1
        have foot := fusionGroups_sites_crystal raw 5 fusedG at0
        have edge : fused raw ⟨1,q⟩ ⟨0,q⟩ = true := by simp [fused,connected,foot,old]
        have at1 := fusionGroups_closed_at_edge raw 5 fusedG at0 (by change 1 < 5; decide) edge
        have deleted : broken.any (·.contains ⟨1,q⟩) = true := List.any_eq_true.mpr ⟨g,hg,by simpa using at1⟩
        rw [intact] at deleted
        cases deleted
    rw [high 0 q (by decide)]
    rw [ite_eq_right (fun h => Bool.noConfusion (keep.symm.trans h))]
    exact occupiedBelow

/-- In a prepared pin lift, fixed groups through the second row already have a path to ground. -/
private theorem pinFixedPaths65 (y : Skeleton sixFive)
    (foot : ∀ q, Grid.raw .empty y ⟨1,q⟩ ≠ .empty → Grid.raw .empty y ⟨0,q⟩ = .P)
    (lowCrystal : ∀ q, Grid.raw .empty y ⟨2,q⟩ = .C → Grid.raw .empty y ⟨1,q⟩ ≠ .empty) :
    let raw := Grid.raw .empty y
    let fixed := stationaryGroups (adhesionGroups raw 5)
    ∀ g ∈ fixed, Reaches fixed supportEdge (fun h => touchesGround h || touchesPin raw h) g := by
  classical
  let raw := Grid.raw .empty y
  let groups := adhesionGroups raw 5
  let fixed := stationaryGroups groups
  let seed := fun h => touchesGround h || touchesPin raw h
  let path := Reaches fixed supportEdge seed
  have down {g h : Group 6} (gg : g ∈ fixed) (route : path h) {z : Nat} {q : Fin 6}
      (hi : (⟨z+1,q⟩ : Site 6) ∈ g) (lo : (⟨z,q⟩ : Site 6) ∈ h) : path g := by
    by_cases same : g = h
    · exact same.symm ▸ route
    · exact .step gg (Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr same,
        List.any_eq_true.mpr ⟨_,hi,List.any_eq_true.mpr ⟨_,lo,by simp⟩⟩⟩) route
  have floor (q : Fin 6) (live : raw ⟨0,q⟩ ≠ .empty) : ∃ g ∈ fixed, (⟨0,q⟩ : Site 6) ∈ g ∧ path g := by
    obtain ⟨g,gg,g0⟩ := adhesionGroups_cover raw 5 ((occupied_iff _ _ _).mpr ⟨by change 0 < 5; omega,live⟩)
    have ground : touchesGround g = true := List.any_eq_true.mpr ⟨_,g0,rfl⟩
    have f := stationaryGroups_ground groups gg ground
    exact ⟨g,f,g0,.seed f (Bool.or_eq_true_iff.mpr (Or.inl ground))⟩
  have rowOne (q : Fin 6) (live : raw ⟨1,q⟩ ≠ .empty) : ∃ g ∈ fixed, (⟨1,q⟩ : Site 6) ∈ g ∧ path g := by
    have pin := foot q live
    obtain ⟨g,gg,g0,go⟩ := floor q (fun blank => Role.noConfusion (pin.symm.trans blank))
    have h1 := stationary_cell_above raw 5 0 q (List.mem_flatten.mpr ⟨g,gg,g0⟩)
      ((occupied_iff _ _ _).mpr ⟨by change 1 < 5; omega,live⟩)
    obtain ⟨h,hh,mem⟩ := List.mem_flatten.mp h1
    exact ⟨h,hh,mem,down hh go mem g0⟩
  have reachLow {g : Group 6} (gg : g ∈ fixed) {q : Fin 6} {z : Nat} (small : z ≤ 2)
      (mem : (⟨z,q⟩ : Site 6) ∈ g) : path g := by
    have gm := stationaryGroups_subset groups gg
    have live := ((occupied_iff raw 5 _).mp (adhesionGroups_occupied raw 5 gm mem)).2
    have options : z = 0 ∨ z = 1 ∨ z = 2 := by omega
    rcases options with rfl | rfl | rfl
    · exact .seed gg (Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr ⟨_,mem,rfl⟩)))
    · obtain ⟨h,hh,at1,p⟩ := rowOne q live
      exact (adhesionGroups_eq_of_shared raw 5 (stationaryGroups_subset groups hh) gm at1 mem) ▸ p
    · by_cases above : ∃ p ∈ g, 2 < p.z
      · obtain ⟨p,hp,high⟩ := above
        obtain ⟨w,lo,_,crystal,_⟩ := adhesionGroup_crosses_level raw 5 2 gm mem hp (by change 2 ≤ 2; omega) high
        obtain ⟨h,_,lower,p⟩ := rowOne w (lowCrystal w crystal)
        exact down gg p lo lower
      · rcases stationaryGroups_supported groups gg with ground | ⟨h,hh,ne,supported⟩
        · exact .seed gg (Bool.or_eq_true_iff.mpr (Or.inl ground))
        · obtain ⟨a,ha,hit⟩ := List.any_eq_true.mp supported
          obtain ⟨b,hb,lower⟩ := List.any_eq_true.mp hit
          have atMost : a.z ≤ 2 := Nat.le_of_not_gt (fun high => above ⟨a,ha,high⟩)
          have rows : a.z = b.z + 1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp lower).2
          have bLive := ((occupied_iff raw 5 _).mp (adhesionGroups_occupied raw 5 (stationaryGroups_subset groups hh) hb)).2
          have casesB : b.z = 0 ∨ b.z = 1 := by omega
          have bp : path h := by
            rcases casesB with at0 | at1
            · exact .seed hh (Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr ⟨b,hb,beq_iff_eq.mpr at0⟩)))
            · have eq : b = ⟨1,b.q⟩ := by cases b; rw [Site.mk.injEq]; exact ⟨at1,rfl⟩
              obtain ⟨g',hg',hm,p⟩ := rowOne b.q (eq ▸ bLive)
              exact (adhesionGroups_eq_of_shared raw 5 (stationaryGroups_subset groups hg')
                (stationaryGroups_subset groups hh) hm (eq ▸ hb)) ▸ p
          exact .step gg (Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr ne,supported⟩) bp
  change ∀ g ∈ fixed, path g
  intro g gg
  by_cases reached : path g
  · exact reached
  exfalso
  let bad := fixed.filter (fun h => decide (¬ path h))
  have membership (h : Group 6) : h ∈ bad ↔ h ∈ fixed ∧ ¬ path h := by simp [bad]
  have gBad : g ∈ bad := (membership g).mpr ⟨gg,reached⟩
  apply six_two_layer_no_needle_free_cycle raw 5 3 bad (fun nil => by rw [nil] at gBad; cases gBad)
  · intro h hh; exact stationaryGroups_subset groups ((membership h).mp hh).1
  · intro h hh p hp
    obtain ⟨hfix,absent⟩ := (membership h).mp hh
    have hi : 2 < p.z := by
      apply Nat.lt_of_not_ge
      intro low
      cases p with
      | mk z q => exact absent (reachLow hfix low hp)
    have fit := ((occupied_iff _ _ _).mp (adhesionGroups_occupied raw 5 (stationaryGroups_subset groups hfix) hp)).1
    refine ⟨by omega,?_⟩
    intro needle
    exact absent (.seed hfix (Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨p,hp,beq_iff_eq.mpr needle⟩))))
  · intro h hh
    obtain ⟨hfix,absent⟩ := (membership h).mp hh
    rcases stationaryGroups_supported groups hfix with ground | ⟨b,hb,ne,sup⟩
    · exact (absent (.seed hfix (Bool.or_eq_true_iff.mpr (Or.inl ground)))).elim
    · have edge : supportEdge h b = true := Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr ne,sup⟩
      exact ⟨b,(membership b).mpr ⟨hb,fun p => absent (.step hfix edge p)⟩,edge⟩

/-- With rule A, a six-column pin lift settles into the needle/ground support class. -/
theorem sixFive_pin_K_of_A (x : Skeleton sixFive) (good : A x) : K (pin spatial x) := by
  let pre := pinInput spatial x
  let y : Skeleton sixFive := fun z q => pre ⟨z.val,q⟩
  have rawEq : Grid.raw .empty y = pre := by
    funext p
    obtain ⟨z,q⟩ := p
    by_cases fit : z < 5
    · exact dite_eq_left fit
    · rw [show Grid.raw .empty y ⟨z,q⟩ = .empty from dite_eq_right fit]
      cases z with
      | zero => exact (fit (by decide)).elim
      | succ z =>
        have beyond : ¬ z < 4 := by omega
        change Role.empty = if z < 4 && _ then _ else .empty
        simp [beyond]
  have pinEq : pin spatial x = spatialF y := by
    change collapse sixFive .empty id pre 5 [] = collapse sixFive .empty id (Grid.raw .empty y) 5 []
    rw [rawEq]
  rw [pinEq]
  refine controllable_of_walks _ (spatialF_supported_pins y) (fun _ live => spatialF_walk_of_fixed_paths y true ?_ live)
  obtain ⟨foot,crystal⟩ := pinInput_low65 x good
  have paths := pinFixedPaths65 y (by rw [rawEq]; exact foot) (by rw [rawEq]; exact crystal)
  simpa only [group_support_seed,Bool.true_and] using paths

/-- A stable six-by-five grid may use a suspended group only in columns occupied up to the cap. -/
def SixFiveStableInv (x : Skeleton sixFive) : Prop :=
  Stable x ∧ A x ∧
    let raw := Grid.raw .empty x
    let groups := adhesionGroups raw 5
    ∀ g ∈ groups, ¬ Reaches groups supportEdge (fun h => touchesGround h || touchesPin raw h) g →
      ∀ p ∈ g, x 4 p.q ≠ .empty

private def SplitFront65 (x : Skeleton sixFive) : Skeleton sixFive := stripMask x .front
private def SplitBack65 (x : Skeleton sixFive) : Skeleton sixFive := rotate (stripMask x .back) 3

/-- Both occupied half faces of a seam have a suspended spine on the same side. -/
def SameSpineV3 (x : Skeleton sixFive) : Prop :=
  ∃ k : Fin 3,
    let y := rotate x k.val
    let a := SplitFront65 y
    let b := SplitBack65 y
    (NonKSkeletonLeft65 a ∧ NonKSkeletonLeft65 b) ∨
      (NonKSkeletonLeft65 (mirror65 a) ∧ NonKSkeletonLeft65 (mirror65 b))

private theorem finSix65 : ∀ q : Fin 6, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by decide

private theorem rotateMade65 {x : Skeleton sixFive} (made : SpatialMake x) (k : Nat) : SpatialMake (rotate x k) := by
  apply MakeWith.unary (.rotate k) made
  obtain ⟨z,q,live⟩ := made_nonempty made
  exact ⟨z,turnCol q k,by change x z (unturnCol (turnCol q k) k) ≠ .empty; rwa [unturn_turn]⟩

private theorem rotateF65 (x : Skeleton sixFive) (k : Nat) : spatialF (rotate x k) = rotate (spatialF x) k := by
  symm
  apply collapse_rotate _ _ 5 k
  intro p
  simp only [Grid.raw]
  split
  · rename_i fit
    change x ⟨p.z,fit⟩ (unturnCol (turnCol p.q k) k) = _
    rw [unturn_turn]
  · rfl

theorem sameSpineV3_spatialMake {x : Skeleton sixFive} (same : SameSpineV3 x) : SpatialMake x := by
  obtain ⟨k,pair⟩ := same
  let y := rotate x k.val
  let a := SplitFront65 y
  let b := SplitBack65 y
  have families : NonKSkeletonHalf65 a ∧ NonKSkeletonHalf65 b := by
    rcases pair with ⟨a,b⟩ | ⟨a,b⟩
    · exact ⟨Or.inl a,Or.inl b⟩
    · exact ⟨Or.inr a,Or.inr b⟩
  have left := nonKSkeletonHalf65_spatialMake a families.1
  have right := nonKSkeletonHalf65_spatialMake b families.2
  have aKeep : ∀ z q, Side.front.keeps q = false → a z q = .empty := by
    intro z q h; simp [a,SplitFront65,stripMask,h]
  have bKeep : ∀ z q, Side.back.keeps q = false → rotate b 3 z q = .empty := by
    intro z q h
    rcases finSix65 q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | contradiction | rfl
  have eq : mergeHalves a (rotate b 3) = y := by
    funext z q
    rcases finSix65 q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have made : SpatialMake y := eq ▸ strip_make_merge_stable a (rotate b 3) left (rotateMade65 right 3)
    (nonKSkeletonHalf65_stable a families.1) (stable_rotate65 b 3 (nonKSkeletonHalf65_stable b families.2)) aKeep bKeep
  exact rotate_cancel x k.val ▸ rotateMade65 made (sixFive.n - k.val % sixFive.n)

private theorem splitFrontMirror65 (x : Skeleton sixFive) : SplitFront65 (mirror65 x) = mirror65 (SplitFront65 x) := by
  funext z q; rcases finSix65 q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem splitBackMirror65 (x : Skeleton sixFive) : SplitBack65 (mirror65 x) = mirror65 (SplitBack65 x) := by
  funext z q; rcases finSix65 q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem occupiedRow_connected65 (raw : Raw 6 Role) (z : Nat) (fit : z < 5)
    (full : ∀ q, raw ⟨z,q⟩ ≠ .empty ∧ raw ⟨z,q⟩ ≠ .P) (q : Fin 6) :
    ConnectedIn (occupied raw 5) (connected raw) ⟨z,q⟩ ⟨z,0⟩ := by
  have here (q : Fin 6) : (⟨z,q⟩ : Site 6) ∈ occupied raw 5 := (occupied_iff _ _ _).mpr ⟨fit,(full q).1⟩
  have reach (k : Nat) (hk : k < 6) : ConnectedIn (occupied raw 5) (connected raw) ⟨z,⟨k,hk⟩⟩ ⟨z,0⟩ := by
    induction k with
    | zero => exact .seed (here 0) (by simp)
    | succ k ih =>
      have prev : k < 6 := by omega
      have edge : ringAdjacent (⟨k+1,hk⟩ : Fin 6) ⟨k,prev⟩ = true := by
        have mod : (k+1) % 6 = k+1 := Nat.mod_eq_of_lt hk
        simp [ringAdjacent,mod]
      unfold ConnectedIn at ih ⊢
      refine Reaches.step (b := ⟨z,⟨k,prev⟩⟩) (here ⟨k+1,hk⟩) ?_ (ih prev)
      exact (show connected raw ⟨z,⟨k+1,hk⟩⟩ ⟨z,⟨k,prev⟩⟩ = true by
        have a := full ⟨k+1,hk⟩
        have b := full ⟨k,prev⟩
        simp [connected,a.1,a.2,b.1,b.2,edge])
  exact reach q.val q.isLt

private def NonPin65 (role : Role) : Prop := role ≠ .empty ∧ role ≠ .P
private theorem nonPinN65 : NonPin65 .N := ⟨Role.noConfusion,Role.noConfusion⟩
private theorem nonPinC65 : NonPin65 .C := ⟨Role.noConfusion,Role.noConfusion⟩

private theorem leftSpines_connect65 (x : Skeleton sixFive)
    (a : NonKSkeletonLeft65 (SplitFront65 x)) (b : NonKSkeletonLeft65 (SplitBack65 x)) :
    let raw := Grid.raw .empty x
    (∀ q, raw ⟨1,q⟩ = .empty) ∧ raw ⟨0,0⟩ = .N ∧ raw ⟨2,0⟩ = .C ∧
    (∀ p ∈ occupied raw 5, 2 ≤ p.z → ConnectedIn (occupied raw 5) (connected raw) p ⟨2,0⟩) := by
  let raw := Grid.raw .empty x
  obtain ⟨_,_,⟨a4,a3,a2,a1,a0⟩,⟨m3,m1,m4,m2⟩,⟨r1,r4,r3,r2,_⟩⟩ := a
  obtain ⟨_,_,⟨b4,b3,b2,b1,_⟩,⟨n3,n1,n4,n2⟩,⟨s1,s4,s3,s2,_⟩⟩ := b
  have ordinary {r : Role} (mat : r = .N ∨ r = .C) : NonPin65 r := by
    rcases mat with rfl | rfl
    · exact nonPinN65
    · exact nonPinC65
  have bandTwo (q : Fin 6) : NonPin65 (raw ⟨2,q⟩) := by
    rcases finSix65 q with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ordinary (Or.inr a2)
    · exact ordinary m2
    · exact ordinary r2
    · exact ordinary (Or.inr b2)
    · exact ordinary n2
    · exact ordinary s2
  have bandFour (q : Fin 6) : NonPin65 (raw ⟨4,q⟩) := by
    rcases finSix65 q with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ordinary (Or.inr a4)
    · exact ordinary m4
    · exact ordinary r4
    · exact ordinary (Or.inr b4)
    · exact ordinary n4
    · exact ordinary s4
  let conn := ConnectedIn (occupied raw 5) (connected raw)
  have vertical (z : Nat) (q : Fin 6) (fit : z+1 < 5)
      (top : raw ⟨z+1,q⟩ = .C) (bot : raw ⟨z,q⟩ = .C) : conn ⟨z+1,q⟩ ⟨z,q⟩ := by
    have aLive : (⟨z+1,q⟩ : Site 6) ∈ occupied raw 5 := (occupied_iff _ _ _).mpr ⟨fit,by rw [top]; decide⟩
    have bLive : (⟨z,q⟩ : Site 6) ∈ occupied raw 5 := (occupied_iff _ _ _).mpr ⟨by change z < 5; omega,by rw [bot]; decide⟩
    exact .step aLive (by simp [connected,top,bot]) (.seed bLive (by simp))
  have band2 (q : Fin 6) : conn ⟨2,q⟩ ⟨2,0⟩ := occupiedRow_connected65 raw 2 (by decide) bandTwo q
  have aDown : conn ⟨3,0⟩ ⟨2,0⟩ := vertical 2 0 (by decide) a3 a2
  have bDown : conn ⟨3,3⟩ ⟨2,0⟩ := connectedIn_trans (vertical 2 3 (by decide) b3 b2) (band2 3)
  have highDown : conn ⟨4,0⟩ ⟨2,0⟩ := connectedIn_trans (vertical 3 0 (by decide) a4 a3) aDown
  have lateral {q r : Fin 6} (a : NonPin65 (raw ⟨3,q⟩)) (b : NonPin65 (raw ⟨3,r⟩))
      (adjacent : ringAdjacent q r = true) (trail : conn ⟨3,r⟩ ⟨2,0⟩) : conn ⟨3,q⟩ ⟨2,0⟩ := by
    exact .step ((occupied_iff _ _ _).mpr ⟨by change 3 < 5; decide,a.1⟩)
      (by simp [connected,a.1,a.2,b.1,b.2,adjacent]) trail
  refine ⟨?_,a0,a2,?_⟩
  · intro q
    rcases finSix65 q with rfl | rfl | rfl | rfl | rfl | rfl
    · exact a1
    · exact m1
    · exact r1
    · exact b1
    · exact n1
    · exact s1
  · rintro ⟨z,q⟩ hp high
    obtain ⟨fit,live⟩ := (occupied_iff raw 5 _).mp hp
    change z < 5 at fit
    change 2 ≤ z at high
    have rows : z = 2 ∨ z = 3 ∨ z = 4 := by omega
    rcases rows with rfl | rfl | rfl
    · exact band2 q
    · rcases finSix65 q with rfl | rfl | rfl | rfl | rfl | rfl
      · exact aDown
      · exact (live m3).elim
      · exact lateral (ordinary r3) (ordinary (Or.inr b3)) (by decide) bDown
      · exact bDown
      · exact (live n3).elim
      · exact lateral (ordinary s3) (ordinary (Or.inr a3)) (by decide) aDown
    · exact connectedIn_trans (occupiedRow_connected65 raw 4 (by decide) bandFour q) highDown

private theorem connectedHigh65_settles (x : Skeleton sixFive)
    (rowBlank : ∀ q, Grid.raw .empty x ⟨1,q⟩ = .empty) (floor : Grid.raw .empty x ⟨0,0⟩ = .N)
    (head : Grid.raw .empty x ⟨2,0⟩ = .C)
    (high : ∀ p ∈ occupied (Grid.raw .empty x) 5, 2 ≤ p.z →
      ConnectedIn (occupied (Grid.raw .empty x) 5) (connected (Grid.raw .empty x)) p ⟨2,0⟩) :
    ¬ Stable x ∧ K (spatialF x) ∧ NonemptyGrid spatial (spatialF x) ∧
      (∀ z q, spatialF x z q = .C → z.val = 0) := by
  let raw := Grid.raw .empty x
  let groups := adhesionGroups raw 5
  let fixed := stationaryGroups groups
  have headOcc : (⟨2,0⟩ : Site 6) ∈ occupied raw 5 := (occupied_iff _ _ _).mpr ⟨by decide,fun blank => Role.noConfusion (head.symm.trans blank)⟩
  obtain ⟨g,gg,headMem⟩ := adhesionGroups_cover raw 5 headOcc
  have inG (p : Site 6) (live : p ∈ occupied raw 5) (up : 2 ≤ p.z) : p ∈ g :=
    adhesionGroups_closed raw 5 gg headMem (high p live up)
  have above (p : Site 6) (mem : p ∈ g) : 2 ≤ p.z := by
    have gap := adhesionGroup_gap raw 5 1 rowBlank gg mem headMem
    have notBelow : ¬ p.z < 1 := fun h => Nat.not_lt_of_ge (by decide : 1 ≤ 2) (gap.mp h)
    by_cases atGap : p.z = 1
    · have live := ((occupied_iff raw 5 _).mp (adhesionGroups_occupied raw 5 gg mem)).2
      obtain ⟨z,q⟩ := p
      change z = 1 at atGap
      subst z
      exact (live (rowBlank q)).elim
    · omega
  have notFixed : g ∉ fixed := by
    intro settled
    rcases stationaryGroups_supported groups settled with touches | ⟨h,hh,distinct,holds⟩
    · obtain ⟨p,hp,height⟩ := List.any_eq_true.mp touches
      have := above p hp
      have low : p.z = 0 := beq_iff_eq.mp height
      omega
    · obtain ⟨p,hp,hit⟩ := List.any_eq_true.mp holds
      obtain ⟨q,hq,under⟩ := List.any_eq_true.mp hit
      have qOcc := adhesionGroups_occupied raw 5 (stationaryGroups_subset groups hh) hq
      have pHigh := above p hp
      have eq : p.z = q.z + 1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp under).2
      have qHigh : 2 ≤ q.z := by
        by_cases tooLow : q.z = 1
        · obtain ⟨z,q⟩ := q
          change z = 1 at tooLow
          subst z
          exact (((occupied_iff _ _ _).mp qOcc).2 (rowBlank q)).elim
        · omega
      exact distinct (adhesionGroups_eq_of_shared raw 5 gg (stationaryGroups_subset groups hh) (inG q qOcc qHigh) hq)
  have fixedGround (p : Site 6) (h : Group 6) (hh : h ∈ fixed) (hp : p ∈ h) : p.z = 0 := by
    have pOcc := adhesionGroups_occupied raw 5 (stationaryGroups_subset groups hh) hp
    by_cases height : 2 ≤ p.z
    · exact (notFixed ((adhesionGroups_eq_of_shared raw 5 (stationaryGroups_subset groups hh) gg hp
        (inG p pOcc height)) ▸ hh)).elim
    · by_cases zOne : p.z = 1
      · obtain ⟨z,q⟩ := p; change z = 1 at zOne; subst z
        exact (((occupied_iff raw 5 _).mp pOcc).2 (rowBlank q)).elim
      · omega
  have paths (h : Group 6) (hh : h ∈ fixed) : Reaches fixed supportEdge
      (fun z => z.any (supportSeed raw true)) h := by
    obtain ⟨p,hp⟩ := adhesionGroup_has_site raw 5 (stationaryGroups_subset groups hh)
    exact .seed hh (List.any_eq_true.mpr ⟨p,hp,by simp [supportSeed,fixedGround p h hh hp]⟩)
  have notStable : ¬ Stable x := fun h => notFixed (stationaryGroups_of_stable x h g gg)
  have controls : K (spatialF x) := controllable_of_walks _ (spatialF_supported_pins x)
    (fun _ occ => spatialF_walk_of_fixed_paths x true paths occ)
  have present : (⟨0,0⟩ : Site 6) ∈ occupied raw 5 := (occupied_iff _ _ _).mpr ⟨by decide,fun blank => Role.noConfusion (floor.symm.trans blank)⟩
  obtain ⟨h,hh,at0⟩ := adhesionGroups_cover raw 5 present
  have settled := stationaryGroups_ground groups hh (List.any_eq_true.mpr ⟨_,at0,rfl⟩)
  have floorAfter := (spatialF_fixed_site x (List.mem_flatten.mpr ⟨h,settled,at0⟩)).2
  refine ⟨notStable,controls,⟨0,0,fun blank => Role.noConfusion (floor.symm.trans (floorAfter.symm.trans blank))⟩,?_⟩
  intro z q crystal
  change select .empty raw (settlement raw 5 []) ⟨z.val,q⟩ = .C at crystal
  obtain ⟨src,origin,value⟩ := select_origin .empty raw (settlement raw 5 [])
    (fun blank => Role.noConfusion (crystal.symm.trans blank))
  have source := value.symm.trans crystal
  have same := settlement_crystal_fixed raw 5 [] origin source
  subst src
  obtain ⟨h,hh,hp⟩ := settlement_crystal_group_fixed raw 5 origin source
  exact fixedGround _ h hh hp

private theorem leftSpines_settles65 (x : Skeleton sixFive)
    (a : NonKSkeletonLeft65 (SplitFront65 x)) (b : NonKSkeletonLeft65 (SplitBack65 x)) :
    ¬ Stable x ∧ K (spatialF x) ∧ NonemptyGrid spatial (spatialF x) ∧
      (∀ z q, spatialF x z q = .C → z.val = 0) := by
  obtain ⟨blank,floor,high,connect⟩ := leftSpines_connect65 x a b
  exact connectedHigh65_settles x blank floor high connect

private theorem seamSettlement65 (x : Skeleton sixFive)
    (both : NonKSkeletonLeft65 (SplitFront65 x) ∧ NonKSkeletonLeft65 (SplitBack65 x) ∨
      NonKSkeletonLeft65 (mirror65 (SplitFront65 x)) ∧ NonKSkeletonLeft65 (mirror65 (SplitBack65 x))) :
    ¬ Stable x ∧ K (spatialF x) ∧ NonemptyGrid spatial (spatialF x) ∧
      (∀ z q, spatialF x z q = .C → z.val = 0) := by
  rcases both with ⟨a,b⟩ | ⟨a,b⟩
  · exact leftSpines_settles65 x a b
  · have facts := leftSpines_settles65 (mirror65 x) (by rwa [splitFrontMirror65]) (by rwa [splitBackMirror65])
    rw [spatialF_mirror65] at facts
    have k := K_mirror65 facts.2.1
    rw [mirror65_twice] at k
    refine ⟨fun stable => facts.1 (stable_mirror65 stable), k, ?_, ?_⟩
    · obtain ⟨z,q,live⟩ := facts.2.2.1
      exact ⟨z,mirrorCol6 q,live⟩
    · intro z q crystal
      have role : mirror65 (spatialF x) z (mirrorCol6 q) = .C := by
        change mirror65 (mirror65 (spatialF x)) z q = .C
        rwa [mirror65_twice]
      exact facts.2.2.2 z _ role

private theorem sameSpineSettlement65 {x : Skeleton sixFive} (same : SameSpineV3 x) :
    ¬ Stable x ∧ K (spatialF x) ∧ NonemptyGrid spatial (spatialF x) ∧
      (∀ z q, spatialF x z q = .C → z.val = 0) := by
  obtain ⟨k,parts⟩ := same
  obtain ⟨unstable,kClass,present,crystals⟩ := seamSettlement65 (rotate x k.val) parts
  rw [rotateF65] at kClass present crystals
  have again := controllable_rotate _ (sixFive.n - k.val % sixFive.n) kClass
  rw [rotate_cancel] at again
  obtain ⟨z,q,live⟩ := present
  refine ⟨fun stable => unstable (stable_rotate65 _ _ stable),again,⟨z,unturnCol q k.val,live⟩,?_⟩
  intro z q crystal
  apply crystals z (turnCol q k.val)
  change spatialF x z (unturnCol (turnCol q k.val) k.val) = .C
  rwa [unturn_turn]

theorem sameSpineV3_not_stable {x : Skeleton sixFive} (same : SameSpineV3 x) : ¬ Stable x :=
  (sameSpineSettlement65 same).1

theorem sameSpineV3_collapse_K {x : Skeleton sixFive} (same : SameSpineV3 x) :
    K (spatialF x) ∧ NonemptyGrid spatial (spatialF x) := ⟨(sameSpineSettlement65 same).2.1, (sameSpineSettlement65 same).2.2.1⟩

theorem sameSpineV3_collapse_ground_crystals {x : Skeleton sixFive} (same : SameSpineV3 x) {z q}
    (crystal : spatialF x z q = .C) : z.val = 0 :=
  (sameSpineSettlement65 same).2.2.2 z q crystal

theorem sixFiveStableInv_of_K (x : Skeleton sixFive) (rules : A x) (controls : K x) : SixFiveStableInv x := by
  refine ⟨controllable_stable x controls,rules,?_⟩
  let raw := Grid.raw .empty x
  let groups := adhesionGroups raw 5
  let seed := fun g => touchesGround g || touchesPin raw g
  have len : (reach groups supportEdge seed).length = groups.length :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp controls).2
  have all := (reach_sublist groups supportEdge seed).eq_of_length len
  change ∀ g ∈ groups, ¬ Reaches groups supportEdge seed g → ∀ p ∈ g, x 4 p.q ≠ .empty
  intro g member unreachable
  have route := (reach_iff groups supportEdge seed g).mp (by rwa [all])
  exact (unreachable route).elim


end TMAM
