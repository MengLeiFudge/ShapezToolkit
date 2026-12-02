import TMAM.SixFourStripPeel

namespace TMAM

/-- A four-layer column, specified from ground to top. -/
def stripColumn4 (a b c d : Role) (z : Fin 4) : Role :=
  match z.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

@[local simp] private theorem strip_row_three : (3 : Fin 4).val = 3 := rfl

private theorem strip_rows : ∀ z : Fin 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide

/-- Rule A excludes a pin between an ordinary cell and a higher crystal. -/
theorem strip_NPC_not_admissible : admissible [.empty, .N, .P, .C] = false := by decide +kernel

private theorem strip_front_window (k : Nat) (q : Fin (stripConfig k).n) :
    stripWindowKeeps (c := stripConfig k) 0 q = Side.front.keeps q := by
  have same : unturnCol (c := stripConfig k) q 0 = q := by
    apply Fin.ext
    change (q.val + (stripConfig k).n - 0 % (stripConfig k).n) % (stripConfig k).n = _
    simp [Nat.mod_eq_of_lt q.isLt]
  simp only [stripWindowKeeps,same]

private theorem strip_fusion_below_barrier {c : Config} (raw : Raw c.n Role) (row : Nat)
    (barrier : ∀ q, raw ⟨row,q⟩ ≠ .C) {g : Group c.n} (group : g ∈ fusionGroups raw c.H)
    {a b : Site c.n} (insideA : a ∈ g) (insideB : b ∈ g) : a.z < row ↔ b.z < row := by
  let domain := (sites c.n c.H).filter (fun p => raw p == .C)
  have edgeSide (p q : Site c.n) (edge : fused raw p q = true) : p.z < row ↔ q.z < row := by
    have bond := fused_connected raw p q edge
    have roles := (Bool.and_eq_true_iff.mp edge).1
    have roleP : raw p = .C := beq_iff_eq.mp (Bool.and_eq_true_iff.mp roles).1
    have roleQ : raw q = .C := beq_iff_eq.mp (Bool.and_eq_true_iff.mp roles).2
    have skip (s : Site c.n) (role : raw s = .C) : s.z ≠ row := by
      obtain ⟨z,r⟩ := s
      intro h
      change z = row at h
      subst z
      exact barrier _ role
    have skipP := skip p roleP
    have skipQ := skip q roleQ
    simp [connected,roleP,roleQ,Bool.and_eq_true,Bool.or_eq_true] at bond
    rcases bond with ⟨_,down | up⟩ | ⟨same,_⟩ <;> omega
  obtain ⟨seed,_,eq⟩ := components_seed domain (fused raw) group
  have walk {p : Site c.n} (hp : p ∈ g) : p.z < row ↔ seed.z < row := by
    have path : ConnectedIn domain (fused raw) p seed := by
      apply (reach_iff _ _ _ _).mp
      rw [eq] at hp
      exact hp
    clear hp
    induction path with
    | seed _ yes => rw [of_decide_eq_true yes]
    | step _ edge _ ih => exact (edgeSide _ _ edge).trans ih
  exact (walk insideA).trans (walk insideB).symm

/-- Remove low crystals across the front cut, keeping the other front cells before gravity acts. -/
def stripFrontErased {c : Config} (x : Skeleton c) (depth : Nat) : Skeleton c :=
  fun z q => if Side.front.keeps q && !(decide (z.val < depth) && x z q == .C) then x z q else .empty

/-- A crystal-free row separates the retained higher crystal groups from the cut triggers below. -/
theorem strip_cut_of_crystal_barrier {c : Config} (x : Skeleton c) (depth : Nat)
    (barrier : ∀ q, Grid.raw .empty x ⟨depth,q⟩ ≠ .C)
    (outside : ∀ p : Site c.n, Grid.raw .empty x p = .C → Side.front.keeps p.q = false → p.z < depth)
    (broken : ∀ p : Site c.n, Grid.raw .empty x p = .C → p.z < depth → Side.front.keeps p.q = true →
      ∃ g ∈ fusionGroups (Grid.raw .empty x) c.H, p ∈ g ∧ ∃ b ∈ g, Side.front.keeps b.q = false) :
    cut spatial x .front = spatialF (stripFrontErased x depth) := by
  let raw := Grid.raw .empty x
  let clipped : Raw c.n Role := fun p => if Side.front.keeps p.q then raw p else .empty
  let groups := fusionGroups raw c.H
  let hit := groups.filter fun g => g.any fun p => clipped p == .empty
  have read (z : Fin c.H) (p : Fin c.n) : clipped ⟨z.val,p⟩ = if Side.front.keeps p then x z p else .empty := by
    simp [clipped,raw,Grid.raw,z.isLt]
  have cells (z : Fin c.H) (q : Fin c.n) : removeBroken clipped groups ⟨z.val,q⟩ = stripFrontErased x depth z q := by
    cases keep : Side.front.keeps q
    · rcases removeBroken_eq_or_empty clipped groups ⟨z.val,q⟩ with same | gone
      · simpa [read,stripFrontErased,keep] using same
      · simpa [stripFrontErased,keep] using gone
    · by_cases erase : z.val < depth ∧ x z q = .C
      · obtain ⟨g,hg,has,trigger,inside,absent⟩ := broken ⟨z.val,q⟩
          (by simp [Grid.raw,z.isLt,erase.2]) erase.1 keep
        have gone : clipped trigger = .empty := ite_eq_right (by simp [absent])
        have deleted : hit.any (·.contains (⟨z.val,q⟩ : Site c.n)) = true :=
          List.any_eq_true.mpr ⟨g,List.mem_filter.mpr ⟨hg,List.any_eq_true.mpr ⟨trigger,inside,by simp [gone]⟩⟩,
            by simpa using has⟩
        unfold removeBroken
        change (if hit.any (·.contains (⟨z.val,q⟩ : Site c.n)) then Role.empty else clipped ⟨z.val,q⟩) = _
        rw [deleted]
        simp [stripFrontErased,keep,erase.1,erase.2]
      · have retained : hit.any (·.contains (⟨z.val,q⟩ : Site c.n)) = false := by
          apply Bool.eq_false_iff.mpr
          intro deleted
          obtain ⟨g,hg,has⟩ := List.any_eq_true.mp deleted
          obtain ⟨trigger,inside,gone⟩ := List.any_eq_true.mp (List.mem_filter.mp hg).2
          have has' : (⟨z.val,q⟩ : Site c.n) ∈ g := by simpa using has
          have crystal := fusionGroups_sites_crystal raw c.H (List.mem_filter.mp hg).1 has'
          have crystalTrigger := fusionGroups_sites_crystal raw c.H (List.mem_filter.mp hg).1 inside
          have absent : Side.front.keeps trigger.q = false := by
            cases test : Side.front.keeps trigger.q
            · rfl
            · have stays : clipped trigger = raw trigger := ite_eq_left test
              simp [stays,crystalTrigger] at gone
          have low := (strip_fusion_below_barrier raw depth barrier (List.mem_filter.mp hg).1 has' inside).mpr
            (outside trigger crystalTrigger absent)
          exact erase ⟨low,by simpa [raw,Grid.raw,z.isLt] using crystal⟩
        unfold removeBroken
        change (if hit.any (·.contains (⟨z.val,q⟩ : Site c.n)) then Role.empty else clipped ⟨z.val,q⟩) = _
        rw [retained]
        simp only [Bool.false_eq_true,ite_false,read,keep,ite_true,stripFrontErased, Bool.true_and]
        by_cases low : z.val < depth
        · have noCrystal : x z q ≠ .C := fun crystal => erase ⟨low,crystal⟩
          simp [low,noCrystal]
        · simp [low]
  have eq : removeBroken clipped groups = Grid.raw .empty (stripFrontErased x depth) := by
    funext p
    obtain ⟨z,q⟩ := p
    by_cases fit : z < c.H
    · simpa [Grid.raw,fit] using cells ⟨z,fit⟩ q
    · have empty : Grid.raw .empty (stripFrontErased x depth) ⟨z,q⟩ = .empty := by simp [Grid.raw,fit]
      rw [empty]
      rcases removeBroken_eq_or_empty clipped groups ⟨z,q⟩ with same | gone
      · rw [same]
        simp [clipped,raw,Grid.raw,fit]
      · exact gone
  change collapse c .empty id clipped c.H groups = _
  rw [collapse_spatial_prepared,eq]
  rfl

private theorem strip_front_release_prefix {c : Config} (x y : Skeleton c) (depth : Nat)
    (q trigger : Fin c.n) (positive : 0 < depth) (fitDepth : depth ≤ c.H)
    (made : SpatialMake x) (stable : Stable y) (live : NonemptyGrid spatial y)
    (remove : Side.front.keeps trigger = false)
    (adjacent : ringAdjacent trigger q = true)
    (atTrigger : x ⟨0,c.heightPositive⟩ trigger = .C)
    (run : ∀ z : Fin c.H, z.val < depth → x z q = .C)
    (barrier : ∀ q, Grid.raw .empty x ⟨depth,q⟩ ≠ .C)
    (below : ∀ z p, z.val < depth → Side.front.keeps p = true → x z p = .C → p = q)
    (outside : ∀ p : Site c.n, Grid.raw .empty x p = .C → Side.front.keeps p.q = false → p.z < depth)
    (target : ∀ z p, y z p = if Side.front.keeps p then
      (if p = q ∧ z.val < depth then .empty else x z p) else .empty) : SpatialMake y := by
  let raw := Grid.raw .empty x
  have runRaw (h : Nat) (bound : h < depth) : raw ⟨h,q⟩ = .C := by
    have inside : h < c.H := by omega
    simpa [raw,Grid.raw,inside] using run ⟨h,inside⟩ bound
  let base : Site c.n := ⟨0,q⟩
  let exterior : Site c.n := ⟨0,trigger⟩
  have exteriorCrystal : raw exterior = .C := by simpa [exterior,raw,Grid.raw,c.heightPositive] using atTrigger
  have seed : base ∈ (sites c.n c.H).filter (fun p => raw p == .C) := by
    refine List.mem_filter.mpr ⟨?_,by simpa [base] using runRaw 0 positive⟩
    exact List.mem_flatMap.mpr ⟨0,List.mem_range.mpr c.heightPositive,List.mem_map.mpr ⟨q,List.mem_finRange _,rfl⟩⟩
  obtain ⟨g,hg,hasBase⟩ := components_cover _ _ seed
  have edge : fused raw exterior base = true := by
    simp [fused,connected,base,exterior,exteriorCrystal,runRaw 0 positive,adjacent]
  have hasExterior := fusionGroups_closed_at_edge raw c.H hg hasBase c.heightPositive edge
  have inRun (h : Nat) (bound : h < depth) : (⟨h,q⟩ : Site c.n) ∈ g := by
    induction h with
    | zero => exact hasBase
    | succ h ih =>
      have parent := ih (by omega)
      have bond : fused raw ⟨h+1,q⟩ ⟨h,q⟩ = true := by
        simp [fused,connected,runRaw (h+1) bound,runRaw h (by omega)]
      exact fusionGroups_closed_at_edge raw c.H hg parent (by change h+1 < c.H; omega) bond
  have result := strip_cut_of_crystal_barrier x depth barrier outside (by
    intro ⟨h,p⟩ crystal fit kept
    have inside : h < c.H := by change h < depth at fit; omega
    have focal := below ⟨h,inside⟩ p fit kept (by simpa [Grid.raw,inside] using crystal)
    subst p
    exact ⟨g,hg,inRun h fit,exterior,hasExterior,remove⟩)
  have eq : stripFrontErased x depth = y := by
    funext z p
    rw [target]
    cases kept : Side.front.keeps p
    · simp [stripFrontErased,kept]
    · by_cases low : z.val < depth
      · by_cases focal : p = q
        · subst p; simp [stripFrontErased,kept,low,run z low]
        · have no : x z p ≠ .C := fun crystal => focal (below z p low kept crystal)
          simp [stripFrontErased,kept,low,no,focal]
      · simp [stripFrontErased,kept,low]
  rw [eq,stable] at result
  have cutLive : NonemptyGrid spatial (cut spatial x .front) := result.symm ▸ live
  have cutMade : SpatialMake (cut spatial x .front) := .unary (.cut .front) made cutLive
  exact result ▸ cutMade

private theorem strip_make_release_col_aligned (k depth : Nat) (positive : 0 < depth) (fit : depth < 4)
    (focus pillar trigger : Fin (stripConfig k).n)
    (distinct : focus ≠ pillar) (adjacent : ringAdjacent focus pillar = true)
    (triggerAdjacent : ringAdjacent trigger focus = true)
    (keepFocus : Side.front.keeps focus = true) (keepPillar : Side.front.keeps pillar = true)
    (dropTrigger : Side.front.keeps trigger = false)
    (col : Fin 4 → Role) (good : admissible ((List.finRange 4).map col) = true)
    (gap : ∀ z, z.val < depth → col z = .empty) (stop : col ⟨depth,fit⟩ = .N)
    (filled : admissible ((List.finRange 4).map (fun z => if z.val < depth then .C else col z)) = true)
    (supported : ∀ z : Fin 4, depth < z.val → col z ≠ .empty →
      col ⟨z.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ ≠ .empty) :
    SpatialMake (stripPillarColumn k focus pillar col) := by
  let c := stripConfig k
  let fill (z : Fin 4) := if z.val < depth then .C else col z
  let triggerCol := stripColumn4 .C .empty .empty .empty
  let a := stripPillarColumn k focus pillar fill
  let b := stripSingle trigger triggerCol
  let x : Skeleton c := fun z p => if Side.front.keeps p then a z p else b z p
  let y := stripPillarColumn k focus pillar col
  have fillSolid (z : Fin 4) (raised : 0 < z.val) (live : fill z ≠ .empty) :
      fill ⟨z.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ ≠ .empty := by
    by_cases early : z.val-1 < depth
    · simp [fill,early]
    · have later : depth < z.val := by omega
      simpa [fill,early] using supported z later (by simpa [fill,show ¬ z.val < depth by omega] using live)
  have madeA := strip_make_col_with_pillar_of_solid k focus pillar distinct fill filled
    ⟨0,by simp [fill,show (0:Nat) < depth from positive]⟩ fillSolid
  have stableA := grounded_stable _ (stripPillarColumn_grounded k focus pillar distinct adjacent fill filled)
  have madeB : SpatialMake b := strip_make_tight_single k trigger triggerCol 0 (by decide) (by decide)
  have stableB : Stable b := grounded_stable _ (solid_columns_grounded (x := b) (by
    intro z p raised live
    by_cases hit : p = trigger
    · rcases strip_rows z with rfl | rfl | rfl | rfl
      · contradiction
      all_goals simp [b,stripSingle,hit,triggerCol,stripColumn4] at live
    · simp [b,stripSingle,hit] at live))
  have made : SpatialMake x := by
    have joined := strip_make_merge_at a b 0 madeA madeB stableA stableB (by
      intro z q outside
      rw [strip_front_window] at outside
      have ne : q ≠ focus := fun eq => by subst q; simp [keepFocus] at outside
      have ne' : q ≠ pillar := fun eq => by subst q; simp [keepPillar] at outside
      simp [a,stripPillarColumn,ne,ne']) (by
      intro z q inside
      rw [strip_front_window] at inside
      have ne : q ≠ trigger := fun eq => by subst q; simp [dropTrigger] at inside
      simp [b,stripSingle,ne])
    simpa only [strip_front_window] using joined
  have stableY : Stable y := grounded_stable _ (stripPillarColumn_grounded k focus pillar distinct adjacent col good)
  have liveY : NonemptyGrid spatial y := ⟨0,pillar,by simp [spatial,y,stripPillarColumn,Ne.symm distinct]⟩
  apply strip_front_release_prefix x y depth focus trigger positive (by change depth ≤ 4; omega) made stableY liveY
    dropTrigger triggerAdjacent
  · simp [x,b,stripSingle,dropTrigger,triggerCol,stripColumn4]
  · intro z early; simp [x,a,stripPillarColumn,keepFocus,fill,early]
  · intro p
    have inside : depth < c.H := fit
    simp only [Grid.raw,inside,dite_true]
    change x (⟨depth,fit⟩ : Fin 4) p ≠ .C
    cases kept : Side.front.keeps p
    · have focusCell : x (⟨depth,fit⟩ : Fin 4) p = b ⟨depth,fit⟩ p := ite_eq_right (by simp [kept])
      rw [focusCell]
      have upper : triggerCol ⟨depth,fit⟩ = .empty := by
        rcases strip_rows ⟨depth,fit⟩ with h | h | h | h
        · have at0 : depth = 0 := congrArg Fin.val h
          omega
        · change triggerCol ⟨depth,fit⟩ = _; rw [h]; rfl
        · change triggerCol ⟨depth,fit⟩ = _; rw [h]; rfl
        · change triggerCol ⟨depth,fit⟩ = _; rw [h]; rfl
      simp [b,stripSingle,upper]
    · have focusCell : x (⟨depth,fit⟩ : Fin 4) p = a ⟨depth,fit⟩ p := ite_eq_left kept
      rw [focusCell]
      by_cases center : p = focus <;> by_cases atPillar : p = pillar <;>
        simp [a,stripPillarColumn,center,atPillar,Ne.symm distinct,fill,stop]
  · intro z p _ kept crystal
    have mid : x z p = a z p := ite_eq_left kept
    rw [mid] at crystal
    by_cases center : p = focus
    · exact center
    · by_cases atPillar : p = pillar <;> simp [a,stripPillarColumn,center,atPillar,Ne.symm distinct] at crystal
  · intro ⟨z,p⟩ crystal outside
    by_cases inside : z < c.H
    · have hit : x ⟨z,inside⟩ p = .C := by simpa [Grid.raw,inside] using crystal
      have mid : x ⟨z,inside⟩ p = b ⟨z,inside⟩ p := ite_eq_right (by simpa using outside)
      rw [mid] at hit
      by_cases last : p = trigger
      · have inside4 : z < 4 := inside
        rcases strip_rows ⟨z,inside4⟩ with h | h | h | h
        · have at0 : z = 0 := congrArg Fin.val h
          change z < depth; omega
        all_goals
          have role : triggerCol ⟨z,inside4⟩ = .empty := by rw [h]; rfl
          simp [b,stripSingle,last,role] at hit
      · simp [b,stripSingle,last] at hit
    · simp [Grid.raw,inside] at crystal
  · intro z p
    by_cases center : p = focus
    · subst p
      by_cases early : z.val < depth <;> simp [y,stripPillarColumn,x,a,keepFocus,fill,early,gap]
    · by_cases atPillar : p = pillar
      · subst p; simp [y,stripPillarColumn,x,a,keepPillar,Ne.symm distinct]
      · cases tag : Side.front.keeps p <;> simp [y,stripPillarColumn,x,a,tag,center,atPillar]

private theorem strip_turn_pillar {k : Nat} {focus pillar : Fin (stripConfig k).n}
    {col : Fin 4 → Role} (made : SpatialMake (stripPillarColumn k focus pillar col)) (t : Nat) :
    SpatialMake (stripPillarColumn k (turnCol focus t) (turnCol pillar t) col) := by
  let x := stripPillarColumn k focus pillar col
  have rotatedLive : NonemptyGrid spatial (rotate x t) := by
    obtain ⟨z,q,live⟩ := made_nonempty made
    refine ⟨z,turnCol q t,?_⟩
    change x z (unturnCol (turnCol q t) t) ≠ .empty
    rwa [unturn_turn]
  have rotated : SpatialMake (rotate x t) := .unary (.rotate t) made rotatedLive
  have eq : rotate x t = stripPillarColumn k (turnCol focus t) (turnCol pillar t) col := by
    funext z q
    have atCol (r : Fin (stripConfig k).n) : unturnCol q t = r ↔ q = turnCol r t :=
      ⟨fun h => (turn_unturn q t).symm.trans (congrArg (fun s => turnCol s t) h),
        fun h => h ▸ unturn_turn r t⟩
    change (if unturnCol q t = focus then col z else if unturnCol q t = pillar then .N else .empty) = _
    simp [atCol,stripPillarColumn]
  exact eq ▸ rotated

private theorem strip_turn_move {c : Config} (a b : Fin c.n) :
    turnCol a (b.val+c.n-a.val) = b := by
  apply Fin.ext
  change (a.val+(b.val+c.n-a.val)%c.n)%c.n = b.val
  rw [Nat.add_mod_mod]
  have sum : a.val + (b.val + c.n - a.val) = b.val+c.n := by have := a.isLt; omega
  rw [sum,Nat.add_mod_right,Nat.mod_eq_of_lt b.isLt]

private theorem strip_turn_right_comm {c : Config} (q : Fin c.n) (t : Nat) :
    turnCol (turnCol q 1) t = turnCol (turnCol q t) 1 := by
  rw [← turnCol_add,← turnCol_add,Nat.add_comm]

private theorem strip_turn_left_comm {c : Config} (q : Fin c.n) (t : Nat) :
    turnCol (unturnCol q 1) t = unturnCol (turnCol q t) 1 := by
  apply turnCol_injective 1
  rw [turn_unturn,← strip_turn_right_comm,turn_unturn]

private theorem strip_front_iff (k : Nat) (q : Fin (stripConfig k).n) :
    Side.front.keeps q = true ↔ q.val < k+2 := by
  have width : (stripConfig k).n / 2 = k+2 := by change 2*(k+2)/2 = k+2; omega
  simp [Side.keeps,width]

private theorem strip_adjacent_of_successor {n : Nat} (a b : Fin n)
    (next : (a.val+1)%n = b.val) : ringAdjacent a b = true ∧ ringAdjacent b a = true := by
  simp [ringAdjacent,next]

/-- Replace a legal initial run of crystals by empty cells. The ordinary cell
    immediately above the run separates it from retained crystals. The pillar may be on either side. -/
theorem strip_make_col_with_pillar_of_bottom_gap (k depth : Nat) (positive : 0 < depth) (fit : depth < 4)
    (focus : Fin (stripConfig k).n) (right : Bool) (col : Fin 4 → Role)
    (good : admissible ((List.finRange 4).map col) = true)
    (gap : ∀ z, z.val < depth → col z = .empty) (stop : col ⟨depth,fit⟩ = .N)
    (filled : admissible ((List.finRange 4).map (fun z => if z.val < depth then .C else col z)) = true)
    (supported : ∀ z : Fin 4, depth < z.val → col z ≠ .empty →
      col ⟨z.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ ≠ .empty) :
    SpatialMake (stripPillarColumn k focus (if right then turnCol focus 1 else unturnCol focus 1) col) := by
  let c := stripConfig k
  have width : c.n = 2*(k+2) := rfl
  cases right
  · let a : Fin c.n := ⟨k+1,by change k+1 < 2*(k+2); omega⟩
    let b : Fin c.n := ⟨k,by change k < 2*(k+2); omega⟩
    let trigger : Fin c.n := ⟨k+2,by change k+2 < 2*(k+2); omega⟩
    have step : (b.val+1)%c.n = a.val := by
      change (k+1)%(2*(k+2)) = k+1
      exact Nat.mod_eq_of_lt (by omega)
    have triggerStep : (a.val+1)%c.n = trigger.val := by
      change (k+1+1)%(2*(k+2)) = k+2
      exact Nat.mod_eq_of_lt (by omega)
    have distinct : a ≠ b := by
      intro eq; have h := congrArg Fin.val eq; change k+1=k at h; omega
    have made := strip_make_release_col_aligned k depth positive fit a b trigger distinct
      (strip_adjacent_of_successor b a step).2 (strip_adjacent_of_successor a trigger triggerStep).2
      ((strip_front_iff k a).mpr (by change k+1 < k+2; omega))
      ((strip_front_iff k b).mpr (by change k < k+2; omega))
      (Bool.eq_false_iff.mpr (fun h => (Nat.lt_irrefl _) ((strip_front_iff k trigger).mp h)))
      col good gap stop filled supported
    let turns := focus.val+c.n-a.val
    have shift : turnCol a turns = focus := strip_turn_move a focus
    have delta : b = unturnCol a 1 := by
      have go : turnCol b 1 = a := Fin.ext (by
        change (b.val+1%c.n)%c.n = a.val
        rw [Nat.mod_eq_of_lt (show 1 < c.n by omega)]
        exact step)
      rw [← go,unturn_turn]
    have side : turnCol b turns = unturnCol focus 1 := by rw [delta,strip_turn_left_comm,shift]
    simpa only [shift,side,Bool.false_eq_true,ite_false,ite_true] using strip_turn_pillar made turns
  · let a : Fin c.n := 0
    let b : Fin c.n := 1
    let trigger : Fin c.n := ⟨2*(k+2)-1,by change 2*(k+2)-1 < 2*(k+2); omega⟩
    have step : (a.val+1)%c.n = b.val := by
      change (1:Nat)%(2*(k+2)) = 1
      exact Nat.mod_eq_of_lt (by omega)
    have triggerStep : (trigger.val+1)%c.n = a.val := by
      change (2*(k+2)-1+1)%(2*(k+2)) = 0
      rw [show 2*(k+2)-1+1 = 2*(k+2) by omega,Nat.mod_self]
    have distinct : a ≠ b := by
      intro eq; have h := congrArg Fin.val eq; change (0:Nat)=1 at h; omega
    have made := strip_make_release_col_aligned k depth positive fit a b trigger distinct
      (strip_adjacent_of_successor a b step).1 (strip_adjacent_of_successor trigger a triggerStep).1
      ((strip_front_iff k a).mpr (by change 0 < k+2; omega))
      ((strip_front_iff k b).mpr (by change 1 < k+2; omega))
      (Bool.eq_false_iff.mpr (fun h => by
        have v := (strip_front_iff k trigger).mp h
        change 2*(k+2)-1 < k+2 at v
        omega)) col good gap stop filled supported
    let turns := focus.val+c.n-a.val
    have shift : turnCol a turns = focus := strip_turn_move a focus
    have delta : b = turnCol a 1 := Fin.ext (by
      change b.val=(a.val+1%c.n)%c.n
      rw [Nat.mod_eq_of_lt (show 1 < c.n by omega)]
      exact step.symm)
    have side : turnCol b turns = turnCol focus 1 := by rw [delta,strip_turn_right_comm,shift]
    simpa only [shift,side,Bool.false_eq_true,ite_false,ite_true] using strip_turn_pillar made turns

/-- The bottom-gap donors used by the strip constructions admit a pillar on either side. -/
theorem strip_make_col_bottom_gap_donor (k : Nat) (focus : Fin (stripConfig k).n) (right : Bool)
    (col : Fin 4 → Role)
    (profile : col = stripColumn4 .empty .N .N .C ∨ col = stripColumn4 .empty .N .C .C ∨
      col = stripColumn4 .empty .N .C .N ∨ col = stripColumn4 .empty .N .C .empty ∨
      col = stripColumn4 .empty .empty .N .C) :
    SpatialMake (stripPillarColumn k focus (if right then turnCol focus 1 else unturnCol focus 1) col) := by
  rcases profile with rfl | rfl | rfl | rfl | rfl
  · exact strip_make_col_with_pillar_of_bottom_gap k 1 (by decide) (by decide) focus right _
      (by decide) (by decide) rfl (by decide) (by decide)
  · exact strip_make_col_with_pillar_of_bottom_gap k 1 (by decide) (by decide) focus right _
      (by decide) (by decide) rfl (by decide) (by decide)
  · exact strip_make_col_with_pillar_of_bottom_gap k 1 (by decide) (by decide) focus right _
      (by decide) (by decide) rfl (by decide) (by decide)
  · exact strip_make_col_with_pillar_of_bottom_gap k 1 (by decide) (by decide) focus right _
      (by decide) (by decide) rfl (by decide) (by decide)
  · exact strip_make_col_with_pillar_of_bottom_gap k 2 (by decide) (by decide) focus right _
      (by decide) (by decide) rfl (by decide) (by decide)

private theorem strip_band_fixed_iff {n H : Nat} {raw : Raw n Role} (moving : Site n → Bool)
    (support : SupportClosed raw H ((occupied raw H).filter fun p => !moving p))
    (source : ∀ p ∈ occupied raw H, moving p = true → 0 < p.z ∧ raw {p with z := p.z-1} = .empty)
    (closed : ∀ p q, moving p = true → connected raw p q = true → moving q = true)
    {p : Site n} (live : p ∈ occupied raw H) :
    p ∈ (stationaryGroups (adhesionGroups raw H)).flatten ↔ moving p = false := by
  constructor
  · intro fixed
    apply Bool.eq_false_iff.mpr
    intro movingP
    obtain ⟨g,stationary,inside⟩ := List.mem_flatten.mp fixed
    have group := stationaryGroups_subset _ stationary
    have allMoving (q : Site n) (member : q ∈ g) : moving q = true := by
      have path := adhesionGroups_connectedIn raw H group member inside
      clear member inside
      induction path with
      | seed _ ends => rw [of_decide_eq_true ends]; exact movingP
      | step _ edge _ ih => exact closed _ _ ih (connected_symmetric raw _ _ ▸ edge)
    rcases stationaryGroups_supported _ stationary with ground | ⟨f,other,_,supports⟩
    · obtain ⟨u,hu,zero⟩ := List.any_eq_true.mp ground
      have positive := (source u (adhesionGroups_occupied raw H group hu) (allMoving u hu)).1
      exact (Nat.ne_of_gt positive) (beq_iff_eq.mp zero)
    · obtain ⟨u,hu,rest⟩ := List.any_eq_true.mp supports
      obtain ⟨v,hv,edge⟩ := List.any_eq_true.mp rest
      obtain ⟨same,lower⟩ := Bool.and_eq_true_iff.mp edge
      have under : v = {u with z := u.z-1} := by
        have col : u.q = v.q := beq_iff_eq.mp same
        have level : u.z = v.z+1 := beq_iff_eq.mp lower
        cases v with
        | mk z q => rw [Site.mk.injEq]; exact ⟨by change z = u.z-1; change u.z = z+1 at level; omega,col.symm⟩
      have role := (source u (adhesionGroups_occupied raw H group hu) (allMoving u hu)).2
      exact ((occupied_iff _ _ _).mp (adhesionGroups_occupied raw H (stationaryGroups_subset _ other) hv)).2
        (under.symm ▸ role)
  · intro stays
    obtain ⟨g,hg,inside⟩ := adhesionGroups_cover raw H live
    have inKeep : p ∈ (occupied raw H).filter (fun p => !moving p) :=
      List.mem_filter.mpr ⟨live,by simp [stays]⟩
    have path := support_subset_stationary_reaches _ _ _ support g hg ⟨p,inKeep,inside⟩
    exact List.mem_flatten.mpr ⟨g,reaches_domain path,inside⟩

/-- Occupied moving cells on the released row. -/
def stripBandSites {n : Nat} (raw : Raw n Role) (height row : Nat) (moving : Site n → Bool) : Group n :=
  (occupied raw height).filter (fun p => moving p && p.z == row)

/-- A released ordinary band lands as a unit at the height of its tallest stationary lower blocker.
    A path along the band transfers the anchor to every member, including nonadjacent columns. -/
theorem strip_released_band_lands {n height row landing : Nat} (raw : Raw n Role) (moving : Site n → Bool)
    (support : SupportClosed raw height ((occupied raw height).filter fun p => !moving p))
    (source : ∀ p ∈ occupied raw height, moving p = true →
      raw p = .N ∧ p.z = row ∧ 0 < row ∧ raw {p with z := p.z-1} = .empty)
    (closed : ∀ p q, moving p = true → connected raw p q = true → moving q = true)
    (clear : ∀ a ∈ occupied raw height, moving a = true → ∀ b ∈ occupied raw height,
      b.q = a.q → b.z < a.z → b.z < landing)
    {anchor floor : Site n} (anchorLive : anchor ∈ occupied raw height) (anchorMoving : moving anchor = true)
    (floorLive : floor ∈ occupied raw height) (same : floor.q = anchor.q) (below : floor.z < row)
    (heightEq : floor.z+1 = landing)
    (path : ∀ p ∈ occupied raw height, moving p = true →
      ConnectedIn (stripBandSites raw height row moving) (connected raw) p anchor)
    {p : Site n} (live : p ∈ occupied raw height) :
    (⟨if moving p then landing else p.z,p.q⟩,p) ∈ settlement raw height [] := by
  let fixed := (stationaryGroups (adhesionGroups raw height)).flatten
  have fixedIff {p : Site n} (live : p ∈ occupied raw height) : p ∈ fixed ↔ moving p = false :=
    strip_band_fixed_iff moving support (fun s hs mov =>
      let data := source s hs mov
      ⟨data.2.1.symm ▸ data.2.2.1,data.2.2.2⟩) closed live
  have fixedPair {p : Site n} (fixedP : p ∈ fixed) : (p,p) ∈ settlement raw height [] := by
    obtain ⟨g,group,mem⟩ := List.mem_flatten.mp fixedP
    exact settlement_keeps_fixed raw height [] group mem
  have fixedLive {p : Site n} (inFixed : p ∈ fixed) : p ∈ occupied raw height :=
    settlement_preserves_occupied_source raw height (fixedPair inFixed)
  have notMovingBelow {s : Site n} (liveS : s ∈ occupied raw height) (lt : s.z < row) : s ∈ fixed := by
    apply (fixedIff liveS).mpr
    apply Bool.eq_false_iff.mpr
    intro mover
    exact (Nat.ne_of_lt lt) (source s liveS mover).2.1
  cases tag : moving p
  · have keep := fixedPair ((fixedIff live).mpr tag)
    cases p; simpa [tag] using keep
  · have anchorData := source anchor anchorLive anchorMoving
    obtain ⟨d,placed⟩ := settlement_noncrystal_origin raw height [] anchorLive (by simp [anchorData.1]) (by simp)
    have high := settlement_ordered raw height [] _ (fixedPair (notMovingBelow floorLive below)) _ placed same
      (by rw [anchorData.2.1]; exact below)
    change floor.z < d.z at high
    have positive : 0 < d.z := by omega
    have split := placed
    change (d,anchor) ∈ fixed.map (fun p => (p,p)) ++ _ at split
    rcases List.mem_append.mp split with still | moves
    · obtain ⟨u,hu,eq⟩ := List.mem_map.mp still
      have h : u = anchor := congrArg Prod.snd eq
      have flag := (fixedIff anchorLive).mp (h ▸ hu)
      simp [anchorMoving] at flag
    rcases lands_support fixed _ [] moves positive with impossible | ⟨g,hg,member,puts,u,hu,b,align,level,blocker⟩
    · simp at impossible
    have dBound := settlement_nonascending raw height [] placed
    obtain ⟨z,_,sameRow⟩ := movingLayers_member raw height fixed hg
    have zEq : z = row := (sameRow anchor member).1.symm.trans anchorData.2.1
    have uRow : u.z = row := (sameRow u hu).1.trans zEq
    have ⟨uLive,uTest⟩ := List.mem_filter.mp (sameRow u hu).2
    have uNotFixed : u ∉ fixed := by simpa using (Bool.and_eq_true_iff.mp uTest).1
    have uMoving : moving u = true := by
      cases flag : moving u
      · exact (uNotFixed ((fixedIff uLive).mpr flag)).elim
      · rfl
    have upper : d.z ≤ landing := by
      rcases blocker with bFixed | ⟨s,old⟩
      · have lt : b.z < u.z := by rw [uRow]; omega
        have room := clear u uLive uMoving b (fixedLive bFixed) align.symm lt
        omega
      · have earlier : (b,s) ∈ settlement raw height [] := List.mem_append_right _ old
        have atU : (⟨d.z,u.q⟩,u) ∈ settlement raw height [] := List.mem_append_right _ (puts u hu)
        have before := settlement_reflects_column_order raw height [] earlier atU align.symm (by dsimp; omega)
        have sLive := settlement_preserves_occupied_source raw height earlier
        have sFixed := notMovingBelow sLive (uRow ▸ before)
        have eq := settlement_unique_destination raw height [] earlier (fixedPair sFixed)
        rw [eq] at level align
        have room := clear u uLive uMoving s sLive align.symm before
        omega
    have exactRow : d.z = landing := by omega
    obtain ⟨layer,_,group⟩ := List.mem_flatMap.mp hg
    let domain := ((occupied raw height).filter (fun p => !fixed.contains p && raw p != .C)).filter (·.z == layer)
    have layerEq : layer = row := by
      have mem := components_subset domain (connected raw) group member
      exact (beq_iff_eq.mp (List.mem_filter.mp mem).2).symm.trans anchorData.2.1
    have inDomain : ∀ p ∈ stripBandSites raw height row moving, p ∈ domain := by
      intro q hq
      obtain ⟨occ,test⟩ := List.mem_filter.mp hq
      obtain ⟨qMoving,_⟩ := Bool.and_eq_true_iff.mp test
      have data := source q occ qMoving
      have atLayer : q.z = layer := data.2.1.trans layerEq.symm
      have notFixed : q ∉ fixed := by
        intro fixedQ
        have flag := (fixedIff occ).mp fixedQ
        simp [qMoving] at flag
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨occ,by simp [notFixed,data.1]⟩,by simp [atLayer]⟩
    obtain ⟨seed,_,eq⟩ := components_seed domain (connected raw) group
    have connectedAnchor : ConnectedIn domain (connected raw) anchor seed := by
      apply (reach_iff _ _ _ _).mp
      rw [eq] at member
      exact member
    have pathP : ConnectedIn domain (connected raw) p anchor := by
      have route := path p live tag
      clear live tag
      induction route with
      | seed inside ends => exact .seed (inDomain _ inside) ends
      | step inside edge _ ih => exact .step (inDomain _ inside) edge ih
    have pIn : p ∈ g := by
      rw [eq]
      exact (reach_iff _ _ _ _).mpr (connectedIn_trans pathP connectedAnchor)
    have result : (⟨d.z,p.q⟩,p) ∈ settlement raw height [] := List.mem_append_right _ (puts p pIn)
    simpa [tag,exactRow] using result

private theorem strip_support_of_grounded_mask {c : Config} (x kept : Skeleton c)
    (moving : Site c.n → Bool) (grounded : G kept)
    (mask : ∀ p, Grid.raw .empty kept p = if moving p then .empty else Grid.raw .empty x p)
    (pinBase : ∀ p ∈ occupied (Grid.raw .empty kept) c.H, Grid.raw .empty kept p = .P → 0 < p.z →
      {p with z := p.z-1} ∈ occupied (Grid.raw .empty kept) c.H) :
    SupportClosed (Grid.raw .empty x) c.H ((occupied (Grid.raw .empty x) c.H).filter fun p => !moving p) := by
  let raw := Grid.raw .empty x
  let stay := Grid.raw .empty kept
  let U := (occupied raw c.H).filter fun p => !moving p
  have member (p : Site c.n) : p ∈ U ↔ p ∈ occupied stay c.H := by
    simp only [U,List.mem_filter,occupied_iff,Bool.not_eq_true']
    cases h : moving p <;> simp [stay,raw,mask p,h]
  have reads (p : Site c.n) (inU : p ∈ U) : stay p = raw p := by
    have no : moving p = false := by simpa using (List.mem_filter.mp inU).2
    simp [stay,raw,mask,no]
  refine ⟨fun p hp => (List.mem_filter.mp hp).1,?_,?_⟩
  · intro p hp
    have path := grounded_walk_in kept grounded stay c.H (fun t live => ⟨live,rfl⟩) ((member p).mp hp)
    clear hp
    induction path with
    | seed inside seed =>
      exact .seed ((member _).mpr inside) (by simp [supportSeed,beq_iff_eq.mp seed])
    | step inside edge path ih =>
      have u := (member _).mpr inside
      have v := (member _).mpr (reaches_domain path)
      exact .step u (by simpa [supportWalk,connected,reads _ u,reads _ v] using edge) ih
  · intro p hp pin raised
    exact (member _).mpr (pinBase p ((member _).mp hp) ((reads _ hp).trans pin) raised)

private def stripThreeColumns (k : Nat) (a b d : Fin (stripConfig k).n)
    (colA colB colD : Fin 4 → Role) : Skeleton (stripConfig k) := fun z q =>
  if q = a then colA z else if q = b then colB z else if q = d then colD z else .empty

private def stripDropPairInput (k : Nat) (a b d : Fin (stripConfig k).n) : Skeleton (stripConfig k) :=
  stripThreeColumns k a b d (stripColumn4 .N .N .P .N) (stripColumn4 .empty .empty .N .C)
    (stripColumn4 .N .empty .N .N)

private def stripDropPairOutput (k : Nat) (a b d : Fin (stripConfig k).n) : Skeleton (stripConfig k) :=
  stripThreeColumns k a b d (stripColumn4 .N .N .P .N) (stripColumn4 .empty .N .empty .C)
    (stripColumn4 .N .N .empty .N)

private theorem strip_spatialF_of_origins {c : Config} (x y : Skeleton c)
    (forward : ∀ p ∈ occupied (Grid.raw .empty x) c.H, ∃ d,
      (d,p) ∈ settlement (Grid.raw .empty x) c.H [] ∧ Grid.raw .empty y d = Grid.raw .empty x p)
    (back : ∀ d ∈ occupied (Grid.raw .empty y) c.H, ∃ p,
      (d,p) ∈ settlement (Grid.raw .empty x) c.H [] ∧ Grid.raw .empty y d = Grid.raw .empty x p) :
    spatialF x = y := by
  funext z q
  let d : Site c.n := ⟨z.val,q⟩
  let a := Grid.raw .empty (spatialF x)
  let b := Grid.raw .empty y
  suffices eq : a d = b d by simpa [a,b,d,Grid.raw,z.isLt] using eq
  by_cases live : a d = .empty
  · rw [live]
    apply Eq.symm
    apply Classical.byContradiction
    intro material
    obtain ⟨p,source,role⟩ := back d ((occupied_iff _ _ _).mpr ⟨z.isLt,material⟩)
    exact material (role.trans ((spatialF_read_origin x source).2.symm.trans live))
  · obtain ⟨p,source⟩ := spatialF_has_origin x ((occupied_iff _ _ _).mpr ⟨z.isLt,live⟩)
    obtain ⟨other,lands,role⟩ := forward p (settlement_preserves_occupied_source _ _ source)
    rw [settlement_unique_destination _ _ _ lands source] at role
    exact (spatialF_read_origin x source).2.trans role.symm

private theorem strip_drop_pair_settlement (k : Nat) (a b d : Fin (stripConfig k).n)
    (near : a.val+1 = b.val) (far : b.val+1 = d.val) :
    spatialF (stripDropPairInput k a b d) = stripDropPairOutput k a b d := by
  let c := stripConfig k
  let x := stripDropPairInput k a b d
  let y := stripDropPairOutput k a b d
  let kept := stripThreeColumns k a b d (stripColumn4 .N .N .P .N) (stripColumn4 .empty .empty .empty .C)
    (stripColumn4 .N .empty .empty .N)
  let raw := Grid.raw .empty x
  let moving (p : Site c.n) := (p.z == 2) && (p.q == b || p.q == d)
  have ba : b ≠ a := fun h => by have := congrArg Fin.val h; omega
  have da : d ≠ a := fun h => by have := congrArg Fin.val h; omega
  have db : d ≠ b := fun h => by have := congrArg Fin.val h; omega
  have columns (q : Fin c.n) (left : a.val ≤ q.val) (right : q.val ≤ d.val) : q = a ∨ q = b ∨ q = d := by
    by_cases atA : q.val = a.val
    · exact Or.inl (Fin.ext atA)
    · by_cases atB : q.val = b.val
      · exact Or.inr (Or.inl (Fin.ext atB))
      · exact Or.inr (Or.inr (Fin.ext (by omega)))
  have mask : ∀ p, Grid.raw .empty kept p = if moving p then .empty else raw p := by
    intro ⟨r,q⟩
    by_cases inside : r < 4
    · have h : r < c.H := inside
      rcases strip_rows ⟨r,inside⟩ with eq | eq | eq | eq
      all_goals
        have atRow := congrArg Fin.val eq
        change r = _ at atRow
        subst r
        by_cases A : q = a <;> by_cases B : q = b <;> by_cases D : q = d <;>
          simp_all [kept,raw,x,stripDropPairInput,stripThreeColumns,stripColumn4,Grid.raw,moving,stripConfig]
    · simp [raw,Grid.raw,stripConfig,inside]
  have grounded : G kept := by
    apply strip_grounded_of_band kept 3 a d.val (by change 0 < 3; decide)
    · change kept 2 a ≠ .empty
      simp [kept,stripThreeColumns,stripColumn4]
    · intro q lo hi
      rcases columns q lo hi with rfl | rfl | rfl <;> simp [kept,stripThreeColumns,stripColumn4,ba,da,db,stripConfig]
    · intro z q positive live
      rcases strip_rows z with rfl | rfl | rfl | rfl
      · contradiction
      · by_cases A : q = a
        · left; change kept 0 q ≠ .empty; simp [kept,stripThreeColumns,stripColumn4,A]
        · by_cases B : q = b <;> by_cases D : q = d <;> simp [kept,stripThreeColumns,stripColumn4,A,B,D,ba,da,db,stripConfig] at live
      · by_cases A : q = a
        · left; change kept 1 q ≠ .empty; simp [kept,stripThreeColumns,stripColumn4,A]
        · by_cases B : q = b <;> by_cases D : q = d <;> simp [kept,stripThreeColumns,stripColumn4,A,B,D,ba,da,db,stripConfig] at live
      · by_cases A : q = a
        · right; exact ⟨rfl,by rw [A]; exact Nat.le_refl _,by rw [A]; omega⟩
        · by_cases B : q = b
          · right; exact ⟨rfl,by rw [B]; omega,by rw [B]; omega⟩
          · by_cases D : q = d
            · right; exact ⟨rfl,by rw [D]; omega,by rw [D]; exact Nat.le_refl _⟩
            · simp [kept,stripThreeColumns,A,B,D] at live
  have support := strip_support_of_grounded_mask x kept moving grounded mask (by
    intro ⟨r,q⟩ live pin _
    have fit : r < 4 := ((occupied_iff _ _ _).mp live).1
    have bound : r < c.H := fit
    have atPin : r = 2 ∧ q = a := by
      rcases strip_rows ⟨r,fit⟩ with eq | eq | eq | eq
      all_goals
        have atRow := congrArg Fin.val eq
        change r = _ at atRow
        subst r
        by_cases A : q = a <;> by_cases B : q = b <;> by_cases D : q = d <;>
          simp [kept,stripThreeColumns,stripColumn4,Grid.raw,stripConfig,A,B,D,ba,da,db] at pin ⊢
    obtain ⟨rfl,rfl⟩ := atPin
    apply (occupied_iff _ _ _).mpr
    simp [kept,stripThreeColumns,stripColumn4,Grid.raw,stripConfig])
  have moves (p : Site c.n) (flag : moving p = true) : p.z = 2 ∧ (p.q = b ∨ p.q = d) := by
    simpa [moving,Bool.and_eq_true,Bool.or_eq_true] using flag
  have source (p : Site c.n) (_ : p ∈ occupied raw 4) (flag : moving p = true) :
      raw p = .N ∧ p.z = 2 ∧ 0 < 2 ∧ raw {p with z := p.z-1} = .empty := by
    obtain ⟨r,q⟩ := p
    obtain ⟨row,col⟩ := moves ⟨r,q⟩ flag
    change r = 2 at row
    subst r
    rcases col with B | D
    · have eq : q = b := B
      subst q; simp [raw,x,stripDropPairInput,stripThreeColumns,stripColumn4,ba,Grid.raw]
    · have eq : q = d := D
      subst q; simp [raw,x,stripDropPairInput,stripThreeColumns,stripColumn4,da,db,Grid.raw]
  have closed (p q : Site c.n) (flag : moving p = true) (edge : connected raw p q = true) :
      moving q = true := by
    obtain ⟨row,col⟩ := moves p flag
    have pN : raw p = .N := by
      obtain ⟨r,s⟩ := p
      change r = 2 at row
      subst r
      rcases col with B | D
      · have eq : s = b := B; subst s; simp [raw,x,stripDropPairInput,stripThreeColumns,stripColumn4,ba,Grid.raw]
      · have eq : s = d := D; subst s; simp [raw,x,stripDropPairInput,stripThreeColumns,stripColumn4,da,db,Grid.raw]
    simp [connected,pN,Bool.and_eq_true] at edge
    have qLive := edge.1.1.1
    have qNotPin := edge.1.1.2
    have level := edge.1.2
    have qRow : q.z = 2 := level.symm.trans row
    obtain ⟨r,s⟩ := q
    change r = 2 at qRow
    subst r
    by_cases A : s = a
    · simp [raw,x,stripDropPairInput,stripThreeColumns,stripColumn4,A,Grid.raw] at qNotPin
    · by_cases B : s = b
      · simp [moving,B]
      · by_cases D : s = d
        · simp [moving,D]
        · simp [raw,x,stripDropPairInput,stripThreeColumns,A,B,D,Grid.raw] at qLive
  let anchor : Site c.n := ⟨2,d⟩
  let floor : Site c.n := ⟨0,d⟩
  have anchorLive : anchor ∈ occupied raw 4 := (occupied_iff _ _ _).mpr ⟨by change 2 < 4; decide,by
    simp [anchor,raw,x,stripDropPairInput,stripThreeColumns,stripColumn4,da,db,Grid.raw]⟩
  have floorLive : floor ∈ occupied raw 4 := (occupied_iff _ _ _).mpr ⟨by change 0 < 4; decide,by
    simp [floor,raw,x,stripDropPairInput,stripThreeColumns,stripColumn4,da,db,Grid.raw]⟩
  have placements {p : Site c.n} (live : p ∈ occupied raw 4) :
      (⟨if moving p then 1 else p.z,p.q⟩,p) ∈ settlement raw 4 [] := by
    apply strip_released_band_lands raw moving support source closed ?_ anchorLive (by simp [anchor,moving])
      floorLive rfl (by change 0 < 2; decide) rfl ?_ live
    · intro u hu move ⟨r,s⟩ v same prior
      have ⟨row,col⟩ := moves u move
      have before : r < 2 := by change r < u.z at prior; omega
      have fit : r < c.H := by change r < 4; omega
      have data := ((occupied_iff _ _ _).mp v).2
      change r < 1
      by_cases zero : r = 0
      · omega
      · have one : r = 1 := by omega
        subst r
        change s = u.q at same
        subst s
        rcases col with B | D
        · simp [raw,x,stripDropPairInput,stripThreeColumns,stripColumn4,B,ba,Grid.raw] at data
        · simp [raw,x,stripDropPairInput,stripThreeColumns,stripColumn4,D,da,db,Grid.raw] at data
    · intro p hp pm
      have ⟨row,col⟩ := moves p pm
      have domainP : p ∈ stripBandSites raw 4 2 moving := by
        exact List.mem_filter.mpr ⟨hp,by simp [pm,row]⟩
      have domainAnchor : anchor ∈ stripBandSites raw 4 2 moving := by
        exact List.mem_filter.mpr ⟨anchorLive,by simp [anchor,moving]⟩
      by_cases atAnchor : p = anchor
      · exact .seed domainP (by simp [atAnchor])
      · apply Reaches.step domainP _ (Reaches.seed domainAnchor (by simp))
        have qEq : p.q = b := col.resolve_right (fun eq => atAnchor (by cases p; change Site.mk _ _ = Site.mk _ _; rw [Site.mk.injEq]; exact ⟨row,eq⟩))
        have adjacent : ringAdjacent b d = true := (strip_adjacent_of_successor b d (by
          rw [far,Nat.mod_eq_of_lt d.isLt])).1
        have atP := (source p hp pm).1
        have atD := (source anchor anchorLive (by simp [anchor,moving])).1
        simp [connected,atP,atD,row,qEq,anchor,adjacent]
  let descends (p : Site c.n) := (⟨if moving p then 1 else p.z,p.q⟩ : Site c.n)
  have forward : ∀ p ∈ occupied raw 4, Grid.raw .empty y (descends p) = raw p := by
    intro ⟨r,q⟩ present
    have fit : r < 4 := ((occupied_iff _ _ _).mp present).1
    have material := ((occupied_iff _ _ _).mp present).2
    rcases strip_rows ⟨r,fit⟩ with eq | eq | eq | eq
    all_goals
      have atRow := congrArg Fin.val eq
      change r = _ at atRow
      subst r
      by_cases A : q = a <;> by_cases B : q = b <;> by_cases D : q = d <;>
        simp [descends,y,raw,x,stripDropPairInput,stripDropPairOutput,stripThreeColumns,stripColumn4,Grid.raw,moving,stripConfig,A,B,D,ba,da,db,Ne.symm ba,Ne.symm da] at material ⊢
  apply strip_spatialF_of_origins x y
  · intro p live; exact ⟨descends p,placements live,forward p live⟩
  · intro ⟨r,q⟩ live
    have fit : r < 4 := ((occupied_iff _ _ _).mp live).1
    have material := ((occupied_iff _ _ _).mp live).2
    let origin : Site c.n := ⟨if r = 1 ∧ (q = b ∨ q = d) then 2 else r,q⟩
    have sourceLive : origin ∈ occupied raw 4 := by
      apply (occupied_iff _ _ _).mpr
      rcases strip_rows ⟨r,fit⟩ with eq | eq | eq | eq
      all_goals
        have atRow := congrArg Fin.val eq
        change r = _ at atRow
        subst r
        by_cases A : q = a <;> by_cases B : q = b <;> by_cases D : q = d <;>
          simp [origin,y,raw,x,stripDropPairInput,stripDropPairOutput,stripThreeColumns,stripColumn4,Grid.raw,stripConfig,A,B,D,ba,da,db,Ne.symm ba,Ne.symm da] at material ⊢
    have location : descends origin = ⟨r,q⟩ := by
      rcases strip_rows ⟨r,fit⟩ with eq | eq | eq | eq
      all_goals
        have atRow := congrArg Fin.val eq
        change r = _ at atRow
        subst r
        by_cases A : q = a <;> by_cases B : q = b <;> by_cases D : q = d <;>
          simp [origin,descends,y,stripDropPairOutput,stripThreeColumns,stripColumn4,Grid.raw,moving,stripConfig,A,B,D,ba,da,db,Ne.symm ba,Ne.symm da] at material ⊢
    exact ⟨origin,location ▸ placements sourceLive,location ▸ forward origin sourceLive⟩

private theorem strip_window_nonwrapping (k start : Nat) (bound : start ≤ k+2)
    (q : Fin (stripConfig k).n) :
    stripWindowKeeps (c := stripConfig k) start q = true ↔ start ≤ q.val ∧ q.val < start+(k+2) := by
  let n := (stripConfig k).n
  have width : n = 2*(k+2) := rfl
  have fit : start < n := by omega
  have qFit : q.val < n := q.isLt
  have halfWidth : n/2 = k+2 := by omega
  change decide ((q.val+n-start%n)%n < n/2) = true ↔ _
  rw [decide_eq_true_eq,halfWidth,Nat.mod_eq_of_lt fit]
  by_cases below : q.val < start
  · rw [Nat.mod_eq_of_lt (show q.val+n-start < n by omega)]
    omega
  · rw [show q.val+n-start=q.val-start+n by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (show q.val-start < n by omega)]
    omega

private def stripTwoColumns (k : Nat) (a b : Fin (stripConfig k).n) (left right : Fin 4 → Role) :
    Skeleton (stripConfig k) := fun z q => if q = a then left z else if q = b then right z else .empty

private abbrev StripSolidCol (col : Fin 4 → Role) : Prop :=
  ∀ z : Fin 4, 0 < z.val → col z ≠ .empty →
    col ⟨z.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ ≠ .empty

private theorem strip_solid_single_grounded (k : Nat) (focus : Fin (stripConfig k).n) (col : Fin 4 → Role)
    (solid : StripSolidCol col) : G (stripSingle focus col) := by
  apply solid_columns_grounded
  intro z q above live
  by_cases focal : q = focus
  · simpa [stripSingle,focal] using solid z above (by simpa [stripSingle,focal] using live)
  · simp [stripSingle,focal] at live

private theorem strip_make_solid_pair (k : Nat) (a b : Fin (stripConfig k).n) (left right : Fin 4 → Role)
    (ordered : a.val < b.val) (fit : b.val ≤ k+2)
    (goodA : admissible ((List.finRange 4).map left) = true)
    (goodB : admissible ((List.finRange 4).map right) = true)
    (solidA : StripSolidCol left) (solidB : StripSolidCol right)
    (liveA : left 0 ≠ .empty) (liveB : right 0 ≠ .empty) :
    SpatialMake (stripTwoColumns k a b left right) ∧ Stable (stripTwoColumns k a b left right) := by
  let x := stripTwoColumns k a b left right
  let A := stripSingle a left
  let B := stripSingle b right
  have madeA := strip_make_single_col k a left goodA ⟨0,liveA⟩ solidA
  have madeB := strip_make_single_col k b right goodB ⟨0,liveB⟩ solidB
  have stableA := grounded_stable _ (strip_solid_single_grounded k a left solidA)
  have stableB := grounded_stable _ (strip_solid_single_grounded k b right solidB)
  have window := strip_window_nonwrapping k b.val fit
  have keepsB := (window b).mpr ⟨Nat.le_refl _,by omega⟩
  have outA : stripWindowKeeps (c := stripConfig k) b.val a = false := by
    apply Bool.eq_false_iff.mpr
    intro h; exact (Nat.not_le_of_lt ordered) ((window a).mp h).1
  have joined := strip_make_merge_at B A b.val madeB madeA stableB stableA (by
    intro z q out
    have ne : q ≠ b := by intro e; subst q; simp [keepsB] at out
    simp [B,stripSingle,ne]) (by
    intro z q inside
    have ne : q ≠ a := by intro e; subst q; simp [outA] at inside
    simp [A,stripSingle,ne])
  have eq : (fun z q => if stripWindowKeeps (c := stripConfig k) b.val q then B z q else A z q) = x := by
    funext z q
    have ne : a ≠ b := fun h => (Nat.ne_of_lt ordered) (congrArg Fin.val h)
    by_cases atA : q = a
    · subst q; simp [x,stripTwoColumns,A,stripSingle,outA]
    · by_cases atB : q = b
      · subst q; simp [x,stripTwoColumns,B,stripSingle,keepsB,Ne.symm ne]
      · cases h : stripWindowKeeps (c := stripConfig k) b.val q <;>
          simp [x,stripTwoColumns,A,B,stripSingle,atA,atB]
  have madeX : SpatialMake x := eq ▸ joined
  refine ⟨madeX,grounded_stable _ (solid_columns_grounded (x := x) ?_)⟩
  intro z q above live
  by_cases atA : q = a
  · simpa [x,stripTwoColumns,atA] using solidA z above (by simpa [x,stripTwoColumns,atA] using live)
  · by_cases atB : q = b
    · rw [atB] at live ⊢
      have ba : b ≠ a := fun h => (Nat.ne_of_gt ordered) (congrArg Fin.val h)
      simpa [x,stripTwoColumns,ba] using solidB z above (by simpa [x,stripTwoColumns,ba] using live)
    · simp [x,stripTwoColumns,atA,atB] at live

private def stripDropPairSeed (k : Nat) (a b d trigger : Fin (stripConfig k).n) : Skeleton (stripConfig k) :=
  fun z q => if q = trigger then stripColumn4 .N .C .empty .empty z else
    stripThreeColumns k a b d (stripColumn4 .N .N .P .N) (stripColumn4 .C .C .N .C)
      (stripColumn4 .N .C .N .N) z q

private theorem strip_drop_pair_seed_make (k : Nat) (a b d trigger : Fin (stripConfig k).n)
    (ab : a.val+1 = b.val) (bd : b.val+1 = d.val) (dt : d.val+1 = trigger.val) (atSeam : trigger.val = k+2) :
    SpatialMake (stripDropPairSeed k a b d trigger) := by
  let A := stripTwoColumns k a b (stripColumn4 .N .N .P .N) (stripColumn4 .C .C .N .C)
  let B := stripTwoColumns k d trigger (stripColumn4 .N .C .N .N) (stripColumn4 .N .C .empty .empty)
  have ⟨madeA,stableA⟩ := strip_make_solid_pair k a b (stripColumn4 .N .N .P .N) (stripColumn4 .C .C .N .C)
    (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ⟨madeB,stableB⟩ := strip_make_solid_pair k d trigger (stripColumn4 .N .C .N .N) (stripColumn4 .N .C .empty .empty)
    (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have window := strip_window_nonwrapping k d.val (by omega)
  have keepsD := (window d).mpr ⟨Nat.le_refl _,by omega⟩
  have keepsT := (window trigger).mpr ⟨by omega,by omega⟩
  have outA : stripWindowKeeps (c := stripConfig k) d.val a = false := by
    exact Bool.eq_false_iff.mpr fun h => (show ¬d.val ≤ a.val by omega) ((window a).mp h).1
  have outB : stripWindowKeeps (c := stripConfig k) d.val b = false := by
    exact Bool.eq_false_iff.mpr fun h => (show ¬d.val ≤ b.val by omega) ((window b).mp h).1
  have joined := strip_make_merge_at B A d.val madeB madeA stableB stableA (by
    intro z q out
    have ne : q ≠ d := by intro e; subst q; simp [keepsD] at out
    have ne' : q ≠ trigger := by intro e; subst q; simp [keepsT] at out
    simp [B,stripTwoColumns,ne,ne']) (by
    intro z q inside
    have ne : q ≠ a := by intro e; subst q; simp [outA] at inside
    have ne' : q ≠ b := by intro e; subst q; simp [outB] at inside
    simp [A,stripTwoColumns,ne,ne'])
  have eq : (fun z q => if stripWindowKeeps (c := stripConfig k) d.val q then B z q else A z q) =
      stripDropPairSeed k a b d trigger := by
    funext z q
    have ba : b ≠ a := fun h => by have := congrArg Fin.val h; omega
    have da : d ≠ a := fun h => by have := congrArg Fin.val h; omega
    have db : d ≠ b := fun h => by have := congrArg Fin.val h; omega
    have ta : trigger ≠ a := fun h => by have := congrArg Fin.val h; omega
    have tb : trigger ≠ b := fun h => by have := congrArg Fin.val h; omega
    have td : trigger ≠ d := fun h => by have := congrArg Fin.val h; omega
    by_cases atA : q = a
    · subst q; simp [stripDropPairSeed,stripThreeColumns,A,stripTwoColumns,outA,Ne.symm ta]
    · by_cases atB : q = b
      · subst q; simp [stripDropPairSeed,stripThreeColumns,A,stripTwoColumns,outB,ba,Ne.symm tb]
      · by_cases atD : q = d
        · subst q; simp [stripDropPairSeed,stripThreeColumns,B,stripTwoColumns,keepsD,da,db,Ne.symm td]
        · by_cases atT : q = trigger
          · subst q; simp [stripDropPairSeed,B,stripTwoColumns,keepsT,td]
          · cases h : stripWindowKeeps (c := stripConfig k) d.val q <;>
              simp [stripDropPairSeed,stripThreeColumns,A,B,stripTwoColumns,atA,atB,atD,atT]
  exact eq ▸ joined

private theorem strip_drop_pair_output_make (k : Nat) (a b d t : Fin (stripConfig k).n)
    (ab : a.val+1 = b.val) (bd : b.val+1 = d.val) (dt : d.val+1 = t.val)
    (seam : t.val = k+2) : SpatialMake (stripDropPairOutput k a b d) := by
  let x := stripDropPairSeed k a b d t
  let raw := Grid.raw .empty x
  have keepA := (strip_front_iff k a).mpr (by omega)
  have keepB := (strip_front_iff k b).mpr (by omega)
  have keepD := (strip_front_iff k d).mpr (by omega)
  have dropT : Side.front.keeps t = false := Bool.eq_false_iff.mpr fun h => by
    have := (strip_front_iff k t).mp h; omega
  have ba : b ≠ a := fun h => by have := congrArg Fin.val h; omega
  have da : d ≠ a := fun h => by have := congrArg Fin.val h; omega
  have db : d ≠ b := fun h => by have := congrArg Fin.val h; omega
  have atT : a ≠ t := fun h => by have := congrArg Fin.val h; omega
  have bt : b ≠ t := fun h => by have := congrArg Fin.val h; omega
  have dT : d ≠ t := fun h => by have := congrArg Fin.val h; omega
  have bc0 : raw ⟨0,b⟩ = .C := by simp [raw,x,stripDropPairSeed,stripThreeColumns,stripColumn4,ba,bt,Grid.raw,stripConfig]
  have bc1 : raw ⟨1,b⟩ = .C := by simp [raw,x,stripDropPairSeed,stripThreeColumns,stripColumn4,ba,bt,Grid.raw,stripConfig]
  have dc1 : raw ⟨1,d⟩ = .C := by simp [raw,x,stripDropPairSeed,stripThreeColumns,stripColumn4,da,db,dT,Grid.raw,stripConfig]
  have tc1 : raw ⟨1,t⟩ = .C := by simp [raw,x,stripDropPairSeed,stripColumn4,Grid.raw,stripConfig]
  have seed : (⟨1,b⟩ : Site (stripConfig k).n) ∈ (sites (stripConfig k).n 4).filter (fun p => raw p == .C) := by
    refine List.mem_filter.mpr ⟨?_,by simp [bc1]⟩
    exact List.mem_flatMap.mpr ⟨1,by decide,List.mem_map.mpr ⟨b,List.mem_finRange _,rfl⟩⟩
  obtain ⟨g,hg,hasB1⟩ := components_cover _ (fused raw) seed
  have hasB0 := fusionGroups_closed_at_edge raw 4 hg hasB1 (show 0 < 4 by decide)
    (show fused raw ⟨0,b⟩ ⟨1,b⟩ = true by simp [fused,connected,bc0,bc1])
  have adjBD := (strip_adjacent_of_successor b d (by rw [bd,Nat.mod_eq_of_lt d.isLt])).2
  have adjDT := (strip_adjacent_of_successor d t (by rw [dt,Nat.mod_eq_of_lt t.isLt])).2
  have hasD1 := fusionGroups_closed_at_edge raw 4 hg hasB1 (show 1 < 4 by decide)
    (show fused raw ⟨1,d⟩ ⟨1,b⟩ = true by simp [fused,connected,dc1,bc1,adjBD])
  have hasT1 := fusionGroups_closed_at_edge raw 4 hg hasD1 (show 1 < 4 by decide)
    (show fused raw ⟨1,t⟩ ⟨1,d⟩ = true by simp [fused,connected,tc1,dc1,adjDT])
  have barrier (q : Fin (stripConfig k).n) : raw ⟨2,q⟩ ≠ .C := by
    by_cases T : q = t <;> by_cases A : q = a <;> by_cases B : q = b <;> by_cases D : q = d <;>
      simp [raw,x,stripDropPairSeed,stripThreeColumns,stripColumn4,Grid.raw,stripConfig,T,A,B,D,atT,bt,dT,ba,da,db]
  have outside (p : Site (stripConfig k).n) (crystal : raw p = .C) (lost : Side.front.keeps p.q = false) : p.z < 2 := by
    obtain ⟨r,q⟩ := p
    change r < 2
    have A : q ≠ a := fun h => by subst q; simp [keepA] at lost
    have B : q ≠ b := fun h => by subst q; simp [keepB] at lost
    have D : q ≠ d := fun h => by subst q; simp [keepD] at lost
    by_cases fit : r < 4
    · by_cases T : q = t
      · simp [raw,x,stripDropPairSeed,Grid.raw,stripConfig,fit,T,stripColumn4] at crystal
        split at crystal <;> first | contradiction | omega
      · simp [raw,x,stripDropPairSeed,Grid.raw,stripConfig,fit,T,A,B,D,stripThreeColumns] at crystal
    · simp [raw,Grid.raw,stripConfig,fit] at crystal
  have broken (p : Site (stripConfig k).n) (crystal : raw p = .C) (low : p.z < 2) (kept : Side.front.keeps p.q = true) : p ∈ g := by
    obtain ⟨r,q⟩ := p
    change r < 2 at low
    have T : q ≠ t := fun h => by subst q; simp [dropT] at kept
    have rows : r = 0 ∨ r = 1 := by omega
    rcases rows with rfl | rfl
    · by_cases B : q = b
      · simpa [B] using hasB0
      · by_cases A : q = a <;> by_cases D : q = d <;>
          simp [raw,x,stripDropPairSeed,stripThreeColumns,stripColumn4,Grid.raw,stripConfig,T,B,A,D,atT,da,db,dT] at crystal
    · by_cases B : q = b
      · simpa [B] using hasB1
      · by_cases D : q = d
        · simpa [D] using hasD1
        · by_cases A : q = a <;>
            simp [raw,x,stripDropPairSeed,stripThreeColumns,stripColumn4,Grid.raw,stripConfig,T,B,A,D,atT] at crystal
  have cutEq := strip_cut_of_crystal_barrier x 2 barrier outside fun p crystal low kept =>
    ⟨g,hg,broken p crystal low kept,⟨1,t⟩,hasT1,dropT⟩
  have prepared : stripFrontErased x 2 = stripDropPairInput k a b d := by
    funext z q
    by_cases A : q = a
    · subst q; rcases strip_rows z with rfl | rfl | rfl | rfl <;>
        simp [stripFrontErased,x,stripDropPairSeed,stripDropPairInput,stripThreeColumns,stripColumn4,atT,keepA]
    · by_cases B : q = b
      · subst q; rcases strip_rows z with rfl | rfl | rfl | rfl <;>
          simp [stripFrontErased,x,stripDropPairSeed,stripDropPairInput,stripThreeColumns,stripColumn4,ba,bt,keepB]
      · by_cases D : q = d
        · subst q; rcases strip_rows z with rfl | rfl | rfl | rfl <;>
            simp [stripFrontErased,x,stripDropPairSeed,stripDropPairInput,stripThreeColumns,stripColumn4,da,db,dT,keepD]
        · by_cases T : q = t
          · subst q; simp [stripFrontErased,stripDropPairInput,stripThreeColumns,A,B,D,dropT]
          · simp [stripFrontErased,x,stripDropPairSeed,stripDropPairInput,stripThreeColumns,A,B,D,T]
  rw [prepared,strip_drop_pair_settlement k a b d ab bd] at cutEq
  have live : NonemptyGrid spatial (stripDropPairOutput k a b d) := ⟨0,a,by
    change stripDropPairOutput k a b d 0 a ≠ .empty
    simp [stripDropPairOutput,stripThreeColumns,stripColumn4]⟩
  have cutLive : NonemptyGrid spatial (cut spatial x .front) := cutEq.symm ▸ live
  have cutMade : SpatialMake (cut spatial x .front) :=
    .unary (.cut .front) (strip_drop_pair_seed_make k a b d t ab bd dt seam) cutLive
  exact cutEq ▸ cutMade

private theorem strip_window_at_last (k : Nat) (q : Fin (stripConfig k).n) :
    stripWindowKeeps (c := stripConfig k) (2*(k+2)-1) q = true ↔ q.val+1 < k+2 ∨ q.val+1 = 2*(k+2) := by
  have fit : q.val < 2*(k+2) := q.isLt
  have inc : 2*(k+2)-1 < 2*(k+2) := by omega
  change decide ((q.val+2*(k+2)-(2*(k+2)-1)%(2*(k+2)))%(2*(k+2)) < 2*(k+2)/2) = true ↔ _
  rw [decide_eq_true_eq,Nat.mod_eq_of_lt inc,show 2*(k+2)/2=k+2 by omega,
    show q.val+2*(k+2)-(2*(k+2)-1)=q.val+1 by omega]
  by_cases atEnd : q.val+1 = 2*(k+2)
  · simp [atEnd]
  · rw [Nat.mod_eq_of_lt (show q.val+1 < 2*(k+2) by omega)]
    simp [atEnd]

private theorem strip_scaffold_pair_grounded (k : Nat) (a b : Fin (stripConfig k).n)
    (distinct : b ≠ a) (adjacent : ringAdjacent b a = true) (wall col : Fin 4 → Role)
    (solid : StripSolidCol wall)
    (bridge : ∀ z, col z ≠ .empty → col z ≠ .P ∧ wall z ≠ .empty ∧ wall z ≠ .P) :
    G (stripTwoColumns k a b wall col) := by
  let x := stripTwoColumns k a b wall col
  let raw := Grid.raw .empty x
  have reads (z : Nat) (fit : z < 4) (q : Fin (stripConfig k).n) : raw ⟨z,q⟩ = x ⟨z,fit⟩ q := by
    simp [raw,Grid.raw,fit]
  have own (z : Nat) (fit : z < 4) : raw ⟨z,a⟩ = wall ⟨z,fit⟩ := by
    rw [reads z fit]; simp [x,stripTwoColumns]
  have other (z : Nat) (fit : z < 4) : raw ⟨z,b⟩ = col ⟨z,fit⟩ := by
    rw [reads z fit]; simp [x,stripTwoColumns,distinct]
  have along (z : Nat) (fit : z < 4) (live : wall ⟨z,fit⟩ ≠ .empty) :
      Reaches (occupied raw 4) (supportWalk raw) (fun p => p.z == 0) ⟨z,a⟩ := by
    induction z using Nat.strongRecOn with
    | ind z ih =>
      have here := (occupied_iff raw 4 ⟨z,a⟩).mpr ⟨fit,by rwa [own z fit]⟩
      by_cases floor : z = 0
      · exact .seed here (by simp [floor])
      · have next := solid ⟨z,fit⟩ (by change 0 < z; omega) live
        exact .step here (by simp [supportWalk,lowerStep,show z-1+1=z by omega]) (ih (z-1) (by omega) _ next)
  apply grounded_of_walks
  intro ⟨z,q⟩ present
  obtain ⟨fit,live⟩ := (occupied_iff raw 4 ⟨z,q⟩).mp present
  change z < 4 at fit
  by_cases A : q = a
  · subst q; exact along z fit (by rwa [own z fit] at live)
  · by_cases B : q = b
    · subst q
      obtain ⟨noPin,wallLive,wallNoPin⟩ := bridge ⟨z,fit⟩ (by rwa [other z fit] at live)
      have atWall := along z fit wallLive
      have edge : supportWalk raw ⟨z,b⟩ ⟨z,a⟩ = true := by
        simp [supportWalk,connected,own z fit,other z fit,adjacent,noPin,wallLive,wallNoPin,
          show col ⟨z,fit⟩ ≠ .empty by rwa [other z fit] at live]
      exact .step present edge atWall
    · exact (live (by rw [reads z fit]; simp [x,stripTwoColumns,A,B])).elim

private theorem strip_donor_N_gap_C_at_seam (k : Nat) (positive : 0 < k) (right : Bool) :
    let a : Fin (stripConfig k).n := ⟨k-1,by change k-1 < 2*(k+2); omega⟩
    let b : Fin (stripConfig k).n := ⟨k,by change k < 2*(k+2); omega⟩
    let d : Fin (stripConfig k).n := ⟨k+1,by change k+1 < 2*(k+2); omega⟩
    SpatialMake (stripPillarColumn k b (if right then d else a) (stripColumn4 .empty .N .empty .C)) := by
  dsimp only
  let a : Fin (stripConfig k).n := ⟨k-1,by change k-1 < 2*(k+2); omega⟩
  let b : Fin (stripConfig k).n := ⟨k,by change k < 2*(k+2); omega⟩
  let d : Fin (stripConfig k).n := ⟨k+1,by change k+1 < 2*(k+2); omega⟩
  let t : Fin (stripConfig k).n := ⟨k+2,by change k+2 < 2*(k+2); omega⟩
  change SpatialMake (stripPillarColumn k b (if right then d else a) _)
  let col := stripColumn4 .empty .N .empty .C
  let wall := stripColumn4 .N .N .P .N
  let u := stripTwoColumns k a b wall col
  have ab : a.val+1 = b.val := by dsimp [a,b]; omega
  have bd : b.val+1 = d.val := rfl
  have ba : b ≠ a := fun h => by have := congrArg Fin.val h; omega
  have da : d ≠ a := fun h => by have := congrArg Fin.val h; omega
  have db : d ≠ b := fun h => by have := congrArg Fin.val h; omega
  have adjBA := (strip_adjacent_of_successor a b (by rw [ab,Nat.mod_eq_of_lt b.isLt])).2
  have adjBD := (strip_adjacent_of_successor b d (by rw [bd,Nat.mod_eq_of_lt d.isLt])).1
  have made := strip_drop_pair_output_make k a b d t ab bd rfl rfl
  let last := 2*(k+2)-1
  have inA := (strip_window_at_last k a).mpr (Or.inl (by dsimp [a]; omega))
  have inB := (strip_window_at_last k b).mpr (Or.inl (by dsimp [b]; omega))
  have outD : stripWindowKeeps (c := stripConfig k) last d = false := Bool.eq_false_iff.mpr fun keep => by
    have range := (strip_window_at_last k d).mp keep
    dsimp [d] at range
    omega
  have masked : stripWindowMask (stripDropPairOutput k a b d) last = u := by
    funext z q
    by_cases A : q = a
    · subst q; simp [stripWindowMask,last,inA,u,stripDropPairOutput,stripThreeColumns,stripTwoColumns,wall]
    · by_cases B : q = b
      · subst q; simp [stripWindowMask,last,inB,u,stripDropPairOutput,stripThreeColumns,stripTwoColumns,ba,col]
      · by_cases D : q = d
        · subst q; simp [stripWindowMask,outD,u,stripTwoColumns,da,db]
        · simp [stripWindowMask,u,stripDropPairOutput,stripThreeColumns,stripTwoColumns,A,B,D]
  have groundedU : G u := strip_scaffold_pair_grounded k a b ba adjBA wall col (by decide) (by decide)
  have liveU : NonemptyGrid spatial u := ⟨0,a,by simp [spatial,u,stripTwoColumns,wall,stripColumn4]⟩
  have madeU : SpatialMake u := masked ▸ strip_make_window_mask _ last made (by
    intro z q crystal
    by_cases B : q = b
    · simpa [B,last] using inB
    · by_cases A : q = a <;> by_cases D : q = d <;>
        rcases strip_rows z with rfl | rfl | rfl | rfl <;>
        simp [stripDropPairOutput,stripThreeColumns,stripColumn4,A,B,D,da,db] at crystal)
    (masked.symm ▸ grounded_stable _ groundedU) (masked.symm ▸ liveU)
  let addRight : Skeleton (stripConfig k) := fun z q => if q == d then .N else u z q
  have madeAddRight : SpatialMake addRight := strip_add_ordinary_pillars u (fun q => q == d) madeU
    (grounded_controllable _ groundedU) (by intro z q selected; simp [beq_iff_eq.mp selected,u,stripTwoColumns,da,db])
  let targetR := stripPillarColumn k b d col
  have inBR := (strip_window_nonwrapping k b.val (by dsimp [b]; omega) b).mpr ⟨Nat.le_refl _,by omega⟩
  have inDR := (strip_window_nonwrapping k b.val (by dsimp [b]; omega) d).mpr ⟨by omega,by omega⟩
  have outAR : stripWindowKeeps (c := stripConfig k) b.val a = false := Bool.eq_false_iff.mpr fun keep => by
    have range := (strip_window_nonwrapping k b.val (by dsimp [b]; omega) a).mp keep
    omega
  have maskedR : stripWindowMask addRight b.val = targetR := by
    funext z q
    by_cases A : q = a
    · subst q; simp [stripWindowMask,outAR,targetR,stripPillarColumn,Ne.symm ba,Ne.symm da]
    · by_cases B : q = b
      · subst q; simp [stripWindowMask,inBR,addRight,u,targetR,stripPillarColumn,stripTwoColumns,ba,Ne.symm db]
      · by_cases D : q = d
        · subst q; simp [stripWindowMask,inDR,addRight,targetR,stripPillarColumn,db]
        · simp [stripWindowMask,addRight,u,targetR,stripTwoColumns,stripPillarColumn,A,B,D]
  have groundedR : G targetR := stripPillarColumn_grounded k b d (Ne.symm db) adjBD col (by decide)
  have liveR : NonemptyGrid spatial targetR := ⟨0,d,by simp [spatial,targetR,stripPillarColumn,db]⟩
  have madeR : SpatialMake targetR := maskedR ▸ strip_make_window_mask _ b.val madeAddRight (by
    intro z q crystal
    by_cases D : q = d
    · subst q; simp [addRight] at crystal
    · by_cases B : q = b
      · simpa [B] using inBR
      · by_cases A : q = a <;> rcases strip_rows z with rfl | rfl | rfl | rfl <;>
          simp [addRight,u,stripTwoColumns,wall,stripColumn4,D,A,B,Ne.symm da] at crystal)
    (maskedR.symm ▸ grounded_stable _ groundedR) (maskedR.symm ▸ liveR)
  cases right
  · let addLeft : Skeleton (stripConfig k) := fun z q => if q == a then .N else targetR z q
    have madeAddLeft : SpatialMake addLeft := strip_add_ordinary_pillars targetR (fun q => q == a) madeR
      (grounded_controllable _ groundedR) (by
        intro z q selected; simp [beq_iff_eq.mp selected,targetR,stripPillarColumn,Ne.symm ba,Ne.symm da])
    let targetL := stripPillarColumn k b a col
    have maskedL : stripWindowMask addLeft last = targetL := by
      funext z q
      by_cases A : q = a
      · subst q; simp [stripWindowMask,last,inA,addLeft,targetL,stripPillarColumn,Ne.symm ba]
      · by_cases B : q = b
        · subst q; simp [stripWindowMask,last,inB,addLeft,targetR,targetL,stripPillarColumn,ba]
        · by_cases D : q = d
          · subst q; simp [stripWindowMask,outD,targetL,stripPillarColumn,da,db]
          · simp [stripWindowMask,addLeft,targetR,targetL,stripPillarColumn,A,B,D]
    have stableL := grounded_stable _ (stripPillarColumn_grounded k b a ba adjBA col (by decide))
    have liveL : NonemptyGrid spatial targetL := ⟨0,a,by simp [spatial,targetL,stripPillarColumn,Ne.symm ba]⟩
    change SpatialMake targetL
    exact maskedL ▸ strip_make_window_mask _ last madeAddLeft (by
      intro z q crystal
      by_cases B : q = b
      · simpa [B,last] using inB
      · by_cases A : q = a <;> by_cases D : q = d <;>
          simp [addLeft,targetR,stripPillarColumn,A,B,D,da,db] at crystal)
      (maskedL.symm ▸ stableL) (maskedL.symm ▸ liveL)
  · exact madeR

/-- The `·N·C` donor can be made with a full ordinary pillar on either side. -/
theorem strip_make_col_N_gap_C (k : Nat) (positive : 0 < k) (focus : Fin (stripConfig k).n) (right : Bool) :
    SpatialMake (stripPillarColumn k focus (if right then turnCol focus 1 else unturnCol focus 1)
      (stripColumn4 .empty .N .empty .C)) := by
  let a : Fin (stripConfig k).n := ⟨k-1,by change k-1 < 2*(k+2); omega⟩
  let b : Fin (stripConfig k).n := ⟨k,by change k < 2*(k+2); omega⟩
  let d : Fin (stripConfig k).n := ⟨k+1,by change k+1 < 2*(k+2); omega⟩
  have rightB : turnCol b 1 = d := by
    apply Fin.ext
    change (k+1) % (2*(k+2)) = k+1
    exact Nat.mod_eq_of_lt (by omega)
  have leftB : unturnCol b 1 = a := by
    have stepA : turnCol a 1 = b := by
      apply Fin.ext
      change (k-1+1) % (2*(k+2)) = k
      rw [show k-1+1 = k by omega,Nat.mod_eq_of_lt (show k < 2*(k+2) by omega)]
    rw [← stepA, unturn_turn]
  let turns := focus.val + (stripConfig k).n - b.val
  have turnB : turnCol b turns = focus := strip_turn_move b focus
  cases right
  · have made : SpatialMake (stripPillarColumn k b a (stripColumn4 .empty .N .empty .C)) :=
      strip_donor_N_gap_C_at_seam k positive false
    have rotated := strip_turn_pillar made turns
    rw [← leftB, strip_turn_left_comm, turnB] at rotated
    exact rotated
  · have made : SpatialMake (stripPillarColumn k b d (stripColumn4 .empty .N .empty .C)) :=
      strip_donor_N_gap_C_at_seam k positive true
    have rotated := strip_turn_pillar made turns
    rw [← rightB, strip_turn_right_comm, turnB] at rotated
    exact rotated

private theorem strip_repair_right_profile (k : Nat) (q : Fin (stripConfig k).n) :
    (fun z => stripEndRepair k false z q) =
      if q.val = 0 then stripColumn4 .N .C .empty .empty else
      if q.val = k+1 then stripColumn4 .N .N .N .C else
      if q.val < k+1 then stripColumn4 .empty .N .empty .C else fun _ => .empty := by
  have right : q = stripRight k ↔ q.val = k+1 := ⟨fun h => congrArg Fin.val h,fun h => Fin.ext (show q.val = (stripRight k).val from h)⟩
  funext z
  unfold stripEndRepair
  simp only [Bool.false_eq_true,ite_false,right]
  by_cases atEnd : q.val = k+1
  · simp only [atEnd,ite_true]
    rcases strip_rows z with rfl | rfl | rfl | rfl <;> rfl
  · simp only [atEnd,ite_false]
    change (if q.val = 0 then _ else if q.val = k+1 then _ else if q.val < k+1 then _ else Role.empty) = _
    by_cases zero : q.val = 0 <;> by_cases mid : q.val < k+1 <;>
      simp only [atEnd,zero,mid,ite_true,ite_false] <;>
      rcases strip_rows z with rfl | rfl | rfl | rfl <;> rfl

private theorem strip_repair_right_stage_grounded (k t : Nat) :
    G (stripPeelSuffix k t (stripEndRepair k false)) := by
  let x := stripPeelSuffix k t (stripEndRepair k false)
  let raw := Grid.raw .empty x
  let R := stripRight k
  let path (z : Nat) (q : Fin (stripConfig k).n) := Reaches (occupied raw 4) (supportWalk raw) (·.z == 0) ⟨z,q⟩
  have profile (q : Fin (stripConfig k).n) (lo : t ≤ q.val) (hi : q.val < k+2) (z : Fin 4) :
      raw ⟨z.val,q⟩ = stripEndRepair k false z q := by
    simp [raw,Grid.raw,x,stripPeelSuffix,z.isLt,lo,hi]
  have right (z : Fin 4) (kept : t ≤ k+1) : raw ⟨z.val,R⟩ = stripColumn4 .N .N .N .C z := by
    rw [profile R (by exact kept) (by change k+1 < k+2; omega) z]
    exact congrFun (by simpa [R,stripRight] using strip_repair_right_profile k R) z
  have inner (q : Fin (stripConfig k).n) (lo : t ≤ q.val) (nz : 0 < q.val) (hi : q.val < k+1) (z : Fin 4) :
      raw ⟨z.val,q⟩ = stripColumn4 .empty .N .empty .C z := by
    rw [profile q lo (by omega) z]
    simpa [show q.val ≠ 0 by omega,show q.val ≠ k+1 by omega,hi] using congrFun (strip_repair_right_profile k q) z
  have scaffold (q : Fin (stripConfig k).n) (lo : k+2 ≤ q.val) (hi : q.val < t+(k+2)) (z : Fin 4) :
      raw ⟨z.val,q⟩ = .N := by
    simp [raw,Grid.raw,x,stripPeelSuffix,z.isLt,show ¬q.val < k+2 by omega,lo,hi]
  have descend (q : Fin (stripConfig k).n) (solid : ∀ z : Fin 4, raw ⟨z.val,q⟩ ≠ .empty)
      (r : Nat) (fit : r < 4) : path r q := by
    induction r with
    | zero => exact .seed ((occupied_iff raw 4 ⟨0,q⟩).mpr ⟨fit,solid ⟨0,fit⟩⟩) rfl
    | succ r ih =>
      have here := (occupied_iff raw 4 ⟨r+1,q⟩).mpr ⟨fit,solid ⟨r+1,fit⟩⟩
      exact .step here (by simp [supportWalk,lowerStep]) (ih (by omega))
  have sameRow (z : Fin 4) (hz : z = 1 ∨ z = 3) (q : Fin (stripConfig k).n)
      (lo : t ≤ q.val) (nz : 0 < q.val) (hi : q.val ≤ k+1) :
      raw ⟨z.val,q⟩ = (if z = 1 then .N else .C) := by
    by_cases last : q.val = k+1
    · have eq : q = R := Fin.ext last
      subst q; rw [right z (by omega)]
      rcases hz with rfl | rfl <;> rfl
    · rw [inner q lo nz (by omega) z]
      rcases hz with rfl | rfl <;> rfl
  have band (z : Fin 4) (hz : z = 1 ∨ z = 3) (q : Fin (stripConfig k).n)
      (lo : t ≤ q.val) (nz : 0 < q.val) (hi : q.val ≤ k+1) : path z.val q := by
    induction eq : (k+1-q.val) generalizing q with
    | zero =>
      have eq : q = R := Fin.ext (by change q.val = k+1; omega)
      subst q
      apply descend R _ _ z.isLt
      intro row; rw [right row (by omega)]
      rcases strip_rows row with rfl | rfl | rfl | rfl <;> decide
    | succ distance ih =>
      let next : Fin (stripConfig k).n := ⟨q.val+1,by change q.val+1 < 2*(k+2); omega⟩
      have stepVal : next.val = q.val+1 := rfl
      have adj := (strip_adjacent_of_successor q next (by rw [← stepVal,Nat.mod_eq_of_lt next.isLt])).1
      have own := sameRow z hz q lo nz hi
      have nextLo : t ≤ next.val := by rw [stepVal]; omega
      have nextNz : 0 < next.val := by rw [stepVal]; omega
      have nextHi : next.val ≤ k+1 := by rw [stepVal]; omega
      have near := sameRow z hz next nextLo nextNz nextHi
      have here := (occupied_iff raw 4 ⟨z.val,q⟩).mpr ⟨z.isLt,by rw [own]; split <;> decide⟩
      have edge : connected raw ⟨z.val,q⟩ ⟨z.val,next⟩ = true := by
        apply Bool.or_eq_true_iff.mpr
        right
        rw [show raw ⟨z.val,q⟩ = _ from own,show raw ⟨z.val,next⟩ = _ from near]
        split <;> simp [adj]
      exact .step here (by simp [supportWalk,edge])
        (ih next nextLo nextNz nextHi (by rw [stepVal]; omega))
  apply grounded_of_walks
  intro ⟨r,q⟩ present
  obtain ⟨fit,live⟩ := (occupied_iff raw 4 ⟨r,q⟩).mp present
  change path r q
  by_cases inside : t ≤ q.val ∧ q.val < k+2
  · by_cases left : q.val = 0
    · have eq : q = 0 := Fin.ext (by simpa using left)
      subst q
      have base (z : Fin 4) : raw ⟨z.val,0⟩ = stripColumn4 .N .C .empty .empty z := by
        rw [profile 0 inside.1 inside.2]
        exact congrFun (by simpa using strip_repair_right_profile k 0) z
      have h0 : (⟨0,0⟩ : Site (stripConfig k).n) ∈ occupied raw 4 :=
        (occupied_iff raw 4 ⟨0,0⟩).mpr ⟨show 0 < 4 by decide,by
          change raw ⟨(0 : Fin 4).val,0⟩ ≠ .empty
          rw [base 0]; decide⟩
      rcases strip_rows ⟨r,fit⟩ with E | E | E | E <;>
        have er := congrArg Fin.val E <;> change r = _ at er <;> subst r
      · exact .seed h0 rfl
      · exact .step present (by simp [supportWalk,lowerStep]) (.seed h0 rfl)
      · exact (live (base 2)).elim
      · exact (live (base 3)).elim
    · by_cases last : q.val = k+1
      · have eq : q = R := Fin.ext last
        subst q; apply descend R _ r fit
        intro z; rw [right z (by have h := inside.1; exact h)]
        rcases strip_rows z with rfl | rfl | rfl | rfl <;> decide
      · have data := inner q inside.1 (by omega) (by omega) ⟨r,fit⟩
        rcases strip_rows ⟨r,fit⟩ with E | E | E | E <;>
          have er := congrArg Fin.val E <;> change r = _ at er <;> subst r
        · exact (live data).elim
        · exact band 1 (Or.inl rfl) q inside.1 (by omega) (by omega)
        · exact (live data).elim
        · exact band 3 (Or.inr rfl) q inside.1 (by omega) (by omega)
  · by_cases out : k+2 ≤ q.val ∧ q.val < t+(k+2)
    · exact descend q (fun z => by rw [scaffold q out.1 out.2 z]; decide) r fit
    · exact (live (by simp [raw,Grid.raw,fit,x,stripPeelSuffix,inside,out])).elim

/-- Replacing the right pin column by `NNNC` provides anchors for both bands in every suffix. -/
theorem stripEndRepair_right_make (k : Nat) (positive : 0 < k) : SpatialMake (stripEndRepair k false) := by
  let x := stripEndRepair k false
  obtain ⟨live,confined,_,_⟩ := stripEndRepair_geometry k positive false
  apply strip_make_peel_chain_left k x confined
  · intro t _; exact grounded_stable _ (strip_repair_right_stage_grounded k t)
  · intro t _
    by_cases zero : t = 0
    · obtain ⟨z,q,present⟩ := live
      have kept : q.val < k+2 := by
        exact Nat.lt_of_not_ge (fun outside => present (by simpa [spatial] using confined z q outside))
      exact ⟨z,q,by simpa [zero,stripPeelSuffix,kept] using present⟩
    · let q : Fin (stripConfig k).n := ⟨k+2,by change k+2 < 2*(k+2); omega⟩
      exact ⟨0,q,by
        change stripPeelSuffix k t x 0 q ≠ .empty
        simp [q,stripPeelSuffix,show k+2 < t+(k+2) by omega]⟩
  · intro t bound
    let q : Fin (stripConfig k).n := ⟨t,by change t < 2*(k+2); omega⟩
    have prev : (unturnCol q 1).val = (if t = 0 then 2*(k+2)-1 else t-1) := by
      change (t+2*(k+2)-1%(2*(k+2)))%(2*(k+2)) = _
      rw [Nat.mod_eq_of_lt (show 1 < 2*(k+2) by omega)]
      by_cases zero : t = 0
      · simp [zero,Nat.mod_eq_of_lt (show 2*(k+2)-1 < 2*(k+2) by omega)]
      · rw [ite_eq_right zero,show t+2*(k+2)-1 = t-1+2*(k+2) by omega,Nat.add_mod_right,
          Nat.mod_eq_of_lt (show t-1 < 2*(k+2) by omega)]
    dsimp only
    change SpatialMake (stripPillarColumn k q ⟨_,_⟩ (fun z => x z q)) ∧ Stable (stripPillarColumn k q ⟨_,_⟩ (fun z => x z q))
    have pEq : (⟨if t = 0 then 2*(k+2)-1 else t-1,by change (if t = 0 then 2*(k+2)-1 else t-1) < 2*(k+2); split <;> omega⟩ : Fin (stripConfig k).n) = unturnCol q 1 := Fin.ext prev.symm
    rw [pEq]
    have adj := (strip_adjacent_of_successor (unturnCol q 1) q (congrArg Fin.val (turn_unturn q 1))).2
    have apart : q ≠ unturnCol q 1 := by
      intro eq; have same := congrArg Fin.val eq; rw [prev] at same
      change t = _ at same; split at same <;> omega
    change SpatialMake (stripPillarColumn k q (unturnCol q 1) (fun z => stripEndRepair k false z q)) ∧
      Stable (stripPillarColumn k q (unturnCol q 1) (fun z => stripEndRepair k false z q))
    rw [strip_repair_right_profile,show q.val = t from rfl]
    have packed (col : Fin 4 → Role) (good : admissible ((List.finRange 4).map col) = true)
        (live : col 0 ≠ .empty) (solid : StripSolidCol col) :
        SpatialMake (stripPillarColumn k q (unturnCol q 1) col) ∧ Stable (stripPillarColumn k q (unturnCol q 1) col) :=
      ⟨strip_make_col_with_pillar_of_solid k q (unturnCol q 1) apart col good ⟨0,live⟩ solid,
        grounded_stable _ (stripPillarColumn_grounded k q (unturnCol q 1) apart adj col good)⟩
    by_cases first : t = 0
    · rw [ite_eq_left first]
      exact packed (stripColumn4 .N .C .empty .empty) (by decide) (by decide) (by decide)
    · rw [ite_eq_right first]
      by_cases last : t = k+1
      · rw [ite_eq_left last]
        exact packed (stripColumn4 .N .N .N .C) (by decide) (by decide) (by decide)
      · rw [ite_eq_right last,ite_eq_left (show t < k+1 by omega)]
        exact ⟨strip_make_col_N_gap_C k positive q false,
          grounded_stable _ (stripPillarColumn_grounded k q (unturnCol q 1) apart adj (stripColumn4 .empty .N .empty .C) (by decide))⟩

/-- Every interval omitting the right end has a grounded, manufacturable completion at the same width. -/
theorem fixed_window_inadequate_of_omits_right (k : Nat) (positive : 0 < k) :
    ¬ SpatialMake (badStrip k) ∧
    ∀ lo hi : Nat, lo ≤ hi → hi < k+1 →
      ∃ x : Skeleton (stripConfig k), NonemptyGrid spatial x ∧
        (∀ z q, k+2 ≤ q.val → x z q = .empty) ∧ G x ∧ SpatialMake x ∧
        ∀ z q, lo ≤ q.val → q.val ≤ hi → x z q = badStrip k z q := by
  refine ⟨badStrip_not_spatialMake k positive,?_⟩
  intro lo hi _ upper
  obtain ⟨live,confined,grounded,agrees⟩ := stripEndRepair_geometry k positive false
  refine ⟨stripEndRepair k false,live,confined,grounded,stripEndRepair_right_make k positive,?_⟩
  intro z q _ before
  apply agrees z q
  intro eq
  have atEnd : q.val = k+1 := congrArg Fin.val eq
  omega

end TMAM
