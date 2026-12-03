import TMAM.SixFiveShift
import TMAM.SixFivePinReplay
import TMAM.SixFiveTwoPinWitness

namespace TMAM

noncomputable section
open scoped Classical

local macro "lift65%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.SixFivePrelift 0 |>.str "TMAM" |>.str n.getId.toString)

local macro "replay65%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.SixFivePinReplay 0 |>.str "TMAM" |>.str n.getId.toString)

local macro "witness65%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.SixFiveTwoPinWitness 0 |>.str "TMAM" |>.str n.getId.toString)

local macro "shift65%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.SixFiveShift 0 |>.str "TMAM" |>.str n.getId.toString)

private theorem rawCell65 (x : Skeleton sixFive) (z : Fin 5) (q : Fin 6) :
    Grid.raw .empty x ⟨z.val,q⟩ = x z q := dite_eq_left z.isLt

private theorem rows65 : ∀ z : Fin 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide

private theorem cols65 : ∀ q : Fin 6, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by decide

private theorem sourcePin65 (x : Skeleton sixFive) (z : Nat) (q : Fin 6) (fit : z+1 < 5)
    (crystal : (pin spatial x) ⟨z+1,fit⟩ q = .C) : x ⟨z,by change z < 5; omega⟩ q = .C :=
  (rawCell65 x _ _).symm.trans (pin_crystal_origin_unbroken x ⟨z+1,q⟩ fit
    ((rawCell65 (pin spatial x) ⟨z+1,fit⟩ q).trans crystal)).2.1

private theorem threePinAnchor65 {r x first second third : Skeleton sixFive}
    (trace : SixFiveThreeTrace r x first second third) (q : Fin 6) (top : x 4 q = .C) :
    r 1 q = .C ∧ first 1 q = .C ∧ pin spatial first 2 q = .C ∧ second 2 q = .C ∧
      pin spatial second 3 q = .C ∧ third 3 q = .C ∧ pin spatial third 4 q = .C := by
  have last := stackAppend_crystal_source trace.after 4 q top
  have thirdC := sourcePin65 third 3 q (by decide) last
  have middle := stackAppend_crystal_source trace.middle 3 q thirdC
  have secondC := sourcePin65 second 2 q (by decide) middle
  have firstOut := stackAppend_crystal_source trace.between 2 q secondC
  have firstC := sourcePin65 first 1 q (by decide) firstOut
  exact ⟨stackAppend_crystal_source trace.before 1 q firstC,firstC,firstOut,secondC,middle,thirdC,last⟩

private structure ThreePinFacts65 (r x first second third : Skeleton sixFive) : Prop where
  rootAnchor : r 1 0 = .C
  firstInv : SixFiveStableInv first
  secondStable : Stable second
  firstAppend : AppendableDelta r first
  between : AppendableDelta (pin spatial first) second
  middle : AppendableDelta (pin spatial second) third
  after : AppendableDelta (pin spatial third) x

private theorem threePinFacts65 {r x first second third : Skeleton sixFive}
    (root : SixFiveRoot r) (trace : SixFiveThreeTrace r x first second third) (anchor : x 4 0 = .C) :
    ThreePinFacts65 r x first second third := by
  obtain ⟨rootC,_,p1,_,p2,_,_⟩ := threePinAnchor65 trace 0 anchor
  have prep := sixFive_stackAppend_preserves_stableInv root.stableInv trace.before
  have madeFirst := stackAppend_preserves_spatialMake root.made_and_inv.1 trace.before
  have madeP1 : SpatialMake (pin spatial first) := .unary .pin madeFirst
    ⟨2,0,fun e => Role.noConfusion (p1.symm.trans e)⟩
  have madeSecond := stackAppend_preserves_spatialMake madeP1 trace.between
  have madeP2 : SpatialMake (pin spatial second) := .unary .pin madeSecond
    ⟨3,0,fun e => Role.noConfusion (p2.symm.trans e)⟩
  have goodFirst := sixFive_pin_K_of_A first prep.2.1
  have goodSecond := sixFive_pin_K_of_A second (spatialMake_implies_A _ madeSecond)
  have goodThird := sixFive_pin_K_of_A third (spatialMake_implies_A _
    (stackAppend_preserves_spatialMake madeP2 trace.middle))
  exact ⟨rootC,prep,controllable_stable second (stackAppend_preserves_K goodFirst trace.between),
    (sixFive_stackAppend_iff_appendable _ _ root.stableInv).mp trace.before,
    (stackAppend_iff_appendable _ _ goodFirst).mp trace.between,
    (stackAppend_iff_appendable _ _ goodSecond).mp trace.middle,
    (stackAppend_iff_appendable _ _ goodThird).mp trace.after⟩

private theorem root_of_stableSplit65 {x : Skeleton sixFive} (split : StableSplit65 x)
    (steady : Stable x) : SixFiveRoot x := by
  obtain ⟨k,parts⟩ := split
  let y := rotate x k.val
  let a := stripMask y .front
  let b := stripMask y .back
  have eq : swap spatial a b .front = y := by
    change mergeHalves (cut spatial a .front) (cut spatial b .back) = _
    rw [(witness65% stableMaskCut) y .front (parts .front).2.1,
      (witness65% stableMaskCut) y .back (parts .back).2.1]
    funext z q
    have sides : ∀ q : Fin 6, Side.back.keeps q = !Side.front.keeps q := by decide
    cases tag : Side.front.keeps q <;> simp [mergeHalves,stripMask,sides q,tag]
  have ma := (parts .front).2.2
  have mb := (parts .back).2.2
  have live : NonemptyGrid spatial y := by
    obtain ⟨z,q,h⟩ := made_nonempty ma
    refine ⟨z,q,?_⟩
    cases tag : Side.front.keeps q
    · exact (h (by simp [stripMask,tag]; rfl)).elim
    · simpa [a,stripMask,tag] using h
  have root : SixFiveRoot y := eq ▸ .swap ma mb .front (eq.symm ▸ live)
    (eq.symm ▸ stable_rotate65 x k.val steady)
  have back := root.rotate (sixFive.n - k.val % sixFive.n)
  rwa [rotate_cancel] at back

private theorem seamMasks65 (x : Skeleton sixFive) (side : Side) :
    stripMask (rotate x 3) side = rotate (stripMask x (if side = .front then .back else .front)) 3 := by
  funext z q
  have sides : ∀ (side : Side) (q : Fin 6), side.keeps q =
      (if side = .front then Side.back else Side.front).keeps (unturnCol (c := sixFive) q 3) := by
    intro s
    cases s <;> decide
  exact congrArg (fun keep => if keep then rotate x 3 z q else .empty) (sides side q)

private theorem rotateMod65 (x : Skeleton sixFive) (a b : Nat) (eq : a % 6 = b % 6) :
    rotate x a = rotate x b := by
  funext z q
  change x z (unturnCol q a) = x z (unturnCol q b)
  congr 1
  apply Fin.ext
  change (q.val + 6 - a % 6) % 6 = (q.val + 6 - b % 6) % 6
  rw [eq]

/-- Keep the low replay band and place the scheduled towers immediately above it. -/
private def framed65 (x : Skeleton sixFive) (cap : Nat) (tower : Fin 6 → Nat) : Skeleton sixFive :=
  fun z q => if z.val < cap then x z q else if z.val ≤ tower q then .C else .empty

private theorem frame_append65 {a b : Skeleton sixFive} (cap : Nat) (tower : Fin 6 → Nat)
    (append : AppendableDelta a b)
    (foot : ∀ q, cap ≤ tower q → ∃ z : Fin 5, z.val + 1 = cap ∧ b z q = .C) :
    AppendableDelta (framed65 a cap tower) (framed65 b cap tower) := by
  let d := framed65 a cap tower
  let t := framed65 b cap tower
  let d0 := prefixGrid a (fun _ => cap)
  let t0 := prefixGrid b (fun _ => cap)
  have clipped : AppendableDelta d0 t0 := appendableDelta_truncate append cap
  have pref : ColumnPrefix d t := by
    intro q
    by_cases high : cap ≤ tower q
    · obtain ⟨z,last,crystal⟩ := foot q high
      obtain ⟨cut,_,reads,bound⟩ := append.1 q
      have stop := bound z crystal
      refine ⟨5,by decide,fun i => ?_,fun i _ => i.isLt⟩
      by_cases low : i.val < cap
      · have value := (reads i).trans (ite_eq_left (show i.val < cut by omega))
        simpa only [d,t,framed65,low,ite_true,i.isLt] using value
      · simp [d,t,framed65,low,i.isLt]
    · have lower (z : Fin 5) (h : ¬ z.val < cap) : ¬ z.val ≤ tower q := by omega
      have left : ∀ z, d z q = d0 z q := by
        intro z; by_cases small : z.val < cap <;> simp [d,d0,framed65,prefixGrid,small,lower z]
      have right : ∀ z, t z q = t0 z q := by
        intro z; by_cases small : z.val < cap <;> simp [t,t0,framed65,prefixGrid,small,lower z]
      obtain ⟨cut,fit,reads,kept⟩ := clipped.1 q
      exact ⟨cut,fit,fun z => by rw [left,right,reads],fun z h => kept z ((right z).symm ▸ h)⟩
  have delta : deltaRaw d t = deltaRaw d0 t0 := by
    funext p
    by_cases fit : p.z < 5
    · by_cases low : p.z < cap
      · simp [d,t,d0,t0,framed65,prefixGrid,deltaRaw,Grid.raw,fit,low]
      · by_cases high : p.z ≤ tower p.q <;>
          simp [d,t,d0,t0,framed65,prefixGrid,deltaRaw,Grid.raw,fit,low,high]
    · simp [Grid.raw,deltaRaw,fit]
  refine ⟨pref,columnPrefix_delta_crystal_free pref,?_⟩
  intro g hg
  rw [delta] at hg
  obtain ⟨p,hp,ground | support⟩ := clipped.2.2 _ hg
  · exact ⟨p,hp,.inl ground⟩
  · have fit := ((occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ hg hp)).1
    change p.z < 5 at fit
    have below : p.z - 1 < 5 := by omega
    have low : p.z - 1 < cap := by
      by_cases h : p.z - 1 < cap
      · exact h
      · exact (support (by simp [t0,Grid.raw,prefixGrid,below,h])).elim
    exact ⟨p,hp,.inr (by simpa [t,t0,Grid.raw,prefixGrid,framed65,below,low] using support)⟩

private theorem clean_raise65 (x : Skeleton sixFive) (limit z : Nat) (q : Fin 6)
    (low : z ≤ limit) (fit : z < 4) (clean : ¬ SixFiveLowSlot x limit) :
    pinInput spatial x ⟨z+1,q⟩ = Grid.raw .empty x ⟨z,q⟩ :=
  (lift65% prelift_input_keeps) x z q fit (fun hit => clean ⟨⟨z,q⟩,hit,low⟩)

private theorem prelift_append65 {r first : Skeleton sixFive} (append : AppendableDelta r first)
    (tower : Fin 6 → Nat) (foot : ∀ q, 3 ≤ tower q → first 1 q = .C) :
    AppendableDelta (preliftGrid65 r (first 0) (fun _ => .empty) tower)
      (preliftGrid65 first (first 0) (fun _ => .empty) tower) := by
  have equiv (a : Skeleton sixFive) : preliftGrid65 a (first 0) (fun _ => .empty) tower =
      preliftGrid a (first 0) (fun _ => .empty) (fun _ => false) tower := by
    funext z q
    rcases rows65 z with rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [equiv,equiv]
  exact appendableDelta_prelift append (by decide) _ _ foot

private theorem prelift_clean_start65 {r first second : Skeleton sixFive} (root : SixFiveRoot r)
    (before : StackAppend r first) (between : StackAppend (pin spatial first) second)
    (anchor : first 1 0 = .C) (clean : ¬ SixFiveLowSlot first 1) (tower : Fin 6 → Nat)
    (foot : ∀ q, 3 ≤ tower q → second 2 q = .C) :
    ∃ r', SixFiveRoot r' ∧ StackAppend r' (framed65 second 3 tower) := by
  let input : Skeleton sixFive := fun z q => pinInput spatial first ⟨z.val,q⟩
  have start := (sixFive_stackAppend_iff_appendable _ _ root.stableInv).mp before
  have inv := sixFive_stackAppend_preserves_stableInv root.stableInv before
  have stage := (stackAppend_iff_appendable _ _ (sixFive_pin_K_of_A _ inv.2.1)).mp between
  have carries (q : Fin 6) (tall : 3 ≤ tower q) : first 1 q = .C :=
    sourcePin65 first 1 q (by decide) (stackAppend_crystal_source between 2 q (foot q tall))
  have floor (q : Fin 6) (live : r 0 q ≠ .empty) : first 0 q ≠ .empty := by
    have kept := columnPrefix_keeps start.1 ⟨0,q⟩ (fun gap => live ((rawCell65 r 0 q).symm.trans gap))
    exact fun gap => live ((rawCell65 r 0 q).symm.trans (kept.symm.trans ((rawCell65 first 0 q).trans gap)))
  obtain ⟨raised,_⟩ := sixFive_prelift_root root (first 0) (fun _ => .empty) tower hasCornerDonors65
    (fun _ => by decide) floor (fun q tall => stackAppend_crystal_source before 1 q (carries q tall))
    ⟨2,0,fun h => Role.noConfusion ((stackAppend_crystal_source before 1 0 anchor).symm.trans h)⟩
  have eq : preliftGrid65 first (first 0) (fun _ => .empty) tower = framed65 input 3 tower := by
    funext z q
    rcases rows65 z with rfl | rfl | rfl | rfl | rfl
    · change (if first 0 q = .empty then Role.empty else .P) = (if first 0 q != .empty then Role.P else Role.empty)
      by_cases h : first 0 q = .empty <;> simp [h]
    · exact (clean_raise65 first 1 0 q (by decide) (by decide) clean).symm
    · exact (clean_raise65 first 1 1 q (by decide) (by decide) clean).symm
    · rfl
    · rfl
  have arrives := sixFive_pin_low_arrivals (.zero before) root.made_and_inv.1 inv.1 (i := 0) (by decide) clean
  have trimmed := appendableDelta_trans arrives (appendableDelta_truncate stage 3)
  have frame := frame_append65 3 tower trimmed (fun q tall => ⟨2,rfl,foot q tall⟩)
  have erasePrefix (a : Skeleton sixFive) : framed65 (prefixGrid a (fun _ => 3)) 3 tower = framed65 a 3 tower := by
    funext z q
    by_cases low : z.val < 3 <;> simp [framed65,prefixGrid,low]
  rw [erasePrefix,erasePrefix,← eq] at frame
  exact ⟨_,raised,(sixFive_stackAppend_iff_appendable _ _ raised.stableInv).mpr
    (appendableDelta_trans (prelift_append65 start tower carries) frame)⟩

-- A broken path transfers up to the first edge into the trigger row.
private theorem copy_last_deletion65 {a b : Skeleton sixFive}
    (agree : ∀ p : Site 6, p.z < 4 → Grid.raw .empty a p = Grid.raw .empty b p)
    (bridge : ∀ q, Grid.raw .empty a ⟨3,q⟩ = .C → Grid.raw .empty a ⟨4,q⟩ = .C → pinDeletes b ⟨3,q⟩)
    {p : Site 6} (low : p.z < 4) (hit : pinDeletes a p) : pinDeletes b p := by
  let raw := Grid.raw .empty a
  obtain ⟨g,hg,hp⟩ := hit
  obtain ⟨group,trigger⟩ := List.mem_filter.mp hg
  obtain ⟨top,ht,atTop⟩ := List.any_eq_true.mp trigger
  have level : top.z = 4 := beq_iff_eq.mp atTop
  have path := (replay65% replay_fusion_path) raw group hp ht
  clear hp ht
  unfold ConnectedIn at path
  induction path with
  | seed _ endAt => have := congrArg Site.z (of_decide_eq_true endAt); omega
  | @step u v hu edge rest ih =>
    obtain ⟨fit,crystal⟩ := (replay65% replay_crystal_domain) hu
    have next := ((replay65% replay_crystal_domain) (reaches_domain rest)).2
    by_cases below : v.z < 4
    · have bond : fused (Grid.raw .empty b) u v = true := by
        simpa only [fused,connected,← agree u low,← agree v below] using edge
      exact (replay65% replay_deletes_along) fit bond (ih below)
    · obtain ⟨rise,col⟩ := (replay65% replay_fused_up) edge (by omega)
      have uRow : u.z = 3 := by omega
      have vRow : v.z = 4 := by omega
      have atU : u = ⟨3,u.q⟩ := by cases u; rw [Site.mk.injEq]; exact ⟨uRow,rfl⟩
      have atV : v = ⟨4,u.q⟩ := by cases v; rw [Site.mk.injEq]; exact ⟨vRow,col⟩
      rw [atU] at crystal ⊢
      rw [atV] at next
      exact bridge u.q crystal next

private def lastTower65 (x : Skeleton sixFive) (q : Fin 6) : Prop := pinDeletes x ⟨3,q⟩

private theorem last_frame_pin65 (x : Skeleton sixFive) :
    pin spatial (framed65 x 4 (fun q => if lastTower65 x q then 4 else 0)) = pin spatial x := by
  let w := framed65 x 4 (fun q => if lastTower65 x q then 4 else 0)
  have agree (p : Site 6) (low : p.z < 4) : Grid.raw .empty w p = Grid.raw .empty x p := by
    have fit : p.z < 5 := by omega
    simp [w,framed65,Grid.raw,fit,low]
  have top (q : Fin 6) : Grid.raw .empty w ⟨4,q⟩ = if lastTower65 x q then .C else .empty := by
    change Grid.raw .empty w ⟨(4 : Fin 5).val,q⟩ = _
    rw [rawCell65 w 4 q]
    change (if 4 ≤ (if lastTower65 x q then 4 else 0) then Role.C else Role.empty) = _
    by_cases h : lastTower65 x q <;> simp [h]
  have broken (p : Site 6) (low : p.z < 4) : pinDeletes w p ↔ pinDeletes x p := by
    constructor
    · apply copy_last_deletion65 agree _ low
      intro q _ high
      rw [top] at high
      split at high
      · assumption
      · contradiction
    · apply copy_last_deletion65 (fun p h => (agree p h).symm) _ low
      intro q below above
      have mark := (replay65% replay_deletes_along) (show 3 < 5 by decide)
        ((replay65% replay_fused_vertical) _ 3 q below above) ((replay65% replay_top_deleted) q above)
      have crystal := (top q).trans (ite_eq_left (show lastTower65 x q from mark))
      exact (replay65% replay_deletes_along) (show 3 < 5 by decide)
        ((replay65% replay_fused_vertical) _ 3 q ((agree ⟨3,q⟩ (show 3 < 4 by decide)).trans below) crystal)
        ((replay65% replay_top_deleted) q crystal)
  have same : pinInput spatial w = pinInput spatial x := by
    funext p
    obtain ⟨z,q⟩ := p
    cases z with
    | zero =>
      change (if Grid.raw .empty w ⟨0,q⟩ != .empty then Role.P else Role.empty) =
        (if Grid.raw .empty x ⟨0,q⟩ != .empty then Role.P else Role.empty)
      rw [agree ⟨0,q⟩ (show 0 < 4 by decide)]
    | succ z =>
      by_cases fit : z < 4
      · by_cases lost : pinDeletes x ⟨z,q⟩
        · exact ((lift65% prelift_input_deleted) w z q fit ((broken ⟨z,q⟩ fit).mpr lost)).trans
            ((lift65% prelift_input_deleted) x z q fit lost).symm
        · exact ((lift65% prelift_input_keeps) w z q fit (fun hit => lost ((broken ⟨z,q⟩ fit).mp hit))).trans
            ((agree ⟨z,q⟩ fit).trans ((lift65% prelift_input_keeps) x z q fit lost).symm)
      · have high : 5 ≤ (⟨z+1,q⟩ : Site 6).z := by change 5 ≤ z+1; omega
        exact ((replay65% replay_pin_above_cap) w _ high).trans ((replay65% replay_pin_above_cap) x _ high).symm
  change collapse sixFive .empty id (pinInput spatial w) 5 [] = collapse sixFive .empty id (pinInput spatial x) 5 []
  rw [same]

private def HasColumnGap65 (x : Skeleton sixFive) : Prop :=
  ∃ (z : Fin 5) (q : Fin 6), 0 < z.val ∧ x z q ≠ .empty ∧
    x ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le ..) z.isLt⟩ q = .empty

private theorem gap_unrotate65 {x : Skeleton sixFive} {k : Nat}
    (gap : HasColumnGap65 (rotate x k)) : HasColumnGap65 x := by
  obtain ⟨z,q,pos,live,blank⟩ := gap
  exact ⟨z,unturnCol (c := sixFive) q k,pos,live,blank⟩

private theorem root_has_made_seam65 {r : Skeleton sixFive} (root : SixFiveRoot r)
    (gap : HasColumnGap65 r) (live : ∀ k side, NonemptyGrid spatial (stripMask (rotate r k) side)) :
    ∃ k : Nat, ∀ side, Stable (stripMask (rotate r k) side) ∧ SpatialMake (stripMask (rotate r k) side) := by
  have swapSeam (x y : Skeleton sixFive) (mx : SpatialMake x) (my : SpatialMake y)
      (live : ∀ side, NonemptyGrid spatial (stripMask (swap spatial x y .front) side)) :
      ∀ side, Stable (stripMask (swap spatial x y .front) side) ∧
        SpatialMake (stripMask (swap spatial x y .front) side) := by
    let a := cut spatial x .front
    let b := cut spatial y .back
    have tags : ∀ q : Fin 6, Side.back.keeps q = !Side.front.keeps q := by decide
    have front : stripMask (swap spatial x y .front) .front = a := by
      funext z q
      change stripMask (mergeHalves a b) .front z q = a z q
      cases h : Side.front.keeps q
      · simp [stripMask,h,a,cut_spatial_confined _ _ _ _ h]
      · simp [stripMask,mergeHalves,h]
    have back : stripMask (swap spatial x y .front) .back = b := by
      funext z q
      change stripMask (mergeHalves a b) .back z q = b z q
      cases h : Side.front.keeps q
      · simp [stripMask,mergeHalves,tags q,h]
      · have off : Side.back.keeps q = false := by simp [tags q,h]
        simp [stripMask,off,b,cut_spatial_confined _ _ _ _ off]
    intro side
    cases side
    · rw [front]
      exact ⟨sixFive_cut_stable x (spatialMake_implies_A _ mx) .front,.unary (.cut .front) mx (show NonemptyGrid spatial a from front ▸ live .front)⟩
    · rw [back]
      exact ⟨sixFive_cut_stable y (spatialMake_implies_A _ my) .back,.unary (.cut .back) my (show NonemptyGrid spatial b from back ▸ live .back)⟩
  induction root with
  | @base x base =>
    obtain ⟨z,q,pos,material,_⟩ := gap
    rcases base.2 z q with blank | ⟨ground,_⟩
    · exact (material blank).elim
    · exact (Nat.ne_of_gt pos ground).elim
  | @crystallize x made color _ =>
    obtain ⟨z,q,pos,material,blank⟩ := gap
    exact (((lift65% prelift_crystallize_packed) x color z q pos material) blank).elim
  | @cut x made side _ =>
    let other := if side = .front then Side.back else Side.front
    have kept : ∀ q : Fin 6, other.keeps q = true → side.keeps q = false := by
      intro q h
      cases side <;> have bound := q.isLt <;> simp [other,Side.keeps] at h ⊢ <;> omega
    have present := live 0 other
    rw [(lift65% prelift_rotate_zero)] at present
    obtain ⟨z,q,material⟩ := present
    cases flag : other.keeps q
    · exact (material (by simp [stripMask,flag]; rfl)).elim
    · exact (material (by simp [stripMask,flag,cut_spatial_confined x side z q (kept q flag)]; rfl)).elim
  | @swap x y mx my side _ _ =>
    refine ⟨0,?_⟩
    rw [(lift65% prelift_rotate_zero)]
    have atZero := live 0
    rw [(lift65% prelift_rotate_zero)] at atZero
    cases side
    · exact swapSeam x y mx my atZero
    · exact swapSeam y x my mx atZero
  | @rotate x old turns ih =>
    let back := sixFive.n - turns % sixFive.n
    have previous (k : Nat) (side : Side) : NonemptyGrid spatial (stripMask (rotate x k) side) := by
      have h := live (back+k) side
      rw [← (lift65% prelift_rotate_add),rotate_cancel] at h
      exact h
    obtain ⟨k,h⟩ := ih (gap_unrotate65 gap) previous
    refine ⟨back+k,?_⟩
    rw [← (lift65% prelift_rotate_add),rotate_cancel]
    exact h

private theorem all_seams_live65 {r : Skeleton sixFive}
    (zero : ∃ z, r z 0 ≠ .empty) (one : ∃ z, r z 1 ≠ .empty)
    (two : ∃ z, r z 2 ≠ .empty) (four : ∃ z, r z 4 ≠ .empty) :
    ∀ k side, NonemptyGrid spatial (stripMask (rotate r k) side) := by
  intro k side
  have choose : ∀ (k : Fin 6) (side : Side), ∃ q : Fin 6, (q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 4) ∧
      side.keeps (turnCol (c := sixFive) q k.val) = true := by
    intro k side
    cases side
    · exact (show ∀ k : Fin 6, ∃ q : Fin 6, (q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 4) ∧
        Side.front.keeps (turnCol (c := sixFive) q k.val) = true by decide) k
    · exact (show ∀ k : Fin 6, ∃ q : Fin 6, (q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 4) ∧
        Side.back.keeps (turnCol (c := sixFive) q k.val) = true by decide) k
  let n : Fin 6 := ⟨k % 6,Nat.mod_lt _ (by decide)⟩
  obtain ⟨q,place,kept⟩ := choose n side
  have chosen : ∃ z, r z q ≠ .empty := by rcases place with rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨z,cell⟩ := chosen
  rw [rotateMod65 r k n.val (by dsimp [n]; omega)]
  refine ⟨z,turnCol (c := sixFive) q n.val,?_⟩
  change (if side.keeps (turnCol (c := sixFive) q n.val) then r z (unturnCol (turnCol (c := sixFive) q n.val) n.val) else .empty) ≠ .empty
  rw [ite_eq_left kept,unturn_turn]
  exact cell

private theorem split_of_witness_geometry65 {r : Skeleton sixFive} (root : SixFiveRoot r)
    (gap : HasColumnGap65 r) (live : ∀ k side, NonemptyGrid spatial (stripMask (rotate r k) side)) :
    StableSplit65 r := by
  obtain ⟨n,parts⟩ := root_has_made_seam65 root gap live
  let k : Fin 3 := ⟨n % 3,Nat.mod_lt _ (by decide)⟩
  refine ⟨k,fun side => ?_⟩
  by_cases small : n % 6 < 3
  · have eq := rotateMod65 r n k.val (show n % 6 = k.val % 6 by dsimp [k]; omega)
    rw [eq] at parts
    exact ⟨spatialMake_implies_A _ (parts side).2,(parts side).1,(parts side).2⟩
  · have same : (n+3) % 6 = k.val % 6 := by dsimp [k]; omega
    have eq : rotate (rotate r n) 3 = rotate r k.val :=
      ((lift65% prelift_rotate_add) r n 3).trans (rotateMod65 _ _ _ same)
    have mask := congrArg (fun y => stripMask y side) eq
    rw [seamMasks65] at mask
    obtain ⟨stable,built⟩ := parts (if side = .front then .back else .front)
    have made : SpatialMake (stripMask (rotate r k.val) side) := mask ▸
      (MakeWith.unary (.rotate 3) built ((replay65% replay_live_rotate) _ 3 (made_nonempty built)))
    exact ⟨spatialMake_implies_A _ made,mask ▸ stable_rotate65 _ 3 stable,made⟩

private theorem live_cell65 {r : Skeleton sixFive} {z : Fin 5} {q : Fin 6}
    {role : Role} (h : r z q = role) (nonempty : role ≠ .empty) : ∃ z, r z q ≠ .empty :=
  ⟨z,fun e => nonempty (h.symm.trans e)⟩

private theorem witness_no_root_zero65 {r : Skeleton sixFive} (root : SixFiveRoot r)
    (tail : TailForm r witness6q5l 0) : False := by
  cases tail with
  | zero chain =>
    obtain ⟨cap,eq⟩ := (witness65% witnessFinish_complete)
      ((sixFive_stackAppend_iff_appendable _ _ root.stableInv).mp chain)
    have cell0 : r 4 0 = .C := by rw [eq]; rfl
    have cell1 : r 3 1 = .C := by rw [eq]; rfl
    have cell2 : r 3 2 = .C := by rw [eq]; rfl
    have cell4 : r 4 4 = .N := by rw [eq]; rfl
    have hole : r 3 4 = .empty := by rw [eq]; rfl
    have split := split_of_witness_geometry65 root ⟨4,4,by decide,fun h => Role.noConfusion (cell4.symm.trans h),hole⟩
      (all_seams_live65 (live_cell65 cell0 (by decide)) (live_cell65 cell1 (by decide))
        (live_cell65 cell2 (by decide)) (live_cell65 cell4 (by decide)))
    exact witness6q5l_no_zero_pin ⟨r,split,.zero chain⟩

private theorem witness_no_root_one65 {r : Skeleton sixFive} (root : SixFiveRoot r)
    (tail : TailForm r witness6q5l 1) : False := by
  cases tail with
  | @step w k target before after =>
    cases before with
    | zero chain =>
      have good := (sixFive_stackAppend_preserves_stableInv root.stableInv chain).2.1
      have appended := (stackAppend_iff_appendable _ _ (sixFive_pin_K_of_A w good)).mp after
      have prep := (sixFive_stackAppend_iff_appendable _ _ root.stableInv).mp chain
      obtain ⟨_,_,_,outer⟩ := (witness65% witness6q5l_pin_source_columns) w good appended
      obtain ⟨crown,inner,_,noHigh,_⟩ := (witness65% witness6q5l_pin_source_seam) w good appended
      have foot4 : w 2 4 = .empty := (outer 4 (.inl rfl)).2 2 (by decide)
      have foot5 : w 2 5 = .empty := (outer 5 (.inr rfl)).2 2 (by decide)
      have keep : r 3 4 = .N := by
        apply (witness65% appendKeepsRow) prep 3 (by decide) 4 (outer 4 (.inl rfl)).1
        intro q h
        rcases cols65 q with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [crown] at h; contradiction
        · rw [(inner 1 (.inl rfl)).2] at h; contradiction
        · rw [(inner 2 (.inr rfl)).2] at h; contradiction
        · exact (noHigh h).elim
        · exact foot4
        · exact foot5
      have hole : r 2 4 = .empty := ((witness65% prefixRole) prep.1 2 4).elim (·.trans foot4) id
      have cell0 := stackAppend_crystal_source chain 3 0
        (sourcePin65 w 3 0 (by decide) (stackAppend_crystal_source after 4 0 rfl))
      have cell1 := stackAppend_crystal_source chain 2 1
        (sourcePin65 w 2 1 (by decide) (stackAppend_crystal_source after 3 1 rfl))
      have cell2 := stackAppend_crystal_source chain 2 2
        (sourcePin65 w 2 2 (by decide) (stackAppend_crystal_source after 3 2 rfl))
      have split := split_of_witness_geometry65 root ⟨3,4,by decide,fun h => Role.noConfusion (keep.symm.trans h),hole⟩
        (all_seams_live65 (live_cell65 cell0 (by decide)) (live_cell65 cell1 (by decide))
          (live_cell65 cell2 (by decide)) (live_cell65 keep (by decide)))
      exact witness6q5l_no_one_pin ⟨r,split,.step (.zero chain) after⟩

/-- The witness needs exactly two pins even when the root is any `SixFiveRoot`. -/
theorem witness6q5l_minimum_two :
    (∃ r, SixFiveRoot r ∧ SpatialMake r ∧ TailForm r witness6q5l 2) ∧
    ∀ k < 2, ¬ ∃ r, SixFiveRoot r ∧ SpatialMake r ∧ TailForm r witness6q5l k := by
  refine ⟨?_,?_⟩
  · have split := (witness65% witnessStart_split)
    have stable : Stable witness6q5lStart := (witness65% stableGrid) _ (by decide +kernel)
    have first : TailForm witness6q5lStart ((witness65% witnessMiddle)) 1 := by
      rw [← (witness65% witnessFirst_pin)]
      exact .step (.zero .refl) .refl
    have last : TailForm witness6q5lStart witness6q5l 2 := by
      rw [← (witness65% witnessSecond_pin)]
      exact .step first .refl
    exact ⟨_,root_of_stableSplit65 split stable,(witness65% witnessStart_made),last⟩
  · rintro k low ⟨r,root,_,tail⟩
    have cases : k = 0 ∨ k = 1 := by omega
    rcases cases with rfl | rfl
    · exact witness_no_root_zero65 root tail
    · exact witness_no_root_one65 root tail

/-- In the clean last slot, a replay reaching the raised input can append the original last arrivals. -/
theorem sixFive_threeTrace_finish_clean_last {r x first second third r' : Skeleton sixFive}
    (root : SixFiveRoot r) (trace : SixFiveThreeTrace r x first second third) (anchor : x 4 0 = .C)
    (clean : ¬ SixFiveLowSlot third 3) (newRoot : SixFiveRoot r')
    (replay : TailForm r' (fun z q => pinInput spatial third ⟨z.val,q⟩) 2) : TailForm r' x 2 := by
  have h := threePinFacts65 root trace anchor
  have madeFirst := stackAppend_preserves_spatialMake root.made_and_inv.1 trace.before
  have p1 := (threePinAnchor65 trace 0 anchor).2.2.1
  have madePinFirst : SpatialMake (pin spatial first) := .unary .pin madeFirst
    ⟨2,0,fun e => Role.noConfusion (p1.symm.trans e)⟩
  have secondRules := spatialMake_implies_A second (stackAppend_preserves_spatialMake madePinFirst trace.between)
  have kThird := stackAppend_preserves_K (sixFive_pin_K_of_A second secondRules) trace.middle
  have prior : TailForm r third 2 := .step (.step (.zero trace.before) trace.between) trace.middle
  have trim := sixFive_pin_low_arrivals prior root.made_and_inv.1 (controllable_stable third kThird) (by decide) clean
  have full (y : Skeleton sixFive) : prefixGrid y (fun _ => 5) = y := by
    funext z q
    exact ite_eq_left z.isLt
  rw [full,full] at trim
  have inputK := ((shift65% shiftTailRules) replay newRoot.stableInv.2.1).2 (by decide)
  have extra := (stackAppend_iff_appendable _ _ inputK).mpr (appendableDelta_trans trim h.after)
  exact (show TailForm r' x 2 from by
    cases replay with
    | step previous after =>
      have concat {a b d : Skeleton sixFive} (left : StackAppend a b) (right : StackAppend b d) : StackAppend a d := by
        induction right with
        | refl => exact left
        | step _ built live ih => exact .step ih built live
      exact .step previous (concat after extra))

local macro "bound65%" n:ident : term =>
  return Lean.mkIdent (Lean.Name.num `_private.TMAM.PinBoundFourFive 0 |>.str "TMAM" |>.str n.getId.toString)

private abbrev Fixed65 (a : Raw 6 Role) := (stationaryGroups (adhesionGroups a 5)).flatten

private theorem fixed_pair65 {a : Raw 6 Role} {p : Site 6} (hp : p ∈ Fixed65 a) :
    (p,p) ∈ settlement a 5 [] := by
  obtain ⟨g,hg,mem⟩ := List.mem_flatten.mp hp
  exact settlement_keeps_fixed a 5 [] hg mem

private theorem fixed_second_band65 {r y : Skeleton sixFive} (tail : TailForm r y 1) (rules : A y)
    (a : Raw 6 Role) (reads : ∀ p : Site 6, p.z < 4 → a p = pinInput spatial y p) :
    (∀ p ∈ occupied a 5, p.z < 3 → p ∈ Fixed65 a) ∧
    (∀ q, a ⟨3,q⟩ = .C → a ⟨2,q⟩ ≠ .empty) := by
  have raised (p : Site 6) (live : pinInput spatial y {p with z := p.z+1} ≠ .empty) :
      pinInput spatial y {p with z := p.z+1} = Grid.raw .empty y p ∧ ¬ pinDeletes y p :=
    by
      obtain ⟨z,q⟩ := p
      have fit : z < 4 := by
        by_cases h : z < 4
        · exact h
        · exact (live ((replay65% replay_pin_above_cap) y ⟨z+1,q⟩ (by change 5 ≤ z+1; omega))).elim
      have safe : ¬ pinDeletes y ⟨z,q⟩ := fun hit => live ((lift65% prelift_input_deleted) y z q fit hit)
      exact ⟨(lift65% prelift_input_keeps) y z q fit safe,safe⟩
  have crystal (z : Nat) (hz : z < 3) (q : Fin 6) (isC : a ⟨z+1,q⟩ = .C) :
      ∀ j ≤ z+1, (⟨j,q⟩ : Site 6) ∈ Fixed65 a := by
    have fits : z < 5 := by omega
    have small : (⟨z+1,q⟩ : Site 6).z < 4 := by change z+1 < 4; omega
    have pre : pinInput spatial y ⟨z+1,q⟩ ≠ .empty := fun h => Role.noConfusion (isC.symm.trans ((reads _ small).trans h))
    obtain ⟨value,safe⟩ := raised ⟨z,q⟩ pre
    have old := (rawCell65 y ⟨z,fits⟩ q).symm.trans (value.symm.trans ((reads _ small).symm.trans isC))
    exact (bound65% pin_low_crystal_stationary_in) tail rules ⟨z,fits⟩ q (by change z ≤ 2; omega) old
      (by change z+1 < 5; omega) safe a (fun p h => reads p (by change p.z ≤ z+1 at h; omega))
  refine ⟨?_,?_⟩
  · rintro ⟨z,q⟩ present lower
    have live := ((occupied_iff _ _ _).mp present).2
    cases z with
    | zero => exact (bound65% stationary_ground_site) a 5 q (by decide) live
    | succ z =>
      change z+1 < 3 at lower
      by_cases isC : a ⟨z+1,q⟩ = .C
      · exact crystal z (by omega) q isC _ (Nat.le_refl _)
      · have low : (⟨z+1,q⟩ : Site 6).z < 4 := by change z+1 < 4; omega
        have pre : pinInput spatial y ⟨z+1,q⟩ ≠ .empty := fun h => live ((reads _ low).trans h)
        obtain ⟨value,_⟩ := raised ⟨z,q⟩ pre
        have same : a ⟨z+1,q⟩ = Grid.raw .empty y ⟨z,q⟩ := (reads _ low).trans value
        exact (bound65% pin_clock_stationary_in) tail (by decide) ⟨z,q⟩ (by change z ≤ 1; omega)
          (fun h => live (same.trans h)) (fun h => isC (same.trans h)) a (fun p h => reads p (by omega))
  · intro q h empty
    obtain ⟨g,hg,mem⟩ := List.mem_flatten.mp (crystal 2 (by decide) q h 2 (by decide))
    exact ((occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ (stationaryGroups_subset _ hg) mem)).2 empty

private theorem low_landing_agrees65 {a b : Raw 6 Role}
    (reads : ∀ p : Site 6, p.z < 4 → a p = b p)
    (fixedA : ∀ p ∈ occupied a 5, p.z < 3 → p ∈ Fixed65 a)
    (fixedB : ∀ p ∈ occupied b 5, p.z < 3 → p ∈ Fixed65 b)
    (footA : ∀ q, a ⟨3,q⟩ = .C → a ⟨2,q⟩ ≠ .empty)
    (footB : ∀ q, b ⟨3,q⟩ = .C → b ⟨2,q⟩ ≠ .empty)
    {d s : Site 6} (low : s.z < 4) (pair : (d,s) ∈ settlement a 5 []) :
    (d,s) ∈ settlement b 5 [] := by
  have alive := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ pair)).2
  have liveB : s ∈ occupied b 5 := (occupied_iff _ _ _).mpr ⟨by omega,reads s low ▸ alive⟩
  by_cases short : s.z < 3
  · have e := settlement_unique_destination a 5 [] pair
      (fixed_pair65 (fixedA s (settlement_preserves_occupied_source _ _ pair) short))
    rw [e]
    exact fixed_pair65 (fixedB s liveB short)
  have row : s.z = 3 := by omega
  have eq : s = ⟨3,s.q⟩ := by cases s; rw [Site.mk.injEq]; exact ⟨row,rfl⟩
  rw [eq] at pair liveB ⊢
  let p : Site 6 := ⟨3,s.q⟩
  obtain ⟨e,h⟩ : ∃ e, (e,p) ∈ settlement b 5 [] := by
    by_cases crystal : b p = .C
    · have foot : (⟨2,p.q⟩ : Site 6) ∈ Fixed65 b :=
        fixedB _ ((occupied_iff _ _ _).mpr ⟨show 2 < 5 by decide,footB p.q crystal⟩) (show 2 < 3 by decide)
      exact ⟨p,fixed_pair65 (stationary_cell_above b 5 2 p.q foot liveB)⟩
    · exact settlement_noncrystal_origin b 5 [] liveB crystal (by simp)
  have fromA := sixFive_row_landing pair (show 0 < 3 by decide) fixedA footA
  have fromB := sixFive_row_landing h (show 0 < 3 by decide) fixedB footB
  have rowRead : occupiedRow a 5 3 = occupiedRow b 5 3 := by
    unfold occupiedRow occupied
    simp only [List.filter_filter]
    apply List.filter_congr
    intro t _
    by_cases atRow : t.z = 3
    · rw [reads _ (by omega)]
    · have miss : (t.z == 3) = false := beq_eq_false_iff_ne.mpr atRow
      simp [miss]
  have paths (q : Site 6) : ConnectedIn (occupiedRow a 5 3) (connected a) p q ↔
      ConnectedIn (occupiedRow b 5 3) (connected b) p q := by
    have band (t : Site 6) (mem : t ∈ occupiedRow a 5 3) : t.z < 4 := by
      have equal : t.z = 3 := beq_iff_eq.mp (List.mem_filter.mp mem).2
      omega
    have edge (v w : Site 6) (hv : v ∈ occupiedRow a 5 3) (hw : w ∈ occupiedRow a 5 3) :
        connected a v w = connected b v w := by
      simp only [connected,reads v (band v hv),reads w (band w hw)]
    rw [← rowRead]
    have swapEdge {f g : Site 6 → Site 6 → Bool} (h : ∀ v ∈ occupiedRow a 5 3,
        ∀ w ∈ occupiedRow a 5 3, f v w = g v w)
        (route : ConnectedIn (occupiedRow a 5 3) f p q) :
        ConnectedIn (occupiedRow a 5 3) g p q :=
      reaches_map _ _ _ _ _ _ id (fun _ hv => hv)
        (fun v hv w hw hit => h v hv w hw ▸ hit) (fun _ hv eq => .seed hv eq) route
    exact ⟨swapEdge (fun v hv w hw => edge v w hv hw),swapEdge (fun v hv w hw => (edge v w hv hw).symm)⟩
  have leA : d.z ≤ e.z := by
    rcases fromA.2 with zero | ⟨v,path,stop⟩
    · omega
    · have cap := settlement_nonascending _ _ _ pair
      have lower : d.z-1 < 3 := by change d.z ≤ 3 at cap; omega
      have hit := fromB.1 v ((paths v).mp path) (d.z-1) lower
        (fun blank => stop ((reads _ (by change d.z-1 < 4; omega)).trans blank))
      omega
  have leB : e.z ≤ d.z := by
    rcases fromB.2 with zero | ⟨v,path,stop⟩
    · omega
    · have cap := settlement_nonascending _ _ _ h
      have lower : e.z-1 < 3 := by change e.z ≤ 3 at cap; omega
      have hit := fromA.1 v ((paths v).mpr path) (e.z-1) lower
        (fun blank => stop ((reads _ (by change e.z-1 < 4; omega)).symm.trans blank))
      omega
  have same : d = e := by
    have col := (settlement_column _ _ _ pair).trans (settlement_column _ _ _ h).symm
    cases d; cases e; exact Site.mk.injEq .. |>.mpr ⟨Nat.le_antisymm leA leB,col⟩
  exact same.symm ▸ h

/-- The low origin pairs of a second pin depend only on its first four input rows. -/
theorem sixFive_second_pin_low_origins_congr {r y : Skeleton sixFive} (tail : TailForm r y 1) (rules : A y)
    (a : Raw 6 Role) (reads : ∀ p : Site 6, p.z < 4 → a p = pinInput spatial y p)
    {d s : Site 6} (low : s.z < 4) :
    (d,s) ∈ settlement a 5 [] ↔ (d,s) ∈ settlement (pinInput spatial y) 5 [] := by
  obtain ⟨fa,ca⟩ := fixed_second_band65 tail rules a reads
  obtain ⟨fb,cb⟩ := fixed_second_band65 tail rules (pinInput spatial y) (fun _ _ => rfl)
  exact ⟨low_landing_agrees65 reads fa fb ca cb low,
    low_landing_agrees65 (fun p h => (reads p h).symm) fb fa cb ca low⟩

private theorem replay_low_band_append65 (a b : Raw 6 Role) (reads : ∀ p : Site 6, p.z < 4 → a p = b p)
    (paired : ∀ {d s : Site 6}, s.z < 4 → ((d,s) ∈ settlement a 5 [] ↔ (d,s) ∈ settlement b 5 []))
    (topFixed : ∀ p : Site 6, p.z = 4 → a p ≠ .empty → p ∈ Fixed65 a) :
    AppendableDelta (prefixGrid (collapse sixFive .empty id a 5 []) (fun _ => 4))
      (prefixGrid (collapse sixFive .empty id b 5 []) (fun _ => 4)) := by
  let D := prefixGrid (collapse sixFive .empty id a 5 []) (fun _ => 4)
  let T := prefixGrid (collapse sixFive .empty id b 5 []) (fun _ => 4)
  let delta := deltaRaw D T
  have clip (raw : Raw 6 Role) (p : Site 6) (low : p.z < 4) :
      Grid.raw .empty (prefixGrid (collapse sixFive .empty id raw 5 []) (fun _ => 4)) p =
        Grid.raw .empty (collapse sixFive .empty id raw 5 []) p := by
    have fit : p.z < 5 := by omega
    simp [Grid.raw,prefixGrid,fit,low]
  have band (raw : Raw 6 Role) {p : Site 6}
      (live : Grid.raw .empty (prefixGrid (collapse sixFive .empty id raw 5 []) (fun _ => 4)) p ≠ .empty) : p.z < 4 := by
    by_cases h : p.z < 4
    · exact h
    · exact (live (by simp [Grid.raw,prefixGrid,h])).elim
  have old {d : Site 6} (live : Grid.raw .empty D d ≠ .empty) :
      ∃ s, s.z < 4 ∧ (d,s) ∈ settlement b 5 [] ∧ Grid.raw .empty D d = b s := by
    have low := band a live
    have fit : d.z < 5 := by omega
    obtain ⟨s,origin⟩ := collapse_has_origin sixFive a 5 ((occupied_iff _ _ _).mpr ⟨fit,by rwa [← clip a d low]⟩)
    obtain ⟨inside,present⟩ := (occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ origin)
    have earlier : s.z < 4 := by
      by_cases h : s.z < 4
      · exact h
      · have same := settlement_unique_destination _ _ _ origin (fixed_pair65 (topFixed s (by omega) present))
        have := congrArg Site.z same
        omega
    exact ⟨s,earlier,(paired earlier).mp origin,(clip a d low).trans
      ((collapse_read_origin sixFive a 5 origin fit).2.trans (reads s earlier))⟩
  have arrived {d : Site 6} (vacant : Grid.raw .empty D d = .empty) (live : Grid.raw .empty T d ≠ .empty) :
      ∃ s, s.z = 4 ∧ (d,s) ∈ settlement b 5 [] := by
    have low := band b live
    have fit : d.z < 5 := by omega
    obtain ⟨s,entry⟩ := collapse_has_origin sixFive b 5 ((occupied_iff _ _ _).mpr ⟨fit,by rwa [← clip b d low]⟩)
    obtain ⟨inside,present⟩ := (occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ entry)
    refine ⟨s,?_,entry⟩
    by_cases early : s.z < 4
    · have value := (clip a d low).trans (collapse_read_origin sixFive a 5 ((paired early).mpr entry) (by omega)).2
      exact (present ((reads s early).symm.trans (value.symm.trans vacant))).elim
    · omega
  have pref : ColumnPrefix D T := by
    apply (bound65% columnPrefix_of_arrivals)
    · intro z q live
      have rawLive : Grid.raw .empty D ⟨z.val,q⟩ ≠ .empty := fun h => live ((rawCell65 D z q).symm.trans h)
      obtain ⟨s,_,entry,read⟩ := old rawLive
      have low := band a rawLive
      exact (rawCell65 T z q).symm.trans ((clip b _ low).trans ((collapse_read_origin sixFive b 5 entry z.isLt).2.trans
        (read.symm.trans (rawCell65 D z q))))
    · intro z q hit gap
      have crystal := (rawCell65 T z q).trans hit
      have live : Grid.raw .empty T ⟨z.val,q⟩ ≠ .empty := fun h => Role.noConfusion (crystal.symm.trans h)
      obtain ⟨s,high,entry⟩ := arrived ((rawCell65 D z q).trans gap) live
      have value := (clip b _ (band b live)).trans (collapse_read_origin sixFive b 5 entry z.isLt).2
      have same := settlement_crystal_fixed b 5 [] entry (value.symm.trans crystal)
      have level := congrArg Site.z same
      have low : z.val < 4 := band b live
      change z.val = s.z at level
      omega
    · intro z w q empty live prior
      obtain ⟨s,high,entry⟩ := arrived ((rawCell65 D z q).trans empty)
        (fun h => live ((rawCell65 T z q).symm.trans h))
      obtain ⟨t,lower,previous,_⟩ := old (fun h => prior ((rawCell65 D w q).symm.trans h))
      have colOld : q = t.q := settlement_column b 5 [] previous
      have colNew : q = s.q := settlement_column b 5 [] entry
      exact settlement_ordered b 5 [] _ previous _ entry (colOld.symm.trans colNew) (show t.z < s.z by omega)
  refine ⟨pref,columnPrefix_delta_crystal_free pref,?_⟩
  intro g hg
  obtain ⟨d,hd⟩ := adhesionGroup_has_site delta 5 hg
  by_cases ground : d.z = 0
  · exact ⟨d,hd,.inl ground⟩
  obtain ⟨fit,active⟩ := (occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ hg hd)
  change deltaRaw D T d ≠ .empty at active
  have empty : Grid.raw .empty D d = .empty := by
    by_cases h : Grid.raw .empty D d = .empty
    · exact h
    · exact (active (by simp [deltaRaw,h])).elim
  have live : Grid.raw .empty T d ≠ .empty := fun h => active (by simp [deltaRaw,h])
  have low := band b live
  obtain ⟨s,high,entry⟩ := arrived empty live
  obtain ⟨u,v,path,⟨origin,hv⟩,same,col,below⟩ := sixFive_landed_block_support (view := delta) entry
    (Nat.pos_of_ne_zero ground) (by omega) fit (by
      intro p q pair pd qs
      have lower : p.z < 4 := pd ▸ low
      have vacant : Grid.raw .empty D p = .empty := by
        by_cases h : Grid.raw .empty D p = .empty
        · exact h
        · obtain ⟨t,ts,previous,_⟩ := old h
          have level := congrArg Site.z (settlement_unique_origin b 5 [] pair previous)
          omega
      change (if Grid.raw .empty D p = .empty then Grid.raw .empty T p else .empty) = b q
      rw [ite_eq_left vacant]
      exact (clip b p lower).trans (collapse_read_origin sixFive b 5 pair (by omega)).2)
  have member := adhesionGroups_closed delta 5 hg hd
    (connectedIn_symm (fun p q h => connected_symmetric delta p q ▸ h) path)
  have atV : ({u with z := u.z-1} : Site 6) = v := by
    have low : u.z - 1 = v.z := by omega
    cases u; cases v; exact Site.mk.injEq .. |>.mpr ⟨low,col⟩
  refine ⟨u,member,.inr ?_⟩
  change Grid.raw .empty (prefixGrid (collapse sixFive .empty id b 5 []) (fun _ => 4)) _ ≠ .empty
  rw [atV,clip b v (by omega)]
  exact ((occupied_iff _ _ _).mp (collapse_read_origin sixFive b 5 hv (by omega)).1).2

private def middleTower65 (second third : Skeleton sixFive) (q : Fin 6) : Nat :=
  if pinDeletes second ⟨2,q⟩ then 4 else if lastTower65 third q then 3 else 0

private theorem middle_tower_agreement65 {second : Skeleton sixFive} {tower : Fin 6 → Nat}
    (tall : ∀ q, 4 ≤ tower q ↔ pinDeletes second ⟨2,q⟩)
    (foot : ∀ q, 3 ≤ tower q → second 2 q = .C) {p : Site 6} (low : p.z < 3) :
    pinDeletes (framed65 second 3 tower) p ↔ pinDeletes second p := by
  let w := framed65 second 3 tower
  let raw := Grid.raw .empty second
  let copy := Grid.raw .empty w
  let project (p : Site 6) : Site 6 := ⟨min p.z 2,p.q⟩
  have reads (p : Site 6) (fit : p.z < 5) : copy p =
      if p.z < 3 then raw p else if p.z ≤ tower p.q then .C else .empty := by
    simp [w,raw,copy,framed65,Grid.raw,fit]
  have mapC (p : Site 6) (fit : p.z < 5) (h : copy p = .C) : raw (project p) = .C := by
    rw [reads p fit] at h
    by_cases below : p.z < 3
    · have eq : project p = p := by
        have bound : p.z ≤ 2 := by omega
        exact Site.mk.injEq .. |>.mpr ⟨Nat.min_eq_left bound,rfl⟩
      rw [eq]; exact (ite_eq_left below).symm.trans h
    · have height : p.z ≤ tower p.q := by
        rw [ite_eq_right below] at h
        split at h
        · assumption
        · contradiction
      have eq : min p.z 2 = 2 := by omega
      change raw ⟨min p.z 2,p.q⟩ = .C
      rw [eq]
      exact ((rawCell65 second 2 p.q).trans (foot p.q (by omega)))
  constructor
  · rintro ⟨g,hg,mem⟩
    obtain ⟨part,trigger⟩ := List.mem_filter.mp hg
    obtain ⟨z,hz,atTop⟩ := List.any_eq_true.mp trigger
    have z4 : z.z = 4 := beq_iff_eq.mp atTop
    have topC := fusionGroups_sites_crystal copy 5 part hz
    have high : 4 ≤ tower z.q := by
      rw [reads z (by omega),z4] at topC
      rw [ite_eq_right (show ¬ (4 : Nat) < 3 by decide)] at topC
      split at topC
      · assumption
      · contradiction
    have marked : pinDeletes second (project z) := by
      have eq : project z = ⟨2,z.q⟩ := by simp [project,z4]
      exact eq.symm ▸ (tall z.q).mp high
    have path := (replay65% replay_fusion_path) copy part mem hz
    have transfer {u : Site 6} (route : ConnectedIn ((sites 6 5).filter fun p => copy p == .C) (fused copy) u z) :
        pinDeletes second (project u) := by
      unfold ConnectedIn at route
      induction route with
      | seed _ equal => exact (of_decide_eq_true equal).symm ▸ marked
      | @step u v hu edge rest ih =>
        obtain ⟨uFit,uC⟩ := (replay65% replay_crystal_domain) hu
        obtain ⟨vFit,vC⟩ := (replay65% replay_crystal_domain) (reaches_domain rest)
        have cu := mapC u uFit uC
        have cv := mapC v vFit vC
        rcases (show u.z = v.z ∧ ringAdjacent u.q v.q = true ∨
            u.q = v.q ∧ (u.z+1 = v.z ∨ v.z+1 = u.z) by
          simp only [fused,connected,uC,vC,beq_self_eq_true,Bool.true_and,bne_iff_ne,
            Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at edge
          exact edge.elim Or.inr (fun h => .inl ⟨h.1.2,h.2⟩)) with ⟨row,near⟩ | ⟨col,step⟩
        · have bond : fused raw (project u) (project v) = true := by
            simp only [fused,connected,cu,cv]
            simp [project,row,near]
          exact (replay65% replay_deletes_along) (show (project u).z < 5 from by dsimp [project]; omega) bond ih
        · by_cases same : min u.z 2 = min v.z 2
          · have eq : project u = project v := Site.mk.injEq .. |>.mpr ⟨same,col⟩
            exact eq.symm ▸ ih
          · have rows : min u.z 2 + 1 = min v.z 2 ∨ min v.z 2 + 1 = min u.z 2 := by omega
            have bond : fused raw (project u) (project v) = true := by
              simp only [fused,connected,cu,cv]
              rcases rows with eq | eq <;> simp [project,col,eq]
            exact (replay65% replay_deletes_along) (show (project u).z < 5 from by dsimp [project]; omega) bond ih
    have eq : project p = p := by
        have bound : p.z ≤ 2 := by omega
        exact Site.mk.injEq .. |>.mpr ⟨Nat.min_eq_left bound,rfl⟩
    exact eq ▸ transfer path
  · rintro ⟨g,hg,mem⟩
    obtain ⟨part,trigger⟩ := List.mem_filter.mp hg
    obtain ⟨z,hz,atTop⟩ := List.any_eq_true.mp trigger
    have z4 : z.z = 4 := beq_iff_eq.mp atTop
    have path := (replay65% replay_fusion_path) raw part mem hz
    clear hz
    unfold ConnectedIn at path
    induction path with
    | seed _ equal => have eq := congrArg Site.z (of_decide_eq_true equal); omega
    | @step u v hu edge rest ih =>
      obtain ⟨uFit,uC⟩ := (replay65% replay_crystal_domain) hu
      have vFit := ((replay65% replay_crystal_domain) (reaches_domain rest)).1
      have nextMem := fusionGroups_closed_at_edge raw 5 part mem vFit (fused_symmetric raw _ _ ▸ edge)
      by_cases lower : v.z < 3
      · have bond : fused copy u v = true := by
          have aa := (reads u uFit).trans (ite_eq_left low)
          have bb := (reads v vFit).trans (ite_eq_left lower)
          simpa only [fused,connected,aa,bb] using edge
        exact (replay65% replay_deletes_along) uFit bond (ih lower nextMem)
      · obtain ⟨rise,col⟩ := (replay65% replay_fused_up) edge (by omega)
        have row : u.z = 2 := by omega
        have eq : u = ⟨2,u.q⟩ := by cases u; exact Site.mk.injEq .. |>.mpr ⟨row,rfl⟩
        have marked : pinDeletes second ⟨2,u.q⟩ := ⟨g,hg,eq ▸ mem⟩
        have height := (tall u.q).mpr marked
        have c3 : copy ⟨3,u.q⟩ = .C := (reads _ (show 3 < 5 by decide)).trans
          ((ite_eq_right (show ¬ 3 < 3 by decide)).trans (ite_eq_left (show 3 ≤ tower u.q by omega)))
        have c4 : copy ⟨4,u.q⟩ = .C := (reads _ (show 4 < 5 by decide)).trans
          ((ite_eq_right (show ¬ 4 < 3 by decide)).trans (ite_eq_left height))
        have c2 : copy ⟨2,u.q⟩ = .C := (reads _ (show 2 < 5 by decide)).trans
          ((ite_eq_left (show 2 < 3 by decide)).trans (eq ▸ uC))
        have del3 := (replay65% replay_deletes_along) (show 3 < 5 by decide)
          ((replay65% replay_fused_vertical) copy 3 u.q c3 c4) ((replay65% replay_top_deleted) u.q c4)
        exact eq.symm ▸ (replay65% replay_deletes_along) (show 2 < 5 by decide)
          ((replay65% replay_fused_vertical) copy 2 u.q c2 c3) del3

/-- Prelift a clean first slot. The middle pin deletes its own towers and raises the final triggers. -/
theorem sixFive_threeTrace_reduce_clean_first {r x first second third : Skeleton sixFive}
    (root : SixFiveRoot r) (trace : SixFiveThreeTrace r x first second third) (anchor : x 4 0 = .C)
    (clean : ¬ SixFiveLowSlot first 1) : ∃ r', SixFiveRoot r' ∧ SpatialMake r' ∧ TailForm r' x 2 := by
  let tower := middleTower65 second third
  let high : Fin 6 → Nat := fun q => if lastTower65 third q then 4 else 0
  let w := framed65 second 3 tower
  let a := pinInput spatial w
  let b := pinInput spatial second
  have facts := threePinFacts65 root trace anchor
  have lastFoot (q : Fin 6) (mark : lastTower65 third q) : third 3 q = .C :=
    (rawCell65 third 3 q).symm.trans ((lift65% prelift_deleted_role) mark)
  have carry (q : Fin 6) (mark : lastTower65 third q) : second 2 q = .C ∧ ¬ pinDeletes second ⟨2,q⟩ := by
    have c := stackAppend_crystal_source trace.middle 3 q (lastFoot q mark)
    obtain ⟨_,role,kept⟩ := pin_crystal_origin_unbroken second ⟨3,q⟩ (show 3 < 5 by decide) ((rawCell65 _ 3 q).trans c)
    exact ⟨(rawCell65 second 2 q).symm.trans role,fun ⟨g,hg,hp⟩ => kept g hg hp⟩
  have towerFoot (q : Fin 6) (size : 3 ≤ tower q) : second 2 q = .C := by
    by_cases d : pinDeletes second ⟨2,q⟩
    · exact (rawCell65 second 2 q).symm.trans ((lift65% prelift_deleted_role) d)
    · have kept : lastTower65 third q := by by_cases h : lastTower65 third q <;> simp [tower,middleTower65,d,h] at size ⊢
      exact (carry q kept).1
  have tall (q : Fin 6) : 4 ≤ tower q ↔ pinDeletes second ⟨2,q⟩ := by
    by_cases hit : pinDeletes second ⟨2,q⟩ <;> by_cases keep : lastTower65 third q <;> simp [tower,middleTower65,hit,keep]
  have rawRead (p : Site 6) (fit : p.z < 5) : Grid.raw .empty w p =
      if p.z < 3 then Grid.raw .empty second p else if p.z ≤ tower p.q then .C else .empty := by
    simp [w,framed65,Grid.raw,fit]
  have agrees (p : Site 6) (low : p.z < 4) : a p = b p := by
    obtain ⟨z,q⟩ := p
    cases z with
    | zero => rfl
    | succ z =>
      have small : z < 3 := by change z+1 < 4 at low; omega
      have band : (⟨z,q⟩ : Site 6).z < 3 := small
      have eq := (rawRead ⟨z,q⟩ (by change z < 5; omega)).trans (ite_eq_left band)
      have h := middle_tower_agreement65 tall towerFoot band
      by_cases lost : pinDeletes second ⟨z,q⟩
      · exact ((lift65% prelift_input_deleted) w z q (by omega) (h.mpr lost)).trans
          ((lift65% prelift_input_deleted) second z q (by omega) lost).symm
      · exact ((lift65% prelift_input_keeps) w z q (by omega) (fun hit => lost (h.mp hit))).trans
          (eq.trans ((lift65% prelift_input_keeps) second z q (by omega) lost).symm)
  have atTop (q : Fin 6) : a ⟨4,q⟩ = if lastTower65 third q then .C else .empty := by
    by_cases d : pinDeletes second ⟨2,q⟩
    · have h := (tall q).mpr d
      have mark : ¬ lastTower65 third q := fun m => (carry q m).2 d
      have c3 : Grid.raw .empty w ⟨3,q⟩ = .C := (rawRead _ (show 3 < 5 by decide)).trans
        ((ite_eq_right (show ¬ 3 < 3 by decide)).trans (ite_eq_left (show 3 ≤ tower q by omega)))
      have c4 : Grid.raw .empty w ⟨4,q⟩ = .C := (rawRead _ (show 4 < 5 by decide)).trans
        ((ite_eq_right (show ¬ 4 < 3 by decide)).trans (ite_eq_left h))
      have gone := (replay65% replay_deletes_along) (show 3 < 5 by decide)
        ((replay65% replay_fused_vertical) _ 3 q c3 c4) ((replay65% replay_top_deleted) q c4)
      exact ((lift65% prelift_input_deleted) w 3 q (by decide) gone).trans (ite_eq_right mark).symm
    · by_cases mark : lastTower65 third q
      · have c3 : Grid.raw .empty w ⟨3,q⟩ = .C := by
          rw [rawRead _ (show 3 < 5 by decide)]
          change (if 3 ≤ tower q then Role.C else .empty) = .C
          simp [tower,middleTower65,d,mark]
        have c2 : Grid.raw .empty w ⟨2,q⟩ = .C := (rawRead _ (show 2 < 5 by decide)).trans
          ((ite_eq_left (show 2 < 3 by decide)).trans ((rawCell65 second 2 q).trans (carry q mark).1))
        have no : ¬ pinDeletes w ⟨3,q⟩ := fun h => d ((middle_tower_agreement65 tall towerFoot
          (show (⟨2,q⟩ : Site 6).z < 3 from by change 2 < 3; decide)).mp ((replay65% replay_deletes_along) (show 2 < 5 by decide)
            ((replay65% replay_fused_vertical) _ 2 q c2 c3) h))
        exact ((lift65% prelift_input_keeps) w 3 q (by decide) no).trans (c3.trans (ite_eq_left mark).symm)
      · have c3 : Grid.raw .empty w ⟨3,q⟩ = .empty := by
          rw [rawRead _ (show 3 < 5 by decide)]
          change (if 3 ≤ tower q then Role.C else .empty) = .empty
          simp [tower,middleTower65,d,mark]
        by_cases lost : pinDeletes w ⟨3,q⟩
        · exact ((lift65% prelift_input_deleted) w 3 q (by decide) lost).trans (ite_eq_right mark).symm
        · exact ((lift65% prelift_input_keeps) w 3 q (by decide) lost).trans (c3.trans (ite_eq_right mark).symm)
  obtain ⟨r',rRoot,before⟩ := prelift_clean_start65 root trace.before trace.between
    (threePinAnchor65 trace 0 anchor).2.1 clean tower towerFoot
  have ready : SixFiveStableInv w := sixFive_stackAppend_preserves_stableInv rRoot.stableInv before
  have oldTail : TailForm r second 1 := .step (.zero trace.before) trace.between
  have secondRules := ((shift65% shiftTailRules) oldTail root.stableInv.2.1).1
  obtain ⟨fixed,foot⟩ := fixed_second_band65 oldTail secondRules a agrees
  have topFixed (p : Site 6) (row : p.z = 4) (present : a p ≠ .empty) : p ∈ Fixed65 a := by
    have eq : p = ⟨4,p.q⟩ := by cases p; exact Site.mk.injEq .. |>.mpr ⟨row,rfl⟩
    have mark : lastTower65 third p.q := by
      by_cases h : lastTower65 third p.q
      · exact h
      · exact (present (eq.symm ▸ ((atTop p.q).trans (ite_eq_right h)))).elim
    have role := (agrees ⟨3,p.q⟩ (show 3 < 4 by decide)).trans
      (((lift65% prelift_input_keeps) second 2 p.q (by decide) (carry p.q mark).2).trans
        ((rawCell65 second 2 p.q).trans (carry p.q mark).1))
    have f2 := fixed ⟨2,p.q⟩ ((occupied_iff _ _ _).mpr ⟨show 2 < 5 by decide,foot p.q role⟩) (show 2 < 3 by decide)
    have f3 := stationary_cell_above a 5 2 p.q f2 ((occupied_iff _ _ _).mpr
      ⟨show 3 < 5 by decide,fun h => Role.noConfusion (role.symm.trans h)⟩)
    exact eq.symm ▸ stationary_cell_above a 5 3 p.q f3 ((occupied_iff _ _ _).mpr ⟨show 4 < 5 by decide,eq ▸ present⟩)
  have low := replay_low_band_append65 a b agrees (sixFive_second_pin_low_origins_congr oldTail secondRules a agrees) topFixed
  have topOutput (q : Fin 6) : pin spatial w 4 q = a ⟨4,q⟩ := by
    by_cases live : a ⟨4,q⟩ ≠ .empty
    · have pair := fixed_pair65 (topFixed ⟨4,q⟩ rfl live)
      exact (rawCell65 (pin spatial w) 4 q).symm.trans (collapse_read_origin sixFive a 5 pair (show 4 < 5 by decide)).2
    · have blank : pin spatial w 4 q = .empty := by
        apply Classical.byContradiction
        intro nonempty
        obtain ⟨s,pair⟩ := collapse_has_origin sixFive a 5 ((occupied_iff _ _ _).mpr
          ⟨show 4 < 5 by decide,fun h => nonempty ((rawCell65 _ 4 q).symm.trans h)⟩)
        obtain ⟨inside,material⟩ := (occupied_iff _ _ _).mp (settlement_preserves_occupied_source _ _ pair)
        have lower : 4 ≤ s.z := settlement_nonascending _ _ _ pair
        have col : q = s.q := settlement_column _ _ _ pair
        have level : s.z = 4 := by omega
        have eq : s = ⟨4,q⟩ := by cases s; exact Site.mk.injEq .. |>.mpr ⟨level,col.symm⟩
        exact live (by rwa [← eq] )
      exact blank.trans (Classical.not_not.mp live).symm
  have frame := frame_append65 4 high (appendableDelta_trans low (appendableDelta_truncate facts.middle 4)) (by
    intro q above
    have mark : lastTower65 third q := by by_cases h : lastTower65 third q <;> simp [high,h] at above ⊢
    exact ⟨3,rfl,lastFoot q mark⟩)
  have finish : framed65 (prefixGrid (pin spatial w) (fun _ => 4)) 4 high = pin spatial w := by
    funext z q
    by_cases lowRow : z.val < 4
    · simp only [framed65, prefixGrid, ite_eq_left lowRow]
    · have eq : z = 4 := Fin.ext (by have fit : z.val < 5 := z.isLt; change z.val = 4; omega)
      subst z
      rw [topOutput,atTop]
      change (if 4 ≤ high q then Role.C else .empty) = _
      by_cases h : lastTower65 third q <;> simp [high,h]
  have erase : framed65 (prefixGrid third (fun _ => 4)) 4 high = framed65 third 4 high := by
    funext z q
    by_cases h : z.val < 4 <;> simp [framed65,prefixGrid,h]
  change AppendableDelta (framed65 (prefixGrid (pin spatial w) (fun _ => 4)) 4 high)
    (framed65 (prefixGrid third (fun _ => 4)) 4 high) at frame
  rw [finish,erase] at frame
  have replay : TailForm r' (framed65 third 4 high) 1 := .step (.zero before)
    ((stackAppend_iff_appendable _ _ (sixFive_pin_K_of_A w ready.2.1)).mpr frame)
  have last : pin spatial (framed65 third 4 high) = pin spatial third := last_frame_pin65 third
  exact ⟨r',rRoot,rRoot.made_and_inv.1,.step replay (last.symm ▸ trace.after)⟩

/-- The raised middle input, capped by the triggers that must be present for the final pin. -/
def sixFive_middleReplayInput (second third : Skeleton sixFive) : Skeleton sixFive :=
  framed65 (fun z q => pinInput spatial second ⟨z.val,q⟩) 4 (fun q => if lastTower65 third q then 4 else 0)

/-- With the capped middle input prepared, a clean second slot only contributes ordinary arrivals. -/
theorem sixFive_threeTrace_finish_clean_second {r x first second third r' : Skeleton sixFive}
    (root : SixFiveRoot r) (trace : SixFiveThreeTrace r x first second third) (anchor : x 4 0 = .C)
    (clean : ¬ SixFiveLowSlot second 2) (newRoot : SixFiveRoot r')
    (replay : TailForm r' (sixFive_middleReplayInput second third) 1) : TailForm r' x 2 := by
  let high : Fin 6 → Nat := fun q => if lastTower65 third q then 4 else 0
  have facts := threePinFacts65 root trace anchor
  have prior : TailForm r second 1 := .step (.zero trace.before) trace.between
  have rules := ((shift65% shiftTailRules) (.zero trace.before) root.stableInv.2.1).1
  have controls := stackAppend_preserves_K (sixFive_pin_K_of_A first rules) trace.between
  have arrivals := sixFive_pin_low_arrivals prior root.made_and_inv.1 (controllable_stable second controls)
    (show 1 + 2 < 5 by decide) clean
  have frame := frame_append65 4 high (appendableDelta_trans arrivals (appendableDelta_truncate facts.middle 4)) (by
    intro q above
    have mark : lastTower65 third q := by by_cases h : lastTower65 third q <;> simp [high,h] at above ⊢
    exact ⟨3,rfl,(rawCell65 third 3 q).symm.trans ((lift65% prelift_deleted_role) mark)⟩)
  have uncap (y : Skeleton sixFive) : framed65 (prefixGrid y (fun _ => 4)) 4 high = framed65 y 4 high := by
    funext z q
    by_cases h : z.val < 4 <;> simp [framed65,prefixGrid,h]
  rw [uncap,uncap] at frame
  have inputK := ((shift65% shiftTailRules) replay newRoot.stableInv.2.1).2 (by decide)
  have extra := (stackAppend_iff_appendable _ _ inputK).mpr frame
  have more : TailForm r' (framed65 third 4 high) 1 := by
    cases replay with
    | step previous after =>
      have concat {a b d : Skeleton sixFive} (left : StackAppend a b) (right : StackAppend b d) : StackAppend a d := by
        induction right with
        | refl => exact left
        | step _ built live ih => exact .step ih built live
      exact .step previous (concat after extra)
  exact .step more ((last_frame_pin65 third).symm ▸ trace.after)

/-- The root and intermediate tail certificates still needed when the first slot deletes low crystals. -/
structure SixFiveThreePinReplays : Prop where
  cleanSecond : ∀ {r x first second third : Skeleton sixFive},
    SixFiveRoot r → SixFiveThreeTrace r x first second third → x 4 0 = .C →
    SixFiveLowSlot first 1 → ¬ SixFiveLowSlot second 2 →
    ∃ r', SixFiveRoot r' ∧ TailForm r' (sixFive_middleReplayInput second third) 1
  cleanLast : ∀ {r x first second third : Skeleton sixFive},
    SixFiveRoot r → SixFiveThreeTrace r x first second third → x 4 0 = .C →
    SixFiveLowSlot first 1 → SixFiveLowSlot second 2 → ¬ SixFiveLowSlot third 3 →
    ∃ r', SixFiveRoot r' ∧ TailForm r' (fun z q => pinInput spatial third ⟨z.val,q⟩) 2

/-- Rotate the row-four anchor to column zero and dispatch to the clean slot. -/
theorem six_5l_tail_pin_le_two_of_replays (replays : SixFiveThreePinReplays)
    (x : Skeleton sixFive) (made : SpatialMake x) (steady : Stable x) :
    ∃ r p, SixFiveRoot r ∧ SpatialMake r ∧ TailForm r x p ∧ p ≤ 2 := by
  obtain ⟨r,p,root,built,tail,limit,anchor⟩ := sixFive_tail_le_three_of_spatialMake x made steady
  by_cases short : p ≤ 2
  · exact ⟨r,p,root,built,tail,short⟩
  have eq : p = 3 := by omega
  subst p
  obtain ⟨q,top,_⟩ := anchor rfl
  let n := 6 - q.val
  let X := rotate x n
  have atZero : X 4 0 = .C := by
    have turn : ∀ q : Fin 6, unturnCol (c := sixFive) 0 (6 - q.val) = q := by decide
    change x 4 (unturnCol (c := sixFive) 0 n) = .C
    rw [turn q]
    exact top
  obtain ⟨first,second,third,trace⟩ := sixFive_three_trace ((replay65% replay_rotate_tail) tail n)
  have shifted := root.rotate n
  obtain ⟨r',root',_,reduced⟩ : ∃ r', SixFiveRoot r' ∧ SpatialMake r' ∧ TailForm r' X 2 := by
    by_cases early : SixFiveLowSlot first 1
    · by_cases middle : SixFiveLowSlot second 2
      · have slots := sixFive_three_trace_has_clean_slot trace atZero
        have clean := (slots.resolve_left (fun h => h early)).resolve_left (fun h => h middle)
        obtain ⟨start,valid,replay⟩ := replays.cleanLast shifted trace atZero early middle clean
        exact ⟨start,valid,valid.made_and_inv.1,sixFive_threeTrace_finish_clean_last shifted trace atZero clean valid replay⟩
      · obtain ⟨start,valid,replay⟩ := replays.cleanSecond shifted trace atZero early middle
        exact ⟨start,valid,valid.made_and_inv.1,sixFive_threeTrace_finish_clean_second shifted trace atZero middle valid replay⟩
    · exact sixFive_threeTrace_reduce_clean_first shifted trace atZero early
  let back := sixFive.n - n % sixFive.n
  have replay := (replay65% replay_rotate_tail) reduced back
  change TailForm (rotate r' back) (rotate (rotate x n) back) 2 at replay
  rw [rotate_cancel] at replay
  have ready := root'.rotate back
  exact ⟨_,2,ready,ready.made_and_inv.1,replay,Nat.le_refl _⟩

/-- The two-pin witness attains the bound once the intermediate replays are supplied. -/
theorem six_5l_tail_pin_exact_of_replays (replays : SixFiveThreePinReplays) :
    (∀ x : Skeleton sixFive, SpatialMake x → Stable x →
      ∃ r p, SixFiveRoot r ∧ SpatialMake r ∧ TailForm r x p ∧ p ≤ 2) ∧
    (∃ r, SixFiveRoot r ∧ SpatialMake r ∧ TailForm r witness6q5l 2) ∧
    ∀ p < 2, ¬ ∃ r, SixFiveRoot r ∧ SpatialMake r ∧ TailForm r witness6q5l p :=
  ⟨six_5l_tail_pin_le_two_of_replays replays,witness6q5l_minimum_two⟩

end
end TMAM
