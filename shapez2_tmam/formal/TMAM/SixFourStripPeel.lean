import TMAM.SixFourStripConstruction

namespace TMAM

private theorem unturn_is_reverse {c : Config} (q : Fin c.n) (s : Nat) :
    unturnCol q s = turnCol q (c.n - s % c.n) := by
  apply Fin.ext
  let t := s % c.n
  have fit : t < c.n := Nat.mod_lt _ c.widthPositive
  change (q.val + c.n - t) % c.n = (q.val + (c.n-t) % c.n) % c.n
  rw [Nat.add_sub_assoc (Nat.le_of_lt fit), Nat.add_mod q.val (c.n-t),
    Nat.add_mod q.val ((c.n-t)%c.n), Nat.mod_mod]

private theorem peel_rotate_make {c : Config} {x : Skeleton c} (made : SpatialMake x) (t : Nat) :
    SpatialMake (rotate x t) := by
  apply MakeWith.unary (.rotate t) made
  obtain ⟨z,q,live⟩ := made_nonempty made
  refine ⟨z,turnCol q t,?_⟩
  change x z (unturnCol (turnCol q t) t) ≠ .empty
  rwa [unturn_turn]

private theorem peel_rotate_stable {c : Config} {x : Skeleton c} (stable : Stable x) (t : Nat) :
    Stable (rotate x t) := by
  have eq := collapse_rotate (Grid.raw .empty x) (Grid.raw .empty (rotate x t)) c.H t (by
    intro p
    simp only [Grid.raw]
    split
    · rename_i fit
      change x ⟨p.z,fit⟩ (unturnCol (turnCol p.q t) t) = _
      rw [unturn_turn]
    · rfl)
  change rotate (spatialF x) t = spatialF (rotate x t) at eq
  rw [stable] at eq
  exact eq.symm

/-- The half of the ring starting at `start`, in the original column coordinates. -/
def stripWindowKeeps {c : Config} (start : Nat) (q : Fin c.n) : Bool :=
  Side.front.keeps (unturnCol q start)

/-- Project onto a half-width window in the original column coordinates. -/
def stripWindowMask {c : Config} (x : Skeleton c) (start : Nat) : Skeleton c :=
  fun z q => if stripWindowKeeps (c := c) start q then x z q else .empty

/-- A stable half-width window can be cut out if no input crystal is outside it. -/
theorem strip_make_window_mask {c : Config} (x : Skeleton c) (start : Nat) (made : SpatialMake x)
    (crystals : ∀ z q, x z q = .C → stripWindowKeeps (c := c) start q = true)
    (stable : Stable (stripWindowMask x start)) (live : NonemptyGrid spatial (stripWindowMask x start)) :
    SpatialMake (stripWindowMask x start) := by
  let inverse := c.n - start % c.n
  let masked := stripMask (rotate x inverse) .front
  have eq : rotate masked start = stripWindowMask x start := by
    funext z q
    change (if Side.front.keeps (unturnCol q start) then x z (unturnCol (unturnCol q start) inverse) else .empty) = _
    rw [unturn_is_reverse (c := c) q start]
    change (if Side.front.keeps (turnCol q inverse) then x z (unturnCol (turnCol q inverse) inverse) else .empty) = _
    rw [unturn_turn]
    simp only [stripWindowMask, stripWindowKeeps, unturn_is_reverse]
    rfl
  have noLost (z : Fin c.H) (q : Fin c.n) (crystal : rotate x inverse z q = .C) : Side.front.keeps q = true := by
    have crystal' := crystals z (unturnCol q inverse) crystal
    simp only [stripWindowKeeps, unturn_is_reverse (c := c) (unturnCol q inverse) start, ← show inverse = c.n - start % c.n from rfl,
      turn_unturn] at crystal'
    exact crystal'
  have maskedEq : rotate (stripWindowMask x start) inverse = masked := by
    rw [← eq, rotate_cancel]
  have maskStable : Stable masked := maskedEq ▸ peel_rotate_stable stable inverse
  have maskLive : NonemptyGrid spatial masked := by
    obtain ⟨z,q,h⟩ := live
    exact ⟨z,unturnCol q start, show rotate masked start z q ≠ .empty from eq.symm ▸ h⟩
  exact eq ▸ strip_make_stable_window x start made noLost maskStable maskLive

/-- A single column placed at a specified focus, with every other column empty. -/
def stripSingle {c : Config} (focus : Fin c.n) (profile : Fin c.H → Role) : Skeleton c :=
  fun z q => if q = focus then profile z else .empty

private theorem strip_solid_single {c : Config} (q : Fin c.n) (col : Fin c.H → Role)
    (solid : ∀ z : Fin c.H, 0 < z.val → col z ≠ .empty →
      col ⟨z.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ ≠ .empty) : G (stripSingle q col) := by
  apply solid_columns_grounded
  intro z r positive live
  by_cases hit : r = q
  · simpa [stripSingle,hit] using solid z positive (by simpa [stripSingle,hit] using live)
  · simp [stripSingle,hit] at live

private theorem strip_width_half (k : Nat) : (stripConfig k).n / 2 = k+2 := by
  change 2*(k+2)/2 = k+2
  omega

private theorem strip_kept_zero (k : Nat) (q : Fin (stripConfig k).n) :
    stripWindowKeeps (c := stripConfig k) 0 q = true ↔ q.val < k+2 := by
  have eq : unturnCol (c := stripConfig k) q 0 = q := by
    apply Fin.ext
    change (q.val + 2*(k+2) - 0 % (2*(k+2))) % (2*(k+2)) = q.val
    simp [Nat.mod_eq_of_lt q.isLt]
  simp [stripWindowKeeps,eq,Side.keeps]

private theorem strip_kept_last (k : Nat) (q : Fin (stripConfig k).n) :
    stripWindowKeeps (c := stripConfig k) (k+3) q = true ↔ q.val = 0 ∨ k+3 ≤ q.val := by
  let n := (stripConfig k).n
  have nEq : n = 2*(k+2) := rfl
  have startFit : k+3 < n := by omega
  change decide ((q.val + n - (k+3) % n) % n < n / 2) = true ↔ _
  rw [decide_eq_true_eq, show n / 2 = k+2 from strip_width_half k]
  rw [Nat.mod_eq_of_lt startFit]
  have qFit : q.val < n := q.isLt
  by_cases below : q.val < k+3
  · have fit : q.val+n-(k+3) < n := by omega
    rw [Nat.mod_eq_of_lt fit]
    omega
  · rw [show q.val+n-(k+3) = q.val-(k+3)+n by omega, Nat.add_mod_right]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

private theorem packed_single_zero (k : Nat) (col : Fin 4 → Role) (top : Fin 4)
    (packed : ∀ z, z.val ≤ top.val → col z = .N ∨ col z = .C)
    (above : ∀ z, top.val < z.val → col z = .empty) :
    SpatialMake (stripSingle (c := stripConfig k) 0 col) := by
  let x : Skeleton (stripConfig k) := fun z q =>
    if q = 0 then col z else if z.val ≤ top.val then .N else .empty
  let a := stripWindowMask x 0
  let b := stripWindowMask a (k+3)
  have rect : SpatialMake x := by
    apply strip_make_rectangular x top
    · intro z q h
      by_cases hit : q = 0
      · simpa [x,hit] using packed z h
      · exact Or.inl (by simp [x,hit,h])
    · intro z q h; simp [x,above z h, show ¬z.val ≤ top.val by omega]
  have focus (z : Fin 4) : a z 0 = col z := by
    have keeps := (strip_kept_zero k 0).mpr (by change 0 < k+2; omega)
    simp [a,stripWindowMask,keeps,x]
  have colLive : col 0 ≠ .empty := by
    rcases packed 0 (Nat.zero_le _) with normal | crystal
    · exact fun e => Role.noConfusion (normal.symm.trans e)
    · exact fun e => Role.noConfusion (crystal.symm.trans e)
  have xCrystal (z : Fin 4) (q : Fin (stripConfig k).n) (crystal : x z q = .C) : q = 0 := by
    by_cases hit : q = 0
    · exact hit
    · simp only [x,hit,ite_false] at crystal
      split at crystal <;> exact Role.noConfusion crystal
  have aGround : G a := by
    apply solid_columns_grounded
    intro z q pos live
    by_cases stop : stripWindowKeeps (c := stripConfig k) 0 q = true
    · have atZ : z.val ≤ top.val := by
        by_cases h : z.val ≤ top.val
        · exact h
        · simp [a,stripWindowMask,stop,x,h,above z (by omega)] at live
      have early : z.val-1 ≤ top.val := by omega
      by_cases hit : q = 0
      · rcases packed ⟨z.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ early with role | role <;>
          simp [a,stripWindowMask,x,hit,role,(strip_kept_zero k 0).mpr (by change 0 < k+2; omega)]
      · simp [a,stripWindowMask,stop,x,hit,early]
    · simp [a,stripWindowMask,stop] at live
  have madeA : SpatialMake a := strip_make_window_mask x 0 rect (fun z q crystal => by
    rw [xCrystal z q crystal]; exact (strip_kept_zero k 0).mpr (by change 0 < k+2; omega))
    (grounded_stable _ aGround) ⟨0,0,fun e => colLive ((focus 0).symm.trans e)⟩
  have bEq : b = stripSingle (c := stripConfig k) 0 col := by
    funext z q
    by_cases hit : q = 0
    · subst q
      have keeps := (strip_kept_last k 0).mpr (Or.inl rfl)
      simp [b,stripWindowMask,keeps,focus,stripSingle]
    · by_cases inFirst : q.val < k+2
      · have out : stripWindowKeeps (c := stripConfig k) (k+3) q = false := by
          cases active : stripWindowKeeps (c := stripConfig k) (k+3) q
          · rfl
          · rcases (strip_kept_last k q).mp active with zero | high
            · exact (hit (Fin.ext zero)).elim
            · omega
        simp [b,stripWindowMask,out,stripSingle,hit]
      · have out : stripWindowKeeps (c := stripConfig k) 0 q ≠ true := fun h => inFirst ((strip_kept_zero k q).mp h)
        simp [b,a,stripWindowMask,out,stripSingle,hit]
  have bGround : G b := by
    rw [bEq]
    apply strip_solid_single
    intro z pos live
    have within : z.val ≤ top.val := by
      by_cases low : z.val ≤ top.val
      · exact low
      · exact (live (above z (by omega))).elim
    have early : z.val-1 ≤ top.val := by omega
    rcases packed ⟨z.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ early with role | role <;> simp [role]
  have bLive : NonemptyGrid spatial b := by
    rw [bEq]
    exact ⟨0,0,colLive⟩
  have madeB := strip_make_window_mask a (k+3) madeA (fun z q crystal => by
    have atX : x z q = .C := by
      simp only [a,stripWindowMask] at crystal
      split at crystal
      · exact crystal
      · exact Role.noConfusion crystal
    rw [xCrystal z q atX]; exact (strip_kept_last k 0).mpr (Or.inl rfl))
    (grounded_stable _ bGround) bLive
  exact bEq ▸ madeB

/-- A contiguous ordinary/crystal column can be isolated at any quadrant of the ring. -/
theorem strip_make_tight_single (k : Nat) (focus : Fin (stripConfig k).n) (col : Fin 4 → Role) (top : Fin 4)
    (packed : ∀ z, z.val ≤ top.val → col z = .N ∨ col z = .C)
    (above : ∀ z, top.val < z.val → col z = .empty) :
    SpatialMake (stripSingle (c := stripConfig k) focus col) := by
  have made := peel_rotate_make (packed_single_zero k col top packed above) focus.val
  have zero : turnCol (c := stripConfig k) 0 focus.val = focus := by
    apply Fin.ext
    simp [turnCol,Nat.mod_eq_of_lt focus.isLt]
  have eq : rotate (stripSingle (c := stripConfig k) 0 col) focus.val = stripSingle (c := stripConfig k) focus col := by
    funext z q
    change (if unturnCol (c := stripConfig k) q focus.val = 0 then col z else .empty) = _
    have same : unturnCol (c := stripConfig k) q focus.val = 0 ↔ q = focus := by
      constructor
      · intro hit
        have value := congrArg (fun r => turnCol (c := stripConfig k) r focus.val) hit
        simpa [turn_unturn,zero] using value
      · intro hit
        exact (congrArg (fun r => unturnCol (c := stripConfig k) r focus.val) (hit.trans zero.symm)).trans
          (unturn_turn (c := stripConfig k) 0 focus.val)
    simp [stripSingle,same]
  exact eq ▸ made

private theorem strip_pin_single (k : Nat) (focus : Fin (stripConfig k).n) (col : Fin 4 → Role) (h : Nat)
    (pos : 0 < h) (room : h < 4) (packed : ∀ z, col z ≠ .empty ↔ z.val < h) :
    pin spatial (stripSingle focus col) = stripSingle focus (pinPrefix6 col 1) := by
  let x := stripSingle focus col
  let y := stripSingle focus (pinPrefix6 col 1)
  let raw := Grid.raw Role.empty x
  have top (q : Fin (stripConfig k).n) : x 3 q = .empty := by
    have blank : col 3 = .empty := by
      by_cases e : col 3 = .empty
      · exact e
      · have below := (packed 3).mp e; change 3 < h at below; omega
    simp [x,stripSingle,blank]
  have intact : pinBroken (stripConfig k) raw = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro g mem
    obtain ⟨p,hp,row⟩ := List.any_eq_true.mp (List.mem_filter.mp mem).2
    have atTop : p.z = 3 := beq_iff_eq.mp row
    have crystal := fusionGroups_sites_crystal raw 4 (List.mem_filter.mp mem).1 hp
    rcases p with ⟨z,q⟩
    change z = 3 at atTop
    subst z
    simp [raw,Grid.raw,top] at crystal
  have floor : col 0 ≠ .empty := (packed 0).mpr pos
  have input : pinInput spatial x = Grid.raw .empty y := by
    funext p
    rcases p with ⟨z,q⟩
    cases z with
    | zero =>
      by_cases center : q = focus <;> simp [x,y,stripSingle,pinInput,Grid.raw,spatial,center,floor,pinPrefix6]
    | succ z =>
      change (if z < 3 && !((pinBroken (stripConfig k) raw).any (·.contains ⟨z,q⟩)) then raw ⟨z,q⟩ else .empty) = _
      rw [intact]
      by_cases fits : z+1 < 4
      · have below : z < 4 := by omega
        have beforeTop : z < 3 := by omega
        simp [Grid.raw,y,raw,x,fits,below,beforeTop,stripSingle,pinPrefix6]
      · have past : ¬ z < 3 := by omega
        simp [Grid.raw,fits,past]
  have filled (z : Fin 4) : pinPrefix6 col 1 z ≠ .empty ↔ z.val < h+1 := by
    by_cases base : z.val < 1
    · simp [pinPrefix6,base,show z.val < h+1 by omega]
    · simp only [pinPrefix6,base,ite_false]
      rw [packed]
      change z.val-1 < h ↔ z.val < h+1
      omega
  change collapse (stripConfig k) .empty id (pinInput spatial x) 4 [] = y
  rw [input]
  apply grounded_stable _ (strip_solid_single focus (pinPrefix6 col 1) ?_)
  intro z _ live
  have fit := (filled z).mp live
  exact (filled _).mpr (by change z.val-1 < h+1; omega)

/-- A packed ordinary/crystal core can be raised over any ground-pin prefix that fits. -/
theorem strip_make_pinned_core (k : Nat) (focus : Fin (stripConfig k).n) (col : Fin 4 → Role) (h count : Nat)
    (pos : 0 < h) (fits : h+count ≤ 4)
    (core : ∀ z, z.val < h → col z = .N ∨ col z = .C) (above : ∀ z, h ≤ z.val → col z = .empty) :
    SpatialMake (stripSingle focus (pinPrefix6 col count)) := by
  have packed (z : Fin 4) : col z ≠ .empty ↔ z.val < h := by
    constructor
    · intro live
      by_cases inside : z.val < h
      · exact inside
      · exact (live (above z (by omega))).elim
    · intro inside; rcases core z inside with role | role <;> simp [role]
  induction count with
  | zero =>
    have eq : pinPrefix6 col 0 = col := by funext z; simp [pinPrefix6]
    rw [eq]
    let top : Fin 4 := ⟨h-1,by omega⟩
    exact strip_make_tight_single k focus col top
      (fun z under => core z (by change z.val ≤ h-1 at under; omega))
      (fun z high => above z (by change h-1 < z.val at high; omega))
  | succ count ih =>
    have inputMade := ih (by omega)
    have filled (z : Fin 4) : pinPrefix6 col count z ≠ .empty ↔ z.val < h+count := by
      by_cases base : z.val < count
      · simp [pinPrefix6,base,show z.val < h+count by omega]
      · simp only [pinPrefix6,base,ite_false]
        rw [packed]
        change z.val-count < h ↔ z.val < h+count
        omega
    have once := strip_pin_single k focus (pinPrefix6 col count) (h+count) (by omega) (by omega) filled
    have twice : pinPrefix6 (pinPrefix6 col count) 1 = pinPrefix6 col (count+1) := by
      funext z
      by_cases floor : z.val < 1
      · simp [pinPrefix6,floor,show z.val < count+1 by omega]
      · by_cases low : z.val < count+1
        · have below : z.val-1 < count := by omega
          simp [pinPrefix6,floor,low,below]
        · have high : ¬ z.val-1 < count := by omega
          simp [pinPrefix6,floor,low,high,Nat.sub_sub,Nat.add_comm]
    rw [twice] at once
    have live : NonemptyGrid spatial (stripSingle focus (pinPrefix6 col (count+1))) := by
      refine ⟨0,focus,?_⟩
      simp [stripSingle,spatial,pinPrefix6,show (0 : Nat) < count+1 by omega]
    have livePin : NonemptyGrid spatial (pin spatial (stripSingle focus (pinPrefix6 col count))) := by
      rw [once]; exact live
    have madePin : SpatialMake (pin spatial (stripSingle focus (pinPrefix6 col count))) :=
      .unary .pin inputMade livePin
    exact once ▸ madePin

private def stripCrystalCap (col : Fin 4 → Role) : Nat :=
  if col 3 = .C then 4 else if col 2 = .C then 3 else if col 1 = .C then 2 else if col 0 = .C then 1 else 0

private def stripPinCount (col : Fin 4 → Role) : Nat :=
  if col 0 ≠ .P then 0 else if col 1 ≠ .P then 1 else if col 2 ≠ .P then 2 else 3

private def stripDenseCore (col : Fin 4 → Role) (z : Fin 4) : Role :=
  if fit : z.val + stripPinCount col < 4 then
    if z.val + stripPinCount col < stripCrystalCap col then col ⟨z.val + stripPinCount col,fit⟩ else .empty
  else .empty

private abbrev StripCoreRules (col : Fin 4 → Role) : Prop :=
  let cap := stripCrystalCap col
  let pins := stripPinCount col
  let h := cap-pins
  let dense := stripDenseCore col
  0 < h ∧ h+pins ≤ 4 ∧
    (∀ z, z.val < h → dense z = .N ∨ dense z = .C) ∧
    (∀ z, h ≤ z.val → dense z = .empty) ∧
    (∀ z, pinPrefix6 dense pins z = if z.val < cap then col z else .empty) ∧
    (∀ z, col z = .C → z.val < cap)

private def fourRowColumn (a b c d : Role) (z : Fin 4) : Role :=
  match z.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

private def stripRole (j : Fin 4) : Role := fourRowColumn .empty .N .P .C j

private theorem stripRole_surj (r : Role) : ∃ j, stripRole j = r := by
  cases r
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨2,rfl⟩

private theorem packed_strip_core_rules (col : Fin 4 → Role)
    (good : admissible ((List.finRange 4).map col) = true)
    (solid : ∀ z : Fin 4, 0 < z.val → col z ≠ .empty →
      col ⟨z.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ ≠ .empty) :
    (∀ z, col z ≠ .C) ∨ StripCoreRules col := by
  have checked : ∀ a b c d : Fin 4,
      let f := fourRowColumn (stripRole a) (stripRole b) (stripRole c) (stripRole d)
      admissible ((List.finRange 4).map f) = true →
      (∀ z : Fin 4, 0 < z.val → f z ≠ .empty →
        f ⟨z.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ ≠ .empty) →
      (∀ z, f z ≠ .C) ∨ StripCoreRules f := by decide +kernel
  obtain ⟨a,ha⟩ := stripRole_surj (col 0)
  obtain ⟨b,hb⟩ := stripRole_surj (col 1)
  obtain ⟨c,hc⟩ := stripRole_surj (col 2)
  obtain ⟨d,hd⟩ := stripRole_surj (col 3)
  have eq : fourRowColumn (stripRole a) (stripRole b) (stripRole c) (stripRole d) = col := by
    funext z
    rcases (show ∀ w : Fin 4, w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 by decide) z with rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  have result := checked a b c d
  dsimp only at result
  rw [eq] at result
  exact result good solid

/-- A nonempty, supported rule-A column can be manufactured in isolation at any focus. -/
theorem strip_make_single_col (k : Nat) (focus : Fin (stripConfig k).n) (col : Fin 4 → Role)
    (good : admissible ((List.finRange 4).map col) = true) (live : ∃ z, col z ≠ .empty)
    (solid : ∀ z : Fin 4, 0 < z.val → col z ≠ .empty →
      col ⟨z.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ ≠ .empty) :
    SpatialMake (stripSingle focus col) := by
  let x := stripSingle focus col
  have grounded : G x := strip_solid_single focus col solid
  rcases packed_strip_core_rules col good solid with free | ⟨pos,fits,core,above,profileEq,retained⟩
  · apply (crystal_free_spatialMake_iff x ?_).mpr
    · obtain ⟨z,occupied⟩ := live
      exact ⟨grounded_stable _ grounded,⟨z,focus,by simpa [x,stripSingle,spatial] using occupied⟩⟩
    · intro z q; by_cases center : q = focus <;> simp [x,stripSingle,center,free z]
  · let cap := stripCrystalCap col
    let p := stripPinCount col
    let d := prefixGrid x (fun _ => cap)
    have hit : stripSingle focus (pinPrefix6 (stripDenseCore col) p) = d := by
      funext z q
      by_cases center : q = focus <;> simp [d,x,stripSingle,prefixGrid,center,profileEq z,p,cap]
    have dMade : SpatialMake d := hit ▸ strip_make_pinned_core k focus (stripDenseCore col) (cap-p) p pos fits core above
    have dGround : G d := by
      apply solid_columns_grounded
      intro z q posZ liveZ
      by_cases bound : z.val < cap
      · have before : z.val-1 < cap := by omega
        have belowEq : d ⟨z.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ q =
            x ⟨z.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ q := by
          simp [d,prefixGrid,before]
        rw [belowEq]
        have atX : x z q ≠ .empty := by simpa [d,prefixGrid,bound] using liveZ
        by_cases center : q = focus
        · simpa [x,stripSingle,center] using solid z posZ (by simpa [x,stripSingle,center] using atX)
        · simp [x,stripSingle,center] at atX
      · simp [d,prefixGrid,bound] at liveZ
    have capBound : cap ≤ 4 := by
      change 0 < cap - p at pos
      change cap - p + p ≤ 4 at fits
      omega
    have keeps : ∀ z q, x z q = .C → z.val < cap := by
      intro z q crystal
      by_cases center : q = focus
      · exact retained z (by simpa [x,stripSingle,center] using crystal)
      · simp [x,stripSingle,center] at crystal
    exact stackAppend_preserves_spatialMake dMade
      ((stackAppend_iff_appendable d x (grounded_controllable d dGround)).mpr
        (appendableDelta_above_crystals x (grounded_controllable x grounded) cap capBound keeps))

/-- Combine stable half-width donors at any seam without changing their cells. -/
theorem strip_make_merge_at {c : Config} (a b : Skeleton c) (start : Nat)
    (madeA : SpatialMake a) (madeB : SpatialMake b) (stableA : Stable a) (stableB : Stable b)
    (inA : ∀ z q, stripWindowKeeps (c := c) start q = false → a z q = .empty)
    (inB : ∀ z q, stripWindowKeeps (c := c) start q = true → b z q = .empty) :
    SpatialMake (fun z q => if stripWindowKeeps (c := c) start q then a z q else b z q) := by
  let inverse := c.n - start % c.n
  have align (q : Fin c.n) : unturnCol (unturnCol q inverse) start = q := by
    rw [unturn_is_reverse (c := c) (unturnCol q inverse) start, ← show inverse = c.n - start % c.n from rfl,
      turn_unturn]
  have back (q : Fin c.n) (outside : Side.back.keeps q = false) : Side.front.keeps q = true := by
    simp [Side.keeps] at outside ⊢
    omega
  have joined := strip_make_merge_stable (rotate a inverse) (rotate b inverse)
    (peel_rotate_make madeA inverse) (peel_rotate_make madeB inverse)
    (peel_rotate_stable stableA inverse) (peel_rotate_stable stableB inverse)
    (fun z q h => inA z (unturnCol q inverse) (by simpa [stripWindowKeeps,align q] using h))
    (fun z q h => inB z (unturnCol q inverse) (by simpa [stripWindowKeeps,align q] using back q h))
  have eq : rotate (mergeHalves (rotate a inverse) (rotate b inverse)) start =
      (fun z q => if stripWindowKeeps (c := c) start q then a z q else b z q) := by
    funext z q
    have inverseEq : unturnCol (unturnCol q start) inverse = q := by
      rw [unturn_is_reverse (c := c) q start, ← show inverse = c.n - start % c.n from rfl, unturn_turn]
    change (if Side.front.keeps (unturnCol q start) then a z (unturnCol (unturnCol q start) inverse)
      else b z (unturnCol (unturnCol q start) inverse)) = _
    rw [inverseEq]
    rfl
  exact eq ▸ peel_rotate_make joined start

/-- A peel step rejoins complementary donors and cuts back to the stable target window.
    Any cells discarded in the last cut must be crystal-free. -/
theorem strip_make_peel_step {c : Config} (x a b : Skeleton c) (seam start : Nat)
    (madeA : SpatialMake a) (madeB : SpatialMake b) (stableA : Stable a) (stableB : Stable b)
    (inA : ∀ z q, stripWindowKeeps (c := c) seam q = false → a z q = .empty)
    (inB : ∀ z q, stripWindowKeeps (c := c) seam q = true → b z q = .empty)
    (target : ∀ z q, stripWindowKeeps (c := c) start q = true →
      (if stripWindowKeeps (c := c) seam q then a z q else b z q) = x z q)
    (confined : ∀ z q, stripWindowKeeps (c := c) start q = false → x z q = .empty)
    (crystalsA : ∀ z q, a z q = .C → stripWindowKeeps (c := c) start q = true)
    (crystalsB : ∀ z q, b z q = .C → stripWindowKeeps (c := c) start q = true)
    (stable : Stable x) (live : NonemptyGrid spatial x) : SpatialMake x := by
  let joined : Skeleton c := fun z q => if stripWindowKeeps (c := c) seam q then a z q else b z q
  have same : stripWindowMask joined start = x := by
    funext z q
    cases h : stripWindowKeeps (c := c) start q
    · simpa [stripWindowMask,h] using (confined z q h).symm
    · simpa [stripWindowMask,h,joined] using target z q h
  have keeps (z : Fin c.H) (q : Fin c.n) (h : joined z q = .C) :
      stripWindowKeeps (c := c) start q = true := by
    cases side : stripWindowKeeps (c := c) seam q
    · exact crystalsB z q (by simpa [joined,side] using h)
    · exact crystalsA z q (by simpa [joined,side] using h)
  exact same ▸ strip_make_window_mask joined start
    (strip_make_merge_at a b seam madeA madeB stableA stableB inA inB) keeps (same.symm ▸ stable) (same.symm ▸ live)

/-- Empty columns can be filled with grounded ordinary scaffolds by stack feeds. -/
theorem strip_add_ordinary_pillars {c : Config} (x : Skeleton c) (selected : Fin c.n → Bool)
    (made : SpatialMake x) (controls : K x)
    (vacant : ∀ z q, selected q = true → x z q = .empty) :
    SpatialMake (fun z q => if selected q then .N else x z q) := by
  let t : Skeleton c := fun z q => if selected q then .N else x z q
  have changeColumn (p : Site c.n) (nonempty : deltaRaw x t p ≠ .empty) : selected p.q = true := by
    cases h : selected p.q
    · apply False.elim
      apply nonempty
      by_cases fit : p.z < c.H
      · by_cases before : x ⟨p.z,fit⟩ p.q = .empty <;> simp [deltaRaw,Grid.raw,fit,t,h,before]
      · simp [deltaRaw,Grid.raw,fit]
    · rfl
  apply stackAppend_preserves_spatialMake made
  apply (stackAppend_iff_appendable x t controls).mpr
  refine ⟨?_,?_,?_⟩
  · intro q
    cases tag : selected q
    · exact ⟨c.H,Nat.le_refl _,fun z => by simp [t,tag,z.isLt],fun z _ => z.isLt⟩
    · refine ⟨0,Nat.zero_le _,fun z => by simpa using vacant z q tag,?_⟩
      intro z crystal; simp [t,tag] at crystal
  · intro p crystal
    have chosen := changeColumn p (by rw [crystal]; decide)
    by_cases fit : p.z < c.H
    · simp [deltaRaw,Grid.raw,fit,t,chosen,vacant ⟨p.z,fit⟩ p.q chosen] at crystal
    · simp [deltaRaw,Grid.raw,fit] at crystal
  · intro g group
    obtain ⟨p,site⟩ := adhesionGroup_has_site _ _ group
    obtain ⟨fit,nonempty⟩ := (occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ group site)
    have chosen := changeColumn p nonempty
    refine ⟨p,site,Or.inr ?_⟩
    have below : p.z-1 < c.H := Nat.lt_of_le_of_lt (Nat.sub_le _ _) fit
    simp [Grid.raw,below,t,chosen]

/-- Manufacturing both end replacements gives a grounded, same-width completion for each proper interval. -/
theorem fixed_window_inadequate_of_end_repairs (k : Nat) (positive : 0 < k)
    (made : ∀ repairLeft, SpatialMake (stripEndRepair k repairLeft)) :
    ¬ SpatialMake (badStrip k) ∧
    ∀ lo hi : Nat, lo ≤ hi → hi ≤ k+1 → (0 < lo ∨ hi < k+1) →
      ∃ x : Skeleton (stripConfig k), NonemptyGrid spatial x ∧
        (∀ z q, k+2 ≤ q.val → x z q = .empty) ∧ G x ∧ SpatialMake x ∧
        ∀ z q, lo ≤ q.val → q.val ≤ hi → x z q = badStrip k z q := by
  refine ⟨badStrip_not_spatialMake k positive,?_⟩
  intro lo hi _ _ proper
  obtain ⟨repairLeft,agrees⟩ := stripEndRepair_preserves_interval k lo hi positive proper
  obtain ⟨live,confined,grounded,_⟩ := stripEndRepair_geometry k positive repairLeft
  exact ⟨stripEndRepair k repairLeft,live,confined,grounded,made repairLeft,agrees⟩

private theorem strip_kept_nonwrapping (k start : Nat) (bound : start ≤ k+2)
    (q : Fin (stripConfig k).n) :
    stripWindowKeeps (c := stripConfig k) start q = true ↔ start ≤ q.val ∧ q.val < start+(k+2) := by
  let n := (stripConfig k).n
  have width : n = 2*(k+2) := rfl
  have fit : start < n := by omega
  have qFit : q.val < n := q.isLt
  change decide ((q.val + n - start % n) % n < n / 2) = true ↔ _
  rw [decide_eq_true_eq, show n / 2 = k+2 from strip_width_half k, Nat.mod_eq_of_lt fit]
  by_cases below : q.val < start
  · rw [Nat.mod_eq_of_lt (show q.val+n-start < n by omega)]
    omega
  · rw [show q.val+n-start = q.val-start+n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show q.val-start < n by omega)]
    omega

private theorem strip_empty_of_not_kept (k : Nat) (x : Skeleton (stripConfig k))
    (confined : ∀ z q, k+2 ≤ q.val → x z q = .empty)
    (z : Fin 4) (q : Fin (stripConfig k).n) (h : stripWindowKeeps (c := stripConfig k) 0 q = false) :
    x z q = .empty := by
  apply confined
  apply Nat.le_of_not_lt
  intro fit
  have keeps := (strip_kept_zero k q).mpr fit
  rw [h] at keeps
  contradiction

/-- The left end can be restored from a stable suffix with an ordinary scaffold just past the right end. -/
theorem strip_make_peel_left (k : Nat) (x : Skeleton (stripConfig k))
    (stable : Stable x) (live : NonemptyGrid spatial x)
    (confined : ∀ z q, k+2 ≤ q.val → x z q = .empty)
    (leftMade : SpatialMake (stripSingle 0 (fun z => x z 0)))
    (leftStable : Stable (stripSingle 0 (fun z => x z 0)))
    (suffixMade : SpatialMake (fun z q => if 0 < q.val ∧ q.val < k+2 then x z q
        else if q.val = k+2 then .N else .empty))
    (suffixStable : Stable (fun z q => if 0 < q.val ∧ q.val < k+2 then x z q
        else if q.val = k+2 then .N else .empty)) : SpatialMake x := by
  let suffix : Skeleton (stripConfig k) := fun z q => if 0 < q.val ∧ q.val < k+2 then x z q
    else if q.val = k+2 then .N else .empty
  have keeps (q : Fin (stripConfig k).n) : stripWindowKeeps (c := stripConfig k) 1 q = true ↔
      0 < q.val ∧ q.val ≤ k+2 := by
    rw [strip_kept_nonwrapping k 1 (by omega)]
    omega
  refine strip_make_peel_step x suffix (stripSingle 0 (fun z => x z 0)) 1 0
    suffixMade leftMade suffixStable leftStable ?_ ?_ ?_ (strip_empty_of_not_kept k x confined) ?_ ?_ stable live
  · intro z q outside
    have neg : ¬ (0 < q.val ∧ q.val ≤ k+2) := by simp [← keeps q,outside]
    simp [suffix,show ¬ (0 < q.val ∧ q.val < k+2) by omega,show q.val ≠ k+2 by omega]
  · intro z q inside
    have pos := ((keeps q).mp inside).1
    simp [stripSingle,show q ≠ 0 from fun eq => by subst q; exact (Nat.lt_irrefl 0) pos]
  · intro z q inTarget
    have fit := (strip_kept_zero k q).mp inTarget
    by_cases pos : 0 < q.val
    · simp [suffix,(keeps q).mpr ⟨pos,by omega⟩,pos,fit]
    · have eq : q = 0 := Fin.ext (by change q.val = 0; omega)
      subst q
      simp [stripSingle,show stripWindowKeeps (c := stripConfig k) 1 0 = false by
        simp [Bool.eq_false_iff,keeps]]
  · intro z q crystal
    apply (strip_kept_zero k q).mpr
    apply Nat.lt_of_not_ge
    intro beyond
    simp only [suffix,show ¬ (0 < q.val ∧ q.val < k+2) by omega,ite_false] at crystal
    split at crystal <;> exact Role.noConfusion crystal
  · intro z q crystal
    by_cases eq : q = 0
    · subst q; exact (strip_kept_zero k 0).mpr (by change 0 < k+2; omega)
    · simp [stripSingle,eq] at crystal

/-- The right end can be restored from a stable prefix with an ordinary scaffold just before the left end. -/
theorem strip_make_peel_right (k : Nat) (x : Skeleton (stripConfig k))
    (stable : Stable x) (live : NonemptyGrid spatial x)
    (confined : ∀ z q, k+2 ≤ q.val → x z q = .empty)
    (rightMade : SpatialMake (stripSingle (stripRight k) (fun z => x z (stripRight k))))
    (rightStable : Stable (stripSingle (stripRight k) (fun z => x z (stripRight k))))
    (prefixMade : SpatialMake (fun z q => if q.val < k+1 then x z q
        else if q.val = 2*(k+2)-1 then .N else .empty))
    (prefixStable : Stable (fun z q => if q.val < k+1 then x z q
        else if q.val = 2*(k+2)-1 then .N else .empty)) : SpatialMake x := by
  let withScaffold : Skeleton (stripConfig k) := fun z q => if q.val < k+1 then x z q
    else if q.val = 2*(k+2)-1 then .N else .empty
  have keeps := strip_kept_nonwrapping k (k+1) (by omega)
  refine strip_make_peel_step x (stripSingle (stripRight k) (fun z => x z (stripRight k))) withScaffold (k+1) 0
    rightMade prefixMade rightStable prefixStable ?_ ?_ ?_ (strip_empty_of_not_kept k x confined) ?_ ?_ stable live
  · intro z q outside
    have ne : q ≠ stripRight k := by
      intro eq; subst q
      have right := (keeps (stripRight k)).mpr (by change k+1 ≤ k+1 ∧ k+1 < k+1+(k+2); omega)
      rw [outside] at right
      contradiction
    simp [stripSingle,ne]
  · intro z q inside
    obtain ⟨lo,hi⟩ := (keeps q).mp inside
    simp [withScaffold,show ¬ q.val < k+1 by omega,show q.val ≠ 2*(k+2)-1 by omega]
  · intro z q inTarget
    have fit := (strip_kept_zero k q).mp inTarget
    by_cases before : q.val < k+1
    · have out : stripWindowKeeps (c := stripConfig k) (k+1) q = false := by
        simp [Bool.eq_false_iff,keeps q,Nat.not_le_of_lt before]
      simp [withScaffold,out,before]
    · have eq : q = stripRight k := Fin.ext (by change q.val = k+1; omega)
      subst q
      have yes := (keeps (stripRight k)).mpr (by change k+1 ≤ k+1 ∧ k+1 < k+1+(k+2); omega)
      simp [stripSingle,yes]
  · intro z q crystal
    by_cases eq : q = stripRight k
    · subst q; exact (strip_kept_zero k _).mpr (by change k+1 < k+2; omega)
    · simp [stripSingle,eq] at crystal
  · intro z q crystal
    apply (strip_kept_zero k q).mpr
    apply Nat.lt_of_not_ge
    intro beyond
    simp only [withScaffold,show ¬ q.val < k+1 by omega,ite_false] at crystal
    split at crystal <;> exact Role.noConfusion crystal

end TMAM
