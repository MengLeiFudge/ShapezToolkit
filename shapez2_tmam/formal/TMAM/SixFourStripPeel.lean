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

/-- A focal column and one ordinary pillar, with every other column empty. -/
def stripPillarColumn (k : Nat) (focus pillar : Fin (stripConfig k).n)
    (col : Fin 4 → Role) : Skeleton (stripConfig k) := fun z q =>
  if q = focus then col z else if q = pillar then .N else .empty

/-- An adjacent ordinary pillar grounds a rule-A column, whose pins have their own vertical support. -/
theorem stripPillarColumn_grounded (k : Nat) (focus pillar : Fin (stripConfig k).n)
    (distinct : focus ≠ pillar) (adjacent : ringAdjacent focus pillar = true) (col : Fin 4 → Role)
    (good : admissible ((List.finRange 4).map col) = true) : G (stripPillarColumn k focus pillar col) := by
  let x := stripPillarColumn k focus pillar col
  let raw := Grid.raw .empty x
  let path (z : Nat) (q : Fin (stripConfig k).n) : Prop :=
    Reaches (occupied raw 4) (supportWalk raw) (fun p => p.z == 0) ⟨z,q⟩
  have rules : A x := by
    intro q
    by_cases center : q = focus
    · subst q; simpa [x,stripPillarColumn] using good
    · by_cases side : q = pillar
      · simpa [x,stripPillarColumn,center,side,Ne.symm distinct] using
          (show admissible ((List.finRange 4).map (fun _ => Role.N)) = true by decide)
      · simpa [x,stripPillarColumn,center,side,Ne.symm distinct] using
          (show admissible ((List.finRange 4).map (fun _ => Role.empty)) = true by decide)
  have pins := ((admissible_iff_column_rules x).mp rules).1
  have read (z : Nat) (fit : z < 4) (q : Fin (stripConfig k).n) : raw ⟨z,q⟩ = x ⟨z,fit⟩ q := by
    simp [raw,Grid.raw,fit]
  have wall (z : Nat) (fit : z < 4) : raw ⟨z,pillar⟩ = .N := by
    rw [read z fit pillar]
    simp [x,stripPillarColumn,Ne.symm distinct]
  have occupiedWall (z : Nat) (fit : z < 4) :
      (⟨z,pillar⟩ : Site (stripConfig k).n) ∈ occupied raw 4 :=
    (occupied_iff _ _ _).mpr ⟨fit,by rw [wall z fit]; decide⟩
  apply grounded_of_walks
  intro ⟨z,q⟩ present
  change (⟨z,q⟩ : Site (stripConfig k).n) ∈ occupied raw 4 at present
  change path z q
  induction z using Nat.strongRecOn generalizing q with
  | ind z ih =>
    by_cases floor : z = 0
    · exact .seed present (by simp [floor])
    obtain ⟨fit,live⟩ := (occupied_iff _ _ _).mp present
    change z < 4 at fit
    have lower (stop : raw ⟨z-1,q⟩ ≠ .empty) : path z q := by
      have below := (occupied_iff raw 4 ⟨z-1,q⟩).mpr ⟨by change z-1 < 4; omega,stop⟩
      exact .step present (by simp [supportWalk,lowerStep,show z-1+1=z by omega])
        (ih (z-1) (by omega) q below)
    by_cases center : q = focus
    · subst q
      cases role : raw ⟨z,focus⟩ with
      | empty => exact (live role).elim
      | P =>
        have check := (List.all_eq_true.mp pins) _ present
        change (raw ⟨z,focus⟩ != .P || z == 0 || raw ⟨z-1,focus⟩ != .empty) = true at check
        exact lower (by simpa [role,floor] using check)
      | N | C =>
        have here := occupiedWall z fit
        have below := occupiedWall (z-1) (by omega)
        exact .step present (by simp [supportWalk,connected,role,wall z fit,adjacent])
          (.step here (by simp [supportWalk,lowerStep,show z-1+1=z by omega])
            (ih (z-1) (by omega) pillar below))
    · by_cases side : q = pillar
      · subst q; exact lower (by rw [wall _ (by omega)]; decide)
      · exact (live (by rw [read z fit q]; simp [x,stripPillarColumn,center,side])).elim

/-- A crystal-free rule-A column with one adjacent ordinary pillar is manufacturable. -/
theorem strip_make_col_with_pillar_of_no_crystal (k : Nat) (focus pillar : Fin (stripConfig k).n)
    (distinct : focus ≠ pillar) (adjacent : ringAdjacent focus pillar = true) (col : Fin 4 → Role)
    (good : admissible ((List.finRange 4).map col) = true) (free : ∀ z, col z ≠ .C) :
    SpatialMake (stripPillarColumn k focus pillar col) := by
  apply crystal_free_make_of_grounded _ (stripPillarColumn_grounded k focus pillar distinct adjacent col good)
  · intro z q; by_cases center : q = focus <;> by_cases side : q = pillar <;>
      simp [stripPillarColumn,center,side,free z,Ne.symm distinct]
  · exact ⟨0,pillar,by simp [spatial,stripPillarColumn,Ne.symm distinct]⟩

/-- A vertically packed rule-A column can take an ordinary pillar on either side. -/
theorem strip_make_col_with_pillar_of_solid (k : Nat) (focus pillar : Fin (stripConfig k).n)
    (distinct : focus ≠ pillar) (col : Fin 4 → Role) (good : admissible ((List.finRange 4).map col) = true)
    (live : ∃ z, col z ≠ .empty)
    (solid : ∀ z : Fin 4, 0 < z.val → col z ≠ .empty →
      col ⟨z.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ ≠ .empty) :
    SpatialMake (stripPillarColumn k focus pillar col) := by
  let x := stripSingle focus col
  have made := strip_make_single_col k focus col good live solid
  have padded := strip_add_ordinary_pillars x (fun q => q == pillar) made
    (grounded_controllable x (strip_solid_single focus col solid)) (by
      intro z q selected
      have eq : q = pillar := beq_iff_eq.mp selected
      subst q
      simp [x,stripSingle,Ne.symm distinct])
  have eq : (fun z q => if q == pillar then .N else x z q) = stripPillarColumn k focus pillar col := by
    funext z q
    by_cases center : q = focus
    · subst q; simp [x,stripSingle,stripPillarColumn,distinct]
    · simp [x,stripSingle,stripPillarColumn,center]
  exact eq ▸ padded

private theorem strip_make_ordinary_columns {c : Config} (chosen : Fin c.n → Bool)
    (live : NonemptyGrid spatial (fun _ q => if chosen q then .N else .empty)) :
    SpatialMake (fun _ q => if chosen q then .N else .empty) := by
  let x : Skeleton c := fun _ q => if chosen q then .N else .empty
  apply crystal_free_make_of_grounded x
  · apply solid_columns_grounded
    intro z q _ occupied
    exact occupied
  · intro z q; cases h : chosen q <;> simp [x,h]
  · exact live

/-- After removing `t` columns on the left, fill the new positions on the right with ordinary pillars. -/
def stripPeelSuffix (k t : Nat) (x : Skeleton (stripConfig k)) : Skeleton (stripConfig k) := fun z q =>
  if t ≤ q.val ∧ q.val < k+2 then x z q
  else if k+2 ≤ q.val ∧ q.val < t+(k+2) then .N else .empty

private def peelLeftFocus (k t : Nat) (bound : t < k+2) : Fin (stripConfig k).n :=
  ⟨t,by change t < 2*(k+2); omega⟩

private def peelLeftPillar (k t : Nat) (bound : t < k+2) : Fin (stripConfig k).n :=
  ⟨if t = 0 then 2*(k+2)-1 else t-1,by change (if t = 0 then _ else _) < 2*(k+2); split <;> omega⟩

/-- Reassemble stable suffixes from right to left, using a donor pillar past the removed end. -/
theorem strip_make_peel_chain_left (k : Nat) (x : Skeleton (stripConfig k))
    (confined : ∀ z q, k+2 ≤ q.val → x z q = .empty)
    (stable : ∀ t ≤ k+2, Stable (stripPeelSuffix k t x))
    (live : ∀ t ≤ k+2, NonemptyGrid spatial (stripPeelSuffix k t x))
    (donor : ∀ t (bound : t < k+2),
      let focus := peelLeftFocus k t bound
      let pillar := peelLeftPillar k t bound
      SpatialMake (stripPillarColumn k focus pillar (fun z => x z focus)) ∧
      Stable (stripPillarColumn k focus pillar (fun z => x z focus))) : SpatialMake x := by
  let w := k+2
  have stages (fuel : Nat) (fit : fuel ≤ w) : SpatialMake (stripPeelSuffix k (w-fuel) x) := by
    induction fuel with
    | zero =>
      have eq : stripPeelSuffix k (w-0) x =
          (fun _ q => if decide (w ≤ q.val ∧ q.val < w+w) then .N else .empty) := by
        funext z q
        have noData : ¬ (w ≤ q.val ∧ q.val < w) := by omega
        simp [stripPeelSuffix,← show w = k+2 from rfl,noData]
      rw [eq]
      apply strip_make_ordinary_columns
      rw [← eq]
      exact live _ (by omega)
    | succ fuel ih =>
      let t := w-(fuel+1)
      have bound : t < k+2 := by dsimp [t,w]; omega
      let focus := peelLeftFocus k t bound
      let pillar := peelLeftPillar k t bound
      let b := stripPillarColumn k focus pillar (fun z => x z focus)
      let a := stripPeelSuffix k (t+1) x
      have focusVal : focus.val = t := rfl
      have pillarOut : pillar.val < t ∨ t+(k+2) ≤ pillar.val := by
        change (if t = 0 then 2*(k+2)-1 else t-1) < t ∨
          t+(k+2) ≤ (if t = 0 then 2*(k+2)-1 else t-1)
        split <;> omega
      have aMade : SpatialMake a := by
        have prev := ih (by omega)
        simpa [a,show w-fuel = t+1 by dsimp [t]; omega] using prev
      obtain ⟨bMade,bStable⟩ := donor t bound
      change SpatialMake (stripPeelSuffix k t x)
      have seam := strip_kept_nonwrapping k (t+1) (by omega)
      have window := strip_kept_nonwrapping k t (by omega)
      refine strip_make_peel_step (stripPeelSuffix k t x) a b (t+1) t aMade bMade
        (stable _ (by omega)) bStable ?_ ?_ ?_ ?_ ?_ ?_ (stable _ (by omega)) (live _ (by omega))
      · intro z q out
        have neg : ¬ (t+1 ≤ q.val ∧ q.val < t+1+(k+2)) := by simp [← seam q,out]
        simp [a,stripPeelSuffix,show ¬ (t+1 ≤ q.val ∧ q.val < k+2) by omega,
          show ¬ (k+2 ≤ q.val ∧ q.val < t+1+(k+2)) by omega]
      · intro z q inside
        obtain ⟨lo,hi⟩ := (seam q).mp inside
        have diff : q ≠ pillar := by
          intro eq; subst q
          have v : pillar.val < t ∨ t+1+(k+2) ≤ pillar.val := by
            change (if t = 0 then 2*(k+2)-1 else t-1) < t ∨
              t+1+(k+2) ≤ (if t = 0 then 2*(k+2)-1 else t-1)
            split <;> omega
          omega
        have ne : q ≠ focus := by intro eq; subst q; omega
        simp [b,stripPillarColumn,ne,diff]
      · intro z q kept
        obtain ⟨lo,hi⟩ := (window q).mp kept
        by_cases atEnd : q.val = t
        · have eq : q = focus := Fin.ext atEnd
          have out : stripWindowKeeps (c := stripConfig k) (t+1) q = false := by
            simp [Bool.eq_false_iff,seam q,show ¬ t+1 ≤ q.val by omega]
          rw [out]
          simp [b,stripPillarColumn,eq,stripPeelSuffix,focusVal,bound]
        · have inside := (seam q).mpr ⟨by omega,by omega⟩
          simp [inside,a,stripPeelSuffix,show t+1 ≤ q.val by omega,show t ≤ q.val by omega,
            show q.val < t+1+(k+2) by omega,hi]
      · intro z q out
        have neg : ¬ (t ≤ q.val ∧ q.val < t+(k+2)) := by simp [← window q,out]
        simp [stripPeelSuffix,show ¬ (t ≤ q.val ∧ q.val < k+2) by omega,
          show ¬ (k+2 ≤ q.val ∧ q.val < t+(k+2)) by omega]
      · intro z q crystal
        apply (window q).mpr
        by_cases inData : t+1 ≤ q.val ∧ q.val < k+2
        · omega
        · simp only [a,stripPeelSuffix,inData,ite_false] at crystal
          split at crystal <;> exact Role.noConfusion crystal
      · intro z q crystal
        apply (window q).mpr
        by_cases center : q = focus
        · subst q; omega
        · simp only [b,stripPillarColumn,center,ite_false] at crystal
          split at crystal <;> exact Role.noConfusion crystal
  have made : SpatialMake (stripPeelSuffix k 0 x) := by simpa using stages w (Nat.le_refl _)
  have eq : stripPeelSuffix k 0 x = x := by
    funext z q
    by_cases fit : q.val < k+2
    · simp [stripPeelSuffix,fit]
    · simp [stripPeelSuffix,fit,confined z q (by omega)]
  exact eq ▸ made

/-- Keep the first `t` data columns of the back half, with ordinary pillars immediately to their left. -/
def stripPeelPrefix (k t : Nat) (x : Skeleton (stripConfig k)) : Skeleton (stripConfig k) := fun z q =>
  if k+2 ≤ q.val ∧ q.val < t+(k+2) then x z q
  else if t ≤ q.val ∧ q.val < k+2 then .N else .empty

private def peelRightFocus (k t : Nat) (bound : t < k+2) : Fin (stripConfig k).n :=
  ⟨t+(k+2),by change t+(k+2) < 2*(k+2); omega⟩

private def peelRightPillar (k t : Nat) (bound : t < k+2) : Fin (stripConfig k).n :=
  ⟨if t+1 = k+2 then 0 else t+1+(k+2),by
    change (if t+1 = k+2 then _ else _) < 2*(k+2)
    split <;> omega⟩

/-- Reassemble stable prefixes from left to right, with the target aligned to the back half. -/
theorem strip_make_peel_chain_right (k : Nat) (x : Skeleton (stripConfig k))
    (confined : ∀ z q, q.val < k+2 → x z q = .empty)
    (stable : ∀ t ≤ k+2, Stable (stripPeelPrefix k t x))
    (live : ∀ t ≤ k+2, NonemptyGrid spatial (stripPeelPrefix k t x))
    (donor : ∀ t (bound : t < k+2),
      let focus := peelRightFocus k t bound
      let pillar := peelRightPillar k t bound
      SpatialMake (stripPillarColumn k focus pillar (fun z => x z focus)) ∧
      Stable (stripPillarColumn k focus pillar (fun z => x z focus))) : SpatialMake x := by
  have stages (t : Nat) (fit : t ≤ k+2) : SpatialMake (stripPeelPrefix k t x) := by
    induction t with
    | zero =>
      have eq : stripPeelPrefix k 0 x = (fun _ q => if decide (q.val < k+2) then .N else .empty) := by
        funext z q
        have noData : ¬ (k+2 ≤ q.val ∧ q.val < k+2) := by omega
        simp [stripPeelPrefix,noData]
      rw [eq]
      apply strip_make_ordinary_columns
      rw [← eq]
      exact live _ (by omega)
    | succ t ih =>
      have bound : t < k+2 := by omega
      let focus := peelRightFocus k t bound
      let pillar := peelRightPillar k t bound
      let a := stripPeelPrefix k t x
      let b := stripPillarColumn k focus pillar (fun z => x z focus)
      have focusVal : focus.val = t+(k+2) := rfl
      have pillarOut : pillar.val < t+1 ∨ t+1+(k+2) ≤ pillar.val := by
        change (if t+1 = k+2 then 0 else t+1+(k+2)) < t+1 ∨
          t+1+(k+2) ≤ (if t+1 = k+2 then 0 else t+1+(k+2))
        split <;> omega
      obtain ⟨bMade,bStable⟩ := donor t bound
      have seam := strip_kept_nonwrapping k t (by omega)
      have window := strip_kept_nonwrapping k (t+1) fit
      refine strip_make_peel_step (stripPeelPrefix k (t+1) x) a b t (t+1) (ih (by omega)) bMade
        (stable _ (by omega)) bStable ?_ ?_ ?_ ?_ ?_ ?_ (stable _ fit) (live _ fit)
      · intro z q out
        have neg : ¬ (t ≤ q.val ∧ q.val < t+(k+2)) := by simp [← seam q,out]
        simp [a,stripPeelPrefix,show ¬ (k+2 ≤ q.val ∧ q.val < t+(k+2)) by omega,
          show ¬ (t ≤ q.val ∧ q.val < k+2) by omega]
      · intro z q inside
        obtain ⟨lo,hi⟩ := (seam q).mp inside
        have diff : q ≠ pillar := by
          intro eq; subst q
          change t ≤ (if t+1 = k+2 then 0 else t+1+(k+2)) at lo
          change (if t+1 = k+2 then 0 else t+1+(k+2)) < t+(k+2) at hi
          split at lo <;> split at hi <;> omega
        have ne : q ≠ focus := by intro eq; subst q; omega
        simp [b,stripPillarColumn,ne,diff]
      · intro z q kept
        obtain ⟨lo,hi⟩ := (window q).mp kept
        by_cases atEnd : q.val = t+(k+2)
        · have eq : q = focus := Fin.ext atEnd
          have out : stripWindowKeeps (c := stripConfig k) t q = false := by
            simp [Bool.eq_false_iff,seam q,atEnd]
          rw [out]
          simp [b,stripPillarColumn,eq,stripPeelPrefix,focusVal,show k+2 ≤ t+(k+2) by omega,
            show t+(k+2) < t+1+(k+2) by omega]
        · have hi' : q.val < t+(k+2) := by omega
          have inside := (seam q).mpr ⟨by omega,hi'⟩
          simp [inside,a,stripPeelPrefix,lo,show t ≤ q.val by omega,hi,hi']
      · intro z q out
        have neg : ¬ (t+1 ≤ q.val ∧ q.val < t+1+(k+2)) := by simp [← window q,out]
        simp [stripPeelPrefix,show ¬ (k+2 ≤ q.val ∧ q.val < t+1+(k+2)) by omega,
          show ¬ (t+1 ≤ q.val ∧ q.val < k+2) by omega]
      · intro z q crystal
        apply (window q).mpr
        by_cases inData : k+2 ≤ q.val ∧ q.val < t+(k+2)
        · omega
        · simp only [a,stripPeelPrefix,inData,ite_false] at crystal
          split at crystal <;> exact Role.noConfusion crystal
      · intro z q crystal
        apply (window q).mpr
        by_cases center : q = focus
        · subst q; omega
        · simp only [b,stripPillarColumn,center,ite_false] at crystal
          split at crystal <;> exact Role.noConfusion crystal
  have eq : stripPeelPrefix k (k+2) x = x := by
    funext z q
    have fit : q.val < (k+2)+(k+2) := by have := q.isLt; change q.val < 2*(k+2) at this; omega
    by_cases lower : k+2 ≤ q.val
    · simp [stripPeelPrefix,lower,fit]
    · simp [stripPeelPrefix,lower,confined z q (by omega)]
  exact eq ▸ stages (k+2) (Nat.le_refl _)

/-- A connected ordinary/crystal band may use the support under its leftmost column.
    Every other occupied site has an immediate vertical support. -/
theorem strip_grounded_of_band {c : Config} (x : Skeleton c) (row : Fin c.H) (left : Fin c.n)
    (right : Nat) (positive : 0 < row.val)
    (foot : x ⟨row.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) row.isLt⟩ left ≠ .empty)
    (band : ∀ q, left.val ≤ q.val → q.val ≤ right → x row q = .N ∨ x row q = .C)
    (rests : ∀ z q, 0 < z.val → x z q ≠ .empty →
      x ⟨z.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ q ≠ .empty ∨
        (z = row ∧ left.val ≤ q.val ∧ q.val ≤ right)) : G x := by
  let raw := Grid.raw .empty x
  let path (z : Nat) (q : Fin c.n) : Prop :=
    Reaches (occupied raw c.H) (supportWalk raw) (fun p => p.z == 0) ⟨z,q⟩
  have read (z : Fin c.H) (q : Fin c.n) : raw ⟨z.val,q⟩ = x z q := by simp [raw,Grid.raw,z.isLt]
  have haveSite (z : Fin c.H) (q : Fin c.n) (live : x z q ≠ .empty) :
      (⟨z.val,q⟩ : Site c.n) ∈ occupied raw c.H := (occupied_iff _ _ _).mpr ⟨z.isLt,by rwa [read]⟩
  have horizontal (q : Fin c.n) (lo : left.val ≤ q.val) (hi : q.val ≤ right)
      (under : path (row.val-1) left) : path row.val q := by
    induction level : q.val using Nat.strongRecOn generalizing q with
    | ind n ih =>
      have top := band q lo hi
      have live : x row q ≠ .empty := by rcases top with h | h <;> simp [h]
      have origin := haveSite row q live
      by_cases start : q = left
      · subst q
        exact .step origin (by simp [supportWalk,lowerStep,show row.val-1+1 = row.val by omega]) under
      · let prev : Fin c.n := ⟨q.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.isLt⟩
        have ne : q.val ≠ left.val := fun eq => start (Fin.ext eq)
        have lt : prev.val < n := by change q.val-1 < n; omega
        have plo : left.val ≤ prev.val := by change left.val ≤ q.val-1; omega
        have phi : prev.val ≤ right := by change q.val-1 ≤ right; omega
        have a := ih prev.val lt prev plo phi rfl
        have edge : ringAdjacent q prev = true := by
          have sum : prev.val + 1 = q.val := by change q.val-1+1 = q.val; omega
          simp [ringAdjacent,sum,Nat.mod_eq_of_lt q.isLt]
        have link : supportWalk raw ⟨row.val,q⟩ ⟨row.val,prev⟩ = true := by
          rcases top with g | g <;> rcases band prev plo phi with b | b <;>
            simp [supportWalk,connected,read,g,b,edge]
        exact .step origin link a
  apply grounded_of_walks
  intro ⟨z,q⟩ occupiedSite
  change path z q
  induction z using Nat.strongRecOn generalizing q with
  | ind z ih =>
    by_cases ground : z = 0
    · exact .seed occupiedSite (by simp [ground])
    obtain ⟨fit,live⟩ := (occupied_iff _ _ _).mp occupiedSite
    change z < c.H at fit
    let h : Fin c.H := ⟨z,fit⟩
    have material : x h q ≠ .empty := by simpa only [← read h q] using live
    rcases rests h q (by change 0 < z; omega) material with below | ⟨eq,lo,hi⟩
    · have target := haveSite ⟨z-1,by omega⟩ q below
      exact .step occupiedSite (by simp [supportWalk,lowerStep,show z-1+1 = z by omega])
        (ih (z-1) (by omega) q target)
    · have same : z = row.val := congrArg Fin.val eq
      have target := haveSite ⟨row.val-1,by have := row.isLt; omega⟩ left foot
      rw [same]
      exact horizontal q lo hi (ih (row.val-1) (by omega) left target)

private theorem strip_peel_right_adjacent (k t : Nat) (bound : t < k+2) :
    peelRightFocus k t bound ≠ peelRightPillar k t bound ∧
      ringAdjacent (peelRightFocus k t bound) (peelRightPillar k t bound) = true := by
  constructor
  · intro eq
    have values := congrArg Fin.val eq
    change t+(k+2) = (if t+1 = k+2 then 0 else t+1+(k+2)) at values
    split at values <;> omega
  · have next : ((peelRightFocus k t bound).val+1) % (stripConfig k).n =
        (peelRightPillar k t bound).val := by
      change (t+(k+2)+1) % (2*(k+2)) = (if t+1 = k+2 then 0 else t+1+(k+2))
      split
      · rw [show t+(k+2)+1 = 2*(k+2) by omega, Nat.mod_self]
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
    simp [ringAdjacent,next]

private theorem strip_row_cases : ∀ z : Fin 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide

private theorem strip_fusion_ground_iff {c : Config} (raw : Raw c.n Role)
    (noFirst : ∀ q, raw ⟨1,q⟩ ≠ .C) {g : Group c.n} (group : g ∈ fusionGroups raw c.H)
    {a b : Site c.n} (insideA : a ∈ g) (insideB : b ∈ g) : a.z = 0 ↔ b.z = 0 := by
  let domain := (sites c.n c.H).filter (fun p => raw p == .C)
  have edges (p q : Site c.n) (edge : fused raw p q = true) : p.z = 0 ↔ q.z = 0 := by
    have pair := fused_connected raw p q edge
    have roles := (Bool.and_eq_true_iff.mp edge).1
    have crystalP : raw p = .C := beq_iff_eq.mp (Bool.and_eq_true_iff.mp roles).1
    have crystalQ : raw q = .C := beq_iff_eq.mp (Bool.and_eq_true_iff.mp roles).2
    have later (s : Site c.n) (h : raw s = .C) : s.z ≠ 1 := by
      intro row
      obtain ⟨z,r⟩ := s
      change z = 1 at row
      subst z
      exact noFirst _ h
    have aboveP := later p crystalP
    have aboveQ := later q crystalQ
    simp [connected,crystalP,crystalQ,Bool.and_eq_true,Bool.or_eq_true] at pair
    rcases pair with ⟨_,below | above⟩ | ⟨same,_⟩ <;> omega
  obtain ⟨seed,_,eq⟩ := components_seed domain (fused raw) group
  have walk {p : Site c.n} (hp : p ∈ g) : p.z = 0 ↔ seed.z = 0 := by
    have path : ConnectedIn domain (fused raw) p seed := by
      apply (reach_iff _ _ _ _).mp
      rw [eq] at hp
      exact hp
    clear hp
    induction path with
    | seed _ yes => rw [of_decide_eq_true yes]
    | step _ edge _ ih => exact (edges _ _ edge).trans ih
  exact (walk insideA).trans (walk insideB).symm

/-- A ground crystal can be cut away through an adjacent ground trigger while higher
    crystals survive, provided there are no crystals on row one. -/
theorem strip_make_ground_gap_from_trigger {c : Config} (x y : Skeleton c) (q trigger : Fin c.n)
    (made : SpatialMake x) (stable : Stable y) (live : NonemptyGrid spatial y)
    (keep : Side.front.keeps q = true) (remove : Side.front.keeps trigger = false)
    (adjacent : ringAdjacent trigger q = true) (groundQ : (0:Nat) < c.H)
    (atQ : x ⟨0,groundQ⟩ q = .C) (atTrigger : x ⟨0,groundQ⟩ trigger = .C)
    (uniqueGround : ∀ p, Side.front.keeps p = true → x ⟨0,groundQ⟩ p = .C → p = q)
    (separated : ∀ p : Site c.n, p.z = 1 → Grid.raw .empty x p ≠ .C)
    (outside : ∀ p : Site c.n, Grid.raw .empty x p = .C → Side.front.keeps p.q = false → p.z = 0)
    (target : ∀ z p, y z p = if Side.front.keeps p && !(p == q && z.val == 0) then x z p else .empty) :
    SpatialMake y := by
  let raw := Grid.raw .empty x
  let clipped : Raw c.n Role := fun p => if Side.front.keeps p.q then raw p else .empty
  let groups := fusionGroups raw c.H
  have read (z : Fin c.H) (p : Fin c.n) : clipped ⟨z.val,p⟩ = if Side.front.keeps p then x z p else .empty := by
    simp [clipped,raw,Grid.raw,z.isLt]
  have visible (p : Site c.n) (crystal : raw p = .C) (kept : Side.front.keeps p.q = true) : clipped p = .C := by
    obtain ⟨level,r⟩ := p
    by_cases h : level < c.H
    · simpa [clipped,kept] using crystal
    · simp [raw,Grid.raw,h] at crystal
  have dropGround : removeBroken clipped groups ⟨0,q⟩ = .empty := by
    let a : Site c.n := ⟨0,q⟩
    let b : Site c.n := ⟨0,trigger⟩
    have aRole : raw a = .C := by simp [a,raw,Grid.raw,groundQ,atQ]
    have bRole : raw b = .C := by simp [b,raw,Grid.raw,groundQ,atTrigger]
    have inDomain : a ∈ (sites c.n c.H).filter (fun p => raw p == .C) := by
      apply List.mem_filter.mpr
      refine ⟨?_,by simp [aRole]⟩
      exact List.mem_flatMap.mpr ⟨0,List.mem_range.mpr groundQ,List.mem_map.mpr ⟨q,List.mem_finRange _,rfl⟩⟩
    obtain ⟨g,hg,ha⟩ := components_cover _ _ inDomain
    have edge : fused raw b a = true := by simp [fused,connected,aRole,bRole,a,b,adjacent]
    have hb := fusionGroups_closed_at_edge raw c.H hg ha groundQ edge
    have bGone : clipped b = .empty := by simpa [b,groundQ,remove] using read ⟨0,groundQ⟩ trigger
    have dropped : (groups.filter (fun g => g.any fun p => clipped p == .empty)).any
        (·.contains a) = true := by
      apply List.any_eq_true.mpr
      refine ⟨g,List.mem_filter.mpr ⟨hg,?_⟩,by simpa using ha⟩
      exact List.any_eq_true.mpr ⟨b,hb,by simp [bGone]⟩
    change removeBroken clipped groups a = .empty
    unfold removeBroken
    rw [dropped]
    rfl
  have cells (z : Fin c.H) (p : Fin c.n) : removeBroken clipped groups ⟨z.val,p⟩ = y z p := by
    rw [target]
    cases h : Side.front.keeps p
    · rcases removeBroken_eq_or_empty clipped groups ⟨z.val,p⟩ with eq | eq <;> simp [eq,h,read]
    · by_cases ground : p = q ∧ z.val = 0
      · obtain ⟨rfl,hz⟩ := ground
        rw [hz,dropGround]
        simp
      · have retained : removeBroken clipped groups ⟨z.val,p⟩ = x z p := by
          by_cases crystal : x z p = .C
          · by_cases low : z.val = 0
            · have z0 : z = ⟨0,groundQ⟩ := Fin.ext low
              exact (ground ⟨uniqueGround p h (z0 ▸ crystal),low⟩).elim
            · have survives : (groups.filter (fun g => g.any fun s => clipped s == .empty)).any
                    (·.contains (⟨z.val,p⟩ : Site c.n)) = false := by
                apply Bool.eq_false_iff.mpr
                intro erased
                obtain ⟨g,hg,hp⟩ := List.any_eq_true.mp erased
                obtain ⟨absent,habsent,missing⟩ := List.any_eq_true.mp (List.mem_filter.mp hg).2
                have wasCrystal := fusionGroups_sites_crystal raw c.H (List.mem_filter.mp hg).1 habsent
                have out : Side.front.keeps absent.q = false := by
                  cases tag : Side.front.keeps absent.q
                  · rfl
                  · have present := visible absent wasCrystal tag
                    simp [present] at missing
                have same := strip_fusion_ground_iff raw (fun s => separated _ rfl) (List.mem_filter.mp hg).1
                  (show (⟨z.val,p⟩ : Site c.n) ∈ g by simpa using hp) habsent
                exact low (same.mpr (outside absent wasCrystal out))
              unfold removeBroken
              rw [survives]
              simp only [Bool.false_eq_true,ite_false,read,h,ite_true]
          · rw [removeBroken_eq_of_not_member clipped groups _ (fun g hg hp =>
              crystal (by simpa [raw,Grid.raw,z.isLt] using fusionGroups_sites_crystal raw c.H hg hp)),read,h]
            rfl
        have valid : (true && !(p == q && z.val == 0)) = true := by
          by_cases focus : p = q
          · have nonzero : z.val ≠ 0 := fun same => ground ⟨focus,same⟩
            simp [focus,nonzero]
          · simp [focus]
        rw [valid,ite_eq_left rfl]
        exact retained
  have eq : removeBroken clipped groups = Grid.raw .empty y := by
    funext p
    obtain ⟨z,r⟩ := p
    by_cases fit : z < c.H
    · simpa [Grid.raw,fit] using cells ⟨z,fit⟩ r
    · have vacant : Grid.raw .empty y ⟨z,r⟩ = .empty := by simp [Grid.raw,fit]
      rw [vacant]
      rcases removeBroken_eq_or_empty clipped groups ⟨z,r⟩ with same | gone
      · rw [same]
        simp [clipped,raw,Grid.raw,fit]
      · exact gone
  have cutEq : cut spatial x .front = y := by
    change collapse c .empty id clipped c.H groups = _
    rw [collapse_spatial_prepared,eq]
    exact stable
  have cutLive : NonemptyGrid spatial (cut spatial x .front) := by rw [cutEq]; exact live
  have result : SpatialMake (cut spatial x .front) := .unary (.cut .front) made cutLive
  exact cutEq ▸ result

/-- Release the ground gap of a `·NC·` column with a right pillar at any strip width. -/
theorem strip_make_col_ground_gap_NC (k : Nat) :
    SpatialMake (stripPillarColumn k 0 1 (fourRowColumn .empty .N .C .empty)) := by
  let c := stripConfig k
  let last : Fin c.n := ⟨2*(k+2)-1,by change 2*(k+2)-1 < 2*(k+2); omega⟩
  let core := fourRowColumn .C .N .C .empty
  let target := fourRowColumn .empty .N .C .empty
  let a := stripPillarColumn k 0 1 core
  let b := stripSingle last (fourRowColumn .C .empty .empty .empty)
  let y := stripPillarColumn k 0 1 target
  let x : Skeleton c := fun z q => if stripWindowKeeps (c := c) 0 q then a z q else b z q
  have adj : ringAdjacent (0 : Fin c.n) 1 = true := by
    simp [ringAdjacent,show (1:Nat) % c.n = 1 from Nat.mod_eq_of_lt (by change 1 < 2*(k+2); omega)]
  have aMade : SpatialMake a := strip_make_col_with_pillar_of_solid k 0 1 (by
    intro h; have h' := congrArg Fin.val h; change (0:Nat) = 1 at h'; omega) core (by decide)
    ⟨0,by decide⟩ (by decide)
  have aStable : Stable a := grounded_stable _
    (stripPillarColumn_grounded k 0 1 (by intro h; have h' := congrArg Fin.val h; change (0:Nat) = 1 at h'; omega)
      adj core (by decide))
  have bMade : SpatialMake b := strip_make_tight_single k last _ 0 (by decide) (by decide)
  have bStable : Stable b := grounded_stable _ (strip_solid_single last _ (by
    intro z positive live
    rcases strip_row_cases z with rfl | rfl | rfl | rfl
    · contradiction
    · exact (live rfl).elim
    · exact (live rfl).elim
    · exact (live rfl).elim))
  have lastVal : last.val = 2*(k+2)-1 := rfl
  have lastOut : stripWindowKeeps (c := c) 0 last = false := by
    simp [Bool.eq_false_iff,strip_kept_zero k last,lastVal,show ¬ 2*(k+2)-1 < k+2 by omega]
  have leftIn : stripWindowKeeps (c := c) 0 0 = true := (strip_kept_zero k 0).mpr (by change 0 < k+2; omega)
  have rightIn : stripWindowKeeps (c := c) 0 1 = true := (strip_kept_zero k 1).mpr (by change 1 < k+2; omega)
  have made : SpatialMake x := by
    apply strip_make_merge_at a b 0 aMade bMade aStable bStable
    · intro z q outside
      have ne : q ≠ 0 := by intro e; subst q; simp [leftIn] at outside
      have ne' : q ≠ 1 := by intro e; subst q; simp [rightIn] at outside
      simp [a,stripPillarColumn,ne,ne']
    · intro z q inside
      have ne : q ≠ last := by intro e; subst q; simp [lastOut] at inside
      simp [b,stripSingle,ne]
  have zeroNe : (0 : Fin c.n) ≠ 1 := by intro eq; have h := congrArg Fin.val eq; change (0:Nat)=1 at h; omega
  have keep_eq (q : Fin c.n) : stripWindowKeeps (c := c) 0 q = Side.front.keeps q := by
    unfold stripWindowKeeps
    congr 1
    apply Fin.ext
    change (q.val+c.n-0%c.n)%c.n=q.val
    simp [Nat.mod_eq_of_lt q.isLt]
  refine strip_make_ground_gap_from_trigger x y 0 last made
    (grounded_stable _ (stripPillarColumn_grounded k 0 1 zeroNe adj target (by decide)))
    ⟨0,1,by simp [spatial,y,stripPillarColumn,Ne.symm zeroNe]⟩
    ((keep_eq _).symm ▸ leftIn) ((keep_eq _).symm ▸ lastOut) ?_ (by change 0 < 4; decide) ?_ ?_ ?_ ?_ ?_ ?_
  · have next : (last.val+1) % c.n = 0 := by
      change (2*(k+2)-1+1) % (2*(k+2)) = 0
      rw [show 2*(k+2)-1+1=2*(k+2) by omega,Nat.mod_self]
    simp [ringAdjacent,next]
  · simp [x,leftIn,a,stripPillarColumn,core,fourRowColumn]
  · simp [x,lastOut,b,stripSingle,fourRowColumn]
  · intro q kept crystal
    have win : stripWindowKeeps (c := c) 0 q = true := (keep_eq q).trans kept
    change x (0 : Fin 4) q = .C at crystal
    have xa : x 0 q = a 0 q := ite_eq_left win
    rw [xa] at crystal
    by_cases center : q = 0
    · exact center
    · by_cases side : q = 1 <;> simp [a,stripPillarColumn,center,side,Ne.symm zeroNe] at crystal
  · intro ⟨z,q⟩ row
    change z = 1 at row
    subst z
    simp only [Grid.raw,show 1 < c.H from by change 1 < 4; decide,dite_true]
    change x 1 q ≠ .C
    cases win : stripWindowKeeps (c := c) 0 q
    · have xb : x 1 q = b 1 q := ite_eq_right (by simp [win])
      rw [xb]
      by_cases lastCol : q = last <;> simp [b,stripSingle,lastCol,fourRowColumn]
    · have xa : x 1 q = a 1 q := ite_eq_left win
      rw [xa]
      by_cases center : q = 0 <;> by_cases side : q = 1 <;>
        simp [a,stripPillarColumn,center,side,Ne.symm zeroNe,core,fourRowColumn]
  · intro ⟨z,q⟩ crystal out
    have win : stripWindowKeeps (c := c) 0 q = false := (keep_eq q).trans out
    by_cases fit : z < c.H
    · have fit4 : z < 4 := fit
      have role : x ⟨z,fit⟩ q = .C := by simpa [Grid.raw,fit] using crystal
      have xb : x ⟨z,fit⟩ q = b ⟨z,fit⟩ q := ite_eq_right (by simp [win])
      rw [xb] at role
      by_cases lastCol : q = last
      · rcases strip_row_cases ⟨z,fit4⟩ with eq | eq | eq | eq
        all_goals
          have h := congrArg Fin.val eq
          first | exact h | simp [b,stripSingle,lastCol,fourRowColumn,show z = _ from h] at role
      · simp [b,stripSingle,lastCol] at role
    · simp [Grid.raw,fit] at crystal
  · intro z q
    rw [← keep_eq]
    by_cases center : q = 0
    · subst q
      rcases strip_row_cases z with rfl | rfl | rfl | rfl <;>
        simp [y,a,x,leftIn,stripPillarColumn,core,target,fourRowColumn]
    · by_cases side : q = 1
      · subst q; simp [y,a,x,rightIn,stripPillarColumn,Ne.symm zeroNe]
      · cases win : stripWindowKeeps (c := c) 0 q <;> simp [y,a,x,win,stripPillarColumn,center,side]

private theorem strip_make_right_donor_NC (k t : Nat) (bound : t < k+2) :
    SpatialMake (stripPillarColumn k (peelRightFocus k t bound) (peelRightPillar k t bound)
      (fourRowColumn .empty .N .C .empty)) := by
  let focus := peelRightFocus k t bound
  let pillar := peelRightPillar k t bound
  have focusEq : turnCol (0 : Fin (stripConfig k).n) focus.val = focus := by
    apply Fin.ext
    change (0+focus.val%(stripConfig k).n)%(stripConfig k).n = focus.val
    simp [Nat.mod_eq_of_lt focus.isLt]
  have pillarEq : turnCol (1 : Fin (stripConfig k).n) focus.val = pillar := by
    apply Fin.ext
    change (1+focus.val%(stripConfig k).n)%(stripConfig k).n = pillar.val
    rw [Nat.mod_eq_of_lt focus.isLt]
    change (1+(t+(k+2)))%(2*(k+2)) = (if t+1 = k+2 then 0 else t+1+(k+2))
    split
    · rw [show 1+(t+(k+2)) = 2*(k+2) by omega,Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  let col := fourRowColumn .empty .N .C .empty
  have eq : rotate (stripPillarColumn k 0 1 col) focus.val = stripPillarColumn k focus pillar col := by
    funext z q
    have same (r : Fin (stripConfig k).n) : unturnCol q focus.val = r ↔ q = turnCol r focus.val :=
      ⟨fun h => (turn_unturn q focus.val).symm.trans (congrArg (fun p => turnCol p focus.val) h),
        fun h => h ▸ unturn_turn r focus.val⟩
    change (if unturnCol q focus.val = 0 then col z else if unturnCol q focus.val = 1 then .N else .empty) = _
    simp [same,focusEq,pillarEq,stripPillarColumn]
  exact eq ▸ peel_rotate_make (strip_make_col_ground_gap_NC k) focus.val

/-- The ordinary top band can be added after right peels build the three-row prefix. -/
theorem strip_make_ordinary_top (k : Nat) (x : Skeleton (stripConfig k)) (half : StripHalf k x)
    (innerTop : ∀ i, x 3 (stripInner k i) = .N) (rightTop : x 3 (stripRight k) = .N) :
    SpatialMake x := by
  let w := k+2
  let d := prefixGrid x (fun _ => 3)
  have at0 (q : Fin (stripConfig k).n) : d 0 q = x 0 q := rfl
  have at1 (q : Fin (stripConfig k).n) : d 1 q = x 1 q := rfl
  have at2 (q : Fin (stripConfig k).n) : d 2 q = x 2 q := rfl
  have at3 (q : Fin (stripConfig k).n) : d 3 q = .empty := rfl
  have innerAt (q : Fin (stripConfig k).n) (lo : 0 < q.val) (hi : q.val < k+1) :
      ∃ i, q = stripInner k i := by
    refine ⟨⟨q.val-1,by omega⟩,Fin.ext ?_⟩
    change q.val = q.val-1+1
    omega
  have noTopCrystal (q : Fin (stripConfig k).n) : x 3 q ≠ .C := by
    by_cases left : q.val = 0
    · have eq : q = 0 := Fin.ext left
      subst q
      rcases half.leftTop with g | g <;> simp [g]
    · by_cases right : q.val = k+1
      · have eq : q = stripRight k := Fin.ext right
        simp [eq,rightTop]
      · by_cases past : k+2 ≤ q.val
        · simp [half.confined 3 q past]
        · obtain ⟨i,rfl⟩ := innerAt q (by omega) (by omega)
          simp [innerTop i]
  have legal : A d := columnPrefix_preserves_A half.admissible (by
    intro q
    refine ⟨3,by change 3 ≤ 4; decide,fun _ => rfl,?_⟩
    intro z crystal
    rcases strip_row_cases z with rfl | rfl | rfl | rfl
    · change 0 < 3; decide
    · change 1 < 3; decide
    · change 2 < 3; decide
    · exact (noTopCrystal q crystal).elim)
  have solidEnd (q : Fin (stripConfig k).n) (atEnd : q = 0 ∨ q = stripRight k) :
      ∀ z : Fin 4, 0 < z.val → d z q ≠ .empty →
        d ⟨z.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ q ≠ .empty := by
    intro z positive live
    rcases strip_row_cases z with rfl | rfl | rfl | rfl
    · contradiction
    · change x 0 q ≠ .empty
      rcases atEnd with rfl | rfl
      · exact half.leftGround
      · exact half.rightFull 0
    · change x 1 q ≠ .empty
      rcases atEnd with rfl | rfl
      · rcases half.leftLow with g | g <;> simp [g]
      · exact half.rightFull 1
    · exact (live (at3 q)).elim
  let source (q : Fin (stripConfig k).n) : Fin (stripConfig k).n :=
    ⟨q.val-w,Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.isLt⟩
  let y : Skeleton (stripConfig k) := fun z q => if w ≤ q.val then d z (source q) else .empty
  have normalize : rotate y w = d := by
    funext z q
    have qFit : q.val < 2*w := q.isLt
    have wFit : w < 2*w := by dsimp [w]; omega
    have atBack : (unturnCol q w).val = (q.val+w) % (2*w) := by
      change (q.val+2*w-w%(2*w))%(2*w) = _
      rw [Nat.mod_eq_of_lt wFit,show q.val+2*w-w=q.val+w by omega]
    change (if w ≤ (unturnCol q w).val then d z (source (unturnCol q w)) else .empty) = d z q
    by_cases front : q.val < w
    · have read : (unturnCol q w).val = q.val+w := atBack.trans (Nat.mod_eq_of_lt (by omega))
      have back : w ≤ (unturnCol q w).val := by omega
      have same : source (unturnCol q w) = q := Fin.ext (by change (unturnCol q w).val-w = q.val; omega)
      simp [back,same]
    · have read : (unturnCol q w).val = q.val-w := by
        rw [atBack,show q.val+w=(q.val-w)+2*w by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
      have back : ¬ w ≤ (unturnCol q w).val := by omega
      have vacant : d z q = .empty := by simp [d,prefixGrid,half.confined z q (by omega)]
      simp [back,vacant]
  have stableStages (t : Nat) (bound : t ≤ w) : G (stripPeelPrefix k t y) := by
    let stage := stripPeelPrefix k t y
    have dataCell (z : Fin 4) (q : Fin (stripConfig k).n) (lo : w ≤ q.val) (hi : q.val < t+w) :
        stage z q = d z (source q) := by simp [stage,stripPeelPrefix,y,← show w=k+2 from rfl,lo,hi]
    have scaffold (z : Fin 4) (q : Fin (stripConfig k).n) (lo : t ≤ q.val) (hi : q.val < w) :
        stage z q = .N := by simp [stage,stripPeelPrefix,← show w=k+2 from rfl,lo,hi,Nat.not_le_of_lt hi]
    have offStage (z : Fin 4) (q : Fin (stripConfig k).n)
        (nd : ¬ (w ≤ q.val ∧ q.val < t+w)) (ns : ¬ (t ≤ q.val ∧ q.val < w)) :
        stage z q = .empty := by simp [stage,stripPeelPrefix,← show w=k+2 from rfl,nd,ns]
    by_cases zero : t = 0
    · subst t
      apply solid_columns_grounded
      intro z q _ live
      change stage ⟨z.val-1,_⟩ q ≠ .empty
      by_cases h : q.val < w
      · rw [scaffold _ q (Nat.zero_le _) h]; decide
      · exact (live (offStage _ q (by omega) (by omega))).elim
    · let left : Fin (stripConfig k).n := ⟨w,by change w < 2*w; dsimp [w]; omega⟩
      have readLeft : source left = 0 := Fin.ext (by change w-w = 0; omega)
      have band (q : Fin (stripConfig k).n) (lo : w ≤ q.val) (hi : q.val ≤ w+min (t-1) k) :
          stage 1 q = .N ∨ stage 1 q = .C := by
        rw [dataCell 1 q lo (by omega),at1]
        by_cases edge : q.val = w
        · have eq : source q = 0 := Fin.ext (by change q.val-w = 0; omega)
          simpa [eq] using half.leftLow
        · obtain ⟨i,h⟩ := innerAt (source q) (by change 0 < q.val-w; omega)
            (by change q.val-w < k+1; omega)
          exact Or.inl (h ▸ half.innerLow i)
      refine strip_grounded_of_band stage 1 left (w+min (t-1) k) (by change 0 < 1; decide) ?_ band ?_
      · change stage 0 left ≠ .empty
        rw [dataCell 0 left (by change w ≤ w; omega) (by change w < t+w; omega),readLeft,at0]
        exact half.leftGround
      · intro z q positive live
        by_cases putPillar : t ≤ q.val ∧ q.val < w
        · exact Or.inl (by rw [scaffold _ q putPillar.1 putPillar.2]; decide)
        · by_cases putData : w ≤ q.val ∧ q.val < t+w
          · have sourceBound : (source q).val ≤ k+1 := by change q.val-w ≤ k+1; dsimp [w] at *; omega
            rcases strip_row_cases z with rfl | rfl | rfl | rfl
            · contradiction
            · by_cases endpoint : q.val = w ∨ q.val = w+(k+1)
              · left
                change stage 0 q ≠ .empty
                rw [dataCell 0 q putData.1 putData.2,at0]
                rcases endpoint with low | high
                · have eq : source q = 0 := Fin.ext (by change q.val-w = 0; omega)
                  simpa [eq] using half.leftGround
                · have eq : source q = stripRight k := Fin.ext (by change q.val-w = k+1; omega)
                  simpa [eq] using half.rightFull 0
              · exact Or.inr ⟨rfl,putData.1,by change q.val ≤ w+min (t-1) k; omega⟩
            · left
              change stage 1 q ≠ .empty
              rw [dataCell 1 q putData.1 putData.2,at1]
              by_cases low : q.val = w
              · have eq : source q = 0 := Fin.ext (by change q.val-w=0; omega)
                rcases half.leftLow with g | g <;> simp [eq,g]
              · by_cases high : q.val = w+(k+1)
                · have eq : source q = stripRight k := Fin.ext (by change q.val-w=k+1; omega)
                  simpa [eq] using half.rightFull 1
                · obtain ⟨i,eq⟩ := innerAt (source q) (by change 0 < q.val-w; omega)
                    (by change q.val-w < k+1; omega)
                  simp [eq,half.innerLow i]
            · exact (live ((dataCell 3 q putData.1 putData.2).trans (at3 _))).elim
          · exact (live (offStage z q putData putPillar)).elim
  have yMade : SpatialMake y := by
    refine strip_make_peel_chain_right k y (fun z q h => by
      simp [y,show ¬ w ≤ q.val by omega]) (fun t b => grounded_stable _ (stableStages t b)) ?_ ?_
    · intro t _
      by_cases zero : t = 0
      · subst t
        exact ⟨0,0,by simp [spatial,stripPeelPrefix,show (0:Nat) < k+2 by omega]⟩
      · let q : Fin (stripConfig k).n := ⟨w,by change w < 2*w; dsimp [w]; omega⟩
        have atStart : source q = 0 := Fin.ext (by change w-w = 0; omega)
        have eq : stripPeelPrefix k t y 0 q = x 0 0 := by
          have fit : q.val < t+w := by change w < t+w; omega
          simp [stripPeelPrefix,y,← show w=k+2 from rfl,q,fit,atStart,at0]
        exact ⟨0,q,fun absent => half.leftGround (eq.symm.trans absent)⟩
    · intro t bound
      let focus := peelRightFocus k t bound
      let pillar := peelRightPillar k t bound
      obtain ⟨distinct,adjacent⟩ := strip_peel_right_adjacent k t bound
      have cell (z : Fin 4) : y z focus = d z (source focus) := by
        simp [y,show w ≤ focus.val by change w ≤ t+w; omega]
      have focusSource : (source focus).val = t := by change t+w-w=t; omega
      have colEq : (fun z => y z focus) = fun z => d z (source focus) := funext cell
      have good := legal (source focus)
      dsimp only
      change SpatialMake (stripPillarColumn k focus pillar (fun z => y z focus)) ∧
        Stable (stripPillarColumn k focus pillar (fun z => y z focus))
      rw [colEq]
      refine ⟨?_,grounded_stable _ (stripPillarColumn_grounded k focus pillar distinct adjacent _ good)⟩
      by_cases edge : t = 0 ∨ t = k+1
      · have atEnd : source focus = 0 ∨ source focus = stripRight k := by
          rcases edge with low | high
          · exact Or.inl (Fin.ext (focusSource.trans low))
          · exact Or.inr (Fin.ext (focusSource.trans high))
        apply strip_make_col_with_pillar_of_solid k focus pillar distinct _ good _ (solidEnd _ atEnd)
        rcases atEnd with h | h
        · exact ⟨0,by simpa only [at0,h] using half.leftGround⟩
        · exact ⟨0,by simpa only [at0,h] using half.rightFull 0⟩
      · obtain ⟨i,h⟩ := innerAt (source focus) (by omega) (by omega)
        by_cases crystal : x 2 (stripInner k i) = .C
        · have profile : (fun z => d z (source focus)) = fourRowColumn .empty .N .C .empty := by
            funext z
            rcases strip_row_cases z with rfl | rfl | rfl | rfl
            · exact (at0 _).trans (h ▸ half.innerGround i)
            · exact (at1 _).trans (h ▸ half.innerLow i)
            · exact (at2 _).trans (h ▸ crystal)
            · rfl
          rw [profile]
          exact strip_make_right_donor_NC k t bound
        · apply strip_make_col_with_pillar_of_no_crystal k focus pillar distinct adjacent _ good
          intro z
          rcases strip_row_cases z with rfl | rfl | rfl | rfl
          · simp [at0,h,half.innerGround]
          · simp [at1,h,half.innerLow]
          · simpa [at2,h] using crystal
          · simp [at3]
  have made : SpatialMake d := normalize ▸ peel_rotate_make yMade w
  exact strip_make_of_ordinary_top_prefix k x half innerTop rightTop made

end TMAM
