import TMAM.GeneralTenSixFront

namespace TMAM

local macro "close%" mod:ident name:ident : term =>
  return Lean.mkIdent ((Lean.Name.num (Lean.Name.str `_private.TMAM mod.getId.toString) 0 |>.str "TMAM").append name.getId)

private abbrev topSpine (c : Config) : Skeleton c := fun z q =>
  if q.val = c.n / 2 - 1 ∧ z.val < 6 then
    if z.val = 1 ∨ z.val = 4 then .N else .C
  else .empty

private theorem topSpine_live (c : Config) (z : Fin c.H) (q : Fin c.n) :
    topSpine c z q ≠ .empty ↔ q.val = c.n / 2 - 1 ∧ z.val < 6 := by
  by_cases hit : q.val = c.n / 2 - 1 ∧ z.val < 6 <;>
    by_cases ordinary : z.val = 1 ∨ z.val = 4 <;> simp [topSpine,hit,ordinary]

private theorem topSpine_make (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H) :
    SpatialMake (topSpine c) := by
  apply generalTenSix_packed_band_make _ 1 6 (by decide) (by omega) (by decide) high
  · intro z q h hz
    have col : q.val = c.n / 2 - 1 := by omega
    by_cases ordinary : z.val = 1 ∨ z.val = 4 <;> simp [topSpine,col,hz,ordinary]
  · intro z q off
    by_cases live : q.val = c.n / 2 - 1 ∧ z.val < 6
    · exact (off ⟨⟨by omega,by omega⟩,live.2⟩).elim
    · simp [topSpine,live]

private abbrev pinScaffold (c : Config) : Skeleton c := (close% GeneralTenSixFront spineScaffold)

private theorem pinScaffold_live (c : Config) (z : Fin c.H) (q : Fin c.n) :
    pinScaffold c z q ≠ .empty ↔ q.val = c.n / 2 - 2 ∧ z.val < 6 := by
  change (if q.val = c.n / 2 - 2 ∧ z.val < 6 then if z.val = 1 then Role.P else .N else .empty) ≠ .empty ↔ _
  by_cases hit : q.val = c.n / 2 - 2 ∧ z.val < 6 <;> by_cases pin : z.val = 1 <;> simp [hit,pin]

private theorem pinScaffold_make (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H) :
    SpatialMake (pinScaffold c) := by
  apply crystal_free_make_of_grounded
  · apply solid_columns_grounded
    intro z q _ present
    obtain ⟨col,row⟩ := (pinScaffold_live c z q).mp present
    exact (pinScaffold_live c _ _).mpr ⟨col,by change z.val - 1 < 6; omega⟩
  · intro z q
    change (if q.val = c.n / 2 - 2 ∧ z.val < 6 then if z.val = 1 then Role.P else .N else .empty) ≠ .C
    split
    · split <;> decide
    · decide
  · refine ⟨⟨0,by omega⟩,⟨c.n / 2 - 2,by omega⟩,(pinScaffold_live c _ _).mpr ?_⟩
    exact ⟨rfl,by change 0 < 6; decide⟩

private def toppedPair (c : Config) : Skeleton c := fun z q =>
  if q.val = c.n / 2 - 1 then topSpine c z q else pinScaffold c z q

private theorem toppedPair_live (c : Config) (_wide : 10 ≤ c.n) (z : Fin c.H) (q : Fin c.n) :
    toppedPair c z q ≠ .empty ↔ (q.val = c.n / 2 - 1 ∨ q.val = c.n / 2 - 2) ∧ z.val < 6 := by
  by_cases edge : q.val = c.n / 2 - 1
  · simpa [toppedPair,edge] using topSpine_live c z q
  · simp [toppedPair,edge,pinScaffold_live]

private theorem toppedPair_make (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H) :
    SpatialMake (toppedPair c) := by
  let seam := c.n / 2 - 1
  have seamFit : seam < c.n := by dsimp [seam]; omega
  have takes (q : Fin c.n) (col : q.val = seam) : stripWindowKeeps (c := c) seam q = true := by
    change decide ((q.val + c.n - seam % c.n) % c.n < c.n / 2) = true
    rw [col,Nat.mod_eq_of_lt seamFit,show seam + c.n - seam = c.n by omega,Nat.mod_self]
    exact decide_eq_true (by omega)
  have leaves (q : Fin c.n) (col : q.val = c.n / 2 - 2) : stripWindowKeeps (c := c) seam q = false := by
    change decide ((q.val + c.n - seam % c.n) % c.n < c.n / 2) = false
    rw [col,Nat.mod_eq_of_lt seamFit,show c.n / 2 - 2 + c.n - seam = c.n - 1 by dsimp [seam]; omega,
      Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by omega)
  have inA z q (out : stripWindowKeeps (c := c) seam q = false) : topSpine c z q = .empty := by
    by_cases h : topSpine c z q = .empty
    · exact h
    · rw [takes q ((topSpine_live c z q).mp h).1] at out
      cases out
  have inB z q (out : stripWindowKeeps (c := c) seam q = true) : pinScaffold c z q = .empty := by
    by_cases h : pinScaffold c z q = .empty
    · exact h
    · rw [leaves q ((pinScaffold_live c z q).mp h).1] at out
      cases out
  have made := strip_make_merge_at (topSpine c) (pinScaffold c) seam (topSpine_make c wide high)
    (pinScaffold_make c wide high)
    ((close% GeneralTenSixMake packedColumns_stable) _ _ 6 (topSpine_live c))
    ((close% GeneralTenSixMake packedColumns_stable) _ _ 6 (pinScaffold_live c)) inA inB
  have eq : (fun z q => if stripWindowKeeps (c := c) seam q then topSpine c z q else pinScaffold c z q) = toppedPair c := by
    funext z q
    by_cases focus : q.val = c.n / 2 - 1
    · simp [toppedPair,focus,takes q focus]
    · cases side : stripWindowKeeps (c := c) seam q
      · simp [toppedPair,focus]
      · have empty : topSpine c z q = .empty := by simp [topSpine,focus]
        simp [toppedPair,focus,empty,inB z q side]
  exact eq ▸ made

private abbrev groundCrystal (c : Config) : Skeleton c := (close% GeneralTenSixFront floorTrigger) c
private def topReleaseFeed (c : Config) := mergeHalves (toppedPair c) (groundCrystal c)

private theorem topReleaseFeed_make (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H) :
    SpatialMake (topReleaseFeed c) := by
  apply strip_make_merge_stable _ _ (toppedPair_make c wide high)
    ((close% GeneralTenSixFront floorTrigger_make) c wide high)
    ((close% GeneralTenSixMake packedColumns_stable) _ _ 6 (toppedPair_live c wide))
    ((close% GeneralTenSixFront floorTrigger_stable) c)
  · intro z q out
    simp [Side.keeps] at out
    have noEdge : q.val ≠ c.n / 2 - 1 := by omega
    have noScaffold : q.val ≠ c.n / 2 - 2 := by omega
    change (if q.val = c.n / 2 - 1 then _ else
      if q.val = c.n / 2 - 2 ∧ z.val < 6 then if z.val = 1 then Role.P else .N else .empty) = .empty
    simp [noEdge,noScaffold]
  · intro z q out
    simp [Side.keeps] at out
    have off : q.val ≠ c.n / 2 := by omega
    change (if q.val = c.n / 2 ∧ z.val = 0 then Role.C else .empty) = .empty
    simp [off]

private abbrev padFrame (c : Config) := (close% GeneralTenSixFamily padGrid) c (c.n / 2 - 5)

private theorem readPinScaffold (c : Config) (z : Fin c.H) (q : Fin c.n) :
    pinScaffold c z q = (if q.val = c.n / 2 - 2 ∧ z.val < 6 then if z.val = 1 then .P else .N else .empty) := rfl

private theorem readGroundCrystal (c : Config) (z : Fin c.H) (q : Fin c.n) :
    groundCrystal c z q = (if q.val = c.n / 2 ∧ z.val = 0 then .C else .empty) := rfl

private theorem topFeed_padded (c : Config) (wide : 10 ≤ c.n) : topReleaseFeed c =
    padFrame c (topReleaseFeed tenSix) := by
  funext z q
  let w := c.n / 2
  let start := w - 5
  have wu : 5 ≤ w := by dsimp [w]; omega
  change topReleaseFeed c z q = (if h : start ≤ q.val ∧ q.val < start + 10 then
    Grid.raw .empty (topReleaseFeed tenSix) ⟨z.val,⟨q.val-start,by change q.val-start < 10; omega⟩⟩ else .empty)
  by_cases inside : start ≤ q.val ∧ q.val < start + 10
  · rw [dite_eq_left inside]
    have a : (q.val = w - 2) = (q.val - start = 3) := propext (by dsimp [start]; omega)
    have b : (q.val = w - 1) = (q.val - start = 4) := propext (by dsimp [start]; omega)
    have d : (q.val = w) = (q.val - start = 5) := propext (by dsimp [start]; omega)
    have side : (q.val < w) = (q.val - start < 5) := propext (by dsimp [start]; omega)
    by_cases row : z.val < 6
    · simp [topReleaseFeed,mergeHalves,Side.keeps,Grid.raw,row,toppedPair,topSpine,
        readPinScaffold, readGroundCrystal,
        show c.n / 2 = w from rfl,side,a,b,d]
    · have zero : z.val ≠ 0 := by omega
      simp [topReleaseFeed,mergeHalves,toppedPair,topSpine,Grid.raw,row,zero,
        readPinScaffold, readGroundCrystal]
  · rw [dite_eq_right inside]
    have a : q.val ≠ w - 2 := by dsimp [start] at inside; omega
    have b : q.val ≠ w - 1 := by dsimp [start] at inside; omega
    have d : q.val ≠ w := by dsimp [start] at inside; omega
    simp [topReleaseFeed,mergeHalves,toppedPair,
      readPinScaffold, readGroundCrystal,
      show c.n / 2 = w from rfl,a,b,d]

/-- The top-crystal donor after its floor crystal has been broken across the seam. -/
def releasedTopSpine10 : Skeleton tenSix :=
  (close% GeneralTenSixWitness tenSixGrid) (rows10% ["...NN", "...P", "...NC", "...NC", "...NN", "...NC"])

private theorem padFrame_live (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H)
    (x : Skeleton tenSix) (live : NonemptyGrid spatial x) : NonemptyGrid spatial (padFrame c x) := by
  obtain ⟨z,q,hit⟩ := live
  let room := (close% GeneralTenSixFamily seamRoom) c wide
  refine ⟨z.castLE high,(close% GeneralTenSixFamily shiftCol) _ room q,?_⟩
  change padFrame c x (z.castLE high) ((close% GeneralTenSixFamily shiftCol) _ room q) ≠ .empty
  exact fun empty => hit (((close% GeneralTenSixFamily padGrid_read) c _ room high x z q).symm.trans empty)

/-- The upper crystal survives the same seam release as the lower spine. -/
theorem generalTenSix_released_top_spine_make (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H) :
    SpatialMake (padFrame c releasedTopSpine10) := by
  have far : ∀ (z : Fin 6) (q : Fin 10), 9 ≤ q.val → topReleaseFeed tenSix z q = .empty := by decide +kernel
  have localCut : cut spatial (topReleaseFeed tenSix) .front = releasedTopSpine10 := by
    apply (close% GeneralTenSixWitness grid_ext10)
    decide +kernel
  have same : cut spatial (topReleaseFeed c) .front = padFrame c releasedTopSpine10 := by
    rw [topFeed_padded c wide, (close% GeneralTenSixFamily padGrid_cut) c wide high _ far, localCut]
  have live : NonemptyGrid spatial (padFrame c releasedTopSpine10) :=
    padFrame_live c wide high _ ⟨0,3,by decide⟩
  have cutLive : NonemptyGrid spatial (cut spatial (topReleaseFeed c) .front) := same.symm ▸ live
  have cutMade : SpatialMake (cut spatial (topReleaseFeed c) .front) :=
    .unary (.cut .front) (topReleaseFeed_make c wide high) cutLive
  exact same ▸ cutMade

private abbrev colBase (c : Config) := c.n / 2 - 5

private theorem padFrame_stable (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H)
    (x : Skeleton tenSix) (stable : Stable x) (far : ∀ z q, 9 ≤ q.val → x z q = .empty) :
    Stable (padFrame c x) := by
  unfold Stable at stable ⊢
  rw [(close% GeneralTenSixFamily padGrid_spatial) c _ ((close% GeneralTenSixFamily seamRoom) c wide) high x far,
    stable]

private theorem padFrame_cell {c : Config} (x : Skeleton tenSix) (z : Fin c.H) (q : Fin c.n) :
    padFrame c x z q = if h : colBase c ≤ q.val ∧ q.val < colBase c + 10 ∧ z.val < 6 then
      x ⟨z.val,h.2.2⟩ ⟨q.val-colBase c,by change q.val-colBase c < 10; omega⟩ else .empty := by
  change (if h : colBase c ≤ q.val ∧ q.val < colBase c + 10 then
    Grid.raw .empty x ⟨z.val,⟨q.val-colBase c,by change q.val-colBase c < 10; omega⟩⟩ else .empty) = _
  by_cases inside : colBase c ≤ q.val ∧ q.val < colBase c + 10 <;>
    by_cases fits : z.val < 6 <;> simp [Grid.raw,inside,fits,show colBase c = c.n / 2 - 5 from rfl] at *

private theorem window_mem (c : Config) (wide : 10 ≤ c.n) (start : Nat) (hs : start ≤ 5)
    (i : Fin 10) (ih : i.val < 9) (q : Fin c.n) (atCol : q.val = colBase c + i.val) :
    stripWindowKeeps (c := c) (colBase c + start) q = decide (start ≤ i.val ∧ i.val < start + c.n / 2) := by
  have cap : colBase c + 10 ≤ c.n := (close% GeneralTenSixFamily seamRoom) c wide
  have w : 5 ≤ c.n / 2 := by omega
  have startLt : colBase c + start < c.n := by omega
  change decide ((q.val + c.n - (colBase c + start) % c.n) % c.n < c.n / 2) = _
  rw [Nat.mod_eq_of_lt startLt,atCol]
  by_cases forward : start ≤ i.val
  · rw [show colBase c + i.val + c.n - (colBase c + start) = i.val - start + c.n by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro back
      omega
    · intro impossible
      omega

private theorem padFrame_in_window (c : Config) (wide : 10 ≤ c.n) (x : Skeleton tenSix)
    (start : Nat) (hs : start ≤ 5) (far : ∀ z q, 9 ≤ q.val → x z q = .empty)
    (inside : ∀ z q, x z q ≠ .empty → start ≤ q.val ∧ q.val < start + c.n / 2)
    (z : Fin c.H) (q : Fin c.n) (off : stripWindowKeeps (c := c) (colBase c+start) q = false) :
    padFrame c x z q = .empty := by
  rw [padFrame_cell]
  split
  · rename_i h
    let i : Fin 10 := ⟨q.val-colBase c,by change q.val-colBase c < 10; omega⟩
    let r : Fin 6 := ⟨z.val,h.2.2⟩
    change x r i = .empty
    by_cases empty : x r i = .empty
    · exact empty
    · have col : q.val = colBase c + i.val := by dsimp [i]; omega
      have near : i.val < 9 := Nat.lt_of_not_ge fun hi => empty (far r i hi)
      rw [window_mem c wide start hs i near q col,decide_eq_true (inside r i empty)] at off
      cases off
  · rfl

private theorem padFrame_outside_window (c : Config) (wide : 10 ≤ c.n) (x : Skeleton tenSix)
    (start : Nat) (hs : start ≤ 5) (far : ∀ z q, 9 ≤ q.val → x z q = .empty)
    (outside : ∀ z q, x z q ≠ .empty → ¬ (start ≤ q.val ∧ q.val < start + c.n / 2))
    (z : Fin c.H) (q : Fin c.n) (on : stripWindowKeeps (c := c) (colBase c+start) q = true) :
    padFrame c x z q = .empty := by
  rw [padFrame_cell]
  split
  · rename_i h
    let i : Fin 10 := ⟨q.val-colBase c,by change q.val-colBase c < 10; omega⟩
    let r : Fin 6 := ⟨z.val,h.2.2⟩
    change x r i = .empty
    by_cases empty : x r i = .empty
    · exact empty
    · have col : q.val = colBase c + i.val := by dsimp [i]; omega
      have near : i.val < 9 := Nat.lt_of_not_ge fun hi => empty (far r i hi)
      rw [window_mem c wide start hs i near q col,decide_eq_false (outside r i empty)] at on
      cases on
  · rfl

private def clipLocal (x : Skeleton tenSix) (start width : Nat) : Skeleton tenSix :=
  fun z q => if start ≤ q.val ∧ q.val < start+width then x z q else .empty

private theorem padFrame_window_mask (c : Config) (wide : 10 ≤ c.n) (x : Skeleton tenSix)
    (start : Nat) (hs : start ≤ 5) (far : ∀ z q, 9 ≤ q.val → x z q = .empty) :
    stripWindowMask (padFrame c x) (colBase c+start) = padFrame c (clipLocal x start (c.n/2)) := by
  funext z q
  simp only [stripWindowMask,padFrame_cell]
  by_cases h : colBase c ≤ q.val ∧ q.val < colBase c + 10 ∧ z.val < 6
  · simp only [dite_eq_left h]
    let i : Fin 10 := ⟨q.val-colBase c,by change q.val-colBase c < 10; omega⟩
    let r : Fin 6 := ⟨z.val,h.2.2⟩
    change (if stripWindowKeeps (c := c) (colBase c + start) q then x r i else .empty) =
      clipLocal x start (c.n/2) r i
    by_cases near : i.val < 9
    · have col : q.val = colBase c + i.val := by dsimp [i]; omega
      rw [window_mem c wide start hs i near q col]
      simp [clipLocal]
    · simp [clipLocal,far r i (by omega)]
  · simp only [dite_eq_right h,ite_self]

/-- A stable local window can be cut from a wider manufactured scaffold. -/
theorem generalTenSix_pad_window_make (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H)
    (input target : Skeleton tenSix) (start : Nat) (hs : start ≤ 5)
    (made : SpatialMake (padFrame c input))
    (far : ∀ z q, 9 ≤ q.val → input z q = .empty)
    (equal : clipLocal input start (c.n/2) = target)
    (crystals : ∀ z q, input z q = .C → start ≤ q.val ∧ q.val < start+c.n/2)
    (stable : Stable target) (live : NonemptyGrid spatial target) : SpatialMake (padFrame c target) := by
  have mask := (padFrame_window_mask c wide input start hs far).trans (congrArg (padFrame c) equal)
  have noLoss (z : Fin c.H) (q : Fin c.n) (crystal : padFrame c input z q = .C) :
      stripWindowKeeps (c := c) (colBase c+start) q = true := by
    rw [padFrame_cell] at crystal
    split at crystal
    · rename_i h
      let i : Fin 10 := ⟨q.val-colBase c,by change q.val-colBase c < 10; omega⟩
      let r : Fin 6 := ⟨z.val,h.2.2⟩
      change input r i = .C at crystal
      have near : i.val < 9 := Nat.lt_of_not_ge fun hi => Role.noConfusion ((far r i hi).symm.trans crystal)
      have col : q.val = colBase c + i.val := by dsimp [i]; omega
      rw [window_mem c wide start hs i near q col]
      exact decide_eq_true (crystals r i crystal)
    · cases crystal
  have targetFar : ∀ z q, 9 ≤ q.val → target z q = .empty := by
    intro z q out
    rw [← equal]
    simp [clipLocal,far z q out]
  exact mask ▸ strip_make_window_mask (padFrame c input) (colBase c+start) made noLoss
    (mask.symm ▸ padFrame_stable c wide high target stable targetFar)
    (mask.symm ▸ padFrame_live c wide high target live)

private def joinLocal (a b : Skeleton tenSix) (seam : Nat) : Skeleton tenSix :=
  fun z q => if q.val < seam then a z q else b z q

/-- A rotation aligns the exchange seam with the local split of the two donors. -/
theorem generalTenSix_pad_merge_make (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H)
    (a b : Skeleton tenSix) (seam : Nat) (hs : seam ≤ 5)
    (madeA : SpatialMake (padFrame c a)) (madeB : SpatialMake (padFrame c b))
    (stableA : Stable a) (stableB : Stable b)
    (left : ∀ z q, a z q ≠ .empty → q.val < seam)
    (right : ∀ z q, b z q ≠ .empty → seam ≤ q.val ∧ q.val < seam + 5 ∧ q.val < 9) :
    SpatialMake (padFrame c (joinLocal a b seam)) := by
  have w : 5 ≤ c.n / 2 := by omega
  have farA z q (out : 9 ≤ q.val) : a z q = .empty := by
    by_cases h : a z q = .empty
    · exact h
    · have := left z q h
      omega
  have farB z q (out : 9 ≤ q.val) : b z q = .empty := by
    by_cases h : b z q = .empty
    · exact h
    · have := (right z q h).2.2
      omega
  have steadyA := padFrame_stable c wide high a stableA farA
  have steadyB := padFrame_stable c wide high b stableB farB
  have made := strip_make_merge_at (padFrame c b) (padFrame c a) (colBase c+seam) madeB madeA steadyB steadyA
    (padFrame_in_window c wide b seam hs farB (fun z q hit => by
      have ⟨lower,upper,_⟩ := right z q hit
      exact ⟨lower,by omega⟩))
    (padFrame_outside_window c wide a seam hs farA (fun z q hit => by
      have h := left z q hit
      omega))
  have same : (fun z q => if stripWindowKeeps (c := c) (colBase c+seam) q then padFrame c b z q else padFrame c a z q) =
      padFrame c (joinLocal a b seam) := by
    funext z q
    simp only [padFrame_cell]
    by_cases h : colBase c ≤ q.val ∧ q.val < colBase c + 10 ∧ z.val < 6
    · simp only [dite_eq_left h]
      let i : Fin 10 := ⟨q.val-colBase c,by change q.val-colBase c < 10; omega⟩
      let r : Fin 6 := ⟨z.val,h.2.2⟩
      change (if stripWindowKeeps (c := c) (colBase c+seam) q then b r i else a r i) = joinLocal a b seam r i
      by_cases near : i.val < 9
      · have atCol : q.val = colBase c + i.val := by dsimp [i]; omega
        rw [window_mem c wide seam hs i near q atCol]
        by_cases l : i.val < seam
        · have off : ¬ (seam ≤ i.val ∧ i.val < seam + c.n/2) := by omega
          simp [joinLocal,l,off]
        · by_cases rIn : i.val < seam + c.n / 2
          · have on : seam ≤ i.val ∧ i.val < seam + c.n/2 := ⟨by omega,rIn⟩
            simp [joinLocal,l,on]
          · have emptyA : a r i = .empty := by
              by_cases eq : a r i = .empty
              · exact eq
              · exact (l (left r i eq)).elim
            have emptyB : b r i = .empty := by
              by_cases eq : b r i = .empty
              · exact eq
              · have := (right r i eq).2.1
                omega
            simp [joinLocal,emptyA,emptyB]
      · simp [joinLocal,farA r i (by omega),farB r i (by omega)]
    · simp only [dite_eq_right h,ite_self]
  exact same ▸ made

private def toothLocal (foot tooth : Nat) (teeth : Nat → Bool) : Skeleton tenSix := fun z q =>
  if q.val = foot ∨ (q.val = tooth ∧ teeth z.val = true) then .N else .empty

private theorem toothLocal_make (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H)
    (foot tooth : Nat) (hf : foot < 9) (ht : tooth < 9) (adj : foot + 1 = tooth)
    (teeth : Nat → Bool) : SpatialMake (padFrame c (toothLocal foot tooth teeth)) := by
  have room : colBase c + 10 ≤ c.n := (close% GeneralTenSixFamily seamRoom) c wide
  let a : Fin c.n := ⟨colBase c + foot,by omega⟩
  let b : Fin c.n := ⟨colBase c + tooth,by omega⟩
  have near : ringAdjacent b a = true := by
    apply Bool.or_eq_true_iff.mpr
    right
    change ((colBase c+foot+1) % c.n == colBase c+tooth) = true
    rw [Nat.mod_eq_of_lt (by omega)]
    exact beq_iff_eq.mpr (by omega)
  have same : padFrame c (toothLocal foot tooth teeth) =
      (close% GeneralTenSixFront ordinaryTeeth) a b 6 teeth := by
    funext z q
    rw [padFrame_cell]
    have ea : (q = a) ↔ q.val = colBase c+foot := ⟨fun e => congrArg Fin.val e,fun e => Fin.ext e⟩
    have eb : (q = b) ↔ q.val = colBase c+tooth := ⟨fun e => congrArg Fin.val e,fun e => Fin.ext e⟩
    change _ = (if z.val < 6 ∧ (q = a ∨ (q = b ∧ teeth z.val = true)) then Role.N else Role.empty)
    simp only [ea,eb]
    by_cases fit : colBase c ≤ q.val ∧ q.val < colBase c+10 ∧ z.val < 6
    · have fa : (q.val - colBase c = foot) ↔ q.val = colBase c+foot := by omega
      have fb : (q.val - colBase c = tooth) ↔ q.val = colBase c+tooth := by omega
      simp [fit,toothLocal,fa,fb]
    · have off : ¬ (z.val < 6 ∧ (q.val = colBase c+foot ∨ q.val = colBase c+tooth ∧ teeth z.val = true)) := by
        intro ⟨row,col⟩
        apply fit
        rcases col with e | ⟨e,_⟩ <;> omega
      rw [dite_eq_right fit,ite_eq_right off]
  rw [same]
  exact generalTenSix_ordinary_teeth_make a b 6 (by decide) high near teeth

private def collar10 : Skeleton tenSix := toothLocal 5 5 (fun _ => false)

private theorem collar_made (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H) :
    SpatialMake (padFrame c collar10) := by
  have eq : collar10 = toothLocal 5 6 (fun _ => false) := by
    funext z q
    simp [collar10,toothLocal]
  rw [eq]
  exact toothLocal_make c wide high 5 6 (by decide) (by decide) rfl _

private def rightOnCollar10 : Skeleton tenSix :=
  (close% GeneralTenSixWitness tenSixGrid) (rows10% ["....NN", ".....N", "....CN", "....CN", "....NN", "....CN"])

private theorem rightOnCollar_made (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H) :
    SpatialMake (padFrame c rightOnCollar10) := by
  let x := joinLocal releasedTopSpine10 collar10 5
  have made : SpatialMake (padFrame c x) := by
    apply generalTenSix_pad_merge_make c wide high _ _ 5 (by decide)
      (generalTenSix_released_top_spine_make c wide high) (collar_made c wide high)
    · apply (close% GeneralTenSixWitness grid_ext10)
      decide +kernel
    · apply grounded_stable
      apply solid_columns_grounded
      intro z q _ live
      have atCollar : q.val = 5 := by by_cases h : q.val = 5; exact h; simp [collar10,toothLocal,h] at live
      simp [collar10,toothLocal,atCollar]
    · decide +kernel
    · decide +kernel
  apply generalTenSix_pad_window_make c wide high x rightOnCollar10 4 (by decide) made
  · change ∀ z q, 9 ≤ q.val → joinLocal releasedTopSpine10 collar10 5 z q = .empty
    decide +kernel
  · apply (close% GeneralTenSixWitness grid_ext10)
    have w : 5 ≤ c.n / 2 := by omega
    intro z q
    by_cases near : q.val = 4 ∨ q.val = 5
    · have h : 4 ≤ q.val ∧ q.val < 4+c.n/2 := by rcases near with h | h <;> omega
      simp only [clipLocal,ite_eq_left h]
      have cell : ∀ z q, q.val = 4 ∨ q.val = 5 → joinLocal releasedTopSpine10 collar10 5 z q = rightOnCollar10 z q := by decide +kernel
      exact cell z q near
    · have empty : ∀ z q, ¬ (q.val = 4 ∨ q.val = 5) → rightOnCollar10 z q = .empty := by decide +kernel
      by_cases lo : 4 ≤ q.val
      · have no : ∀ z q, 4 ≤ q.val → ¬ (q.val = 4 ∨ q.val = 5) → joinLocal releasedTopSpine10 collar10 5 z q = .empty := by decide +kernel
        simp [clipLocal,show x z q = .empty from no z q lo near,empty z q near]
      · simp [clipLocal,lo,empty z q near]
  · have loc : ∀ z q, joinLocal releasedTopSpine10 collar10 5 z q = .C → q.val = 4 := by decide +kernel
    intro z q crystal
    have this := loc z q crystal
    omega
  · apply (close% GeneralTenSixWitness grid_ext10)
    decide +kernel
  · exact ⟨0,5,by decide⟩

private theorem clipLocal_of_five (x target : Skeleton tenSix) (start width : Nat) (wide : 5 ≤ width)
    (eq : clipLocal x start 5 = target)
    (bound : ∀ z q, x z q ≠ .empty → q.val < start + 5) : clipLocal x start width = target := by
  rw [← eq]
  funext z q
  by_cases empty : x z q = .empty
  · simp [clipLocal,empty]
  · have cap := bound z q empty
    by_cases startOk : start ≤ q.val <;> simp [clipLocal,startOk,cap,show q.val < start+width by omega]

private theorem tooth_peel_step (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H)
    (suffix target : Skeleton tenSix) (j : Nat) (lo : 0 < j) (hi : j < 5) (teeth : Nat → Bool)
    (made : SpatialMake (padFrame c suffix)) (stableSuffix : Stable suffix)
    (located : ∀ z q, suffix z q ≠ .empty → j+1 ≤ q.val ∧ q.val < j+5 ∧ q.val < 9)
    (eq : clipLocal (joinLocal (toothLocal (j-1) j teeth) suffix (j+1)) j 5 = target)
    (stableTarget : Stable target) (live : NonemptyGrid spatial target) : SpatialMake (padFrame c target) := by
  let a := toothLocal (j-1) j teeth
  let x := joinLocal a suffix (j+1)
  have w : 5 ≤ c.n/2 := by omega
  have ordinary z q : a z q = .empty ∨ a z q = .N := by
    simp only [a,toothLocal]
    split <;> simp
  have left z q (hit : a z q ≠ .empty) : q.val < j+1 := by
    have col : q.val = j-1 ∨ q.val = j ∧ teeth z.val = true := by
      by_cases col : q.val = j-1 ∨ q.val = j ∧ teeth z.val = true
      · exact col
      · simp [a,toothLocal,col] at hit
    rcases col with h | ⟨h,_⟩ <;> omega
  have gridBound z q (hit : x z q ≠ .empty) : q.val < j+5 ∧ q.val < 9 := by
    by_cases col : q.val < j+1
    · omega
    · have on : suffix z q ≠ .empty := by simpa [x,joinLocal,col] using hit
      exact (located z q on).2
  have localMade : SpatialMake (padFrame c x) := by
    apply generalTenSix_pad_merge_make c wide high _ _ (j+1) (by omega)
      (toothLocal_make c wide high (j-1) j (by omega) (by omega) (by omega) teeth) made
    · have near : ringAdjacent (⟨j,by change j < 10; omega⟩ : Fin tenSix.n)
          ⟨j-1,by change j-1 < 10; omega⟩ = true := by
        apply Bool.or_eq_true_iff.mpr
        right
        change ((j-1+1) % 10 == j) = true
        rw [Nat.mod_eq_of_lt (by omega)]
        exact beq_iff_eq.mpr (by omega)
      have small := generalTenSix_ordinary_teeth_make
        (c := tenSix) ⟨j-1,by change j-1 < 10; omega⟩ ⟨j,by change j < 10; omega⟩ 6
        (by decide) (by decide) near teeth
      have same : ((close% GeneralTenSixFront ordinaryTeeth) (⟨j-1,by change j-1 < 10; omega⟩ : Fin tenSix.n)
          ⟨j,by change j < 10; omega⟩ 6 teeth : Skeleton tenSix) = a := by
        funext z q
        change (if z.val < 6 ∧ (q = ⟨j-1,_⟩ ∨ q = ⟨j,_⟩ ∧ teeth z.val = true) then Role.N else .empty) = a z q
        have first : (q = ⟨j-1,by change j-1 < 10; omega⟩) ↔ q.val = j-1 := ⟨congrArg Fin.val,fun e => Fin.ext e⟩
        have second : (q = ⟨j,by change j < 10; omega⟩) ↔ q.val = j := ⟨congrArg Fin.val,fun e => Fin.ext e⟩
        simp [first,second,a,toothLocal,show z.val < 6 from z.isLt]
      exact ((crystal_free_spatialMake_iff a (fun z q => by rcases ordinary z q with h | h <;> simp [h])).mp (same ▸ small)).1
    · exact stableSuffix
    · exact left
    · intro z q hit
      have ⟨floor,cap,far⟩ := located z q hit
      exact ⟨floor,by omega,far⟩
  apply generalTenSix_pad_window_make c wide high x target j (by omega) localMade
  · intro z q far
    by_cases empty : x z q = .empty
    · exact empty
    · have := (gridBound z q empty).2
      omega
  · exact clipLocal_of_five x target j _ w eq (fun z q h => (gridBound z q h).1)
  · intro z q crystal
    by_cases col : q.val < j+1
    · rcases ordinary z q with h | h <;> simp [x,joinLocal,col,h] at crystal
    · have source : suffix z q = .C := by simpa [x,joinLocal,col] using crystal
      have ⟨floor,cap,_⟩ := located z q (by rw [source]; decide)
      omega
  · exact stableTarget
  · exact live

private def band3 : Nat → Bool := fun z => z == 2 || z == 5
private def band2 : Nat → Bool := fun z => 2 ≤ z && z ≤ 4
private def band1 : Nat → Bool := fun z => z == 2 || z == 4
private def third10 := clipLocal (joinLocal (toothLocal 2 3 band3) rightOnCollar10 4) 3 5
private def second10 := clipLocal (joinLocal (toothLocal 1 2 band2) third10 3) 2 5

/-- The right spine and all three ordinary interior columns stand on the far scaffold. -/
def tenSixInteriorOnCollar : Skeleton tenSix := clipLocal (joinLocal (toothLocal 0 1 band1) second10 2) 1 5

/-- Each of the three ordinary columns is released by a separate half-cut. -/
theorem generalTenSix_interior_make (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H) :
    SpatialMake (padFrame c tenSixInteriorOnCollar) := by
  have third : SpatialMake (padFrame c third10) := by
    apply tooth_peel_step c wide high rightOnCollar10 third10 3 (by decide) (by decide) band3 (rightOnCollar_made c wide high)
    · apply (close% GeneralTenSixWitness grid_ext10); decide +kernel
    · decide +kernel
    · rfl
    · apply (close% GeneralTenSixWitness grid_ext10); decide +kernel
    · exact ⟨0,5,by decide⟩
  have second : SpatialMake (padFrame c second10) := by
    apply tooth_peel_step c wide high third10 second10 2 (by decide) (by decide) band2 third
    · apply (close% GeneralTenSixWitness grid_ext10); decide +kernel
    · decide +kernel
    · rfl
    · apply (close% GeneralTenSixWitness grid_ext10); decide +kernel
    · exact ⟨0,5,by decide⟩
  apply tooth_peel_step c wide high second10 tenSixInteriorOnCollar 1 (by decide) (by decide) band1 second
  · apply (close% GeneralTenSixWitness grid_ext10); decide +kernel
  · decide +kernel
  · rfl
  · apply (close% GeneralTenSixWitness grid_ext10); decide +kernel
  · exact ⟨0,5,by decide⟩

private def shiftLocal (x : Skeleton tenSix) (k : Nat) : Skeleton tenSix := fun z q =>
  if h : k ≤ q.val then x z ⟨q.val-k,by have := q.isLt; omega⟩ else .empty

private theorem padFrame_shift (c : Config) (wide : 10 ≤ c.n) (x : Skeleton tenSix)
    (k : Nat) (kFit : k < 10)
    (cap : ∀ z q, x z q ≠ .empty → q.val+k < 10) :
    rotate (padFrame c x) k = padFrame c (shiftLocal x k) := by
  have room : colBase c + 10 ≤ c.n := (close% GeneralTenSixFamily seamRoom) c wide
  funext z dest
  let q := unturnCol dest k
  have move : dest = turnCol q k := (turn_unturn dest k).symm
  have modK : k % c.n = k := Nat.mod_eq_of_lt (by omega)
  have destVal : dest.val = (q.val+k) % c.n := by
    rw [move]
    change (q.val+k%c.n)%c.n = _
    rw [modK]
  change padFrame c x z q = padFrame c (shiftLocal x k) z dest
  simp only [padFrame_cell]
  by_cases fit : z.val < 6
  · let r : Fin 6 := ⟨z.val,fit⟩
    by_cases wrap : q.val+k < c.n
    · have value : dest.val = q.val+k := destVal.trans (Nat.mod_eq_of_lt wrap)
      by_cases inside : colBase c ≤ q.val ∧ q.val < colBase c+10 ∧ z.val < 6
      · let i : Fin 10 := ⟨q.val-colBase c,by change q.val-colBase c < 10; omega⟩
        rw [dite_eq_left inside]
        change x r i = _
        by_cases good : colBase c ≤ dest.val ∧ dest.val < colBase c+10 ∧ z.val < 6
        · rw [dite_eq_left good]
          have enough : k ≤ dest.val-colBase c := by omega
          simp only [shiftLocal,dite_eq_left enough]
          congr 1
          apply Fin.ext
          change q.val-colBase c = dest.val-colBase c-k
          omega
        · rw [dite_eq_right good]
          by_cases empty : x r i = .empty
          · exact empty
          · have loc := cap r i empty
            dsimp [i] at loc
            omega
      · rw [dite_eq_right inside]
        by_cases good : colBase c ≤ dest.val ∧ dest.val < colBase c+10 ∧ z.val < 6
        · rw [dite_eq_left good]
          have low : dest.val-colBase c < k := by omega
          simp [shiftLocal,show ¬ k ≤ dest.val-colBase c by omega]
        · rw [dite_eq_right good]
    · have value : dest.val < k := by
        calc
          dest.val = (q.val + k) % c.n := destVal
          _ = (q.val+k-c.n) % c.n := by
            conv => lhs; rw [show q.val+k = (q.val+k-c.n)+c.n by omega,Nat.add_mod_right]
          _ = q.val+k-c.n := Nat.mod_eq_of_lt (by have := q.isLt; omega)
          _ < k := by have := q.isLt; omega
      have out : ∀ (h : colBase c ≤ q.val ∧ q.val < colBase c+10 ∧ z.val < 6),
          x r ⟨q.val-colBase c,by change q.val-colBase c < 10; omega⟩ = .empty := by
        intro h
        by_cases empty : x r ⟨q.val-colBase c,by change q.val-colBase c < 10; omega⟩ = .empty
        · exact empty
        · have bound := cap r ⟨q.val-colBase c,by change q.val-colBase c < 10; omega⟩ empty
          change q.val-colBase c+k < 10 at bound
          omega
      have lo : ¬ k ≤ dest.val-colBase c := by omega
      split
      · rename_i h
        rw [out h]
        split <;> simp [shiftLocal,lo]
      · split <;> simp [shiftLocal,lo]
  · have left : ¬ (colBase c ≤ q.val ∧ q.val < colBase c+10 ∧ z.val < 6) := fun h => fit h.2.2
    have right : ¬ (colBase c ≤ dest.val ∧ dest.val < colBase c+10 ∧ z.val < 6) := fun h => fit h.2.2
    rw [dite_eq_right left,dite_eq_right right]

private def leftOnCollar10 : Skeleton tenSix :=
  (close% GeneralTenSixWitness tenSixGrid) (rows10% ["NN", "P", "NC", "NC", "NC", "N"])

private theorem leftOnCollar_made (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H) :
    SpatialMake (padFrame c leftOnCollar10) := by
  have eq : shiftLocal leftOnCollar10 3 = (close% GeneralTenSixFront releasedSpine10) := by
    apply (close% GeneralTenSixWitness grid_ext10); decide +kernel
  have cap : ∀ z q, leftOnCollar10 z q ≠ .empty → q.val+3 < 10 := by decide +kernel
  have move := (padFrame_shift c wide leftOnCollar10 3 (by decide) cap).trans (congrArg (padFrame c) eq)
  have ready : SpatialMake (rotate (padFrame c leftOnCollar10) 3) :=
    move.symm ▸ generalTenSix_released_spine_make c wide high
  exact rotate_cancel (padFrame c leftOnCollar10) 3 ▸ (close% GeneralTenSixFront front_rotate_made) ready _

private def joinedFrame10 := joinLocal leftOnCollar10 (shiftLocal tenSixInteriorOnCollar 1) 2
private def frameOnCollar10 : Skeleton tenSix :=
  (close% GeneralTenSixWitness tenSixGrid) (rows10% ["N...NN", ".....N", "CNNNCN", "C.N.CN", "CNN.NN", "...NCN"])

private theorem joinedFrame_made (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H) :
    SpatialMake (padFrame c joinedFrame10) := by
  have cap : ∀ z q, tenSixInteriorOnCollar z q ≠ .empty → q.val+1 < 10 := by decide +kernel
  have part := (close% GeneralTenSixFront front_rotate_made) (generalTenSix_interior_make c wide high) 1
  rw [padFrame_shift c wide tenSixInteriorOnCollar 1 (by decide) cap] at part
  apply generalTenSix_pad_merge_make c wide high _ _ 2 (by decide) (leftOnCollar_made c wide high) part
  · apply (close% GeneralTenSixWitness grid_ext10); decide +kernel
  · apply (close% GeneralTenSixWitness grid_ext10); decide +kernel
  · decide +kernel
  · decide +kernel

private theorem shift_clip {c : Config} (wide : 10 ≤ c.n) :
    clipLocal joinedFrame10 1 (c.n/2) =
      shiftLocal (if c.n/2 = 5 then stripMask tenSixPreCut .front else frameOnCollar10) 1 := by
  have w : 5 ≤ c.n/2 := by omega
  by_cases narrow : c.n/2 = 5
  · simp only [narrow,ite_true]
    apply (close% GeneralTenSixWitness grid_ext10); decide +kernel
  · simp only [narrow,ite_false]
    have eq : clipLocal joinedFrame10 1 6 = shiftLocal frameOnCollar10 1 := by
      apply (close% GeneralTenSixWitness grid_ext10); decide +kernel
    rw [← eq]
    have bound : ∀ z q, joinedFrame10 z q ≠ .empty → q.val < 7 := by decide +kernel
    funext z q
    by_cases empty : joinedFrame10 z q = .empty
    · simp [clipLocal,empty]
    · have h := bound z q empty
      by_cases lo : 1 ≤ q.val <;> simp [clipLocal,lo,h,show q.val < 1+c.n/2 by omega]

private theorem frameAfterShift_made (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H) :
    SpatialMake (padFrame c (if c.n/2 = 5 then stripMask tenSixPreCut .front else frameOnCollar10)) := by
  let target : Skeleton tenSix := if c.n/2 = 5 then stripMask tenSixPreCut .front else frameOnCollar10
  have w : 5 ≤ c.n/2 := by omega
  have made : SpatialMake (padFrame c (shiftLocal target 1)) := by
    apply generalTenSix_pad_window_make c wide high joinedFrame10 _ 1 (by decide) (joinedFrame_made c wide high)
    · decide +kernel
    · exact shift_clip wide
    · have safe : ∀ z q, joinedFrame10 z q = .C → 1 ≤ q.val ∧ q.val ≤ 5 := by decide +kernel
      intro z q h
      have := safe z q h
      omega
    · dsimp [target]
      split <;> (apply (close% GeneralTenSixWitness grid_ext10); decide +kernel)
    · dsimp [target]
      split <;> exact ⟨0,1,by decide⟩
  have cap : ∀ z q, target z q ≠ .empty → q.val+1 < 10 := by
    dsimp [target]
    split <;> decide +kernel
  rw [← padFrame_shift c wide target 1 (by decide) cap] at made
  exact rotate_cancel (padFrame c target) 1 ▸ (close% GeneralTenSixFront front_rotate_made) made _

private theorem frontMask_padded (c : Config) (wide : 10 ≤ c.n) (x : Skeleton tenSix) :
    stripMask (padFrame c x) .front = padFrame c (stripMask x .front) := by
  have seam : colBase c + 5 = c.n / 2 := by dsimp [colBase]; omega
  funext z q
  simp only [stripMask,padFrame_cell]
  by_cases h : colBase c ≤ q.val ∧ q.val < colBase c + 10 ∧ z.val < 6
  · simp only [dite_eq_left h,Side.keeps,decide_eq_true_eq]
    change (if q.val < c.n/2 then _ else _) = if q.val-colBase c < 5 then _ else _
    have same : (q.val < c.n/2) ↔ (q.val-colBase c < 5) := by omega
    simp [same]
  · simp only [dite_eq_right h,ite_self]

/-- The five-column retaining frame has a manufacturing certificate at every supported size. -/
theorem generalTenSixPreCut_front_spatialMake (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H) :
    SpatialMake (stripMask (generalTenSixPreCut c) .front) := by
  have made := frameAfterShift_made c wide high
  have eq : stripMask (generalTenSixPreCut c) .front = padFrame c (stripMask tenSixPreCut .front) := by
    rw [(close% GeneralTenSixFamily pad_preCut),frontMask_padded c wide]
  by_cases narrow : c.n/2 = 5
  · simpa only [eq,narrow,ite_true] using made
  · simp only [narrow,ite_false] at made
    have clip : stripMask frameOnCollar10 .front = stripMask tenSixPreCut .front := by
      apply (close% GeneralTenSixWitness grid_ext10); decide +kernel
    have mask := (frontMask_padded c wide frameOnCollar10).trans ((congrArg (padFrame c) clip).trans eq.symm)
    apply generalTenSixPreCut_front_spatialMake_of_scaffold c wide high _ made mask
    intro z q crystal
    rw [padFrame_cell] at crystal
    split at crystal
    · rename_i h
      have keep : ∀ (r : Fin 6) (i : Fin 10), frameOnCollar10 r i = .C → i.val < 5 := by decide +kernel
      have loc : q.val-colBase c < 5 := keep ⟨z.val,h.2.2⟩ ⟨q.val-colBase c,by change q.val-colBase c < 10; omega⟩ crystal
      change decide (q.val < c.n/2) = true
      exact decide_eq_true (by dsimp [colBase] at *; omega)
    · cases crystal

/-- The independently manufactured frame and trigger assemble at the original seam. -/
theorem generalTenSixPreCut_spatialMake (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H) :
    SpatialMake (generalTenSixPreCut c) :=
  generalTenSixPreCut_spatialMake_of_front c wide high (generalTenSixPreCut_front_spatialMake c wide high)

/-- Paper V, Proposition 1.2. A true half-cut can destabilize a stable manufactured input. -/
theorem general_ten_six_unstable_cut (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H) :
    ∃ x : Skeleton c, A x ∧ Stable x ∧ SpatialMake x ∧
      NonemptyGrid spatial (cut spatial x .front) ∧ SpatialMake (cut spatial x .front) ∧
      ¬ Stable (cut spatial x .front) :=
  general_ten_six_unstable_cut_of_front c wide high (generalTenSixPreCut_front_spatialMake c wide high)

/-- Proposition 1.2 also holds with full shape labels. -/
theorem general_ten_six_unstable_cut_make (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H) :
    ∃ x : Shape c, A (erase x) ∧ Stable (erase x) ∧ Make x ∧
      Make (cut labeled x .front) ∧ ¬ Stable (erase (cut labeled x .front)) :=
  general_ten_six_unstable_cut_make_of_front c wide high (generalTenSixPreCut_front_spatialMake c wide high)

end TMAM
