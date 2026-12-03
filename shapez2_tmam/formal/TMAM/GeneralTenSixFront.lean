import TMAM.GeneralTenSixMake
import TMAM.SixFourStripPeel

namespace TMAM

local macro "front%" mod:ident name:ident : term =>
  return Lean.mkIdent ((Lean.Name.num (Lean.Name.str `_private.TMAM mod.getId.toString) 0 |>.str "TMAM").append name.getId)

private theorem front_rotate_made {c : Config} {x : Skeleton c} (made : SpatialMake x) (turns : Nat) :
    SpatialMake (rotate x turns) := by
  apply MakeWith.unary (.rotate turns) made
  obtain ⟨z,q,live⟩ := made_nonempty made
  refine ⟨z,turnCol q turns,?_⟩
  change x z (unturnCol (turnCol q turns) turns) ≠ .empty
  rwa [unturn_turn]

private theorem front_rotate_live {c : Config} (x : Skeleton c) (turns : Nat)
    (live : NonemptyGrid spatial x) : NonemptyGrid spatial (rotate x turns) := by
  obtain ⟨z,q,live⟩ := live
  refine ⟨z,turnCol q turns,?_⟩
  change x z (unturnCol (turnCol q turns) turns) ≠ .empty
  rwa [unturn_turn]

/-- A solid rectangular donor can occupy any nonempty suffix of the front half. -/
theorem generalTenSix_packed_band_make {c : Config} (x : Skeleton c) (width height : Nat)
    (wide : 0 < width) (fits : width ≤ c.n / 2) (positive : 0 < height) (high : height ≤ c.H)
    (packed : ∀ z q, (c.n / 2 - width ≤ q.val ∧ q.val < c.n / 2) → z.val < height →
      x z q = .N ∨ x z q = .C)
    (empty : ∀ z q, ¬ ((c.n / 2 - width ≤ q.val ∧ q.val < c.n / 2) ∧ z.val < height) →
      x z q = .empty) : SpatialMake x := by
  let inside := fun q : Fin c.n => c.n / 2 - width ≤ q.val ∧ q.val < c.n / 2
  let full : Skeleton c := fun z q => if z.val < height then if inside q then x z q else .N else .empty
  let cropped := stripMask full .front
  have band_live (z : Fin c.H) (q : Fin c.n) : x z q ≠ .empty ↔ inside q ∧ z.val < height := by
    constructor
    · intro live
      by_cases h : inside q ∧ z.val < height
      · exact h
      · exact (live (empty z q h)).elim
    · rintro ⟨hq,hz⟩
      rcases packed z q hq hz with role | role <;> simp [role]
  have grounded := (front% GeneralTenSixMake packedColumns_stable) x inside height band_live
  have band_ne : NonemptyGrid spatial x := by
    refine ⟨⟨0,by omega⟩,⟨c.n/2-width,by omega⟩,(band_live _ _).mpr ?_⟩
    change (c.n / 2 - width ≤ c.n / 2 - width ∧ c.n / 2 - width < c.n / 2) ∧ 0 < height
    exact ⟨⟨Nat.le_refl _,by omega⟩,positive⟩
  have fullMade : SpatialMake full := by
    apply strip_make_rectangular _ ⟨height-1,by omega⟩
    · intro z q hz
      change z.val ≤ height - 1 at hz
      have room : z.val < height := by omega
      by_cases col : inside q
      · simpa [full,room,col] using packed z q col room
      · simp [full,room,col]
    · intro z q hz
      change height - 1 < z.val at hz
      have gone : ¬ z.val < height := by omega
      simp [full,gone]
  have crop_reads (z : Fin c.H) (q : Fin c.n) :
      cropped z q ≠ .empty ↔ q.val < c.n / 2 ∧ z.val < height := by
    by_cases qKeep : q.val < c.n / 2 <;> by_cases zKeep : z.val < height <;> by_cases inBand : inside q <;>
      simp [cropped,stripMask,Side.keeps,full,qKeep,zKeep,inBand,band_live]
  have cropLive : NonemptyGrid spatial cropped := by
    refine ⟨⟨0,by omega⟩,⟨0,by omega⟩,(crop_reads _ _).mpr ?_⟩
    change 0 < c.n / 2 ∧ 0 < height
    omega
  have cropMade := (front% GeneralTenSixMake cut_make_mask) full .front fullMade (fun z q h => by
    by_cases qKeep : inside q
    · exact decide_eq_true qKeep.2
    · by_cases zKeep : z.val < height <;> simp [full,qKeep,zKeep] at h)
    ((front% GeneralTenSixMake packedColumns_stable) cropped (fun q => q.val < c.n/2) height crop_reads) cropLive
  have modWidth : width % c.n = width := Nat.mod_eq_of_lt (by omega)
  have origin (q : Fin c.n) (back : c.n / 2 ≤ q.val) :
      (unturnCol q width).val = q.val - width := by
    change (q.val + c.n - width % c.n) % c.n = _
    rw [modWidth,show q.val+c.n-width = q.val-width+c.n by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have rotated_kept (z : Fin c.H) (q : Fin c.n) (h : rotate cropped width z q = .C) :
      Side.back.keeps q = true := by
    let src := unturnCol q width
    have onBand : inside src := by
      by_cases hi : z.val < height <;> by_cases band : inside src
      · exact band
      · simp [rotate,cropped,stripMask,full,show (⟨_,_⟩ : Fin c.n) = src from rfl,hi,band] at h
        split at h <;> contradiction
      · exact band
      · change cropped z src = .C at h
        simp [cropped,stripMask,full,hi] at h
    have eq : q = turnCol src width := (turn_unturn q width).symm
    have room : src.val + width < c.n := by have := onBand.2; omega
    rw [eq]
    change decide (c.n / 2 ≤ (src.val + width % c.n) % c.n) = true
    rw [modWidth, Nat.mod_eq_of_lt room]
    exact decide_eq_true (by have := onBand.1; omega)
  have cutEq : stripMask (rotate cropped width) .back = rotate x width := by
    funext z q
    let src := unturnCol q width
    change (if Side.back.keeps q then cropped z src else .empty) = x z src
    by_cases back : c.n / 2 ≤ q.val
    · have atSrc : src.val = q.val - width := origin q back
      by_cases hf : src.val < c.n / 2
      · have hb : inside src := ⟨by omega,hf⟩
        by_cases hz : z.val < height
        · simp [Side.keeps,back,cropped,stripMask,hf,full,hb,hz]
        · simp [Side.keeps,back,cropped,stripMask,hf,full,hz,empty z src (fun h => hz h.2)]
      · simp [Side.keeps,back,cropped,stripMask,hf,empty z src (fun h => hf h.1.2)]
    · have out : ¬ inside src := fun hb => by
        have eq : q = turnCol src width := (turn_unturn q width).symm
        apply back
        rw [eq]
        change c.n / 2 ≤ (src.val + width % c.n) % c.n
        rw [modWidth, Nat.mod_eq_of_lt (by have := hb.2; omega)]
        have := hb.1
        omega
      simp [Side.keeps,back,empty z src (fun h => out h.1)]
  have steady : Stable (rotate x width) := by
    have move := collapse_rotate (Grid.raw .empty x) (Grid.raw .empty (rotate x width)) c.H width (by
      intro p
      simp only [Grid.raw]
      split
      · rename_i fit
        change x ⟨p.z,fit⟩ (unturnCol (turnCol p.q width) width) = _
        rw [unturn_turn]
      · rfl)
    change rotate (spatialF x) width = spatialF (rotate x width) at move
    rw [grounded] at move
    exact move.symm
  have ready := (front% GeneralTenSixMake cut_make_mask) _ .back (front_rotate_made cropMade width)
    rotated_kept (cutEq.symm ▸ steady) (cutEq.symm ▸ front_rotate_live x width band_ne)
  rw [cutEq] at ready
  exact rotate_cancel x width ▸ front_rotate_made ready _

private def ordinaryTeeth {c : Config} (foot tooth : Fin c.n) (height : Nat) (teeth : Nat → Bool) :
    Skeleton c := fun z q =>
  if z.val < height ∧ (q = foot ∨ (q = tooth ∧ teeth z.val = true)) then .N else .empty

/-- A full ordinary column carries any subset of ordinary teeth in a neighboring column. -/
theorem generalTenSix_ordinary_teeth_make {c : Config} (foot tooth : Fin c.n) (height : Nat)
    (positive : 0 < height) (high : height ≤ c.H) (near : ringAdjacent tooth foot = true)
    (teeth : Nat → Bool) : SpatialMake (ordinaryTeeth foot tooth height teeth) := by
  let x := ordinaryTeeth foot tooth height teeth
  let raw := Grid.raw .empty x
  let path (z : Nat) (q : Fin c.n) := Reaches (occupied raw c.H) (supportWalk raw) (·.z == 0) ⟨z,q⟩
  have reads (z : Nat) (q : Fin c.n) (h : z < height)
      (side : q = foot ∨ (q = tooth ∧ teeth z = true)) : raw ⟨z,q⟩ = .N := by
    have fit : z < c.H := by omega
    simp [raw,Grid.raw,fit,x,ordinaryTeeth,h,side]
  have present (z : Nat) (q : Fin c.n) (h : z < height)
      (side : q = foot ∨ (q = tooth ∧ teeth z = true)) : (⟨z,q⟩ : Site c.n) ∈ occupied raw c.H := by
    exact (occupied_iff _ _ _).mpr ⟨by change z < c.H; omega,by rw [reads z q h side]; decide⟩
  have footPath (z : Nat) (h : z < height) : path z foot := by
    induction z with
    | zero => exact .seed (present _ _ h (.inl rfl)) rfl
    | succ z ih =>
      exact .step (present _ _ h (.inl rfl)) (by simp [supportWalk,lowerStep]) (ih (by omega))
  have onGround : G x := by
    apply grounded_of_walks
    rintro ⟨z,q⟩ live
    have ⟨bound,cell⟩ := (occupied_iff _ _ _).mp live
    change z < c.H at bound
    have h : z < height ∧ (q = foot ∨ (q = tooth ∧ teeth z = true)) := by
      by_cases hit : z < height ∧ (q = foot ∨ (q = tooth ∧ teeth z = true))
      · exact hit
      · exact (cell (by simp [Grid.raw,bound,x,ordinaryTeeth,hit])).elim
    rcases h.2 with rfl | ⟨rfl, toothHere⟩
    · exact footPath _ h.1
    · change path z q
      apply Reaches.step live _ (footPath _ h.1)
      change supportWalk raw ⟨z,q⟩ ⟨z,foot⟩ = true
      simp [supportWalk,connected,reads z q h.1 (.inr ⟨rfl,toothHere⟩),
        reads z foot h.1 (.inl rfl),near]
  apply crystal_free_make_of_grounded _ onGround
  · intro z q
    simp only [x,ordinaryTeeth]
    split <;> decide
  · refine ⟨⟨0,by omega⟩,foot,?_⟩
    simp [x,ordinaryTeeth,positive,spatial]

/-- The last scaffold may be cut away once the frame has been assembled with all crystals in the front. -/
theorem generalTenSixPreCut_front_spatialMake_of_scaffold (c : Config) (wide : 10 ≤ c.n)
    (high : 6 ≤ c.H) (scaffold : Skeleton c) (made : SpatialMake scaffold)
    (kept : stripMask scaffold .front = stripMask (generalTenSixPreCut c) .front)
    (crystals : ∀ z q, scaffold z q = .C → Side.front.keeps q = true) :
    SpatialMake (stripMask (generalTenSixPreCut c) .front) := by
  have steady := (front% GeneralTenSixFamily preCut_halves_stable) c wide high .front
  have live : NonemptyGrid spatial (stripMask (generalTenSixPreCut c) .front) := by
    let q : Fin c.n := ⟨c.n / 2 - 5,by omega⟩
    have front : q.val < c.n / 2 := by change c.n / 2 - 5 < c.n / 2; omega
    refine ⟨⟨0,by omega⟩,q,?_⟩
    have base : (front% GeneralTenSixWitness witnessCell10) 0 0 = .N := rfl
    simp [stripMask,Side.keeps,front,generalTenSixPreCut,q,base,spatial]
  exact kept ▸ (front% GeneralTenSixMake cut_make_mask) scaffold .front made crystals
    (kept.symm ▸ steady) (kept.symm ▸ live)

/-- Two confined donors can be exchanged before the final scaffold cut. -/
theorem generalTenSixPreCut_front_spatialMake_of_donors (c : Config) (wide : 10 ≤ c.n)
    (high : 6 ≤ c.H) (a b : Skeleton c) (seam : Nat)
    (madeA : SpatialMake a) (madeB : SpatialMake b) (stableA : Stable a) (stableB : Stable b)
    (inA : ∀ z q, stripWindowKeeps (c := c) seam q = false → a z q = .empty)
    (inB : ∀ z q, stripWindowKeeps (c := c) seam q = true → b z q = .empty)
    (kept : ∀ z q, Side.front.keeps q = true →
      (if stripWindowKeeps (c := c) seam q then a z q else b z q) = generalTenSixPreCut c z q)
    (crystalsA : ∀ z q, a z q = .C → Side.front.keeps q = true)
    (crystalsB : ∀ z q, b z q = .C → Side.front.keeps q = true) :
    SpatialMake (stripMask (generalTenSixPreCut c) .front) := by
  let scaffold : Skeleton c := fun z q => if stripWindowKeeps (c := c) seam q then a z q else b z q
  apply generalTenSixPreCut_front_spatialMake_of_scaffold c wide high scaffold
    (strip_make_merge_at a b seam madeA madeB stableA stableB inA inB)
  · funext z q
    cases h : Side.front.keeps q
    · simp [stripMask,h]
    · simpa [stripMask,h,scaffold] using kept z q h
  · intro z q crystal
    cases side : stripWindowKeeps (c := c) seam q
    · exact crystalsB z q (by simpa [scaffold,side] using crystal)
    · exact crystalsA z q (by simpa [scaffold,side] using crystal)

private def spineSource {c : Config} : Skeleton c := fun z q =>
  if q.val = c.n / 2 - 1 ∧ z.val < 5 then if z.val = 1 then .N else .C else .empty

private def spineScaffold {c : Config} : Skeleton c := fun z q =>
  if q.val = c.n / 2 - 2 ∧ z.val < 6 then if z.val = 1 then .P else .N else .empty

/-- The left crystal spine and its neighboring pin scaffold, before the floor crystal is released. -/
theorem generalTenSix_spine_donor_before_release (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H) :
    SpatialMake (c := c) (fun z q => if q.val = c.n / 2 - 1 then spineSource z q else spineScaffold z q) := by
  have spineLive (z : Fin c.H) (q : Fin c.n) :
      spineSource z q ≠ .empty ↔ q.val = c.n / 2 - 1 ∧ z.val < 5 := by
    by_cases h : q.val = c.n / 2 - 1 ∧ z.val < 5 <;> by_cases one : z.val = 1 <;> simp [spineSource,h,one]
  have scaffoldLive (z : Fin c.H) (q : Fin c.n) :
      spineScaffold z q ≠ .empty ↔ q.val = c.n / 2 - 2 ∧ z.val < 6 := by
    by_cases h : q.val = c.n / 2 - 2 ∧ z.val < 6 <;> by_cases one : z.val = 1 <;> simp [spineScaffold,h,one]
  have spineMade : SpatialMake (spineSource (c := c)) := by
    apply generalTenSix_packed_band_make _ 1 5 (by decide) (by omega) (by decide) (by omega)
    · intro z q h hz
      have col : q.val = c.n / 2 - 1 := by omega
      by_cases one : z.val = 1 <;> simp [spineSource,col,hz,one]
    · intro z q off
      by_cases live : q.val = c.n / 2 - 1 ∧ z.val < 5
      · exact (off ⟨⟨by omega,by omega⟩,live.2⟩).elim
      · simp [spineSource,live]
  have scaffoldMade : SpatialMake (spineScaffold (c := c)) := by
    apply crystal_free_make_of_grounded
    · apply solid_columns_grounded
      intro z q _ live
      obtain ⟨col,row⟩ := (scaffoldLive z q).mp live
      exact (scaffoldLive _ _).mpr ⟨col,by change z.val - 1 < 6; omega⟩
    · intro z q
      unfold spineScaffold
      split
      · split <;> decide
      · decide
    · refine ⟨⟨0, by omega⟩,⟨c.n / 2 - 2,by omega⟩,(scaffoldLive _ _).mpr ?_⟩
      exact ⟨rfl,by change 0 < 6; decide⟩
  let seam := c.n / 2 - 1
  have takes (q : Fin c.n) (eq : q.val = seam) : stripWindowKeeps (c := c) seam q = true := by
    have lt : seam < c.n := by dsimp [seam]; omega
    change decide ((q.val + c.n - seam % c.n) % c.n < c.n / 2) = true
    rw [eq,Nat.mod_eq_of_lt lt,show seam + c.n - seam = c.n by omega,Nat.mod_self]
    exact decide_eq_true (by omega)
  have leaves (q : Fin c.n) (eq : q.val = c.n / 2 - 2) : stripWindowKeeps (c := c) seam q = false := by
    have lt : seam < c.n := by dsimp [seam]; omega
    change decide ((q.val + c.n - seam % c.n) % c.n < c.n / 2) = false
    rw [eq,Nat.mod_eq_of_lt lt,show c.n / 2 - 2 + c.n - seam = c.n - 1 by dsimp [seam]; omega,
      Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by omega)
  have inA z q (out : stripWindowKeeps (c := c) seam q = false) : spineSource z q = .empty := by
    by_cases h : spineSource z q = .empty
    · exact h
    · rw [takes q ((spineLive z q).mp h).1] at out
      cases out
  have inB z q (out : stripWindowKeeps (c := c) seam q = true) : spineScaffold z q = .empty := by
    by_cases h : spineScaffold z q = .empty
    · exact h
    · rw [leaves q ((scaffoldLive z q).mp h).1] at out
      cases out
  have made := strip_make_merge_at spineSource spineScaffold seam spineMade scaffoldMade
    ((front% GeneralTenSixMake packedColumns_stable) spineSource _ 5 spineLive)
    ((front% GeneralTenSixMake packedColumns_stable) spineScaffold _ 6 scaffoldLive) inA inB
  have eq : (fun z q => if stripWindowKeeps (c := c) seam q then spineSource z q else spineScaffold z q) =
      (fun z q => if q.val = c.n / 2 - 1 then spineSource z q else spineScaffold z q) := by
    funext z q
    by_cases focus : q.val = c.n / 2 - 1
    · simp [focus,takes q focus]
    · cases side : stripWindowKeeps (c := c) seam q
      · simp [focus]
      · have no : spineSource z q = .empty := by simp [spineSource,focus]
        simp [focus,no,inB z q side]
  exact eq ▸ made

private def spinePair (c : Config) : Skeleton c := fun z q =>
  if q.val = c.n / 2 - 1 then spineSource z q else spineScaffold z q

private def floorTrigger (c : Config) : Skeleton c := fun z q =>
  if q.val = c.n / 2 ∧ z.val = 0 then .C else .empty

private theorem floorTrigger_make (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H) :
    SpatialMake (floorTrigger c) := by
  let col : Skeleton c := fun z q => if q.val = c.n / 2 - 1 ∧ z.val = 0 then .C else .empty
  have made : SpatialMake col := by
    apply generalTenSix_packed_band_make _ 1 1 (by decide) (by omega) (by decide) (by omega)
    · intro z q keep low
      have eq : q.val = c.n / 2 - 1 := by omega
      have zero : z.val = 0 := by omega
      exact Or.inr (by simp [col,eq,zero])
    · intro z q off
      simp only [col]
      split
      · rename_i h
        exact (off ⟨⟨by omega,by omega⟩,by omega⟩).elim
      · rfl
  have rot : rotate col 1 = floorTrigger c := by
    funext z q
    have one : 1 % c.n = 1 := Nat.mod_eq_of_lt (by omega)
    have prev : (q.val + c.n - 1) % c.n = c.n / 2 - 1 ↔ q.val = c.n / 2 := by
      by_cases zero : q.val = 0
      · rw [zero,Nat.zero_add,Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [show q.val+c.n-1 = q.val-1+c.n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
        omega
    simp [rotate,col,floorTrigger,one,prev]
  exact rot ▸ front_rotate_made made 1

private theorem spinePair_stable (c : Config) (wide : 10 ≤ c.n) : Stable (spinePair c) := by
  apply grounded_stable
  apply solid_columns_grounded
  intro z q positive live
  have le : z.val - 1 ≤ z.val := Nat.sub_le _ _
  by_cases edge : q.val = c.n / 2 - 1
  · have row : z.val < 5 := by
      by_cases h : z.val < 5
      · exact h
      · simp [spinePair,edge,spineSource,h] at live
    have row' : z.val - 1 < 5 := by omega
    by_cases h : z.val - 1 = 1 <;> simp [spinePair,edge,spineSource,row',h]
  · have cell : q.val = c.n / 2 - 2 ∧ z.val < 6 := by
      by_cases h : q.val = c.n / 2 - 2 ∧ z.val < 6
      · exact h
      · simp [spinePair,edge,spineScaffold,h] at live
    have row' : z.val - 1 < 6 := by omega
    have apart : c.n / 2 - 2 ≠ c.n / 2 - 1 := by omega
    by_cases h : z.val - 1 = 1 <;> simp [spinePair,apart,spineScaffold,cell.1,row',h]

private theorem floorTrigger_stable (c : Config) : Stable (floorTrigger c) := by
  apply grounded_stable
  apply solid_columns_grounded
  intro z q positive live
  have h : z.val ≠ 0 := by omega
  simp [floorTrigger,h] at live

private def spineReleaseFeed (c : Config) : Skeleton c := mergeHalves (spinePair c) (floorTrigger c)

/-- A half-cut can be fed by a scaffolded crystal spine and an isolated ground crystal. -/
theorem generalTenSix_spine_release_feed_make (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H) :
    SpatialMake (spineReleaseFeed c) := by
  apply strip_make_merge_stable _ _ (generalTenSix_spine_donor_before_release c wide high)
    (floorTrigger_make c wide high) (spinePair_stable c wide) (floorTrigger_stable c)
  · intro z q outside
    simp [Side.keeps] at outside
    have noEdge : q.val ≠ c.n / 2 - 1 := by omega
    have noScaffold : q.val ≠ c.n / 2 - 2 := by omega
    simp [noEdge,spineScaffold,noScaffold]
  · intro z q outside
    simp [Side.keeps] at outside
    have off : q.val ≠ c.n / 2 := by omega
    simp [floorTrigger,off]

local macro "geom%" name:ident : term =>
  return Lean.mkIdent ((Lean.Name.num `_private.TMAM.GeneralTenSixFamily 0 |>.str "TMAM").append name.getId)

private theorem spineFeed_padded (c : Config) (wide : 10 ≤ c.n) : spineReleaseFeed c =
    (geom% padGrid) c (c.n / 2 - 5) (spineReleaseFeed tenSix) := by
  funext z q
  let w := c.n / 2
  let start := w - 5
  have wu : 5 ≤ w := by dsimp [w]; omega
  change spineReleaseFeed c z q = (geom% embedRaw) start (Grid.raw .empty (spineReleaseFeed tenSix)) ⟨z.val,q⟩
  simp only [spineReleaseFeed,mergeHalves,Side.keeps,decide_eq_true_eq,spinePair,spineSource,spineScaffold,floorTrigger]
  by_cases inside : start ≤ q.val ∧ q.val < start + 10
  · change _ = (if h : start ≤ q.val ∧ q.val < start + 10 then
        Grid.raw .empty (spineReleaseFeed tenSix) ⟨z.val,⟨q.val-start,by change q.val-start < 10; omega⟩⟩ else .empty)
    rw [dite_eq_left inside]
    have l3 : (q.val = w - 2) = (q.val - start = 3) := propext (by dsimp [start]; omega)
    have l4 : (q.val = w - 1) = (q.val - start = 4) := propext (by dsimp [start]; omega)
    have l5 : (q.val = w) = (q.val - start = 5) := propext (by dsimp [start]; omega)
    have side : (q.val < w) = (q.val - start < 5) := propext (by dsimp [start]; omega)
    by_cases zhi : z.val < 6
    · simp [spineReleaseFeed,mergeHalves,Side.keeps,Grid.raw,zhi,spinePair,spineSource,spineScaffold,floorTrigger,
        show c.n / 2 = w from rfl,side,l3,l4,l5]
    · have z5 : ¬ z.val < 5 := by omega
      have z0 : z.val ≠ 0 := by omega
      simp [Grid.raw,zhi,z5,z0]
  · have l3 : q.val ≠ w - 2 := by dsimp [start] at inside; omega
    have l4 : q.val ≠ w - 1 := by dsimp [start] at inside; omega
    have l5 : q.val ≠ w := by dsimp [start] at inside; omega
    change _ = (if h : start ≤ q.val ∧ q.val < start + 10 then
      Grid.raw .empty (spineReleaseFeed tenSix) ⟨z.val,⟨q.val-start,by change q.val-start < 10; omega⟩⟩ else .empty)
    rw [dite_eq_right inside]
    simp only [show c.n / 2 = w from rfl, l3,l4,l5, false_and, ite_false, ite_self]

/-- Releasing the spine by a true half-cut works at every supported width and height. -/
theorem generalTenSix_spine_release (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H) :
    SpatialMake ((geom% padGrid) c (c.n / 2 - 5) (cut spatial (spineReleaseFeed tenSix) .front)) := by
  have outside : ∀ (z : Fin 6) (q : Fin 10), 9 ≤ q.val → spineReleaseFeed tenSix z q = .empty := by
    intro z q far
    change 9 ≤ q.val at far
    have ne : q.val ≠ 5 := by omega
    have back : ¬ q.val < 5 := by omega
    simp [spineReleaseFeed,mergeHalves,Side.keeps,tenSix,back,floorTrigger,ne]
  have eq : cut spatial (spineReleaseFeed c) .front =
      (geom% padGrid) c (c.n / 2 - 5) (cut spatial (spineReleaseFeed tenSix) .front) := by
    rw [spineFeed_padded c wide]
    exact (geom% padGrid_cut) c wide high _ outside
  have live10 : NonemptyGrid spatial (cut spatial (spineReleaseFeed tenSix) .front) := by
    refine ⟨0,3,?_⟩
    decide +kernel
  have live : NonemptyGrid spatial (cut spatial (spineReleaseFeed c) .front) := by
    rw [eq]
    obtain ⟨z,q,h⟩ := live10
    let room := (geom% seamRoom) c wide
    refine ⟨z.castLE high,(geom% shiftCol) _ room q,?_⟩
    change (geom% padGrid) c (c.n / 2 - 5) (cut spatial (spineReleaseFeed tenSix) .front)
      (z.castLE high) ((geom% shiftCol) _ room q) ≠ .empty
    rw [(geom% padGrid_read) c _ room high]
    exact h
  exact eq ▸ MakeWith.unary (.cut .front) (generalTenSix_spine_release_feed_make c wide high) live

private def releasedSpine10 : Skeleton tenSix :=
  (front% GeneralTenSixWitness tenSixGrid) (rows10% ["...NN", "...P", "...NC", "...NC", "...NC", "...N"])

/-- After the ground crystal breaks, the ordinary cell takes its place and the high spine stays put. -/
theorem generalTenSix_released_spine_make (c : Config) (wide : 10 ≤ c.n) (high : 6 ≤ c.H) :
    SpatialMake ((geom% padGrid) c (c.n / 2 - 5) releasedSpine10) := by
  have eq : cut spatial (spineReleaseFeed tenSix) .front = releasedSpine10 := by
    apply (front% GeneralTenSixWitness grid_ext10)
    decide +kernel
  simpa only [eq] using generalTenSix_spine_release c wide high

end TMAM
