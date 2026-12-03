import TMAM.SixFiveSkeleton
import TMAM.ColorLift

namespace TMAM

private theorem columns65 : ∀ q : Fin 6, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by decide

private theorem rows65 : ∀ z : Fin 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide

private theorem rotate_made {x : Skeleton sixFive} (made : SpatialMake x) (k : Nat) : SpatialMake (rotate x k) := by
  apply MakeWith.unary (.rotate k) made
  obtain ⟨z,q,live⟩ := made_nonempty made
  exact ⟨z,turnCol q k,by change x z (unturnCol (turnCol q k) k) ≠ .empty; rwa [unturn_turn]⟩

private theorem front_of_mask (x y : Skeleton sixFive) (made : SpatialMake x)
    (keep : ∀ z q, x z q = .C → Side.front.keeps q = true)
    (mask : stripMask x .front = y) (stable : Stable y) (live : NonemptyGrid spatial y) : SpatialMake y := by
  have exactCut : cut spatial x .front = y := (strip_cut_eq_stable_mask x .front keep (mask.symm ▸ stable)).trans mask
  have nonempty : NonemptyGrid spatial (cut spatial x .front) := exactCut.symm ▸ live
  exact exactCut ▸ MakeWith.unary (x := x) (.cut .front) made nonempty

private theorem pillar_or_solid_grounded (x : Skeleton sixFive)
    (solid : ∀ z q, 0 < z.val → x z q ≠ .empty → x ⟨z.val-1,by omega⟩ q ≠ .empty) : G x :=
  solid_columns_grounded x solid

private def word65 (encoded : List Role) (z : Fin 5) : Role := encoded[z.val]?.getD .empty

private def stock65 (col : Fin 5 → Role) (height : Nat) (selected : Fin 6 → Bool) : Skeleton sixFive :=
  fun z q => if z.val < height then if selected q then col z else .N else .empty

private theorem stock65_made (col : Fin 5 → Role) (top : Fin 5) (selected : Fin 6 → Bool)
    (filled : ∀ z, z.val ≤ top.val → col z = .N ∨ col z = .C) :
    SpatialMake (stock65 col (top.val+1) selected) := by
  apply strip_make_rectangular _ top
  · intro z q low
    have fit : z.val < top.val + 1 := by omega
    simp only [stock65,fit,ite_true]
    split
    · exact filled z low
    · exact Or.inl rfl
  · intro z q high
    show (if z.val < top.val+1 then _ else Role.empty) = .empty
    rw [ite_eq_right (by omega)]

private theorem stock65_mask_grounded (col : Fin 5 → Role) (height : Nat) (selected retained : Fin 6 → Bool)
    (filled : ∀ z, z.val < height → col z = .N ∨ col z = .C) :
    G (fun z q => if retained q then stock65 col height selected z q else .empty) := by
  apply pillar_or_solid_grounded
  intro z q high live
  cases keep : retained q
  · simp [keep] at live
  · have fit : z.val < height := by
      by_cases less : z.val < height
      · exact less
      · exact (live (by simp [keep,stock65,less])).elim
    have below : z.val - 1 < height := by omega
    simp only [stock65,below,ite_true]
    cases selected q
    · simp
    · simp only [ite_true]
      rcases filled ⟨z.val-1,by have hz : z.val < 5 := z.isLt; omega⟩ below with h | h <;> rw [h] <;> decide

private def lone65 (col : Fin 5 → Role) : Skeleton sixFive := corner65 col (fun _ => .empty)

private theorem cornerGround65 (col helper : Fin 5 → Role)
    (side : ∀ z : Fin 5, 0 < z.val → helper z ≠ .empty → helper ⟨z.val-1,by have hz : z.val < 5 := z.isLt; omega⟩ ≠ .empty)
    (main : ∀ z : Fin 5, 0 < z.val → col z ≠ .empty →
      col ⟨z.val-1,by have hz : z.val < 5 := z.isLt; omega⟩ ≠ .empty ∨
      (col z ≠ .P ∧ helper z = .N)) : G (corner65 col helper) := by
  let raw := Grid.raw .empty (corner65 col helper)
  have mainAt (z : Nat) (hz : z < 5) : raw ⟨z,0⟩ = col ⟨z,hz⟩ := dite_eq_left hz
  have sideAt (z : Nat) (hz : z < 5) : raw ⟨z,5⟩ = helper ⟨z,hz⟩ := dite_eq_left hz
  have walk (z : Nat) (q : Fin 6) (hp : (⟨z,q⟩ : Site 6) ∈ occupied raw 5) :
      Reaches (occupied raw 5) (supportWalk raw) (·.z == 0) ⟨z,q⟩ := by
    induction z using Nat.strongRecOn generalizing q with
    | ind z ih =>
      by_cases ground : z = 0
      · subst z; exact .seed hp rfl
      obtain ⟨hz,live⟩ := (occupied_iff raw 5 _).mp hp
      change z < 5 at hz
      have prev : z-1 < z := by omega
      have fit : z-1 < 5 := by omega
      have down (q : Fin 6) : supportWalk raw ⟨z,q⟩ ⟨z-1,q⟩ = true := by
        have step : z - 1 + 1 = z := by omega
        simp [supportWalk,lowerStep,step]
      by_cases hs : q = 5
      · subst q
        have below := side ⟨z,hz⟩ (by change 0 < z; omega) (fun h => live ((sideAt z hz).trans h))
        have under : (⟨z-1,5⟩ : Site 6) ∈ occupied raw 5 := (occupied_iff _ _ _).mpr
          ⟨fit,fun h => below ((sideAt (z-1) fit).symm.trans h)⟩
        exact .step hp (down 5) (ih _ prev _ under)
      have hm : q = 0 := by
        by_cases main : q = 0
        · exact main
        · exact (live ((dite_eq_left hz).trans (by simp [corner65,main,hs]))).elim
      subst q
      rcases main ⟨z,hz⟩ (by change 0 < z; omega) (fun h => live ((mainAt z hz).trans h)) with below | ⟨notPin,adjacent⟩
      · have under : (⟨z-1,0⟩ : Site 6) ∈ occupied raw 5 := (occupied_iff _ _ _).mpr
          ⟨fit,fun h => below ((mainAt (z-1) fit).symm.trans h)⟩
        exact .step hp (down 0) (ih _ prev _ under)
      · have n : raw ⟨z,5⟩ = .N := (sideAt z hz).trans adjacent
        have rawNotPin : raw ⟨z,0⟩ ≠ .P := fun h => notPin ((mainAt z hz).symm.trans h)
        have edge : supportWalk raw ⟨z,0⟩ ⟨z,5⟩ = true := by
          simp [supportWalk,connected,n,live,rawNotPin,
            show ringAdjacent (0 : Fin 6) 5 = true by decide]
        have below := side ⟨z,hz⟩ (by change 0 < z; omega) (fun h => Role.noConfusion (adjacent.symm.trans h))
        have under : (⟨z-1,5⟩ : Site 6) ∈ occupied raw 5 := (occupied_iff _ _ _).mpr
          ⟨fit,fun h => below ((sideAt (z-1) fit).symm.trans h)⟩
        have across : (⟨z,5⟩ : Site 6) ∈ occupied raw 5 := (occupied_iff _ _ _).mpr
          ⟨hz,fun h => Role.noConfusion (n.symm.trans h)⟩
        exact .step hp edge (.step across (down 5) (ih _ prev _ under))
  exact grounded_of_walks _ (fun ⟨z,q⟩ hp => walk z q hp)

private theorem lone65_made (col : Fin 5 → Role) (top : Fin 5)
    (packed : ∀ z, z.val ≤ top.val → col z = .N ∨ col z = .C)
    (above : ∀ z, top.val < z.val → col z = .empty) : SpatialMake (lone65 col) := by
  let filled (z : Fin 5) (h : z.val < top.val+1) := packed z (by omega)
  let stock := stock65 col (top.val+1) (· == 0)
  let front := stripMask stock .front
  have h0 : col 0 ≠ .empty := by
    rcases packed 0 (by exact Nat.zero_le _) with h | h <;> rw [h] <;> decide
  have stock0 : stock 0 0 = col 0 := by
    change (if 0 < top.val + 1 then col 0 else .empty) = col 0
    rw [ite_eq_left (by omega)]
  have frontMade : SpatialMake front := front_of_mask stock front (stock65_made col top (· == 0) packed)
    (by
      intro z q c
      have selected : q = 0 := by
        by_cases same : q = 0
        · exact same
        · exfalso
          by_cases fit : z.val < top.val+1 <;> simp [stock,stock65,fit,same] at c
      subst q; rfl) rfl
    (grounded_stable _ (stock65_mask_grounded col _ (· == 0) Side.front.keeps filled))
    ⟨0,0,by change stock 0 0 ≠ .empty; rwa [stock0]⟩
  let trimmed := stripMask (rotate front 2) .front
  have trimmedEq : trimmed = rotate (lone65 col) 2 := by
    funext z q
    rcases columns65 q with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · change (if z.val < top.val+1 then col z else .empty) = col z
      by_cases fit : z.val < top.val+1
      · simp [fit]
      · rw [ite_eq_right fit,above z (by omega)]
    · rfl
    · rfl
    · rfl
  have loneFixed : Stable (lone65 col) := grounded_stable _ (pillar_or_solid_grounded _ (by
    intro z q high live
    by_cases atMain : q = 0
    · subst q
      change col z ≠ .empty at live
      have fit : z.val ≤ top.val := Nat.le_of_not_gt fun beyond => live (above z beyond)
      change col ⟨z.val-1,_⟩ ≠ .empty
      rcases packed ⟨z.val-1,by omega⟩ (by change z.val - 1 ≤ top.val; omega) with h | h <;> rw [h] <;> decide
    · exact (live (by simp [lone65,corner65,atMain])).elim))
  have keep (z : Fin 5) (q : Fin 6) (hc : rotate front 2 z q = .C) : Side.front.keeps q = true := by
    rcases columns65 q with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · change (if z.val < top.val+1 then Role.N else .empty) = .C at hc
      split at hc <;> cases hc
    · change (if z.val < top.val+1 then Role.N else .empty) = .C at hc
      split at hc <;> cases hc
    · exact Role.noConfusion hc
  have stableTrimmed : Stable trimmed := trimmedEq.symm ▸ stable_rotate65 _ 2 loneFixed
  have live : NonemptyGrid spatial trimmed := trimmedEq.symm ▸ (show NonemptyGrid spatial (rotate (lone65 col) 2) from ⟨0,2,h0⟩)
  have made := rotate_made (front_of_mask _ trimmed (rotate_made frontMade 2) keep rfl stableTrimmed live) 4
  have same : rotate trimmed 4 = lone65 col := by
    rw [trimmedEq]
    funext z q
    rcases columns65 q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  exact same ▸ made

private theorem make_no_crystal (x : Skeleton sixFive) (free : ∀ z q, x z q ≠ .C)
    (grounded : G x) (live : hasMaterial x = true) : SpatialMake x :=
  crystal_free_make_of_grounded x grounded free ((hasMaterial_iff x).mp live)

private def prefix65 (col : Fin 5 → Role) (height : Nat) : Fin 5 → Role :=
  fun z => if z.val < height then col z else .empty

private theorem packedWithPin65 (packed : Fin 5 → Role) (top : Fin 5) (groundPin : Bool)
    (filled : ∀ z, z.val ≤ top.val → packed z = .N ∨ packed z = .C)
    (above : ∀ z, top.val < z.val → packed z = .empty) (main : Fin 5 → Role)
    (direct : groundPin = false → packed = main)
    (raised : groundPin = true → pin spatial (lone65 packed) = lone65 main)
    (live : hasMaterial (lone65 main) = true) : SpatialMake (lone65 main) := by
  have original := lone65_made packed top filled above
  cases groundPin
  · rw [← direct rfl]; exact original
  · have eq := raised rfl
    have nonempty : NonemptyGrid spatial (pin spatial (lone65 packed)) := eq.symm ▸ (hasMaterial_iff _).mp live
    exact eq ▸ MakeWith.unary (x := lone65 packed) .pin original nonempty

private theorem withHelper65 (main helper : Fin 5 → Role) (made : SpatialMake (lone65 main))
    (first : G (lone65 main)) (second : G (corner65 (fun _ => .empty) helper))
    (helperFree : ∀ z, helper z ≠ .C) (helperLive : hasMaterial (corner65 (fun _ => .empty) helper) = true) :
    SpatialMake (corner65 main helper) := by
  let other := corner65 (fun _ => .empty) helper
  have otherMade : SpatialMake other := make_no_crystal other (by
    intro z q
    by_cases atHelper : q = 5
    · subst q; exact helperFree z
    · simp [other,corner65,atHelper]) second helperLive
  have merged := strip_make_merge_stable (lone65 main) other made otherMade
    (grounded_stable _ first) (grounded_stable _ second)
    (by intro z q absent; rcases columns65 q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | contradiction | rfl)
    (by intro z q absent; rcases columns65 q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | contradiction | rfl)
  have eq : mergeHalves (lone65 main) other = corner65 main helper := by
    funext z q
    rcases columns65 q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  exact eq ▸ merged

private def trigger65 (col : Fin 5 → Role) : Skeleton sixFive :=
  fun z q => if q = 3 ∨ q = 4 then col z else if q = 5 then .N else .empty

private theorem trigger65_made (col : Fin 5 → Role) (full : ∀ z, col z = .N ∨ col z = .C) :
    SpatialMake (trigger65 col) ∧ Stable (trigger65 col) := by
  let stock := stock65 col 5 (fun q => (q == 3) || (q == 4))
  let face := rotate stock 3
  let trim := stripMask face .front
  have eq : rotate (trigger65 col) 3 = trim := by
    funext z q
    have fit : z.val < 5 := z.isLt
    rcases columns65 q with rfl | rfl | rfl | rfl | rfl | rfl
    · change col z = (if z.val < 5 then col z else .empty); rw [ite_eq_left fit]
    · change col z = (if z.val < 5 then col z else .empty); rw [ite_eq_left fit]
    · change Role.N = (if z.val < 5 then .N else .empty); rw [ite_eq_left fit]
    · rfl
    · rfl
    · rfl
  have steady : Stable (trigger65 col) := grounded_stable _ (pillar_or_solid_grounded _ (by
    intro z q high live
    rcases columns65 q with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (live rfl).elim
    · exact (live rfl).elim
    · exact (live rfl).elim
    · change col _ ≠ .empty; rcases full ⟨z.val-1,by have hz : z.val < 5 := z.isLt; omega⟩ with h | h <;> rw [h] <;> decide
    · change col _ ≠ .empty; rcases full ⟨z.val-1,by have hz : z.val < 5 := z.isLt; omega⟩ with h | h <;> rw [h] <;> decide
    · exact Role.noConfusion))
  have preserved (z : Fin 5) (q : Fin 6) (hc : face z q = .C) : Side.front.keeps q = true := by
    rcases columns65 q with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    all_goals
      change (if z.val < 5 then Role.N else .empty) = .C at hc
      split at hc <;> cases hc
  have fullMade : SpatialMake stock := stock65_made col 4 _ (fun z _ => full z)
  have trimLive : NonemptyGrid spatial trim := eq ▸ (show NonemptyGrid spatial (rotate (trigger65 col) 3) from
    ⟨0,2,Role.noConfusion⟩)
  have trimMade := front_of_mask face trim (rotate_made fullMade 3) preserved rfl
    (eq ▸ stable_rotate65 _ 3 steady) trimLive
  have restore : rotate trim 3 = trigger65 col := by
    rw [← eq]
    funext z q
    rcases columns65 q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  exact ⟨restore ▸ rotate_made trimMade 3,steady⟩

private def releaseInput65 (main helper trigger : Fin 5 → Role) : Skeleton sixFive :=
  rotate (mergeHalves (rotate (corner65 main helper) 2) (trigger65 trigger)) 5

private def residue65 (target helper residue : Fin 5 → Role) : Skeleton sixFive := fun z q =>
  if q = 0 then helper z else if q = 1 then target z else if q = 2 then residue z else .empty

private theorem release65_made (main helper trigger target residue : Fin 5 → Role)
    (mainMade : SpatialMake (corner65 main helper)) (mainStable : G (corner65 main helper))
    (triggerFull : ∀ z, trigger z = .N ∨ trigger z = .C)
    (release : cut spatial (releaseInput65 main helper trigger) .front = residue65 target helper residue)
    (free : ∀ z, residue z ≠ .C) (stable : G (corner65 target helper)) (foot : helper 0 ≠ .empty) :
    SpatialMake (corner65 target helper) := by
  obtain ⟨triggerMade,triggerStable⟩ := trigger65_made trigger triggerFull
  have joined := strip_make_merge_stable (rotate (corner65 main helper) 2) (trigger65 trigger)
    (rotate_made mainMade 2) triggerMade (stable_rotate65 _ 2 (grounded_stable _ mainStable)) triggerStable
    (by intro z q absent; rcases columns65 q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | contradiction | rfl)
    (by intro z q absent; rcases columns65 q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | contradiction | rfl)
  have residueLive : NonemptyGrid spatial (cut spatial (releaseInput65 main helper trigger) .front) := release.symm ▸
    (show NonemptyGrid spatial (residue65 target helper residue) from ⟨0,0,foot⟩)
  have released : SpatialMake (residue65 target helper residue) := release ▸
    MakeWith.unary (x := releaseInput65 main helper trigger) (.cut .front) (rotate_made joined 5) residueLive
  let trimmed := rotate (corner65 target helper) 2
  have mask : stripMask (rotate (residue65 target helper residue) 1) .front = trimmed := by
    funext z q
    rcases columns65 q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have keep (z : Fin 5) (q : Fin 6) (hc : rotate (residue65 target helper residue) 1 z q = .C) : Side.front.keeps q = true := by
    rcases columns65 q with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · exact (free z hc).elim
    · exact Role.noConfusion hc
    · exact Role.noConfusion hc
  have made := front_of_mask _ trimmed (rotate_made released 1) keep mask
    (stable_rotate65 _ 2 (grounded_stable _ stable)) ⟨0,1,foot⟩
  have undo : rotate trimmed 4 = corner65 target helper := by
    funext z q
    rcases columns65 q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  exact undo ▸ rotate_made made 4

private def siteIndex65 (p : Site 6) : Nat := 6*p.z + p.q.val

private theorem siteIndex65_injective {a b : Site 6} (h : siteIndex65 a = siteIndex65 b) : a = b := by
  have af := a.q.isLt
  have bf := b.q.isLt
  unfold siteIndex65 at h
  have rows : a.z = b.z := by omega
  have cols : a.q = b.q := Fin.ext (by omega)
  cases a; cases b; rw [Site.mk.injEq]; exact ⟨rows,cols⟩

private def render65 (raw : Raw 6 Role) (origins : List (Site 6 × Site 6)) : List Role :=
  origins.foldr (fun (d, s) cells => cells.set (siteIndex65 d) (raw s)) (List.replicate 30 .empty)

private theorem render65_read (raw : Raw 6 Role) (origins : List (Site 6 × Site 6)) (p : Site 6)
    (within : p.z < 5) : (render65 raw origins)[siteIndex65 p]?.getD .empty = select .empty raw origins p := by
  have fits : siteIndex65 p < 30 := by unfold siteIndex65; have := p.q.isLt; omega
  have len (xs : List (Site 6 × Site 6)) : (render65 raw xs).length = 30 := by
    induction xs with
    | nil => rfl
    | cons h t ih => simpa [render65] using ih
  induction origins with
  | nil => change (List.replicate 30 Role.empty)[siteIndex65 p]?.getD .empty = .empty
           rw [List.getElem?_eq_getElem (by simpa using fits), List.getElem_replicate]; rfl
  | cons h t ih =>
    obtain ⟨d,s⟩ := h
    have eq : render65 raw ((d,s)::t) = (render65 raw t).set (siteIndex65 d) (raw s) := rfl
    rw [eq]
    by_cases same : d = p
    · subst d
      simp [select,fits,len]
    · have indices : siteIndex65 d ≠ siteIndex65 p := fun eq => same (siteIndex65_injective eq)
      simp [select,same,indices,beq_iff_eq,ih]

private def maskedRaw65 (x : Skeleton sixFive) : Raw 6 Role := fun p =>
  if Side.front.keeps p.q then Grid.raw .empty x p else .empty

private def checkedCut65 (x : Skeleton sixFive) : List Role :=
  render65 (maskedRaw65 x) (settlement (maskedRaw65 x) 5 (fusionGroups (Grid.raw .empty x) 5))

private theorem cut_eq_of_checked65 (x y : Skeleton sixFive)
    (checked : checkedCut65 x = (List.finRange 5).flatMap (fun z => (List.finRange 6).map (y z))) :
    cut spatial x .front = y := by
  funext z q
  change select .empty (maskedRaw65 x) (settlement (maskedRaw65 x) 5 (fusionGroups (Grid.raw .empty x) 5))
    ⟨z.val,q⟩ = y z q
  rw [← render65_read _ _ _ z.isLt]
  change (checkedCut65 x)[siteIndex65 ⟨z.val,q⟩]?.getD .empty = y z q
  rw [checked]
  rw [show List.finRange 5 = [0,1,2,3,4] by decide,show List.finRange 6 = [0,1,2,3,4,5] by decide]
  rcases rows65 z with rfl | rfl | rfl | rfl | rfl <;>
    rcases columns65 q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl


private def text65 (str : String) : Fin 5 → Role := fun z =>
  match str.toList[z.val]?.getD '.' with
  | 'N' => .N
  | 'C' => .C
  | 'P' => .P
  | _ => .empty

private def shorten65 (main : Fin 5 → Role) (cap : Nat) (raised : Bool) : Fin 5 → Role := fun z =>
  if raised then if h : z.val + 1 < cap ∧ z.val + 1 < 5 then main ⟨z.val+1,h.2⟩ else .empty else main z

private structure Release65 where
  core : List Role
  stock : List Role
  helper : List Role
  trigger : List Role
  residue : List Role
  top : Fin 5
  raised : Bool
  fusion : List (List Nat)
  beforeFall : List Role
  triggerAfter : List Role
  adhesion : List (List Nat)
  deriving DecidableEq

private def releaseCases65 : List Release65 := [
  ⟨[.empty,.empty,.N,.empty,.C], [.C,.C,.C,.N,.C], [.N,.N,.N,.P,.N], [.N,.N,.C,.N,.N], [.N,.N,.N,.empty,.N],
    4, false, [[1,7,13,14,15],[25]], [.empty,.empty,.empty,.N,.C], [.N,.N,.empty,.N,.N],
    [[0],[2],[6],[8],[12],[18],[19,20],[24,25,26]]⟩,
  ⟨[.N,.empty,.N,.empty,.C], [.N,.C,.C,.N,.C], [.N,.N,.N,.P,.N], [.N,.N,.C,.N,.N], [.N,.N,.N,.empty,.N],
    4, false, [[7,13,14,15],[25]], [.N,.empty,.empty,.N,.C], [.N,.N,.empty,.N,.N],
    [[0,1,2],[6],[8],[12],[18],[19,20],[24,25,26]]⟩,
  ⟨[.N,.empty,.C], [.C,.N,.C], [.N,.P,.N,.N,.N], [.C,.N,.N,.N,.N], [.N,.empty,.N,.N,.N],
    2, false, [[1,2,3],[13]], [.empty,.N,.C], [.empty,.N,.N,.N,.N],
    [[0],[6],[7,8],[12,13,14],[20],[26]]⟩,
  ⟨[.P,.empty,.N,.empty,.C], [.P,.C,.C,.N,.C], [.N,.N,.N,.P,.N], [.N,.N,.C,.N,.N], [.N,.N,.N,.empty,.N],
    4, true, [[7,13,14,15],[25]], [.P,.empty,.empty,.N,.C], [.N,.N,.empty,.N,.N],
    [[0],[1],[2],[6],[8],[12],[18],[19,20],[24,25,26]]⟩,
  ⟨[.empty,.empty,.N,.N,.C], [.C,.C,.N,.N,.C], [.N,.N,.N,.N,.N], [.N,.C,.N,.N,.N], [.N,.empty,.N,.N,.N],
    4, false, [[1,7,8,9],[25]], [.empty,.empty,.N,.N,.C], [.N,.empty,.N,.N,.N],
    [[0],[2],[6],[12,13,14],[18,19,20],[24,25,26]]⟩,
  ⟨[.empty,.empty,.N,.C], [.C,.C,.N,.C], [.N,.N,.N,.N,.N], [.N,.C,.N,.N,.N], [.N,.empty,.N,.N,.N],
    3, false, [[1,7,8,9],[19]], [.empty,.empty,.N,.C], [.N,.empty,.N,.N,.N],
    [[0],[2],[6],[12,13,14],[18,19,20],[26]]⟩,
  ⟨[.N,.empty,.N,.N,.C], [.N,.C,.N,.N,.C], [.N,.N,.N,.N,.N], [.N,.C,.N,.N,.N], [.N,.empty,.N,.N,.N],
    4, false, [[7,8,9],[25]], [.N,.empty,.N,.N,.C], [.N,.empty,.N,.N,.N],
    [[0,1,2],[6],[12,13,14],[18,19,20],[24,25,26]]⟩,
  ⟨[.N,.empty,.N,.C], [.N,.C,.N,.C], [.N,.N,.N,.N,.N], [.N,.C,.N,.N,.N], [.N,.empty,.N,.N,.N],
    3, false, [[7,8,9],[19]], [.N,.empty,.N,.C], [.N,.empty,.N,.N,.N],
    [[0,1,2],[6],[12,13,14],[18,19,20],[26]]⟩,
  ⟨[.N,.empty,.C,.N,.C], [.C,.N,.C,.N,.C], [.N,.P,.N,.N,.N], [.C,.N,.N,.N,.N], [.N,.empty,.N,.N,.N],
    4, false, [[1,2,3],[13],[25]], [.empty,.N,.C,.N,.C], [.empty,.N,.N,.N,.N],
    [[0],[6],[7,8],[12,13,14],[18,19,20],[24,25,26]]⟩,
  ⟨[.P,.empty,.N,.N,.C], [.P,.C,.N,.N,.C], [.N,.N,.N,.N,.N], [.N,.C,.N,.N,.N], [.N,.empty,.N,.N,.N],
    4, true, [[7,8,9],[25]], [.P,.empty,.N,.N,.C], [.N,.empty,.N,.N,.N],
    [[0],[1],[2],[6],[12,13,14],[18,19,20],[24,25,26]]⟩,
  ⟨[.P,.empty,.N,.C], [.P,.C,.N,.C], [.N,.N,.N,.N,.N], [.N,.C,.N,.N,.N], [.N,.empty,.N,.N,.N],
    3, true, [[7,8,9],[19]], [.P,.empty,.N,.C], [.N,.empty,.N,.N,.N],
    [[0],[1],[2],[6],[12,13,14],[18,19,20],[26]]⟩]

private def releaseHelper65 (row : Release65) : Fin 5 → Role :=
  prefix65 (word65 row.helper) (row.top.val + 1)

private def stockTop65 (row : Release65) : Fin 5 := ⟨row.top.val - row.raised.toNat, by
  have := row.top.isLt; omega⟩

private def pinPoints65 (raw : Raw 6 Role) (x : Skeleton sixFive) : Prop :=
  render65 raw (settlement raw 5 []) = (List.finRange 5).flatMap (fun z => (List.finRange 6).map (x z))

private theorem pin_eq_of_points65 (x y : Skeleton sixFive) (check : pinPoints65 (pinInput spatial x) y) :
    pin spatial x = y := by
  funext z q
  change select .empty (pinInput spatial x) (settlement (pinInput spatial x) 5 []) ⟨z.val,q⟩ = y z q
  rw [← render65_read _ _ _ z.isLt]
  unfold pinPoints65 at check
  rw [check,show List.finRange 5 = [0,1,2,3,4] by decide,show List.finRange 6 = [0,1,2,3,4,5] by decide]
  rcases rows65 z with rfl | rfl | rfl | rfl | rfl <;>
    rcases columns65 q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private def decode65 (groups : List (List Nat)) : List (Group 6) :=
  groups.map (List.map fun i => ⟨i / 6,⟨i % 6,Nat.mod_lt _ (by decide)⟩⟩)

private def releaseLayout65 (main helper trigger : Fin 5 → Role) : Skeleton sixFive := fun z q =>
  match q.val with
  | 0 => helper z
  | 1 => main z
  | 2 | 3 => trigger z
  | 4 => .N
  | _ => .empty

private theorem release_eq65 (row : Release65) (listed : row ∈ releaseCases65) :
    cut spatial (releaseInput65 (word65 row.stock) (releaseHelper65 row) (word65 row.trigger)) .front =
      residue65 (word65 row.core) (releaseHelper65 row) (word65 row.residue) := by
  let x := releaseLayout65 (word65 row.stock) (releaseHelper65 row) (word65 row.trigger)
  have layout : releaseInput65 (word65 row.stock) (releaseHelper65 row) (word65 row.trigger) = x := by
    funext z q
    rcases columns65 q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [layout]
  let mask := maskedRaw65 x
  have fused : fusionGroups (Grid.raw .empty x) 5 = decode65 row.fusion := by
    simp only [releaseCases65,List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  let after := residue65 (word65 row.beforeFall) (releaseHelper65 row) (word65 row.triggerAfter)
  let live := Grid.raw .empty after
  have points : ∀ (z : Fin 5) (q : Fin 6),
      removeBroken mask (decode65 row.fusion) ⟨z.val,q⟩ = after z q := by
    simp only [releaseCases65,List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have rawEq : removeBroken mask (decode65 row.fusion) = live := by
    funext p
    obtain ⟨z,q⟩ := p
    by_cases fit : z < 5
    · change _ = (if h : z < 5 then after ⟨z,h⟩ q else .empty)
      rw [dite_eq_left fit]
      exact points ⟨z,fit⟩ q
    · have gone : mask ⟨z,q⟩ = .empty := by simp [mask,maskedRaw65,Grid.raw,fit]
      have blank := (removeBroken_eq_or_empty mask (decode65 row.fusion) ⟨z,q⟩).elim (·.trans gone) id
      change _ = (if h : z < 5 then after ⟨z,h⟩ q else .empty)
      rw [dite_eq_right fit]
      exact blank
  have adheres : adhesionGroups live 5 = decode65 row.adhesion := by
    simp only [releaseCases65,List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  apply cut_eq_of_checked65 x
  unfold checkedCut65 settlement
  dsimp only
  rw [fused]
  change _ = _
  rw [show removeBroken (maskedRaw65 x) (decode65 row.fusion) = live from rawEq,adheres]
  simp only [releaseCases65,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxHeartbeats 600000 in
private theorem releaseCase65_made (row : Release65) (listed : row ∈ releaseCases65) :
    SpatialMake (corner65 (word65 row.core) (releaseHelper65 row)) := by
  let main := word65 row.stock
  let packed := shorten65 main (row.top.val+1) row.raised
  let top := stockTop65 row
  let near := releaseHelper65 row
  let core := word65 row.core
  let rest := word65 row.residue
  let trigger := word65 row.trigger
  refine release65_made main near trigger core rest (withHelper65 main near
    (packedWithPin65 packed top row.raised ?_ ?_ main ?_ ?_ ?_) ?_ ?_ ?_ ?_) ?_ ?_ (release_eq65 row listed) ?_ ?_ ?_
  all_goals simp only [releaseCases65,List.mem_cons,List.not_mem_nil,or_false] at listed
  · rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro direct <;> first | contradiction | rfl
  · intro raised
    apply pin_eq_of_points65
    unfold pinPoints65
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | contradiction | decide +kernel
  · rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply cornerGround65 <;> decide +kernel
  · rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply cornerGround65 <;> decide +kernel
  · rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply cornerGround65 <;> decide +kernel
  · rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply cornerGround65 <;> decide +kernel
  · rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel


private theorem extend65_made (col helper : Fin 5 → Role) (height : Nat) (fit : height ≤ 5)
    (stock : SpatialMake (corner65 (prefix65 col height) (prefix65 helper height)))
    (grounded : G (corner65 (prefix65 col height) (prefix65 helper height)))
    (ordinary : ∀ z, height ≤ z.val → col z = .empty ∨ col z = .N)
    (pillar : ∀ z, helper z = .N ∨ helper z = .P) (upper : ∀ z, height ≤ z.val → helper z = .N) :
    SpatialMake (corner65 col helper) := by
  let D := corner65 (prefix65 col height) (prefix65 helper height)
  let T := corner65 col helper
  let raw := Grid.raw .empty T
  let delta := deltaRaw D T
  have pref : ColumnPrefix D T := by
    intro q
    refine ⟨height,fit,?_,?_⟩
    · intro z
      by_cases low : z.val < height <;> simp [D,T,corner65,prefix65,low]
      all_goals repeat' split <;> rfl
    · intro z c
      by_cases low : z.val < height
      · exact low
      exfalso
      by_cases main : q = 0
      · subst q
        change col z = .C at c
        rcases ordinary z (Nat.le_of_not_gt low) with h | h <;> exact Role.noConfusion (h.symm.trans c)
      · by_cases side : q = 5
        · subst q
          change helper z = .C at c
          exact Role.noConfusion ((upper z (Nat.le_of_not_gt low)).symm.trans c)
        · simp [T,corner65,main,side] at c
  have read (z : Nat) (q : Fin 6) (hz : z < 5) : delta ⟨z,q⟩ =
      if z < height then .empty else T ⟨z,hz⟩ q := by
    change (if Grid.raw .empty D ⟨z,q⟩ = .empty then raw ⟨z,q⟩ else .empty) = _
    simp only [Grid.raw,show z < sixFive.H from hz,dite_true,raw]
    by_cases low : z < height <;> simp [D,T,corner65,prefix65,low]
    all_goals repeat' split <;> simp_all
  have stop {h : Group 6} (member : h ∈ adhesionGroups delta 5) :
      ∃ p ∈ h, p.z = 0 ∨ raw {p with z := p.z - 1} ≠ .empty := by
    obtain ⟨⟨z,q⟩,hp⟩ := adhesionGroup_has_site delta 5 member
    have source := adhesionGroups_occupied delta 5 member hp
    obtain ⟨hz,live⟩ := (occupied_iff delta 5 _).mp source
    have high : height ≤ z := by
      by_cases low : z < height
      · exact (live ((read z q hz).trans (ite_eq_left low))).elim
      · omega
    have sideVal : delta ⟨z,5⟩ = .N := by
      rw [read z 5 hz,ite_eq_right (by omega)]
      exact upper ⟨z,hz⟩ high
    have sideIn : (⟨z,5⟩ : Site 6) ∈ h := by
      by_cases side : q = 5
      · subst q; exact hp
      have main : q = 0 := by
        by_cases atMain : q = 0
        · exact atMain
        · exact (live (by rw [read z q hz,ite_eq_right (by omega)]; simp [T,corner65,atMain,side])).elim
      subst q
      have n : delta ⟨z,0⟩ = .N := by
        rw [read z 0 hz,ite_eq_right (by omega)]
        rcases ordinary ⟨z,hz⟩ high with blank | n
        · exact (live ((read z 0 hz).trans ((ite_eq_right (by omega)).trans blank))).elim
        · exact n
      have liveSide : (⟨z,5⟩ : Site 6) ∈ occupied delta 5 := (occupied_iff _ _ _).mpr
        ⟨hz,fun e => Role.noConfusion (sideVal.symm.trans e)⟩
      exact adhesionGroups_closed delta 5 member hp (.step liveSide
        (by simp [connected,sideVal,n,show ringAdjacent (5 : Fin 6) 0 = true by decide]) (.seed source (by simp)))
    refine ⟨⟨z,5⟩,sideIn,?_⟩
    right
    have zFits : z < 5 := hz
    have under : z-1 < sixFive.H := by change z - 1 < 5; omega
    change (if h : z-1 < sixFive.H then helper ⟨z-1,h⟩ else .empty) ≠ .empty
    rw [dite_eq_left under]
    rcases pillar ⟨z-1,under⟩ with e | e <;> rw [e] <;> decide
  exact stackAppend_preserves_spatialMake stock ((stackAppend_iff_appendable D T (grounded_controllable D grounded)).mpr
    ⟨pref,columnPrefix_delta_crystal_free pref,fun _ h => stop h⟩)

private theorem groundCrystal65_made (col : Fin 5 → Role) (floor : col 0 = .C)
    (ordinary : ∀ z, 1 ≤ z.val → col z = .empty ∨ col z = .N) :
    SpatialMake (corner65 col (fun _ => .N)) := by
  apply extend65_made col (fun _ => .N) 1 (by decide) _ _ ordinary (fun _ => Or.inl rfl) (fun _ _ => rfl)
  · have made := lone65_made (text65 "C....") 0 (by decide +kernel) (by decide +kernel)
    have both := withHelper65 (text65 "C....") (text65 "N....") made
      (by apply cornerGround65 <;> decide +kernel) (by apply cornerGround65 <;> decide +kernel) (by decide +kernel) (by decide)
    have same : prefix65 col 1 = text65 "C...." := by
      funext z
      rcases rows65 z with rfl | rfl | rfl | rfl | rfl <;> first | exact floor | rfl
    rw [same]
    have helperEq : prefix65 (fun _ => .N) 1 = text65 "N...." := by
      funext z
      rcases rows65 z with rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [helperEq]
    exact both
  · have same : prefix65 col 1 = text65 "C...." := by
      funext z
      rcases rows65 z with rfl | rfl | rfl | rfl | rfl <;> first | exact floor | rfl
    rw [same]
    apply cornerGround65 <;> decide +kernel

private abbrev Donor65 (col : Fin 5 → Role) : Prop :=
  ∃ helper, (∀ z, helper z ≠ .C) ∧ Stable (corner65 col helper) ∧ SpatialMake (corner65 col helper)

private theorem noCrystalDonor65 (col : Fin 5 → Role) (free : ∀ z, col z ≠ .C)
    (onGround : G (corner65 col (fun _ => .N))) : Donor65 col := by
  refine ⟨fun _ => .N,fun _ => Role.noConfusion,grounded_stable _ onGround,?_⟩
  apply make_no_crystal _ (grounded := onGround)
  · intro z q
    rcases columns65 q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact free z | exact Role.noConfusion
  · exact (hasMaterial_iff _).mpr ⟨0,5,Role.noConfusion⟩

private theorem releaseDonor65 (col : Fin 5 → Role) (row : Release65) (listed : row ∈ releaseCases65)
    (pref : prefix65 col (row.top.val+1) = word65 row.core)
    (coreGround : G (corner65 (word65 row.core) (releaseHelper65 row)))
    (grounded : G (corner65 col (word65 row.helper))) (free : ∀ z, word65 row.helper z ≠ .C)
    (ordinary : ∀ z, row.top.val+1 ≤ z.val → col z = .empty ∨ col z = .N)
    (pillar : ∀ z, word65 row.helper z = .N ∨ word65 row.helper z = .P)
    (upper : ∀ z, row.top.val+1 ≤ z.val → word65 row.helper z = .N) : Donor65 col := by
  refine ⟨word65 row.helper,free,grounded_stable _ grounded,?_⟩
  apply extend65_made col (word65 row.helper) (row.top.val+1) (by have := row.top.isLt; omega) _ _ ordinary pillar upper
  · rw [pref]; exact releaseCase65_made row listed
  · rw [pref]; exact coreGround

private def columnWords65 : List (List Role) := [
  [.empty,.empty,.N,.empty,.N], [.N,.empty,.N,.empty,.N], [.P,.empty,.N,.empty,.N],
  [.empty,.empty,.N,.N,.N], [.N,.empty,.N,.N,.N], [.P,.empty,.N,.N,.N],
  [.C,.empty,.N,.empty,.N], [.C,.empty,.N,.N,.N],
  [.empty,.empty,.N,.empty,.C], [.N,.empty,.N,.empty,.C], [.N,.empty,.C,.empty,.N], [.P,.empty,.N,.empty,.C],
  [.empty,.empty,.N,.N,.C], [.empty,.empty,.N,.C,.N], [.N,.empty,.N,.N,.C], [.N,.empty,.N,.C,.N],
  [.N,.empty,.C,.N,.N], [.N,.empty,.C,.N,.C], [.P,.empty,.N,.N,.C], [.P,.empty,.N,.C,.N]]

private theorem columnWords65_made (col : List Role) (member : col ∈ columnWords65) : Donor65 (word65 col) := by
  simp only [columnWords65,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact noCrystalDonor65 _ (by decide +kernel) (by apply cornerGround65 <;> decide +kernel)
  · exact noCrystalDonor65 _ (by decide +kernel) (by apply cornerGround65 <;> decide +kernel)
  · exact noCrystalDonor65 _ (by decide +kernel) (by apply cornerGround65 <;> decide +kernel)
  · exact noCrystalDonor65 _ (by decide +kernel) (by apply cornerGround65 <;> decide +kernel)
  · exact noCrystalDonor65 _ (by decide +kernel) (by apply cornerGround65 <;> decide +kernel)
  · exact noCrystalDonor65 _ (by decide +kernel) (by apply cornerGround65 <;> decide +kernel)
  · exact ⟨fun _ => .N,fun _ => Role.noConfusion,grounded_stable _ (by apply cornerGround65 <;> decide +kernel),
      groundCrystal65_made _ rfl (by decide +kernel)⟩
  · exact ⟨fun _ => .N,fun _ => Role.noConfusion,grounded_stable _ (by apply cornerGround65 <;> decide +kernel),
      groundCrystal65_made _ rfl (by decide +kernel)⟩
  · apply releaseDonor65 _ releaseCases65[0] (List.getElem_mem ..)
    · funext z; rcases rows65 z with rfl | rfl | rfl | rfl | rfl <;> rfl
    · apply cornerGround65 <;> decide +kernel
    · apply cornerGround65 <;> decide +kernel
    all_goals decide +kernel
  · apply releaseDonor65 _ releaseCases65[1] (List.getElem_mem ..)
    · funext z; rcases rows65 z with rfl | rfl | rfl | rfl | rfl <;> rfl
    · apply cornerGround65 <;> decide +kernel
    · apply cornerGround65 <;> decide +kernel
    all_goals decide +kernel
  · apply releaseDonor65 _ releaseCases65[2] (List.getElem_mem ..)
    · funext z; rcases rows65 z with rfl | rfl | rfl | rfl | rfl <;> rfl
    · apply cornerGround65 <;> decide +kernel
    · apply cornerGround65 <;> decide +kernel
    all_goals decide +kernel
  · apply releaseDonor65 _ releaseCases65[3] (List.getElem_mem ..)
    · funext z; rcases rows65 z with rfl | rfl | rfl | rfl | rfl <;> rfl
    · apply cornerGround65 <;> decide +kernel
    · apply cornerGround65 <;> decide +kernel
    all_goals decide +kernel
  · apply releaseDonor65 _ releaseCases65[4] (List.getElem_mem ..)
    · funext z; rcases rows65 z with rfl | rfl | rfl | rfl | rfl <;> rfl
    · apply cornerGround65 <;> decide +kernel
    · apply cornerGround65 <;> decide +kernel
    all_goals decide +kernel
  · apply releaseDonor65 _ releaseCases65[5] (List.getElem_mem ..)
    · funext z; rcases rows65 z with rfl | rfl | rfl | rfl | rfl <;> rfl
    · apply cornerGround65 <;> decide +kernel
    · apply cornerGround65 <;> decide +kernel
    all_goals decide +kernel
  · apply releaseDonor65 _ releaseCases65[6] (List.getElem_mem ..)
    · funext z; rcases rows65 z with rfl | rfl | rfl | rfl | rfl <;> rfl
    · apply cornerGround65 <;> decide +kernel
    · apply cornerGround65 <;> decide +kernel
    all_goals decide +kernel
  · apply releaseDonor65 _ releaseCases65[7] (List.getElem_mem ..)
    · funext z; rcases rows65 z with rfl | rfl | rfl | rfl | rfl <;> rfl
    · apply cornerGround65 <;> decide +kernel
    · apply cornerGround65 <;> decide +kernel
    all_goals decide +kernel
  · apply releaseDonor65 _ releaseCases65[2] (List.getElem_mem ..)
    · funext z; rcases rows65 z with rfl | rfl | rfl | rfl | rfl <;> rfl
    · apply cornerGround65 <;> decide +kernel
    · apply cornerGround65 <;> decide +kernel
    all_goals decide +kernel
  · apply releaseDonor65 _ releaseCases65[8] (List.getElem_mem ..)
    · funext z; rcases rows65 z with rfl | rfl | rfl | rfl | rfl <;> rfl
    · apply cornerGround65 <;> decide +kernel
    · apply cornerGround65 <;> decide +kernel
    all_goals decide +kernel
  · apply releaseDonor65 _ releaseCases65[9] (List.getElem_mem ..)
    · funext z; rcases rows65 z with rfl | rfl | rfl | rfl | rfl <;> rfl
    · apply cornerGround65 <;> decide +kernel
    · apply cornerGround65 <;> decide +kernel
    all_goals decide +kernel
  · apply releaseDonor65 _ releaseCases65[10] (List.getElem_mem ..)
    · funext z; rcases rows65 z with rfl | rfl | rfl | rfl | rfl <;> rfl
    · apply cornerGround65 <;> decide +kernel
    · apply cornerGround65 <;> decide +kernel
    all_goals decide +kernel

private theorem packedWords65 : ∀ a b c d : Role,
    middleCol65 [a,.empty,b,c,d] = true ∨ oppositeCol65 [a,.empty,b,c,d] = true →
    columnWords65.contains [a,.empty,b,c,d] = true := by
  intro a b c d pass
  let body : List Role := [.N,.C]
  let middle : List Role := [.empty,.N,.C]
  have toBody (r : Role) (hit : (r == .N || r == .C) = true) : r ∈ body := by
    rcases Bool.or_eq_true_iff.mp hit with n | c
    · rw [beq_iff_eq.mp n]; decide
    · rw [beq_iff_eq.mp c]; decide
  have roles : b ∈ body ∧ c ∈ middle ∧ d ∈ body := by
    rcases pass with m | o
    · cases c <;> simp only [middleCol65,Bool.and_eq_true,and_assoc] at m
      · exact ⟨toBody _ m.1,by decide,toBody _ m.2.1⟩
      all_goals cases m
    · simp only [oppositeCol65,Bool.and_eq_true,and_assoc] at o
      have mIn := toBody c o.2.1
      change c ∈ ([.N,.C] : List Role) at mIn
      exact ⟨toBody _ o.1,List.mem_cons_of_mem _ mIn,toBody _ o.2.2.1⟩
  simp only [body,middle,List.mem_cons,List.not_mem_nil,or_false] at roles
  rcases roles with ⟨rfl | rfl,rfl | rfl | rfl,rfl | rfl⟩ <;> cases a <;>
    revert pass <;> decide +kernel

private theorem listedDonor65 (profile : List Role) (member : profile ∈ middleColumns65 ++ oppositeColumns65) :
    Donor65 (word65 profile) := by
  have accepts : middleCol65 profile = true ∨ oppositeCol65 profile = true := by
    rcases List.mem_append.mp member with middle | far
    · exact Or.inl (List.mem_filter.mp middle).2
    · exact Or.inr (List.mem_filter.mp far).2
  have fields : ∃ a b c d, profile = [a,.empty,b,c,d] := by
    rcases accepts with m | o
    · unfold middleCol65 at m
      split at m <;> first | exact ⟨_,_,_,_,rfl⟩ | cases m
    · unfold oppositeCol65 at o
      split at o <;> first | exact ⟨_,_,_,_,rfl⟩ | cases o
  obtain ⟨a,b,c,d,rfl⟩ := fields
  exact columnWords65_made _ (List.contains_iff_mem.mp (packedWords65 a b c d accepts))

/-- The classified middle and far columns supply both donors for the three-column assembly. -/
theorem nonKSkeletonLeft65_spatialMake (x : Skeleton sixFive) : NonKSkeletonLeft65 x → SpatialMake x := by
  intro form
  apply nonKSkeletonLeft65_spatialMake_of_corners x form
  obtain ⟨m,hm,below⟩ := List.mem_flatMap.mp ((mem_leftSkeletons65 x).mpr form)
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp below
  rintro q (rfl | rfl)
  · exact listedDonor65 m (List.mem_append_left _ hm)
  · exact listedDonor65 r (List.mem_append_right _ hr)

theorem nonKSkeletonHalf65_spatialMake (x : Skeleton sixFive) : NonKSkeletonHalf65 x → SpatialMake x := by
  rintro (left | right)
  · exact nonKSkeletonLeft65_spatialMake x left
  · rw [← mirror65_twice x]
    exact spatialMake_mirror65 (nonKSkeletonLeft65_spatialMake _ right)

theorem nonKSkeletonHalf65_make (x : Shape sixFive) : NonKSkeletonHalf65 (erase x) → Make x := by
  intro form
  exact (make_iff_spatialMake x).mpr (nonKSkeletonHalf65_spatialMake _ form)

theorem sixFive_half_not_K_make_iff (x : Shape sixFive) : Half65 (erase x) → A (erase x) →
    (Stable (erase x) ∧ ¬ K (erase x)) → Make x := by
  intro half rules h
  exact nonKSkeletonHalf65_make x ((sixFive_half_not_K_iff _ half rules).mp h)


end TMAM
