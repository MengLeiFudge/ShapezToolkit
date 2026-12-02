import TMAM.SixFourStripEquiv
import TMAM.FourLayerClosure

namespace TMAM

private abbrev Col (k : Nat) := Fin (stripConfig k).n
private abbrev col (k start : Nat) (q : Col k) : Col k := turnCol (c := stripConfig k) q start

private theorem inner_bound (i : Fin k) : (stripInner k i).val ≤ k+1 := by
  have cap := i.isLt
  change i.val+1 ≤ k+1
  omega

private def inBand (k start row : Nat) (p : Site (stripConfig k).n) : Prop :=
  ∃ i : Fin k, p = ⟨row,col k start (stripInner k i)⟩

private theorem band_connected (raw : Raw (stripConfig k).n Role) (start row : Nat)
    (vertical : ∀ i : Fin k, ∀ z, (z+1 = row ∨ row+1 = z) → raw ⟨z,col k start (stripInner k i)⟩ = .empty)
    (left : raw ⟨row,col k start 0⟩ = .empty ∨ raw ⟨row,col k start 0⟩ = .P)
    (right : raw ⟨row,col k start (stripRight k)⟩ = .empty ∨ raw ⟨row,col k start (stripRight k)⟩ = .P)
    {p q : Site (stripConfig k).n} (inRow : inBand k start row p)
    (edge : connected raw p q = true) : inBand k start row q := by
  obtain ⟨i,rfl⟩ := inRow
  obtain ⟨z,t⟩ := q
  dsimp only [connected] at edge
  rcases Bool.or_eq_true_iff.mp edge with v | h
  · have first := Bool.and_eq_true_iff.mp v
    have info := Bool.and_eq_true_iff.mp first.1
    have role := beq_iff_eq.mp (Bool.and_eq_true_iff.mp info.1).2
    have same : col k start (stripInner k i) = t := beq_iff_eq.mp info.2
    have step : row+1 = z ∨ z+1 = row := (Bool.or_eq_true_iff.mp first.2).imp beq_iff_eq.mp beq_iff_eq.mp
    subst t
    exact Role.noConfusion (role.symm.trans (vertical i z step.symm))
  · have first := Bool.and_eq_true_iff.mp h
    have info := Bool.and_eq_true_iff.mp first.1
    have same : row = z := beq_iff_eq.mp info.2
    have live := bne_iff_ne.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp info.1).1).1).2
    have nonPin := bne_iff_ne.mp (Bool.and_eq_true_iff.mp info.1).2
    subst z
    rcases strip_inner_neighbor k start i t first.2 with edge | edge | ⟨j,edge⟩
    · subst t
      exact (left.elim live nonPin).elim
    · subst t
      exact (right.elim live nonPin).elim
    · exact ⟨j,congrArg (Site.mk row) edge⟩

private theorem controlled_band_empty (a : Skeleton (stripConfig k)) (controls : K a) (start row : Nat)
    (height : row < 4) (above : 0 < row)
    (vertical : ∀ i : Fin k, ∀ z, (z+1 = row ∨ row+1 = z) → Grid.raw .empty a ⟨z,col k start (stripInner k i)⟩ = .empty)
    (nonPin : ∀ i : Fin k, Grid.raw .empty a ⟨row,col k start (stripInner k i)⟩ ≠ .P)
    (left : Grid.raw .empty a ⟨row,col k start 0⟩ = .empty ∨ Grid.raw .empty a ⟨row,col k start 0⟩ = .P)
    (right : Grid.raw .empty a ⟨row,col k start (stripRight k)⟩ = .empty ∨
      Grid.raw .empty a ⟨row,col k start (stripRight k)⟩ = .P) :
    ∀ i : Fin k, Grid.raw .empty a ⟨row,col k start (stripInner k i)⟩ = .empty := by
  let raw := Grid.raw Role.empty a
  have forbidden {p : Site (stripConfig k).n} (path : Reaches (occupied raw 4) (supportWalk raw) (supportSeed raw true) p)
      (inside : inBand k start row p) : False := by
    induction path with
    | seed _ seed =>
      obtain ⟨i,rfl⟩ := inside
      have h : raw ⟨row,col k start (stripInner k i)⟩ ≠ .P := nonPin i
      simp [supportSeed,Nat.ne_of_gt above,h] at seed
    | @step p q _ edge tail ih =>
      rcases Bool.or_eq_true_iff.mp edge with bond | below
      · exact ih (band_connected raw start row vertical left right inside bond)
      · obtain ⟨i,rfl⟩ := inside
        obtain ⟨z,t⟩ := q
        have ⟨c,h⟩ := Bool.and_eq_true_iff.mp below
        have rowEq : row = z+1 := beq_iff_eq.mp h
        have colEq : col k start (stripInner k i) = t := beq_iff_eq.mp c
        subst t
        exact ((occupied_iff _ _ _).mp (reaches_domain tail)).2 (vertical i z (Or.inl rowEq.symm))
  intro i
  by_cases blank : raw ⟨row,col k start (stripInner k i)⟩ = .empty
  · exact blank
  have live : (⟨row,col k start (stripInner k i)⟩ : Site (stripConfig k).n) ∈ occupied raw 4 :=
    (occupied_iff _ _ _).mpr ⟨height,blank⟩
  exact (forbidden (controllable_walk_in a controls raw 4 (fun _ h => ⟨h,rfl⟩) live) ⟨i,rfl⟩).elim

private theorem append_band_empty (a t : Skeleton (stripConfig k)) (append : AppendableDelta a t) (start row : Nat)
    (height : row < 4) (above : 0 < row)
    (vertical : ∀ i : Fin k, ∀ z, (z+1 = row ∨ row+1 = z) → deltaRaw a t ⟨z,col k start (stripInner k i)⟩ = .empty)
    (noFloor : ∀ i : Fin k, Grid.raw .empty t ⟨row-1,col k start (stripInner k i)⟩ = .empty)
    (left : deltaRaw a t ⟨row,col k start 0⟩ = .empty ∨ deltaRaw a t ⟨row,col k start 0⟩ = .P)
    (right : deltaRaw a t ⟨row,col k start (stripRight k)⟩ = .empty ∨ deltaRaw a t ⟨row,col k start (stripRight k)⟩ = .P) :
    ∀ i : Fin k, deltaRaw a t ⟨row,col k start (stripInner k i)⟩ = .empty := by
  let raw := deltaRaw a t
  intro i
  let p : Site (stripConfig k).n := ⟨row,col k start (stripInner k i)⟩
  by_cases blank : raw p = .empty
  · exact blank
  have live : p ∈ occupied raw 4 := (occupied_iff _ _ _).mpr ⟨height,blank⟩
  obtain ⟨g,hg,pg⟩ := adhesionGroups_cover raw 4 live
  obtain ⟨u,ug,stop⟩ := append.2.2 g hg
  have path := adhesionGroups_connectedIn raw 4 hg pg ug
  have stays {v w : Site (stripConfig k).n} (h : ConnectedIn (occupied raw 4) (connected raw) v w)
      (inside : inBand k start row v) : inBand k start row w := by
    induction h with
    | seed _ equal => exact of_decide_eq_true equal ▸ inside
    | step _ edge _ ih => exact ih (band_connected raw start row vertical left right inside edge)
  obtain ⟨j,rfl⟩ := stays path ⟨i,rfl⟩
  exact (stop.elim (Nat.ne_of_gt above) (fun h => h (noFloor j))).elim

private theorem prefix_below (a t : Skeleton (stripConfig k)) (pref : ColumnPrefix a t) (q : Col k)
    (z upper : Fin 4) (le : z.val ≤ upper.val) (live : a upper q ≠ .empty) : a z q = t z q := by
  obtain ⟨cut,_,reads,_⟩ := pref q
  have bound : upper.val < cut := by
    by_cases lt : upper.val < cut
    · exact lt
    · exact (live ((reads upper).trans (ite_eq_right lt))).elim
  exact (reads z).trans (ite_eq_left (by omega))

private theorem strip_prefix_keeps_bands (a t target : Skeleton (stripConfig k))
    (control : K a) (app : AppendableDelta a t) (start : Nat) (half : StripHalf k target)
    (failed : ¬ (StripBranches k target ∨ StripTopHelper k target))
    (reads : ∀ z (q : Col k), q.val ≤ k+1 → t z (col k start q) = target z q) :
    (∀ z (q : Col k), 0 < q.val → q.val ≤ k+1 → a z (col k start q) = target z q) ∧
    (∀ z : Fin 4, z.val ≤ 1 → a z (col k start 0) = target z 0) := by
  let l := col k start 0
  let r := col k start (stripRight k)
  let m (i : Fin k) := col k start (stripInner k i)
  let pref := app.1
  have readTarget (z : Fin 4) (q : Col k) (fit : q.val ≤ k+1) : t z (col k start q) = target z q := reads z q fit
  have kept (z : Fin 4) (q : Col k) (fit : q.val ≤ k+1) :
      a z (col k start q) = .empty ∨ a z (col k start q) = target z q := by
    by_cases blank : a z (col k start q) = .empty
    · exact Or.inl blank
    · have hold := columnPrefix_keeps pref ⟨z.val,col k start q⟩
        (by simp only [Grid.raw,z.isLt,dite_true]; exact blank)
      exact Or.inr ((by simpa only [Grid.raw,z.isLt,dite_true] using hold.symm : a z (col k start q) = t z (col k start q)).trans
        (readTarget z q fit))
  have crystal (z : Fin 4) (q : Col k) (fit : q.val ≤ k+1) (c : target z q = .C) :
      a z (col k start q) = .C := by
    obtain ⟨bound,_,before,always⟩ := pref (col k start q)
    have v := (readTarget z q fit).trans c
    exact (before z).trans ((ite_eq_left (always z v)).trans v)
  have gap (i : Fin k) : target 2 (stripInner k i) = .empty :=
    Classical.byContradiction (fun live => failed (Or.inl (Or.inl ⟨i,live⟩)))
  have vertical (row : Nat) (rows : row = 1 ∨ row = 3) (i : Fin k) (z : Nat)
      (near : z+1 = row ∨ row+1 = z) : Grid.raw .empty t ⟨z,m i⟩ = .empty := by
    have casesZ : z = 0 ∨ z = 2 ∨ z = 4 := by rcases rows with h|h <;> rcases near with e|e <;> omega
    rcases casesZ with rfl | rfl | rfl
    · have value := (readTarget 0 _ (inner_bound i)).trans (half.innerGround i)
      exact value
    · exact (readTarget 2 _ (inner_bound i)).trans (gap i)
    · rfl
  have blankOld (p : Site (stripConfig k).n) (blank : Grid.raw .empty t p = .empty) : Grid.raw .empty a p = .empty := by
    by_cases live : Grid.raw .empty a p = .empty
    · exact live
    · exact (columnPrefix_keeps pref p live).symm.trans blank
  have blankNew (p : Site (stripConfig k).n) (blank : Grid.raw .empty t p = .empty) : deltaRaw a t p = .empty := by
    simp [deltaRaw,blank]
  have leftTopOld : Grid.raw .empty a ⟨3,l⟩ = .empty ∨ Grid.raw .empty a ⟨3,l⟩ = .P := by
    rcases kept 3 0 (by simp) with blank | keep
    · exact Or.inl blank
    · rcases half.leftTop with blank | pin
      · exact Or.inl (keep.trans blank)
      · exact Or.inr (keep.trans pin)
  have rightLowOld : Grid.raw .empty a ⟨1,r⟩ = .empty ∨ Grid.raw .empty a ⟨1,r⟩ = .P := by
    exact (kept 1 (stripRight k) (Nat.le_refl _)).imp id (·.trans half.rightLow)
  have topNoPin (i : Fin k) : Grid.raw .empty a ⟨3,m i⟩ ≠ .P := by
    rcases kept 3 (stripInner k i) (inner_bound i) with blank | keep
    · rw [show Grid.raw .empty a ⟨3,m i⟩ = .empty from blank]; decide
    · change a 3 (m i) ≠ .P
      rw [keep]
      rcases half.innerTop i with h | h <;> rw [h] <;> decide
  have lowNoPin (i : Fin k) : Grid.raw .empty a ⟨1,m i⟩ ≠ .P := by
    change a 1 (m i) ≠ .P
    rcases kept 1 (stripInner k i) (inner_bound i) with blank | keep
    · rw [blank]; decide
    · rw [keep,half.innerLow]; decide
  have someInner (wallN : target 3 (stripRight k) = .N) : ∃ i, target 3 (stripInner k i) = .C := by
    apply Classical.byContradiction
    intro none
    have all : ∀ i, target 3 (stripInner k i) = .N := fun i => (half.innerTop i).resolve_right (fun h => none ⟨i,h⟩)
    exact failed (Or.inl (Or.inr (Or.inl ⟨all,wallN⟩)))
  have rightOld : a 3 r ≠ .empty := by
    rcases half.rightTop with wallN | wallC
    · intro missing
      obtain ⟨i,c⟩ := someInner wallN
      have all := controlled_band_empty a control start 3 (by decide) (by decide)
        (fun j z near => blankOld _ (vertical 3 (Or.inr rfl) j z near)) topNoPin leftTopOld (Or.inl missing)
      exact Role.noConfusion ((crystal 3 (stripInner k i) (inner_bound i) c).symm.trans (all i))
    · have c := crystal 3 (stripRight k) (Nat.le_refl _) wallC
      rw [show a 3 r = .C from c]; decide
  have rightEq (z : Fin 4) : a z r = target z (stripRight k) :=
    (prefix_below a t pref r z 3 (by have hz := z.isLt; change z.val ≤ 3; omega) rightOld).trans
      (readTarget z _ (Nat.le_refl _))
  have leftTopNew : deltaRaw a t ⟨3,l⟩ = .empty ∨ deltaRaw a t ⟨3,l⟩ = .P := by
    unfold deltaRaw
    split
    · have value : Grid.raw .empty t ⟨3,l⟩ = target 3 0 := readTarget 3 0 (by simp)
      exact value ▸ half.leftTop
    · exact Or.inl rfl
  have rightNew (z : Fin 4) : deltaRaw a t ⟨z.val,r⟩ = .empty := by
    have live : Grid.raw .empty a ⟨z.val,r⟩ ≠ .empty := by
      simp only [Grid.raw,z.isLt,dite_true,rightEq]
      exact half.rightFull z
    exact ite_eq_right live
  have topOld (i : Fin k) : a 3 (m i) ≠ .empty := by
    intro missing
    have none := append_band_empty a t app start 3 (by decide) (by decide)
      (fun j z near => blankNew _ (vertical 3 (Or.inr rfl) j z near))
      (fun j => vertical 3 (Or.inr rfl) j 2 (Or.inl rfl)) leftTopNew (Or.inl (rightNew 3)) i
    have now : Grid.raw .empty t ⟨3,m i⟩ = .empty := by
      change (if Grid.raw Role.empty a ⟨3,m i⟩ = .empty then Grid.raw .empty t ⟨3,m i⟩ else .empty) = .empty at none
      rwa [ite_eq_left (show Grid.raw .empty a ⟨3,m i⟩ = .empty from missing)] at none
    have bad := (readTarget 3 _ (inner_bound i)).symm.trans now
    rcases half.innerTop i with h | h <;> exact Role.noConfusion (h.symm.trans bad)
  have innerEq (z : Fin 4) (i : Fin k) : a z (m i) = target z (stripInner k i) :=
    (prefix_below a t pref (m i) z 3 (by have hz := z.isLt; change z.val ≤ 3; omega) (topOld i)).trans
      (readTarget z _ (inner_bound i))
  have leftOld : a 1 l ≠ .empty := by
    by_cases lowC : target 1 0 = .C
    · rw [show a 1 l = .C from crystal 1 0 (by simp) lowC]; decide
    by_cases midC : target 2 0 = .C
    · have c := crystal 2 0 (by simp) midC
      have value := (prefix_below a t pref l 1 2 (by decide) (by rw [c]; decide)).trans (readTarget 1 0 (by simp))
      rw [value,half.leftLow.resolve_right lowC]; decide
    let j : Fin k := ⟨0,half.positive⟩
    have firstC : target 3 (stripInner k j) = .C := by
      apply (half.innerTop j).resolve_left
      intro firstN
      exact failed (Or.inr ⟨firstN,Or.inr ⟨half.leftLow.resolve_right lowC,midC⟩⟩)
    intro missing
    have all := controlled_band_empty a control start 1 (by decide) (by decide)
      (fun i z near => blankOld _ (vertical 1 (Or.inl rfl) i z near)) lowNoPin (Or.inl missing) rightLowOld
    exact Role.noConfusion (((innerEq 1 j).trans (half.innerLow j)).symm.trans (all j))
  constructor
  · intro z q positive fit
    by_cases wall : q.val = k+1
    · have same : q = stripRight k := Fin.ext wall
      subst q
      exact rightEq z
    let i : Fin k := ⟨q.val-1,by omega⟩
    have same : q = stripInner k i := Fin.ext (by change q.val = q.val-1+1; omega)
    rw [same]
    exact innerEq z i
  · intro z le
    exact (prefix_below a t pref l z 1 le leftOld).trans (readTarget z 0 (by simp))

/-- Stacking a failed strip keeps its right wall, both inner bands and left foot in the lower input. -/
theorem failedStripWindow_stack_keeps_bands (a b target : Skeleton (stripConfig k))
    (made : SpatialMake a) (start : Nat) (half : StripHalf k target)
    (failed : ¬ (StripBranches k target ∨ StripTopHelper k target))
    (reads : ∀ z (q : Col k), q.val ≤ k+1 → stack spatial a b z (col k start q) = target z q) :
    (∀ z (q : Col k), 0 < q.val → q.val ≤ k+1 → a z (col k start q) = target z q) ∧
    (∀ z : Fin 4, z.val ≤ 1 → a z (col k start 0) = target z 0) := by
  have control := four_layer_closure_K rfl a made
  exact strip_prefix_keeps_bands a (stack spatial a b) target control (appendableDelta_stack a b control) start half failed reads

private theorem strip_stable_of_bands (x : Skeleton (stripConfig k)) (rules : A x)
    (confined : ∀ z q, k+2 ≤ q.val → x z q = .empty)
    (leftFoot : x 0 0 ≠ .empty) (leftLow : x 1 0 = .N ∨ x 1 0 = .C)
    (leftTop : x 3 0 = .empty ∨ x 3 0 = .P)
    (innerLow : ∀ i, x 1 (stripInner k i) = .N)
    (innerTop : ∀ i, x 3 (stripInner k i) = .N ∨ x 3 (stripInner k i) = .C)
    (rightFull : ∀ z, x z (stripRight k) ≠ .empty)
    (rightTop : x 3 (stripRight k) = .N ∨ x 3 (stripRight k) = .C) : Stable x := by
  apply grounded_stable
  let raw := Grid.raw .empty x
  let path (z : Nat) (q : Col k) := Reaches (occupied raw 4) (supportWalk raw) (·.z == 0) ⟨z,q⟩
  have lower (z : Nat) (q : Col k) (fit : z+1 < 4) (live : raw ⟨z+1,q⟩ ≠ .empty)
      (below : path z q) : path (z+1) q :=
    .step ((occupied_iff _ _ _).mpr ⟨fit,live⟩) (by simp [supportWalk,lowerStep]) below
  have across (z : Fin 4) (q r : Col k) (a : x z q = .N ∨ x z q = .C) (b : x z r = .N ∨ x z r = .C)
      (near : ringAdjacent q r = true) (other : path z.val r) : path z.val q := by
    have collect : (⟨z.val,q⟩ : Site (stripConfig k).n) ∈ occupied raw 4 := by
      apply (occupied_iff _ _ _).mpr
      refine ⟨z.isLt,?_⟩
      simp only [raw,Grid.raw,z.isLt,dite_true]
      rcases a with h|h <;> rw [h] <;> decide
    apply Reaches.step collect _ other
    rcases a with a|a <;> rcases b with b|b <;> simp [supportWalk,connected,raw,Grid.raw,z.isLt,a,b,near]
  have index (q : Col k) (lo : 0 < q.val) (hi : q.val < k+1) : ∃ i : Fin k, q = stripInner k i := by
    refine ⟨⟨q.val-1,by omega⟩,Fin.ext ?_⟩
    change q.val = q.val-1+1
    omega
  have adjacent (q r : Col k) (step : q.val+1 = r.val) : ringAdjacent q r = true := by
    apply Bool.or_eq_true_iff.mpr
    left
    exact beq_iff_eq.mpr (by rw [step,Nat.mod_eq_of_lt r.isLt])
  have seed (q : Col k) (live : x 0 q ≠ .empty) : path 0 q :=
    .seed ((occupied_iff _ _ _).mpr ⟨by change 0 < 4; decide,live⟩) rfl
  have lowRole (q : Col k) (fit : q.val < k+1) : x 1 q = .N ∨ x 1 q = .C := by
    by_cases zero : q.val = 0
    · rw [show q = 0 from Fin.ext zero]; exact leftLow
    obtain ⟨i,rfl⟩ := index q (by omega) fit
    exact Or.inl (innerLow i)
  have low (q : Col k) (fit : q.val < k+1) : path 1 q := by
    induction h : q.val generalizing q with
    | zero =>
      have same : q = 0 := Fin.ext h
      subst q
      apply lower 0 0 (by decide) _ (seed 0 leftFoot)
      change x 1 0 ≠ .empty
      rcases leftLow with e|e <;> rw [e] <;> decide
    | succ j ih =>
      let p : Col k := ⟨j,by change j < 2*(k+2); omega⟩
      have pf : p.val < k+1 := by change j < k+1; omega
      have near : ringAdjacent q p = true := by
        apply Bool.or_eq_true_iff.mpr
        right
        exact beq_iff_eq.mpr (by rw [show p.val+1 = q.val from h.symm, Nat.mod_eq_of_lt q.isLt])
      exact across 1 q p (lowRole q fit) (lowRole p pf) near (ih p pf rfl)
  let wall := stripRight k
  have wall1 : path 1 wall := lower 0 wall (by decide) (rightFull 1) (seed wall (rightFull 0))
  have wall2 : path 2 wall := lower 1 wall (by decide) (rightFull 2) wall1
  have highRole (q : Col k) (lo : 0 < q.val) (fit : q.val ≤ k+1) : x 3 q = .N ∨ x 3 q = .C := by
    by_cases last : q.val = k+1
    · rw [show q = wall from Fin.ext last]; exact rightTop
    obtain ⟨i,rfl⟩ := index q lo (by omega)
    exact innerTop i
  have high (q : Col k) (lo : 0 < q.val) (fit : q.val ≤ k+1) : path 3 q := by
    induction e : k+1-q.val generalizing q with
    | zero =>
      have same : q = wall := Fin.ext (by change q.val = k+1; omega)
      subst q
      exact lower 2 wall (by decide) (rightFull 3) wall2
    | succ j ih =>
      let p : Col k := ⟨q.val+1,by change q.val+1 < 2*(k+2); omega⟩
      have pf : p.val ≤ k+1 := by change q.val+1 ≤ k+1; omega
      have lp : 0 < p.val := by change 0 < q.val+1; omega
      exact across 3 q p (highRole q lo fit) (highRole p lp pf) (adjacent q p rfl)
        (ih p lp pf (by change k+1-(q.val+1)=j; omega))
  apply grounded_of_walks x
  rintro ⟨z,q⟩ present
  obtain ⟨fit,live⟩ := (occupied_iff _ _ _).mp present
  change z < 4 at fit
  change path z q
  by_cases outside : k+2 ≤ q.val
  · exact (live (by simp only [Grid.raw,fit,dite_true]; exact confined ⟨z,fit⟩ q outside)).elim
  have casesZ : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by omega
  rcases casesZ with rfl | rfl | rfl | rfl
  · exact .seed present rfl
  · by_cases last : q.val = k+1
    · rw [show q = wall from Fin.ext last]; exact wall1
    · exact low q (by omega)
  · by_cases last : q.val = k+1
    · rw [show q = wall from Fin.ext last]; exact wall2
    · exact lower 1 q (by decide) live (low q (by omega))
  · by_cases zero : q.val = 0
    · have eq : q = 0 := Fin.ext zero
      subst q
      have pin : raw ⟨3,0⟩ = .P := leftTop.resolve_left live
      have pins := (admissible_iff_column_rules x).mp rules |>.1
      have support := List.all_eq_true.mp pins _ present
      have stop : raw ⟨2,0⟩ ≠ .empty := by
        change (raw ⟨3,0⟩ != .P || (3 : Nat) == 0 || raw ⟨2,0⟩ != .empty) = true at support
        simpa [pin] using support
      exact lower 2 0 (by decide) live (lower 1 0 (by decide) stop (low 0 (by simp)))
    · exact high q (by omega) (by omega)

private theorem failedStripWindow_of_left_tail (a target : Skeleton (stripConfig k)) (start : Nat)
    (rules : A a) (half : StripHalf k target) (failed : ¬ (StripBranches k target ∨ StripTopHelper k target))
    (reads : ∀ z (q : Col k), 0 < q.val → q.val ≤ k+1 → a z (col k start q) = target z q)
    (foot : ∀ z : Fin 4, z.val ≤ 1 → a z (col k start 0) = target z 0)
    (leftTop : a 3 (col k start 0) = .empty ∨ a 3 (col k start 0) = .P)
    (normal : a 2 (col k start 0) = .N → target 2 0 = .N)
    (crystal : target 2 0 = .C → a 2 (col k start 0) = .C) : FailedStripWindow k a start := by
  let y : Skeleton (stripConfig k) := fun z q => if q = 0 then a z (col k start 0) else target z q
  have other (z : Fin 4) (q : Col k) (positive : 0 < q.val) : y z q = target z q :=
    ite_eq_right (fun same => (Nat.ne_of_gt positive) (congrArg Fin.val same))
  have yleft (z : Fin 4) : y z 0 = a z (col k start 0) := ite_eq_left rfl
  have innerPos (i : Fin k) : 0 < (stripInner k i).val := by change 0 < i.val+1; omega
  have wallPos : 0 < (stripRight k).val := by change 0 < k+1; omega
  have yRule : A y := by
    intro q
    by_cases zero : q = 0
    · subst q; simpa only [y, ite_true] using rules (col k start 0)
    · simpa only [y, ite_eq_right zero] using half.admissible q
  have yConfined (z : Fin 4) (q : Col k) (b : k+2 ≤ q.val) : y z q = .empty :=
    (other z q (by omega)).trans (half.confined z q b)
  have yFoot : y 0 0 ≠ .empty := fun blank => half.leftGround ((foot 0 (by decide)).symm.trans ((yleft 0).symm.trans blank))
  have yLow : y 1 0 = .N ∨ y 1 0 = .C := by rw [yleft,foot 1 (by decide)]; exact half.leftLow
  have yTop : y 3 0 = .empty ∨ y 3 0 = .P := by rw [yleft]; exact leftTop
  have yInnerGround (i : Fin k) : y 0 (stripInner k i) = .empty :=
    (other 0 _ (innerPos i)).trans (half.innerGround i)
  have yInnerLow (i : Fin k) : y 1 (stripInner k i) = .N :=
    (other 1 _ (innerPos i)).trans (half.innerLow i)
  have yInnerTop (i : Fin k) : y 3 (stripInner k i) = .N ∨ y 3 (stripInner k i) = .C := by
    rw [other 3 _ (innerPos i)]; exact half.innerTop i
  have yWall (z : Fin 4) : y z (stripRight k) ≠ .empty := fun blank => half.rightFull z ((other z _ wallPos).symm.trans blank)
  have yWallTop : y 3 (stripRight k) = .N ∨ y 3 (stripRight k) = .C := by
    rw [other 3 _ wallPos]; exact half.rightTop
  have midNotC (no : y 2 0 ≠ .C) : target 2 0 ≠ .C := fun e => no ((yleft 2).trans (crystal e))
  have lowSame : y 1 0 = target 1 0 := (yleft 1).trans (foot 1 (by decide))
  refine ⟨y,⟨half.positive,yRule,strip_stable_of_bands y yRule yConfined yFoot yLow yTop yInnerLow yInnerTop yWall yWallTop,
    yConfined,yFoot,yLow,yTop,yInnerGround,yInnerLow,yInnerTop,yWall,(other 1 _ wallPos).trans half.rightLow,yWallTop⟩,?_,?_⟩
  · intro passes
    apply failed
    rcases passes with (⟨i,live⟩ | ⟨top,wall⟩ | ⟨low,mid,pin⟩) | ⟨top,options⟩
    · exact Or.inl (Or.inl ⟨i,fun blank => live ((other 2 _ (innerPos i)).trans blank)⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨fun i => (other 3 _ (innerPos i)).symm.trans (top i),
        (other 3 _ wallPos).symm.trans wall⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨lowSame.symm.trans low,midNotC mid,(other 2 _ wallPos).symm.trans pin⟩))
    · have one : 0 < (1 : Col k).val := by change 0 < 1; decide
      exact Or.inr ⟨(other 3 1 one).symm.trans top,options.imp (fun n => normal ((yleft 2).symm.trans n))
        (fun ⟨low,mid⟩ => ⟨lowSame.symm.trans low,midNotC mid⟩)⟩
  · intro z q fit
    by_cases zero : q.val = 0
    · have eq : q = 0 := Fin.ext zero
      subst q
      exact (yleft z).symm
    · exact (reads z q (Nat.pos_of_ne_zero zero) fit).trans (other z q (Nat.pos_of_ne_zero zero)).symm

/-- A failed strip in a stack output already occurs in its lower input. -/
theorem failedStripWindow_stack_input (a b : Skeleton (stripConfig k)) (madeA : SpatialMake a) (start : Nat)
    (window : FailedStripWindow k (stack spatial a b) start) : FailedStripWindow k a start := by
  obtain ⟨target,half,failed,reads⟩ := window
  obtain ⟨middle,foot⟩ := failedStripWindow_stack_keeps_bands a b target madeA start half failed reads
  have pref := columnPrefix_stack a b (four_layer_closure_K rfl a madeA)
  let l := col k start 0
  have retained (z : Fin 4) (live : a z l ≠ .empty) : a z l = target z 0 :=
    (by simpa only [Grid.raw,z.isLt,dite_true] using
      (columnPrefix_keeps pref ⟨z.val,l⟩ (by simp only [Grid.raw,z.isLt,dite_true]; exact live)).symm :
      a z l = stack spatial a b z l).trans (reads z 0 (by simp))
  apply failedStripWindow_of_left_tail a target start (spatialMake_implies_A a madeA) half failed middle foot
  · by_cases blank : a 3 l = .empty
    · exact Or.inl blank
    · rw [show a 3 l = target 3 0 from retained 3 blank]; exact half.leftTop
  · intro n
    exact (retained 2 (by rw [n]; decide)).symm.trans n
  · intro c
    obtain ⟨bound,_,vals,crystals⟩ := pref l
    have v : stack spatial a b 2 l = .C := (reads 2 0 (by simp)).trans c
    exact (vals 2).trans ((ite_eq_left (crystals 2 v)).trans v)

private def cutMaskAt (x : Skeleton (stripConfig k)) (side : Side) : Raw (stripConfig k).n Role :=
  fun p => if side.keeps p.q then Grid.raw .empty x p else .empty

private def cutRawAt (x : Skeleton (stripConfig k)) (side : Side) : Raw (stripConfig k).n Role :=
  removeBroken (cutMaskAt x side) (fusionGroups (Grid.raw .empty x) 4)

private theorem cutRawAt_settles (x : Skeleton (stripConfig k)) (side : Side) :
    cut spatial x side = collapse (stripConfig k) .empty id (cutRawAt x side) 4 [] :=
  collapse_spatial_prepared (stripConfig k) (cutMaskAt x side) 4 (fusionGroups (Grid.raw .empty x) 4)

private theorem cutRawAt_agrees (x : Skeleton (stripConfig k)) (side : Side) (p : Site (stripConfig k).n)
    (live : cutRawAt x side p ≠ .empty) : cutRawAt x side p = Grid.raw .empty x p := by
  rcases removeBroken_eq_or_empty (cutMaskAt x side) (fusionGroups (Grid.raw .empty x) 4) p with same | lost
  · change cutRawAt x side p = cutMaskAt x side p at same
    cases kept : side.keeps p.q
    · exact (live (by simpa [cutMaskAt,kept] using same)).elim
    · simpa [cutMaskAt,kept] using same
  · exact (live lost).elim

private theorem cutRawAt_noncrystal (x : Skeleton (stripConfig k)) (side : Side) (p : Site (stripConfig k).n)
    (kept : side.keeps p.q = true) (role : Grid.raw .empty x p ≠ .C) :
    cutRawAt x side p = Grid.raw .empty x p := by
  let raw := Grid.raw Role.empty x
  let broken := (fusionGroups raw 4).filter fun g => g.any fun a => cutMaskAt x side a == .empty
  change (if broken.any (·.contains p) then .empty else cutMaskAt x side p) = raw p
  cases hit : broken.any (·.contains p)
  · simp only [Bool.false_eq_true,ite_false,cutMaskAt,kept,ite_true,raw]
  · obtain ⟨g,hg,mem⟩ := List.any_eq_true.mp hit
    exact (role (fusionGroups_sites_crystal raw 4 (List.mem_filter.mp hg).1 (by simpa using mem))).elim

private theorem cutRawAt_has_crystal (x : Skeleton (stripConfig k)) (side : Side) (z : Fin 4) (q : Col k)
    (crystal : cut spatial x side z q = .C) : cutRawAt x side ⟨z.val,q⟩ = .C := by
  let raw := cutRawAt x side
  have eq := cutRawAt_settles x side
  have live : Grid.raw .empty (collapse (stripConfig k) .empty id raw 4 []) ⟨z.val,q⟩ ≠ .empty := by
    rw [← eq]
    simp only [Grid.raw,z.isLt,dite_true,crystal]
    decide
  obtain ⟨s,pair⟩ := collapse_has_origin (stripConfig k) raw 4 ((occupied_iff _ _ _).mpr ⟨z.isLt,live⟩)
  have same : raw s = .C := by
    have read := (collapse_read_origin (stripConfig k) raw 4 pair z.isLt).2
    rw [← eq] at read
    exact (by simpa only [Grid.raw,z.isLt,dite_true] using read.symm : raw s = cut spatial x side z q).trans crystal
  have back := settlement_crystal_fixed raw 4 [] pair same
  subst s
  exact same

private theorem cutRawAt_of_kept_role (x : Skeleton (stripConfig k)) (side : Side) (z : Fin 4) (q : Col k)
    (kept : side.keeps q = true) (same : cut spatial x side z q = x z q) :
    cutRawAt x side ⟨z.val,q⟩ = x z q := by
  by_cases crystal : x z q = .C
  · exact (cutRawAt_has_crystal x side z q (same.trans crystal)).trans crystal.symm
  · have eq := cutRawAt_noncrystal x side ⟨z.val,q⟩ kept (by simpa only [Grid.raw,z.isLt,dite_true] using crystal)
    simpa only [Grid.raw,z.isLt,dite_true] using eq

private theorem rawFixedPair (raw : Raw (stripConfig k).n Role) {p : Site (stripConfig k).n}
    (fixed : p ∈ (stationaryGroups (adhesionGroups raw 4)).flatten) : (p,p) ∈ settlement raw 4 [] := by
  obtain ⟨g,hg,hp⟩ := List.mem_flatten.mp fixed
  exact settlement_keeps_fixed raw 4 [] hg hp

private theorem read_cut_fixed (x : Skeleton (stripConfig k)) (side : Side) (z : Fin 4) (q : Col k)
    (fixed : (⟨z.val,q⟩ : Site (stripConfig k).n) ∈ (stationaryGroups (adhesionGroups (cutRawAt x side) 4)).flatten) :
    cut spatial x side z q = cutRawAt x side ⟨z.val,q⟩ := by
  have eq := cutRawAt_settles x side
  have same := (collapse_read_origin (stripConfig k) (cutRawAt x side) 4 (rawFixedPair _ fixed) z.isLt).2
  rw [← eq] at same
  simpa only [Grid.raw,z.isLt,dite_true] using same

private theorem rawGround (raw : Raw (stripConfig k).n Role) (q : Col k) (live : raw ⟨0,q⟩ ≠ .empty) :
    (⟨0,q⟩ : Site (stripConfig k).n) ∈ (stationaryGroups (adhesionGroups raw 4)).flatten := by
  obtain ⟨g,hg,hp⟩ := adhesionGroups_cover raw 4 ((occupied_iff _ _ _).mpr ⟨by change 0 < 4; decide,live⟩)
  exact List.mem_flatten.mpr ⟨g,stationaryGroups_ground _ hg (List.any_eq_true.mpr ⟨_,hp,rfl⟩),hp⟩

private theorem rawFixedAcross (raw : Raw (stripConfig k).n Role) {a b : Site (stripConfig k).n}
    (fixed : b ∈ (stationaryGroups (adhesionGroups raw 4)).flatten) (aLive : a ∈ occupied raw 4)
    (edge : connected raw a b = true) : a ∈ (stationaryGroups (adhesionGroups raw 4)).flatten := by
  obtain ⟨g,hg,hb⟩ := List.mem_flatten.mp fixed
  have group := stationaryGroups_subset _ hg
  exact List.mem_flatten.mpr ⟨g,hg,adhesionGroups_closed raw 4 group hb
    (.step aLive edge (.seed (adhesionGroups_occupied raw 4 group hb) (by simp)))⟩

private theorem strip_adjacent (k start : Nat) (a b : Col k) (step : a.val+1 = b.val) :
    ringAdjacent (col k start a) (col k start b) = true := by
  rw [rotate_adjacency (c := stripConfig k)]
  exact Bool.or_eq_true_iff.mpr (Or.inl (beq_iff_eq.mpr (by rw [step,Nat.mod_eq_of_lt b.isLt])))

private theorem strip_adjacent_symm {a b : Fin n} (adj : ringAdjacent a b = true) : ringAdjacent b a = true := by
  simpa only [ringAdjacent,Bool.or_comm] using adj

private theorem strip_cut_raw_low_fixed (x : Skeleton (stripConfig k)) (side : Side) (start : Nat)
    (window : FailedStripWindow k (cut spatial x side) start) :
    ∀ q : Col k, q.val ≤ k →
      (⟨1,col k start q⟩ : Site (stripConfig k).n) ∈ (stationaryGroups (adhesionGroups (cutRawAt x side) 4)).flatten := by
  have foot := failedStripWindow_cut_keeps_left_foot x side start window
  have low := failedStripWindow_cut_keeps_low_band x side start window
  obtain ⟨target,half,_,reads⟩ := window
  let raw := cutRawAt x side
  have keptAt (z : Fin 4) (q : Col k) (live : cut spatial x side z q ≠ .empty) : side.keeps q = true := by
    cases keep : side.keeps q
    · exact (live (cut_spatial_confined x side z q keep)).elim
    · rfl
  have readLeft (z : Fin 4) (below : z.val ≤ 1) (live : target z 0 ≠ .empty) : raw ⟨z.val,col k start 0⟩ = target z 0 := by
    have read := reads z 0 (by simp)
    have nonempty : cut spatial x side z (col k start 0) ≠ .empty := read ▸ live
    exact (cutRawAt_of_kept_role x side z _ (keptAt z _ nonempty) (foot z below)).trans ((foot z below).symm.trans read)
  have left := readLeft 1 (by decide) (by rcases half.leftLow with h|h <;> rw [h] <;> decide)
  have leftPath := rawGround raw (col k start 0) (fun e => half.leftGround ((readLeft 0 (by decide) half.leftGround).symm.trans e))
  have rawRole (q : Col k) (fit : q.val ≤ k) : raw ⟨1,col k start q⟩ = .N ∨ raw ⟨1,col k start q⟩ = .C := by
    by_cases zero : q.val = 0
    · have loc : q = 0 := Fin.ext zero
      subst q
      exact left ▸ half.leftLow
    let i : Fin k := ⟨q.val-1,by omega⟩
    have loc : q = stripInner k i := Fin.ext (by change q.val = q.val-1+1; omega)
    rw [loc]
    have read := (reads 1 (stripInner k i) (inner_bound i)).trans (half.innerLow i)
    have keep := keptAt 1 (col k start (stripInner k i)) (by rw [read]; decide)
    exact Or.inl ((cutRawAt_of_kept_role x side 1 _ keep (low i)).trans ((low i).symm.trans read))
  intro q fit
  induction h : q.val generalizing q with
  | zero =>
    have eq : q = 0 := Fin.ext h
    subst q
    exact stationary_cell_above raw 4 0 _ leftPath
      ((occupied_iff _ _ _).mpr ⟨by change 1 < 4; decide,by rcases rawRole 0 fit with h|h <;> rw [h] <;> decide⟩)
  | succ j ih =>
    let p : Col k := ⟨j,by change j < 2*(k+2); omega⟩
    have pf : p.val ≤ k := by change j ≤ k; omega
    have near := strip_adjacent_symm (strip_adjacent k start p q h.symm)
    have edge : connected raw ⟨1,col k start q⟩ ⟨1,col k start p⟩ = true := by
      rcases rawRole q fit with r|r <;> rcases rawRole p pf with s|s <;> simp [connected,near,r,s]
    exact rawFixedAcross raw (ih p pf rfl)
      ((occupied_iff _ _ _).mpr ⟨by change 1 < 4; decide,by rcases rawRole q fit with h|h <;> rw [h] <;> decide⟩) edge

private theorem cutRawAt_fused_survives (x : Skeleton (stripConfig k)) (side : Side) (p q : Site (stripConfig k).n)
    (kept : side.keeps p.q = true) (qFit : q.z < 4) (edge : fused (Grid.raw .empty x) p q = true)
    (live : cutRawAt x side q ≠ .empty) : cutRawAt x side p = Grid.raw .empty x p := by
  let raw := Grid.raw Role.empty x
  let broken := (fusionGroups raw 4).filter fun g => g.any fun a => cutMaskAt x side a == .empty
  change (if broken.any (·.contains p) then .empty else cutMaskAt x side p) = raw p
  cases erase : broken.any (·.contains p)
  · simp only [Bool.false_eq_true,ite_false,cutMaskAt,kept,ite_true,raw]
  · obtain ⟨g,hg,mem⟩ := List.any_eq_true.mp erase
    have qMem := fusionGroups_closed_at_edge raw 4 (List.mem_filter.mp hg).1 (by simpa using mem) qFit
      (fused_symmetric raw p q ▸ edge)
    have hit : broken.any (·.contains q) = true := List.any_eq_true.mpr ⟨g,hg,by simpa using qMem⟩
    exact (live (show (if broken.any (·.contains q) then .empty else cutMaskAt x side q) = .empty from ite_eq_left hit)).elim

private theorem left_low_crystal_of_failed_helper (target : Skeleton (stripConfig k)) (half : StripHalf k target)
    (failed : ¬ (StripBranches k target ∨ StripTopHelper k target)) (first : target 3 1 = .N)
    (nonCrystal : target 2 0 ≠ .C) : target 1 0 = .C ∧ target 2 0 ≠ .N := by
  exact ⟨half.leftLow.resolve_left (fun low => failed (Or.inr ⟨first,Or.inr ⟨low,nonCrystal⟩⟩)),
    fun mid => failed (Or.inr ⟨first,Or.inl mid⟩)⟩

private theorem left_two_crystals_middle (x : Skeleton (stripConfig k)) (rules : A x) (q : Col k)
    (lo : x 1 q = .C) (hi : x 3 q = .C) : x 2 q = .N ∨ x 2 q = .C := by
  let raw := Grid.raw .empty x
  have low : raw ⟨1,q⟩ = .C := lo
  have high : raw ⟨3,q⟩ = .C := hi
  have a := (admissible_iff_column_rules x).mp rules
  cases role : x 2 q
  · have blank : raw ⟨3-1,q⟩ = .empty := role
    obtain ⟨t,ht,n,between⟩ := a.2.2.1 3 (by change 3 < 4; decide) q high (by decide) blank
    have options : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases options with rfl | rfl | rfl
    · exact Role.noConfusion (low.symm.trans (between 1 (by decide) (by decide)))
    · exact Role.noConfusion (low.symm.trans n)
    · exact Role.noConfusion (blank.symm.trans n)
  · exact Or.inl rfl
  · exact Or.inr rfl
  · have pin : raw ⟨2,q⟩ = .P := role
    exact Role.noConfusion (low.symm.trans (a.2.1 3 (by change 3 < 4; decide) q high 2 (by decide) pin 1 (by decide)))

private theorem strip_cut_left_tail (x target : Skeleton (stripConfig k)) (side : Side) (start : Nat)
    (good : A x) (half : StripHalf k target)
    (failed : ¬ (StripBranches k target ∨ StripTopHelper k target))
    (reads : ∀ z (q : Col k), q.val ≤ k+1 → cut spatial x side z (col k start q) = target z q) :
    let l := col k start 0
    (x 3 l = .empty ∨ x 3 l = .P) ∧ (x 2 l = .N → target 2 0 = .N) ∧ (target 2 0 = .C → x 2 l = .C) := by
  let l := col k start 0
  let r := col k start (stripRight k)
  let first : Fin k := ⟨0,half.positive⟩
  let m := col k start (stripInner k first)
  let raw := cutRawAt x side
  let orig := Grid.raw Role.empty x
  have win : FailedStripWindow k (cut spatial x side) start := ⟨target,half,failed,reads⟩
  have read (z : Fin 4) : cut spatial x side z l = target z 0 := reads z 0 (by simp)
  have kept : side.keeps l = true := by
    cases stays : side.keeps l
    · exact (half.leftGround ((read 0).symm.trans (cut_spatial_confined x side 0 l stays))).elim
    · rfl
  have crystalOut (z : Fin 4) (c : target z 0 = .C) : raw ⟨z.val,l⟩ = .C :=
    cutRawAt_has_crystal x side z l ((read z).trans c)
  have back (z : Fin 4) (c : target z 0 = .C) : x z l = .C := by
    have rc := crystalOut z c
    have agree := cutRawAt_agrees x side ⟨z.val,l⟩ (by change raw ⟨z.val,l⟩ ≠ .empty; rw [rc]; decide)
    exact (by simpa only [Grid.raw,z.isLt,dite_true] using agree.symm : x z l = raw ⟨z.val,l⟩).trans rc
  have fixedLow := strip_cut_raw_low_fixed x side start win 0 (by simp)
  have midStays (live : raw ⟨2,l⟩ ≠ .empty) : cut spatial x side 2 l = raw ⟨2,l⟩ :=
    read_cut_fixed x side 2 l (stationary_cell_above raw 4 1 l fixedLow ((occupied_iff _ _ _).mpr ⟨by change 2 < 4; decide,live⟩))
  have normal (role : x 2 l = .N) : target 2 0 = .N := by
    have rc : raw ⟨2,l⟩ = .N := (cutRawAt_noncrystal x side ⟨2,l⟩ kept (by change x 2 l ≠ .C; rw [role]; decide)).trans role
    exact (read 2).symm.trans ((midStays (by rw [rc]; decide)).trans rc)
  have wall (z : Fin 4) : cut spatial x side z r ≠ .empty :=
    fun blank => half.rightFull z ((reads z _ (Nat.le_refl _)).symm.trans blank)
  have tops (i : Fin k) : cut spatial x side 3 (col k start (stripInner k i)) = .N ∨
      cut spatial x side 3 (col k start (stripInner k i)) = .C := by
    rw [reads 3 _ (inner_bound i)]
    exact half.innerTop i
  have cutEq := cutRawAt_settles x side
  have wallNotPin : cut spatial x side 3 r ≠ .P := by
    change cut spatial x side 3 (col k start (stripRight k)) ≠ .P
    rw [reads 3 _ (Nat.le_refl _)]
    rcases half.rightTop with h|h <;> rw [h] <;> decide
  have fixedTop := strip_top_band_fixed k start raw
    (fun z => show collapse (stripConfig k) .empty id (cutRawAt x side) 4 [] z r ≠ .empty from by rw [← cutEq]; exact wall z)
    (show collapse (stripConfig k) .empty id (cutRawAt x side) 4 [] 3 r ≠ .P from by rw [← cutEq]; exact wallNotPin)
    (fun i => show collapse (stripConfig k) .empty id (cutRawAt x side) 4 [] 3 (col k start (stripInner k i)) = .N ∨
      collapse (stripConfig k) .empty id (cutRawAt x side) 4 [] 3 (col k start (stripInner k i)) = .C from by
      rw [← cutEq]; exact tops i) first
  have firstRead : cut spatial x side 3 m = raw ⟨3,m⟩ := read_cut_fixed x side 3 m fixedTop
  have firstRole : raw ⟨3,m⟩ = .N ∨ raw ⟨3,m⟩ = .C := firstRead ▸ tops first
  have near : ringAdjacent l m = true := strip_adjacent k start 0 (stripInner k first) rfl
  have notNormal : x 3 l ≠ .N := by
    intro n
    have nc : raw ⟨3,l⟩ = .N := (cutRawAt_noncrystal x side ⟨3,l⟩ kept (by change x 3 l ≠ .C; rw [n]; decide)).trans n
    have edge : connected raw ⟨3,l⟩ ⟨3,m⟩ = true := by
      rcases firstRole with h|h <;> simp [connected,near,nc,h]
    have keep := rawFixedAcross raw fixedTop ((occupied_iff _ _ _).mpr ⟨by change 3 < 4; decide,by rw [nc]; decide⟩) edge
    have obstruction := (read 3).symm.trans ((read_cut_fixed x side 3 l keep).trans nc)
    rcases half.leftTop with h|h <;> exact Role.noConfusion (h.symm.trans obstruction)
  have notCrystal : x 3 l ≠ .C := by
    intro c
    have loss (h : raw ⟨3,l⟩ = .C) : False := by
      have live : (⟨3,l⟩ : Site (stripConfig k).n) ∈ occupied raw 4 :=
        (occupied_iff _ _ _).mpr ⟨by change 3 < 4; decide,by rw [h]; decide⟩
      -- The edge through the top band fixes a crystal as well as an ordinary cell.
      have edge : connected raw ⟨3,l⟩ ⟨3,m⟩ = true := by
        rcases firstRole with e|e <;> simp [connected,near,h,e]
      have keep := rawFixedAcross raw fixedTop live edge
      have obstruction := (read 3).symm.trans ((read_cut_fixed x side 3 l keep).trans h)
      rcases half.leftTop with e|e <;> exact Role.noConfusion (e.symm.trans obstruction)
    rcases half.innerTop first with firstN | firstC
    · by_cases l2 : target 2 0 = .C
      · have edge : fused orig ⟨3,l⟩ ⟨2,l⟩ = true := by
          have a : orig ⟨3,l⟩ = .C := c
          have b : orig ⟨2,l⟩ = .C := back 2 l2
          simp [fused,connected,a,b]
        exact loss ((cutRawAt_fused_survives x side ⟨3,l⟩ ⟨2,l⟩ kept (by change 2 < 4; decide) edge
          (fun gone => Role.noConfusion ((crystalOut 2 l2).symm.trans gone))).trans c)
      have restrictions := left_low_crystal_of_failed_helper target half failed firstN l2
      have low : x 1 l = .C := back 1 restrictions.1
      rcases left_two_crystals_middle x good l low c with n | mC
      · exact restrictions.2 (normal n)
      · have edge : fused orig ⟨2,l⟩ ⟨1,l⟩ = true := by
          have a : orig ⟨2,l⟩ = .C := mC
          have b : orig ⟨1,l⟩ = .C := low
          simp [fused,connected,a,b]
        have mid : raw ⟨2,l⟩ = .C := (cutRawAt_fused_survives x side ⟨2,l⟩ ⟨1,l⟩ kept (by change 1 < 4; decide) edge
          (fun gone => Role.noConfusion ((crystalOut 1 restrictions.1).symm.trans gone))).trans mC
        exact l2 ((read 2).symm.trans ((midStays (by rw [mid]; decide)).trans mid))
    · have rc : raw ⟨3,m⟩ = .C := firstRead.symm.trans ((reads 3 _ (inner_bound first)).trans firstC)
      have before : orig ⟨3,m⟩ = .C := (cutRawAt_agrees x side ⟨3,m⟩ (by change raw ⟨3,m⟩ ≠ .empty; rw [rc]; decide)).symm.trans rc
      have edge : fused orig ⟨3,l⟩ ⟨3,m⟩ = true := by
        have here : orig ⟨3,l⟩ = .C := c
        simp [fused,connected,near,here,before]
      exact loss ((cutRawAt_fused_survives x side ⟨3,l⟩ ⟨3,m⟩ kept (by change 3 < 4; decide) edge (by change raw ⟨3,m⟩ ≠ .empty; rw [rc]; decide)).trans c)
  refine ⟨?_,normal,back 2⟩
  cases role : x 3 l with
  | empty => exact Or.inl rfl
  | P => exact Or.inr rfl
  | N => exact (notNormal role).elim
  | C => exact (notCrystal role).elim

private theorem cutRawAt_of_closed_region (x : Skeleton (stripConfig k)) (side : Side)
    (region : Site (stripConfig k).n → Prop) (p : Site (stripConfig k).n) (here : region p)
    (kept : ∀ a, region a → side.keeps a.q = true)
    (boundary : ∀ a b, region a → b.z < 4 → fused (Grid.raw .empty x) a b = true →
      region b ∨ cutRawAt x side b ≠ .empty) : cutRawAt x side p = Grid.raw .empty x p := by
  let before := Grid.raw Role.empty x
  let domain := (sites (stripConfig k).n 4).filter fun a => before a == .C
  let gone := (fusionGroups before 4).filter fun g => g.any fun a => cutMaskAt x side a == .empty
  change (if gone.any (·.contains p) then .empty else cutMaskAt x side p) = before p
  cases hits : gone.any (·.contains p)
  · simp only [Bool.false_eq_true,ite_false,cutMaskAt,kept p here,ite_true,before]
  · obtain ⟨g,hg,hp⟩ := List.any_eq_true.mp hits
    have complete := (List.mem_filter.mp hg).1
    have inGroup : p ∈ g := by simpa using hp
    obtain ⟨a,ha,maskBlank⟩ := List.any_eq_true.mp (List.mem_filter.mp hg).2
    obtain ⟨seed,_,shape⟩ := components_seed domain (fused before) complete
    have fromP : ConnectedIn domain (fused before) p seed := (reach_iff _ _ _ _).mp (by
      have mem := inGroup; rw [shape] at mem; exact mem)
    have fromA : ConnectedIn domain (fused before) a seed := (reach_iff _ _ _ _).mp (by
      have mem := ha; rw [shape] at mem; exact mem)
    have path := connectedIn_trans fromP (connectedIn_symm (fun u v h => fused_symmetric before u v ▸ h) fromA)
    have remains {u v : Site (stripConfig k).n} (path : ConnectedIn domain (fused before) u v)
        (mem : u ∈ g) (inside : region u) : region v := by
      induction path with
      | seed _ done => exact of_decide_eq_true done ▸ inside
      | @step a b _ edge tail ih =>
        have bFit : b.z < 4 := by
          obtain ⟨z,hz,row⟩ := List.mem_flatMap.mp (List.mem_filter.mp (reaches_domain tail)).1
          obtain ⟨q,_,eq⟩ := List.mem_map.mp row
          cases eq
          exact List.mem_range.mp hz
        have next := fusionGroups_closed_at_edge before 4 complete mem bFit (fused_symmetric before a b ▸ edge)
        rcases boundary a b inside bFit edge with follows | live
        · exact ih next follows
        · have hit : gone.any (·.contains b) = true := List.any_eq_true.mpr ⟨g,hg,by simpa using next⟩
          exact (live (show (if gone.any (·.contains b) then .empty else cutMaskAt x side b) = .empty from ite_eq_left hit)).elim
    have inRegion := remains path inGroup here
    have atCell : cutMaskAt x side a = before a := ite_eq_left (kept a inRegion)
    have crystal := fusionGroups_sites_crystal before 4 complete ha
    exact Role.noConfusion (crystal.symm.trans (atCell.symm.trans (beq_iff_eq.mp maskBlank)))

private theorem strip_first_neighbor (k start : Nat) (i : Fin k)
    (near : ringAdjacent (col k start (stripInner k i)) (col k start 0) = true) : i.val = 0 := by
  rw [rotate_adjacency (c := stripConfig k)] at near
  have width := i.isLt
  rcases Bool.or_eq_true_iff.mp near with f|b
  · have eq := beq_iff_eq.mp f
    change (i.val+1+1) % (2*(k+2)) = 0 at eq
    rw [Nat.mod_eq_of_lt (by omega)] at eq
    omega
  · have eq := beq_iff_eq.mp b
    change 1 % (2*(k+2)) = i.val+1 at eq
    rw [Nat.mod_eq_of_lt (by omega)] at eq
    omega

/-- The empty middle row of an interior column cannot be created by a final cut. -/
theorem failedStripWindow_cut_keeps_inner_middle (x : Skeleton (stripConfig k)) (side : Side) (start : Nat)
    (window : FailedStripWindow k (cut spatial x side) start) (i : Fin k) :
    x 2 (col k start (stripInner k i)) = .empty := by
  let l := col k start 0
  let r := col k start (stripRight k)
  let m (j : Fin k) := col k start (stripInner k j)
  let raw := cutRawAt x side
  let before := Grid.raw Role.empty x
  have fixedLow := strip_cut_raw_low_fixed x side start window
  have low := failedStripWindow_cut_keeps_low_band x side start window
  obtain ⟨target,half,failed,reads⟩ := window
  let first : Fin k := ⟨0,half.positive⟩
  have cutMiddle (j : Fin k) : cut spatial x side 2 (m j) = .empty :=
    (reads 2 _ (inner_bound j)).trans (Classical.byContradiction (fun live => failed (Or.inl (Or.inl ⟨j,live⟩))))
  have middleEmpty (j : Fin k) : raw ⟨2,m j⟩ = .empty := by
    by_cases blank : raw ⟨2,m j⟩ = .empty
    · exact blank
    have fit : (stripInner k j).val ≤ k := by have hj := j.isLt; change j.val+1 ≤ k; omega
    have fixed := stationary_cell_above raw 4 1 (m j) (fixedLow _ fit)
      ((occupied_iff _ _ _).mpr ⟨by change 2 < 4; decide,blank⟩)
    exact (blank ((read_cut_fixed x side 2 (m j) fixed).symm.trans (cutMiddle j))).elim
  have kept (j : Fin k) : side.keeps (m j) = true := by
    cases sideKeep : side.keeps (m j)
    · have role := (reads 1 (stripInner k j) (inner_bound j)).trans (half.innerLow j)
      exact Role.noConfusion (role.symm.trans (cut_spatial_confined x side 1 (m j) sideKeep))
    · rfl
  have leftKept : side.keeps l = true := by
    cases h : side.keeps l
    · exact (half.leftGround ((reads 0 0 (by simp)).symm.trans (cut_spatial_confined x side 0 l h))).elim
    · rfl
  have wallFull (z : Fin 4) : cut spatial x side z r ≠ .empty :=
    fun blank => half.rightFull z ((reads z _ (Nat.le_refl _)).symm.trans blank)
  have wallKept : side.keeps r = true := by
    cases h : side.keeps r
    · exact (wallFull 0 (cut_spatial_confined x side 0 r h)).elim
    · rfl
  have readWall : raw ⟨2,r⟩ = cut spatial x side 2 r :=
    (cutRawAt_of_kept_role x side 2 r wallKept (strip_cut_keeps_full_column x side r wallFull 2)).trans
      (strip_cut_keeps_full_column x side r wallFull 2).symm
  have beforeCrystal (z : Fin 4) (q : Col k) (c : cut spatial x side z q = .C) : before ⟨z.val,q⟩ = .C := by
    have rc := cutRawAt_has_crystal x side z q c
    exact (cutRawAt_agrees x side _ (fun blank => Role.noConfusion (rc.symm.trans blank))).symm.trans rc
  have vertical (z : Nat) (q : Col k) (crystal : before ⟨z+1,q⟩ = .C) (low : before ⟨z,q⟩ = .C) :
      fused before ⟨z+1,q⟩ ⟨z,q⟩ = true := by simp [fused,connected,crystal,low]
  have boundary (a b : Site (stripConfig k).n) (inRow : inBand k start 2 a) (fits : b.z < 4)
      (fuse : fused before a b = true) : inBand k start 2 b ∨ raw b ≠ .empty := by
    obtain ⟨j,rfl⟩ := inRow
    have bond := fused_connected before _ _ fuse
    have cA : before ⟨2,m j⟩ = .C := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp fuse).1).1
    have cB : before b = .C := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp fuse).1).2
    obtain ⟨z,q⟩ := b
    dsimp only [connected] at bond
    rcases Bool.or_eq_true_iff.mp bond with vert | hori
    · obtain ⟨matchCol,levels⟩ := Bool.and_eq_true_iff.mp vert
      have same : m j = q := beq_iff_eq.mp (Bool.and_eq_true_iff.mp matchCol).2
      subst q
      rcases Bool.or_eq_true_iff.mp levels with up | down
      · have same : z = 3 := (beq_iff_eq.mp up).symm
        subst z
        have topEq := failedStripWindow_cut_keeps_top_band x side start (show FailedStripWindow k (cut spatial x side) start from ⟨target,half,failed,reads⟩) j
        have xTop : x 3 (m j) = .C := cB
        have rc := cutRawAt_has_crystal x side 3 (m j) (topEq.trans xTop)
        exact Or.inr (fun blank => Role.noConfusion (rc.symm.trans blank))
      · have same : z = 1 := by have e : z+1 = 2 := beq_iff_eq.mp down; omega
        subst z
        have n : x 1 (m j) = .N := (low j).symm.trans ((reads 1 _ (inner_bound j)).trans (half.innerLow j))
        exact Role.noConfusion (n.symm.trans (show x 1 (m j) = .C from cB))
    · obtain ⟨sameRow,near⟩ := Bool.and_eq_true_iff.mp hori
      have same : 2 = z := beq_iff_eq.mp (Bool.and_eq_true_iff.mp sameRow).2
      subst z
      rcases strip_inner_neighbor k start j q near with endpoint | endpoint | ⟨other,e⟩
      · subst q
        have head : j = first := Fin.ext (strip_first_neighbor k start j near)
        have firstCol : stripInner k first = 1 := rfl
        rcases half.innerTop first with tN|tC
        · by_cases midC : target 2 0 = .C
          · have rc := cutRawAt_has_crystal x side 2 l ((reads 2 0 (by simp)).trans midC)
            exact Or.inr (fun blank => Role.noConfusion (rc.symm.trans blank))
          · have lowC := (left_low_crystal_of_failed_helper target half failed (firstCol ▸ tN) midC).1
            have cLeft := (reads 1 0 (by simp)).trans lowC
            have keepLow := cutRawAt_has_crystal x side 1 l cLeft
            have rc := (cutRawAt_fused_survives x side ⟨2,l⟩ ⟨1,l⟩ leftKept (by change 1 < 4; decide)
              (vertical 1 l cB (beforeCrystal 1 l cLeft)) (fun blank => Role.noConfusion (keepLow.symm.trans blank))).trans cB
            exact Or.inr (fun blank => Role.noConfusion (rc.symm.trans blank))
        · have old := (reads 3 _ (inner_bound j)).trans (head.symm ▸ tC)
          have keepTop := cutRawAt_has_crystal x side 3 (m j) old
          have d : fused before ⟨2,m j⟩ ⟨3,m j⟩ = true := by
            have high : before ⟨3,m j⟩ = .C := beforeCrystal 3 (m j) old
            simp [fused,connected,cA,high]
          have rc := (cutRawAt_fused_survives x side ⟨2,m j⟩ ⟨3,m j⟩ (kept j) (by change 3 < 4; decide) d
            (fun blank => Role.noConfusion (keepTop.symm.trans blank))).trans cA
          exact Role.noConfusion (rc.symm.trans (middleEmpty j))
      · subst q
        exact Or.inr (fun blank => wallFull 2 (readWall.symm.trans blank))
      · exact Or.inl ⟨other,congrArg (Site.mk 2) e⟩
  have same := cutRawAt_of_closed_region x side (inBand k start 2) ⟨2,m i⟩ ⟨i,rfl⟩
    (fun p ⟨j,e⟩ => by subst p; exact kept j) boundary
  exact same.symm.trans (middleEmpty i)

/-- An actual cut of an admissible grid cannot introduce a failed strip projection. -/
theorem failedStripWindow_cut_input (x : Skeleton (stripConfig k)) (good : A x) (side : Side) (start : Nat)
    (window : FailedStripWindow k (cut spatial x side) start) : FailedStripWindow k x start := by
  have top := failedStripWindow_cut_keeps_top_band x side start window
  have low := failedStripWindow_cut_keeps_low_band x side start window
  have left := failedStripWindow_cut_keeps_left_foot x side start window
  have floor := failedStripWindow_cut_keeps_inner_floor x side start window
  have middle := failedStripWindow_cut_keeps_inner_middle x side start window
  obtain ⟨target,half,failed,reads⟩ := window
  obtain ⟨leftTop,normal,crystal⟩ := strip_cut_left_tail x target side start good half failed reads
  apply failedStripWindow_of_left_tail x target start good half failed _ _ leftTop normal crystal
  · intro z q positive fit
    by_cases wall : q.val = k+1
    · have eq : q = stripRight k := Fin.ext wall
      subst q
      have full (row : Fin 4) : cut spatial x side row (col k start (stripRight k)) ≠ .empty :=
        fun h => half.rightFull row ((reads row _ (Nat.le_refl _)).symm.trans h)
      exact (strip_cut_keeps_full_column x side _ full z).symm.trans (reads z _ fit)
    let i : Fin k := ⟨q.val-1,by omega⟩
    have eq : q = stripInner k i := Fin.ext (by change q.val = q.val-1+1; omega)
    rw [eq]
    rcases (by decide : ∀ z : Fin 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) z with rfl|rfl|rfl|rfl
    · exact (floor i).trans (half.innerGround i).symm
    · exact (low i).symm.trans (reads 1 _ (inner_bound i))
    · have empty : target 2 (stripInner k i) = .empty :=
        Classical.byContradiction (fun live => failed (Or.inl (Or.inl ⟨i,live⟩)))
      exact (middle i).trans empty.symm
    · exact (top i).symm.trans (reads 3 _ (inner_bound i))
  · intro z lowRow
    exact (left z lowRow).symm.trans (reads z 0 (by simp))

/-- No manufactured grid has a failed strip window in any orientation. -/
theorem spatialMake_avoids_failedStripWindow (k : Nat) (x : Skeleton (stripConfig k)) (made : SpatialMake x) :
    ∀ start, ¬ FailedStripWindow k x start :=
  spatialMake_avoids_failedStripWindow_of_reverse k failedStripWindow_cut_input
    (fun a b left _ start window => failedStripWindow_stack_input a b left start window) x made

/-- The four branches characterize all standard strips of positive interior width. -/
theorem strip_four_make_iff (k : Nat) (x : Skeleton (stripConfig k)) (h : StripHalf k x) :
    SpatialMake x ↔ StripBranches k x ∨ StripTopHelper k x :=
  strip_four_make_iff_of_window_exclusion k (spatialMake_avoids_failedStripWindow k) x h

/-- The strip criterion also applies to the original labelled target. -/
theorem strip_four_make_iff_labeled (k : Nat) (x : Shape (stripConfig k)) (h : StripHalf k (erase x)) :
    Make x ↔ StripBranches k (erase x) ∨ StripTopHelper k (erase x) :=
  strip_four_make_iff_labeled_of_window_exclusion k (spatialMake_avoids_failedStripWindow k) x h

end TMAM
