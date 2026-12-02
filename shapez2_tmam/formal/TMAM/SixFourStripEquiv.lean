import TMAM.SixFourStripAssemble

namespace TMAM

private abbrev StripCol (k : Nat) := Fin (stripConfig k).n

private abbrev atTurn (k start : Nat) (q : StripCol k) : StripCol k :=
  turnCol (c := stripConfig k) q start

/-- A consecutive strip projection in which all four construction branches fail.
The remaining columns of the original grid are unrestricted. The left tail of the
projected strip may contain legal pins, as permitted by `StripHalf`. -/
def FailedStripWindow (k : Nat) (x : Skeleton (stripConfig k)) (start : Nat) : Prop :=
  ∃ target : Skeleton (stripConfig k), StripHalf k target ∧
    ¬ (StripBranches k target ∨ StripTopHelper k target) ∧
    ∀ z (q : StripCol k), q.val ≤ k + 1 → x z (atTurn k start q) = target z q

private theorem inner_fits (i : Fin k) : (stripInner k i).val ≤ k + 1 := by
  have h := i.isLt
  change i.val + 1 ≤ k + 1
  omega

private theorem gap_of_failed (target : Skeleton (stripConfig k))
    (failed : ¬ (StripBranches k target ∨ StripTopHelper k target)) (i : Fin k) :
    target 2 (stripInner k i) = .empty := by
  exact Classical.byContradiction (fun live => failed (Or.inl (Or.inl ⟨i,live⟩)))

private theorem wall_or_left_crystal (target : Skeleton (stripConfig k)) (half : StripHalf k target)
    (failed : ¬ (StripBranches k target ∨ StripTopHelper k target)) :
    target 1 0 = .C ∨ target 2 0 = .C ∨ target 2 (stripRight k) ≠ .P := by
  by_cases low : target 1 0 = .C
  · exact Or.inl low
  by_cases mid : target 2 0 = .C
  · exact Or.inr (Or.inl mid)
  exact Or.inr (Or.inr (fun pin =>
    failed (Or.inl (Or.inr (Or.inr ⟨half.leftLow.resolve_right low,mid,pin⟩)))))

private abbrev settled (k : Nat) (raw : Raw (stripConfig k).n Role) : Skeleton (stripConfig k) :=
  collapse (stripConfig k) .empty id raw 4 []

private abbrev fixed (k : Nat) (raw : Raw (stripConfig k).n Role) : Group (stripConfig k).n :=
  (stationaryGroups (adhesionGroups raw 4)).flatten

private theorem originAt (raw : Raw (stripConfig k).n Role) (z : Fin 4) (q : StripCol k)
    (live : settled k raw z q ≠ .empty) :
    ∃ s : Site (stripConfig k).n, (⟨z.val,q⟩,s) ∈ settlement raw 4 [] :=
  collapse_has_origin (stripConfig k) raw 4
    ((occupied_iff _ _ _).mpr ⟨z.isLt, by simpa [Grid.raw, z.isLt] using live⟩)

private theorem readOrigin (raw : Raw (stripConfig k).n Role) (z : Fin 4) (q : StripCol k)
    {s : Site (stripConfig k).n} (pair : (⟨z.val,q⟩,s) ∈ settlement raw 4 []) :
    settled k raw z q = raw s := by
  simpa [Grid.raw, z.isLt] using (collapse_read_origin (stripConfig k) raw 4 pair z.isLt).2

private theorem selfOrigin (raw : Raw (stripConfig k).n Role) (z : Fin 4) (q : StripCol k)
    (s : Site (stripConfig k).n) (pair : (⟨z.val,q⟩,s) ∈ settlement raw 4 []) (row : s.z = z.val) :
    (⟨z.val,q⟩,⟨z.val,q⟩) ∈ settlement raw 4 [] := by
  have col : q = s.q := settlement_column raw 4 [] pair
  have eq : s = ⟨z.val,q⟩ := by cases s; simp_all
  rwa [eq] at pair

private theorem fullColumn_origins (raw : Raw (stripConfig k).n Role) (q : StripCol k)
    (full : ∀ z, settled k raw z q ≠ .empty) :
    ∀ z : Fin 4, (⟨z.val,q⟩,⟨z.val,q⟩) ∈ settlement raw 4 [] := by
  obtain ⟨s0,p0⟩ := originAt raw 0 q (full 0)
  obtain ⟨s1,p1⟩ := originAt raw 1 q (full 1)
  obtain ⟨s2,p2⟩ := originAt raw 2 q (full 2)
  obtain ⟨s3,p3⟩ := originAt raw 3 q (full 3)
  have order01 : s0.z < s1.z := settlement_reflects_column_order raw 4 [] p0 p1 rfl (by change 0 < 1; decide)
  have order12 : s1.z < s2.z := settlement_reflects_column_order raw 4 [] p1 p2 rfl (by change 1 < 2; decide)
  have order23 : s2.z < s3.z := settlement_reflects_column_order raw 4 [] p2 p3 rfl (by change 2 < 3; decide)
  have cap : s3.z < 4 := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source raw 4 p3)).1
  intro z
  rcases (by decide : ∀ z : Fin 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) z with rfl | rfl | rfl | rfl
  · exact selfOrigin raw 0 q s0 p0 (by change s0.z = 0; omega)
  · exact selfOrigin raw 1 q s1 p1 (by change s1.z = 1; omega)
  · exact selfOrigin raw 2 q s2 p2 (by change s2.z = 2; omega)
  · exact selfOrigin raw 3 q s3 p3 (by change s3.z = 3; omega)

private theorem fullColumn_fixed_two (raw : Raw (stripConfig k).n Role) (q : StripCol k)
    (full : ∀ z, settled k raw z q ≠ .empty) : (⟨2,q⟩ : Site (stripConfig k).n) ∈ fixed k raw := by
  have live (z : Fin 4) : (⟨z.val,q⟩ : Site (stripConfig k).n) ∈ occupied raw 4 :=
    settlement_preserves_occupied_source raw 4 (fullColumn_origins raw q full z)
  obtain ⟨g, hg, hp⟩ := adhesionGroups_cover raw 4 (live 0)
  have ground : touchesGround g = true := List.any_eq_true.mpr ⟨_,hp,rfl⟩
  have root : (⟨0,q⟩ : Site (stripConfig k).n) ∈ fixed k raw :=
    List.mem_flatten.mpr ⟨g,stationaryGroups_ground _ hg ground,hp⟩
  exact stationary_cell_above raw 4 1 q (stationary_cell_above raw 4 0 q root (live 1)) (live 2)

private theorem horizontal_fixed (raw : Raw (stripConfig k).n Role) {a b : Site (stripConfig k).n}
    (stay : b ∈ fixed k raw) (live : a ∈ occupied raw 4) (edge : connected raw a b = true) :
    a ∈ fixed k raw := by
  obtain ⟨g,hg,hb⟩ := List.mem_flatten.mp stay
  have group := stationaryGroups_subset _ hg
  have path : ConnectedIn (occupied raw 4) (connected raw) a b :=
    .step live edge (.seed (adhesionGroups_occupied raw 4 group hb) (by simp))
  exact List.mem_flatten.mpr ⟨g,hg,adhesionGroups_closed raw 4 group hb path⟩

private theorem fixed_pair (raw : Raw (stripConfig k).n Role) {p : Site (stripConfig k).n}
    (stay : p ∈ fixed k raw) : (p,p) ∈ settlement raw 4 [] := by
  obtain ⟨g,hg,hp⟩ := List.mem_flatten.mp stay
  exact settlement_keeps_fixed raw 4 [] hg hp

/-- With a full non-pin wall, an ordinary low cell immediately left of it cannot
have come from row two. Its top cell also excludes a source in row three. -/
theorem strip_wall_forces_low_origin (raw : Raw (stripConfig k).n Role) (q wall : StripCol k)
    (adjacent : ringAdjacent q wall = true) (full : ∀ z, settled k raw z wall ≠ .empty)
    (notPin : settled k raw 2 wall ≠ .P) (low : settled k raw 1 q = .N)
    (top : settled k raw 3 q ≠ .empty) : raw ⟨1,q⟩ = .N := by
  obtain ⟨s,pair⟩ := originAt raw 1 q (by rw [low]; decide)
  obtain ⟨t,above⟩ := originAt raw 3 q top
  have order : s.z < t.z := settlement_reflects_column_order raw 4 [] pair above rfl (by change 1 < 3; decide)
  have cap : t.z < 4 := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source raw 4 above)).1
  have lower : 1 ≤ s.z := settlement_nonascending raw 4 [] pair
  have sRole : raw s = .N := (readOrigin raw 1 q pair).symm.trans low
  by_cases one : s.z = 1
  · exact (readOrigin raw 1 q (selfOrigin raw 1 q s pair one)).symm.trans low
  have sz : s.z = 2 := by omega
  have sq : q = s.q := settlement_column raw 4 [] pair
  have addr : s = ⟨2,q⟩ := by cases s; simp_all
  subst s
  have wallRole : settled k raw 2 wall = raw ⟨2,wall⟩ :=
    readOrigin raw 2 wall (fullColumn_origins raw wall full 2)
  have wallLive : raw ⟨2,wall⟩ ≠ .empty := wallRole ▸ full 2
  have wallNonPin : raw ⟨2,wall⟩ ≠ .P := wallRole ▸ notPin
  have edge : connected raw ⟨2,q⟩ ⟨2,wall⟩ = true := by
    simp [connected, sRole, adjacent, wallLive, wallNonPin]
  have fixedPair := fixed_pair raw (horizontal_fixed raw (fullColumn_fixed_two raw wall full)
    (settlement_preserves_occupied_source raw 4 pair) edge)
  have eq := settlement_unique_destination raw 4 [] pair fixedPair
  exact (by simpa using congrArg Site.z eq : False).elim

private theorem top_self_origin (raw : Raw (stripConfig k).n Role) (q : StripCol k)
    (live : settled k raw 3 q ≠ .empty) : (⟨3,q⟩,⟨3,q⟩) ∈ settlement raw 4 [] := by
  obtain ⟨s,origin⟩ := originAt raw 3 q live
  have lower : 3 ≤ s.z := settlement_nonascending raw 4 [] origin
  have upper := ((occupied_iff _ _ _).mp (settlement_preserves_occupied_source raw 4 origin)).1
  exact selfOrigin raw 3 q s origin (by change s.z = 3; omega)

/-- The whole upper band stands in the raw input of a four-layer settlement.
The full right wall supports the band, and no upper cell can come from a higher row. -/
theorem strip_top_band_fixed (k start : Nat) (raw : Raw (stripConfig k).n Role)
    (full : ∀ z, settled k raw z (atTurn k start (stripRight k)) ≠ .empty)
    (wallTop : settled k raw 3 (atTurn k start (stripRight k)) ≠ .P)
    (band : ∀ i, settled k raw 3 (atTurn k start (stripInner k i)) = .N ∨
      settled k raw 3 (atTurn k start (stripInner k i)) = .C) :
    ∀ i, (⟨3,atTurn k start (stripInner k i)⟩ : Site (stripConfig k).n) ∈ fixed k raw := by
  let col (j : Nat) (fits : j ≤ k) : StripCol k := atTurn k start ⟨j+1,by
    change j+1 < 2*(k+2); omega⟩
  have eqWall : col k (Nat.le_refl _) = atTurn k start (stripRight k) := rfl
  have top (j : Nat) (fits : j ≤ k) : settled k raw 3 (col j fits) ≠ .empty ∧
      settled k raw 3 (col j fits) ≠ .P := by
    by_cases isWall : j = k
    · subst j; exact ⟨full 3,wallTop⟩
    have roles := band ⟨j,by omega⟩
    change settled k raw 3 (col j fits) = .N ∨ settled k raw 3 (col j fits) = .C at roles
    rcases roles with role | role <;> rw [role] <;> decide
  have live (j : Nat) (fits : j ≤ k) : (⟨3,col j fits⟩ : Site (stripConfig k).n) ∈ occupied raw 4 :=
    settlement_preserves_occupied_source raw 4 (top_self_origin raw _ (top j fits).1)
  have nonPin (j : Nat) (fits : j ≤ k) : raw ⟨3,col j fits⟩ ≠ .P :=
    (readOrigin raw 3 _ (top_self_origin raw _ (top j fits).1)) ▸ (top j fits).2
  have chain (d : Nat) : ∀ j (fits : j ≤ k), k-j = d →
      (⟨3,col j fits⟩ : Site (stripConfig k).n) ∈ fixed k raw := by
    induction d with
    | zero =>
      intro j fits dist
      have eq : j = k := by omega
      subst j
      rw [eqWall]
      exact stationary_cell_above raw 4 2 _ (fullColumn_fixed_two raw _ full)
        (settlement_preserves_occupied_source raw 4 (top_self_origin raw _ (full 3)))
    | succ d ih =>
      intro j fits dist
      have near : ringAdjacent (col j fits) (col (j+1) (by omega)) = true := by
        unfold col
        rw [rotate_adjacency (c := stripConfig k)]
        apply Bool.or_eq_true_iff.mpr
        left
        exact beq_iff_eq.mpr (by
          change (j+1+1) % (2*(k+2)) = j+1+1
          exact Nat.mod_eq_of_lt (by omega))
      have edge : connected raw ⟨3,col j fits⟩ ⟨3,col (j+1) (by omega)⟩ = true := by
        simp [connected, near, ((occupied_iff _ _ _).mp (live j fits)).2,
          ((occupied_iff _ _ _).mp (live (j+1) (by omega))).2, nonPin]
      exact horizontal_fixed raw (ih (j+1) (by omega) (by omega)) (live j fits) edge
  intro i
  exact chain (k-i.val) i.val (Nat.le_of_lt i.isLt) rfl

private theorem inner_neighbor (k start : Nat) (i : Fin k) (q : StripCol k)
    (near : ringAdjacent (atTurn k start (stripInner k i)) q = true) :
    q = atTurn k start 0 ∨ q = atTurn k start (stripRight k) ∨
      ∃ j : Fin k, q = atTurn k start (stripInner k j) := by
  let t := unturnCol (c := stripConfig k) q start
  have reindex : atTurn k start t = q := turn_unturn (c := stripConfig k) q start
  rw [← reindex, rotate_adjacency (c := stripConfig k)] at near
  have width := t.isLt
  change t.val < 2 * (k + 2) at width
  have bound := i.isLt
  have arc : t.val ≤ k + 1 := by
    rcases Bool.or_eq_true_iff.mp near with forward | backward
    · have h := beq_iff_eq.mp forward
      change (i.val + 1 + 1) % (2 * (k + 2)) = t.val at h
      rw [Nat.mod_eq_of_lt (by omega)] at h
      omega
    · have h := beq_iff_eq.mp backward
      change (t.val + 1) % (2 * (k + 2)) = i.val + 1 at h
      by_cases nowrap : t.val + 1 < 2 * (k + 2)
      · rw [Nat.mod_eq_of_lt nowrap] at h; omega
      · have wrap : t.val + 1 = 2 * (k + 2) := by omega
        rw [wrap, Nat.mod_self] at h
        omega
  by_cases left : t.val = 0
  · exact Or.inl (reindex.symm.trans (congrArg (atTurn k start) (Fin.ext left)))
  by_cases right : t.val = k + 1
  · exact Or.inr (Or.inl (reindex.symm.trans (congrArg (atTurn k start) (Fin.ext right))))
  let j : Fin k := ⟨t.val - 1, by omega⟩
  have eq : t = stripInner k j := Fin.ext (by change t.val = t.val - 1 + 1; omega)
  exact Or.inr (Or.inr ⟨j,reindex.symm.trans (congrArg (atTurn k start) eq)⟩)

private theorem low_band_fixed_of_left_fixed (k start : Nat) (raw : Raw (stripConfig k).n Role)
    (left : (⟨1,atTurn k start 0⟩ : Site (stripConfig k).n) ∈ fixed k raw)
    (ground : ∀ i, settled k raw 0 (atTurn k start (stripInner k i)) = .empty)
    (low : ∀ i, settled k raw 1 (atTurn k start (stripInner k i)) = .N)
    (wall : settled k raw 1 (atTurn k start (stripRight k)) = .P) (i : Fin k) :
    (⟨1,atTurn k start (stripInner k i)⟩ : Site (stripConfig k).n) ∈ fixed k raw := by
  let y : Skeleton (stripConfig k) := settled k raw
  have fit : 1 < (stripConfig k).H := by change 1 < 4; decide
  let l : Site (stripConfig k).n := ⟨1,atTurn k start 0⟩
  let p : Site (stripConfig k).n := ⟨1,atTurn k start (stripInner k i)⟩
  let view : Raw (stripConfig k).n Role := fun a => if a = l then .empty else Grid.raw .empty y a
  let band (a : Site (stripConfig k).n) := ∃ j : Fin k, a = ⟨1,atTurn k start (stripInner k j)⟩
  have live : p ∈ occupied (Grid.raw .empty y) 4 := by
    apply (occupied_iff _ _ _).mpr
    refine ⟨by change 1 < 4; decide, ?_⟩
    have role : y ⟨1,fit⟩ (atTurn k start (stripInner k i)) = .N := low i
    simpa only [p, Grid.raw, fit, dite_true, role] using (show Role.N ≠ .empty by decide)
  have closed {a b : Site (stripConfig k).n} (ha : band a) (edge : connected view a b = true) : band b := by
    obtain ⟨j,rfl⟩ := ha
    obtain ⟨z,q⟩ := b
    let col := atTurn k start (stripInner k j)
    have atCol : (⟨1,col⟩ : Site (stripConfig k).n) ≠ l := by
      intro eq
      have c := turnCol_injective (c := stripConfig k) start (congrArg Site.q eq)
      have h : j.val + 1 = 0 := congrArg Fin.val c
      omega
    have role : view ⟨1,col⟩ = .N := by
      have reads : y ⟨1,fit⟩ col = .N := low j
      simp only [view, ite_eq_right atCol, Grid.raw, fit, dite_true, reads]
    have reads : view ⟨z,q⟩ ≠ .empty ∧ view ⟨z,q⟩ ≠ .P ∧ 1 = z ∧ ringAdjacent col q = true := by
      change connected view ⟨1,col⟩ ⟨z,q⟩ = true at edge
      simpa [connected, role, Bool.and_eq_true, and_assoc] using edge
    obtain ⟨present,nonPin,rfl,near⟩ := reads
    rcases inner_neighbor k start j q near with e | e | ⟨w,e⟩
    · subst q
      exact (present (by simp only [view, l, ite_true])).elim
    · subst q
      by_cases here : (⟨1,atTurn k start (stripRight k)⟩ : Site (stripConfig k).n) = l
      · exact (present (by simp only [view, ite_eq_left here])).elim
      · have role : y ⟨1,fit⟩ (atTurn k start (stripRight k)) = .P := wall
        exact (nonPin (by simp only [view, ite_eq_right here, Grid.raw, fit, dite_true, role])).elim
    · exact ⟨w,congrArg (Site.mk 1) e⟩
  have stays {a b : Site (stripConfig k).n}
      (path : ConnectedIn (occupied view 4) (connected view) a b) (ha : band a) : band b := by
    induction path with
    | seed _ done => exact (of_decide_eq_true done) ▸ ha
    | step _ bond rest ih => exact ih (closed ha bond)
  apply Classical.byContradiction
  intro moving
  have reads (a b : Site (stripConfig k).n) (pair : (a,b) ∈ settlement raw 4 [])
      (_ : a.z = p.z) (unfixed : b ∉ fixed k raw) : view a = Grid.raw .empty y a := by
    by_cases here : a = l
    · subst a
      exact (unfixed (settlement_unique_origin raw 4 [] pair (fixed_pair raw left) ▸ left)).elim
    · exact ite_eq_right here
  obtain ⟨u,v,path,vLive,below,_⟩ := collapse_at_row_moved_support (stripConfig k) raw 4 view live
    (by change 0 < 1; decide) moving reads
  obtain ⟨j,rfl⟩ := stays path ⟨i,rfl⟩
  have step : atTurn k start (stripInner k j) = v.q ∧ 1 = v.z + 1 := by simpa [lowerStep] using below
  have addr : v = ⟨0,atTurn k start (stripInner k j)⟩ := by
    cases v with
    | mk z q =>
      have h : z = 0 := by have h := step.2; change 1 = z + 1 at h; omega
      have col := step.1
      change _ = q at col
      subst z
      subst q
      rfl
  subst v
  have fitZero : 0 < (stripConfig k).H := by change 0 < 4; decide
  have blank : y ⟨0,fitZero⟩ (atTurn k start (stripInner k j)) = .empty := ground j
  apply ((occupied_iff _ _ _).mp vLive).2
  simp only [Grid.raw, fitZero, dite_true]
  exact blank

private theorem lower_origin_below_fixed (raw : Raw (stripConfig k).n Role) (z : Fin 4) (q : StripCol k)
    (above : (⟨z.val+1,q⟩ : Site (stripConfig k).n) ∈ fixed k raw)
    (live : settled k raw z q ≠ .empty) : (⟨z.val,q⟩,⟨z.val,q⟩) ∈ settlement raw 4 [] := by
  obtain ⟨s,pair⟩ := originAt raw z q live
  have lower := settlement_nonascending raw 4 [] pair
  have upper := settlement_reflects_column_order raw 4 [] pair (fixed_pair raw above) rfl (by simp)
  exact selfOrigin raw z q s pair (by change z.val ≤ s.z at lower; change s.z < z.val+1 at upper; omega)

/-- A left crystal in row one or two excludes falls throughout the low band. -/
theorem strip_low_band_fixed_of_left_crystal (k start : Nat) (raw : Raw (stripConfig k).n Role)
    (leftCrystal : settled k raw 1 (atTurn k start 0) = .C ∨ settled k raw 2 (atTurn k start 0) = .C)
    (leftFloor : settled k raw 0 (atTurn k start 0) ≠ .empty)
    (leftLow : settled k raw 1 (atTurn k start 0) ≠ .empty)
    (ground : ∀ i, settled k raw 0 (atTurn k start (stripInner k i)) = .empty)
    (low : ∀ i, settled k raw 1 (atTurn k start (stripInner k i)) = .N)
    (wall : settled k raw 1 (atTurn k start (stripRight k)) = .P) (i : Fin k) :
    (⟨1,atTurn k start (stripInner k i)⟩ : Site (stripConfig k).n) ∈ fixed k raw := by
  rcases leftCrystal with crystal | crystal
  · exact strip_low_fixed_of_left_crystal k start raw 4 crystal ground low wall i
  let q := atTurn k start 0
  obtain ⟨s,pair⟩ := originAt raw 2 q (by rw [crystal]; decide)
  have role : raw s = .C := (readOrigin raw 2 q pair).symm.trans crystal
  have same := settlement_crystal_fixed raw 4 [] pair role
  subst s
  have upper : (⟨2,q⟩ : Site (stripConfig k).n) ∈ fixed k raw :=
    List.mem_flatten.mpr (settlement_crystal_group_fixed raw 4 pair role)
  have one := lower_origin_below_fixed raw 1 q upper leftLow
  obtain ⟨s,pair⟩ := originAt raw 0 q leftFloor
  have before : s.z < 1 := settlement_reflects_column_order raw 4 [] pair one rfl (by change 0 < 1; decide)
  have zero := selfOrigin raw 0 q s pair (by change s.z = 0; omega)
  obtain ⟨g,hg,hp⟩ := adhesionGroups_cover raw 4 (settlement_preserves_occupied_source raw 4 zero)
  have root : (⟨0,q⟩ : Site (stripConfig k).n) ∈ fixed k raw :=
    List.mem_flatten.mpr ⟨g,stationaryGroups_ground _ hg (List.any_eq_true.mpr ⟨_,hp,rfl⟩),hp⟩
  exact low_band_fixed_of_left_fixed k start raw
    (stationary_cell_above raw 4 0 q root (settlement_preserves_occupied_source raw 4 one)) ground low wall i

/-- A failed strip window cannot occur immediately after a pin. -/
theorem failedStripWindow_no_pin (x : Skeleton (stripConfig k)) (good : A x) (start : Nat) :
    ¬ FailedStripWindow k (pin spatial x) start := by
  rintro ⟨target,half,failed,window⟩
  rcases wall_or_left_crystal target half failed with left | left | wall
  · exact strip_pin_excludes_left_crystal k start x target good half (Or.inl left) window
  · exact strip_pin_excludes_left_crystal k start x target good half (Or.inr left) window
  · let i : Fin k := ⟨k - 1,by have := half.positive; omega⟩
    let q := atTurn k start (stripInner k i)
    let r := atTurn k start (stripRight k)
    have edge : ringAdjacent q r = true := by
      change ringAdjacent (atTurn k start (stripInner k i)) (atTurn k start (stripRight k)) = true
      rw [rotate_adjacency (c := stripConfig k)]
      apply Bool.or_eq_true_iff.mpr
      left
      apply beq_iff_eq.mpr
      change (k - 1 + 1 + 1) % (2 * (k + 2)) = k + 1
      have := half.positive
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have low : pin spatial x 1 q = .N := (window 1 _ (inner_fits i)).trans (half.innerLow i)
    have top : pin spatial x 3 q ≠ .empty := by
      rw [show pin spatial x 3 q = target 3 (stripInner k i) from window 3 _ (inner_fits i)]
      rcases half.innerTop i with h | h <;> rw [h] <;> decide
    have full (z : Fin 4) : pin spatial x z r ≠ .empty :=
      fun e => half.rightFull z ((window z _ (Nat.le_refl _)).symm.trans e)
    have notPin : pin spatial x 2 r ≠ .P := fun e => wall ((window 2 _ (Nat.le_refl _)).symm.trans e)
    have rawRole := strip_wall_forces_low_origin (pinInput spatial x) q r edge full notPin low top
    have blank : x 0 q = .empty := Classical.byContradiction fun live => by
      have pin := (pin_ground_pin_iff_of_A x good q).mpr live
      exact Role.noConfusion ((half.innerGround i).symm.trans ((window 0 _ (inner_fits i)).symm.trans pin))
    have rawBlank : pinInput spatial x ⟨1,q⟩ = .empty := by simp [pinInput,Grid.raw,blank,spatial]
    exact Role.noConfusion (rawBlank.symm.trans rawRole)

/-- A failure window in an exchange already occurs in one of its two cut outputs. -/
theorem failedStripWindow_swap_origin (x y : Skeleton (stripConfig k)) (side : Side) (start : Nat)
    (window : FailedStripWindow k (swap spatial x y side) start) :
    (∃ outlet, FailedStripWindow k (cut spatial x outlet) start) ∨
      (∃ outlet, FailedStripWindow k (cut spatial y outlet) start) := by
  obtain ⟨target,half,failed,reads⟩ := window
  exact (strip_gap_swap_projection k start x y target half (gap_of_failed target failed) side reads).imp
    (fun ⟨outlet,values⟩ => ⟨outlet,target,half,failed,values⟩)
    (fun ⟨outlet,values⟩ => ⟨outlet,target,half,failed,values⟩)

private theorem cut_read_self (x : Skeleton (stripConfig k)) (side : Side) (z : Fin 4) (q : StripCol k)
    (live : cut spatial x side z q ≠ .empty)
    (own : ∀ raw, cut spatial x side = settled k raw → (⟨z.val,q⟩,⟨z.val,q⟩) ∈ settlement raw 4 []) :
    cut spatial x side z q = x z q := by
  let original := Grid.raw Role.empty x
  let masked : Raw (stripConfig k).n Role := fun p => if side.keeps p.q then original p else .empty
  let prepared := removeBroken masked (fusionGroups original 4)
  have eq : cut spatial x side = settled k prepared :=
    collapse_spatial_prepared (stripConfig k) masked 4 (fusionGroups original 4)
  have retained : side.keeps q = true := by
    cases keep : side.keeps q
    · exact (live (cut_spatial_confined x side z q keep)).elim
    · rfl
  have role : cut spatial x side z q = prepared ⟨z.val,q⟩ := eq ▸ readOrigin prepared z q (own prepared eq)
  have present : prepared ⟨z.val,q⟩ ≠ .empty := role ▸ live
  rw [role]
  unfold prepared removeBroken at present ⊢
  split
  · rename_i deleted
    exact (present (ite_eq_left deleted)).elim
  · simp [masked, original, retained, Grid.raw, z.isLt]

/-- A saturated cut column at any strip width survives both fusion deletion and settlement. -/
theorem strip_cut_keeps_full_column (x : Skeleton (stripConfig k)) (side : Side) (q : StripCol k)
    (full : ∀ z : Fin 4, cut spatial x side z q ≠ .empty) :
    ∀ z : Fin 4, cut spatial x side z q = x z q := by
  intro z
  exact cut_read_self x side z q (full z)
    (fun raw eq => fullColumn_origins raw q (by simpa only [← eq] using full) z)

/-- Every retained top-band role in a failed strip was already present before the cut. -/
theorem failedStripWindow_cut_keeps_top_band (x : Skeleton (stripConfig k)) (side : Side) (start : Nat)
    (failed : FailedStripWindow k (cut spatial x side) start) :
    ∀ i : Fin k, cut spatial x side 3 (atTurn k start (stripInner k i)) =
      x 3 (atTurn k start (stripInner k i)) := by
  obtain ⟨target,half,_,values⟩ := failed
  intro i
  let q := atTurn k start (stripInner k i)
  have live : cut spatial x side 3 q ≠ .empty := by
    rw [show cut spatial x side 3 q = target 3 (stripInner k i) from values 3 _ (inner_fits i)]
    rcases half.innerTop i with h | h <;> rw [h] <;> decide
  exact cut_read_self x side 3 q live (fun raw eq => top_self_origin raw q (eq ▸ live))

/-- When a failed strip has a left crystal below the top band, a cut also preserves
all its low ordinary cells. -/
theorem failedStripWindow_cut_keeps_low_band_of_left_crystal (x target : Skeleton (stripConfig k))
    (side : Side) (start : Nat) (half : StripHalf k target)
    (crystal : target 1 0 = .C ∨ target 2 0 = .C)
    (values : ∀ z (q : StripCol k), q.val ≤ k+1 → cut spatial x side z (atTurn k start q) = target z q) :
    ∀ i : Fin k, cut spatial x side 1 (atTurn k start (stripInner k i)) =
      x 1 (atTurn k start (stripInner k i)) := by
  intro i
  let q := atTurn k start (stripInner k i)
  have role : cut spatial x side 1 q = .N := (values 1 _ (inner_fits i)).trans (half.innerLow i)
  apply cut_read_self x side 1 q (by rw [role]; decide)
  intro raw eq
  have reads (z : Fin 4) (col : StripCol k) (inside : col.val ≤ k+1) :
      settled k raw z (atTurn k start col) = target z col := eq ▸ values z col inside
  have fixedLow := strip_low_band_fixed_of_left_crystal k start raw
    (crystal.imp ((reads 1 0 (by simp)).trans) ((reads 2 0 (by simp)).trans))
    (fun h => half.leftGround ((reads 0 0 (by simp)).symm.trans h))
    (by rw [reads 1 0 (by simp)]; rcases half.leftLow with e | e <;> rw [e] <;> decide)
    (fun j => (reads 0 _ (inner_fits j)).trans (half.innerGround j))
    (fun j => (reads 1 _ (inner_fits j)).trans (half.innerLow j))
    ((reads 1 _ (Nat.le_refl _)).trans half.rightLow) i
  exact fixed_pair raw fixedLow

private theorem unturn_as_turn (k turns : Nat) (q : StripCol k) :
    unturnCol (c := stripConfig k) q turns = atTurn k ((stripConfig k).n - turns % (stripConfig k).n) q := by
  apply Fin.ext
  have h := Nat.mod_lt turns (stripConfig k).widthPositive
  let n := (stripConfig k).n
  let t := turns % n
  change (q.val + n - t) % n = (q.val + (n-t) % n) % n
  rw [Nat.add_sub_assoc (Nat.le_of_lt h), Nat.add_mod q.val (n-t), Nat.add_mod q.val ((n-t)%n), Nat.mod_mod]

private theorem failedStripWindow_rotate_input (x : Skeleton (stripConfig k)) (start turns : Nat)
    (failed : FailedStripWindow k (rotate x turns) start) :
    FailedStripWindow k x (start + ((stripConfig k).n - turns % (stripConfig k).n)) := by
  obtain ⟨target,half,obstruction,values⟩ := failed
  refine ⟨target,half,obstruction,?_⟩
  intro z q inside
  have reads := values z q inside
  change x z (unturnCol (c := stripConfig k) (atTurn k start q) turns) = _ at reads
  rw [unturn_as_turn] at reads
  simpa only [atTurn, ← turnCol_add] using reads

private theorem failedStripWindow_no_crystallize (x : Skeleton (stripConfig k)) (color : Color) (start : Nat) :
    ¬ FailedStripWindow k (crystallize spatial color x) start := by
  rintro ⟨target,half,_,window⟩
  let i : Fin k := ⟨0,half.positive⟩
  let q := atTurn k start (stripInner k i)
  have bottom : crystallize spatial color x 0 q = .empty :=
    (window 0 _ (inner_fits i)).trans (half.innerGround i)
  have above : crystallize spatial color x 1 q = .N :=
    (window 1 _ (inner_fits i)).trans (half.innerLow i)
  have unchanged (z : Fin 4) (nonCrystal : crystallize spatial color x z q ≠ .C) :
      x z q = crystallize spatial color x z q := by
    dsimp only [crystallize] at nonCrystal ⊢
    split
    · rename_i fills
      rw [ite_eq_left fills] at nonCrystal
      exact (nonCrystal rfl).elim
    · rfl
  have input0 := (unchanged 0 (by rw [bottom]; decide)).trans bottom
  have input1 := (unchanged 1 (by rw [above]; decide)).trans above
  have live : (⟨1,q⟩ : Site (stripConfig k).n) ∈ occupied (Grid.raw .empty x) 4 := by
    apply (occupied_iff _ _ _).mpr
    exact ⟨by change 1 < 4; decide, by simpa [Grid.raw] using (show x 1 q ≠ .empty from by rw [input1]; decide)⟩
  have seen : (occupied (Grid.raw .empty x) 4).any (fun p => (0 : Fin 4).val ≤ p.z) = true :=
    List.any_eq_true.mpr ⟨_, live, by simp⟩
  simp only [crystallize, spatial, id_eq, seen, Bool.true_and, input0] at bottom
  exact Role.noConfusion bottom

/-- To exclude failed strip windows throughout the manufacturing tree, it suffices
 to transport them through a cut and back to the lower input of a stack. -/
theorem spatialMake_avoids_failedStripWindow_of_reverse (k : Nat)
    (cutBack : ∀ x : Skeleton (stripConfig k), A x → ∀ side start,
      FailedStripWindow k (cut spatial x side) start → FailedStripWindow k x start)
    (stackBack : ∀ a b : Skeleton (stripConfig k), SpatialMake a → SpatialMake b → ∀ start,
      FailedStripWindow k (stack spatial a b) start → FailedStripWindow k a start)
    (x : Skeleton (stripConfig k)) (made : SpatialMake x) : ∀ start, ¬ FailedStripWindow k x start := by
  induction made with
  | @base x feed =>
    rintro start ⟨target,half,_,window⟩
    let i : Fin k := ⟨0,half.positive⟩
    have reads := (window 1 _ (inner_fits i)).trans (half.innerLow i)
    rcases feed.2 1 (atTurn k start (stripInner k i)) with empty | ⟨zero,_⟩
    · exact Role.noConfusion (reads.symm.trans empty)
    · change (1 : Nat) = 0 at zero; omega
  | @unary x op before _ ih =>
    intro start window
    cases op with
    | rotate turns => exact ih _ (failedStripWindow_rotate_input x start turns window)
    | cut side => exact ih start (cutBack x (spatialMake_implies_A x before) side start window)
    | pin => exact failedStripWindow_no_pin x (spatialMake_implies_A x before) start window
    | paint _ => exact ih start window
    | crystallize color => exact failedStripWindow_no_crystallize x color start window
  | @binary a b op beforeA beforeB _ ihA ihB =>
    intro start window
    cases op with
    | stack => exact ihA start (stackBack a b beforeA beforeB start window)
    | swap side =>
      rcases failedStripWindow_swap_origin a b side start window with ⟨outlet, left⟩ | ⟨outlet, right⟩
      · exact ihA start (cutBack a (spatialMake_implies_A a beforeA) outlet start left)
      · exact ihB start (cutBack b (spatialMake_implies_A b beforeB) outlet start right)

/-- The four-branch criterion follows once failed windows are excluded at the given width. -/
theorem strip_four_make_iff_of_window_exclusion (k : Nat)
    (excludes : ∀ x : Skeleton (stripConfig k), SpatialMake x → ∀ start, ¬ FailedStripWindow k x start)
    (x : Skeleton (stripConfig k)) (half : StripHalf k x) :
    SpatialMake x ↔ StripBranches k x ∨ StripTopHelper k x := by
  refine ⟨fun made => Classical.byContradiction fun failed => ?_, strip_four_sound k x half⟩
  apply excludes x made 0
  refine ⟨x, half, failed, ?_⟩
  intro z q _
  congr 1
  apply Fin.ext
  simp [atTurn, turnCol, Nat.mod_eq_of_lt q.isLt]

/-- Window exclusion also gives the criterion for the original labelled target. -/
theorem strip_four_make_iff_labeled_of_window_exclusion (k : Nat)
    (excludes : ∀ x : Skeleton (stripConfig k), SpatialMake x → ∀ start, ¬ FailedStripWindow k x start)
    (x : Shape (stripConfig k)) (half : StripHalf k (erase x)) :
    Make x ↔ StripBranches k (erase x) ∨ StripTopHelper k (erase x) :=
  (make_iff_spatialMake x).trans (strip_four_make_iff_of_window_exclusion k excludes (erase x) half)

end TMAM
