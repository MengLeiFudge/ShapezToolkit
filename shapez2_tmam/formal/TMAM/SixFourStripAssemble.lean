import TMAM.SixFourStripBranches

namespace TMAM

private theorem assemble_rows : ∀ z : Fin 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
@[local simp] private theorem assemble_row_three : (3 : Fin 4).val = 3 := rfl
private theorem assemble_profile (col : Fin 4 → Role) : col = stripColumn4 (col 0) (col 1) (col 2) (col 3) := by
  funext z
  rcases assemble_rows z with rfl | rfl | rfl | rfl <;> rfl
private abbrev AssembleSolid (col : Fin 4 → Role) : Prop :=
  ∀ z : Fin 4, 0 < z.val → col z ≠ .empty →
    col ⟨z.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ ≠ .empty

private theorem assemble_gap_profiles : ∀ a b d : Role, admissible [.empty,a,b,d] = true → d ≠ .P →
    (∀ z, stripColumn4 .empty a b d z ≠ .C) ∨
    stripColumn4 .empty a b d = stripColumn4 .empty .N .empty .C ∨
    stripColumn4 .empty a b d = stripColumn4 .empty .N .N .C ∨
    stripColumn4 .empty a b d = stripColumn4 .empty .N .C .C ∨
    stripColumn4 .empty a b d = stripColumn4 .empty .N .C .N ∨
    stripColumn4 .empty a b d = stripColumn4 .empty .N .C .empty ∨
    stripColumn4 .empty a b d = stripColumn4 .empty .empty .N .C := by
  intro a b d
  cases a <;> cases b <;> cases d <;> intro good notPin
  all_goals first | (exfalso; revert good notPin; decide) | (left; decide) |
    exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) |
    exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) |
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) |
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
private theorem assemble_solid_live (col : Fin 4 → Role) (solid : AssembleSolid col)
    (bottom : col 0 = .empty) : ∀ z, col z = .empty := by
  intro z
  have one : col 1 = .empty := Classical.byContradiction (fun h => solid 1 (by decide) h bottom)
  have two : col 2 = .empty := Classical.byContradiction (fun h => solid 2 (by decide) h one)
  have three : col 3 = .empty := Classical.byContradiction (fun h => solid 3 (by decide) h two)
  rcases assemble_rows z with rfl | rfl | rfl | rfl <;> assumption

private theorem assemble_adjacent_next {n : Nat} (q r : Fin n)
    (step : (q.val+1)%n = r.val) : ringAdjacent q r = true ∧ ringAdjacent r q = true := by
  unfold ringAdjacent
  simp [step]
private theorem assemble_adjacent_pillar (k : Nat) (q : Fin (stripConfig k).n) (right : Bool) :
    let p := if right then turnCol q 1 else unturnCol q 1
    q ≠ p ∧ ringAdjacent q p = true := by
  have one : 1 < (stripConfig k).n := by change 1 < 2*(k+2); omega
  have step (r : Fin (stripConfig k).n) : (r.val+1) % (stripConfig k).n = (turnCol r 1).val := by
    change _ = (r.val+1%(stripConfig k).n) % (stripConfig k).n
    rw [Nat.mod_eq_of_lt one]
  have distinct (r : Fin (stripConfig k).n) : r ≠ turnCol r 1 := by
    intro eq
    have same := (step r).trans (congrArg Fin.val eq.symm)
    have fit := r.isLt
    by_cases last : r.val+1 < (stripConfig k).n
    · rw [Nat.mod_eq_of_lt last] at same; omega
    · rw [show r.val+1 = (stripConfig k).n by omega,Nat.mod_self] at same
      omega
  cases right
  · change q ≠ unturnCol q 1 ∧ ringAdjacent q (unturnCol q 1) = true
    have s := step (unturnCol q 1)
    rw [turn_unturn] at s
    exact ⟨fun eq => distinct (unturnCol q 1) (by rw [turn_unturn]; exact eq.symm), (assemble_adjacent_next _ _ s).2⟩
  · exact ⟨distinct q,(assemble_adjacent_next _ _ (step q)).1⟩

private theorem assemble_donor (k : Nat) (positive : 0 < k) (q : Fin (stripConfig k).n) (right : Bool)
    (col : Fin 4 → Role) (good : admissible ((List.finRange 4).map col) = true)
    (shape : (col 0 = .empty ∧ col 3 ≠ .P) ∨ AssembleSolid col) :
    let p := if right then turnCol q 1 else unturnCol q 1
    SpatialMake (stripPillarColumn k q p col) ∧ Stable (stripPillarColumn k q p col) := by
  dsimp only
  obtain ⟨distinct,adjacent⟩ := assemble_adjacent_pillar k q right
  refine ⟨?_,grounded_stable _ (stripPillarColumn_grounded k q _ distinct adjacent col good)⟩
  rcases shape with ⟨bottom,notPin⟩ | solid
  · have form : col = stripColumn4 .empty (col 1) (col 2) (col 3) := by rw [← bottom]; exact assemble_profile col
    have accepts : admissible [.empty,col 1,col 2,col 3] = true := by
      change admissible [col 0,col 1,col 2,col 3] = true at good
      rwa [bottom] at good
    rcases assemble_gap_profiles (col 1) (col 2) (col 3) accepts notPin with free | gap | cases
    · exact strip_make_col_with_pillar_of_no_crystal k q _ distinct adjacent col good (form.symm ▸ free)
    · rw [form.trans gap]; exact strip_make_col_N_gap_C k positive q right
    · apply strip_make_col_bottom_gap_donor k q right col
      rwa [form]
  · by_cases bottom : col 0 = .empty
    · exact strip_make_col_with_pillar_of_no_crystal k q _ distinct adjacent col good
        (fun z => by simp [assemble_solid_live col solid bottom z])
    · exact strip_make_col_with_pillar_of_solid k q _ distinct col good ⟨0,bottom⟩ solid

private theorem assemble_window (k start : Nat) (bound : start ≤ k+2) (q : Fin (stripConfig k).n) :
    stripWindowKeeps (c := stripConfig k) start q = true ↔ start ≤ q.val ∧ q.val < start+(k+2) := by
  let n := (stripConfig k).n
  have width : n = 2*(k+2) := rfl
  have fit : start < n := by omega
  have qFit : q.val < n := q.isLt
  have halfWidth : n/2 = k+2 := by omega
  change decide ((q.val+n-start%n)%n < n/2) = true ↔ _
  rw [decide_eq_true_eq,halfWidth,Nat.mod_eq_of_lt fit]
  by_cases below : q.val < start
  · rw [Nat.mod_eq_of_lt (show q.val+n-start < n by omega)]; omega
  · rw [show q.val+n-start=q.val-start+n by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (show q.val-start < n by omega)]; omega
private def assembleReads (x : Skeleton c) (p : Site c.n) := Grid.raw .empty x p
private def AssembleWalk (x : Skeleton c) (z : Nat) (q : Fin c.n) : Prop :=
  Reaches (occupied (assembleReads x) c.H) (supportWalk (assembleReads x)) (·.z == 0) ⟨z,q⟩
private theorem assemble_read (x : Skeleton c) (z : Fin c.H) (q : Fin c.n) :
    assembleReads x ⟨z.val,q⟩ = x z q := by simp [assembleReads,Grid.raw,z.isLt]
private theorem assemble_floor (x : Skeleton c) (q : Fin c.n) (live : x ⟨0,c.heightPositive⟩ q ≠ .empty) :
    AssembleWalk x 0 q :=
  .seed ((occupied_iff _ _ _).mpr ⟨c.heightPositive,by rwa [show (0:Nat) = (⟨0,c.heightPositive⟩ : Fin c.H).val from rfl, assemble_read]⟩) rfl
private theorem assemble_down (x : Skeleton c) (z : Nat) (q : Fin c.n) (fit : z+1 < c.H)
    (live : x ⟨z+1,fit⟩ q ≠ .empty) (under : AssembleWalk x z q) : AssembleWalk x (z+1) q :=
  .step ((occupied_iff _ _ _).mpr ⟨fit,by rw [show z+1 = (⟨z+1,fit⟩ : Fin c.H).val from rfl,assemble_read]; exact live⟩)
    (by simp [supportWalk,lowerStep]) under
private theorem assemble_along (x : Skeleton c) (z : Fin c.H) (q r : Fin c.n)
    (own : x z q = .N ∨ x z q = .C) (near : x z r = .N ∨ x z r = .C)
    (adjacent : ringAdjacent q r = true) (path : AssembleWalk x z.val r) : AssembleWalk x z.val q := by
  have live : x z q ≠ .empty := by rcases own with h | h <;> simp [h]
  apply Reaches.step ((occupied_iff _ _ _).mpr ⟨z.isLt,by rwa [assemble_read]⟩) _ path
  rcases own with a | a <;> rcases near with b | b <;> simp [supportWalk,connected,assemble_read,a,b,adjacent]

private theorem assemble_band (x : Skeleton c) (z : Fin c.H) (lo hi : Nat) (q anchor : Fin c.n)
    (qIn : lo ≤ q.val ∧ q.val ≤ hi) (aIn : lo ≤ anchor.val ∧ anchor.val ≤ hi)
    (material : ∀ r : Fin c.n, lo ≤ r.val → r.val ≤ hi → x z r = .N ∨ x z r = .C)
    (path : AssembleWalk x z.val anchor) : AssembleWalk x z.val q := by
  have walkRight (p : Fin c.n) (pLo : lo ≤ p.val) (pHi : p.val ≤ anchor.val) : AssembleWalk x z.val p := by
    induction gap : anchor.val-p.val generalizing p with
    | zero =>
      rw [show p = anchor from Fin.ext (by omega)]; exact path
    | succ l ih =>
      let next : Fin c.n := ⟨p.val+1,by have := anchor.isLt; omega⟩
      have value : next.val = p.val+1 := rfl
      have within : lo ≤ next.val ∧ next.val ≤ anchor.val := by rw [value]; omega
      exact assemble_along x z p next (material _ pLo (by omega)) (material _ within.1 (by omega))
        (assemble_adjacent_next _ _ (Nat.mod_eq_of_lt next.isLt)).1
        (ih next within.1 within.2 (by rw [value]; omega))
  by_cases early : q.val ≤ anchor.val
  · exact walkRight q qIn.1 early
  · have walkLeft (p : Fin c.n) (pLo : anchor.val ≤ p.val) (pHi : p.val ≤ hi) : AssembleWalk x z.val p := by
      induction gap : p.val-anchor.val generalizing p with
      | zero => rw [show p = anchor from Fin.ext (by omega)]; exact path
      | succ l ih =>
        let prev : Fin c.n := ⟨p.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.isLt⟩
        have value : prev.val = p.val-1 := rfl
        have within : anchor.val ≤ prev.val ∧ prev.val ≤ hi := by rw [value]; omega
        have step : (prev.val+1)%c.n = p.val := by rw [value,show p.val-1+1=p.val by omega,Nat.mod_eq_of_lt p.isLt]
        exact assemble_along x z p prev (material _ (by omega) pHi) (material _ (by omega) within.2)
          (assemble_adjacent_next _ _ step).2 (ih prev within.1 within.2 (by rw [value]; omega))
    exact walkLeft q (by omega) qIn.2
private theorem assemble_solid_path (x : Skeleton (stripConfig k)) (q : Fin (stripConfig k).n)
    (solid : AssembleSolid (fun z => x z q)) (z : Fin 4) (live : x z q ≠ .empty) : AssembleWalk x z.val q := by
  rcases assemble_rows z with rfl | rfl | rfl | rfl
  · exact assemble_floor x q live
  · exact assemble_down x 0 q (by change _ < 4; decide) live (assemble_floor x q (solid 1 (by decide) live))
  · have one := solid 2 (by decide) live
    exact assemble_down x 1 q (by change _ < 4; decide) live (assemble_down x 0 q (by change _ < 4; decide) one (assemble_floor x q (solid 1 (by decide) one)))
  · have two := solid 3 (by decide) live
    have one := solid 2 (by decide) two
    exact assemble_down x 2 q (by change _ < 4; decide) live (assemble_down x 1 q (by change _ < 4; decide) two
      (assemble_down x 0 q (by change _ < 4; decide) one (assemble_floor x q (solid 1 (by decide) one))))

private theorem assemble_grounded (x : Skeleton (stripConfig k))
    (path : ∀ z q, x z q ≠ .empty → AssembleWalk x z.val q) : G x := by
  apply grounded_of_walks
  rintro ⟨z,q⟩ present
  obtain ⟨fit,live⟩ := (occupied_iff _ _ _).mp present
  change z < 4 at fit
  exact path ⟨z,fit⟩ q (by simpa [Grid.raw,fit] using live)

private theorem assemble_inner_index (k : Nat) (q : Fin (stripConfig k).n)
    (lo : 0 < q.val) (hi : q.val < k+1) : ∃ i : Fin k, q = stripInner k i := by
  refine ⟨⟨q.val-1,by omega⟩,Fin.ext ?_⟩
  change q.val = q.val-1+1; omega
private theorem assemble_left_solid {x : Skeleton (stripConfig k)} (h : StripHalf k x) :
    AssembleSolid (fun z => x z 0) := by
  intro z above live
  have one : x 1 0 ≠ .empty := by rcases h.leftLow with eq | eq <;> simp [eq]
  rcases assemble_rows z with rfl | rfl | rfl | rfl
  · contradiction
  · exact h.leftGround
  · exact one
  · have pin := h.leftTop.resolve_left live
    exact (supportedPins_iff _ _).mp ((admissible_iff_column_rules x).mp h.admissible).1
      2 (by change _ < 4; decide) 0 (by simpa [Grid.raw] using pin) (by change _ < 4; decide)
private def assembleFrontPrefix (k : Nat) (x : Skeleton (stripConfig k)) : Skeleton (stripConfig k) :=
  fun z q => if q.val < k+1 then x z q else .empty
private def assembleRightWall (k : Nat) (x : Skeleton (stripConfig k)) : Skeleton (stripConfig k) :=
  fun z q => if q.val = k+1 then .N else assembleFrontPrefix k x z q

private theorem assemble_front_grounded (x : Skeleton (stripConfig k)) (h : StripHalf k x)
    (y : Skeleton (stripConfig k)) (t : Nat) (wall : Bool)
    (data : ∀ z q, t ≤ q.val → q.val < k+1 → y z q = x z q)
    (extra : ∀ q, (q.val < t ∨ k+1 ≤ q.val) → AssembleSolid (fun z => y z q))
    (anchor : if wall then ∀ z, t ≤ k+1 → y z (stripRight k) = .N else t = 0 ∧ ∃ i, x 2 (stripInner k i) ≠ .empty) : G y := by
  have leftSolid := assemble_left_solid h
  have lowContact (q : Fin (stripConfig k).n) (lo : t ≤ q.val) (hi : q.val < k+1) :
      y 1 q = .N ∨ y 1 q = .C := by
    rw [data _ _ lo hi]
    by_cases zero : q.val = 0
    · rw [show q = 0 from Fin.ext zero]; exact h.leftLow
    · obtain ⟨i,rfl⟩ := assemble_inner_index k q (by omega) hi
      exact Or.inl (h.innerLow i)
  have topContact (q : Fin (stripConfig k).n) (lo : t ≤ q.val) (nz : 0 < q.val) (hi : q.val < k+1) :
      y 3 q = .N ∨ y 3 q = .C := by
    rw [data _ _ lo hi]
    obtain ⟨i,rfl⟩ := assemble_inner_index k q nz hi
    exact h.innerTop i
  have low (q : Fin (stripConfig k).n) (lo : t ≤ q.val) (hi : q.val < k+1) : AssembleWalk y 1 q := by
    cases wall
    · obtain ⟨zero,_⟩ := anchor
      have zeroLo : t ≤ (0 : Fin (stripConfig k).n).val := by simp [zero]
      have zeroHi : (0 : Fin (stripConfig k).n).val < k+1 := by simp
      apply assemble_band y 1 0 k q 0 ⟨by omega,by omega⟩ ⟨by omega,by simp⟩
      · intro r _ fits; exact lowContact r (by omega) (by omega)
      · apply assemble_down y 0 _ (by change _ < 4; decide)
        · rw [data _ _ zeroLo zeroHi]
          rcases h.leftLow with eq | eq <;> simp [eq]
        · exact assemble_floor y 0 (by rw [data _ _ zeroLo zeroHi]; exact h.leftGround)
    · have foot : t ≤ k+1 := by omega
      apply assemble_band y 1 t (k+1) q (stripRight k) ⟨lo,by omega⟩ ⟨foot,Nat.le_refl _⟩
      · intro r start last
        by_cases border : r.val = k+1
        · rw [show r = stripRight k from Fin.ext border]; exact Or.inl (anchor 1 foot)
        · exact lowContact r start (by omega)
      · exact assemble_down y 0 _ (by change _ < 4; decide) (by simp [anchor 1 foot])
          (assemble_floor y _ (by simp [anchor 0 foot]))
  have high (q : Fin (stripConfig k).n) (lo : t ≤ q.val) (nz : 0 < q.val) (hi : q.val < k+1) :
      AssembleWalk y 3 q := by
    cases wall
    · obtain ⟨zero,i,live⟩ := anchor
      have lowI : t ≤ (stripInner k i).val := by omega
      have highI : (stripInner k i).val < k+1 := by change i.val+1 < k+1; omega
      have posI : 0 < (stripInner k i).val := by change 0 < i.val+1; omega
      apply assemble_band y 3 1 k q (stripInner k i) ⟨nz,by omega⟩ ⟨posI,by omega⟩
      · intro r start endAt; exact topContact r (by omega) start (by omega)
      · apply assemble_down y 2 _ (by change _ < 4; decide)
        · rw [data _ _ lowI highI]; rcases h.innerTop i with eq | eq <;> simp [eq]
        · exact assemble_down y 1 _ (by change _ < 4; decide) (by rwa [data _ _ lowI highI]) (low _ lowI highI)
    · have foot : t ≤ k+1 := by omega
      apply assemble_band y 3 (max t 1) (k+1) q (stripRight k) ⟨by omega,by omega⟩ ⟨by change max t 1 ≤ k+1; omega,Nat.le_refl _⟩
      · intro r start last
        by_cases border : r.val = k+1
        · rw [show r = stripRight k from Fin.ext border]; exact Or.inl (anchor 3 foot)
        · exact topContact r (by omega) (by omega) (by omega)
      · exact assemble_solid_path y (stripRight k) (extra _ (Or.inr (Nat.le_refl _))) 3 (by simp [anchor 3 foot])
  apply assemble_grounded y
  intro z q live
  by_cases inside : t ≤ q.val ∧ q.val < k+1
  · by_cases zero : q.val = 0
    · have same : q = 0 := Fin.ext zero
      subst q
      have eq : (fun z => y z 0) = fun z => x z 0 := funext fun z => data z 0 inside.1 inside.2
      exact assemble_solid_path y 0 (eq.symm ▸ leftSolid) z live
    · rcases assemble_rows z with rfl | rfl | rfl | rfl
      · exact assemble_floor y q live
      · exact low q inside.1 inside.2
      · exact assemble_down y 1 q (by change _ < 4; decide) live (low q inside.1 inside.2)
      · exact high q inside.1 (by omega) inside.2
  · exact assemble_solid_path y q (extra q (by omega)) z live

private theorem assemble_peel_left (k : Nat) (x : Skeleton (stripConfig k)) (positive : 0 < k)
    (confined : ∀ z q, k+2 ≤ q.val → x z q = .empty)
    (stable : ∀ t ≤ k+2, Stable (stripPeelSuffix k t x))
    (live : ∀ t ≤ k+2, NonemptyGrid spatial (stripPeelSuffix k t x))
    (rules : A x) (shape : ∀ q, q.val < k+2 → (x 0 q = .empty ∧ x 3 q ≠ .P) ∨ AssembleSolid (fun z => x z q)) : SpatialMake x := by
  refine strip_make_peel_chain_left k x confined stable live ?_
  intro t fit
  let q : Fin (stripConfig k).n := ⟨t,by change t < 2*(k+2); omega⟩
  let p : Fin (stripConfig k).n := ⟨if t = 0 then 2*(k+2)-1 else t-1,by
    change (if t = 0 then 2*(k+2)-1 else t-1) < 2*(k+2); split <;> omega⟩
  change SpatialMake (stripPillarColumn k q p (fun z => x z q)) ∧ Stable (stripPillarColumn k q p (fun z => x z q))
  have same : p = unturnCol q 1 := by
    apply Fin.ext
    change (if t = 0 then 2*(k+2)-1 else t-1) = (t+2*(k+2)-1%(2*(k+2)))%(2*(k+2))
    rw [Nat.mod_eq_of_lt (show 1 < 2*(k+2) by omega)]
    by_cases zero : t = 0
    · simp [zero,Nat.mod_eq_of_lt (show 2*(k+2)-1 < 2*(k+2) by omega)]
    · rw [ite_eq_right zero,show t+2*(k+2)-1 = t-1+2*(k+2) by omega,Nat.add_mod_right,
        Nat.mod_eq_of_lt (show t-1 < 2*(k+2) by omega)]
  rw [same]
  exact assemble_donor k positive q false (fun z => x z q) (rules q) (shape q fit)
private theorem assemble_window_last (k : Nat) (q : Fin (stripConfig k).n) :
    stripWindowKeeps (c := stripConfig k) (2*(k+2)-1) q = true ↔ q.val < k+1 ∨ q.val+1 = 2*(k+2) := by
  have fit : q.val < 2*(k+2) := q.isLt
  have inc : 2*(k+2)-1 < 2*(k+2) := by omega
  change decide ((q.val+2*(k+2)-(2*(k+2)-1)%(2*(k+2)))%(2*(k+2)) < 2*(k+2)/2) = true ↔ _
  rw [decide_eq_true_eq,Nat.mod_eq_of_lt inc,show 2*(k+2)/2=k+2 by omega,
    show q.val+2*(k+2)-(2*(k+2)-1)=q.val+1 by omega]
  by_cases atEnd : q.val+1 = 2*(k+2)
  · simp [atEnd]
  · rw [Nat.mod_eq_of_lt (show q.val+1 < 2*(k+2) by omega)]
    simp only [atEnd,or_false]; omega

private theorem assemble_right_merge (k : Nat) (x prep : Skeleton (stripConfig k)) (h : StripHalf k x)
    (made : SpatialMake prep) (stable : Stable prep)
    (confined : ∀ z q, k+1 ≤ q.val → q.val < 2*(k+2)-1 → prep z q = .empty) :
    SpatialMake (fun z q => if q = stripRight k then x z q else prep z q) := by
  let R := stripRight k
  let single := stripSingle R (fun z => x z R)
  have solid : AssembleSolid (fun z => x z R) := fun _ _ _ => h.rightFull _
  have singleMade := strip_make_single_col k R (fun z => x z R) (h.admissible R) ⟨0,h.rightFull 0⟩ solid
  have singleGround : G single := by
    apply solid_columns_grounded
    intro z q _ live
    by_cases right : q = R
    · simpa [single,stripSingle,right,R] using h.rightFull ⟨z.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩
    · simp [single,stripSingle,right] at live
  have keepsR : stripWindowKeeps (c := stripConfig k) (k+1) R = true :=
    (assemble_window k (k+1) (by omega) R).mpr ⟨Nat.le_refl _,by change k+1 < k+1+(k+2); omega⟩
  have make := strip_make_merge_at single prep (k+1) singleMade made (grounded_stable _ singleGround) stable (by
    intro z q out
    by_cases right : q = R
    · subst q; simp [keepsR] at out
    · simp [single,stripSingle,right]) (by
    intro z q inside
    obtain ⟨lo,hi⟩ := (assemble_window k (k+1) (by omega) q).mp inside
    exact confined z q lo (by omega))
  have eq : (fun z q => if stripWindowKeeps (c := stripConfig k) (k+1) q then single z q else prep z q) =
      (fun z q => if q = stripRight k then x z q else prep z q) := by
    funext z q
    by_cases right : q = R
    · subst q; simpa [R,single,stripSingle] using congrArg (fun b => if b then x z R else prep z R) keepsR
    · by_cases inWindow : stripWindowKeeps (c := stripConfig k) (k+1) q = true
      · obtain ⟨lo,hi⟩ := (assemble_window k (k+1) (by omega) q).mp inWindow
        have out := confined z q lo (by omega)
        simp [right,show q ≠ stripRight k from right,inWindow,single,stripSingle,out]
      · simp [show q ≠ stripRight k from right,inWindow]
  exact eq ▸ make

/-- An occupied middle cell anchors the top band after the right column is replaced during peeling. -/
theorem strip_make_internal_support (k : Nat) (x : Skeleton (stripConfig k)) (h : StripHalf k x)
    (support : ∃ i, x 2 (stripInner k i) ≠ .empty) : SpatialMake x := by
  let y := assembleRightWall k x
  let p := assembleFrontPrefix k x
  have stableStages (t : Nat) : Stable (stripPeelSuffix k t y) := by
    let stage := stripPeelSuffix k t y
    apply grounded_stable _
    apply assemble_front_grounded x h stage t true
    · intro z q lo hi; simp [stage,stripPeelSuffix,y,assembleRightWall,assembleFrontPrefix,lo,hi,
        show q.val < k+2 by omega,show q.val ≠ k+1 by omega]
    · intro q outside z _ live
      by_cases kept : t ≤ q.val ∧ q.val < k+2
      · have atR : q.val = k+1 := by omega
        simp [stage,stripPeelSuffix,y,assembleRightWall,atR,show t ≤ k+1 by omega]
      · by_cases scaffold : k+2 ≤ q.val ∧ q.val < t+(k+2)
        · simp [stage,stripPeelSuffix,kept,scaffold]
        · simp [stage,stripPeelSuffix,kept,scaffold] at live
    · intro z kept
      have here : (stripRight k).val = k+1 := rfl
      simp [stage,stripPeelSuffix,y,assembleRightWall,here,kept,show k+1 < k+2 by omega]
  have yMade := assemble_peel_left k y h.positive (by
    intro z q outside
    simp [y,assembleRightWall,assembleFrontPrefix,show q.val ≠ k+1 by omega,show ¬q.val < k+1 by omega])
    (fun t _ => stableStages t) (by
      intro t fit
      by_cases right : t ≤ k+1
      · exact ⟨0,stripRight k,by
          change stripPeelSuffix k t y 0 (stripRight k) ≠ .empty
          simp [stripPeelSuffix,y,assembleRightWall,stripRight,right,show k+1 < k+2 by omega]⟩
      · let w : Fin (stripConfig k).n := ⟨k+2,by change k+2 < 2*(k+2); omega⟩
        exact ⟨0,w,by
          change stripPeelSuffix k t y 0 w ≠ .empty
          simp [stripPeelSuffix,w,show k+2 < t+(k+2) by omega]⟩) (by
      intro q
      by_cases endCol : q.val = k+1
      · rw [show (fun z => y z q) = fun _ => .N from funext fun _ => by simp [y,assembleRightWall,endCol]]; change admissible [.N,.N,.N,.N] = true; decide
      · by_cases data : q.val < k+1
        · exact (show (fun z => y z q) = fun z => x z q from funext fun _ => by simp [y,assembleRightWall,assembleFrontPrefix,endCol,data]).symm ▸ h.admissible q
        · rw [show (fun z => y z q) = fun _ => .empty from funext fun _ => by simp [y,assembleRightWall,assembleFrontPrefix,endCol,data]]; change admissible [.empty,.empty,.empty,.empty] = true; decide) (by
      intro q inside
      by_cases endCol : q.val = k+1
      · right; intro z _ _; simp [y,assembleRightWall,endCol]
      · have data : q.val < k+1 := by omega
        by_cases first : q.val = 0
        · right
          have eq : (fun z => y z q) = fun z => x z 0 := funext fun z => by
            simp [y,assembleRightWall,assembleFrontPrefix,show q = 0 from Fin.ext first]
          exact eq.symm ▸ assemble_left_solid h
        · left
          have read (z : Fin 4) : y z q = x z q := by simp [y,assembleRightWall,assembleFrontPrefix,endCol,data]
          obtain ⟨i,rfl⟩ := assemble_inner_index k q (by omega) data
          refine ⟨(read 0).trans (h.innerGround i),?_⟩
          rw [read 3]; rcases h.innerTop i with eq | eq <;> simp [eq])
  have pGround : G p := by
    apply assemble_front_grounded x h p 0 false
    · intro z q _ hi; simp [p,assembleFrontPrefix,hi]
    · intro q outside z _ live; simp [p,assembleFrontPrefix,show ¬q.val < k+1 by omega] at live
    · exact ⟨rfl,support⟩
  let last := 2*(k+2)-1
  have maskEq : stripWindowMask y last = p := by
    funext z q
    by_cases inData : q.val < k+1
    · have kept := (assemble_window_last k q).mpr (Or.inl inData)
      simp [stripWindowMask,last,kept,y,p,assembleRightWall,assembleFrontPrefix,inData,show q.val ≠ k+1 by omega]
    · by_cases atR : q.val = k+1
      · have out : stripWindowKeeps (c := stripConfig k) last q = false :=
          Bool.eq_false_iff.mpr fun keeps => by have := (assemble_window_last k q).mp keeps; omega
        simp [stripWindowMask,out,p,assembleFrontPrefix,inData]
      · simp [stripWindowMask,y,p,assembleRightWall,assembleFrontPrefix,inData,atR]
  have pStable := grounded_stable _ pGround
  have pLive : NonemptyGrid spatial p := ⟨0,0,by simpa [p,assembleFrontPrefix,spatial] using h.leftGround⟩
  have pMade : SpatialMake p := maskEq ▸ strip_make_window_mask y last yMade (by
    intro z q crystal
    apply (assemble_window_last k q).mpr
    left
    by_cases inPrefix : q.val < k+1
    · exact inPrefix
    · by_cases atR : q.val = k+1 <;> simp [y,assembleRightWall,assembleFrontPrefix,inPrefix,atR] at crystal)
    (maskEq.symm ▸ pStable) (maskEq.symm ▸ pLive)
  have done := assemble_right_merge k x p h pMade pStable (by
    intro z q notPrefix _; simp [p,assembleFrontPrefix,Nat.not_lt_of_ge notPrefix])
  have eq : (fun z q => if q = stripRight k then x z q else p z q) = x := by
    funext z q
    by_cases atR : q = stripRight k
    · simp [atR]
    · by_cases inPrefix : q.val < k+1
      · simp [p,assembleFrontPrefix,atR,inPrefix]
      · have greater : k+2 ≤ q.val := by
          have ne : q.val ≠ k+1 := fun eq => atR (Fin.ext eq)
          omega
        simp [p,assembleFrontPrefix,atR,inPrefix,h.confined z q greater]
  exact eq ▸ done

private theorem assemble_rotate_make {x : Skeleton c} (made : SpatialMake x) (turns : Nat) :
    SpatialMake (rotate x turns) := by
  obtain ⟨z,q,live⟩ := made_nonempty made
  refine .unary (.rotate turns) made ⟨z,turnCol q turns,?_⟩
  change x z (unturnCol (turnCol q turns) turns) ≠ .empty
  rwa [unturn_turn]
private def assembleQ (k q : Nat) (fit : q < 2*(k+2)) : Fin (stripConfig k).n := ⟨q,fit⟩
private def assembleHead (k : Nat) : Fin (stripConfig k).n := assembleQ k (k+2) (by omega)
private def assembleOuter (k : Nat) : Fin (stripConfig k).n := assembleQ k (2*(k+2)-1) (by omega)
private def assemblePrev (q : Fin n) : Fin n := ⟨q.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.isLt⟩
private theorem assemble_prev_adjacent (q : Fin n) (positive : 0 < q.val) : ringAdjacent q (assemblePrev q) = true := by
  apply (assemble_adjacent_next (assemblePrev q) q ?_).2
  change (q.val-1+1)%n = q.val
  rw [show q.val-1+1=q.val by omega,Nat.mod_eq_of_lt q.isLt]
private def AssembleBackSupport (k : Nat) (y : Skeleton (stripConfig k)) : Prop :=
  ∀ (z : Fin 4) q, 0 < z.val → y z q ≠ .empty →
    y ⟨z.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ q ≠ .empty ∨
      (k+2 < q.val ∧ (y z q = .N ∨ y z q = .C) ∧ (y z (assemblePrev q) = .N ∨ y z (assemblePrev q) = .C))

private theorem assemble_back_stage_grounded (k : Nat) (y : Skeleton (stripConfig k))
    (support : AssembleBackSupport k y) (t : Nat) : G (stripPeelPrefix k t y) := by
  let d := stripPeelPrefix k t y
  have read (z : Fin 4) (q : Fin (stripConfig k).n) (range : k+2 ≤ q.val ∧ q.val < t+(k+2)) :
      d z q = y z q := by simp [d,stripPeelPrefix,range]
  apply assemble_grounded d
  intro z q
  induction measure : z.val+q.val using Nat.strongRecOn generalizing z q with
  | ind m ih =>
    intro live
    by_cases data : k+2 ≤ q.val ∧ q.val < t+(k+2)
    · by_cases floor : z.val = 0
      · obtain rfl : z = 0 := Fin.ext floor; exact assemble_floor d q live
      · rcases support z q (by omega) (by rwa [← read z q data]) with below | ⟨left,here,previous⟩
        · let prev : Fin 4 := ⟨z.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩
          have val : prev.val = z.val-1 := rfl
          have oldLive : d prev q ≠ .empty := by rw [read _ _ data]; exact below
          have oldPath := ih (prev.val+q.val) (by rw [val]; omega) prev q rfl oldLive
          have lift : prev.val+1 = z.val := by rw [val]; omega
          have fit : prev.val+1 < 4 := lift ▸ z.isLt
          have orig : (⟨prev.val+1,fit⟩ : Fin 4) = z := Fin.ext lift
          have next := assemble_down d prev.val q fit (orig.symm ▸ live) oldPath
          simpa only [lift] using next
        · let p := assemblePrev q
          have v : p.val = q.val-1 := rfl
          have inPrev : k+2 ≤ p.val ∧ p.val < t+(k+2) := by rw [v]; omega
          have prevLive : d z p ≠ .empty := by
            rw [read _ _ inPrev]
            change y z (assemblePrev q) ≠ .empty
            rcases previous with tag | tag <;> simp [tag]
          exact assemble_along d z q p (by rw [read _ _ data]; exact here) (by rw [read _ _ inPrev]; exact previous)
            (assemble_prev_adjacent q (by omega)) (ih (z.val+p.val) (by rw [v]; omega) z p rfl prevLive)
    · by_cases scaffold : t ≤ q.val ∧ q.val < k+2
      · exact assemble_solid_path d q (by intro row _ _; simp [d,stripPeelPrefix,data,scaffold]) z live
      · simp [d,stripPeelPrefix,data,scaffold] at live

private theorem assemble_peel_right (k : Nat) (y : Skeleton (stripConfig k))
    (confined : ∀ z q, q.val < k+2 → y z q = .empty) (head : y 0 (assembleHead k) ≠ .empty)
    (support : AssembleBackSupport k y)
    (donor : ∀ q : Fin (stripConfig k).n, k+2 ≤ q.val →
      SpatialMake (stripPillarColumn k q (turnCol q 1) (fun z => y z q)) ∧
      Stable (stripPillarColumn k q (turnCol q 1) (fun z => y z q))) : SpatialMake y := by
  refine strip_make_peel_chain_right k y confined (fun t _ => grounded_stable _ (assemble_back_stage_grounded k y support t)) ?_ ?_
  · intro t _
    by_cases zero : t = 0
    · exact ⟨0,0,by simp [spatial,stripPeelPrefix,zero]⟩
    · refine ⟨0,assembleHead k,?_⟩
      change stripPeelPrefix k t y 0 (assembleHead k) ≠ .empty
      simpa [stripPeelPrefix,assembleHead,assembleQ,show k+2 < t+(k+2) by omega] using head
  · intro t fit
    let q := assembleQ k (t+(k+2)) (by omega)
    let p := assembleQ k (if t+1 = k+2 then 0 else t+1+(k+2)) (by split <;> omega)
    change SpatialMake (stripPillarColumn k q p (fun z => y z q)) ∧ Stable (stripPillarColumn k q p (fun z => y z q))
    have same : p = turnCol q 1 := by
      apply Fin.ext
      change (if t+1 = k+2 then 0 else t+1+(k+2)) = (t+(k+2)+1%(2*(k+2)))%(2*(k+2))
      rw [Nat.mod_eq_of_lt (show 1 < 2*(k+2) by omega)]
      split
      · rw [show t+(k+2)+1 = 2*(k+2) by omega,Nat.mod_self]
      · rw [Nat.mod_eq_of_lt (show t+(k+2)+1 < 2*(k+2) by omega)]; omega
    rw [same]
    exact donor q (by change k+2 ≤ t+(k+2); omega)
private def assembleBack (k : Nat) (outer left : Fin 4 → Role)
    (inner : Fin 4 → Fin (stripConfig k).n → Role) : Skeleton (stripConfig k) := fun z q =>
  if q.val < k+2 then .empty else if q.val = k+2 then outer z else if q.val = k+3 then left z else
    inner z ⟨q.val-(k+3),Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.isLt⟩
private def assembleBeforeRight (k : Nat) (outer left : Fin 4 → Role)
    (inner : Fin 4 → Fin (stripConfig k).n → Role) : Skeleton (stripConfig k) := fun z q =>
  if q.val = 0 then left z else if q.val < k+1 then inner z q else
    if q.val+1 = 2*(k+2) then outer z else .empty

private theorem assemble_back_unturn (k : Nat) (outer left : Fin 4 → Role)
    (inner : Fin 4 → Fin (stripConfig k).n → Role) :
    rotate (assembleBack k outer left inner) (k+1) = assembleBeforeRight k outer left inner := by
  funext z q
  let t := unturnCol (c := stripConfig k) q (k+1)
  change assembleBack k outer left inner z t = assembleBeforeRight k outer left inner z q
  have fits : q.val < 2*(k+2) := q.isLt
  have value : t.val = if q.val < k+1 then q.val+(k+3) else q.val-(k+1) := by
    change (q.val+2*(k+2)-(k+1)%(2*(k+2)))%(2*(k+2)) = _
    rw [Nat.mod_eq_of_lt (show k+1 < 2*(k+2) by omega)]
    split
    · rw [Nat.mod_eq_of_lt (show q.val+2*(k+2)-(k+1) < 2*(k+2) by omega)]; omega
    · rw [show q.val+2*(k+2)-(k+1)=q.val-(k+1)+2*(k+2) by omega,Nat.add_mod_right,
        Nat.mod_eq_of_lt (show q.val-(k+1)<2*(k+2) by omega)]
  unfold assembleBack assembleBeforeRight
  by_cases first : q.val = 0
  · simp [value,first,show ¬ k+3 < k+2 by omega]
  · by_cases mid : q.val < k+1
    · have read : t.val = q.val+(k+3) := by simp [value,mid]
      simp [first,mid,read,show ¬q.val+(k+3)<k+2 by omega,show q.val+(k+3)≠k+2 by omega]
    · by_cases endAt : q.val+1 = 2*(k+2)
      · simp [first,mid,endAt,show t.val=k+2 by rw [value,ite_eq_right mid]; omega,show ¬ k+2 < k+2 by omega]
      · simp [first,mid,endAt,show t.val<k+2 by rw [value,ite_eq_right mid]; omega]

private theorem assemble_turn_pillar {k : Nat} {q p : Fin (stripConfig k).n} {col : Fin 4 → Role}
    (made : SpatialMake (stripPillarColumn k q p col)) (t : Nat) :
    SpatialMake (stripPillarColumn k (turnCol q t) (turnCol p t) col) := by
  have eq : rotate (stripPillarColumn k q p col) t = stripPillarColumn k (turnCol q t) (turnCol p t) col := by
    funext z r
    have hits (s : Fin (stripConfig k).n) : unturnCol r t = s ↔ r = turnCol s t := by
      constructor
      · intro h; rw [← h,turn_unturn]
      · intro h; rw [h,unturn_turn]
    change stripPillarColumn k q p col z (unturnCol r t) = _
    simp only [stripPillarColumn,hits]
  exact eq ▸ assemble_rotate_make made t

private theorem assemble_lifted_left_donor (k : Nat) (q : Fin (stripConfig k).n) (foot : Role) :
    SpatialMake (stripPillarColumn k q (turnCol q 1) (stripColumn4 foot .empty .N .empty)) ∧
    Stable (stripPillarColumn k q (turnCol q 1) (stripColumn4 foot .empty .N .empty)) := by
  let col := stripColumn4 foot .empty .N .empty
  have good : admissible ((List.finRange 4).map col) = true := by cases foot <;> decide
  obtain ⟨distinct,adjacent⟩ := assemble_adjacent_pillar k q true
  refine ⟨?_,grounded_stable _ (stripPillarColumn_grounded k q _ distinct adjacent col good)⟩
  by_cases crystal : foot = .C
  · subst foot
    let E := assembleOuter k
    let wall : Fin (stripConfig k).n := 0
    have apart : E ≠ wall := by
      intro e; have eq := congrArg Fin.val e; change 2*(k+2)-1 = 0 at eq; omega
    have step : turnCol E 1 = wall := by
      apply Fin.ext
      change (2*(k+2)-1+1)%(2*(k+2)) = 0
      rw [show 2*(k+2)-1+1=2*(k+2) by omega,Nat.mod_self]
    let goal := stripPillarColumn k E wall col
    let a := stripSingle (c := stripConfig k) wall (stripColumn4 .N .N .empty .empty)
    let b := stripSingle (c := stripConfig k) E (stripColumn4 .C .empty .empty .empty)
    have aMade : SpatialMake a := strip_make_single_col k wall _ (by decide) ⟨0,by decide⟩ (by decide)
    have bMade : SpatialMake b := strip_make_single_col k E _ (by decide) ⟨0,by decide⟩ (by decide)
    have solidSingle (p : Fin (stripConfig k).n) (profile : Fin 4 → Role) (solid : AssembleSolid profile)
        (r : Fin (stripConfig k).n) : AssembleSolid (fun z => stripSingle p profile z r) := by
      intro z raised live
      by_cases hit : r = p
      · simpa [stripSingle,hit] using solid z raised (by simpa [stripSingle,hit] using live)
      · simp [stripSingle,hit] at live
    have aSolid := solidSingle wall (stripColumn4 .N .N .empty .empty) (by decide)
    have bSolid := solidSingle E (stripColumn4 .C .empty .empty .empty) (by decide)
    have wIn : Side.front.keeps wall = true := by simp [wall,Side.keeps,stripConfig]
    have eOut : Side.front.keeps E = false := by
      change decide (2*(k+2)-1 < 2*(k+2)/2) = false
      exact decide_eq_false (by omega)
    have eIn : Side.back.keeps E = true := by
      change decide (2*(k+2)/2 ≤ 2*(k+2)-1) = true
      exact decide_eq_true (by omega)
    have aStable := grounded_stable a (solid_columns_grounded a fun z r => aSolid r z)
    have bStable := grounded_stable b (solid_columns_grounded b fun z r => bSolid r z)
    have madeCore := strip_make_merge_stable a b aMade bMade aStable bStable (by
        intro z r h; by_cases eq : r = wall
        · subst r; simp [wIn] at h
        · simp [a,stripSingle,eq]) (by
        intro z r h; by_cases eq : r = E
        · subst r; simp [eIn] at h
        · simp [b,stripSingle,eq])
    have coreEq : mergeHalves a b = prefixGrid goal (fun _ => 2) := by
      funext z r
      by_cases own : r = E
      · subst r; rcases assemble_rows z with rfl | rfl | rfl | rfl <;>
          simp [mergeHalves,a,b,stripSingle,eOut,prefixGrid,goal,stripPillarColumn,col,stripColumn4]
      · by_cases side : r = wall
        · subst r; rcases assemble_rows z with rfl | rfl | rfl | rfl <;>
            simp [mergeHalves,a,b,stripSingle,wIn,prefixGrid,goal,stripPillarColumn,Ne.symm apart,stripColumn4,assemble_row_three]
        · simp [mergeHalves,a,b,stripSingle,prefixGrid,goal,stripPillarColumn,own,side]
    have ground : G goal := stripPillarColumn_grounded k E wall apart
      (by rw [← step]; exact (assemble_adjacent_pillar k E true).2) col good
    have coreGround : G (mergeHalves a b) := by
      apply solid_columns_grounded
      intro z r raised live
      cases kept : Side.front.keeps r
      · simpa only [mergeHalves,kept,Bool.false_eq_true,ite_false] using
          bSolid r z raised (by simpa only [mergeHalves,kept,Bool.false_eq_true,ite_false] using live)
      · simpa only [mergeHalves,kept,ite_true] using
          aSolid r z raised (by simpa only [mergeHalves,kept,ite_true] using live)
    have delta := appendableDelta_above_crystals goal (grounded_controllable _ ground) 2 (by change 2 ≤ 4; decide) (by
      intro z r crystal
      by_cases own : r = E
      · rcases assemble_rows z with rfl | rfl | rfl | rfl <;>
          simp [goal,stripPillarColumn,own,col,stripColumn4] at crystal ⊢
      · by_cases side : r = wall <;> simp [goal,stripPillarColumn,own,side,Ne.symm apart] at crystal)
    have full : SpatialMake goal := stackAppend_preserves_spatialMake madeCore
      ((stackAppend_iff_appendable _ _ (grounded_controllable _ coreGround)).mpr (coreEq.symm ▸ delta))
    let turns := q.val+1
    have atQ : turnCol E turns = q := by
      apply Fin.ext
      change (2*(k+2)-1+(q.val+1)%(2*(k+2)))%(2*(k+2)) = q.val
      rw [Nat.add_mod_mod,show 2*(k+2)-1+(q.val+1)=q.val+2*(k+2) by omega,Nat.add_mod_right,
        Nat.mod_eq_of_lt q.isLt]
    have result := assemble_turn_pillar full turns
    have atNext : turnCol wall turns = turnCol q 1 := by
      rw [← step,← turnCol_add,Nat.add_comm 1 turns,turnCol_add,atQ]
    rw [atQ,atNext] at result
    exact result
  · exact strip_make_col_with_pillar_of_no_crystal k q _ distinct adjacent col good (by
      intro z; rcases assemble_rows z with rfl | rfl | rfl | rfl <;> simp [col,stripColumn4,crystal])

private theorem assemble_placed_right (k : Nat) (x : Skeleton (stripConfig k)) (h : StripHalf k x)
    (outer left : Fin 4 → Role) (inner : Fin 4 → Fin (stripConfig k).n → Role)
    (made : SpatialMake (assembleBack k outer left inner))
    (grounded : G (assembleBack k outer left inner)) :
    SpatialMake (fun z q => if q = stripRight k then x z q else assembleBeforeRight k outer left inner z q) := by
  have eq := assemble_back_unturn k outer left inner
  have stable := grounded_stable _ (grounded_rotate _ (k+1) grounded)
  apply assemble_right_merge k x _ h (eq ▸ assemble_rotate_make made (k+1)) (eq ▸ stable)
  intro z q lower upper
  simp [assembleBeforeRight,show q.val ≠ 0 by omega,show ¬q.val < k+1 by omega,show q.val+1 ≠ 2*(k+2) by omega]

private theorem assemble_back_grounded (k : Nat) (y : Skeleton (stripConfig k))
    (confined : ∀ z q, q.val < k+2 → y z q = .empty)
    (support : AssembleBackSupport k y) : G y := by
  have eq : stripPeelPrefix k (k+2) y = y := by
    funext z q
    have fit : q.val < 2*(k+2) := q.isLt
    by_cases front : q.val < k+2
    · simp [stripPeelPrefix,front,confined z q front]
    · simp [stripPeelPrefix,show k+2 ≤ q.val by omega,show q.val < k+2+(k+2) by omega]
  exact eq ▸ assemble_back_stage_grounded k y support (k+2)
private def assembleLiftedInner (k : Nat) (x : Skeleton (stripConfig k)) (z : Fin 4) (q : Fin (stripConfig k).n) : Role :=
  stripColumn4 .empty .empty .N (x 3 q) z

private theorem assemble_lifted_make (k : Nat) (x : Skeleton (stripConfig k)) (h : StripHalf k x) :
    let outer : Fin 4 → Role := fun _ => .N
    let left := stripColumn4 (x 0 0) .empty .N .empty
    let y := assembleBack k outer left (assembleLiftedInner k x)
    SpatialMake y ∧ G y := by
  dsimp only
  let y := assembleBack k (fun _ => .N) (stripColumn4 (x 0 0) .empty .N .empty) (assembleLiftedInner k x)
  change SpatialMake y ∧ G y
  have conf : ∀ z q, q.val < k+2 → y z q = .empty := by
    intro z q front; simp [y,assembleBack,front]
  have head : ∀ z, y z (assembleHead k) = .N := by simp [y,assembleBack,assembleHead,assembleQ]
  have rowTwo (q : Fin (stripConfig k).n) (back : k+2 ≤ q.val) : y 2 q = .N := by
    simp [y,assembleBack,Nat.not_lt_of_ge back,assembleLiftedInner,stripColumn4]
  have fromLeft (q : Fin (stripConfig k).n) (back : k+2 < q.val) :
      y 2 (assemblePrev q) = .N := rowTwo _ (by change k+2 ≤ q.val-1; omega)
  have support : AssembleBackSupport k y := by
    intro z q raised live
    by_cases front : q.val < k+2
    · exact (live (conf z q front)).elim
    · by_cases atHead : q.val = k+2
      · left; rw [show q = assembleHead k from Fin.ext atHead,head]; decide
      · have back : k+2 < q.val := by omega
        rcases assemble_rows z with rfl | rfl | rfl | rfl
        · contradiction
        · simp [y,assembleBack,front,atHead,assembleLiftedInner,stripColumn4] at live
        · exact Or.inr ⟨back,Or.inl (rowTwo _ (by omega)),Or.inl (fromLeft _ back)⟩
        · exact Or.inl (by change y 2 q ≠ .empty; simp [rowTwo q (by omega)])
  refine ⟨assemble_peel_right k y conf (by simp [head]) support ?_,assemble_back_grounded k y conf support⟩
  intro q back
  have front : ¬q.val < k+2 := by omega
  by_cases atHead : q.val = k+2
  · have read : (fun z => y z q) = fun _ => .N := by rw [show q = assembleHead k from Fin.ext atHead]; exact funext head
    rw [read]
    exact assemble_donor k h.positive q true (fun _ => .N) (by decide) (Or.inr (by decide))
  · by_cases atLeft : q.val = k+3
    · have read : (fun z => y z q) = stripColumn4 (x 0 0) .empty .N .empty := by
        funext z; simp [y,assembleBack,atLeft]
      rw [read]
      exact assemble_lifted_left_donor k q (x 0 0)
    · let r : Fin (stripConfig k).n := ⟨q.val-(k+3),Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.isLt⟩
      have fit : q.val < 2*(k+2) := q.isLt
      obtain ⟨i,iEq⟩ := assemble_inner_index k r (by change 0 < q.val-(k+3); omega)
        (by change q.val-(k+3) < k+1; omega)
      have read : (fun z => y z q) = stripColumn4 .empty .empty .N (x 3 (stripInner k i)) := by
        funext z
        simp only [y,assembleBack,front,atHead,atLeft,ite_false]
        change assembleLiftedInner k x z r = _
        rw [iEq]; rfl
      rw [read]
      rcases h.innerTop i with normal | crystal
      · rw [normal]; exact assemble_donor k h.positive q true _ (by decide) (Or.inl ⟨rfl,by decide⟩)
      · rw [crystal]; exact assemble_donor k h.positive q true _ (by decide) (Or.inl ⟨rfl,by decide⟩)
private theorem assemble_front_keep (k : Nat) (q : Fin (stripConfig k).n) :
    Side.front.keeps q = true ↔ q.val < k+2 := by
  change decide (q.val < 2*(k+2)/2) = true ↔ _
  rw [decide_eq_true_eq,show 2*(k+2)/2=k+2 by omega]

private theorem assemble_cut_mask {c : Config} (x : Skeleton c) (side : Side)
    (crystals : ∀ z q, x z q = .C → side.keeps q = true) : cut spatial x side = spatialF (stripMask x side) := by
  let raw := Grid.raw .empty x
  let kept : Raw c.n Role := fun p => if side.keeps p.q then raw p else .empty
  have mask : Grid.raw .empty (stripMask x side) = kept := by
    funext p
    by_cases h : p.z < c.H <;> cases tag : side.keeps p.q <;> simp [Grid.raw,stripMask,kept,raw,h,tag]
  have noDelete : removeBroken kept (fusionGroups raw c.H) = kept := by
    funext p
    unfold removeBroken
    split
    · rename_i deletes
      obtain ⟨g,hg,_⟩ := List.any_eq_true.mp deletes
      obtain ⟨present,hasOutside⟩ := List.mem_filter.mp hg
      obtain ⟨a,ha,empty⟩ := List.any_eq_true.mp hasOutside
      have crystal := fusionGroups_sites_crystal raw c.H present ha
      have fits : a.z < c.H := by
        by_cases h : a.z < c.H
        · exact h
        · simp [raw,Grid.raw,h] at crystal
      have read : x ⟨a.z,fits⟩ a.q = .C := by simpa [raw,Grid.raw,fits] using crystal
      simp [kept,crystals _ _ read,crystal] at empty
    · rfl
  change collapse c .empty id kept c.H (fusionGroups raw c.H) = _
  rw [collapse_spatial_prepared,noDelete,← mask]
  rfl
private def assembleLowerGrid (k : Nat) (x : Skeleton (stripConfig k)) (row : Nat) : Skeleton (stripConfig k) :=
  fun z q => if q = stripRight k then x z q else if q.val < k+1 then
    if z.val = 0 then (if q.val = 0 then x 0 0 else .empty)
    else if z.val = row then .N else if z.val = 3 ∧ 0 < q.val then x 3 q else .empty
  else .empty

private theorem assemble_lower_kept (k : Nat) (x : Skeleton (stripConfig k)) (h : StripHalf k x) :
    G (assembleLowerGrid k x 4) := by
  let y := assembleLowerGrid k x 4
  have wall (z : Fin 4) : y z (stripRight k) = x z (stripRight k) := by simp [y,assembleLowerGrid]
  have packed : AssembleSolid (fun z => y z (stripRight k)) := by
    intro z _ _
    change y ⟨z.val-1,_⟩ (stripRight k) ≠ .empty
    rw [wall]; exact h.rightFull _
  have tape (q : Fin (stripConfig k).n) (lo : 1 ≤ q.val) (hi : q.val ≤ k+1) :
      y 3 q = .N ∨ y 3 q = .C := by
    by_cases last : q = stripRight k
    · subst q; rw [wall]; exact h.rightTop
    · have past : q.val < k+1 := by
        have ne : q.val ≠ k+1 := fun e => last (Fin.ext e)
        omega
      have value : y 3 q = x 3 q := by simp [y,assembleLowerGrid,last,past,show 0 < q.val by omega]
      rw [value]
      obtain ⟨i,rfl⟩ := assemble_inner_index k q (by omega) past
      exact h.innerTop i
  apply assemble_grounded y
  intro z q live
  by_cases wallCol : q = stripRight k
  · subst q; exact assemble_solid_path y _ packed z live
  · by_cases data : q.val < k+1
    · rcases assemble_rows z with rfl | rfl | rfl | rfl
      · exact assemble_floor y q live
      · simp [y,assembleLowerGrid,wallCol,data] at live
      · simp [y,assembleLowerGrid,wallCol,data] at live
      · have lo : 1 ≤ q.val := by
          by_cases zero : q.val = 0
          · simp [y,assembleLowerGrid,wallCol,zero] at live
          · omega
        exact assemble_band y 3 1 (k+1) q (stripRight k) ⟨lo,by omega⟩ ⟨by change 1 ≤ k+1; omega,Nat.le_refl _⟩
          tape (assemble_solid_path y _ packed 3 (by rw [wall]; exact h.rightFull 3))
    · simp [y,assembleLowerGrid,wallCol,data] at live
private theorem assemble_mask_support {c : Config} (x kept : Skeleton c)
    (moving : Site c.n → Bool) (grounded : G kept)
    (mask : ∀ p, Grid.raw .empty kept p = if moving p then .empty else Grid.raw .empty x p)
    (pinBase : ∀ p ∈ occupied (Grid.raw .empty kept) c.H, Grid.raw .empty kept p = .P → 0 < p.z →
      {p with z := p.z-1} ∈ occupied (Grid.raw .empty kept) c.H) :
    SupportClosed (Grid.raw .empty x) c.H ((occupied (Grid.raw .empty x) c.H).filter fun p => !moving p) := by
  let raw := Grid.raw .empty x
  let stay := Grid.raw .empty kept
  let U := (occupied raw c.H).filter (fun p => !moving p)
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
    | seed inside seed => exact .seed ((member _).mpr inside) (by simp [supportSeed,beq_iff_eq.mp seed])
    | step inside edge path ih =>
      have u := (member _).mpr inside
      have v := (member _).mpr (reaches_domain path)
      exact .step u (by simpa [supportWalk,connected,reads _ u,reads _ v] using edge) ih
  · intro p hp pin raised
    exact (member _).mpr (pinBase p ((member _).mp hp) ((reads _ hp).trans pin) raised)

private theorem assemble_spatialF_of_placements {c : Config} (x y : Skeleton c) (dest : Site c.n → Site c.n)
    (puts : ∀ p ∈ occupied (Grid.raw .empty x) c.H,
      (dest p,p) ∈ settlement (Grid.raw .empty x) c.H [] ∧ Grid.raw .empty y (dest p) = Grid.raw .empty x p)
    (covers : ∀ d ∈ occupied (Grid.raw .empty y) c.H, ∃ p ∈ occupied (Grid.raw .empty x) c.H, dest p = d) :
    spatialF x = y := by
  funext z q
  let d : Site c.n := ⟨z.val,q⟩
  let a := Grid.raw .empty (spatialF x)
  let b := Grid.raw .empty y
  suffices eq : a d = b d by simpa [a,b,d,Grid.raw,z.isLt] using eq
  by_cases live : a d = .empty
  · rw [live]
    apply Eq.symm; apply Classical.byContradiction
    intro material
    obtain ⟨p,source,loc⟩ := covers d ((occupied_iff _ _ _).mpr ⟨z.isLt,material⟩)
    obtain ⟨placed,role⟩ := puts p source
    rw [loc] at placed role
    exact material (role.trans ((spatialF_read_origin x placed).2.symm.trans live))
  · obtain ⟨p,source⟩ := spatialF_has_origin x ((occupied_iff _ _ _).mpr ⟨z.isLt,live⟩)
    obtain ⟨lands,role⟩ := puts p (settlement_preserves_occupied_source _ _ source)
    rw [settlement_unique_destination _ _ _ lands source] at role
    exact (spatialF_read_origin x source).2.trans role.symm

private theorem assemble_lower_settles (k : Nat) (x : Skeleton (stripConfig k)) (h : StripHalf k x)
    (rightPin : x 2 (stripRight k) = .P) : spatialF (assembleLowerGrid k x 2) = assembleLowerGrid k x 1 := by
  let a := assembleLowerGrid k x 2
  let b := assembleLowerGrid k x 1
  let kept := assembleLowerGrid k x 4
  let R := stripRight k
  let raw := Grid.raw .empty a
  let moving (p : Site (stripConfig k).n) := p.z == 2 && decide (p.q.val < k+1)
  let dest (p : Site (stripConfig k).n) : Site (stripConfig k).n := ⟨if moving p then 1 else p.z,p.q⟩
  have read (row : Nat) (r : Fin 4) (q : Fin (stripConfig k).n) :
      Grid.raw .empty (assembleLowerGrid k x row) ⟨r.val,q⟩ = assembleLowerGrid k x row r q := by
    simp [Grid.raw,r.isLt]
  have noRight (q : Fin (stripConfig k).n) (inside : q.val < k+1) : q ≠ R := by
    intro eq; have value := congrArg Fin.val eq; change q.val = k+1 at value; omega
  have bandRole (q : Fin (stripConfig k).n) (inside : q.val < k+1) : raw ⟨2,q⟩ = .N := by
    change Grid.raw .empty a ⟨(2 : Fin 4).val,q⟩ = .N
    rw [read 2 2]
    simp [assembleLowerGrid,inside,show q ≠ stripRight k from noRight q inside]
  have bandGap (q : Fin (stripConfig k).n) (inside : q.val < k+1) : raw ⟨1,q⟩ = .empty := by
    change Grid.raw .empty a ⟨(1 : Fin 4).val,q⟩ = .empty
    rw [read 2 1]
    simp [assembleLowerGrid,inside,show q ≠ stripRight k from noRight q inside]
  have bandSite (q : Fin (stripConfig k).n) (inside : q.val < k+1) :
      (⟨2,q⟩ : Site (stripConfig k).n) ∈ occupied raw 4 :=
    (occupied_iff _ _ _).mpr ⟨show 2 < 4 by decide,by simp [bandRole q inside]⟩
  have moveIff (p : Site (stripConfig k).n) : moving p = true ↔ p.z = 2 ∧ p.q.val < k+1 := by simp [moving,Bool.and_eq_true]
  have mask : ∀ p, Grid.raw .empty kept p = if moving p then .empty else raw p := by
    rintro ⟨z,q⟩
    by_cases fit : z < 4
    · by_cases inner : q.val < k+1
      · have away := noRight q inner
        by_cases raised : z = 2 <;> simp [kept,raw,a,Grid.raw,fit,moving,raised,assembleLowerGrid,inner,away,R,show z ≠ 4 by omega]
      · simp [kept,raw,a,Grid.raw,fit,moving,assembleLowerGrid,inner]
    · simp [raw,a,Grid.raw,fit]
  have support : SupportClosed raw 4 ((occupied raw 4).filter fun p => !moving p) := by
    apply assemble_mask_support a kept moving (assemble_lower_kept k x h) mask
    intro ⟨z,q⟩ live pin raised
    have fit := ((occupied_iff _ _ _).mp live).1
    change z < 4 at fit
    apply (occupied_iff _ _ _).mpr
    refine ⟨by change z-1 < 4; omega,?_⟩
    have prev : z-1 < 4 := by omega
    by_cases right : q = R
    · subst q; simpa [kept,Grid.raw,prev,assembleLowerGrid,R] using h.rightFull ⟨z-1,prev⟩
    · have away : q ≠ stripRight k := right
      simp [kept,Grid.raw,fit,assembleLowerGrid,away,show z ≠ 0 by exact Nat.ne_of_gt raised,show z ≠ 4 by omega] at pin
      split at pin <;> try contradiction
      split at pin <;> try contradiction
      have atTop : z = 3 := by omega
      have data : 0 < q.val ∧ q.val < k+1 := by omega
      obtain ⟨i,rfl⟩ := assemble_inner_index k q data.1 data.2
      have role : x 3 (stripInner k i) = .P := by simpa [atTop] using pin
      rcases h.innerTop i with eq | eq <;> simp [eq] at role
  have closed (p q : Site (stripConfig k).n) (mov : moving p = true) (edge : connected raw p q = true) : moving q = true := by
    obtain ⟨row,col⟩ := (moveIff _).mp mov
    have pRole : raw p = .N := by
      obtain ⟨z,r⟩ := p; change z = 2 at row; subst z; exact bandRole r col
    have horiz := (Bool.or_eq_true_iff.mp edge).resolve_left (by simp [pRole])
    change (raw p != .empty && raw q != .empty && raw p != .P && raw q != .P &&
      p.z == q.z && ringAdjacent p.q q.q) = true at horiz
    obtain ⟨shape,level⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp horiz).1
    have qLevel : q.z = 2 := (beq_iff_eq.mp level).symm.trans row
    apply (moveIff _).mpr ⟨qLevel,?_⟩
    obtain ⟨z,r⟩ := q
    change z = 2 at qLevel; subst z
    by_cases inner : r.val < k+1
    · exact inner
    · have qLive := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp shape).1).1).2
      have noPin := (Bool.and_eq_true_iff.mp shape).2
      by_cases right : r = R
      · subst r; simp [raw,a,Grid.raw,assembleLowerGrid,R,rightPin] at noPin
      · simp [raw,a,Grid.raw,assembleLowerGrid,show r ≠ stripRight k from right,inner] at qLive
  let anchor : Site (stripConfig k).n := ⟨2,0⟩
  have path (p : Site (stripConfig k).n) (mov : moving p = true) :
      ConnectedIn (stripBandSites raw 4 2 moving) (connected raw) p anchor := by
    obtain ⟨z,q⟩ := p
    obtain ⟨row,inside⟩ := (moveIff _).mp mov
    change z = 2 at row; subst z
    change q.val < k+1 at inside
    have member (r : Fin (stripConfig k).n) (inBand : r.val < k+1) :
        (⟨2,r⟩ : Site (stripConfig k).n) ∈ stripBandSites raw 4 2 moving :=
      List.mem_filter.mpr ⟨bandSite r inBand,by simp [moving,inBand]⟩
    induction value : q.val generalizing q with
    | zero => have eq : q = 0 := Fin.ext value; subst q; exact .seed (member _ inside) rfl
    | succ t ih =>
      let p := assemblePrev q
      have before : p.val = t := by change q.val-1=t; omega
      have within : p.val < k+1 := by omega
      have adjacent : ringAdjacent q p = true := assemble_prev_adjacent q (by omega)
      exact .step (member q inside) (by simp [connected,bandRole q inside,bandRole p within,adjacent])
        (ih p ((moveIff ⟨2,p⟩).mpr ⟨rfl,within⟩) within before)
  have floorLive : (⟨0,0⟩ : Site (stripConfig k).n) ∈ occupied raw 4 := (occupied_iff _ _ _).mpr
    ⟨show 0 < 4 by decide,by simpa [raw,a,Grid.raw,assembleLowerGrid,noRight 0 (by simp),R] using h.leftGround⟩
  have place (p : Site (stripConfig k).n) (live : p ∈ occupied raw 4) : (dest p,p) ∈ settlement raw 4 [] := by
    apply strip_released_band_lands raw moving support ?_ closed ?_ (bandSite 0 (by simp))
      ((moveIff _).mpr ⟨rfl,by simp⟩) floorLive rfl (show 0 < 2 by decide) rfl (fun u _ mov => path u mov) live
    · intro ⟨z,q⟩ _ mov
      obtain ⟨row,range⟩ := (moveIff _).mp mov
      change z = 2 at row; subst z
      exact ⟨bandRole q range,rfl,by decide,bandGap q range⟩
    · intro ⟨z,q⟩ _ mov ⟨r,s⟩ blocker same prior
      obtain ⟨row,range⟩ := (moveIff _).mp mov
      change z = 2 at row; subst z
      change s = q at same; subst s
      change r < 2 at prior
      change r < 1
      by_cases zero : r = 0
      · omega
      · have eq : r = 1 := by omega
        subst r
        exact (((occupied_iff _ _ _).mp blocker).2 (bandGap q range)).elim
  apply assemble_spatialF_of_placements a b dest
  · rintro ⟨z,q⟩ live
    refine ⟨place _ live,?_⟩
    have fit := ((occupied_iff _ _ _).mp live).1
    change z < 4 at fit
    have filled := ((occupied_iff _ _ _).mp live).2
    by_cases inside : q.val < k+1
    · have away : q ≠ stripRight k := noRight q inside
      rcases assemble_rows ⟨z,fit⟩ with er | er | er | er <;>
        have eq := congrArg Fin.val er <;> change z = _ at eq <;> subst z <;>
        simp [dest,moving,a,b,Grid.raw,assembleLowerGrid,inside,away] at filled ⊢
    · simp [dest,moving,a,b,Grid.raw,assembleLowerGrid,inside]
  · rintro ⟨z,q⟩ live
    have fit := ((occupied_iff _ _ _).mp live).1
    change z < 4 at fit
    have data := ((occupied_iff _ _ _).mp live).2
    by_cases inside : q.val < k+1
    · have away : q ≠ stripRight k := noRight q inside
      by_cases moved : z = 1
      · subst z; exact ⟨⟨2,q⟩,bandSite q inside,by simp [dest,moving,inside]⟩
      · have noRow : z ≠ 2 := by intro eq; subst z; simp [b,Grid.raw,assembleLowerGrid,inside,away] at data
        exact ⟨⟨z,q⟩,(occupied_iff _ _ _).mpr ⟨fit,by
          simpa [b,raw,a,Grid.raw,fit,assembleLowerGrid,inside,away,moved,noRow] using data⟩,by simp [dest,moving,noRow]⟩
    · exact ⟨⟨z,q⟩,(occupied_iff _ _ _).mpr ⟨fit,by simpa [b,raw,a,Grid.raw,fit,assembleLowerGrid,inside] using data⟩,
        by simp [dest,moving,inside]⟩
private def assembleLeftCut (k : Nat) (x : Skeleton (stripConfig k)) (cut : Nat) : Skeleton (stripConfig k) :=
  fun z q => if q = 0 ∧ cut ≤ z.val then .empty else x z q

private theorem assemble_left_cut_grounded (k : Nat) (x : Skeleton (stripConfig k)) (h : StripHalf k x)
    (cut : Nat) (below : 2 ≤ cut) : G (assembleLeftCut k x cut) := by
  let y := assembleLeftCut k x cut
  have zero (z : Fin 4) (small : z.val < cut) : y z 0 = x z 0 := by
    simp [y,assembleLeftCut,Nat.not_le_of_gt small]
  have off (z : Fin 4) (q : Fin (stripConfig k).n) (away : q ≠ 0) : y z q = x z q := by simp [y,assembleLeftCut,away]
  have wallNotZero : stripRight k ≠ 0 := fun eq => by
    have row := congrArg Fin.val eq; change k+1=0 at row; omega
  have leftSolid : AssembleSolid (fun z => y z 0) := by
    intro z raised live
    have small : z.val < cut := by
      by_cases up : cut ≤ z.val
      · simp [y,assembleLeftCut,up] at live
      · omega
    change y ⟨z.val-1,_⟩ 0 ≠ .empty
    rw [zero _ (by change z.val-1<cut; omega)]
    exact assemble_left_solid h z raised (by change x z 0 ≠ .empty; rwa [← zero z small])
  have wallSolid : AssembleSolid (fun z => y z (stripRight k)) := by
    intro z _ _
    change y ⟨z.val-1,_⟩ (stripRight k) ≠ .empty
    rw [off _ _ wallNotZero]; exact h.rightFull _
  have low (q : Fin (stripConfig k).n) (hi : q.val < k+1) : AssembleWalk y 1 q := by
    apply assemble_band y 1 0 k q 0 ⟨by omega,by omega⟩ ⟨by simp,by simp⟩
    · intro r _ fit
      by_cases left : r = 0
      · subst r; rw [zero _ (by change 1 < cut; omega)]; exact h.leftLow
      · rw [off _ _ left]
        have positive : 0 < r.val := Nat.pos_of_ne_zero fun v => left (Fin.ext v)
        obtain ⟨i,rfl⟩ := assemble_inner_index k r positive (by omega)
        exact Or.inl (h.innerLow i)
    · apply assemble_solid_path y 0 leftSolid 1
      rw [zero _ (by change 1 < cut; omega)]
      rcases h.leftLow with eq | eq <;> simp [eq]
  have high (q : Fin (stripConfig k).n) (positive : 0 < q.val) (hi : q.val ≤ k+1) : AssembleWalk y 3 q := by
    apply assemble_band y 3 1 (k+1) q (stripRight k) ⟨positive,hi⟩ ⟨by change 1 ≤ k+1; omega,Nat.le_refl _⟩
    · intro r lo fit
      rw [off _ _ (by intro eq; subst r; simp at lo)]
      by_cases wall : r.val = k+1
      · rw [show r = stripRight k from Fin.ext wall]; exact h.rightTop
      · obtain ⟨i,rfl⟩ := assemble_inner_index k r lo (by omega)
        exact h.innerTop i
    · exact assemble_solid_path y _ wallSolid 3 (by rw [off _ _ wallNotZero]; exact h.rightFull 3)
  apply assemble_grounded y
  intro z q live
  by_cases left : q = 0
  · subst q; exact assemble_solid_path y 0 leftSolid z live
  · by_cases wall : q = stripRight k
    · subst q; exact assemble_solid_path y _ wallSolid z live
    · by_cases past : k+2 ≤ q.val
      · exact (live ((off z q left).trans (h.confined z q past))).elim
      · have positive : 0 < q.val := Nat.pos_of_ne_zero fun e => left (Fin.ext e)
        have hi : q.val < k+1 := by have ne : q.val ≠ k+1 := fun e => wall (Fin.ext e); omega
        rcases assemble_rows z with rfl | rfl | rfl | rfl
        · exact assemble_floor y q live
        · exact low q hi
        · exact assemble_down y 1 q (by change 2 < 4; decide) live (low q hi)
        · exact high q positive (by omega)

private theorem assemble_append_left_tail (k : Nat) (x : Skeleton (stripConfig k)) (h : StripHalf k x)
    (cut : Nat) (low : 2 ≤ cut) (fit : cut ≤ 4) (noCrystal : ∀ z, cut ≤ z.val → x z 0 ≠ .C)
    (made : SpatialMake (assembleLeftCut k x cut)) : SpatialMake x := by
  let d := assembleLeftCut k x cut
  have pref : ColumnPrefix d x := by
    intro q
    by_cases left : q = 0
    · subst q; refine ⟨cut,fit,?_,?_⟩
      · intro z; by_cases up : cut ≤ z.val <;> simp [d,assembleLeftCut,up,Nat.not_lt_of_ge,Nat.lt_of_not_ge]
      · intro z C; exact Nat.lt_of_not_ge fun up => noCrystal z up C
    · exact ⟨4,Nat.le_refl _,fun z => by simp [d,assembleLeftCut,left,z.isLt],fun z _ => z.isLt⟩
  apply stackAppend_preserves_spatialMake made
  apply (stackAppend_iff_appendable d x (grounded_controllable _ (assemble_left_cut_grounded k x h cut low))).mpr
  refine ⟨pref,columnPrefix_delta_crystal_free pref,?_⟩
  intro g hg
  obtain ⟨⟨r,q⟩,member⟩ := adhesionGroup_has_site _ _ hg
  have cell := (occupied_iff _ _ _).mp (adhesionGroups_occupied _ _ hg member)
  have fits : r < 4 := cell.1
  have isLeft : q = 0 := by
    by_cases left : q = 0
    · exact left
    · have eq : deltaRaw d x ⟨r,q⟩ = .empty := by
        simp [deltaRaw,d,Grid.raw,fits,assembleLeftCut,left]
      exact (cell.2 eq).elim
  subst q
  have present : x ⟨r,fits⟩ 0 ≠ .empty := by
    intro eq; exact cell.2 (by simp [deltaRaw,Grid.raw,fits,eq])
  refine ⟨⟨r,0⟩,member,?_⟩
  by_cases floor : r = 0
  · exact Or.inl floor
  · right
    have below := assemble_left_solid h ⟨r,fits⟩ (by change 0 < r; omega) present
    simpa [Grid.raw,show r-1<4 by omega] using below

/-- Lift the ordinary low band onto an exterior scaffold and release it alongside the right pin. -/
theorem strip_make_lower_drop (k : Nat) (x : Skeleton (stripConfig k)) (h : StripHalf k x)
    (leftLow : x 1 0 = .N) (leftMiddle : x 2 0 ≠ .C) (rightPin : x 2 (stripRight k) = .P) : SpatialMake x := by
  by_cases internal : ∃ i, x 2 (stripInner k i) ≠ .empty
  · exact strip_make_internal_support k x h internal
  have innerGap (i : Fin k) : x 2 (stripInner k i) = .empty := Classical.byContradiction (fun live => internal ⟨i,live⟩)
  let outer : Fin 4 → Role := fun _ => .N
  let left := stripColumn4 (x 0 0) .empty .N .empty
  let mid := assembleLiftedInner k x
  let seed : Skeleton (stripConfig k) := fun z q => if q = stripRight k then x z q else assembleBeforeRight k outer left mid z q
  obtain ⟨made,grounded⟩ := assemble_lifted_make k x h
  have seedMade : SpatialMake seed := assemble_placed_right k x h outer left mid made grounded
  have keptCrystal (z : Fin 4) (q : Fin (stripConfig k).n) (crystal : seed z q = .C) : Side.front.keeps q = true := by
    apply (assemble_front_keep k q).mpr
    by_cases inside : q.val < k+2
    · exact inside
    · have away : q ≠ stripRight k := by intro eq; subst q; change ¬ k+1 < k+2 at inside; omega
      have notZero : q ≠ 0 := fun eq => by subst q; simp at inside
      simp [seed,away,assembleBeforeRight,notZero,show ¬q.val < k+1 by omega,outer] at crystal
      split at crystal <;> exact Role.noConfusion crystal
  have before : stripMask seed .front = assembleLowerGrid k x 2 := by
    funext z q
    by_cases wall : q = stripRight k
    · subst q
      have keeps := (assemble_front_keep k (stripRight k)).mpr (by change k+1<k+2; omega)
      simp [stripMask,seed,keeps,assembleLowerGrid]
    · by_cases data : q.val < k+1
      · have keeps := (assemble_front_keep k q).mpr (by omega)
        by_cases leftCol : q = 0
        · subst q; rcases assemble_rows z with rfl | rfl | rfl | rfl <;>
            simp [stripMask,seed,assembleBeforeRight,wall,keeps,left,assembleLowerGrid,stripColumn4]
        · have nz : 0 < q.val := Nat.pos_of_ne_zero fun eq => leftCol (Fin.ext eq)
          rcases assemble_rows z with rfl | rfl | rfl | rfl <;>
            simp [stripMask,seed,assembleBeforeRight,wall,keeps,data,leftCol,nz,mid,assembleLiftedInner,assembleLowerGrid,stripColumn4]
      · have high : k+2 ≤ q.val := by have ne : q.val ≠ k+1 := fun e => wall (Fin.ext e); omega
        have out : Side.front.keeps q = false := Bool.eq_false_iff.mpr fun e => (Nat.not_lt_of_ge high) ((assemble_front_keep k q).mp e)
        simp [stripMask,out,assembleLowerGrid,wall,data]
  have after : assembleLowerGrid k x 1 = assembleLeftCut k x 2 := by
    funext z q
    by_cases wall : q = stripRight k
    · subst q
      have NZ : stripRight k ≠ 0 := fun e => by have eq := congrArg Fin.val e; change k+1=0 at eq; omega
      simp [assembleLowerGrid,assembleLeftCut,NZ]
    · by_cases data : q.val < k+1
      · by_cases leftCol : q = 0
        · subst q; rcases assemble_rows z with rfl | rfl | rfl | rfl <;>
            simp [assembleLowerGrid,assembleLeftCut,wall,leftLow]
        · have nz : 0 < q.val := Nat.pos_of_ne_zero fun e => leftCol (Fin.ext e)
          obtain ⟨i,eq⟩ := assemble_inner_index k q nz data
          have bottom : x 0 q = .empty := by rw [eq]; exact h.innerGround i
          have low : x 1 q = .N := by rw [eq]; exact h.innerLow i
          have gap : x 2 q = .empty := by rw [eq]; exact innerGap i
          rcases assemble_rows z with rfl | rfl | rfl | rfl <;>
            simp [assembleLowerGrid,assembleLeftCut,wall,data,leftCol,nz,Nat.ne_of_gt nz,bottom,low,gap]
      · have high : k+2 ≤ q.val := by have ne : q.val ≠ k+1 := fun e => wall (Fin.ext e); omega
        simp [assembleLowerGrid,assembleLeftCut,wall,data,h.confined z q high]
  have cutEq := assemble_cut_mask seed .front keptCrystal
  rw [before,assemble_lower_settles k x h rightPin,after] at cutEq
  have live : NonemptyGrid spatial (assembleLeftCut k x 2) := ⟨0,0,h.leftGround⟩
  have cutLive : NonemptyGrid spatial (cut spatial seed .front) := cutEq.symm ▸ live
  have cutMade : SpatialMake (cut spatial seed .front) := .unary (.cut .front) seedMade cutLive
  have trimmedMade : SpatialMake (assembleLeftCut k x 2) := cutEq ▸ cutMade
  have free (z : Fin 4) (high : 2 ≤ z.val) : x z 0 ≠ .C := by
    rcases assemble_rows z with rfl | rfl | rfl | rfl
    · exact (show ¬ 2 ≤ (0 : Nat) by decide) high |>.elim
    · exact (show ¬ 2 ≤ (1 : Nat) by decide) high |>.elim
    · exact leftMiddle
    · rcases h.leftTop with eq | eq <;> simp [eq]
  exact assemble_append_left_tail k x h 2 (by decide) (by decide) free trimmedMade

/-- The left repair meets the low-band release branch at every positive width. -/
theorem stripEndRepair_left_make (k : Nat) (positive : 0 < k) : SpatialMake (stripEndRepair k true) := by
  let x := stripEndRepair k true
  have old := badStrip_is_stripHalf k positive
  obtain ⟨_,confined,grounded,agree⟩ := stripEndRepair_geometry k positive true
  have off (z : Fin 4) (q : Fin (stripConfig k).n) (different : q ≠ 0) : x z q = badStrip k z q := agree z q different
  have innerNotZero (i : Fin k) : stripInner k i ≠ 0 := fun eq => by
    have value := congrArg Fin.val eq; change i.val+1 = 0 at value; omega
  have rightNotZero : stripRight k ≠ 0 := fun eq => by
    have value := congrArg Fin.val eq; change k+1 = 0 at value; omega
  have Anew : A x := by
    intro q
    by_cases left : q = 0
    · subst q; change admissible [.N,.N,.empty,.empty] = true; decide
    · have profile : (fun z => x z q) = fun z => badStrip k z q := funext fun z => off z q left
      exact profile.symm ▸ old.admissible q
  have half : StripHalf k x := by
    refine ⟨positive,Anew,grounded_stable _ grounded,confined,?_,Or.inl rfl,Or.inl rfl,?_,?_,?_,?_,?_,?_⟩
    · exact Role.noConfusion
    · intro i; rw [off _ _ (innerNotZero i)]; exact old.innerGround i
    · intro i; rw [off _ _ (innerNotZero i)]; exact old.innerLow i
    · intro i; rw [off _ _ (innerNotZero i)]; exact old.innerTop i
    · intro z; rw [off _ _ rightNotZero]; exact old.rightFull z
    · rw [off _ _ rightNotZero]; exact old.rightLow
    · rw [off _ _ rightNotZero]; exact old.rightTop
  have rightPin : x 2 (stripRight k) = .P := by
    rw [off _ _ rightNotZero]
    change (if k+1 = 0 then Role.empty else if k+1 = k+1 then .P else if k+1 < k+1 then .empty else .empty) = .P
    simp
  exact strip_make_lower_drop k x half rfl Role.noConfusion rightPin

/-- Either end repair is manufacturable at the original width. -/
theorem stripEndRepair_make (k : Nat) (positive : 0 < k) (repairLeft : Bool) :
    SpatialMake (stripEndRepair k repairLeft) := by
  cases repairLeft
  · exact stripEndRepair_right_make k positive
  · exact stripEndRepair_left_make k positive

/-- A proper interval of the obstruction always has a grounded, manufacturable same-width completion. -/
theorem fixed_window_inadequate (k : Nat) (positive : 0 < k) :
    ¬ SpatialMake (badStrip k) ∧
    ∀ lo hi : Nat, lo ≤ hi → hi ≤ k+1 → (0 < lo ∨ hi < k+1) →
      ∃ x : Skeleton (stripConfig k), NonemptyGrid spatial x ∧
        (∀ z q, k+2 ≤ q.val → x z q = .empty) ∧ G x ∧ SpatialMake x ∧
        ∀ z q, lo ≤ q.val → q.val ≤ hi → x z q = badStrip k z q :=
  fixed_window_inadequate_of_end_repairs k positive (stripEndRepair_make k positive)
private def assembleTopLeft (k : Nat) (x : Skeleton (stripConfig k)) : Fin 4 → Role :=
  stripColumn4 (x 0 0) (x 1 0) (if x 2 0 = .N then .N else .C) .C

private theorem assemble_top_make (k : Nat) (x : Skeleton (stripConfig k)) (h : StripHalf k x)
    (branch : StripTopHelper k x) :
    let y := assembleBack k (stripColumn4 .N .N .N .C) (assembleTopLeft k x) x
    SpatialMake y ∧ G y := by
  dsimp only
  let outer := stripColumn4 .N .N .N .C
  let left := assembleTopLeft k x
  let y := assembleBack k outer left x
  change SpatialMake y ∧ G y
  have solid : AssembleSolid left := by
    intro z pos live
    rcases assemble_rows z with rfl | rfl | rfl | rfl
    · exact (show ¬ 0 < (0 : Nat) by decide) pos |>.elim
    · exact h.leftGround
    · change x 1 0 ≠ .empty; rcases h.leftLow with eq | eq <;> simp [eq]
    · change (if x 2 0 = .N then Role.N else .C) ≠ .empty; split <;> decide
  have good : admissible ((List.finRange 4).map left) = true := by
    change admissible [x 0 0, x 1 0, if x 2 0 = .N then .N else .C, .C] = true
    by_cases normal : x 2 0 = .N
    · rw [ite_eq_left normal]
      rcases h.leftLow with eq | eq <;> rw [eq] <;>
        cases v : x 0 0 <;> first | decide | exact (h.leftGround v).elim
    · rw [ite_eq_right normal,(branch.2.resolve_left normal).1]
      cases v : x 0 0 <;> first | decide | exact (h.leftGround v).elim
  have conf (z : Fin 4) (q : Fin (stripConfig k).n) (front : q.val < k+2) : y z q = .empty := by simp [y,assembleBack,front]
  have readHead (z : Fin 4) : y z (assembleHead k) = outer z := by simp [y,assembleBack,assembleHead,assembleQ]
  have readLeft (q : Fin (stripConfig k).n) (same : q.val = k+3) (z : Fin 4) : y z q = left z := by
    simp [y,assembleBack,same]
  have readInner (q : Fin (stripConfig k).n) (later : k+3 < q.val) :
      ∃ i : Fin k, ∀ z, y z q = x z (stripInner k i) := by
    let r : Fin (stripConfig k).n := ⟨q.val-(k+3),Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.isLt⟩
    have fit : q.val < 2*(k+2) := q.isLt
    obtain ⟨i,eq⟩ := assemble_inner_index k r (by change 0 < q.val-(k+3); omega) (by change q.val-(k+3) < k+1; omega)
    refine ⟨i,fun z => ?_⟩
    have reads : y z q = x z r := by simp [y,assembleBack,show ¬ q.val < k+2 by omega,
      show q.val ≠ k+2 by omega,show q.val ≠ k+3 by omega,r]
    rw [reads,eq]
  have bands (q : Fin (stripConfig k).n) (back : k+2 ≤ q.val) :
      (y 1 q = .N ∨ y 1 q = .C) ∧ (y 3 q = .N ∨ y 3 q = .C) := by
    by_cases start : q.val = k+2
    · rw [show q = assembleHead k from Fin.ext start,readHead,readHead]; exact ⟨Or.inl rfl,Or.inr rfl⟩
    · by_cases next : q.val = k+3
      · rw [readLeft q next,readLeft q next]; exact ⟨h.leftLow,Or.inr rfl⟩
      · obtain ⟨i,reads⟩ := readInner q (by omega)
        rw [reads,reads]; exact ⟨Or.inl (h.innerLow i),h.innerTop i⟩
  have support : AssembleBackSupport k y := by
    intro z q pos live
    by_cases front : q.val < k+2
    · exact (live (conf z q front)).elim
    · by_cases start : q.val = k+2
      · left; rw [show q = assembleHead k from Fin.ext start,readHead]
        rcases assemble_rows z with rfl | rfl | rfl | rfl <;> first | exact (show ¬ 0 < (0 : Nat) by decide) pos |>.elim | exact Role.noConfusion
      · have prev : k+2 ≤ (assemblePrev q).val := by change k+2 ≤ q.val-1; omega
        rcases assemble_rows z with rfl | rfl | rfl | rfl
        · exact (show ¬ 0 < (0 : Nat) by decide) pos |>.elim
        · exact Or.inr ⟨by omega,(bands q (by omega)).1,(bands _ prev).1⟩
        · left; change y 1 q ≠ .empty; rcases (bands q (by omega)).1 with eq | eq <;> simp [eq]
        · exact Or.inr ⟨by omega,(bands q (by omega)).2,(bands _ prev).2⟩
  refine ⟨assemble_peel_right k y conf (by rw [readHead]; exact Role.noConfusion) support ?_,assemble_back_grounded k y conf support⟩
  intro q back
  by_cases start : q.val = k+2
  · rw [show q = assembleHead k from Fin.ext start,show (fun z => y z (assembleHead k)) = outer from funext readHead]
    exact assemble_donor k h.positive _ true outer (by decide) (Or.inr (by decide))
  · by_cases next : q.val = k+3
    · rw [show (fun z => y z q) = left from funext (readLeft q next)]
      exact assemble_donor k h.positive q true left good (Or.inr solid)
    · obtain ⟨i,reads⟩ := readInner q (by omega)
      rw [show (fun z => y z q) = fun z => x z (stripInner k i) from funext reads]
      have notPin : x 3 (stripInner k i) ≠ .P := by rcases h.innerTop i with eq | eq <;> simp [eq]
      exact assemble_donor k h.positive q true _ (h.admissible _) (Or.inl ⟨h.innerGround i,notPin⟩)

private theorem assemble_cut_one_group {c : Config} (x : Skeleton c) (g : Group c.n)
    (marked : Site c.n → Bool) (group : g ∈ fusionGroups (Grid.raw .empty x) c.H)
    (member : ∀ p, p ∈ g ↔ marked p = true) (lost : ∃ p ∈ g, Side.front.keeps p.q = false)
    (outside : ∀ p, Grid.raw .empty x p = .C → Side.front.keeps p.q = false → p ∈ g) :
    cut spatial x .front = spatialF (fun z q => if Side.front.keeps q && !marked ⟨z.val,q⟩ then x z q else .empty) := by
  let raw := Grid.raw .empty x
  let clipped : Raw c.n Role := fun p => if Side.front.keeps p.q then raw p else .empty
  let hit := (fusionGroups raw c.H).filter (fun f => f.any (fun p => clipped p == .empty))
  have hitG : g ∈ hit := by
    obtain ⟨p,inside,gone⟩ := lost
    exact List.mem_filter.mpr ⟨group,List.any_eq_true.mpr ⟨p,inside,by simp [clipped,gone]⟩⟩
  have onlyG (f : Group c.n) (found : f ∈ hit) : f = g := by
    obtain ⟨inside,test⟩ := List.mem_filter.mp found
    obtain ⟨p,pIn,lack⟩ := List.any_eq_true.mp test
    have crystal := fusionGroups_sites_crystal raw c.H inside pIn
    have out : Side.front.keeps p.q = false := by cases kept : Side.front.keeps p.q <;> simp [clipped,kept,crystal] at lack ⊢
    let domain := (sites c.n c.H).filter fun p => raw p == .C
    obtain ⟨a,_,eqA⟩ := components_seed domain (fused raw) inside
    obtain ⟨b,_,eqB⟩ := components_seed domain (fused raw) group
    rw [eqA,eqB]
    exact component_eq_of_shared domain (fused raw) (fun a b ab => fused_symmetric raw a b ▸ ab)
      (eqA ▸ pIn) (eqB ▸ outside p crystal out)
  have deletes (p : Site c.n) : hit.any (·.contains p) = true ↔ marked p = true := by
    constructor
    · intro found
      obtain ⟨f,inHit,inF⟩ := List.any_eq_true.mp found
      rw [onlyG f inHit] at inF
      exact (member p).mp (by simpa using inF)
    · intro yes
      exact List.any_eq_true.mpr ⟨g,hitG,by simpa using (member p).mpr yes⟩
  have eq : removeBroken clipped (fusionGroups raw c.H) = Grid.raw .empty
      (fun z q => if Side.front.keeps q && !marked ⟨z.val,q⟩ then x z q else .empty) := by
    funext p
    change (if hit.any (·.contains p) then Role.empty else clipped p) = _
    have tag : hit.any (·.contains p) = marked p := Bool.eq_iff_iff.mpr (deletes p)
    rw [tag]
    by_cases fit : p.z < c.H <;> cases keep : Side.front.keeps p.q <;> cases m : marked p <;>
      simp [clipped,raw,Grid.raw,fit,keep,m,show (⟨p.z,p.q⟩ : Site c.n) = p by cases p; rfl]
  change collapse c .empty id clipped c.H (fusionGroups raw c.H) = _
  rw [collapse_spatial_prepared,eq]
  rfl

private theorem assemble_adjacent_values (a b : Fin n) (h : ringAdjacent a b = true) :
    a.val+1 = b.val ∨ b.val+1 = a.val ∨ (a.val+1 = n ∧ b.val = 0) ∨ (b.val+1 = n ∧ a.val = 0) := by
  have step (a b : Fin n) (eq : (a.val+1)%n = b.val) : a.val+1 = b.val ∨ (a.val+1 = n ∧ b.val = 0) := by
    have bound := a.isLt
    by_cases wraps : a.val+1 = n
    · right; exact ⟨wraps,by simpa [wraps] using eq.symm⟩
    · left; simpa [Nat.mod_eq_of_lt (show a.val+1 < n by omega)] using eq
  rcases Bool.or_eq_true_iff.mp h with right | left
  · rcases step a b (beq_iff_eq.mp right) with go | wrap
    · exact Or.inl go
    · exact Or.inr (Or.inr (Or.inl wrap))
  · rcases step b a (beq_iff_eq.mp left) with go | wrap
    · exact Or.inr (Or.inl go)
    · exact Or.inr (Or.inr (Or.inr wrap))

/-- The exterior top crystal removes the sacrificial run while the first ordinary top cell guards the retained band. -/
theorem strip_make_top_helper (k : Nat) (x : Skeleton (stripConfig k)) (h : StripHalf k x)
    (branch : StripTopHelper k x) : SpatialMake x := by
  by_cases internal : ∃ i, x 2 (stripInner k i) ≠ .empty
  · exact strip_make_internal_support k x h internal
  have gap (i : Fin k) : x 2 (stripInner k i) = .empty := Classical.byContradiction (fun live => internal ⟨i,live⟩)
  let E := assembleOuter k
  let outer := stripColumn4 .N .N .N .C
  let left := assembleTopLeft k x
  let seed : Skeleton (stripConfig k) := fun z q => if q = stripRight k then x z q else assembleBeforeRight k outer left x z q
  let raw := Grid.raw .empty seed
  let marked (p : Site (stripConfig k).n) := decide ((p.q = E ∧ p.z = 3) ∨
    (p.q = 0 ∧ (p.z = 3 ∨ (p.z = 2 ∧ x 2 0 ≠ .N))))
  have eVal : E.val = 2*(k+2)-1 := rfl
  have eFar : k+2 ≤ E.val := by rw [eVal]; omega
  have eNotZero : E ≠ 0 := fun eq => by have values := congrArg Fin.val eq; change E.val = 0 at values; omega
  have zeroNotRight : (0 : Fin (stripConfig k).n) ≠ stripRight k := fun eq => by
    have v := congrArg Fin.val eq; change 0=k+1 at v; omega
  have readLeft (z : Fin 4) : raw ⟨z.val,0⟩ = left z := by simp [raw,Grid.raw,z.isLt,seed,assembleBeforeRight,zeroNotRight]
  have readOut (z : Fin 4) (q : Fin (stripConfig k).n) (out : k+2 ≤ q.val) :
      raw ⟨z.val,q⟩ = if q = E then outer z else .empty := by
    have r : q ≠ stripRight k := fun eq => by subst q; change k+2 ≤ k+1 at out; omega
    have zero : q ≠ 0 := fun eq => by subst q; change k+2 ≤ 0 at out; omega
    have last : q.val+1 = 2*(k+2) ↔ q = E := ⟨fun eq => Fin.ext (by omega),fun eq => by subst q; omega⟩
    simp [raw,Grid.raw,z.isLt,seed,assembleBeforeRight,r,zero,show ¬ q.val < k+1 by omega,last]
  have edgeOut (p : Site (stripConfig k).n) (C : raw p = .C) (out : k+2 ≤ p.q.val) : p = ⟨3,E⟩ := by
    obtain ⟨z,q⟩ := p
    have fit : z < 4 := by
      by_cases zIn : z < 4
      · exact zIn
      · simp [raw,Grid.raw,zIn] at C
    change raw ⟨(⟨z,fit⟩ : Fin 4).val,q⟩ = .C at C
    rw [readOut _ _ out] at C
    by_cases hit : q = E
    · subst q
      rw [ite_eq_left rfl] at C
      rcases assemble_rows ⟨z,fit⟩ with eq | eq | eq | eq <;> simp [outer,stripColumn4,eq] at C
      exact congrArg (fun r : Fin 4 => (⟨r.val,E⟩ : Site (stripConfig k).n)) eq
    · rw [ite_eq_right hit] at C; exact Role.noConfusion C
  have atOne (z : Fin 4) (zCases : z = 2 ∨ z = 3) : raw ⟨z.val,1⟩ ≠ .C := by
    let i : Fin k := ⟨0,h.positive⟩
    have iEq : stripInner k i = 1 := Fin.ext rfl
    have r : (1 : Fin (stripConfig k).n) ≠ stripRight k := fun eq => by
      have v := congrArg Fin.val eq; change 1=k+1 at v; have := h.positive; omega
    have read : seed z 1 = x z 1 := by
      have nz : (1 : Fin (stripConfig k).n) ≠ 0 := fun eq => Nat.noConfusion (congrArg Fin.val eq : 1=0)
      simp [seed,assembleBeforeRight,r,nz,h.positive]
    change Grid.raw .empty seed ⟨z.val,1⟩ ≠ .C
    rw [show Grid.raw .empty seed ⟨z.val,1⟩ = seed z 1 by simp [Grid.raw,z.isLt],read]
    rcases zCases with rfl | rfl
    · have ground := gap i; rw [iEq] at ground; simp [ground]
    · simp [branch.1]
  have topLeft : raw ⟨3,0⟩ = .C := readLeft 3
  have topOut : raw ⟨3,E⟩ = .C := by change raw ⟨(3:Fin 4).val,E⟩ = .C; rw [readOut 3 E eFar,ite_eq_left rfl]; rfl
  have leftSecond : raw ⟨2,0⟩ = if x 2 0 = .N then .N else .C := readLeft 2
  have leftOne : raw ⟨1,0⟩ = x 1 0 := readLeft 1
  have markClosed (p q : Site (stripConfig k).n) (yes : marked p = true) (edge : fused raw p q = true) : marked q = true := by
    have pCases := of_decide_eq_true yes
    have rQ : raw q = .C := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp edge).1).2
    have rP : raw p = .C := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp edge).1).1
    have adj := fused_connected raw p q edge
    simp [connected,rP,rQ,Bool.and_eq_true,Bool.or_eq_true] at adj
    obtain ⟨a,u⟩ := p
    obtain ⟨b,v⟩ := q
    change u = E ∧ a = 3 ∨ u = 0 ∧ (a = 3 ∨ a = 2 ∧ x 2 0 ≠ .N) at pCases
    change decide ((v = E ∧ b = 3) ∨ (v = 0 ∧ (b = 3 ∨ b = 2 ∧ x 2 0 ≠ .N))) = true
    apply decide_eq_true
    have fit : b < 4 := by
      by_cases inGrid : b < 4
      · exact inGrid
      · simp [raw,Grid.raw,inGrid] at rQ
    rcases adj with ⟨same,vertical⟩ | ⟨same,horizontal⟩
    · change u = v at same; subst v
      rcases pCases with ⟨rfl,rfl⟩ | ⟨rfl,rows⟩
      · have eq := edgeOut ⟨b,E⟩ rQ eFar; exact Or.inl ⟨rfl,congrArg Site.z eq⟩
      · change a+1=b ∨ b+1=a at vertical
        have sourceRow : a = 3 ∨ a = 2 := rows.imp id And.left
        have levels : b = 1 ∨ b = 2 ∨ b = 3 := by omega
        rcases levels with rfl | rfl | rfl
        · have aTwo : a=2 := by omega
          have N := (branch.2.resolve_left ((rows.resolve_left (by omega)).2)).1
          rw [leftOne,N] at rQ; exact Role.noConfusion rQ
        · have notN : x 2 0 ≠ .N := fun N => by rw [leftSecond,ite_eq_left N] at rQ; exact Role.noConfusion rQ
          exact Or.inr ⟨rfl,Or.inr ⟨rfl,notN⟩⟩
        · exact Or.inr ⟨rfl,Or.inl rfl⟩
    · change a = b at same; subst b
      have neighbors := assemble_adjacent_values u v horizontal
      have fitV : v.val < 2*(k+2) := v.isLt
      rcases pCases with ⟨rfl,rfl⟩ | ⟨rfl,rows⟩
      · by_cases zero : v = 0
        · exact Or.inr ⟨zero,Or.inl rfl⟩
        · have v0 : v.val ≠ 0 := fun eq => zero (Fin.ext eq)
          have out : k+2 ≤ v.val := by change E.val+1=v.val ∨ v.val+1=E.val ∨ _ at neighbors; omega
          have eq := edgeOut ⟨3,v⟩ rQ out; exact Or.inl ⟨congrArg Site.q eq,rfl⟩
      · have orientation : v = 1 ∨ v = E := by
          have vCases : v.val = 1 ∨ v.val = E.val := by
            rw [show (0 : Fin (stripConfig k).n).val = 0 from rfl] at neighbors
            omega
          exact vCases.imp (fun e => Fin.ext e) (fun e => Fin.ext e)
        rcases orientation with rfl | rfl
        · rcases rows with rfl | ⟨rfl,_⟩
          · exact (atOne 3 (Or.inr rfl) rQ).elim
          · exact (atOne 2 (Or.inl rfl) rQ).elim
        · have eq := edgeOut ⟨a,E⟩ rQ eFar; exact Or.inl ⟨rfl,congrArg Site.z eq⟩
  let domain := (sites (stripConfig k).n 4).filter (fun p => raw p == .C)
  have topIn : (⟨3,E⟩ : Site (stripConfig k).n) ∈ domain :=
    List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨3,by decide,List.mem_map.mpr ⟨E,List.mem_finRange _,rfl⟩⟩,by simp [topOut]⟩
  obtain ⟨g,hg,exterior⟩ := components_cover domain (fused raw) topIn
  have bond : ringAdjacent (0 : Fin (stripConfig k).n) E = true := by
    apply Bool.or_eq_true_iff.mpr; right; apply beq_iff_eq.mpr
    change (2*(k+2)-1+1)%(2*(k+2))=0; rw [show 2*(k+2)-1+1=2*(k+2) by omega,Nat.mod_self]
  have insideTop := fusionGroups_closed_at_edge raw 4 hg exterior (show 3<4 by decide)
    (show fused raw ⟨3,0⟩ ⟨3,E⟩ = true by simp [fused,connected,topLeft,topOut,bond])
  have markMem (p : Site (stripConfig k).n) : p ∈ g ↔ marked p = true := by
    constructor
    · intro inside
      obtain ⟨s,_,eq⟩ := components_seed domain (fused raw) hg
      have pp : ConnectedIn domain (fused raw) p s := by apply (reach_iff _ _ _ _).mp; rwa [eq] at inside
      have et : ConnectedIn domain (fused raw) ⟨3,E⟩ s := by apply (reach_iff _ _ _ _).mp; rwa [eq] at exterior
      have walk := connectedIn_trans pp (connectedIn_symm (fun a b e => fused_symmetric raw a b ▸ e) et)
      clear inside pp
      induction walk with
      | seed _ eq => rw [of_decide_eq_true eq]; simp [marked]
      | step _ edge _ ih => exact markClosed _ _ ih (fused_symmetric raw _ _ ▸ edge)
    · intro yes
      obtain ⟨z,q⟩ := p
      change decide ((q = E ∧ z = 3) ∨ (q = 0 ∧ (z = 3 ∨ z = 2 ∧ x 2 0 ≠ .N))) = true at yes
      rcases of_decide_eq_true yes with ⟨rfl,rfl⟩ | ⟨rfl,rfl | ⟨rfl,noN⟩⟩
      · exact exterior
      · exact insideTop
      · exact fusionGroups_closed_at_edge raw 4 hg insideTop (show 2<4 by decide)
          (by simp [fused,connected,leftSecond,topLeft,noN])
  have gone : Side.front.keeps E = false := Bool.eq_false_iff.mpr fun ok => (Nat.not_lt_of_ge eFar) ((assemble_front_keep k E).mp ok)
  have eqCut := assemble_cut_one_group seed g marked hg markMem ⟨⟨3,E⟩,exterior,gone⟩
    (fun p C out => edgeOut p C (Nat.le_of_not_gt fun front => Bool.noConfusion (out.symm.trans ((assemble_front_keep k _).mpr front))) ▸ exterior)
  let limit := if x 2 0 = .N then 3 else 2
  have limitLow : 2 ≤ limit := by dsimp [limit]; split <;> omega
  have masked : (fun z q => if Side.front.keeps q && !marked ⟨z.val,q⟩ then seed z q else .empty) = assembleLeftCut k x limit := by
    funext z q
    by_cases leftCol : q = 0
    · subst q
      have keep := (assemble_front_keep k (0 : Fin (stripConfig k).n)).mpr (by simp)
      by_cases normal : x 2 0 = .N <;> rcases assemble_rows z with rfl | rfl | rfl | rfl <;>
        simp [seed,assembleBeforeRight,zeroNotRight,keep,marked,Ne.symm eNotZero,left,assembleTopLeft,stripColumn4,assembleLeftCut,limit,normal]
    · by_cases front : q.val < k+2
      · have keep := (assemble_front_keep k q).mpr front
        have notE : q ≠ E := fun eq => by subst q; omega
        have stays : marked ⟨z.val,q⟩ = false := by simp [marked,notE,leftCol]
        simp only [keep,stays,Bool.not_false,Bool.and_self,ite_true,assembleLeftCut,leftCol,false_and,ite_false]
        by_cases right : q = stripRight k
        · simp [seed,right]
        · have inner : q.val < k+1 := by have ne : q.val ≠ k+1 := fun eq => right (Fin.ext eq); omega
          simp [seed,leftCol,right,inner,assembleBeforeRight]
      · have out : Side.front.keeps q = false := Bool.eq_false_iff.mpr fun yes => front ((assemble_front_keep k q).mp yes)
        simp [out,assembleLeftCut,leftCol,h.confined z q (by omega)]
  rw [masked,grounded_stable _ (assemble_left_cut_grounded k x h limit limitLow)] at eqCut
  obtain ⟨made,grounded⟩ := assemble_top_make k x h branch
  have seedMade : SpatialMake seed := assemble_placed_right k x h outer left x made grounded
  have live : NonemptyGrid spatial (assembleLeftCut k x limit) := ⟨0,0,by simpa [spatial,assembleLeftCut,show ¬ limit ≤ 0 by omega] using h.leftGround⟩
  have cutLive : NonemptyGrid spatial (cut spatial seed .front) := eqCut.symm ▸ live
  have cutMade : SpatialMake (cut spatial seed .front) := .unary (.cut .front) seedMade cutLive
  have free (z : Fin 4) (hi : limit ≤ z.val) : x z 0 ≠ .C := by
    rcases assemble_rows z with rfl | rfl | rfl | rfl
    · exact (show ¬ limit ≤ 0 by omega) hi |>.elim
    · exact (show ¬ limit ≤ 1 by omega) hi |>.elim
    · rcases branch.2 with normal | other
      · simp [normal]
      · exact other.2
    · rcases h.leftTop with eq | eq <;> simp [eq]
  exact assemble_append_left_tail k x h limit limitLow (by dsimp [limit]; split <;> omega) free (eqCut ▸ cutMade)

/-- Each constructive case of the strip criterion gives a manufacturing derivation at the native width. -/
theorem strip_four_sound (k : Nat) (x : Skeleton (stripConfig k)) (h : StripHalf k x)
    (branch : StripBranches k x ∨ StripTopHelper k x) : SpatialMake x := by
  rcases branch with (inner | ⟨top,wall⟩ | ⟨low,mid,pin⟩) | helper
  · exact strip_make_internal_support k x h inner
  · exact strip_make_ordinary_top k x h top wall
  · exact strip_make_lower_drop k x h low mid pin
  · exact strip_make_top_helper k x h helper

end TMAM
