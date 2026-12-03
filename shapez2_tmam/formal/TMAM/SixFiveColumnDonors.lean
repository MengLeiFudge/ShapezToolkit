import TMAM.SixFivePeel

namespace TMAM


local instance (priority := 2000) {n : Nat} (p : Fin n → Prop) [∀ i, Decidable (p i)] : Decidable (∀ i, p i) :=
  if good : (List.finRange n).all (fun i => decide (p i)) = true then
    isTrue (fun i => of_decide_eq_true (List.all_eq_true.mp good i (List.mem_finRange i)))
  else isFalse (fun h => good (List.all_eq_true.mpr (fun i _ => decide_eq_true (h i))))

private theorem rowsCD : ∀ z : Fin 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
private theorem colsCD : ∀ q : Fin 6, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by decide

private def prevCD (z : Fin 5) : Fin 5 := ⟨z.val-1, Nat.lt_of_le_of_lt (Nat.sub_le ..) z.isLt⟩
private def trimCD (c : Fin 5 → Role) (h : Nat) : Fin 5 → Role := fun z => if z.val < h then c z else .empty
private def wordCD (col : List Role) (z : Fin 5) : Role := col[z.val]?.getD .empty

private def pillarCD (_ : Fin 5) : Role := .N
private def blankCD (_ : Fin 5) : Role := .empty

private def ReadyCD (col helper : Fin 5 → Role) : Prop :=
  (∀ z, 0 < z.val → helper z ≠ .empty → helper (prevCD z) ≠ .empty) ∧
  (∀ z, 0 < z.val → col z ≠ .empty → col (prevCD z) ≠ .empty ∨ (col z ≠ .P ∧ helper z = .N))

private instance (col helper : Fin 5 → Role) : Decidable (ReadyCD col helper) :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem corner_groundedCD (col helper : Fin 5 → Role) (ready : ReadyCD col helper) :
    G (corner65 col helper) := by
  let raw := Grid.raw .empty (corner65 col helper)
  let Walk (z : Nat) (q : Fin 6) := Reaches (occupied raw 5) (supportWalk raw) (·.z == 0) ⟨z,q⟩
  have main (z : Nat) (fit : z < 5) : raw ⟨z,0⟩ = col ⟨z,fit⟩ := dite_eq_left fit
  have side (z : Nat) (fit : z < 5) : raw ⟨z,5⟩ = helper ⟨z,fit⟩ := dite_eq_left fit
  apply grounded_of_walks
  rintro ⟨z,q⟩ live
  change Walk z q
  induction z using Nat.strongRecOn generalizing q with
  | ind z ih =>
    obtain ⟨fit,filled⟩ := (occupied_iff raw 5 _).mp live
    change z < 5 at fit
    by_cases floor : z = 0
    · exact .seed live (by simp [floor])
    have before : z-1 < 5 := by omega
    have down (v : Fin 6) (p : (⟨z,v⟩ : Site 6) ∈ occupied raw 5) (stop : raw ⟨z-1,v⟩ ≠ .empty) : Walk z v := by
      exact .step p (by simp [supportWalk,lowerStep,show z-1+1=z by omega])
        (ih _ (by omega) v ((occupied_iff _ _ _).mpr ⟨before,stop⟩))
    have helperWalk (p : (⟨z,5⟩ : Site 6) ∈ occupied raw 5) (nonempty : helper ⟨z,fit⟩ ≠ .empty) : Walk z 5 := by
      apply down 5 p
      rw [side (z-1) before]
      exact ready.1 ⟨z,fit⟩ (by change 0 < z; omega) nonempty
    rcases colsCD q with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain lower | ⟨noPin,onSide⟩ := ready.2 ⟨z,fit⟩ (by change 0 < z; omega)
        (fun e => filled ((main z fit).trans e))
      · apply down 0 live
        rwa [main (z-1) before]
      have n : raw ⟨z,5⟩ = .N := (side z fit).trans onSide
      have np : raw ⟨z,0⟩ ≠ .P := fun e => noPin ((main z fit).symm.trans e)
      exact .step live (by simp [supportWalk,connected,filled,np,n,show ringAdjacent (0 : Fin 6) 5 = true by decide])
        (helperWalk ((occupied_iff _ _ _).mpr ⟨fit,by simp [n]⟩) (by simp [onSide]))
    · exact (filled (dite_eq_left fit)).elim
    · exact (filled (dite_eq_left fit)).elim
    · exact (filled (dite_eq_left fit)).elim
    · exact (filled (dite_eq_left fit)).elim
    · exact helperWalk live (fun e => filled ((side z fit).trans e))

private theorem rotateCD {x : Skeleton sixFive} (made : SpatialMake x) (k : Nat) : SpatialMake (rotate x k) := by
  apply MakeWith.unary (.rotate k) made
  obtain ⟨z,q,live⟩ := made_nonempty made
  refine ⟨z,turnCol q k,?_⟩
  change x z (unturnCol (turnCol q k) k) ≠ .empty
  rwa [unturn_turn]

private def PackedCD (col : Fin 5 → Role) (h : Nat) : Prop := ∀ z, col z ≠ .empty ↔ z.val < h
private def loneCD (col : Fin 5 → Role) : Skeleton sixFive := stripSingle 0 col

private theorem packedCD_grounded (col : Fin 5 → Role) (h : Nat) (packed : PackedCD col h) : G (loneCD col) := by
  apply solid_columns_grounded
  intro z q _ live
  by_cases main : q = 0
  · subst q
    have low := (packed z).mp live
    exact (packed (prevCD z)).mpr (by change z.val - 1 < h; omega)
  · exact (live (ite_eq_right main)).elim

private def stockCD (col : Fin 5 → Role) (h : Nat) (slots : Fin 6 → Bool) : Skeleton sixFive :=
  fun z q => if z.val < h then if slots q then col z else .N else .empty

private theorem stockCD_made (col : Fin 5 → Role) (h : Nat) (pos : 0 < h) (fits : h ≤ 5)
    (slots : Fin 6 → Bool) (nc : ∀ z, z.val < h → col z = .N ∨ col z = .C) :
    SpatialMake (stockCD col h slots) := by
  apply strip_make_rectangular _ ⟨h-1,by change h-1 < 5; omega⟩
  · intro z q low
    have inside : z.val < h := by change z.val ≤ h-1 at low; omega
    simp only [stockCD,inside,ite_true]
    split
    · exact nc z inside
    · exact Or.inl rfl
  · intro z q high
    exact ite_eq_right (by change h-1 < z.val at high; omega)

private theorem packed_stockCD (col : Fin 5 → Role) (h : Nat) (pos : 0 < h) (fits : h ≤ 5)
    (nc : ∀ z, z.val < h → col z = .N ∨ col z = .C) (above : ∀ z, h ≤ z.val → col z = .empty) :
    SpatialMake (loneCD col) := by
  let stock := stockCD col h (· == 0)
  let first := stripWindowMask stock 0
  have packed : PackedCD col h := by
    intro z
    by_cases low : z.val < h
    · rcases nc z low with e | e <;> simp [e,low]
    · simp [above z (by omega),low]
  have ground : G first := by
    apply solid_columns_grounded
    intro z q _ live
    rcases colsCD q with rfl | rfl | rfl | rfl | rfl | rfl
    · change (if z.val < h then col z else .empty) ≠ .empty at live
      change (if z.val-1 < h then col (prevCD z) else .empty) ≠ .empty
      split at live
      · rw [ite_eq_left (by omega)]
        exact (packed _).mpr (by change z.val-1 < h; omega)
      · exact (live rfl).elim
    · change (if z.val < h then Role.N else .empty) ≠ .empty at live
      change (if z.val-1 < h then Role.N else .empty) ≠ .empty
      split at live
      · simp [show z.val-1 < h by omega]
      · exact (live rfl).elim
    · change (if z.val < h then Role.N else .empty) ≠ .empty at live
      change (if z.val-1 < h then Role.N else .empty) ≠ .empty
      split at live
      · simp [show z.val-1 < h by omega]
      · exact (live rfl).elim
    all_goals exact (live rfl).elim
  have keeps (z : Fin 5) (q : Fin 6) (c : stock z q = .C) : q = 0 := by
    by_cases main : q = 0
    · exact main
    · simp only [stock,stockCD,beq_iff_eq,main,ite_false] at c
      split at c <;> cases c
  have live : first 0 0 ≠ .empty := by
    change (if 0 < h then col 0 else .empty) ≠ .empty
    rw [ite_eq_left pos]
    exact (packed 0).mpr pos
  have firstMade := strip_make_window_mask stock 0 (stockCD_made col h pos fits _ nc)
    (fun z q c => keeps z q c ▸ rfl) (grounded_stable _ ground) ⟨0,0,live⟩
  have eq : stripWindowMask first 4 = loneCD col := by
    funext z q
    rcases colsCD q with rfl | rfl | rfl | rfl | rfl | rfl
    · change (if z.val < h then col z else .empty) = col z
      by_cases low : z.val < h
      · rw [ite_eq_left low]
      · rw [ite_eq_right low,above z (by omega)]
    all_goals rfl
  have kept (z : Fin 5) (q : Fin 6) (c : first z q = .C) : stripWindowKeeps (c := sixFive) 4 q = true := by
    change (if stripWindowKeeps (c := sixFive) 0 q then stock z q else .empty) = .C at c
    split at c
    · exact keeps z q c ▸ rfl
    · cases c
  exact eq ▸ strip_make_window_mask first 4 firstMade kept
    (eq.symm ▸ grounded_stable _ (packedCD_grounded col h packed))
    (eq.symm ▸ (show NonemptyGrid spatial (loneCD col) from ⟨0,0,(packed 0).mpr pos⟩))

private def pinProfileCD (col : Fin 5 → Role) (p : Nat) (z : Fin 5) : Role :=
  if z.val < p then .P else col ⟨z.val-p,Nat.lt_of_le_of_lt (Nat.sub_le ..) z.isLt⟩

private theorem pinCD_eq (col : Fin 5 → Role) (h : Nat) (pos : 0 < h) (fits : h < 5)
    (packed : PackedCD col h) : pin spatial (loneCD col) = loneCD (pinProfileCD col 1) := by
  let D := loneCD col
  let T := loneCD (pinProfileCD col 1)
  let raw := Grid.raw .empty D
  have last : col 4 = .empty := by
    cases eq : col 4
    · rfl
    all_goals have low := (packed 4).mp (by simp [eq]); change 4 < h at low; omega
  have intact : pinBroken sixFive raw = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro g member
    obtain ⟨⟨z,q⟩,hp,row⟩ := List.any_eq_true.mp (List.mem_filter.mp member).2
    have top : z = 4 := beq_iff_eq.mp row
    have c := fusionGroups_sites_crystal raw 5 (List.mem_filter.mp member).1 hp
    subst z
    simp [raw,D,Grid.raw,loneCD,stripSingle,last] at c
  have input : pinInput spatial D = Grid.raw .empty T := by
    funext ⟨z,q⟩
    cases z with
    | zero =>
      have foot := (packed 0).mpr pos
      by_cases focus : q = 0 <;> simp [D,T,loneCD,stripSingle,pinInput,Grid.raw,spatial,focus,foot,pinProfileCD]
    | succ z =>
      change (if z < 4 && !((pinBroken sixFive raw).any (·.contains ⟨z,q⟩)) then raw ⟨z,q⟩ else .empty) = _
      rw [intact]
      by_cases room : z+1 < 5
      · simp [D,T,raw,Grid.raw,loneCD,stripSingle,pinProfileCD,room,show z<5 by omega,show z<4 by omega]
      · simp [Grid.raw,room,show ¬z<4 by omega]
  have packedT : PackedCD (pinProfileCD col 1) (h+1) := by
    intro z
    by_cases floor : z.val < 1
    · simp [pinProfileCD,floor,show z.val < h+1 by omega]
    · simp only [pinProfileCD,floor,ite_false]
      rw [packed _]
      change z.val - 1 < h ↔ z.val < h + 1
      omega
  change collapse sixFive .empty id (pinInput spatial D) 5 [] = T
  rw [input]
  exact grounded_stable _ (packedCD_grounded _ _ packedT)

private theorem pinned_stockCD (col : Fin 5 → Role) (h p : Nat) (pos : 0 < h) (fits : h+p ≤ 5)
    (nc : ∀ z, z.val < h → col z = .N ∨ col z = .C) (above : ∀ z, h ≤ z.val → col z = .empty) :
    SpatialMake (loneCD (pinProfileCD col p)) := by
  have packed (z : Fin 5) : col z ≠ .empty ↔ z.val < h := by
    by_cases low : z.val < h
    · rcases nc z low with e | e <;> simp [low,e]
    · simp [low,above z (by omega)]
  induction p with
  | zero => exact packed_stockCD col h pos (by omega) nc above
  | succ p ih =>
    have before : PackedCD (pinProfileCD col p) (h+p) := by
      intro z
      by_cases low : z.val < p
      · simp [pinProfileCD,low,show z.val < h+p by omega]
      · simp only [pinProfileCD,low,ite_false,packed]
        change z.val-p < h ↔ z.val < h+p
        omega
    have once := pinCD_eq _ (h+p) (by omega) (by omega) before
    have same : pinProfileCD (pinProfileCD col p) 1 = pinProfileCD col (p+1) := by
      funext z
      by_cases floor : z.val < 1
      · simp [pinProfileCD,floor,show z.val < p+1 by omega]
      · by_cases low : z.val < p+1
        · simp [pinProfileCD,floor,low,show z.val-1 < p by omega]
        · simp [pinProfileCD,floor,low,show ¬z.val-1<p by omega,Nat.sub_sub,Nat.add_comm]
    rw [same] at once
    have live : NonemptyGrid spatial (pin spatial (loneCD (pinProfileCD col p))) := by
      rw [once]
      refine ⟨0,0,?_⟩
      change pinProfileCD col (p+1) 0 ≠ .empty
      unfold pinProfileCD
      rw [ite_eq_left (by omega)]
      exact Role.noConfusion
    exact once ▸ MakeWith.unary (x := loneCD (pinProfileCD col p)) .pin (ih (by omega)) live

private theorem packed_wordCD (col : List Role) (p h : Nat) (pos : 0 < h) (fits : p+h ≤ 5)
    (ready : ∀ z : Fin 5, p ≤ z.val → z.val < p+h → wordCD col z = .N ∨ wordCD col z = .C)
    (lower : ∀ z : Fin 5, z.val < p → wordCD col z = .P)
    (above : ∀ z : Fin 5, p+h ≤ z.val → wordCD col z = .empty) : SpatialMake (loneCD (wordCD col)) := by
  let shifted (z : Fin 5) : Role := if hz : z.val+p < p+h then wordCD col ⟨z.val+p,by omega⟩ else .empty
  have made := pinned_stockCD shifted h p pos (by omega) (by
    intro z low
    rw [show shifted z = wordCD col ⟨z.val+p,by omega⟩ from dite_eq_left (by omega)]
    exact ready _ (by change p ≤ z.val+p; omega) (by change z.val+p < p+h; omega))
    (fun z high => dite_eq_right (by omega))
  have same : pinProfileCD shifted p = wordCD col := by
    funext z
    by_cases low : z.val < p
    · exact (ite_eq_left low).trans (lower z low).symm
    · by_cases top : z.val < p+h
      · have inside : z.val-p+p < p+h := by omega
        have eq : (⟨z.val-p+p,by omega⟩ : Fin 5) = z := Fin.ext (by change z.val-p+p = z.val; omega)
        simp [pinProfileCD,low,shifted,inside,eq]
      · simp [pinProfileCD,low,shifted,show ¬z.val-p+p < p+h by omega,above z (by omega)]
  exact same ▸ made

private def startsWithPinsCD (word : List Role) : Nat := (word.takeWhile (· == .P)).length

private def TightWordCD (word : List Role) : Prop :=
  let p := startsWithPinsCD word
  p < word.length ∧ word.length ≤ 5 ∧
    (∀ z : Fin 5, z.val < p → wordCD word z = .P) ∧
    (∀ z : Fin 5, p ≤ z.val → z.val < word.length → wordCD word z = .N ∨ wordCD word z = .C) ∧
    (∀ z : Fin 5, word.length ≤ z.val → wordCD word z = .empty)

private instance (word : List Role) : Decidable (TightWordCD word) :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem tightWordCD_made (word : List Role) (tight : TightWordCD word) : SpatialMake (loneCD (wordCD word)) := by
  let p := startsWithPinsCD word
  obtain ⟨less, fits, pins, core, above⟩ := tight
  change p < word.length at less
  have len : p + (word.length-p) = word.length := by omega
  apply packed_wordCD word p (word.length-p) (by omega) (by omega)
  · simpa [len] using core
  · exact pins
  · simpa [len] using above

private theorem tightWordCD_packed (word : List Role) (tight : TightWordCD word) : PackedCD (wordCD word) word.length := by
  obtain ⟨_, _, pins, body, above⟩ := tight
  intro z
  by_cases fit : z.val < word.length
  · by_cases base : z.val < startsWithPinsCD word
    · simp [fit,pins z base]
    · rcases body z (Nat.le_of_not_gt base) fit with e | e <;> simp [fit,e]
  · simp [fit,above z (Nat.le_of_not_gt fit)]

private theorem tightWordCD_grounded (word : List Role) (tight : TightWordCD word) : G (loneCD (wordCD word)) :=
  packedCD_grounded _ _ (tightWordCD_packed word tight)

private theorem freeCornerCD (col helper : Fin 5 → Role) (colFree : ∀ z, col z ≠ .C)
    (helperFree : ∀ z, helper z ≠ .C) (grounded : G (corner65 col helper)) (foot : helper 0 ≠ .empty) :
    SpatialMake (corner65 col helper) := by
  apply crystal_free_make_of_grounded _ grounded _ ⟨0,5,foot⟩
  intro z q
  rcases colsCD q with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact colFree z | exact helperFree z | exact Role.noConfusion

private theorem attachCD (word : List Role) (tight : TightWordCD word) (helper : Fin 5 → Role)
    (sideReady : ReadyCD blankCD helper) (sideFree : ∀ z, helper z ≠ .C) (foot : helper 0 ≠ .empty) :
    SpatialMake (corner65 (wordCD word) helper) := by
  let other := corner65 blankCD helper
  have ground := corner_groundedCD blankCD helper sideReady
  have merged := strip_make_merge_stable (loneCD (wordCD word)) other (tightWordCD_made word tight)
    (freeCornerCD _ _ (fun _ => Role.noConfusion) sideFree ground foot)
    (grounded_stable _ (tightWordCD_grounded word tight)) (grounded_stable _ ground)
    (by intro z q h; rcases colsCD q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | cases h)
    (by intro z q h; rcases colsCD q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | cases h)
  have eq : mergeHalves (loneCD (wordCD word)) other = corner65 (wordCD word) helper := by
    funext z q; rcases colsCD q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  exact eq ▸ merged

private def triggerCD (col : Fin 5 → Role) : Skeleton sixFive := fun z q =>
  if q = 3 ∨ q = 4 then col z else if q = 5 then .N else .empty

private theorem triggerCD_made (col : Fin 5 → Role) (nc : ∀ z, col z = .N ∨ col z = .C) :
    Stable (triggerCD col) ∧ SpatialMake (triggerCD col) := by
  let stock := stockCD col 5 (fun q => q == 3 || q == 4)
  have eq : stripWindowMask stock 3 = triggerCD col := by
    funext z q
    have fit : z.val < 5 := z.isLt
    rcases colsCD q with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · change (if z.val < 5 then col z else .empty) = col z; rw [ite_eq_left fit]
    · change (if z.val < 5 then col z else .empty) = col z; rw [ite_eq_left fit]
    · change (if z.val < 5 then Role.N else .empty) = .N; rw [ite_eq_left fit]
  have fixed : Stable (triggerCD col) := grounded_stable _ (solid_columns_grounded _ (by
    intro z q _ live
    rcases colsCD q with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (live rfl).elim
    · exact (live rfl).elim
    · exact (live rfl).elim
    · change col (prevCD z) ≠ .empty; rcases nc (prevCD z) with e | e <;> simp [e]
    · change col (prevCD z) ≠ .empty; rcases nc (prevCD z) with e | e <;> simp [e]
    · exact Role.noConfusion))
  have keep (z : Fin 5) (q : Fin 6) (crystal : stock z q = .C) : stripWindowKeeps (c := sixFive) 3 q = true := by
    rcases colsCD q with rfl | rfl | rfl | rfl | rfl | rfl <;> try rfl
    all_goals
      change (if z.val < 5 then Role.N else .empty) = .C at crystal
      split at crystal <;> cases crystal
  have live : NonemptyGrid spatial (stripWindowMask stock 3) := eq.symm ▸
    (show NonemptyGrid spatial (triggerCD col) from ⟨0,5,Role.noConfusion⟩)
  exact ⟨fixed, eq ▸ strip_make_window_mask stock 3 (stockCD_made col 5 (by decide) (by decide) _
    (fun z _ => nc z)) keep (eq.symm ▸ fixed) live⟩

private def layoutCD (helper main residue : Fin 5 → Role) : Skeleton sixFive := fun z q =>
  if q = 0 then helper z else if q = 1 then main z else if q = 2 then residue z else .empty

private def fullReleaseCD (stock helper trigger : Fin 5 → Role) : Skeleton sixFive := fun z q =>
  if q = 0 then helper z else if q = 1 then stock z else if q = 2 ∨ q = 3 then trigger z else
    if q = 4 then .N else .empty

private theorem releaseCD_made (col stock helper trigger residue : Fin 5 → Role)
    (mainMade : SpatialMake (corner65 stock helper)) (mainFixed : Stable (corner65 stock helper))
    (nc : ∀ z, trigger z = .N ∨ trigger z = .C)
    (cutEq : cut spatial (fullReleaseCD stock helper trigger) .front = layoutCD helper col residue)
    (residueFree : ∀ z, residue z ≠ .C) (cornerFixed : Stable (corner65 col helper)) (foot : helper 0 ≠ .empty) :
    SpatialMake (corner65 col helper) := by
  obtain ⟨triggerFixed,triggerMade⟩ := triggerCD_made trigger nc
  let left := rotate (corner65 stock helper) 2
  let right := triggerCD trigger
  have joined := strip_make_merge_stable left right (rotateCD mainMade 2) triggerMade
    (stable_rotate65 _ 2 mainFixed) triggerFixed
    (by intro z q h; rcases colsCD q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | cases h)
    (by intro z q h; rcases colsCD q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | cases h)
  have rotateEq : rotate (mergeHalves left right) 5 = fullReleaseCD stock helper trigger := by
    funext z q; rcases colsCD q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have live : NonemptyGrid spatial (cut spatial (fullReleaseCD stock helper trigger) .front) :=
    cutEq.symm ▸ (show NonemptyGrid spatial (layoutCD helper col residue) from ⟨0,0,foot⟩)
  have released : SpatialMake (layoutCD helper col residue) := cutEq ▸
    MakeWith.unary (x := fullReleaseCD stock helper trigger) (.cut .front) (rotateEq ▸ rotateCD joined 5) live
  have cleanEq : stripWindowMask (layoutCD helper col residue) 5 = rotate (corner65 col helper) 1 := by
    funext z q; rcases colsCD q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have keep (z : Fin 5) (q : Fin 6) (hc : layoutCD helper col residue z q = .C) :
      stripWindowKeeps (c := sixFive) 5 q = true := by
    rcases colsCD q with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | exact (residueFree z hc).elim | exact Role.noConfusion hc
  have trimmed := strip_make_window_mask _ 5 released keep (cleanEq.symm ▸ stable_rotate65 _ 1 cornerFixed)
    (cleanEq.symm ▸ (show NonemptyGrid spatial (rotate (corner65 col helper) 1) from ⟨0,0,foot⟩))
  have undo : rotate (stripWindowMask (layoutCD helper col residue) 5) 5 = corner65 col helper := by
    rw [cleanEq]
    funext z q; rcases colsCD q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  exact undo ▸ rotateCD trimmed 5

private structure ReleaseCD where
  core : List Role
  stock : List Role
  helper : List Role
  trigger : List Role
  residue : List Role
  fusion : List (List Nat)
  liveMain : List Role
  liveSide : List Role
  adhesion : List (List Nat)
  deriving DecidableEq

/-- Gap prefixes and the intervening fusion, breakage and adhesion data.
    Words are written from the ground up and site indices are `6*z + q`. -/
private def releasesCD : List ReleaseCD := [
  ⟨[.empty,.empty,.empty,.N,.C], [.C,.C,.C,.N,.C], [.N,.N,.N,.N,.N], [.N,.N,.C,.N,.N], [.N,.N,.empty,.N,.N],
    [[1,7,13,14,15],[25]], [.empty,.empty,.empty,.N,.C], [.N,.N,.empty,.N,.N], [[0],[2],[6],[8],[12],[18,19,20],[24,25,26]]⟩,
  ⟨[.empty,.empty,.N,.empty,.C], [.C,.C,.C,.N,.C], [.N,.N,.N,.P,.N], [.N,.N,.C,.N,.N], [.N,.N,.N,.empty,.N],
    [[1,7,13,14,15],[25]], [.empty,.empty,.empty,.N,.C], [.N,.N,.empty,.N,.N], [[0],[2],[6],[8],[12],[18],[19,20],[24,25,26]]⟩,
  ⟨[.empty,.empty,.N,.C], [.C,.C,.N,.C], [.N,.N,.N,.N], [.N,.C,.N,.N,.N], [.N,.empty,.N,.N,.N],
    [[1,7,8,9],[19]], [.empty,.empty,.N,.C], [.N,.empty,.N,.N,.N], [[0],[2],[6],[12,13,14],[18,19,20],[26]]⟩,
  ⟨[.empty,.empty,.N,.C,.C], [.C,.C,.N,.C,.C], [.N,.N,.N,.N,.N], [.N,.C,.N,.N,.N], [.N,.empty,.N,.N,.N],
    [[1,7,8,9],[19,25]], [.empty,.empty,.N,.C,.C], [.N,.empty,.N,.N,.N], [[0],[2],[6],[12,13,14],[18,19,20,24,25,26]]⟩,
  ⟨[.empty,.empty,.N,.N,.C], [.C,.C,.N,.N,.C], [.N,.N,.N,.N,.N], [.N,.C,.N,.N,.N], [.N,.empty,.N,.N,.N],
    [[1,7,8,9],[25]], [.empty,.empty,.N,.N,.C], [.N,.empty,.N,.N,.N], [[0],[2],[6],[12,13,14],[18,19,20],[24,25,26]]⟩,
  ⟨[.empty,.N,.empty,.empty,.C], [.C,.C,.C,.N,.C], [.N,.N,.N,.P,.N], [.N,.C,.C,.N,.N], [.N,.N,.empty,.empty,.N],
    [[1,7,8,9,13,14,15],[25]], [.empty,.empty,.empty,.N,.C], [.N,.empty,.empty,.N,.N], [[0],[2],[6],[12],[18],[19,20],[24,25,26]]⟩,
  ⟨[.empty,.N,.empty,.C], [.C,.C,.N,.C], [.N,.N,.P,.N], [.N,.C,.N,.N,.N], [.N,.N,.empty,.N,.N],
    [[1,7,8,9],[19]], [.empty,.empty,.N,.C], [.N,.empty,.N,.N,.N], [[0],[2],[6],[12],[13,14],[18,19,20],[26]]⟩,
  ⟨[.empty,.N,.empty,.C,.C], [.C,.C,.N,.C,.C], [.N,.N,.P,.N,.N], [.N,.C,.N,.N,.N], [.N,.N,.empty,.N,.N],
    [[1,7,8,9],[19,25]], [.empty,.empty,.N,.C,.C], [.N,.empty,.N,.N,.N], [[0],[2],[6],[12],[13,14],[18,19,20,24,25,26]]⟩,
  ⟨[.empty,.N,.empty,.N,.C], [.C,.N,.C,.N,.C], [.N,.N,.N,.N,.N], [.C,.N,.C,.N,.N], [.empty,.N,.empty,.N,.N],
    [[1,2,3],[13,14,15],[25]], [.empty,.N,.empty,.N,.C], [.empty,.N,.empty,.N,.N], [[0],[6,7,8],[12],[18,19,20],[24,25,26]]⟩,
  ⟨[.empty,.N,.C], [.C,.N,.C], [.N,.N,.N], [.C,.N,.N,.N,.N], [.empty,.N,.N,.N,.N],
    [[1,2,3],[13]], [.empty,.N,.C], [.empty,.N,.N,.N,.N], [[0],[6,7,8],[12,13,14],[20],[26]]⟩,
  ⟨[.empty,.N,.C,.C], [.C,.N,.C,.C], [.N,.N,.N,.N], [.C,.N,.N,.N,.N], [.empty,.N,.N,.N,.N],
    [[1,2,3],[13,19]], [.empty,.N,.C,.C], [.empty,.N,.N,.N,.N], [[0],[6,7,8],[12,13,14,18,19,20],[26]]⟩,
  ⟨[.empty,.N,.C,.C,.C], [.C,.N,.C,.C,.C], [.N,.N,.N,.N,.N], [.C,.N,.N,.N,.N], [.empty,.N,.N,.N,.N],
    [[1,2,3],[13,19,25]], [.empty,.N,.C,.C,.C], [.empty,.N,.N,.N,.N], [[0],[6,7,8],[12,13,14,18,19,20,24,25,26]]⟩,
  ⟨[.empty,.N,.C,.N,.C], [.C,.N,.C,.N,.C], [.N,.N,.N,.N,.N], [.C,.N,.N,.N,.N], [.empty,.N,.N,.N,.N],
    [[1,2,3],[13],[25]], [.empty,.N,.C,.N,.C], [.empty,.N,.N,.N,.N], [[0],[6,7,8],[12,13,14],[18,19,20],[24,25,26]]⟩,
  ⟨[.empty,.N,.N,.empty,.C], [.C,.N,.C,.N,.C], [.N,.N,.N,.P,.N], [.C,.N,.C,.N,.N], [.empty,.N,.N,.empty,.N],
    [[1,2,3],[13,14,15],[25]], [.empty,.N,.empty,.N,.C], [.empty,.N,.empty,.N,.N], [[0],[6,7,8],[12],[18],[19,20],[24,25,26]]⟩,
  ⟨[.empty,.N,.N,.C], [.C,.N,.N,.C], [.N,.N,.N,.N], [.C,.N,.N,.N,.N], [.empty,.N,.N,.N,.N],
    [[1,2,3],[19]], [.empty,.N,.N,.C], [.empty,.N,.N,.N,.N], [[0],[6,7,8],[12,13,14],[18,19,20],[26]]⟩,
  ⟨[.empty,.N,.N,.C,.C], [.C,.N,.N,.C,.C], [.N,.N,.N,.N,.N], [.C,.N,.N,.N,.N], [.empty,.N,.N,.N,.N],
    [[1,2,3],[19,25]], [.empty,.N,.N,.C,.C], [.empty,.N,.N,.N,.N], [[0],[6,7,8],[12,13,14],[18,19,20,24,25,26]]⟩,
  ⟨[.empty,.N,.N,.N,.C], [.C,.N,.N,.N,.C], [.N,.N,.N,.N,.N], [.C,.N,.N,.N,.N], [.empty,.N,.N,.N,.N],
    [[1,2,3],[25]], [.empty,.N,.N,.N,.C], [.empty,.N,.N,.N,.N], [[0],[6,7,8],[12,13,14],[18,19,20],[24,25,26]]⟩,
  ⟨[.C,.N,.empty,.N,.C], [.C,.N,.C,.N,.C], [.N,.N,.N,.N,.N], [.N,.N,.C,.N,.N], [.N,.N,.empty,.N,.N],
    [[1],[13,14,15],[25]], [.C,.N,.empty,.N,.C], [.N,.N,.empty,.N,.N], [[0,1,2],[6,7,8],[12],[18,19,20],[24,25,26]]⟩,
  ⟨[.C,.N,.N,.empty,.C], [.C,.N,.C,.N,.C], [.N,.N,.N,.P,.N], [.N,.N,.C,.N,.N], [.N,.N,.N,.empty,.N],
    [[1],[13,14,15],[25]], [.C,.N,.empty,.N,.C], [.N,.N,.empty,.N,.N], [[0,1,2],[6,7,8],[12],[18],[19,20],[24,25,26]]⟩,
  ⟨[.N,.empty,.empty,.empty,.C], [.C,.C,.C,.N,.C], [.N,.N,.N,.P,.N], [.C,.C,.C,.N,.N], [.N,.empty,.empty,.empty,.N],
    [[1,2,3,7,8,9,13,14,15],[25]], [.empty,.empty,.empty,.N,.C], [.empty,.empty,.empty,.N,.N], [[0],[6],[12],[18],[19,20],[24,25,26]]⟩,
  ⟨[.N,.empty,.empty,.C], [.C,.C,.N,.C], [.N,.N,.P,.N], [.C,.C,.N,.N,.N], [.N,.empty,.empty,.N,.N],
    [[1,2,3,7,8,9],[19]], [.empty,.empty,.N,.C], [.empty,.empty,.N,.N,.N], [[0],[6],[12],[13,14],[18,19,20],[26]]⟩,
  ⟨[.N,.empty,.empty,.C,.C], [.C,.C,.N,.C,.C], [.N,.N,.P,.N,.N], [.C,.C,.N,.N,.N], [.N,.empty,.empty,.N,.N],
    [[1,2,3,7,8,9],[19,25]], [.empty,.empty,.N,.C,.C], [.empty,.empty,.N,.N,.N], [[0],[6],[12],[13,14],[18,19,20,24,25,26]]⟩,
  ⟨[.N,.empty,.empty,.N,.C], [.N,.C,.C,.N,.C], [.N,.N,.N,.N,.N], [.N,.N,.C,.N,.N], [.N,.N,.empty,.N,.N],
    [[7,13,14,15],[25]], [.N,.empty,.empty,.N,.C], [.N,.N,.empty,.N,.N], [[0,1,2],[6],[8],[12],[18,19,20],[24,25,26]]⟩,
  ⟨[.N,.empty,.C], [.C,.N,.C], [.N,.P,.N], [.C,.N,.N,.N,.N], [.N,.empty,.N,.N,.N],
    [[1,2,3],[13]], [.empty,.N,.C], [.empty,.N,.N,.N,.N], [[0],[6],[7,8],[12,13,14],[20],[26]]⟩,
  ⟨[.N,.empty,.C,.C], [.C,.N,.C,.C], [.N,.P,.N,.N], [.C,.N,.N,.N,.N], [.N,.empty,.N,.N,.N],
    [[1,2,3],[13,19]], [.empty,.N,.C,.C], [.empty,.N,.N,.N,.N], [[0],[6],[7,8],[12,13,14,18,19,20],[26]]⟩,
  ⟨[.N,.empty,.C,.C,.C], [.C,.N,.C,.C,.C], [.N,.P,.N,.N,.N], [.C,.N,.N,.N,.N], [.N,.empty,.N,.N,.N],
    [[1,2,3],[13,19,25]], [.empty,.N,.C,.C,.C], [.empty,.N,.N,.N,.N], [[0],[6],[7,8],[12,13,14,18,19,20,24,25,26]]⟩,
  ⟨[.N,.empty,.C,.N,.C], [.C,.N,.C,.N,.C], [.N,.P,.N,.N,.N], [.C,.N,.N,.N,.N], [.N,.empty,.N,.N,.N],
    [[1,2,3],[13],[25]], [.empty,.N,.C,.N,.C], [.empty,.N,.N,.N,.N], [[0],[6],[7,8],[12,13,14],[18,19,20],[24,25,26]]⟩,
  ⟨[.N,.empty,.N,.empty,.C], [.N,.C,.C,.N,.C], [.N,.N,.N,.P,.N], [.N,.N,.C,.N,.N], [.N,.N,.N,.empty,.N],
    [[7,13,14,15],[25]], [.N,.empty,.empty,.N,.C], [.N,.N,.empty,.N,.N], [[0,1,2],[6],[8],[12],[18],[19,20],[24,25,26]]⟩,
  ⟨[.N,.empty,.N,.C], [.N,.C,.N,.C], [.N,.N,.N,.N], [.N,.C,.N,.N,.N], [.N,.empty,.N,.N,.N],
    [[7,8,9],[19]], [.N,.empty,.N,.C], [.N,.empty,.N,.N,.N], [[0,1,2],[6],[12,13,14],[18,19,20],[26]]⟩,
  ⟨[.N,.empty,.N,.C,.C], [.N,.C,.N,.C,.C], [.N,.N,.N,.N,.N], [.N,.C,.N,.N,.N], [.N,.empty,.N,.N,.N],
    [[7,8,9],[19,25]], [.N,.empty,.N,.C,.C], [.N,.empty,.N,.N,.N], [[0,1,2],[6],[12,13,14],[18,19,20,24,25,26]]⟩,
  ⟨[.N,.empty,.N,.N,.C], [.N,.C,.N,.N,.C], [.N,.N,.N,.N,.N], [.N,.C,.N,.N,.N], [.N,.empty,.N,.N,.N],
    [[7,8,9],[25]], [.N,.empty,.N,.N,.C], [.N,.empty,.N,.N,.N], [[0,1,2],[6],[12,13,14],[18,19,20],[24,25,26]]⟩,
  ⟨[.N,.N,.empty,.empty,.C], [.N,.C,.C,.N,.C], [.N,.N,.N,.P,.N], [.N,.C,.C,.N,.N], [.N,.N,.empty,.empty,.N],
    [[7,8,9,13,14,15],[25]], [.N,.empty,.empty,.N,.C], [.N,.empty,.empty,.N,.N], [[0,1,2],[6],[12],[18],[19,20],[24,25,26]]⟩,
  ⟨[.N,.N,.empty,.C], [.N,.C,.N,.C], [.N,.N,.P,.N], [.N,.C,.N,.N,.N], [.N,.N,.empty,.N,.N],
    [[7,8,9],[19]], [.N,.empty,.N,.C], [.N,.empty,.N,.N,.N], [[0,1,2],[6],[12],[13,14],[18,19,20],[26]]⟩,
  ⟨[.N,.N,.empty,.C,.C], [.N,.C,.N,.C,.C], [.N,.N,.P,.N,.N], [.N,.C,.N,.N,.N], [.N,.N,.empty,.N,.N],
    [[7,8,9],[19,25]], [.N,.empty,.N,.C,.C], [.N,.empty,.N,.N,.N], [[0,1,2],[6],[12],[13,14],[18,19,20,24,25,26]]⟩,
  ⟨[.N,.N,.empty,.N,.C], [.N,.N,.C,.N,.C], [.N,.N,.N,.N,.N], [.N,.N,.C,.N,.N], [.N,.N,.empty,.N,.N],
    [[13,14,15],[25]], [.N,.N,.empty,.N,.C], [.N,.N,.empty,.N,.N], [[0,1,2],[6,7,8],[12],[18,19,20],[24,25,26]]⟩,
  ⟨[.N,.N,.N,.empty,.C], [.N,.N,.C,.N,.C], [.N,.N,.N,.P,.N], [.N,.N,.C,.N,.N], [.N,.N,.N,.empty,.N],
    [[13,14,15],[25]], [.N,.N,.empty,.N,.C], [.N,.N,.empty,.N,.N], [[0,1,2],[6,7,8],[12],[18],[19,20],[24,25,26]]⟩,
  ⟨[.P,.empty,.empty,.N,.C], [.P,.C,.C,.N,.C], [.N,.N,.N,.N,.N], [.N,.N,.C,.N,.N], [.N,.N,.empty,.N,.N],
    [[7,13,14,15],[25]], [.P,.empty,.empty,.N,.C], [.N,.N,.empty,.N,.N], [[0],[1],[2],[6],[8],[12],[18,19,20],[24,25,26]]⟩,
  ⟨[.P,.empty,.N,.empty,.C], [.P,.C,.C,.N,.C], [.N,.N,.N,.P,.N], [.N,.N,.C,.N,.N], [.N,.N,.N,.empty,.N],
    [[7,13,14,15],[25]], [.P,.empty,.empty,.N,.C], [.N,.N,.empty,.N,.N], [[0],[1],[2],[6],[8],[12],[18],[19,20],[24,25,26]]⟩,
  ⟨[.P,.empty,.N,.C], [.P,.C,.N,.C], [.N,.N,.N,.N], [.N,.C,.N,.N,.N], [.N,.empty,.N,.N,.N],
    [[7,8,9],[19]], [.P,.empty,.N,.C], [.N,.empty,.N,.N,.N], [[0],[1],[2],[6],[12,13,14],[18,19,20],[26]]⟩,
  ⟨[.P,.empty,.N,.C,.C], [.P,.C,.N,.C,.C], [.N,.N,.N,.N,.N], [.N,.C,.N,.N,.N], [.N,.empty,.N,.N,.N],
    [[7,8,9],[19,25]], [.P,.empty,.N,.C,.C], [.N,.empty,.N,.N,.N], [[0],[1],[2],[6],[12,13,14],[18,19,20,24,25,26]]⟩,
  ⟨[.P,.empty,.N,.N,.C], [.P,.C,.N,.N,.C], [.N,.N,.N,.N,.N], [.N,.C,.N,.N,.N], [.N,.empty,.N,.N,.N],
    [[7,8,9],[25]], [.P,.empty,.N,.N,.C], [.N,.empty,.N,.N,.N], [[0],[1],[2],[6],[12,13,14],[18,19,20],[24,25,26]]⟩,
  ⟨[.P,.N,.empty,.empty,.C], [.P,.C,.C,.N,.C], [.N,.N,.N,.P,.N], [.N,.C,.C,.N,.N], [.N,.N,.empty,.empty,.N],
    [[7,8,9,13,14,15],[25]], [.P,.empty,.empty,.N,.C], [.N,.empty,.empty,.N,.N], [[0],[1],[2],[6],[12],[18],[19,20],[24,25,26]]⟩,
  ⟨[.P,.N,.empty,.C], [.P,.C,.N,.C], [.N,.N,.P,.N], [.N,.C,.N,.N,.N], [.N,.N,.empty,.N,.N],
    [[7,8,9],[19]], [.P,.empty,.N,.C], [.N,.empty,.N,.N,.N], [[0],[1],[2],[6],[12],[13,14],[18,19,20],[26]]⟩,
  ⟨[.P,.N,.empty,.C,.C], [.P,.C,.N,.C,.C], [.N,.N,.P,.N,.N], [.N,.C,.N,.N,.N], [.N,.N,.empty,.N,.N],
    [[7,8,9],[19,25]], [.P,.empty,.N,.C,.C], [.N,.empty,.N,.N,.N], [[0],[1],[2],[6],[12],[13,14],[18,19,20,24,25,26]]⟩,
  ⟨[.P,.N,.empty,.N,.C], [.P,.N,.C,.N,.C], [.N,.N,.N,.N,.N], [.N,.N,.C,.N,.N], [.N,.N,.empty,.N,.N],
    [[13,14,15],[25]], [.P,.N,.empty,.N,.C], [.N,.N,.empty,.N,.N], [[0],[1],[2],[6,7,8],[12],[18,19,20],[24,25,26]]⟩,
  ⟨[.P,.N,.N,.empty,.C], [.P,.N,.C,.N,.C], [.N,.N,.N,.P,.N], [.N,.N,.C,.N,.N], [.N,.N,.N,.empty,.N],
    [[13,14,15],[25]], [.P,.N,.empty,.N,.C], [.N,.N,.empty,.N,.N], [[0],[1],[2],[6,7,8],[12],[18],[19,20],[24,25,26]]⟩,
  ⟨[.P,.P,.empty,.N,.C], [.P,.P,.C,.N,.C], [.N,.N,.N,.N,.N], [.N,.N,.C,.N,.N], [.N,.N,.empty,.N,.N],
    [[13,14,15],[25]], [.P,.P,.empty,.N,.C], [.N,.N,.empty,.N,.N], [[0],[1],[2],[6],[7],[8],[12],[18,19,20],[24,25,26]]⟩,
  ⟨[.P,.P,.N,.empty,.C], [.P,.P,.C,.N,.C], [.N,.N,.N,.P,.N], [.N,.N,.C,.N,.N], [.N,.N,.N,.empty,.N],
    [[13,14,15],[25]], [.P,.P,.empty,.N,.C], [.N,.N,.empty,.N,.N], [[0],[1],[2],[6],[7],[8],[12],[18],[19,20],[24,25,26]]⟩]

private def crystalPrefixCD (col : List Role) : List Role :=
  col.take (crystalCut (loneCD (wordCD col)) 0)

private def tightCheckCD (word : List Role) : Bool :=
  let body := word.dropWhile (· == .P)
  decide (word.length ≤ 5) && !body.isEmpty && body.all (fun r => r == .N || r == .C)

private theorem tightCheckCD_sound (word : List Role) (check : tightCheckCD word = true) : TightWordCD word := by
  let pins := word.takeWhile (· == .P)
  let body := word.dropWhile (· == .P)
  have splitWord : pins ++ body = word := List.takeWhile_append_dropWhile
  have size := congrArg List.length splitWord
  rw [List.length_append] at size
  change (decide (word.length ≤ 5) && !body.isEmpty && body.all (fun r => r == .N || r == .C)) = true at check
  have finish := Bool.and_eq_true_iff.mp check
  have first := Bool.and_eq_true_iff.mp finish.1
  have fit := of_decide_eq_true first.1
  have nonempty := first.2
  have nc := finish.2
  have pos : 0 < body.length := by
    apply Nat.pos_of_ne_zero
    intro zero
    have empty : body.isEmpty = true := List.isEmpty_iff_length_eq_zero.mpr zero
    change (!body.isEmpty) = true at nonempty
    simp [empty] at nonempty
  refine ⟨by change pins.length < word.length; omega,fit, ?_, ?_, ?_⟩
  · intro z low
    change z.val < pins.length at low
    unfold wordCD
    rw [← splitWord,List.getElem?_append_left low,List.getElem?_eq_getElem low]
    have allPins : pins.all (· == .P) = true := List.all_takeWhile
    exact beq_iff_eq.mp (List.all_eq_true.mp allPins _ (List.getElem_mem low))
  · intro z high fit
    change pins.length ≤ z.val at high
    have atBody : z.val-pins.length < body.length := by omega
    unfold wordCD
    rw [← splitWord,List.getElem?_append_right high,List.getElem?_eq_getElem atBody]
    have hit := List.all_eq_true.mp nc _ (List.getElem_mem atBody)
    simpa [Bool.or_eq_true,beq_iff_eq] using hit
  · intro z high
    unfold wordCD
    rw [List.getElem?_eq_none high]
    rfl

private def coreCheckCD (core : List Role) : Bool :=
  core.isEmpty || tightCheckCD core || releasesCD.any (fun r => r.core == core)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem coreChecksCD : admissibleColumns65.all (fun c => coreCheckCD (crystalPrefixCD c)) = true := by decide +kernel

private def siteCodeCD (p : Site 6) : Nat := 6*p.z + p.q.val

private theorem siteCodeCD_injective {a b : Site 6} (h : siteCodeCD a = siteCodeCD b) : a = b := by
  have af := a.q.isLt
  have bf := b.q.isLt
  unfold siteCodeCD at h
  have rows : a.z = b.z := by omega
  have cols : a.q = b.q := Fin.ext (by omega)
  cases a; cases b; rw [Site.mk.injEq]; exact ⟨rows,cols⟩

private def renderCD (raw : Raw 6 Role) (origins : List (Site 6 × Site 6)) : List Role :=
  origins.foldr (fun (d,s) cells => cells.set (siteCodeCD d) (raw s)) (List.replicate 30 .empty)

private theorem renderCD_read (raw : Raw 6 Role) (origins : List (Site 6 × Site 6)) (p : Site 6)
    (fit : p.z < 5) : (renderCD raw origins)[siteCodeCD p]?.getD .empty = select .empty raw origins p := by
  have idx : siteCodeCD p < 30 := by unfold siteCodeCD; have := p.q.isLt; omega
  have len (xs : List (Site 6 × Site 6)) : (renderCD raw xs).length = 30 := by
    induction xs with
    | nil => rfl
    | cons h t ih => simpa [renderCD] using ih
  induction origins with
  | nil =>
    change (List.replicate 30 Role.empty)[siteCodeCD p]?.getD .empty = .empty
    rw [List.getElem?_eq_getElem (by simpa using idx), List.getElem_replicate]; rfl
  | cons h t ih =>
    obtain ⟨d,s⟩ := h
    have eq : renderCD raw ((d,s)::t) = (renderCD raw t).set (siteCodeCD d) (raw s) := rfl
    rw [eq]
    by_cases same : d = p
    · subst d; simp [select,idx,len]
    · have different : siteCodeCD d ≠ siteCodeCD p := fun e => same (siteCodeCD_injective e)
      simp [select,same,different,beq_iff_eq,ih]

private def groupDataCD (groups : List (List Nat)) : List (Group 6) :=
  groups.map (List.map fun i => ⟨i / 6,⟨i % 6, Nat.mod_lt _ (by decide)⟩⟩)

private def inputCD (r : ReleaseCD) : Skeleton sixFive := fullReleaseCD (wordCD r.stock) (wordCD r.helper) (wordCD r.trigger)
private def liveCD (r : ReleaseCD) : Skeleton sixFive := layoutCD (wordCD r.helper) (wordCD r.liveMain) (wordCD r.liveSide)
private def outputCD (r : ReleaseCD) : Skeleton sixFive := layoutCD (wordCD r.helper) (wordCD r.core) (wordCD r.residue)
private def maskCD (r : ReleaseCD) : Raw 6 Role := fun p =>
  if Side.front.keeps p.q then Grid.raw .empty (inputCD r) p else .empty

private def groupStepCD (domain : Group 6) (edge : Site 6 → Site 6 → Bool) (seen : Group 6) : Group 6 :=
  domain.filter fun p => seen.contains p || seen.any (edge p)

private def roundsCD {α : Type} (step : α → α) : Nat → α → α
  | 0, seen => seen
  | n+1, seen => roundsCD step n (step seen)

/-- Group growth can stop at the first fixed point when checking closed certificates. -/
private def fastRoundsCD {α : Type} [DecidableEq α] (step : α → α) : Nat → α → α
  | 0, seen => seen
  | n+1, seen => let next := step seen; if next = seen then seen else fastRoundsCD step n next

private theorem fastRoundsCD_eq {α : Type} [DecidableEq α] (step : α → α) (n : Nat) (seen : α) :
    fastRoundsCD step n seen = roundsCD step n seen := by
  have fixed (seed : α) (eq : step seed = seed) (m : Nat) : roundsCD step m seed = seed := by
    induction m with
    | zero => rfl
    | succ m ih => rw [roundsCD,eq,ih]
  induction n generalizing seen with
  | zero => rfl
  | succ n ih =>
    by_cases stopped : step seen = seen
    · simp only [fastRoundsCD,stopped,ite_true, fixed seen stopped (n+1)]
    · simp only [fastRoundsCD,stopped,ite_false,roundsCD,ih]

private def smallReachCD (group : Group 6) (edge : Site 6 → Site 6 → Bool) (p : Site 6) : Group 6 :=
  fastRoundsCD (groupStepCD group edge) group.length (group.filter fun q => decide (q = p))

private theorem smallReachCD_eq (group : Group 6) (edge : Site 6 → Site 6 → Bool) (p : Site 6) :
    smallReachCD group edge p = reach group edge (fun q => decide (q = p)) := by
  unfold smallReachCD reach
  rw [fastRoundsCD_eq]
  have stepEq : groupStepCD group edge = fun seen =>
      group.filter fun q => decide (q ∈ seen) || seen.any (edge q) := by
    funext seen
    apply List.filter_congr
    intro q _
    have hit : seen.contains q = decide (q ∈ seen) := by
      apply Bool.eq_iff_iff.mpr
      simp
    rw [hit]
  rw [stepEq]
  generalize group.filter (fun q => decide (q = p)) = seen
  generalize group.length = n
  induction n generalizing seen with
  | zero => rfl
  | succ n ih => exact ih _

private def nearCD (a b : Site 6) : Bool :=
  (a.q == b.q && (a.z + 1 == b.z || b.z + 1 == a.z)) || (a.z == b.z && ringAdjacent a.q b.q)

private def neighborsCD (b : Site 6) : Group 6 :=
  [⟨b.z-1,b.q⟩, ⟨b.z+1,b.q⟩, ⟨b.z,turnCol (c := sixFive) b.q 1⟩, ⟨b.z,turnCol (c := sixFive) b.q 5⟩]

private theorem neighborCD_mem {a b : Site 6} (near : nearCD a b = true) : a ∈ neighborsCD b := by
  obtain ⟨z,q⟩ := a
  obtain ⟨w,v⟩ := b
  simp only [nearCD,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at near
  rcases near with ⟨same,up | down⟩ | ⟨row,edge⟩
  · change q = v at same; subst q
    have eq : z = w - 1 := by change z+1 = w at up; omega
    simp [neighborsCD,eq]
  · change q = v at same; subst q
    change w+1 = z at down
    simp [neighborsCD,down]
  · change z = w at row; subst z
    have around : ∀ q v : Fin 6, ringAdjacent q v = true → q = turnCol (c := sixFive) v 1 ∨ q = turnCol (c := sixFive) v 5 := by decide +kernel
    rcases around q v edge with rfl | rfl <;> simp [neighborsCD]

private def checkGroupCD (domain : Group 6) (edge : Site 6 → Site 6 → Bool) (seed : Site 6) (g : Group 6) : Bool :=
  g.contains seed && (domain.filter (g.contains ·) == g) &&
    g.all (fun b => (neighborsCD b).all fun a => g.contains a || !(domain.contains a && edge a b)) &&
    (smallReachCD g edge seed == g)

private theorem checkGroupCD_sound (domain : Group 6) (edge : Site 6 → Site 6 → Bool) (seed : Site 6)
    (localEdge : ∀ a b, edge a b = true → nearCD a b = true)
    (g : Group 6) (checked : checkGroupCD domain edge seed g = true) :
    reach domain edge (fun q => decide (q = seed)) = g := by
  simp only [checkGroupCD,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq,smallReachCD_eq] at checked
  obtain ⟨⟨⟨start,order⟩,closed⟩,internal⟩ := checked
  have contained : ∀ a ∈ g, a ∈ domain := fun a ha => (List.mem_filter.mp (order.symm ▸ ha)).1
  rw [reach_canonical, ← order]
  apply List.filter_congr
  intro p hp
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,List.contains_iff_mem,reach_iff]
  constructor
  · intro path
    clear hp
    induction path with
    | seed _ eq => exact (of_decide_eq_true eq).symm ▸ start
    | @step a b alive bond _ ih =>
      have neighbors := List.all_eq_true.mp closed b ih
      have pass := List.all_eq_true.mp neighbors a (neighborCD_mem (localEdge a b bond))
      simpa [alive,bond,List.contains_iff_mem] using pass
  · intro inside
    have path := (reach_iff g edge (fun q => decide (q = seed)) p).mp (internal.symm ▸ inside)
    exact reaches_map g domain edge edge _ _ id contained (fun _ _ _ _ h => h)
      (fun a ha eq => .seed (contained a ha) eq) path

private def checkGroupsCD (domain : Group 6) (edge : Site 6 → Site 6 → Bool) :
    Group 6 → List (Group 6) → List (Group 6) → Bool
  | [], _, todo => todo.isEmpty
  | p::seeds, done, todo =>
    if done.any (·.contains p) then checkGroupsCD domain edge seeds done todo
    else match todo with
      | [] => false
      | g::rest => checkGroupCD domain edge p g && checkGroupsCD domain edge seeds (done ++ [g]) rest

private theorem checkGroupsCD_sound (domain : Group 6) (edge : Site 6 → Site 6 → Bool)
    (localEdge : ∀ a b, edge a b = true → nearCD a b = true)
    (seeds : Group 6) (done todo : List (Group 6)) (check : checkGroupsCD domain edge seeds done todo = true) :
    seeds.foldl (fun groups p => if groups.any (·.contains p) then groups else
      groups ++ [reach domain edge (fun q => decide (q = p))]) done = done ++ todo := by
  induction seeds generalizing done todo with
  | nil => cases todo <;> simp_all [checkGroupsCD]
  | cons p seeds ih =>
    simp only [checkGroupsCD] at check
    simp only [List.foldl_cons]
    split at check
    · rename_i seen
      rw [ite_eq_left seen]
      exact ih _ _ check
    · rename_i unseen
      rw [ite_eq_right unseen]
      cases todo with
      | nil => cases check
      | cons g rest =>
        obtain ⟨correct,next⟩ := Bool.and_eq_true_iff.mp check
        rw [checkGroupCD_sound _ _ _ localEdge _ correct, ih _ _ next, List.append_assoc]
        rfl

private def pruneCD (active : List (Group 6)) : List (Group 6) :=
  active.filter fun g => touchesGround g || active.any fun h => g != h && supports g h

private theorem fastStationaryCD_eq (groups : List (Group 6)) :
    fastRoundsCD pruneCD groups.length groups = stationaryGroups groups := by
  rw [fastRoundsCD_eq]
  unfold stationaryGroups
  generalize groups.length = n
  induction n generalizing groups with
  | zero => rfl
  | succ n ih => exact ih _

private def ReleaseGeometryCD (r : ReleaseCD) : Prop :=
  fusionGroups (Grid.raw .empty (inputCD r)) 5 = groupDataCD r.fusion ∧
  (∀ (z : Fin 5) (q : Fin 6), removeBroken (maskCD r) (groupDataCD r.fusion) ⟨z.val,q⟩ = liveCD r z q) ∧
  adhesionGroups (Grid.raw .empty (liveCD r)) 5 = groupDataCD r.adhesion

private theorem connected_nearCD (raw : Raw 6 Role) (a b : Site 6) (edge : connected raw a b = true) :
    nearCD a b = true := by
  rcases Bool.or_eq_true_iff.mp edge with v | h
  · exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.and_eq_true_iff.mpr
      ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp v).1).2,(Bool.and_eq_true_iff.mp v).2⟩))
  · exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr
      ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2,(Bool.and_eq_true_iff.mp h).2⟩))

private def FastGeometryCD (r : ReleaseCD) : Prop :=
  let pre := Grid.raw .empty (inputCD r)
  let live := Grid.raw .empty (liveCD r)
  (let domain := (sites 6 5).filter fun p => pre p == .C
   checkGroupsCD domain (fused pre) domain [] (groupDataCD r.fusion) = true) ∧
  (∀ (z : Fin 5) (q : Fin 3),
    let slot : Fin 6 := ⟨q.val, Nat.lt_trans q.isLt (by decide)⟩
    removeBroken (maskCD r) (groupDataCD r.fusion) ⟨z.val,slot⟩ = liveCD r z slot) ∧
  checkGroupsCD (occupied live 5) (connected live) (occupied live 5) [] (groupDataCD r.adhesion) = true

private instance (r : ReleaseCD) : Decidable (FastGeometryCD r) :=
  inferInstanceAs (Decidable (_ ∧ _))

private def ReleaseMaterialsCD (r : ReleaseCD) : Prop :=
  TightWordCD (r.stock) ∧ ReadyCD blankCD (wordCD r.helper) ∧
  ReadyCD (wordCD r.stock) (wordCD r.helper) ∧ ReadyCD (wordCD r.core) (wordCD r.helper) ∧
  (∀ z, wordCD r.helper z ≠ .C) ∧ (∀ z, wordCD r.residue z ≠ .C) ∧
  (∀ z, wordCD r.trigger z = .N ∨ wordCD r.trigger z = .C) ∧ wordCD r.helper 0 ≠ .empty

private instance (r : ReleaseCD) : Decidable (ReleaseMaterialsCD r) :=
  inferInstanceAs (Decidable (_ ∧ _))

set_option maxHeartbeats 2000000 in
private theorem releaseGeometryCD (r : ReleaseCD) (listed : r ∈ releasesCD) : ReleaseGeometryCD r := by
  have checks : releasesCD.all (fun row => decide (FastGeometryCD row)) = true := by decide +kernel
  obtain ⟨fusion, points, adhesion⟩ := of_decide_eq_true (List.all_eq_true.mp checks r listed)
  refine ⟨checkGroupsCD_sound _ _ (fun a b e => connected_nearCD _ _ _ (fused_connected _ _ _ e)) _ [] _ fusion,
    ?_,checkGroupsCD_sound _ _ (connected_nearCD _) _ [] _ adhesion⟩
  intro z q
  rcases colsCD q with rfl | rfl | rfl | rfl | rfl | rfl
  · exact points z 0
  · exact points z 1
  · exact points z 2
  all_goals exact (removeBroken_eq_or_empty _ _ _).elim (·.trans rfl) id

private theorem releaseMaterialsCD (r : ReleaseCD) (listed : r ∈ releasesCD) : ReleaseMaterialsCD r := by
  have checks : releasesCD.all (fun row => decide (ReleaseMaterialsCD row)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checks r listed)

private def gridWordCD (x : Skeleton sixFive) : List Role :=
  (List.finRange 5).flatMap fun z => (List.finRange 6).map (x z)

private def noMotionCD (r : ReleaseCD) : Bool := r.liveMain == r.core && r.liveSide == r.residue

private theorem pruneCD_fixed (groups : List (Group 6)) (fixed : pruneCD groups = groups) :
    stationaryGroups groups = groups := by
  rw [← fastStationaryCD_eq]
  cases groups with
  | nil => rfl
  | cons head tail =>
    change fastRoundsCD pruneCD (tail.length+1) (head::tail) = head::tail
    simp only [fastRoundsCD,fixed,ite_true]

private theorem release_fixedCD (r : ReleaseCD) (listed : r ∈ releasesCD) (still : noMotionCD r = true) :
    pruneCD (groupDataCD r.adhesion) = groupDataCD r.adhesion := by
  have check : releasesCD.all (fun row => !noMotionCD row ||
      decide (pruneCD (groupDataCD row.adhesion) = groupDataCD row.adhesion)) = true := by decide +kernel
  simpa [still] using List.all_eq_true.mp check r listed

set_option maxHeartbeats 2000000 in
private theorem releaseCutCD (r : ReleaseCD) (listed : r ∈ releasesCD) :
    cut spatial (inputCD r) .front = outputCD r := by
  obtain ⟨fusion, points, adhesion⟩ := releaseGeometryCD r listed
  let raw := Grid.raw .empty (liveCD r)
  have reads : removeBroken (maskCD r) (groupDataCD r.fusion) = raw := by
    funext ⟨z,q⟩
    by_cases fit : z < 5
    · change _ = (if h : z < 5 then liveCD r ⟨z,h⟩ q else .empty)
      rw [dite_eq_left fit]
      exact points ⟨z,fit⟩ q
    · have absent : maskCD r ⟨z,q⟩ = .empty := by simp [maskCD,Grid.raw,fit]
      have cleared := (removeBroken_eq_or_empty (maskCD r) (groupDataCD r.fusion) ⟨z,q⟩).elim (·.trans absent) id
      change _ = (if h : z < 5 then liveCD r ⟨z,h⟩ q else .empty)
      rw [dite_eq_right fit]
      exact cleared
  change collapse sixFive .empty id (maskCD r) 5 (fusionGroups (Grid.raw .empty (inputCD r)) 5) = _
  rw [fusion,collapse_spatial_prepared,reads]
  by_cases still : noMotionCD r = true
  · have same := Bool.and_eq_true_iff.mp still
    have output : liveCD r = outputCD r := by
      unfold liveCD outputCD
      rw [beq_iff_eq.mp same.1,beq_iff_eq.mp same.2]
    have fixed := pruneCD_fixed _ (release_fixedCD r listed still)
    have stationary : Stable (liveCD r) := spatialF_eq_when_all_fixed _ (by
      intro g member
      rw [adhesion,fixed]
      rwa [adhesion] at member)
    exact stationary.trans output
  have checked : renderCD raw (settlement raw 5 []) = gridWordCD (outputCD r) := by
    unfold settlement
    dsimp only
    rw [show removeBroken raw [] = raw from rfl, show adhesionGroups raw 5 = groupDataCD r.adhesion from adhesion,
      ← fastStationaryCD_eq]
    dsimp only [raw]
    have moved : r ∈ releasesCD.filter (fun row => !noMotionCD row) :=
      List.mem_filter.mpr ⟨listed, by cases h : noMotionCD r <;> simp_all⟩
    change r ∈ [releasesCD[1], releasesCD[5], releasesCD[6], releasesCD[7], releasesCD[13],
      releasesCD[18], releasesCD[19], releasesCD[20], releasesCD[21], releasesCD[23], releasesCD[24],
      releasesCD[25], releasesCD[26], releasesCD[27], releasesCD[31], releasesCD[32], releasesCD[33],
      releasesCD[35], releasesCD[37], releasesCD[41], releasesCD[42], releasesCD[43], releasesCD[45],
      releasesCD[47]] at moved
    simp only [List.mem_cons,List.not_mem_nil,or_false] at moved
    rcases moved with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  funext z q
  change select .empty raw (settlement raw 5 []) ⟨z.val,q⟩ = outputCD r z q
  rw [← renderCD_read _ _ _ z.isLt, checked]
  unfold gridWordCD
  rw [show List.finRange 5 = [0,1,2,3,4] by decide, show List.finRange 6 = [0,1,2,3,4,5] by decide]
  rcases rowsCD z with rfl | rfl | rfl | rfl | rfl <;> rcases colsCD q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem listedReleaseCD (r : ReleaseCD) (listed : r ∈ releasesCD) :
    SpatialMake (corner65 (wordCD r.core) (wordCD r.helper)) := by
  obtain ⟨tight,sideReady,stockReady,coreReady,helperFree,residueFree,trigger,foot⟩ := releaseMaterialsCD r listed
  exact releaseCD_made _ _ _ _ _ (attachCD _ tight _ sideReady helperFree foot)
    (grounded_stable _ (corner_groundedCD _ _ stockReady)) trigger (releaseCutCD r listed) residueFree
    (grounded_stable _ (corner_groundedCD _ _ coreReady)) foot

private def fillHelperCD (near : Fin 5 → Role) (h : Nat) : Fin 5 → Role :=
  fun z => if z.val < h then near z else .N

private def FitsCoreCD (col core : List Role) (near : Fin 5 → Role) : Prop :=
  let h := core.length
  h ≤ 5 ∧ (∀ z, wordCD core z = trimCD (wordCD col) h z) ∧
  (∀ z : Fin 5, h ≤ z.val → wordCD col z ≠ .C ∧ near z = .empty) ∧
  (∀ z : Fin 5, z.val < h → near z ≠ .empty) ∧ (∀ z, near z ≠ .C) ∧
  ReadyCD (wordCD core) near ∧ ReadyCD (wordCD col) (fillHelperCD near h)

private def DonorCD (col : List Role) : Prop :=
  ∃ helper, (∀ z, helper z ≠ .C) ∧ Stable (corner65 (wordCD col) helper) ∧
    SpatialMake (corner65 (wordCD col) helper)

/-- The new ordinary cells attach to the helper on their row. Pins use their own
    column's vertical stop, as required by rule A. -/
private theorem extendCoreCD (col core : List Role) (near : Fin 5 → Role)
    (facts : FitsCoreCD col core near) (made : SpatialMake (corner65 (wordCD core) near)) : DonorCD col := by
  let h := core.length
  let helper := fillHelperCD near h
  let D := corner65 (wordCD core) near
  let T := corner65 (wordCD col) helper
  let raw := Grid.raw .empty T
  let delta := deltaRaw D T
  obtain ⟨fit, mainTrim, above, filled, free, coreReady, finalReady⟩ := facts
  have helperFilled (z : Fin 5) : helper z ≠ .empty := by
    by_cases low : z.val < h
    · simpa [helper,fillHelperCD,low] using filled z low
    · simp [helper,fillHelperCD,low]
  have helperFree (z : Fin 5) : helper z ≠ .C := by
    by_cases low : z.val < h <;> simp [helper,fillHelperCD,low,free z]
  have doTrim (z : Fin 5) (q : Fin 6) : D z q = if z.val < h then T z q else .empty := by
    by_cases low : z.val < core.length
    · rcases colsCD q with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [D,T,corner65,helper,fillHelperCD,h,low,mainTrim z,trimCD]
    · obtain ⟨_, gone⟩ := above z (Nat.le_of_not_gt low)
      rcases colsCD q with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [D,corner65,h,low,mainTrim z,trimCD,gone]
  have pref : ColumnPrefix D T := by
    intro q
    refine ⟨h,fit,(doTrim · q),?_⟩
    intro z cell
    by_cases low : z.val < h
    · exact low
    · rcases colsCD q with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ((above z (Nat.le_of_not_gt low)).1 cell).elim
      · cases cell
      · cases cell
      · cases cell
      · cases cell
      · exact (helperFree z cell).elim
  have deltaAt (z : Nat) (q : Fin 6) (bound : z < 5) :
      delta ⟨z,q⟩ = if z < h then .empty else T ⟨z,bound⟩ q := by
    change (if Grid.raw .empty D ⟨z,q⟩ = .empty then raw ⟨z,q⟩ else .empty) = _
    simp only [Grid.raw, show z < sixFive.H from bound, dite_true, raw, doTrim]
    by_cases low : z < h <;> simp [low]
  have stops (g : Group 6) (hg : g ∈ adhesionGroups delta 5) :
      ∃ p ∈ g, p.z = 0 ∨ raw {p with z := p.z-1} ≠ .empty := by
    obtain ⟨⟨z,q⟩,hp⟩ := adhesionGroup_has_site delta 5 hg
    have present := adhesionGroups_occupied delta 5 hg hp
    obtain ⟨bound, live⟩ := (occupied_iff delta 5 _).mp present
    change z < 5 at bound
    have high : h ≤ z := by
      by_cases low : z < h
      · exact (live ((deltaAt z q bound).trans (ite_eq_left low))).elim
      · omega
    have read (q : Fin 6) : delta ⟨z,q⟩ = T ⟨z,bound⟩ q := (deltaAt z q bound).trans (ite_eq_right (by omega))
    have pillar : delta ⟨z,5⟩ = .N := by
      rw [read]
      change (if z < h then near ⟨z,bound⟩ else .N) = .N
      exact ite_eq_right (by omega)
    have wall (member : (⟨z,5⟩ : Site 6) ∈ g) :
        ∃ p ∈ g, p.z = 0 ∨ raw {p with z := p.z-1} ≠ .empty := by
      refine ⟨⟨z,5⟩,member,Or.inr ?_⟩
      have fitBelow : z-1 < 5 := by omega
      change (if t : z-1 < 5 then helper ⟨z-1,t⟩ else .empty) ≠ .empty
      rw [dite_eq_left fitBelow]
      exact helperFilled _
    by_cases atWall : q = 5
    · subst q; exact wall hp
    have atMain : q = 0 := by
      by_cases main : q = 0
      · exact main
      · exact (live ((read q).trans (by simp [T,corner65,main,atWall]))).elim
    subst q
    have value : delta ⟨z,0⟩ = wordCD col ⟨z,bound⟩ := read 0
    cases role : wordCD col ⟨z,bound⟩ with
    | empty => exact (live (value.trans role)).elim
    | C => exact ((above _ high).1 role).elim
    | P =>
      refine ⟨⟨z,0⟩,hp,?_⟩
      by_cases floor : z = 0
      · exact Or.inl floor
      right
      have under := finalReady.2 ⟨z,bound⟩ (by change 0 < z; omega) (by simp [role])
      have solid : wordCD col (prevCD ⟨z,bound⟩) ≠ .empty := under.resolve_right (by simp [role])
      have fitBelow : z-1 < 5 := by omega
      change (if t : z-1 < 5 then wordCD col ⟨z-1,t⟩ else .empty) ≠ .empty
      rwa [dite_eq_left fitBelow]
    | N =>
      have other : (⟨z,5⟩ : Site 6) ∈ occupied delta 5 := (occupied_iff _ _ _).mpr ⟨bound,by simp [pillar]⟩
      apply wall (adhesionGroups_closed delta 5 hg hp (.step other ?_ (.seed present (by simp))))
      simp [connected,pillar,value,role,show ringAdjacent (5 : Fin 6) 0 = true by decide]
  have chain := (stackAppend_iff_appendable D T (grounded_controllable _ (corner_groundedCD _ _ coreReady))).mpr
    ⟨pref,columnPrefix_delta_crystal_free pref,stops⟩
  exact ⟨helper,helperFree,grounded_stable _ (corner_groundedCD _ _ finalReady),stackAppend_preserves_spatialMake made chain⟩

private theorem columnPinsCD (col : List Role) (member : col ∈ admissibleColumns65) :
    ∀ z : Fin 5, 0 < z.val → wordCD col z = .P → wordCD col (prevCD z) ≠ .empty := by
  have facts := (admissibleCol65_iff col).mp ((mem_admissibleColumns65 col).mp member)
  have eq : (List.finRange 5).map (wordCD col) = col := by
    apply List.ext_getElem
    · simp [facts.1]
    · intro i hi hj
      rw [List.getElem_map, List.getElem_finRange]
      simp [wordCD,List.getElem?_eq_getElem hj]
  let x := loneCD (wordCD col)
  let raw := Grid.raw .empty x
  have rules : A x := by
    intro q
    by_cases main : q = 0
    · subst q
      change admissible ((List.finRange 5).map (wordCD col)) = true
      exact eq.symm ▸ facts.2
    · have blank : (fun (z : Fin 5) => x z q) = fun _ => .empty := by
        funext z; exact ite_eq_right main
      change admissible ((List.finRange 5).map (fun z => x z q)) = true
      rw [blank]
      decide +kernel
  have pins := (supportedPins_iff raw 5).mp ((admissible_iff_column_rules x).mp rules).1
  intro z above pin
  have fit := z.isLt
  have step : z.val-1+1 = z.val := by omega
  have raised : raw ⟨z.val-1+1,0⟩ = .P := by
    rw [step]
    exact (dite_eq_left fit).trans pin
  have lower := pins (z.val-1) (by omega) 0 raised (by omega)
  have value : raw ⟨z.val-1,0⟩ = wordCD col (prevCD z) := dite_eq_left (prevCD z).isLt
  exact value ▸ lower

private theorem supportedCoreCD (col : List Role) (member : col ∈ admissibleColumns65)
    (near : Fin 5 → Role) (ready : ReadyCD (wordCD (crystalPrefixCD col)) near)
    (filled : ∀ z : Fin 5, z.val < (crystalPrefixCD col).length ↔ near z ≠ .empty)
    (free : ∀ z, near z ≠ .C) : FitsCoreCD col (crystalPrefixCD col) near := by
  let x := loneCD (wordCD col)
  let h := crystalCut x 0
  let core := crystalPrefixCD col
  change ReadyCD (wordCD core) near at ready
  change (∀ z : Fin 5, z.val < core.length ↔ near z ≠ .empty) at filled
  change FitsCoreCD col core near
  have fit : h ≤ 5 := (crystalCut_le_iff x 0 5).mpr (fun z _ => z.isLt)
  have len := ((admissibleCol65_iff _).mp ((mem_admissibleColumns65 _).mp member)).1
  have cap : core.length = h := by
    change (col.take h).length = h
    rw [List.length_take,len,Nat.min_eq_left fit]
  have mainTrim (z : Fin 5) : wordCD core z = trimCD (wordCD col) core.length z := by
    unfold trimCD
    rw [cap]
    by_cases low : z.val < h
    · simp only [low,ite_true,wordCD]
      change ((col.take h)[z.val]?).getD .empty = _
      rw [List.getElem?_take_of_lt low]
    · simp only [low,ite_false,wordCD]
      rw [List.getElem?_eq_none (by omega)]
      rfl
  have upper (z : Fin 5) (high : core.length ≤ z.val) : wordCD col z ≠ .C ∧ near z = .empty := by
    refine ⟨fun c => ?_, ?_⟩
    · have lower := (crystalCut_le_iff x 0 h).mp (Nat.le_refl _) z c
      omega
    · cases e : near z
      · rfl
      all_goals have low := (filled z).mpr (by simp [e]); omega
  refine ⟨cap ▸ fit,mainTrim,upper,fun z => (filled z).mp,free,ready,?_⟩
  have wall (z : Fin 5) : fillHelperCD near core.length z ≠ .empty := by
    by_cases low : z.val < core.length
    · simpa [fillHelperCD,low] using (filled z).mp low
    · simp [fillHelperCD,low]
  refine ⟨fun z _ _ => wall (prevCD z),?_⟩
  intro z high live
  by_cases pin : wordCD col z = .P
  · exact Or.inl (columnPinsCD col member z high pin)
  by_cases low : z.val < core.length
  · have eq : wordCD core z = wordCD col z := (mainTrim z).trans (ite_eq_left low)
    have below : (prevCD z).val < core.length := by change z.val-1 < core.length; omega
    have prev : wordCD core (prevCD z) = wordCD col (prevCD z) := (mainTrim _).trans (ite_eq_left below)
    have old := ready.2 z high (eq.symm ▸ live)
    rw [eq,prev] at old
    rw [show fillHelperCD near core.length z = near z from ite_eq_left low]
    exact old
  · exact Or.inr ⟨pin,ite_eq_right low⟩

private theorem releaseHelperCD (r : ReleaseCD) (listed : r ∈ releasesCD) :
    ∀ z : Fin 5, z.val < r.core.length ↔ wordCD r.helper z ≠ .empty := by
  have checks : releasesCD.all (fun row => decide
      (∀ z : Fin 5, z.val < row.core.length ↔ wordCD row.helper z ≠ .empty)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checks r listed)

/-- Every rule-A five-layer column has a stable, manufacturable corner donor. -/
theorem hasCornerDonors65 : HasCornerDonors65 := by
  intro col member
  let core := crystalPrefixCD col
  have check : coreCheckCD core = true := List.all_eq_true.mp coreChecksCD col member
  rcases Bool.or_eq_true_iff.mp check with plain | gap
  · rcases Bool.or_eq_true_iff.mp plain with empty | solid
    · have emptyCore : core = [] := List.isEmpty_iff.mp empty
      have ready : ReadyCD (wordCD core) blankCD := by rw [emptyCore]; decide +kernel
      have facts : FitsCoreCD col core blankCD := supportedCoreCD col member blankCD ready (by
        change ∀ z : Fin 5, z.val < core.length ↔ blankCD z ≠ .empty
        rw [emptyCore]; decide +kernel)
        (fun _ => Role.noConfusion)
      have free : ∀ z, wordCD col z ≠ .C := fun z => (facts.2.2.1 z (by rw [emptyCore]; exact Nat.zero_le _)).1
      have finalReady : ReadyCD (wordCD col) pillarCD := by
        have same : fillHelperCD blankCD core.length = pillarCD := by
          rw [emptyCore]
          funext z; exact ite_eq_right (Nat.not_lt_zero _)
        exact same ▸ facts.2.2.2.2.2.2
      have ground := corner_groundedCD _ _ finalReady
      exact ⟨pillarCD,fun _ => Role.noConfusion,grounded_stable _ ground,
        freeCornerCD _ _ free (fun _ => Role.noConfusion) ground Role.noConfusion⟩
    · have tight : TightWordCD core := tightCheckCD_sound _ solid
      let near := trimCD pillarCD core.length
      have filled (z : Fin 5) : z.val < core.length ↔ near z ≠ .empty := by
        by_cases low : z.val < core.length <;> simp [near,trimCD,pillarCD,low]
      have sideReady : ReadyCD blankCD near := ⟨fun z _ live => (filled _).mp (by
        have low := (filled z).mpr live
        change z.val - 1 < core.length; omega),by simp [blankCD]⟩
      have ready : ReadyCD (wordCD core) near := ⟨sideReady.1,fun z _ live => Or.inl (by
        have low := (tightWordCD_packed _ tight z).mp live
        exact (tightWordCD_packed _ tight _).mpr (by change z.val-1 < core.length; omega))⟩
      have free (z : Fin 5) : near z ≠ .C := by simp [near,trimCD,pillarCD]; split <;> decide
      have foot : near 0 ≠ .empty := (filled 0).mp (by
        obtain ⟨pos,_,_,_,_⟩ := tight
        change startsWithPinsCD core < core.length at pos
        change 0 < core.length; omega)
      exact extendCoreCD col core near (supportedCoreCD col member near ready filled free)
        (attachCD core tight near sideReady free foot)
  · obtain ⟨r,listed,key⟩ := List.any_eq_true.mp gap
    have same : r.core = core := beq_iff_eq.mp key
    have materials := releaseMaterialsCD r listed
    have ready := materials.2.2.2.1
    have filled := releaseHelperCD r listed
    have made := listedReleaseCD r listed
    rw [same] at ready filled made
    exact extendCoreCD col core _ (supportedCoreCD col member _ ready filled materials.2.2.2.2.1) made

theorem sixFive_peel_spatialMake (x : Skeleton sixFive) (half : Half65 x) (rules : A x)
    (fixed : Stable x) (peels : peels65 x = true) : SpatialMake x :=
  sixFive_peel_spatialMake_of_corners x half rules fixed peels hasCornerDonors65

theorem sixFive_peel_make (x : Shape sixFive) (half : Half65 (erase x)) (rules : A (erase x))
    (fixed : Stable (erase x)) (peels : peels65 (erase x) = true) : Make x :=
  sixFive_peel_make_of_corners x half rules fixed peels hasCornerDonors65

end TMAM
