import TMAM.SixFivePeel

namespace TMAM

private def cell65 (col : List Role) (z : Nat) : Role := col[z]?.getD .empty

private def word65 (col : List Role) (z : Fin 5) : Role := cell65 col z.val

private def three65 (l m r : Fin 5 → Role) : Skeleton sixFive := fun z q =>
  if q = 0 then l z else if q = 1 then m z else if q = 2 then r z else .empty

private def triple65 (l m r : List Role) : Skeleton sixFive := three65 (word65 l) (word65 m) (word65 r)

private def column65 (x : Skeleton sixFive) (q : Fin 6) : List Role := (List.finRange 5).map (fun z => x z q)

private def material65 (c : Role) : Bool := c != .empty && c != .P

private theorem material65_iff (c : Role) : material65 c = true ↔ c ≠ .empty ∧ c ≠ .P := by
  simp [material65, Bool.and_eq_true, bne_iff_ne]

/-- Bottom rows of non-pin runs with an empty cell immediately below. -/
private def gaps65 (mid : List Role) : List Nat :=
  (List.range 5).filter fun z => 0 < z && cell65 mid (z-1) == .empty && material65 (cell65 mid z)

private def run65 (mid : List Role) (z w : Nat) : Bool :=
  w == z || (z < w && (List.range 5).all fun i => if z ≤ i && i ≤ w then cell65 mid i == .C else true)

private def joins65 (mid side : List Role) (z : Nat) : Bool :=
  (List.range 5).any fun w => material65 (cell65 side w) && run65 mid z w

private def only65 (mid side : List Role) (yes no : Nat) : Bool := joins65 mid side yes && !joins65 mid side no

/-- A stable three-column candidate, with the lower hanging run facing left. -/
def BidirectionalFailLeft65 (l m r : List Role) : Prop :=
  l ∈ admissibleColumns65 ∧ m ∈ admissibleColumns65 ∧ r ∈ admissibleColumns65 ∧
    (∃ a b, gaps65 m = [a,b] ∧ only65 m l a b = true ∧ only65 m r b a = true) ∧
    Stable (triple65 l m r)

/-- Admissible words with two hanging non-pin runs. -/
def bidirectionalFailMiddle65 : List (List Role) :=
  admissibleColumns65.filter fun m => (gaps65 m).length == 2

theorem bidirectionalFailMiddle_count_eq_22 : bidirectionalFailMiddle65.length = 22 := by decide +kernel

/-- The two hanging runs occur in strictly increasing bottom-row order. -/
theorem mem_bidirectionalFailMiddle65 (m : List Role) : m ∈ bidirectionalFailMiddle65 ↔
    m ∈ admissibleColumns65 ∧ ∃ a b, a < b ∧ gaps65 m = [a,b] := by
  simp only [bidirectionalFailMiddle65,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨rules,len⟩
    have increasing : (gaps65 m).Pairwise (· < ·) := List.pairwise_lt_range.filter _
    match e : gaps65 m with
    | [a,b] => exact ⟨rules,a,b,(List.pairwise_cons.mp (e ▸ increasing)).1 b (by simp),rfl⟩
    | [] | [_] | _ :: _ :: _ :: _ => simp_all
  · rintro ⟨rules,a,b,_,h⟩
    exact ⟨rules,by rw [h]; rfl⟩

private theorem gaps65_le_two : admissibleColumns65.all (fun m => (gaps65 m).length ≤ 2) = true := by
  decide +kernel

private theorem columns65 : ∀ q : Fin 6, q = 0 ∨ q = 1 ∨ q = 2 ∨ 3 ≤ q.val := by decide

private theorem cell_column65 (x : Skeleton sixFive) (q : Fin 6) (z : Nat) :
    cell65 (column65 x q) z = Grid.raw .empty x ⟨z,q⟩ := by
  by_cases hz : z < 5
  · have inside : z < (column65 x q).length := by simpa [column65] using hz
    rw [Grid.raw,dite_eq_left hz,cell65,List.getElem?_eq_getElem inside]
    simp [column65]
  · have out : (column65 x q).length ≤ z := by simpa [column65] using Nat.le_of_not_gt hz
    rw [Grid.raw,dite_eq_right hz,cell65,List.getElem?_eq_none out]
    rfl

private theorem triple_columns65 {x : Skeleton sixFive} (half : Half65 x) :
    triple65 (column65 x 0) (column65 x 1) (column65 x 2) = x := by
  funext z q
  rcases columns65 q with rfl | rfl | rfl | outside
  · simpa [triple65,three65,word65,Grid.raw] using cell_column65 x 0 z.val
  · simpa [triple65,three65,word65,Grid.raw] using cell_column65 x 1 z.val
  · simpa [triple65,three65,word65,Grid.raw] using cell_column65 x 2 z.val
  · have n0 : q ≠ 0 := fun h => by subst q; contradiction
    have n1 : q ≠ 1 := fun h => by subst q; contradiction
    have n2 : q ≠ 2 := fun h => by subst q; contradiction
    simp [triple65,three65,n0,n1,n2,half.2 z q outside]

private theorem peelRight_column65 (x : Skeleton sixFive) :
    peelsRight65 x = (gaps65 (column65 x 1)).all (joins65 (column65 x 1) (column65 x 0)) := by
  change (List.range 5).all (fun z => if 0 < z && Grid.raw .empty x ⟨z-1,1⟩ == .empty &&
    material65 (Grid.raw .empty x ⟨z,1⟩) then joins65 (column65 x 1) (column65 x 0) z else true) = _
  simp only [gaps65,joins65,run65,List.all_filter,cell_column65]
  congr 1
  funext z
  cases (0 < z && Grid.raw .empty x ⟨z-1,1⟩ == .empty && material65 (Grid.raw .empty x ⟨z,1⟩)) <;> rfl

private theorem peelLeft_column65 (x : Skeleton sixFive) :
    peelsLeft65 x = (gaps65 (column65 x 1)).all (joins65 (column65 x 1) (column65 x 2)) := by
  change (List.range 5).all (fun z => if 0 < z && Grid.raw .empty x ⟨z-1,1⟩ == .empty &&
    material65 (Grid.raw .empty x ⟨z,1⟩) then joins65 (column65 x 1) (column65 x 2) z else true) = _
  simp only [gaps65,joins65,run65,List.all_filter,cell_column65]
  congr 1
  funext z
  cases (0 < z && Grid.raw .empty x ⟨z-1,1⟩ == .empty && material65 (Grid.raw .empty x ⟨z,1⟩)) <;> rfl

private theorem run65_of_crystals {m : List Role} {a b : Nat}
    (h : b = a ∨ (a < b ∧ ∀ i, a ≤ i → i ≤ b → cell65 m i = .C)) : run65 m a b = true := by
  rcases h with rfl | ⟨lt,chain⟩
  · simp [run65]
  · apply Bool.or_eq_true_iff.mpr
    refine .inr (Bool.and_eq_true_iff.mpr ⟨decide_eq_true lt,List.all_eq_true.mpr ?_⟩)
    intro i _
    by_cases lo : a ≤ i <;> by_cases hi : i ≤ b <;> simp [lo,hi,chain i]

/-- If neither flank touches a hanging run, its whole adhesion group stays in
that single vertical run. The group then has neither ground nor lower support. -/
private theorem stableMiddle_contact65 (x : Skeleton sixFive) (fixed : Stable x) (z : Nat)
    (hz : z ∈ gaps65 (column65 x 1)) :
    joins65 (column65 x 1) (column65 x 0) z = true ∨
    joins65 (column65 x 1) (column65 x 2) z = true := by
  let raw := Grid.raw .empty x
  let groups := adhesionGroups raw 5
  have fit := List.mem_range.mp (List.mem_filter.mp hz).1
  have gapFacts : (0 < z ∧ raw ⟨z-1,1⟩ = .empty) ∧ material65 (raw ⟨z,1⟩) = true := by
    simpa only [gaps65,cell_column65,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using (List.mem_filter.mp hz).2
  obtain ⟨⟨pos,gap⟩,mat⟩ := gapFacts
  apply Classical.byContradiction
  intro no
  let Run (w : Nat) := w = z ∨ (z < w ∧ ∀ i, z ≤ i → i ≤ w → raw ⟨i,1⟩ = .C)
  have bound {w : Nat} (h : Run w) : z ≤ w := by rcases h with h | ⟨h,_⟩ <;> omega
  have hit (w : Nat) (hw : w < 5) (q : Fin 6) (mat : material65 (raw ⟨w,q⟩) = true) (run : Run w) :
      joins65 (column65 x 1) (column65 x q) z = true := by
    apply List.any_eq_true.mpr
    refine ⟨w,List.mem_range.mpr hw,Bool.and_eq_true_iff.mpr ⟨?_,run65_of_crystals ?_⟩⟩
    · simpa only [cell_column65] using mat
    · simpa only [cell_column65] using run
  have start : (⟨z,1⟩ : Site 6) ∈ occupied raw 5 :=
    (occupied_iff _ _ _).mpr ⟨fit,((material65_iff _).mp mat).1⟩
  obtain ⟨g,hg,root⟩ := adhesionGroups_cover raw 5 start
  have follows {p : Site 6} (path : ConnectedIn (occupied raw 5) (connected raw) p ⟨z,1⟩) :
      p.q = 1 ∧ Run p.z := by
    induction path with
    | @seed p _ same =>
      have eq : p = ⟨z,1⟩ := of_decide_eq_true same
      subst p
      exact ⟨rfl,.inl rfl⟩
    | @step p r live edge _ ih =>
      obtain ⟨w,q⟩ := p
      obtain ⟨v,s⟩ := r
      change s = 1 ∧ Run v at ih
      obtain ⟨rfl,run⟩ := ih
      change q = 1 ∧ Run w
      have near : connected raw ⟨v,1⟩ ⟨w,q⟩ = true := connected_symmetric raw ⟨w,q⟩ ⟨v,1⟩ ▸ edge
      simp only [connected,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at near
      rcases near with ⟨⟨⟨cv,cw⟩,same⟩,rows⟩ | ⟨⟨⟨⟨⟨_,ne⟩,_⟩,np⟩,row⟩,arc⟩
      · change (1 : Fin 6) = q at same
        subst q
        change v+1 = w ∨ w+1 = v at rows
        change raw ⟨v,1⟩ = .C at cv
        change raw ⟨w,1⟩ = .C at cw
        have lo := bound run
        have lower : z ≤ w := by
          apply Classical.byContradiction
          intro h
          have eq : w = z-1 := by omega
          exact Role.noConfusion (cw.symm.trans (eq.symm ▸ gap))
        refine ⟨rfl,?_⟩
        by_cases hw : w = z
        · exact .inl hw
        refine .inr ⟨by omega,?_⟩
        intro i iz iw
        by_cases last : i = w
        · exact last.symm ▸ cw
        rcases run with eq | ⟨_,chain⟩
        · have iv : i = v := by omega
          exact iv.symm ▸ cv
        · exact chain i iz (by omega)
      · have h : ∀ q : Fin 6, ringAdjacent 1 q = true → q = 0 ∨ q = 2 := by decide
        have hw := ((occupied_iff raw 5 _).mp live).1
        change v = w at row
        subst v
        have mat := (material65_iff _).mpr ⟨ne,np⟩
        rcases h q arc with rfl | rfl
        · exact (no (.inl (hit w hw 0 mat run))).elim
        · exact (no (.inr (hit w hw 2 mat run))).elim
  have confined {p : Site 6} (hp : p ∈ g) : p.q = 1 ∧ Run p.z :=
    follows (adhesionGroups_connectedIn raw 5 hg hp root)
  rcases stationaryGroups_supported groups (stationaryGroups_of_stable x fixed g hg) with ground | ⟨h,hh,different,stops⟩
  · obtain ⟨p,hp,zero⟩ := List.any_eq_true.mp ground
    have low := bound (confined hp).2
    have atGround : p.z = 0 := beq_iff_eq.mp zero
    omega
  · obtain ⟨p,hp,below⟩ := List.any_eq_true.mp stops
    obtain ⟨t,ht,edge⟩ := List.any_eq_true.mp below
    obtain ⟨col,row⟩ := Bool.and_eq_true_iff.mp edge
    obtain ⟨pq,run⟩ := confined hp
    have tq : t.q = 1 := (beq_iff_eq.mp col).symm.trans pq
    have live := adhesionGroups_occupied raw 5 (stationaryGroups_subset groups hh) ht
    obtain ⟨w,q⟩ := p
    obtain ⟨u,s⟩ := t
    change q = 1 at pq
    change s = 1 at tq
    have level : w = u+1 := beq_iff_eq.mp row
    subst q s w
    change Run (u+1) at run
    rcases run with bottom | ⟨higher,chain⟩
    · have eq : u = z-1 := by omega
      exact ((occupied_iff _ _ _).mp live).2 (eq.symm ▸ gap)
    · have lo := chain u (by omega) (by omega)
      have hi := chain (u+1) (by omega) (by omega)
      have bond : connected raw ⟨u,1⟩ ⟨u+1,1⟩ = true := by simp [connected,lo,hi]
      have member := adhesionGroups_closed raw 5 hg hp (.step live bond
        (.seed (adhesionGroups_occupied raw 5 hg hp) (by simp)))
      exact different (adhesionGroups_eq_of_shared raw 5 hg (stationaryGroups_subset groups hh) member ht)

/-- A candidate has exactly one orientation with the lower run facing left. -/
theorem bidirectionalFailLeft65_disjoint (l m r : List Role) :
    BidirectionalFailLeft65 l m r → ¬ BidirectionalFailLeft65 r m l := by
  rintro ⟨_,_,_,⟨a,b,h,left,_⟩,_⟩ ⟨_,_,_,⟨c,d,k,_,right⟩,_⟩
  rw [h] at k
  obtain ⟨rfl,rfl⟩ := List.cons.inj k |>.imp_right (fun e => (List.cons.inj e).1)
  simp [only65] at left right
  simp [left.1] at right

private theorem triple65_mirror (l m r : List Role) : mirror65 (triple65 l m r) = triple65 r m l := by
  funext z q
  have h : ∀ q : Fin 6, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by decide
  rcases h q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Every stable double peeling failure has a unique normalized orientation. -/
theorem bidirectionalFail65_orientation (x : Skeleton sixFive) (half : Half65 x) (rules : A x)
    (fixed : Stable x) (failed : peels65 x = false) :
    let l := column65 x 0
    let m := column65 x 1
    let r := column65 x 2
    x = triple65 l m r ∧ mirror65 x = triple65 r m l ∧
      ((BidirectionalFailLeft65 l m r ∧ ¬ BidirectionalFailLeft65 r m l) ∨
       (BidirectionalFailLeft65 r m l ∧ ¬ BidirectionalFailLeft65 l m r)) := by
  dsimp only
  let l := column65 x 0
  let m := column65 x 1
  let r := column65 x 2
  have admiss (q : Fin 6) : column65 x q ∈ admissibleColumns65 :=
    (mem_admissibleColumns65 _).mpr ((admissibleCol65_iff_A x).mpr rules q)
  have eq : triple65 l m r = x := triple_columns65 half
  have mirror : mirror65 x = triple65 r m l := (congrArg mirror65 eq.symm).trans (triple65_mirror l m r)
  refine ⟨eq.symm,mirror,?_⟩
  have left := List.all_eq_true.mp gaps65_le_two _ (admiss 1)
  have bound : (gaps65 m).length ≤ 2 := of_decide_eq_true left
  have fail : ((gaps65 m).all (joins65 m r) || (gaps65 m).all (joins65 m l)) = false := by
    simpa only [peels65,peelLeft_column65,peelRight_column65] using failed
  have contact (a : Nat) (h : a ∈ gaps65 m) : joins65 m l a = true ∨ joins65 m r a = true :=
    stableMiddle_contact65 x fixed a h
  generalize e : gaps65 m = gaps at bound fail contact
  rcases gaps with _ | ⟨a,_ | ⟨b,_ | ⟨c,rest⟩⟩⟩
  · simp at fail
  · rcases contact a (by simp) with h | h <;> simp [h] at fail
  · have ca := contact a (by simp)
    have cb := contact b (by simp)
    change (joins65 m r a && (joins65 m r b && true) ||
      joins65 m l a && (joins65 m l b && true)) = false at fail
    have directions : (only65 m l a b = true ∧ only65 m r b a = true) ∨
        (only65 m r a b = true ∧ only65 m l b a = true) := by
      have split : ∀ a b c d : Bool, (a = true ∨ c = true) → (b = true ∨ d = true) →
          (c && (d && true) || a && (b && true)) = false →
          ((a && !b) = true ∧ (d && !c) = true) ∨ ((c && !d) = true ∧ (b && !a) = true) := by decide
      exact split _ _ _ _ ca cb fail
    rcases directions with ⟨la,rb⟩ | ⟨ra,lb⟩
    · have yes : BidirectionalFailLeft65 l m r := ⟨admiss 0,admiss 1,admiss 2,⟨a,b,e,la,rb⟩,eq.symm ▸ fixed⟩
      exact .inl ⟨yes,bidirectionalFailLeft65_disjoint _ _ _ yes⟩
    · have yes : BidirectionalFailLeft65 r m l :=
        ⟨admiss 2,admiss 1,admiss 0,⟨a,b,e,ra,lb⟩,mirror ▸ stable_mirror65 fixed⟩
      exact .inr ⟨yes,bidirectionalFailLeft65_disjoint _ _ _ yes⟩
  · simp at bound

private theorem readWord65 (w : List Role) (h : w.length = 5) :
    (List.finRange 5).map (word65 w) = w := by
  apply List.ext_getElem
  · simp [h]
  · intro i left right
    simp [word65,cell65,List.getElem?_eq_getElem right]

private theorem triple65_reads (l m r : List Role) (hl : l.length = 5) (hm : m.length = 5) (hr : r.length = 5) :
    column65 (triple65 l m r) 0 = l ∧ column65 (triple65 l m r) 1 = m ∧ column65 (triple65 l m r) 2 = r :=
  ⟨readWord65 l hl,readWord65 m hm,readWord65 r hr⟩

/-- A normalized key reconstructs an admissible, stable half with two failed peels. -/
theorem bidirectionalFailLeft65_reconstruct (l m r : List Role) (key : BidirectionalFailLeft65 l m r) :
    Half65 (triple65 l m r) ∧ A (triple65 l m r) ∧ Stable (triple65 l m r) ∧
      peels65 (triple65 l m r) = false := by
  obtain ⟨hl,hm,hr,⟨a,b,gaps,la,rb⟩,fixed⟩ := key
  have al := (mem_admissibleColumns65 _).mp hl
  have am := (mem_admissibleColumns65 _).mp hm
  have ar := (mem_admissibleColumns65 _).mp hr
  obtain ⟨readL,readM,readR⟩ := triple65_reads l m r ((admissibleCol65_iff _).mp al).1
    ((admissibleCol65_iff _).mp am).1 ((admissibleCol65_iff _).mp ar).1
  have ha : a ∈ gaps65 m := by rw [gaps]; simp
  have fit := List.mem_range.mp (List.mem_filter.mp ha).1
  have solid : material65 (cell65 m a) = true := (Bool.and_eq_true_iff.mp (List.mem_filter.mp ha).2).2
  have outside (z : Fin 5) (q : Fin 6) (qOut : 3 ≤ q.val) : triple65 l m r z q = .empty := by
    have h : ∀ q : Fin 6, 3 ≤ q.val → q ≠ 0 ∧ q ≠ 1 ∧ q ≠ 2 := by decide
    obtain ⟨h0,h1,h2⟩ := h q qOut
    simp [triple65,three65,h0,h1,h2]
  refine ⟨⟨⟨⟨a,fit⟩,1,((material65_iff _).mp solid).1⟩,outside⟩,?_,fixed,?_⟩
  · apply (admissibleCol65_iff_A _).mp
    intro q
    change admissibleCol65 (column65 (triple65 l m r) q) = true
    rcases columns65 q with rfl | rfl | rfl | qOut
    · rwa [readL]
    · rwa [readM]
    · rwa [readR]
    · have blank : column65 (triple65 l m r) q = [.empty,.empty,.empty,.empty,.empty] := by
        simp only [column65,fun z => outside z q qOut]; rfl
      rw [blank]; decide
  · rw [peels65,peelLeft_column65,peelRight_column65,readL,readM,readR,gaps]
    have notL : joins65 m l b = false := by simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp la).2
    have notR : joins65 m r a = false := by simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp rb).2
    simp [notL,notR]

/-- Stability is equivalent to every adhesion group having ground or another group below it. -/
theorem stable65_iff_group_support (x : Skeleton sixFive) :
    let groups := adhesionGroups (Grid.raw .empty x) 5
    Stable x ↔ ∀ g ∈ groups, touchesGround g = true ∨ ∃ h ∈ groups, g ≠ h ∧ supports g h = true := by
  dsimp only
  constructor
  · intro fixed g hg
    exact (stationaryGroups_supported _ (stationaryGroups_of_stable x fixed g hg)).imp_right
      (fun ⟨h,hh,ne,holds⟩ => ⟨h,stationaryGroups_subset _ hh,ne,holds⟩)
  · exact fun h => spatialF_eq_when_all_fixed x (stationaryGroups_greatest _ _ (fun _ => id) h)

-- The entry for a vertical run lists its contact rows in the middle column.
-- A run with no contacts stays separate. If it has no support, the flank fails.
-- A support of `some []` reaches the ground or a run with no contacts.
private abbrev Interface65 := List (List Nat × Option (List Nat))

private def materialRows65 (word : List Role) : List Nat :=
  (List.range 5).filter fun z => material65 (cell65 word z)

-- Vertical crystal bonds are the only adhesion edges within a column.
private def columnRunsFrom65 (z : Nat) : List Role → List (Nat × List Nat)
  | [] => []
  | .empty :: rest => columnRunsFrom65 (z+1) rest
  | .C :: rest =>
    match rest, columnRunsFrom65 (z+1) rest with
    | .C :: _, (_,rows) :: runs => (z,z :: rows) :: runs
    | _, runs => (z,[z]) :: runs
  | _ :: rest => (z,[z]) :: columnRunsFrom65 (z+1) rest

private def columnRuns65 (word : List Role) : List (Nat × List Nat) := columnRunsFrom65 0 word

private def summarizeFrom65 (contacts : List Nat) (below : List Nat × List Nat) :
    List (Nat × List Nat) → Option Interface65
  | [] => some []
  | (z,rows) :: rest =>
    let exposed := rows.filter contacts.contains
    let stop := if z == 0 then some [] else if below.1.contains (z-1) then some below.2 else none
    if exposed.isEmpty then
      if stop.isNone then none else summarizeFrom65 contacts (rows,exposed) rest
    else (summarizeFrom65 contacts (rows,exposed) rest).map ((exposed,stop) :: ·)

private def summarize65 (contacts : List Nat) (runs : List (Nat × List Nat)) : Option Interface65 :=
  summarizeFrom65 contacts ([],[]) runs

private def addWeight65 [BEq α] (key : α) : List (α × Nat) → List (α × Nat)
  | [] => [(key,1)]
  | (rep,n) :: tail =>
    if key == rep then (rep,n+1) :: tail else (rep,n) :: addWeight65 key tail

private theorem addWeight65_sum [BEq α] [LawfulBEq α] (score : α → Nat) (key : α)
    (xs : List (α × Nat)) :
    ((addWeight65 key xs).map fun (a,n) => n * score a).sum =
      (xs.map fun (a,n) => n * score a).sum + score key := by
  induction xs with
  | nil => simp [addWeight65]
  | cons head tail ih =>
    obtain ⟨rep,n⟩ := head
    by_cases same : key = rep
    · subst rep
      simp [addWeight65,Nat.add_mul,Nat.add_right_comm]
    · have diff : (key == rep) = false := beq_eq_false_iff_ne.mpr same
      simp [addWeight65,diff,ih,Nat.add_assoc]

private def sharesRow65 (a b : List Nat) : Bool := a.any b.contains

private theorem sharesRow_run65 (m side : List Role) (a : Nat) :
    sharesRow65 ((List.range 5).filter (run65 m a)) (materialRows65 side) = joins65 m side a := by
  apply Bool.eq_iff_iff.mpr
  simp only [sharesRow65,joins65,List.any_eq_true,List.mem_filter,List.contains_iff_mem,materialRows65,
    Bool.and_eq_true]
  constructor
  · rintro ⟨w,⟨fit,run⟩,_,mat⟩
    exact ⟨w,fit,mat,run⟩
  · rintro ⟨w,fit,mat,run⟩
    exact ⟨w,⟨fit,run⟩,fit,mat⟩

private abbrev Flank65 := List Nat × List (Nat × List Nat)

private def flankInterface65 (a b middle : List Nat) (col : Flank65) : Option Interface65 :=
  let (solid,runs) := col
  if sharesRow65 a solid && !sharesRow65 b solid then summarize65 (middle.filter solid.contains) runs
  else none

private theorem flankInterface65_eq (m side : List Role) (a b : Nat) :
    flankInterface65 ((List.range 5).filter (run65 m a)) ((List.range 5).filter (run65 m b))
        (materialRows65 m) (materialRows65 side,columnRuns65 side) =
      if only65 m side a b then summarize65 ((materialRows65 m).filter (materialRows65 side).contains)
          (columnRuns65 side) else none := by
  simp [flankInterface65,only65,sharesRow_run65]

private def bucketBy65 (a b middle : List Nat) (cols : List Flank65) : List (Interface65 × Nat) :=
  cols.foldr (fun col buckets =>
    match flankInterface65 a b middle col with
    | none => buckets
    | some key => addWeight65 key buckets) []

private theorem bucketBy65_sum (a b middle : List Nat) (cols : List Flank65) (score : Interface65 → Nat) :
    ((bucketBy65 a b middle cols).map fun (key,n) => n * score key).sum =
      ((cols.filterMap (flankInterface65 a b middle)).map score).sum := by
  induction cols with
  | nil => rfl
  | cons col tail ih =>
    cases h : flankInterface65 a b middle col with
    | none => simpa [bucketBy65,h] using ih
    | some key =>
      simp only [bucketBy65,List.foldr_cons,h,List.filterMap_cons,List.map_cons,List.sum_cons] at ih ⊢
      exact (addWeight65_sum _ _ _).trans (by rw [ih,Nat.add_comm])

-- Overlapping contact rows identify runs in one adhesion group. A lower run's
-- contact rows test whether a potential support is outside the merged group.
private def mergeContacts65 (parts : List (List Nat)) (part : List Nat) : List (List Nat) :=
  let (hits,rest) := parts.partition (sharesRow65 part)
  (part ++ hits.flatten) :: rest

private def checkInterface65 (links : Interface65) : Bool :=
  let parts := links.foldl (fun found (part,_) => mergeContacts65 found part) []
  parts.all fun part => links.any fun (rows,stop) => sharesRow65 rows part &&
    match stop with
    | none => false
    | some owner => !sharesRow65 owner part

private def candidateFlanks65 : List Flank65 :=
  admissibleColumns65.map fun word => (materialRows65 word,columnRuns65 word)

private abbrev MiddleProfile65 := List Nat × List Nat × List Nat × Interface65

private def middleProfile65 (m : List Role) : Option MiddleProfile65 := do
  let [a,b] := gaps65 m | none
  let solid := materialRows65 m
  let middle ← summarize65 solid (columnRuns65 m)
  return ((List.range 5).filter (run65 m a),(List.range 5).filter (run65 m b),solid,middle)

private def middleBuckets65 : List (MiddleProfile65 × Nat) :=
  (bidirectionalFailMiddle65.filterMap middleProfile65).foldr addWeight65 []

-- Traverse the right buckets once and pass the resulting list to the product.
-- In kernel reduction this avoids re-running the flank scan for each left key.
private def withBuckets65 (k : List (α × β) → Nat) : List (α × β) → Nat
  | [] => k []
  | (key,weight) :: tail => withBuckets65 (fun prepared => k ((key,weight) :: prepared)) tail

private theorem withBuckets65_eq (k : List (α × β) → Nat) (xs : List (α × β)) :
    withBuckets65 k xs = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons entry tail ih => cases entry; exact ih _

private def countProfile65 (flanks : List Flank65) (key : MiddleProfile65) : Nat :=
  let (runA,runB,solid,middle) := key
  let left := bucketBy65 runA runB solid flanks
  let right := bucketBy65 runB runA solid flanks
  withBuckets65 (fun right => (left.map fun (l,n) =>
    n * (right.map fun (r,k) => if checkInterface65 (l ++ middle ++ r) then k else 0).sum).sum) right

/-- Weighted count of the candidates with the lower run facing left. -/
def bidirectionalFail65Count : Nat :=
  (middleBuckets65.map fun (key,weight) => weight * countProfile65 candidateFlanks65 key).sum

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem bidirectionalFail65_count_eq_69744 : bidirectionalFail65Count = 69744 := by decide +kernel

/-- Reflecting the normalized keys gives a disjoint second orientation. -/
def bidirectionalFail65OrientedCount : Nat := bidirectionalFail65Count + bidirectionalFail65Count

theorem bidirectionalFail65_oriented_count_eq_139488 : bidirectionalFail65OrientedCount = 139488 := by
  simp [bidirectionalFail65OrientedCount, bidirectionalFail65_count_eq_69744]

end TMAM
