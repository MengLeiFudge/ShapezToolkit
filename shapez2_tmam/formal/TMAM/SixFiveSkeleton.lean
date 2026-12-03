import TMAM.SixFiveWitness
import TMAM.SixFourSolver
import TMAM.HalfFourArb

namespace TMAM

private def OrdinaryOrCrystal (role : Role) : Prop := role = .N ∨ role = .C

/-- The admissible, oriented skeleton whose vertical crystal spine is in column zero. -/
def NonKSkeletonLeft65 (x : Skeleton sixFive) : Prop :=
  Half65 x ∧ A x ∧
  (x 4 0 = .C ∧ x 3 0 = .C ∧ x 2 0 = .C ∧ x 1 0 = .empty ∧ x 0 0 = .N) ∧
  (x 3 1 = .empty ∧ x 1 1 = .empty ∧ OrdinaryOrCrystal (x 4 1) ∧ OrdinaryOrCrystal (x 2 1)) ∧
  (x 1 2 = .empty ∧ OrdinaryOrCrystal (x 4 2) ∧ OrdinaryOrCrystal (x 3 2) ∧ OrdinaryOrCrystal (x 2 2) ∧
    (x 3 2 = .C → x 2 2 = .N ∧ x 4 2 = .N))

def NonKSkeletonHalf65 (x : Skeleton sixFive) : Prop := NonKSkeletonLeft65 x ∨ NonKSkeletonLeft65 (mirror65 x)

private def ordinaryOrCrystalB (r : Role) : Bool := r == .N || r == .C

private theorem ordinaryOrCrystalB_iff (r : Role) : ordinaryOrCrystalB r = true ↔ OrdinaryOrCrystal r := by
  simp [ordinaryOrCrystalB,OrdinaryOrCrystal,Bool.or_eq_true,beq_iff_eq]

private theorem half65_fins : ∀ q : Fin 6, q = 0 ∨ q = 1 ∨ q = 2 ∨ 3 ≤ q.val := by decide

private theorem levels65 : ∀ z : Fin 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide

private def readColumn65 (x : Skeleton sixFive) (q : Fin 6) : List Role := (List.finRange 5).map (fun z => x z q)

private theorem readColumn65_rows (x : Skeleton sixFive) (q : Fin 6) :
    readColumn65 x q = [x 0 q,x 1 q,x 2 q,x 3 q,x 4 q] := by
  unfold readColumn65
  rw [show List.finRange 5 = [0,1,2,3,4] by decide]
  rfl

/-- Admissible middle-column fillings, ordered from the ground to the top. -/
def middleCol65 : List Role → Bool
  | [a,.empty,b,.empty,d] => ordinaryOrCrystalB b && ordinaryOrCrystalB d && admissible [a,.empty,b,.empty,d]
  | _ => false

/-- Admissible far-column fillings, including the restriction on a crystal at row three. -/
def oppositeCol65 : List Role → Bool
  | [a,.empty,b,c,d] => ordinaryOrCrystalB b && ordinaryOrCrystalB c && ordinaryOrCrystalB d &&
      (!(c == .C) || (b == .N && d == .N)) && admissible [a,.empty,b,c,d]
  | _ => false

private def words65 : Nat → List (List Role)
  | 0 => [[]]
  | size + 1 => [.empty, .N, .C, .P].flatMap fun role => (words65 size).map (role :: ·)

private theorem mem_words65 (col : List Role) : col ∈ words65 col.length := by
  induction col with
  | nil => simp [words65]
  | cons role rest ih =>
    apply List.mem_flatMap.mpr
    refine ⟨role,?_,List.mem_map.mpr ⟨rest,ih,rfl⟩⟩
    cases role <;> simp

def middleColumns65 : List (List Role) := (words65 5).filter middleCol65

def oppositeColumns65 : List (List Role) := (words65 5).filter oppositeCol65

theorem middleCol_count_eq_8 : middleColumns65.length = 8 := by decide +kernel

theorem oppositeCol_count_eq_12 : oppositeColumns65.length = 12 := by decide +kernel

private def spine65 : List Role := [.N,.empty,.C,.C,.C]

private def columnCell65 (col : List Role) (z : Fin 5) : Role := col[z.val]?.getD .empty

private theorem readColumn65_point (x : Skeleton sixFive) (q : Fin 6) (z : Fin 5) :
    columnCell65 (readColumn65 x q) z = x z q := by
  rw [readColumn65_rows]
  rcases levels65 z with rfl | rfl | rfl | rfl | rfl <;> rfl

private def withSkeleton65 (m r : List Role) : Skeleton sixFive := fun z q =>
  if q = 0 then columnCell65 spine65 z else if q = 1 then columnCell65 m z else
    if q = 2 then columnCell65 r z else .empty

private theorem middle_length {col : List Role} (hit : middleCol65 col = true) : col.length = 5 := by
  unfold middleCol65 at hit
  split at hit <;> first | rfl | simp at hit

private theorem opposite_length {col : List Role} (hit : oppositeCol65 col = true) : col.length = 5 := by
  unfold oppositeCol65 at hit
  split at hit <;> first | rfl | simp at hit

private theorem fiveList {col : List Role} (len : col.length = 5) :
    ∃ a b c d e, col = [a,b,c,d,e] := by
  rcases col with _ | ⟨a,col⟩
  · simp at len
  rcases col with _ | ⟨b,col⟩
  · simp at len
  rcases col with _ | ⟨c,col⟩
  · simp at len
  rcases col with _ | ⟨d,col⟩
  · simp at len
  rcases col with _ | ⟨e,col⟩
  · simp at len
  cases col with
  | nil => exact ⟨a,b,c,d,e,rfl⟩
  | cons f col => simp at len

private theorem withSkeleton65_reads (m r : List Role) (mLen : m.length = 5) (rLen : r.length = 5) :
    readColumn65 (withSkeleton65 m r) 0 = spine65 ∧ readColumn65 (withSkeleton65 m r) 1 = m ∧
      readColumn65 (withSkeleton65 m r) 2 = r := by
  obtain ⟨a,b,c,d,e,rfl⟩ := fiveList mLen
  obtain ⟨f,g,h,i,j,rfl⟩ := fiveList rLen
  simp only [readColumn65_rows]
  exact ⟨rfl,rfl,rfl⟩

private theorem middleCol65_fields {a b c d e : Role} : middleCol65 [a,b,c,d,e] = true ↔
    b = .empty ∧ d = .empty ∧ OrdinaryOrCrystal c ∧ OrdinaryOrCrystal e ∧ admissible [a,b,c,d,e] = true := by
  cases b <;> cases d <;> simp [middleCol65,ordinaryOrCrystalB_iff,Bool.and_eq_true,and_assoc]

private theorem oppositeCol65_fields {a b c d e : Role} : oppositeCol65 [a,b,c,d,e] = true ↔
    b = .empty ∧ OrdinaryOrCrystal c ∧ OrdinaryOrCrystal d ∧ OrdinaryOrCrystal e ∧
    (d = .C → c = .N ∧ e = .N) ∧ admissible [a,b,c,d,e] = true := by
  cases b <;> cases d <;> simp [oppositeCol65,ordinaryOrCrystalB_iff,OrdinaryOrCrystal,
    Bool.and_eq_true,beq_iff_eq,and_assoc]

private theorem withSkeleton65_valid {m r : List Role} (middle : middleCol65 m = true)
    (opposite : oppositeCol65 r = true) : NonKSkeletonLeft65 (withSkeleton65 m r) := by
  let x := withSkeleton65 m r
  obtain ⟨read0,read1,read2⟩ := withSkeleton65_reads m r (middle_length middle) (opposite_length opposite)
  have middle' : middleCol65 [x 0 1,x 1 1,x 2 1,x 3 1,x 4 1] = true := by
    rwa [← readColumn65_rows,read1]
  have opposite' : oppositeCol65 [x 0 2,x 1 2,x 2 2,x 3 2,x 4 2] = true := by
    rwa [← readColumn65_rows,read2]
  obtain ⟨gap1,gap3,m2,m4,mRule⟩ := middleCol65_fields.mp middle'
  obtain ⟨gap2,r2,r3,r4,stop,rRule⟩ := oppositeCol65_fields.mp opposite'
  have outside (z : Fin 5) (q : Fin 6) (over : 3 ≤ q.val) : x z q = .empty := by
    have neq : q ≠ 0 ∧ q ≠ 1 ∧ q ≠ 2 := by
      refine ⟨?_,?_,?_⟩ <;> intro e <;> subst q <;> simp at over
    simp [x,withSkeleton65,neq.1,neq.2.1,neq.2.2]
  refine ⟨⟨⟨0,0,by change Role.N ≠ .empty; decide⟩,outside⟩,?_,⟨rfl,rfl,rfl,rfl,rfl⟩,⟨gap3,gap1,m4,m2⟩,
    ⟨gap2,r4,r3,r2,stop⟩⟩
  intro q
  rcases half65_fins q with rfl | rfl | rfl | large
  · change admissible (readColumn65 x 0) = true
    rw [read0]
    decide
  · change admissible (readColumn65 x 1) = true
    rw [readColumn65_rows]
    exact mRule
  · change admissible (readColumn65 x 2) = true
    rw [readColumn65_rows]
    exact rRule
  · change admissible (readColumn65 x q) = true
    rw [readColumn65_rows]
    simp only [outside _ _ large]
    decide

private theorem skeleton65_reconstruct {x : Skeleton sixFive} (form : NonKSkeletonLeft65 x) :
    middleCol65 (readColumn65 x 1) = true ∧ oppositeCol65 (readColumn65 x 2) = true ∧
      withSkeleton65 (readColumn65 x 1) (readColumn65 x 2) = x := by
  obtain ⟨half,rules,⟨a4,a3,a2,a1,a0⟩,⟨m3,m1,m4,m2⟩,⟨r1,r4,r3,r2,stop⟩⟩ := form
  have mRule : admissible (readColumn65 x 1) = true := rules 1
  have rRule : admissible (readColumn65 x 2) = true := rules 2
  rw [readColumn65_rows] at mRule rRule
  refine ⟨?_,?_,?_⟩
  · rw [readColumn65_rows]
    exact middleCol65_fields.mpr ⟨m1,m3,m2,m4,mRule⟩
  · rw [readColumn65_rows]
    exact oppositeCol65_fields.mpr ⟨r1,r2,r3,r4,stop,rRule⟩
  · funext z q
    rcases half65_fins q with rfl | rfl | rfl | large
    · change columnCell65 spine65 z = x z 0
      rcases levels65 z with rfl | rfl | rfl | rfl | rfl
      · exact a0.symm
      · exact a1.symm
      · exact a2.symm
      · exact a3.symm
      · exact a4.symm
    · exact readColumn65_point x 1 z
    · exact readColumn65_point x 2 z
    · have neq : q ≠ 0 ∧ q ≠ 1 ∧ q ≠ 2 := by
        refine ⟨?_,?_,?_⟩ <;> intro e <;> subst q <;> simp at large
      simp [withSkeleton65,neq.1,neq.2.1,neq.2.2,half.2 z q large]

theorem nonKSkeletonLeft65_disjoint_mirror (x : Skeleton sixFive) (left : NonKSkeletonLeft65 x)
    (right : NonKSkeletonLeft65 (mirror65 x)) : False := by
  have atThree : x 3 2 = .C := right.2.2.1.2.1
  have atTwo : x 2 2 = .C := right.2.2.1.2.2.1
  exact Role.noConfusion (atTwo.symm.trans (left.2.2.2.2.2.2.2.2 atThree).1)

/-- The left-spine family is enumerated by a product of two independently checked columns. -/
def leftSkeletons65 : List (Skeleton sixFive) :=
  middleColumns65.flatMap fun m => oppositeColumns65.map (withSkeleton65 m)

def halfSkeletons65 : List (Skeleton sixFive) := leftSkeletons65 ++ leftSkeletons65.map mirror65

theorem mem_leftSkeletons65 (x : Skeleton sixFive) : x ∈ leftSkeletons65 ↔ NonKSkeletonLeft65 x := by
  constructor
  · intro member
    obtain ⟨m,hm,hr⟩ := List.mem_flatMap.mp member
    obtain ⟨r,atR,rfl⟩ := List.mem_map.mp hr
    exact withSkeleton65_valid (List.mem_filter.mp hm).2 (List.mem_filter.mp atR).2
  · intro form
    obtain ⟨m,r,eq⟩ := skeleton65_reconstruct form
    have hm : readColumn65 x 1 ∈ words65 5 := by simpa [readColumn65] using mem_words65 (readColumn65 x 1)
    have hr : readColumn65 x 2 ∈ words65 5 := by simpa [readColumn65] using mem_words65 (readColumn65 x 2)
    exact List.mem_flatMap.mpr ⟨_,List.mem_filter.mpr ⟨hm,m⟩,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨hr,r⟩,eq⟩⟩

theorem mem_halfSkeletons65 (x : Skeleton sixFive) : x ∈ halfSkeletons65 ↔ NonKSkeletonHalf65 x := by
  constructor
  · intro member
    rcases List.mem_append.mp member with left | right
    · exact Or.inl ((mem_leftSkeletons65 _).mp left)
    · obtain ⟨y,atLeft,rfl⟩ := List.mem_map.mp right
      exact Or.inr ((mirror65_twice y).symm ▸ (mem_leftSkeletons65 y).mp atLeft)
  · intro form
    rcases form with left | right
    · exact List.mem_append_left _ ((mem_leftSkeletons65 x).mpr left)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨mirror65 x,(mem_leftSkeletons65 _).mpr right,mirror65_twice x⟩)

private theorem middleColumns65_nodup : middleColumns65.Nodup := by decide +kernel

private theorem oppositeColumns65_nodup : oppositeColumns65.Nodup := by decide +kernel

private theorem middle_mem_length {col : List Role} (mem : col ∈ middleColumns65) : col.length = 5 :=
  middle_length (List.mem_filter.mp mem).2

private theorem opposite_mem_length {col : List Role} (mem : col ∈ oppositeColumns65) : col.length = 5 :=
  opposite_length (List.mem_filter.mp mem).2

private theorem leftSkeletons65_nodup : leftSkeletons65.Nodup := by
  change List.Pairwise (· ≠ ·) (middleColumns65.flatMap fun m => oppositeColumns65.map (withSkeleton65 m))
  apply List.pairwise_flatMap.mpr
  constructor
  · intro m hm
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ oppositeColumns65_nodup
    intro r s hr hs different same
    have a := (withSkeleton65_reads m r (middle_mem_length hm) (opposite_mem_length hr)).2.2
    have b := (withSkeleton65_reads m s (middle_mem_length hm) (opposite_mem_length hs)).2.2
    exact different (a.symm.trans ((congrArg (readColumn65 · 2) same).trans b))
  · apply List.Pairwise.imp_of_mem _ middleColumns65_nodup
    intro a b ha hb ne x hx y hy eq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hy
    have ac := (withSkeleton65_reads a r (middle_mem_length ha) (opposite_mem_length hr)).2.1
    have bc := (withSkeleton65_reads b s (middle_mem_length hb) (opposite_mem_length hs)).2.1
    exact ne (ac.symm.trans ((congrArg (readColumn65 · 1) eq).trans bc))

theorem nonKSkeletonLeft65_count_eq_96 : leftSkeletons65.length = 96 ∧ leftSkeletons65.Nodup := by
  refine ⟨?_,leftSkeletons65_nodup⟩
  simp [leftSkeletons65,List.length_flatMap,List.map_const',middleCol_count_eq_8,oppositeCol_count_eq_12]

theorem nonKSkeletonHalf65_count_eq_192 : halfSkeletons65.length = 192 ∧ halfSkeletons65.Nodup := by
  refine ⟨by simp [halfSkeletons65,nonKSkeletonLeft65_count_eq_96.1],?_⟩
  change List.Pairwise (· ≠ ·) (leftSkeletons65 ++ leftSkeletons65.map mirror65)
  apply List.pairwise_append.mpr
  refine ⟨leftSkeletons65_nodup,?_,?_⟩
  · rw [List.pairwise_map]
    apply List.Pairwise.imp _ leftSkeletons65_nodup
    intro x y ne same
    exact ne ((mirror65_twice x).symm.trans ((congrArg mirror65 same).trans (mirror65_twice y)))
  · intro x hx y hy same
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact nonKSkeletonLeft65_disjoint_mirror z ((mem_leftSkeletons65 _).mp hz)
      (same ▸ (mem_leftSkeletons65 _).mp hx)

private theorem ordinaryOrCrystal_live {r : Role} (material : OrdinaryOrCrystal r) : r ≠ .empty := by
  rcases material with h | h <;> simp [h]

private theorem ordinaryOrCrystal_nonPin {r : Role} (material : OrdinaryOrCrystal r) : r ≠ .P := by
  rcases material with h | h <;> simp [h]

private theorem nonKLeft_gap {x : Skeleton sixFive} (form : NonKSkeletonLeft65 x) (q : Fin 6) :
    Grid.raw .empty x ⟨1,q⟩ = .empty := by
  obtain ⟨half,_,⟨_,_,_,a,_⟩,⟨_,b,_,_⟩,⟨c,_,_,_,_⟩⟩ := form
  change x 1 q = .empty
  rcases half65_fins q with rfl | rfl | rfl | outside
  · exact a
  · exact b
  · exact c
  · exact half.2 1 q outside

private theorem nonKLeft_high {x : Skeleton sixFive} (form : NonKSkeletonLeft65 x) {p : Site 6}
    (live : p ∈ occupied (Grid.raw .empty x) 5) (high : 2 ≤ p.z) : OrdinaryOrCrystal (Grid.raw .empty x p) := by
  obtain ⟨half,_,⟨a4,a3,a2,_,_⟩,⟨m3,_,m4,m2⟩,⟨_,r4,r3,r2,_⟩⟩ := form
  obtain ⟨inside,material⟩ := (occupied_iff _ _ _).mp live
  obtain ⟨z,q⟩ := p
  have atRow : z = 2 ∨ z = 3 ∨ z = 4 := by change z < 5 at inside; change 2 ≤ z at high; omega
  rcases half65_fins q with rfl | rfl | rfl | outside
  · rcases atRow with rfl | rfl | rfl
    · exact Or.inr a2
    · exact Or.inr a3
    · exact Or.inr a4
  · rcases atRow with rfl | rfl | rfl
    · exact m2
    · exact (material m3).elim
    · exact m4
  · rcases atRow with rfl | rfl | rfl
    · exact r2
    · exact r3
    · exact r4
  · exact (material ((dite_eq_left inside).trans (half.2 ⟨z,inside⟩ q outside))).elim

private theorem nonKLeft_stable {x : Skeleton sixFive} (form : NonKSkeletonLeft65 x) : Stable x := by
  let raw := Grid.raw .empty x
  let groups := adhesionGroups raw 5
  let inner : Site 6 := ⟨3,2⟩
  have gap := nonKLeft_gap form
  obtain ⟨half,_,⟨a4,a3,a2,_,_⟩,⟨m3,_,m4,m2⟩,⟨_,r4,r3,r2,stop⟩⟩ := form
  have live (z : Nat) (q : Fin 6) (room : z < 5) (material : OrdinaryOrCrystal (raw ⟨z,q⟩)) :
      (⟨z,q⟩ : Site 6) ∈ occupied raw 5 := (occupied_iff _ _ _).mpr ⟨room,ordinaryOrCrystal_live material⟩
  have start := live 2 0 (by decide) (Or.inr a2)
  have innerLive : inner ∈ occupied raw 5 := live 3 2 (by decide) r3
  obtain ⟨g,hg,root⟩ := adhesionGroups_cover raw 5 start
  obtain ⟨b,hb,cell⟩ := adhesionGroups_cover raw 5 innerLive
  have isolated (p : Site 6) : connected raw inner p ≠ true := by
    intro hit
    rcases Bool.or_eq_true_iff.mp hit with vertical | horizontal
    · have one := Bool.and_eq_true_iff.mp vertical
      have same : p.q = 2 := (beq_iff_eq.mp (Bool.and_eq_true_iff.mp one.1).2).symm
      have crystal : raw inner = .C := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp one.1).1).1
      have opposite : raw p = .C := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp one.1).1).2
      obtain ⟨lo,hi⟩ := stop crystal
      have rows : p.z = 4 ∨ p.z = 2 := by
        rcases Bool.or_eq_true_iff.mp one.2 with up | down
        · exact Or.inl (beq_iff_eq.mp up).symm
        · right; have eq := beq_iff_eq.mp down; change p.z + 1 = 3 at eq; omega
      obtain ⟨z,q⟩ := p
      change q = 2 at same
      subst q
      rcases rows with row | row
      · change z = 4 at row; subst z; exact Role.noConfusion (hi.symm.trans opposite)
      · change z = 2 at row; subst z; exact Role.noConfusion (lo.symm.trans opposite)
    · have one := Bool.and_eq_true_iff.mp horizontal
      have same : p.z = 3 := (beq_iff_eq.mp (Bool.and_eq_true_iff.mp one.1).2).symm
      have nonempty : raw p ≠ .empty := bne_iff_ne.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp one.1).1).1).1).2
      have adjacent : ∀ q : Fin 6, ringAdjacent 2 q = true → q = 1 ∨ q = 3 := by decide +kernel
      have col := adjacent p.q one.2
      obtain ⟨z,q⟩ := p
      change z = 3 at same
      subst z
      rcases col with rfl | rfl
      · exact nonempty m3
      · exact nonempty (half.2 3 3 (by decide))
  have equalOfPath {p : Site 6} (path : ConnectedIn (occupied raw 5) (connected raw) p inner) : p = inner := by
    induction path with
    | seed _ h => exact of_decide_eq_true h
    | @step p q _ edge _ ih =>
      subst q
      exact (isolated p (connected_symmetric raw p inner ▸ edge)).elim
  have separate : g ≠ b := by
    intro same
    have path := adhesionGroups_connectedIn raw 5 hb (same ▸ root) cell
    have impossible := congrArg Site.z (equalOfPath path)
    exact (by decide : (2 : Nat) ≠ 3) impossible
  have extend {p q : Site 6} (inside : p ∈ g) (member : q ∈ occupied raw 5) (bond : connected raw q p = true) : q ∈ g :=
    adhesionGroups_closed raw 5 hg inside (.step member bond (.seed (adhesionGroups_occupied raw 5 hg inside) (by simp)))
  have horizontal {z : Nat} {q w : Fin 6} (ready : (⟨z,q⟩ : Site 6) ∈ g) (room : z < 5)
      (first : OrdinaryOrCrystal (raw ⟨z,q⟩)) (next : OrdinaryOrCrystal (raw ⟨z,w⟩))
      (near : ringAdjacent w q = true) : (⟨z,w⟩ : Site 6) ∈ g := by
    apply extend ready (live z w room next)
    rcases first with h | h <;> rcases next with j | j <;> simp [connected,h,j,near]
  have bottomMiddle := horizontal root (by decide : 2 < 5) (Or.inr a2) m2 (by decide : ringAdjacent (1 : Fin 6) 0 = true)
  have bottomRight := horizontal bottomMiddle (by decide : 2 < 5) m2 r2 (by decide : ringAdjacent (2 : Fin 6) 1 = true)
  have at3 : (⟨3,0⟩ : Site 6) ∈ g := extend root (live 3 0 (by decide) (Or.inr a3))
    (by simp [connected,show raw ⟨3,0⟩ = .C from a3, show raw ⟨2,0⟩ = .C from a2])
  have at4 : (⟨4,0⟩ : Site 6) ∈ g := extend at3 (live 4 0 (by decide) (Or.inr a4))
    (by simp [connected,show raw ⟨4,0⟩ = .C from a4, show raw ⟨3,0⟩ = .C from a3])
  have topMiddle := horizontal at4 (by decide : 4 < 5) (Or.inr a4) m4 (by decide : ringAdjacent (1 : Fin 6) 0 = true)
  have topRight := horizontal topMiddle (by decide : 4 < 5) m4 r4 (by decide : ringAdjacent (2 : Fin 6) 1 = true)
  have locate (p : Site 6) (present : p ∈ occupied raw 5) : p.z = 0 ∨ p ∈ g ∨ p ∈ b := by
    obtain ⟨room,material⟩ := (occupied_iff _ _ _).mp present
    obtain ⟨z,q⟩ := p
    have casesZ : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by change z < 5 at room; omega
    rcases casesZ with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact (material (gap q)).elim
    · rcases half65_fins q with rfl | rfl | rfl | outside
      · exact Or.inr (Or.inl root)
      · exact Or.inr (Or.inl bottomMiddle)
      · exact Or.inr (Or.inl bottomRight)
      · exact (material (half.2 2 q outside)).elim
    · rcases half65_fins q with rfl | rfl | rfl | outside
      · exact Or.inr (Or.inl at3)
      · exact (material m3).elim
      · exact Or.inr (Or.inr cell)
      · exact (material (half.2 3 q outside)).elim
    · rcases half65_fins q with rfl | rfl | rfl | outside
      · exact Or.inr (Or.inl at4)
      · exact Or.inr (Or.inl topMiddle)
      · exact Or.inr (Or.inl topRight)
      · exact (material (half.2 4 q outside)).elim
  apply spatialF_eq_when_all_fixed
  intro h member
  apply stationaryGroups_greatest groups groups (fun _ hm => hm) ?_ h member
  intro j inJ
  obtain ⟨p,hp⟩ := adhesionGroup_has_site raw 5 inJ
  rcases locate p (adhesionGroups_occupied raw 5 inJ hp) with floor | inFrame | inInner
  · exact Or.inl (List.any_eq_true.mpr ⟨p,hp,beq_iff_eq.mpr floor⟩)
  · have same : j = g := adhesionGroups_eq_of_shared raw 5 inJ hg hp inFrame
    subst j
    exact Or.inr ⟨b,hb,separate,List.any_eq_true.mpr ⟨_,topRight,List.any_eq_true.mpr ⟨_,cell,rfl⟩⟩⟩
  · have same : j = b := adhesionGroups_eq_of_shared raw 5 inJ hb hp inInner
    subst j
    exact Or.inr ⟨g,hg,Ne.symm separate,List.any_eq_true.mpr ⟨_,cell,List.any_eq_true.mpr ⟨_,bottomRight,rfl⟩⟩⟩

private theorem nonKLeft_not_K {x : Skeleton sixFive} (form : NonKSkeletonLeft65 x) : ¬ K x := by
  intro controls
  let raw := Grid.raw .empty x
  have material : raw ⟨2,0⟩ = .C := form.2.2.1.2.2.1
  have frame : (⟨2,0⟩ : Site 6) ∈ occupied raw 5 :=
    (occupied_iff _ _ _).mpr ⟨by change 2 < 5; decide,fun h => Role.noConfusion (material.symm.trans h)⟩
  have walk := controllable_walk_in x controls raw 5 (fun _ live => ⟨live,rfl⟩) frame
  have impossible {p : Site 6} (path : Reaches (occupied raw 5) (supportWalk raw) (supportSeed raw true) p)
      (upper : 2 ≤ p.z) : False := by
    induction path with
    | @seed p hp seed =>
      have noPin := ordinaryOrCrystal_nonPin (nonKLeft_high form hp upper)
      simp [supportSeed,show p.z ≠ 0 by omega] at seed
      exact noPin seed
    | @step p q _ edge rest ih =>
      apply ih
      have near : p.z ≤ q.z + 1 := by
        rcases Bool.or_eq_true_iff.mp edge with bond | lower
        · rcases Bool.or_eq_true_iff.mp bond with vertical | horizontal
          · rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp vertical).2 with up | down
            · have := beq_iff_eq.mp up; omega
            · exact Nat.le_of_eq (beq_iff_eq.mp down).symm
          · have same := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp horizontal).1).2
            omega
        · exact Nat.le_of_eq (beq_iff_eq.mp (Bool.and_eq_true_iff.mp lower).2)
      by_cases high : 2 ≤ q.z
      · exact high
      · have row : q.z = 1 := by omega
        have eq : q = ⟨1,q.q⟩ := by cases q; rw [Site.mk.injEq]; exact ⟨row,rfl⟩
        exact (((occupied_iff _ _ _).mp (reaches_domain rest)).2 (eq.symm ▸ nonKLeft_gap form q.q)).elim
  exact impossible walk (by decide)

theorem nonKSkeletonHalf65_stable (x : Skeleton sixFive) (form : NonKSkeletonHalf65 x) : Stable x := by
  rcases form with left | right
  · exact nonKLeft_stable left
  · exact mirror65_twice x ▸ stable_mirror65 (nonKLeft_stable right)

theorem nonKSkeletonHalf65_not_K (x : Skeleton sixFive) (form : NonKSkeletonHalf65 x) : ¬ K x := by
  rcases form with left | right
  · exact nonKLeft_not_K left
  · exact fun h => nonKLeft_not_K right (K_mirror65 h)


private def suspendedGroup65 (x : Skeleton sixFive) (g : Group 6) : Prop :=
  let raw := Grid.raw .empty x
  let groups := adhesionGroups raw 5
  g ∈ groups ∧ ¬ Reaches groups supportEdge (fun h => touchesGround h || touchesPin raw h) g

private theorem suspendedGroup65_exists (x : Skeleton sixFive) (rules : A x) (bad : ¬ K x) :
    ∃ g, suspendedGroup65 x g := by
  classical
  let raw := Grid.raw .empty x
  let groups := adhesionGroups raw 5
  let seed := fun h => touchesGround h || touchesPin raw h
  by_cases miss : ∃ g, suspendedGroup65 x g
  · exact miss
  · have reaches (g : Group 6) (hg : g ∈ groups) : Reaches groups supportEdge seed g := by
      by_cases h : Reaches groups supportEdge seed g
      · exact h
      · exact (miss ⟨g,hg,h⟩).elim
    have all := reach_eq_domain_of_all groups supportEdge seed reaches
    have pins := ((admissible_iff_column_rules x).mp rules).1
    exfalso
    apply bad
    change (supportedPins raw 5 && ((reach groups supportEdge seed).length == groups.length)) = true
    rw [show supportedPins raw 5 = true from pins, all]
    simp

private theorem suspended65_bounds {x : Skeleton sixFive} (half : Half65 x) (rules : A x) (stable : Stable x)
    {g : Group 6} (susp : suspendedGroup65 x g) {p : Site 6} (hp : p ∈ g) :
    2 ≤ p.z ∧ p.z < 5 ∧ p.q.val < 3 ∧ OrdinaryOrCrystal (Grid.raw .empty x p) := by
  let raw := Grid.raw .empty x
  let groups := adhesionGroups raw 5
  have member : g ∈ groups := susp.1
  have fixed : g ∈ stationaryGroups groups := stationaryGroups_of_stable x stable g member
  have live := (occupied_iff _ _ _).mp (adhesionGroups_occupied raw 5 member hp)
  have high : 2 ≤ p.z := by
    by_cases low : p.z ≤ 1
    · have path := stationary_group_low_reaches_ground x rules fixed hp low
      have lift {h : Group 6} (hpath : Reaches groups supportEdge touchesGround h) :
          Reaches groups supportEdge (fun h => touchesGround h || touchesPin raw h) h := by
        induction hpath with
        | seed inside ground => exact .seed inside (Bool.or_eq_true_iff.mpr (Or.inl ground))
        | step inside edge _ ih => exact .step inside edge ih
      exact (susp.2 (lift path)).elim
    · omega
  have inside : p.q.val < 3 := by
    by_cases h : p.q.val < 3
    · exact h
    · obtain ⟨z,q⟩ := p
      have fit : z < 5 := live.1
      have over : 3 ≤ q.val := Nat.le_of_not_gt h
      exact (live.2 ((dite_eq_left fit).trans (half.2 ⟨z,fit⟩ q over))).elim
  refine ⟨high,live.1,inside,?_⟩
  cases role : raw p
  · exact (live.2 role).elim
  · exact Or.inl role
  · exact Or.inr role
  · have seed : (touchesGround g || touchesPin raw g) = true := Bool.or_eq_true_iff.mpr
      (Or.inr (List.any_eq_true.mpr ⟨p,hp,beq_iff_eq.mpr role⟩))
    exact (susp.2 (.seed member seed)).elim

private theorem suspended65_next {x : Skeleton sixFive} (stable : Stable x) {g : Group 6}
    (susp : suspendedGroup65 x g) : ∃ h, suspendedGroup65 x h ∧ supportEdge g h = true := by
  let raw := Grid.raw .empty x
  let groups := adhesionGroups raw 5
  have gFixed : g ∈ stationaryGroups groups := stationaryGroups_of_stable x stable g susp.1
  rcases stationaryGroups_supported groups gFixed with ground | ⟨h,hFixed,ne,support⟩
  · exact (susp.2 (.seed susp.1 (Bool.or_eq_true_iff.mpr (Or.inl ground)))).elim
  · have edge : supportEdge g h = true := Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr ne,support⟩
    exact ⟨h,⟨stationaryGroups_subset _ hFixed,fun path => susp.2 (.step susp.1 edge path)⟩,edge⟩

private theorem suspended65_follows {x : Skeleton sixFive} {g h : Group 6} (susp : suspendedGroup65 x g)
    (member : h ∈ adhesionGroups (Grid.raw .empty x) 5) (edge : supportEdge g h = true) :
    suspendedGroup65 x h := ⟨member,fun path => susp.2 (.step susp.1 edge path)⟩

private theorem suspended65_near {x : Skeleton sixFive} (half : Half65 x) (rules : A x) (stable : Stable x)
    {g h : Group 6} (sg : suspendedGroup65 x g) (sh : suspendedGroup65 x h)
    {z : Nat} {q w : Fin 6} (p : (⟨z,q⟩ : Site 6) ∈ g) (r : (⟨z,w⟩ : Site 6) ∈ h)
    (near : ringAdjacent q w = true) : g = h := by
  let raw := Grid.raw .empty x
  have m := (suspended65_bounds half rules stable sg p).2.2.2
  have n := (suspended65_bounds half rules stable sh r).2.2.2
  have bond : connected raw ⟨z,q⟩ ⟨z,w⟩ = true := by
    change OrdinaryOrCrystal (raw ⟨z,q⟩) at m
    change OrdinaryOrCrystal (raw ⟨z,w⟩) at n
    rcases m with a | a <;> rcases n with b | b <;> simp [connected,a,b,near]
  have fromG : (⟨z,q⟩ : Site 6) ∈ h := adhesionGroups_closed raw 5 sh.1 r
    (.step (adhesionGroups_occupied raw 5 sg.1 p) bond
      (.seed (adhesionGroups_occupied raw 5 sh.1 r) (by simp)))
  exact adhesionGroups_eq_of_shared raw 5 sg.1 sh.1 p fromG

private theorem suspended65_contact {x : Skeleton sixFive} (half : Half65 x) (rules : A x) (stable : Stable x)
    {g h : Group 6} (sg : suspendedGroup65 x g) (sh : suspendedGroup65 x h) (edge : supportEdge g h = true) :
    ∃ z : Nat, (z = 2 ∨ z = 3) ∧ ∃ q : Fin 6, (⟨z+1,q⟩ : Site 6) ∈ g ∧ (⟨z,q⟩ : Site 6) ∈ h := by
  obtain ⟨a,ha,contact⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp edge).2
  obtain ⟨b,hb,below⟩ := List.any_eq_true.mp contact
  have ca := suspended65_bounds half rules stable sg ha
  have cb := suspended65_bounds half rules stable sh hb
  have row : a.z = b.z + 1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp below).2
  have col : a.q = b.q := beq_iff_eq.mp (Bool.and_eq_true_iff.mp below).1
  have aEq : a = ⟨b.z+1,b.q⟩ := by cases a; rw [Site.mk.injEq]; exact ⟨row,col⟩
  have bEq : b = ⟨b.z,b.q⟩ := by cases b; rfl
  exact ⟨b.z,by omega,b.q,aEq ▸ ha,bEq ▸ hb⟩

private def crosses65 (g : Group 6) (z : Nat) : Prop :=
  ∃ q : Fin 6, (⟨z,q⟩ : Site 6) ∈ g ∧ (⟨z+1,q⟩ : Site 6) ∈ g

private theorem suspended65_crosses {x : Skeleton sixFive} {g : Group 6} (sg : suspendedGroup65 x g)
    {a b : Site 6} (ha : a ∈ g) (hb : b ∈ g) {z : Nat} (low : a.z ≤ z) (up : z < b.z) :
    crosses65 g z := by
  obtain ⟨q,hq,hq',_,_⟩ := adhesionGroup_crosses_level (Grid.raw .empty x) 5 z sg.1 ha hb low up
  exact ⟨q,hq,hq'⟩

private theorem suspended65_unique_crossing {x : Skeleton sixFive} (half : Half65 x) (rules : A x) (stable : Stable x)
    {g h a b : Group 6} (sg : suspendedGroup65 x g) (sh : suspendedGroup65 x h)
    (sa : suspendedGroup65 x a) (sb : suspendedGroup65 x b) (ne : a ≠ b)
    {z : Nat} {q : Fin 6} (top : (⟨z+1,q⟩ : Site 6) ∈ a) (bottom : (⟨z,q⟩ : Site 6) ∈ b)
    (gCross : crosses65 g z) (hCross : crosses65 h z) : g = h := by
  let raw := Grid.raw .empty x
  obtain ⟨u,loU,hiU⟩ := gCross
  obtain ⟨v,loV,hiV⟩ := hCross
  by_cases same : u = v
  · subst v; exact adhesionGroups_eq_of_shared raw 5 sg.1 sh.1 loU loV
  by_cases adjacent : ringAdjacent u v = true
  · exact suspended65_near half rules stable sg sh loU loV adjacent
  have uq : u ≠ q := by
    intro eq; subst u
    have ag := adhesionGroups_eq_of_shared raw 5 sa.1 sg.1 top hiU
    have bg := adhesionGroups_eq_of_shared raw 5 sb.1 sg.1 bottom loU
    exact ne (ag.trans bg.symm)
  have vq : v ≠ q := by
    intro eq; subst v
    have ah := adhesionGroups_eq_of_shared raw 5 sa.1 sh.1 top hiV
    have bh := adhesionGroups_eq_of_shared raw 5 sb.1 sh.1 bottom loV
    exact ne (ah.trans bh.symm)
  have within (q : Fin 6) (g : Group 6) (s : suspendedGroup65 x g) (mem : (⟨z,q⟩ : Site 6) ∈ g) : q.val < 3 :=
    (suspended65_bounds half rules stable s mem).2.2.1
  have triple : ∀ u v q : Fin 6, u.val < 3 → v.val < 3 → q.val < 3 → u ≠ v →
      ringAdjacent u v ≠ true → u ≠ q → v ≠ q → ringAdjacent q u = true ∧ ringAdjacent q v = true := by decide +kernel
  obtain ⟨nearU,nearV⟩ := triple u v q (within u g sg loU) (within v h sh loV) (within q b sb bottom) same adjacent uq vq
  exact (suspended65_near half rules stable sb sg bottom loU nearU).symm.trans
    (suspended65_near half rules stable sb sh bottom loV nearV)

private theorem suspended65_two_contacts {x : Skeleton sixFive} (half : Half65 x) (rules : A x)
    (stable : Stable x) (bad : ¬ K x) :
    ∃ g b, suspendedGroup65 x g ∧ suspendedGroup65 x b ∧ g ≠ b ∧
      (∃ q : Fin 6, (⟨4,q⟩ : Site 6) ∈ g ∧ (⟨3,q⟩ : Site 6) ∈ b) ∧
      (∃ q : Fin 6, (⟨3,q⟩ : Site 6) ∈ b ∧ (⟨2,q⟩ : Site 6) ∈ g) ∧
      (∀ p ∈ b, p.z = 3) := by
  let U := suspendedGroup65 x
  have contact := fun {g h} (sg : U g) (sh : U h) => suspended65_contact half rules stable sg sh
  have cross := fun {g} (sg : U g) {p q} (hp : p ∈ g) (hq : q ∈ g) {z} => suspended65_crosses sg hp hq (z := z)
  have unique := fun {g h a b} (sg : U g) (sh : U h) (sa : U a) (sb : U b) (ne : a ≠ b) {z q}
      (top : (⟨z+1,q⟩ : Site 6) ∈ a) (bottom : (⟨z,q⟩ : Site 6) ∈ b) =>
    suspended65_unique_crossing half rules stable sg sh sa sb ne top bottom
  have next := fun {g} (sg : U g) => suspended65_next stable sg
  have neEdge {a b : Group 6} (e : supportEdge a b = true) : a ≠ b := bne_iff_ne.mp (Bool.and_eq_true_iff.mp e).1
  have lowContact : ∃ a g q, U a ∧ U g ∧ a ≠ g ∧ (⟨3,q⟩ : Site 6) ∈ a ∧ (⟨2,q⟩ : Site 6) ∈ g := by
    by_cases h : ∃ a g q, U a ∧ U g ∧ a ≠ g ∧ (⟨3,q⟩ : Site 6) ∈ a ∧ (⟨2,q⟩ : Site 6) ∈ g
    · exact h
    · have allHigh {g h' : Group 6} (sg : U g) (sh : U h') (e : supportEdge g h' = true) :
          ∃ q : Fin 6, (⟨4,q⟩ : Site 6) ∈ g ∧ (⟨3,q⟩ : Site 6) ∈ h' := by
        obtain ⟨z,levels,q,top,bot⟩ := contact sg sh e
        rcases levels with rfl | rfl
        · exact (h ⟨g,h',q,sg,sh,neEdge e,top,bot⟩).elim
        · exact ⟨q,top,bot⟩
      obtain ⟨a,sa⟩ := suspendedGroup65_exists x rules bad
      obtain ⟨g,sg,ag⟩ := next sa
      obtain ⟨h',sh,gh⟩ := next sg
      obtain ⟨k,sk,hk⟩ := next sh
      obtain ⟨_,_,g3⟩ := allHigh sa sg ag
      obtain ⟨_,g4,h3⟩ := allHigh sg sh gh
      obtain ⟨_,h4,_⟩ := allHigh sh sk hk
      exact (neEdge gh (unique sg sh sg sh (neEdge gh) g4 h3
        (cross sg g3 g4 (by change 3 ≤ 3; decide) (by change 3 < 4; decide))
        (cross sh h3 h4 (by change 3 ≤ 3; decide) (by change 3 < 4; decide)))).elim
  obtain ⟨a,g,q,sa,sg,ag,a3,g2⟩ := lowContact
  have bottomBridge {h : Group 6} {w : Fin 6} (sh : U h) (h2 : (⟨2,w⟩ : Site 6) ∈ h) : crosses65 h 2 := by
    obtain ⟨k,sk,hk⟩ := next sh
    obtain ⟨z,levels,w',hit,_⟩ := contact sh sk hk
    rcases levels with rfl | rfl
    · exact cross sh h2 hit (by change 2 ≤ 2; decide) (by change 2 < 3; decide)
    · exact cross sh h2 hit (by change 2 ≤ 2; decide) (by change 2 < 4; decide)
  have bottomUnique {h : Group 6} {w : Fin 6} (sh : U h) (h2 : (⟨2,w⟩ : Site 6) ∈ h) : h = g :=
    unique sh sg sa sg ag a3 g2 (bottomBridge sh h2) (bottomBridge sg g2)
  obtain ⟨b,sb,gb⟩ := next sg
  obtain ⟨z,levels,w,upper,lower⟩ := contact sg sb gb
  have zThree : z = 3 := by
    rcases levels with rfl | rfl
    · exact (neEdge gb (bottomUnique sb lower).symm).elim
    · rfl
  subst z
  have bRow (p : Site 6) (hp : p ∈ b) : p.z = 3 := by
    have pos := suspended65_bounds half rules stable sb hp
    have rows : p.z = 2 ∨ p.z = 3 ∨ p.z = 4 := by omega
    rcases rows with row | row | row
    · have eq : p = ⟨2,p.q⟩ := by cases p; rw [Site.mk.injEq]; exact ⟨row,rfl⟩
      exact (neEdge gb (bottomUnique sb (eq ▸ hp)).symm).elim
    · exact row
    · exact (neEdge gb (unique sg sb sg sb (neEdge gb) upper lower
        (cross sg g2 upper (by change 2 ≤ 3; decide) (by change 3 < 4; decide))
        (cross sb lower hp (by change 3 ≤ 3; decide) (by omega)))).elim
  obtain ⟨h,sh,bh⟩ := next sb
  obtain ⟨y,levels,t,bTop,hLow⟩ := contact sb sh bh
  have yTwo : y = 2 := by have := bRow _ bTop; change y+1 = 3 at this; omega
  subst y
  have identified := bottomUnique sh hLow
  exact ⟨g,b,sg,sb,neEdge gb,⟨w,upper,lower⟩,⟨t,bTop,identified ▸ hLow⟩,bRow⟩

private theorem suspended65_empty_below {x : Skeleton sixFive}
    {g : Group 6} (sg : suspendedGroup65 x g) {z : Nat} {q : Fin 6}
    (hz : z < 5) (top : (⟨z+1,q⟩ : Site 6) ∈ g)
    (excluded : ∀ h, suspendedGroup65 x h → (⟨z,q⟩ : Site 6) ∈ h → False) :
    Grid.raw .empty x ⟨z,q⟩ = .empty := by
  let raw := Grid.raw .empty x
  by_cases live : raw ⟨z,q⟩ = .empty
  · exact live
  exfalso
  have occ : (⟨z,q⟩ : Site 6) ∈ occupied raw 5 := (occupied_iff _ _ _).mpr ⟨hz,live⟩
  obtain ⟨h,hh,bot⟩ := adhesionGroups_cover raw 5 occ
  by_cases same : g = h
  · exact excluded g sg (same ▸ bot)
  · have edge : supportEdge g h = true := Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr same,
      List.any_eq_true.mpr ⟨_,top,List.any_eq_true.mpr ⟨_,bot,by simp⟩⟩⟩
    exact excluded h (suspended65_follows sg hh edge) bot

private theorem suspended65_center {x : Skeleton sixFive} (half : Half65 x) (rules : A x)
    (stable : Stable x) {g b : Group 6} (sg : suspendedGroup65 x g) (sb : suspendedGroup65 x b)
    (distinct : g ≠ b) {a w : Fin 6} (ends : a = 0 ∧ w = 2 ∨ a = 2 ∧ w = 0)
    (inner : (⟨3,w⟩ : Site 6) ∈ b) {z : Nat} (rows : z = 2 ∨ z = 4)
    (outer : (⟨z,w⟩ : Site 6) ∈ g) (spine : (⟨z,a⟩ : Site 6) ∈ g) : (⟨z,1⟩ : Site 6) ∈ g := by
  let raw := Grid.raw .empty x
  have neq : w ≠ a := by rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have path := adhesionGroups_connectedIn raw 5 sg.1 outer spine
  cases path with
  | seed _ eq =>
    have same : (⟨z,w⟩ : Site 6) = ⟨z,a⟩ := of_decide_eq_true eq
    exact (neq (congrArg Site.q same)).elim
  | @step p next _ edge tail =>
    have mem := adhesionGroups_closed raw 5 sg.1 spine tail
    have bound := suspended65_bounds half rules stable sg mem
    change connected raw ⟨z,w⟩ next = true at edge
    simp only [connected, Bool.or_eq_true_iff, Bool.and_eq_true_iff, beq_iff_eq] at edge
    rcases edge with v | h
    · have col : next.q = w := v.1.2.symm
      have row : next.z = 3 := by
        rcases v.2 with first | second <;> rcases rows with low | high <;> omega
      have eq : next = ⟨3,w⟩ := by cases next; rw [Site.mk.injEq]; exact ⟨row,col⟩
      exact (distinct (adhesionGroups_eq_of_shared raw 5 sg.1 sb.1 (eq ▸ mem) inner)).elim
    · have neighbor : ∀ w q : Fin 6, (w = 0 ∨ w = 2) → q.val < 3 → ringAdjacent w q = true → q = 1 := by
        decide +kernel
      have col := neighbor w next.q (ends.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)) bound.2.2.1 h.2
      have eq : next = ⟨z,1⟩ := by cases next; rw [Site.mk.injEq]; exact ⟨h.1.2.symm,col⟩
      exact eq ▸ mem

/-- A stable admissible half outside the support class must have the crystal spine and two contacts. -/
theorem sixFive_half_not_K_implies_skeleton (x : Skeleton sixFive) (half : Half65 x) (rules : A x)
    (stable : Stable x) (bad : ¬ K x) : NonKSkeletonHalf65 x := by
  let raw := Grid.raw .empty x
  obtain ⟨g,b,sg,sb,distinct,⟨w,top,bHigh⟩,⟨t,bLow,bot⟩,_⟩ := suspended65_two_contacts half rules stable bad
  obtain ⟨a,a2,a3,c2,c3⟩ := adhesionGroup_crosses_level raw 5 2 sg.1 bot top
    (by change 2 ≤ 2; decide) (by change 2 < 4; decide)
  obtain ⟨d,d3,d4,_,c4⟩ := adhesionGroup_crosses_level raw 5 3 sg.1 bot top
    (by change 2 ≤ 3; decide) (by change 3 < 4; decide)
  have endpoint {u v : Fin 6} (spine : (⟨3,u⟩ : Site 6) ∈ g) (inner : (⟨3,v⟩ : Site 6) ∈ b) :
      u = 0 ∧ v = 2 ∨ u = 2 ∧ v = 0 := by
    have ne : u ≠ v := by
      intro eq; subst v; exact distinct (adhesionGroups_eq_of_shared raw 5 sg.1 sb.1 spine inner)
    have separated : ringAdjacent u v ≠ true := fun near =>
      distinct (suspended65_near half rules stable sg sb spine inner near)
    have geometry : ∀ u v : Fin 6, u.val < 3 → v.val < 3 → u ≠ v → ringAdjacent u v ≠ true →
        u = 0 ∧ v = 2 ∨ u = 2 ∧ v = 0 := by decide +kernel
    exact geometry u v (suspended65_bounds half rules stable sg spine).2.2.1
      (suspended65_bounds half rules stable sb inner).2.2.1 ne separated
  have ends := endpoint a3 bHigh
  have identify : ∀ a w d t : Fin 6,
      (a = 0 ∧ w = 2 ∨ a = 2 ∧ w = 0) →
      (d = 0 ∧ w = 2 ∨ d = 2 ∧ w = 0) →
      (a = 0 ∧ t = 2 ∨ a = 2 ∧ t = 0) → d = a ∧ t = w := by decide +kernel
  obtain ⟨da,tw⟩ := identify a w d t ends (endpoint d3 bHigh) (endpoint a3 bLow)
  subst d t
  have center2 := suspended65_center half rules stable sg sb distinct ends bHigh (Or.inl rfl) bot a2
  have center4 := suspended65_center half rules stable sg sb distinct ends bHigh (Or.inr rfl) top d4
  have emptyOne {q : Fin 6} (mem : (⟨2,q⟩ : Site 6) ∈ g) : raw ⟨1,q⟩ = .empty := by
    apply suspended65_empty_below sg (z := 1) (by decide) mem
    intro h sh hh
    have high := (suspended65_bounds half rules stable sh hh).1
    change 2 ≤ 1 at high
    omega
  have a1 := emptyOne a2
  have mid1 := emptyOne center2
  have w1 := emptyOne bot
  have mid3 : raw ⟨3,1⟩ = .empty := by
    apply suspended65_empty_below sg (z := 3) (by decide) center4
    intro h sh hh
    have adjA : ringAdjacent a 1 = true := by rcases ends with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
    have adjW : ringAdjacent 1 w = true := by rcases ends with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
    exact distinct ((suspended65_near half rules stable sg sh a3 hh adjA).trans
      (suspended65_near half rules stable sh sb hh bHigh adjW))
  have a0 : raw ⟨0,a⟩ = .N := by
    have lower := ((admissible_iff_column_rules x).mp rules).2.2.1
    obtain ⟨z,hz,n,_⟩ := lower 2 (by decide) a c2 (by decide) a1
    have z0 : z = 0 := by
      by_cases nz : z = 0
      · exact nz
      have eq : z = 1 := by omega
      subst z
      exact Role.noConfusion (a1.symm.trans n)
    exact z0 ▸ n
  have nonPin {p : Site 6} (hp : p ∈ g) := (suspended65_bounds half rules stable sg hp).2.2.2
  have w3 := (suspended65_bounds half rules stable sb bHigh).2.2.2
  have noOtherSpine (hc : raw ⟨3,w⟩ = .C) : raw ⟨2,w⟩ = .N ∧ raw ⟨4,w⟩ = .N := by
    have check {z : Nat} (row : z = 2 ∨ z = 4) (mem : (⟨z,w⟩ : Site 6) ∈ g) : raw ⟨z,w⟩ = .N := by
      rcases nonPin mem with n | c
      · exact n
      · change raw ⟨z,w⟩ = .C at c
        have bond : connected raw ⟨z,w⟩ ⟨3,w⟩ = true := by
          rcases row with rfl | rfl <;> simp [connected,c,hc]
        have shared : (⟨z,w⟩ : Site 6) ∈ b := adhesionGroups_closed raw 5 sb.1 bHigh
          (.step (adhesionGroups_occupied raw 5 sg.1 mem) bond
            (.seed (adhesionGroups_occupied raw 5 sb.1 bHigh) (by simp)))
        exact (distinct (adhesionGroups_eq_of_shared raw 5 sg.1 sb.1 mem shared)).elim
    exact ⟨check (Or.inl rfl) bot,check (Or.inr rfl) top⟩
  rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl ⟨half,rules,⟨c4,c3,c2,a1,a0⟩,⟨mid3,mid1,nonPin center4,nonPin center2⟩,
      ⟨w1,nonPin top,w3,nonPin bot,noOtherSpine⟩⟩
  · exact Or.inr ⟨half65_mirror half,A_mirror65 rules,⟨c4,c3,c2,a1,a0⟩,
      ⟨mid3,mid1,nonPin center4,nonPin center2⟩,⟨w1,nonPin top,w3,nonPin bot,noOtherSpine⟩⟩

theorem sixFive_half_not_K_iff (x : Skeleton sixFive) (half : Half65 x) (rules : A x) :
    (Stable x ∧ ¬ K x) ↔ NonKSkeletonHalf65 x := by
  exact ⟨fun h => sixFive_half_not_K_implies_skeleton x half rules h.1 h.2,
    fun h => ⟨nonKSkeletonHalf65_stable x h,nonKSkeletonHalf65_not_K x h⟩⟩

/-! ## Reassembling the three columns with an ordinary scaffold -/

private def three65 (left middle right : Fin 5 → Role) : Skeleton sixFive := fun z q =>
  if q = 0 then left z else if q = 1 then middle z else if q = 2 then right z else .empty

/-- An isolated left-supported column, with its helper in the last ring position. -/
def corner65 (col pillar : Fin 5 → Role) : Skeleton sixFive := fun z q =>
  if q = 0 then col z else if q = 5 then pillar z else .empty

private theorem rotate_make65 {x : Skeleton sixFive} (made : SpatialMake x) (k : Nat) : SpatialMake (rotate x k) := by
  apply MakeWith.unary (.rotate k) made
  obtain ⟨z,q,live⟩ := made_nonempty made
  refine ⟨z,turnCol q k,?_⟩
  change x z (unturnCol (turnCol q k) k) ≠ .empty
  rwa [unturn_turn]

private theorem ring_columns65 : ∀ q : Fin 6, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by decide

private theorem reassemble65 (a b c d pillar : Fin 5 → Role)
    (cornerMade : SpatialMake (corner65 a pillar)) (cornerFixed : Stable (corner65 a pillar))
    (scaffold : SpatialMake (three65 b c d)) (scaffoldFixed : Stable (three65 b c d))
    (helperFree : ∀ z, pillar z ≠ .C) (removedFree : ∀ z, d z ≠ .C)
    (fixed : Stable (three65 a b c)) (live : NonemptyGrid spatial (three65 a b c)) :
    SpatialMake (three65 a b c) := by
  let left := rotate (corner65 a pillar) 2
  let right := rotate (three65 b c d) 3
  let joined := mergeHalves left right
  have leftOnly : ∀ z q, Side.front.keeps q = false → left z q = .empty := by
    intro z q missing
    rcases ring_columns65 q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | contradiction | rfl
  have rightOnly : ∀ z q, Side.back.keeps q = false → right z q = .empty := by
    intro z q missing
    rcases ring_columns65 q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | contradiction | rfl
  have made : SpatialMake joined := strip_make_merge_stable left right
    (rotate_make65 cornerMade 2) (rotate_make65 scaffold 3)
    (stable_rotate65 _ 2 cornerFixed) (stable_rotate65 _ 3 scaffoldFixed) leftOnly rightOnly
  have retains (z : Fin 5) (q : Fin 6) (hc : rotate joined 4 z q = .C) : Side.front.keeps q = true := by
    rcases ring_columns65 q with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · exact (removedFree z hc).elim
    · exact Role.noConfusion hc
    · exact (helperFree z hc).elim
  have eq : stripMask (rotate joined 4) .front = three65 a b c := by
    funext z q
    rcases ring_columns65 q with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have cutEq := strip_cut_eq_stable_mask (rotate joined 4) .front retains (eq.symm ▸ fixed)
  rw [eq] at cutEq
  have cutLive : NonemptyGrid spatial (cut spatial (rotate joined 4) .front) := cutEq.symm ▸ live
  rw [← cutEq]
  exact MakeWith.unary (x := rotate joined 4) (.cut .front) (rotate_make65 made 4) cutLive

private theorem grounded_scaffold65 (a b : Fin 5 → Role)
    (left : ∀ z, 0 < z.val → a z ≠ .empty → OrdinaryOrCrystal (a z) ∧ OrdinaryOrCrystal (b z))
    (middle : ∀ z, 0 < z.val → b z ≠ .empty → OrdinaryOrCrystal (b z)) :
    G (three65 a b (fun _ => .N)) := by
  let x := three65 a b (fun _ => .N)
  let raw := Grid.raw .empty x
  have pa (z : Nat) (hz : z < 5) : raw ⟨z,0⟩ = a ⟨z,hz⟩ := dite_eq_left hz
  have pb (z : Nat) (hz : z < 5) : raw ⟨z,1⟩ = b ⟨z,hz⟩ := dite_eq_left hz
  have pc (z : Nat) (hz : z < 5) : raw ⟨z,2⟩ = .N := dite_eq_left hz
  have atPillar (z : Nat) (hz : z < 5) : (⟨z,2⟩ : Site 6) ∈ occupied raw 5 :=
    (occupied_iff _ _ _).mpr ⟨hz,fun empty => Role.noConfusion ((pc z hz).symm.trans empty)⟩
  have pillar (z : Nat) (hz : z < 5) : Reaches (occupied raw 5) (supportWalk raw) (·.z == 0) ⟨z,2⟩ := by
    induction z with
    | zero => exact .seed (atPillar 0 hz) rfl
    | succ z ih =>
      exact .step (b := ⟨z,2⟩) (atPillar (z+1) hz) (by simp [supportWalk,lowerStep]) (ih (by omega))
  have horizontal {z : Nat} {q v : Fin 6} (a : OrdinaryOrCrystal (raw ⟨z,q⟩))
      (b : OrdinaryOrCrystal (raw ⟨z,v⟩)) (near : ringAdjacent q v = true) :
      supportWalk raw ⟨z,q⟩ ⟨z,v⟩ = true := by
    rcases a with a | a <;> rcases b with b | b <;> simp [supportWalk,connected,a,b,near]
  have connectMiddle {z : Nat} (hz : z < 5) (value : OrdinaryOrCrystal (b ⟨z,hz⟩)) :
      Reaches (occupied raw 5) (supportWalk raw) (·.z == 0) ⟨z,1⟩ := by
    have role : OrdinaryOrCrystal (raw ⟨z,1⟩) := (pb z hz).symm ▸ value
    have live : (⟨z,1⟩ : Site 6) ∈ occupied raw 5 := (occupied_iff _ _ _).mpr ⟨hz,by
      rcases role with n | c
      · exact fun h => Role.noConfusion (n.symm.trans h)
      · exact fun h => Role.noConfusion (c.symm.trans h)⟩
    exact .step (b := ⟨z,2⟩) live (horizontal role (Or.inl (pc z hz)) (by decide)) (pillar z hz)
  apply grounded_of_walks x
  rintro ⟨z,q⟩ mem
  obtain ⟨fit,filled⟩ := (occupied_iff raw 5 _).mp mem
  by_cases low : z = 0
  · subst z; exact .seed mem rfl
  rcases half65_fins q with rfl | rfl | rfl | outside
  · have h := left ⟨z,fit⟩ (by change 0 < z; omega) (fun h => filled ((pa z fit).trans h))
    exact .step (b := ⟨z,1⟩) mem
      (horizontal ((pa z fit).symm ▸ h.1) ((pb z fit).symm ▸ h.2) (by decide)) (connectMiddle fit h.2)
  · exact connectMiddle fit (middle ⟨z,fit⟩ (by change 0 < z; omega) (fun h => filled ((pb z fit).trans h)))
  · exact pillar z fit
  · have eq : raw ⟨z,q⟩ = .empty := (dite_eq_left fit).trans (by
      rcases ring_columns65 q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | contradiction | rfl)
    exact (filled eq).elim

/-- The spine donor and ordinary scaffold reduce manufacture to the middle and far column donors. -/
theorem nonKSkeletonLeft65_spatialMake_of_corners (x : Skeleton sixFive) (form : NonKSkeletonLeft65 x)
    (donor : ∀ q : Fin 6, q = 1 ∨ q = 2 → ∃ helper, (∀ z, helper z ≠ .C) ∧
      Stable (corner65 (fun z => x z q) helper) ∧ SpatialMake (corner65 (fun z => x z q) helper)) :
    SpatialMake x := by
  let col (q : Fin 6) (z : Fin 5) := x z q
  let pillar : Fin 5 → Role := fun _ => .N
  let base := three65 pillar pillar pillar
  let first := three65 (col 2) pillar pillar
  let second := three65 (col 1) (col 2) pillar
  have finalFixed : Stable x := nonKLeft_stable form
  obtain ⟨half,_,⟨s4,s3,s2,s1,s0⟩,⟨m3,m1,m4,m2⟩,⟨r1,r4,r3,r2,_⟩⟩ := form
  have rSide (z : Fin 5) (high : 0 < z.val) (live : col 2 z ≠ .empty) : OrdinaryOrCrystal (col 2 z) := by
    rcases levels65 z with rfl | rfl | rfl | rfl | rfl
    · exact (Nat.lt_irrefl 0 high).elim
    · exact (live r1).elim
    · exact r2
    · exact r3
    · exact r4
  have mrSide (z : Fin 5) (high : 0 < z.val) (live : col 1 z ≠ .empty) :
      OrdinaryOrCrystal (col 1 z) ∧ OrdinaryOrCrystal (col 2 z) := by
    rcases levels65 z with rfl | rfl | rfl | rfl | rfl
    · exact (Nat.lt_irrefl 0 high).elim
    · exact (live m1).elim
    · exact ⟨m2,r2⟩
    · exact (live m3).elim
    · exact ⟨m4,r4⟩
  have baseFixed : Stable base := grounded_stable _ (grounded_scaffold65 _ _
    (fun _ _ _ => ⟨Or.inl rfl,Or.inl rfl⟩) (fun _ _ _ => Or.inl rfl))
  have baseMade : SpatialMake base := (crystal_free_spatialMake_iff base (by decide +kernel)).mpr
    ⟨baseFixed,⟨0,0,by decide⟩⟩
  have fixedFirst : Stable first := grounded_stable _ (grounded_scaffold65 _ _
    (fun z high live => ⟨rSide z high live,Or.inl rfl⟩) (fun _ _ _ => Or.inl rfl))
  have fixedSecond : Stable second := grounded_stable _ (grounded_scaffold65 _ _ mrSide rSide)
  obtain ⟨h2,h2Free,h2Fixed,h2Made⟩ := donor 2 (by decide)
  obtain ⟨h1,h1Free,h1Fixed,h1Made⟩ := donor 1 (by decide)
  let h0 : Fin 5 → Role := fun z => if z = 1 then .P else .N
  have h0Free : ∀ z, h0 z ≠ .C := by decide +kernel
  have spine : spineDonor65 = corner65 (col 0) h0 := by
    funext z q
    rcases ring_columns65 q with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases levels65 z with rfl | rfl | rfl | rfl | rfl
      · exact s0.symm
      · exact s1.symm
      · exact s2.symm
      · exact s3.symm
      · exact s4.symm
    all_goals rcases levels65 z with rfl | rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨h0Fixed,h0Made⟩ := spine ▸ spineDonor65_spec
  have plain (z : Fin 5) : pillar z ≠ .C := fun c => Role.noConfusion c
  have firstMade : SpatialMake first := reassemble65 _ _ _ _ _ h2Made h2Fixed baseMade baseFixed
    h2Free plain fixedFirst ⟨0,1,fun h => Role.noConfusion h⟩
  have secondMade : SpatialMake second := reassemble65 _ _ _ _ _ h1Made h1Fixed firstMade fixedFirst
    h1Free plain fixedSecond ⟨0,2,fun h => Role.noConfusion h⟩
  have eq : three65 (col 0) (col 1) (col 2) = x := by
    funext z q
    rcases ring_columns65 q with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact (half.2 z _ (by decide)).symm
  have result := reassemble65 _ _ _ _ _ h0Made h0Fixed secondMade fixedSecond h0Free plain
    (eq.symm ▸ finalFixed) (eq.symm ▸ half.1)
  exact eq ▸ result


end TMAM
