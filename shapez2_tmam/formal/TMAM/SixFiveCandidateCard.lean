import TMAM.SixFiveCandidateEquiv

namespace TMAM

local macro "count%" name:ident : term =>
  return Lean.mkIdent (Lean.Name.str (Lean.Name.num `_private.TMAM.SixFiveCandidateCount 0 |>.str "TMAM") name.getId.toString)

private abbrev Run65 := Nat × List Nat
private abbrev Link65 := List Nat × Option (List Nat)

private def exposed65 (contacts : List Nat) (run : Run65) : List Nat :=
  run.2.filter contacts.contains

private def stop65 (below : Run65) (exposed : List Nat) (z : Nat) : Option (List Nat) :=
  if z == 0 then some [] else if below.2.contains (z - 1) then some exposed else none

/-- List each vertical run with its contact rows and its potential lower support. -/
private def taggedRuns65 (contacts : List Nat) (below : Run65) :
    List Run65 → List (Run65 × Link65)
  | [] => []
  | run :: rest => (run, exposed65 contacts run, stop65 below (exposed65 contacts below) run.1) ::
      taggedRuns65 contacts run rest

private def visibleLinks65 (runs : List (Run65 × Link65)) : List Link65 :=
  (runs.filter fun run => !run.2.1.isEmpty).map Prod.snd

private def hiddenRunsSupported65 (runs : List (Run65 × Link65)) : Prop :=
  ∀ run ∈ runs, run.2.1 = [] → run.2.2 ≠ none

private theorem summarizeFrom_tagged (contacts : List Nat) (below : Run65) (runs : List Run65)
    (output : List Link65) :
    (count% summarizeFrom65) contacts (below.2, exposed65 contacts below) runs = some output ↔
      hiddenRunsSupported65 (taggedRuns65 contacts below runs) ∧
      output = visibleLinks65 (taggedRuns65 contacts below runs) := by
  induction runs generalizing below output with
  | nil =>
    change some [] = some output ↔ _
    simp [taggedRuns65, hiddenRunsSupported65, visibleLinks65, eq_comm]
  | cons run rest ih =>
    obtain ⟨z, rows⟩ := run
    let exposed := exposed65 contacts (z,rows)
    let stop := stop65 below (exposed65 contacts below) z
    let tail := (count% summarizeFrom65) contacts (rows,exposed) rest
    change (if exposed.isEmpty then if stop.isNone then none else tail
      else tail.map ((exposed,stop) :: ·)) = some output ↔
        hiddenRunsSupported65 (((z,rows),exposed,stop) :: taggedRuns65 contacts (z,rows) rest) ∧
        output = visibleLinks65 (((z,rows),exposed,stop) :: taggedRuns65 contacts (z,rows) rest)
    have support : hiddenRunsSupported65 (((z,rows),exposed,stop) :: taggedRuns65 contacts (z,rows) rest) ↔
        (exposed = [] → stop ≠ none) ∧ hiddenRunsSupported65 (taggedRuns65 contacts (z,rows) rest) := by
      simp [hiddenRunsSupported65]
    have recurse (next : List Link65) : tail = some next ↔
        hiddenRunsSupported65 (taggedRuns65 contacts (z,rows) rest) ∧
          next = visibleLinks65 (taggedRuns65 contacts (z,rows) rest) := ih (z,rows) next
    rw [support]
    cases e : exposed with
    | nil =>
      cases stop <;> simp [visibleLinks65]
      exact recurse output
    | cons head rest' =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, List.cons_ne_nil, false_implies,
        true_and, visibleLinks65, List.filter_cons, Bool.not_false, ite_true, List.map_cons]
      change (tail.map ((head :: rest', stop) :: ·) = some output) ↔
        hiddenRunsSupported65 (taggedRuns65 contacts (z,rows) rest) ∧
        output = (head :: rest', stop) :: visibleLinks65 (taggedRuns65 contacts (z,rows) rest)
      constructor
      · cases ht : tail with
        | none => simp
        | some next =>
          intro eq
          obtain ⟨hs,rfl⟩ := (recurse next).mp ht
          exact ⟨hs, by simpa [eq_comm] using eq⟩
      · rintro ⟨hs,rfl⟩
        rw [(recurse _).mpr ⟨hs,rfl⟩]
        rfl

/-- Expanding a compressed summary preserves all visible links and checks every omitted run. -/
theorem summarize65_some_iff (contacts : List Nat) (runs : List Run65) (output : List Link65) :
    (count% summarize65) contacts runs = some output ↔
      hiddenRunsSupported65 (taggedRuns65 contacts (0,[]) runs) ∧
      output = visibleLinks65 (taggedRuns65 contacts (0,[]) runs) :=
  summarizeFrom_tagged contacts (0,[]) runs output

private theorem taggedRuns_projects (contacts : List Nat) (below : Run65) (runs : List Run65) :
    (taggedRuns65 contacts below runs).map Prod.fst = runs := by
  induction runs generalizing below with
  | nil => rfl
  | cons run rest ih => simp [taggedRuns65, ih]

private def occupiedRows65 (z : Nat) : List Role → List Nat
  | [] => []
  | .empty :: rest => occupiedRows65 (z+1) rest
  | _ :: rest => z :: occupiedRows65 (z+1) rest

private theorem flatten_runs65 (z : Nat) (word : List Role) :
    (((count% columnRunsFrom65) z word).map Prod.snd).flatten = occupiedRows65 z word := by
  induction word generalizing z with
  | nil => rfl
  | cons cell rest ih =>
    cases cell with
    | empty => exact ih (z+1)
    | N => exact congrArg (z :: ·) (ih (z+1))
    | P => exact congrArg (z :: ·) (ih (z+1))
    | C =>
      change (List.map Prod.snd (match rest, (count% columnRunsFrom65) (z+1) rest with
        | .C :: _, (_,rows) :: runs => (z, z :: rows) :: runs
        | _, runs => (z,[z]) :: runs)).flatten = z :: occupiedRows65 (z+1) rest
      cases rest with
      | nil => rfl
      | cons above rest =>
        have tail := ih (z+1)
        cases above <;> cases h : (count% columnRunsFrom65) (z+1) (_ :: rest) <;>
          rw [h] at tail
        all_goals
          first
          | exact congrArg (z :: ·) tail
          | rename_i head remaining
            cases head
            exact congrArg (z :: ·) tail

private theorem occupiedRows65_mem (z : Nat) (word : List Role) (p : Nat) :
    p ∈ occupiedRows65 z word ↔ ∃ i, p = z+i ∧ word[i]?.any (· != .empty) = true := by
  induction word generalizing z with
  | nil => simp [occupiedRows65]
  | cons cell rest ih =>
    have tail : (∃ i, p = z+1+i ∧ rest[i]?.any (· != .empty) = true) ↔
        ∃ i, p = z+i ∧ (cell :: rest)[i]?.any (· != .empty) = true ∧ i ≠ 0 := by
      constructor
      · rintro ⟨i,eq,h⟩
        exact ⟨i+1,by omega,h,Nat.succ_ne_zero i⟩
      · rintro ⟨_ | i,eq,h,ne⟩
        · exact (ne rfl).elim
        · exact ⟨i,by omega,h⟩
    have split : (∃ i, p = z+i ∧ (cell :: rest)[i]?.any (· != .empty) = true) ↔
        (p = z ∧ (cell != .empty) = true) ∨
          (∃ i, p = z+1+i ∧ rest[i]?.any (· != .empty) = true) := by
      constructor
      · rintro ⟨_ | i,eq,h⟩
        · exact .inl ⟨eq,h⟩
        · exact .inr ⟨i,by omega,h⟩
      · rintro (⟨eq,h⟩ | h)
        · exact ⟨0,eq,h⟩
        · obtain ⟨i,eq,h,_⟩ := tail.mp h
          exact ⟨i,eq,h⟩
    rw [split, ← ih (z+1)]
    cases cell <;> simp [occupiedRows65]

/-- The column scanner covers precisely the occupied rows, including singleton pins. -/
theorem columnRuns65_cover (word : List Role) (p : Nat) :
    (∃ run ∈ (count% columnRuns65) word, p ∈ run.2) ↔ (count% cell65) word p ≠ .empty := by
  have eq := flatten_runs65 0 word
  change (((count% columnRuns65) word).map Prod.snd).flatten = _ at eq
  have flat : (∃ run ∈ (count% columnRuns65) word, p ∈ run.2) ↔
      p ∈ (((count% columnRuns65) word).map Prod.snd).flatten := by
    simp only [List.mem_flatten, List.mem_map]
    constructor
    · rintro ⟨run,hr,hp⟩
      exact ⟨run.2,⟨run,hr,rfl⟩,hp⟩
    · rintro ⟨_,⟨run,hr,rfl⟩,hp⟩
      exact ⟨run,hr,hp⟩
  rw [flat, eq, occupiedRows65_mem]
  change (∃ i, p = 0+i ∧ word[i]?.any (· != .empty) = true) ↔ word[p]?.getD .empty ≠ .empty
  simp only [Nat.zero_add]
  cases e : word[p]? <;> simp [e]

private def columnRunChecks65 (word : List Role) : Bool :=
  let runs := (count% columnRuns65) word
  runs.all (fun (bot,rows) => !rows.isEmpty && rows == List.range' bot rows.length &&
    (rows.length == 1 || rows.all (fun z => (count% cell65) word z == .C))) &&
  (List.range 4).all (fun z =>
    if (count% cell65) word z == .C && (count% cell65) word (z+1) == .C then
      runs.any (fun (_,rows) => rows.contains z && rows.contains (z+1)) else true)

private theorem checked_columns65 : admissibleColumns65.all columnRunChecks65 = true := by
  decide +kernel

/-- Every vertical run is a nonempty interval, wholly crystalline if it spans multiple rows. -/
theorem columnRuns65_interval {word : List Role} (admiss : word ∈ admissibleColumns65)
    {run : Nat × List Nat} (present : run ∈ (count% columnRuns65) word) :
    run.2 ≠ [] ∧ run.2 = List.range' run.1 run.2.length ∧
      (run.2.length = 1 ∨ ∀ z ∈ run.2, (count% cell65) word z = .C) := by
  have check := List.all_eq_true.mp checked_columns65 _ admiss
  change columnRunChecks65 word = true at check
  simp only [columnRunChecks65, Bool.and_eq_true] at check
  have runCheck := List.all_eq_true.mp check.1 _ present
  obtain ⟨bot, rows⟩ := run
  simpa only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    beq_iff_eq, List.all_eq_true, and_assoc] using runCheck

/-- A vertical crystal bond joins two rows in one scanned run. -/
theorem columnRuns65_crystal_bond {word : List Role} (admiss : word ∈ admissibleColumns65)
    {z : Nat} (fit : z < 4) (a : (count% cell65) word z = .C)
    (b : (count% cell65) word (z+1) = .C) :
    ∃ run ∈ (count% columnRuns65) word, z ∈ run.2 ∧ z+1 ∈ run.2 := by
  have check := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked_columns65 _ admiss)).2
  have h := List.all_eq_true.mp check z (List.mem_range.mpr fit)
  simpa only [a, b, BEq.rfl, Bool.and_self, ite_true, List.any_eq_true, Bool.and_eq_true,
    List.contains_iff_mem] using h

private def RunBefore65 (a b : Run65) : Prop := ∀ p ∈ a.2, ∀ q ∈ b.2, p < q

private theorem occupiedRows65_ge (word : List Role) (z p : Nat)
    (h : p ∈ occupiedRows65 z word) : z ≤ p := by
  obtain ⟨i,rfl,_⟩ := (occupiedRows65_mem z word p).mp h
  omega

private theorem occupiedRows65_sorted (word : List Role) (z : Nat) :
    (occupiedRows65 z word).Pairwise (· < ·) := by
  induction word generalizing z with
  | nil => exact .nil
  | cons cell rest ih =>
    have extend : (z :: occupiedRows65 (z+1) rest).Pairwise (· < ·) :=
      .cons (fun p hp => occupiedRows65_ge rest (z+1) p hp) (ih _)
    cases cell
    · exact ih _
    · exact extend
    · exact extend
    · exact extend

/-- Rows of an earlier run are strictly below all rows of a later run. -/
theorem columnRuns65_sorted (word : List Role) : ((count% columnRuns65) word).Pairwise RunBefore65 := by
  have sorted : (((count% columnRunsFrom65) 0 word).map Prod.snd).flatten.Pairwise (· < ·) := by
    rw [flatten_runs65]
    exact occupiedRows65_sorted word 0
  exact (List.pairwise_map (f := Prod.snd)).mp (List.pairwise_flatten.mp sorted).2

/-- A row determines its vertical run uniquely. -/
theorem columnRuns65_unique {word : List Role} {a b : Nat × List Nat} {z : Nat}
    (ha : a ∈ (count% columnRuns65) word) (hb : b ∈ (count% columnRuns65) word)
    (za : z ∈ a.2) (zb : z ∈ b.2) : a = b := by
  have go (runs : List Run65) (sorted : runs.Pairwise RunBefore65)
      (ha : a ∈ runs) (hb : b ∈ runs) : a = b := by
    induction runs with
    | nil => simp at ha
    | cons head rest ih =>
      obtain ⟨cross,restSorted⟩ := List.pairwise_cons.mp sorted
      rcases List.mem_cons.mp ha with equalA | insideA
      · subst head
        rcases List.mem_cons.mp hb with equalB | insideB
        · exact equalB.symm
        · exact (Nat.lt_irrefl z (cross b insideB z za z zb)).elim
      · rcases List.mem_cons.mp hb with equalB | insideB
        · subst head
          exact (Nat.lt_irrefl z (cross a insideA z zb z za)).elim
        · exact ih restSorted insideA insideB
  exact go _ (columnRuns65_sorted word) ha hb

private theorem taggedRuns_exposed (contacts : List Nat) (below : Run65) (runs : List Run65)
    {run : Run65} {link : Link65} (h : (run,link) ∈ taggedRuns65 contacts below runs) :
    link.1 = exposed65 contacts run := by
  induction runs generalizing below with
  | nil => simp [taggedRuns65] at h
  | cons head rest ih =>
    rcases List.mem_cons.mp h with eq | h
    · cases eq
      rfl
    · exact ih head h

private theorem taggedRuns_stop (contacts : List Nat) (below : Run65) (runs : List Run65)
    (sorted : (below :: runs).Pairwise RunBefore65) (bottoms : ∀ run ∈ runs, run.1 ∈ run.2 ∧ ∀ z ∈ run.2, run.1 ≤ z)
    {run : Run65} {link : Link65} (h : (run,link) ∈ taggedRuns65 contacts below runs)
    (owner : List Nat) : link.2 = some owner ↔
      (run.1 = 0 ∧ owner = []) ∨ (0 < run.1 ∧ ∃ prev ∈ below :: runs,
        run.1-1 ∈ prev.2 ∧ owner = exposed65 contacts prev) := by
  induction runs generalizing below with
  | nil => simp [taggedRuns65] at h
  | cons head rest ih =>
    obtain ⟨before, sorted'⟩ := List.pairwise_cons.mp sorted
    rcases List.mem_cons.mp h with eq | h
    · have eq' : (run,link) = (head,exposed65 contacts head,stop65 below (exposed65 contacts below) head.1) := eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq'
      change stop65 below (exposed65 contacts below) run.1 = some owner ↔ _
      by_cases zero : run.1 = 0
      · simp [stop65,zero,eq_comm]
      have noRest (prev : Run65) (hp : prev ∈ run :: rest) (hr : run.1-1 ∈ prev.2) : False := by
        have headBot := bottoms run (by simp)
        rcases List.mem_cons.mp hp with rfl | hr'
        · have le := headBot.2 _ hr
          omega
        · have lt := (List.pairwise_cons.mp sorted').1 prev hr' run.1 headBot.1 _ hr
          omega
      simp only [stop65,beq_iff_eq,zero,ite_false,false_and,false_or]
      by_cases hit : run.1-1 ∈ below.2
      · simp only [List.contains_iff_mem,hit,ite_true,Option.some.injEq]
        constructor
        · intro eq
          exact ⟨by omega,below,List.mem_cons_self,hit,eq.symm⟩
        · rintro ⟨_,prev,hp,hr,ownerEq⟩
          rcases List.mem_cons.mp hp with same | hp
          · subst prev
            exact ownerEq.symm
          · exact (noRest prev hp hr).elim
      · simp only [List.contains_iff_mem,hit,ite_false,reduceCtorEq,false_iff]
        rintro ⟨_,prev,hp,hr,_⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hit hr
        · exact noRest prev hp hr
    · have runIn : run ∈ rest := by
        rw [← taggedRuns_projects contacts head rest]
        exact List.mem_map.mpr ⟨(run,link),h,rfl⟩
      rw [ih head sorted' (fun a ha => bottoms a (List.mem_cons_of_mem _ ha)) h]
      apply or_congr_right
      constructor
      · rintro ⟨pos,prev,hm,hit,eq⟩
        exact ⟨pos,prev,List.mem_cons_of_mem _ hm,hit,eq⟩
      · rintro ⟨pos,prev,hm,hit,eq⟩
        rcases List.mem_cons.mp hm with rfl | hm
        · have lt₁ := before head (by simp) _ hit _ (bottoms head (by simp)).1
          have lt₂ := (List.pairwise_cons.mp sorted').1 run runIn _ (bottoms head (by simp)).1 _
            (bottoms run (List.mem_cons_of_mem _ runIn)).1
          omega
        · exact ⟨pos,prev,hm,hit,eq⟩

private theorem tagged_column_hits {word : List Role} {contacts : List Nat}
    {run : Run65} {link : Link65}
    (h : (run,link) ∈ taggedRuns65 contacts (0,[]) ((count% columnRuns65) word)) :
    run ∈ (count% columnRuns65) word := by
  rw [← taggedRuns_projects contacts (0,[]) ((count% columnRuns65) word)]
  exact List.mem_map.mpr ⟨(run,link),h,rfl⟩

/-- A tagged support names the exposed rows of the run immediately below, or the ground. -/
theorem taggedColumn65_stop_iff {word : List Role} (admiss : word ∈ admissibleColumns65)
    {contacts : List Nat} {run : Nat × List Nat} {link : List Nat × Option (List Nat)}
    (h : (run,link) ∈ taggedRuns65 contacts (0,[]) ((count% columnRuns65) word))
    (owner : List Nat) : link.2 = some owner ↔
      (run.1 = 0 ∧ owner = []) ∨ (0 < run.1 ∧ ∃ prev ∈ (count% columnRuns65) word,
        run.1-1 ∈ prev.2 ∧ owner = exposed65 contacts prev) := by
  have sorted : ((0,[]) :: (count% columnRuns65) word).Pairwise RunBefore65 :=
    .cons (by simp [RunBefore65]) (columnRuns65_sorted word)
  have bounds (u : Run65) (hu : u ∈ (count% columnRuns65) word) :
      u.1 ∈ u.2 ∧ ∀ z ∈ u.2, u.1 ≤ z := by
    obtain ⟨hne,range,_⟩ := columnRuns65_interval admiss hu
    have pos : 0 < u.2.length := List.length_pos_iff.mpr hne
    exact ⟨range ▸ List.mem_range'_1.mpr ⟨Nat.le_refl _, by omega⟩,
      fun z hz => (List.mem_range'_1.mp (range ▸ hz)).1⟩
  rw [taggedRuns_stop contacts (0,[]) _ sorted bounds h owner]
  simp

private theorem word_cell65_ne_empty_bound {word : List Role} {z : Nat}
    (admiss : word ∈ admissibleColumns65) (live : (count% cell65) word z ≠ .empty) : z < 5 := by
  have length := (admissibleCol65_iff word).mp ((mem_admissibleColumns65 word).mp admiss) |>.1
  apply Classical.byContradiction
  intro large
  apply live
  change word[z]?.getD .empty = .empty
  rw [List.getElem?_eq_none (by omega)]
  rfl

/-- The sites of a vertical run are connected in the physical adhesion graph. -/
theorem columnRuns65_connectedIn {word : List Role} (admiss : word ∈ admissibleColumns65)
    (raw : Raw 6 Role) (q : Fin 6) (read : ∀ z, raw ⟨z,q⟩ = (count% cell65) word z)
    {run : Nat × List Nat} (inRuns : run ∈ (count% columnRuns65) word)
    {u v : Nat} (hu : u ∈ run.2) (hv : v ∈ run.2) :
    ConnectedIn (occupied raw 5) (connected raw) ⟨u,q⟩ ⟨v,q⟩ := by
  have live (z : Nat) (hz : z ∈ run.2) : (⟨z,q⟩ : Site 6) ∈ occupied raw 5 := by
    have mat := (columnRuns65_cover word z).mp ⟨run,inRuns,hz⟩
    exact (occupied_iff _ _ _).mpr ⟨word_cell65_ne_empty_bound admiss mat, (read z).symm ▸ mat⟩
  obtain ⟨_,range,single | crystals⟩ := columnRuns65_interval admiss inRuns
  · have a := List.mem_range'_1.mp (range ▸ hu)
    have b := List.mem_range'_1.mp (range ▸ hv)
    have eq : u = v := by omega
    subst v
    exact .seed (live u hu) (by simp)
  · have upward (a b : Nat) (ha : a ∈ run.2) (hb : b ∈ run.2) (le : a ≤ b) :
        ConnectedIn (occupied raw 5) (connected raw) ⟨b,q⟩ ⟨a,q⟩ := by
      obtain ⟨d,rfl⟩ : ∃ d, b = a+d := ⟨b-a,by omega⟩
      induction d with
      | zero => exact .seed (live a ha) (by simp)
      | succ d ih =>
        have aRange := List.mem_range'_1.mp (range ▸ ha)
        have bRange := List.mem_range'_1.mp (range ▸ hb)
        have prev : a+d ∈ run.2 := range ▸ List.mem_range'_1.mpr ⟨by omega,by omega⟩
        have e : connected raw ⟨a+(d+1),q⟩ ⟨a+d,q⟩ = true := by
          simp [connected,read,crystals _ hb,crystals _ prev,Nat.add_assoc]
        exact .step (live _ hb) e (ih prev (Nat.le_add_right _ _))
    by_cases le : v ≤ u
    · exact upward v u hv hu le
    · exact connectedIn_symm (fun a b h => connected_symmetric raw a b ▸ h)
        (upward u v hu hv (by omega))

private theorem runRow_live65 {word : List Role} (admiss : word ∈ admissibleColumns65)
    {raw : Raw 6 Role} {q : Fin 6} (read : ∀ z, raw ⟨z,q⟩ = (count% cell65) word z)
    {run : Run65} (present : run ∈ (count% columnRuns65) word) {z : Nat} (row : z ∈ run.2) :
    (⟨z,q⟩ : Site 6) ∈ occupied raw 5 := by
  have mat := (columnRuns65_cover word z).mp ⟨run,present,row⟩
  exact (occupied_iff _ _ _).mpr ⟨word_cell65_ne_empty_bound admiss mat, (read z).symm ▸ mat⟩

/-- A run without horizontal bonds forms an entire physical adhesion group. -/
theorem columnRuns65_isolated_group {word : List Role} (admiss : word ∈ admissibleColumns65)
    (raw : Raw 6 Role) (q : Fin 6) (read : ∀ z, raw ⟨z,q⟩ = (count% cell65) word z)
    {run : Nat × List Nat} (present : run ∈ (count% columnRuns65) word)
    (isolated : ∀ z ∈ run.2, ∀ p ∈ occupied raw 5, p.q ≠ q → connected raw p ⟨z,q⟩ = false) :
    ∃ g ∈ adhesionGroups raw 5, ∀ p : Site 6, p ∈ g ↔ p.q = q ∧ p.z ∈ run.2 := by
  obtain ⟨hne,range,_⟩ := columnRuns65_interval admiss present
  have bottom : run.1 ∈ run.2 := by
    have pos := List.length_pos_iff.mpr hne
    exact range ▸ List.mem_range'_1.mpr ⟨Nat.le_refl _, by omega⟩
  obtain ⟨g,hg,start⟩ := adhesionGroups_cover raw 5 (runRow_live65 admiss read present bottom)
  have follows {p : Site 6} (path : ConnectedIn (occupied raw 5) (connected raw) p ⟨run.1,q⟩) :
      p.q = q ∧ p.z ∈ run.2 := by
    induction path with
    | @seed p live eq =>
      have same : p = ⟨run.1,q⟩ := of_decide_eq_true eq
      subst p
      exact ⟨rfl,bottom⟩
    | @step p other hp edge _ ih =>
      obtain ⟨v,r⟩ := other
      obtain ⟨u,s⟩ := p
      obtain ⟨hs,mem⟩ := ih
      change r = q at hs
      subst r
      have sq : s = q := by
        apply Classical.byContradiction
        intro unequal
        exact Bool.noConfusion (edge.symm.trans (isolated v mem ⟨u,s⟩ hp unequal))
      subst s
      refine ⟨rfl,?_⟩
      have e : (count% cell65) word u = .C ∧ (count% cell65) word v = .C ∧
          (u+1 = v ∨ v+1 = u) := by
        have noLoop : ∀ t : Fin 6, ringAdjacent t t = false := by decide
        simpa [connected, read, noLoop, and_assoc] using edge
      obtain ⟨cu,cv,eq | eq⟩ := e
      · subst v
        have fit := word_cell65_ne_empty_bound admiss (fun h => Role.noConfusion (cv.symm.trans h))
        obtain ⟨bond,hb,lo,hi⟩ := columnRuns65_crystal_bond admiss (by omega) cu cv
        exact (columnRuns65_unique hb present hi mem) ▸ lo
      · subst u
        have fit := word_cell65_ne_empty_bound admiss (fun h => Role.noConfusion (cu.symm.trans h))
        obtain ⟨bond,hb,lo,hi⟩ := columnRuns65_crystal_bond admiss (by omega) cv cu
        exact (columnRuns65_unique hb present lo mem) ▸ hi
  refine ⟨g,hg,fun p => ⟨fun hp => follows (adhesionGroups_connectedIn raw 5 hg hp start), ?_⟩⟩
  rcases p with ⟨z,s⟩
  rintro ⟨sq,mem⟩
  change s = q at sq
  subst s
  exact adhesionGroups_closed raw 5 hg start (columnRuns65_connectedIn admiss raw q read present mem bottom)

/-- A visible link identifies rows of the same physical middle-column group. -/
theorem taggedColumn65_contact_connects {word : List Role} (admiss : word ∈ admissibleColumns65)
    (raw : Raw 6 Role) (q : Fin 6) (read : ∀ z, raw ⟨z,q⟩ = (count% cell65) word z)
    {contacts : List Nat} {run : Nat × List Nat} {link : List Nat × Option (List Nat)}
    (tagged : (run,link) ∈ taggedRuns65 contacts (0,[]) ((count% columnRuns65) word))
    (contact : ∀ z ∈ contacts, z ∈ run.2 →
      ConnectedIn (occupied raw 5) (connected raw) ⟨z,1⟩ ⟨z,q⟩)
    {u v : Nat} (hu : u ∈ link.1) (hv : v ∈ link.1) :
    ConnectedIn (occupied raw 5) (connected raw) ⟨u,1⟩ ⟨v,1⟩ := by
  have exposed := taggedRuns_exposed contacts (0,[]) _ tagged
  rw [exposed] at hu hv
  obtain ⟨hu, uContact⟩ := List.mem_filter.mp hu
  obtain ⟨hv, vContact⟩ := List.mem_filter.mp hv
  have vert := columnRuns65_connectedIn admiss raw q read (tagged_column_hits tagged) hu hv
  have left := contact u (List.contains_iff_mem.mp uContact) hu
  have right := contact v (List.contains_iff_mem.mp vContact) hv
  exact connectedIn_trans left (connectedIn_trans vert
    (connectedIn_symm (fun a b h => connected_symmetric raw a b ▸ h) right))

private theorem triple65_reads_cell (l m r : List Role) (z : Nat) (hz : z < 5) :
    let raw := Grid.raw .empty ((count% triple65) l m r)
    raw ⟨z,0⟩ = (count% cell65) l z ∧ raw ⟨z,1⟩ = (count% cell65) m z ∧
      raw ⟨z,2⟩ = (count% cell65) r z := by
  change (if h : z < 5 then _ else _) = _ ∧ (if h : z < 5 then _ else _) = _ ∧
    (if h : z < 5 then _ else _) = _
  rw [dite_eq_left hz, dite_eq_left hz, dite_eq_left hz]
  exact ⟨rfl,rfl,rfl⟩

private theorem summaryLinks_connected65 {raw : Raw 6 Role} {q : Fin 6} {word : List Role}
    (admiss : word ∈ admissibleColumns65) (read : ∀ z, raw ⟨z,q⟩ = (count% cell65) word z)
    {contacts : List Nat} {links : List Link65}
    (sum : (count% summarize65) contacts ((count% columnRuns65) word) = some links)
    (contact : ∀ z ∈ contacts, (⟨z,q⟩ : Site 6) ∈ occupied raw 5 →
      ConnectedIn (occupied raw 5) (connected raw) ⟨z,1⟩ ⟨z,q⟩) :
    ∀ link ∈ links, ∀ u ∈ link.1, ∀ v ∈ link.1,
      ConnectedIn (occupied raw 5) (connected raw) ⟨u,1⟩ ⟨v,1⟩ := by
  intro link present u hu v hv
  have vis := (summarize65_some_iff _ _ _).mp sum |>.2
  rw [vis] at present
  obtain ⟨⟨run,link'⟩,member,equal⟩ := List.mem_map.mp present
  change link' = link at equal
  subst link'
  have tagged := (List.mem_filter.mp member).1
  exact taggedColumn65_contact_connects admiss raw q read tagged
    (fun z hc hr => contact z hc (runRow_live65 admiss read (tagged_column_hits tagged) hr)) hu hv

/-- Every merged contact part is contained in one physical middle-column adhesion component. -/
theorem contactParts65_connectedIn {raw : Raw 6 Role} {links : List (List Nat × Option (List Nat))}
    (contact : ∀ link ∈ links, ∀ u ∈ link.1, ∀ v ∈ link.1,
      ConnectedIn (occupied raw 5) (connected raw) ⟨u,1⟩ ⟨v,1⟩) :
    ∀ part ∈ contactParts65 links, ∀ u ∈ part, ∀ v ∈ part,
      ConnectedIn (occupied raw 5) (connected raw) ⟨u,1⟩ ⟨v,1⟩ :=
  contactParts65_respects links
    (R := fun u v => ConnectedIn (occupied raw 5) (connected raw) ⟨u,1⟩ ⟨v,1⟩)
    (fun p => connectedIn_symm (fun a b h => connected_symmetric raw a b ▸ h) p)
    connectedIn_trans contact

private theorem extend_read65 {word : List Role} (admiss : word ∈ admissibleColumns65)
    (x : Skeleton sixFive) (q : Fin 6)
    (read : ∀ z < 5, Grid.raw .empty x ⟨z,q⟩ = (count% cell65) word z) :
    ∀ z, Grid.raw .empty x ⟨z,q⟩ = (count% cell65) word z := by
  intro z
  by_cases hz : z < 5
  · exact read z hz
  have empty : (count% cell65) word z = .empty :=
    Classical.byContradiction (fun h => hz (word_cell65_ne_empty_bound admiss h))
  rw [empty]
  exact dite_eq_right hz

private theorem middle_hop65 {raw : Raw 6 Role} {q : Fin 6} {z : Nat}
    (adj : ringAdjacent 1 q = true) (zFit : z < 5)
    (mid : (count% material65) (raw ⟨z,1⟩) = true)
    (side : (count% material65) (raw ⟨z,q⟩) = true) :
    ConnectedIn (occupied raw 5) (connected raw) ⟨z,1⟩ ⟨z,q⟩ := by
  obtain ⟨midLive,midMaterial⟩ := (count% material65_iff) _ |>.mp mid
  obtain ⟨sideLive,sideMaterial⟩ := (count% material65_iff) _ |>.mp side
  have edge : connected raw ⟨z,1⟩ ⟨z,q⟩ = true := by
    simp [connected, midLive, midMaterial, sideLive, sideMaterial, adj]
  exact .step ((occupied_iff _ _ _).mpr ⟨zFit,midLive⟩) edge
    (.seed ((occupied_iff _ _ _).mpr ⟨zFit,sideLive⟩) (by simp))

/-- On a three-column half, the summaries only merge rows connected by physical bonds. -/
theorem triple65_contactParts_connectedIn (l m r : List Role)
    (hl : l ∈ admissibleColumns65) (hm : m ∈ admissibleColumns65) (hr : r ∈ admissibleColumns65)
    (left mid right : List (List Nat × Option (List Nat)))
    (sl : (count% summarize65) (((count% materialRows65) m).filter ((count% materialRows65) l).contains)
      ((count% columnRuns65) l) = some left)
    (sm : (count% summarize65) ((count% materialRows65) m) ((count% columnRuns65) m) = some mid)
    (sr : (count% summarize65) (((count% materialRows65) m).filter ((count% materialRows65) r).contains)
      ((count% columnRuns65) r) = some right) :
    let raw := Grid.raw .empty ((count% triple65) l m r)
    ∀ part ∈ contactParts65 (left ++ mid ++ right), ∀ u ∈ part, ∀ v ∈ part,
      ConnectedIn (occupied raw 5) (connected raw) ⟨u,1⟩ ⟨v,1⟩ := by
  let x := (count% triple65) l m r
  let raw := Grid.raw .empty x
  have rm := extend_read65 hm x 1 (fun z hz => (triple65_reads_cell l m r z hz).2.1)
  have flank (word : List Role) (hw : word ∈ admissibleColumns65) (q : Fin 6)
      (read : ∀ z, raw ⟨z,q⟩ = (count% cell65) word z) (adj : ringAdjacent 1 q = true)
      (links : List Link65) (sum : (count% summarize65)
        (((count% materialRows65) m).filter ((count% materialRows65) word).contains)
        ((count% columnRuns65) word) = some links) :
      ∀ link ∈ links, ∀ a ∈ link.1, ∀ b ∈ link.1,
        ConnectedIn (occupied raw 5) (connected raw) ⟨a,1⟩ ⟨b,1⟩ := by
    apply summaryLinks_connected65 hw read sum
    intro z hz live
    obtain ⟨hmid, hside⟩ := List.mem_filter.mp hz
    apply middle_hop65 (raw := raw) (q := q) (z := z) adj ((occupied_iff _ _ _).mp live).1
    · change (count% material65) (Grid.raw .empty x ⟨z,1⟩) = true
      rw [rm]
      exact (List.mem_filter.mp hmid).2
    · rw [read]
      exact (List.mem_filter.mp (List.contains_iff_mem.mp hside)).2
  apply contactParts65_connectedIn
  intro link h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · exact flank l hl 0 (extend_read65 hl x 0 (fun z hz => (triple65_reads_cell l m r z hz).1))
        (by decide) left sl link h
    · exact summaryLinks_connected65 hm rm sm (fun _ _ live => .seed live (by simp)) link h
  · exact flank r hr 2 (extend_read65 hr x 2 (fun z hz => (triple65_reads_cell l m r z hz).2.2))
      (by decide) right sr link h

end TMAM
