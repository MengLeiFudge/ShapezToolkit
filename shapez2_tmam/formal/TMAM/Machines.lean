import TMAM.Physics

namespace TMAM

structure Materials (α : Type) where
  empty : α
  pin : α
  crystal : Color → α
  paint : Color → α → α
  role : α → Role

def labeled : Materials Cell where
  empty := .empty
  pin := .pin
  crystal := .crystal
  paint := fun color cell => match cell with
    | .ordinary kind _ => .ordinary kind color
    | cell => cell
  role := Cell.role

def spatial : Materials Role where
  empty := .empty
  pin := .P
  crystal := fun _ => .C
  paint := fun _ => id
  role := id

inductive Side where
  | front | back
  deriving DecidableEq, Repr

def Side.keeps (side : Side) (q : Fin n) : Bool :=
  match side with
  | .front => q.val < n / 2
  | .back => q.val ≥ n / 2

def rotate (x : Grid c α) (turns : Nat) : Grid c α := fun z q =>
  x z ⟨(q.val + c.n - turns % c.n) % c.n, Nat.mod_lt _ c.widthPositive⟩

def cut (m : Materials α) (x : Grid c α) (side : Side) : Grid c α :=
  let raw := Grid.raw m.empty x
  let fusion := fusionGroups (fun p => m.role (raw p)) c.H
  collapse c m.empty m.role (fun p => if side.keeps p.q then raw p else m.empty) c.H fusion

def mergeHalves (x y : Grid c α) : Grid c α := fun z q =>
  if Side.front.keeps q then x z q else y z q

def swap (m : Materials α) (x y : Grid c α) (outlet : Side) : Grid c α :=
  match outlet with
  | .front => mergeHalves (cut m x .front) (cut m y .back)
  | .back => mergeHalves (cut m y .front) (cut m x .back)

def stackInput (m : Materials α) (lower upper : Grid c α) : Raw c.n α := fun p =>
  if p.z < c.H + 1 then Grid.raw m.empty lower p
  else Grid.raw m.empty upper { p with z := p.z - (c.H + 1) }

def stack (m : Materials α) (lower upper : Grid c α) : Grid c α :=
  collapse c m.empty m.role (stackInput m lower upper) (2 * c.H + 1)

theorem stack_crystal_from_lower (m : Materials α) (emptyRole : m.role m.empty ≠ .C)
    (lower upper : Grid c α) (z : Fin c.H) (q : Fin c.n)
    (crystal : m.role (stack m lower upper z q) = .C) :
    stack m lower upper z q = lower z q := by
  have present : stack m lower upper z q ≠ m.empty := fun h => emptyRole (h ▸ crystal)
  obtain ⟨src, mem, origin⟩ := select_origin _ _ _ present
  have sourceCrystal : m.role (stackInput m lower upper src) = .C := origin ▸ crystal
  have same := settlement_crystal_fixed _ _ _ mem sourceCrystal
  subst src
  simp [stackInput, Grid.raw, z.isLt, Nat.lt_succ_of_lt z.isLt] at origin
  exact origin

def pinBroken (c : Config) (raw : Raw c.n Role) : List (Group c.n) :=
  (fusionGroups raw c.H).filter fun group => group.any (·.z == c.H - 1)

def pinInput (m : Materials α) (x : Grid c α) : Raw c.n α :=
  let raw := Grid.raw m.empty x
  let broken := pinBroken c (fun p => m.role (raw p))
  fun p => match p.z with
  | 0 => if m.role (raw p) != .empty then m.pin else m.empty
  | z + 1 =>
    let old := { p with z := z }
    if z < c.H - 1 && !broken.any (·.contains old) then raw old else m.empty

def pin (m : Materials α) (x : Grid c α) : Grid c α :=
  collapse c m.empty m.role (pinInput m x) c.H

theorem stack_origin_column (m : Materials α) (lower upper : Grid c α)
    (z : Fin c.H) (q : Fin c.n) (present : stack m lower upper z q ≠ m.empty) :
    ∃ src : Site c.n, src.q = q ∧ stack m lower upper z q = stackInput m lower upper src := by
  obtain ⟨src, mem, value⟩ := select_origin _ _ _ present
  exact ⟨src, (settlement_column _ _ _ mem).symm, value⟩

def crystallize (m : Materials α) (color : Color) (x : Grid c α) : Grid c α :=
  let raw := Grid.raw m.empty x
  let nonempty := occupied (fun p => m.role (raw p)) c.H
  fun z q =>
    let cell := x z q
    if nonempty.any (fun p => z.val ≤ p.z) && (m.role cell == .empty || m.role cell == .P) then
      m.crystal color
    else cell

theorem crystallize_fills (x : Shape c) (color : Color) (z top : Fin c.H)
    (q anchor : Fin c.n) (below : z.val ≤ top.val) (nonempty : x top anchor ≠ .empty) :
    crystallize labeled color x z q ≠ .empty ∧ crystallize labeled color x z q ≠ .pin := by
  have site : (⟨top.val, anchor⟩ : Site c.n) ∈ sites c.n c.H := by
    exact List.mem_flatMap.mpr ⟨top.val, List.mem_range.mpr top.isLt,
      List.mem_map.mpr ⟨anchor, by simp, rfl⟩⟩
  have live : (⟨top.val, anchor⟩ : Site c.n) ∈
      occupied (fun p => (Grid.raw Cell.empty x p).role) c.H := by
    apply List.mem_filter.mpr
    refine ⟨site, ?_⟩
    simp only [Grid.raw, top.isLt, dite_true]
    generalize hx : x top anchor = cell at nonempty ⊢
    cases cell <;> simp_all [Cell.role]
  have belowTop : (occupied (fun p => (Grid.raw Cell.empty x p).role) c.H).any
      (fun p => z.val ≤ p.z) = true := by
    exact List.any_eq_true.mpr ⟨⟨top.val, anchor⟩, live, by simpa using below⟩
  simp only [crystallize, labeled, belowTop, Bool.true_and]
  cases x z q <;> simp [Cell.role]

theorem stack_upper_above_crystal (m : Materials α) (lower upper : Grid c α)
    {crystal upperCell origin : Site c.n}
    (retained : (crystal, crystal) ∈ settlement
      (fun p => m.role (stackInput m lower upper p)) (2 * c.H + 1) [])
    (placed : (upperCell, origin) ∈ settlement
      (fun p => m.role (stackInput m lower upper p)) (2 * c.H + 1) [])
    (underCap : crystal.z < c.H) (upperSource : c.H + 1 ≤ origin.z)
    (same : crystal.q = upperCell.q) : crystal.z < upperCell.z := by
  have col := settlement_column _ _ _ placed
  have lower : crystal.z < origin.z := by omega
  exact settlement_ordered _ _ _ (crystal, crystal) retained (upperCell, origin) placed
    (same.trans col) lower

def paint (m : Materials α) (color : Color) (x : Grid c α) : Grid c α :=
  fun z q => m.paint color (x z q)

def NonemptyGrid (m : Materials α) (x : Grid c α) : Prop :=
  ∃ z q, m.role (x z q) ≠ .empty

def Base (m : Materials α) (x : Grid c α) : Prop :=
  NonemptyGrid m x ∧ ∀ z q, m.role (x z q) = .empty ∨ (z.val = 0 ∧ m.role (x z q) = .N)

inductive Unary where
  | rotate (turns : Nat) | cut (side : Side) | pin | crystallize (color : Color) | paint (color : Color)

inductive Binary where
  | swap (outlet : Side) | stack

def Unary.apply (m : Materials α) (op : Unary) (x : Grid c α) : Grid c α :=
  match op with
  | .rotate turns => TMAM.rotate x turns
  | .cut side => TMAM.cut m x side
  | .pin => TMAM.pin m x
  | .crystallize color => TMAM.crystallize m color x
  | .paint color => TMAM.paint m color x

def Binary.apply (m : Materials α) (op : Binary) (x y : Grid c α) : Grid c α :=
  match op with
  | .swap outlet => TMAM.swap m x y outlet
  | .stack => TMAM.stack m x y

inductive MakeWith (m : Materials α) : Grid c α → Prop where
  | base {x} : Base m x → MakeWith m x
  | unary {x} (op : Unary) : MakeWith m x → NonemptyGrid m (op.apply m x) →
      MakeWith m (op.apply m x)
  | binary {x y} (op : Binary) : MakeWith m x → MakeWith m y → NonemptyGrid m (op.apply m x y) →
      MakeWith m (op.apply m x y)

abbrev Make (x : Shape c) := MakeWith labeled x
abbrev SpatialMake (x : Skeleton c) := MakeWith spatial x

theorem made_nonempty {m : Materials α} {x : Grid c α}
    (made : MakeWith m x) : NonemptyGrid m x := by
  cases made with
  | base base => exact base.1
  | unary _ _ nonempty => exact nonempty
  | binary _ _ _ nonempty => exact nonempty

theorem cell_role_empty_iff (cell : Cell) : cell.role = .empty ↔ cell = .empty := by
  cases cell <;> simp [Cell.role]

private def pinTower (c : Config) (k : Nat) : Shape c := fun z _ =>
  if z.val < k then .pin else if z.val = k then .ordinary .circle .uncolored else .empty

theorem pinTower_step (c : Config) (k : Nat) : pin labeled (pinTower c k) = pinTower c (k + 1) := by
  let feed := pinInput labeled (pinTower c k)
  have noCrystal (p : Site c.n) : (Grid.raw Cell.empty (pinTower c k) p).role ≠ .C := by
    simp only [Grid.raw, pinTower]
    split <;> try decide
    split <;> try decide
    split <;> decide
  have broken : pinBroken c (fun p => labeled.role (Grid.raw .empty (pinTower c k) p)) = [] := by
    unfold pinBroken
    have noGroups := fusionGroups_empty_of_no_crystal _ c.H noCrystal
    change (fusionGroups (fun p => (Grid.raw .empty (pinTower c k) p).role) c.H).filter _ = []
    rw [noGroups]
    rfl
  have atLevel (p : Site c.n) (within : p.z < c.H) : feed p = pinTower c (k + 1) ⟨p.z, within⟩ p.q := by
    obtain ⟨z, q⟩ := p
    cases z with
    | zero =>
      by_cases zero : k = 0
      · simp [feed, pinInput, Grid.raw, pinTower, c.heightPositive, zero, labeled, Cell.role]
      · have positive : 0 < k := by omega
        simp [feed, pinInput, Grid.raw, pinTower, c.heightPositive, positive, labeled, Cell.role]
    | succ z =>
      have below : z < c.H - 1 := by simp at within; omega
      have oldWithin : z < c.H := by omega
      simp only [feed, pinInput]
      change (if z < c.H - 1 && !(pinBroken c (fun p => labeled.role
        (Grid.raw .empty (pinTower c k) p))).any (·.contains ⟨z, q⟩) then
          Grid.raw .empty (pinTower c k) ⟨z, q⟩ else .empty) = _
      rw [broken]
      simp [below, Grid.raw, oldWithin, pinTower]
  have solid (p : Site c.n) (live : p ∈ occupied (Cell.role ∘ feed) c.H) (higher : p.z > 0) :
      (feed {p with z := p.z - 1}).role ≠ .empty := by
    obtain ⟨within, role⟩ := (occupied_iff _ _ _).mp live
    have current := atLevel p within
    have prev : p.z - 1 < c.H := by omega
    have lower := atLevel {p with z := p.z - 1} prev
    change (feed p).role ≠ .empty at role
    rw [current] at role
    have under : p.z ≤ k + 1 := by
      by_cases fits : p.z ≤ k + 1
      · exact fits
      · have over : k + 1 < p.z := by omega
        simp [pinTower, Nat.not_lt_of_ge (Nat.le_of_lt over), Nat.ne_of_gt over, Cell.role] at role
    rw [lower]
    have desc : p.z - 1 < k + 1 := by omega
    simpa [pinTower, desc] using (by decide : Cell.pin.role ≠ .empty)
  unfold pin
  change collapse c .empty Cell.role feed c.H = _
  rw [collapse_eq_of_solid_columns c .empty Cell.role feed c.H (Nat.le_refl _) cell_role_empty_iff solid]
  funext z q
  exact atLevel ⟨z.val, q⟩ z.isLt

theorem pinTower_make (c : Config) (k : Nat) : Make (pinTower c k) := by
  have nonempty (level : Nat) : NonemptyGrid labeled (pinTower c level) := by
    refine ⟨⟨0, c.heightPositive⟩, ⟨0, c.widthPositive⟩, ?_⟩
    cases level <;> simp [pinTower, labeled, Cell.role]
  induction k with
  | zero =>
    apply MakeWith.base
    refine ⟨nonempty 0, ?_⟩
    intro z q
    by_cases base : z.val = 0 <;> simp [pinTower, base, labeled, Cell.role]
  | succ k ih =>
    have made : Make (pin labeled (pinTower c k)) := MakeWith.unary .pin ih (by
      change NonemptyGrid labeled (pin labeled (pinTower c k))
      rw [pinTower_step]
      exact nonempty (k + 1))
    rwa [pinTower_step] at made

def groundPins (c : Config) (mask : Fin c.n → Bool) : Shape c := fun z q =>
  if z.val == 0 && mask q then .pin else .empty

theorem groundPins_nonempty (c : Config) (mask : Fin c.n → Bool) {q : Fin c.n}
    (kept : mask q = true) : NonemptyGrid labeled (groundPins c mask) :=
  ⟨⟨0, c.heightPositive⟩, q, by simp [groundPins, kept, labeled, Cell.role]⟩

theorem groundPins_full_make (c : Config) : Make (groundPins c (fun _ => true)) := by
  let tower := pinTower c c.H
  let full : Shape c := fun _ _ => .crystal .red
  let ground := groundPins c (fun _ => true)
  have crystallized : crystallize labeled .red tower = full := by
    funext z q
    have atPin : tower z q = .pin := by simp [tower, pinTower, z.isLt]
    let raw := Cell.role ∘ Grid.raw .empty tower
    have live : (⟨z.val, q⟩ : Site c.n) ∈ occupied raw c.H :=
      (occupied_iff _ _ _).mpr ⟨z.isLt, by simp [raw, Grid.raw, z.isLt, atPin, Cell.role]⟩
    have hit : (occupied raw c.H).any (fun p => z.val ≤ p.z) = true :=
      List.any_eq_true.mpr ⟨⟨z.val, q⟩, live, by simp⟩
    change (if ((occupied raw c.H).any (fun p => z.val ≤ p.z)) &&
      ((tower z q).role == .empty || (tower z q).role == .P) then .crystal .red else tower z q) = _
    rw [hit, atPin]
    rfl
  have crystalMade : Make full := by
    rw [← crystallized]
    apply MakeWith.unary (.crystallize .red) (pinTower_make c c.H)
    change NonemptyGrid labeled (crystallize labeled .red tower)
    rw [crystallized]
    exact ⟨⟨0, c.heightPositive⟩, ⟨0, c.widthPositive⟩, Role.noConfusion⟩
  let raw := Grid.raw Cell.empty full
  have allCrystal (q : Fin c.n) (z : Nat) (hz : z < c.H) : (raw ⟨z, q⟩).role = .C := by
    simp [raw, Grid.raw, full, hz, Cell.role]
  have rawPin (p : Site c.n) (within : p.z < c.H) : pinInput labeled full p = ground ⟨p.z, within⟩ p.q := by
    obtain ⟨z, q⟩ := p
    cases z with
    | zero => simp [pinInput, ground, groundPins, Grid.raw, full, c.heightPositive, labeled, Cell.role]
    | succ z =>
      have inside : z < c.H := by simp at within; omega
      obtain ⟨g, hg, mem, high⟩ := fusionGroup_covers_vertical_run (Cell.role ∘ raw) c.H q (allCrystal q) inside
      have broken : g ∈ pinBroken c (Cell.role ∘ raw) := List.mem_filter.mpr
        ⟨hg, List.any_eq_true.mpr ⟨⟨c.H - 1, q⟩, high, by simp⟩⟩
      have erased : ((pinBroken c (Cell.role ∘ raw)).any (·.contains ⟨z, q⟩)) = true :=
        List.any_eq_true.mpr ⟨g, broken, by simpa using mem⟩
      unfold pinInput
      change (if z < c.H - 1 && !((pinBroken c (Cell.role ∘ raw)).any (·.contains ⟨z, q⟩)) then _ else _) = _
      rw [erased]
      simp [labeled, ground, groundPins]
  have pinned : pin labeled full = ground := by
    unfold pin
    change collapse c .empty Cell.role (pinInput labeled full) c.H = _
    rw [collapse_eq_of_solid_columns c .empty Cell.role _ c.H (Nat.le_refl _) cell_role_empty_iff]
    · funext z q
      exact rawPin ⟨z.val, q⟩ z.isLt
    · intro p hp higher
      obtain ⟨within, live⟩ := (occupied_iff _ _ _).mp hp
      change (pinInput labeled full p).role ≠ .empty at live
      rw [rawPin p within] at live
      have away : p.z ≠ 0 := by omega
      simp [ground, groundPins, away, Cell.role] at live
  change Make ground
  rw [← pinned]
  exact MakeWith.unary .pin crystalMade (by
    change NonemptyGrid labeled (pin labeled full)
    rw [pinned]
    exact groundPins_nonempty c _ (q := ⟨0, c.widthPositive⟩) rfl)

theorem cut_groundPins (c : Config) (mask : Fin c.n → Bool) (side : Side) :
    cut labeled (groundPins c mask) side = groundPins c (fun q => mask q && side.keeps q) := by
  let x := groundPins c mask
  let old := Grid.raw Cell.empty x
  let kept : Raw c.n Cell := fun p => if side.keeps p.q then old p else .empty
  have noCrystal (p : Site c.n) : (old p).role ≠ .C := by
    simp only [old, Grid.raw, x, groundPins]
    split <;> try decide
    split <;> decide
  have fusedNone := fusionGroups_empty_of_no_crystal (Cell.role ∘ old) c.H noCrystal
  unfold cut
  change collapse c .empty Cell.role kept c.H (fusionGroups (Cell.role ∘ old) c.H) = _
  rw [fusedNone, collapse_eq_of_solid_columns c .empty Cell.role kept c.H (Nat.le_refl _) cell_role_empty_iff]
  · funext z q
    by_cases side' : side.keeps q = true <;> simp [kept, old, Grid.raw, z.isLt, side', x, groundPins]
  · intro p hp high
    obtain ⟨within, live⟩ := (occupied_iff _ _ _).mp hp
    have away : p.z ≠ 0 := by omega
    simp [kept, old, Grid.raw, within, x, groundPins, away, Cell.role] at live

theorem groundPin_make (c : Config) (q : Fin c.n) :
    Make (groundPins c (fun r => r == q)) := by
  let all := groundPins c (fun _ => true)
  by_cases single : c.n = 1
  · have mask : (fun r : Fin c.n => r == q) = fun _ => true := by
      funext r
      have equal : r = q := Fin.ext (by have := r.isLt; have := q.isLt; omega)
      simp [equal]
    rw [mask]
    exact groundPins_full_make c
  have wide : 2 ≤ c.n := by have := c.widthPositive; omega
  let front := groundPins c Side.front.keeps
  have frontEq : cut labeled all .front = front := by
    simpa [all, front] using cut_groundPins c (fun _ => true) .front
  have frontMade : Make front := by
    rw [← frontEq]
    apply MakeWith.unary (.cut .front) (groundPins_full_make c)
    change NonemptyGrid labeled (cut labeled all .front)
    rw [frontEq]
    exact groundPins_nonempty c _ (q := ⟨0, c.widthPositive⟩) (by simp [Side.keeps]; omega)
  let mask (r : Fin c.n) : Bool := (r.val + 1) % c.n < c.n / 2
  have rotatedEq : rotate front (c.n - 1) = groundPins c mask := by
    funext z r
    have short : c.n - 1 < c.n := by omega
    have idx : r.val + c.n - (c.n - 1) = r.val + 1 := by omega
    simp [rotate, front, groundPins, Side.keeps, Nat.mod_eq_of_lt short, idx, mask]
  let last : Fin c.n := ⟨c.n - 1, by omega⟩
  have maskLast : mask last = true := by
    have top : c.n - 1 + 1 = c.n := by omega
    simp [mask, last, top]
    omega
  have rotatedMade : Make (groundPins c mask) := by
    rw [← rotatedEq]
    apply MakeWith.unary (.rotate (c.n - 1)) frontMade
    change NonemptyGrid labeled (rotate front (c.n - 1))
    rw [rotatedEq]
    exact groundPins_nonempty c _ maskLast
  have masked : (fun r : Fin c.n => mask r && Side.back.keeps r) = fun r => r == last := by
    funext r
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq]
    constructor
    · intro picked
      have ⟨inside, outside⟩ := Bool.and_eq_true_iff.mp picked
      have smaller := r.isLt
      by_cases equal : r.val = c.n - 1
      · exact Fin.ext equal
      · have short : r.val + 1 < c.n := by omega
        simp [mask, Nat.mod_eq_of_lt short] at inside
        simp [Side.keeps] at outside
        omega
    · intro equal
      subst r
      simp [maskLast, Side.keeps, last]
      omega
  have cutEq : cut labeled (groundPins c mask) .back = groundPins c (fun r => r == last) := by
    rw [cut_groundPins, masked]
  have lastMade : Make (groundPins c (fun r => r == last)) := by
    rw [← cutEq]
    apply MakeWith.unary (.cut .back) rotatedMade
    change NonemptyGrid labeled (cut labeled (groundPins c mask) .back)
    rw [cutEq]
    exact groundPins_nonempty c _ (q := last) (by simp)
  have placed : rotate (groundPins c (fun r => r == last)) (q.val + 1) = groundPins c (fun r => r == q) := by
    funext z r
    have eq : ((r.val + c.n - (q.val + 1) % c.n) % c.n = last.val) ↔ r.val = q.val := by
      have rBound := r.isLt
      have qBound := q.isLt
      change _ = c.n - 1 ↔ _
      by_cases short : q.val + 1 < c.n
      · rw [Nat.mod_eq_of_lt short]
        by_cases before : r.val < q.val + 1
        · have directly : r.val + c.n - (q.val + 1) < c.n := by omega
          rw [Nat.mod_eq_of_lt directly]
          omega
        · have atLeast : c.n ≤ r.val + c.n - (q.val + 1) := by omega
          rw [Nat.mod_eq_sub_mod atLeast, Nat.mod_eq_of_lt (by omega)]
          omega
      · have exactWidth : q.val + 1 = c.n := by omega
        rw [exactWidth, Nat.mod_self]
        simp [Nat.mod_eq_of_lt rBound]
        omega
    have colEq : (⟨(r.val + c.n - (q.val + 1) % c.n) % c.n, Nat.mod_lt _ c.widthPositive⟩ : Fin c.n) = last ↔ r = q := by
      simpa only [Fin.ext_iff] using eq
    simp [rotate, groundPins, colEq]
  rw [← placed]
  apply MakeWith.unary (.rotate (q.val + 1)) lastMade
  change NonemptyGrid labeled (rotate (groundPins c (fun r => r == last)) (q.val + 1))
  rw [placed]
  exact groundPins_nonempty c _ (q := q) (by simp)

theorem cut_eq_mask_of_solid_columns (x : Shape c) (side : Side)
    (solid : ∀ z q, z.val > 0 → x z q ≠ .empty →
      x ⟨z.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩ q ≠ .empty)
    (separate : ∀ g ∈ fusionGroups (Cell.role ∘ Grid.raw .empty x) c.H,
      (∀ p ∈ g, side.keeps p.q = true) ∨ (∀ p ∈ g, side.keeps p.q = false)) :
    cut labeled x side = fun z q => if side.keeps q then x z q else .empty := by
  let raw := Grid.raw Cell.empty x
  let keep : Site c.n → Bool := fun p => side.keeps p.q
  let kept : Raw c.n Cell := fun p => if keep p then raw p else .empty
  have mask := collapse_mask_of_separate_fusion c .empty Cell.role raw keep rfl separate
  change collapse c .empty Cell.role kept c.H (fusionGroups (Cell.role ∘ raw) c.H) = _
  rw [show collapse c .empty Cell.role kept c.H (fusionGroups (Cell.role ∘ raw) c.H) =
    collapse c .empty Cell.role kept c.H from mask]
  rw [collapse_eq_of_solid_columns c .empty Cell.role kept c.H (Nat.le_refl _) cell_role_empty_iff]
  · funext z q
    simp [kept, keep, raw, Grid.raw, z.isLt]
  · intro p hp above
    obtain ⟨within, live⟩ := (occupied_iff _ _ _).mp hp
    change (kept p).role ≠ .empty at live
    have retained : keep p = true := by
      cases h : keep p with
      | false => simp [kept, h, Cell.role] at live
      | true => rfl
    have present : x ⟨p.z, within⟩ p.q ≠ .empty := by
      simpa [kept, retained, raw, Grid.raw, within, cell_role_empty_iff] using live
    have below : p.z - 1 < c.H := by omega
    have support := solid ⟨p.z, within⟩ p.q above present
    have keepBelow : keep {p with z := p.z - 1} = true := retained
    simpa [kept, keepBelow, raw, Grid.raw, below, cell_role_empty_iff] using support

theorem cut_spatial_confined (start : Skeleton c) (side : Side) (z : Fin c.H) (q : Fin c.n)
    (outside : side.keeps q = false) : cut spatial start side z q = .empty := by
  by_cases h : cut spatial start side z q = .empty
  · exact h
  · let raw := Grid.raw Role.empty start
    let kept : Raw c.n Role := fun p => if side.keeps p.q then raw p else .empty
    let origins := settlement kept c.H (fusionGroups raw c.H)
    change select .empty kept origins ⟨z.val, q⟩ ≠ .empty at h
    obtain ⟨src, origin, reads⟩ := select_origin Role.empty kept origins h
    have same := settlement_column _ _ _ origin
    have excluded : side.keeps src.q = false := by simpa [← same] using outside
    exact False.elim (h (reads.trans (by simp [kept, excluded])))

variable {c : Config}

def turnCol (q : Fin c.n) (turns : Nat) : Fin c.n :=
  ⟨(q.val + turns % c.n) % c.n, Nat.mod_lt _ c.widthPositive⟩

def unturnCol (q : Fin c.n) (turns : Nat) : Fin c.n :=
  ⟨(q.val + c.n - turns % c.n) % c.n, Nat.mod_lt _ c.widthPositive⟩

theorem unturn_turn (q : Fin c.n) (turns : Nat) : unturnCol (turnCol q turns) turns = q := by
  let t := turns % c.n
  have tBound : t < c.n := Nat.mod_lt _ c.widthPositive
  apply Fin.ext
  change (((q.val + t) % c.n) + c.n - t) % c.n = q.val
  rw [show (q.val + t) % c.n + c.n - t = (q.val + t) % c.n + (c.n - t) from by omega, Nat.mod_add_mod]
  rw [show q.val + t + (c.n - t) = q.val + c.n from by omega]
  simp [Nat.mod_eq_of_lt q.isLt]

theorem turn_unturn (q : Fin c.n) (turns : Nat) : turnCol (unturnCol q turns) turns = q := by
  let t := turns % c.n
  have tBound : t < c.n := Nat.mod_lt _ c.widthPositive
  apply Fin.ext
  change (((q.val + c.n - t) % c.n) + t) % c.n = q.val
  rw [Nat.mod_add_mod, show q.val + c.n - t + t = q.val + c.n from by omega]
  simp [Nat.mod_eq_of_lt q.isLt]

theorem turnCol_injective (turns : Nat) {a b : Fin c.n}
    (eq : turnCol a turns = turnCol b turns) : a = b := by
  simpa only [unturn_turn] using congrArg (fun q => unturnCol q turns) eq

theorem rotate_adjacency (a b : Fin c.n) (turns : Nat) :
    ringAdjacent (turnCol a turns) (turnCol b turns) = ringAdjacent a b := by
  have neighbor (p q : Fin c.n) :
      (((turnCol p turns).val + 1) % c.n == (turnCol q turns).val) = ((p.val + 1) % c.n == q.val) := by
    let next (p : Fin c.n) : Fin c.n := ⟨(p.val + 1) % c.n, Nat.mod_lt _ c.widthPositive⟩
    have commutes : next (turnCol p turns) = turnCol (next p) turns := by
      apply Fin.ext
      change (((p.val + turns % c.n) % c.n) + 1) % c.n = (((p.val + 1) % c.n) + turns % c.n) % c.n
      rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    change (next (turnCol p turns)).val = (turnCol q turns).val ↔ (next p).val = q.val
    rw [commutes]
    constructor
    · intro eq
      exact congrArg Fin.val (turnCol_injective turns (Fin.ext eq))
    · intro eq
      rw [show next p = q from Fin.ext eq]
  simp only [ringAdjacent, neighbor]

theorem turnCol_add (q : Fin c.n) (a b : Nat) :
    turnCol q (a + b) = turnCol (turnCol q a) b := by
  apply Fin.ext
  simp only [turnCol]
  rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod]
  rw [Nat.add_right_comm q.val (a % c.n) b, Nat.add_mod_mod, Nat.add_right_comm q.val b a, Nat.add_assoc]

theorem rotate_cancel (x : Grid c α) (turns : Nat) : rotate (rotate x turns) (c.n - turns % c.n) = x := by
  let t := turns % c.n
  have tBound : t < c.n := Nat.mod_lt _ c.widthPositive
  have inverse (q : Fin c.n) : unturnCol q (c.n - t) = turnCol q turns := by
    apply Fin.ext
    change (q.val + c.n - (c.n - t) % c.n) % c.n = (q.val + t) % c.n
    by_cases h : t = 0
    · simp [h, Nat.mod_eq_of_lt q.isLt]
    · have earlier : c.n - t < c.n := by omega
      rw [Nat.mod_eq_of_lt earlier, show q.val + c.n - (c.n - t) = q.val + t from by omega]
  funext z q
  change x z (unturnCol (unturnCol q (c.n - t)) turns) = x z q
  rw [inverse, unturn_turn]

theorem rotate_separates_columns {a b : Fin c.n} (distinct : a ≠ b) :
    ∃ turns, Side.front.keeps (turnCol a turns) = true ∧ Side.back.keeps (turnCol b turns) = true := by
  have wide : 2 ≤ c.n := by
    have ha := a.isLt
    have hb := b.isLt
    have diff : a.val ≠ b.val := fun h => distinct (Fin.ext h)
    omega
  let start := c.n - a.val
  let b' := turnCol b start
  have a0 : (turnCol a start).val = 0 := by
    change (a.val + (c.n - a.val) % c.n) % c.n = 0
    rw [Nat.add_mod_mod, show a.val + (c.n - a.val) = c.n from Nat.add_sub_of_le (Nat.le_of_lt a.isLt), Nat.mod_self]
  have bPos : 0 < b'.val := by
    by_cases zero : b'.val = 0
    · exact False.elim (distinct (turnCol_injective start (Fin.ext (a0.trans zero.symm))))
    · omega
  by_cases rear : c.n / 2 ≤ b'.val
  · exact ⟨start, by simp [Side.keeps, a0]; omega, by simpa only [Side.keeps, decide_eq_true_eq] using rear⟩
  · let extra := c.n / 2 - 1
    have extraBound : extra < c.n := by dsimp [extra]; omega
    have bBound : b'.val + extra < c.n := by dsimp [extra]; omega
    refine ⟨start + extra, ?_, ?_⟩
    · rw [turnCol_add]
      change decide (((turnCol a start).val + extra % c.n) % c.n < c.n / 2) = true
      rw [a0, Nat.mod_eq_of_lt extraBound]
      simp only [Nat.zero_add, Nat.mod_eq_of_lt extraBound, decide_eq_true_eq]
      dsimp [extra]; omega
    · rw [turnCol_add]
      change decide (c.n / 2 ≤ (b'.val + extra % c.n) % c.n) = true
      rw [Nat.mod_eq_of_lt extraBound, Nat.mod_eq_of_lt bBound]
      apply decide_eq_true
      dsimp [extra]; omega

private def rotationColumns (c : Config) (turns : Nat) : ColumnRelabel c.n where
  forward := fun q => turnCol q turns
  backward := fun q => unturnCol q turns
  left := fun q => unturn_turn q turns
  right := fun q => turn_unturn q turns
  adjacent := fun a b => rotate_adjacency a b turns

/-- Corresponding raw sites settle to corresponding output columns. -/
theorem collapse_rotate (a b : Raw c.n Role) (height turns : Nat)
    (roles : ∀ p, b {p with q := turnCol p.q turns} = a p) :
    rotate (collapse c .empty id a height []) turns = collapse c .empty id b height [] := by
  let shift := rotationColumns c turns
  funext z q
  have placed := collapse_relabel shift a b height (fun p => by cases p; exact roles _) z (unturnCol q turns)
  change collapse c .empty id b height [] z (turnCol (unturnCol q turns) turns) =
    collapse c .empty id a height [] z (unturnCol q turns) at placed
  rw [turn_unturn] at placed
  exact placed.symm

theorem rotate_pin (x : Skeleton c) (turns : Nat) :
    rotate (pin spatial x) turns = pin spatial (rotate x turns) := by
  let shift := rotationColumns c turns
  let a := Grid.raw Role.empty x
  let b := Grid.raw Role.empty (rotate x turns)
  have roles (p : Site c.n) : b (shift.site p) = a p := by
    rcases p with ⟨z, q⟩
    by_cases within : z < c.H
    · simp only [a, b, ColumnRelabel.site, Grid.raw, within, dite_true]
      change x ⟨z, within⟩ (unturnCol (turnCol q turns) turns) = x ⟨z, within⟩ q
      rw [unturn_turn]
    · simp [a, b, ColumnRelabel.site, Grid.raw, within]
  have broken (p : Site c.n) :
      (pinBroken c b).any (·.contains (shift.site p)) = (pinBroken c a).any (·.contains p) :=
    fusion_touches_relabel shift a b c.H (c.H - 1) roles p
  change rotate (collapse c .empty id (pinInput spatial x) c.H []) turns =
    collapse c .empty id (pinInput spatial (rotate x turns)) c.H []
  apply collapse_rotate
  intro p
  rcases p with ⟨z, q⟩
  cases z with
  | zero =>
    change (if b (shift.site ⟨0, q⟩) != .empty then Role.P else .empty) =
      (if a ⟨0, q⟩ != .empty then Role.P else .empty)
    rw [roles]
  | succ z =>
    change (if z < c.H - 1 && !(pinBroken c b).any (·.contains (shift.site ⟨z, q⟩)) then
        b (shift.site ⟨z, q⟩) else Role.empty) =
      (if z < c.H - 1 && !(pinBroken c a).any (·.contains ⟨z, q⟩) then a ⟨z, q⟩ else Role.empty)
    rw [broken, roles]

end TMAM
