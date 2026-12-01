import TMAM.Machines

namespace TMAM

private theorem readRole (x : Shape c) :
    (fun p => (Grid.raw Cell.empty x p).role) = (fun p => Grid.raw Role.empty (erase x) p) := by
  funext p
  exact erase_raw x p

@[simp] private theorem role_ite (condition : Prop) [Decidable condition] (a b : Cell) :
    (if condition then a else b).role = if condition then a.role else b.role := by
  split <;> rfl

private theorem role_empty : Cell.empty.role = .empty := rfl
private theorem role_pin : Cell.pin.role = .P := rfl
private theorem role_crystal (color : Color) : (Cell.crystal color).role = .C := rfl

@[simp] theorem erase_rotate (x : Shape c) (turns : Nat) :
    erase (rotate x turns) = rotate (erase x) turns := rfl

@[simp] theorem erase_cut (x : Shape c) (side : Side) :
    erase (cut labeled x side) = cut spatial (erase x) side := by
  simp only [cut, labeled, spatial, collapse_erase, role_ite, erase_raw, role_empty, id_eq]

@[simp] private theorem erase_merge (x y : Shape c) :
    erase (mergeHalves x y) = mergeHalves (erase x) (erase y) := by
  funext z q
  simp only [mergeHalves, erase, role_ite]

@[simp] theorem erase_swap (x y : Shape c) (outlet : Side) :
    erase (swap labeled x y outlet) = swap spatial (erase x) (erase y) outlet := by
  cases outlet <;> simp only [swap, erase_merge, erase_cut]

@[simp] theorem erase_stack (x y : Shape c) :
    erase (stack labeled x y) = stack spatial (erase x) (erase y) := by
  simp only [stack, stackInput, labeled, spatial, collapse_erase, role_ite, erase_raw]
  rfl

@[simp] theorem erase_pin (x : Shape c) : erase (pin labeled x) = pin spatial (erase x) := by
  simp only [pin, pinInput, labeled, spatial, collapse_erase, readRole, id_eq]
  congr 1
  funext p
  cases p with
  | mk z q =>
    cases z <;> simp only [role_ite, erase_raw, role_empty, role_pin] <;>
      (split <;> rename_i h <;> simp only [h, Bool.false_eq_true, ite_false, ite_true])

@[simp] theorem erase_crystallize (x : Shape c) (color : Color) :
    erase (crystallize labeled color x) = crystallize spatial color (erase x) := by
  funext z q
  simp only [crystallize, labeled, spatial, readRole, erase, id_eq, role_ite, role_crystal]
  split <;> rename_i h <;> simp only [h, Bool.false_eq_true, ite_false, ite_true]

@[simp] theorem erase_paint (x : Shape c) (color : Color) :
    erase (paint labeled color x) = erase x := by
  funext z q
  simp only [paint, labeled, erase]
  cases x z q <;> rfl

theorem erase_unary (op : Unary) (x : Shape c) :
    erase (op.apply labeled x) = op.apply spatial (erase x) := by
  cases op <;> simp only [Unary.apply, erase_rotate, erase_cut, erase_pin, erase_crystallize, erase_paint]
  rfl

theorem erase_binary (op : Binary) (x y : Shape c) :
    erase (op.apply labeled x y) = op.apply spatial (erase x) (erase y) := by
  cases op <;> simp only [Binary.apply, erase_swap, erase_stack]

theorem make_erase (x : Shape c) (made : Make x) : SpatialMake (erase x) := by
  induction made with
  | base source => exact .base source
  | unary op _ nonempty previous =>
    have nonempty' : NonemptyGrid spatial (erase (op.apply labeled _)) := nonempty
    rw [erase_unary] at nonempty' ⊢
    exact .unary op previous nonempty'
  | binary op _ _ nonempty first second =>
    have nonempty' : NonemptyGrid spatial (erase (op.apply labeled _ _)) := nonempty
    rw [erase_binary] at nonempty' ⊢
    exact .binary op first second nonempty'

end TMAM
