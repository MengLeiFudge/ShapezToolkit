import Std

namespace TMAM

structure Config where
  n : Nat
  H : Nat
  widthPositive : 0 < n
  heightPositive : 0 < H

inductive Ordinary where
  | circle | rectangle | star | windmill
  deriving DecidableEq, Repr

inductive Color where
  | uncolored | red | green | blue | cyan | magenta | yellow | white
  deriving DecidableEq, Repr

inductive Cell where
  | empty | ordinary (kind : Ordinary) (color : Color) | crystal (color : Color) | pin
  deriving DecidableEq, Repr

inductive Role where
  | empty | N | C | P
  deriving DecidableEq, Repr

def Cell.role : Cell → Role
  | .empty => .empty
  | .ordinary .. => .N
  | .crystal _ => .C
  | .pin => .P

structure Site (n : Nat) where
  z : Nat
  q : Fin n
  deriving DecidableEq, Repr

abbrev Raw (n : Nat) (α : Type) := Site n → α
abbrev Grid (c : Config) (α : Type) := Fin c.H → Fin c.n → α
abbrev Shape (c : Config) := Grid c Cell
abbrev Skeleton (c : Config) := Grid c Role

def erase (x : Shape c) : Skeleton c := fun z q => (x z q).role

def Grid.raw (empty : α) (x : Grid c α) : Raw c.n α := fun p =>
  if h : p.z < c.H then x ⟨p.z, h⟩ p.q else empty

theorem erase_raw (x : Shape c) (p : Site c.n) :
    (Grid.raw .empty x p).role = Grid.raw .empty (erase x) p := by
  unfold Grid.raw
  split <;> rfl

def sites (n height : Nat) : List (Site n) :=
  (List.range height).flatMap fun z => (List.finRange n).map (Site.mk z)

def ringAdjacent (a b : Fin n) : Bool :=
  (a.val + 1) % n == b.val || (b.val + 1) % n == a.val

def connected (x : Raw n Role) (a b : Site n) : Bool :=
  let ra := x a
  let rb := x b
  (ra == .C && rb == .C && a.q == b.q && (a.z + 1 == b.z || b.z + 1 == a.z)) ||
    (ra != .empty && rb != .empty && ra != .P && rb != .P &&
      a.z == b.z && ringAdjacent a.q b.q)

def fused (x : Raw n Role) (a b : Site n) : Bool :=
  x a == .C && x b == .C && connected x a b

theorem fused_connected (x : Raw n Role) (a b : Site n)
    (h : fused x a b = true) : connected x a b = true := by
  simpa [fused, Bool.and_eq_true] using (Bool.and_eq_true_iff.mp h).2

theorem connected_symmetric (raw : Raw n Role) (a b : Site n) :
    connected raw a b = connected raw b a := by
  simp [connected, ringAdjacent, Bool.and_comm, Bool.and_left_comm, Bool.or_comm, Bool.beq_comm]

theorem fused_symmetric (raw : Raw n Role) (a b : Site n) :
    fused raw a b = fused raw b a := by
  simp [fused, connected_symmetric raw a b, Bool.and_comm]

end TMAM
