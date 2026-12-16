import Std
/-!
A finite rooted tree is grown by joining the roots of two disjoint trees and
retaining the first root. The construction history orders the branches.
A signing has exactly one Boolean per edge (true denotes +1).
-/
namespace Spiro

inductive Tree where
  | tip
  | join (left right : Tree)
deriving Repr, DecidableEq

def Tree.size : Tree → Nat
  | .tip => 1
  | .join a b => a.size + b.size

theorem Tree.size_pos (t : Tree) : 0 < t.size := by
  induction t <;> simp_all [size] <;> omega

def Signing : Tree → Type
  | .tip => Unit
  | .join a b => Signing a × Bool × Signing b

def sign : Bool → Int
  | true => 1
  | false => -1

def absI (v : Int) : Int := v.natAbs

/-- List of signed sums on paths from the retained root, including itself. -/
def paths : (t : Tree) → Signing t → List Int
  | .tip, _ => [0]
  | .join a b, (l,s,r) => paths a l ++ (paths b r).map (sign s + ·)

theorem paths_length (t : Tree) (f : Signing t) : (paths t f).length = t.size := by
  induction t with
  | tip => rfl
  | join a b ha hb =>
    obtain ⟨l,s,r⟩ := f
    simp [paths, ha, hb, Tree.size]

def row (z : Int) : List Int → Int
  | [] => 0
  | b :: bs => absI (z + b) + row z bs

/-- Each pair from opposite sides has one path through the joining edge. -/
def across (s : Int) : List Int → List Int → Int
  | [], _ => 0
  | a :: as, bs => row (a+s) bs + across s as bs

/-- Sum over unordered distinct pairs. A cross pair uses the same edge sign
in either direction. The other pairs lie in exactly one of the two subtrees. -/
def cost : (t : Tree) → Signing t → Int
  | .tip, _ => 0
  | .join a b, (l,s,r) => cost a l + cost b r + across (sign s) (paths a l) (paths b r)

def Minimum (t : Tree) (m : Int) : Prop :=
  (∀ f : Signing t, m ≤ cost t f) ∧ ∃ f : Signing t, cost t f = m

def star : Nat → Tree
  | 0 => .tip
  | n+1 => .join (star n) .tip

@[simp] theorem size_star (n : Nat) : (star n).size = n + 1 := by
  induction n <;> simp_all [star, Tree.size]

def doubleStar (y w : Nat) := Tree.join (star y) (star w)

@[simp] theorem size_doubleStar (y w : Nat) :
    (doubleStar y w).size = y + w + 2 := by
  simp [doubleStar, Tree.size]
  omega

end Spiro
