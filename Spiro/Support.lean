import Spiro.Alternating
import Spiro.Side

/-!
# Deterministic alternative to the distribution lemma

We only need to control the cost plus an arbitrary linear price k times
the actual number of positive paths. This is enough for one side of a cut.
It allows the choices of the two signings to be made in sequence.
For an odd top, s is the incoming sign and is part of the witness.
-/
namespace Spiro

def budget (x y p : Int) : Int :=
  x*y+x*(x-1)+p*(p-1)+(y-p)*(y-p-1)+2*x*min p (y-p)

def shifted (t : Tree) (s : Bool) (f : Signing t) := (paths t f).map (sign s + ·)

def EvenGood (t : Tree) : Prop :=
  ∀ p k : Int, 0 ≤ p → p ≤ t.odd → ∃ f : Signing t,
    ValidPaths (paths t f) ∧ (paths t f).count 0 = t.even ∧
    cost t f + k*((paths t f).count 1 : Int) ≤ budget (t.even-1 : Int) t.odd p + t.odd + k*p

def OddGood (t : Tree) : Prop :=
  ∀ p k : Int, 0 ≤ p → p ≤ t.even → ∃ (s : Bool) (f : Signing t),
    ValidPaths (shifted t s f) ∧ (shifted t s f).count 0 = t.odd ∧
    cost t f + k*((shifted t s f).count 1 : Int) ≤ budget t.odd t.even p + k*p

end Spiro
