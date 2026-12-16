import Spiro.Descent
import Spiro.Cases
import Spiro.Center

/-!
# Two large sides of an edge

With both color classes bounded, large sides cannot both be large
in the same color. Either their odd counts yield a cut immediately,
or their even counts bound the off-edge branches in the absence of
another cut.
-/

namespace Spiro

/-- After detaching a child of a, the side of the new edge containing
b counts all even vertices of b as odd. -/
private theorem off_edge_bound (t a b : Tree) (hs : Shape t (a.join b))
    (hb : t.size-1 < 3*b.even) (h : ¬ HasCut t) :
    ∀ x ∈ a.evenBranches, 3*x ≤ (t.size : Int)-1 := by
  intro x hx
  obtain ⟨c, hc, rfl⟩ := a.child_of_evenBranch hx
  obtain ⟨v, hv⟩ := a.detach c hc
  have hmove : Reorder (a.join b) ((v.join b).join c) :=
    (hv.congr b).trans (.swap v c b)
  have hsmall : 3*c.odd < t.size-1 := by
    apply Nat.lt_of_not_ge
    intro hbig
    exact h ⟨v.join b, c, hs.trans (.reorder hmove), by rw [Tree.odd]; omega, hbig⟩
  omega

/-- The opposite-arrow case in Section 5, including both ways of
recovering a Section 3 cut. -/
theorem opposite_or_cut (a b : Tree) (hn : 5 ≤ (a.join b).size)
    (he : 3*(a.join b).even ≤ 2*((a.join b).size-1))
    (ho : 3*(a.join b).odd ≤ 2*((a.join b).size-1))
    (ha : ¬ Small (a.join b).size a) (hb : ¬ Small (a.join b).size b) :
    Cases.Good (a.join b) ∨ HasCut (a.join b) := by
  by_cases h : HasCut (a.join b)
  · exact .inr h
  have hodd : ¬ ((a.join b).size-1 ≤ 3*a.odd ∧ (a.join b).size-1 ≤ 3*b.odd) :=
    fun hm => h ⟨a, b, .refl _, hm.1, hm.2⟩
  have hlarge : (a.join b).size-1 < 3*a.even ∧ (a.join b).size-1 < 3*b.even := by
    unfold Small at ha hb
    rw [Tree.even] at he
    rw [Tree.odd] at ho
    omega
  have hA := off_edge_bound (a.join b) a b (.refl _) hlarge.2 h
  have hB := off_edge_bound (a.join b) b a (.reroot a b) hlarge.1 h
  simp only [Tree.size, Int.natCast_add] at hA hB
  exact .inl (Cases.opposite a b hn hlarge.1 hlarge.2 hA hB)

end Spiro
