import Spiro.Shape

/-!
# Finding a root with small branches or an edge with two large sides

Follow a large branch from the current root. If the side left behind
is large as well, stop at that edge. Otherwise any further large branch
lies inside the one just entered, so its size strictly decreases.
-/
namespace Spiro

def Small (n : Nat) (u : Tree) : Prop :=
  3*u.even ≤ n-1 ∧ 3*u.odd ≤ n-1

private def Stop (t : Tree) : Prop :=
  (∃ u : Tree, Shape t u ∧ ∀ v ∈ u.children, Small t.size v) ∨
  ∃ a b : Tree, Shape t (a.join b) ∧ ¬ Small t.size a ∧ ¬ Small t.size b

private theorem walk (t c p : Tree) (hs : Shape t (c.join p))
    (hc : ¬ Small t.size c) : Stop t := by
  by_cases hp : Small t.size p
  · by_cases h : ∃ d ∈ c.children, ¬ Small t.size d
    · obtain ⟨d, hd, hlarge⟩ := h
      obtain ⟨v, hv⟩ := c.detach d hd
      have hstep : Reorder (c.join p) ((v.join p).join d) :=
        (hv.congr p).trans (.swap v d p)
      have hnext : Shape t (d.join (v.join p)) :=
        (hs.trans (.reorder hstep)).trans (.reroot _ _)
      exact walk t d (v.join p) hnext hlarge
    · refine .inl ⟨c.join p, hs, ?_⟩
      intro v hv
      rw [Tree.children, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · exact Classical.byContradiction (fun hlarge => h ⟨v, hv, hlarge⟩)
      · exact hp
  · exact .inr ⟨c, p, hs, hc, hp⟩
termination_by c.size
decreasing_by
  rw [hv.size_eq, Tree.size]
  have := v.size_pos
  omega

/-- Section 5. No balance hypothesis is needed for this structural alternative. -/
theorem descent (t : Tree) :
    (∃ u : Tree, Shape t u ∧ ∀ v ∈ u.children, Small t.size v) ∨
    ∃ a b : Tree, Shape t (a.join b) ∧ ¬ Small t.size a ∧ ¬ Small t.size b := by
  by_cases h : ∃ c ∈ t.children, ¬ Small t.size c
  · obtain ⟨c, hc, hlarge⟩ := h
    obtain ⟨p, hp⟩ := t.detach c hc
    exact walk t c p ((Shape.reorder hp).trans (.reroot p c)) hlarge
  · exact .inl ⟨t, .refl _, fun v hv =>
      Classical.byContradiction (fun hlarge => h ⟨v, hv, hlarge⟩)⟩

end Spiro
