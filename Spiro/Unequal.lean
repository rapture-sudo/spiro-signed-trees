import Spiro.Cases
import Spiro.Centroid
import Spiro.Extremal
import Spiro.Shape

/-!
# Trees with a large parity class
If one class is a singleton, the tree is a star after at most one
change of root. Otherwise we apply the alternating estimate at a
centroid of the larger class and transport the signing back.
-/
namespace Spiro

theorem Shape.good {t u : Tree} (h : Shape t u) (hu : Cases.Good u) : Cases.Good t := by
  obtain ⟨f, hf⟩ := hu
  obtain ⟨g, hg⟩ := h.transport f
  exact ⟨g, by rw [h.size_eq, hg]; exact hf⟩

private theorem tip_of_odd_zero (t : Tree) (h : t.odd = 0) : t = .tip := by
  cases t with
  | tip => rfl
  | join a b => have := b.even_pos; rw [Tree.odd] at h; omega

theorem star_of_even_one (t : Tree) (h : t.even = 1) : t = star t.odd := by
  induction t with
  | tip => rfl
  | join a b ha _ =>
    rw [Tree.even] at h
    have := a.even_pos
    have hb := tip_of_odd_zero b (by omega)
    subst b
    change a.join .tip = (star a.odd).join .tip
    rw [← ha (by omega)]

private theorem star_good (t : Tree) (hn : 5 ≤ t.size) (h : t.even = 1) :
    Cases.Good t := by
  have ht := t.parity_sum
  obtain ⟨f,hf,hlt⟩ := single_star_upper t.odd (by omega)
  rw [star_of_even_one t h]
  refine ⟨f, ?_⟩
  rw [size_star, Int.natCast_add, Int.natCast_one]
  exact ⟨hf, fun h₈ => hlt (by omega)⟩

private theorem small_odd_good (t : Tree) (hn : 5 ≤ t.size) (h : t.odd ≤ 1) :
    Cases.Good t := by
  cases t with
  | tip => simp [Tree.size] at hn
  | join a b =>
    rw [Tree.odd] at h
    have := b.even_pos
    apply (Shape.reroot a b).good
    apply star_good
    · rw [← (Shape.reroot a b).size_eq]; exact hn
    · rw [Tree.even]; omega

/-- The upper estimate for trees with a parity class larger
than two thirds of the number of edges, strict for order at least eight. -/
theorem unequal (t : Tree) (hn : 5 ≤ t.size)
    (h : 2*(t.size-1) < 3*t.even ∨ 2*(t.size-1) < 3*t.odd) : Cases.Good t := by
  have hex : ∃ a b : Nat, 2*(t.size-1) < 3*a ∧
      ((t.even=a ∧ t.odd=b) ∨ (t.odd=a ∧ t.even=b)) := by
    rcases h with he | ho
    · exact ⟨_,_,he,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨_,_,ho,.inr ⟨rfl,rfl⟩⟩
  obtain ⟨a,b,ha,hab⟩ := hex
  obtain ⟨u,hs,hc⟩ := centroid t a b hab
  apply hs.good
  rw [hs.size_eq] at hn ha
  rcases hc with ⟨rfl,rfl,hc⟩ | ⟨rfl,rfl,hc⟩
  · by_cases hb : 2 ≤ u.odd
    · exact Cases.rootA u hn hb ha hc
    · exact small_odd_good u hn (by omega)
  · by_cases hb : 2 ≤ u.even
    · exact Cases.rootB u hn hb ha hc
    · exact star_good u hn (by have := u.even_pos; omega)

end Spiro
