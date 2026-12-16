import Spiro.Main
import Spiro.Minimum

/-!
# Spiro, Conjecture 6.4, upper inequality
Use Spiro's own definition of a double star by a vertex cover of at most two
vertices. The covering vertices can coincide for the one-vertex tree.
A witness attaining the sharp value is explicit for every order ≥ 5.
The smaller trees are themselves double stars.
-/
namespace Spiro
open Paths

def IsDoubleStar (t : Tree) : Prop :=
  ∃ x y : Vertex t, ∀ u v, Adj t u v → u = x ∨ v = x ∨ u = y ∨ v = y

private def Centered (t : Tree) : Prop :=
  ∀ u v, Adj t u v → u = root t ∨ v = root t

private theorem star_centered (n : Nat) : Centered (star n) := by
  induction n with
  | zero => exact fun _ _ h => False.elim h
  | succ n ih =>
    rw [star]
    intro u v h
    cases u <;> cases v
    · rcases ih _ _ h with h|h
      · exact .inl (congrArg Sum.inl h)
      · exact .inr (congrArg Sum.inl h)
    · exact .inl (congrArg Sum.inl h.1)
    · exact .inr (congrArg Sum.inl h.2)
    · exact False.elim h

private theorem cover_centers (a b : Tree) (ha : Centered a) (hb : Centered b) :
    IsDoubleStar (a.join b) := by
  refine ⟨.inl (root a), .inr (root b), ?_⟩
  intro u v h
  cases u <;> cases v
  · rcases ha _ _ h with h|h
    · exact .inl (congrArg Sum.inl h)
    · exact .inr (.inl (congrArg Sum.inl h))
  · exact .inl (congrArg Sum.inl h.1)
  · exact .inr (.inl (congrArg Sum.inl h.2))
  · exact .inr (.inr ((hb _ _ h).imp (congrArg Sum.inr) (congrArg Sum.inr)))

theorem doubleStar_cover (y w : Nat) : IsDoubleStar (doubleStar y w) :=
  cover_centers _ _ (star_centered y) (star_centered w)

private theorem singleton (a : Tree) (h : a.size ≤ 1) : a = .tip := by
  cases a with
  | tip => rfl
  | join a b => have := a.size_pos; have := b.size_pos; rw [Tree.size] at h; omega

private theorem two_centered (a : Tree) (h : a.size ≤ 2) : Centered a := by
  cases a with
  | tip => exact star_centered 0
  | join a b =>
    have := a.size_pos
    have := b.size_pos
    rw [Tree.size] at h
    rw [singleton a (by omega), singleton b (by omega)]
    exact star_centered 1

private theorem three_cover (t : Tree) (h : t.size ≤ 3) :
    ∃ y : Vertex t, ∀ u v, Adj t u v →
      u = root t ∨ v = root t ∨ u = y ∨ v = y := by
  cases t with
  | tip => exact ⟨(),fun _ _ h => False.elim h⟩
  | join a b =>
    have := a.size_pos
    have := b.size_pos
    rw [Tree.size] at h
    exact ⟨.inr (root b), by
      intro u v hu
      cases u <;> cases v
      · rcases two_centered a (by omega) _ _ hu with hu|hu
        · exact .inl (congrArg Sum.inl hu)
        · exact .inr (.inl (congrArg Sum.inl hu))
      · exact .inl (congrArg Sum.inl hu.1)
      · exact .inr (.inl (congrArg Sum.inl hu.2))
      · exact .inr (.inr ((two_centered b (by omega) _ _ hu).imp
          (congrArg Sum.inr) (congrArg Sum.inr)))⟩

theorem small_cover (t : Tree) (h : t.size ≤ 4) : IsDoubleStar t := by
  cases t with
  | tip => exact ⟨(),(),fun _ _ he => False.elim he⟩
  | join a b =>
    have := a.size_pos
    have := b.size_pos
    rw [Tree.size] at h
    by_cases ha : a.size ≤ 1
    · obtain ⟨y,hy⟩ := three_cover b (by omega)
      rw [singleton a ha]
      refine ⟨.inr (root b), .inr y, ?_⟩
      intro u v he
      cases u <;> cases v
      · exact False.elim he
      · exact .inr (.inl (congrArg Sum.inr he.2))
      · exact .inl (congrArg Sum.inr he.1)
      · simpa only [Vertex, Sum.inr.injEq] using hy _ _ he
    by_cases hb : b.size ≤ 1
    · obtain ⟨y,hy⟩ := three_cover a (by omega)
      rw [singleton b hb]
      refine ⟨.inl (root a),.inl y,?_⟩
      intro u v he
      cases u <;> cases v
      · simpa only [Vertex, Sum.inl.injEq] using hy _ _ he
      · exact .inl (congrArg Sum.inl he.1)
      · exact .inr (.inl (congrArg Sum.inl he.2))
      · exact False.elim he
    exact cover_centers a b (two_centered a (by omega)) (two_centered b (by omega))

/-- The sharp bound together with the uniqueness assertion. -/
theorem sharp_upper (t : Tree) (hn : 5 ≤ t.size) :
    Wstar t ≤ target t.size ∧
    (8 ≤ t.size → Wstar t = target t.size →
      ∃ y w : Nat, y+w+2 = t.size ∧ y ≤ w+1 ∧ w ≤ y+1 ∧ Isomorphic t (doubleStar y w)) := by
  obtain ⟨f,hf⟩ := upper t hn
  refine ⟨Int.le_trans ((Wstar_minimum t).1 f) hf,fun h8 h => unique_extremizer t h8 ?_⟩
  rw [← h]
  exact Wstar_minimum t

theorem sharp_maximum (n : Nat) (hn : 5 ≤ n) :
    ∃ d : Tree, d.size = n ∧ IsDoubleStar d ∧ Wstar d = target n ∧
      ∀ t : Tree, t.size = n → Wstar t ≤ Wstar d := by
  let y := (n-2)/2
  let w := n-2-y
  have heq : y+w+2 = n := by unfold w y; omega
  have h := balanced_star_minimum y w (by omega) (by unfold y w; omega) (by unfold w y; omega)
  have hd := h.eq
  rw [show (y:Int)+↑w+2 = ↑n by omega] at hd
  refine ⟨doubleStar y w, by rw [size_doubleStar, heq], doubleStar_cover y w, hd, ?_⟩
  intro t ht
  rw [hd, ← ht]
  exact (sharp_upper t (by omega)).1

/-- Upper half of Spiro's Conjecture 6.4, for all nonempty finite trees. -/
theorem spiro_upper (t : Tree) :
    ∃ d : Tree, d.size = t.size ∧ IsDoubleStar d ∧ Wstar t ≤ Wstar d := by
  by_cases hn : 5 ≤ t.size
  · obtain ⟨d,hs,hc,_,hu⟩ := sharp_maximum _ hn
    exact ⟨d,hs,hc,hu t rfl⟩
  · exact ⟨t,rfl,small_cover t (by omega),Int.le_refl _⟩

end Spiro
