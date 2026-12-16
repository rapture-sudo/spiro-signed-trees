import Spiro.Rooted
import Spiro.Opposite
import Spiro.Unequal
import Spiro.Isomorphism

/-!
# Universal upper bound and its equality case
Every tree of order at least five admits a signing of cost at most the
specified floor. For orders at least eight, any attaining tree can be
transformed to a balanced double star using only root and ordering moves.
-/
namespace Spiro

/-- The alternatives cover every tree. We may inspect the two color
class sizes after moving the root, so their original order is immaterial. -/
theorem cases_complete (t : Tree) (hn : 5 ≤ t.size) :
    Cases.Good t ∨ HasCut t := by
  have lift (u : Tree) (h : Shape t u) (hc : Cases.Good u ∨ HasCut u) :
      Cases.Good t ∨ HasCut t := by
    rcases hc with hg | ⟨a,b,hs,ha,hb⟩
    · exact .inl (h.good hg)
    · rw [← h.size_eq] at ha hb
      exact .inr ⟨a,b,h.trans hs,ha,hb⟩
  have reduce (u : Tree) (h : Shape t u)
      (hbal : 3*u.even ≤ 2*(u.size-1) → 3*u.odd ≤ 2*(u.size-1) → Cases.Good u ∨ HasCut u) :
      Cases.Good t ∨ HasCut t := by
    apply lift u h
    by_cases hc : 2*(u.size-1) < 3*u.even ∨ 2*(u.size-1) < 3*u.odd
    · exact .inl (unequal u (by rw [← h.size_eq]; exact hn) hc)
    · exact hbal (by omega) (by omega)
  rcases descent t with ⟨u,hu,hc⟩ | ⟨a,b,hs,ha,hb⟩
  · rw [hu.size_eq] at hc hn
    exact reduce u hu (fun he ho => center u hn he ho hc)
  · rw [hs.size_eq] at ha hb hn
    exact reduce _ hs (fun he ho => opposite_or_cut a b hn he ho ha hb)

/-- The upper bound has a witness, and equality for this witness in
order at least eight forces the asserted unrooted structure. -/
theorem upper_witness (t : Tree) (hn : 5 ≤ t.size) :
    ∃ f : Signing t, cost t f ≤ target t.size ∧
      (8 ≤ t.size → cost t f = target t.size →
        ∃ y w : Nat, y ≤ w+1 ∧ w ≤ y+1 ∧ Shape t (doubleStar y w)) := by
  rcases cases_complete t hn with ⟨f,hf⟩ | ⟨a,b,hs,ha,hb⟩
  · refine ⟨f,hf.1,fun h8 he => ?_⟩
    have hl : cost t f < target t.size := hf.2 (by omega)
    omega
  · rw [hs.size_eq] at hn ha hb
    obtain ⟨f,hf,he⟩ := cut_signing a b hn ha hb
    obtain ⟨g,hg⟩ := hs.transport f
    refine ⟨g, by rw [hg, hs.size_eq]; exact hf, fun _ heq => ?_⟩
    rw [hg, hs.size_eq] at heq
    obtain ⟨ha',hb',hl,hr⟩ := he heq
    refine ⟨a.odd, b.odd, hl, hr, ?_⟩
    unfold doubleStar
    rw [← star_of_even_one a ha', ← star_of_even_one b hb']
    exact hs

theorem upper (t : Tree) (hn : 5 ≤ t.size) :
    ∃ f : Signing t, cost t f ≤ target t.size := by
  obtain ⟨f,hf,_⟩ := upper_witness t hn
  exact ⟨f,hf⟩

/-- Any minimax extremizer in order ≥ 8 is a balanced double star,
up to a vertex bijection preserving adjacency in both directions. -/
theorem unique_extremizer (t : Tree) (hn : 8 ≤ t.size)
    (hm : Minimum t (target t.size)) :
    ∃ y w : Nat, y+w+2 = t.size ∧ y ≤ w+1 ∧ w ≤ y+1 ∧ Isomorphic t (doubleStar y w) := by
  obtain ⟨f,hf,he⟩ := upper_witness t (by omega)
  obtain ⟨y,w,hl,hr,hs⟩ := he hn (Int.le_antisymm hf (hm.1 f))
  exact ⟨y,w,by rw [hs.size_eq, size_doubleStar],hl,hr,hs.isomorphic⟩

/-- The maximum statement, directly in the quantifiers of the problem. -/
theorem minimax (n : Nat) (hn : 5 ≤ n) :
    (∀ t : Tree, t.size = n → ∃ f : Signing t, cost t f ≤ target n) ∧
    (∃ t : Tree, t.size = n ∧ Minimum t (target n)) := by
  refine ⟨?_, every_order_lower n hn⟩
  intro t ht
  subst n
  exact upper t hn

end Spiro
