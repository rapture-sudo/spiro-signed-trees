import Spiro.Conjecture
import Spiro.Invariance
import Spiro.Converse
import Spiro.Trail

/-!
# Canonical extremizer and application to arbitrary vertex labels

For an arbitrary finite simple graph supplied by a list of distinct
vertices and its adjacency relation, the minimum is defined by transport
along a labeling. The result is independent of that labeling.
-/
namespace Spiro
open Paths

def balanced (n : Nat) : Tree := doubleStar ((n-2)/2) ((n-1)/2)

theorem balanced_value (n : Nat) (hn : 5 ≤ n) :
    (balanced n).size = n ∧ IsDoubleStar (balanced n) ∧ Wstar (balanced n) = target n := by
  unfold balanced
  refine ⟨by rw [size_doubleStar]; omega, doubleStar_cover _ _, ?_⟩
  have h := balanced_star_minimum ((n-2)/2) ((n-1)/2) (by omega) (by omega) (by omega)
  rw [h.eq, show (↑((n-2)/2 : Nat) : Int) + ↑((n-1)/2 : Nat) + 2 = n by omega]

/-- A single canonical unrooted extremizer, in both directions. -/
theorem equality_iff (t : Tree) (hn : 8 ≤ t.size) :
    Wstar t = target t.size ↔ Isomorphic t (balanced t.size) := by
  constructor
  · intro hm
    obtain ⟨f,hf,he⟩ := upper_witness t (by omega)
    have h := (Wstar_minimum t).1 f
    obtain ⟨y,w,hl,hr,hs⟩ := he hn (by omega)
    have eq := hs.size_eq.trans (size_doubleStar y w)
    unfold balanced
    by_cases hw : y ≤ w
    · rw [show (t.size-2)/2 = y by omega, show (t.size-1)/2 = w by omega]
      exact hs.isomorphic
    · rw [show (t.size-2)/2 = w by omega, show (t.size-1)/2 = y by omega]
      exact (hs.trans (Shape.reroot (star y) (star w))).isomorphic
  · intro hi
    exact hi.Wstar_eq.trans (balanced_value _ (by omega)).2.2

namespace Graph
variable {α : Type}

def Code (V : List α) (E : α → α → Prop) (t : Tree) : Prop :=
  t.size = V.length ∧ ∃ f : Vertex t → α,
    (∀ u v, f u = f v → u = v) ∧ (∀ y, y ∈ V ↔ ∃ v, f v = y) ∧
    ∀ u v, Adj t u v ↔ E (f u) (f v)

theorem Code.iso {V : List α} {E : α → α → Prop} {a b : Tree}
    (ha : Code V E a) (hb : Code V E b) : Isomorphic a b := by
  obtain ⟨_,f,hf,hfv,he⟩ := ha
  obtain ⟨_,g,hg,hgv,hd⟩ := hb
  have hab (u : Vertex a) : ∃ v, g v = f u :=
    (hgv _).mp ((hfv _).mpr ⟨u,rfl⟩)
  have hba (v : Vertex b) : ∃ u, f u = g v :=
    (hfv _).mp ((hgv _).mpr ⟨v,rfl⟩)
  let A := fun u => Classical.choose (hab u)
  let B := fun v => Classical.choose (hba v)
  have hA (u) : g (A u) = f u := Classical.choose_spec (hab u)
  have hB (v) : f (B v) = g v := Classical.choose_spec (hba v)
  exact ⟨A, B, fun u => hf _ _ ((hB _).trans (hA _)),
    fun v => hg _ _ ((hA _).trans (hB _)), fun u v => by rw [he, hd, hA, hA]⟩

/-- Transport the minimum over all edge signs to a labeled graph. -/
def HasIndex (V : List α) (E : α → α → Prop) (m : Int) : Prop :=
  ∃ t : Tree, Code V E t ∧ Wstar t = m

theorem HasIndex.unique {V : List α} {E : α → α → Prop} {m k : Int}
    (hm : HasIndex V E m) (hk : HasIndex V E k) : m = k := by
  obtain ⟨a,ha,rfl⟩ := hm
  obtain ⟨b,hb,rfl⟩ := hk
  exact (ha.iso hb).Wstar_eq

theorem exists_code (V : List α) (E : α → α → Prop) (hne : V ≠ []) (hnd : V.Nodup)
    (hs : ∀ u v, E u v → E v u) (hi : ∀ u, ¬ E u u)
    (hc : Connected V E) (ha : Acyclic V E) : ∃ t, Code V E t := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨t,f,ht,hf,_,hv,he⟩ := represent V E x hx hnd hs hi hc ha
  exact ⟨t,ht,f,hf,hv,he⟩

/-- The upper conjecture for every finite, nonempty, connected simple
graph in which each edge is a bridge. -/
theorem spiro_upper (V : List α) (E : α → α → Prop) (hne : V ≠ []) (hnd : V.Nodup)
    (hs : ∀ u v, E u v → E v u) (hi : ∀ u, ¬ E u u)
    (hc : Connected V E) (ha : Acyclic V E) :
    ∃ m : Int, HasIndex V E m ∧
      ∃ d : Tree, d.size = V.length ∧ IsDoubleStar d ∧ m ≤ Wstar d := by
  obtain ⟨t,ht⟩ := exists_code V E hne hnd hs hi hc ha
  obtain ⟨d,hd,hc,hl⟩ := Spiro.spiro_upper t
  exact ⟨Wstar t,⟨t,ht,rfl⟩,d,hd.trans ht.1,hc,hl⟩

/-- Sharp bound for arbitrary labels. Equality for n ≥ 8 is equivalent
to admitting the canonical balanced double star as an adjacency code. -/
theorem sharp (V : List α) (E : α → α → Prop) (hn : 5 ≤ V.length) (hnd : V.Nodup)
    (hs : ∀ u v, E u v → E v u) (hi : ∀ u, ¬ E u u)
    (hc : Connected V E) (ha : Acyclic V E) :
    ∃ m : Int, HasIndex V E m ∧ m ≤ target V.length ∧
      (8 ≤ V.length → (m = target V.length ↔ Code V E (balanced V.length))) := by
  have hne : V ≠ [] := by intro h; rw [h] at hn; simp at hn
  obtain ⟨t,ht⟩ := exists_code V E hne hnd hs hi hc ha
  have he := ht.1
  refine ⟨Wstar t,⟨t,ht,rfl⟩,by rw [← he]; exact (sharp_upper t (by omega)).1,?_⟩
  intro h8
  rw [← he, equality_iff t (by omega)]
  constructor
  · rintro ⟨f,g,hgf,hfg,hadj⟩
    obtain ⟨_,l,hl,hv,heq⟩ := ht
    refine ⟨(balanced_value t.size (by omega)).1.trans he, fun u => l (g u),?_,?_,?_⟩
    · intro u v h
      have h' := congrArg f (hl _ _ h)
      rwa [hfg,hfg] at h'
    · intro y
      rw [hv]
      exact ⟨fun ⟨u,hu⟩ => ⟨f u,(congrArg l (hgf u)).trans hu⟩,fun ⟨u,hu⟩ => ⟨g u,hu⟩⟩
    · intro u v
      rw [← heq,hadj,hfg,hfg]
  · exact ht.iso

end Graph
end Spiro
