import Spiro.Even
import Spiro.Heavy
import Spiro.Shape

/-!
# The rooted signing lemma
Simultaneous induction on the number of vertices. For an odd top it is
enough to ask for a child containing at least half of the odd vertices.
A child with this property can be moved to the final position.
-/
namespace Spiro

theorem Reorder.oddGood {t u : Tree} (h : Reorder t u) (hu : OddGood u) : OddGood t := by
  intro p k hp ht
  rw [h.parity.1] at ht
  obtain ⟨s,f,hv,hz,hc⟩ := hu p k hp ht
  obtain ⟨g,hl,he⟩ := h.transport f
  have hs : (shifted t s g).Perm (shifted u s f) := hl.map (sign s + ·)
  refine ⟨s, g, fun x hx => hv x (hs.mem_iff.mp hx), ?_, ?_⟩
  · rw [hs.count_eq 0, hz, h.parity.2]
  · rw [he, hs.count_eq 1, h.parity.1, h.parity.2]
    exact hc

private theorem branch_source (t : Tree) (x : Int) (hx : x ∈ t.evenBranches) :
    ∃ u ∈ t.children, (u.odd : Int) = x := by
  induction t with
  | tip => simp [Tree.evenBranches] at hx
  | join a b ha _ =>
    rw [Tree.evenBranches, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨b, by simp [Tree.children], rfl⟩
    obtain ⟨u,hu,he⟩ := ha hx
    exact ⟨u, by simp [Tree.children,hu], he⟩

private theorem odd_step (t : Tree) (ih : ∀ u : Tree, u.size < t.size → EvenGood u) :
    OddGood t := by
  by_cases hh : ∃ u ∈ t.children, t.even ≤ 2*u.odd
  · obtain ⟨u,hu,hh⟩ := hh
    obtain ⟨v,hv⟩ := t.detach u hu
    have he := hv.parity.1
    rw [Tree.even] at he
    apply hv.oddGood
    apply odd_heavy v u (by omega)
    apply ih
    rw [hv.size_eq, Tree.size]
    have := v.size_pos
    omega
  · apply odd_light
    intro x hx
    obtain ⟨u,hu,rfl⟩ := branch_source t x hx
    have hl : ¬ t.even ≤ 2*u.odd := fun he => hh ⟨u,hu,he⟩
    omega

private theorem rooted_aux (m : Nat) (t : Tree) (h : t.size ≤ m) : EvenGood t ∧ OddGood t := by
  induction m generalizing t with
  | zero => have := t.size_pos; omega
  | succ m ih =>
    constructor
    · cases t with
      | tip =>
        intro p k hp ht
        rw [Tree.odd] at ht
        have h0 : p = 0 := by omega
        subst p
        exact ⟨(), by simp [ValidPaths, paths, cost, Tree.even, Tree.odd, budget]⟩
      | join a b =>
        rw [Tree.size] at h
        have ha := a.size_pos
        have hb := b.size_pos
        exact even_step a b (ih a (by omega)).1 (ih b (by omega)).2
    · exact odd_step t (fun u hu => (ih u (by omega)).1)

/-- Both support inequalities hold unconditionally for every code. -/
theorem rooted (t : Tree) : EvenGood t ∧ OddGood t := rooted_aux t.size t (Nat.le_refl _)

theorem side_bound (t : Tree) (p : Int) (hp : 0 ≤ p) (ht : p ≤ t.odd) :
    SideBound t (t.even-1 : Int) t.odd p := by
  intro k
  obtain ⟨f,hv,hz,hc⟩ := (rooted t).1 p k hp ht
  refine ⟨f,hv,by omega,Int.le_trans hc ?_⟩
  have hm := Int.mul_le_mul_of_nonneg_left (show min p ((t.odd : Int)-p) ≤ p by omega)
    (show 0 ≤ 2*((t.even : Int)-1) by have := t.even_pos; omega)
  unfold budget cutSide
  grind only

/-- An actual signing at every qualifying cut, with the equality constraints. -/
theorem cut_signing (a b : Tree) (hn : 5 ≤ (a.join b).size)
    (ha : (a.join b).size-1 ≤ 3*a.odd) (hb : (a.join b).size-1 ≤ 3*b.odd) :
    ∃ f : Signing (a.join b), cost (a.join b) f ≤ target (a.join b).size ∧
      (cost (a.join b) f = target (a.join b).size →
        a.even = 1 ∧ b.even = 1 ∧ a.odd ≤ b.odd+1 ∧ b.odd ≤ a.odd+1) := by
  obtain ⟨f,hf,hc⟩ := signing_upper (t := a) (u := b)
    (x := (a.even : Int)-1) (z := (b.even : Int)-1) (y := a.odd) (w := b.odd)
    (n := (a.join b).size) (by have := a.parity_sum; omega)
    (by have := b.parity_sum; omega) rfl (by omega)
    (by have := a.even_pos; omega) (by have := b.even_pos; omega)
    (by omega) (by omega) (side_bound a) (side_bound b)
  exact ⟨f,hf,fun he => by have := hc he; omega⟩

end Spiro
