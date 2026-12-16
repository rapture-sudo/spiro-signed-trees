import Spiro.Support

/-!
# Odd top with no heavy branch

An odd top and its even-depth descendants receive the same nonzero
potential. The incoming sign is chosen to minimize the linear price.
-/
namespace Spiro

theorem alternate_shifted (t : Tree) (s : Bool) :
    ValidPaths (shifted t s (alternate t (!s))) ∧
    (shifted t s (alternate t (!s))).count 0 = t.odd ∧
    (shifted t s (alternate t (!s))).count (sign s) = t.even ∧
    (shifted t s (alternate t (!s))).count (sign (!s)) = 0 :=
  alternate_map t s

private theorem light_squares (xs : List Int) (e : Int)
    (hn : ∀ x ∈ xs, 0 ≤ x) (h : ∀ x ∈ xs, 2*x < e) :
    2*Packing.squares xs ≤ (e-1)*xs.sum := by
  induction xs with
  | nil => simp [Packing.squares]
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at hn h
    have hl := Int.mul_le_mul_of_nonneg_right (show 2*x ≤ e-1 by omega) hn.1
    have ht := ih hn.2 h.2
    rw [Packing.squares_cons, List.sum_cons]
    grind only

private theorem light_count (e p q : Int) (he : 1 ≤ e) (hp : 0 ≤ p) (hpe : p ≤ e)
    (hq : 2*q ≤ (e-1)*(e-1)) :
    q - (e-1) ≤ p*(p-1) + (e-p)*(e-p-1) := by
  by_cases he1 : e = 1
  · subst e
    have : p = 0 ∨ p = 1 := by omega
    rcases this with rfl | rfl <;> omega
  have hs : 0 ≤ (2*p-e)*(2*p-e) := by
    by_cases hh : 0 ≤ 2*p-e
    · exact Int.mul_nonneg hh hh
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have ht : 2 ≤ e := by omega
  grind only

theorem light_budget (t : Tree) (h : ∀ x ∈ t.evenBranches, 2*x < (t.even : Int))
    (p : Int) (hp : 0 ≤ p) (hpe : p ≤ t.even) (s : Bool) :
    cost t (alternate t s) ≤ budget t.odd t.even p := by
  have hq := light_squares t.evenBranches t.even t.evenBranches_nonneg h
  rw [t.evenBranches_sum] at hq
  have hc := light_count _ _ _ (by have := t.even_pos; omega) hp hpe hq
  have hm := Int.mul_nonneg (show 0 ≤ 2*(t.odd : Int) by omega)
    (show 0 ≤ min p ((t.even:Int)-p) by omega)
  have ha := alternate_branch_cost t s
  unfold budget
  grind only

theorem odd_light (t : Tree) (h : ∀ x ∈ t.evenBranches, 2*x < (t.even : Int)) :
    OddGood t := by
  intro p k hp hpe
  by_cases hk : k ≤ 0
  · obtain ⟨hv, hz, hc, _⟩ := alternate_shifted t true
    refine ⟨true, alternate t (!true), hv, hz, ?_⟩
    rw [show (1 : Int) = sign true from rfl, hc]
    exact Int.add_le_add (light_budget t h p hp hpe (!true))
      (Int.mul_le_mul_of_nonpos_left hk hpe)
  · obtain ⟨hv, hz, _, hc⟩ := alternate_shifted t false
    refine ⟨false, alternate t (!false), hv, hz, ?_⟩
    rw [show (1 : Int) = sign (!false) from rfl, hc]
    exact Int.add_le_add (light_budget t h p hp hpe (!false))
      (by simpa using Int.mul_nonneg (show 0 ≤ k by omega) hp)

end Spiro
