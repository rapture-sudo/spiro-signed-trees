import Spiro.HeavyBudget
import Spiro.Light

/-!
# Odd top with a heavy branch
The arbitrary linear price on the inner signing incorporates both the
outer price and the cross pairs. The incoming sign cancels the connector
to the selected child on every shifted path into that child.
-/
namespace Spiro

private theorem cancel_shift (a b : Tree) (s : Bool) (f : Signing a) (g : Signing b) :
    shifted (a.join b) s (f,!s,g) = shifted a s f ++ paths b g := by
  unfold shifted
  rw [paths, List.map_append, List.map_map]
  have h : (sign s + ·) ∘ (sign (!s) + ·) = (id : Int → Int) := by
    funext x
    simp only [Function.comp_apply, id_eq]
    cases s <;> simp [sign] <;> omega
  rw [h, List.map_id]

private theorem negative_count (xs : List Int) (hv : ValidPaths xs) :
    (xs.count (-1) : Int) = xs.length - (xs.count 0 : Int) - (xs.count 1 : Int) := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have hx := hv x (by simp)
    have ha := ih (fun a ha => hv a (by simp [ha]))
    rcases hx with rfl | rfl | rfl <;> simp <;> omega

private def opposite (s : Bool) (h q : Int) := if s then h-q else q

private theorem cross_heavy (a b : Tree) (s : Bool) (g : Signing b)
    (hv : ValidPaths (paths b g)) (hz : (paths b g).count 0 = b.even) :
    let q := ((paths b g).count 1 : Int)
    let S := (a.even : Int)
    let x := (a.odd : Int)
    let h := (b.odd : Int)
    let G := (b.even : Int)
    across (sign (!s)) (paths a (alternate a (!s))) (paths b g) =
      S*G + 2*S*opposite s h q + 2*G*x + x*h + 2*x*opposite s h q := by
  obtain ⟨ha, h0, h1, _⟩ := alternate_paths a (!s)
  have ea := a.parity_sum
  have eb := b.parity_sum
  have hc : ((paths b g).count (sign (!s)) : Int) =
      opposite s b.odd ((paths b g).count 1) := by
    cases s
    · rfl
    · change ((paths b g).count (-1) : Int) =
        (b.odd : Int) - ((paths b g).count 1 : Int)
      rw [negative_count _ hv, paths_length, hz]
      omega
  dsimp only
  rw [across_cut (!s) _ _ ha hv (a.even-1 : Int) a.odd (b.even-1 : Int) b.odd
    (by omega) (by rw [paths_length]; omega) (by omega) (by rw [paths_length]; omega), h1, hc]
  unfold cutCross
  grind only

private def price (s : Bool) (S x k : Int) := if s then k-2*S-2*x else k+2*S+2*x

private theorem heavy_assemble (s : Bool) (S x G h k p q u A B : Int)
    (ha : A ≤ S*x + (S-1)*(S-2) + x*(x-1))
    (hb : B + price s S x k * u ≤ budget (G-1) h q + h + price s S x k * q)
    (hm : S*x + (S-1)*(S-2) + x*(x-1) + (budget (G-1) h q + h) +
      (S*G + 2*S*opposite s h q + 2*G*x + x*h + 2*x*opposite s h q) +
      k*((if s then S else 0)+q) ≤ budget (x+G) (S+h) p + k*p) :
    A + B + (S*G + 2*S*opposite s h u + 2*G*x + x*h + 2*x*opposite s h u) +
      k*((if s then S else 0)+u) ≤ budget (x+G) (S+h) p + k*p := by
  cases s <;> simp only [price, opposite, Bool.false_eq_true, if_true, if_false] at * <;> grind only

theorem odd_heavy (a b : Tree) (hh : a.even ≤ b.odd) (hb : EvenGood b) :
    OddGood (a.join b) := by
  intro p k hp ht
  simp only [Tree.even, Tree.odd, Int.natCast_add] at ht ⊢
  obtain ⟨s,q,hq,hq',hm⟩ := heavy_budget a.even b.odd a.odd b.even p k
    (by have := a.even_pos; omega) (by omega) (by omega) (by have := b.even_pos; omega) hp ht
  obtain ⟨g,hv,hz,hcost⟩ := hb q (price s a.even a.odd k) hq hq'
  obtain ⟨va,za,pa,na⟩ := alternate_shifted a s
  have hp1 : ((shifted a s (alternate a (!s))).count 1 : Int) =
      if s then (a.even : Int) else 0 := by
    cases s
    · exact congrArg Int.ofNat na
    · exact congrArg Int.ofNat pa
  refine ⟨s, (alternate a (!s),!s,g), ?_⟩
  rw [cancel_shift, List.count_append, List.count_append, Int.natCast_add, hp1, za, hz]
  refine ⟨?_, rfl, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with ha|ha
    · exact va _ ha
    · exact hv _ ha
  · rw [cost, cross_heavy a b s g hv hz]
    exact heavy_assemble s a.even a.odd b.even b.odd k p q _ _ _
      (alternate_cost a (!s)) hcost hm

end Spiro
