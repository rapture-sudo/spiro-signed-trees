import Spiro.Support

/-!
# Even root in the signing lemma

Separate the final child and combine the two estimates by conditional
expectation. Each estimate can absorb a linear term in its positive
count. Hence it is sufficient to choose one signing at a time.
-/
namespace Spiro

private theorem row_shift (u s : Int) (r : List Int) :
    row (u+s) r = row u (r.map (s + ·)) := by
  induction r with
  | nil => rfl
  | cons a r ih => simp only [row, List.map_cons, ih, Int.add_assoc]

private theorem across_shift (s : Int) (l r : List Int) :
    across s l r = across 0 l (r.map (s + ·)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [across, row_shift a s, ih, Int.add_zero]

private theorem rows_even (r : List Int) (hr : ValidPaths r) :
    row (-1) r = (r.count 0 : Int) + 2*((r.length : Int) - (r.count 0 : Int) - (r.count 1 : Int)) ∧
    row 0 r = (r.length : Int) - (r.count 0 : Int) ∧
    row 1 r = (r.count 0 : Int) + 2*(r.count 1 : Int) := by
  induction r with
  | nil => decide
  | cons a r ih =>
    have ha := hr a (by simp)
    obtain ⟨h₀, h₁, h₂⟩ := ih (fun b hb => hr b (by simp [hb]))
    rcases ha with rfl | rfl | rfl <;>
      simp [row, h₀, h₁, h₂, absI] <;> omega

private theorem across_even_rows (l r : List Int) (hl : ValidPaths l) :
    across 0 l r =
      (l.count 0 : Int)*row 0 r + (l.count 1 : Int)*row 1 r +
      ((l.length : Int) - (l.count 0 : Int) - (l.count 1 : Int))*row (-1) r := by
  induction l with
  | nil => simp [across]
  | cons a l ih =>
    have ha := hl a (by simp)
    have h := ih (fun b hb => hl b (by simp [hb]))
    rcases ha with rfl | rfl | rfl <;> simp [across, h] <;> grind

private def evenCross (x y z w p q : Int) :=
  (x+1)*w + y*z + 2*p*q + 2*(y-p)*(w-q)

private theorem even_cross (s : Int) (l r : List Int)
    (hl : ValidPaths l) (hr : ValidPaths (r.map (s + ·)))
    (x y z w : Int)
    (hx : (l.count 0 : Int) = x+1) (hy : (l.length : Int) = x+y+1)
    (hz : ((r.map (s + ·)).count 0 : Int) = z) (hw : (r.length : Int) = z+w) :
    across s l r = evenCross x y z w (l.count 1) ((r.map (s + ·)).count 1) := by
  obtain ⟨h₀, h₁, h₂⟩ := rows_even _ hr
  rw [across_shift, across_even_rows _ _ hl, h₀, h₁, h₂,
    hx, hy, hz, List.length_map, hw]
  unfold evenCross
  grind only

private theorem budget_even (x y z w p q : Int) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hp : 0 ≤ p) (hpy : p ≤ y) (hq : 0 ≤ q) (hqw : q ≤ w) :
    budget x y p + y + budget z w q + evenCross x y z w p q ≤
      budget (x+z) (y+w) (p+q) + (y+w) := by
  let m := min (p+q) (y+w-(p+q))
  have h₁ := Int.mul_nonneg hx (show 0 ≤ m - min p (y-p) by unfold m; omega)
  have h₂ := Int.mul_nonneg hz (show 0 ≤ m - min q (w-q) by unfold m; omega)
  have h₃ := Int.mul_nonneg hx hz
  have he : budget (x+z) (y+w) (p+q) + (y+w) -
      (budget x y p + y + budget z w q + evenCross x y z w p q) =
      2*(x*(m - min p (y-p)) + z*(m - min q (w-q)) + x*z) := by
    unfold budget evenCross m
    grind only
  omega

private theorem combine_even (x y z w p q a b c d k : Int)
    (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hp : 0 ≤ p) (hpy : p ≤ y) (hq : 0 ≤ q) (hqw : q ≤ w)
    (hc : c + (k+4*q-2*w)*a ≤ budget x y p + y + (k+4*q-2*w)*p)
    (hd : d + (k+4*a-2*y)*b ≤ budget z w q + (k+4*a-2*y)*q) :
    c+d + evenCross x y z w a b + k*(a+b) ≤
      budget (x+z) (y+w) (p+q) + (y+w) + k*(p+q) := by
  have h := budget_even x y z w p q hx hz hp hpy hq hqw
  have he : c+d + evenCross x y z w a b + k*(a+b) -
      (budget x y p + y + budget z w q + evenCross x y z w p q + k*(p+q)) =
      (c + (k+4*q-2*w)*a - (budget x y p + y + (k+4*q-2*w)*p)) +
      (d + (k+4*a-2*y)*b - (budget z w q + (k+4*a-2*y)*q)) := by
    unfold evenCross
    grind only
  omega

/-- Combining an even top with a child whose top is odd. -/
theorem even_step (a b : Tree) (ha : EvenGood a) (hb : OddGood b) :
    EvenGood (.join a b) := by
  intro t k ht ht'
  rw [Tree.odd, Int.natCast_add] at ht'
  let p := min t (a.odd : Int)
  let q := t-p
  have hp : 0 ≤ p := by unfold p; omega
  have hpy : p ≤ a.odd := by unfold p; omega
  have hq : 0 ≤ q := by unfold q p; omega
  have hqw : q ≤ b.even := by unfold q p; omega
  have hx : 0 ≤ (a.even : Int) - 1 := by have := a.even_pos; omega
  obtain ⟨f, hf, he, hc⟩ := ha p (k+4*q-2*b.even) hp hpy
  obtain ⟨s, g, hg, hz, hd⟩ := hb q (k+4*((paths a f).count 1 : Int)-2*a.odd) hq hqw
  refine ⟨(f,s,g), ?_, ?_, ?_⟩
  · intro x hx
    rw [paths] at hx
    rcases List.mem_append.mp hx with hu | hv
    · exact hf x hu
    · exact hg x hv
  · rw [paths, List.count_append, he, Tree.even]
    exact congrArg (a.even + ·) hz
  · have heq := even_cross (sign s) (paths a f) (paths b g) hf hg
      ((a.even : Int)-1) a.odd b.odd b.even (by omega)
      (by rw [paths_length]; have := a.parity_sum; omega)
      (by unfold shifted at hz; omega)
      (by rw [paths_length]; have := b.parity_sum; omega)
    have hswap : (a.even : Int) + b.odd - 1 = (a.even : Int) - 1 + b.odd := by omega
    have htt : t = p+q := by unfold q; omega
    rw [cost, heq, paths, List.count_append, Tree.even, Tree.odd, Int.natCast_add,
      Int.natCast_add, Int.natCast_add, hswap, htt]
    exact combine_even _ _ _ _ p q _ _ _ _ k hx (by omega) hp hpy hq hqw hc hd

end Spiro
