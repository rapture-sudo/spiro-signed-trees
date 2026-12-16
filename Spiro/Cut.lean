import Std

/-!
# Arithmetic of the edge cut (Section 3)

Here `x+1, y` count even and odd vertices on the first rooted side, and
`z+1, w` on the second. The central edge has positive sign. The arguments
`p,q` are positive odd-vertex counts. The estimates here concern the
integer expression `cutCost`. Relating that expression to costs of
signings is a separate combinatorial step.
-/
namespace Spiro

/-- The conjectured maximum, using floor division. -/
def target (n : Int) : Int := (7*n*n-20*n+24)/12

/-- The bound L for a single side with p positive odd vertices. -/
def cutSide (x y p : Int) : Int :=
  x*(x-1) + (x+1)*y + 2*x*p + p*(p-1) + (y-p)*(y-p-1)

/-- The cross term C for the edge cut. -/
def cutCross (x y z w p q : Int) : Int :=
  (x+1)*(z+1) + 2*(x+1)*q + 2*(z+1)*p + y*w + 2*p*q

def cutCost (x y z w p q : Int) : Int :=
  cutSide x y p + cutSide z w q + cutCross x y z w p q

/-- Three times the error in approximating y - (n-1)/3 by p. -/
def cutError (n y p : Int) : Int := 3*(p-y) + n-1

/-- The nonnegative contribution of the two rounding errors at scale 36. -/
def cutPenalty (a b : Int) : Int := 4*(a*a + b*b + (a+b)*(a+b))

/-- Equation (3), multiplied by 36 to clear all denominators. -/
theorem cut_identity (x y z w p q n : Int) (hn : n = x+y+z+w+2) :
    36*cutCost x y z w p q =
      3*(7*n*n-20*n+24) - 24 - 72*(x+z) - 72*(x*z)
      - 9*((y+z-w-x)*(y+z-w-x)) + cutPenalty (cutError n y p) (cutError n w q) := by
  subst n
  unfold cutCost cutSide cutCross cutPenalty cutError
  grind

private theorem square_nonneg (a : Int) : 0 ≤ a*a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem cutPenalty_nonneg (a b : Int) : 0 ≤ cutPenalty a b := by
  have := square_nonneg a
  have := square_nonneg b
  have := square_nonneg (a+b)
  unfold cutPenalty
  omega

private theorem square_small (a : Int) (hl : -1 ≤ a) (hr : a ≤ 1) : a*a ≤ 1 := by
  have h : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  rcases h with rfl | rfl | rfl <;> decide

private theorem small_of_square (a : Int) (h : a*a < 4) : -1 ≤ a ∧ a ≤ 1 := by
  have he : (a-2)*(a+2) = a*a - 4 := by grind
  by_cases hu : 2 ≤ a
  · have := Int.mul_nonneg (a := a-2) (b := a+2) (by omega) (by omega)
    omega
  by_cases hl : a ≤ -2
  · have := Int.mul_nonneg_of_nonpos_of_nonpos (a := a-2) (b := a+2) (by omega) (by omega)
    omega
  omega

/-- No restriction on p,q is needed for the lower bound. -/
theorem balanced_lower (y w p q : Int) (hl : y - w ≤ 1) (hr : w - y ≤ 1) :
    target (y+w+2) ≤ cutCost 0 y 0 w p q := by
  have hid := cut_identity 0 y 0 w p q (y+w+2) (by omega)
  simp only [Int.add_zero, Int.sub_zero, Int.mul_zero] at hid
  have hp := cutPenalty_nonneg (cutError (y+w+2) y p) (cutError (y+w+2) w q)
  have hd := square_small (y-w) (by omega) hl
  unfold target
  omega

/-- Nearest-integer rounding is feasible even under 3*y ≥ n-2. -/
theorem cut_round (y n : Int) (hn : 5 ≤ n) (hy : n-2 ≤ 3*y) :
    0 ≤ y-n/3 ∧ y-n/3 ≤ y ∧ -1 ≤ cutError n y (y-n/3) ∧ cutError n y (y-n/3) ≤ 1 := by
  unfold cutError
  omega

theorem cutPenalty_round (y w n : Int) :
    cutPenalty (cutError n y (y-n/3)) (cutError n w (w-n/3)) ≤ 24 := by
  have h (t : Int) : cutError n t (t-n/3) = n-1-3*(n/3) := by
    unfold cutError
    omega
  rw [h y, h w]
  have ha : n-1-3*(n/3) = -1 ∨ n-1-3*(n/3) = 0 ∨ n-1-3*(n/3) = 1 := by omega
  rcases ha with h₁ | h₁ | h₁ <;> rw [h₁] <;> decide

/-- The rounded cut bound, with strictness unless both sides are
stars and their leaf counts differ by at most one. -/
theorem cut_upper (x y z w n : Int) (hn : n = x+y+z+w+2) (hn5 : 5 ≤ n)
    (hx : 0 ≤ x) (hz : 0 ≤ z) (hy : n-2 ≤ 3*y) (hw : n-2 ≤ 3*w) :
    ∃ p q : Int, 0 ≤ p ∧ p ≤ y ∧ 0 ≤ q ∧ q ≤ w ∧ cutCost x y z w p q ≤ target n ∧
      (cutCost x y z w p q = target n → x = 0 ∧ z = 0 ∧ y-w ≤ 1 ∧ w-y ≤ 1) := by
  obtain ⟨hp₁, hp₂, _⟩ := cut_round y n hn5 hy
  obtain ⟨hq₁, hq₂, _⟩ := cut_round w n hn5 hw
  refine ⟨y-n/3, w-n/3, hp₁, hp₂, hq₁, hq₂, ?_⟩
  have hid := cut_identity x y z w (y-n/3) (w-n/3) n hn
  have hp := cutPenalty_round y w n
  have hxz := Int.mul_nonneg hx hz
  have hd := square_nonneg (y+z-w-x)
  unfold target
  constructor
  · omega
  · intro he
    have hsmall : (y+z-w-x)*(y+z-w-x) < 4 := by omega
    have := small_of_square _ hsmall
    omega

/-- Sharp minimum over all feasible pairs of positive leaf counts.
This also covers the case y+w+2 = 5. -/
theorem balanced_attains (y w : Int) (hn : 5 ≤ y+w+2) (hl : y-w ≤ 1) (hr : w-y ≤ 1) :
    ∃ p q : Int, 0 ≤ p ∧ p ≤ y ∧ 0 ≤ q ∧ q ≤ w ∧
      cutCost 0 y 0 w p q = target (y+w+2) := by
  obtain ⟨p, q, hp₁, hp₂, hq₁, hq₂, hup, _⟩ :=
    cut_upper 0 y 0 w (y+w+2) (by omega) hn (by omega) (by omega) (by omega) (by omega)
  exact ⟨p, q, hp₁, hp₂, hq₁, hq₂, Int.le_antisymm hup (balanced_lower y w p q hl hr)⟩

end Spiro
