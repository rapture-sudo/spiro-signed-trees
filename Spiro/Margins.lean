import Std

/-!
# Integer margins in Sections 4–6

The input to this file is an integer cost W and one of five numerical
bounds. Producing such a bound from a tree and a signing is a separate
combinatorial obligation. All divisions here are integer floor divisions.
The proofs use polynomial identities and products of nonnegative factors,
so there is no appeal to real convexity or to numerical approximations.
-/
namespace Spiro.Margins

def Bound (n W : Int) : Prop :=
  W ≤ (7*n*n - 20*n + 24) / 12 ∧ (8 ≤ n → W < (7*n*n - 20*n + 24) / 12)

private theorem square (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- Section 4, the star with its incident signs split as evenly as possible. -/
theorem star {n W : Int} (hn : 5 ≤ n)
    (hw : W ≤ ((n-1)*(n-1)+1)/2) : Bound n W := by
  unfold Bound
  by_cases h8 : 8 ≤ n
  · have hh : 0 ≤ (n-8)*n := Int.mul_nonneg (by omega) (by omega)
    have hid : 7*n*n - 20*n + 24 - 6*((n-1)*(n-1)+1) = (n-8)*n+12 := by
      grind only
    omega
  · have h : n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases h with rfl | rfl | rfl <;> omega

/-- Section 4, root in the larger class A. Q is the sum of the squares
of the A-counts in the branches. -/
theorem rootA {n W a b Q : Int} (hn : 5 ≤ n)
    (hab : a+b = n) (hb : 2 ≤ b) (hr : 3*b ≤ n+1)
    (hQ : Q ≤ (a/2)*(a/2)+(a-1-a/2)*(a-1-a/2))
    (hw : W ≤ a*b + Q - (a-1) + b*(b-1)) : Bound n W := by
  let j := a-1-a/2
  have hcap : 2*Q ≤ a*(a-1)-2*j := by
    let k := a/2
    have ht : a = 2*k ∨ a = 2*k+1 := by unfold k; omega
    have hk : 2*(k*k+(a-1-k)*(a-1-k)) = a*(a-1)-2*(a-1-k) := by
      rcases ht with ht | ht <;> rw [ht] <;> grind only
    change Q ≤ k*k+(a-1-k)*(a-1-k) at hQ
    change 2*Q ≤ a*(a-1)-2*(a-1-k)
    omega
  have hs := square (n-8)
  have hp : 0 ≤ (n+1-3*b)*(3*b+n+4) := Int.mul_nonneg (by omega) (by omega)
  have hid : 3*(7*n*n - 20*n + 24) - 18*(2*(a*b) + a*(a-1) - 2*j - 2*(a-1) +
      2*(b*(b-1))) = (n-8)*(n-8)+36*(j-1)+2*((n+1-3*b)*(3*b+n+4)) := by
    grind only
  have hj : 1 ≤ j ∧ (8 ≤ n → 2 ≤ j) := by unfold j; omega
  unfold Bound
  omega

/-- The alternating estimate with the A-branches split into groups
of total sizes s and a-s. -/
def groupCost (a b s : Int) : Int :=
  a*b + (b-1)*(b-2) + s*s + (a-s)*(a-s) - a

/-- Section 4, root in B. For strictness the input supplies either the
two-unit saving in a nontrivial branch, or a split into nearly equal groups. -/
theorem rootB {n W a b s : Int} (hn : 5 ≤ n)
    (hab : a+b = n) (hb : 2 ≤ b) (hr : 3*b ≤ n+1)
    (hl : a ≤ 3*s) (hu : 3*s ≤ 2*a)
    (hw : W ≤ groupCost a b s)
    (h8 : 8 ≤ n → W+2 ≤ groupCost a b s ∨ s = a/2) : Bound n W := by
  have hs := square (n-2*b-4)
  have hp : 0 ≤ (b-2)*(n+1-3*b) := Int.mul_nonneg (by omega) (by omega)
  have hsplit : 0 ≤ (3*s-a)*(2*a-3*s) := Int.mul_nonneg (by omega) (by omega)
  have hid : 3*(7*n*n - 20*n + 24) - 36*groupCost a b s =
      (n-2*b-4)*(n-2*b-4) + 8*((b-2)*(n+1-3*b)) + 8*((3*s-a)*(2*a-3*s)) := by
    unfold groupCost
    grind only
  unfold Bound
  constructor
  · omega
  intro hn8
  rcases h8 hn8 with hsave | hhalf
  · omega
  by_cases h6 : 6 ≤ a
  · have hm : -1 ≤ 2*s-a ∧ 2*s-a ≤ 0 := by omega
    have hsmall : (2*s-a)*(2*s-a) ≤ 1 := by
      have ht : 2*s-a = -1 ∨ 2*s-a = 0 := by omega
      rcases ht with ht | ht <;> rw [ht] <;> decide
    have hlarge : 6*6 ≤ a*a := Int.mul_self_le_mul_self (by decide) h6
    have hsaving : 4*((3*s-a)*(2*a-3*s)) = a*a-9*((2*s-a)*(2*s-a)) := by
      grind only
    omega
  · have ha : a = 5 := by omega
    have hnb : n = 8 := by omega
    have hb3 : b = 3 := by omega
    have h2 : s = 2 := by omega
    rw [ha, hb3, h2] at hw
    rw [hnb]
    unfold groupCost at hw
    omega

private theorem pair_sq {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x*x + y*y ≤ (x+y)*(x+y) := by
  have hp := Int.mul_nonneg hx hy
  have hid : (x+y)*(x+y) = x*x + y*y + 2*(x*y) := by grind only
  omega

/-- Section 5, opposite arrows. X and Z are sums of squares of the
branch counts on the respective sides. In fact this gives a gap of two. -/
theorem opposite_gap {n W a b x y z w k X Z : Int} (hn : 5 ≤ n)
    (hab : a+b = n) (hsum : x+y+z+w = n-2) (hk : k = (n-1)/3)
    (hx : k ≤ x) (hy : 0 ≤ y) (hz : k ≤ z) (hw : 0 ≤ w)
    (hX : X ≤ k*k+(x-k)*(x-k)) (hZ : Z ≤ k*k+(z-k)*(z-k))
    (hcost : W ≤ a*b-(n-2)+X+Z+y*y+w*w) :
    12*W + 24 ≤ 7*n*n - 20*n + 24 := by
  have hs := square (a-b)
  have hbi : n*n = 4*(a*b)+(a-b)*(a-b) := by grind only
  have hp := pair_sq (x := x-k) (y := z-k) (by omega) (by omega)
  have hq := pair_sq hy hw
  have ht := pair_sq (x := x-k+(z-k)) (y := y+w) (by omega) (by omega)
  have ht' : x-k+(z-k)+(y+w) = n-2-2*k := by omega
  rw [ht'] at ht
  have upper : 4*W ≤ n*n - 4*(n-2) + 8*(k*k) + 4*((n-2-2*k)*(n-2-2*k)) := by
    omega
  have gap : 3*(n*n - 4*(n-2) + 8*(k*k) + 4*((n-2-2*k)*(n-2-2*k))) + 24 ≤
      7*n*n - 20*n + 24 := by
    let l := n-1-3*k
    have hid : 7*n*n - 20*n + 24 -
        3*(n*n - 4*(n-2) + 8*(k*k) + 4*((n-2-2*k)*(n-2-2*k))) =
        8*(3*k-l*l+3*l-2) := by
      unfold l
      grind only
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 := by unfold l; omega
    rcases hcases with h | h | h <;> rw [h] at hid <;> omega
  omega

/-- Section 6. The two alternatives for imbalance give separate
polynomial certificates. E denotes the sum of squares of the even
branch counts, and d denotes the absolute imbalance of the odd counts. -/
theorem center_gap {n W u v E d : Int} (hn : 5 ≤ n)
    (hsum : u+v = n-1) (hl : n-1 ≤ 3*u) (hu : 3*u ≤ 2*(n-1))
    (hd : 0 ≤ d) (hd' : 3*d ≤ 3*u-n+1 ∨ 3*d ≤ v)
    (heq : 3*u = n-1 → E ≤ (u-1)*(u-1)+1)
    (hgt : n-1 < 3*u → 9*E ≤ (n-1)*(n-1)+(3*u-n+1)*(3*u-n+1))
    (hcost : 2*W ≤ 2*((u+1)*v + E - u - v) + v*v + d*d) :
    12*W + 12 ≤ 7*n*n - 20*n + 24 := by
  have hdsq : (3*d)*(3*d) = 9*(d*d) := by grind only
  by_cases he : 3*u = n-1
  · have hE := heq he
    have hD : (3*d)*(3*d) ≤ v*v := Int.mul_self_le_mul_self (by omega) (by omega)
    have hs := square u
    have hid : 3*(7*n*n - 20*n + 24) -
        2*(18*((u+1)*v + (u-1)*(u-1) + 1 - u - v) + 9*(v*v) + v*v) =
        u*u+54*u-39 := by
      have hn' : n = 3*u+1 := by omega
      have hv : v = 2*u := by omega
      rw [hn', hv]
      grind only
    omega
  have hn' : n ≤ 3*u := by omega
  have hE := hgt (by omega)
  rcases hd' with hd1 | hd2
  · have hD := Int.mul_self_le_mul_self (by omega) hd1
    have hs := square (n-2)
    have hp : 0 ≤ (2*n-3*u)*(3*u-n) := Int.mul_nonneg (by omega) (by omega)
    have hid : 3*(7*n*n - 20*n + 24) -
        2*(18*((u+1)*v-u-v) + 2*((n-1)*(n-1)+(3*u-n+1)*(3*u-n+1)) +
           9*(v*v) + (3*u-n+1)*(3*u-n+1)) =
        (n-2)*(n-2) + 40 + 4*((2*n-3*u)*(3*u-n)) := by
      grind only
    omega
  · have hD := Int.mul_self_le_mul_self (by omega) hd2
    have hs := square (n-6)
    have hp : 0 ≤ (3*u-n)*(16*n-15*u+6) := Int.mul_nonneg (by omega) (by omega)
    have hid : 9*(3*(7*n*n - 20*n + 24) -
        2*(18*((u+1)*v-u-v) + 2*((n-1)*(n-1)+(3*u-n+1)*(3*u-n+1)) +
           9*(v*v) + v*v)) =
        (n-6)*(n-6) + 360 + 4*((3*u-n)*(16*n-15*u+6)) := by
      grind only
    omega

/-- Numerical hypotheses for the cases where Section 3 is not used.
A constructor records which alternating bound and counting estimates
are available. No constructor assumes the target inequality. -/
inductive NonCut (n W : Int) : Prop where
  | star (cost : W ≤ ((n-1)*(n-1)+1)/2)
  | rootA (a b Q : Int)
      (sizes : a+b = n) (small : 2 ≤ b) (large : 3*b ≤ n+1)
      (cap : Q ≤ (a/2)*(a/2)+(a-1-a/2)*(a-1-a/2))
      (cost : W ≤ a*b + Q - (a-1) + b*(b-1))
  | rootB (a b s : Int)
      (sizes : a+b = n) (small : 2 ≤ b) (large : 3*b ≤ n+1)
      (lo : a ≤ 3*s) (hi : 3*s ≤ 2*a)
      (cost : W ≤ groupCost a b s)
      (extra : 8 ≤ n → W+2 ≤ groupCost a b s ∨ s = a/2)
  | opposite (a b x y z w k X Z : Int)
      (sizes : a+b = n) (sides : x+y+z+w = n-2) (cap : k = (n-1)/3)
      (left : k ≤ x) (oddLeft : 0 ≤ y) (right : k ≤ z) (oddRight : 0 ≤ w)
      (capX : X ≤ k*k+(x-k)*(x-k)) (capZ : Z ≤ k*k+(z-k)*(z-k))
      (cost : W ≤ a*b-(n-2)+X+Z+y*y+w*w)
  | center (u v E d : Int)
      (sizes : u+v = n-1) (lo : n-1 ≤ 3*u) (hi : 3*u ≤ 2*(n-1))
      (abs : 0 ≤ d) (split : 3*d ≤ 3*u-n+1 ∨ 3*d ≤ v)
      (eq : 3*u = n-1 → E ≤ (u-1)*(u-1)+1)
      (gt : n-1 < 3*u → 9*E ≤ (n-1)*(n-1)+(3*u-n+1)*(3*u-n+1))
      (cost : 2*W ≤ 2*((u+1)*v + E - u - v) + v*v + d*d)

/-- All five scalar estimates imply the desired bound, with strictness
for n ≥ 8. This implication does not assert that a tree supplies a case. -/
theorem noncut_bound {n W : Int} (hn : 5 ≤ n) (h : NonCut n W) :
    W ≤ (7*n*n - 20*n + 24) / 12 ∧ (8 ≤ n → W < (7*n*n - 20*n + 24) / 12) := by
  cases h with
  | star hw => exact star hn hw
  | rootA _ _ _ hab hb hr hQ hw => exact rootA hn hab hb hr hQ hw
  | rootB _ _ _ hab hb hr hl hu hw h8 => exact rootB hn hab hb hr hl hu hw h8
  | opposite _ _ _ _ _ _ _ _ _ hab hsum hk hx hy hz hw hX hZ hcost =>
    have := opposite_gap hn hab hsum hk hx hy hz hw hX hZ hcost
    omega
  | center _ _ _ _ hsum hl hu hd hd' heq hgt hcost =>
    have := center_gap hn hsum hl hu hd hd' heq hgt hcost
    omega

end Spiro.Margins
