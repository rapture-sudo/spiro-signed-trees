import Spiro.Packing
import Spiro.Margins

/-!
# From branch counts to the upper bound

Each theorem starts with the alternating-sign cost estimate for its
case. In the cases requiring a choice, `cost signs` is a supplied cost
function on lists of initial branch signs. The witnesses in the conclusions
have the right length. These estimates still have to be proved for trees.
-/
namespace Spiro.GroupBounds
open Packing

/-- A bound on one signing also bounds a minimum over signings. -/
theorem of_le {n m W : Int} (h : m ≤ W) (hw : Margins.Bound n W) :
    Margins.Bound n m := by
  unfold Margins.Bound at *
  omega

/-- Sum of twice the number of within-branch pairs. -/
def pairSum (xs : List Int) : Int := (xs.map fun x => x*(x-1)).sum

theorem pairSum_eq (xs : List Int) : pairSum xs = squares xs - xs.sum := by
  induction xs with
  | nil => simp [pairSum, squares]
  | cons x xs ih =>
    have he : pairSum (x :: xs) = x*(x-1)+pairSum xs := by simp [pairSum]
    rw [he, ih, squares_cons, List.sum_cons]
    grind only

/-- Section 4, root in A. Each weight counts the A vertices of one branch. -/
theorem rootA {n W a b : Int} (xs : List Int) (hn : 5 ≤ n)
    (hab : a+b = n) (hb : 2 ≤ b) (ha : 2*(n-1) < 3*a)
    (hs : xs.sum = a-1) (hc : ∀ x ∈ xs, 0 ≤ x ∧ 2*x ≤ a)
    (hw : W ≤ a*b + pairSum xs + b*(b-1)) : Margins.Bound n W := by
  have hq := squares_cap xs (a/2) (fun x hx => (hc x hx).1) (by
    intro x hx
    have := (hc x hx).2
    omega) (by omega)
  rw [hs] at hq
  rw [pairSum_eq, hs] at hw
  exact Margins.rootA hn hab hb (by omega) hq (by omega)

/-- The total weight of branches assigned the positive sign. -/
def positive (xs : List Int) (signs : List Bool) : Int :=
  (xs.sum + signedSum xs signs)/2

/-- Section 4, root in B. The estimate includes a saving for a branch
with at least two A vertices. A split of the actual branches is produced. -/
theorem rootB {n a b : Int} (xs : List Int) (cost : List Bool → Int) (hn : 5 ≤ n)
    (hab : a+b = n) (hb : 2 ≤ b) (ha : 2*(n-1) < 3*a)
    (hs : xs.sum = a) (hc : ∀ x ∈ xs, 0 ≤ x ∧ 2*x ≤ a)
    (hw : ∀ signs : List Bool, signs.length = xs.length →
      let upper := Margins.groupCost a b (positive xs signs)
      cost signs ≤ upper ∧ ((∃ x ∈ xs, 2 ≤ x) → cost signs + 2 ≤ upper)) :
    ∃ signs : List Bool, signs.length = xs.length ∧ Margins.Bound n (cost signs) := by
  obtain ⟨ys, hsub, hl, hu, he⟩ := select_rootB xs (fun x hx => (hc x hx).1)
    (by intro x hx; rw [hs]; exact (hc x hx).2) (by omega)
  obtain ⟨signs, hlen, hsum⟩ := signs_of_sublist hsub
  have hp : positive xs signs = ys.sum := by unfold positive; omega
  have hcost := hw signs hlen
  dsimp only at hcost
  rw [hp] at hcost
  refine ⟨signs, hlen, Margins.rootB hn hab hb (by omega) (s := ys.sum)
    (by omega) (by omega) hcost.1 ?_⟩
  intro _
  rcases he with he | he
  · exact .inr (by omega)
  · exact .inl (hcost.2 he)

/-- Section 5, two opposite arrows. The branch counts exclude the two
endpoints. Their sum is x on the first side and z on the second. -/
theorem opposite {n W a b y w : Int} (xs zs : List Int) (hn : 5 ≤ n)
    (hab : a+b = n) (ha : xs.sum+1+w = a) (hb : zs.sum+1+y = b)
    (hy : 0 ≤ y) (hw : 0 ≤ w)
    (hx : n-1 < 3*(xs.sum+1)) (hz : n-1 < 3*(zs.sum+1))
    (hxs : ∀ x ∈ xs, 0 ≤ x ∧ 3*x ≤ n-1) (hzs : ∀ z ∈ zs, 0 ≤ z ∧ 3*z ≤ n-1)
    (hcost : W ≤ a*b-(n-2)+squares xs+squares zs+y*y+w*w) :
    Margins.Bound n W := by
  have hX := squares_cap xs ((n-1)/3) (fun x he => (hxs x he).1) (by
    intro x he
    have := (hxs x he).2
    omega) (by omega)
  have hZ := squares_cap zs ((n-1)/3) (fun z he => (hzs z he).1) (by
    intro z he
    have := (hzs z he).2
    omega) (by omega)
  have := Margins.opposite_gap hn hab (x := xs.sum) (z := zs.sum) (by omega)
    (k := (n-1)/3) rfl (by omega) hy (by omega) hw hX hZ hcost
  unfold Margins.Bound
  omega

/-- In Section 5, branch i contributes a pair (eᵢ, oᵢ). A first edge
qualifies for Section 3 if both resulting odd counts reach (n-1)/3. -/
def FirstCut (branches : List (Int × Int)) (n : Int) : Prop :=
  ∃ p ∈ branches, n-1 ≤ 3*p.1 ∧ n-1 ≤ 3*((branches.map Prod.snd).sum - p.2)

/-- Sections 5–6. Each branch has at most (n-1)/3 vertices of each
class. The class sizes u+1 and v are at most twice this threshold.
The conclusion gives either the cut counts on a specific first edge,
or a list of branch signs with the desired cost bound. -/
theorem center_or_cut {n u v : Int} (branches : List (Int × Int))
    (cost : List Bool → Int) (hn : 5 ≤ n)
    (ht : u+v = n-1) (hu : 3*(u+1) ≤ 2*(n-1)) (hv : 3*v ≤ 2*(n-1))
    (he : (branches.map Prod.fst).sum = u) (ho : (branches.map Prod.snd).sum = v)
    (hc : ∀ p ∈ branches, (0 ≤ p.1 ∧ 3*p.1 ≤ n-1) ∧ (0 ≤ p.2 ∧ 3*p.2 ≤ n-1))
    (hw : ∀ signs : List Bool, signs.length = branches.length →
      let t := signedSum (branches.map Prod.snd) signs
      2*cost signs ≤ 2*((u+1)*v + pairSum (branches.map Prod.fst)) + v*v + t*t - 2*v) :
    FirstCut branches n ∨
      ∃ signs : List Bool, signs.length = branches.length ∧ Margins.Bound n (cost signs) := by
  have hE : ∀ x ∈ branches.map Prod.fst, 0 ≤ x ∧ 3*x ≤ n-1 := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact (hc p hp).1
  have hO : ∀ x ∈ branches.map Prod.snd, 0 ≤ x ∧ 3*x ≤ n-1 := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact (hc p hp).2
  by_cases hcut : FirstCut branches n
  · exact .inl hcut
  right
  have heq : 3*u = n-1 → squares (branches.map Prod.fst) ≤ (u-1)*(u-1)+1 := by
    intro heq
    have h := boundary_or_cut branches u (fun p hp => (hc p hp).1.1) (by
      intro p hp
      have := (hc p hp).2.2
      omega) he (by omega)
    rcases h with ⟨p, hp, h₁, h₂⟩ | h
    · exact False.elim (hcut ⟨p, hp, by omega, by omega⟩)
    · exact h
  have hgt := squares_cap_thirds (branches.map Prod.fst) (n-1)
    (fun x hx => (hE x hx).1) (fun x hx => (hE x hx).2) (by omega)
  rw [he, show 3*u-(n-1) = 3*u-n+1 by omega] at hgt
  obtain ⟨signs, hlen, hd, hsplit⟩ := discrepancy_abs (branches.map Prod.snd) u v n
    (fun x hx => (hO x hx).1) (fun x hx => (hO x hx).2) ho ht
  rw [List.length_map] at hlen
  refine ⟨signs, hlen, ?_⟩
  have hcost := hw signs hlen
  dsimp only at hcost
  rw [pairSum_eq, he] at hcost
  let t := signedSum (branches.map Prod.snd) signs
  have hsq : t*t = (t.natAbs : Int)*(t.natAbs : Int) := by
    rcases Int.natAbs_eq t with h | h <;> grind only
  unfold t at hsq
  have hgap := Margins.center_gap hn ht (by omega) (by omega) hd hsplit heq
    (fun _ => hgt) (W := cost signs) (by omega)
  unfold Margins.Bound
  omega

end Spiro.GroupBounds
