import Std

/-!
Branch weights in Sections 4–6 of the signed tree argument.
Weights are integers. Factors of three keep the thresholds exact, including
when the number of non-root vertices is not divisible by three.
-/

namespace Spiro.Packing

def squares (xs : List Int) : Int := (xs.map fun x => x * x).sum

theorem squares_cons (x : Int) (xs : List Int) :
    squares (x :: xs) = x * x + squares xs := by
  simp [squares]

theorem sum_nonneg (xs : List Int) (hn : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at hn
    rw [List.sum_cons]
    exact Int.add_nonneg hn.1 (ih hn.2)

theorem squares_le_sum_square (xs : List Int) (hn : ∀ x ∈ xs, 0 ≤ x) :
    squares xs ≤ xs.sum * xs.sum := by
  induction xs with
  | nil => simp [squares]
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at hn
    rw [squares_cons, List.sum_cons]
    have h := ih hn.2
    have hcross := Int.mul_nonneg hn.1 (sum_nonneg xs hn.2)
    grind

/-- If the tail already reaches the cap, its excess and the head have
nonnegative product. Otherwise the two shortfalls have nonnegative product. -/
theorem squares_cap (xs : List Int) (k : Int)
    (hn : ∀ x ∈ xs, 0 ≤ x) (hc : ∀ x ∈ xs, x ≤ k) (ht : k ≤ xs.sum) :
    squares xs ≤ k*k + (xs.sum-k)*(xs.sum-k) := by
  induction xs with
  | nil =>
    simp only [List.sum_nil] at ht
    have h := Int.mul_nonneg_of_nonpos_of_nonpos ht ht
    simp [squares]
    grind
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at hn hc
    rw [squares_cons, List.sum_cons]
    by_cases htail : k ≤ xs.sum
    · have h := ih hn.2 hc.2 htail
      have hcross := Int.mul_nonneg hn.1 (Int.sub_nonneg.mpr htail)
      grind
    · have h := squares_le_sum_square xs hn.2
      have hcross := Int.mul_nonneg (Int.sub_nonneg.mpr hc.1)
        (show 0 ≤ k - xs.sum by omega)
      grind

private theorem triple_weights (xs : List Int) :
    (xs.map fun x => 3*x).sum = 3*xs.sum ∧
    squares (xs.map fun x => 3*x) = 9*squares xs := by
  induction xs with
  | nil => simp [squares]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, squares_cons]
    grind

/-- Fractional cap k₃ / 3, with the inequality multiplied by nine. -/
theorem squares_cap_thirds (xs : List Int) (k₃ : Int)
    (hn : ∀ x ∈ xs, 0 ≤ x) (hc : ∀ x ∈ xs, 3*x ≤ k₃) (ht : k₃ ≤ 3*xs.sum) :
    9*squares xs ≤ k₃*k₃ + (3*xs.sum-k₃)*(3*xs.sum-k₃) := by
  obtain ⟨hs, hq⟩ := triple_weights xs
  rw [← hq, ← hs]
  apply squares_cap
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have := hn x hx
    omega
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact hc x hx
  · omega

private theorem select_aux (xs : List Int) (a : Int)
    (ha : 0 ≤ a) (hc : ∀ x ∈ xs, 3*x ≤ 2*a) (ht : a ≤ 3*xs.sum) :
    ∃ ys : List Int, ys.Sublist xs ∧ a ≤ 3*ys.sum ∧ 3*ys.sum ≤ 2*a := by
  induction xs with
  | nil =>
    refine ⟨[], .refl _, ht, ?_⟩
    simp only [List.sum_nil]
    omega
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at hc
    by_cases hx : a ≤ 3*x
    · refine ⟨[x], List.singleton_sublist.mpr (by simp), ?_⟩
      simpa using And.intro hx hc.1
    by_cases htail : a ≤ 3*xs.sum
    · obtain ⟨ys, hsub, hl, hu⟩ := ih hc.2 htail
      exact ⟨ys, hsub.cons _, hl, hu⟩
    · refine ⟨x :: xs, .refl _, ht, ?_⟩
      rw [List.sum_cons]
      omega

/-- Choose a group with between one third and two thirds of the weight.
Sublist witnesses distinguish different occurrences of repeated weights. -/
theorem select_thirds (xs : List Int)
    (hn : ∀ x ∈ xs, 0 ≤ x) (hc : ∀ x ∈ xs, 3*x ≤ 2*xs.sum) :
    ∃ ys : List Int, ys.Sublist xs ∧ xs.sum ≤ 3*ys.sum ∧ 3*ys.sum ≤ 2*xs.sum := by
  have h := sum_nonneg xs hn
  exact select_aux xs xs.sum h hc (by omega)

/-- The initial branch signs are positive for true, negative for false. -/
def signedSum (xs : List Int) (signs : List Bool) : Int :=
  (xs.zipWith (fun x b => if b then x else -x) signs).sum

theorem signs_of_sublist {xs ys : List Int} (h : ys.Sublist xs) :
    ∃ signs : List Bool, signs.length = xs.length ∧
      signedSum xs signs = 2*ys.sum - xs.sum := by
  induction h with
  | slnil => exact ⟨[], rfl, by simp [signedSum]⟩
  | cons x _ ih =>
    obtain ⟨signs, hl, hs⟩ := ih
    refine ⟨false :: signs, by simp [hl], ?_⟩
    simp [signedSum] at hs ⊢
    omega
  | cons₂ x _ ih =>
    obtain ⟨signs, hl, hs⟩ := ih
    refine ⟨true :: signs, by simp [hl], ?_⟩
    simp [signedSum] at hs ⊢
    omega

/-- If 3r = u + v and the weights sum to v, then the signed imbalance
can be bounded by max (u - r) (v / 3). -/
theorem discrepancy (xs : List Int) (u : Int)
    (hn : ∀ x ∈ xs, 0 ≤ x) (hc : ∀ x ∈ xs, 3*x ≤ u + xs.sum) :
    ∃ signs : List Bool, signs.length = xs.length ∧
      -max (3*u-(u+xs.sum)) xs.sum ≤ 3*signedSum xs signs ∧
      3*signedSum xs signs ≤ max (3*u-(u+xs.sum)) xs.sum := by
  have hv := sum_nonneg xs hn
  by_cases h : ∃ x ∈ xs, 2*xs.sum < 3*x
  · obtain ⟨x, hx, hbig⟩ := h
    obtain ⟨signs, hl, hs⟩ := signs_of_sublist (List.singleton_sublist.mpr hx)
    refine ⟨signs, hl, ?_⟩
    simp only [List.sum_cons, List.sum_nil] at hs
    have hxcap := hc x hx
    omega
  · have hcap : ∀ x ∈ xs, 3*x ≤ 2*xs.sum := by
      intro x hx
      exact Int.le_of_not_gt (fun hbig => h ⟨x, hx, hbig⟩)
    obtain ⟨ys, hsub, hlo, hhi⟩ := select_thirds xs hn hcap
    obtain ⟨signs, hl, hs⟩ := signs_of_sublist hsub
    exact ⟨signs, hl, by omega⟩

/-- Absolute-value form used by the final numerical comparison, where
u + v = n - 1. -/
theorem discrepancy_abs (xs : List Int) (u v n : Int)
    (hn : ∀ x ∈ xs, 0 ≤ x) (hc : ∀ x ∈ xs, 3*x ≤ n-1)
    (hv : xs.sum = v) (ht : u+v = n-1) :
    ∃ signs : List Bool, signs.length = xs.length ∧
      let d : Int := (signedSum xs signs).natAbs
      0 ≤ d ∧ (3*d ≤ 3*u-n+1 ∨ 3*d ≤ v) := by
  obtain ⟨signs, hl, hlo, hhi⟩ := discrepancy xs u hn (by
    intro x hx
    have := hc x hx
    omega)
  refine ⟨signs, hl, ?_⟩
  dsimp only
  have hs := Int.natAbs_eq (signedSum xs signs)
  omega

/-- Unit weights permit an arbitrary target count, even if the list
has some zero weights. -/
theorem select_units (xs : List Int) (s : Int)
    (hn : ∀ x ∈ xs, 0 ≤ x) (hc : ∀ x ∈ xs, x ≤ 1)
    (hl : 0 ≤ s) (hu : s ≤ xs.sum) :
    ∃ ys : List Int, ys.Sublist xs ∧ ys.sum = s := by
  induction xs with
  | nil =>
    simp only [List.sum_nil] at hu
    exact ⟨[], .refl _, by simp only [List.sum_nil]; omega⟩
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at hn hc
    rw [List.sum_cons] at hu
    by_cases h : s ≤ xs.sum
    · obtain ⟨ys, hsub, hs⟩ := ih hn.2 hc.2 h
      exact ⟨ys, hsub.cons _, hs⟩
    · refine ⟨x :: xs, .refl _, ?_⟩
      rw [List.sum_cons]
      omega

/-- The root-in-B choice: use a nearly equal split when every branch
has at most one A-vertex. Otherwise retain a witness of a large branch. -/
theorem select_rootB (xs : List Int) (hn : ∀ x ∈ xs, 0 ≤ x)
    (hc : ∀ x ∈ xs, 2*x ≤ xs.sum) (ht : 2 ≤ xs.sum) :
    ∃ ys : List Int, ys.Sublist xs ∧ xs.sum ≤ 3*ys.sum ∧ 3*ys.sum ≤ 2*xs.sum ∧
      (ys.sum = xs.sum/2 ∨ ∃ x ∈ xs, 2 ≤ x) := by
  by_cases h : ∃ x ∈ xs, 2 ≤ x
  · obtain ⟨ys, hsub, hlo, hhi⟩ := select_thirds xs hn (by
      intro x hx
      have := hc x hx
      omega)
    exact ⟨ys, hsub, hlo, hhi, .inr h⟩
  · have hu : ∀ x ∈ xs, x ≤ 1 := by
      intro x hx
      have : ¬ 2 ≤ x := fun hx2 => h ⟨x, hx, hx2⟩
      omega
    obtain ⟨ys, hsub, hs⟩ := select_units xs (xs.sum/2) hn hu (by omega) (by omega)
    exact ⟨ys, hsub, by omega, by omega, .inl hs⟩

private theorem count_and_sum (xs : List Int) (hn : ∀ x ∈ xs, 0 ≤ x) :
    (xs.countP (· > 0) : Int) ≤ xs.sum ∧
      ∀ x ∈ xs, x + (xs.countP (· > 0) : Int) ≤ xs.sum + 1 := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.forall_mem_cons] at hn
    obtain ⟨hcount, hmem⟩ := ih hn.2
    simp only [List.countP_cons, List.sum_cons, List.forall_mem_cons, decide_eq_true_eq]
    split <;> refine ⟨by omega, by omega, ?_⟩ <;>
      intro x hx <;> have := hmem x hx <;> omega

/-- The boundary u = r with at least two positive even counts. -/
theorem squares_two_positive (xs : List Int) (hn : ∀ x ∈ xs, 0 ≤ x)
    (hp : 2 ≤ xs.countP (· > 0)) :
    squares xs ≤ (xs.sum-1)*(xs.sum-1) + 1 := by
  have hc : ∀ x ∈ xs, x ≤ xs.sum-1 := by
    intro x hx
    have := (count_and_sum xs hn).2 x hx
    omega
  have h := squares_cap xs (xs.sum-1) hn hc (by omega)
  have he : xs.sum-(xs.sum-1) = 1 := by omega
  rw [he] at h
  exact h

/-- At u = r and v = 2r, the even and odd counts of each branch are
paired. Either the two weights on the sides of a candidate cut are both
at least r, or all even weights have the improved integral cap r - 1. -/
theorem boundary_or_cut (branches : List (Int × Int)) (r : Int)
    (hn : ∀ p ∈ branches, 0 ≤ p.1)
    (hc : ∀ p ∈ branches, p.2 ≤ r)
    (hu : (branches.map Prod.fst).sum = r)
    (hv : (branches.map Prod.snd).sum = 2*r) :
    (∃ p ∈ branches, r ≤ p.1 ∧ r ≤ (branches.map Prod.snd).sum - p.2) ∨
    squares (branches.map Prod.fst) ≤ (r-1)*(r-1) + 1 := by
  by_cases h : ∃ p ∈ branches, r ≤ p.1
  · obtain ⟨p, hp, he⟩ := h
    have := hc p hp
    exact .inl ⟨p, hp, he, by omega⟩
  · right
    have hnn : ∀ x ∈ branches.map Prod.fst, 0 ≤ x := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact hn p hp
    have hcap : ∀ x ∈ branches.map Prod.fst, x ≤ r-1 := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      have : ¬ r ≤ p.1 := fun he => h ⟨p, hp, he⟩
      omega
    have hq := squares_cap _ (r-1) hnn hcap (by omega)
    rw [hu, show r-(r-1) = 1 by omega] at hq
    exact hq

end Spiro.Packing
