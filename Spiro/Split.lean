import Std

/-!
Arithmetic of the recursive signing lemma, §§1–2.

All counts, targets, and weights are integers. `phi2` and `minority2` carry
twice the bounds in the manuscript. Weighted sums can therefore be used
without rational division. No tree representation is assumed here.
-/

namespace Spiro.Split

def IsSign (s : Int) : Prop := s = 1 ∨ s = -1

def mag (d : Int) : Int := max d (-d)

def Admissible (t d : Int) : Prop :=
  0 ≤ t ∧ -t ≤ d ∧ d ≤ t ∧ (t - d) % 2 = 0

def phi2 (t d : Int) : Int := t*t + d*d - 2*t

def minority2 (t d : Int) : Int := t - mag d

def splitD (h S d : Int) : Int := max (S + (h + S) % 2) (mag d - S)

theorem mag_nonneg (d : Int) : 0 ≤ mag d := by
  unfold mag
  omega

theorem minority_nonneg {t d : Int} (hd : Admissible t d) : 0 ≤ minority2 t d := by
  unfold Admissible at hd
  unfold minority2 mag
  omega

theorem target_counts {t k : Int} (hk : 0 ≤ k) (hkt : k ≤ t) :
    Admissible t (2*k - t) ∧ minority2 t (2*k - t) = 2*min k (t-k) ∧
    phi2 t (2*k-t) = 2*(k*(k-1)+(t-k)*(t-k-1)) := by
  unfold Admissible minority2 mag phi2
  exact ⟨by omega, by omega, by grind⟩

theorem terminal {t d : Int} (h : mag d = t) :
    (d = t ∨ d = -t) ∧ phi2 t d = 2*t*(t-1) ∧ minority2 t d = 0 := by
  have he : d = t ∨ d = -t := by unfold mag at h; omega
  unfold phi2 minority2
  exact ⟨he, by grind, by omega⟩

theorem nonterminal {t d : Int} (hd : Admissible t d) (hne : mag d ≠ t) :
    mag d + 2 ≤ t ∧ 2 ≤ t := by
  unfold Admissible at hd
  unfold mag at *
  omega

/-! Pointwise costs given the two endpoint potentials and their LCA potential. -/

theorem edge_sign {p q : Int} (h : (p = 0 ∧ IsSign q) ∨ (IsSign p ∧ q = 0)) :
    IsSign (q-p) := by
  unfold IsSign at *
  omega

theorem mixed_cost {p b : Int} (hp : IsSign p) (hb : b = 0 ∨ IsSign b) :
    mag (p - 2*b) = 1 + 2 * (if b = -p then 1 else 0) := by
  unfold IsSign at *
  unfold mag
  split <;> omega

theorem even_pair_cost {b : Int} (hb : b = 0 ∨ IsSign b) :
    mag (0 + 0 - 2*b) ≤ 2 := by
  unfold IsSign at hb
  unfold mag
  omega

theorem common_sign_cost {s b : Int} (hs : IsSign s) (hb : b = 0 ∨ b = s) :
    mag (s+s-2*b) ≤ 2 ∧ (b = s → mag (s+s-2*b) = 0) := by
  unfold IsSign at hs
  unfold mag
  omega

theorem even_cross_cost {p q : Int} (hp : IsSign p) (hq : IsSign q) :
    mag (p + q - 2*0) = 1 + p*q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> decide

theorem odd_cross_cost {s p : Int} (hs : IsSign s) (hp : IsSign p) :
    mag (s + p - 2*s) = 1 - s*p ∧
    2 * (if p = -s then 1 else 0) = 1 - s*p := by
  rcases hs with rfl | rfl <;> rcases hp with rfl | rfl <;> decide

/-! Binary even merge. Iterating with a child and the remaining forest
gives the greedy allocation. One of the two allocated targets is terminal. -/

theorem even_allocate {a b d : Int} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : Admissible (a+b) d) :
    let k := (a+b+d)/2
    let p := 2 * min a k - a
    let q := 2 * (k - min a k) - b
    Admissible a p ∧ Admissible b q ∧ p+q=d ∧ (p=a ∨ q= -b) ∧
    minority2 a p ≤ minority2 (a+b) d ∧ minority2 b q ≤ minority2 (a+b) d := by
  unfold Admissible at *
  unfold minority2 mag
  dsimp
  omega

theorem even_merge (a b p q : Int) :
    phi2 a p + phi2 b q + 2*(a*b + p*q) = phi2 (a+b) (p+q) := by
  unfold phi2
  grind

/-! A probability distribution on the two outcomes ±A has numerators
A+d and A-d and denominator 2A. Both the small and large child cases use it. -/

theorem sign_weights {A d : Int} (hA : 0 < A) (hd : mag d ≤ A) :
    0 ≤ A+d ∧ 0 ≤ A-d ∧ 0 < 2*A ∧ (A+d)+(A-d) = 2*A ∧
    (A+d)*A + (A-d)*(-A) = (2*A)*d := by
  unfold mag at hd
  exact ⟨by omega, by omega, by omega, by omega, by grind⟩

private theorem square_nonneg (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  have := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
  grind

theorem children_cost {h : Int} {ts : List Int}
    (hc : ∀ a ∈ ts, 0 ≤ a ∧ a ≤ h) :
    (ts.map (fun a => a*(a-1))).sum ≤ (h-1)*ts.sum := by
  induction ts with
  | nil => simp
  | cons a ts ih =>
    obtain ⟨ha,hah⟩ := hc a (by simp)
    have ht := ih (fun b hb => hc b (by simp [hb]))
    have hi := Int.mul_le_mul_of_nonneg_left (show a-1 ≤ h-1 by omega) ha
    simp only [List.map_cons, List.sum_cons]
    grind

theorem odd_small {t h d : Int} {ts : List Int}
    (ht : 2 ≤ t) (hsmall : h < t-h) (hc : ∀ a ∈ ts, 0 ≤ a ∧ a ≤ h)
    (hsum : ts.sum = t-1) :
    2*(ts.map (fun a => a*(a-1))).sum ≤ phi2 t d := by
  have h₁ := children_cost hc
  rw [hsum] at h₁
  have h₂ := Int.mul_le_mul_of_nonneg_right (show 2*(h-1) ≤ t-2 by omega)
    (show 0 ≤ t-1 by omega)
  have h₃ := square_nonneg d
  unfold phi2
  grind

/-! In the large child case, h is the inside odd count and S is the
outside odd count, including the top vertex. -/

theorem odd_split {h S d : Int} (hs : 1 ≤ S) (hh : S ≤ h)
    (hd : Admissible (h+S) d) :
    let D := splitD h S d
    S ≤ D ∧ D ≤ h ∧ (h-D)%2=0 ∧ D-S ≤ mag d ∧ mag d ≤ S+D := by
  unfold Admissible at hd
  dsimp [splitD, mag]
  omega

theorem conditional_target {h S d s : Int} (hs : 1 ≤ S) (hh : S ≤ h)
    (hd : Admissible (h+S) d) (hsign : IsSign s) :
    Admissible h (s * splitD h S d) := by
  obtain ⟨h₁, h₂, h₃, _, _⟩ := odd_split hs hh hd
  unfold Admissible
  rcases hsign with rfl | rfl <;> simp <;> omega

theorem conditional_mean (S D s : Int) : S*s + s*D = s*(S+D) := by grind

theorem odd_weights {h S d : Int} (hs : 1 ≤ S) (hh : S ≤ h)
    (hd : Admissible (h+S) d) :
    let A := S + splitD h S d
    0 ≤ A+d ∧ 0 ≤ A-d ∧ 0 < 2*A ∧ (A+d)+(A-d) = 2*A ∧
    (A+d)*A + (A-d)*(-A) = (2*A)*d := by
  obtain ⟨h₁, _, _, _, h₂⟩ := odd_split hs hh hd
  exact sign_weights (by omega) h₂

theorem conditional_cost_identity (h S D d : Int) {s : Int} (hsign : IsSign s) :
    2*S*(S-1) + phi2 h (s*D) + 2*S*(h-D) =
      phi2 (h+S) d + ((D-S)*(D-S) - d*d) := by
  unfold phi2
  rcases hsign with rfl | rfl <;> grind

theorem conditional_cost {h S d s : Int} (hs : 1 ≤ S) (hh : S ≤ h)
    (hd : Admissible (h+S) d) (hsign : IsSign s) :
    let D := splitD h S d
    2*S*(S-1) + phi2 h (s*D) + 2*S*(h-D) ≤ phi2 (h+S) d := by
  obtain ⟨h₁, _, _, h₂, _⟩ := odd_split hs hh hd
  let D := splitD h S d
  have h₃ := Int.mul_le_mul_of_nonneg_left h₂ (show 0 ≤ D-S by omega)
  have h₄ := Int.mul_le_mul_of_nonneg_right h₂ (mag_nonneg d)
  have h₅ : mag d * mag d = d*d := by
    have : mag d = d ∨ mag d = -d := by unfold mag; omega
    grind
  dsimp only
  rw [conditional_cost_identity h S D d hsign]
  unfold D at *
  omega

theorem conditional_exceptions {h S d s : Int} (hs : 1 ≤ S) (hh : S ≤ h)
    (hd : Admissible (h+S) d) (hsign : IsSign s) :
    let D := splitD h S d
    minority2 h (s*D) = h-D ∧ h - s*(s*D) = h-D ∧
    h-D ≤ minority2 (h+S) d := by
  obtain ⟨h₁, _, _, _, h₂⟩ := odd_split hs hh hd
  unfold minority2 mag
  unfold mag at h₂
  rcases hsign with rfl | rfl <;> simp <;> omega

/-! Deterministic block identities. A block is a list of odd potentials. -/

/-- Cost against all odd vertices inside the selected child, for one odd
vertex of potential s outside it. Twice the number of opposite potentials
has exactly the same value. -/
theorem odd_block {s : Int} {ps : List Int} (hs : IsSign s)
    (hp : ∀ p ∈ ps, IsSign p) :
    (ps.map fun p => mag (s+p-2*s)).sum = (ps.length : Int) - s*ps.sum ∧
    2*(ps.map fun p => if p = -s then (1 : Int) else 0).sum =
      (ps.length : Int) - s*ps.sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨h₁,h₂⟩ := odd_cross_cost hs (hp p (by simp))
    obtain ⟨h₃,h₄⟩ := ih (fun a ha => hp a (by simp [ha]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
      Int.natCast_one]
    grind

private theorem even_row {p : Int} {qs : List Int} (hp : IsSign p)
    (hq : ∀ q ∈ qs, IsSign q) :
    (qs.map fun q => mag (p+q-2*0)).sum = (qs.length : Int) + p*qs.sum := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have h₁ := even_cross_cost hp (hq q (by simp))
    have h₂ := ih (fun a ha => hq a (by simp [ha]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
      Int.natCast_one]
    grind

theorem even_block {ps qs : List Int}
    (hp : ∀ p ∈ ps, IsSign p) (hq : ∀ q ∈ qs, IsSign q) :
    (ps.map fun p => (qs.map fun q => mag (p+q-2*0)).sum).sum =
      (ps.length : Int) * (qs.length : Int) + ps.sum*qs.sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have h₁ := even_row (hp p (by simp)) hq
    have h₂ := ih (fun a ha => hp a (by simp [ha]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
      Int.natCast_one]
    grind

/-! Weighted bounds for combining distributions. A variable such as C
is a weighted sum, so the expected cost is C divided by the total mass.
The inequalities below keep both sides integral. -/

/-- For a product distribution the two masses are R and L. The cross term
is expressed using the sums of odd potentials, R*p and L*q. -/
theorem weighted_even_merge {a b p q R L C F : Int}
    (hR : 0 ≤ R) (hL : 0 ≤ L) (hC : 2*C ≤ R*phi2 a p)
    (hF : 2*F ≤ L*phi2 b q) :
    2*(L*C + R*F + (R*L)*(a*b) + (R*p)*(L*q)) ≤ (R*L)*phi2 (a+b) (p+q) := by
  rw [← even_merge a b p q]
  have h₁ := Int.mul_le_mul_of_nonneg_left hC hL
  have h₂ := Int.mul_le_mul_of_nonneg_left hF hR
  grind

/-- After conditioning on s, J is the weighted sum of inside potentials,
C the inside odd-pair cost and E the exception count for one inside even
vertex. For an outside even vertex, use twice the opposite count R*h-s*J. -/
theorem weighted_conditional {h S d s R J C E : Int}
    (hs : 1 ≤ S) (hh : S ≤ h) (hd : Admissible (h+S) d) (hsign : IsSign s)
    (hR : 0 ≤ R) (hJ : J = R*(s*splitD h S d))
    (hC : 2*C ≤ R*phi2 h (s*splitD h S d))
    (hE : 2*E ≤ R*minority2 h (s*splitD h S d)) :
    J + R*(s*S) = R*(s*(S + splitD h S d)) ∧
    2*(R*(S*(S-1)) + C + S*(R*h-s*J)) ≤ R*phi2 (h+S) d ∧
    2*E ≤ R*minority2 (h+S) d ∧ R*h-s*J ≤ R*minority2 (h+S) d := by
  have hc := Int.mul_le_mul_of_nonneg_left (conditional_cost hs hh hd hsign) hR
  obtain ⟨h₁,h₂,h₃⟩ := conditional_exceptions hs hh hd hsign
  have he := Int.mul_le_mul_of_nonneg_left h₃ hR
  have hj : R*h-s*J = R*(h-splitD h S d) := by
    rw [← h₂, hJ]
    grind
  rw [h₁] at hE
  rw [hj]
  exact ⟨by grind, by grind, by omega, he⟩

/-- Mixture with sign numerators A+d and A-d, after equalizing the
conditional denominators R and L. -/
def mix (A d R L X Y : Int) : Int := (A+d)*L*X + (A-d)*R*Y

theorem mix_mean (A d R L : Int) :
    mix A d R L R L = 2*A*R*L ∧
    mix A d R L (R*A) (L*(-A)) = (2*A*R*L)*d := by
  unfold mix
  grind

theorem mix_bound {A d R L X Y B : Int} (hd : mag d ≤ A)
    (hR : 0 ≤ R) (hL : 0 ≤ L) (hX : X ≤ R*B) (hY : Y ≤ L*B) :
    mix A d R L X Y ≤ (2*A*R*L)*B := by
  unfold mag at hd
  have h₁ := Int.mul_le_mul_of_nonneg_left hX
    (Int.mul_nonneg (show 0 ≤ A+d by omega) hL)
  have h₂ := Int.mul_le_mul_of_nonneg_left hY
    (Int.mul_nonneg (show 0 ≤ A-d by omega) hR)
  unfold mix
  grind

/-- The full-tree accounting in equation (1). Here R is the mass of the
distribution, U is the weighted even-pair cost, E the weighted number
of mixed exceptions over x non-root even vertices, and C the weighted
odd-pair cost. -/
theorem whole_tree_bound {x y k R U E C : Int} (hk : 0 ≤ k) (hky : k ≤ y)
    (hU : U ≤ R*(x*(x-1))) (hE : 2*E ≤ R*x*minority2 y (2*k-y))
    (hC : 2*C ≤ R*phi2 y (2*k-y)) :
    U + R*((x+1)*y) + 2*E + C ≤
      R*(x*(x-1) + (x+1)*y + 2*x*min k (y-k) + k*(k-1) + (y-k)*(y-k-1)) := by
  obtain ⟨_,hm,hp⟩ := target_counts hk hky
  rw [hm] at hE
  rw [hp] at hC
  grind


private theorem counts_nonneg {ts : List Int} (hn : ∀ a ∈ ts, 0 ≤ a) :
    0 ≤ ts.sum ∧ ∀ a ∈ ts, a ≤ ts.sum := by
  induction ts with
  | nil => simp
  | cons a ts ih =>
    have ha := hn a (by simp)
    obtain ⟨hs,hi⟩ := ih (fun b hb => hn b (by simp [hb]))
    rw [List.sum_cons]
    refine ⟨by omega, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · omega
    have := hi b hb
    omega

/-- A nonterminal odd vertex has a maximal child and at least one outside
odd vertex, even when some children have no odd vertices. -/
theorem largest_child {ts : List Int} {t : Int} (hn : ∀ a ∈ ts, 0 ≤ a)
    (hsum : ts.sum = t-1) (ht : 2 ≤ t) :
    ∃ h ∈ ts, (∀ a ∈ ts, 0 ≤ a ∧ a ≤ h) ∧ 1 ≤ t-h := by
  have hex : ∀ xs : List Int, xs ≠ [] → ∃ h ∈ xs, ∀ a ∈ xs, a ≤ h := by
    intro xs
    induction xs with
    | nil => simp
    | cons a xs ih =>
      intro _
      by_cases hx : xs = []
      · subst xs
        exact ⟨a, by simp, by simp⟩
      obtain ⟨b,hm,hb⟩ := ih hx
      by_cases hab : a ≤ b
      · refine ⟨b, by simp [hm], ?_⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hab
        exact hb c hc
      refine ⟨a, by simp, ?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · omega
      have := hb c hc
      omega
  have hne : ts ≠ [] := by
    intro h
    subst ts
    simp at hsum
    omega
  obtain ⟨h, hm, hb⟩ := hex ts hne
  have := (counts_nonneg hn).2 h hm
  exact ⟨h, hm, fun a ha => ⟨hn a ha, hb a ha⟩, by omega⟩

/-- Each nonterminal allocation may require a randomized child signing. -/
def partialCount (ts ds : List Int) : Nat :=
  (ts.zip ds).countP (fun x => mag x.2 != x.1)

/-- Sum the individual doubled budgets and all doubled cross terms.
At each step the first child is paired with all remaining children. -/
def mergedBudget : List Int → List Int → Int
  | a :: ts, p :: ds => phi2 a p + mergedBudget ts ds + 2*(a*ts.sum + p*ds.sum)
  | _, _ => 0

theorem even_allocate_all {ts : List Int} {d : Int}
    (hn : ∀ a ∈ ts, 0 ≤ a) (hd : Admissible ts.sum d) :
    ∃ ds : List Int, ds.length = ts.length ∧ ds.sum = d ∧
      (∀ a p, (a,p) ∈ ts.zip ds →
        Admissible a p ∧ minority2 a p ≤ minority2 ts.sum d) ∧
      partialCount ts ds ≤ 1 ∧ (d = -ts.sum → partialCount ts ds = 0) ∧
      mergedBudget ts ds = phi2 ts.sum d := by
  induction ts generalizing d with
  | nil =>
    simp [Admissible] at hd
    have : d = 0 := by omega
    subst d
    exact ⟨[], by simp [partialCount, mergedBudget, phi2]⟩
  | cons a ts ih =>
    have ha := hn a (by simp)
    have ht : ∀ b ∈ ts, 0 ≤ b := fun b hb => hn b (by simp [hb])
    have hb := (counts_nonneg ht).1
    rw [List.sum_cons] at hd
    let k := (a + ts.sum + d) / 2
    let p := 2 * min a k - a
    let q := 2 * (k - min a k) - ts.sum
    obtain ⟨hp,hq,hpq,hfull,hm,hrest⟩ := even_allocate ha hb hd
    change Admissible a p at hp
    change Admissible ts.sum q at hq
    change p + q = d at hpq
    change p = a ∨ q = -ts.sum at hfull
    obtain ⟨ds,hlen,hsum,hadm,hparts,hzero,hcost⟩ := ih ht hq
    refine ⟨p :: ds, by simp [hlen], by simp [hsum,hpq], ?_, ?_, ?_, ?_⟩
    · intro b r hr
      rw [List.zip_cons_cons, List.mem_cons] at hr
      rw [List.sum_cons]
      rcases hr with hr | hr
      · cases hr
        exact ⟨hp, hm⟩
      obtain ⟨hr₁,hr₂⟩ := hadm b r hr
      exact ⟨hr₁,Int.le_trans hr₂ hrest⟩
    · simp only [partialCount, List.zip_cons_cons, List.countP_cons, bne_iff_ne]
      unfold partialCount at hparts hzero
      rcases hfull with hfull | hfull
      · have : mag p = a := by unfold mag; omega
        simp [this,hparts]
      rw [hzero hfull]
      split <;> omega
    · intro he
      rw [List.sum_cons] at he
      unfold Admissible at hp hq
      have hpa : mag p = a := by unfold mag; omega
      have hqb : q = -ts.sum := by omega
      simp only [partialCount, List.zip_cons_cons, List.countP_cons, bne_iff_ne,
        hpa, ne_eq, not_true_eq_false, if_false, Nat.add_zero]
      exact hzero hqb
    · rw [mergedBudget, hcost, hsum, List.sum_cons, even_merge, hpq]

end Spiro.Split
