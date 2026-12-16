import Spiro.Support
import Spiro.Split

namespace Spiro

private theorem heavy_core (S h x g p k m q r : Int)
    (hs : 1 ≤ S) (hx : 0 ≤ x) (hg : 1 ≤ g)
    (hm : 0 ≤ m) (hmn : m ≤ min p (S+h-p))
    (hq : min q (h-q) = m)
    (hodd : S*(S-1) + q*(q-1) + (h-q)*(h-q-1) + 2*S*m ≤
      p*(p-1) + (S+h-p)*(S+h-p-1))
    (hk : k*(r+q) ≤ k*p) :
    S*x + (S-1)*(S-2) + x*(x-1) + (budget (g-1) h q + h) +
      (S*g + 2*S*m + 2*g*x + x*h + 2*x*m) + k*(r+q) ≤
      budget (x+g) (S+h) p + k*p := by
  have he := Int.mul_le_mul_of_nonneg_left hmn (show 0 ≤ x+g by omega)
  unfold budget
  rw [hq]
  grind

private theorem heavy_odd (S h p m D : Int) (hm : 2*m = h-D)
    (hc : 2*S*(S-1) + Split.phi2 h D + 2*S*(h-D) ≤
      Split.phi2 (h+S) (2*p-(S+h))) :
    S*(S-1) + m*(m-1) + (h-m)*(h-m-1) + 2*S*m ≤
      p*(p-1) + (S+h-p)*(S+h-p-1) := by
  have hd : D = h-2*m := by omega
  rw [hd] at hc
  unfold Split.phi2 at hc
  grind

/-- Choose the sign of the outside vertices using the sign of the linear
price. The minority inside is fixed before this choice and no larger than
the global minority target. -/
theorem heavy_budget (S h x g p k : Int) (hs : 1 ≤ S) (hh : S ≤ h) (hx : 0 ≤ x)
    (hg : 1 ≤ g) (hp : 0 ≤ p) (ht : p ≤ S+h) :
    ∃ (s : Bool) (q : Int), 0 ≤ q ∧ q ≤ h ∧
      S*x + (S-1)*(S-2) + x*(x-1) + (budget (g-1) h q + h) +
      (S*g + 2*S*(if s then h-q else q) + 2*g*x + x*h + 2*x*(if s then h-q else q))
      + k*((if s then S else 0)+q) ≤ budget (x+g) (S+h) p + k*p := by
  let d := 2*p-(S+h)
  let D := Split.splitD h S d
  let m := (h-D)/2
  have hd : Split.Admissible (h+S) d := by
    unfold Split.Admissible d
    omega
  obtain ⟨h₁,h₂,h₃,_,h₄⟩ := Split.odd_split hs hh hd
  change S ≤ D at h₁
  change D ≤ h at h₂
  change (h-D)%2=0 at h₃
  change Split.mag d ≤ S+D at h₄
  unfold Split.mag d at h₄
  have hm : 0 ≤ m := by omega
  have hm2 : 2*m = h-D := by omega
  have hmn : m ≤ min p (S+h-p) := by omega
  have hc := Split.conditional_cost hs hh hd (s := 1) (Or.inl rfl)
  simp only [Int.one_mul] at hc
  have ho := heavy_odd S h p m D hm2 hc
  by_cases hk : 0 ≤ k
  · refine ⟨false, m, hm, by omega, ?_⟩
    simp only [Bool.false_eq_true, if_false]
    exact heavy_core S h x g p k m m 0 hs hx hg hm hmn (by omega) ho
      (Int.mul_le_mul_of_nonneg_left (by omega) hk)
  · refine ⟨true, h-m, by omega, by omega, ?_⟩
    simp only [if_true, show h-(h-m)=m by omega]
    apply heavy_core S h x g p k m (h-m) S hs hx hg hm hmn (by omega)
    · rw [show h-(h-m)=m by omega]
      grind
    · have := Int.mul_le_mul_of_nonneg_left (show p ≤ S+(h-m) by omega)
        (show 0 ≤ -k by omega)
      grind

end Spiro

