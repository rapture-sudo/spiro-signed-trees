import Spiro.Stars
import Spiro.Cross
import Spiro.Margins

/-!
# Exact minimum for balanced double stars
The minimum is quantified over all edge signings. The lower bound uses
the sign of the central edge as the reference, so no symmetry assumption
on the signing is necessary. An upper-bound witness is built using the
integer rounding argument in Spiro.Cut.
-/
namespace Spiro

theorem star_paths (n : Nat) (f : Signing (star n)) :
    ValidPaths (paths (star n) f) ∧ (paths (star n) f).count 0 = 1 := by
  induction n with
  | zero =>
    constructor
    · intro x hx
      simp [star, paths] at hx
      exact Or.inr (Or.inl hx)
    · rfl
  | succ n ih =>
    obtain ⟨l,e,u⟩ := f
    obtain ⟨h, h0⟩ := ih l
    rw [star_paths_step]
    constructor
    · intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · exact h x hx
      · simp only [List.mem_singleton] at hx
        subst x
        cases e <;> decide
    · rw [List.count_append, h0]
      cases e <;> rfl

theorem doubleStar_cost (y w : Nat) (l : Signing (star y)) (b : Bool)
    (r : Signing (star w)) :
    cost (doubleStar y w) (l,b,r) =
      cutCost 0 y 0 w (hits b y l) (hits b w r) := by
  obtain ⟨hl,h0⟩ := star_paths y l
  obtain ⟨hr,h1⟩ := star_paths w r
  have eq := across_cut b _ _ hl hr 0 y 0 w (by rw [h0]; rfl)
    (by simp [paths_length]) (by rw [h1]; rfl) (by simp [paths_length])
  unfold doubleStar
  rw [cost, star_cost b, star_cost b, eq]
  rfl

/-- Exact value for the proposed extremal example, in every order ≥ 5. -/
theorem balanced_star_minimum (y w : Nat) (hn : 5 ≤ y+w+2)
    (hl : y ≤ w+1) (hr : w ≤ y+1) :
    Minimum (doubleStar y w) (target (↑y+↑w+2)) := by
  constructor
  · intro f
    obtain ⟨l,b,r⟩ := f
    rw [doubleStar_cost]
    apply balanced_lower <;> omega
  · obtain ⟨p,q,hp,hpy,hq,hqw,h⟩ :=
      balanced_attains y w (by omega) (by omega) (by omega)
    obtain ⟨l,hl'⟩ := exists_hits true y p hp hpy
    obtain ⟨r,hr'⟩ := exists_hits true w q hq hqw
    exact ⟨(l,true,r), by rw [doubleStar_cost, hl', hr', h]⟩

/-- There exists a tree of each required order realizing the proposed value.
This supplies the lower bound on the maximum over trees. -/
theorem every_order_lower (n : Nat) (hn : 5 ≤ n) :
    ∃ t : Tree, t.size = n ∧ Minimum t (target n) := by
  let y := (n-2)/2
  let w := n-2-y
  have heq : y+w+2 = n := by unfold w y; omega
  have hl : y ≤ w+1 := by unfold w y; omega
  have hr : w ≤ y+1 := by unfold w y; omega
  refine ⟨doubleStar y w, by rw [size_doubleStar, heq], ?_⟩
  have hcast : (n : Int) = ↑y+↑w+2 := by omega
  rw [hcast]
  exact balanced_star_minimum y w (by omega) hl hr

/-- A single star admits the required upper bound, strictly for n ≥ 8. -/
theorem single_star_upper (m : Nat) (hm : 5 ≤ m+1) :
    ∃ f : Signing (star m), cost (star m) f ≤ target (↑m+1) ∧
      (8 ≤ m+1 → cost (star m) f < target (↑m+1)) := by
  let p := (m:Int)/2
  obtain ⟨f,hf⟩ := exists_hits true m p (by unfold p; omega) (by unfold p; omega)
  refine ⟨f, ?_⟩
  rw [star_cost true, hf]
  have hw : cutSide 0 m p ≤ ((↑m+1-1)*(↑m+1-1)+1)/2 := by
    have h : (m:Int) = 2*p ∨ (m:Int) = 2*p+1 := by unfold p; omega
    unfold cutSide
    have h' : 2*(0*(0-1) + (0+1)*(m:Int) + 2*0*p + p*(p-1) +
        (↑m-p)*(↑m-p-1)) ≤ (↑m+1-1)*(↑m+1-1)+1 := by
      rcases h with h|h <;> rw [h] <;> grind
    omega
  have h := Margins.star (n := ↑m+1) (by omega) hw
  exact ⟨h.1, fun h8 => h.2 (by omega)⟩

end Spiro
