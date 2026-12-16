import Spiro.Trees
import Spiro.Cut

/-!
# Exact cross-pair costs (Section 3)

Both lists contain the signed path sums from their respective roots.
We count how many entries are zero and how many match the sign of
the joining edge. This computation is deterministic for each signing.
-/
namespace Spiro

def ValidPaths (xs : List Int) := ∀ x ∈ xs, x = -1 ∨ x = 0 ∨ x = 1

/-- The three possible rows of costs, indexed by the first path
sum plus the joining edge. -/
theorem row_counts (b : Bool) (l : List Int) (h : ValidPaths l) :
    row 0 l = (l.length : Int) - (l.count 0 : Int) ∧
    row (sign b) l = (l.count 0 : Int) + 2*(l.count (sign b) : Int) ∧
    row (sign b + sign b) l =
      (l.count 0 : Int) + (l.length : Int) + 2*(l.count (sign b) : Int) := by
  induction l with
  | nil => simp [row]
  | cons x l ih =>
    have hx := h x (by simp)
    obtain ⟨h₀, h₁, h₂⟩ := ih (fun a ha => h a (by simp [ha]))
    rcases hx with rfl | rfl | rfl <;> cases b <;>
      simp [sign, row, absI] at h₀ h₁ h₂ ⊢ <;> omega

/-- Sum each row once per occurrence of its path sum in the first list. -/
theorem across_counts (b : Bool) (l r : List Int) (h : ValidPaths l) :
    across (sign b) l r = (l.count 0 : Int)*row (sign b) r +
      ((l.length : Int) - (l.count 0 : Int))*row 0 r +
      (l.count (sign b) : Int)*(row (sign b + sign b) r - row 0 r) := by
  induction l with
  | nil => simp [across]
  | cons x l ih =>
    have hx := h x (by simp)
    have ih' := ih (fun a ha => h a (by simp [ha]))
    rcases hx with rfl | rfl | rfl <;> cases b <;>
      simp [sign, across] at ih' ⊢ <;> rw [ih'] <;> grind

/-- The term C in the cut formula holds for either sign of the central
edge, with p,q counting paths whose sums match that sign. -/
theorem across_cut (b : Bool) (l r : List Int) (hl : ValidPaths l) (hr : ValidPaths r)
    (x y z w : Int)
    (hx : (l.count 0 : Int) = x+1) (hy : (l.length : Int) = x+y+1)
    (hz : (r.count 0 : Int) = z+1) (hw : (r.length : Int) = z+w+1) :
    across (sign b) l r = cutCross x y z w (l.count (sign b)) (r.count (sign b)) := by
  obtain ⟨h₀, h₁, h₂⟩ := row_counts b r hr
  rw [across_counts b l r hl, h₀, h₁, h₂, hx, hy, hz, hw]
  unfold cutCross
  grind

end Spiro
