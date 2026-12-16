import Spiro.Trees
import Spiro.Cut

namespace Spiro

/-- Number of leaves matching a chosen reference edge. -/
def hits (b : Bool) (n : Nat) (f : Signing (star n)) : Int :=
  (paths (star n) f).count (sign b)

theorem star_paths_step (n : Nat) (l : Signing (star n)) (e : Bool) (u : Signing .tip) :
    paths (star (n+1)) (l,e,u) = paths (star n) l ++ [sign e] := by
  simp [star, paths]

@[simp] theorem hits_init (b : Bool) (f : Signing (star 0)) : hits b 0 f = 0 := by
  cases b <;> rfl

theorem hits_step (b : Bool) (n : Nat) (l : Signing (star n)) (e : Bool) (u : Signing .tip) :
    hits b (n+1) (l,e,u) = hits b n l + if e=b then 1 else 0 := by
  unfold hits
  rw [star_paths_step, List.count_append]
  cases b <;> cases e <;> simp [sign]

theorem hits_flip (b : Bool) (n : Nat) (f : Signing (star n)) :
    hits (!b) n f = n - hits b n f := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨l,e,u⟩ := f
    rw [hits_step, hits_step, ih]
    cases e <;> cases b <;> simp <;> omega

theorem exists_hits (b : Bool) (n : Nat) (p : Int) (hp : 0 ≤ p) (hle : p ≤ n) :
    ∃ f : Signing (star n), hits b n f = p := by
  induction n generalizing p with
  | zero => exact ⟨(), by rw [hits_init]; omega⟩
  | succ n ih =>
    by_cases h : p = 0
    · obtain ⟨l,hl⟩ := ih p hp (by omega)
      exact ⟨(l,!b,()), by rw [hits_step, hl]; cases b <;> simp⟩
    · obtain ⟨l,hl⟩ := ih (p-1) (by omega) (by omega)
      exact ⟨(l,b,()), by rw [hits_step, hl]; simp⟩

private theorem append_column (s : Int) (xs ys : List Int) :
    across s (xs ++ ys) [0] = across s xs [0] + across s ys [0] := by
  induction xs with
  | nil => simp [across]
  | cons a xs ih => simp only [List.cons_append, across, ih, Int.add_assoc]

theorem star_column (b : Bool) (n : Nat) (f : Signing (star n)) :
    across (sign b) (paths (star n) f) [0] = 1 + 2 * hits b n f := by
  induction n with
  | zero => rw [hits_init]; cases b <;> rfl
  | succ n ih =>
    obtain ⟨l,e,u⟩ := f
    rw [star_paths_step, append_column, ih, hits_step]
    have h : across (sign b) [sign e] [0] = if e=b then 2 else 0 := by
      cases b <;> cases e <;> decide
    rw [h]
    split <;> omega

/-- Exact internal cost of a star for every edge signing. -/
theorem star_cost (b : Bool) (n : Nat) (f : Signing (star n)) :
    cost (star n) f = cutSide 0 n (hits b n f) := by
  induction n with
  | zero => rw [hits_init]; rfl
  | succ n ih =>
    obtain ⟨l,e,u⟩ := f
    change cost (star n) l + 0 + across (sign e) (paths (star n) l) [0] =
      cutSide 0 (↑(n+1 : Nat)) (hits b (n+1) (l,e,u))
    rw [ih, star_column, hits_step, Int.natCast_succ]
    unfold cutSide
    by_cases h : e=b
    · subst e
      grind
    · have hne : e = !b := by cases e <;> cases b <;> simp_all
      rw [if_neg h, hne, hits_flip]
      grind

end Spiro
