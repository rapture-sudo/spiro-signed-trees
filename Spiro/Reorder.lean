import Spiro.Alternating

/-!
# Permuting branches and changing the retained root

Permuting branches changes the order of the root path sums, but a
corresponding signing has the same cost. Reversing the two sides of an
edge preserves the cost even though the root itself changes.
-/
namespace Spiro

theorem across_nil_right (s : Int) (xs : List Int) : across s xs [] = 0 := by
  induction xs <;> simp_all [across, row]

theorem across_cons_right (s : Int) (xs : List Int) (y : Int) (ys : List Int) :
    across s xs (y :: ys) = row (y+s) xs + across s xs ys := by
  induction xs with
  | nil => simp [across, row]
  | cons x xs ih =>
    have h : x + s + y = y + s + x := by omega
    simp only [across, row, ih, h]
    omega

theorem across_symm (s : Int) (xs ys : List Int) : across s xs ys = across s ys xs := by
  induction xs with
  | nil => simp [across, across_nil_right]
  | cons x xs ih => rw [across, across_cons_right, ih]

theorem across_append_left (s : Int) (xs ys zs : List Int) :
    across s (xs ++ ys) zs = across s xs zs + across s ys zs := by
  induction xs <;> simp_all [across, Int.add_assoc]

theorem across_map_add (s r : Int) (xs ys : List Int) :
    across s (xs.map (r + ·)) ys = across (s+r) xs ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h : r + x + s = x + (s+r) := by omega
    simp only [List.map_cons, across, ih, h]

theorem across_perm_left (s : Int) {xs xs' : List Int} (ys : List Int)
    (h : xs.Perm xs') : across s xs ys = across s xs' ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [across, ih]
  | swap => simp only [across]; omega
  | trans _ _ ih ik => exact ih.trans ik

theorem across_perm (s : Int) {xs xs' ys ys' : List Int} (h : xs.Perm xs') (k : ys.Perm ys') :
    across s xs ys = across s xs' ys' := by
  rw [across_perm_left s ys h, across_symm, across_perm_left s xs' k, across_symm]

theorem cost_reroot {a b : Tree} (l : Signing a) (s : Bool) (r : Signing b) :
    cost (.join a b) (l,s,r) = cost (.join b a) (r,s,l) := by
  rw [cost, cost, across_symm]
  omega

theorem cost_swap_branches {a b c : Tree}
    (l : Signing a) (s : Bool) (r : Signing b) (t : Bool) (q : Signing c) :
    cost (.join (.join a b) c) ((l,s,r),t,q) =
      cost (.join (.join a c) b) ((l,t,q),s,r) := by
  simp only [cost, paths, across_append_left, across_map_add]
  rw [Int.add_comm (sign t) (sign s),
      across_symm (sign s + sign t) (paths b r)]
  omega

theorem paths_swap_branches {a b c : Tree}
    (l : Signing a) (s : Bool) (r : Signing b) (t : Bool) (q : Signing c) :
    (paths (.join (.join a b) c) ((l,s,r),t,q)).Perm
      (paths (.join (.join a c) b) ((l,t,q),s,r)) := by
  simp only [paths, List.append_assoc]
  exact List.Perm.append_left _ List.perm_append_comm

def Tree.children : Tree → List Tree
  | .tip => []
  | .join a b => a.children ++ [b]

/-- Move a chosen child to the last position in the construction.
Any signing of the resulting join can be carried back to the original tree. -/
theorem Tree.remove_child (t u : Tree) (hu : u ∈ t.children) :
    ∃ v : Tree, t.even = v.even + u.odd ∧ t.odd = v.odd + u.even ∧
      ∀ f : Signing (.join v u), ∃ g : Signing t,
        (paths t g).Perm (paths (.join v u) f) ∧ cost t g = cost (.join v u) f := by
  induction t with
  | tip => simp [children] at hu
  | join a b ha _ =>
    rw [children, List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · obtain ⟨v, he, ho, h⟩ := ha hu
      refine ⟨.join v b, ?_, ?_, ?_⟩
      · simp only [even]; omega
      · simp only [odd]; omega
      · rintro ⟨⟨l,s,r⟩,t,q⟩
        obtain ⟨g,hp,hc⟩ := h (l,t,q)
        refine ⟨(g,s,r), ?_, ?_⟩
        · exact (List.Perm.append_right _ hp).trans
            (paths_swap_branches (a := v) (b := u) (c := b) l t q s r)
        · rw [cost, hc, across_perm_left _ _ hp]
          exact cost_swap_branches (a := v) (b := u) (c := b) l t q s r
    · exact ⟨a, rfl, rfl, fun f => ⟨f, List.Perm.refl _, rfl⟩⟩

end Spiro
