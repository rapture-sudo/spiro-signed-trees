import Spiro.Shape

/-!
# A centroid for one color class

Follow a branch containing more than half of the chosen class. After
moving the root, the branch pointing back contains fewer than half, so
the search proceeds into a strictly smaller subtree. The proof tracks
the root moves explicitly, including the change of parity at each step.
-/
namespace Spiro

private def mass (t : Tree) (even : Bool) : Nat :=
  if even then t.even else t.odd

private theorem mass_join (t d : Tree) (i : Bool) :
    mass (t.join d) i = mass t i + mass d (!i) := by
  cases i <;> simp [mass, Tree.even, Tree.odd]

private theorem mass_reorder {t u : Tree} (h : Reorder t u) (i : Bool) :
    mass t i = mass u i := by
  simp [mass, h.parity.1, h.parity.2]

private def centered (u : Tree) (a b : Nat) : Prop :=
  (u.even = a ∧ u.odd = b ∧ ∀ x ∈ u.evenBranches, 2*x ≤ (a : Int)) ∨
  (u.odd = a ∧ u.even = b ∧ ∀ x ∈ u.oddBranches, 2*x ≤ (a : Int))

private theorem light_branches (t : Tree) (i : Bool) (a : Nat)
    (h : ∀ d ∈ t.children, 2*mass d (!i) ≤ a) :
    ∀ x ∈ (if i then t.evenBranches else t.oddBranches), 2*x ≤ (a : Int) := by
  induction t with
  | tip => cases i <;> simp [Tree.evenBranches, Tree.oddBranches]
  | join c d ih _ =>
    have hb := h d (by simp [Tree.children])
    have ht := ih fun e he => h e (by simp [Tree.children, he])
    cases i <;> simp only [mass, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      if_true, if_false, Tree.evenBranches, Tree.oddBranches, List.forall_mem_cons] at hb ht ⊢ <;>
      exact ⟨by omega, ht⟩

private def attach (c : Tree) (p : Option Tree) :=
  match p with
  | none => c
  | some t => c.join t

/-- Move d to the end, keeping the incoming branch in the remainder. -/
private theorem last_branch {c v d : Tree} (p : Option Tree) (h : Reorder c (v.join d)) :
    Reorder (attach c p) ((attach v p).join d) := by
  cases p with
  | none => exact h
  | some t => exact (h.congr t).trans (.swap v d t)

private theorem descend (fuel : Nat) (c : Tree) (p : Option Tree) (i : Bool) (a b : Nat)
    (hsize : c.size ≤ fuel)
    (ha : mass (attach c p) i = a) (hb : mass (attach c p) (!i) = b)
    (hback : ∀ d ∈ (attach c p).children, a < 2*mass d (!i) → d ∈ c.children) :
    ∃ u : Tree, Shape (attach c p) u ∧ centered u a b := by
  induction fuel generalizing c p i with
  | zero => have := c.size_pos; omega
  | succ fuel ih =>
    by_cases h : ∃ d ∈ (attach c p).children, a < 2*mass d (!i)
    · obtain ⟨d, hd, hheavy⟩ := h
      obtain ⟨v, hv⟩ := c.detach d (hback d hd hheavy)
      have hs : d.size ≤ fuel := by
        rw [hv.size_eq, Tree.size] at hsize
        have := v.size_pos
        omega
      have hl := last_branch p hv
      rw [mass_reorder hl, mass_join] at ha hb
      simp only [Bool.not_not] at hb
      have hlight : 2*mass (attach v p) i ≤ a := by omega
      have ha' : mass (attach d (some (attach v p))) (!i) = a := by
        rw [attach, mass_join, Bool.not_not]
        omega
      have hb' : mass (attach d (some (attach v p))) (!(!i)) = b := by
        rw [Bool.not_not, attach, mass_join]
        omega
      have hback' : ∀ e ∈ (attach d (some (attach v p))).children,
          a < 2*mass e (!(!i)) → e ∈ d.children := by
        intro e he hlarge
        rw [attach, Tree.children, List.mem_append, List.mem_singleton] at he
        rw [Bool.not_not] at hlarge
        rcases he with hmem | rfl
        · exact hmem
        · omega
      obtain ⟨u, hu, hcen⟩ := ih d (some (attach v p)) (!i) hs ha' hb' hback'
      exact ⟨u, (Shape.reorder hl).trans ((Shape.reroot _ _).trans hu), hcen⟩
    · have hall : ∀ d ∈ (attach c p).children, 2*mass d (!i) ≤ a := by
        intro d hd
        exact Nat.le_of_not_lt fun hlt => h ⟨d, hd, hlt⟩
      have hbranch := light_branches _ _ _ hall
      refine ⟨attach c p, .refl _, ?_⟩
      cases i with
      | false => exact Or.inr ⟨ha, hb, hbranch⟩
      | true => exact Or.inl ⟨ha, hb, hbranch⟩

/-- A root at which every branch contains at most half of the vertices
of the class of size a. Only the root and ordering of branches change. -/
theorem centroid (t : Tree) (a b : Nat)
    (h : (t.even=a ∧ t.odd=b) ∨ (t.odd=a ∧ t.even=b)) :
    ∃ u : Tree, Shape t u ∧
      ((u.even=a ∧ u.odd=b ∧ ∀ x ∈ u.evenBranches, 2*x ≤ (a:Int)) ∨
       (u.odd=a ∧ u.even=b ∧ ∀ x ∈ u.oddBranches, 2*x ≤ (a:Int))) := by
  rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact descend t.size t none true a b (Nat.le_refl _) ha hb (fun _ hd _ => hd)
  · exact descend t.size t none false a b (Nat.le_refl _) ha hb (fun _ hd _ => hd)

end Spiro
