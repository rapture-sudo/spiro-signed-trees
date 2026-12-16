import Spiro.Reorder

/-!
# Changes of tree representation

`Reorder` changes the order of branches at the retained root. `Shape`
also permits moving the root across one edge. A chain of these explicit
moves witnesses sameness of the underlying unrooted tree. Reordering
preserves the root-path multiset. Both operations preserve the available
costs, so the existence of a signing with any specified cost transfers.
-/

namespace Spiro

inductive Reorder : Tree → Tree → Prop where
  | refl (t : Tree) : Reorder t t
  | symm {t u : Tree} : Reorder t u → Reorder u t
  | trans {t u v : Tree} : Reorder t u → Reorder u v → Reorder t v
  | swap (a b c : Tree) : Reorder ((a.join b).join c) ((a.join c).join b)
  | congr {a a' : Tree} (b : Tree) : Reorder a a' → Reorder (a.join b) (a'.join b)

inductive Shape : Tree → Tree → Prop where
  | reorder {t u : Tree} : Reorder t u → Shape t u
  | reroot (a b : Tree) : Shape (a.join b) (b.join a)
  | refl (t : Tree) : Shape t t
  | symm {t u : Tree} : Shape t u → Shape u t
  | trans {t u v : Tree} : Shape t u → Shape u v → Shape t v

theorem Tree.detach (t u : Tree) (hu : u ∈ t.children) :
    ∃ v : Tree, Reorder t (v.join u) := by
  induction t with
  | tip => simp [children] at hu
  | join a b ha _ =>
    rw [children, List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · obtain ⟨v,hv⟩ := ha hu
      exact ⟨v.join b, (hv.congr b).trans (.swap v u b)⟩
    · exact ⟨a, .refl _⟩

theorem Reorder.parity {t u : Tree} (h : Reorder t u) :
    t.even = u.even ∧ t.odd = u.odd := by
  induction h with
  | refl => exact ⟨rfl,rfl⟩
  | symm _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ ih ik => exact ⟨ih.1.trans ik.1, ih.2.trans ik.2⟩
  | swap => simp only [Tree.even, Tree.odd]; omega
  | congr _ _ ih => simp [Tree.even, Tree.odd, ih.1, ih.2]

theorem Reorder.children {t u : Tree} (h : Reorder t u) :
    t.children.Perm u.children := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik
  | swap a b c =>
    simp only [Tree.children, List.append_assoc]
    exact List.Perm.append_left _ (List.perm_append_comm (l₁ := [b]) (l₂ := [c]))
  | congr b _ ih => exact ih.append_right [b]

theorem Reorder.size_eq {t u : Tree} (h : Reorder t u) : t.size = u.size := by
  rw [← t.parity_sum, ← u.parity_sum, h.parity.1, h.parity.2]

theorem Shape.size_eq {t u : Tree} (h : Shape t u) : t.size = u.size := by
  induction h with
  | reorder h => exact h.size_eq
  | reroot => simp only [Tree.size, Nat.add_comm]
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik

private def Supply (t u : Tree) : Prop :=
  ∀ f : Signing u, ∃ g : Signing t, (paths t g).Perm (paths u f) ∧ cost t g = cost u f

private theorem Supply.compose {t u v : Tree} (h : Supply t u) (k : Supply u v) :
    Supply t v := by
  intro f
  obtain ⟨g,hg,eg⟩ := k f
  obtain ⟨l,hl,el⟩ := h g
  exact ⟨l,hl.trans hg,el.trans eg⟩

private theorem Supply.swap (a b c : Tree) :
    Supply ((a.join b).join c) ((a.join c).join b) := by
  rintro ⟨⟨l,t,q⟩,s,r⟩
  exact ⟨((l,s,r),t,q), paths_swap_branches (a := a) (b := b) (c := c) l s r t q,
    cost_swap_branches (a := a) (b := b) (c := c) l s r t q⟩

private theorem Supply.attach {a a' : Tree} (b : Tree) (h : Supply a a') :
    Supply (a.join b) (a'.join b) := by
  rintro ⟨l,s,r⟩
  obtain ⟨g,hp,hc⟩ := h l
  exact ⟨(g,s,r), hp.append_right _, by rw [cost, cost, hc, across_perm_left _ _ hp]⟩

private theorem Reorder.supplies {t u : Tree} (h : Reorder t u) :
    Supply t u ∧ Supply u t := by
  induction h with
  | refl t =>
    have hs : Supply t t := fun f => ⟨f,.refl _,rfl⟩
    exact ⟨hs,hs⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ⟨ih.1.compose ik.1,ik.2.compose ih.2⟩
  | swap a b c => exact ⟨.swap a b c,.swap a c b⟩
  | congr b _ ih => exact ⟨ih.1.attach b,ih.2.attach b⟩

theorem Reorder.transport {t u : Tree} (h : Reorder t u) (f : Signing u) :
    ∃ g : Signing t, (paths t g).Perm (paths u f) ∧ cost t g = cost u f :=
  h.supplies.1 f

private def Carries (t u : Tree) : Prop :=
  ∀ f : Signing u, ∃ g : Signing t, cost t g = cost u f

private theorem Carries.compose {t u v : Tree} (h : Carries t u) (k : Carries u v) :
    Carries t v := by
  intro f
  obtain ⟨g,eg⟩ := k f
  obtain ⟨l,el⟩ := h g
  exact ⟨l,el.trans eg⟩

private theorem Carries.reroot (a b : Tree) : Carries (a.join b) (b.join a) := by
  rintro ⟨r,s,l⟩
  exact ⟨(l,s,r),cost_reroot (a := a) (b := b) l s r⟩

private theorem Carries.reorder {t u : Tree} (h : Reorder t u) : Carries t u := by
  intro f
  obtain ⟨g,_,he⟩ := h.transport f
  exact ⟨g,he⟩

private theorem Shape.carries {t u : Tree} (h : Shape t u) :
    Carries t u ∧ Carries u t := by
  induction h with
  | reorder h => exact ⟨.reorder h,.reorder h.symm⟩
  | reroot a b => exact ⟨.reroot a b,.reroot b a⟩
  | refl t =>
    have hc : Carries t t := fun f => ⟨f,rfl⟩
    exact ⟨hc,hc⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ⟨ih.1.compose ik.1,ik.2.compose ih.2⟩

theorem Shape.transport {t u : Tree} (h : Shape t u) (f : Signing u) :
    ∃ g : Signing t, cost t g = cost u f :=
  h.carries.1 f

end Spiro
