import Spiro.Shape
import Spiro.Paths

/-!
# Explicit unrooted graph isomorphisms

The vertices of a join comprise the disjoint union of the two vertex
sets. Exactly one new adjacency is added, between the two roots. This
definition is independent of edge signings. We connect adjacency to the
path model and show that the moves in `Shape` preserve adjacency in both
directions under an explicit bijection of vertices.
-/

namespace Spiro
open Paths

def root : (t : Tree) → Vertex t
  | .tip => ()
  | .join a _ => .inl (root a)

def Adj : (t : Tree) → Vertex t → Vertex t → Prop
  | .tip, _, _ => False
  | .join a _, .inl v, .inl w => Adj a v w
  | .join _ b, .inr v, .inr w => Adj b v w
  | .join a b, .inl v, .inr w => v = root a ∧ w = root b
  | .join a b, .inr v, .inl w => v = root b ∧ w = root a

theorem Adj.symm {t : Tree} {v w : Vertex t} (h : Adj t v w) : Adj t w v := by
  induction t with
  | tip => exact False.elim h
  | join a b ha hb =>
    cases v <;> cases w
    · exact ha h
    · exact And.symm h
    · exact And.symm h
    · exact hb h

theorem Adj.irrefl {t : Tree} (v : Vertex t) : ¬ Adj t v v := by
  induction t with
  | tip => exact id
  | join a b ha hb =>
    cases v with
    | inl v => exact ha v
    | inr v => exact hb v

theorem fromRoot_zero (t : Tree) (v : Vertex t) :
    (fromRoot t v).length = 0 ↔ v = root t := by
  induction t with
  | tip => cases v; simp [fromRoot, root]
  | join a b ha _ =>
    cases v with
    | inl v =>
      rw [fromRoot, List.length_map, ha, root]
      exact ⟨congrArg Sum.inl, Sum.inl.inj⟩
    | inr v => simp [fromRoot, root]

theorem adj_iff_route (t : Tree) (v w : Vertex t) :
    Adj t v w ↔ (route t v w).length = 1 := by
  induction t with
  | tip => simp [Adj, route]
  | join a b ha hb =>
    cases v with
    | inl v =>
      cases w with
      | inl w => rw [Adj, route, List.length_map, ha]
      | inr w =>
        rw [Adj, ← fromRoot_zero, ← fromRoot_zero, route]
        simp only [List.length_append, List.length_reverse, List.length_map, List.length_cons]
        omega
    | inr v =>
      cases w with
      | inr w => rw [Adj, route, List.length_map, hb]
      | inl w =>
        rw [Adj, ← fromRoot_zero, ← fromRoot_zero, route]
        simp only [List.length_append, List.length_reverse, List.length_map, List.length_cons]
        omega

def Isomorphic (t u : Tree) : Prop :=
  ∃ (f : Vertex t → Vertex u) (g : Vertex u → Vertex t),
    (∀ v, g (f v) = v) ∧ (∀ w, f (g w) = w) ∧
      ∀ v w, Adj t v w ↔ Adj u (f v) (f w)

/-- A graph isomorphism with a designated inverse. -/
private structure Iso (t u : Tree) where
  f : Vertex t → Vertex u
  g : Vertex u → Vertex t
  gf : ∀ v, g (f v) = v
  fg : ∀ w, f (g w) = w
  adj : ∀ v w, Adj t v w ↔ Adj u (f v) (f w)

private def Iso.refl (t : Tree) : Iso t t :=
  ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl⟩

private def Iso.symm {t u : Tree} (h : Iso t u) : Iso u t :=
  ⟨h.g, h.f, h.fg, h.gf, fun v w => by rw [h.adj, h.fg, h.fg]⟩

private def Iso.trans {t u v : Tree} (h : Iso t u) (k : Iso u v) : Iso t v :=
  ⟨fun x => k.f (h.f x), fun x => h.g (k.g x),
   fun x => by simp [k.gf, h.gf], fun x => by simp [h.fg, k.fg],
   fun x y => (h.adj x y).trans (k.adj _ _)⟩

private def Iso.reroot (a b : Tree) : Iso (a.join b) (b.join a) where
  f := Sum.swap
  g := Sum.swap
  gf := Sum.swap_swap
  fg := Sum.swap_swap
  adj := by intro v w; cases v <;> cases w <;> rfl

private def branches {α β γ : Type} : (α ⊕ β) ⊕ γ → (α ⊕ γ) ⊕ β
  | .inl (.inl v) => .inl (.inl v)
  | .inl (.inr v) => .inr v
  | .inr v => .inl (.inr v)

private theorem branches_twice {α β γ : Type} (v : (α ⊕ β) ⊕ γ) :
    branches (branches v) = v := by
  cases v with
  | inl v => cases v <;> rfl
  | inr => rfl

private def Iso.swap (a b c : Tree) : Iso ((a.join b).join c) ((a.join c).join b) where
  f := branches
  g := branches
  gf := branches_twice
  fg := branches_twice
  adj := by
    intro v w
    rcases v with (v | v) | v <;> rcases w with (w | w) | w <;>
      simp [Adj, branches, root] <;> grind

private def Iso.attach {a a' : Tree} (h : Iso a a') (hr : h.f (root a) = root a')
    (b : Tree) : Iso (a.join b) (a'.join b) where
  f := Sum.map h.f id
  g := Sum.map h.g id
  gf := by intro v; cases v <;> simp [h.gf]
  fg := by intro w; cases w <;> simp [h.fg]
  adj := by
    have eq (v : Vertex a) : v = root a ↔ h.f v = root a' :=
      ⟨fun e => e ▸ hr, fun e => by rw [← hr] at e; simpa [h.gf] using congrArg h.g e⟩
    intro v w
    cases v <;> cases w <;> simp [Adj, h.adj, eq]

private theorem Reorder.rooted {t u : Tree} (h : Reorder t u) :
    ∃ i : Iso t u, i.f (root t) = root u := by
  induction h with
  | refl t => exact ⟨.refl t,rfl⟩
  | symm _ ih =>
    obtain ⟨i,h⟩ := ih
    exact ⟨i.symm, by rw [← h]; exact i.gf _⟩
  | trans _ _ ih ik =>
    obtain ⟨i,h⟩ := ih
    obtain ⟨j,k⟩ := ik
    exact ⟨i.trans j, (congrArg j.f h).trans k⟩
  | swap a b c => exact ⟨.swap a b c,rfl⟩
  | congr b _ ih =>
    obtain ⟨i,h⟩ := ih
    exact ⟨i.attach h b, congrArg Sum.inl h⟩

private theorem Shape.iso_exists {t u : Tree} (h : Shape t u) : Nonempty (Iso t u) := by
  induction h with
  | reorder h => obtain ⟨i,_⟩ := h.rooted; exact ⟨i⟩
  | reroot a b => exact ⟨.reroot a b⟩
  | refl t => exact ⟨.refl t⟩
  | symm _ ih => obtain ⟨i⟩ := ih; exact ⟨i.symm⟩
  | trans _ _ ih ik => obtain ⟨i⟩ := ih; obtain ⟨j⟩ := ik; exact ⟨i.trans j⟩

theorem Shape.isomorphic {t u : Tree} (h : Shape t u) : Isomorphic t u := by
  obtain ⟨i⟩ := h.iso_exists
  exact ⟨i.f,i.g,i.gf,i.fg,i.adj⟩

end Spiro
