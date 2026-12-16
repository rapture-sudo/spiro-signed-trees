import Spiro.Graph

/-!
# Every tree code defines a connected acyclic graph

A partition without a crossing edge is constant along all edges and
therefore agrees with the root everywhere. For an edge inside either
subtree, extend the witnessing partition by assigning the rest of the
tree to the side of its attachment. For the joining edge the two
subtrees themselves give the required partition.
-/
namespace Spiro.Graph
open Spiro.Paths

private theorem color_constant (t : Tree) (P : Vertex t → Prop)
    (h : ∀ u v, Adj t u v → P u → P v) (x : Vertex t) : P x ↔ P (root t) := by
  induction t with
  | tip => cases x; rfl
  | join a b ha hb =>
    have hroot : Adj (a.join b) (.inl (root a)) (.inr (root b)) := ⟨rfl,rfl⟩
    cases x with
    | inl x => exact ha (fun u => P (.inl u)) (fun _ _ he => h _ _ he) x
    | inr x =>
      have hb' := hb (fun u => P (.inr u)) (fun u v he => h (.inr u) (.inr v) he) x
      exact hb'.trans ⟨h _ _ hroot.symm, h _ _ hroot⟩

theorem code_connected (t : Tree) : Connected (vertices t) (Adj t) := by
  intro P x y _ _ hx hy
  apply Classical.byContradiction
  intro hn
  have h (u v : Vertex t) (he : Adj t u v) (hu : P u) : P v :=
    Classical.byContradiction fun hv =>
      hn ⟨u, vertices_complete _ _, v, vertices_complete _ _, hu, hv, he⟩
  exact hy ((color_constant t P h y).mpr ((color_constant t P h x).mp hx))

theorem code_acyclic (t : Tree) : Acyclic (vertices t) (Adj t) := by
  induction t with
  | tip => intro u _ v _ h; exact False.elim h
  | join a b ha hb =>
    intro x _ y _ h
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        obtain ⟨P,hx,hy,hbri⟩ := ha x (vertices_complete _ _) y (vertices_complete _ _) h
        refine ⟨Sum.elim P (fun _ => P (root a)), hx, hy, ?_⟩
        intro u _ v _ hu hv he
        cases u with
        | inl u =>
          cases v with
          | inl v =>
            obtain ⟨hu',hv'⟩ := hbri u (vertices_complete _ _) v (vertices_complete _ _) hu hv he
            exact ⟨congrArg Sum.inl hu', congrArg Sum.inl hv'⟩
          | inr v =>
            have hu' : u = root a := he.1
            subst u
            exact False.elim (hv hu)
        | inr u =>
          cases v with
          | inl v =>
            have hv' : v = root a := he.2
            subst v
            exact False.elim (hv hu)
          | inr v => exact False.elim (hv hu)
      | inr y =>
        obtain ⟨hx,hy⟩ := (show x = root a ∧ y = root b from h)
        subst x
        subst y
        refine ⟨Sum.elim (fun _ => True) (fun _ => False), trivial, id, ?_⟩
        intro u _ v _ hu hv he
        cases u <;> cases v <;> simp [Adj] at hu hv he ⊢
        exact ⟨congrArg Sum.inl he.1, congrArg Sum.inr he.2⟩
    | inr x =>
      cases y with
      | inr y =>
        obtain ⟨P,hx,hy,hbri⟩ := hb x (vertices_complete _ _) y (vertices_complete _ _) h
        refine ⟨Sum.elim (fun _ => P (root b)) P, hx, hy, ?_⟩
        intro u _ v _ hu hv he
        cases u with
        | inr u =>
          cases v with
          | inr v =>
            obtain ⟨hu',hv'⟩ := hbri u (vertices_complete _ _) v (vertices_complete _ _) hu hv he
            exact ⟨congrArg Sum.inr hu', congrArg Sum.inr hv'⟩
          | inl v =>
            have hu' : u = root b := he.1
            subst u
            exact False.elim (hv hu)
        | inl u =>
          cases v with
          | inr v =>
            have hv' : v = root b := he.2
            subst v
            exact False.elim (hv hu)
          | inl v => exact False.elim (hv hu)
      | inl y =>
        obtain ⟨hx,hy⟩ := (show x = root b ∧ y = root a from h)
        subst x
        subst y
        refine ⟨Sum.elim (fun _ => False) (fun _ => True), trivial, id, ?_⟩
        intro u _ v _ hu hv he
        cases u <;> cases v <;> simp [Adj] at hu hv he ⊢
        exact ⟨congrArg Sum.inr he.1, congrArg Sum.inl he.2⟩

end Spiro.Graph
