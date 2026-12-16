import Spiro.Edges

/-!
# Independence of the representation

Send each edge to the unique edge joining the images of its endpoints.
An injective adjacency-preserving map sends trails to trails. Under a
vertex bijection the two enumerations differ only by a permutation,
so pulling back the edge signs preserves the full ordered double sum.
-/
namespace Spiro
open Paths

private structure Emb (t u : Tree) where
  f : Vertex t → Vertex u
  inj : ∀ a b, f a = f b → a = b
  adj : ∀ a b, Adj t a b → Adj u (f a) (f b)

namespace Emb
variable {t u : Tree} (i : Emb t u)

private noncomputable def push (e : Edge t) : Edge u :=
  Classical.choose (edge_of_adj (i.adj _ _ (endpoints_adj t e)))

private theorem push_endpoints (e : Edge t) :
    route u (i.f (endpoints t e).1) (i.f (endpoints t e).2) = [i.push e] :=
  (Classical.choose_spec (edge_of_adj (i.adj _ _ (endpoints_adj t e)))).1

private theorem push_step {a b : Vertex t} {e : Edge t} (h : route t a b = [e]) :
    route u (i.f a) (i.f b) = [i.push e] := by
  have he := i.push_endpoints e
  rcases endpoints_unique h with h|h
  · rw [h] at he
    exact he
  · rw [h] at he
    rw [← route_reverse, he]
    rfl

private theorem push_inj (e f : Edge t) (h : i.push e = i.push f) : e = f := by
  have he := i.push_endpoints e
  rw [h] at he
  have hx := endpoints_unique he
  have hy := endpoints_unique (i.push_endpoints f)
  let a := (endpoints t e).1
  let b := (endpoints t e).2
  let c := (endpoints t f).1
  let d := (endpoints t f).2
  have hh : (i.f a = i.f c ∧ i.f b = i.f d) ∨ (i.f a = i.f d ∧ i.f b = i.f c) := by
    unfold a b c d
    grind
  have h₁ : route t a b = [e] := route_endpoints t e
  have h₂ : route t c d = [f] := route_endpoints t f
  rcases hh with ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩
  · rw [i.inj _ _ h₃, i.inj _ _ h₄, h₂] at h₁
    exact (List.cons.inj h₁).1.symm
  · rw [i.inj _ _ h₃, i.inj _ _ h₄, ← route_reverse, h₂] at h₁
    exact (List.cons.inj h₁).1.symm

private theorem push_walk {a b : Vertex t} {es : List (Edge t)} (h : Walk t a b es) :
    Walk u (i.f a) (i.f b) (es.map i.push) := by
  induction h with
  | nil => exact .nil _
  | @cons a c b e es ha hs _ ih =>
    have hh := step_iff.mpr (i.push_step (step_iff.mp ⟨ha,hs⟩))
    exact .cons hh.1 hh.2 ih

private theorem dist_pull (s : Edge u → Bool) (a b : Vertex t) :
    dist t (s ∘ i.push) a b = dist u s (i.f a) (i.f b) := by
  have hw := i.push_walk (route_walk t a b)
  have hd : ((route t a b).map i.push).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact List.Pairwise.imp (fun hn h => hn (i.push_inj _ _ h)) (route_nodup t a b)
  rw [dist_trail hw hd s, List.map_map]
  rfl

private theorem perm_vertices (hs : ∀ b, ∃ a, i.f a = b) :
    ((vertices t).map i.f).Perm (vertices u) := by
  apply Walk.perm_of_nodup _ (vertices_nodup u)
  · intro b
    obtain ⟨a,rfl⟩ := hs b
    exact ⟨fun _ => vertices_complete _ _,fun _ => List.mem_map_of_mem (vertices_complete _ a)⟩
  · rw [List.Nodup, List.pairwise_map]
    exact List.Pairwise.imp (fun hn h => hn (i.inj _ _ h)) (vertices_nodup t)

private theorem wiener_pull (hs : ∀ b, ∃ a, i.f a = b) (s : Edge u → Bool) :
    wiener t (s ∘ i.push) = wiener u s := by
  have hp := i.perm_vertices hs
  have row_eq (a : Vertex t) :
      ((vertices t).map (dist t (s ∘ i.push) a)).sum =
      ((vertices u).map (dist u s (i.f a))).sum := by
    rw [← Walk.perm_sum (hp.map (dist u s (i.f a))), List.map_map]
    exact congrArg List.sum (congrArg (fun f => (vertices t).map f) (funext (i.dist_pull s a)))
  have he : 2 * wiener t (s ∘ i.push) = 2 * wiener u s := by
    rw [twice_wiener, twice_wiener,
      ← Walk.perm_sum (hp.map (fun b => ((vertices u).map (dist u s b)).sum)), List.map_map]
    exact congrArg List.sum (congrArg (fun f => (vertices t).map f) (funext row_eq))
  omega

end Emb

theorem Isomorphic.wiener_pull {t u : Tree} (hi : Isomorphic t u) (s : Edge u → Bool) :
    ∃ r : Edge t → Bool, wiener t r = wiener u s := by
  obtain ⟨f,g,hgf,hfg,ha⟩ := hi
  let i : Emb t u := ⟨f, fun a b h => by simpa [hgf] using congrArg g h,
    fun a b => (ha a b).mp⟩
  exact ⟨s ∘ i.push, i.wiener_pull (fun b => ⟨g b,hfg b⟩) s⟩

theorem Isomorphic.symm {t u : Tree} (hi : Isomorphic t u) : Isomorphic u t := by
  obtain ⟨f,g,hgf,hfg,ha⟩ := hi
  exact ⟨g,f,hfg,hgf,fun a b => by rw [ha,hfg,hfg]⟩

private theorem Isomorphic.Wstar_le {t u : Tree} (hi : Isomorphic t u) : Wstar t ≤ Wstar u := by
  obtain ⟨s,hs⟩ := (Wstar_edge_minimum u).2
  obtain ⟨r,hr⟩ := hi.wiener_pull s
  rw [← hs, ← hr]
  exact (Wstar_edge_minimum t).1 r

theorem Isomorphic.Wstar_eq {t u : Tree} (hi : Isomorphic t u) : Wstar t = Wstar u :=
  Int.le_antisymm hi.Wstar_le hi.symm.Wstar_le

end Spiro
