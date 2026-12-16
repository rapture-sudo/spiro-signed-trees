import Spiro.Isomorphism

/-!
# Walks in the encoded graph

A step must connect adjacent vertices and cross the cut of the named edge.
A walk is a sequence of such steps. A trail is a walk with no repeated
edge. The explicit route between two vertices is a trail, and any trail
between those vertices uses exactly the same edges. In particular the
graph is connected and has no nonempty closed trail. The weight computed
in `Spiro.Paths` agrees with the absolute signed sum along any such trail.
-/

namespace Spiro
open Paths

inductive Walk (t : Tree) : Vertex t → Vertex t → List (Edge t) → Prop where
  | nil (v : Vertex t) : Walk t v v []
  | cons {v u w : Vertex t} {e : Edge t} {es : List (Edge t)} :
      Adj t v u → side t e v ≠ side t e u → Walk t u w es → Walk t v w (e :: es)

theorem Walk.append {t : Tree} {v u w : Vertex t} {es fs : List (Edge t)}
    (h : Walk t v u es) (k : Walk t u w fs) : Walk t v w (es ++ fs) := by
  induction h with
  | nil => exact k
  | cons ha hs _ ih => exact .cons ha hs (ih k)

theorem Walk.reverse {t : Tree} {v w : Vertex t} {es : List (Edge t)}
    (h : Walk t v w es) : Walk t w v es.reverse := by
  induction h with
  | nil => exact .nil _
  | cons ha hs _ ih =>
    rw [List.reverse_cons]
    exact ih.append (.cons ha.symm (Ne.symm hs) (.nil _))

theorem Walk.toLeft {a : Tree} (b : Tree) {v w : Vertex a} {es : List (Edge a)}
    (h : Walk a v w es) : Walk (a.join b) (.inl v) (.inl w) (es.map left) := by
  induction h with
  | nil => exact .nil _
  | @cons _ u _ _ _ ha hs _ ih => exact Walk.cons (t := a.join b) (u := Sum.inl u) ha hs ih

theorem Walk.toRight (a : Tree) {b : Tree} {v w : Vertex b} {es : List (Edge b)}
    (h : Walk b v w es) : Walk (a.join b) (.inr v) (.inr w) (es.map right) := by
  induction h with
  | nil => exact .nil _
  | @cons _ u _ _ _ ha hs _ ih => exact Walk.cons (t := a.join b) (u := Sum.inr u) ha hs ih

theorem fromRoot_walk (t : Tree) (v : Vertex t) : Walk t (root t) v (fromRoot t v) := by
  induction t with
  | tip => cases v; exact .nil _
  | join a b ha hb =>
    cases v with
    | inl v => exact (ha v).toLeft b
    | inr v =>
      rw [root, fromRoot]
      exact Walk.cons (t := a.join b) (u := Sum.inr (root b)) ⟨rfl,rfl⟩ (by simp [side]) ((hb v).toRight a)

private theorem crossing (a b : Tree) (v : Vertex a) (w : Vertex b) :
    Walk (a.join b) (.inl v) (.inr w) (route (a.join b) (.inl v) (.inr w)) := by
  rw [route]
  exact ((fromRoot_walk a v).toLeft b).reverse.append
    (fromRoot_walk (a.join b) (.inr w))

theorem route_walk (t : Tree) (v w : Vertex t) : Walk t v w (route t v w) := by
  induction t with
  | tip => cases v; cases w; exact .nil _
  | join a b ha hb =>
    cases v with
    | inl v =>
      cases w with
      | inl w => exact (ha v w).toLeft b
      | inr w => exact crossing a b v w
    | inr v =>
      cases w with
      | inr w => exact (hb v w).toRight a
      | inl w =>
        rw [← route_reverse]
        exact (crossing a b w v).reverse

theorem route_trail (t : Tree) (v w : Vertex t) :
    Walk t v w (route t v w) ∧ (route t v w).Nodup :=
  ⟨route_walk t v w,route_nodup t v w⟩

theorem step_iff {t : Tree} {v w : Vertex t} {e : Edge t} :
    (Adj t v w ∧ side t e v ≠ side t e w) ↔ route t v w = [e] := by
  rw [adj_iff_route, ← route_mem, List.length_eq_one_iff]
  constructor
  · rintro ⟨⟨a,h⟩,hm⟩
    rw [h, List.mem_singleton] at hm
    rw [h,hm]
  · intro h
    exact ⟨⟨e,h⟩,by simp [h]⟩

theorem Walk.mem_iff {t : Tree} {v w : Vertex t} {es : List (Edge t)}
    (h : Walk t v w es) (hd : es.Nodup) (e : Edge t) :
    e ∈ es ↔ side t e v ≠ side t e w := by
  induction h with
  | nil => simp
  | @cons v u w f fs ha hs _ ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
    rw [List.mem_cons, ih ht]
    have hr := step_iff.mp ⟨ha,hs⟩
    have he : e = f ↔ side t e v ≠ side t e u := by
      rw [← route_mem, hr, List.mem_singleton]
    by_cases eq : e = f
    · subst e
      have hside : side t f u = side t f w := by
        apply Classical.byContradiction
        intro hn'
        exact hn ((ih ht).mpr hn')
      simp [← hside, hs]
    · have hside : side t e v = side t e u := by
        apply Classical.byContradiction
        intro hn'
        exact eq (he.mpr hn')
      simp [eq, hside]

theorem Walk.closed {t : Tree} {v : Vertex t} {es : List (Edge t)}
    (h : Walk t v v es) (hd : es.Nodup) : es = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  exact (h.mem_iff hd e).mp he rfl

theorem Walk.perm_of_nodup {α : Type} {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hm : ∀ e, e ∈ xs ↔ e ∈ ys) :
    xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    have : ys = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun e he => List.not_mem_nil ((hm e).mpr he))
    rw [this]
  | cons a xs ih =>
    obtain ⟨l,r,rfl⟩ := List.append_of_mem ((hm a).mp (by simp))
    have hp : (l ++ a :: r).Perm (a :: (l ++ r)) := List.perm_middle
    obtain ⟨ha,hxs⟩ := List.nodup_cons.mp hx
    obtain ⟨hb,hys⟩ := List.nodup_cons.mp (hp.nodup_iff.mp hy)
    refine (List.Perm.cons a (ih hxs hys ?_)).trans hp.symm
    intro e
    by_cases h : e = a
    · subst e; simp only [ha,hb]
    · have he := (hm e).trans hp.mem_iff
      simpa only [List.mem_cons, h, false_or] using he

theorem Walk.perm_route {t : Tree} {v w : Vertex t} {es : List (Edge t)}
    (h : Walk t v w es) (hd : es.Nodup) : es.Perm (route t v w) := by
  apply Walk.perm_of_nodup hd (route_nodup t v w)
  intro e
  rw [h.mem_iff hd, route_mem]

theorem Walk.perm_sum {xs ys : List Int} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih ik => exact ih.trans ik

theorem Walk.weight_eq {t : Tree} {v w : Vertex t} {es : List (Edge t)}
    (h : Walk t v w es) (hd : es.Nodup) (f : Signing t) :
    absI (es.map (value t f)).sum = weight t f v w :=
  congrArg absI (Walk.perm_sum ((h.perm_route hd).map (value t f)))

end Spiro
