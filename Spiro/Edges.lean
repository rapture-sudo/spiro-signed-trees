import Spiro.Walks
import Spiro.Minimum

/-!
# Edge incidence and the ordered-pair definition

Every indexed edge gives exactly one unordered adjacent pair, and every
adjacent pair comes from exactly one indexed edge. Distances can be read
off any trail. Twice the cost is the ordered double sum of these
distances, including the zero diagonal.
-/

namespace Spiro.Paths

def endpoints : (t : Tree) → Edge t → Vertex t × Vertex t
  | .tip, e => nomatch e
  | .join a b, none => (.inl (root a), .inr (root b))
  | .join a _, some (.inl e) => (endpoints a e).map Sum.inl Sum.inl
  | .join _ b, some (.inr e) => (endpoints b e).map Sum.inr Sum.inr

private theorem root_empty (t : Tree) : fromRoot t (root t) = [] :=
  List.length_eq_zero_iff.mp ((fromRoot_zero _ _).mpr rfl)

theorem route_endpoints (t : Tree) (e : Edge t) :
    route t (endpoints t e).1 (endpoints t e).2 = [e] := by
  induction t with
  | tip => cases e
  | join a b ha hb =>
    rcases e with _ | (e|e)
    · simp [endpoints, route, root_empty]
    · simp [endpoints, route, ha, left]
    · simp [endpoints, route, hb, right]

theorem endpoints_adj (t : Tree) (e : Edge t) :
    Adj t (endpoints t e).1 (endpoints t e).2 :=
  (step_iff.mpr (route_endpoints t e)).1

private theorem mapped_one {α β : Type} {f : α → β} {l : List α} {e : β}
    (h : l.map f = [e]) : ∃ a, l = [a] ∧ f a = e := by
  have h1 := congrArg List.length h
  rw [List.length_map, List.length_singleton, List.length_eq_one_iff] at h1
  obtain ⟨a,he⟩ := h1
  exact ⟨a,he,by simpa [he] using h⟩

/-- Traversing a named edge determines both endpoints up to exchange. -/
theorem endpoints_unique {t : Tree} {v w : Vertex t} {e : Edge t}
    (hr : route t v w = [e]) : endpoints t e = (v,w) ∨ endpoints t e = (w,v) := by
  have hadj := (step_iff.mpr hr).1
  induction t with
  | tip => cases e
  | join a b ha hb =>
    cases v with
    | inl v =>
      cases w with
      | inl w =>
        rw [route] at hr
        obtain ⟨f,hf,rfl⟩ := mapped_one hr
        rcases ha hf hadj with h | h
        · exact .inl (congrArg (Prod.map Sum.inl Sum.inl) h)
        · exact .inr (congrArg (Prod.map Sum.inl Sum.inl) h)
      | inr w =>
        rw [Adj] at hadj
        obtain ⟨rfl,rfl⟩ := hadj
        simp [route, root_empty] at hr
        rw [← hr]
        exact .inl rfl
    | inr v =>
      cases w with
      | inr w =>
        rw [route] at hr
        obtain ⟨f,hf,rfl⟩ := mapped_one hr
        rcases hb hf hadj with h | h
        · exact .inl (congrArg (Prod.map Sum.inr Sum.inr) h)
        · exact .inr (congrArg (Prod.map Sum.inr Sum.inr) h)
      | inl w =>
        rw [Adj] at hadj
        obtain ⟨rfl,rfl⟩ := hadj
        simp [route, root_empty] at hr
        rw [← hr]
        exact .inr rfl

theorem edge_of_adj {t : Tree} {v w : Vertex t} (h : Adj t v w) :
    ∃ e : Edge t, route t v w = [e] ∧ ∀ f : Edge t, route t v w = [f] → e = f := by
  obtain ⟨e,he⟩ := List.length_eq_one_iff.mp ((adj_iff_route t v w).mp h)
  exact ⟨e,he,fun f hf => by simpa using he.symm.trans hf⟩

def dist (t : Tree) (f : Edge t → Bool) (v w : Vertex t) : Int :=
  absI (((route t v w).map (fun e => sign (f e))).sum)

private theorem dist_weight (t : Tree) (f : Edge t → Bool) (v w : Vertex t) :
    dist t f v w = weight t (ofEdges t f) v w := by
  have hv : value t (ofEdges t f) = (fun e => sign (f e)) := funext (value_ofEdges t f)
  rw [dist, weight, hv]

theorem dist_trail {t : Tree} {v w : Vertex t} {es : List (Edge t)}
    (h : Walk t v w es) (hd : es.Nodup) (f : Edge t → Bool) :
    dist t f v w = absI ((es.map (fun e => sign (f e))).sum) := by
  have hv : value t (ofEdges t f) = (fun e => sign (f e)) := funext (value_ofEdges t f)
  rw [dist_weight, ← h.weight_eq hd, hv]

theorem dist_symm (t : Tree) (f : Edge t → Bool) (v w : Vertex t) :
    dist t f v w = dist t f w v := by
  rw [dist_weight, dist_weight, weight_symm]

theorem dist_self (t : Tree) (f : Edge t → Bool) (v : Vertex t) :
    dist t f v v = 0 := by
  rw [dist, route_self]
  rfl

private theorem outer_cons {α : Type} (d : α → α → Int) (hs : ∀ a b, d a b = d b a)
    (x : α) (xs ys : List α) :
    (xs.map (fun y => ((x :: ys).map (d y)).sum)).sum =
      (xs.map (d x)).sum + (xs.map (fun y => (ys.map (d y)).sum)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, hs a x]
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem twice_pairs {α : Type} (d : α → α → Int) (hs : ∀ a b, d a b = d b a)
    (hz : ∀ a, d a a = 0) (xs : List α) :
    2 * pairSum d xs = (xs.map (fun y => (xs.map (d y)).sum)).sum := by
  induction xs with
  | nil => simp [pairSum]
  | cons a xs ih =>
    rw [pairSum, List.map_cons, List.sum_cons, outer_cons d hs, List.map_cons, List.sum_cons, hz]
    omega

theorem twice_wiener (t : Tree) (f : Edge t → Bool) :
    2 * wiener t f = ((vertices t).map
      (fun v => ((vertices t).map (dist t f v)).sum)).sum :=
  twice_pairs (dist t f) (dist_symm t f) (dist_self t f) (vertices t)

end Spiro.Paths
