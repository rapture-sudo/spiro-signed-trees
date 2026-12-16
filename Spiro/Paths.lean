import Spiro.Trees

/-!
Enumerate the vertices once, then take every vertex against the tail of
the enumeration. Each path is an explicit list of edges. A route from
one side of a join to the other runs back to the first root, traverses
the new edge, and runs out from the second root. Reversal never changes
an edge's sign. The theorem `cost_eq_pairs` connects these definitions to
the more efficient recursion in `Spiro.Trees`.
-/

namespace Spiro.Paths

def Vertex : Tree → Type
  | .tip => Unit
  | .join a b => Sum (Vertex a) (Vertex b)

def Edge : Tree → Type
  | .tip => Empty
  | .join a b => Option (Sum (Edge a) (Edge b))

def vertices : (t : Tree) → List (Vertex t)
  | .tip => [()]
  | .join a b => (vertices a).map Sum.inl ++ (vertices b).map Sum.inr

theorem vertices_complete (t : Tree) (v : Vertex t) : v ∈ vertices t := by
  induction t with
  | tip => cases v; simp [vertices]
  | join a b ha hb =>
    cases v with
    | inl v => exact List.mem_append_left _ (List.mem_map_of_mem (ha v))
    | inr v => exact List.mem_append_right _ (List.mem_map_of_mem (hb v))

theorem vertices_nodup (t : Tree) : (vertices t).Nodup := by
  induction t with
  | tip => simp [vertices]
  | join a b ha hb =>
    rw [vertices, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.Nodup, List.pairwise_map]
      exact List.Pairwise.imp (fun h e => h (Sum.inl.inj e)) ha
    · rw [List.Nodup, List.pairwise_map]
      exact List.Pairwise.imp (fun h e => h (Sum.inr.inj e)) hb
    · intro x hx y hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      simp

theorem vertices_length (t : Tree) : (vertices t).length = t.size := by
  induction t <;> simp_all [vertices, Tree.size]

def left {α β : Type} (e : α) : Option (Sum α β) := some (.inl e)
def right {α β : Type} (e : β) : Option (Sum α β) := some (.inr e)

def fromRoot : (t : Tree) → Vertex t → List (Edge t)
  | .tip, _ => []
  | .join a _, .inl v => (fromRoot a v).map left
  | .join _ b, .inr v => none :: (fromRoot b v).map right

def route : (t : Tree) → Vertex t → Vertex t → List (Edge t)
  | .tip, _, _ => []
  | .join a _, .inl v, .inl w => (route a v w).map left
  | .join _ b, .inr v, .inr w => (route b v w).map right
  | .join a b, .inl v, .inr w =>
      ((fromRoot a v).map left).reverse ++ (none :: (fromRoot b w).map right)
  | .join a b, .inr v, .inl w =>
      ((fromRoot b v).map right).reverse ++ (none :: (fromRoot a w).map left)

def value : (t : Tree) → Signing t → Edge t → Int
  | .tip, _, e => nomatch e
  | .join _ _, (_,s,_), none => sign s
  | .join a _, (l,_,_), some (.inl e) => value a l e
  | .join _ b, (_,_,r), some (.inr e) => value b r e

theorem route_self (t : Tree) (v : Vertex t) : route t v v = [] := by
  induction t with
  | tip => rfl
  | join a b ha hb => cases v <;> simp [route, ha, hb]

theorem route_reverse (t : Tree) (v w : Vertex t) :
    (route t v w).reverse = route t w v := by
  induction t with
  | tip => rfl
  | join a b ha hb =>
    cases v <;> cases w <;> simp [route, ← List.map_reverse, ha, hb]

private theorem sum_append (xs ys : List Int) :
    (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs <;> simp_all [Int.add_assoc]

private theorem sum_reverse (xs : List Int) : xs.reverse.sum = xs.sum := by
  induction xs <;> simp_all [sum_append, Int.add_comm]

def weight (t : Tree) (f : Signing t) (v w : Vertex t) : Int :=
  absI (((route t v w).map (value t f)).sum)

def height (t : Tree) (f : Signing t) (v : Vertex t) : Int :=
  ((fromRoot t v).map (value t f)).sum

theorem paths_eq (t : Tree) (f : Signing t) :
    paths t f = (vertices t).map (height t f) := by
  induction t with
  | tip => simp [paths, vertices, height, fromRoot]
  | join a b ha hb =>
    obtain ⟨l,s,r⟩ := f
    simp [paths, ha, hb, vertices, height, Function.comp_def, fromRoot, left, right, value]

theorem weight_symm (t : Tree) (f : Signing t) (v w : Vertex t) :
    weight t f v w = weight t f w v := by
  simp [weight, ← route_reverse t v w, List.map_reverse, sum_reverse]

theorem weight_cross {a b : Tree} (l : Signing a) (s : Bool) (r : Signing b)
    (v : Vertex a) (w : Vertex b) :
    weight (.join a b) (l,s,r) (.inl v) (.inr w) =
      absI (height a l v + sign s + height b r w) := by
  simp [weight, route, List.map_reverse, sum_reverse, sum_append,
    left, right, Function.comp_def, value, height, Int.add_assoc]

theorem weight_left {a b : Tree} (l : Signing a) (s : Bool) (r : Signing b)
    (v w : Vertex a) :
    weight (.join a b) (l,s,r) (.inl v) (.inl w) = weight a l v w := by
  simp [weight, route, Function.comp_def, left, value]

theorem weight_right {a b : Tree} (l : Signing a) (s : Bool) (r : Signing b)
    (v w : Vertex b) :
    weight (.join a b) (l,s,r) (.inr v) (.inr w) = weight b r v w := by
  simp [weight, route, Function.comp_def, right, value]

/-- Sum over all positions i < j of the list. -/
def pairSum {α : Type} (f : α → α → Int) : List α → Int
  | [] => 0
  | x :: xs => (xs.map (f x)).sum + pairSum f xs

theorem pairSum_map {α β : Type} (f : β → β → Int) (g : α → β) (xs : List α) :
    pairSum f (xs.map g) = pairSum (fun x y => f (g x) (g y)) xs := by
  induction xs <;> simp_all [pairSum, Function.comp_def]

theorem pairSum_append {α : Type} (f : α → α → Int) (xs ys : List α) :
    pairSum f (xs ++ ys) = pairSum f xs + pairSum f ys +
      (xs.map (fun x => (ys.map (f x)).sum)).sum := by
  induction xs with
  | nil => simp [pairSum]
  | cons x xs ih => simp [pairSum, ih, sum_append]; omega

private theorem row_eq (z : Int) (xs : List Int) :
    row z xs = (xs.map fun b => absI (z + b)).sum := by
  induction xs <;> simp_all [row]

private theorem across_eq (s : Int) (xs ys : List Int) :
    across s xs ys =
      (xs.map fun x => (ys.map (fun y => absI (x+s+y))).sum).sum := by
  induction xs <;> simp_all [across, row_eq]

/-- Each unordered pair contributes the absolute value of the signed sum
on its path. The enumeration has no repetitions and exhausts the vertices
by `vertices_nodup` and `vertices_complete`. -/
theorem cost_eq_pairs (t : Tree) (f : Signing t) :
    cost t f = pairSum (weight t f) (vertices t) := by
  induction t with
  | tip => simp [cost, vertices, pairSum]
  | join a b ha hb =>
    obtain ⟨l,s,r⟩ := f
    rw [cost, ha, hb, vertices, pairSum_append, pairSum_map, pairSum_map]
    simp [across_eq, paths_eq, Function.comp_def, weight_left, weight_right, weight_cross]

/-- True on the side of an edge away from the retained root. -/
def side : (t : Tree) → Edge t → Vertex t → Bool
  | .tip, e, _ => nomatch e
  | .join _ _, none, .inl _ => false
  | .join _ _, none, .inr _ => true
  | .join a _, some (.inl e), .inl v => side a e v
  | .join _ b, some (.inr e), .inr v => side b e v
  | .join _ _, some (.inl _), .inr _ => false
  | .join _ _, some (.inr _), .inl _ => false

theorem fromRoot_mem (t : Tree) (e : Edge t) (v : Vertex t) :
    e ∈ fromRoot t v ↔ side t e v = true := by
  induction t with
  | tip => cases e
  | join a b ha hb =>
    cases e with
    | none => cases v <;> simp [fromRoot, side, left, right]
    | some e => cases e <;> cases v <;> simp [fromRoot, side, left, right, ha, hb] <;> grind

/-- A route uses exactly the edges whose cut separates its endpoints. -/
theorem route_mem (t : Tree) (e : Edge t) (v w : Vertex t) :
    e ∈ route t v w ↔ side t e v ≠ side t e w := by
  induction t with
  | tip => cases e
  | join a b ha hb =>
    cases e with
    | none => cases v <;> cases w <;> simp [route, side, left, right]
    | some e =>
      cases e <;> cases v <;> cases w <;>
        simp [route, side, left, right, ha, hb, fromRoot_mem] <;> grind

private theorem nodup_left {α β : Type} {xs : List α} (h : xs.Nodup) :
    (xs.map (left (β := β))).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact List.Pairwise.imp (fun hn e => hn (Sum.inl.inj (Option.some.inj e))) h

private theorem nodup_right {α β : Type} {xs : List β} (h : xs.Nodup) :
    (xs.map (right (α := α))).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact List.Pairwise.imp (fun hn e => hn (Sum.inr.inj (Option.some.inj e))) h

theorem fromRoot_nodup (t : Tree) (v : Vertex t) : (fromRoot t v).Nodup := by
  induction t with
  | tip => simp [fromRoot]
  | join a b ha hb =>
    cases v with
    | inl v => exact nodup_left (ha v)
    | inr v =>
      rw [fromRoot, List.nodup_cons]
      exact ⟨by simp [right], nodup_right (hb v)⟩

private theorem cross_nodup (a b : Tree) (v : Vertex a) (w : Vertex b) :
    (route (.join a b) (.inl v) (.inr w)).Nodup := by
  rw [route, List.nodup_append, (List.reverse_perm _).nodup_iff, List.nodup_cons]
  refine ⟨nodup_left (fromRoot_nodup a v), ⟨by simp [right], nodup_right (fromRoot_nodup b w)⟩, ?_⟩
  simp [left, right]; grind

theorem route_nodup (t : Tree) (v w : Vertex t) : (route t v w).Nodup := by
  induction t with
  | tip => simp [route]
  | join a b ha hb =>
    cases v with
    | inl v =>
      cases w with
      | inl w => exact nodup_left (ha v w)
      | inr w => exact cross_nodup a b v w
    | inr v =>
      cases w with
      | inr w => exact nodup_right (hb v w)
      | inl w =>
        rw [← route_reverse, (List.reverse_perm _).nodup_iff]
        exact cross_nodup a b w v

end Spiro.Paths
