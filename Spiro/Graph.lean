import Spiro.Isomorphism

/-!
# From a finite simple graph to a tree code

Connectivity is the cut criterion. Acyclicity is expressed as the
bridge criterion: each edge is the only edge crossing some partition.
Vertex labels have arbitrary type. The graph is restricted to the listed
vertices, with each vertex listed once.
-/
namespace Spiro.Graph
open Spiro.Paths
variable {α : Type}

/-- Every partition with both parts occupied has a crossing edge. -/
def Connected (V : List α) (E : α → α → Prop) : Prop :=
  ∀ (P : α → Prop) (x y : α), x ∈ V → y ∈ V → P x → ¬ P y →
    ∃ u ∈ V, ∃ v ∈ V, P u ∧ ¬ P v ∧ E u v

/-- The edge xy is the only possible edge from P to its complement. -/
def Bridge (V : List α) (E : α → α → Prop) (x y : α) (P : α → Prop) : Prop :=
  P x ∧ ¬ P y ∧
    ∀ u ∈ V, ∀ v ∈ V, P u → ¬ P v → E u v → u = x ∧ v = y

/-- Each edge is a bridge. -/
def Acyclic (V : List α) (E : α → α → Prop) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, E x y → ∃ P : α → Prop, Bridge V E x y P

private noncomputable def part (V : List α) (P : α → Prop) : List α := by
  classical
  exact V.filter (fun v => decide (P v))

private theorem mem_part {V : List α} {P : α → Prop} {x : α} :
    x ∈ part V P ↔ x ∈ V ∧ P x := by
  classical
  simp [part]

private theorem part_nodup {V : List α} (P : α → Prop) (h : V.Nodup) :
    (part V P).Nodup :=
  List.Nodup.sublist List.filter_sublist h

private theorem part_length (V : List α) (P : α → Prop) :
    (part V P).length + (part V (fun u => ¬ P u)).length = V.length := by
  classical
  induction V with
  | nil => simp [part]
  | cons a V ih =>
    unfold part at *
    simp at ih
    by_cases h : P a <;> simp [h] <;> omega

private theorem reverse_bridge {V : List α} {E : α → α → Prop} {x y : α}
    {P : α → Prop} (hs : ∀ u v, E u v → E v u) (h : Bridge V E x y P) :
    Bridge V E y x (fun u => ¬ P u) := by
  refine ⟨h.2.1, fun hn => hn h.1, ?_⟩
  intro u hu v hv hnu hnnv he
  exact (h.2.2 v hv u hu (Classical.byContradiction hnnv) hnu (hs _ _ he)).symm

private theorem part_acyclic {V : List α} {E : α → α → Prop} (P : α → Prop)
    (h : Acyclic V E) : Acyclic (part V P) E := by
  intro x hx y hy he
  obtain ⟨Q,hx',hy',hb⟩ := h x (mem_part.mp hx).1 y (mem_part.mp hy).1 he
  exact ⟨Q, hx', hy', fun u hu v hv => hb u (mem_part.mp hu).1 v (mem_part.mp hv).1⟩

/-- For a cut inside P, place the entire other side in the same class
as the endpoint x of the bridge. A crossing edge must lie inside P. -/
private theorem part_connected {V : List α} {E : α → α → Prop} {x y : α}
    {P : α → Prop} (hc : Connected V E) (hs : ∀ u v, E u v → E v u)
    (h : Bridge V E x y P) : Connected (part V P) E := by
  classical
  intro Q a b ha hb hqa hqb
  obtain ⟨ha,hpa⟩ := mem_part.mp ha
  obtain ⟨hb,hpb⟩ := mem_part.mp hb
  let R := fun u => if P u then Q u else Q x
  obtain ⟨u,hu,v,hv,hru,hrv,he⟩ :=
    hc R a b ha hb (by simpa [R,hpa]) (by simpa [R,hpb])
  by_cases hpu : P u <;> by_cases hpv : P v <;> simp only [R, hpu, hpv, if_true, if_false] at hru hrv
  · exact ⟨u, mem_part.mpr ⟨hu,hpu⟩, v, mem_part.mpr ⟨hv,hpv⟩, hru, hrv, he⟩
  · have hu' := (h.2.2 u hu v hv hpu hpv he).1
    exact False.elim (hrv (hu' ▸ hru))
  · have hv' := (h.2.2 v hv u hu hpv hpu (hs _ _ he)).1
    exact False.elim (hrv (hv'.symm ▸ hru))
  · exact False.elim (hrv hru)

private def Represented (V : List α) (E : α → α → Prop) (x : α) : Prop :=
  ∃ t : Tree, ∃ f : Vertex t → α, t.size = V.length ∧
    (∀ u v, f u = f v → u = v) ∧ f (root t) = x ∧
    (∀ y, y ∈ V ↔ ∃ v, f v = y) ∧ ∀ u v, Adj t u v ↔ E (f u) (f v)

private theorem combine {V : List α} {E : α → α → Prop} {x y : α} {P : α → Prop}
    (hs : ∀ u v, E u v → E v u) (he : E x y) (h : Bridge V E x y P)
    (hl : Represented (part V P) E x)
    (hr : Represented (part V (fun u => ¬ P u)) E y) : Represented V E x := by
  obtain ⟨a, f, ha, hfi, hfx, hfr, hfa⟩ := hl
  obtain ⟨b, g, hb, hgi, hgy, hgr, hga⟩ := hr
  have hm (u : Vertex a) : f u ∈ V ∧ P (f u) :=
    mem_part.mp ((hfr _).mpr ⟨u,rfl⟩)
  have hn (v : Vertex b) : g v ∈ V ∧ ¬ P (g v) :=
    mem_part.mp ((hgr _).mpr ⟨v,rfl⟩)
  have hd (u : Vertex a) (v : Vertex b) : f u ≠ g v :=
    fun eq => (hn v).2 (eq ▸ (hm u).2)
  have hcross (u : Vertex a) (v : Vertex b) :
      u = root a ∧ v = root b ↔ E (f u) (g v) := by
    constructor
    · rintro ⟨rfl,rfl⟩
      rw [hfx,hgy]
      exact he
    · intro huv
      obtain ⟨hu,hv⟩ := h.2.2 _ (hm u).1 _ (hn v).1 (hm u).2 (hn v).2 huv
      exact ⟨hfi _ _ (hu.trans hfx.symm), hgi _ _ (hv.trans hgy.symm)⟩
  refine ⟨a.join b, Sum.elim f g, ?_, ?_, hfx, ?_, ?_⟩
  · rw [Tree.size, ha, hb, part_length]
  · intro u v
    cases u with
    | inl u =>
      cases v with
      | inl v => exact fun h => congrArg Sum.inl (hfi u v h)
      | inr v => exact fun h => False.elim (hd u v h)
    | inr u =>
      cases v with
      | inl v => exact fun h => False.elim (hd v u h.symm)
      | inr v => exact fun h => congrArg Sum.inr (hgi u v h)
  · intro z
    constructor
    · intro hz
      by_cases hp : P z
      · obtain ⟨u,hu⟩ := (hfr z).mp (mem_part.mpr ⟨hz,hp⟩)
        exact ⟨.inl u, hu⟩
      · obtain ⟨v,hv⟩ := (hgr z).mp (mem_part.mpr ⟨hz,hp⟩)
        exact ⟨.inr v, hv⟩
    · rintro ⟨u,rfl⟩
      cases u with
      | inl u => exact (hm u).1
      | inr v => exact (hn v).1
  · intro u v
    cases u with
    | inl u =>
      cases v with
      | inl v => exact hfa u v
      | inr v => exact hcross u v
    | inr u =>
      cases v with
      | inl v =>
        exact ⟨fun h => hs _ _ ((hcross v u).mp (And.symm h)),
               fun h => And.symm ((hcross v u).mpr (hs _ _ h))⟩
      | inr v => exact hga u v

private theorem singleton {V : List α} {x : α} (hx : x ∈ V) (hnd : V.Nodup)
    (h : ¬ ∃ y ∈ V, y ≠ x) : V = [x] := by
  have hall (y : α) (hy : y ∈ V) : y = x :=
    Classical.byContradiction (fun hn => h ⟨y,hy,hn⟩)
  cases V with
  | nil => simp at hx
  | cons u l =>
    have hu := hall u (by simp)
    subst u
    cases l with
    | nil => rfl
    | cons v l =>
      have hv := hall v (by simp)
      subst v
      simp at hnd

private theorem build (fuel : Nat) (V : List α) (E : α → α → Prop) (x : α)
    (hlen : V.length ≤ fuel) (hx : x ∈ V) (hnd : V.Nodup)
    (hs : ∀ u v, E u v → E v u) (hi : ∀ u, ¬ E u u)
    (hc : Connected V E) (ha : Acyclic V E) : Represented V E x := by
  induction fuel generalizing V x with
  | zero => have := List.length_pos_of_mem hx; omega
  | succ fuel ih =>
    by_cases h : ∃ y ∈ V, y ≠ x
    · obtain ⟨z,hz,hnz⟩ := h
      obtain ⟨u,_,y,hy,hux,_,he⟩ := hc (fun v => v = x) x z hx hz rfl hnz
      change u = x at hux
      subst u
      obtain ⟨P,hb⟩ := ha x hx y hy he
      have hb' := reverse_bridge hs hb
      have hl : x ∈ part V P := mem_part.mpr ⟨hx,hb.1⟩
      have hr : y ∈ part V (fun u => ¬ P u) := mem_part.mpr ⟨hy,hb.2.1⟩
      have hposl := List.length_pos_of_mem hl
      have hposr := List.length_pos_of_mem hr
      have hsum := part_length V P
      exact combine hs he hb
        (ih _ x (by omega) hl (part_nodup _ hnd) (part_connected hc hs hb) (part_acyclic _ ha))
        (ih _ y (by omega) hr (part_nodup _ hnd) (part_connected hc hs hb') (part_acyclic _ ha))
    · have he := singleton hx hnd h
      subst V
      refine ⟨.tip, fun _ => x, rfl, ?_, rfl, ?_, ?_⟩
      · intro u v _; cases u; cases v; rfl
      · intro y
        rw [List.mem_singleton]
        exact ⟨fun h => ⟨(),h.symm⟩, fun ⟨_,h⟩ => h.symm⟩
      · intro u v
        exact ⟨fun h => False.elim h, fun h => False.elim (hi x h)⟩

/-- A connected acyclic simple graph has a code rooted at any specified
vertex. Its labeling is one-to-one, covers exactly V, and preserves
adjacency in both directions. -/
theorem represent (V : List α) (E : α → α → Prop) (x : α) (hx : x ∈ V)
    (hnd : V.Nodup) (hs : ∀ u v, E u v → E v u) (hi : ∀ u, ¬ E u u)
    (hc : Connected V E) (ha : Acyclic V E) :
    ∃ t : Tree, ∃ f : Vertex t → α, t.size = V.length ∧
      (∀ u v, f u = f v → u = v) ∧ f (root t) = x ∧
      (∀ y, y ∈ V ↔ ∃ v, f v = y) ∧ ∀ u v, Adj t u v ↔ E (f u) (f v) :=
  build V.length V E x (Nat.le_refl _) hx hnd hs hi hc ha

end Spiro.Graph
