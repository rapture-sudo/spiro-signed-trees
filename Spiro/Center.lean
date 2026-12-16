import Spiro.Cases
import Spiro.Shape
import Spiro.Descent

/-!
# Small branches at a central vertex

The paired branch counts from the signing estimates occur in reverse
attachment order. Each pair corresponds to an actual child, so the
boundary alternative in Section 6 gives an edge of the original tree.
-/
namespace Spiro

/-- An edge whose two sides satisfy the odd-count thresholds of Section 3. -/
def HasCut (t : Tree) : Prop :=
  ∃ a b : Tree, Shape t (a.join b) ∧ t.size-1 ≤ 3*a.odd ∧ t.size-1 ≤ 3*b.odd

theorem Tree.branch_pairs (t : Tree) :
    t.evenBranches.zip t.oddBranches =
      t.children.reverse.map (fun v => ((v.odd:Int), (v.even:Int))) := by
  induction t with
  | tip => rfl
  | join a b ha _ => simp [evenBranches, oddBranches, children, ha]

theorem Tree.child_of_evenBranch (t : Tree) {x : Int} (hx : x ∈ t.evenBranches) :
    ∃ v ∈ t.children, x = (v.odd:Int) := by
  have he : (t.evenBranches.zip t.oddBranches).map Prod.fst = t.evenBranches :=
    List.map_fst_zip (by simp [Cases.branch_lengths])
  rw [← he, t.branch_pairs, List.map_map] at hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  exact ⟨v, List.mem_reverse.mp hv, rfl⟩

theorem Tree.child_of_oddBranch (t : Tree) {x : Int} (hx : x ∈ t.oddBranches) :
    ∃ v ∈ t.children, x = (v.even:Int) := by
  have ho : (t.evenBranches.zip t.oddBranches).map Prod.snd = t.oddBranches :=
    List.map_snd_zip (by simp [Cases.branch_lengths])
  rw [← ho, t.branch_pairs, List.map_map] at hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  exact ⟨v, List.mem_reverse.mp hv, rfl⟩

theorem cut_of_first {t : Tree} (h : Cases.HasFirstCut t) : HasCut t := by
  obtain ⟨p,hp,hl,hr⟩ := h
  rw [t.branch_pairs] at hp
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
  obtain ⟨u,hu⟩ := t.detach v (List.mem_reverse.mp hv)
  have hodd := hu.parity.2
  rw [Tree.odd] at hodd
  dsimp only at hl hr
  exact ⟨u, v, .reorder hu, by omega, by omega⟩

/-- Sections 5–6, the vertex case. Either the alternating argument
supplies an actual signing or an actual edge permits the cut argument. -/
theorem center (t : Tree) (hn : 5 ≤ t.size) (he : 3*t.even ≤ 2*(t.size-1))
    (ho : 3*t.odd ≤ 2*(t.size-1)) (hc : ∀ v ∈ t.children, Small t.size v) :
    Cases.Good t ∨ HasCut t := by
  have hE : ∀ x ∈ t.evenBranches, 3*x ≤ (t.size:Int)-1 := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := t.child_of_evenBranch hx
    have := (hc v hv).2
    omega
  have hO : ∀ x ∈ t.oddBranches, 3*x ≤ (t.size:Int)-1 := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := t.child_of_oddBranch hx
    have := (hc v hv).1
    omega
  rcases Cases.center_or_cut t hn he ho hE hO with h | h
  · exact .inr (cut_of_first h)
  · exact .inl h

end Spiro
