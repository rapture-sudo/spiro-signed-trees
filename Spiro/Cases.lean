import Spiro.Alternating
import Spiro.GroupBounds

/-!
# Actual signings for the alternating cases

All hypotheses here concern the tree's size and its rooted parity counts.
The cost estimates come from `Spiro.Alternating`. Locating an appropriate
root or edge in an arbitrary tree is a separate structural step.
-/
namespace Spiro.Cases
open Packing

/-- Existence of an actual signing with the required strictness. -/
def Good (t : Tree) : Prop := ∃ f : Signing t, Margins.Bound t.size (cost t f)

theorem minimum_bound {t : Tree} {m : Int} (h : Good t) (hm : Minimum t m) :
    m ≤ target t.size ∧ (8 ≤ t.size → m < target t.size) := by
  obtain ⟨f, hf⟩ := h
  have hw := GroupBounds.of_le (hm.1 f) hf
  exact ⟨hw.1, fun h₈ => hw.2 (by omega)⟩

/-- Section 4, large parity class containing the root. -/
theorem rootA (t : Tree) (hn : 5 ≤ t.size)
    (hb : 2 ≤ t.odd) (ha : 2*(t.size-1) < 3*t.even)
    (hc : ∀ x ∈ t.evenBranches, 2*x ≤ t.even) : Good t := by
  have ht := t.parity_sum
  refine ⟨alternate t true, GroupBounds.rootA (a := t.even) (b := t.odd)
    t.evenBranches (by omega) (by omega) (by omega) (by omega) t.evenBranches_sum
    (fun x hx => ⟨t.evenBranches_nonneg x hx, hc x hx⟩) ?_⟩
  have hcost := alternate_branch_cost t true
  rw [GroupBounds.pairSum_eq, t.evenBranches_sum]
  omega

private theorem even_total (xs : List Int) (ss : List Bool)
    (hlen : ss.length = xs.length) : ∃ k : Int, xs.sum + signedSum xs ss = 2*k := by
  induction xs generalizing ss with
  | nil =>
    have h : ss = [] := by simpa using hlen
    subst ss
    exact ⟨0, by simp [signedSum]⟩
  | cons x xs ih =>
    cases ss with
    | nil => simp at hlen
    | cons s ss =>
      obtain ⟨k, hk⟩ := ih ss (by simpa using hlen)
      refine ⟨if s then x+k else k, ?_⟩
      cases s <;> simp [signedSum] at hk ⊢ <;> omega

private theorem split_identity (a b s d : Int) (h : a+d = 2*s) :
    2*Margins.groupCost a b s =
      2*b*a + 2*((b-1)*(b-1)) - 2*(b-1) + a*a + d*d - 2*a := by
  have hd : d = 2*s-a := by omega
  rw [hd]
  unfold Margins.groupCost
  grind only

/-- Translate the signed imbalance into the number of positive odd
root paths. Deduct two whenever a branch has an additional odd vertex. -/
theorem rootB_cost (t : Tree) (ss : List Bool) (hlen : ss.length = t.oddBranches.length) :
    let upper := Margins.groupCost t.odd t.even (GroupBounds.positive t.oddBranches ss)
    cost t (branchSigning t ss) ≤ upper ∧
      ((∃ x ∈ t.oddBranches, 2 ≤ x) → cost t (branchSigning t ss) + 2 ≤ upper) := by
  dsimp only
  obtain ⟨k, hk⟩ := even_total t.oddBranches ss hlen
  have hid := split_identity t.odd t.even (GroupBounds.positive t.oddBranches ss)
    (signedSum t.oddBranches ss) (by
      unfold GroupBounds.positive
      have := t.oddBranches_sum
      omega)
  have hcost := branch_cost t ss hlen
  have hq := squares_le_sum_square t.evenBranches t.evenBranches_nonneg
  rw [t.evenBranches_sum] at hq
  obtain ⟨hs, hs'⟩ := t.branch_savings
  constructor
  · omega
  · rintro ⟨x, hx, hx2⟩
    have := hs' x hx hx2
    omega

/-- Section 4, large parity class opposite the root. -/
theorem rootB (t : Tree) (hn : 5 ≤ t.size)
    (hb : 2 ≤ t.even) (ha : 2*(t.size-1) < 3*t.odd)
    (hc : ∀ x ∈ t.oddBranches, 2*x ≤ t.odd) : Good t := by
  have ht := t.parity_sum
  obtain ⟨ss, _, hw⟩ := GroupBounds.rootB (n := t.size) (a := t.odd) (b := t.even)
    t.oddBranches (fun ss => cost t (branchSigning t ss))
    (by omega) (by omega) (by omega) (by omega) t.oddBranches_sum (by
      intro x hx
      have := t.oddBranches_pos x hx
      exact ⟨by omega, hc x hx⟩) (rootB_cost t)
  exact ⟨branchSigning t ss, hw⟩

/-- Section 5, opposite arrows. Each side exceeds the threshold in
its own root class, while individual off-edge branches stay below it. -/
theorem opposite (a b : Tree) (hn : 5 ≤ a.size+b.size)
    (ha : a.size+b.size-1 < 3*a.even) (hb : a.size+b.size-1 < 3*b.even)
    (hA : ∀ x ∈ a.evenBranches, 3*x ≤ (a.size:Int)+b.size-1)
    (hB : ∀ z ∈ b.evenBranches, 3*z ≤ (a.size:Int)+b.size-1) :
    Good (.join a b) := by
  have ha' := a.parity_sum
  have hb' := b.parity_sum
  have hx := a.evenBranches_sum
  have hz := b.evenBranches_sum
  refine ⟨(alternate a false, true, alternate b false), ?_⟩
  rw [Tree.size, Int.natCast_add]
  exact GroupBounds.opposite (a := (a.even:Int)+b.odd) (b := (a.odd:Int)+b.even)
    (y := a.odd) (w := b.odd) a.evenBranches b.evenBranches
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun x h => ⟨a.evenBranches_nonneg x h, hA x h⟩)
    (fun z h => ⟨b.evenBranches_nonneg z h, hB z h⟩) (opposite_cost a b)

theorem branch_lengths (t : Tree) :
    t.evenBranches.length = t.oddBranches.length := by
  induction t with
  | tip => rfl
  | join a b ha _ => simp [Tree.evenBranches, Tree.oddBranches, ha]

/-- Pair the even and odd counts in each branch. The second side of the
cut retains all the old odd vertices outside the chosen branch. -/
def HasFirstCut (t : Tree) : Prop :=
  ∃ p ∈ t.evenBranches.zip t.oddBranches,
    (t.size:Int)-1 ≤ 3*p.1 ∧ (t.size:Int)-1 ≤ 3*((t.odd:Int)-p.2)

/-- Sections 5–6. If all branches are small, either a first edge meets
both Section 3 thresholds or a concrete alternating signing suffices. -/
theorem center_or_cut (t : Tree) (hn : 5 ≤ t.size)
    (he : 3*t.even ≤ 2*(t.size-1)) (ho : 3*t.odd ≤ 2*(t.size-1))
    (hE : ∀ x ∈ t.evenBranches, 3*x ≤ (t.size:Int)-1)
    (hO : ∀ x ∈ t.oddBranches, 3*x ≤ (t.size:Int)-1) :
    HasFirstCut t ∨ Good t := by
  have ht := t.parity_sum
  let bs := t.evenBranches.zip t.oddBranches
  have hfst : bs.map Prod.fst = t.evenBranches := List.map_fst_zip (by simp [branch_lengths])
  have hsnd : bs.map Prod.snd = t.oddBranches := List.map_snd_zip (by simp [branch_lengths])
  have hlen : bs.length = t.oddBranches.length := by
    unfold bs
    simp [branch_lengths t]
  have hcap : ∀ p ∈ bs,
      (0 ≤ p.1 ∧ 3*p.1 ≤ (t.size:Int)-1) ∧ (0 ≤ p.2 ∧ 3*p.2 ≤ (t.size:Int)-1) := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hx, hy⟩ := List.of_mem_zip hp
    have := t.oddBranches_pos y hy
    exact ⟨⟨t.evenBranches_nonneg x hx, hE x hx⟩, ⟨by dsimp; omega, hO y hy⟩⟩
  have h := GroupBounds.center_or_cut (n := t.size) (u := (t.even:Int)-1) (v := t.odd)
    bs (fun ss => cost t (branchSigning t ss)) (by omega) (by omega) (by omega) (by omega)
    (by rw [hfst, t.evenBranches_sum]) (by rw [hsnd, t.oddBranches_sum]) hcap (by
      intro ss hss
      rw [hlen] at hss
      have hc := branch_cost t ss hss
      have hs := t.branch_savings.1
      dsimp only
      rw [hsnd, hfst, GroupBounds.pairSum_eq, t.evenBranches_sum,
          Int.sub_add_cancel]
      rw [Int.mul_assoc] at hc
      omega)
  rcases h with h | ⟨ss, _, hw⟩
  · unfold GroupBounds.FirstCut at h
    rw [hsnd, t.oddBranches_sum] at h
    exact .inl h
  · exact .inr ⟨branchSigning t ss, hw⟩

end Spiro.Cases
