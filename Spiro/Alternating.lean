import Spiro.Cross
import Spiro.Packing

/-!
# Alternating signings on rooted trees
Distance parity is measured from the retained root of each tree. When a
new branch is attached, its two parity classes exchange roles.
-/
namespace Spiro
mutual
  def Tree.even : Tree → Nat
    | .tip => 1
    | .join a b => a.even + b.odd
  def Tree.odd : Tree → Nat
    | .tip => 0
    | .join a b => a.odd + b.even
end

theorem Tree.parity_sum (t : Tree) : t.even + t.odd = t.size := by
  induction t with
  | tip => rfl
  | join a b ha hb => simp only [even, odd, size]; omega

theorem Tree.even_pos (t : Tree) : 0 < t.even := by
  induction t with
  | tip => exact Nat.zero_lt_one
  | join a b ha _ => simp only [even]; omega

/-- Start all branches with the same sign and alternate by depth. -/
def alternate : (t : Tree) → Bool → Signing t
  | .tip, _ => ()
  | .join a b, s => (alternate a s, s, alternate b (!s))

private def Mono (l : List Int) (s : Bool) (e o : Nat) : Prop :=
  ValidPaths l ∧ l.count 0 = e ∧ l.count (sign s) = o ∧ l.count (sign (!s)) = 0

private theorem shift_aux (l : List Int) (s : Bool)
    (h : ValidPaths l) (hc : l.count (sign s) = 0) :
    Mono (l.map (sign s + ·)) s (l.count (sign (!s))) (l.count 0) := by
  induction l with
  | nil => simp [Mono, ValidPaths]
  | cons x l ih =>
    have hx := h x (by simp)
    have hh := ih (fun z hz => h z (by simp [hz])) (by
      simp [List.count_cons] at hc; exact hc.1)
    rcases hx with rfl | rfl | rfl <;> cases s <;>
      simp [Mono, ValidPaths, sign] at hh hc ⊢ <;> omega

private theorem shift {l : List Int} {s : Bool} {e o : Nat} (h : Mono l (!s) e o) :
    Mono (l.map (sign s + ·)) s o e := by
  obtain ⟨ha, hb, hc, hd⟩ := h
  simp only [Bool.not_not] at hd
  rw [← hb, ← hc]
  exact shift_aux _ _ ha hd

private theorem mono_append {l r : List Int} {s : Bool} {e o x y : Nat}
    (h : Mono l s e o) (k : Mono r s x y) :
    Mono (l ++ r) s (e+x) (o+y) := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  obtain ⟨ka,kb,kc,kd⟩ := k
  refine ⟨?_, by simp [hb,kb], by simp [hc,kc], by simp [hd,kd]⟩
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · exact ha z hz
  · exact ka z hz

theorem alternate_paths (t : Tree) (s : Bool) :
    ValidPaths (paths t (alternate t s)) ∧
    (paths t (alternate t s)).count 0 = t.even ∧
    (paths t (alternate t s)).count (sign s) = t.odd ∧
    (paths t (alternate t s)).count (sign (!s)) = 0 := by
  induction t generalizing s with
  | tip => cases s <;> simp [ValidPaths, paths, sign, Tree.even, Tree.odd]
  | join a b ha hb =>
    exact mono_append (ha s) (shift (s := s) (hb (!s)))

private theorem add_branch (a b : Tree) (f : Signing a) (s : Bool)
    (hv : ValidPaths (paths a f)) (he : (paths a f).count 0 = a.even) :
    cost (.join a b) (f,s,alternate b (!s)) =
      cost a f + cost b (alternate b (!s)) +
        ((a.even:Int)*b.even + (a.odd:Int)*b.odd + 2*b.even*((paths a f).count (sign s) : Int)) := by
  obtain ⟨kv, ke, _, kz⟩ := alternate_paths b (!s)
  simp only [Bool.not_not] at kz
  have h := a.parity_sum
  have k := b.parity_sum
  rw [cost, across_cut s _ _ hv kv ((a.even:Int)-1) a.odd ((b.even:Int)-1) b.odd
    (by omega) (by rw [paths_length]; omega) (by omega) (by rw [paths_length]; omega), kz]
  simp only [cutCross, Int.natCast_zero]
  grind only

private def cap (e o : Int) : Int := e*o + (e-1)*(e-2) + o*(o-1)

private theorem cap_merge (e o x y : Int) (he : 1 ≤ e) (hx : 1 ≤ x) (hy : 0 ≤ y) :
    cap e o + cap x y + (e*x+o*y+2*x*o) ≤ cap (e+y) (o+x) := by
  have h := Int.mul_nonneg (show 0 ≤ e-1 by omega) hy
  unfold cap
  grind only

theorem alternate_cost (t : Tree) (s : Bool) :
    cost t (alternate t s) ≤ (t.even:Int)*t.odd +
      (t.even-1 : Int)*(t.even-2 : Int) + (t.odd:Int)*(t.odd-1 : Int) := by
  induction t generalizing s with
  | tip => simp [cost, Tree.even, Tree.odd]
  | join a b ha hb =>
    obtain ⟨hv, he, ho, _⟩ := alternate_paths a s
    rw [alternate, add_branch a b _ s hv he, ho]
    simp only [Tree.even, Tree.odd, Int.natCast_add]
    exact Int.le_trans (Int.add_le_add_right (Int.add_le_add (ha s) (hb (!s))) _)
      (cap_merge _ _ _ _ (by have := a.even_pos; omega)
        (by have := b.even_pos; omega) (by omega))


/-- Even branch counts in reverse attachment order, excluding the root. -/
def Tree.evenBranches : Tree → List Int
  | .tip => []
  | .join a b => b.odd :: a.evenBranches

/-- Odd branch counts in the matching order. -/
def Tree.oddBranches : Tree → List Int
  | .tip => []
  | .join a b => b.even :: a.oddBranches

theorem Tree.evenBranches_sum (t : Tree) : t.evenBranches.sum = (t.even : Int) - 1 := by
  induction t with
  | tip => simp [evenBranches, even]
  | join a b ha _ => simp [evenBranches, even, ha]; omega

theorem Tree.oddBranches_sum (t : Tree) : t.oddBranches.sum = (t.odd : Int) := by
  induction t with
  | tip => simp [oddBranches, odd]
  | join a b ha _ => simp [oddBranches, odd, ha]; omega

theorem Tree.evenBranches_nonneg (t : Tree) : ∀ x ∈ t.evenBranches, 0 ≤ x := by
  induction t with
  | tip => simp [evenBranches]
  | join a b ha _ => simp [evenBranches]; exact ha

theorem Tree.oddBranches_pos (t : Tree) : ∀ x ∈ t.oddBranches, 1 ≤ x := by
  induction t with
  | tip => simp [oddBranches]
  | join a b ha _ => simp only [oddBranches, List.forall_mem_cons]; exact ⟨by have := b.even_pos; omega, ha⟩

theorem Tree.branch_savings (t : Tree) :
    (t.oddBranches.length : Int) ≤ t.odd ∧
      (∀ x ∈ t.oddBranches, 2 ≤ x → (t.oddBranches.length : Int) < t.odd) := by
  induction t with
  | tip => simp [oddBranches, odd]
  | join a b ha _ =>
    simp only [oddBranches, odd, List.length_cons, List.forall_mem_cons, Int.natCast_add,
      Int.natCast_one]
    have := b.even_pos
    refine ⟨by omega, by omega, ?_⟩
    intro x hx hx₂
    have := ha.2 x hx hx₂
    omega

/-- Twice the estimate with signed imbalance d. Deduct four for each odd
vertex deeper than the first in its branch: it has cost zero with that
branch's first vertex. -/
private def budget (e o sq d k : Int) : Int :=
  2*e*o + 2*sq - 2*(e-1) + o*o + d*d - 2*o - 4*(o-k)

private theorem budget_step (e o sq d k x y p s : Int)
    (hp : 2*p = o + s*d) (hs : s*s = 1) :
    budget e o sq d k + 2*cap x y + 2*(e*x + o*y + 2*x*p) =
      budget (e+y) (o+x) (y*y+sq) (s*x+d) (k+1) := by
  have h : (s*x)*(s*x) = x*x := by
    calc
      _ = (s*s)*(x*x) := by grind only
      _ = x*x := by rw [hs, Int.one_mul]
  have h' : 2*x*p = x*o + x*s*d := by
    calc
      _ = x*(2*p) := by grind only
      _ = _ := by rw [hp]; grind only
  rw [h']
  unfold budget cap
  grind only

private def Stats (l : List Int) (e o : Nat) (d : Int) : Prop :=
  ValidPaths l ∧ l.count 0 = e ∧
  ∀ s : Bool, 2*(l.count (sign s) : Int) = (o : Int) + sign s*d

private theorem stats_append {l r : List Int} {e o x y : Nat} {d : Int} {s : Bool}
    (h : Stats l e o d) (k : Mono r s y x) :
    Stats (l ++ r) (e+y) (o+x) (sign s*x+d) := by
  obtain ⟨ha,hb,hc⟩ := h
  obtain ⟨ka,kb,kc,kd⟩ := k
  refine ⟨?_, by simp [hb,kb], ?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact ha z hz
    · exact ka z hz
  intro b
  have hm := hc b
  cases b <;> cases s <;> simp [sign] at hm kc kd ⊢ <;> omega


/-- Assign one sign to each branch, then alternate away from the root. -/
def branchSigning : (t : Tree) → List Bool → Signing t
  | .tip, _ => ()
  | .join a b, ss =>
    (branchSigning a ss.tail, ss.headD false, alternate b (!(ss.headD false)))

private theorem branch_step (t : Tree) (ss : List Bool) (hlen : ss.length = t.oddBranches.length) :
    Stats (paths t (branchSigning t ss)) t.even t.odd (Packing.signedSum t.oddBranches ss) ∧
    2 * cost t (branchSigning t ss) ≤ budget t.even t.odd
      (Packing.squares t.evenBranches) (Packing.signedSum t.oddBranches ss) ss.length := by
  induction t generalizing ss with
  | tip =>
    have : ss = [] := by simpa [Tree.oddBranches] using hlen
    subst ss
    simp [Stats, ValidPaths, paths, Tree.even, Tree.odd, Tree.evenBranches, Tree.oddBranches,
      Packing.signedSum, Packing.squares, budget, cost]
    simp [sign]
  | join a b ha _ =>
    cases ss with
    | nil => simp [Tree.oddBranches] at hlen
    | cons s ss =>
      simp only [Tree.oddBranches, List.length_cons, Nat.succ.injEq] at hlen
      obtain ⟨hst, hcost⟩ := ha ss hlen
      have hd : Packing.signedSum (Tree.join a b).oddBranches (s :: ss) =
          sign s*b.even + Packing.signedSum a.oddBranches ss := by
        cases s <;> simp [Tree.oddBranches, Packing.signedSum, sign]
      simp only [hd, branchSigning, List.tail_cons, List.headD_cons, Tree.even,
        Tree.odd, Tree.evenBranches, Packing.squares_cons, Int.natCast_add,
        List.length_cons, Int.natCast_one]
      refine ⟨stats_append hst (shift (s := s) (alternate_paths b (!s))), ?_⟩
      rw [add_branch a b _ s hst.1 hst.2.1,
        ← budget_step _ _ _ _ _ _ _ _ _ (hst.2.2 s) (by cases s <;> decide)]
      have hb : cost b (alternate b (!s)) ≤ cap b.even b.odd := alternate_cost b (!s)
      omega

/-- The branch estimates used in Sections 4–6, with the saving for odd
vertices in a branch that contains more than one odd vertex. -/
theorem branch_cost (t : Tree) (ss : List Bool) (hlen : ss.length = t.oddBranches.length) :
    2 * cost t (branchSigning t ss) ≤ 2*(t.even:Int)*t.odd +
      2*Packing.squares t.evenBranches - 2*((t.even:Int)-1) +
      (t.odd:Int)*t.odd + Packing.signedSum t.oddBranches ss * Packing.signedSum t.oddBranches ss -
      2*t.odd - 4*((t.odd:Int)-ss.length) :=
  (branch_step t ss hlen).2


theorem alternate_branch_cost (t : Tree) (s : Bool) :
    cost t (alternate t s) ≤ (t.even:Int)*t.odd + Packing.squares t.evenBranches -
      (t.even-1 : Int) + (t.odd:Int)*(t.odd-1 : Int) := by
  induction t with
  | tip => simp [cost, Tree.even, Tree.odd, Tree.evenBranches, Packing.squares]
  | join a b ha _ =>
    obtain ⟨hv, he, ho, _⟩ := alternate_paths a s
    rw [alternate, add_branch a b _ s hv he, ho]
    simp only [Tree.even, Tree.odd, Tree.evenBranches, Packing.squares_cons, Int.natCast_add]
    have hb := alternate_cost b (!s)
    have h : 1 ≤ (b.even:Int) := by have := b.even_pos; omega
    grind only

/-- Join two alternating sides with both first signs negative and the
edge positive. Cross pairs contribute exactly the mixed-class count. -/
theorem opposite_cost (a b : Tree) :
    cost (.join a b) (alternate a false, true, alternate b false) ≤
      ((a.even:Int)+b.odd)*((a.odd:Int)+b.even) - ((a.size:Int)+b.size-2) +
      Packing.squares a.evenBranches + Packing.squares b.evenBranches +
      (a.odd:Int)*a.odd + (b.odd:Int)*b.odd := by
  obtain ⟨hv, he, _, hz⟩ := alternate_paths a false
  change (paths a (alternate a false)).count (sign true) = 0 at hz
  have hj := add_branch a b _ true hv he
  simp only [Bool.not_true] at hj
  rw [hj, hz, ← a.parity_sum, ← b.parity_sum]
  simp only [Int.natCast_zero, Int.natCast_add]
  have ha := alternate_branch_cost a false
  have hb := alternate_branch_cost b false
  grind only

theorem alternate_map (t : Tree) (s : Bool) :
    let l := (paths t (alternate t (!s))).map (sign s + ·)
    ValidPaths l ∧ l.count 0 = t.odd ∧ l.count (sign s) = t.even ∧
      l.count (sign (!s)) = 0 :=
  shift (s := s) (alternate_paths t (!s))

end Spiro
