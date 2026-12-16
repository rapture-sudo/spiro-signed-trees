import Spiro.Paths

/-!
# Existence of the minimum over all signings

An optimizer for any integer objective can be composed across a product.
Applied to the tree recursion, this gives an exhaustive optimizer. It is
used for existence only and is not intended as an efficient algorithm.
-/
namespace Spiro

private structure Optimizer (α : Type) where
  pick : (α → Int) → α
  best : ∀ (f : α → Int) (x : α), f (pick f) ≤ f x

private def Optimizer.prod {α β : Type} (p : Optimizer α) (q : Optimizer β) :
    Optimizer (α × β) where
  pick f :=
    let y := fun a => q.pick (fun b => f (a,b))
    let x := p.pick (fun a => f (a,y a))
    (x,y x)
  best f z := by
    obtain ⟨a,b⟩ := z
    let y := fun x => q.pick (fun v => f (x,v))
    exact Int.le_trans (p.best (fun x => f (x,y x)) a) (q.best (fun v => f (a,v)) b)

private def chooseBool : Optimizer Bool where
  pick f := if f true ≤ f false then true else false
  best f b := by
    cases b <;> split <;> omega

private def optimizer : (t : Tree) → Optimizer (Signing t)
  | .tip => { pick := fun _ => (), best := fun _ x => by cases x; exact Int.le_refl _ }
  | .join a b => (optimizer a).prod (chooseBool.prod (optimizer b))

def Wstar (t : Tree) : Int := cost t ((optimizer t).pick (cost t))

theorem Wstar_minimum (t : Tree) : Minimum t (Wstar t) :=
  ⟨(optimizer t).best (cost t), ⟨_,rfl⟩⟩

theorem minimum_exists (t : Tree) : ∃ m, Minimum t m := ⟨_, Wstar_minimum t⟩

theorem Minimum.eq {t : Tree} {m : Int} (h : Minimum t m) : Wstar t = m := by
  obtain ⟨f,hf⟩ := h.2
  obtain ⟨g,hg⟩ := (Wstar_minimum t).2
  have hl := h.1 g
  have hu := (Wstar_minimum t).1 f
  omega


namespace Paths

/-- Encode arbitrary assignments of signs to the edges. -/
def ofEdges : (t : Tree) → (Edge t → Bool) → Signing t
  | .tip, _ => ()
  | .join a b, f => (ofEdges a (fun e => f (left e)), f none, ofEdges b (fun e => f (right e)))

def toEdges : (t : Tree) → Signing t → Edge t → Bool
  | .tip, _, e => nomatch e
  | .join _ _, (_,s,_), none => s
  | .join a _, (l,_,_), some (.inl e) => toEdges a l e
  | .join _ b, (_,_,r), some (.inr e) => toEdges b r e

theorem of_to (t : Tree) (f : Signing t) : ofEdges t (toEdges t f) = f := by
  induction t with
  | tip => cases f; rfl
  | join a b ha hb =>
    obtain ⟨l,s,r⟩ := f
    simp [ofEdges, toEdges, left, right, ha, hb]

theorem to_of (t : Tree) (f : Edge t → Bool) : toEdges t (ofEdges t f) = f := by
  induction t with
  | tip => funext e; cases e
  | join a b ha hb =>
    funext e
    rcases e with _ | (_ | _)
    · rfl
    · exact congrFun (ha (fun e => f (left e))) _
    · exact congrFun (hb (fun e => f (right e))) _

theorem value_ofEdges (t : Tree) (f : Edge t → Bool) (e : Edge t) :
    value t (ofEdges t f) e = sign (f e) := by
  induction t with
  | tip => cases e
  | join a b ha hb =>
    rcases e with _ | (e | e)
    · rfl
    · exact ha (fun e => f (left e)) e
    · exact hb (fun e => f (right e)) e

/-- Sum of absolute path sums, expressed directly using an edge function. -/
def wiener (t : Tree) (f : Edge t → Bool) : Int :=
  pairSum (fun v w => absI (((route t v w).map (fun e => sign (f e))).sum)) (vertices t)

theorem cost_ofEdges (t : Tree) (f : Edge t → Bool) :
    cost t (ofEdges t f) = wiener t f := by
  have hv : value t (ofEdges t f) = (fun e => sign (f e)) := funext (value_ofEdges t f)
  rw [cost_eq_pairs]
  unfold weight wiener
  rw [hv]

theorem Wstar_edge_minimum (t : Tree) :
    (∀ f : Edge t → Bool, Wstar t ≤ wiener t f) ∧
      ∃ f : Edge t → Bool, wiener t f = Wstar t := by
  have h := Wstar_minimum t
  constructor
  · intro f
    rw [← cost_ofEdges]
    exact h.1 _
  · obtain ⟨g,hg⟩ := h.2
    exact ⟨toEdges t g, by rw [← cost_ofEdges, of_to, hg]⟩

end Paths
end Spiro
