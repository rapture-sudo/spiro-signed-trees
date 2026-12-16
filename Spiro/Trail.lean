import Spiro.Edges

/-!
# Uniqueness of the trail between two vertices

Two trails with the same endpoints must use the same first edge.
The second trail crosses that edge in the same direction as the first,
and its prefix before the crossing is a closed trail, hence empty.
Repeat on the tails to obtain equality of the ordered edge lists.
-/
namespace Spiro
open Paths

private theorem Walk.splitAtEdge {t : Tree} {x z : Vertex t} {e : Edge t}
    {pre post : List (Edge t)} (k : Walk t x z (pre ++ e :: post)) :
    ∃ u v, Walk t x u pre ∧ route t u v = [e] ∧ Walk t v z post := by
  induction pre generalizing x with
  | nil =>
    cases k with
    | cons ha hs hw => exact ⟨_,_, .nil _, step_iff.mp ⟨ha,hs⟩, hw⟩
  | cons f fs ih =>
    cases k with
    | cons ha hs hw =>
      obtain ⟨u,v,hp,he,hq⟩ := ih hw
      exact ⟨u,v,.cons ha hs hp,he,hq⟩

theorem Walk.unique {t : Tree} {x z : Vertex t} {es fs : List (Edge t)}
    (h : Walk t x z es) (hd : es.Nodup)
    (k : Walk t x z fs) (kd : fs.Nodup) : es = fs := by
  induction h generalizing fs with
  | nil => exact (k.closed kd).symm
  | @cons x y z e es ha hs hw ih =>
    have hm : e ∈ fs :=
      (k.mem_iff kd e).mpr ((Walk.mem_iff (.cons ha hs hw) hd e).mp (by simp))
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem hm
    obtain ⟨u,v,hp,he,hq⟩ := k.splitAtEdge
    obtain ⟨hp',hq',hdisj⟩ := List.nodup_append.mp kd
    have hn : e ∉ pre := fun hm => hdisj e hm e (by simp) rfl
    have hne : u ≠ y := fun heq => hn ((hp.mem_iff hp' e).mpr (by rw [heq]; exact hs))
    have hxy := endpoints_unique (step_iff.mp ⟨ha,hs⟩)
    have huv := endpoints_unique he
    have hu : u = x := by grind
    have hv : v = y := by grind
    subst u v
    have hpre := hp.closed hp'
    rw [hpre, List.nil_append]
    exact congrArg (List.cons e) (ih (List.nodup_cons.mp hd).2 hq (List.nodup_cons.mp hq').2)

theorem Walk.eq_route {t : Tree} {x z : Vertex t} {es : List (Edge t)}
    (h : Walk t x z es) (hd : es.Nodup) : es = route t x z :=
  h.unique hd (route_walk _ _ _) (route_nodup _ _ _)

end Spiro
