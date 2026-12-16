import Spiro.Cross

/-!
# Conditional expectation at the cut (Section 3)

The proofs below take a one-sided signing estimate as a hypothesis.
They show that the estimate suffices to construct an actual signing
of the joined tree. The rooted signing lemma itself is separate.
-/
namespace Spiro

/-- A deterministic form of the one-sided estimate. The parameter k is
the coefficient of the number of positive paths in the objective. -/
def SideBound (t : Tree) (x y p : Int) : Prop :=
  ∀ k : Int, ∃ f : Signing t, ValidPaths (paths t f) ∧ ((paths t f).count 0 : Int) = x+1 ∧
    cost t f + k*((paths t f).count 1 : Int) ≤ cutSide x y p + k*p

/-- A finite rational distribution on signings, with repetition encoding
weights. The last two conditions bound the mean cost and specify the
mean number of positive root paths, after clearing denominators. -/
def SideSample (t : Tree) (x y p : Int) : Prop :=
  ∃ fs : List (Signing t), fs ≠ [] ∧
    (∀ f ∈ fs, ValidPaths (paths t f) ∧ ((paths t f).count 0 : Int) = x+1) ∧
    (fs.map (cost t)).sum ≤ (fs.length : Int) * cutSide x y p ∧
    (fs.map fun f => ((paths t f).count 1 : Int)).sum = (fs.length : Int) * p

private theorem average_exists {α : Type} (fs : List α) (f g : α → Int)
    (k b p : Int) (hne : fs ≠ []) (hf : (fs.map f).sum ≤ (fs.length : Int)*b)
    (hg : (fs.map g).sum = (fs.length : Int)*p) :
    ∃ a ∈ fs, f a + k*g a ≤ b + k*p := by
  have strict (xs : List α) (h : ∀ a ∈ xs, b + k*p < f a + k*g a) :
      (xs.length : Int)*(b + k*p + 1) ≤ (xs.map f).sum + k*(xs.map g).sum := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have ha := h a (by simp)
      have ht := ih (fun i hi => h i (by simp [hi]))
      simp only [List.length_cons, Int.natCast_add, Int.natCast_one, List.map_cons, List.sum_cons]
      rw [Int.add_mul, Int.one_mul, Int.mul_add k (g a)]
      omega
  apply Classical.byContradiction
  intro h
  have H := strict fs (fun a ha => by
    by_cases hh : f a + k*g a ≤ b + k*p
    · exact False.elim (h ⟨a, ha, hh⟩)
    · omega)
  have hlen : 0 < (fs.length : Int) := by
    have : 0 < fs.length := List.length_pos_iff.mpr hne
    omega
  have he : (fs.length : Int)*(b + k*p + 1) =
      (fs.length : Int)*b + k*((fs.length : Int)*p) + (fs.length : Int) := by grind
  rw [he, hg] at H
  omega

/-- Pick one signing after fixing a linear coefficient for the number
of positive root paths. -/
theorem SideSample.bound {t : Tree} {x y p : Int} (hs : SideSample t x y p) :
    SideBound t x y p := by
  intro k
  obtain ⟨fs, hne, hpaths, hc, hp⟩ := hs
  obtain ⟨f, hf, hchoose⟩ := average_exists fs (cost t)
    (fun f => ((paths t f).count 1 : Int)) k (cutSide x y p) p hne hc hp
  exact ⟨f, (hpaths f hf).1, (hpaths f hf).2, hchoose⟩

private theorem combine (x y z w p q a b c d : Int)
    (hc : c + (2*(z+1)+2*q)*a ≤ cutSide x y p + (2*(z+1)+2*q)*p)
    (hd : d + (2*(x+1)+2*a)*b ≤ cutSide z w q + (2*(x+1)+2*a)*q) :
    c+d + cutCross x y z w a b ≤ cutCost x y z w p q := by
  have he :
      c+d + cutCross x y z w a b - cutCost x y z w p q =
      (c + (2*(z+1)+2*q)*a - (cutSide x y p + (2*(z+1)+2*q)*p)) +
      (d + (2*(x+1)+2*a)*b - (cutSide z w q + (2*(x+1)+2*a)*q)) := by
    unfold cutCost cutCross
    grind
  omega

/-- Pick signings one side at a time. The coefficient on the second
side uses the actual first count. This is conditional expectation for
the bilinear cross term and avoids constructing a product sample. -/
theorem signing_of_cut {t u : Tree} {x y z w p q : Int}
    (ht : (t.size : Int) = x+y+1) (hu : (u.size : Int) = z+w+1)
    (hl : SideBound t x y p) (hr : SideBound u z w q) :
    ∃ f : Signing (t.join u), cost (t.join u) f ≤ cutCost x y z w p q := by
  obtain ⟨a, ha, hxa, hca⟩ := hl (2*(z+1)+2*q)
  obtain ⟨b, hb, hzb, hcb⟩ := hr (2*(x+1)+2*((paths t a).count 1 : Int))
  refine ⟨(a,true,b), ?_⟩
  rw [cost, across_cut true _ _ ha hb x y z w hxa (by rw [paths_length, ht])
    hzb (by rw [paths_length, hu])]
  exact combine x y z w p q _ _ _ _ hca hcb

/-- Section 3 upper bound for an actual signing, assuming the rooted
signing lemma on both sides at the required positive counts. -/
theorem signing_upper {t u : Tree} {x y z w n : Int}
    (ht : (t.size : Int) = x+y+1) (hu : (u.size : Int) = z+w+1)
    (hn : n = ((t.join u).size : Int)) (hn5 : 5 ≤ n)
    (hx : 0 ≤ x) (hz : 0 ≤ z) (hy : n-2 ≤ 3*y) (hw : n-2 ≤ 3*w)
    (hl : ∀ p : Int, 0 ≤ p → p ≤ y → SideBound t x y p)
    (hr : ∀ q : Int, 0 ≤ q → q ≤ w → SideBound u z w q) :
    ∃ f : Signing (t.join u), cost (t.join u) f ≤ target n ∧
      (cost (t.join u) f = target n → x = 0 ∧ z = 0 ∧ y-w ≤ 1 ∧ w-y ≤ 1) := by
  have hn' : n = x+y+z+w+2 := by
    rw [Tree.size, Int.natCast_add, ht, hu] at hn
    omega
  obtain ⟨p, q, hp₁, hp₂, hq₁, hq₂, hbound, heq⟩ := cut_upper x y z w n hn' hn5 hx hz hy hw
  obtain ⟨f, hf⟩ := signing_of_cut ht hu (hl p hp₁ hp₂) (hr q hq₁ hq₂)
  exact ⟨f, Int.le_trans hf hbound, fun h => heq (by omega)⟩

end Spiro

