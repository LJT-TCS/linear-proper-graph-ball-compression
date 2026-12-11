import Research.Definitions

namespace Research

theorem negative_radius_empty {n : Nat} (G : Graph n) (c v : Fin n)
    (r : Int) (hr : r < 0) : ¬ Ball G c r v := by
  intro h
  have := h.1
  omega

theorem radius_zero {n : Nat} (G : Graph n) (c v : Fin n) :
    Ball G c 0 v ↔ c = v := by
  simp [Ball, Within]

theorem empty_ball {n : Nat} (G : Graph n) (c : Fin n) :
    IsBall G (fun _ => False) := by
  refine ⟨c, -1, ?_⟩
  intro v
  simp [Ball]

theorem within_self {n : Nat} (G : Graph n) (v : Fin n) (r : Nat) :
    Within G r v v := by
  induction r with
  | zero => rfl
  | succ r ih => exact Or.inl ih

/-- No-edges regression check: even a large radius cannot add another vertex. -/
theorem within_edgeless {n : Nat} (G : Graph n)
    (hG : ∀ u v, ¬ G.adj u v) (r : Nat) (u v : Fin n) :
    Within G r u v ↔ u = v := by
  induction r with
  | zero => exact Iff.rfl
  | succ r ih =>
    constructor
    · intro h
      cases h with
      | inl h => exact ih.mp h
      | inr h => obtain ⟨x, hx, _⟩ := h; exact False.elim (hG u x hx)
    · intro h
      exact Or.inl (ih.mpr h)

/-- Every ancestor is strictly shallower, ruling out cycles in the forest witness. -/
theorem ancestor_depth_lt {n t : Nat} (F : ForestWitness n t) {u v : Fin n}
    (h : StrictAncestor F u v) : F.depth u < F.depth v := by
  induction h with
  | parent h => have := F.parent_depth _ _ h; omega
  | trans _ _ h₁ h₂ => omega

theorem no_ancestor_cycle {n t : Nat} (F : ForestWitness n t) (v : Fin n) :
    ¬ StrictAncestor F v v := by
  intro h
  have := ancestor_depth_lt F h
  omega

#check LinearTreedepthCompressionConjecture
#check LinearTreewidthCompressionConjecture
#print axioms negative_radius_empty
#print axioms radius_zero
#print axioms within_self
#print axioms within_edgeless
#print axioms ancestor_depth_lt
#print axioms no_ancestor_cycle
end Research
