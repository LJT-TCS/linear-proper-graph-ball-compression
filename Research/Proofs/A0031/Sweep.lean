import Research.Proofs.Lead.Geometry
namespace Research.A0031.Sweep
open Lead
variable {a n t : Nat} {G : Graph n} (D : TreeDecomposition n t a G)
/-- One edge at a time, children before parents. -/
def key (i : Fin a) := (a - D.forest.depth i) * a + i.val
private theorem key_lt {i j} (h : ParentStep D.forest i j) : key D j < key D i := by
  have e := D.forest.parent_depth i j h
  have := D.forest.depth_lt j
  have h' : a - D.forest.depth i = (a - D.forest.depth j) + 1 := by omega
  simp only [key,h',Nat.add_mul,Nat.one_mul]; omega
private theorem key_inj {i j} (e : key D i = key D j) : i=j := by
  apply Fin.ext; have := congrArg (· % a) e
  simpa [key,Nat.add_mod,Nat.mod_eq_of_lt] using this
private def step (k : Nat) (i : Fin a) : Fin a := if key D i = k then (D.forest.parent i).getD i else i
def rep : Nat → Fin a → Fin a
  | 0,i => i
  | k+1,i => step D k (rep k i)
private theorem unchanged {k i} (h : k ≤ key D i) : rep D k i = i := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rep,ih (by omega),step,show key D i ≠ k by omega]
private theorem persists {k l i j} (e : rep D k i = rep D k j) (h : k ≤ l) : rep D l i = rep D l j := by
  induction h with | refl => exact e | step _ ih => simp only [rep,ih]
private theorem merged {i j} (e : ParentStep D.forest i j) : rep D (key D j+1) j = rep D (key D j+1) i := by
  have := key_lt D e
  rw [unchanged D (by omega : key D j + 1 ≤ key D i)]
  simp [rep,unchanged D (Nat.le_refl _),step,show D.forest.parent j = some i from e]
theorem edge {i j} (e : ParentStep D.forest i j) (k) :
    rep D k i = rep D k j ∨ (rep D k i = i ∧ rep D k j = j) := by
  have := key_lt D e
  by_cases h : k ≤ key D j
  · exact Or.inr ⟨unchanged D (by omega),unchanged D h⟩
  · exact Or.inl (persists D (merged D e).symm (by omega))
def top (a : Nat) := (a+1)*a
private theorem key_top (i : Fin a) : key D i < top a := by
  have := Nat.mul_le_mul_right a (Nat.sub_le a (D.forest.depth i))
  simp only [top,key,Nat.add_mul,Nat.one_mul]; omega
private theorem all_root (i : Fin a) : rep D (top a) i = rep D (top a) D.root := by
  cases e : D.forest.parent i with
  | none => rw [(D.root_unique i).mp e]
  | some p => exact (persists D (merged D e) (key_top D i)).trans (all_root p)
termination_by D.forest.depth i
decreasing_by have := D.forest.parent_depth _ _ (by assumption); omega
private theorem coalesce (i j : Fin a) : ∃ k, rep D k i = rep D k j :=
  ⟨top a,(all_root D i).trans (all_root D j).symm⟩
noncomputable def join (i j : Fin a) := (nat_least (coalesce D i j)).choose
theorem same {k i j} : rep D k i = rep D k j ↔ join D i j ≤ k := by
  have H := (nat_least (coalesce D i j)).choose_spec
  exact ⟨H.2 _,persists D H.1⟩
theorem bounded (i j : Fin a) : join D i j ≤ top a := (same D).mp ((all_root D i).trans (all_root D j).symm)
private theorem forkStep {k x y z} (xy : x ≠ y) (yz : y ≠ z)
    (e : step D k x = step D k y) (f : step D k y = step D k z) : x=z := by
  by_cases b : key D y = k
  · have bx : key D x ≠ k := fun h => xy (key_inj D (h.trans b.symm))
    have bz : key D z ≠ k := fun h => yz (key_inj D (b.trans h.symm))
    simpa [step,bx,bz] using e.trans f
  · apply key_inj D
    have X : key D x = k := Classical.byContradiction fun h => xy (by simpa [step,h,b] using e)
    have Z : key D z = k := Classical.byContradiction fun h => yz (by simpa [step,h,b] using f)
    exact X.trans Z.symm
/-- No positive first-merge time gives a three-way tie. -/
theorem fork {c u w : Fin a} {k : Nat} (cu : join D c u = k+1) (uw : join D u w = k+1) : join D c w ≤ k := by
  apply (same D).mp; apply forkStep D (y := rep D k u)
  · intro e; have := (same D).mp e; omega
  · intro e; have := (same D).mp e; omega
  · exact (same D).mpr (Nat.le_of_eq cu)
  · exact (same D).mpr (Nat.le_of_eq uw)
end Research.A0031.Sweep