import Research.Sanity
namespace Research.Compact
noncomputable def elems (P : VertexSet n) := (List.finRange n).filter (fun x => @decide (P x) (Classical.propDecidable _))
@[simp] theorem mem_elems (P : VertexSet n) (x) : x ∈ elems P ↔ P x := by simp [elems]
private theorem ndRange (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.nodup_cons]; constructor
    · simp [Fin.succ_ne_zero]
    · exact ih.map Fin.succ (fun _ _ ne e => ne (Fin.succ_inj.mp e))
theorem cover {α : Type} [DecidableEq α] {xs ys : List α} (nd : xs.Nodup) (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have p := List.perm_cons_erase (sub List.mem_cons_self)
    have h := ih tail (ys := ys.erase x) (fun y hy => (List.mem_cons.mp (p.subset (sub (List.mem_cons_of_mem x hy)))).resolve_left (fun e => fresh (e ▸ hy)))
    have := p.length_eq
    simp only [List.length_cons] at *; omega
theorem card_cover (P : VertexSet n) (ys : List (Fin n)) (h : ∀ x, P x → x ∈ ys) : setCard P ≤ ys.length :=
  cover ((ndRange n).filter _) (xs := elems P) (fun _ hx => h _ ((mem_elems _ _).mp hx))
end Research.Compact