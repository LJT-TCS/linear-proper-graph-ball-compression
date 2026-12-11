import Research.Proofs.Lead.Geometry
namespace Research.Compact.Nested
abbrev Family (n : Nat) := Fin n → Nat → VertexSet n
def Covers (F : Family n) (P : VertexSet n) (r : Fin n → Nat) := ∀ x,P x → ∃ w,F w (r w) x
private theorem sum_order (l : List α) (f g : α → Nat) (h : ∀ i,f i ≤ g i) :
    (l.map f).sum ≤ (l.map g).sum ∧ ((l.map g).sum ≤ (l.map f).sum → ∀ i ∈ l,g i ≤ f i) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have := h i; obtain ⟨le,eq⟩ := ih
    simp only [List.map_cons,List.sum_cons,List.mem_cons]; refine ⟨by omega,?_⟩
    rintro e j (rfl|hj); omega; exact eq (by omega) j hj
/-- Shrink a union of chains until each nonzero level has a private, tight positive. -/
theorem privatize {F : Family n} (mono : ∀ w k l, k ≤ l → Subset (F w k) (F w l)) {P : VertexSet n} {cap : Fin n → Nat} (start : Covers F P cap) :
    ∃ r, (∀ w,r w ≤ cap w) ∧ Covers F P r ∧ ∀ i, 0 < r i → ∃ y,P y ∧
      ∀ j k,F j k y → (if j=i then r j ≤ k else r j < k) := by
  classical
  let score (r : Fin n → Nat) := ((List.finRange n).map r).sum
  let ok (r : Fin n → Nat) := (∀ w,r w ≤ cap w) ∧ Covers F P r
  obtain ⟨_,⟨r,⟨le,cov⟩,rfl⟩,best⟩ := Lead.nat_least (p := fun k => ∃ r, ok r ∧ score r=k) ⟨_,cap,⟨fun _ => Nat.le_refl _,start⟩,rfl⟩
  refine ⟨r,le,cov,?_⟩; intro i active
  let s j := if j=i then r j-1 else r j
  have de j : s j ≤ r j := by simp [s]; split <;> omega
  have fail : ¬ Covers F P s := by
    intro cs
    have weak := best _ ⟨s,⟨fun j => Nat.le_trans (de j) (le j),cs⟩,rfl⟩
    have := (sum_order (List.finRange n) s r de).2 weak i (List.mem_finRange _)
    simp [s] at this; omega
  unfold Covers at fail; simp only [Classical.not_forall,Classical.not_imp,not_exists] at fail
  obtain ⟨y,hp,miss⟩ := fail
  refine ⟨y,hp,?_⟩; intro j k hit
  have h : s j < k := Nat.lt_of_not_ge fun e => miss j (mono j _ _ e y hit)
  by_cases e : j=i <;> simp [e,s] at * <;> omega
end Research.Compact.Nested