import Research.Proofs.Lead.Sharp6
import Research.Proofs.Lead.Improved5UpTo9

namespace Research.Compact.Uniform
open Sharp6 Improved5UpTo9 Improved5AndImproper4

private theorem triple (t : Nat) (ht : 2 ≤ t) : maxProd (t+3) = 3 * maxProd t := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m+2 := ⟨t-2, by omega⟩
  simp [maxProd]

private theorem growth (t : Nat) (ht : 10 ≤ t) :
    maxStates (t+3) ≤ 12 * maxStates t := by
  unfold maxStates
  rw [show t+3+1 = t+1+3 by omega, triple (t+1) (by omega), triple t (by omega),
      Nat.mul_add 12, Nat.mul_add 12]
  refine Nat.add_le_add (Nat.add_le_add (by omega) ?_) ?_
  · rw [← Nat.mul_assoc, ← Nat.mul_assoc 12]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [show 3 * maxProd t * (3 * maxProd t) = (3*3) * (maxProd t * maxProd t) by ac_rfl,
      ← Nat.mul_assoc, ← Nat.mul_assoc 12]
    exact Nat.mul_le_mul_right _ (by omega)

private theorem tail_bound (t : Nat) (ht : 17 ≤ t) :
    3 * (4*t + 2 + (maxStates t).log2) ≤ 16 * (t+1) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t ≤ 19
    · have : t = 17 ∨ t = 18 ∨ t = 19 := by omega
      have nz : maxStates t ≠ 0 := by unfold maxStates; omega
      have lim : (maxStates t).log2 < t + 10 := by
        rw [Nat.log2_lt nz]
        rcases this with rfl | rfl | rfl <;> simp [maxStates, maxProd] <;> decide
      omega
    obtain ⟨m, rfl⟩ : ∃ m, t = m+3 := ⟨t-3, by omega⟩
    have prev := ih m (by omega) (by omega)
    have nz : maxStates (m+3) ≠ 0 := by unfold maxStates; omega
    have lim : (maxStates (m+3)).log2 < (maxStates m).log2 + 1 + 4 := by
      rw [Nat.log2_lt nz, Nat.pow_add _ _ 4]
      have hlt := @Nat.lt_log2_self (maxStates m)
      have hg := growth m (by omega)
      omega
    omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
private theorem middle (t : Nat) (lo : 10 ≤ t) (hi : t ≤ 16) :
    varBits (maxStatesVT4tM1 t) ≤ t+8 := by
  apply varBits_le_of_le
  have : t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- A common bound on the sum of two independently fixed caps. -/
theorem proper_compression_sixteen_thirds {n t : Nat} (hn : 1 ≤ n)
    (G : Graph n) (tw : TreewidthAtMost G t) :
    HasProperCompression G (16 * (t+1) / 3) := by
  by_cases lo : t ≤ 9
  · obtain ⟨k,b,h,C⟩ := proper_compression_5_le_9 lo hn G tw
    exact ⟨k,b,by omega,C⟩
  by_cases hi : t ≤ 16
  · have := middle t (by omega) hi
    exact ⟨4*t-1, varBits (maxStatesVT4tM1 t), by omega,
      proper_point_budget_vt_4t_minus_1 (by omega) hn G tw⟩
  obtain ⟨k,b,h,C⟩ := Sharp6.proper_compression_asymptotic hn (by omega) G tw
  have := tail_bound t (by omega)
  exact ⟨k,b,by omega,C⟩

end Research.Compact.Uniform
