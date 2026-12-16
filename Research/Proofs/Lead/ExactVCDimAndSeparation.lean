import Research.Proofs.Lead.LowerBound
import Research.Proofs.Lead.TreeReduction2t

namespace Research.Compact.ExactVCDimAndSeparation
open Lead Tree2t Forest1 LowerBound

/-!
# Exact Ball VC-Dimension, Sauer–Shelah Trace Barrier, and Proper/Improper Separation

This module establishes three main results for graph balls on bounded-treewidth graphs
(`TreewidthAtMost G t`):

1. **Exact Ball VC-Dimension (`VC-dim = t + 1`)**:
   - `exists_shattered_t_plus_1`: For every `t : Nat`, there exists a finite nonempty graph `G`
     with `TreewidthAtMost G t` and a vertex subset `A` of cardinality `t + 1` shattered by balls.
   - `no_shattered_t_plus_2`: For every graph `G` with `TreewidthAtMost G t`, every vertex subset
     `A` shattered by balls satisfies `setCard A ≤ t + 1`.
   - `ball_vcdim_exact`: Combined exact characterization.

2. **Sauer–Shelah Trace Barrier**:
   - `sauer_shelah`: General Sauer–Shelah lemma for finite families of binary vectors of length `m`
     that shatter no coordinate set of size `d + 1`.
   - `card_ball_traces_le` / `card_ball_traces_vertexSet_le`: On any finite vertex subset `U` of
     a graph with `TreewidthAtMost G t`, the number of distinct ball traces on `U` is at most
     `∑_{i=0}^{t+1} C(|U|, i)`.

3. **Proper vs. Improper & Zero-Bit Positive-Only Separation**:
   - `forest_positive_only_improper_2_0`: Every forest (`TreewidthAtMost G 1`) admits a
     positive-only, 0-bit improper sample compression scheme of size `k = 2, b = 0`.
   - `no_positive_only_proper_zero_bit_P4`: On the 4-vertex path `P_4` (`TreewidthAtMost P_4 1`),
     no positive-only, 0-bit proper compression scheme exists for any point budget `k : Nat`.
   - `proper_vs_improper_positive_only_separation`: Full 3-way separation showing improper
     `(2, 0)` succeeds, proper `(k, 0)` fails for all `k`, and proper `(2, 1)` succeeds.
-/

private theorem finRange_nodup_local : ∀ m : Nat, (List.finRange m).Nodup
  | 0 => List.nodup_nil
  | m + 1 => by
    rw [List.finRange_succ, List.nodup_cons]
    exact ⟨by simp [Fin.succ_ne_zero],
           (finRange_nodup_local m).map Fin.succ (fun _ _ hne e => hne (Fin.succ_inj.mp e))⟩

/-! ## Section 1: Exact Ball VC-Dimension of `TreewidthAtMost G t` -/

section ExactVCDim

/-- A vertex set `A` is shattered by balls of `G` if every subset `S ⊆ A` is the trace
    `B ∩ A` of some graph ball `B` of `G`. -/
def BallShatters {n : Nat} (G : Graph n) (A : VertexSet n) : Prop :=
  ∀ S : VertexSet n, Subset S A →
    ∃ B : VertexSet n, IsBall G B ∧ ∀ v, A v → (B v ↔ S v)

/-! ### Part 1A: Lower Bound (`∃ G` with `tw(G) ≤ t` shattering a set of size `t + 1`) -/

private theorem two_pow_pos (k : Nat) : 1 ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

private theorem testBit_all_true_imp_ge :
    ∀ (k m : Nat), (∀ i : Nat, i < k → m.testBit i = true) → 2 ^ k - 1 ≤ m
  | 0, _, _ => by simp
  | k + 1, m, h => by
    have h0 : m.testBit 0 = true := h 0 (Nat.zero_lt_succ k)
    have hodd : m % 2 = 1 := by
      rw [Nat.testBit_zero] at h0
      have hne : m % 2 ≠ 0 := by simpa using h0
      omega
    have hdiv : ∀ i : Nat, i < k → (m / 2).testBit i = true := by
      intro i hi
      have h1 := h (i + 1) (Nat.succ_lt_succ hi)
      rw [Nat.testBit_succ] at h1
      exact h1
    have ih := testBit_all_true_imp_ge k (m / 2) hdiv
    have hpow : 1 ≤ 2 ^ k := two_pow_pos k
    rw [Nat.pow_succ]
    omega

private theorem exists_false_bit_of_lt {k m : Nat} (hm : m < 2 ^ k - 1) :
    ∃ i : Nat, i < k ∧ m.testBit i = false := by
  apply Classical.byContradiction
  intro h
  have hall : ∀ i : Nat, i < k → m.testBit i = true := by
    intro i hi
    cases hb : m.testBit i with
    | true => rfl
    | false => exact False.elim (h ⟨i, hi, hb⟩)
  have hge := testBit_all_true_imp_ge k m hall
  omega

/-- Compute the bitmask in `[0, 2^k)` corresponding to predicate `P` on `{0, ..., k - 1}`. -/
private noncomputable def maskOf (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    maskOf P k + if @decide (P k) (Classical.propDecidable _) then 2 ^ k else 0

private theorem maskOf_lt (P : Nat → Prop) : ∀ k : Nat, maskOf P k < 2 ^ k
  | 0 => by simp [maskOf]
  | k + 1 => by
    dsimp [maskOf]
    have ih := maskOf_lt P k
    rw [Nat.pow_succ]
    split <;> omega

private theorem testBit_add_pow_two_lt {a k i : Nat} (hi : i < k) :
    (a + 2 ^ k).testBit i = a.testBit i := by
  have hdiv : (a + 2 ^ k) / 2 ^ i = a / 2 ^ i + 2 ^ (k - i) := by
    have hk : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hi)]
    rw [hk, Nat.add_mul_div_right _ _ (two_pow_pos i)]
  have heven : 2 ^ (k - i) % 2 = 0 := by
    obtain ⟨r, hr⟩ : ∃ r, k - i = r + 1 := ⟨k - i - 1, by omega⟩
    rw [hr, Nat.pow_succ]
    omega
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
  have hmod : (a / 2 ^ i + 2 ^ (k - i)) % 2 = (a / 2 ^ i) % 2 := by omega
  simp [hmod]

private theorem testBit_add_pow_two_eq {a k : Nat} (ha : a < 2 ^ k) :
    (a + 2 ^ k).testBit k = true := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hdiv : (a + 2 ^ k) / 2 ^ k = 1 := by
    rw [Nat.add_div_right _ (two_pow_pos k), Nat.div_eq_of_lt ha]
  simp [hdiv]

private theorem testBit_lt_pow_two_eq_false {a k : Nat} (ha : a < 2 ^ k) :
    a.testBit k = false := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  rw [Nat.div_eq_of_lt ha]
  rfl

private theorem testBit_pow_two_sub_one :
    ∀ (k i : Nat), i < k → (2 ^ k - 1).testBit i = true
  | 0, _, hi => by omega
  | k + 1, i, hi => by
    have hpk : 1 ≤ 2 ^ k := two_pow_pos k
    have heq : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [heq]
    by_cases hik : i = k
    · subst hik
      exact testBit_add_pow_two_eq (by omega)
    · rw [testBit_add_pow_two_lt (by omega)]
      exact testBit_pow_two_sub_one k i (by omega)

private theorem maskOf_testBit (P : Nat → Prop) :
    ∀ (k i : Nat), i < k → (maskOf P k).testBit i = @decide (P i) (Classical.propDecidable _)
  | 0, _, hi => by omega
  | k + 1, i, hi => by
    dsimp [maskOf]
    by_cases hik : i = k
    · subst hik
      split
      · next hp =>
        rw [testBit_add_pow_two_eq (maskOf_lt P i)]
        exact hp.symm
      · next hnp =>
        rw [Nat.add_zero, testBit_lt_pow_two_eq_false (maskOf_lt P i)]
        cases hd : @decide (P i) (Classical.propDecidable _) with
        | false => rfl
        | true => exact False.elim (hnp hd)
    · have hilt : i < k := by omega
      split
      · rw [testBit_add_pow_two_lt hilt, maskOf_testBit P k i hilt]
      · rw [Nat.add_zero, maskOf_testBit P k i hilt]

/-- Number of vertices in the `t`-treewidth shattering gadget:
    `t + 1` ground vertices (forming a clique) plus `2^(t+1) - 1` witness vertices
    (one for each proper subset of the `t + 1` ground vertices). -/
def shatterVertCount (t : Nat) : Nat := (t + 1) + (2 ^ (t + 1) - 1)

theorem shatterVertCount_pos (t : Nat) : 1 ≤ shatterVertCount t := by
  dsimp [shatterVertCount]; omega

/-- The `t`-treewidth shattering gadget `shatterGraph t`:
    - Vertices `0 .. t` form a clique `K_{t+1}` (the shattered set `A`).
    - For each `m < 2^(t+1) - 1`, vertex `t + 1 + m` is adjacent to `i ∈ {0 .. t}`
      iff bit `i` of `m` is `1`. -/
def shatterGraph (t : Nat) : Graph (shatterVertCount t) where
  adj u v :=
    (u.val < t + 1 ∧ v.val < t + 1 ∧ u ≠ v) ∨
    (u.val < t + 1 ∧ t + 1 ≤ v.val ∧ (v.val - (t + 1)).testBit u.val = true) ∨
    (t + 1 ≤ u.val ∧ v.val < t + 1 ∧ (u.val - (t + 1)).testBit v.val = true)
  symmetric u v h := by
    rcases h with ⟨hu, hv, hne⟩ | ⟨hu, hv, hb⟩ | ⟨hu, hv, hb⟩
    · exact Or.inl ⟨hv, hu, hne.symm⟩
    · exact Or.inr (Or.inr ⟨hv, hu, hb⟩)
    · exact Or.inr (Or.inl ⟨hv, hu, hb⟩)
  loopless v h := by
    rcases h with ⟨_, _, hne⟩ | ⟨hu, hv, _⟩ | ⟨hu, hv, _⟩
    · exact hne rfl
    · omega
    · omega

/-- The target shattered set `A = {0, ..., t}` inside `shatterGraph t`. -/
def shatterSet (t : Nat) : VertexSet (shatterVertCount t) :=
  fun v => v.val < t + 1

private theorem elems_filter_finRange_lt (k N : Nat) (hk : k ≤ N) :
    setCard (fun v : Fin N => v.val < k) = k := by
  classical
  let L : List (Fin N) := (List.finRange k).map fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩
  have hL_nodup : L.Nodup :=
    (finRange_nodup_local k).map _ (fun a b hne e => hne (Fin.ext (by injection e)))
  have hL_len : L.length = k := by simp [L]
  have hle1 : setCard (fun v : Fin N => v.val < k) ≤ L.length := by
    apply card_cover _ L
    intro v hv
    rw [List.mem_map]
    exact ⟨⟨v.val, hv⟩, List.mem_finRange _, Fin.ext rfl⟩
  have hle2 : L.length ≤ (elems (fun v : Fin N => v.val < k)).length := by
    apply cover hL_nodup
    intro v hv
    rw [List.mem_map] at hv
    obtain ⟨i, _, rfl⟩ := hv
    exact (mem_elems _ _).mpr i.isLt
  have hcard_eq : (elems (fun v : Fin N => v.val < k)).length =
      setCard (fun v : Fin N => v.val < k) := rfl
  omega

theorem shatterSet_card (t : Nat) : setCard (shatterSet t) = t + 1 := by
  apply elems_filter_finRange_lt (t + 1) (shatterVertCount t)
  dsimp [shatterVertCount]; omega

theorem shatterGraph_treewidth (t : Nat) : TreewidthAtMost (shatterGraph t) t := by
  let a := 2 ^ (t + 1)
  have ha_pos : 1 ≤ a := two_pow_pos (t + 1)
  have ha_ge2 : 2 ≤ a := by
    dsimp [a]; rw [Nat.pow_succ]; have := two_pow_pos t; omega
  let Fstar : ForestWitness a a := {
    parent := fun i => if i.val = 0 then none else some ⟨0, ha_pos⟩
    depth := fun i => if i.val = 0 then 0 else 1
    depth_lt := fun i => by split <;> omega
    root_depth := fun i hi => by split at hi <;> simp_all
    parent_depth := fun u v huv => by
      split at huv
      · cases huv
      · next hne => injection huv with hu; subst hu; simp [hne]
  }
  refine ⟨a, ⟨{
    forest := Fstar
    root := ⟨0, ha_pos⟩
    root_unique := fun v => by
      constructor
      · intro hv; dsimp [Fstar] at hv; split at hv
        · next h0 => exact Fin.ext h0
        · cases hv
      · intro hv; subst hv; simp [Fstar]
    bags := fun i v =>
      if i.val = 0 then v.val < t + 1
      else v.val = (t + 1) + (i.val - 1) ∨ (v.val < t + 1 ∧ (i.val - 1).testBit v.val = true)
    vertex_covered := fun v => by
      by_cases hv : v.val < t + 1
      · exact ⟨⟨0, ha_pos⟩, by simp [hv]⟩
      · have hidx : v.val - (t + 1) + 1 < a := by
          have hvlt := v.isLt; dsimp [shatterVertCount, a] at hvlt ⊢; omega
        refine ⟨⟨v.val - (t + 1) + 1, hidx⟩, ?_⟩
        simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
        left; omega
    edge_covered := fun u v huv => by
      rcases huv with ⟨hu, hv, _⟩ | ⟨hu, hv, hb⟩ | ⟨hu, hv, hb⟩
      · exact ⟨⟨0, ha_pos⟩, by simp [hu, hv]⟩
      · have hidx : v.val - (t + 1) + 1 < a := by
          have hvlt := v.isLt; dsimp [shatterVertCount, a] at hvlt ⊢; omega
        refine ⟨⟨v.val - (t + 1) + 1, hidx⟩, ?_, ?_⟩
        · simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
          right; exact ⟨hu, by simpa using hb⟩
        · simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
          left; omega
      · have hidx : u.val - (t + 1) + 1 < a := by
          have hult := u.isLt; dsimp [shatterVertCount, a] at hult ⊢; omega
        refine ⟨⟨u.val - (t + 1) + 1, hidx⟩, ?_, ?_⟩
        · simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
          left; omega
        · simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
          right; exact ⟨hv, by simpa using hb⟩
    width_bound := fun i => by
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceIte]
        exact Nat.le_of_eq (shatterSet_card t)
      · simp only [hi0, ↓reduceIte]
        have hm_lt : i.val - 1 < 2 ^ (t + 1) - 1 := by
          have hilt := i.isLt; dsimp [a] at hilt; omega
        obtain ⟨i₀, hi₀_lt, hi₀_false⟩ := exists_false_bit_of_lt hm_lt
        let w : Fin (shatterVertCount t) :=
          ⟨(t + 1) + (i.val - 1), by dsimp [shatterVertCount]; omega⟩
        let flt : List (Fin (t + 1)) :=
          (List.finRange (t + 1)).filter (fun j => decide (j.val ≠ i₀))
        let others : List (Fin (shatterVertCount t)) :=
          flt.map (fun j => ⟨j.val, by dsimp [shatterVertCount]; omega⟩)
        have hothers_le : others.length ≤ t := by
          have hsub : flt ⊆ (List.finRange (t + 1)).erase ⟨i₀, hi₀_lt⟩ := by
            intro j hj
            have hne : j ≠ ⟨i₀, hi₀_lt⟩ := by
              have h1 := (List.mem_filter.mp hj).2
              intro e; subst e; simp at h1
            have hperm := List.perm_cons_erase (List.mem_finRange ⟨i₀, hi₀_lt⟩)
            exact (List.mem_cons.mp (hperm.subset (List.mem_finRange j))).resolve_left hne
          have hcov : flt.length ≤ ((List.finRange (t + 1)).erase ⟨i₀, hi₀_lt⟩).length :=
            cover ((finRange_nodup_local (t + 1)).filter _) hsub
          have hperm := List.perm_cons_erase (List.mem_finRange ⟨i₀, hi₀_lt⟩)
          have hlen := hperm.length_eq
          rw [List.length_cons, List.length_finRange] at hlen
          have hmap : others.length = flt.length := List.length_map _
          omega
        have hcov := card_cover
          (fun v : Fin (shatterVertCount t) =>
            v.val = (t + 1) + (i.val - 1) ∨ (v.val < t + 1 ∧ (i.val - 1).testBit v.val = true))
          (w :: others)
          (by
            intro v hv
            rcases hv with hvw | ⟨hvlt, hbit⟩
            · exact List.mem_cons.mpr (Or.inl (Fin.ext hvw))
            · apply List.mem_cons.mpr; right
              rw [List.mem_map]
              refine ⟨⟨v.val, hvlt⟩, List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩, Fin.ext rfl⟩
              have hne : v.val ≠ i₀ := by intro e; rw [e, hi₀_false] at hbit; cases hbit
              simp [hne])
        simp only [List.length_cons] at hcov
        omega
    occurrences_connected := fun v => by
      intro i j hi hj
      by_cases hv : v.val < t + 1
      · have h0 : (if (⟨0, ha_pos⟩ : Fin a).val = 0 then v.val < t + 1
            else v.val = (t + 1) + ((⟨0, ha_pos⟩ : Fin a).val - 1) ∨
              (v.val < t + 1 ∧ ((⟨0, ha_pos⟩ : Fin a).val - 1).testBit v.val = true)) := by
          simp [hv]
        let Gocc := Graph.mk
          (fun x y : Fin a =>
            (ParentStep Fstar x y ∨ ParentStep Fstar y x) ∧
            (if x.val = 0 then v.val < t + 1
              else v.val = (t + 1) + (x.val - 1) ∨ (v.val < t + 1 ∧ (x.val - 1).testBit v.val = true)) ∧
            (if y.val = 0 then v.val < t + 1
              else v.val = (t + 1) + (y.val - 1) ∨ (v.val < t + 1 ∧ (y.val - 1).testBit v.val = true)))
          (fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩)
          (fun x h => by
            rcases h.1 with h1 | h1 <;> (have := Fstar.parent_depth x x h1; omega))
        have to_root : ∀ x : Fin a,
            (if x.val = 0 then v.val < t + 1
              else v.val = (t + 1) + (x.val - 1) ∨ (v.val < t + 1 ∧ (x.val - 1).testBit v.val = true)) →
            Within Gocc 1 x ⟨0, ha_pos⟩ := by
          intro x hx
          by_cases hx0 : x.val = 0
          · exact Or.inl (Fin.ext hx0)
          · exact Or.inr ⟨⟨0, ha_pos⟩, ⟨Or.inr (by dsimp [ParentStep, Fstar]; simp [hx0]), hx, h0⟩, rfl⟩
        exact ⟨2, within_join (to_root i hi) (within_reverse (to_root j hj))⟩
      · have hi_ne : i.val ≠ 0 := by intro e; simp [e, hv] at hi
        have hj_ne : j.val ≠ 0 := by intro e; simp [e, hv] at hj
        simp only [hi_ne, ↓reduceIte] at hi
        simp only [hj_ne, ↓reduceIte] at hj
        rcases hi with hi_eq | ⟨hlt, _⟩
        · rcases hj with hj_eq | ⟨hlt, _⟩
          · have hij : i = j := Fin.ext (by omega)
            subst hij; exact ⟨0, rfl⟩
          · omega
        · omega
  }⟩⟩

theorem shatterGraph_shatters (t : Nat) :
    BallShatters (shatterGraph t) (shatterSet t) := by
  classical
  intro S _
  let P : Nat → Prop := fun k => ∃ hk : k < shatterVertCount t, S ⟨k, hk⟩
  let m := maskOf P (t + 1)
  have hm_lt : m < 2 ^ (t + 1) := maskOf_lt P (t + 1)
  have hbit : ∀ i : Fin (shatterVertCount t), i.val < t + 1 →
      (m.testBit i.val = true ↔ S i) := by
    intro i hi
    have htb := maskOf_testBit P (t + 1) i.val hi
    dsimp [m]
    rw [htb]
    constructor
    · intro hd
      have hp : P i.val := @of_decide_eq_true _ (Classical.propDecidable _) hd
      obtain ⟨_, hs⟩ := hp
      exact hs
    · intro hs
      have hp : P i.val := ⟨i.isLt, hs⟩
      exact @decide_eq_true _ (Classical.propDecidable _) hp
  by_cases hm_full : m = 2 ^ (t + 1) - 1
  · -- Full set `S = A`: realized by `Ball (shatterGraph t) 0 1`.
    have h0_lt : 0 < shatterVertCount t := shatterVertCount_pos t
    let c : Fin (shatterVertCount t) := ⟨0, h0_lt⟩
    refine ⟨Ball (shatterGraph t) c 1, ⟨c, 1, fun _ => Iff.rfl⟩, ?_⟩
    intro v hv
    have hv_lt : v.val < t + 1 := hv
    have hv_S : S v := by
      rw [← hbit v hv_lt, hm_full]
      exact testBit_pow_two_sub_one (t + 1) v.val hv_lt
    constructor
    · intro _; exact hv_S
    · intro _
      refine ⟨by decide, ?_⟩
      change Within (shatterGraph t) 1 c v
      by_cases hvc : c = v
      · exact Or.inl hvc
      · exact Or.inr ⟨v, Or.inl ⟨by dsimp [c]; omega, hv_lt, hvc⟩, rfl⟩
  · -- Proper subset `m < 2^(t+1) - 1`: realized by `Ball (shatterGraph t) (t + 1 + m) 1`.
    have hm_strict : m < 2 ^ (t + 1) - 1 := by omega
    have hc_lt : (t + 1) + m < shatterVertCount t := by dsimp [shatterVertCount]; omega
    let c : Fin (shatterVertCount t) := ⟨(t + 1) + m, hc_lt⟩
    refine ⟨Ball (shatterGraph t) c 1, ⟨c, 1, fun _ => Iff.rfl⟩, ?_⟩
    intro v hv
    have hv_lt : v.val < t + 1 := hv
    rw [← hbit v hv_lt]
    constructor
    · intro hb
      have hw : Within (shatterGraph t) 1 c v := hb.2
      rcases hw with heq | ⟨x, hcx, hxv⟩
      · have hval : c.val = v.val := congrArg Fin.val heq
        dsimp [c] at hval; omega
      · subst hxv
        rcases hcx with ⟨hcu, _, _⟩ | ⟨hcu, _, _⟩ | ⟨_, _, htb⟩
        · dsimp [c] at hcu; omega
        · dsimp [c] at hcu; omega
        · dsimp [c] at htb
          simpa [Nat.add_sub_cancel_left] using htb
    · intro htb
      refine ⟨by decide, ?_⟩
      change Within (shatterGraph t) 1 c v
      refine Or.inr ⟨v, Or.inr (Or.inr ⟨by dsimp [c]; omega, hv_lt, ?_⟩), rfl⟩
      dsimp [c]
      simpa [Nat.add_sub_cancel_left] using htb

theorem exists_shattered_t_plus_1 (t : Nat) :
    ∃ n : Nat, 1 ≤ n ∧ ∃ G : Graph n, TreewidthAtMost G t ∧
      ∃ A : VertexSet n, setCard A = t + 1 ∧ BallShatters G A :=
  ⟨shatterVertCount t, shatterVertCount_pos t, shatterGraph t, shatterGraph_treewidth t,
   shatterSet t, shatterSet_card t, shatterGraph_shatters t⟩

/-! ### Part 1B: Upper Bound (`VC-dim ≤ t + 1` for every `TreewidthAtMost G t`) -/

/-- Closest vertex in `A` to `w` (if `w` can reach any vertex of `A`). -/
private noncomputable def closestInA {n : Nat} (G : Graph n) (A : VertexSet n) (w : Fin n) :
    Option (Fin n) := by
  classical
  exact if h : ∃ d, ∃ a, A a ∧ Within G d w a then
    let d₀ := Classical.choose (nat_least h)
    let hd₀ := (Classical.choose_spec (nat_least h)).1
    some (Classical.choose hd₀)
  else none

private theorem closestInA_self {n : Nat} {G : Graph n} {A : VertexSet n} {w : Fin n}
    (hw : A w) : closestInA G A w = some w := by
  classical
  have h : ∃ d, ∃ a, A a ∧ Within G d w a := ⟨0, w, hw, rfl⟩
  dsimp [closestInA]
  rw [dif_pos h]
  have hspec := Classical.choose_spec (nat_least h)
  have hd0 : Classical.choose (nat_least h) ≤ 0 := hspec.2 0 ⟨w, hw, rfl⟩
  have ha := (Classical.choose_spec hspec.1).2
  have ha0 : Within G 0 w (Classical.choose hspec.1) := within_mono ha hd0
  exact congrArg some ha0.symm

private theorem closestInA_le {n : Nat} {G : Graph n} {A : VertexSet n} {w a : Fin n} {d : Nat}
    (ha : A a) (hw : Within G d w a) :
    ∃ a₀, closestInA G A w = some a₀ ∧ A a₀ ∧ Within G d w a₀ := by
  classical
  have h : ∃ d', ∃ a', A a' ∧ Within G d' w a' := ⟨d, a, ha, hw⟩
  dsimp [closestInA]
  rw [dif_pos h]
  have hspec := Classical.choose_spec (nat_least h)
  have hdle : Classical.choose (nat_least h) ≤ d := hspec.2 d ⟨a, ha, hw⟩
  have ha₀ := Classical.choose_spec hspec.1
  exact ⟨Classical.choose hspec.1, rfl, ha₀.1, within_mono ha₀.2 hdle⟩

/-- Image of a vertex set `X` under `closestInA G A`. -/
private def closestImg {n : Nat} (G : Graph n) (A X : VertexSet n) : VertexSet n :=
  fun a => ∃ w, X w ∧ closestInA G A w = some a

private theorem closestImg_mono {n : Nat} {G : Graph n} {A X Y : VertexSet n}
    (hXY : Subset X Y) : Subset (closestImg G A X) (closestImg G A Y) :=
  fun _ ⟨w, hw, heq⟩ => ⟨w, hXY w hw, heq⟩

private theorem closestImg_mem_of_mem {n : Nat} {G : Graph n} {A X : VertexSet n} {a : Fin n}
    (hA : A a) (hX : X a) : closestImg G A X a :=
  ⟨a, hX, closestInA_self hA⟩

private theorem closestImg_card_le {n : Nat} (G : Graph n) (A X : VertexSet n) :
    setCard (closestImg G A X) ≤ setCard X := by
  classical
  let imgList : List (Fin n) := (elems X).filterMap (closestInA G A)
  have hlen : imgList.length ≤ (elems X).length := by
    have aux : ∀ (xs : List (Fin n)), (xs.filterMap (closestInA G A)).length ≤ xs.length := by
      intro xs
      induction xs with
      | nil => simp
      | cons x rest ih =>
        dsimp [List.filterMap]
        cases closestInA G A x <;> simp <;> omega
    exact aux (elems X)
  have hcov : setCard (closestImg G A X) ≤ imgList.length := by
    apply card_cover _ imgList
    intro a ⟨w, hwX, hcw⟩
    rw [List.mem_filterMap]
    exact ⟨w, (mem_elems X w).mpr hwX, hcw⟩
  exact Nat.le_trans hcov hlen

private theorem exists_uncovered_of_card_lt {n : Nat} {A F : VertexSet n}
    (hcard : setCard F < setCard A) : ∃ a : Fin n, A a ∧ ¬ F a := by
  apply Classical.byContradiction
  intro h
  have hsub : elems A ⊆ elems F := by
    intro a ha
    have hAa : A a := (mem_elems A a).mp ha
    apply (mem_elems F a).mpr
    apply Classical.byContradiction
    intro hnF
    exact h ⟨a, hAa, hnF⟩
  have hle := cover ((finRange_nodup_local n).filter _) hsub
  change setCard A ≤ setCard F at hle
  omega

/-- Key separation lemma: for any cut `S` covering all vertices of `G`, the uncovered
    elements `A \ closestImg G A S.wall` cannot lie on both sides of `S`. -/
private theorem cut_separator_one_sided {n : Nat} {G : Graph n} {A : VertexSet n}
    (hsh : BallShatters G A) (S : Cut G) (hcov : ∀ v, S.left v ∨ S.right v) :
    ¬ (∃ a₁ a₂ : Fin n,
        A a₁ ∧ ¬ closestImg G A S.wall a₁ ∧ S.left a₁ ∧
        A a₂ ∧ ¬ closestImg G A S.wall a₂ ∧ S.right a₂) := by
  rintro ⟨a₁, a₂, ha₁A, ha₁F, ha₁L, ha₂A, ha₂F, ha₂R⟩
  let T : VertexSet n := fun a => A a ∧ ¬ closestImg G A S.wall a
  obtain ⟨B, ⟨c, r, hB⟩, hreal⟩ := hsh T (fun _ ht => ht.1)
  rcases hcov c with hcL | hcR
  · have hBa₂ : Ball G c r a₂ := (hB a₂).mp ((hreal a₂ ha₂A).mpr ⟨ha₂A, ha₂F⟩)
    obtain ⟨w, l, m, hw, hcw, hwa₂, hlm⟩ := S.split hcL ha₂R hBa₂.2
    obtain ⟨a₀, hcw_eq, ha₀A, hwa₀⟩ := closestInA_le ha₂A hwa₂
    have hca₀ : Within G r.toNat c a₀ := within_mono (within_join hcw hwa₀) hlm
    have hBa₀ : B a₀ := (hB a₀).mpr ⟨hBa₂.1, hca₀⟩
    have hTa₀ : T a₀ := (hreal a₀ ha₀A).mp hBa₀
    exact hTa₀.2 ⟨w, hw, hcw_eq⟩
  · let S' : Cut G := {
      left := S.right
      right := S.left
      edge := fun x y hxy => (S.edge x y hxy).symm
    }
    have hBa₁ : Ball G c r a₁ := (hB a₁).mp ((hreal a₁ ha₁A).mpr ⟨ha₁A, ha₁F⟩)
    obtain ⟨w, l, m, hw, hcw, hwa₁, hlm⟩ := S'.split hcR ha₁L hBa₁.2
    have hwS : S.wall w := ⟨hw.2, hw.1⟩
    obtain ⟨a₀, hcw_eq, ha₀A, hwa₀⟩ := closestInA_le ha₁A hwa₁
    have hca₀ : Within G r.toNat c a₀ := within_mono (within_join hcw hwa₀) hlm
    have hBa₀ : B a₀ := (hB a₀).mpr ⟨hBa₁.1, hca₀⟩
    have hTa₀ : T a₀ := (hreal a₀ ha₀A).mp hBa₀
    exact hTa₀.2 ⟨w, hwS, hcw_eq⟩

/-- Edge cut induced by a tree decomposition bag `j` (separating `Subtree(j)` from outside). -/
private def tdSubtreeCut {a n t : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (j : Fin a) :
    Cut G where
  left v := ∃ x, InSubtree D.forest j x ∧ D.bags x v
  right v := ∃ x, ¬ InSubtree D.forest j x ∧ D.bags x v
  edge x y hxy := by
    obtain ⟨b, hbx, hby⟩ := D.edge_covered x y hxy
    by_cases hb : InSubtree D.forest j b
    · exact Or.inl ⟨⟨b, hb, hbx⟩, ⟨b, hb, hby⟩⟩
    · exact Or.inr ⟨⟨b, hb, hbx⟩, ⟨b, hb, hby⟩⟩

private theorem tdSubtreeCut_covers {a n t : Nat} {G : Graph n} (D : TreeDecomposition n t a G)
    (j : Fin a) (v : Fin n) : (tdSubtreeCut D j).left v ∨ (tdSubtreeCut D j).right v := by
  obtain ⟨x, hx⟩ := D.vertex_covered v
  by_cases hsub : InSubtree D.forest j x
  · exact Or.inl ⟨x, hsub, hx⟩
  · exact Or.inr ⟨x, hsub, hx⟩

private theorem inSubtree_of_parent {a h : Nat} {F : ForestWitness a h} {j x y : Fin a}
    (hxy : ParentStep F x y) (hx : InSubtree F j x) : InSubtree F j y := by
  rcases hx with rfl | hx
  · exact Or.inr (.parent hxy)
  · exact Or.inr (.trans hx (.parent hxy))

private theorem parent_of_exit_inSubtree {a h : Nat} {F : ForestWitness a h} {j p x y : Fin a}
    (hpj : ParentStep F p j) (hadj : ParentStep F x y ∨ ParentStep F y x)
    (hx : InSubtree F j x) (hy : ¬ InSubtree F j y) : x = j ∧ y = p := by
  rcases hadj with hxy | hyx
  · exact False.elim (hy (inSubtree_of_parent hxy hx))
  · rcases hx with hxj | hjx
    · subst hxj
      have e1 : F.parent x = some y := hyx
      have e2 : F.parent x = some p := hpj
      exact ⟨rfl, Option.some.inj (e1.symm.trans e2)⟩
    · obtain ⟨p', hp'x, hjp'⟩ := strictAncestor_iff_parent.mp hjx
      have e1 : F.parent x = some y := hyx
      have e2 : F.parent x = some p' := hp'x
      have hyp' : y = p' := Option.some.inj (e1.symm.trans e2)
      subst hyp'
      rcases hjp' with hjeq | hjy
      · exact False.elim (hy (Or.inl hjeq.symm))
      · exact False.elim (hy (Or.inr hjy))

private theorem tdSubtreeCut_wall_sub_bags {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {p j : Fin a} (hpj : ParentStep D.forest p j)
    {v : Fin n} (hw : (tdSubtreeCut D j).wall v) :
    D.bags j v ∧ D.bags p v := by
  obtain ⟨⟨x, hx_sub, hxv⟩, ⟨y, hy_nsub, hyv⟩⟩ := hw
  obtain ⟨r, hwalk⟩ := D.occurrences_connected v x y hxv hyv
  have aux : ∀ (k : Nat) (u : Fin a),
      InSubtree D.forest j u →
      Within (Graph.mk
        (fun i₁ i₂ => (ParentStep D.forest i₁ i₂ ∨ ParentStep D.forest i₂ i₁) ∧
          D.bags i₁ v ∧ D.bags i₂ v)
        (fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩)
        (fun i h => by
          rcases h.1 with h1 | h1 <;> (have := D.forest.parent_depth i i h1; omega))) k u y →
      D.bags j v ∧ D.bags p v := by
    intro k
    induction k with
    | zero =>
      intro u hu h0
      subst h0
      exact False.elim (hy_nsub hu)
    | succ k ih =>
      intro u hu hw1
      rcases hw1 with hw0 | ⟨z, ⟨hadj, huv, hzv⟩, hzy⟩
      · exact ih u hu hw0
      · by_cases hz : InSubtree D.forest j z
        · exact ih z hz hzy
        · obtain ⟨rfl, rfl⟩ := parent_of_exit_inSubtree hpj hadj hu hz
          exact ⟨huv, hzv⟩
  exact aux r x hx_sub hwalk

private theorem inSubtree_root {a n t : Nat} {G : Graph n} (D : TreeDecomposition n t a G)
    (x : Fin a) : InSubtree D.forest D.root x := by
  have aux : ∀ (d : Nat) (z : Fin a), D.forest.depth z ≤ d → InSubtree D.forest D.root z := by
    intro d
    induction d with
    | zero =>
      intro z hz
      cases hp : D.forest.parent z with
      | none => exact Or.inl ((D.root_unique z).mp hp)
      | some p =>
        have := D.forest.parent_depth p z hp
        omega
    | succ d ih =>
      intro z hz
      cases hp : D.forest.parent z with
      | none => exact Or.inl ((D.root_unique z).mp hp)
      | some p =>
        have hpd := D.forest.parent_depth p z hp
        exact inSubtree_of_parent hp (ih p (by omega))
  exact aux (D.forest.depth x) x (Nat.le_refl _)

private theorem exists_child_inSubtree {a h : Nat} {F : ForestWitness a h} {u x : Fin a}
    (hsa : StrictAncestor F u x) :
    ∃ j : Fin a, ParentStep F u j ∧ InSubtree F j x := by
  induction hsa with
  | @parent y z hyz => exact ⟨z, hyz, Or.inl rfl⟩
  | @trans y z w hyz hzw ih1 _ =>
    obtain ⟨j, huj, hjz⟩ := ih1
    refine ⟨j, huj, ?_⟩
    rcases hjz with rfl | hjz
    · exact Or.inr hzw
    · exact Or.inr (.trans hjz hzw)

/-- Upper bound: every graph of treewidth at most `t` has ball VC-dimension at most `t + 1`. -/
theorem no_shattered_t_plus_2 {n t : Nat} {G : Graph n} (htw : TreewidthAtMost G t)
    {A : VertexSet n} (hsh : BallShatters G A) :
    setCard A ≤ t + 1 := by
  obtain ⟨a, ⟨D⟩⟩ := htw
  apply Classical.byContradiction
  intro hgt
  have hA_ge : t + 2 ≤ setCard A := by omega
  have descent : ∀ (rem : Nat) (u : Fin a), a - D.forest.depth u ≤ rem →
      (u = D.root ∨
        (∀ a₀, A a₀ → ¬ closestImg G A (tdSubtreeCut D u).wall a₀ → ¬ (tdSubtreeCut D u).right a₀)) →
      False := by
    intro rem
    induction rem with
    | zero =>
      intro u hrem _
      have := D.forest.depth_lt u
      omega
    | succ rem ih =>
      intro u hrem hinv
      by_cases hchild : ∃ j : Fin a, ParentStep D.forest u j ∧
          ∃ a₀, A a₀ ∧ ¬ closestImg G A (tdSubtreeCut D j).wall a₀ ∧ (tdSubtreeCut D j).left a₀
      · obtain ⟨j, huj, a₀, ha₀A, ha₀F, ha₀L⟩ := hchild
        have hdj := D.forest.parent_depth u j huj
        have hrem_j : a - D.forest.depth j ≤ rem := by
          have := D.forest.depth_lt j; omega
        refine ih j hrem_j (Or.inr ?_)
        intro a₁ ha₁A ha₁F ha₁R
        exact cut_separator_one_sided hsh (tdSubtreeCut D j) (tdSubtreeCut_covers D j)
          ⟨a₀, a₁, ha₀A, ha₀F, ha₀L, ha₁A, ha₁F, ha₁R⟩
      · have hbag_card : setCard (closestImg G A (D.bags u)) < setCard A := by
          have h1 := closestImg_card_le G A (D.bags u)
          have h2 := D.width_bound u
          omega
        obtain ⟨a₀, ha₀A, ha₀F⟩ := exists_uncovered_of_card_lt hbag_card
        have ha₀_nbag : ¬ D.bags u a₀ := fun h => ha₀F (closestImg_mem_of_mem ha₀A h)
        obtain ⟨x, hxa₀⟩ := D.vertex_covered a₀
        have hxu : x ≠ u := fun e => ha₀_nbag (e ▸ hxa₀)
        by_cases hsub : InSubtree D.forest u x
        · have hsa : StrictAncestor D.forest u x := hsub.resolve_left hxu
          obtain ⟨j, huj, hjx⟩ := exists_child_inSubtree hsa
          have hwall_sub : Subset (tdSubtreeCut D j).wall (D.bags u) :=
            fun w hw => (tdSubtreeCut_wall_sub_bags D huj hw).2
          have ha₀Fj : ¬ closestImg G A (tdSubtreeCut D j).wall a₀ :=
            fun h => ha₀F (closestImg_mono hwall_sub a₀ h)
          exact hchild ⟨j, huj, a₀, ha₀A, ha₀Fj, ⟨x, hjx, hxa₀⟩⟩
        · rcases hinv with rfl | hnoright
          · exact hsub (inSubtree_root D x)
          · cases hp : D.forest.parent u with
            | none =>
              have huroot := (D.root_unique u).mp hp
              subst huroot
              exact hsub (inSubtree_root D x)
            | some p =>
              have hwall_sub : Subset (tdSubtreeCut D u).wall (D.bags u) :=
                fun w hw => (tdSubtreeCut_wall_sub_bags D hp hw).1
              have ha₀Fu : ¬ closestImg G A (tdSubtreeCut D u).wall a₀ :=
                fun h => ha₀F (closestImg_mono hwall_sub a₀ h)
              exact hnoright a₀ ha₀A ha₀Fu ⟨x, hsub, hxa₀⟩
  exact descent a D.root (Nat.sub_le a _) (Or.inl rfl)

/-- Combined exact ball VC-dimension characterization for bounded-treewidth graphs:
    for every `t : Nat`, the maximum shattered set size of balls on graphs with
    `TreewidthAtMost G t` is exactly `t + 1`. -/
theorem ball_vcdim_exact (t : Nat) :
    (∀ {n : Nat} {G : Graph n}, TreewidthAtMost G t →
      ∀ A : VertexSet n, BallShatters G A → setCard A ≤ t + 1) ∧
    (∃ n : Nat, 1 ≤ n ∧ ∃ G : Graph n, TreewidthAtMost G t ∧
      ∃ A : VertexSet n, setCard A = t + 1 ∧ BallShatters G A) :=
  ⟨fun htw _ hsh => no_shattered_t_plus_2 htw hsh, exists_shattered_t_plus_1 t⟩

end ExactVCDim

/-! ## Section 2: Sauer–Shelah Trace Barrier -/

section SauerShelahBarrier

/-- Binomial coefficient `C(m, r)` defined by Pascal's recurrence. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, r + 1 => binom m r + binom m (r + 1)

/-- The Sauer–Shelah bound `∑_{i=0}^{d} C(m, i)`. -/
def sauerSum (m d : Nat) : Nat :=
  ((List.range (d + 1)).map (binom m)).sum

theorem sauerSum_zero_left (d : Nat) : sauerSum 0 d = 1 := by
  induction d with
  | zero => decide
  | succ d ih =>
    unfold sauerSum at ih ⊢
    rw [List.range_succ, List.map_append, List.sum_append]
    simp [binom, ih]

theorem sauerSum_zero_right (m : Nat) : sauerSum m 0 = 1 := by
  simp [sauerSum, binom]

theorem sauerSum_succ (m d : Nat) :
    sauerSum m (d + 1) = sauerSum m d + binom m (d + 1) := by
  unfold sauerSum
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

theorem sauerSum_succ_succ (m d : Nat) :
    sauerSum (m + 1) (d + 1) = sauerSum m (d + 1) + sauerSum m d := by
  induction d with
  | zero =>
    simp only [sauerSum_succ, sauerSum_zero_right, binom]
    omega
  | succ d ih =>
    rw [sauerSum_succ (m + 1) (d + 1), ih, sauerSum_succ m (d + 1), sauerSum_succ m d]
    dsimp [binom]
    omega

/-- A family `Fs` of length-`m` Boolean vectors shatters a list of coordinates `I : List (Fin m)`
    if every Boolean pattern of length `I.length` occurs as the projection of some `v ∈ Fs`. -/
def VecShatters (m : Nat) (Fs : List (List Bool)) (I : List (Fin m)) : Prop :=
  ∀ pat : List Bool, pat.length = I.length →
    ∃ v ∈ Fs, I.map (fun i => v.getD i.val false) = pat

private def tailsWith (b : Bool) : List (List Bool) → List (List Bool)
  | [] => []
  | v :: vs =>
    match v with
    | b' :: rest => if b' = b then rest :: tailsWith b vs else tailsWith b vs
    | [] => tailsWith b vs

private theorem mem_tailsWith {b : Bool} {Fs : List (List Bool)} {rest : List Bool} :
    rest ∈ tailsWith b Fs ↔ (b :: rest) ∈ Fs := by
  induction Fs with
  | nil => simp [tailsWith]
  | cons v vs ih =>
    cases v with
    | nil =>
      simp [tailsWith, ih]
    | cons b' tail =>
      dsimp [tailsWith]
      by_cases hb : b' = b
      · subst hb
        simp only [↓reduceIte, List.mem_cons, ih, List.cons.injEq, true_and]
      · simp only [hb, ↓reduceIte, List.mem_cons, ih, List.cons.injEq]
        constructor
        · intro h; exact Or.inr h
        · rintro (⟨h1, _⟩ | h2)
          · exact False.elim (hb h1.symm)
          · exact h2

private theorem tailsWith_nodup {b : Bool} {Fs : List (List Bool)} (hnd : Fs.Nodup) :
    (tailsWith b Fs).Nodup := by
  induction Fs with
  | nil => exact List.nodup_nil
  | cons v vs ih =>
    obtain ⟨hv, hvs⟩ := List.nodup_cons.mp hnd
    cases v with
    | nil => exact ih hvs
    | cons b' tail =>
      dsimp [tailsWith]
      by_cases hb : b' = b
      · subst hb
        rw [if_pos rfl, List.nodup_cons]
        exact ⟨fun hmem => hv (mem_tailsWith.mp hmem), ih hvs⟩
      · rw [if_neg hb]
        exact ih hvs

private theorem tailsWith_length_add {m : Nat} {Fs : List (List Bool)}
    (hlen : ∀ v ∈ Fs, v.length = m + 1) :
    (tailsWith false Fs).length + (tailsWith true Fs).length = Fs.length := by
  induction Fs with
  | nil => simp [tailsWith]
  | cons v vs ih =>
    have hv : v.length = m + 1 := hlen v List.mem_cons_self
    have hvs : ∀ w ∈ vs, w.length = m + 1 := fun w hw => hlen w (List.mem_cons_of_mem v hw)
    have ih' := ih hvs
    cases v with
    | nil => simp at hv
    | cons b' tail =>
      cases b' <;> simp [tailsWith] <;> omega

private theorem filter_split_length {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length
  | [] => rfl
  | x :: xs => by
    have ih := filter_split_length p xs
    cases h : p x <;> simp [h] <;> omega

private theorem nodup_append_disj_local {α : Type} {xs ys : List α}
    (hxs : xs.Nodup) (hys : ys.Nodup) (hdisj : ∀ x, x ∈ xs → x ∉ ys) :
    (xs ++ ys).Nodup := by
  induction xs with
  | nil => simpa using hys
  | cons a rest ih =>
    obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hxs
    rw [List.cons_append, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih hrest (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
    rcases List.mem_append.mp hmem with h1 | h2
    · exact ha h1
    · exact hdisj a List.mem_cons_self h2

private theorem eq_of_getD_eq :
    ∀ {m : Nat} {v w : List Bool}, v.length = m → w.length = m →
      (∀ i : Fin m, v.getD i.val false = w.getD i.val false) → v = w
  | 0, [], [], _, _, _ => rfl
  | _ + 1, a :: as, b :: bs, hv, hw, h => by
    have hab : a = b := by
      have h0 := h ⟨0, Nat.zero_lt_succ _⟩
      simpa using h0
    subst hab
    congr 1
    apply eq_of_getD_eq (by simpa using hv) (by simpa using hw)
    intro i
    have hi := h i.succ
    simpa using hi

/-- General Sauer–Shelah Lemma: any duplicate-free family of length-`m` Boolean vectors that
    shatters no `d + 1` coordinates has cardinality at most `∑_{i=0}^{d} C(m, i)`. -/
theorem sauer_shelah :
    ∀ (m d : Nat) (Fs : List (List Bool)),
      Fs.Nodup →
      (∀ v ∈ Fs, v.length = m) →
      (∀ I : List (Fin m), I.Nodup → I.length = d + 1 → ¬ VecShatters m Fs I) →
      Fs.length ≤ sauerSum m d
  | 0, d, Fs, hnd, hlen, _ => by
    rw [sauerSum_zero_left]
    cases Fs with
    | nil => simp
    | cons v vs =>
      cases vs with
      | nil => simp
      | cons w ws =>
        have hv : v = [] := List.eq_nil_of_length_eq_zero (hlen v List.mem_cons_self)
        have hw : w = [] := List.eq_nil_of_length_eq_zero
          (hlen w (List.mem_cons_of_mem v List.mem_cons_self))
        obtain ⟨hfresh, _⟩ := List.nodup_cons.mp hnd
        exact False.elim (hfresh (hv ▸ hw ▸ List.mem_cons_self))
  | m + 1, 0, Fs, hnd, hlen, hno => by
    rw [sauerSum_zero_right]
    cases Fs with
    | nil => simp
    | cons v vs =>
      cases vs with
      | nil => simp
      | cons w ws =>
        obtain ⟨hfresh, _⟩ := List.nodup_cons.mp hnd
        have hne : v ≠ w := fun e => hfresh (e ▸ List.mem_cons_self)
        have hv : v.length = m + 1 := hlen v List.mem_cons_self
        have hw : w.length = m + 1 := hlen w (List.mem_cons_of_mem v List.mem_cons_self)
        have hdiff : ∃ i : Fin (m + 1), v.getD i.val false ≠ w.getD i.val false := by
          apply Classical.byContradiction
          intro hall
          have heq : ∀ i : Fin (m + 1), v.getD i.val false = w.getD i.val false := by
            intro i
            apply Classical.byContradiction
            intro hne_i
            exact hall ⟨i, hne_i⟩
          exact hne (eq_of_getD_eq hv hw heq)
        obtain ⟨i, hdi⟩ := hdiff
        have hsh : VecShatters (m + 1) (v :: w :: ws) [i] := by
          intro pat hpat
          cases pat with
          | nil => simp at hpat
          | cons b rest =>
            have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hpat)
            subst hrest
            by_cases hbv : v.getD i.val false = b
            · exact ⟨v, List.mem_cons_self, by rw [List.map_singleton, hbv]⟩
            · have hbw : w.getD i.val false = b := by
                cases hv_b : v.getD i.val false <;> cases hw_b : w.getD i.val false <;>
                  cases b <;> simp_all
              exact ⟨w, List.mem_cons_of_mem v List.mem_cons_self, by rw [List.map_singleton, hbw]⟩
        exact False.elim (hno [i] (by simp) rfl hsh)
  | m + 1, d + 1, Fs, hnd, hlen, hno => by
    rw [sauerSum_succ_succ]
    let F0 := tailsWith false Fs
    let F1 := tailsWith true Fs
    let Funion := F0 ++ F1.filter (fun x => decide (x ∉ F0))
    let Finter := F1.filter (fun x => decide (x ∈ F0))
    have hF0_nd : F0.Nodup := tailsWith_nodup hnd
    have hF1_nd : F1.Nodup := tailsWith_nodup hnd
    have hFunion_nd : Funion.Nodup := by
      dsimp [Funion]
      refine nodup_append_disj_local hF0_nd (hF1_nd.filter _) ?_
      intro x hx hmem
      have hnot : x ∉ F0 := of_decide_eq_true (List.mem_filter.mp hmem).2
      exact hnot hx
    have hFinter_nd : Finter.Nodup := hF1_nd.filter _
    have hlen_split : Fs.length = Funion.length + Finter.length := by
      have h1 : F0.length + F1.length = Fs.length := tailsWith_length_add hlen
      have h2 := filter_split_length (fun x => decide (x ∈ F0)) F1
      have hfilt_eq : F1.filter (fun x => !decide (x ∈ F0)) =
          F1.filter (fun x => decide (x ∉ F0)) := by
        apply List.filter_congr
        intro x _
        by_cases hx : x ∈ F0 <;> simp [hx]
      rw [hfilt_eq] at h2
      dsimp [Funion, Finter]
      rw [List.length_append]
      omega
    have hFunion_len : ∀ v ∈ Funion, v.length = m := by
      intro v hv
      rcases List.mem_append.mp hv with hv0 | hv1
      · have hmem := mem_tailsWith.mp hv0
        have := hlen _ hmem; simpa using this
      · have hmem := mem_tailsWith.mp (List.mem_filter.mp hv1).1
        have := hlen _ hmem; simpa using this
    have hFinter_len : ∀ v ∈ Finter, v.length = m := by
      intro v hv
      have hmem := mem_tailsWith.mp (List.mem_filter.mp hv).1
      have := hlen _ hmem; simpa using this
    have hFunion_no : ∀ I : List (Fin m), I.Nodup → I.length = d + 2 →
        ¬ VecShatters m Funion I := by
      intro I hInd hIlen hsh
      let I' : List (Fin (m + 1)) := I.map Fin.succ
      have hI'_nd : I'.Nodup :=
        hInd.map Fin.succ (fun _ _ hne e => hne (Fin.succ_inj.mp e))
      have hI'_len : I'.length = d + 2 := by simp [I', hIlen]
      apply hno I' hI'_nd hI'_len
      intro pat hpat
      rw [List.length_map] at hpat
      obtain ⟨tail, htail_mem, htail_proj⟩ := hsh pat hpat
      rcases List.mem_append.mp htail_mem with h0 | h1
      · refine ⟨false :: tail, mem_tailsWith.mp h0, ?_⟩
        simpa [I', List.map_map] using htail_proj
      · refine ⟨true :: tail, mem_tailsWith.mp (List.mem_filter.mp h1).1, ?_⟩
        simpa [I', List.map_map] using htail_proj
    have hFinter_no : ∀ I : List (Fin m), I.Nodup → I.length = d + 1 →
        ¬ VecShatters m Finter I := by
      intro I hInd hIlen hsh
      let I' : List (Fin (m + 1)) := ⟨0, Nat.zero_lt_succ m⟩ :: I.map Fin.succ
      have hI'_nd : I'.Nodup := by
        rw [List.nodup_cons]
        refine ⟨by simp [Fin.succ_ne_zero],
                hInd.map Fin.succ (fun _ _ hne e => hne (Fin.succ_inj.mp e))⟩
      have hI'_len : I'.length = d + 2 := by simp [I', hIlen]
      apply hno I' hI'_nd hI'_len
      intro pat hpat
      cases pat with
      | nil => simp [I'] at hpat
      | cons b rest =>
        have hrest_len : rest.length = I.length := by simp [I'] at hpat; omega
        obtain ⟨tail, htail_mem, htail_proj⟩ := hsh rest hrest_len
        have htail_F1 : tail ∈ F1 := (List.mem_filter.mp htail_mem).1
        have htail_F0 : tail ∈ F0 := of_decide_eq_true (List.mem_filter.mp htail_mem).2
        cases b with
        | false =>
          refine ⟨false :: tail, mem_tailsWith.mp htail_F0, ?_⟩
          simpa [I', List.map_map] using htail_proj
        | true =>
          refine ⟨true :: tail, mem_tailsWith.mp htail_F1, ?_⟩
          simpa [I', List.map_map] using htail_proj
    have ih1 := sauer_shelah m (d + 1) Funion hFunion_nd hFunion_len hFunion_no
    have ih2 := sauer_shelah m d Finter hFinter_nd hFinter_len hFinter_no
    omega

/-- The Boolean trace of a vertex set `B` on an ordered target list `U`. -/
noncomputable def ballTrace {n : Nat} (U : List (Fin n)) (B : VertexSet n) : List Bool := by
  classical
  exact U.map fun u => decide (B u)

private theorem ballTrace_length {n : Nat} (U : List (Fin n)) (B : VertexSet n) :
    (ballTrace U B).length = U.length := by
  classical
  simp [ballTrace]

private theorem ballTrace_getD {n : Nat} (U : List (Fin n)) (B : VertexSet n)
    (i : Fin U.length) :
    (ballTrace U B).getD i.val false = @decide (B (U[i.val]'i.isLt)) (Classical.propDecidable _) := by
  classical
  dsimp [ballTrace]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem i.isLt]
  rfl

private theorem getElem_inj_of_nodup {α : Type} :
    ∀ {xs : List α}, xs.Nodup → ∀ {i j : Nat} (hi : i < xs.length) (hj : j < xs.length),
      xs[i]'hi = xs[j]'hj → i = j
  | [], _, _, _, hi, _, _ => by simp at hi
  | a :: rest, hnd, 0, 0, _, _, _ => rfl
  | a :: rest, hnd, 0, j + 1, _, hj, heq => by
    obtain ⟨ha, _⟩ := List.nodup_cons.mp hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact False.elim (ha (heq ▸ List.getElem_mem (by simp at hj; exact hj)))
  | a :: rest, hnd, i + 1, 0, hi, _, heq => by
    obtain ⟨ha, _⟩ := List.nodup_cons.mp hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact False.elim (ha (heq.symm ▸ List.getElem_mem (by simp at hi; exact hi)))
  | a :: rest, hnd, i + 1, j + 1, hi, hj, heq => by
    obtain ⟨_, htail⟩ := List.nodup_cons.mp hnd
    have := getElem_inj_of_nodup htail (by simp at hi; exact hi) (by simp at hj; exact hj) heq
    omega

/-- Sauer–Shelah Trace Barrier for bounded-treewidth graph balls: on any duplicate-free list
    `U` of vertices in a graph with `TreewidthAtMost G t`, the number of distinct ball traces
    on `U` is at most `∑_{i=0}^{t+1} C(|U|, i)`. -/
theorem card_ball_traces_le {n t : Nat} {G : Graph n} (htw : TreewidthAtMost G t)
    (U : List (Fin n)) (hUnd : U.Nodup)
    (Bs : List (VertexSet n))
    (hBalls : ∀ B ∈ Bs, IsBall G B)
    (hDistinct : (Bs.map (ballTrace U)).Nodup) :
    Bs.length ≤ sauerSum U.length (t + 1) := by
  classical
  let Fs := Bs.map (ballTrace U)
  have hFs_len : Fs.length = Bs.length := List.length_map _
  rw [← hFs_len]
  apply sauer_shelah U.length (t + 1) Fs hDistinct
  · intro v hv
    obtain ⟨B, _, rfl⟩ := List.mem_map.mp hv
    exact ballTrace_length U B
  · intro I hInd hIlen hsh
    let A : VertexSet n := fun x => ∃ i ∈ I, U[i.val]'i.isLt = x
    have hA_card : setCard A = t + 2 := by
      let L : List (Fin n) := I.map fun i => U[i.val]'i.isLt
      have hL_nd : L.Nodup :=
        hInd.map _ (fun i j hne e => hne (Fin.ext (getElem_inj_of_nodup hUnd i.isLt j.isLt e)))
      have hL_len : L.length = t + 2 := by simp [L, hIlen]
      have hle1 : setCard A ≤ L.length := by
        apply card_cover A L
        intro x ⟨i, hi, heq⟩
        subst heq
        exact List.mem_map.mpr ⟨i, hi, rfl⟩
      have hle2 : L.length ≤ (elems A).length := by
        apply cover hL_nd
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        exact (mem_elems A _).mpr ⟨i, hi, rfl⟩
      have hcard_eq : (elems A).length = setCard A := rfl
      omega
    have hA_sh : BallShatters G A := by
      intro S _
      let pat : List Bool := I.map fun i => decide (S (U[i.val]'i.isLt))
      have hpat_len : pat.length = I.length := List.length_map _
      obtain ⟨v, hv_mem, hv_proj⟩ := hsh pat hpat_len
      obtain ⟨B, hB_mem, rfl⟩ := List.mem_map.mp hv_mem
      refine ⟨B, hBalls B hB_mem, ?_⟩
      intro x ⟨i, hiI, heq⟩
      subst heq
      have hmap_eq : ∀ (xs : List (Fin U.length)) (f g : Fin U.length → Bool),
          xs.map f = xs.map g → ∀ j ∈ xs, f j = g j := by
        intro xs f g heq j hj
        induction xs with
        | nil => cases hj
        | cons a rest ih =>
          simp only [List.map_cons, List.cons.injEq] at heq
          rcases List.mem_cons.mp hj with rfl | hrest
          · exact heq.1
          · exact ih heq.2 hrest
      have hdec := hmap_eq I (fun j => (ballTrace U B).getD j.val false)
        (fun j => decide (S (U[j.val]'j.isLt))) hv_proj i hiI
      dsimp only at hdec
      rw [ballTrace_getD U B i] at hdec
      constructor
      · intro hB
        have hdt : @decide (B (U[i.val]'i.isLt)) (Classical.propDecidable _) = true :=
          @decide_eq_true _ (Classical.propDecidable _) hB
        rw [hdt] at hdec
        exact of_decide_eq_true hdec.symm
      · intro hS
        have hdt : decide (S (U[i.val]'i.isLt)) = true := decide_eq_true hS
        rw [hdt] at hdec
        exact @of_decide_eq_true _ (Classical.propDecidable _) hdec
    have hle := no_shattered_t_plus_2 htw hA_sh
    omega

/-- Vertex-set specialization of `card_ball_traces_le`: on any subset `U : VertexSet n`,
    at most `∑_{i=0}^{t+1} C(setCard U, i)` distinct ball traces exist. -/
theorem card_ball_traces_vertexSet_le {n t : Nat} {G : Graph n} (htw : TreewidthAtMost G t)
    (U : VertexSet n) (Bs : List (VertexSet n))
    (hBalls : ∀ B ∈ Bs, IsBall G B)
    (hDistinct : (Bs.map (ballTrace (elems U))).Nodup) :
    Bs.length ≤ sauerSum (setCard U) (t + 1) :=
  card_ball_traces_le htw (elems U) ((finRange_nodup_local n).filter _) Bs hBalls hDistinct

end SauerShelahBarrier

/-! ## Section 3: Proper vs. Improper & Zero-Bit Positive-Only Separation -/

section ProperImproperSeparation

/-- A general (improper) sample compression scheme is *positive-only* if it never retains
    any negative sample points on realizable samples. -/
def PositiveOnly {n k b : Nat} {G : Graph n} (C : SampleCompression n G k b) : Prop :=
  ∀ s, Realizable G s → ∀ v, ¬ (C.compress s).1.neg v

/-- A proper sample compression scheme is *positive-only* if it never retains
    any negative sample points on realizable samples. -/
def ProperPositiveOnly {n k b : Nat} {G : Graph n} (C : ProperCompression n G k b) : Prop :=
  ∀ s, Realizable G s → ∀ v, ¬ (C.compress s).1.neg v

private def emptySample (n : Nat) : Sample n where
  pos := fun _ => False
  neg := fun _ => False
  disjoint := fun _ h => h.1

private def twoPosSample {n : Nat} (u v : Fin n) : Sample n where
  pos := fun x => x = u ∨ x = v
  neg := fun _ => False
  disjoint := fun _ h => h.2

private theorem twoPosSample_size_le {n : Nat} (u v : Fin n) :
    sampleSize (twoPosSample u v) ≤ 2 := by
  have hcov := card_cover (fun x : Fin n => (x = u ∨ x = v) ∨ False) [u, v]
    (by
      intro x hx
      rcases hx with (rfl | rfl) | hf
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem u List.mem_cons_self
      · exact False.elim hf)
  simpa [sampleSize, twoPosSample] using hcov

private theorem emptySample_size {n : Nat} : sampleSize (emptySample n) = 0 := by
  have hcov := card_cover (fun _ : Fin n => False ∨ False) []
    (by intro _ h; rcases h with hf | hf <;> exact False.elim hf)
  simpa [sampleSize, emptySample] using hcov

private theorem dist_symm_local {n : Nat} {G : Graph n} {x y : Fin n}
    (h : ∃ k, Within G k x y) : dist G x y = dist G y x := by
  have hyx : ∃ k, Within G k y x := ⟨Classical.choose h, within_reverse (Classical.choose_spec h)⟩
  apply Nat.le_antisymm
  · exact (dist_spec h).2 _ (within_reverse (dist_spec hyx).1)
  · exact (dist_spec hyx).2 _ (within_reverse (dist_spec h).1)

private theorem exists_max_pair {n : Nat} (f : Fin n → Fin n → Nat) (xs : List (Fin n))
    (hne : xs ≠ []) :
    ∃ u ∈ xs, ∃ v ∈ xs, ∀ x ∈ xs, ∀ y ∈ xs, f x y ≤ f u v := by
  have aux_one : ∀ (a : Fin n) (ys : List (Fin n)), ys ≠ [] →
      ∃ y ∈ ys, ∀ z ∈ ys, f a z ≤ f a y := by
    intro a ys hys
    induction ys with
    | nil => exact False.elim (hys rfl)
    | cons b rest ih =>
      cases rest with
      | nil => exact ⟨b, List.mem_cons_self, fun z hz => by simp at hz; subst hz; exact Nat.le_refl _⟩
      | cons c cs =>
        obtain ⟨y, hy, hmax⟩ := ih (by simp)
        by_cases hcmp : f a b ≤ f a y
        · refine ⟨y, List.mem_cons_of_mem b hy, fun z hz => ?_⟩
          rcases List.mem_cons.mp hz with rfl | hrest
          · exact hcmp
          · exact hmax z hrest
        · refine ⟨b, List.mem_cons_self, fun z hz => ?_⟩
          rcases List.mem_cons.mp hz with rfl | hrest
          · exact Nat.le_refl _
          · have := hmax z hrest; omega
  have aux_all : ∀ (as : List (Fin n)), as ≠ [] →
      ∃ u ∈ as, ∃ v ∈ xs, ∀ x ∈ as, ∀ y ∈ xs, f x y ≤ f u v := by
    intro as has
    induction as with
    | nil => exact False.elim (has rfl)
    | cons a rest ih =>
      obtain ⟨va, hva, hmax_a⟩ := aux_one a xs hne
      cases rest with
      | nil =>
        refine ⟨a, List.mem_cons_self, va, hva, fun x hx y hy => ?_⟩
        simp at hx; subst hx; exact hmax_a y hy
      | cons b bs =>
        obtain ⟨u, hu, v, hv, hmax_r⟩ := ih (by simp)
        by_cases hcmp : f a va ≤ f u v
        · refine ⟨u, List.mem_cons_of_mem a hu, v, hv, fun x hx y hy => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hrest
          · exact Nat.le_trans (hmax_a y hy) hcmp
          · exact hmax_r x hrest y hy
        · refine ⟨a, List.mem_cons_self, va, hva, fun x hx y hy => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hrest
          · exact hmax_a y hy
          · have := hmax_r x hrest y hy; omega
  exact aux_all xs hne

/-- Every forest (`TreewidthAtMost G 1`) admits a positive-only, 0-bit improper
    sample compression scheme of point budget `k = 2` and bit budget `b = 0`. -/
theorem forest_positive_only_improper_2_0 {n : Nat} {G : Graph n}
    (htw : TreewidthAtMost G 1) :
    ∃ C : SampleCompression n G 2 0, PositiveOnly C := by
  classical
  have hbridge : ∀ {a b : Fin n}, G.adj a b → IsBridge G a b :=
    fun h => tw1_every_edge_bridge htw h
  let comp (s : Sample n) : Sample n × List Bool :=
    if hne : elems s.pos ≠ [] then
      let hpair := exists_max_pair (dist G) (elems s.pos) hne
      let u := Classical.choose hpair
      let v := Classical.choose (Classical.choose_spec hpair).2
      (twoPosSample u v, [])
    else
      (emptySample n, [])
  let recon (z : Sample n × List Bool) : VertexSet n :=
    match elems z.1.pos with
    | [] => fun _ => False
    | [u] => fun x => x = u
    | u :: v :: _ => fun x => ∀ (c : Fin n) (r : Int), Ball G c r u → Ball G c r v → Ball G c r x
  refine ⟨{
    compress := comp
    reconstruct := recon
    retained := fun s _ => by
      dsimp [comp]
      split
      · next hne =>
        have hspec := Classical.choose_spec (exists_max_pair (dist G) (elems s.pos) hne)
        have hu : Classical.choose (exists_max_pair (dist G) (elems s.pos) hne) ∈ elems s.pos := hspec.1
        have hv : Classical.choose hspec.2 ∈ elems s.pos := (Classical.choose_spec hspec.2).1
        refine ⟨?_, fun _ h => False.elim h⟩
        intro x hx
        rcases hx with rfl | rfl
        · exact (mem_elems s.pos _).mp hu
        · exact (mem_elems s.pos _).mp hv
      · exact ⟨fun _ h => False.elim h, fun _ h => False.elim h⟩
    points_bound := fun s _ => by
      dsimp [comp]
      split
      · exact twoPosSample_size_le _ _
      · rw [emptySample_size]; omega
    bits_bound := fun s _ => by
      dsimp [comp]
      split <;> simp
    correct := fun s hreal => by
      obtain ⟨B, ⟨c₀, r₀, hB₀⟩, hreal₀⟩ := hreal
      dsimp [comp]
      split
      · next hne =>
        let hpair := exists_max_pair (dist G) (elems s.pos) hne
        let u := Classical.choose hpair
        let v := Classical.choose (Classical.choose_spec hpair).2
        have hu_mem : u ∈ elems s.pos := (Classical.choose_spec hpair).1
        have hv_mem : v ∈ elems s.pos := (Classical.choose_spec (Classical.choose_spec hpair).2).1
        have hmax : ∀ x ∈ elems s.pos, ∀ y ∈ elems s.pos, dist G x y ≤ dist G u v :=
          (Classical.choose_spec (Classical.choose_spec hpair).2).2
        have hu_pos : s.pos u := (mem_elems s.pos u).mp hu_mem
        have hv_pos : s.pos v := (mem_elems s.pos v).mp hv_mem
        have hreach_pos : ∀ x y, s.pos x → s.pos y → ∃ k, Within G k x y := by
          intro x y hx hy
          have hbx : Ball G c₀ r₀ x := (hB₀ x).mp (hreal₀.1 x hx)
          have hby : Ball G c₀ r₀ y := (hB₀ y).mp (hreal₀.1 y hy)
          exact ⟨r₀.toNat + r₀.toNat, within_join (within_reverse hbx.2) hby.2⟩
        -- Inspect `elems (twoPosSample u v).pos`
        dsimp [recon]
        have hu_in : u ∈ elems (twoPosSample u v).pos := (mem_elems _ u).mpr (Or.inl rfl)
        have hv_in : v ∈ elems (twoPosSample u v).pos := (mem_elems _ v).mpr (Or.inr rfl)
        cases helems : elems (twoPosSample u v).pos with
        | nil =>
          rw [helems] at hu_in; cases hu_in
        | cons a rest =>
          cases rest with
          | nil =>
            -- Only one element in `{u, v}`, so `u = v = a`, and every `x ∈ s.pos` has `dist G x a = 0`.
            have hua : u = a := by rw [helems] at hu_in; simpa using hu_in
            have hva : v = a := by rw [helems] at hv_in; simpa using hv_in
            have hvu : v = u := hva.trans hua.symm
            subst hua
            constructor
            · intro x hx
              have hreach : ∃ k, Within G k x u := hreach_pos x u hx hu_pos
              have hd_le : dist G x u ≤ dist G u u := by
                have := hmax x ((mem_elems s.pos x).mpr hx) u hu_mem
                rwa [hvu] at this
              have hduu : dist G u u = 0 := Nat.le_zero.mp ((dist_spec ⟨0, rfl⟩).2 0 rfl)
              have hw0 : Within G 0 x u := within_mono (dist_spec hreach).1 (by omega)
              exact hw0
            · intro y hy heq
              rw [heq] at hy
              exact s.disjoint u ⟨hu_pos, hy⟩
          | cons b rest2 =>
            -- `{a, b}` are the two distinct elements of `{u, v}`, so `{a, b} = {u, v}`.
            have ha_mem : a = u ∨ a = v :=
              (mem_elems _ a).mp (helems ▸ List.mem_cons_self)
            have hb_mem : b = u ∨ b = v :=
              (mem_elems _ b).mp (helems ▸ List.mem_cons_of_mem a List.mem_cons_self)
            have hab_ne : a ≠ b := by
              have hnd : (elems (twoPosSample u v).pos).Nodup := (finRange_nodup_local n).filter _
              rw [helems, List.nodup_cons] at hnd
              intro e; subst e; exact hnd.1 List.mem_cons_self
            have hab_uv : (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
              rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
              · exact False.elim (hab_ne rfl)
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨rfl, rfl⟩
              · exact False.elim (hab_ne rfl)
            have huv_ne : u ≠ v := by
              rcases hab_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hab_ne
              · exact hab_ne.symm
            have hreach_uv : ∃ k, Within G k u v := hreach_pos u v hu_pos hv_pos
            have hd_pos : 1 ≤ dist G u v := by
              by_cases hd0 : dist G u v = 0
              · have hw0 : Within G 0 u v := within_mono (dist_spec hreach_uv).1 (by omega)
                exact False.elim (huv_ne hw0)
              · omega
            obtain ⟨P, hPlen, hPseg, hPproj⟩ :=
              forest_geodesic_projection hbridge (dist G u v) hreach_uv rfl hd_pos
            constructor
            · -- Positive correctness: every `x ∈ s.pos` belongs to every ball containing `a` and `b`.
              intro x hx c r hBa hBb
              have hBu : Ball G c r u := by
                rcases hab_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
              have hBv : Ball G c r v := by
                rcases hab_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
              have hreach_uc : ∃ k, Within G k u c := ⟨r.toNat, within_reverse hBu.2⟩
              have hreach_ux : ∃ k, Within G k u x := hreach_pos u x hu_pos hx
              obtain ⟨jc, hjc_lt, hreach_Pjc, hduc, hdcv⟩ := hPproj c hreach_uc
              obtain ⟨jx, hjx_lt, hreach_Pjx, hdux, hdxv⟩ := hPproj x hreach_ux
              have hdux_le : dist G u x ≤ dist G u v :=
                hmax u hu_mem x ((mem_elems s.pos x).mpr hx)
              have hdxv_le : dist G x v ≤ dist G u v :=
                hmax x ((mem_elems s.pos x).mpr hx) v hv_mem
              have hduc_le : dist G u c ≤ r.toNat :=
                (dist_spec hreach_uc).2 r.toNat (within_reverse hBu.2)
              have hdcv_le : dist G c v ≤ r.toNat :=
                (dist_spec ⟨r.toNat, hBv.2⟩).2 r.toNat hBv.2
              have hw_c_jc : Within G (dist G (P[jc]'hjc_lt) c) c (P[jc]'hjc_lt) :=
                within_reverse (dist_spec hreach_Pjc).1
              have hw_seg := hPseg jc jx hjc_lt hjx_lt
              have hw_jx_x : Within G (dist G (P[jx]'hjx_lt) x) (P[jx]'hjx_lt) x :=
                (dist_spec hreach_Pjx).1
              have hw_cx := within_join (within_join hw_c_jc hw_seg) hw_jx_x
              have hlen_le : dist G (P[jc]'hjc_lt) c +
                  (if jc ≤ jx then jx - jc else jc - jx) +
                  dist G (P[jx]'hjx_lt) x ≤ r.toNat := by
                by_cases hle : jc ≤ jx <;> simp only [hle, ↓reduceIte] <;> omega
              exact ⟨hBu.1, within_mono hw_cx hlen_le⟩
            · -- Negative correctness: `Ball G c₀ r₀` contains `a` and `b` and avoids every `y ∈ s.neg`.
              intro y hy hball_all
              have hBa₀ : Ball G c₀ r₀ a := by
                rcases hab_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact (hB₀ u).mp (hreal₀.1 u hu_pos)
                · exact (hB₀ v).mp (hreal₀.1 v hv_pos)
              have hBb₀ : Ball G c₀ r₀ b := by
                rcases hab_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact (hB₀ v).mp (hreal₀.1 v hv_pos)
                · exact (hB₀ u).mp (hreal₀.1 u hu_pos)
              have hBy₀ : Ball G c₀ r₀ y := hball_all c₀ r₀ hBa₀ hBb₀
              exact hreal₀.2 y hy ((hB₀ y).mpr hBy₀)
      · next hemp =>
        have hempty : elems s.pos = [] := Classical.not_not.mp hemp
        have hpos_empty : ∀ x, ¬ s.pos x := by
          intro x hx
          have hmem : x ∈ elems s.pos := (mem_elems s.pos x).mpr hx
          rw [hempty] at hmem; cases hmem
        have hrec_empty : elems (emptySample n).pos = [] := by
          cases h : elems (emptySample n).pos with
          | nil => rfl
          | cons x _ =>
            have hx : (emptySample n).pos x := (mem_elems _ x).mp (h ▸ List.mem_cons_self)
            exact False.elim hx
        dsimp [recon]
        rw [hrec_empty]
        exact ⟨fun x hx => False.elim (hpos_empty x hx), fun _ _ h => h⟩
  }, fun s _ v => by
    dsimp [comp]
    split <;> exact fun h => h⟩

/-- The `n`-vertex path graph `P_n` on `Fin n`: `u` and `v` are adjacent iff `|u - v| = 1`. -/
def pathGraph (n : Nat) : Graph n where
  adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  symmetric _ _ h := h.symm
  loopless _ h := by omega

theorem pathGraph_treewidth_one {n : Nat} (hn : 1 ≤ n) :
    TreewidthAtMost (pathGraph n) 1 := by
  let Fpath : ForestWitness n n := {
    parent := fun i => if _ : i.val = 0 then none else some ⟨i.val - 1, by omega⟩
    depth := fun i => i.val
    depth_lt := fun i => i.isLt
    root_depth := fun i hi => by dsimp at hi; split at hi <;> simp_all
    parent_depth := fun u v huv => by
      dsimp at huv; split at huv
      · cases huv
      · next hne => injection huv with hu; subst hu; dsimp; omega
  }
  refine ⟨n, ⟨{
    forest := Fpath
    root := ⟨0, hn⟩
    root_unique := fun v => by
      constructor
      · intro hv; dsimp [Fpath] at hv; split at hv
        · next h0 => exact Fin.ext h0
        · cases hv
      · intro hv; subst hv; simp [Fpath]
    bags := fun i v => v.val = i.val ∨ v.val + 1 = i.val
    vertex_covered := fun v => ⟨v, Or.inl rfl⟩
    edge_covered := fun u v huv => by
      rcases huv with h | h
      · exact ⟨v, Or.inr h, Or.inl rfl⟩
      · exact ⟨u, Or.inl rfl, Or.inr h⟩
    width_bound := fun i => by
      by_cases hi0 : i.val = 0
      · have hcov := card_cover (fun v : Fin n => v.val = i.val ∨ v.val + 1 = i.val) [i]
          (by intro v hv; rcases hv with h | h; exact List.mem_cons.mpr (Or.inl (Fin.ext h)); omega)
        simpa using Nat.le_trans hcov (by decide : 1 ≤ 2)
      · let prev : Fin n := ⟨i.val - 1, by omega⟩
        have hcov := card_cover (fun v : Fin n => v.val = i.val ∨ v.val + 1 = i.val) [i, prev]
          (by
            intro v hv
            rcases hv with h | h
            · exact List.mem_cons.mpr (Or.inl (Fin.ext h))
            · exact List.mem_cons_of_mem i (List.mem_cons.mpr (Or.inl (Fin.ext (by dsimp [prev]; omega)))))
        simpa using hcov
    occurrences_connected := fun v => by
      intro i j hi hj
      let Gocc := Graph.mk
        (fun x y : Fin n =>
          (ParentStep Fpath x y ∨ ParentStep Fpath y x) ∧
          (v.val = x.val ∨ v.val + 1 = x.val) ∧
          (v.val = y.val ∨ v.val + 1 = y.val))
        (fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩)
        (fun x h => by
          rcases h.1 with h1 | h1 <;> (have := Fpath.parent_depth x x h1; omega))
      have to_v : ∀ x : Fin n, (v.val = x.val ∨ v.val + 1 = x.val) → Within Gocc 1 x v := by
        intro x hx
        rcases hx with hEq | hSucc
        · exact Or.inl (Fin.ext hEq.symm)
        · refine Or.inr ⟨v, ⟨Or.inr ?_, Or.inr hSucc, Or.inl rfl⟩, rfl⟩
          dsimp [ParentStep, Fpath]
          have hx0 : x.val ≠ 0 := by omega
          rw [if_neg hx0]
          exact congrArg some (Fin.ext (by dsimp; omega))
      exact ⟨2, within_join (to_v i hi) (within_reverse (to_v j hj))⟩
  }⟩⟩

private theorem pathGraph_within_abs :
    ∀ {n r : Nat} {u v : Fin n}, Within (pathGraph n) r u v →
      u.val ≤ v.val + r ∧ v.val ≤ u.val + r
  | _, 0, _, _, rfl => by omega
  | _, _ + 1, _, _, Or.inl h => by
    have := pathGraph_within_abs h; omega
  | _, _ + 1, _, _, Or.inr ⟨_, hux, hxv⟩ => by
    have := pathGraph_within_abs hxv
    rcases hux with h | h <;> omega

/-- On `P_4` (`0 - 1 - 2 - 3`), no graph ball contains `{1, 2}` while excluding `{0, 3}`. -/
private theorem no_ball_P4_12_not_03 :
    ¬ ∃ B : VertexSet 4, IsBall (pathGraph 4) B ∧
      B ⟨1, by decide⟩ ∧ B ⟨2, by decide⟩ ∧ ¬ B ⟨0, by decide⟩ ∧ ¬ B ⟨3, by decide⟩ := by
  rintro ⟨B, ⟨c, r, hB⟩, h1, h2, h0, h3⟩
  have hb1 : Ball (pathGraph 4) c r ⟨1, by decide⟩ := (hB _).mp h1
  have hb2 : Ball (pathGraph 4) c r ⟨2, by decide⟩ := (hB _).mp h2
  have h0' : ¬ Ball (pathGraph 4) c r ⟨0, by decide⟩ := fun h => h0 ((hB _).mpr h)
  have h3' : ¬ Ball (pathGraph 4) c r ⟨3, by decide⟩ := fun h => h3 ((hB _).mpr h)
  have hd1 := pathGraph_within_abs hb1.2
  have hd2 := pathGraph_within_abs hb2.2
  have hr : 0 ≤ r := hb1.1
  match hc : c.val with
  | 0 =>
    exact h0' ⟨hr, within_mono (show Within (pathGraph 4) 0 c ⟨0, by decide⟩ from Fin.ext hc) (Nat.zero_le _)⟩
  | 1 =>
    have hr1 : 1 ≤ r.toNat := by dsimp at hd2; omega
    have hw10 : Within (pathGraph 4) 1 c ⟨0, by decide⟩ :=
      Or.inr ⟨⟨0, by decide⟩, Or.inr (by dsimp; omega), rfl⟩
    exact h0' ⟨hr, within_mono hw10 hr1⟩
  | 2 =>
    have hr1 : 1 ≤ r.toNat := by dsimp at hd1; omega
    have hw23 : Within (pathGraph 4) 1 c ⟨3, by decide⟩ :=
      Or.inr ⟨⟨3, by decide⟩, Or.inl (by dsimp; omega), rfl⟩
    exact h3' ⟨hr, within_mono hw23 hr1⟩
  | 3 =>
    exact h3' ⟨hr, within_mono (show Within (pathGraph 4) 0 c ⟨3, by decide⟩ from Fin.ext hc) (Nat.zero_le _)⟩
  | k + 4 =>
    have := c.isLt; omega

private theorem sample_ext_local {n : Nat} {s₁ s₂ : Sample n}
    (hp : ∀ v, s₁.pos v ↔ s₂.pos v) (hn : ∀ v, s₁.neg v ↔ s₂.neg v) : s₁ = s₂ := by
  cases s₁; cases s₂
  have hp' : _ = _ := funext fun v => propext (hp v)
  have hn' : _ = _ := funext fun v => propext (hn v)
  dsimp at hp' hn'
  subst hp'; subst hn'; rfl

/-- On `P_4` (`TreewidthAtMost P_4 1`), no positive-only, 0-bit proper compression scheme
    exists for ANY point budget `k : Nat`. -/
theorem no_positive_only_proper_zero_bit_P4 (k : Nat) :
    ¬ ∃ C : ProperCompression 4 (pathGraph 4) k 0, ProperPositiveOnly C := by
  rintro ⟨C, hposOnly⟩
  -- Helper: any realizable sample has compressed bits = `[]` and `neg = ∅`.
  have hbits_nil : ∀ s, Realizable (pathGraph 4) s → (C.compress s).2 = [] :=
    fun s hr => List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (C.bits_bound s hr))
  -- Step 1: On `sEmpty = (∅, Univ)`, `C.compress sEmpty = (emptySample 4, [])`,
  -- so `C.reconstruct (emptySample 4, [])` is empty.
  let sEmpty : Sample 4 := ⟨fun _ => False, fun _ => True, fun _ h => h.1⟩
  have hrEmpty : Realizable (pathGraph 4) sEmpty := by
    refine ⟨Ball (pathGraph 4) ⟨0, by decide⟩ (-1), ⟨⟨0, by decide⟩, -1, fun _ => Iff.rfl⟩,
            fun _ h => False.elim h, fun _ _ hb => by have := hb.1; omega⟩
  have hcompEmpty : C.compress sEmpty = (emptySample 4, []) := by
    apply Prod.ext
    · apply sample_ext_local
      · intro v; constructor
        · intro h; exact (C.retained sEmpty hrEmpty).1 v h
        · intro h; exact False.elim h
      · intro v; constructor
        · intro h; exact False.elim (hposOnly sEmpty hrEmpty v h)
        · intro h; exact False.elim h
    · exact hbits_nil sEmpty hrEmpty
  have hrecEmpty : ∀ v, ¬ C.reconstruct (emptySample 4, []) v := by
    intro v hv
    have hcorr := C.correct sEmpty hrEmpty
    rw [hcompEmpty] at hcorr
    exact hcorr.2 v trivial hv
  -- Step 2: For any `v : Fin 4`, on `sSingle v = ({v}, Univ \ {v})`,
  -- `C.compress (sSingle v)` must be `(singleSample v, [])`, so `reconstruct (singleSample v, []) = {v}`.
  let singleSample (v : Fin 4) : Sample 4 := ⟨fun x => x = v, fun _ => False, fun _ h => h.2⟩
  have hrecSingle : ∀ v w : Fin 4, w ≠ v → ¬ C.reconstruct (singleSample v, []) w := by
    intro v w hne hw
    let sSingle : Sample 4 := ⟨fun x => x = v, fun x => x ≠ v, fun _ ⟨h1, h2⟩ => h2 h1⟩
    have hrSingle : Realizable (pathGraph 4) sSingle := by
      refine ⟨Ball (pathGraph 4) v 0, ⟨v, 0, fun _ => Iff.rfl⟩, ?_, ?_⟩
      · intro x hx; dsimp [sSingle] at hx; subst hx; exact ⟨by decide, rfl⟩
      · intro x hx hb; exact hx hb.2.symm
    have hcorr := C.correct sSingle hrSingle
    have hret := C.retained sSingle hrSingle
    have hneg := hposOnly sSingle hrSingle
    have hbits := hbits_nil sSingle hrSingle
    by_cases hv_ret : (C.compress sSingle).1.pos v
    · have hceq : C.compress sSingle = (singleSample v, []) := by
        apply Prod.ext
        · apply sample_ext_local
          · intro x; constructor
            · intro hx; exact hret.1 x hx
            · intro hx; subst hx; exact hv_ret
          · intro x; constructor
            · intro hx; exact False.elim (hneg x hx)
            · intro hx; exact False.elim hx
        · exact hbits
      rw [hceq] at hcorr
      exact hcorr.2 w hne hw
    · have hceq : C.compress sSingle = (emptySample 4, []) := by
        apply Prod.ext
        · apply sample_ext_local
          · intro x; constructor
            · intro hx
              have hxv : x = v := hret.1 x hx
              subst hxv; exact False.elim (hv_ret hx)
            · intro hx; exact False.elim hx
          · intro x; constructor
            · intro hx; exact False.elim (hneg x hx)
            · intro hx; exact False.elim hx
        · exact hbits
      rw [hceq] at hcorr
      exact hrecEmpty v (hcorr.1 v rfl)
  -- Step 3: Consider `s₁ = ({1, 2}, {0})` and `s₂ = ({1, 2}, {3})`.
  -- Both must compress to `(twoPosSample 1 2, [])`!
  let v0 : Fin 4 := ⟨0, by decide⟩
  let v1 : Fin 4 := ⟨1, by decide⟩
  let v2 : Fin 4 := ⟨2, by decide⟩
  let v3 : Fin 4 := ⟨3, by decide⟩
  let s1 : Sample 4 := ⟨fun x => x = v1 ∨ x = v2, fun x => x = v0,
    fun x ⟨hp, hn⟩ => by
      subst hn; rcases hp with h | h <;> (have := congrArg Fin.val h; dsimp [v0, v1, v2] at this; omega)⟩
  let s2 : Sample 4 := ⟨fun x => x = v1 ∨ x = v2, fun x => x = v3,
    fun x ⟨hp, hn⟩ => by
      subst hn; rcases hp with h | h <;> (have := congrArg Fin.val h; dsimp [v1, v2, v3] at this; omega)⟩
  have hr1 : Realizable (pathGraph 4) s1 := by
    refine ⟨Ball (pathGraph 4) v2 1, ⟨v2, 1, fun _ => Iff.rfl⟩, ?_, ?_⟩
    · intro x hx
      rcases hx with rfl | rfl
      · exact ⟨by decide, Or.inr ⟨v1, Or.inr (by decide), rfl⟩⟩
      · exact ⟨by decide, Or.inl rfl⟩
    · intro x hx hb
      subst hx
      have hd := pathGraph_within_abs hb.2
      dsimp [v0, v2] at hd; omega
  have hr2 : Realizable (pathGraph 4) s2 := by
    refine ⟨Ball (pathGraph 4) v1 1, ⟨v1, 1, fun _ => Iff.rfl⟩, ?_, ?_⟩
    · intro x hx
      rcases hx with rfl | rfl
      · exact ⟨by decide, Or.inl rfl⟩
      · exact ⟨by decide, Or.inr ⟨v2, Or.inl (by decide), rfl⟩⟩
    · intro x hx hb
      subst hx
      have hd := pathGraph_within_abs hb.2
      dsimp [v1, v3] at hd; omega
  have force_both : ∀ s : Sample 4, Realizable (pathGraph 4) s →
      (∀ x, s.pos x ↔ x = v1 ∨ x = v2) →
      C.compress s = (twoPosSample v1 v2, []) := by
    intro s hr hpos_iff
    have hcorr := C.correct s hr
    have hret := C.retained s hr
    have hneg := hposOnly s hr
    have hbits := hbits_nil s hr
    have hv1 : (C.compress s).1.pos v1 := by
      apply Classical.byContradiction
      intro hn1
      by_cases h2 : (C.compress s).1.pos v2
      · have hceq : C.compress s = (singleSample v2, []) := by
          apply Prod.ext
          · apply sample_ext_local
            · intro x; constructor
              · intro hx
                rcases (hpos_iff x).mp (hret.1 x hx) with rfl | rfl
                · exact False.elim (hn1 hx)
                · rfl
              · intro hx; subst hx; exact h2
            · intro x; constructor
              · intro hx; exact False.elim (hneg x hx)
              · intro hx; exact False.elim hx
          · exact hbits
        rw [hceq] at hcorr
        exact hrecSingle v2 v1 (by decide) (hcorr.1 v1 ((hpos_iff v1).mpr (Or.inl rfl)))
      · have hceq : C.compress s = (emptySample 4, []) := by
          apply Prod.ext
          · apply sample_ext_local
            · intro x; constructor
              · intro hx
                rcases (hpos_iff x).mp (hret.1 x hx) with rfl | rfl
                · exact False.elim (hn1 hx)
                · exact False.elim (h2 hx)
              · intro hx; exact False.elim hx
            · intro x; constructor
              · intro hx; exact False.elim (hneg x hx)
              · intro hx; exact False.elim hx
          · exact hbits
        rw [hceq] at hcorr
        exact hrecEmpty v1 (hcorr.1 v1 ((hpos_iff v1).mpr (Or.inl rfl)))
    have hv2 : (C.compress s).1.pos v2 := by
      apply Classical.byContradiction
      intro hn2
      have hceq : C.compress s = (singleSample v1, []) := by
        apply Prod.ext
        · apply sample_ext_local
          · intro x; constructor
            · intro hx
              rcases (hpos_iff x).mp (hret.1 x hx) with rfl | rfl
              · rfl
              · exact False.elim (hn2 hx)
            · intro hx; subst hx; exact hv1
          · intro x; constructor
            · intro hx; exact False.elim (hneg x hx)
            · intro hx; exact False.elim hx
        · exact hbits
      rw [hceq] at hcorr
      exact hrecSingle v1 v2 (by decide) (hcorr.1 v2 ((hpos_iff v2).mpr (Or.inr rfl)))
    apply Prod.ext
    · apply sample_ext_local
      · intro x; constructor
        · intro hx; exact (hpos_iff x).mp (hret.1 x hx)
        · rintro (rfl | rfl); exact hv1; exact hv2
      · intro x; constructor
        · intro hx; exact False.elim (hneg x hx)
        · intro hx; exact False.elim hx
    · exact hbits
  have hcomp1 := force_both s1 hr1 (fun _ => Iff.rfl)
  have hcomp2 := force_both s2 hr2 (fun _ => Iff.rfl)
  have hcorr1 := C.correct s1 hr1
  have hcorr2 := C.correct s2 hr2
  rw [hcomp1] at hcorr1
  rw [hcomp2] at hcorr2
  exact no_ball_P4_12_not_03
    ⟨C.reconstruct (twoPosSample v1 v2, []), C.proper _,
     hcorr1.1 v1 (Or.inl rfl), hcorr1.1 v2 (Or.inr rfl),
     hcorr1.2 v0 rfl, hcorr2.2 v3 rfl⟩

/-- Complete 3-way separation on `TreewidthAtMost G 1` (witnessed by `P_4`):
    1. Positive-only improper `(k = 2, b = 0)` compression succeeds (for all forests).
    2. Positive-only proper `(k, b = 0)` compression fails for EVERY `k : Nat`.
    3. Proper `(k = 2, b = 1)` compression succeeds (matching `ForestWidthOne.width_one`). -/
theorem proper_vs_improper_positive_only_separation :
    ∃ (n : Nat) (G : Graph n),
      1 ≤ n ∧ TreewidthAtMost G 1 ∧
      (∃ C : SampleCompression n G 2 0, PositiveOnly C) ∧
      (∀ k : Nat, ¬ ∃ C : ProperCompression n G k 0, ProperPositiveOnly C) ∧
      Nonempty (ProperCompression n G 2 1) := by
  have htw : TreewidthAtMost (pathGraph 4) 1 := pathGraph_treewidth_one (by decide)
  exact ⟨4, pathGraph 4, by decide, htw,
    forest_positive_only_improper_2_0 htw,
    no_positive_only_proper_zero_bit_P4,
    width_one ⟨0, by decide⟩ htw⟩

end ProperImproperSeparation

end Research.Compact.ExactVCDimAndSeparation
