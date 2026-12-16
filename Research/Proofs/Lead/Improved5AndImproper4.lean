import Research.Definitions
import Research.Proofs.Lead.Improved6
import Research.Proofs.Lead.Sub4tProper
import Research.Proofs.Lead.Improved7
import Research.Proofs.Lead.ForestExact2

/-!
# Variable-Length Bitstrings, Uniform `4(t + 1)` Improper Compression, and Tighter Proper Bounds

This module pushes BOTH the proper (`HasProperCompression`) and improper (`HasSampleCompression`)
graph-ball sample compression frontiers strictly tighter by combining three ingredients:

1. **Variable-Length Bitstrings (`varWord`, `varBits`, `encodeVarIdx`)**:
   Since `ProperCompression.bits_bound` and `SampleCompression.bits_bound` only require
   `(compress s).2.length ≤ b`, the bijective encoding `varWord : Nat → List Bool`
   (`0 ↦ []`, `x + 1 ↦ decide (x % 2 = 1) :: varWord (x / 2)`) packs `2^(b + 1) - 1` states into
   length `≤ b` bitstrings — an unconditional free `-1` bit over fixed-length `word b x`.

2. **1-Anchor `exitGraph` Absorption on Binary Virtual Trees (`bridge_exit_absorb_witness`)**:
   On a binary virtual-tree bridge edge `(pHi, pLo) ∈ vEdges D.forest S`, whenever `|U| = 2t`
   (`t ≥ 2`), the `2t`-wall splits disjointly into `W_hi ∪ W_lo` with `W_lo ⊆ D.bags pLo'`. Any
   `x₀ ∈ W_lo` exits into `Sub(pLo)`, so `f x₀ ∈ U` already anchors one branch of `pLo`,
   dropping the required external anchors from `≤ 3` to `≤ 2`.

3. **Uniform `4(t + 1)` Positive-Only Improper Compression (`improper_compression_4_all`)**:
   All 5 non-bridge virtual-tree cut families (`bag`, `aboveRoot`, `child`, `copyAbove`,
   `copyBelow`) have `S.wall ⊆ D.bags v` for a single virtual-tree node `v ∈ VTree D.forest Fs`
   and collapse via `widenCut` into just 2 bag buckets (`Fm` and `VBrOnly Fm`) plus 1 `bridge`
   bucket (`vEdges Fm` with `exitHitFibers`). With `0` negative witnesses, `k = 2t + 2`, and
   `varWord`, this achieves `k + b ≤ 4(t + 1)` for all `t ∈ {2..9}`, closing the gap to
   `Improved7.improper_compression_4_ge_10` and proving uniform `4(t + 1)` for ALL `t ≥ 0`.
-/

namespace Research.Compact.Improved5AndImproper4

open Research Lead A0031 Nested UniqueHit PathAdhesion Improved8 Improved7 Improved6 Sub4tProper LowerBound

/-! ## Section 1: Variable-Length Bitstrings (`2^(b+1) - 1` states in `≤ b` bits) -/

section VarLenCoding

/-- Bijective variable-length binary encoding `Nat → List Bool`:
    `0 ↦ []`, `1 ↦ [false]`, `2 ↦ [true]`, `3 ↦ [false, false]`, ...
    Every `x < 2^(b + 1) - 1` encodes to a list of length `≤ b`. -/
def varWord : Nat → List Bool
  | 0 => []
  | x + 1 => decide (x % 2 = 1) :: varWord (x / 2)

/-- `varWord` is globally injective on `Nat`. -/
theorem varWord_inj : ∀ {x y : Nat}, varWord x = varWord y → x = y := by
  intro x
  refine Nat.strongRecOn (motive := fun x => ∀ {y : Nat}, varWord x = varWord y → x = y) x ?_
  intro x ih y heq
  cases x with
  | zero =>
    cases y with
    | zero => rfl
    | succ y' => simp [varWord] at heq
  | succ x' =>
    cases y with
    | zero => simp [varWord] at heq
    | succ y' =>
      simp only [varWord, List.cons.injEq] at heq
      have hdiv : x' / 2 = y' / 2 := ih (x' / 2) (by omega) heq.2
      have hmod : x' % 2 = y' % 2 := by
        have h1 : x' % 2 = 0 ∨ x' % 2 = 1 := by omega
        have h2 : y' % 2 = 0 ∨ y' % 2 = 1 := by omega
        rcases h1 with hx | hx <;> rcases h2 with hy | hy <;> simp [hx, hy] at heq ⊢
      omega

/-- Every `x < 2^(b + 1) - 1` has `(varWord x).length ≤ b`. -/
theorem varWord_length_le : ∀ (b x : Nat), x < 2 ^ (b + 1) - 1 → (varWord x).length ≤ b := by
  intro b
  induction b with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by omega
    subst hx0
    simp [varWord]
  | succ b ih =>
    intro x hx
    cases x with
    | zero => simp [varWord]
    | succ x' =>
      simp only [varWord, List.length_cons]
      have hpow : 2 ^ (b + 1 + 1) = 2 * 2 ^ (b + 1) := by
        rw [Nat.pow_succ]; omega
      have hpos : 1 ≤ 2 ^ (b + 1) := Nat.one_le_pow _ _ (by omega)
      have hdiv : x' / 2 < 2 ^ (b + 1) - 1 := by omega
      have hih := ih (x' / 2) hdiv
      omega

/-- Minimum variable-length bit budget `b` such that `M ≤ 2^(b + 1) - 1`. -/
noncomputable def varBits (M : Nat) : Nat :=
  if M ≤ 1 then 0 else ceilLog2 (M + 1) - 1

theorem le_two_pow_varBits_sub_one (M : Nat) : M ≤ 2 ^ (varBits M + 1) - 1 := by
  unfold varBits
  split
  · omega
  · next h =>
    have hge2 : 2 ≤ M := by omega
    have hcl : M + 1 ≤ 2 ^ ceilLog2 (M + 1) := le_two_pow_ceilLog2 (M + 1)
    have hcl_pos : 1 ≤ ceilLog2 (M + 1) := by
      refine Classical.byContradiction fun hc => ?_
      have h0 : ceilLog2 (M + 1) = 0 := by omega
      rw [h0] at hcl
      simp at hcl
      omega
    have heq : ceilLog2 (M + 1) - 1 + 1 = ceilLog2 (M + 1) := by omega
    rw [heq]
    omega

theorem varBits_le_of_le {M b : Nat} (h : M ≤ 2 ^ (b + 1) - 1) : varBits M ≤ b := by
  unfold varBits
  split
  · exact Nat.zero_le b
  · next hgt =>
    have hpow : 1 ≤ 2 ^ (b + 1) := Nat.one_le_pow _ _ (by omega)
    have h1 : M + 1 ≤ 2 ^ (b + 1) := by omega
    have h2 : ceilLog2 (M + 1) ≤ b + 1 := ceilLog2_le h1
    omega

/-- Variable-length index encoding of `a` inside candidate list `xs`. -/
def encodeVarIdx {α : Type} [DecidableEq α] (xs : List α) (a : α) : List Bool :=
  varWord (xs.idxOf a)

theorem encodeVarIdx_length_le {α : Type} [DecidableEq α] {b : Nat} {xs : List α} {a : α}
    (hxs : xs.length ≤ 2 ^ (b + 1) - 1) (ha : a ∈ xs) :
    (encodeVarIdx xs a).length ≤ b := by
  apply varWord_length_le
  have hlt : xs.idxOf a < xs.length := List.idxOf_lt_length_iff.mpr ha
  omega

theorem encodeVarIdx_inj {α : Type} [DecidableEq α] {xs : List α} {a1 a2 : α}
    (h1 : a1 ∈ xs) (h2 : a2 ∈ xs) (heq : encodeVarIdx xs a1 = encodeVarIdx xs a2) :
    a1 = a2 :=
  idxOf_inj h1 h2 (varWord_inj heq)

end VarLenCoding

/-! ## Section 2: Wall Widening and 1-Anchor `exitGraph` Absorption on Binary Virtual Trees -/

section BridgeExitAbsorption

/-- Widening any cut `S` with `S.wall ⊆ W` by adding `W` to both `left` and `right` yields
    a valid cut with `wall = W`, preserving `left` and `right`. -/
def widenCut {n : Nat} {G : Graph n} (S : Cut G) (W : VertexSet n) : Cut G where
  left := fun x => S.left x ∨ W x
  right := fun x => S.right x ∨ W x
  edge := fun x y hxy => by
    rcases S.edge x y hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨Or.inl hx, Or.inl hy⟩
    · exact Or.inr ⟨Or.inl hx, Or.inl hy⟩

theorem widenCut_wall_eq {n : Nat} {G : Graph n} (S : Cut G) (W : VertexSet n)
    (hsub : Subset S.wall W) :
    (widenCut S W).wall = W := by
  funext x
  apply propext
  constructor
  · rintro ⟨hl | hw, hr | hw'⟩
    · exact hsub x ⟨hl, hr⟩
    · exact hw'
    · exact hw
    · exact hw
  · intro hw
    exact ⟨Or.inr hw, Or.inr hw⟩

/-- `hitFibers` depends only on `S.wall`. -/
private theorem reach_iff_of_wall_eq {n : Nat} {G : Graph n} {S₁ S₂ : Cut G}
    (hwall : S₁.wall = S₂.wall) (U : VertexSet n) (w : Fin n) :
    Reach S₁ U w ↔ Reach S₂ U w := by
  unfold Reach level; rw [hwall]

private theorem minLvl_eq_of_wall_eq {n : Nat} {G : Graph n} {S₁ S₂ : Cut G}
    (hwall : S₁.wall = S₂.wall) (U : VertexSet n) (w : Fin n) :
    minLvl S₁ U w = minLvl S₂ U w := by
  unfold minLvl
  by_cases h1 : Reach S₁ U w
  · have h2 : Reach S₂ U w := (reach_iff_of_wall_eq hwall U w).mp h1
    rw [dif_pos h1, dif_pos h2]
    have hs1 := (nat_least h1).choose_spec
    have hs2 := (nat_least h2).choose_spec
    have hle1 : (nat_least h1).choose ≤ (nat_least h2).choose :=
      hs1.2 _ (by obtain ⟨y, hyU, hlv⟩ := hs2.1; exact ⟨y, hyU, by unfold level at hlv ⊢; rwa [hwall]⟩)
    have hle2 : (nat_least h2).choose ≤ (nat_least h1).choose :=
      hs2.2 _ (by obtain ⟨y, hyU, hlv⟩ := hs1.1; exact ⟨y, hyU, by unfold level at hlv ⊢; rwa [← hwall]⟩)
    omega
  · have h2 : ¬ Reach S₂ U w := fun h => h1 ((reach_iff_of_wall_eq hwall U w).mpr h)
    rw [dif_neg h1, dif_neg h2]

theorem hitFibers_eq_of_wall_eq {n : Nat} {G : Graph n} {S₁ S₂ : Cut G}
    (hwall : S₁.wall = S₂.wall) (U : VertexSet n) :
    hitFibers S₁ U = hitFibers S₂ U := by
  unfold hitFibers
  congr 1; funext a
  unfold UniqueHit level
  simp only [reach_iff_of_wall_eq hwall, minLvl_eq_of_wall_eq hwall, hwall]

/-- `core` depends only on `S.wall`. -/
theorem core_eq_of_wall_eq {n : Nat} {G : Graph n} {S₁ S₂ : Cut G}
    (hwall : S₁.wall = S₂.wall) (O U : VertexSet n) :
    core S₁ O U = core S₂ O U := by
  unfold core level
  simp [hwall]

/-- Every non-bridge `VTCutSpec` has wall contained in a single bag `D.bags v`. -/
theorem evalVTCut_wall_sub_bag {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) :
    (∀ v, Subset (evalVTCut D (.bag v)).wall (D.bags v)) ∧
    (∀ r, Subset (evalVTCut D (.aboveRoot r)).wall (D.bags r)) ∧
    (∀ v q, Subset (evalVTCut D (.child v q)).wall (D.bags v)) ∧
    (∀ v, Subset (evalVTCut D (.copyAbove v)).wall (D.bags v)) ∧
    (∀ pHi pLo, Subset (evalVTCut D (.copyBelow pHi pLo)).wall (D.bags pHi)) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v x hx; exact hx.1
  · intro r
    exact regionCut_wall_sub D (fun i => ¬ InSubtree D.forest r i) (D.bags r) (by
      intro u v hadj hRu hRv x _ hvx
      have hv_in : InSubtree D.forest r v := Classical.byContradiction hRv
      rcases hadj with hp | hp
      · rcases hv_in with rfl | hs
        · exact hvx
        · exact False.elim (hRu (strictAncestor_parent_cases hs hp))
      · exact False.elim (hRu (inSubtree_trans hv_in (inSubtree_of_parent hp))))
  · intro v q
    dsimp [evalVTCut]
    by_cases hq : ParentStep D.forest v q
    · rw [if_pos hq]
      exact regionCut_wall_sub D (fun i => InSubtree D.forest q i) (D.bags v) (by
        intro u w hadj hRu hRw x _ hwx
        rcases hadj with hp | hp
        · exact False.elim (hRw (inSubtree_trans hRu (inSubtree_of_parent hp)))
        · rcases hRu with rfl | hs
          · change D.forest.parent q = some w at hp
            change D.forest.parent q = some v at hq
            rw [hq] at hp; injection hp with heq; subst heq; exact hwx
          · exact False.elim (hRw (strictAncestor_parent_cases hs hp)))
    · rw [if_neg hq]; intro x hx; exact hx.1
  · intro v
    let v' := topSameBag D v
    have hv' := topSameBag_spec D v
    exact regionCut_wall_sub D
      (fun i => InSubtree D.forest v' i ∧ ¬ InSubtree D.forest v i) (D.bags v) (by
      intro u w hadj hRu hRw x hux hwx
      rcases hadj with hp | hp
      · have hwv' : InSubtree D.forest v' w := inSubtree_trans hRu.1 (inSubtree_of_parent hp)
        have hwv : InSubtree D.forest v w := Classical.byContradiction fun hn => hRw ⟨hwv', hn⟩
        rcases hwv with rfl | hs
        · exact hwx
        · exact False.elim (hRu.2 (strictAncestor_parent_cases hs hp))
      · rcases hRu.1 with rfl | hs
        · rw [hv'.2.1] at hux; exact hux
        · have hwv' : InSubtree D.forest v' w := strictAncestor_parent_cases hs hp
          have hwnv : ¬ InSubtree D.forest v w := fun h => hRu.2 (inSubtree_trans h (inSubtree_of_parent hp))
          exact False.elim (hRw ⟨hwv', hwnv⟩))
  · intro pHi pLo
    dsimp [evalVTCut]
    by_cases h : StrictAncestor D.forest pHi pLo
    · rw [if_pos h]
      by_cases hne : D.bags pHi ≠ D.bags pLo
      · rw [if_pos hne]
        have hqHi := stepToward_spec h
        have hb := botSameBag_spec D h hne
        have hqHi' := stepToward_spec hb.2.1
        exact regionCut_wall_sub D
          (fun i => InSubtree D.forest (stepToward D.forest pHi pLo) i ∧
            ¬ InSubtree D.forest (stepToward D.forest (botSameBag D pHi pLo) pLo) i)
          (D.bags pHi) (by
          intro u w hadj hRu hRw x hux hwx
          rcases hadj with hp | hp
          · have hw1 := inSubtree_trans hRu.1 (inSubtree_of_parent hp)
            have hw2 := Classical.byContradiction fun hn => hRw ⟨hw1, hn⟩
            rcases hw2 with rfl | hs
            · change D.forest.parent _ = some u at hp
              have hpar' : D.forest.parent _ = some (botSameBag D pHi pLo) := hqHi'.1
              rw [hpar'] at hp; injection hp with heq; subst heq
              rw [hb.2.2.1] at hux; exact hux
            · exact False.elim (hRu.2 (strictAncestor_parent_cases hs hp))
          · rcases hRu.1 with rfl | hs
            · change D.forest.parent _ = some w at hp
              have hpar : D.forest.parent _ = some pHi := hqHi.1
              rw [hpar] at hp; injection hp with heq; subst heq; exact hwx
            · have hw1 := strictAncestor_parent_cases hs hp
              have hw2 : ¬ InSubtree D.forest (stepToward D.forest (botSameBag D pHi pLo) pLo) w :=
                fun h' => hRu.2 (inSubtree_trans h' (inSubtree_of_parent hp))
              exact False.elim (hRw ⟨hw1, hw2⟩))
      · rw [if_neg hne]
        have heq_bags : D.bags pHi = D.bags pLo := Classical.byContradiction hne
        have hqHi := stepToward_spec h
        exact regionCut_wall_sub D
          (fun i => InSubtree D.forest (stepToward D.forest pHi pLo) i ∧
            ¬ InSubtree D.forest pLo i) (D.bags pHi) (by
          intro u w hadj hRu hRw x _ hwx
          rcases hadj with hp | hp
          · have hw1 := inSubtree_trans hRu.1 (inSubtree_of_parent hp)
            have hw2 := Classical.byContradiction fun hn => hRw ⟨hw1, hn⟩
            rcases hw2 with rfl | hs
            · rw [heq_bags]; exact hwx
            · exact False.elim (hRu.2 (strictAncestor_parent_cases hs hp))
          · rcases hRu.1 with rfl | hs
            · change D.forest.parent _ = some w at hp
              have hpar : D.forest.parent _ = some pHi := hqHi.1
              rw [hpar] at hp; injection hp with heq; subst heq; exact hwx
            · have hw1 := strictAncestor_parent_cases hs hp
              have hw2 : ¬ InSubtree D.forest pLo w :=
                fun h' => hRu.2 (inSubtree_trans h' (inSubtree_of_parent hp))
              exact False.elim (hRw ⟨hw1, hw2⟩))
    · rw [if_neg h]; intro x hx; exact hx.1

/-- Along any path in `D.forest` from inside `Sub(q)` to outside `Sub(q)` where `ParentStep p q`,
    every vertex contained in both endpoints belongs to `D.bags p ∧ D.bags q`. -/
private theorem path_crosses_local {a : Nat} {T : Graph a} {R : Fin a → Prop}
    {k : Nat} {i j : Fin a} (hp : Within T k i j) (hi : R i) (hj : ¬ R j) :
    ∃ u v, T.adj u v ∧ R u ∧ ¬ R v := by
  induction k generalizing i with
  | zero =>
    change i = j at hp
    exact False.elim (hj (hp ▸ hi))
  | succ k ih =>
    rcases hp with hle | ⟨z, hiz, hzj⟩
    · exact ih hle hi
    · by_cases hz : R z
      · exact ih hzj hz
      · exact ⟨i, z, hiz, hi, hz⟩

private theorem bag_crosses_edge {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {p q i j : Fin a}
    (hpq : ParentStep D.forest p q) (hi : InSubtree D.forest q i) (hj : ¬ InSubtree D.forest q j)
    {x : Fin n} (hxi : D.bags i x) (hxj : D.bags j x) :
    D.bags p x ∧ D.bags q x := by
  obtain ⟨k, hk⟩ := D.occurrences_connected x i j hxi hxj
  obtain ⟨u, w, huw, hqu, hqw⟩ := path_crosses_local hk hi hj
  rcases huw.1 with hpar | hpar
  · exact False.elim (hqw (inSubtree_trans hqu (inSubtree_of_parent hpar)))
  · rcases hqu with rfl | hs
    · change D.forest.parent q = some w at hpar
      change D.forest.parent q = some p at hpq
      rw [hpq] at hpar; injection hpar with heq; subst heq
      exact ⟨huw.2.2, huw.2.1⟩
    · exact False.elim (hqw (strictAncestor_parent_cases hs hpar))

/-- Along a path in `exitGraph G S x₀` starting at `x₀` where `S = regionCut D R`,
    `R i ↔ InSubtree qHi' i ∧ ¬ InSubtree pLo' i`, `StrictAncestor qHi' pLo'`,
    `D.bags pLo' x₀`, and `x₀ ∉ D.bags pHi' ∩ D.bags qHi'`,
    every reached vertex `y` has `InSubtree D.forest qHi' (home D y)`. -/
private theorem exit_path_stays_in_qHi' {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {pHi' qHi' pLo' : Fin a}
    (hpq : ParentStep D.forest pHi' qHi') (hqlo : StrictAncestor D.forest qHi' pLo')
    {x₀ : Fin n} (hx₀_lo : D.bags pLo' x₀) (hx₀_nwhi : ¬ (D.bags pHi' x₀ ∧ D.bags qHi' x₀)) :
    let R : Fin a → Prop := fun i => InSubtree D.forest qHi' i ∧ ¬ InSubtree D.forest pLo' i
    let S := regionCut D R
    ∀ (k : Nat) (y : Fin n), Within (exitGraph G S x₀) k x₀ y →
      InSubtree D.forest qHi' (home D y) := by
  intro R S
  have hx₀_all : ∀ j, D.bags j x₀ → InSubtree D.forest qHi' j := by
    intro j hj
    refine Classical.byContradiction fun hnj => ?_
    exact hx₀_nwhi (bag_crosses_edge D hpq (Or.inr hqlo) hnj hx₀_lo hj)
  have hall_lo : ∀ v : Fin n, ¬ S.left v → (∃ i, InSubtree D.forest pLo' i ∧ D.bags i v) →
      ∀ j, D.bags j v → InSubtree D.forest pLo' j := by
    intro v hnl ⟨i, hi, hvi⟩ j hvj
    refine Classical.byContradiction fun hnj => ?_
    obtain ⟨m, hm⟩ := D.occurrences_connected v i j hvi hvj
    obtain ⟨u, w, huw, hiu, hlw⟩ := path_crosses_local hm hi hnj
    rcases huw.1 with hpar | hpar
    · exact hlw (inSubtree_trans hiu (inSubtree_of_parent hpar))
    · rcases hiu with rfl | hs
      · have hqw : InSubtree D.forest qHi' w := strictAncestor_parent_cases hqlo hpar
        exact hnl ⟨w, ⟨hqw, hlw⟩, huw.2.2⟩
      · exact hlw (strictAncestor_parent_cases hs hpar)
  have hinv : ∀ (k : Nat) (u y : Fin n), Within (exitGraph G S x₀) k u y →
      (u = x₀ ∨ ∀ j, D.bags j u → InSubtree D.forest pLo' j) →
      (y = x₀ ∨ ∀ j, D.bags j y → InSubtree D.forest pLo' j) := by
    intro k
    induction k with
    | zero =>
      intro u y huy hu
      change u = y at huy
      exact huy ▸ hu
    | succ k ih =>
      intro u y huy hu
      rcases huy with hle | ⟨z, huz, hzy⟩
      · exact ih u y hle hu
      · apply ih z y hzy
        by_cases hzx : z = x₀
        · exact Or.inl hzx
        · right
          have hnz : ¬ S.left z := by
            rcases huz.2.2 with h | h
            · exact False.elim (hzx h)
            · exact h
          obtain ⟨m, hmu, hmz⟩ := D.edge_covered u z huz.1
          have hm_lo : InSubtree D.forest pLo' m := by
            rcases hu with hu_eq | hall
            · subst u
              have hm_q : InSubtree D.forest qHi' m := hx₀_all m hmu
              refine Classical.byContradiction fun hnm => ?_
              exact hnz ⟨m, ⟨hm_q, hnm⟩, hmz⟩
            · exact hall m hmu
          exact hall_lo z hnz ⟨m, hm_lo, hmz⟩
  intro k y hky
  rcases hinv k x₀ y hky (Or.inl rfl) with hy_eq | hall
  · rw [hy_eq]
    exact hx₀_all (home D x₀) (home_mem D x₀)
  · exact inSubtree_trans (Or.inr hqlo) (hall (home D y) (home_mem D y))

/-- If `(pHi, pLo) ∈ vEdges D.forest Fs`, `u` satisfies `Fs u`, and `u` lies in `Sub(q)` where
    `q = stepToward D.forest pHi pLo`, then `InSubtree D.forest pLo u`. -/
theorem vEdge_active_in_step_below_pLo {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {Fs : VertexSet a} {pHi pLo u : Fin a}
    (hedge : (pHi, pLo) ∈ vEdges D.forest Fs) (huF : Fs u)
    (huq : InSubtree D.forest (stepToward D.forest pHi pLo) u) :
    InSubtree D.forest pLo u := by
  classical
  have hv := mem_vEdges.mp hedge
  have hpar := vPar_some hv.2
  have hstep := stepToward_spec hpar.1
  let q := stepToward D.forest pHi pLo
  have hstr : StrictAncestor D.forest pHi u := by
    rcases huq with rfl | hs
    · exact StrictAncestor.parent hstep.1
    · exact StrictAncestor.trans (StrictAncestor.parent hstep.1) hs
  refine Classical.byContradiction fun hnot => ?_
  by_cases hup : InSubtree D.forest u pLo
  · rcases hup with rfl | hlt
    · exact hnot (inSubtree_refl _ _)
    · exact hpar.2.2 u hstr hlt (Or.inl huF)
  · let P : Nat → Prop := fun d =>
      ∃ l : Fin a, D.forest.depth l = a - d ∧ InSubtree D.forest l u ∧ InSubtree D.forest l pLo
    have hexP : ∃ d, P d := ⟨a - D.forest.depth q, q,
      by have := D.forest.depth_lt q; omega, huq, hstep.2⟩
    obtain ⟨d, ⟨l, hdl, hlu, hlp⟩, hmin⟩ := nat_least hexP
    have hlus : StrictAncestor D.forest l u := by
      rcases hlu with rfl | hs
      · exact False.elim (hup hlp)
      · exact hs
    have hlps : StrictAncestor D.forest l pLo := by
      rcases hlp with rfl | hs
      · exact False.elim (hnot hlu)
      · exact hs
    obtain ⟨q1, hq1p, hq1i⟩ := strictAncestor_exists_child hlus
    obtain ⟨q2, hq2p, hq2i⟩ := strictAncestor_exists_child hlps
    have hq12 : q1 ≠ q2 := by
      intro heq; subst heq
      have := D.forest.parent_depth l q1 hq1p
      have := D.forest.depth_lt q1; have := D.forest.depth_lt l
      have := hmin (a - D.forest.depth q1) ⟨q1, by omega, hq1i, hq2i⟩
      omega
    have hlBr : IsBranch D.forest Fs l :=
      ⟨q1, q2, hq12, hq1p, hq2p,
       ⟨u, huF, hq1i⟩,
       let ⟨x2, hx2, hi2⟩ := vTree_activeSub hv.1; ⟨x2, hx2, inSubtree_trans hq2i hi2⟩⟩
    have hql : InSubtree D.forest q l := by
      rcases inSubtree_comparable huq hlu with h | h
      · exact h
      · rcases h with rfl | hs
        · exact inSubtree_refl _ _
        · have := strictAncestor_depth_lt hs
          have := D.forest.depth_lt q; have := D.forest.depth_lt l
          have := hmin (a - D.forest.depth q) ⟨q, by omega, huq, hstep.2⟩
          dsimp only [q] at *; omega
    have hphil : StrictAncestor D.forest pHi l := by
      rcases hql with rfl | hs
      · exact StrictAncestor.parent hstep.1
      · exact StrictAncestor.trans (StrictAncestor.parent hstep.1) hs
    exact hpar.2.2 l hphil hlps (Or.inr hlBr)

/-- **1-Anchor `exitGraph` Absorption on Binary Virtual Trees**:
    On a bridge edge `(pHi, pLo) ∈ vEdges D.forest Fs` (`t ≥ 2`), whenever `|U| = 2t`
    and every `w ∈ O` maps via `exitLevel` to `f w ∈ U` with `Fs (home D (f w))`,
    there exists a witness `y₀ ∈ U` with `InSubtree D.forest pLo (home D y₀)`. -/
theorem bridge_exit_absorb_witness {n t a : Nat} {G : Graph n}
    (ht : 2 ≤ t) (D : TreeDecomposition n t a G) {Fs : VertexSet a} {pHi pLo : Fin a}
    (hedge : (pHi, pLo) ∈ vEdges D.forest Fs)
    {O : VertexSet n} {f : Fin n → Fin n}
    (hO_wall : Subset O (evalVTCut D (.bridge pHi pLo)).wall)
    (hf_F : ∀ w, O w → Fs (home D (f w)))
    (hf_ex : ∀ w, O w → ∃ k, exitLevel (evalVTCut D (.bridge pHi pLo)) w k (f w))
    (hU_full : (elems (fun x => ∃ w, O w ∧ f w = x)).length = 2 * t) :
    ∃ y₀, (∃ w, O w ∧ f w = y₀) ∧ InSubtree D.forest pLo (home D y₀) := by
  classical
  let S := evalVTCut D (.bridge pHi pLo)
  let U : VertexSet n := fun x => ∃ w, O w ∧ f w = x
  have hv := mem_vEdges.mp hedge
  have hstr : StrictAncestor D.forest pHi pLo := (vPar_some hv.2).1
  have hwall_le : setCard S.wall ≤ 2 * t := evalVTCut_bridge_wall_le_2t (by omega) D pHi pLo
  have hU_le_O : (elems U).length ≤ setCard O := by
    have hsub : ∀ x ∈ elems U, x ∈ (elems O).map f := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := (mem_elems U x).mp hx
      exact List.mem_map.mpr ⟨w, (mem_elems O w).mpr hw, rfl⟩
    have hcov := cover (nodup_elems U) hsub
    rw [List.length_map] at hcov
    exact hcov
  have hO_le_wall : setCard O ≤ setCard S.wall := setCard_mono hO_wall
  have hwall_eq : setCard S.wall = 2 * t := by change (elems U).length = 2 * t at hU_full; omega
  have hO_eq_wall : ∀ w, S.wall w → O w := by
    intro w hw
    refine Classical.byContradiction fun hno => ?_
    have hsub : ∀ x ∈ elems O, x ∈ (elems S.wall).erase w := by
      intro x hx
      have hxO : O x := (mem_elems O x).mp hx
      have hne : x ≠ w := fun heq => hno (heq ▸ hxO)
      exact (List.mem_erase_of_ne hne).mpr ((mem_elems S.wall x).mpr (hO_wall x hxO))
    have hcov := cover (nodup_elems O) hsub
    have her : ((elems S.wall).erase w).length = (elems S.wall).length - 1 :=
      List.length_erase_of_mem ((mem_elems S.wall w).mpr hw)
    change setCard O ≤ ((elems S.wall).erase w).length at hcov
    change (elems S.wall).length = 2 * t at hwall_eq
    have hU_eq : (elems U).length = 2 * t := hU_full
    omega
  have hne_bags : D.bags pHi ≠ D.bags pLo := by
    intro heq
    have hSw : S = singleBagCutVT D pHi := by
      dsimp [S, evalVTCut]; rw [if_pos hstr, if_neg (fun h => h heq)]
    have hle1 : setCard S.wall ≤ setCard (D.bags pHi) := by
      rw [hSw]; exact setCard_mono (fun _ h => h.1)
    have hle2 := D.width_bound pHi
    omega
  let pHi' := botSameBag D pHi pLo
  let qHi' := stepToward D.forest pHi' pLo
  let pLo' := topSameBag D pLo
  have hb := botSameBag_spec D hstr hne_bags
  have ht_top := topSameBag_spec D pLo
  have hpLo'_strict : StrictAncestor D.forest pHi' pLo' :=
    topSameBag_below_ne D hb.2.1 (hb.2.2.1.symm ▸ hne_bags)
  let qLo' := (strictAncestor_exists_parent hpLo'_strict).choose
  have hqHi' := stepToward_spec hb.2.1
  have hqLo'_par : D.forest.parent pLo' = some qLo' :=
    (strictAncestor_exists_parent hpLo'_strict).choose_spec.1
  let R : Fin a → Prop := fun i => InSubtree D.forest qHi' i ∧ ¬ InSubtree D.forest pLo' i
  have hS_eq : S = regionCut D R := by
    dsimp [S, evalVTCut, R, pHi', qHi', pLo']
    rw [if_pos hstr, if_pos hne_bags]
  let W_hi : VertexSet n := fun x => D.bags pHi' x ∧ D.bags qHi' x
  let W_lo : VertexSet n := fun x => D.bags pLo' x ∧ D.bags qLo' x
  have hsub_W : Subset S.wall (fun x => W_hi x ∨ W_lo x) := by
    rw [hS_eq]
    exact regionCut_wall_sub D R (fun x => W_hi x ∨ W_lo x) (by
      intro u w hadj hRu hRw x hux hwx
      rcases hadj with hp | hp
      · have hw1 := inSubtree_trans hRu.1 (inSubtree_of_parent hp)
        have hw2 := Classical.byContradiction fun hn => hRw ⟨hw1, hn⟩
        rcases hw2 with rfl | hs
        · change D.forest.parent pLo' = some u at hp
          rw [hqLo'_par] at hp; injection hp with heq; subst heq
          exact Or.inr ⟨hwx, hux⟩
        · exact False.elim (hRu.2 (strictAncestor_parent_cases hs hp))
      · rcases hRu.1 with rfl | hs
        · change D.forest.parent qHi' = some w at hp
          have hpar' : D.forest.parent qHi' = some pHi' := hqHi'.1
          rw [hpar'] at hp; injection hp with heq; subst heq
          exact Or.inl ⟨hwx, hux⟩
        · have hw1 := strictAncestor_parent_cases hs hp
          have hw2 : ¬ InSubtree D.forest pLo' w :=
            fun h' => hRu.2 (inSubtree_trans h' (inSubtree_of_parent hp))
          exact False.elim (hRw ⟨hw1, hw2⟩))
  have hc1 : setCard W_hi ≤ t :=
    setCard_inter_le_of_ne (D.width_bound pHi') (D.width_bound qHi') (Ne.symm hb.2.2.2)
  have hex_x₀ : ∃ x₀, S.wall x₀ ∧ ¬ W_hi x₀ := by
    refine Classical.byContradiction fun hno => ?_
    have hsub1 : Subset S.wall W_hi := fun x hx => Classical.byContradiction fun hn => hno ⟨x, hx, hn⟩
    have := setCard_mono hsub1
    omega
  obtain ⟨x₀, hx₀_wall, hx₀_nwhi⟩ := hex_x₀
  have hx₀_wlo : W_lo x₀ := (hsub_W x₀ hx₀_wall).resolve_left hx₀_nwhi
  have hx₀_O : O x₀ := hO_eq_wall x₀ hx₀_wall
  have hqHi'_pLo' : InSubtree D.forest qHi' pLo' := by
    have h1 := stepToward_spec hpLo'_strict
    have hqeq : stepToward D.forest pHi' pLo' = qHi' :=
      stepToward_unique hb.2.1 h1.1 (inSubtree_trans h1.2 ht_top.1)
    exact hqeq ▸ h1.2
  have hqHi'_strict_pLo' : StrictAncestor D.forest qHi' pLo' := by
    rcases hqHi'_pLo' with heq | hlt
    · rw [hS_eq] at hx₀_wall
      obtain ⟨⟨i, ⟨hi1, hi2⟩, _⟩, _⟩ := hx₀_wall
      exact False.elim (hi2 (heq ▸ hi1))
    · exact hlt
  obtain ⟨k, hk⟩ := hf_ex x₀ hx₀_O
  have hpath : Within (exitGraph G (regionCut D R) x₀) (k - 1) x₀ (f x₀) := by
    have hk' : Within (exitGraph G S x₀) (k - 1) x₀ (f x₀) := hk.2.2
    rw [hS_eq] at hk'
    exact hk'
  have hhome_qHi' : InSubtree D.forest qHi' (home D (f x₀)) :=
    exit_path_stays_in_qHi' D hqHi'.1 hqHi'_strict_pLo' hx₀_wlo.1 hx₀_nwhi (k - 1) (f x₀) hpath
  have hstep_qHi' : InSubtree D.forest (stepToward D.forest pHi pLo) qHi' := by
    have h1 : StrictAncestor D.forest pHi qHi' := by
      rcases hb.1 with heq | hs
      · rw [heq]; exact StrictAncestor.parent hqHi'.1
      · exact StrictAncestor.trans hs (StrictAncestor.parent hqHi'.1)
    obtain ⟨q', hq'p, hq'i⟩ := strictAncestor_exists_child h1
    have hq'lo : InSubtree D.forest q' pLo := inSubtree_trans hq'i hqHi'.2
    have hqeq : q' = stepToward D.forest pHi pLo := stepToward_unique hstr hq'p hq'lo
    exact hqeq ▸ hq'i
  have hhome_pLo : InSubtree D.forest pLo (home D (f x₀)) :=
    vEdge_active_in_step_below_pLo D hedge (hf_F x₀ hx₀_O) (inSubtree_trans hstep_qHi' hhome_qHi')
  exact ⟨f x₀, ⟨x₀, hx₀_O, rfl⟩, hhome_pLo⟩

end BridgeExitAbsorption

/-! ## Section 3: Uniform `4(t + 1)` Positive-Only Improper Compression (`k = 2t + 2`, `neg = 0`) -/

section ImproperVT4

/-- Positive-only home set of a sample `s`. -/
def posHomes {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (s : Sample n) :
    VertexSet a :=
  fun i => ∃ x, s.pos x ∧ home D x = i

/-- Candidate configuration for the 3-bucket wall-only improper virtual-tree scheme. -/
inductive CandImpVT (a n : Nat) where
  | bag (v : Fin a) (uList oList : List (Fin n))
  | bridge (pHi pLo : Fin a) (uList oList : List (Fin n))
  deriving DecidableEq

/-- Build bag-wall candidates for a node `v` using `singleBagCutVT D v` (`wall = D.bags v`). -/
noncomputable def buildBagBucketImp {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (jMax : Nat)
    (P posCands : List (Fin n)) (v : Fin a) : List (CandImpVT a n) :=
  (List.range (min posCands.length jMax + 1)).flatMap fun jOut =>
    if 1 ≤ P.length - jOut ∧ P.length - jOut ≤ t + 1 then
      (sublistsLen jOut posCands).flatMap fun outSub =>
        let uList := P.filter (fun x => decide (x ∉ outSub))
        let U : VertexSet n := fun x => x ∈ uList
        (choices (hitFibers (singleBagCutVT D v) U)).map fun oList =>
          CandImpVT.bag v uList oList
    else []

/-- Build bridge-exit candidates for a virtual edge `(pHi, pLo)` using `exitHitFibers`. -/
noncomputable def buildBridgeBucketImp {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (P posCands : List (Fin n)) (pHi pLo : Fin a) :
    List (CandImpVT a n) :=
  (List.range (min posCands.length 3 + 1)).flatMap fun jOut =>
    if 1 ≤ P.length - jOut ∧ P.length - jOut ≤ 2 * t then
      (sublistsLen jOut posCands).flatMap fun outSub =>
        let uList := P.filter (fun x => decide (x ∉ outSub))
        let U : VertexSet n := fun x => x ∈ uList
        (choices (exitHitFibers (evalVTCut D (.bridge pHi pLo)) U)).map fun oList =>
          CandImpVT.bridge pHi pLo uList oList
    else []

/-- Full 3-bucket candidate list for positive-only improper virtual-tree compression. -/
noncomputable def buildCandsImpVT {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (m : Sample n) : List (CandImpVT a n) :=
  let P := elems m.pos
  let Fm := sampleHomes D m
  let cBag := (elems Fm).flatMap fun v => buildBagBucketImp D 1 P (M_at D m v) v
  let cBr := (elems (VBrOnly D.forest Fm)).flatMap fun v => buildBagBucketImp D 2 P (M_br D m v) v
  let cBrg := (vEdges D.forest Fm).flatMap fun e => buildBridgeBucketImp D P (M_edge D m e.1 e.2) e.1 e.2
  cBag ++ cBr ++ cBrg

/-- Closed-form upper bound on `(buildCandsImpVT D m).length` for positive-only `m` with `|m.pos| = p`. -/
def vtImpStateBound (t p : Nat) : Nat :=
  let tBag := linBound p 1 p (fun r => innerJCap (t + 1) p r 1)
  let tBr  := linBound (p - 1) 2 p (fun r => innerJCap (t + 1) p r 2)
  let tBrg := linBound (2 * p - 2) 3 (3 * p) (fun r => innerJCap (2 * t) p r 3)
  tBag + tBr + tBrg

/-- Maximum state count of the 3-bucket improper VT scheme over `1 ≤ p ≤ 2t + 2`. -/
def maxStatesImpVT (t : Nat) : Nat :=
  maxUpTo (2 * t + 3) (fun p => if p = 0 then 0 else vtImpStateBound t p) 0

def checkStatesImpVT (t B : Nat) : Bool :=
  decide (maxStatesImpVT t ≤ B)

theorem vtImpStateBound_le_maxStatesImpVT (t : Nat) {p : Nat}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2 * t + 2) :
    vtImpStateBound t p ≤ maxStatesImpVT t := by
  unfold maxStatesImpVT
  have h1 := (le_maxUpTo (2 * t + 3) (fun p => if p = 0 then 0 else vtImpStateBound t p) 0).2 p (by omega)
  have hp0 : p ≠ 0 := by omega
  simpa [hp0] using h1

theorem maxStatesImpVT_le_of_check {t B : Nat} (h : checkStatesImpVT t B = true) :
    maxStatesImpVT t ≤ B :=
  of_decide_eq_true h

private theorem flatMap_length_le_imp {α β : Type} (xs : List α) (f : α → List β) (B : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ B) :
    (xs.flatMap f).length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have ha := h a (List.mem_cons_self ..)
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

private theorem flatMap_length_eq_sum_imp {α β : Type} (xs : List α) (f : α → List β) :
    (xs.flatMap f).length = (xs.map fun x => (f x).length).sum := by
  induction xs with
  | nil => simp
  | cons a tl ih => simp [List.flatMap_cons, List.length_append, ih]

private theorem list_range_map_sum_imp (m : Nat) (f : Nat → Nat) :
    ((List.range m).map f).sum = sumUpTo m f := by
  induction m with
  | zero => simp [sumUpTo]
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_cons, List.sum_nil, ih]
    simp [sumUpTo]

private theorem sumUpTo_le_sumUpTo_imp {m : Nat} {f g : Nat → Nat}
    (h : ∀ i < m, f i ≤ g i) :
    sumUpTo m f ≤ sumUpTo m g := by
  induction m with
  | zero => simp [sumUpTo]
  | succ m ih =>
    simp only [sumUpTo]
    exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h m (by omega))

private theorem buildBagBucketImp_length_le {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (jMax : Nat)
    (P posCands : List (Fin n)) (v : Fin a)
    (hP_nd : P.Nodup) (hpos_sub : posCands ⊆ P) (hpos_nd : posCands.Nodup) :
    (buildBagBucketImp D jMax P posCands v).length ≤
      innerJCap (t + 1) P.length posCands.length jMax := by
  classical
  unfold buildBagBucketImp
  rw [flatMap_length_eq_sum_imp, list_range_map_sum_imp]
  dsimp [innerJCap]
  apply sumUpTo_le_sumUpTo_imp
  intro jOut _
  by_cases hcap : 1 ≤ P.length - jOut ∧ P.length - jOut ≤ t + 1
  · simp only [hcap, and_self, ↓reduceIte]
    have hsub_len : (sublistsLen jOut posCands).length = fastBinom posCands.length jOut := by
      rw [sublistsLen_length, binom_eq_fastBinom]
    rw [← hsub_len, ← balProd_eq_fastBalProd]
    apply flatMap_length_le_imp (sublistsLen jOut posCands) _ (balProd (t + 1) (P.length - jOut))
    intro outSub houtSub
    simp only [List.length_map]
    have hout_len : outSub.length = jOut := mem_sublistsLen_length houtSub
    have hout_nd : outSub.Nodup := mem_sublistsLen_nodup hpos_nd houtSub
    have hout_subP : outSub ⊆ P := fun z hz => hpos_sub (mem_sublistsLen_sub houtSub hz)
    let uList := P.filter (fun x => decide (x ∉ outSub))
    let U : VertexSet n := fun x => x ∈ uList
    have hu_len_eq : (elems U).length = uList.length := by
      have h1 := cover (nodup_elems U) (fun x hx => by
        simp only [elems, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx; exact hx)
      have h2 : uList.length ≤ (elems U).length :=
        cover (hP_nd.filter _) (fun x hx => by simp [elems, U, hx])
      omega
    have hu_len : (elems U).length = P.length - jOut := by
      rw [hu_len_eq, filter_compl_length hP_nd hout_nd hout_subP, hout_len]
    rw [choices_length, ← hu_len]
    have hlen_cs : ((hitFibers (singleBagCutVT D v) U).map List.length).length = (elems U).length := by
      simp [hitFibers]
    rw [← hlen_cs]
    have hwall : setCard (singleBagCutVT D v).wall ≤ t + 1 :=
      Nat.le_trans (setCard_mono (fun _ h => h.1)) (D.width_bound v)
    exact prod_le_balProd _ (t + 1) (Nat.le_trans (hitFibers_sum_le (singleBagCutVT D v) U) hwall)
  · simp only [hcap, ↓reduceIte, List.length_nil, Nat.zero_le]

private theorem buildBridgeBucketImp_length_le {n t a : Nat} {G : Graph n}
    (ht : 1 ≤ t) (D : TreeDecomposition n t a G)
    (P posCands : List (Fin n)) (pHi pLo : Fin a)
    (hP_nd : P.Nodup) (hpos_sub : posCands ⊆ P) (hpos_nd : posCands.Nodup) :
    (buildBridgeBucketImp D P posCands pHi pLo).length ≤
      innerJCap (2 * t) P.length posCands.length 3 := by
  classical
  unfold buildBridgeBucketImp
  rw [flatMap_length_eq_sum_imp, list_range_map_sum_imp]
  dsimp [innerJCap]
  apply sumUpTo_le_sumUpTo_imp
  intro jOut _
  by_cases hcap : 1 ≤ P.length - jOut ∧ P.length - jOut ≤ 2 * t
  · simp only [hcap, and_self, ↓reduceIte]
    have hsub_len : (sublistsLen jOut posCands).length = fastBinom posCands.length jOut := by
      rw [sublistsLen_length, binom_eq_fastBinom]
    rw [← hsub_len, ← balProd_eq_fastBalProd]
    apply flatMap_length_le_imp (sublistsLen jOut posCands) _ (balProd (2 * t) (P.length - jOut))
    intro outSub houtSub
    simp only [List.length_map]
    have hout_len : outSub.length = jOut := mem_sublistsLen_length houtSub
    have hout_nd : outSub.Nodup := mem_sublistsLen_nodup hpos_nd houtSub
    have hout_subP : outSub ⊆ P := fun z hz => hpos_sub (mem_sublistsLen_sub houtSub hz)
    let uList := P.filter (fun x => decide (x ∉ outSub))
    let U : VertexSet n := fun x => x ∈ uList
    have hu_len_eq : (elems U).length = uList.length := by
      have h1 := cover (nodup_elems U) (fun x hx => by
        simp only [elems, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx; exact hx)
      have h2 : uList.length ≤ (elems U).length :=
        cover (hP_nd.filter _) (fun x hx => by simp [elems, U, hx])
      omega
    have hu_len : (elems U).length = P.length - jOut := by
      rw [hu_len_eq, filter_compl_length hP_nd hout_nd hout_subP, hout_len]
    rw [choices_length, ← hu_len]
    have hlen_cs : ((exitHitFibers (evalVTCut D (.bridge pHi pLo)) U).map List.length).length =
        (elems U).length := by
      simp [exitHitFibers]
    rw [← hlen_cs]
    have hwall : setCard (evalVTCut D (.bridge pHi pLo)).wall ≤ 2 * t :=
      evalVTCut_bridge_wall_le_2t ht D pHi pLo
    exact prod_le_balProd _ (2 * t)
      (Nat.le_trans (exitHitFibers_sum_le (evalVTCut D (.bridge pHi pLo)) U) hwall)
  · simp only [hcap, ↓reduceIte, List.length_nil, Nat.zero_le]

theorem buildCandsImpVT_length_le {n t a : Nat} {G : Graph n}
    (ht : 1 ≤ t) (D : TreeDecomposition n t a G) (hbin : IsBinary D.forest)
    (m : Sample n) (hpos : 1 ≤ (elems m.pos).length) (hneg : ∀ x, ¬ m.neg x) :
    (buildCandsImpVT D m).length ≤ vtImpStateBound t (elems m.pos).length := by
  classical
  let P := elems m.pos
  let Fm := sampleHomes D m
  have hP_nd : P.Nodup := nodup_elems m.pos
  have hN0 : (elems m.neg).length = 0 := by
    have : elems m.neg = [] := by
      cases h : elems m.neg with
      | nil => rfl
      | cons x _ =>
        have hx : m.neg x := (mem_elems m.neg x).mp (h ▸ List.mem_cons_self ..)
        exact False.elim (hneg x hx)
    simp [this]
  have hFm_ne : ∃ u, Fm u := by
    cases hP : P with
    | nil => change 1 ≤ P.length at hpos; rw [hP] at hpos; simp at hpos
    | cons x _ =>
      have hxm : m.pos x := (mem_elems m.pos x).mp (by rw [show elems m.pos = P from rfl, hP]; exact List.mem_cons_self ..)
      exact ⟨home D x, x, Or.inl hxm, rfl⟩
  have hFm_len : (elems Fm).length ≤ P.length := by
    have h1 := card_sampleHomes_le D m
    change (elems Fm).length ≤ P.length + (elems m.neg).length at h1
    omega
  have hBr_len : (elems (VBrOnly D.forest Fm)).length ≤ P.length - 1 := by
    have h1 := card_vBrOnly_add_one_le D.forest D.root D.root_unique hFm_ne
    have h2 : setCard Fm ≤ P.length := hFm_len
    change setCard (VBrOnly D.forest Fm) ≤ P.length - 1
    omega
  have hE_len : (vEdges D.forest Fm).length ≤ 2 * P.length - 2 := by
    have h1 := vEdges_length_le D.forest D.root D.root_unique hFm_ne
    have h2 : setCard Fm ≤ P.length := hFm_len
    omega
  unfold buildCandsImpVT vtImpStateBound
  simp only [List.length_append]
  have hT1 : ((elems Fm).flatMap fun v => buildBagBucketImp D 1 P (M_at D m v) v).length ≤
      linBound P.length 1 P.length (fun r => innerJCap (t + 1) P.length r 1) := by
    rw [flatMap_length_eq_sum_imp]
    have hterm : ∀ v ∈ elems Fm,
        (buildBagBucketImp D 1 P (M_at D m v) v).length ≤
          innerJCap (t + 1) P.length (M_at D m v).length 1 := fun v _ =>
      buildBagBucketImp_length_le D 1 P (M_at D m v) v hP_nd
        (fun x hx => (List.mem_filter.mp hx).1) ((nodup_elems m.pos).filter _)
    have hsum1 : ((elems Fm).map fun v => (buildBagBucketImp D 1 P (M_at D m v) v).length).sum ≤
        ((elems Fm).map fun v => innerJCap (t + 1) P.length (M_at D m v).length 1).sum := by
      have hgen : ∀ (l : List (Fin a)),
          (∀ v ∈ l, (buildBagBucketImp D 1 P (M_at D m v) v).length ≤
            innerJCap (t + 1) P.length (M_at D m v).length 1) →
          (l.map fun v => (buildBagBucketImp D 1 P (M_at D m v) v).length).sum ≤
          (l.map fun v => innerJCap (t + 1) P.length (M_at D m v).length 1).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (hl a (List.mem_cons_self ..))
            (ih fun z hz => hl z (List.mem_cons_of_mem a hz))
      exact hgen (elems Fm) hterm
    have hlin := sum_le_linBound (elems Fm) (fun v => (M_at D m v).length)
      (fun r => innerJCap (t + 1) P.length r 1) P.length 1 P.length
      hFm_len (fun v _ => M_at_length_le_one D m v) (M_at_sum_le D m)
    exact Nat.le_trans hsum1 hlin
  have hT2 : ((elems (VBrOnly D.forest Fm)).flatMap fun v =>
        buildBagBucketImp D 2 P (M_br D m v) v).length ≤
      linBound (P.length - 1) 2 P.length (fun r => innerJCap (t + 1) P.length r 2) := by
    rw [flatMap_length_eq_sum_imp]
    have hterm : ∀ v ∈ elems (VBrOnly D.forest Fm),
        (buildBagBucketImp D 2 P (M_br D m v) v).length ≤
          innerJCap (t + 1) P.length (M_br D m v).length 2 := fun v _ =>
      buildBagBucketImp_length_le D 2 P (M_br D m v) v hP_nd
        (fun x hx => (List.mem_filter.mp hx).1) ((nodup_elems m.pos).filter _)
    have hsum1 : ((elems (VBrOnly D.forest Fm)).map fun v =>
          (buildBagBucketImp D 2 P (M_br D m v) v).length).sum ≤
        ((elems (VBrOnly D.forest Fm)).map fun v =>
          innerJCap (t + 1) P.length (M_br D m v).length 2).sum := by
      have hgen : ∀ (l : List (Fin a)),
          (∀ v ∈ l, (buildBagBucketImp D 2 P (M_br D m v) v).length ≤
            innerJCap (t + 1) P.length (M_br D m v).length 2) →
          (l.map fun v => (buildBagBucketImp D 2 P (M_br D m v) v).length).sum ≤
          (l.map fun v => innerJCap (t + 1) P.length (M_br D m v).length 2).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (hl a (List.mem_cons_self ..))
            (ih fun z hz => hl z (List.mem_cons_of_mem a hz))
      exact hgen (elems (VBrOnly D.forest Fm)) hterm
    have hlin := sum_le_linBound (elems (VBrOnly D.forest Fm)) (fun v => (M_br D m v).length)
      (fun r => innerJCap (t + 1) P.length r 2) (P.length - 1) 2 P.length
      hBr_len (fun v _ => M_br_length_le_two D hbin m v) (M_br_sum_le D m)
    exact Nat.le_trans hsum1 hlin
  have hT3 : ((vEdges D.forest Fm).flatMap fun e =>
        buildBridgeBucketImp D P (M_edge D m e.1 e.2) e.1 e.2).length ≤
      linBound (2 * P.length - 2) 3 (3 * P.length) (fun r => innerJCap (2 * t) P.length r 3) := by
    rw [flatMap_length_eq_sum_imp]
    have hterm : ∀ e ∈ vEdges D.forest Fm,
        (buildBridgeBucketImp D P (M_edge D m e.1 e.2) e.1 e.2).length ≤
          innerJCap (2 * t) P.length (M_edge D m e.1 e.2).length 3 := fun e _ =>
      buildBridgeBucketImp_length_le ht D P (M_edge D m e.1 e.2) e.1 e.2 hP_nd
        (fun x hx => (List.mem_filter.mp hx).1) ((nodup_elems m.pos).filter _)
    have hsum1 : ((vEdges D.forest Fm).map fun e =>
          (buildBridgeBucketImp D P (M_edge D m e.1 e.2) e.1 e.2).length).sum ≤
        ((vEdges D.forest Fm).map fun e =>
          innerJCap (2 * t) P.length (M_edge D m e.1 e.2).length 3).sum := by
      have hgen : ∀ (l : List (Fin a × Fin a)),
          (∀ e ∈ l, (buildBridgeBucketImp D P (M_edge D m e.1 e.2) e.1 e.2).length ≤
            innerJCap (2 * t) P.length (M_edge D m e.1 e.2).length 3) →
          (l.map fun e => (buildBridgeBucketImp D P (M_edge D m e.1 e.2) e.1 e.2).length).sum ≤
          (l.map fun e => innerJCap (2 * t) P.length (M_edge D m e.1 e.2).length 3).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (hl a (List.mem_cons_self ..))
            (ih fun z hz => hl z (List.mem_cons_of_mem a hz))
      exact hgen (vEdges D.forest Fm) hterm
    have hlin := sum_le_linBound (vEdges D.forest Fm) (fun e => (M_edge D m e.1 e.2).length)
      (fun r => innerJCap (2 * t) P.length r 3) (2 * P.length - 2) 3 (3 * P.length)
      hE_len (fun e he => M_edge_length_le_three D hbin m (vPar_some (mem_vEdges.mp he).2).1)
      (M_edge_sum_le D hbin m)
    exact Nat.le_trans hsum1 hlin
  dsimp only [P, Fm] at hT1 hT2 hT3
  omega

/-- Output vertex set of an improper virtual-tree candidate. -/
def evalCandImpVT {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) : CandImpVT a n → VertexSet n
  | .bag v uList oList =>
      core (singleBagCutVT D v) (fun z => z ∈ oList) (fun x => x ∈ uList)
  | .bridge pHi pLo uList oList =>
      exitCore (evalVTCut D (.bridge pHi pLo)) (fun z => z ∈ oList) (fun x => x ∈ uList)

/-- Anchor helper for a positive-only node `v ∈ VTree D.forest (posHomes D s)`. -/
private theorem anchor_pos_node {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {s : Sample n} {U : VertexSet n}
    {v : Fin a} (hv : VTree D.forest (posHomes D s) v) :
    ∃ (al : List (Fin n)),
      let m : Sample n := ⟨fun y => U y ∨ y ∈ al, fun _ => False, fun _ ⟨_, hn⟩ => hn⟩
      (∀ x ∈ al, s.pos x) ∧
      (∀ x ∈ al, ¬ U x) ∧
      al.Nodup ∧
      ((sampleHomes D m v ∧ al.length ≤ 1 ∧ ∀ x ∈ al, x ∈ M_at D m v) ∨
       (VBrOnly D.forest (sampleHomes D m) v ∧ al.length ≤ 2 ∧ ∀ x ∈ al, x ∈ M_br D m v)) := by
  classical
  let Fu : VertexSet a := fun i => ∃ x, U x ∧ home D x = i
  by_cases hFu : Fu v
  · exists []; dsimp only; refine ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), List.nodup_nil, Or.inl ?_⟩
    obtain ⟨x, hxU, hxh⟩ := hFu
    exact ⟨⟨x, Or.inl (Or.inl hxU), hxh⟩, by simp, fun _ h => nomatch h⟩
  · rcases hv with ⟨x, hxp, hxh⟩ | ⟨c1, c2, hc12, hc1p, hc2p, ⟨u1, ⟨x1, hx1p, hx1h⟩, hu1i⟩, ⟨u2, ⟨x2, hx2p, hx2h⟩, hu2i⟩⟩
    · have hx_notU : ¬ U x := fun h => hFu ⟨x, h, hxh⟩
      exists [x]; dsimp only; refine ⟨fun z hz => by simp at hz; exact hz ▸ hxp,
        fun z hz => by simp at hz; exact hz ▸ hx_notU, (by simp), Or.inl ?_⟩
      refine ⟨⟨x, Or.inl (Or.inr (List.mem_cons_self ..)), hxh⟩, by simp, ?_⟩
      intro z hz
      simp only [List.mem_singleton] at hz; subst z
      simp only [M_at, List.mem_filter, mem_elems, decide_eq_true_eq]
      refine ⟨Or.inr (List.mem_cons_self ..), hxh, ?_⟩
      intro y hy hyh
      rcases hy with (hyU | hya) | hyn
      · exact False.elim (hFu ⟨y, hyU, hyh⟩)
      · simp only [List.mem_singleton] at hya; exact hya
      · exact False.elim hyn
    · let a1 : List (Fin n) := if ActiveSub D.forest Fu c1 then [] else [x1]
      let a2 : List (Fin n) := if ActiveSub D.forest Fu c2 then [] else [x2]
      let al := a1 ++ a2
      have hdisj12 : x1 ≠ x2 := fun heq =>
        children_subtrees_disjoint hc1p hc2p hc12 (hx1h ▸ hu1i) (heq ▸ hx2h ▸ hu2i)
      have hnd : al.Nodup := by
        dsimp [al, a1, a2]
        split <;> split <;> simp [hdisj12]
      have hal_pos : ∀ z ∈ al, s.pos z := by
        intro z hz; dsimp [al, a1, a2] at hz; rw [List.mem_append] at hz
        rcases hz with h1 | h2
        · split at h1 <;> simp at h1; exact h1 ▸ hx1p
        · split at h2 <;> simp at h2; exact h2 ▸ hx2p
      have hal_notU : ∀ z ∈ al, ¬ U z := by
        intro z hz; dsimp [al, a1, a2] at hz; rw [List.mem_append] at hz
        rcases hz with h1 | h2
        · by_cases ha : ActiveSub D.forest Fu c1
          · rw [if_pos ha] at h1; simp at h1
          · rw [if_neg ha] at h1; simp at h1; subst z
            intro hU; exact ha ⟨u1, ⟨x1, hU, hx1h⟩, hu1i⟩
        · by_cases ha : ActiveSub D.forest Fu c2
          · rw [if_pos ha] at h2; simp at h2
          · rw [if_neg ha] at h2; simp at h2; subst z
            intro hU; exact ha ⟨u2, ⟨x2, hU, hx2h⟩, hu2i⟩
      have hal_len : al.length ≤ 2 := by
        dsimp [al, a1, a2]; rw [List.length_append]
        split <;> split <;> simp
      exists al; dsimp only; refine ⟨hal_pos, hal_notU, hnd, Or.inr ?_⟩
      let m : Sample n := ⟨fun y => U y ∨ y ∈ al, fun _ => False, fun _ ⟨_, hn⟩ => hn⟩
      have hFm_not_v : ¬ sampleHomes D m v := by
        rintro ⟨y, (hyU | hya) | hyn, hyh⟩
        · exact hFu ⟨y, hyU, hyh⟩
        · dsimp [al, a1, a2] at hya; rw [List.mem_append] at hya
          rcases hya with h1 | h2
          · split at h1
            · simp at h1
            · simp at h1; subst y
              have : StrictAncestor D.forest v (home D x1) := by
                rcases (hx1h ▸ hu1i : InSubtree D.forest c1 (home D x1)) with heq | hs
                · exact heq ▸ StrictAncestor.parent hc1p
                · exact StrictAncestor.trans (StrictAncestor.parent hc1p) hs
              exact strictAncestor_ne this hyh.symm
          · split at h2
            · simp at h2
            · simp at h2; subst y
              have : StrictAncestor D.forest v (home D x2) := by
                rcases (hx2h ▸ hu2i : InSubtree D.forest c2 (home D x2)) with heq | hs
                · exact heq ▸ StrictAncestor.parent hc2p
                · exact StrictAncestor.trans (StrictAncestor.parent hc2p) hs
              exact strictAncestor_ne this hyh.symm
        · exact hyn
      have hac1 : ActiveSub D.forest (sampleHomes D m) c1 := by
        by_cases ha : ActiveSub D.forest Fu c1
        · obtain ⟨w, ⟨y, hyU, hyh⟩, hwi⟩ := ha
          exact ⟨w, ⟨y, Or.inl (Or.inl hyU), hyh⟩, hwi⟩
        · refine ⟨u1, ⟨x1, Or.inl (Or.inr ?_), hx1h⟩, hu1i⟩
          dsimp [al, a1]; rw [List.mem_append, if_neg ha]; exact Or.inl (List.mem_cons_self ..)
      have hac2 : ActiveSub D.forest (sampleHomes D m) c2 := by
        by_cases ha : ActiveSub D.forest Fu c2
        · obtain ⟨w, ⟨y, hyU, hyh⟩, hwi⟩ := ha
          exact ⟨w, ⟨y, Or.inl (Or.inl hyU), hyh⟩, hwi⟩
        · refine ⟨u2, ⟨x2, Or.inl (Or.inr ?_), hx2h⟩, hu2i⟩
          dsimp [al, a2]; rw [List.mem_append, if_neg ha]; exact Or.inr (List.mem_cons_self ..)
      refine ⟨⟨⟨c1, c2, hc12, hc1p, hc2p, hac1, hac2⟩, hFm_not_v⟩, hal_len, ?_⟩
      intro z hz
      simp only [M_br, List.mem_filter, mem_elems, decide_eq_true_eq]
      refine ⟨Or.inr hz, ?_⟩
      dsimp [al, a1, a2] at hz; rw [List.mem_append] at hz
      rcases hz with h1 | h2
      · by_cases ha : ActiveSub D.forest Fu c1
        · rw [if_pos ha] at h1; simp at h1
        · rw [if_neg ha] at h1; simp at h1; subst z
          refine ⟨c1, hc1p, hx1h ▸ hu1i, ?_⟩
          intro y hy hyc
          rcases hy with (hyU | hya) | hyn
          · exact False.elim (ha ⟨home D y, ⟨y, hyU, rfl⟩, hyc⟩)
          · dsimp [al, a1, a2] at hya; rw [List.mem_append] at hya
            rcases hya with h1' | h2'
            · rw [if_neg ha] at h1'; simp at h1'; exact h1'
            · split at h2'
              · simp at h2'
              · simp at h2'; subst h2'
                exact False.elim (children_subtrees_disjoint hc1p hc2p hc12 hyc (hx2h ▸ hu2i))
          · exact False.elim hyn
      · by_cases ha : ActiveSub D.forest Fu c2
        · rw [if_pos ha] at h2; simp at h2
        · rw [if_neg ha] at h2; simp at h2; subst z
          refine ⟨c2, hc2p, hx2h ▸ hu2i, ?_⟩
          intro y hy hyc
          rcases hy with (hyU | hya) | hyn
          · exact False.elim (ha ⟨home D y, ⟨y, hyU, rfl⟩, hyc⟩)
          · dsimp [al, a1, a2] at hya; rw [List.mem_append] at hya
            rcases hya with h1' | h2'
            · split at h1'
              · simp at h1'
              · simp at h1'; subst h1'
                exact False.elim (children_subtrees_disjoint hc1p hc2p hc12 (hx1h ▸ hu1i) hyc)
            · rw [if_neg ha] at h2'; simp at h2'; exact h2'
          · exact False.elim hyn

/-- In a binary forest, any child `q₀` of `v` equals one of any two distinct children `c1, c2` of `v`. -/
private theorem binary_child_eq_or {a : Nat} {F : ForestWitness a a} (hbin : IsBinary F)
    {v c1 c2 q₀ : Fin a} (hc12 : c1 ≠ c2)
    (hc1 : ParentStep F v c1) (hc2 : ParentStep F v c2) (hq₀ : ParentStep F v q₀) :
    q₀ = c1 ∨ q₀ = c2 := by
  refine Classical.byContradiction fun h => ?_
  have h1 : q₀ ≠ c1 := fun heq => h (Or.inl heq)
  have h2 : q₀ ≠ c2 := fun heq => h (Or.inr heq)
  have hnd3 : ([q₀, c1, c2] : List (Fin a)).Nodup := by simp [h1, h2, hc12]
  have hsub3 : ∀ z ∈ ([q₀, c1, c2] : List (Fin a)), z ∈ childrenList F v := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact mem_childrenList.mpr hq₀
    · exact mem_childrenList.mpr hc1
    · exact mem_childrenList.mpr hc2
  have h3 := cover hnd3 hsub3
  simp only [List.length_cons, List.length_nil] at h3
  have hb := hbin v
  omega

/-- Anchor helper for a positive-only virtual edge `(pHi, pLo) ∈ vEdges D.forest (posHomes D s)`,
    with automatic 1-anchor absorption whenever `∃ y₀, U y₀ ∧ InSubtree D.forest pLo (home D y₀)`. -/
private theorem anchor_pos_edge {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (hbin : IsBinary D.forest) {s : Sample n} {U : VertexSet n}
    (hUs : Subset U s.pos) {pHi pLo : Fin a}
    (hedge : (pHi, pLo) ∈ vEdges D.forest (posHomes D s)) :
    ∃ (al : List (Fin n)),
      let m : Sample n := ⟨fun y => U y ∨ y ∈ al, fun _ => False, fun _ ⟨_, hn⟩ => hn⟩
      (∀ x ∈ al, s.pos x) ∧
      (∀ x ∈ al, ¬ U x) ∧
      al.Nodup ∧
      al.length ≤ 3 ∧
      ((∃ y₀, U y₀ ∧ InSubtree D.forest pLo (home D y₀)) → al.length ≤ 2) ∧
      (pHi, pLo) ∈ vEdges D.forest (sampleHomes D m) ∧
      ∀ x ∈ al, x ∈ M_edge D m pHi pLo := by
  classical
  let Fs := posHomes D s
  let Fu : VertexSet a := fun i => ∃ x, U x ∧ home D x = i
  have hFu_sub : Subset Fu Fs := by rintro i ⟨x, hxU, rfl⟩; exact ⟨x, hUs x hxU, rfl⟩
  have hv := mem_vEdges.mp hedge
  have hpar := vPar_some hv.2
  have hstr : StrictAncestor D.forest pHi pLo := hpar.1
  let qHi := stepToward D.forest pHi pLo
  have hqHi := stepToward_spec hstr
  -- Step 1: anchors `alLo` for `pLo` (all in `Sub(pLo)`, length `≤ 2`, and `≤ 1` if `∃ y₀ ∈ U` in `Sub(pLo)`)
  have hLo : ∃ (alLo : List (Fin n)),
      (∀ x ∈ alLo, s.pos x) ∧
      (∀ x ∈ alLo, ¬ U x) ∧
      (∀ x ∈ alLo, InSubtree D.forest pLo (home D x)) ∧
      alLo.Nodup ∧
      alLo.length ≤ 2 ∧
      ((∃ y₀, U y₀ ∧ InSubtree D.forest pLo (home D y₀)) → alLo.length ≤ 1) ∧
      (∀ (m : Sample n), (∀ y, U y → m.pos y) → (∀ x ∈ alLo, m.pos x) →
        VTree D.forest (sampleHomes D m) pLo) ∧
      (∀ (m : Sample n), (∀ y, m.pos y → U y ∨ y ∈ alLo ∨ ¬ InSubtree D.forest pLo (home D y)) →
        (∀ y, ¬ m.neg y) → (∀ x ∈ alLo, m.pos x) →
        ∀ x ∈ alLo, if sampleHomes D m pLo then x ∈ M_at D m pLo else x ∈ M_br D m pLo) := by
    by_cases hFu_lo : Fu pLo
    · obtain ⟨x, hxU, hxh⟩ := hFu_lo
      exists []; refine ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
        List.nodup_nil, by simp, fun _ => by simp,
        fun m hUm _ => Or.inl ⟨x, Or.inl (hUm x hxU), hxh⟩,
        (fun _ _ _ _ _ h => nomatch h)⟩
    · rcases hv.1 with ⟨x, hxp, hxh⟩ | ⟨c1, c2, hc12, hc1p, hc2p, ⟨u1, ⟨x1, hx1p, hx1h⟩, hu1i⟩, ⟨u2, ⟨x2, hx2p, hx2h⟩, hu2i⟩⟩
      · have hx_notU : ¬ U x := fun h => hFu_lo ⟨x, h, hxh⟩
        refine ⟨[x], fun z hz => by simp at hz; exact hz ▸ hxp,
          fun z hz => by simp at hz; exact hz ▸ hx_notU,
          fun z hz => by simp at hz; subst z; rw [hxh]; exact inSubtree_refl _ _,
          (by simp), by simp, fun _ => by simp,
          fun m _ hmal => Or.inl ⟨x, Or.inl (hmal x (List.mem_cons_self ..)), hxh⟩, ?_⟩
        intro m hmpos hmneg hmal z hz
        simp only [List.mem_singleton] at hz; subst z
        have hFmp : sampleHomes D m pLo := ⟨x, Or.inl (hmal x (List.mem_cons_self ..)), hxh⟩
        rw [if_pos hFmp]
        simp only [M_at, List.mem_filter, mem_elems, decide_eq_true_eq]
        refine ⟨hmal x (List.mem_cons_self ..), hxh, ?_⟩
        intro y hy hyh
        rcases hy with hyp | hyn
        · rcases hmpos y hyp with hyU | hya | hnout
          · exact False.elim (hFu_lo ⟨y, hyU, hyh⟩)
          · simp only [List.mem_singleton] at hya; exact hya
          · exact False.elim (hnout (hyh ▸ inSubtree_refl _ _))
        · exact False.elim (hmneg y hyn)
      · let a1 : List (Fin n) := if ActiveSub D.forest Fu c1 then [] else [x1]
        let a2 : List (Fin n) := if ActiveSub D.forest Fu c2 then [] else [x2]
        let alLo := a1 ++ a2
        have hdisj12 : x1 ≠ x2 := fun heq =>
          children_subtrees_disjoint hc1p hc2p hc12 (hx1h ▸ hu1i) (heq ▸ hx2h ▸ hu2i)
        have hnd : alLo.Nodup := by dsimp [alLo, a1, a2]; split <;> split <;> simp [hdisj12]
        have hal_pos : ∀ z ∈ alLo, s.pos z := by
          intro z hz; dsimp [alLo, a1, a2] at hz; rw [List.mem_append] at hz
          rcases hz with h1 | h2
          · split at h1 <;> simp at h1; exact h1 ▸ hx1p
          · split at h2 <;> simp at h2; exact h2 ▸ hx2p
        have hal_notU : ∀ z ∈ alLo, ¬ U z := by
          intro z hz; dsimp [alLo, a1, a2] at hz; rw [List.mem_append] at hz
          rcases hz with h1 | h2
          · by_cases ha : ActiveSub D.forest Fu c1
            · rw [if_pos ha] at h1; simp at h1
            · rw [if_neg ha] at h1; simp at h1; subst z
              intro hU; exact ha ⟨u1, ⟨x1, hU, hx1h⟩, hu1i⟩
          · by_cases ha : ActiveSub D.forest Fu c2
            · rw [if_pos ha] at h2; simp at h2
            · rw [if_neg ha] at h2; simp at h2; subst z
              intro hU; exact ha ⟨u2, ⟨x2, hU, hx2h⟩, hu2i⟩
        have hal_sub : ∀ z ∈ alLo, InSubtree D.forest pLo (home D z) := by
          intro z hz; dsimp [alLo, a1, a2] at hz; rw [List.mem_append] at hz
          rcases hz with h1 | h2
          · split at h1 <;> simp at h1; subst z
            exact inSubtree_trans (inSubtree_of_parent hc1p) (hx1h ▸ hu1i)
          · split at h2 <;> simp at h2; subst z
            exact inSubtree_trans (inSubtree_of_parent hc2p) (hx2h ▸ hu2i)
        have hal_len2 : alLo.length ≤ 2 := by
          dsimp [alLo, a1, a2]; rw [List.length_append]; split <;> split <;> simp
        have hal_abs : (∃ y₀, U y₀ ∧ InSubtree D.forest pLo (home D y₀)) → alLo.length ≤ 1 := by
          rintro ⟨y₀, hy₀U, hy₀i⟩
          have hne_lo : home D y₀ ≠ pLo := fun heq => hFu_lo ⟨y₀, hy₀U, heq⟩
          have hstr_lo : StrictAncestor D.forest pLo (home D y₀) := by
            rcases hy₀i with heq | hs
            · exact False.elim (hne_lo heq.symm)
            · exact hs
          obtain ⟨q₀, hq₀p, hq₀i⟩ := strictAncestor_exists_child hstr_lo
          rcases binary_child_eq_or hbin hc12 hc1p hc2p hq₀p with hq1 | hq2
          · have ha1 : ActiveSub D.forest Fu c1 := ⟨home D y₀, ⟨y₀, hy₀U, rfl⟩, hq1 ▸ hq₀i⟩
            dsimp [alLo, a1, a2]; rw [if_pos ha1, List.nil_append]; split <;> simp
          · have ha2 : ActiveSub D.forest Fu c2 := ⟨home D y₀, ⟨y₀, hy₀U, rfl⟩, hq2 ▸ hq₀i⟩
            dsimp [alLo, a1, a2]; rw [if_pos ha2, List.append_nil]; split <;> simp
        refine ⟨alLo, hal_pos, hal_notU, hal_sub, hnd, hal_len2, hal_abs, ?_, ?_⟩
        · intro m hUm hmal
          have hac1 : ActiveSub D.forest (sampleHomes D m) c1 := by
            by_cases ha : ActiveSub D.forest Fu c1
            · obtain ⟨w, ⟨y, hyU, hyh⟩, hwi⟩ := ha
              exact ⟨w, ⟨y, Or.inl (hUm y hyU), hyh⟩, hwi⟩
            · refine ⟨u1, ⟨x1, Or.inl (hmal x1 ?_), hx1h⟩, hu1i⟩
              dsimp [alLo, a1]; rw [List.mem_append, if_neg ha]; exact Or.inl (List.mem_cons_self ..)
          have hac2 : ActiveSub D.forest (sampleHomes D m) c2 := by
            by_cases ha : ActiveSub D.forest Fu c2
            · obtain ⟨w, ⟨y, hyU, hyh⟩, hwi⟩ := ha
              exact ⟨w, ⟨y, Or.inl (hUm y hyU), hyh⟩, hwi⟩
            · refine ⟨u2, ⟨x2, Or.inl (hmal x2 ?_), hx2h⟩, hu2i⟩
              dsimp [alLo, a2]; rw [List.mem_append, if_neg ha]; exact Or.inr (List.mem_cons_self ..)
          exact Or.inr ⟨c1, c2, hc12, hc1p, hc2p, hac1, hac2⟩
        · intro m hmpos hmneg hmal z hz
          have hnot_Fmp : ¬ sampleHomes D m pLo := by
            rintro ⟨y, hyp | hyn, hyh⟩
            · rcases hmpos y hyp with hyU | hya | hnout
              · exact hFu_lo ⟨y, hyU, hyh⟩
              · dsimp [alLo, a1, a2] at hya; rw [List.mem_append] at hya
                rcases hya with h1 | h2
                · split at h1 <;> simp at h1; subst y
                  have : StrictAncestor D.forest pLo (home D x1) := by
                    rcases (hx1h ▸ hu1i : InSubtree D.forest c1 (home D x1)) with heq | hs
                    · exact heq ▸ StrictAncestor.parent hc1p
                    · exact StrictAncestor.trans (StrictAncestor.parent hc1p) hs
                  exact strictAncestor_ne this hyh.symm
                · split at h2 <;> simp at h2; subst y
                  have : StrictAncestor D.forest pLo (home D x2) := by
                    rcases (hx2h ▸ hu2i : InSubtree D.forest c2 (home D x2)) with heq | hs
                    · exact heq ▸ StrictAncestor.parent hc2p
                    · exact StrictAncestor.trans (StrictAncestor.parent hc2p) hs
                  exact strictAncestor_ne this hyh.symm
              · exact hnout (hyh ▸ inSubtree_refl _ _)
            · exact hmneg y hyn
          rw [if_neg hnot_Fmp]
          simp only [M_br, List.mem_filter, mem_elems, decide_eq_true_eq]
          refine ⟨hmal z hz, ?_⟩
          dsimp [alLo, a1, a2] at hz; rw [List.mem_append] at hz
          rcases hz with h1 | h2
          · by_cases ha : ActiveSub D.forest Fu c1
            · rw [if_pos ha] at h1; simp at h1
            · rw [if_neg ha] at h1; simp at h1; subst z
              refine ⟨c1, hc1p, hx1h ▸ hu1i, ?_⟩
              intro y hy hyc
              rcases hy with hyp | hyn
              · rcases hmpos y hyp with hyU | hya | hnout
                · exact False.elim (ha ⟨home D y, ⟨y, hyU, rfl⟩, hyc⟩)
                · dsimp [alLo, a1, a2] at hya; rw [List.mem_append] at hya
                  rcases hya with h1' | h2'
                  · rw [if_neg ha] at h1'; simp at h1'; exact h1'
                  · split at h2'
                    · simp at h2'
                    · simp at h2'; subst h2'
                      exact False.elim (children_subtrees_disjoint hc1p hc2p hc12 hyc (hx2h ▸ hu2i))
                · exact False.elim (hnout (inSubtree_trans (inSubtree_of_parent hc1p) hyc))
              · exact False.elim (hmneg y hyn)
          · by_cases ha : ActiveSub D.forest Fu c2
            · rw [if_pos ha] at h2; simp at h2
            · rw [if_neg ha] at h2; simp at h2; subst z
              refine ⟨c2, hc2p, hx2h ▸ hu2i, ?_⟩
              intro y hy hyc
              rcases hy with hyp | hyn
              · rcases hmpos y hyp with hyU | hya | hnout
                · exact False.elim (ha ⟨home D y, ⟨y, hyU, rfl⟩, hyc⟩)
                · dsimp [alLo, a1, a2] at hya; rw [List.mem_append] at hya
                  rcases hya with h1' | h2'
                  · split at h1'
                    · simp at h1'
                    · simp at h1'; subst h1'
                      exact False.elim (children_subtrees_disjoint hc1p hc2p hc12 (hx1h ▸ hu1i) hyc)
                  · rw [if_neg ha] at h2'; simp at h2'; exact h2'
                · exact False.elim (hnout (inSubtree_trans (inSubtree_of_parent hc2p) hyc))
              · exact False.elim (hmneg y hyn)
  obtain ⟨alLo, hLo_pos, hLo_notU, hLo_sub, hLo_nd, hLo_len2, hLo_abs, hLo_V, hLo_M⟩ := hLo
  -- Step 2: at most 1 anchor `alHi` for `pHi` (strictly OUTSIDE `Sub(qHi)`, hence outside `Sub(pLo)`!)
  have hHi : ∃ (alHi : List (Fin n)),
      (∀ x ∈ alHi, s.pos x) ∧
      (∀ x ∈ alHi, ¬ U x) ∧
      (∀ x ∈ alHi, ¬ InSubtree D.forest qHi (home D x)) ∧
      alHi.Nodup ∧
      alHi.length ≤ 1 ∧
      (∀ (m : Sample n), (∀ y, U y → m.pos y) → (∀ x ∈ alHi, m.pos x) →
        ActiveSub D.forest (sampleHomes D m) qHi → VTree D.forest (sampleHomes D m) pHi) ∧
      (∀ (m : Sample n), (∀ y, m.pos y → U y ∨ y ∈ alHi ∨ InSubtree D.forest qHi (home D y)) →
        (∀ y, ¬ m.neg y) → (∀ x ∈ alHi, m.pos x) →
        ∀ x ∈ alHi, if sampleHomes D m pHi then x ∈ M_at D m pHi else x ∈ M_other D m pHi qHi) := by
    by_cases hFu_hi : Fu pHi
    · obtain ⟨x, hxU, hxh⟩ := hFu_hi
      exists []; refine ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
        List.nodup_nil, by simp,
        fun m hUm _ _ => Or.inl ⟨x, Or.inl (hUm x hxU), hxh⟩,
        (fun _ _ _ _ _ h => nomatch h)⟩
    · rcases hpar.2.1 with ⟨x, hxp, hxh⟩ | ⟨c1, c2, hc12, hc1p, hc2p, ⟨u1, ⟨x1, hx1p, hx1h⟩, hu1i⟩, ⟨u2, ⟨x2, hx2p, hx2h⟩, hu2i⟩⟩
      · have hx_notU : ¬ U x := fun h => hFu_hi ⟨x, h, hxh⟩
        have hx_nq : ¬ InSubtree D.forest qHi (home D x) := by
          intro hq
          have h1 := D.forest.parent_depth pHi qHi hqHi.1
          have h2 := inSubtree_depth_le hq
          rw [hxh] at h2; omega
        refine ⟨[x], fun z hz => by simp at hz; exact hz ▸ hxp,
          fun z hz => by simp at hz; exact hz ▸ hx_notU,
          fun z hz => by simp at hz; exact hz ▸ hx_nq,
          (by simp), by simp,
          fun m _ hmal _ => Or.inl ⟨x, Or.inl (hmal x (List.mem_cons_self ..)), hxh⟩, ?_⟩
        intro m hmpos hmneg hmal z hz
        simp only [List.mem_singleton] at hz; subst z
        have hFmp : sampleHomes D m pHi := ⟨x, Or.inl (hmal x (List.mem_cons_self ..)), hxh⟩
        rw [if_pos hFmp]
        simp only [M_at, List.mem_filter, mem_elems, decide_eq_true_eq]
        refine ⟨hmal x (List.mem_cons_self ..), hxh, ?_⟩
        intro y hy hyh
        rcases hy with hyp | hyn
        · rcases hmpos y hyp with hyU | hya | hq
          · exact False.elim (hFu_hi ⟨y, hyU, hyh⟩)
          · simp only [List.mem_singleton] at hya; exact hya
          · exact False.elim (hx_nq (by rw [hxh, ← hyh]; exact hq))
        · exact False.elim (hmneg y hyn)
      · -- `pHi` is a branch node: one of `c1, c2` is `≠ qHi`!
        have hex_other : ∃ c' u' x', c' ≠ qHi ∧ ParentStep D.forest pHi c' ∧
            s.pos x' ∧ home D x' = u' ∧ InSubtree D.forest c' u' := by
          by_cases h1 : c1 = qHi
          · exact ⟨c2, u2, x2, h1 ▸ hc12.symm, hc2p, hx2p, hx2h, hu2i⟩
          · exact ⟨c1, u1, x1, h1, hc1p, hx1p, hx1h, hu1i⟩
        obtain ⟨c', u', x', hc'ne, hc'p, hx'p, hx'h, hu'i⟩ := hex_other
        by_cases ha : ActiveSub D.forest Fu c'
        · exists []; refine ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
            List.nodup_nil, by simp, ?_, (fun _ _ _ _ _ h => nomatch h)⟩
          intro m hUm _ hqAct
          obtain ⟨w, ⟨y, hyU, hyh⟩, hwi⟩ := ha
          exact Or.inr ⟨c', qHi, hc'ne, hc'p, hqHi.1, ⟨w, ⟨y, Or.inl (hUm y hyU), hyh⟩, hwi⟩, hqAct⟩
        · have hx'_notU : ¬ U x' := fun hU => ha ⟨u', ⟨x', hU, hx'h⟩, hu'i⟩
          have hx'_nq : ¬ InSubtree D.forest qHi (home D x') := fun hq =>
            children_subtrees_disjoint hc'p hqHi.1 hc'ne (hx'h ▸ hu'i) hq
          refine ⟨[x'], fun z hz => by simp at hz; exact hz ▸ hx'p,
            fun z hz => by simp at hz; exact hz ▸ hx'_notU,
            fun z hz => by simp at hz; exact hz ▸ hx'_nq,
            (by simp), by simp, ?_, ?_⟩
          · intro m _ hmal hqAct
            exact Or.inr ⟨c', qHi, hc'ne, hc'p, hqHi.1,
              ⟨u', ⟨x', Or.inl (hmal x' (List.mem_cons_self ..)), hx'h⟩, hu'i⟩, hqAct⟩
          · intro m hmpos hmneg hmal z hz
            simp only [List.mem_singleton] at hz; subst z
            have hnot_Fmp : ¬ sampleHomes D m pHi := by
              rintro ⟨y, hyp | hyn, hyh⟩
              · rcases hmpos y hyp with hyU | hya | hq
                · exact hFu_hi ⟨y, hyU, hyh⟩
                · simp only [List.mem_singleton] at hya; subst y
                  have : StrictAncestor D.forest pHi (home D x') := by
                    rcases (hx'h ▸ hu'i : InSubtree D.forest c' (home D x')) with heq | hs
                    · exact heq ▸ StrictAncestor.parent hc'p
                    · exact StrictAncestor.trans (StrictAncestor.parent hc'p) hs
                  exact strictAncestor_ne this hyh.symm
                · have := D.forest.parent_depth pHi qHi hqHi.1
                  have := inSubtree_depth_le hq
                  rw [hyh] at this; omega
              · exact hmneg y hyn
            rw [if_neg hnot_Fmp]
            simp only [M_other, List.mem_filter, mem_elems, decide_eq_true_eq]
            refine ⟨hmal x' (List.mem_cons_self ..), c', hc'ne, hc'p, hx'h ▸ hu'i, ?_⟩
            intro y hy hyc
            rcases hy with hyp | hyn
            · rcases hmpos y hyp with hyU | hya | hq
              · exact False.elim (ha ⟨home D y, ⟨y, hyU, rfl⟩, hyc⟩)
              · simp only [List.mem_singleton] at hya; exact hya
              · exact False.elim (children_subtrees_disjoint hc'p hqHi.1 hc'ne hyc hq)
            · exact False.elim (hmneg y hyn)
  obtain ⟨alHi, hHi_pos, hHi_notU, hHi_nq, hHi_nd, hHi_len1, hHi_V, hHi_M⟩ := hHi
  -- Combine `al = alLo ++ alHi`!
  let al := alLo ++ alHi
  have hdisj_lh : ∀ x ∈ alLo, x ∉ alHi := fun x hxLo hxHi =>
    hHi_nq x hxHi (inSubtree_trans hqHi.2 (hLo_sub x hxLo))
  have hal_nd : al.Nodup := List.nodup_append.mpr ⟨hLo_nd, hHi_nd, fun x hx y hy heq =>
    hdisj_lh x hx (heq ▸ hy)⟩
  have hal_pos : ∀ x ∈ al, s.pos x := fun x hx =>
    (List.mem_append.mp hx).elim (hLo_pos x) (hHi_pos x)
  have hal_notU : ∀ x ∈ al, ¬ U x := fun x hx =>
    (List.mem_append.mp hx).elim (hLo_notU x) (hHi_notU x)
  have hal_len3 : al.length ≤ 3 := by simp [al]; omega
  have hal_abs : (∃ y₀, U y₀ ∧ InSubtree D.forest pLo (home D y₀)) → al.length ≤ 2 := by
    intro h; have := hLo_abs h; simp [al]; omega
  let m : Sample n := ⟨fun y => U y ∨ y ∈ al, fun _ => False, fun _ ⟨_, hn⟩ => hn⟩
  have hFm_sub : Subset (sampleHomes D m) Fs := by
    rintro i ⟨y, (hyU | hya) | hyn, rfl⟩
    · exact ⟨y, hUs y hyU, rfl⟩
    · exact ⟨y, hal_pos y hya, rfl⟩
    · exact False.elim hyn
  have hV_lo : VTree D.forest (sampleHomes D m) pLo :=
    hLo_V m (fun y hy => Or.inl hy) (fun x hx => Or.inr (List.mem_append.mpr (Or.inl hx)))
  have hqAct : ActiveSub D.forest (sampleHomes D m) qHi := by
    obtain ⟨w, hw, hwi⟩ := vTree_activeSub hV_lo
    exact ⟨w, hw, inSubtree_trans hqHi.2 hwi⟩
  have hV_hi : VTree D.forest (sampleHomes D m) pHi :=
    hHi_V m (fun y hy => Or.inl hy) (fun x hx => Or.inr (List.mem_append.mpr (Or.inr hx))) hqAct
  have hedge_m : (pHi, pLo) ∈ vEdges D.forest (sampleHomes D m) := by
    rw [mem_vEdges]
    refine ⟨hV_lo, ?_⟩
    rw [vPar_eq_some_iff]
    refine ⟨hstr, hV_hi, fun w h1 h2 hwV => hpar.2.2 w h1 h2 (vTree_mono hFm_sub w hwV)⟩
  exists al; dsimp only; refine ⟨hal_pos, hal_notU, hal_nd, hal_len3, hal_abs, hedge_m, ?_⟩
  intro x hx
  simp only [M_edge, List.mem_filter, mem_elems, decide_eq_true_eq]
  refine ⟨Or.inr hx, ?_⟩
  rcases List.mem_append.mp hx with hxLo | hxHi
  · left
    exact hLo_M m (fun y hy => by
      rcases hy with hyU | hya
      · exact Or.inl hyU
      · rcases List.mem_append.mp hya with h1 | h2
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr fun hsub => hHi_nq y h2 (inSubtree_trans hqHi.2 hsub)))
      (fun _ hn => hn) (fun z hz => Or.inr (List.mem_append.mpr (Or.inl hz))) x hxLo
  · right
    exact hHi_M m (fun y hy => by
      rcases hy with hyU | hya
      · exact Or.inl hyU
      · rcases List.mem_append.mp hya with h1 | h2
        · exact Or.inr (Or.inr (inSubtree_trans hqHi.2 (hLo_sub y h1)))
        · exact Or.inr (Or.inl h2))
      (fun _ hn => hn) (fun z hz => Or.inr (List.mem_append.mpr (Or.inr hz))) x hxHi

private structure OriginImpVT {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) where
  small : Sample n
  cfg : CandImpVT a n
  mem : cfg ∈ buildCandsImpVT D small
  hpos1 : 1 ≤ (elems small.pos).length
  hpos_le : (elems small.pos).length ≤ 2 * t + 2
  hneg0 : ∀ x, ¬ small.neg x

/-- Positive-only improper virtual-tree compression with `k = 2t + 2`, `0` negative witnesses,
    and variable-length bitstring budget `varBits (maxStatesImpVT t)` for all `t ≥ 2`. -/
private theorem filter_filter_eq_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) :
    l.filter p = (l.filter q).filter p := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.filter_cons]
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases hp : p a
    · cases hq : q a <;> simp [hp, ih']
    · have hq : q a = true := h a (List.mem_cons_self ..) hp
      simp [hp, hq, ih']

theorem improper_point_budget_vt_2t_plus_2 {n t : Nat} (ht : 2 ≤ t)
    (G : Graph n) (tw : TreewidthAtMost G t) :
    Nonempty (SampleCompression n G (2 * t + 2) (varBits (maxStatesImpVT t))) := by
  classical
  have ht1 : 1 ≤ t := by omega
  obtain ⟨a₀, ⟨D₀⟩⟩ := tw
  obtain ⟨a, D, hbin⟩ := exists_binary_tree_decomposition D₀
  let b := varBits (maxStatesImpVT t)
  let msgFn (p : OriginImpVT D) : Msg n :=
    (p.small, encodeVarIdx (buildCandsImpVT D p.small) p.cfg)
  apply of_fibers_improper msgFn (fun p => evalCandImpVT D p.cfg)
  intro s ⟨B, ⟨c, r, hB⟩, hb⟩ ⟨x₀, hx₀⟩
  have hB_eq : B = Ball G c r := funext fun y => propext (hB y)
  subst hB_eq
  let Fs := posHomes D s
  have hFs_ne : ∃ u, Fs u := ⟨home D x₀, x₀, hx₀, rfl⟩
  -- Helper for any non-bridge cut `S_cut` with `S_cut.wall ⊆ D.bags v` and `VTree D.forest Fs v`!
  have supply_bag : ∀ (v : Fin a) (S_cut : Cut G),
      VTree D.forest Fs v →
      Subset S_cut.wall (D.bags v) →
      S_cut.left c →
      (∀ y, s.pos y → S_cut.right y) →
      ∃ i : OriginImpVT D,
        (∃ x, supp (msgFn i).1 x) ∧ Subsample s (msgFn i).1 ∧
        sampleSize (msgFn i).1 ≤ 2 * t + 2 ∧ (msgFn i).2.length ≤ b ∧
        ∀ j, msgFn j = msgFn i → Realizes (evalCandImpVT D j.cfg) s := by
    intro v S_cut hv hwall_sub hleft hright
    let Sw := widenCut S_cut (D.bags v)
    have hSw_wall : Sw.wall = D.bags v := widenCut_wall_eq S_cut (D.bags v) hwall_sub
    have hSbag_wall : (singleBagCutVT D v).wall = D.bags v := by
      funext x; apply propext; simp [singleBagCutVT, Cut.wall]
    have hwall_eq : Sw.wall = (singleBagCutVT D v).wall := hSw_wall.trans hSbag_wall.symm
    obtain ⟨O, f, oList, _, hfp, hlower, hupper, hU_card, hO_eq, hO_mem, _⟩ :=
      positive_fibers_tight (S := Sw) hb (Or.inl hleft) (fun y hy => Or.inl (hright y hy))
    let U : VertexSet n := fun x => ∃ w, O w ∧ f w = x
    have hUs : Subset U s.pos := by rintro _ ⟨w, hw, rfl⟩; exact hfp w hw
    have hU_ne : ∃ u, U u := by
      obtain ⟨w, hwO, _⟩ := hlower x₀ hx₀
      exact ⟨f w, w, hwO, rfl⟩
    have hU_le : (elems U).length ≤ t + 1 := by
      have hw : setCard Sw.wall ≤ t + 1 := by rw [hSw_wall]; exact D.width_bound v
      change (elems U).length ≤ setCard Sw.wall at hU_card
      omega
    obtain ⟨al, hal_pos, hal_notU, hal_nd, hanch⟩ := anchor_pos_node D hv
    let m : Sample n := ⟨fun y => U y ∨ y ∈ al, fun _ => False, fun _ ⟨_, hn⟩ => hn⟩
    let P := elems m.pos
    have hP_len : P.length = (elems U).length + al.length := by
      have hnd_app : (elems U ++ al).Nodup :=
        List.nodup_append.mpr ⟨nodup_elems U, hal_nd, fun x hx y hy heq =>
          hal_notU y hy (heq ▸ (mem_elems U x).mp hx)⟩
      have h1 : P.length ≤ (elems U ++ al).length :=
        cover (nodup_elems m.pos) fun y hy => by
          rcases (mem_elems m.pos y).mp hy with hU | hya
          · exact List.mem_append.mpr (Or.inl ((mem_elems U y).mpr hU))
          · exact List.mem_append.mpr (Or.inr hya)
      have h2 : (elems U ++ al).length ≤ P.length :=
        cover hnd_app fun y hy => by
          rcases List.mem_append.mp hy with hU | hya
          · exact (mem_elems m.pos y).mpr (Or.inl ((mem_elems U y).mp hU))
          · exact (mem_elems m.pos y).mpr (Or.inr hya)
      rw [List.length_append] at h1 h2; omega
    have hU_pos : 1 ≤ (elems U).length := by
      obtain ⟨u, hu⟩ := hU_ne
      cases h : elems U with
      | nil => have := (mem_elems U u).mpr hu; rw [h] at this; nomatch this
      | cons _ _ => simp
    have hal_le2 : al.length ≤ 2 := by rcases hanch with ⟨_, h1, _⟩ | ⟨_, h2, _⟩ <;> omega
    have hP_pos : 1 ≤ P.length := by omega
    have hP_le : P.length ≤ 2 * t + 2 := by omega
    have hsz_m : sampleSize m ≤ 2 * t + 2 := by
      have hsub : ∀ y ∈ elems (supp m), y ∈ P := fun y hy => by
        rcases (mem_elems (supp m) y).mp hy with hp | hn
        · exact (mem_elems m.pos y).mpr hp
        · exact False.elim hn
      exact Nat.le_trans (cover (nodup_elems (supp m)) hsub) hP_le
    -- `outSub = P.filter (fun x => decide (x ∈ al))` is a sublist of `posCands` of length `al.length`!
    let outSub := P.filter (fun x => decide (x ∈ al))
    let uList := P.filter (fun x => decide (x ∉ outSub))
    have huList_iff : ∀ y, y ∈ uList ↔ U y := by
      intro y
      simp only [uList, outSub, P, List.mem_filter, mem_elems, decide_eq_true_eq]
      constructor
      · rintro ⟨hyU | hya, hnot⟩
        · exact hyU
        · exact False.elim (hnot ⟨Or.inr hya, hya⟩)
      · intro hyU
        exact ⟨Or.inl hyU, fun ⟨_, hya⟩ => hal_notU y hya hyU⟩
    have hU_fun_eq : (fun y => y ∈ uList) = U := funext fun y => propext (huList_iff y)
    have hout_len : outSub.length = al.length := by
      have h1 : outSub.length ≤ al.length :=
        cover ((nodup_elems m.pos).filter _) fun y hy => of_decide_eq_true (List.mem_filter.mp hy).2
      have h2 : al.length ≤ outSub.length :=
        cover hal_nd fun y hy => List.mem_filter.mpr ⟨(mem_elems m.pos y).mpr (Or.inr hy), decide_eq_true hy⟩
      omega
    have hmem_bucket : ∀ (jMax : Nat) (posCands : List (Fin n)),
        al.length ≤ jMax →
        (∀ x ∈ al, x ∈ posCands) →
        (∃ p, posCands = P.filter p) →
        CandImpVT.bag v uList oList ∈ buildBagBucketImp D jMax P posCands v := by
      intro jMax posCands hjmax hal_sub ⟨pred, hpred⟩
      unfold buildBagBucketImp
      rw [List.mem_flatMap]
      have hout_posCands : outSub = posCands.filter (fun x => decide (x ∈ al)) := by
        rw [hpred]
        dsimp [outSub]
        induction P with
        | nil => simp
        | cons a tl ih =>
          simp only [List.filter_cons]
          by_cases ha : a ∈ al
          · have hpa : pred a = true := by
              have hmem := hal_sub a ha
              rw [hpred, List.mem_filter] at hmem
              exact hmem.2
            simp [ha, hpa, ih]
          · by_cases hpa : pred a <;> simp [ha, hpa, ih]
      have hout_sub_pc : outSub.length ≤ posCands.length := by
        rw [hout_posCands]; exact List.length_filter_le _ _
      refine ⟨outSub.length, List.mem_range.mpr (by omega), ?_⟩
      have hcap : 1 ≤ P.length - outSub.length ∧ P.length - outSub.length ≤ t + 1 := by omega
      rw [if_pos hcap, List.mem_flatMap]
      refine ⟨outSub, ?_, ?_⟩
      · rw [hout_posCands]; exact filter_mem_sublistsLen _ posCands
      · rw [List.mem_map]
        refine ⟨oList, ?_, rfl⟩
        change oList ∈ choices (hitFibers (singleBagCutVT D v) (fun x => x ∈ uList))
        rw [hU_fun_eq, ← hitFibers_eq_of_wall_eq hwall_eq]
        exact hO_mem
    let cfg := CandImpVT.bag v uList oList
    have hcfg_mem : cfg ∈ buildCandsImpVT D m := by
      unfold buildCandsImpVT
      rw [List.mem_append, List.mem_append]
      rcases hanch with ⟨hFm_v, hl1, hM⟩ | ⟨hBr_v, hl2, hM⟩
      · left; left
        rw [List.mem_flatMap]
        exact ⟨v, (mem_elems _ _).mpr hFm_v, hmem_bucket 1 (M_at D m v) hl1 hM ⟨_, rfl⟩⟩
      · left; right
        rw [List.mem_flatMap]
        exact ⟨v, (mem_elems _ _).mpr hBr_v, hmem_bucket 2 (M_br D m v) hl2 hM ⟨_, rfl⟩⟩
    let orig : OriginImpVT D := ⟨m, cfg, hcfg_mem, hP_pos, hP_le, fun _ hn => hn⟩
    have hlen_cands : (buildCandsImpVT D m).length ≤ 2 ^ (b + 1) - 1 :=
      Nat.le_trans
        (Nat.le_trans (buildCandsImpVT_length_le ht1 D hbin m hP_pos (fun _ hn => hn))
          (vtImpStateBound_le_maxStatesImpVT t hP_pos hP_le))
        (le_two_pow_varBits_sub_one _)
    obtain ⟨u_ex, hu_ex⟩ := hU_ne
    refine ⟨orig, ⟨u_ex, Or.inl (Or.inl hu_ex)⟩,
      ⟨fun y hy => hy.elim (hUs y) (hal_pos y), fun _ hn => False.elim hn⟩,
      hsz_m, encodeVarIdx_length_le hlen_cands hcfg_mem, ?_⟩
    intro orig' heq_msg
    obtain ⟨heq_m, heq_bits⟩ := Prod.mk.inj heq_msg
    cases orig' with
    | mk small' cfg' mem' hp1' hple' hneg' =>
      dsimp [msgFn, orig] at heq_m heq_bits
      subst heq_m
      have hcfg_eq : cfg' = cfg := encodeVarIdx_inj mem' hcfg_mem heq_bits
      subst hcfg_eq
      dsimp [evalCandImpVT, cfg]
      rw [hU_fun_eq, ← hO_eq, ← core_eq_of_wall_eq hwall_eq]
      exact ⟨fun y hy => hlower y hy, fun y hy hhit => hb.2 y hy (hupper y hhit)⟩
  -- Invoke `locate_vt` on `Fs = posHomes D s`!
  have hsub_bags := evalVTCut_wall_sub_bag D
  rcases locate_vt D hbin hFs_ne (home D c) with
    ⟨hV, hleft, hright⟩ |
    ⟨rS, hV, _, hleft, hright⟩ |
    ⟨v, q, hFv, _, _, hleft, hright⟩ |
    ⟨pLo, hV, _, hleft, hright⟩ |
    ⟨pHi, pLo, hedge, hleft, hright⟩ |
    ⟨pHi, pLo, hedge, hleft, hright⟩
  · exact supply_bag (home D c) (evalVTCut D (.bag (home D c))) hV
      (hsub_bags.1 (home D c)) (hleft.symm ▸ home_mem D c) (fun y _ => hright y)
  · exact supply_bag rS (evalVTCut D (.aboveRoot rS)) hV
      (hsub_bags.2.1 rS) (hleft c (home_mem D c)) (fun y hy => hright (home D y) ⟨y, hy, rfl⟩ y (home_mem D y))
  · exact supply_bag v (evalVTCut D (.child v q)) (Or.inl hFv)
      (hsub_bags.2.2.1 v q) (hleft c (home_mem D c)) (fun y hy => hright (home D y) ⟨y, hy, rfl⟩ y (home_mem D y))
  · exact supply_bag pLo (evalVTCut D (.copyAbove pLo)) hV
      (hsub_bags.2.2.2.1 pLo) (hleft c (home_mem D c)) (fun y hy => hright (home D y) ⟨y, hy, rfl⟩ y (home_mem D y))
  · exact supply_bag pHi (evalVTCut D (.copyBelow pHi pLo)) (vPar_some (mem_vEdges.mp hedge).2).2.1
      (hsub_bags.2.2.2.2 pHi pLo) (hleft c (home_mem D c)) (fun y hy => hright (home D y) ⟨y, hy, rfl⟩ y (home_mem D y))
  · -- Case 6: Bridge cut with `exitHitFibers` + 1-Anchor Absorption (`|m| ≤ 2t + 2`)!
    let S_cut := evalVTCut D (.bridge pHi pLo)
    have hleft_c : S_cut.left c := hleft c (home_mem D c)
    have hright_pos : Subset s.pos S_cut.right := fun y hy => hright (home D y) ⟨y, hy, rfl⟩ y (home_mem D y)
    obtain ⟨O, f, oList, hO_wall, hfp, hlower, hupper, hU_card, hO_eq, hO_mem, htight⟩ :=
      exit_positive_fibers_tight (S := S_cut) hb hleft_c hright_pos
    let U : VertexSet n := fun x => ∃ w, O w ∧ f w = x
    have hUs : Subset U s.pos := by rintro _ ⟨w, hw, rfl⟩; exact hfp w hw
    have hU_ne : ∃ u, U u := by
      obtain ⟨w, hwO, _⟩ := hlower x₀ hx₀
      exact ⟨f w, w, hwO, rfl⟩
    have hU_pos : 1 ≤ (elems U).length := by
      obtain ⟨u, hu⟩ := hU_ne
      cases h : elems U with
      | nil => have := (mem_elems U u).mpr hu; rw [h] at this; nomatch this
      | cons _ _ => simp
    have hU_le : (elems U).length ≤ 2 * t :=
      Nat.le_trans hU_card (evalVTCut_bridge_wall_le_2t ht1 D pHi pLo)
    obtain ⟨al, hal_pos, hal_notU, hal_nd, hal_len3, hal_abs, hedge_m, hM_edge⟩ :=
      anchor_pos_edge D hbin hUs hedge
    let m : Sample n := ⟨fun y => U y ∨ y ∈ al, fun _ => False, fun _ ⟨_, hn⟩ => hn⟩
    let P := elems m.pos
    have hP_len : P.length = (elems U).length + al.length := by
      have hnd_app : (elems U ++ al).Nodup :=
        List.nodup_append.mpr ⟨nodup_elems U, hal_nd, fun x hx y hy heq =>
          hal_notU y hy (heq ▸ (mem_elems U x).mp hx)⟩
      have h1 : P.length ≤ (elems U ++ al).length :=
        cover (nodup_elems m.pos) fun y hy => by
          rcases (mem_elems m.pos y).mp hy with hU | hya
          · exact List.mem_append.mpr (Or.inl ((mem_elems U y).mpr hU))
          · exact List.mem_append.mpr (Or.inr hya)
      have h2 : (elems U ++ al).length ≤ P.length :=
        cover hnd_app fun y hy => by
          rcases List.mem_append.mp hy with hU | hya
          · exact (mem_elems m.pos y).mpr (Or.inl ((mem_elems U y).mp hU))
          · exact (mem_elems m.pos y).mpr (Or.inr hya)
      rw [List.length_append] at h1 h2; omega
    -- **1-Anchor Absorption** bounds `P.length ≤ 2 * t + 2`!
    have hP_le : P.length ≤ 2 * t + 2 := by
      by_cases hfull : (elems U).length = 2 * t
      · have habs := bridge_exit_absorb_witness ht D hedge hO_wall
          (fun w hw => ⟨f w, hfp w hw, rfl⟩)
          (fun w hw => ⟨exitMinLvl S_cut U w, (htight w hw).2.1⟩) hfull
        have hal2 : al.length ≤ 2 := hal_abs habs
        omega
      · omega
    have hP_pos : 1 ≤ P.length := by omega
    have hsz_m : sampleSize m ≤ 2 * t + 2 := by
      have hsub : ∀ y ∈ elems (supp m), y ∈ P := fun y hy => by
        rcases (mem_elems (supp m) y).mp hy with hp | hn
        · exact (mem_elems m.pos y).mpr hp
        · exact False.elim hn
      exact Nat.le_trans (cover (nodup_elems (supp m)) hsub) hP_le
    let outSub := P.filter (fun x => decide (x ∈ al))
    let uList := P.filter (fun x => decide (x ∉ outSub))
    have huList_iff : ∀ y, y ∈ uList ↔ U y := by
      intro y
      simp only [uList, outSub, P, List.mem_filter, mem_elems, decide_eq_true_eq]
      constructor
      · rintro ⟨hyU | hya, hnot⟩
        · exact hyU
        · exact False.elim (hnot ⟨Or.inr hya, hya⟩)
      · intro hyU
        exact ⟨Or.inl hyU, fun ⟨_, hya⟩ => hal_notU y hya hyU⟩
    have hU_fun_eq : (fun y => y ∈ uList) = U := funext fun y => propext (huList_iff y)
    have hout_len : outSub.length = al.length := by
      have h1 : outSub.length ≤ al.length :=
        cover ((nodup_elems m.pos).filter _) fun y hy => of_decide_eq_true (List.mem_filter.mp hy).2
      have h2 : al.length ≤ outSub.length :=
        cover hal_nd fun y hy => List.mem_filter.mpr ⟨(mem_elems m.pos y).mpr (Or.inr hy), decide_eq_true hy⟩
      omega
    have hout_edge : outSub = (M_edge D m pHi pLo).filter (fun x => decide (x ∈ al)) := by
      dsimp [outSub, M_edge]
      exact filter_filter_eq_of_imp P _ _ fun x _ hx => by
        have hmem := hM_edge x (of_decide_eq_true hx)
        dsimp [M_edge] at hmem
        exact (List.mem_filter.mp hmem).2
    let cfg := CandImpVT.bridge pHi pLo uList oList
    have hcfg_mem : cfg ∈ buildCandsImpVT D m := by
      unfold buildCandsImpVT
      rw [List.mem_append, List.mem_append]
      right
      rw [List.mem_flatMap]
      refine ⟨(pHi, pLo), hedge_m, ?_⟩
      unfold buildBridgeBucketImp
      rw [List.mem_flatMap]
      have hout_le_M : outSub.length ≤ (M_edge D m pHi pLo).length := by
        rw [hout_edge]; exact List.length_filter_le _ _
      refine ⟨outSub.length, List.mem_range.mpr (by dsimp only; omega), ?_⟩
      have hcap : 1 ≤ P.length - outSub.length ∧ P.length - outSub.length ≤ 2 * t := by omega
      rw [if_pos hcap, List.mem_flatMap]
      refine ⟨outSub, ?_, ?_⟩
      · rw [hout_edge]; exact filter_mem_sublistsLen _ (M_edge D m pHi pLo)
      · rw [List.mem_map]
        refine ⟨oList, ?_, rfl⟩
        change oList ∈ choices (exitHitFibers S_cut (fun x => x ∈ uList))
        rw [hU_fun_eq]; exact hO_mem
    let orig : OriginImpVT D := ⟨m, cfg, hcfg_mem, hP_pos, hP_le, fun _ hn => hn⟩
    have hlen_cands : (buildCandsImpVT D m).length ≤ 2 ^ (b + 1) - 1 :=
      Nat.le_trans
        (Nat.le_trans (buildCandsImpVT_length_le ht1 D hbin m hP_pos (fun _ hn => hn))
          (vtImpStateBound_le_maxStatesImpVT t hP_pos hP_le))
        (le_two_pow_varBits_sub_one _)
    obtain ⟨u_ex, hu_ex⟩ := hU_ne
    refine ⟨orig, ⟨u_ex, Or.inl (Or.inl hu_ex)⟩,
      ⟨fun y hy => hy.elim (hUs y) (hal_pos y), fun _ hn => False.elim hn⟩,
      hsz_m, encodeVarIdx_length_le hlen_cands hcfg_mem, ?_⟩
    intro orig' heq_msg
    obtain ⟨heq_m, heq_bits⟩ := Prod.mk.inj heq_msg
    cases orig' with
    | mk small' cfg' mem' hp1' hple' hneg' =>
      dsimp [msgFn, orig] at heq_m heq_bits
      subst heq_m
      have hcfg_eq : cfg' = cfg := encodeVarIdx_inj mem' hcfg_mem heq_bits
      subst hcfg_eq
      dsimp [evalCandImpVT, cfg]
      rw [hU_fun_eq, ← hO_eq]
      exact ⟨fun y hy => hlower y hy, fun y hy hhit => hb.2 y hy (hupper y hhit)⟩

/-! ### Finite `decide` Certificates for `t = 2..9` and Uniform `4(t + 1)` Theorem -/

private theorem chkImpVT_2 : checkStatesImpVT 2 127 = true := by decide
private theorem chkImpVT_3 : checkStatesImpVT 3 511 = true := by decide
private theorem chkImpVT_4 : checkStatesImpVT 4 1023 = true := by decide
private theorem chkImpVT_5 : checkStatesImpVT 5 2047 = true := by decide
private theorem chkImpVT_6 : checkStatesImpVT 6 4095 = true := by decide
private theorem chkImpVT_7 : checkStatesImpVT 7 16383 = true := by decide
private theorem chkImpVT_8 : checkStatesImpVT 8 32767 = true := by decide
private theorem chkImpVT_9 : checkStatesImpVT 9 65535 = true := by decide

/-- **Uniform `4(t + 1)` Improper Graph-Ball Sample Compression for ALL `t ≥ 0`**:
    Drops the uniform improper constant from `6` (`Improved7.improper_compression_6`) all the way
    to `4` across every treewidth `t ≥ 0` (using zero negative witnesses for `t ≥ 2`). -/
theorem improper_compression_4_all {n t : Nat} (hn : 1 ≤ n)
    (G : Graph n) (tw : TreewidthAtMost G t) :
    HasSampleCompression G (4 * (t + 1)) := by
  let base : Fin n := ⟨0, hn⟩
  match t with
  | 0 =>
    obtain ⟨C⟩ := width_zero base tw
    exact ⟨1, 0, by decide, ⟨LowerBound.ProperCompression.toSampleCompression C⟩⟩
  | 1 =>
    obtain ⟨C⟩ := ForestExact2.width_one_exact_2_0 hn G tw
    exact ⟨2, 0, by decide, ⟨LowerBound.ProperCompression.toSampleCompression C⟩⟩
  | 2 =>
    have hb : varBits (maxStatesImpVT 2) ≤ 6 := varBits_le_of_le (maxStatesImpVT_le_of_check chkImpVT_2)
    exact ⟨6, varBits (maxStatesImpVT 2), by omega, improper_point_budget_vt_2t_plus_2 (by decide) G tw⟩
  | 3 =>
    have hb : varBits (maxStatesImpVT 3) ≤ 8 := varBits_le_of_le (maxStatesImpVT_le_of_check chkImpVT_3)
    exact ⟨8, varBits (maxStatesImpVT 3), by omega, improper_point_budget_vt_2t_plus_2 (by decide) G tw⟩
  | 4 =>
    have hb : varBits (maxStatesImpVT 4) ≤ 9 := varBits_le_of_le (maxStatesImpVT_le_of_check chkImpVT_4)
    exact ⟨10, varBits (maxStatesImpVT 4), by omega, improper_point_budget_vt_2t_plus_2 (by decide) G tw⟩
  | 5 =>
    have hb : varBits (maxStatesImpVT 5) ≤ 10 := varBits_le_of_le (maxStatesImpVT_le_of_check chkImpVT_5)
    exact ⟨12, varBits (maxStatesImpVT 5), by omega, improper_point_budget_vt_2t_plus_2 (by decide) G tw⟩
  | 6 =>
    have hb : varBits (maxStatesImpVT 6) ≤ 11 := varBits_le_of_le (maxStatesImpVT_le_of_check chkImpVT_6)
    exact ⟨14, varBits (maxStatesImpVT 6), by omega, improper_point_budget_vt_2t_plus_2 (by decide) G tw⟩
  | 7 =>
    have hb : varBits (maxStatesImpVT 7) ≤ 13 := varBits_le_of_le (maxStatesImpVT_le_of_check chkImpVT_7)
    exact ⟨16, varBits (maxStatesImpVT 7), by omega, improper_point_budget_vt_2t_plus_2 (by decide) G tw⟩
  | 8 =>
    have hb : varBits (maxStatesImpVT 8) ≤ 14 := varBits_le_of_le (maxStatesImpVT_le_of_check chkImpVT_8)
    exact ⟨18, varBits (maxStatesImpVT 8), by omega, improper_point_budget_vt_2t_plus_2 (by decide) G tw⟩
  | 9 =>
    have hb : varBits (maxStatesImpVT 9) ≤ 15 := varBits_le_of_le (maxStatesImpVT_le_of_check chkImpVT_9)
    exact ⟨20, varBits (maxStatesImpVT 9), by omega, improper_point_budget_vt_2t_plus_2 (by decide) G tw⟩
  | d + 10 =>
    exact Improved7.improper_compression_4_ge_10 n (d + 10) (by omega) G tw

end ImproperVT4


/-! ## Section 4: Proper `k = 4t` Binary Virtual-Tree Compression (Mode A + Absorption + 1-Gate TightAt + `varWord`) -/

section ProperVT4t

/-- Candidate specification for the `k = 4t` proper VT compression scheme:
    - `modeA sp uList oList`: Mode A (`excess1 G wStar`) on any `VTCutSpec`, eliminating 1 negative witness;
    - `tight pHi pLo uList oList zStar`: Bridge cut with 1-gate `ExitTightSlack` at `zStar ∈ oList`
      and Mode A on a second gate `wStar ≠ zStar`, eliminating 2 negative witnesses (only when `p + neg = 4t`). -/
inductive CandVT4t (a n : Nat)
  | modeA (sp : VTCutSpec a) (uList oList : List (Fin n))
  | tight (pHi pLo : Fin a) (uList oList : List (Fin n)) (zStar : Fin n)
  deriving DecidableEq

/-- Exact state-count upper bound for the `k = 4t` proper VT scheme at `(t, p, neg)`. -/
def vt4tStateBound (t p neg : Nat) : Nat :=
  let F := p + neg
  let E := 2 * F - 2
  let tBag :=
    if neg ≤ t + 1 then
      4 * linBound F 1 p (fun r => innerJCap (t + 1) p r (1 - (neg - t)))
    else 0
  let tBr :=
    if neg ≤ t + 2 then
      2 * linBound (F - 1) 2 p (fun r => innerJCap (t + 1) p r (2 - (neg - t)))
    else 0
  let tRoot :=
    if neg ≤ t + 2 then
      innerJCap (t + 1) p (min 2 p) (2 - (neg - t))
    else 0
  let tCB :=
    if neg ≤ t + 3 then
      linBound E 3 (3 * p) (fun r => innerJCap (t + 1) p r (3 - (neg - t)))
    else 0
  let tBrg :=
    if neg ≤ 2 * t + 2 then
      linBound E 3 (3 * p) (fun r => innerJCap (2 * t) p r (3 - (neg - (2 * t - 1))))
    else 0
  let tTight :=
    if p + neg = 4 * t then
      let t2d :=
        if 2 * t ≤ p ∧ p ≤ 2 * t + 2 then
          (2 * t) * linBound E 3 (3 * p) (fun r => fastBinom r (p - 2 * t))
        else 0
      let t2c :=
        if 2 * t - 1 ≤ p ∧ p ≤ 2 * t + 2 then
          (2 * (2 * t - 1)) * linBound E 3 (3 * p) (fun r => fastBinom r (p - (2 * t - 1)))
        else 0
      t2d + t2c
    else 0
  tBag + tBr + tRoot + tCB + tBrg + tTight

/-- Maximum state count of the `k = 4t` proper VT scheme over all valid `(p, neg)` with
    `1 ≤ p ≤ 2t + 2` and `p + neg ≤ 4t`. -/
def maxStatesVT4t (t : Nat) : Nat :=
  maxUpTo (2 * t + 3) (fun p =>
    if p = 0 then 0
    else maxUpTo (4 * t + 1) (fun neg =>
      if p + neg ≤ 4 * t then vt4tStateBound t p neg else 0) 0) 0

def checkStatesVT4t (t B : Nat) : Bool :=
  decide (maxStatesVT4t t ≤ B)

theorem maxStatesVT4t_le_of_check {t B : Nat} (h : checkStatesVT4t t B = true) :
    maxStatesVT4t t ≤ B :=
  of_decide_eq_true h

theorem vt4tStateBound_le_maxStatesVT4t (t : Nat) {p neg : Nat}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2 * t + 2) (htot : p + neg ≤ 4 * t) :
    vt4tStateBound t p neg ≤ maxStatesVT4t t := by
  unfold maxStatesVT4t
  have h1 := (le_maxUpTo (2 * t + 3) (fun p =>
    if p = 0 then 0
    else maxUpTo (4 * t + 1) (fun neg =>
      if p + neg ≤ 4 * t then vt4tStateBound t p neg else 0) 0) 0).2 p (by omega)
  have hp0 : p ≠ 0 := by omega
  simp only [hp0, ↓reduceIte] at h1
  have h2 := (le_maxUpTo (4 * t + 1) (fun neg =>
    if p + neg ≤ 4 * t then vt4tStateBound t p neg else 0) 0).2 neg (by omega)
  simp only [htot, ↓reduceIte] at h2
  exact Nat.le_trans h2 h1

private theorem mem_choices_length {α : Type} :
    ∀ {Ls : List (List α)} {o : List α}, o ∈ choices Ls → o.length = Ls.length
  | [], _, ho => by simp [choices] at ho; subst ho; rfl
  | L :: rest, o, ho => by
    simp only [choices, List.mem_flatMap, List.mem_map] at ho
    obtain ⟨x, _, o', ho', rfl⟩ := ho
    simp [mem_choices_length ho']

private theorem balProd_same : ∀ k, balProd k k = 1
  | 0 => rfl
  | k + 1 => by
    unfold balProd
    rw [Nat.div_self (Nat.succ_pos k)]
    simp [balProd_same k]

private theorem balProd_succ_self : ∀ k, 1 ≤ k → balProd (k + 1) k = 2
  | 0, hk => by omega
  | 1, _ => by decide
  | k + 2, _ => by
    unfold balProd
    have hdiv : (k + 2 + 1) / (k + 1 + 1) = 1 := by
      have h1 : (k + 2 + 1) / (k + 1 + 1) ≥ 1 := Nat.div_pos (by omega) (by omega)
      have h2 : (k + 2 + 1) / (k + 1 + 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
      omega
    rw [hdiv]
    have hsub : k + 2 + 1 - 1 = (k + 1) + 1 := by omega
    rw [hsub, Nat.one_mul]
    exact balProd_succ_self (k + 1) (by omega)

private theorem balProd_pred {k : Nat} (hk : 2 ≤ k) : balProd k (k - 1) = 2 := by
  cases k with
  | zero => omega
  | succ m =>
    have hm : 1 ≤ m := by omega
    simpa using balProd_succ_self m hm

private theorem innerJCap_mono_local {cap p r1 r2 j1 j2 : Nat}
    (hr : r1 ≤ r2) (hj : j1 ≤ j2) :
    innerJCap cap p r1 j1 ≤ innerJCap cap p r2 j2 := by
  unfold innerJCap
  have hm : min r1 j1 + 1 ≤ min r2 j2 + 1 := by omega
  have h1 : sumUpTo (min r1 j1 + 1) (fun jOut =>
      if 1 ≤ p - jOut ∧ p - jOut ≤ cap then fastBinom r1 jOut * fastBalProd cap (p - jOut) else 0) ≤
      sumUpTo (min r1 j1 + 1) (fun jOut =>
      if 1 ≤ p - jOut ∧ p - jOut ≤ cap then fastBinom r2 jOut * fastBalProd cap (p - jOut) else 0) := by
    apply sumUpTo_le_sumUpTo
    intro j _
    split
    · apply Nat.mul_le_mul_right
      rw [← binom_eq_fastBinom, ← binom_eq_fastBinom]
      have hstep : ∀ m, binom m j ≤ binom (m + 1) j := fun m => by
        cases j with
        | zero => simp [binom]
        | succ j' => simp [binom]
      clear hm
      induction hr with
      | refl => exact Nat.le_refl _
      | step _ ih => exact Nat.le_trans ih (hstep _)
    · exact Nat.le_refl 0
  have h2 : ∀ a b (f : Nat → Nat), a ≤ b → sumUpTo a f ≤ sumUpTo b f := by
    intro a b f hab
    induction hab with
    | refl => exact Nat.le_refl _
    | step _ ih => simp [sumUpTo]; omega
  exact Nat.le_trans h1 (h2 _ _ _ hm)

/-- Build Mode A candidates for a list of `VTCutSpec`s using `exitHitFibers`. -/
noncomputable def buildBucketVT4t {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (cap jMax : Nat)
    (P posCands : List (Fin n)) (specs : List (VTCutSpec a)) :
    List (CandVT4t a n) :=
  specs.flatMap fun sp =>
    (List.range (min posCands.length jMax + 1)).flatMap fun jOut =>
      if 1 ≤ P.length - jOut ∧ P.length - jOut ≤ cap then
        (sublistsLen jOut posCands).flatMap fun outSub =>
          let uList := P.filter (fun v => decide (v ∉ outSub))
          let U : VertexSet n := fun v => v ∈ uList
          (choices (exitHitFibers (evalVTCut D sp) U)).map fun oList =>
            CandVT4t.modeA sp uList oList
      else []

private theorem buildBucketVT4t_length_le {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (cap jMax : Nat)
    (P posCands : List (Fin n)) (specs : List (VTCutSpec a))
    (hP_nd : P.Nodup)
    (hpos_sub : posCands ⊆ P) (hpos_nd : posCands.Nodup)
    (hwall : ∀ sp ∈ specs, setCard (evalVTCut D sp).wall ≤ cap) :
    (buildBucketVT4t D cap jMax P posCands specs).length ≤
      specs.length * innerJCap cap P.length posCands.length jMax := by
  classical
  unfold buildBucketVT4t
  refine flatMap_length_le specs _ (innerJCap cap P.length posCands.length jMax) ?_
  intro sp hsp
  rw [flatMap_length_eq_sum, list_range_map_sum]
  dsimp [innerJCap]
  apply sumUpTo_le_sumUpTo
  intro jOut _
  by_cases hcap : 1 ≤ P.length - jOut ∧ P.length - jOut ≤ cap
  · simp only [hcap, and_self, ↓reduceIte]
    have hsub_len : (sublistsLen jOut posCands).length = fastBinom posCands.length jOut := by
      rw [sublistsLen_length, binom_eq_fastBinom]
    rw [← hsub_len, ← balProd_eq_fastBalProd]
    apply flatMap_length_le (sublistsLen jOut posCands) _ (balProd cap (P.length - jOut))
    intro outSub houtSub
    simp only [List.length_map]
    have hout_len : outSub.length = jOut := mem_sublistsLen_length houtSub
    have hout_nd : outSub.Nodup := mem_sublistsLen_nodup hpos_nd houtSub
    have hout_subP : outSub ⊆ P := fun z hz => hpos_sub (mem_sublistsLen_sub houtSub hz)
    let uList := P.filter (fun v => decide (v ∉ outSub))
    let U : VertexSet n := fun v => v ∈ uList
    have hu_len_eq : (elems U).length = uList.length := by
      have h1 : (elems U).length ≤ uList.length :=
        cover (nodup_elems U) fun v hv => (mem_elems U v).mp hv
      have h2 : uList.length ≤ (elems U).length :=
        cover (hP_nd.filter _) fun v hv => (mem_elems U v).mpr hv
      omega
    have hu_len : (elems U).length = P.length - jOut := by
      rw [hu_len_eq, filter_compl_length hP_nd hout_nd hout_subP, hout_len]
    rw [choices_length, ← hu_len]
    have hlen_cs : ((exitHitFibers (evalVTCut D sp) U).map List.length).length = (elems U).length := by
      simp [exitHitFibers]
    rw [← hlen_cs]
    exact prod_le_balProd _ cap (Nat.le_trans (exitHitFibers_sum_le (evalVTCut D sp) U) (hwall sp hsp))
  · simp only [hcap, ↓reduceIte, List.length_nil, Nat.zero_le]

open Classical in
/-- Full candidate list for the `k = 4t` proper binary virtual-tree compression scheme. -/
noncomputable def buildCandsVT4t {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (m : Sample n) : List (CandVT4t a n) :=
  let P := elems m.pos
  let N := elems m.neg
  let Fm := sampleHomes D m
  let bagSpecs (v : Fin a) : List (VTCutSpec a) :=
    let topSpec := if vPar D.forest Fm v = none then VTCutSpec.aboveRoot v else VTCutSpec.copyAbove v
    let inactCh := (childrenList D.forest v).filter (fun q => decide (¬ ActiveSub D.forest Fm q))
    [VTCutSpec.bag v, topSpec] ++ inactCh.map (fun q => VTCutSpec.child v q)
  let brSpecs (v : Fin a) : List (VTCutSpec a) :=
    let topSpec := if vPar D.forest Fm v = none then VTCutSpec.aboveRoot v else VTCutSpec.copyAbove v
    [VTCutSpec.bag v, topSpec]
  let cBag :=
    if N.length ≤ t + 1 then
      (elems Fm).flatMap fun v =>
        buildBucketVT4t D (t + 1) (1 - (N.length - t)) P (M_at D m v) (bagSpecs v)
    else []
  let cBr :=
    if N.length ≤ t + 2 then
      (elems (VBrOnly D.forest Fm)).flatMap fun v =>
        buildBucketVT4t D (t + 1) (2 - (N.length - t)) P (M_br D m v) (brSpecs v)
    else []
  let cRoot :=
    if N.length ≤ t + 2 then
      ((elems Fm).filter (fun v => decide (vPar D.forest Fm v = none))).flatMap (fun v =>
        buildBucketVT4t D (t + 1) (1 - (N.length - t)) P (M_at D m v) [VTCutSpec.copyAbove v]) ++
      ((elems (VBrOnly D.forest Fm)).filter (fun v => decide (vPar D.forest Fm v = none))).flatMap (fun v =>
        buildBucketVT4t D (t + 1) (2 - (N.length - t)) P (M_br D m v) [VTCutSpec.copyAbove v])
    else []
  let E := vEdges D.forest Fm
  let cCB :=
    if N.length ≤ t + 3 then
      E.flatMap fun e =>
        buildBucketVT4t D (t + 1) (3 - (N.length - t)) P (M_edge D m e.1 e.2)
          [VTCutSpec.copyBelow e.1 e.2]
    else []
  let cBrg :=
    if N.length ≤ 2 * t + 2 then
      E.flatMap fun e =>
        buildBucketVT4t D (2 * t) (3 - (N.length - (2 * t - 1))) P (M_edge D m e.1 e.2)
          [VTCutSpec.bridge e.1 e.2]
    else []
  let cTight :=
    if P.length + N.length = 4 * t then
      let t2d :=
        if 2 * t ≤ P.length ∧ P.length ≤ 2 * t + 2 then
          let jOut := P.length - 2 * t
          E.flatMap fun e =>
            (sublistsLen jOut (M_edge D m e.1 e.2)).flatMap fun outSub =>
              let uList := P.filter (fun v => decide (v ∉ outSub))
              let U : VertexSet n := fun v => v ∈ uList
              (choices (exitHitFibers (evalVTCut D (.bridge e.1 e.2)) U)).flatMap fun oList =>
                oList.map fun zStar => CandVT4t.tight e.1 e.2 uList oList zStar
        else []
      let t2c :=
        if 2 * t - 1 ≤ P.length ∧ P.length ≤ 2 * t + 2 then
          let jOut := P.length - (2 * t - 1)
          E.flatMap fun e =>
            (sublistsLen jOut (M_edge D m e.1 e.2)).flatMap fun outSub =>
              let uList := P.filter (fun v => decide (v ∉ outSub))
              let U : VertexSet n := fun v => v ∈ uList
              (choices (exitHitFibers (evalVTCut D (.bridge e.1 e.2)) U)).flatMap fun oList =>
                oList.map fun zStar => CandVT4t.tight e.1 e.2 uList oList zStar
        else []
      t2d ++ t2c
    else []
  cBag ++ cBr ++ cRoot ++ cCB ++ cBrg ++ cTight

theorem buildCandsVT4t_length_le {n t a : Nat} {G : Graph n}
    (ht : 2 ≤ t) (D : TreeDecomposition n t a G) (hbin : IsBinary D.forest)
    (m : Sample n) (hpos : 1 ≤ (elems m.pos).length) :
    (buildCandsVT4t D m).length ≤ vt4tStateBound t (elems m.pos).length (elems m.neg).length := by
  classical
  have ht1 : 1 ≤ t := by omega
  let P := elems m.pos
  let N := elems m.neg
  let Fm := sampleHomes D m
  have hP_nd : P.Nodup := nodup_elems m.pos
  have hFm_ne : ∃ u, Fm u := by
    cases hP : P with
    | nil => change 1 ≤ P.length at hpos; rw [hP] at hpos; simp at hpos
    | cons x _ =>
      have hxm : m.pos x := by
        have : x ∈ P := hP ▸ List.mem_cons_self ..
        exact (mem_elems m.pos x).mp this
      exact ⟨home D x, x, Or.inl hxm, rfl⟩
  have hFm_len : (elems Fm).length ≤ P.length + N.length := card_sampleHomes_le D m
  have hBr_len : (elems (VBrOnly D.forest Fm)).length ≤ P.length + N.length - 1 := by
    have h1 := card_vBrOnly_add_one_le D.forest D.root D.root_unique hFm_ne
    have h2 : setCard Fm ≤ P.length + N.length := hFm_len
    change setCard (VBrOnly D.forest Fm) ≤ P.length + N.length - 1
    omega
  have hE_len : (vEdges D.forest Fm).length ≤ 2 * (P.length + N.length) - 2 := by
    have h1 := vEdges_length_le D.forest D.root D.root_unique hFm_ne
    have h2 : setCard Fm ≤ P.length + N.length := hFm_len
    omega
  unfold buildCandsVT4t vt4tStateBound
  simp only [List.length_append]
  -- Term 1: cBag
  have hT1 : (if N.length ≤ t + 1 then
      (elems Fm).flatMap (fun v =>
        buildBucketVT4t D (t + 1) (1 - (N.length - t)) P (M_at D m v)
          ([VTCutSpec.bag v, if vPar D.forest Fm v = none then VTCutSpec.aboveRoot v else VTCutSpec.copyAbove v] ++
           ((childrenList D.forest v).filter (fun q => decide (¬ ActiveSub D.forest Fm q))).map (fun q => VTCutSpec.child v q)))
      else []).length ≤
      if N.length ≤ t + 1 then
        4 * linBound (P.length + N.length) 1 P.length (fun r => innerJCap (t + 1) P.length r (1 - (N.length - t)))
      else 0 := by
    split
    · rw [flatMap_length_eq_sum]
      have hterm : ∀ v ∈ elems Fm,
          (buildBucketVT4t D (t + 1) (1 - (N.length - t)) P (M_at D m v)
            ([VTCutSpec.bag v, if vPar D.forest Fm v = none then VTCutSpec.aboveRoot v else VTCutSpec.copyAbove v] ++
             ((childrenList D.forest v).filter (fun q => decide (¬ ActiveSub D.forest Fm q))).map (fun q => VTCutSpec.child v q))).length ≤
          4 * innerJCap (t + 1) P.length (M_at D m v).length (1 - (N.length - t)) := by
        intro v _
        have hlen4 : ([VTCutSpec.bag v, if vPar D.forest Fm v = none then VTCutSpec.aboveRoot v else VTCutSpec.copyAbove v] ++
            ((childrenList D.forest v).filter (fun q => decide (¬ ActiveSub D.forest Fm q))).map (fun q => VTCutSpec.child v q)).length ≤ 4 := by
          simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
          have h1 := List.length_filter_le (fun q => decide (¬ ActiveSub D.forest Fm q)) (childrenList D.forest v)
          have h2 := hbin v
          omega
        have hwall : ∀ sp ∈ ([VTCutSpec.bag v, if vPar D.forest Fm v = none then VTCutSpec.aboveRoot v else VTCutSpec.copyAbove v] ++
            ((childrenList D.forest v).filter (fun q => decide (¬ ActiveSub D.forest Fm q))).map (fun q => VTCutSpec.child v q)),
            setCard (evalVTCut D sp).wall ≤ t + 1 := by
          intro sp hsp
          apply evalVTCut_wall_le_t_plus_1
          intro pHi pLo heq
          rw [heq] at hsp
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hsp
          rcases hsp with (h1 | h2) | ⟨q, _, h3⟩
          · cases h1
          · split at h2 <;> cases h2
          · cases h3
        have hb := buildBucketVT4t_length_le D (t + 1) (1 - (N.length - t)) P (M_at D m v) _
          hP_nd (fun x hx => (List.mem_filter.mp hx).1) ((nodup_elems m.pos).filter _) hwall
        exact Nat.le_trans hb (Nat.mul_le_mul_right _ hlen4)
      have hsum1 : ((elems Fm).map fun v =>
          (buildBucketVT4t D (t + 1) (1 - (N.length - t)) P (M_at D m v)
            ([VTCutSpec.bag v, if vPar D.forest Fm v = none then VTCutSpec.aboveRoot v else VTCutSpec.copyAbove v] ++
             ((childrenList D.forest v).filter (fun q => decide (¬ ActiveSub D.forest Fm q))).map (fun q => VTCutSpec.child v q))).length).sum ≤
          4 * ((elems Fm).map fun v => innerJCap (t + 1) P.length (M_at D m v).length (1 - (N.length - t))).sum := by
        generalize elems Fm = l at hterm ⊢
        induction l with
        | nil => simp
        | cons v tl ih =>
          simp only [List.map_cons, List.sum_cons]
          have hv := hterm v (List.mem_cons_self ..)
          have htl := ih (fun w hw => hterm w (List.mem_cons_of_mem v hw))
          rw [Nat.mul_add]; omega
      exact Nat.le_trans hsum1 (Nat.mul_le_mul_left 4
        (sum_le_linBound (elems Fm) (fun v => (M_at D m v).length)
          (fun r => innerJCap (t + 1) P.length r (1 - (N.length - t)))
          (P.length + N.length) 1 P.length
          hFm_len (fun v _ => M_at_length_le_one D m v) (M_at_sum_le D m)))
    · simp
  -- Term 2: cBr
  have hT2 : (if N.length ≤ t + 2 then
      (elems (VBrOnly D.forest Fm)).flatMap (fun v =>
        buildBucketVT4t D (t + 1) (2 - (N.length - t)) P (M_br D m v)
          [VTCutSpec.bag v, if vPar D.forest Fm v = none then VTCutSpec.aboveRoot v else VTCutSpec.copyAbove v])
      else []).length ≤
      if N.length ≤ t + 2 then
        2 * linBound (P.length + N.length - 1) 2 P.length (fun r => innerJCap (t + 1) P.length r (2 - (N.length - t)))
      else 0 := by
    split
    · rw [flatMap_length_eq_sum]
      have hterm : ∀ v ∈ elems (VBrOnly D.forest Fm),
          (buildBucketVT4t D (t + 1) (2 - (N.length - t)) P (M_br D m v)
            [VTCutSpec.bag v, if vPar D.forest Fm v = none then VTCutSpec.aboveRoot v else VTCutSpec.copyAbove v]).length ≤
          2 * innerJCap (t + 1) P.length (M_br D m v).length (2 - (N.length - t)) := by
        intro v _
        have hwall : ∀ sp ∈ [VTCutSpec.bag v, if vPar D.forest Fm v = none then VTCutSpec.aboveRoot v else VTCutSpec.copyAbove v],
            setCard (evalVTCut D sp).wall ≤ t + 1 := by
          intro sp hsp
          apply evalVTCut_wall_le_t_plus_1
          intro pHi pLo heq
          rw [heq] at hsp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsp
          rcases hsp with h1 | h2
          · cases h1
          · split at h2 <;> cases h2
        simpa using buildBucketVT4t_length_le D (t + 1) (2 - (N.length - t)) P (M_br D m v) _
          hP_nd (fun x hx => (List.mem_filter.mp hx).1) ((nodup_elems m.pos).filter _) hwall
      have hsum2 : ((elems (VBrOnly D.forest Fm)).map fun v =>
          (buildBucketVT4t D (t + 1) (2 - (N.length - t)) P (M_br D m v)
            [VTCutSpec.bag v, if vPar D.forest Fm v = none then VTCutSpec.aboveRoot v else VTCutSpec.copyAbove v]).length).sum ≤
          2 * ((elems (VBrOnly D.forest Fm)).map fun v => innerJCap (t + 1) P.length (M_br D m v).length (2 - (N.length - t))).sum := by
        generalize elems (VBrOnly D.forest Fm) = l at hterm ⊢
        induction l with
        | nil => simp
        | cons v tl ih =>
          simp only [List.map_cons, List.sum_cons]
          have hv := hterm v (List.mem_cons_self ..)
          have htl := ih (fun w hw => hterm w (List.mem_cons_of_mem v hw))
          rw [Nat.mul_add]; omega
      exact Nat.le_trans hsum2 (Nat.mul_le_mul_left 2
        (sum_le_linBound (elems (VBrOnly D.forest Fm)) (fun v => (M_br D m v).length)
          (fun r => innerJCap (t + 1) P.length r (2 - (N.length - t)))
          (P.length + N.length - 1) 2 P.length
          hBr_len (fun v _ => M_br_length_le_two D hbin m v) (M_br_sum_le D m)))
    · simp
  -- Term 3: cRoot
  have hT3 : (if N.length ≤ t + 2 then
      ((elems Fm).filter (fun v => decide (vPar D.forest Fm v = none))).flatMap (fun v =>
        buildBucketVT4t D (t + 1) (1 - (N.length - t)) P (M_at D m v) [VTCutSpec.copyAbove v]) ++
      ((elems (VBrOnly D.forest Fm)).filter (fun v => decide (vPar D.forest Fm v = none))).flatMap (fun v =>
        buildBucketVT4t D (t + 1) (2 - (N.length - t)) P (M_br D m v) [VTCutSpec.copyAbove v])
      else []).length ≤
      if N.length ≤ t + 2 then
        innerJCap (t + 1) P.length (min 2 P.length) (2 - (N.length - t))
      else 0 := by
    split
    · rw [List.length_append]
      let l1 := (elems Fm).filter (fun v => decide (vPar D.forest Fm v = none))
      let l2 := (elems (VBrOnly D.forest Fm)).filter (fun v => decide (vPar D.forest Fm v = none))
      have htot_le1 : l1.length + l2.length ≤ 1 := by
        have hnd1 : l1.Nodup := (nodup_elems Fm).filter _
        have hnd2 : l2.Nodup := (nodup_elems (VBrOnly D.forest Fm)).filter _
        have hdisj : ∀ x ∈ l1, x ∉ l2 := fun x hx1 hx2 => by
          have hF : Fm x := (mem_elems Fm x).mp (List.mem_filter.mp hx1).1
          have hB : VBrOnly D.forest Fm x := (mem_elems (VBrOnly D.forest Fm) x).mp (List.mem_filter.mp hx2).1
          exact hB.2 hF
        have hnd_app : (l1 ++ l2).Nodup := List.nodup_append.mpr ⟨hnd1, hnd2, fun x hx y hy heq => hdisj x hx (heq ▸ hy)⟩
        have huniq : ∀ x ∈ l1 ++ l2, ∀ y ∈ l1 ++ l2, x = y := by
          intro x hx y hy
          have hmemV : ∀ z ∈ l1 ++ l2, VTree D.forest Fm z ∧ vPar D.forest Fm z = none := by
            intro z hz
            rcases List.mem_append.mp hz with h1 | h2
            · exact ⟨Or.inl ((mem_elems Fm z).mp (List.mem_filter.mp h1).1), of_decide_eq_true (List.mem_filter.mp h1).2⟩
            · exact ⟨Or.inr ((mem_elems (VBrOnly D.forest Fm) z).mp (List.mem_filter.mp h2).1).1,
                     of_decide_eq_true (List.mem_filter.mp h2).2⟩
          obtain ⟨rM, _, _, _, hrM_uniq⟩ := exists_unique_vRoot D.forest D.root D.root_unique hFm_ne
          exact (hrM_uniq x (hmemV x hx).1 (hmemV x hx).2).trans
            (hrM_uniq y (hmemV y hy).1 (hmemV y hy).2).symm
        rw [← List.length_append]
        cases h : l1 ++ l2 with
        | nil => simp
        | cons a tl =>
          cases tl with
          | nil => simp
          | cons b rest =>
            have hab : a = b := huniq a (h ▸ List.mem_cons_self ..) b (h ▸ List.mem_cons_of_mem a (List.mem_cons_self ..))
            rw [h, List.nodup_cons] at hnd_app
            exact False.elim (hnd_app.1 (hab ▸ List.mem_cons_self ..))
      have h1_bound : ∀ v ∈ l1,
          (buildBucketVT4t D (t + 1) (1 - (N.length - t)) P (M_at D m v) [VTCutSpec.copyAbove v]).length ≤
          innerJCap (t + 1) P.length (min 2 P.length) (2 - (N.length - t)) := by
        intro v _
        have hwall : ∀ sp ∈ [VTCutSpec.copyAbove v], setCard (evalVTCut D sp).wall ≤ t + 1 := by
          intro sp hsp; simp at hsp; subst hsp
          exact evalVTCut_wall_le_t_plus_1 D _ (fun _ _ h => by cases h)
        have hb := buildBucketVT4t_length_le D (t + 1) (1 - (N.length - t)) P (M_at D m v) _
          hP_nd (fun x hx => (List.mem_filter.mp hx).1) ((nodup_elems m.pos).filter _) hwall
        simp only [List.length_singleton, Nat.one_mul] at hb
        have hlen_m : (M_at D m v).length ≤ min 2 P.length := by
          have h1 := M_at_length_le_one D m v
          have h2 : (M_at D m v).length ≤ P.length := List.length_filter_le _ _
          omega
        exact Nat.le_trans hb (innerJCap_mono_local hlen_m (by omega))
      have h2_bound : ∀ v ∈ l2,
          (buildBucketVT4t D (t + 1) (2 - (N.length - t)) P (M_br D m v) [VTCutSpec.copyAbove v]).length ≤
          innerJCap (t + 1) P.length (min 2 P.length) (2 - (N.length - t)) := by
        intro v _
        have hwall : ∀ sp ∈ [VTCutSpec.copyAbove v], setCard (evalVTCut D sp).wall ≤ t + 1 := by
          intro sp hsp; simp at hsp; subst hsp
          exact evalVTCut_wall_le_t_plus_1 D _ (fun _ _ h => by cases h)
        have hb := buildBucketVT4t_length_le D (t + 1) (2 - (N.length - t)) P (M_br D m v) _
          hP_nd (fun x hx => (List.mem_filter.mp hx).1) ((nodup_elems m.pos).filter _) hwall
        simp only [List.length_singleton, Nat.one_mul] at hb
        have hlen_m : (M_br D m v).length ≤ min 2 P.length := by
          have h1 := M_br_length_le_two D hbin m v
          have h2 : (M_br D m v).length ≤ P.length := List.length_filter_le _ _
          omega
        exact Nat.le_trans hb (innerJCap_mono_local hlen_m (Nat.le_refl _))
      have hb1 := flatMap_length_le l1 _ (innerJCap (t + 1) P.length (min 2 P.length) (2 - (N.length - t))) h1_bound
      have hb2 := flatMap_length_le l2 _ (innerJCap (t + 1) P.length (min 2 P.length) (2 - (N.length - t))) h2_bound
      have hadd : l1.length * innerJCap (t + 1) P.length (min 2 P.length) (2 - (N.length - t)) +
                  l2.length * innerJCap (t + 1) P.length (min 2 P.length) (2 - (N.length - t)) =
                  (l1.length + l2.length) * innerJCap (t + 1) P.length (min 2 P.length) (2 - (N.length - t)) := by
        rw [Nat.add_mul]
      have hmul : (l1.length + l2.length) * innerJCap (t + 1) P.length (min 2 P.length) (2 - (N.length - t)) ≤
                  1 * innerJCap (t + 1) P.length (min 2 P.length) (2 - (N.length - t)) :=
        Nat.mul_le_mul_right _ htot_le1
      have hcomb := Nat.add_le_add hb1 hb2
      rw [hadd] at hcomb
      exact Nat.le_trans hcomb (by simpa using hmul)
    · simp
  -- Term 4: cCB
  have hT4 : (if N.length ≤ t + 3 then
      (vEdges D.forest Fm).flatMap (fun e =>
        buildBucketVT4t D (t + 1) (3 - (N.length - t)) P (M_edge D m e.1 e.2) [VTCutSpec.copyBelow e.1 e.2])
      else []).length ≤
      if N.length ≤ t + 3 then
        linBound (2 * (P.length + N.length) - 2) 3 (3 * P.length) (fun r => innerJCap (t + 1) P.length r (3 - (N.length - t)))
      else 0 := by
    split
    · rw [flatMap_length_eq_sum]
      have hterm : ∀ e ∈ vEdges D.forest Fm,
          (buildBucketVT4t D (t + 1) (3 - (N.length - t)) P (M_edge D m e.1 e.2) [VTCutSpec.copyBelow e.1 e.2]).length ≤
          innerJCap (t + 1) P.length (M_edge D m e.1 e.2).length (3 - (N.length - t)) := by
        intro e _
        have hwall : ∀ sp ∈ [VTCutSpec.copyBelow e.1 e.2], setCard (evalVTCut D sp).wall ≤ t + 1 := by
          intro sp hsp; simp at hsp; subst hsp
          exact evalVTCut_wall_le_t_plus_1 D _ (fun _ _ h => by cases h)
        simpa using buildBucketVT4t_length_le D (t + 1) (3 - (N.length - t)) P (M_edge D m e.1 e.2) _
          hP_nd (fun x hx => (List.mem_filter.mp hx).1) ((nodup_elems m.pos).filter _) hwall
      have hsum4 : ((vEdges D.forest Fm).map fun e =>
          (buildBucketVT4t D (t + 1) (3 - (N.length - t)) P (M_edge D m e.1 e.2) [VTCutSpec.copyBelow e.1 e.2]).length).sum ≤
          ((vEdges D.forest Fm).map fun e => innerJCap (t + 1) P.length (M_edge D m e.1 e.2).length (3 - (N.length - t))).sum := by
        generalize vEdges D.forest Fm = l at hterm ⊢
        induction l with
        | nil => simp
        | cons e tl ih =>
          simp only [List.map_cons, List.sum_cons]
          have he := hterm e (List.mem_cons_self ..)
          have htl := ih (fun e' he' => hterm e' (List.mem_cons_of_mem e he'))
          omega
      exact Nat.le_trans hsum4
        (sum_le_linBound (vEdges D.forest Fm) (fun e => (M_edge D m e.1 e.2).length)
          (fun r => innerJCap (t + 1) P.length r (3 - (N.length - t)))
          (2 * (P.length + N.length) - 2) 3 (3 * P.length)
          hE_len (fun e he => M_edge_length_le_three D hbin m (vPar_some (mem_vEdges.mp he).2).1)
          (M_edge_sum_le D hbin m))
    · simp
  -- Term 5: cBrg
  have hT5 : (if N.length ≤ 2 * t + 2 then
      (vEdges D.forest Fm).flatMap (fun e =>
        buildBucketVT4t D (2 * t) (3 - (N.length - (2 * t - 1))) P (M_edge D m e.1 e.2) [VTCutSpec.bridge e.1 e.2])
      else []).length ≤
      if N.length ≤ 2 * t + 2 then
        linBound (2 * (P.length + N.length) - 2) 3 (3 * P.length) (fun r => innerJCap (2 * t) P.length r (3 - (N.length - (2 * t - 1))))
      else 0 := by
    split
    · rw [flatMap_length_eq_sum]
      have hterm : ∀ e ∈ vEdges D.forest Fm,
          (buildBucketVT4t D (2 * t) (3 - (N.length - (2 * t - 1))) P (M_edge D m e.1 e.2) [VTCutSpec.bridge e.1 e.2]).length ≤
          innerJCap (2 * t) P.length (M_edge D m e.1 e.2).length (3 - (N.length - (2 * t - 1))) := by
        intro e _
        have hwall : ∀ sp ∈ [VTCutSpec.bridge e.1 e.2], setCard (evalVTCut D sp).wall ≤ 2 * t := by
          intro sp hsp; simp at hsp; subst hsp
          exact evalVTCut_bridge_wall_le_2t ht1 D e.1 e.2
        simpa using buildBucketVT4t_length_le D (2 * t) (3 - (N.length - (2 * t - 1))) P (M_edge D m e.1 e.2) _
          hP_nd (fun x hx => (List.mem_filter.mp hx).1) ((nodup_elems m.pos).filter _) hwall
      have hsum5 : ((vEdges D.forest Fm).map fun e =>
          (buildBucketVT4t D (2 * t) (3 - (N.length - (2 * t - 1))) P (M_edge D m e.1 e.2) [VTCutSpec.bridge e.1 e.2]).length).sum ≤
          ((vEdges D.forest Fm).map fun e => innerJCap (2 * t) P.length (M_edge D m e.1 e.2).length (3 - (N.length - (2 * t - 1)))).sum := by
        generalize vEdges D.forest Fm = l at hterm ⊢
        induction l with
        | nil => simp
        | cons e tl ih =>
          simp only [List.map_cons, List.sum_cons]
          have he := hterm e (List.mem_cons_self ..)
          have htl := ih (fun e' he' => hterm e' (List.mem_cons_of_mem e he'))
          omega
      exact Nat.le_trans hsum5
        (sum_le_linBound (vEdges D.forest Fm) (fun e => (M_edge D m e.1 e.2).length)
          (fun r => innerJCap (2 * t) P.length r (3 - (N.length - (2 * t - 1))))
          (2 * (P.length + N.length) - 2) 3 (3 * P.length)
          hE_len (fun e he => M_edge_length_le_three D hbin m (vPar_some (mem_vEdges.mp he).2).1)
          (M_edge_sum_le D hbin m))
    · simp
  -- Helper for cTight sub-buckets (t2d and t2c)
  have hTight_sub : ∀ (uTarget mult : Nat),
      uTarget ≤ P.length → P.length - uTarget ≤ 3 →
      balProd (2 * t) uTarget * uTarget ≤ mult →
      ((vEdges D.forest Fm).flatMap fun e =>
        (sublistsLen (P.length - uTarget) (M_edge D m e.1 e.2)).flatMap fun outSub =>
          let uList := P.filter (fun v => decide (v ∉ outSub))
          let U : VertexSet n := fun v => v ∈ uList
          (choices (exitHitFibers (evalVTCut D (.bridge e.1 e.2)) U)).flatMap fun oList =>
            oList.map fun zStar => CandVT4t.tight e.1 e.2 uList oList zStar).length ≤
      mult * linBound (2 * (P.length + N.length) - 2) 3 (3 * P.length) (fun r => fastBinom r (P.length - uTarget)) := by
    intro uTarget mult hu_le hj_le3 hmult
    rw [flatMap_length_eq_sum]
    have hterm : ∀ e ∈ vEdges D.forest Fm,
        ((sublistsLen (P.length - uTarget) (M_edge D m e.1 e.2)).flatMap fun outSub =>
          let uList := P.filter (fun v => decide (v ∉ outSub))
          let U : VertexSet n := fun v => v ∈ uList
          (choices (exitHitFibers (evalVTCut D (.bridge e.1 e.2)) U)).flatMap fun oList =>
            oList.map fun zStar => CandVT4t.tight e.1 e.2 uList oList zStar).length ≤
        mult * fastBinom (M_edge D m e.1 e.2).length (P.length - uTarget) := by
      intro e _
      have hsub_len : (sublistsLen (P.length - uTarget) (M_edge D m e.1 e.2)).length =
          fastBinom (M_edge D m e.1 e.2).length (P.length - uTarget) := by
        rw [sublistsLen_length, binom_eq_fastBinom]
      rw [Nat.mul_comm, ← hsub_len]
      apply flatMap_length_le (sublistsLen (P.length - uTarget) (M_edge D m e.1 e.2)) _ mult
      intro outSub houtSub
      have hout_len : outSub.length = P.length - uTarget := mem_sublistsLen_length houtSub
      have hpos_nd : (M_edge D m e.1 e.2).Nodup := (nodup_elems m.pos).filter _
      have hpos_sub : M_edge D m e.1 e.2 ⊆ P := fun x hx => (List.mem_filter.mp hx).1
      have hout_nd : outSub.Nodup := mem_sublistsLen_nodup hpos_nd houtSub
      have hout_subP : outSub ⊆ P := fun z hz => hpos_sub (mem_sublistsLen_sub houtSub hz)
      let uList := P.filter (fun v => decide (v ∉ outSub))
      let U : VertexSet n := fun v => v ∈ uList
      have hu_len_eq : (elems U).length = uList.length := by
        have h1 : (elems U).length ≤ uList.length :=
          cover (nodup_elems U) fun v hv => (mem_elems U v).mp hv
        have h2 : uList.length ≤ (elems U).length :=
          cover (hP_nd.filter _) fun v hv => (mem_elems U v).mpr hv
        omega
      have hu_len : (elems U).length = uTarget := by
        rw [hu_len_eq, filter_compl_length hP_nd hout_nd hout_subP, hout_len]; omega
      have hinner : ((choices (exitHitFibers (evalVTCut D (.bridge e.1 e.2)) U)).flatMap fun oList =>
          oList.map fun zStar => CandVT4t.tight e.1 e.2 uList oList zStar).length ≤
          (choices (exitHitFibers (evalVTCut D (.bridge e.1 e.2)) U)).length * uTarget := by
        apply flatMap_length_le _ _ uTarget
        intro oList hoList
        rw [List.length_map, mem_choices_length hoList]
        simp [exitHitFibers, hu_len]
      have hch_le : (choices (exitHitFibers (evalVTCut D (.bridge e.1 e.2)) U)).length ≤ balProd (2 * t) uTarget := by
        rw [choices_length, ← hu_len]
        have hlen_cs : ((exitHitFibers (evalVTCut D (.bridge e.1 e.2)) U).map List.length).length = (elems U).length := by
          simp [exitHitFibers]
        rw [← hlen_cs]
        exact prod_le_balProd _ (2 * t)
          (Nat.le_trans (exitHitFibers_sum_le _ U) (evalVTCut_bridge_wall_le_2t ht1 D e.1 e.2))
      exact Nat.le_trans hinner (Nat.le_trans (Nat.mul_le_mul_right uTarget hch_le) hmult)
    have hsumT : ((vEdges D.forest Fm).map fun e =>
        ((sublistsLen (P.length - uTarget) (M_edge D m e.1 e.2)).flatMap fun outSub =>
          let uList := P.filter (fun v => decide (v ∉ outSub))
          let U : VertexSet n := fun v => v ∈ uList
          (choices (exitHitFibers (evalVTCut D (.bridge e.1 e.2)) U)).flatMap fun oList =>
            oList.map fun zStar => CandVT4t.tight e.1 e.2 uList oList zStar).length).sum ≤
        mult * ((vEdges D.forest Fm).map fun e => fastBinom (M_edge D m e.1 e.2).length (P.length - uTarget)).sum := by
      generalize vEdges D.forest Fm = l at hterm ⊢
      induction l with
      | nil => simp
      | cons e tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have he := hterm e (List.mem_cons_self ..)
        have htl := ih (fun e' he' => hterm e' (List.mem_cons_of_mem e he'))
        rw [Nat.mul_add]
        exact Nat.add_le_add he htl
    exact Nat.le_trans hsumT (Nat.mul_le_mul_left mult
      (sum_le_linBound (vEdges D.forest Fm) (fun e => (M_edge D m e.1 e.2).length)
        (fun r => fastBinom r (P.length - uTarget))
        (2 * (P.length + N.length) - 2) 3 (3 * P.length)
        hE_len (fun e he => M_edge_length_le_three D hbin m (vPar_some (mem_vEdges.mp he).2).1)
        (M_edge_sum_le D hbin m)))
  -- Term 6: cTight
  have hT6 : (if P.length + N.length = 4 * t then
      (if 2 * t ≤ P.length ∧ P.length ≤ 2 * t + 2 then
        (vEdges D.forest Fm).flatMap fun e =>
          (sublistsLen (P.length - 2 * t) (M_edge D m e.1 e.2)).flatMap fun outSub =>
            let uList := P.filter (fun v => decide (v ∉ outSub))
            let U : VertexSet n := fun v => v ∈ uList
            (choices (exitHitFibers (evalVTCut D (.bridge e.1 e.2)) U)).flatMap fun oList =>
              oList.map fun zStar => CandVT4t.tight e.1 e.2 uList oList zStar
      else []) ++
      (if 2 * t - 1 ≤ P.length ∧ P.length ≤ 2 * t + 2 then
        (vEdges D.forest Fm).flatMap fun e =>
          (sublistsLen (P.length - (2 * t - 1)) (M_edge D m e.1 e.2)).flatMap fun outSub =>
            let uList := P.filter (fun v => decide (v ∉ outSub))
            let U : VertexSet n := fun v => v ∈ uList
            (choices (exitHitFibers (evalVTCut D (.bridge e.1 e.2)) U)).flatMap fun oList =>
              oList.map fun zStar => CandVT4t.tight e.1 e.2 uList oList zStar
      else [])
      else []).length ≤
      if P.length + N.length = 4 * t then
        (if 2 * t ≤ P.length ∧ P.length ≤ 2 * t + 2 then
          (2 * t) * linBound (2 * (P.length + N.length) - 2) 3 (3 * P.length) (fun r => fastBinom r (P.length - 2 * t))
        else 0) +
        (if 2 * t - 1 ≤ P.length ∧ P.length ≤ 2 * t + 2 then
          (2 * (2 * t - 1)) * linBound (2 * (P.length + N.length) - 2) 3 (3 * P.length) (fun r => fastBinom r (P.length - (2 * t - 1)))
        else 0)
      else 0 := by
    split
    · rw [List.length_append]
      have h2d : (if 2 * t ≤ P.length ∧ P.length ≤ 2 * t + 2 then
          (vEdges D.forest Fm).flatMap fun e =>
            (sublistsLen (P.length - 2 * t) (M_edge D m e.1 e.2)).flatMap fun outSub =>
              let uList := P.filter (fun v => decide (v ∉ outSub))
              let U : VertexSet n := fun v => v ∈ uList
              (choices (exitHitFibers (evalVTCut D (.bridge e.1 e.2)) U)).flatMap fun oList =>
                oList.map fun zStar => CandVT4t.tight e.1 e.2 uList oList zStar
        else []).length ≤
        if 2 * t ≤ P.length ∧ P.length ≤ 2 * t + 2 then
          (2 * t) * linBound (2 * (P.length + N.length) - 2) 3 (3 * P.length) (fun r => fastBinom r (P.length - 2 * t))
        else 0 := by
        split
        next h =>
          exact hTight_sub (2 * t) (2 * t) h.1 (by omega)
            (by rw [balProd_same (2 * t), Nat.one_mul]; exact Nat.le_refl _)
        next => simp
      have h2c : (if 2 * t - 1 ≤ P.length ∧ P.length ≤ 2 * t + 2 then
          (vEdges D.forest Fm).flatMap fun e =>
            (sublistsLen (P.length - (2 * t - 1)) (M_edge D m e.1 e.2)).flatMap fun outSub =>
              let uList := P.filter (fun v => decide (v ∉ outSub))
              let U : VertexSet n := fun v => v ∈ uList
              (choices (exitHitFibers (evalVTCut D (.bridge e.1 e.2)) U)).flatMap fun oList =>
                oList.map fun zStar => CandVT4t.tight e.1 e.2 uList oList zStar
        else []).length ≤
        if 2 * t - 1 ≤ P.length ∧ P.length ≤ 2 * t + 2 then
          (2 * (2 * t - 1)) * linBound (2 * (P.length + N.length) - 2) 3 (3 * P.length) (fun r => fastBinom r (P.length - (2 * t - 1)))
        else 0 := by
        split
        next h =>
          exact hTight_sub (2 * t - 1) (2 * (2 * t - 1)) h.1 (by omega)
            (by rw [balProd_pred (by omega)]; exact Nat.le_refl _)
        next => simp
      omega
    · simp
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hT1 hT2) hT3) hT4) hT5) hT6

private theorem chkVT4t_2 : checkStatesVT4t 2 255 = true := by decide
private theorem chkVT4t_3 : checkStatesVT4t 3 511 = true := by decide
private theorem chkVT4t_4 : checkStatesVT4t 4 2047 = true := by decide
private theorem chkVT4t_5 : checkStatesVT4t 5 4095 = true := by decide


/-! ### 2-Color Sample Augmentation and Anchoring for Proper `k = 4t` -/

/-- Add vertices `al` (carrying their true labels from `s`) to a subsample `S₀ ⊆ s`. -/
private def addVerts4t {n : Nat} (s S₀ : Sample n) (hsub : Subsample s S₀)
    (al : List (Fin n)) : Sample n where
  pos := fun x => S₀.pos x ∨ (x ∈ al ∧ s.pos x)
  neg := fun x => S₀.neg x ∨ (x ∈ al ∧ s.neg x)
  disjoint := fun x ⟨hp, hn⟩ =>
    s.disjoint x ⟨hp.elim (hsub.1 x) And.right, hn.elim (hsub.2 x) And.right⟩

private theorem subsample_addVerts4t {n : Nat} (s S₀ : Sample n) (hsub : Subsample s S₀)
    (al : List (Fin n)) : Subsample s (addVerts4t s S₀ hsub al) :=
  ⟨fun x h => h.elim (hsub.1 x) And.right, fun x h => h.elim (hsub.2 x) And.right⟩

private theorem sampleHomes_mono {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {s m : Sample n} (h : Subsample s m) :
    Subset (sampleHomes D m) (sampleHomes D s) :=
  fun _ ⟨x, hx, hxh⟩ => ⟨x, hx.elim (fun hp => Or.inl (h.1 x hp)) (fun hn => Or.inr (h.2 x hn)), hxh⟩

open Classical in
private theorem addVerts4t_counts {n : Nat} (s S₀ : Sample n) (hsub : Subsample s S₀)
    (al : List (Fin n)) (hnd : al.Nodup)
    (hdisj : ∀ x ∈ al, (s.pos x ∨ s.neg x) ∧ ¬ (S₀.pos x ∨ S₀.neg x)) :
    let m := addVerts4t s S₀ hsub al
    let alPos := al.filter (fun x => decide (s.pos x))
    let alNeg := al.filter (fun x => decide (s.neg x))
    (elems m.pos).length = (elems S₀.pos).length + alPos.length ∧
    (elems m.neg).length = (elems S₀.neg).length + alNeg.length ∧
    alPos.length + alNeg.length = al.length ∧
    sampleSize m = (elems m.pos).length + (elems m.neg).length := by
  classical
  intro m alPos alNeg
  have hpos_len : (elems m.pos).length = (elems S₀.pos).length + alPos.length := by
    have hnd_app : (elems S₀.pos ++ alPos).Nodup :=
      List.nodup_append.mpr ⟨nodup_elems S₀.pos, hnd.filter _, fun x hx y hy heq => by
        subst heq
        exact (hdisj x (List.mem_filter.mp hy).1).2 (Or.inl ((mem_elems S₀.pos x).mp hx))⟩
    have h1 : (elems m.pos).length ≤ (elems S₀.pos ++ alPos).length :=
      cover (nodup_elems m.pos) fun y hy => by
        rcases (mem_elems m.pos y).mp hy with hS | ⟨hya, hyp⟩
        · exact List.mem_append.mpr (Or.inl ((mem_elems S₀.pos y).mpr hS))
        · exact List.mem_append.mpr (Or.inr (List.mem_filter.mpr ⟨hya, decide_eq_true hyp⟩))
    have h2 : (elems S₀.pos ++ alPos).length ≤ (elems m.pos).length :=
      cover hnd_app fun y hy => by
        rcases List.mem_append.mp hy with hS | hya
        · exact (mem_elems m.pos y).mpr (Or.inl ((mem_elems S₀.pos y).mp hS))
        · exact (mem_elems m.pos y).mpr (Or.inr ⟨(List.mem_filter.mp hya).1, of_decide_eq_true (List.mem_filter.mp hya).2⟩)
    rw [List.length_append] at h1 h2; omega
  have hneg_len : (elems m.neg).length = (elems S₀.neg).length + alNeg.length := by
    have hnd_app : (elems S₀.neg ++ alNeg).Nodup :=
      List.nodup_append.mpr ⟨nodup_elems S₀.neg, hnd.filter _, fun x hx y hy heq => by
        subst heq
        exact (hdisj x (List.mem_filter.mp hy).1).2 (Or.inr ((mem_elems S₀.neg x).mp hx))⟩
    have h1 : (elems m.neg).length ≤ (elems S₀.neg ++ alNeg).length :=
      cover (nodup_elems m.neg) fun y hy => by
        rcases (mem_elems m.neg y).mp hy with hS | ⟨hya, hyn⟩
        · exact List.mem_append.mpr (Or.inl ((mem_elems S₀.neg y).mpr hS))
        · exact List.mem_append.mpr (Or.inr (List.mem_filter.mpr ⟨hya, decide_eq_true hyn⟩))
    have h2 : (elems S₀.neg ++ alNeg).length ≤ (elems m.neg).length :=
      cover hnd_app fun y hy => by
        rcases List.mem_append.mp hy with hS | hya
        · exact (mem_elems m.neg y).mpr (Or.inl ((mem_elems S₀.neg y).mp hS))
        · exact (mem_elems m.neg y).mpr (Or.inr ⟨(List.mem_filter.mp hya).1, of_decide_eq_true (List.mem_filter.mp hya).2⟩)
    rw [List.length_append] at h1 h2; omega
  have hpart : alPos.length + alNeg.length = al.length := by
    have hnd_app : (alPos ++ alNeg).Nodup :=
      List.nodup_append.mpr ⟨hnd.filter _, hnd.filter _, fun x hx y hy heq => by
        subst heq
        exact s.disjoint x ⟨of_decide_eq_true (List.mem_filter.mp hx).2,
                            of_decide_eq_true (List.mem_filter.mp hy).2⟩⟩
    have h1 : (alPos ++ alNeg).length ≤ al.length :=
      cover hnd_app fun y hy => by
        rcases List.mem_append.mp hy with h1 | h2
        · exact (List.mem_filter.mp h1).1
        · exact (List.mem_filter.mp h2).1
    have h2 : al.length ≤ (alPos ++ alNeg).length :=
      cover hnd fun y hy => by
        rcases (hdisj y hy).1 with hp | hn
        · exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨hy, decide_eq_true hp⟩))
        · exact List.mem_append.mpr (Or.inr (List.mem_filter.mpr ⟨hy, decide_eq_true hn⟩))
    rw [List.length_append] at h1 h2; omega
  have hsz : sampleSize m = (elems m.pos).length + (elems m.neg).length := by
    have hnd_app : (elems m.pos ++ elems m.neg).Nodup :=
      List.nodup_append.mpr ⟨nodup_elems m.pos, nodup_elems m.neg, fun x hx y hy heq => by
        subst heq
        exact m.disjoint x ⟨(mem_elems m.pos x).mp hx, (mem_elems m.neg x).mp hy⟩⟩
    have h1 : sampleSize m ≤ (elems m.pos ++ elems m.neg).length :=
      cover (nodup_elems (supp m)) fun y hy => by
        rcases (mem_elems (supp m) y).mp hy with hp | hn
        · exact List.mem_append.mpr (Or.inl ((mem_elems m.pos y).mpr hp))
        · exact List.mem_append.mpr (Or.inr ((mem_elems m.neg y).mpr hn))
    have h2 : (elems m.pos ++ elems m.neg).length ≤ sampleSize m :=
      cover hnd_app fun y hy => by
        rcases List.mem_append.mp hy with hp | hn
        · exact (mem_elems (supp m) y).mpr (Or.inl ((mem_elems m.pos y).mp hp))
        · exact (mem_elems (supp m) y).mpr (Or.inr ((mem_elems m.neg y).mp hn))
    rw [List.length_append] at h1 h2; omega
  exact ⟨hpos_len, hneg_len, hpart, hsz⟩

/-- Anchor a single node `v ∈ sampleHomes D s` with `≤ 1` extra vertex (2-color). -/
private theorem anchor_node_4t {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {s S₀ : Sample n} (hsub : Subsample s S₀)
    {v : Fin a} (hv : sampleHomes D s v) :
    ∃ al : List (Fin n), al.Nodup ∧ al.length ≤ 1 ∧
      (∀ x ∈ al, (s.pos x ∨ s.neg x) ∧ ¬ (S₀.pos x ∨ S₀.neg x)) ∧
      sampleHomes D (addVerts4t s S₀ hsub al) v ∧
      (∀ x ∈ al, (addVerts4t s S₀ hsub al).pos x → x ∈ M_at D (addVerts4t s S₀ hsub al) v) := by
  classical
  by_cases h0 : sampleHomes D S₀ v
  · refine ⟨[], List.nodup_nil, by simp, (fun _ h => nomatch h), ?_, (fun _ h => nomatch h)⟩
    obtain ⟨x, hx, hxv⟩ := h0
    exact ⟨x, hx.elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h)), hxv⟩
  · obtain ⟨a0, ha0_s, ha0_h⟩ := hv
    have ha0_not0 : ¬ (S₀.pos a0 ∨ S₀.neg a0) := fun h => h0 ⟨a0, h, ha0_h⟩
    refine ⟨[a0], (by simp), by simp, ?_, ?_, ?_⟩
    · intro x hx; simp at hx; subst hx; exact ⟨ha0_s, ha0_not0⟩
    · refine ⟨a0, ?_, ha0_h⟩
      rcases ha0_s with hp | hn
      · exact Or.inl (Or.inr ⟨List.mem_cons_self .., hp⟩)
      · exact Or.inr (Or.inr ⟨List.mem_cons_self .., hn⟩)
    · intro x hx hxp
      simp only [List.mem_singleton] at hx; subst hx
      simp only [M_at, List.mem_filter, mem_elems, decide_eq_true_eq]
      refine ⟨hxp, ha0_h, ?_⟩
      intro y hy hyv
      rcases hy with (hS0 | ⟨hyal, _⟩) | (hS0 | ⟨hyal, _⟩)
      · exact False.elim (h0 ⟨y, Or.inl hS0, hyv⟩)
      · simp at hyal; exact hyal
      · exact False.elim (h0 ⟨y, Or.inr hS0, hyv⟩)
      · simp at hyal; exact hyal

/-- Anchor a branch-only node `v ∈ VBrOnly D.forest (sampleHomes D s)` with `≤ 2` extra vertices. -/
private theorem anchor_branch_4t {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {s S₀ : Sample n} (hsub : Subsample s S₀)
    {v : Fin a} (hv : VBrOnly D.forest (sampleHomes D s) v) :
    ∃ al : List (Fin n), al.Nodup ∧ al.length ≤ 2 ∧
      (∀ x ∈ al, (s.pos x ∨ s.neg x) ∧ ¬ (S₀.pos x ∨ S₀.neg x)) ∧
      VBrOnly D.forest (sampleHomes D (addVerts4t s S₀ hsub al)) v ∧
      (∀ x ∈ al, (addVerts4t s S₀ hsub al).pos x → x ∈ M_br D (addVerts4t s S₀ hsub al) v) := by
  classical
  obtain ⟨⟨c1, c2, hc12, hp1, hp2, ⟨u1, ⟨a1, ha1_s, ha1_h⟩, hu1⟩, ⟨u2, ⟨a2, ha2_s, ha2_h⟩, hu2⟩⟩, hnotF⟩ := hv
  have ha1_in : InSubtree D.forest c1 (home D a1) := ha1_h.symm ▸ hu1
  have ha2_in : InSubtree D.forest c2 (home D a2) := ha2_h.symm ▸ hu2
  let al1 : List (Fin n) := if ActiveSub D.forest (sampleHomes D S₀) c1 then [] else [a1]
  let al2 : List (Fin n) := if ActiveSub D.forest (sampleHomes D S₀) c2 then [] else [a2]
  let al := al1 ++ al2
  have ha12_ne : a1 ≠ a2 := fun heq =>
    children_subtrees_disjoint hp1 hp2 hc12 ha1_in (heq ▸ ha2_in)
  have hal_nd : al.Nodup := by dsimp [al, al1, al2]; split <;> split <;> simp [ha12_ne]
  have hal_len : al.length ≤ 2 := by dsimp [al, al1, al2]; split <;> split <;> simp
  have hal_in : ∀ x ∈ al, (s.pos x ∨ s.neg x) ∧ ¬ (S₀.pos x ∨ S₀.neg x) := by
    intro x hx; dsimp [al, al1, al2] at hx; rw [List.mem_append] at hx
    rcases hx with h1 | h2
    · by_cases ha : ActiveSub D.forest (sampleHomes D S₀) c1
      · rw [if_pos ha] at h1; simp at h1
      · rw [if_neg ha] at h1; simp at h1; subst x
        exact ⟨ha1_s, fun h0 => ha ⟨u1, ⟨a1, h0, ha1_h⟩, hu1⟩⟩
    · by_cases ha : ActiveSub D.forest (sampleHomes D S₀) c2
      · rw [if_pos ha] at h2; simp at h2
      · rw [if_neg ha] at h2; simp at h2; subst x
        exact ⟨ha2_s, fun h0 => ha ⟨u2, ⟨a2, h0, ha2_h⟩, hu2⟩⟩
  let m := addVerts4t s S₀ hsub al
  have hsub_m : Subsample s m := subsample_addVerts4t s S₀ hsub al
  have hnotFm : ¬ sampleHomes D m v := fun h => hnotF (sampleHomes_mono D hsub_m v h)
  have hact1 : ActiveSub D.forest (sampleHomes D m) c1 := by
    by_cases ha : ActiveSub D.forest (sampleHomes D S₀) c1
    · obtain ⟨w, ⟨y, hy, hyh⟩, hwi⟩ := ha
      exact ⟨w, ⟨y, hy.elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h)), hyh⟩, hwi⟩
    · have ha1_mem : a1 ∈ al := by
        dsimp [al, al1]; rw [if_neg ha]; exact List.mem_append.mpr (Or.inl (List.mem_cons_self ..))
      exact ⟨u1, ⟨a1, ha1_s.elim (fun h => Or.inl (Or.inr ⟨ha1_mem, h⟩))
                                  (fun h => Or.inr (Or.inr ⟨ha1_mem, h⟩)), ha1_h⟩, hu1⟩
  have hact2 : ActiveSub D.forest (sampleHomes D m) c2 := by
    by_cases ha : ActiveSub D.forest (sampleHomes D S₀) c2
    · obtain ⟨w, ⟨y, hy, hyh⟩, hwi⟩ := ha
      exact ⟨w, ⟨y, hy.elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h)), hyh⟩, hwi⟩
    · have ha2_mem : a2 ∈ al := by
        dsimp [al, al2]; rw [if_neg ha]; exact List.mem_append.mpr (Or.inr (List.mem_cons_self ..))
      exact ⟨u2, ⟨a2, ha2_s.elim (fun h => Or.inl (Or.inr ⟨ha2_mem, h⟩))
                                  (fun h => Or.inr (Or.inr ⟨ha2_mem, h⟩)), ha2_h⟩, hu2⟩
  refine ⟨al, hal_nd, hal_len, hal_in, ⟨⟨c1, c2, hc12, hp1, hp2, hact1, hact2⟩, hnotFm⟩, ?_⟩
  intro x hx hxp
  dsimp [al, al1, al2] at hx; rw [List.mem_append] at hx
  rcases hx with h1 | h2
  · by_cases ha : ActiveSub D.forest (sampleHomes D S₀) c1
    · rw [if_pos ha] at h1; simp at h1
    · rw [if_neg ha] at h1; simp at h1; subst x
      simp only [M_br, List.mem_filter, mem_elems, decide_eq_true_eq]
      refine ⟨hxp, c1, hp1, ha1_in, ?_⟩
      intro y hy hyi
      rcases hy with (hS0 | ⟨hyal, _⟩) | (hS0 | ⟨hyal, _⟩)
      · exact False.elim (ha ⟨home D y, ⟨y, Or.inl hS0, rfl⟩, hyi⟩)
      · dsimp [al, al1, al2] at hyal; rw [List.mem_append] at hyal
        rcases hyal with hy1 | hy2
        · rw [if_neg ha] at hy1; simp at hy1; exact hy1
        · by_cases ha2 : ActiveSub D.forest (sampleHomes D S₀) c2
          · rw [if_pos ha2] at hy2; simp at hy2
          · rw [if_neg ha2] at hy2; simp at hy2; subst y
            exact False.elim (children_subtrees_disjoint hp1 hp2 hc12 hyi ha2_in)
      · exact False.elim (ha ⟨home D y, ⟨y, Or.inr hS0, rfl⟩, hyi⟩)
      · dsimp [al, al1, al2] at hyal; rw [List.mem_append] at hyal
        rcases hyal with hy1 | hy2
        · rw [if_neg ha] at hy1; simp at hy1; exact hy1
        · by_cases ha2 : ActiveSub D.forest (sampleHomes D S₀) c2
          · rw [if_pos ha2] at hy2; simp at hy2
          · rw [if_neg ha2] at hy2; simp at hy2; subst y
            exact False.elim (children_subtrees_disjoint hp1 hp2 hc12 hyi ha2_in)
  · by_cases ha : ActiveSub D.forest (sampleHomes D S₀) c2
    · rw [if_pos ha] at h2; simp at h2
    · rw [if_neg ha] at h2; simp at h2; subst x
      simp only [M_br, List.mem_filter, mem_elems, decide_eq_true_eq]
      refine ⟨hxp, c2, hp2, ha2_in, ?_⟩
      intro y hy hyi
      rcases hy with (hS0 | ⟨hyal, _⟩) | (hS0 | ⟨hyal, _⟩)
      · exact False.elim (ha ⟨home D y, ⟨y, Or.inl hS0, rfl⟩, hyi⟩)
      · dsimp [al, al1, al2] at hyal; rw [List.mem_append] at hyal
        rcases hyal with hy1 | hy2
        · by_cases ha1 : ActiveSub D.forest (sampleHomes D S₀) c1
          · rw [if_pos ha1] at hy1; simp at hy1
          · rw [if_neg ha1] at hy1; simp at hy1; subst y
            exact False.elim (children_subtrees_disjoint hp1 hp2 hc12 ha1_in hyi)
        · rw [if_neg ha] at hy2; simp at hy2; exact hy2
      · exact False.elim (ha ⟨home D y, ⟨y, Or.inr hS0, rfl⟩, hyi⟩)
      · dsimp [al, al1, al2] at hyal; rw [List.mem_append] at hyal
        rcases hyal with hy1 | hy2
        · by_cases ha1 : ActiveSub D.forest (sampleHomes D S₀) c1
          · rw [if_pos ha1] at hy1; simp at hy1
          · rw [if_neg ha1] at hy1; simp at hy1; subst y
            exact False.elim (children_subtrees_disjoint hp1 hp2 hc12 ha1_in hyi)
        · rw [if_neg ha] at hy2; simp at hy2; exact hy2

/-- Deterministic 2-color edge anchoring for `(pHi, pLo) ∈ vEdges D.forest (sampleHomes D s)`,
    supporting BOTH **1-Anchor Absorption** (`≤ 2` anchors whenever `S₀` meets the `pLo`-subtree)
    AND **anti-monotonicity** (`alA.length ≤ alT.length` when `S₀T ⊆ S₀A`). -/
private theorem anchor_edge_4t_pair {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (hbin : IsBinary D.forest)
    {s S₀A S₀T : Sample n} (hsubA : Subsample s S₀A) (hsubT : Subsample s S₀T)
    (hTA : Subsample S₀A S₀T)
    {pHi pLo : Fin a} (he : (pHi, pLo) ∈ vEdges D.forest (sampleHomes D s)) :
    ∃ (alA alT : List (Fin n)),
      alA.Nodup ∧ alA.length ≤ 3 ∧
      (∀ x ∈ alA, (s.pos x ∨ s.neg x) ∧ ¬ (S₀A.pos x ∨ S₀A.neg x)) ∧
      ((∃ y₀, (S₀A.pos y₀ ∨ S₀A.neg y₀) ∧ InSubtree D.forest pLo (home D y₀)) → alA.length ≤ 2) ∧
      (pHi, pLo) ∈ vEdges D.forest (sampleHomes D (addVerts4t s S₀A hsubA alA)) ∧
      (∀ x ∈ alA, (addVerts4t s S₀A hsubA alA).pos x →
        x ∈ M_edge D (addVerts4t s S₀A hsubA alA) pHi pLo) ∧
      alT.Nodup ∧ alT.length ≤ 3 ∧
      (∀ x ∈ alT, (s.pos x ∨ s.neg x) ∧ ¬ (S₀T.pos x ∨ S₀T.neg x)) ∧
      ((∃ y₀, (S₀T.pos y₀ ∨ S₀T.neg y₀) ∧ InSubtree D.forest pLo (home D y₀)) → alT.length ≤ 2) ∧
      (pHi, pLo) ∈ vEdges D.forest (sampleHomes D (addVerts4t s S₀T hsubT alT)) ∧
      (∀ x ∈ alT, (addVerts4t s S₀T hsubT alT).pos x →
        x ∈ M_edge D (addVerts4t s S₀T hsubT alT) pHi pLo) ∧
      alA.length ≤ alT.length := by
  classical
  let Fs := sampleHomes D s
  obtain ⟨hpLo_V, hpLo_par⟩ := mem_vEdges.mp he
  obtain ⟨hstr, hpHi_V, hno_mid⟩ := vPar_some hpLo_par
  let qHi := stepToward D.forest pHi pLo
  obtain ⟨hqHi_p, hqHi_lo⟩ := stepToward_spec hstr
  have hLo : ∃ (mkLo : Sample n → List (Fin n)),
      (∀ S₀, Subsample s S₀ →
        let alLo := mkLo S₀
        alLo.Nodup ∧ alLo.length ≤ 2 ∧
        (∀ x ∈ alLo, (s.pos x ∨ s.neg x) ∧ ¬ (S₀.pos x ∨ S₀.neg x) ∧ InSubtree D.forest pLo (home D x)) ∧
        ((∃ y₀, (S₀.pos y₀ ∨ S₀.neg y₀) ∧ InSubtree D.forest pLo (home D y₀)) → alLo.length ≤ 1) ∧
        (∀ (m : Sample n), Subsample s m → Subsample m S₀ → (∀ x ∈ alLo, m.pos x ∨ m.neg x) →
          VTree D.forest (sampleHomes D m) pLo) ∧
        (∀ (alHi : List (Fin n)) (hsub : Subsample s S₀),
          (∀ z ∈ alHi, ¬ InSubtree D.forest pLo (home D z)) →
          let m := addVerts4t s S₀ hsub (alLo ++ alHi)
          ∀ x ∈ alLo, m.pos x → x ∈ M_edge D m pHi pLo)) ∧
      (mkLo S₀A).length ≤ (mkLo S₀T).length := by
    by_cases hFlo : Fs pLo
    · obtain ⟨a0, ha0_s, ha0_h⟩ := hFlo
      refine ⟨fun S₀ => if sampleHomes D S₀ pLo then [] else [a0], ?_, ?_⟩
      · intro S₀ hsub
        by_cases h0 : sampleHomes D S₀ pLo
        · simp only [if_pos h0]
          refine ⟨List.nodup_nil, by simp, (fun _ h => nomatch h), fun _ => by simp, ?_, (fun _ _ _ _ h => nomatch h)⟩
          intro m _ hmS _
          obtain ⟨y, hy, hyh⟩ := h0
          exact Or.inl ⟨y, hy.elim (fun h => Or.inl (hmS.1 y h)) (fun h => Or.inr (hmS.2 y h)), hyh⟩
        · simp only [if_neg h0]
          have ha0_not0 : ¬ (S₀.pos a0 ∨ S₀.neg a0) := fun h => h0 ⟨a0, h, ha0_h⟩
          refine ⟨(by simp), by simp, ?_, fun _ => by simp, ?_, ?_⟩
          · intro x hx; simp at hx; subst x; exact ⟨ha0_s, ha0_not0, ha0_h ▸ inSubtree_refl _ _⟩
          · intro m _ _ hmal
            exact Or.inl ⟨a0, hmal a0 (List.mem_cons_self ..), ha0_h⟩
          · intro alHi hsub' hhi_out x hx hxp
            simp at hx; subst x
            let m := addVerts4t s S₀ hsub' ([a0] ++ alHi)
            have hFm_lo : sampleHomes D m pLo := ⟨a0, Or.inl hxp, ha0_h⟩
            simp only [M_edge, List.mem_filter, mem_elems, decide_eq_true_eq]
            refine ⟨hxp, Or.inl ?_⟩
            rw [if_pos hFm_lo]
            simp only [M_at, List.mem_filter, mem_elems, decide_eq_true_eq]
            refine ⟨hxp, ha0_h, ?_⟩
            intro y hy hyv
            rcases hy with (hS0 | ⟨hyal, _⟩) | (hS0 | ⟨hyal, _⟩)
            · exact False.elim (h0 ⟨y, Or.inl hS0, hyv⟩)
            · rcases List.mem_append.mp hyal with h1 | h2
              · simp at h1; exact h1
              · exact False.elim (hhi_out y h2 (hyv ▸ inSubtree_refl _ _))
            · exact False.elim (h0 ⟨y, Or.inr hS0, hyv⟩)
            · rcases List.mem_append.mp hyal with h1 | h2
              · simp at h1; exact h1
              · exact False.elim (hhi_out y h2 (hyv ▸ inSubtree_refl _ _))
      · by_cases hT : sampleHomes D S₀T pLo
        · have hA : sampleHomes D S₀A pLo := sampleHomes_mono D hTA pLo hT
          simp [hT, hA]
        · by_cases hA : sampleHomes D S₀A pLo <;> simp [hT, hA]
    · obtain ⟨c1, c2, hc12, hp1, hp2, ⟨u1, ⟨a1, ha1_s, ha1_h⟩, hu1⟩, ⟨u2, ⟨a2, ha2_s, ha2_h⟩, hu2⟩⟩ :=
        hpLo_V.resolve_left hFlo
      have ha1_in : InSubtree D.forest c1 (home D a1) := ha1_h.symm ▸ hu1
      have ha2_in : InSubtree D.forest c2 (home D a2) := ha2_h.symm ▸ hu2
      have ha12_ne : a1 ≠ a2 := fun heq =>
        children_subtrees_disjoint hp1 hp2 hc12 ha1_in (heq ▸ ha2_in)
      refine ⟨fun S₀ =>
        (if ActiveSub D.forest (sampleHomes D S₀) c1 then [] else [a1]) ++
        (if ActiveSub D.forest (sampleHomes D S₀) c2 then [] else [a2]), ?_, ?_⟩
      · intro S₀ hsub
        dsimp only
        have hnd : ((if ActiveSub D.forest (sampleHomes D S₀) c1 then [] else [a1]) ++
            (if ActiveSub D.forest (sampleHomes D S₀) c2 then [] else [a2])).Nodup := by
          split <;> split <;> simp [ha12_ne]
        have hlen2 : ((if ActiveSub D.forest (sampleHomes D S₀) c1 then [] else [a1]) ++
            (if ActiveSub D.forest (sampleHomes D S₀) c2 then [] else [a2])).length ≤ 2 := by
          split <;> split <;> simp
        refine ⟨hnd, hlen2, ?_, ?_, ?_, ?_⟩
        · intro x hx; rw [List.mem_append] at hx
          rcases hx with h1 | h2
          · by_cases ha : ActiveSub D.forest (sampleHomes D S₀) c1
            · rw [if_pos ha] at h1; simp at h1
            · rw [if_neg ha] at h1; simp at h1; subst x
              exact ⟨ha1_s, fun h0 => ha ⟨u1, ⟨a1, h0, ha1_h⟩, hu1⟩,
                     inSubtree_trans (inSubtree_of_parent hp1) ha1_in⟩
          · by_cases ha : ActiveSub D.forest (sampleHomes D S₀) c2
            · rw [if_pos ha] at h2; simp at h2
            · rw [if_neg ha] at h2; simp at h2; subst x
              exact ⟨ha2_s, fun h0 => ha ⟨u2, ⟨a2, h0, ha2_h⟩, hu2⟩,
                     inSubtree_trans (inSubtree_of_parent hp2) ha2_in⟩
        · rintro ⟨y₀, hy₀, hy₀i⟩
          have hne_lo : home D y₀ ≠ pLo := fun heq =>
            hFlo ⟨y₀, hy₀.elim (fun h => Or.inl (hsub.1 y₀ h)) (fun h => Or.inr (hsub.2 y₀ h)), heq⟩
          have hstr_lo : StrictAncestor D.forest pLo (home D y₀) := by
            rcases hy₀i with heq | hs
            · exact False.elim (hne_lo heq.symm)
            · exact hs
          obtain ⟨q₀, hq₀p, hq₀i⟩ := strictAncestor_exists_child hstr_lo
          have hq₀_eq : q₀ = c1 ∨ q₀ = c2 := binary_child_eq_or hbin hc12 hp1 hp2 hq₀p
          rw [List.length_append]
          rcases hq₀_eq with hq1 | hq2
          · have ha1 : ActiveSub D.forest (sampleHomes D S₀) c1 := ⟨home D y₀, ⟨y₀, hy₀, rfl⟩, hq1 ▸ hq₀i⟩
            rw [if_pos ha1]; split <;> simp
          · have ha2 : ActiveSub D.forest (sampleHomes D S₀) c2 := ⟨home D y₀, ⟨y₀, hy₀, rfl⟩, hq2 ▸ hq₀i⟩
            rw [if_pos ha2]; split <;> simp
        · intro m _ hmS hmal
          have hact1 : ActiveSub D.forest (sampleHomes D m) c1 := by
            by_cases ha : ActiveSub D.forest (sampleHomes D S₀) c1
            · obtain ⟨w, ⟨y, hy, hyh⟩, hwi⟩ := ha
              exact ⟨w, ⟨y, hy.elim (fun h => Or.inl (hmS.1 y h)) (fun h => Or.inr (hmS.2 y h)), hyh⟩, hwi⟩
            · exact ⟨u1, ⟨a1, hmal a1 (List.mem_append.mpr (Or.inl (by rw [if_neg ha]; exact List.mem_cons_self ..))), ha1_h⟩, hu1⟩
          have hact2 : ActiveSub D.forest (sampleHomes D m) c2 := by
            by_cases ha : ActiveSub D.forest (sampleHomes D S₀) c2
            · obtain ⟨w, ⟨y, hy, hyh⟩, hwi⟩ := ha
              exact ⟨w, ⟨y, hy.elim (fun h => Or.inl (hmS.1 y h)) (fun h => Or.inr (hmS.2 y h)), hyh⟩, hwi⟩
            · exact ⟨u2, ⟨a2, hmal a2 (List.mem_append.mpr (Or.inr (by rw [if_neg ha]; exact List.mem_cons_self ..))), ha2_h⟩, hu2⟩
          exact Or.inr ⟨c1, c2, hc12, hp1, hp2, hact1, hact2⟩
        · intro alHi hsub' hhi_out x hx hxp
          let m := addVerts4t s S₀ hsub' (((if ActiveSub D.forest (sampleHomes D S₀) c1 then [] else [a1]) ++ (if ActiveSub D.forest (sampleHomes D S₀) c2 then [] else [a2])) ++ alHi)
          have hnotFm_lo : ¬ sampleHomes D m pLo := fun h =>
            hFlo (sampleHomes_mono D (subsample_addVerts4t s S₀ hsub' _) pLo h)
          rw [List.mem_append] at hx
          simp only [M_edge, List.mem_filter, mem_elems, decide_eq_true_eq]
          refine ⟨hxp, Or.inl ?_⟩
          rw [if_neg hnotFm_lo]
          simp only [M_br, List.mem_filter, mem_elems, decide_eq_true_eq]
          rcases hx with h1 | h2
          · by_cases ha : ActiveSub D.forest (sampleHomes D S₀) c1
            · rw [if_pos ha] at h1; simp at h1
            · rw [if_neg ha] at h1; simp at h1; subst x
              refine ⟨hxp, c1, hp1, ha1_in, ?_⟩
              intro y hy hyi
              have hy_lo : InSubtree D.forest pLo (home D y) := inSubtree_trans (inSubtree_of_parent hp1) hyi
              rcases hy with (hS0 | ⟨hyal, _⟩) | (hS0 | ⟨hyal, _⟩)
              · exact False.elim (ha ⟨home D y, ⟨y, Or.inl hS0, rfl⟩, hyi⟩)
              · rcases List.mem_append.mp hyal with hyL | hyH
                · rcases List.mem_append.mp hyL with hy1 | hy2
                  · rw [if_neg ha] at hy1; simp at hy1; exact hy1
                  · by_cases ha2 : ActiveSub D.forest (sampleHomes D S₀) c2
                    · rw [if_pos ha2] at hy2; simp at hy2
                    · rw [if_neg ha2] at hy2; simp at hy2; subst y
                      exact False.elim (children_subtrees_disjoint hp1 hp2 hc12 hyi ha2_in)
                · exact False.elim (hhi_out y hyH hy_lo)
              · exact False.elim (ha ⟨home D y, ⟨y, Or.inr hS0, rfl⟩, hyi⟩)
              · rcases List.mem_append.mp hyal with hyL | hyH
                · rcases List.mem_append.mp hyL with hy1 | hy2
                  · rw [if_neg ha] at hy1; simp at hy1; exact hy1
                  · by_cases ha2 : ActiveSub D.forest (sampleHomes D S₀) c2
                    · rw [if_pos ha2] at hy2; simp at hy2
                    · rw [if_neg ha2] at hy2; simp at hy2; subst y
                      exact False.elim (children_subtrees_disjoint hp1 hp2 hc12 hyi ha2_in)
                · exact False.elim (hhi_out y hyH hy_lo)
          · by_cases ha : ActiveSub D.forest (sampleHomes D S₀) c2
            · rw [if_pos ha] at h2; simp at h2
            · rw [if_neg ha] at h2; simp at h2; subst x
              refine ⟨hxp, c2, hp2, ha2_in, ?_⟩
              intro y hy hyi
              have hy_lo : InSubtree D.forest pLo (home D y) := inSubtree_trans (inSubtree_of_parent hp2) hyi
              rcases hy with (hS0 | ⟨hyal, _⟩) | (hS0 | ⟨hyal, _⟩)
              · exact False.elim (ha ⟨home D y, ⟨y, Or.inl hS0, rfl⟩, hyi⟩)
              · rcases List.mem_append.mp hyal with hyL | hyH
                · rcases List.mem_append.mp hyL with hy1 | hy2
                  · by_cases ha1 : ActiveSub D.forest (sampleHomes D S₀) c1
                    · rw [if_pos ha1] at hy1; simp at hy1
                    · rw [if_neg ha1] at hy1; simp at hy1; subst y
                      exact False.elim (children_subtrees_disjoint hp1 hp2 hc12 ha1_in hyi)
                  · rw [if_neg ha] at hy2; simp at hy2; exact hy2
                · exact False.elim (hhi_out y hyH hy_lo)
              · exact False.elim (ha ⟨home D y, ⟨y, Or.inr hS0, rfl⟩, hyi⟩)
              · rcases List.mem_append.mp hyal with hyL | hyH
                · rcases List.mem_append.mp hyL with hy1 | hy2
                  · by_cases ha1 : ActiveSub D.forest (sampleHomes D S₀) c1
                    · rw [if_pos ha1] at hy1; simp at hy1
                    · rw [if_neg ha1] at hy1; simp at hy1; subst y
                      exact False.elim (children_subtrees_disjoint hp1 hp2 hc12 ha1_in hyi)
                  · rw [if_neg ha] at hy2; simp at hy2; exact hy2
                · exact False.elim (hhi_out y hyH hy_lo)
      · rw [List.length_append, List.length_append]
        have h1 : (if ActiveSub D.forest (sampleHomes D S₀A) c1 then ([] : List (Fin n)) else [a1]).length ≤
            (if ActiveSub D.forest (sampleHomes D S₀T) c1 then ([] : List (Fin n)) else [a1]).length := by
          by_cases hT : ActiveSub D.forest (sampleHomes D S₀T) c1
          · have ⟨w, hw, hwi⟩ := hT
            have hA : ActiveSub D.forest (sampleHomes D S₀A) c1 := ⟨w, sampleHomes_mono D hTA w hw, hwi⟩
            simp [hT, hA]
          · by_cases hA : ActiveSub D.forest (sampleHomes D S₀A) c1 <;> simp [hT, hA]
        have h2 : (if ActiveSub D.forest (sampleHomes D S₀A) c2 then ([] : List (Fin n)) else [a2]).length ≤
            (if ActiveSub D.forest (sampleHomes D S₀T) c2 then ([] : List (Fin n)) else [a2]).length := by
          by_cases hT : ActiveSub D.forest (sampleHomes D S₀T) c2
          · have ⟨w, hw, hwi⟩ := hT
            have hA : ActiveSub D.forest (sampleHomes D S₀A) c2 := ⟨w, sampleHomes_mono D hTA w hw, hwi⟩
            simp [hT, hA]
          · by_cases hA : ActiveSub D.forest (sampleHomes D S₀A) c2 <;> simp [hT, hA]
        omega
  have hHi : ∃ (mkHi : Sample n → List (Fin n)),
      (∀ S₀, Subsample s S₀ →
        let alHi := mkHi S₀
        alHi.Nodup ∧ alHi.length ≤ 1 ∧
        (∀ x ∈ alHi, (s.pos x ∨ s.neg x) ∧ ¬ (S₀.pos x ∨ S₀.neg x) ∧ ¬ InSubtree D.forest qHi (home D x)) ∧
        (∀ (m : Sample n), Subsample s m → Subsample m S₀ → (∀ x ∈ alHi, m.pos x ∨ m.neg x) →
          ActiveSub D.forest (sampleHomes D m) qHi → VTree D.forest (sampleHomes D m) pHi) ∧
        (∀ (alLo : List (Fin n)) (hsub : Subsample s S₀),
          (∀ z ∈ alLo, InSubtree D.forest qHi (home D z)) →
          let m := addVerts4t s S₀ hsub (alLo ++ alHi)
          ∀ x ∈ alHi, m.pos x → x ∈ M_edge D m pHi pLo)) ∧
      (mkHi S₀A).length ≤ (mkHi S₀T).length := by
    by_cases hFhi : Fs pHi
    · obtain ⟨a0, ha0_s, ha0_h⟩ := hFhi
      have ha0_nq : ¬ InSubtree D.forest qHi (home D a0) := by
        intro hq
        have h1 := D.forest.parent_depth pHi qHi hqHi_p
        have h2 := inSubtree_depth_le hq
        rw [ha0_h] at h2; omega
      refine ⟨fun S₀ => if sampleHomes D S₀ pHi then [] else [a0], ?_, ?_⟩
      · intro S₀ hsub
        by_cases h0 : sampleHomes D S₀ pHi
        · simp only [if_pos h0]
          refine ⟨List.nodup_nil, by simp, (fun _ h => nomatch h), ?_, (fun _ _ _ _ h => nomatch h)⟩
          intro m _ hmS _ _
          obtain ⟨y, hy, hyh⟩ := h0
          exact Or.inl ⟨y, hy.elim (fun h => Or.inl (hmS.1 y h)) (fun h => Or.inr (hmS.2 y h)), hyh⟩
        · simp only [if_neg h0]
          have ha0_not0 : ¬ (S₀.pos a0 ∨ S₀.neg a0) := fun h => h0 ⟨a0, h, ha0_h⟩
          refine ⟨(by simp), by simp, ?_, ?_, ?_⟩
          · intro x hx; simp at hx; subst x; exact ⟨ha0_s, ha0_not0, ha0_nq⟩
          · intro m _ _ hmal _
            exact Or.inl ⟨a0, hmal a0 (List.mem_cons_self ..), ha0_h⟩
          · intro alLo hsub' hlo_in x hx hxp
            simp at hx; subst x
            let m := addVerts4t s S₀ hsub' (alLo ++ [a0])
            have hFm_hi : sampleHomes D m pHi := ⟨a0, Or.inl hxp, ha0_h⟩
            simp only [M_edge, List.mem_filter, mem_elems, decide_eq_true_eq]
            refine ⟨hxp, Or.inr ?_⟩
            rw [if_pos hFm_hi]
            simp only [M_at, List.mem_filter, mem_elems, decide_eq_true_eq]
            refine ⟨hxp, ha0_h, ?_⟩
            intro y hy hyv
            rcases hy with (hS0 | ⟨hyal, _⟩) | (hS0 | ⟨hyal, _⟩)
            · exact False.elim (h0 ⟨y, Or.inl hS0, hyv⟩)
            · rcases List.mem_append.mp hyal with h1 | h2
              · exact False.elim (ha0_nq (by rw [ha0_h, ← hyv]; exact hlo_in y h1))
              · simp at h2; exact h2
            · exact False.elim (h0 ⟨y, Or.inr hS0, hyv⟩)
            · rcases List.mem_append.mp hyal with h1 | h2
              · exact False.elim (ha0_nq (by rw [ha0_h, ← hyv]; exact hlo_in y h1))
              · simp at h2; exact h2
      · by_cases hT : sampleHomes D S₀T pHi
        · have hA : sampleHomes D S₀A pHi := sampleHomes_mono D hTA pHi hT
          simp [hT, hA]
        · by_cases hA : sampleHomes D S₀A pHi <;> simp [hT, hA]
    · obtain ⟨c1, c2, hc12, hp1, hp2, ⟨u1, ⟨a1, ha1_s, ha1_h⟩, hu1⟩, ⟨u2, ⟨a2, ha2_s, ha2_h⟩, hu2⟩⟩ :=
        hpHi_V.resolve_left hFhi
      have hex_other : ∃ c' u' a', c' ≠ qHi ∧ ParentStep D.forest pHi c' ∧
          (s.pos a' ∨ s.neg a') ∧ home D a' = u' ∧ InSubtree D.forest c' u' := by
        by_cases h1 : c1 = qHi
        · exact ⟨c2, u2, a2, h1 ▸ hc12.symm, hp2, ha2_s, ha2_h, hu2⟩
        · exact ⟨c1, u1, a1, h1, hp1, ha1_s, ha1_h, hu1⟩
      obtain ⟨c', u', a', hc'ne, hc'p, ha'_s, ha'_h, hu'i⟩ := hex_other
      have ha'_in : InSubtree D.forest c' (home D a') := ha'_h.symm ▸ hu'i
      have ha'_nq : ¬ InSubtree D.forest qHi (home D a') := fun hq =>
        children_subtrees_disjoint hc'p hqHi_p hc'ne ha'_in hq
      refine ⟨fun S₀ => if ActiveSub D.forest (sampleHomes D S₀) c' then [] else [a'], ?_, ?_⟩
      · intro S₀ hsub
        by_cases ha : ActiveSub D.forest (sampleHomes D S₀) c'
        · simp only [if_pos ha]
          refine ⟨List.nodup_nil, by simp, (fun _ h => nomatch h), ?_, (fun _ _ _ _ h => nomatch h)⟩
          intro m _ hmS _ hqAct
          obtain ⟨w, ⟨y, hy, hyh⟩, hwi⟩ := ha
          exact Or.inr ⟨c', qHi, hc'ne, hc'p, hqHi_p,
            ⟨w, ⟨y, hy.elim (fun h => Or.inl (hmS.1 y h)) (fun h => Or.inr (hmS.2 y h)), hyh⟩, hwi⟩, hqAct⟩
        · simp only [if_neg ha]
          have ha'_not0 : ¬ (S₀.pos a' ∨ S₀.neg a') := fun h0 => ha ⟨u', ⟨a', h0, ha'_h⟩, hu'i⟩
          refine ⟨(by simp), by simp, ?_, ?_, ?_⟩
          · intro x hx; simp at hx; subst x; exact ⟨ha'_s, ha'_not0, ha'_nq⟩
          · intro m _ _ hmal hqAct
            exact Or.inr ⟨c', qHi, hc'ne, hc'p, hqHi_p,
              ⟨u', ⟨a', hmal a' (List.mem_cons_self ..), ha'_h⟩, hu'i⟩, hqAct⟩
          · intro alLo hsub' hlo_in x hx hxp
            simp at hx; subst x
            let m := addVerts4t s S₀ hsub' (alLo ++ [a'])
            have hnotFm_hi : ¬ sampleHomes D m pHi := fun h =>
              hFhi (sampleHomes_mono D (subsample_addVerts4t s S₀ hsub' _) pHi h)
            simp only [M_edge, List.mem_filter, mem_elems, decide_eq_true_eq]
            refine ⟨hxp, Or.inr ?_⟩
            rw [if_neg hnotFm_hi]
            simp only [M_other, List.mem_filter, mem_elems, decide_eq_true_eq]
            refine ⟨hxp, c', hc'ne, hc'p, ha'_in, ?_⟩
            intro y hy hyi
            rcases hy with (hS0 | ⟨hyal, _⟩) | (hS0 | ⟨hyal, _⟩)
            · exact False.elim (ha ⟨home D y, ⟨y, Or.inl hS0, rfl⟩, hyi⟩)
            · rcases List.mem_append.mp hyal with h1 | h2
              · exact False.elim (children_subtrees_disjoint hc'p hqHi_p hc'ne hyi (hlo_in y h1))
              · simp at h2; exact h2
            · exact False.elim (ha ⟨home D y, ⟨y, Or.inr hS0, rfl⟩, hyi⟩)
            · rcases List.mem_append.mp hyal with h1 | h2
              · exact False.elim (children_subtrees_disjoint hc'p hqHi_p hc'ne hyi (hlo_in y h1))
              · simp at h2; exact h2
      · by_cases hT : ActiveSub D.forest (sampleHomes D S₀T) c'
        · have ⟨w, hw, hwi⟩ := hT
          have hA : ActiveSub D.forest (sampleHomes D S₀A) c' := ⟨w, sampleHomes_mono D hTA w hw, hwi⟩
          simp [hT, hA]
        · by_cases hA : ActiveSub D.forest (sampleHomes D S₀A) c' <;> simp [hT, hA]
  obtain ⟨mkLo, hLo_spec, hLo_le⟩ := hLo
  obtain ⟨mkHi, hHi_spec, hHi_le⟩ := hHi
  have hbuild : ∀ (S₀ : Sample n) (hsub : Subsample s S₀),
      let al := mkLo S₀ ++ mkHi S₀
      al.Nodup ∧ al.length ≤ 3 ∧
      (∀ x ∈ al, (s.pos x ∨ s.neg x) ∧ ¬ (S₀.pos x ∨ S₀.neg x)) ∧
      ((∃ y₀, (S₀.pos y₀ ∨ S₀.neg y₀) ∧ InSubtree D.forest pLo (home D y₀)) → al.length ≤ 2) ∧
      (pHi, pLo) ∈ vEdges D.forest (sampleHomes D (addVerts4t s S₀ hsub al)) ∧
      (∀ x ∈ al, (addVerts4t s S₀ hsub al).pos x →
        x ∈ M_edge D (addVerts4t s S₀ hsub al) pHi pLo) := by
    intro S₀ hsub
    obtain ⟨hLo_nd, hLo_len2, hLo_in, hLo_abs, hLo_V, hLo_M⟩ := hLo_spec S₀ hsub
    obtain ⟨hHi_nd, hHi_len1, hHi_in, hHi_V, hHi_M⟩ := hHi_spec S₀ hsub
    let al := mkLo S₀ ++ mkHi S₀
    have hdisj_LH : ∀ x ∈ mkLo S₀, ∀ y ∈ mkHi S₀, x ≠ y := fun x hx y hy heq => by
      subst heq
      exact (hHi_in x hy).2.2 (inSubtree_trans hqHi_lo (hLo_in x hx).2.2)
    have hal_nd : al.Nodup := List.nodup_append.mpr ⟨hLo_nd, hHi_nd, hdisj_LH⟩
    have hal_len3 : al.length ≤ 3 := by dsimp [al]; rw [List.length_append]; omega
    have hal_in : ∀ x ∈ al, (s.pos x ∨ s.neg x) ∧ ¬ (S₀.pos x ∨ S₀.neg x) := by
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact ⟨(hLo_in x h1).1, (hLo_in x h1).2.1⟩
      · exact ⟨(hHi_in x h2).1, (hHi_in x h2).2.1⟩
    have hal_abs : (∃ y₀, (S₀.pos y₀ ∨ S₀.neg y₀) ∧ InSubtree D.forest pLo (home D y₀)) → al.length ≤ 2 := by
      intro h; dsimp [al]; rw [List.length_append]; have := hLo_abs h; omega
    let m := addVerts4t s S₀ hsub al
    have hsub_m : Subsample s m := subsample_addVerts4t s S₀ hsub al
    have hmS : Subsample m S₀ := ⟨fun _ h => Or.inl h, fun _ h => Or.inl h⟩
    have hmal : ∀ x ∈ al, m.pos x ∨ m.neg x := fun x hx =>
      (hal_in x hx).1.elim (fun hp => Or.inl (Or.inr ⟨hx, hp⟩)) (fun hn => Or.inr (Or.inr ⟨hx, hn⟩))
    have hV_lo : VTree D.forest (sampleHomes D m) pLo :=
      hLo_V m hsub_m hmS (fun x hx => hmal x (List.mem_append.mpr (Or.inl hx)))
    have hqAct : ActiveSub D.forest (sampleHomes D m) qHi := by
      obtain ⟨w, hw, hwi⟩ := vTree_activeSub hV_lo
      exact ⟨w, hw, inSubtree_trans hqHi_lo hwi⟩
    have hV_hi : VTree D.forest (sampleHomes D m) pHi :=
      hHi_V m hsub_m hmS (fun x hx => hmal x (List.mem_append.mpr (Or.inr hx))) hqAct
    have hedge_m : (pHi, pLo) ∈ vEdges D.forest (sampleHomes D m) := by
      rw [mem_vEdges]
      refine ⟨hV_lo, ?_⟩
      rw [vPar_eq_some_iff]
      refine ⟨hstr, hV_hi, fun z hzp hzl hVz => hno_mid z hzp hzl ?_⟩
      exact vTree_mono (sampleHomes_mono D hsub_m) z hVz
    have hM_all : ∀ x ∈ al, m.pos x → x ∈ M_edge D m pHi pLo := by
      intro x hx hxp
      rcases List.mem_append.mp hx with h1 | h2
      · exact hLo_M (mkHi S₀) hsub (fun z hz hlo => (hHi_in z hz).2.2 (inSubtree_trans hqHi_lo hlo)) x h1 hxp
      · exact hHi_M (mkLo S₀) hsub (fun z hz => inSubtree_trans hqHi_lo (hLo_in z hz).2.2) x h2 hxp
    exact ⟨hal_nd, hal_len3, hal_in, hal_abs, hedge_m, hM_all⟩
  obtain ⟨hA1, hA2, hA3, hA4, hA5, hA6⟩ := hbuild S₀A hsubA
  obtain ⟨hT1, hT2, hT3, hT4, hT5, hT6⟩ := hbuild S₀T hsubT
  refine ⟨mkLo S₀A ++ mkHi S₀A, mkLo S₀T ++ mkHi S₀T,
    hA1, hA2, hA3, hA4, hA5, hA6, hT1, hT2, hT3, hT4, hT5, hT6, ?_⟩
  rw [List.length_append, List.length_append]; omega

/-! ### Canonical `wStar`, `ValidCfgVT4t`, `OriginVT4t`, and Main Proper `k = 4t` Theorem -/

/-- Canonical wall vertex `wStar` for `excess1` minimization (zero extra bits). -/
noncomputable def cfgWStarVT4t {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (base : Fin n) : CandVT4t a n → Fin n
  | .modeA sp _ _ => (elems (evalVTCut D sp).wall).headD base
  | .tight pHi pLo _ _ zStar =>
      ((elems (evalVTCut D (.bridge pHi pLo)).wall).filter (fun w => decide (w ≠ zStar))).headD base

/-- Decoder-checkable validity predicate for `(c', r')` given `(m, cfg)`. -/
def ValidCfgVT4t {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (m : Sample n) : CandVT4t a n → Fin n → Nat → Prop
  | .modeA sp uList oList, c', r' =>
      let S := evalVTCut D sp
      S.left c' ∧
      Subset (exitCore S (fun z => z ∈ oList) (fun y => y ∈ uList)) (Ball G c' (r' : Int)) ∧
      (∀ y, m.neg y → ¬ Ball G c' (r' : Int) y)
  | .tight pHi pLo uList oList zStar, c', r' =>
      let S := evalVTCut D (.bridge pHi pLo)
      let U : VertexSet n := fun y => y ∈ uList
      S.left c' ∧
      Subset (exitCore S (fun z => z ∈ oList) U) (Ball G c' (r' : Int)) ∧
      (∀ y, m.neg y → ¬ Ball G c' (r' : Int) y) ∧
      ExitTightSlack S U zStar 0 c' r'

private structure OriginVT4t {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (base : Fin n) where
  small : Sample n
  cfg : CandVT4t a n
  mem_cands : cfg ∈ buildCandsVT4t D small
  hp1 : 1 ≤ (elems small.pos).length
  hp2 : (elems small.pos).length ≤ 2 * t + 2
  htot : (elems small.pos).length + (elems small.neg).length ≤ 4 * t
  c : Fin n
  r : Nat
  valid : ValidCfgVT4t D small cfg c r
  min_exc : ∀ c'' r'', ValidCfgVT4t D small cfg c'' r'' →
    excess1 G (cfgWStarVT4t D base cfg) c r ≤ excess1 G (cfgWStarVT4t D base cfg) c'' r''

/-- **Main Proper `k = 4t` Binary Virtual-Tree Compression Theorem** (for all `t ≥ 2`):
    Combines Mode A (`excess1 G wStar`) on all 6 VT cuts, 1-Anchor `exitGraph` Absorption,
    1-Gate `TightAt` on saturated bridges, and variable-length bitstrings `varWord`. -/
theorem proper_point_budget_vt_4t {n t : Nat} (ht : 2 ≤ t) (hn : 1 ≤ n)
    (G : Graph n) (tw : TreewidthAtMost G t) :
    Nonempty (ProperCompression n G (4 * t) (varBits (maxStatesVT4t t))) := by
  classical
  have ht1 : 1 ≤ t := by omega
  let base : Fin n := ⟨0, hn⟩
  obtain ⟨a₀, ⟨D₀⟩⟩ := tw
  obtain ⟨a, D, hbin⟩ := exists_binary_tree_decomposition D₀
  let b := varBits (maxStatesVT4t t)
  let msgFn (p : OriginVT4t D base) : Msg n :=
    (p.small, encodeVarIdx (buildCandsVT4t D p.small) p.cfg)
  apply of_fibers base msgFn (fun p => Ball G p.c (p.r : Int)) (fun _ => ⟨_, _, fun _ => Iff.rfl⟩)
  intro s ⟨B, ⟨c, r, hB⟩, hb⟩ ⟨x₀, hx₀⟩
  have hB_eq : B = Ball G c r := funext fun y => propext (hB y)
  subst hB_eq
  have hr_nonneg : 0 ≤ r := (hb.1 x₀ hx₀).1
  have hr_cast : ((r.toNat : Nat) : Int) = r := Int.toNat_of_nonneg hr_nonneg
  have hb_nat : Realizes (Ball G c (r.toNat : Int)) s := hr_cast.symm ▸ hb
  let Fs := sampleHomes D s
  have hFs_ne : ∃ u, Fs u := ⟨home D x₀, x₀, Or.inl hx₀, rfl⟩
  -- Helper: finish any Mode A witness.
  have finish_modeA : ∀ (sp : VTCutSpec a) (m : Sample n) (uList oList : List (Fin n))
      (O U : VertexSet n),
      let S_cut := evalVTCut D sp
      let w₀ := (elems S_cut.wall).headD base
      Subsample s m →
      (∀ y, y ∈ uList ↔ U y) →
      (O = fun z => z ∈ oList) →
      S_cut.left c →
      Subset (supp s) S_cut.right →
      Subset s.pos (exitCore S_cut O U) →
      Subset (exitCore S_cut O U) (Ball G c (r.toNat : Int)) →
      (∀ w k y, w ≠ w₀ → s.neg y → exitLevel S_cut w k y → ∃ z, m.neg z ∧ exitLevel S_cut w k z) →
      1 ≤ (elems m.pos).length →
      (elems m.pos).length ≤ 2 * t + 2 →
      (elems m.pos).length + (elems m.neg).length ≤ 4 * t →
      sampleSize m ≤ 4 * t →
      CandVT4t.modeA sp uList oList ∈ buildCandsVT4t D m →
      ∃ p : OriginVT4t D base,
        (∃ z, supp p.small z) ∧ Subsample s p.small ∧
        sampleSize p.small ≤ 4 * t ∧ (msgFn p).2.length ≤ b ∧
        ∀ p', msgFn p' = msgFn p → Realizes (Ball G p'.c (p'.r : Int)) s := by
    intro sp m uList oList O U S_cut w₀ hsub_m huList_iff hO_eq
      hl_c hr_s hlower hupper hnear hp1 hp2 htot hsz hcfg_mem
    let cfg := CandVT4t.modeA sp uList oList
    have hU_fun : (fun y => y ∈ uList) = U := funext fun y => propext (huList_iff y)
    have hval0 : ValidCfgVT4t D m cfg c r.toNat := by
      dsimp [ValidCfgVT4t, cfg]
      rw [hU_fun, ← hO_eq]
      exact ⟨hl_c, hupper, fun y hy => hb_nat.2 y (hsub_m.2 y hy)⟩
    have hex_sc : ∃ sc, ∃ c' r', ValidCfgVT4t D m cfg c' r' ∧
        excess1 G (cfgWStarVT4t D base cfg) c' r' = sc := ⟨_, c, r.toNat, hval0, rfl⟩
    obtain ⟨sc, ⟨c', r', hval', hsc'⟩, hmin⟩ := nat_least hex_sc
    have hmin' : ∀ c'' r'', ValidCfgVT4t D m cfg c'' r'' →
        excess1 G (cfgWStarVT4t D base cfg) c' r' ≤ excess1 G (cfgWStarVT4t D base cfg) c'' r'' :=
      fun c'' r'' hv => hsc'.symm ▸ hmin _ ⟨c'', r'', hv, rfl⟩
    let orig : OriginVT4t D base := ⟨m, cfg, hcfg_mem, hp1, hp2, htot, c', r', hval', hmin'⟩
    have hlen_cands : (buildCandsVT4t D m).length ≤ 2 ^ (b + 1) - 1 :=
      Nat.le_trans
        (Nat.le_trans (buildCandsVT4t_length_le ht D hbin m hp1)
          (vt4tStateBound_le_maxStatesVT4t t hp1 hp2 htot))
        (le_two_pow_varBits_sub_one _)
    have hne_m : ∃ z, supp m z := by
      cases hP : elems m.pos with
      | nil => rw [hP] at hp1; simp at hp1
      | cons z _ => exact ⟨z, Or.inl ((mem_elems m.pos z).mp (hP ▸ List.mem_cons_self ..))⟩
    refine ⟨orig, hne_m, hsub_m, hsz, encodeVarIdx_length_le hlen_cands hcfg_mem, ?_⟩
    intro orig' heq_msg
    obtain ⟨heq_m, heq_bits⟩ := Prod.mk.inj heq_msg
    cases orig' with
    | mk small' cfg' mem' hp1' hp2' htot' c'' r'' val'' min'' =>
      dsimp [msgFn, orig] at heq_m heq_bits
      subst heq_m
      have hcfg_eq : cfg' = cfg := encodeVarIdx_inj mem' hcfg_mem heq_bits
      subst hcfg_eq
      dsimp [ValidCfgVT4t, cfg] at val''
      rw [hU_fun, ← hO_eq] at val''
      have hexc_le : excess1 G w₀ c'' r'' ≤ excess1 G w₀ c r.toNat := min'' c r.toNat hval0
      exact ⟨fun y hy => val''.2.1 y (hlower y hy),
        excludes_exit_min_excess (S := S_cut) (s := s) (kept := small'.neg)
          (wStar := w₀) (c₁ := c) (r₁ := r.toNat)
          hb_nat.2 val''.1 (fun y hy => hr_s y (Or.inr hy)) hexc_le hnear val''.2.2⟩
  -- Helper: assemble any non-bridge cut (`setCard S_cut.wall ≤ t + 1`).
  have supply_nonbridge : ∀ (sp : VTCutSpec a) (kMax : Nat),
      kMax ≤ 3 →
      setCard (evalVTCut D sp).wall ≤ t + 1 →
      (evalVTCut D sp).left c →
      Subset (supp s) (evalVTCut D sp).right →
      (∀ (S₀ : Sample n) (hsub0 : Subsample s S₀),
        ∃ (al : List (Fin n)) (posCands : List (Fin n)) (specs : List (VTCutSpec a)),
          let m := addVerts4t s S₀ hsub0 al
          al.Nodup ∧ al.length ≤ kMax ∧
          (∀ x ∈ al, (s.pos x ∨ s.neg x) ∧ ¬ (S₀.pos x ∨ S₀.neg x)) ∧
          (∀ x ∈ al, m.pos x → x ∈ posCands) ∧
          (∃ pred, posCands = (elems m.pos).filter pred) ∧
          sp ∈ specs ∧
          ((elems (addVerts4t s S₀ hsub0 al).neg).length ≤ t + kMax →
            ∀ cand ∈ buildBucketVT4t D (t + 1) (kMax - ((elems (addVerts4t s S₀ hsub0 al).neg).length - t))
              (elems (addVerts4t s S₀ hsub0 al).pos) posCands specs,
            cand ∈ buildCandsVT4t D (addVerts4t s S₀ hsub0 al))) →
      ∃ p : OriginVT4t D base,
        (∃ z, supp p.small z) ∧ Subsample s p.small ∧
        sampleSize p.small ≤ 4 * t ∧ (msgFn p).2.length ≤ b ∧
        ∀ p', msgFn p' = msgFn p → Realizes (Ball G p'.c (p'.r : Int)) s := by
    intro sp kMax hkMax_le hwall_le hl_c hr_s hanch
    let S_cut := evalVTCut D sp
    obtain ⟨O, f, oList, hO_wall, hfp, hlower, hupper, hU_card, hO_eq, hO_mem, _⟩ :=
      exit_positive_fibers_tight (S := S_cut) hb_nat hl_c (fun y hy => hr_s y (Or.inl hy))
    let U : VertexSet n := fun x => ∃ w, O w ∧ f w = x
    have hUs : Subset U s.pos := by rintro _ ⟨w, hw, rfl⟩; exact hfp w hw
    have hU_ne : ∃ u, U u := by
      obtain ⟨w, hwO, _⟩ := hlower x₀ hx₀
      exact ⟨f w, w, hwO, rfl⟩
    have hU_pos : 1 ≤ (elems U).length := by
      obtain ⟨u, hu⟩ := hU_ne
      cases h : elems U with
      | nil => have := (mem_elems U u).mpr hu; rw [h] at this; nomatch this
      | cons _ _ => simp
    have hU_le : (elems U).length ≤ t + 1 := Nat.le_trans hU_card hwall_le
    obtain ⟨g, hgn, hclose⟩ := exit_negatives S_cut s base
    let w₀ := (elems S_cut.wall).headD base
    let V' : VertexSet n := fun x => ∃ w, ExitNeeds S_cut s w ∧ w ≠ w₀ ∧ g w = x
    have hVs : Subset V' s.neg := by rintro _ ⟨w, hw, _, rfl⟩; exact hgn w hw
    have hV'_le : (elems V').length ≤ t := by
      cases hws : elems S_cut.wall with
      | nil =>
        have hnil : elems V' = [] := by
          cases hV : elems V' with
          | nil => rfl
          | cons x _ =>
            obtain ⟨w, ⟨k, y, _, hlv⟩, _, _⟩ := (mem_elems V' x).mp (hV ▸ List.mem_cons_self ..)
            have := (mem_elems S_cut.wall w).mpr hlv.1
            rw [hws] at this; nomatch this
        rw [hnil]; simp
      | cons wh wt =>
        have hw0_eq : w₀ = wh := by simp [w₀, hws]
        have hsub : ∀ x ∈ elems V', x ∈ wt.map g := by
          intro x hx
          obtain ⟨w, ⟨k, y, _, hlv⟩, hne, rfl⟩ := (mem_elems V' x).mp hx
          have hmem : w ∈ wh :: wt := hws ▸ (mem_elems S_cut.wall w).mpr hlv.1
          rcases List.mem_cons.mp hmem with rfl | hwt
          · exact False.elim (hne hw0_eq.symm)
          · exact List.mem_map.mpr ⟨w, hwt, rfl⟩
        have hcov := cover (nodup_elems V') hsub
        rw [List.length_map] at hcov
        have hwl : wt.length + 1 = setCard S_cut.wall := by
          change wt.length + 1 = (elems S_cut.wall).length; rw [hws]; simp
        have hwall_le' : setCard S_cut.wall ≤ t + 1 := hwall_le
        omega
    let S₀ : Sample n := ⟨U, V', fun y ⟨hp, hn⟩ => s.disjoint y ⟨hUs y hp, hVs y hn⟩⟩
    have hsub0 : Subsample s S₀ := ⟨hUs, hVs⟩
    obtain ⟨al, posCands, specs, hal_nd, hal_kMax, hal_in, hal_posC, ⟨pred, hpred⟩, hsp_in, hbuck_in⟩ :=
      hanch S₀ hsub0
    let m := addVerts4t s S₀ hsub0 al
    have hsub_m : Subsample s m := subsample_addVerts4t s S₀ hsub0 al
    obtain ⟨hP_len, hN_len, hpart, hsz_m⟩ := addVerts4t_counts s S₀ hsub0 al hal_nd hal_in
    let alPos := al.filter (fun x => decide (s.pos x))
    let alNeg := al.filter (fun x => decide (s.neg x))
    let P := elems m.pos
    change P.length = (elems U).length + alPos.length at hP_len
    change (elems m.neg).length = (elems V').length + alNeg.length at hN_len
    change alPos.length + alNeg.length = al.length at hpart
    change sampleSize m = P.length + (elems m.neg).length at hsz_m
    let outSub := P.filter (fun x => decide (x ∈ alPos))
    let uList := P.filter (fun x => decide (x ∉ outSub))
    have huList_iff : ∀ y, y ∈ uList ↔ U y := by
      intro y
      simp only [uList, outSub, P, alPos, m, addVerts4t, S₀, List.mem_filter, mem_elems, decide_eq_true_eq]
      constructor
      · rintro ⟨hyU | ⟨hya, hyp⟩, hnot⟩
        · exact hyU
        · exact False.elim (hnot ⟨Or.inr ⟨hya, hyp⟩, hya, hyp⟩)
      · intro hyU
        exact ⟨Or.inl hyU, fun ⟨_, hya, _⟩ => (hal_in y hya).2 (Or.inl hyU)⟩
    have hU_fun : (fun y => y ∈ uList) = U := funext fun y => propext (huList_iff y)
    have hout_len : outSub.length = alPos.length := by
      have h1 : outSub.length ≤ alPos.length :=
        cover ((nodup_elems m.pos).filter _) fun y hy => of_decide_eq_true (List.mem_filter.mp hy).2
      have h2 : alPos.length ≤ outSub.length :=
        cover (hal_nd.filter _) fun y hy =>
          List.mem_filter.mpr ⟨(mem_elems m.pos y).mpr (Or.inr ⟨(List.mem_filter.mp hy).1,
            of_decide_eq_true (List.mem_filter.mp hy).2⟩), decide_eq_true hy⟩
      omega
    have hout_pc : outSub = posCands.filter (fun x => decide (x ∈ alPos)) := by
      rw [hpred]
      exact filter_filter_eq_of_imp P _ _ fun x _ hx => by
        have hmem_ap := of_decide_eq_true hx
        have hmem_al := (List.mem_filter.mp hmem_ap).1
        have hxp : m.pos x := Or.inr ⟨hmem_al, of_decide_eq_true (List.mem_filter.mp hmem_ap).2⟩
        have hpc := hal_posC x hmem_al hxp
        rw [hpred] at hpc
        exact (List.mem_filter.mp hpc).2
    have hout_le_pc : outSub.length ≤ posCands.length := by
      rw [hout_pc]; exact List.length_filter_le _ _
    have hcfg_buck : CandVT4t.modeA sp uList oList ∈
        buildBucketVT4t D (t + 1) (kMax - ((elems m.neg).length - t)) P posCands specs := by
      unfold buildBucketVT4t
      rw [List.mem_flatMap]
      refine ⟨sp, hsp_in, ?_⟩
      rw [List.mem_flatMap]
      refine ⟨outSub.length, List.mem_range.mpr (by omega), ?_⟩
      have hcap_cond : 1 ≤ P.length - outSub.length ∧ P.length - outSub.length ≤ t + 1 := by omega
      rw [if_pos hcap_cond, List.mem_flatMap]
      refine ⟨outSub, ?_, ?_⟩
      · rw [hout_pc]; exact filter_mem_sublistsLen _ posCands
      · rw [List.mem_map]
        refine ⟨oList, ?_, rfl⟩
        change oList ∈ choices (exitHitFibers S_cut (fun y => y ∈ uList))
        rw [hU_fun]; exact hO_mem
    have hcfg_mem : CandVT4t.modeA sp uList oList ∈ buildCandsVT4t D m :=
      hbuck_in (by dsimp only [m] at hN_len ⊢; omega) _ hcfg_buck
    have hnear : ∀ w k y, w ≠ w₀ → s.neg y → exitLevel S_cut w k y →
        ∃ z, m.neg z ∧ exitLevel S_cut w k z := fun w k y hne hyn hlv =>
      ⟨g w, Or.inl ⟨w, ⟨k, y, hyn, hlv⟩, hne, rfl⟩, hclose w k y hyn hlv⟩
    exact finish_modeA sp m uList oList O U hsub_m huList_iff hO_eq
      hl_c hr_s hlower hupper hnear (by change 1 ≤ P.length; omega)
      (by change P.length ≤ 2 * t + 2; omega) (by change P.length + (elems m.neg).length ≤ 4 * t; omega)
      (by omega) hcfg_mem
  -- Dispatch via `locate_vt` on `Fs = sampleHomes D s`!
  rcases locate_vt D hbin hFs_ne (home D c) with
    ⟨hV, hleft, hright⟩ |
    ⟨rS, hV, hrS_none_s, hleft, hright⟩ |
    ⟨v, q, hFv, hq_par, hq_inact, hleft, hright⟩ |
    ⟨pLo, hV, _, hleft, hright⟩ |
    ⟨pHi, pLo, hedge, hleft, hright⟩ |
    ⟨pHi, pLo, hedge, hleft, hright⟩
  · -- Case 1: `.bag (home D c)`
    let v := home D c
    have hl_c : (evalVTCut D (.bag v)).left c := hleft.symm ▸ home_mem D c
    have hr_s : Subset (supp s) (evalVTCut D (.bag v)).right := fun y _ => hright y
    have hwall : setCard (evalVTCut D (.bag v)).wall ≤ t + 1 :=
      evalVTCut_wall_le_t_plus_1 D _ (fun _ _ h => by cases h)
    by_cases hFv : Fs v
    · exact supply_nonbridge (.bag v) 1 (by omega) hwall hl_c hr_s fun S₀ hsub0 => by
        obtain ⟨al, hnd, hlen, hin, hFm, hM⟩ := anchor_node_4t D hsub0 hFv
        let m := addVerts4t s S₀ hsub0 al
        let specs := [VTCutSpec.bag v, if vPar D.forest (sampleHomes D m) v = none then VTCutSpec.aboveRoot v else VTCutSpec.copyAbove v] ++
          ((childrenList D.forest v).filter (fun q => decide (¬ ActiveSub D.forest (sampleHomes D m) q))).map (fun q => VTCutSpec.child v q)
        refine ⟨al, M_at D m v, specs, hnd, hlen, hin, hM, ⟨_, rfl⟩,
          List.mem_append.mpr (Or.inl (List.mem_cons_self ..)), ?_⟩
        intro hN cand hcand
        unfold buildCandsVT4t
        simp only [List.mem_append]; left; left; left; left; left
        rw [if_pos (by omega), List.mem_flatMap]
        exact ⟨v, (mem_elems _ _).mpr hFm, hcand⟩
    · have hBr : VBrOnly D.forest Fs v := ⟨hV.resolve_left hFv, hFv⟩
      exact supply_nonbridge (.bag v) 2 (by omega) hwall hl_c hr_s fun S₀ hsub0 => by
        obtain ⟨al, hnd, hlen, hin, hBrm, hM⟩ := anchor_branch_4t D hsub0 hBr
        let m := addVerts4t s S₀ hsub0 al
        let specs := [VTCutSpec.bag v, if vPar D.forest (sampleHomes D m) v = none then VTCutSpec.aboveRoot v else VTCutSpec.copyAbove v]
        refine ⟨al, M_br D m v, specs, hnd, hlen, hin, hM, ⟨_, rfl⟩, List.mem_cons_self .., ?_⟩
        intro hN cand hcand
        unfold buildCandsVT4t
        simp only [List.mem_append]; left; left; left; left; right
        rw [if_pos (by omega), List.mem_flatMap]
        exact ⟨v, (mem_elems _ _).mpr hBrm, hcand⟩
  · -- Case 2: `.aboveRoot rS`
    have hl_c : (evalVTCut D (.aboveRoot rS)).left c := hleft c (home_mem D c)
    have hr_s : Subset (supp s) (evalVTCut D (.aboveRoot rS)).right :=
      fun y hy => hright (home D y) ⟨y, hy, rfl⟩ y (home_mem D y)
    have hwall : setCard (evalVTCut D (.aboveRoot rS)).wall ≤ t + 1 :=
      evalVTCut_wall_le_t_plus_1 D _ (fun _ _ h => by cases h)
    have hrS_none_m : ∀ (m : Sample n), Subsample s m → vPar D.forest (sampleHomes D m) rS = none := by
      intro m hm
      cases hp : vPar D.forest (sampleHomes D m) rS with
      | none => rfl
      | some p =>
        have hps := vPar_some hp
        have hVp : VTree D.forest Fs p := vTree_mono (sampleHomes_mono D hm) p hps.2.1
        exact False.elim (vPar_none hrS_none_s p hps.1 hVp)
    by_cases hFr : Fs rS
    · exact supply_nonbridge (.aboveRoot rS) 1 (by omega) hwall hl_c hr_s fun S₀ hsub0 => by
        obtain ⟨al, hnd, hlen, hin, hFm, hM⟩ := anchor_node_4t D hsub0 hFr
        let m := addVerts4t s S₀ hsub0 al
        have hnone := hrS_none_m m (subsample_addVerts4t s S₀ hsub0 al)
        let specs := [VTCutSpec.bag rS, if vPar D.forest (sampleHomes D m) rS = none then VTCutSpec.aboveRoot rS else VTCutSpec.copyAbove rS] ++
          ((childrenList D.forest rS).filter (fun q => decide (¬ ActiveSub D.forest (sampleHomes D m) q))).map (fun q => VTCutSpec.child rS q)
        have hsp_in : VTCutSpec.aboveRoot rS ∈ specs := by
          dsimp [specs]; rw [if_pos hnone]; simp
        refine ⟨al, M_at D m rS, specs, hnd, hlen, hin, hM, ⟨_, rfl⟩, hsp_in, ?_⟩
        intro hN cand hcand
        unfold buildCandsVT4t
        simp only [List.mem_append]; left; left; left; left; left
        rw [if_pos (by omega), List.mem_flatMap]
        exact ⟨rS, (mem_elems _ _).mpr hFm, hcand⟩
    · have hBr : VBrOnly D.forest Fs rS := ⟨hV.resolve_left hFr, hFr⟩
      exact supply_nonbridge (.aboveRoot rS) 2 (by omega) hwall hl_c hr_s fun S₀ hsub0 => by
        obtain ⟨al, hnd, hlen, hin, hBrm, hM⟩ := anchor_branch_4t D hsub0 hBr
        let m := addVerts4t s S₀ hsub0 al
        have hnone := hrS_none_m m (subsample_addVerts4t s S₀ hsub0 al)
        let specs := [VTCutSpec.bag rS, if vPar D.forest (sampleHomes D m) rS = none then VTCutSpec.aboveRoot rS else VTCutSpec.copyAbove rS]
        have hsp_in : VTCutSpec.aboveRoot rS ∈ specs := by
          dsimp [specs]; rw [if_pos hnone]; simp
        refine ⟨al, M_br D m rS, specs, hnd, hlen, hin, hM, ⟨_, rfl⟩, hsp_in, ?_⟩
        intro hN cand hcand
        unfold buildCandsVT4t
        simp only [List.mem_append]; left; left; left; left; right
        rw [if_pos (by omega), List.mem_flatMap]
        exact ⟨rS, (mem_elems _ _).mpr hBrm, hcand⟩
  · -- Case 3: `.child v q`
    have hl_c : (evalVTCut D (.child v q)).left c := hleft c (home_mem D c)
    have hr_s : Subset (supp s) (evalVTCut D (.child v q)).right :=
      fun y hy => hright (home D y) ⟨y, hy, rfl⟩ y (home_mem D y)
    have hwall : setCard (evalVTCut D (.child v q)).wall ≤ t + 1 :=
      evalVTCut_wall_le_t_plus_1 D _ (fun _ _ h => by cases h)
    exact supply_nonbridge (.child v q) 1 (by omega) hwall hl_c hr_s fun S₀ hsub0 => by
      obtain ⟨al, hnd, hlen, hin, hFm, hM⟩ := anchor_node_4t D hsub0 hFv
      let m := addVerts4t s S₀ hsub0 al
      have hq_inact_m : ¬ ActiveSub D.forest (sampleHomes D m) q := fun ⟨w, hw, hwi⟩ =>
        hq_inact ⟨w, sampleHomes_mono D (subsample_addVerts4t s S₀ hsub0 al) w hw, hwi⟩
      let specs := [VTCutSpec.bag v, if vPar D.forest (sampleHomes D m) v = none then VTCutSpec.aboveRoot v else VTCutSpec.copyAbove v] ++
        ((childrenList D.forest v).filter (fun q' => decide (¬ ActiveSub D.forest (sampleHomes D m) q'))).map (fun q' => VTCutSpec.child v q')
      have hsp_in : VTCutSpec.child v q ∈ specs := by
        dsimp [specs]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr
          ⟨q, List.mem_filter.mpr ⟨mem_childrenList.mpr hq_par, decide_eq_true hq_inact_m⟩, rfl⟩))
      refine ⟨al, M_at D m v, specs, hnd, hlen, hin, hM, ⟨_, rfl⟩, hsp_in, ?_⟩
      intro hN cand hcand
      unfold buildCandsVT4t
      simp only [List.mem_append]; left; left; left; left; left
      rw [if_pos (by omega), List.mem_flatMap]
      exact ⟨v, (mem_elems _ _).mpr hFm, hcand⟩
  · -- Case 4: `.copyAbove pLo`
    have hl_c : (evalVTCut D (.copyAbove pLo)).left c := hleft c (home_mem D c)
    have hr_s : Subset (supp s) (evalVTCut D (.copyAbove pLo)).right :=
      fun y hy => hright (home D y) ⟨y, hy, rfl⟩ y (home_mem D y)
    have hwall : setCard (evalVTCut D (.copyAbove pLo)).wall ≤ t + 1 :=
      evalVTCut_wall_le_t_plus_1 D _ (fun _ _ h => by cases h)
    by_cases hFlo : Fs pLo
    · exact supply_nonbridge (.copyAbove pLo) 1 (by omega) hwall hl_c hr_s fun S₀ hsub0 => by
        obtain ⟨al, hnd, hlen, hin, hFm, hM⟩ := anchor_node_4t D hsub0 hFlo
        let m := addVerts4t s S₀ hsub0 al
        by_cases hpar : vPar D.forest (sampleHomes D m) pLo = none
        · refine ⟨al, M_at D m pLo, [VTCutSpec.copyAbove pLo], hnd, hlen, hin, hM, ⟨_, rfl⟩,
            List.mem_cons_self .., ?_⟩
          intro hN cand hcand
          unfold buildCandsVT4t
          simp only [List.mem_append]; left; left; left; right
          rw [if_pos (by omega), List.mem_append]; left
          rw [List.mem_flatMap]
          exact ⟨pLo, List.mem_filter.mpr ⟨(mem_elems _ _).mpr hFm, decide_eq_true hpar⟩, hcand⟩
        · let specs := [VTCutSpec.bag pLo, if vPar D.forest (sampleHomes D m) pLo = none then VTCutSpec.aboveRoot pLo else VTCutSpec.copyAbove pLo] ++
            ((childrenList D.forest pLo).filter (fun q => decide (¬ ActiveSub D.forest (sampleHomes D m) q))).map (fun q => VTCutSpec.child pLo q)
          have hsp_in : VTCutSpec.copyAbove pLo ∈ specs := by
            dsimp [specs]; rw [if_neg hpar]; simp
          refine ⟨al, M_at D m pLo, specs, hnd, hlen, hin, hM, ⟨_, rfl⟩, hsp_in, ?_⟩
          intro hN cand hcand
          unfold buildCandsVT4t
          simp only [List.mem_append]; left; left; left; left; left
          rw [if_pos (by omega), List.mem_flatMap]
          exact ⟨pLo, (mem_elems _ _).mpr hFm, hcand⟩
    · have hBr : VBrOnly D.forest Fs pLo := ⟨hV.resolve_left hFlo, hFlo⟩
      exact supply_nonbridge (.copyAbove pLo) 2 (by omega) hwall hl_c hr_s fun S₀ hsub0 => by
        obtain ⟨al, hnd, hlen, hin, hBrm, hM⟩ := anchor_branch_4t D hsub0 hBr
        let m := addVerts4t s S₀ hsub0 al
        by_cases hpar : vPar D.forest (sampleHomes D m) pLo = none
        · refine ⟨al, M_br D m pLo, [VTCutSpec.copyAbove pLo], hnd, hlen, hin, hM, ⟨_, rfl⟩,
            List.mem_cons_self .., ?_⟩
          intro hN cand hcand
          unfold buildCandsVT4t
          simp only [List.mem_append]; left; left; left; right
          rw [if_pos (by omega), List.mem_append]; right
          rw [List.mem_flatMap]
          exact ⟨pLo, List.mem_filter.mpr ⟨(mem_elems _ _).mpr hBrm, decide_eq_true hpar⟩, hcand⟩
        · let specs := [VTCutSpec.bag pLo, if vPar D.forest (sampleHomes D m) pLo = none then VTCutSpec.aboveRoot pLo else VTCutSpec.copyAbove pLo]
          have hsp_in : VTCutSpec.copyAbove pLo ∈ specs := by
            dsimp [specs]; rw [if_neg hpar]; simp
          refine ⟨al, M_br D m pLo, specs, hnd, hlen, hin, hM, ⟨_, rfl⟩, hsp_in, ?_⟩
          intro hN cand hcand
          unfold buildCandsVT4t
          simp only [List.mem_append]; left; left; left; left; right
          rw [if_pos (by omega), List.mem_flatMap]
          exact ⟨pLo, (mem_elems _ _).mpr hBrm, hcand⟩
  · -- Case 5: `.copyBelow pHi pLo`
    have hl_c : (evalVTCut D (.copyBelow pHi pLo)).left c := hleft c (home_mem D c)
    have hr_s : Subset (supp s) (evalVTCut D (.copyBelow pHi pLo)).right :=
      fun y hy => hright (home D y) ⟨y, hy, rfl⟩ y (home_mem D y)
    have hwall : setCard (evalVTCut D (.copyBelow pHi pLo)).wall ≤ t + 1 :=
      evalVTCut_wall_le_t_plus_1 D _ (fun _ _ h => by cases h)
    exact supply_nonbridge (.copyBelow pHi pLo) 3 (Nat.le_refl 3) hwall hl_c hr_s fun S₀ hsub0 => by
      obtain ⟨al, _, hnd, hlen, hin, _, hedge_m, hM, _⟩ :=
        anchor_edge_4t_pair D hbin hsub0 hsub0 ⟨fun _ h => h, fun _ h => h⟩ hedge
      let m := addVerts4t s S₀ hsub0 al
      refine ⟨al, M_edge D m pHi pLo, [VTCutSpec.copyBelow pHi pLo], hnd, hlen, hin, hM, ⟨_, rfl⟩,
        List.mem_cons_self .., ?_⟩
      intro hN cand hcand
      unfold buildCandsVT4t
      simp only [List.mem_append]; left; left; right
      rw [if_pos (by omega), List.mem_flatMap]
      exact ⟨(pHi, pLo), hedge_m, hcand⟩
  · -- Case 6: `.bridge pHi pLo` — Mode A + 1-Anchor Absorption + 1-Gate `TightAt`!
    let S_cut := evalVTCut D (.bridge pHi pLo)
    have hl_c : S_cut.left c := hleft c (home_mem D c)
    have hr_s : Subset (supp s) S_cut.right :=
      fun y hy => hright (home D y) ⟨y, hy, rfl⟩ y (home_mem D y)
    have hwall_le : setCard S_cut.wall ≤ 2 * t := evalVTCut_bridge_wall_le_2t ht1 D pHi pLo
    obtain ⟨O, f, oList, hO_wall, hfp, hlower, hupper, hU_card, hO_eq, hO_mem, htight⟩ :=
      exit_positive_fibers_tight (S := S_cut) hb_nat hl_c (fun y hy => hr_s y (Or.inl hy))
    let U : VertexSet n := fun x => ∃ w, O w ∧ f w = x
    have hUs : Subset U s.pos := by rintro _ ⟨w, hw, rfl⟩; exact hfp w hw
    have hU_ne : ∃ u, U u := by
      obtain ⟨w, hwO, _⟩ := hlower x₀ hx₀
      exact ⟨f w, w, hwO, rfl⟩
    have hU_pos : 1 ≤ (elems U).length := by
      obtain ⟨u, hu⟩ := hU_ne
      cases h : elems U with
      | nil => have := (mem_elems U u).mpr hu; rw [h] at this; nomatch this
      | cons _ _ => simp
    have hU_le : (elems U).length ≤ 2 * t := Nat.le_trans hU_card hwall_le
    have hne_o : ∃ z, z ∈ oList := by
      obtain ⟨w, hwO, _⟩ := hlower x₀ hx₀
      exact ⟨w, by rw [hO_eq] at hwO; exact hwO⟩
    obtain ⟨c₁, r₁, zStar, hl₁, hball_sub₁, hcore₁, hcov₁, hzStar_in, hzStar_eq, _⟩ :=
      surrogate_shift S_cut O U oList hO_eq hO_wall
        (fun w hw => ⟨(htight w hw).1, f w, ⟨w, hw, rfl⟩, (htight w hw).2.1⟩)
        hne_o c r.toNat hl_c
        (fun w hw => by
          have hwO : O w := by rw [hO_eq]; exact hw
          exact ⟨(htight w hwO).2.2.1, (htight w hwO).2.2.2⟩)
    obtain ⟨g, hgn, hclose⟩ := exit_negatives S_cut s base
    let w₀ := (elems S_cut.wall).headD base
    let w₁ := ((elems S_cut.wall).filter (fun w => decide (w ≠ zStar))).headD base
    let VA : VertexSet n := fun x => ∃ w, ExitNeeds S_cut s w ∧ w ≠ w₀ ∧ g w = x
    let VT : VertexSet n := fun x => ∃ w, ExitNeeds S_cut s w ∧ w ≠ zStar ∧ w ≠ w₁ ∧ g w = x
    have hVAs : Subset VA s.neg := by rintro _ ⟨w, hw, _, rfl⟩; exact hgn w hw
    have hVTs : Subset VT s.neg := by rintro _ ⟨w, hw, _, _, rfl⟩; exact hgn w hw
    -- Key structural inclusion: `VT ⊆ VA` ALWAYS!
    have hVT_sub_VA : Subset VT VA := by
      rintro x ⟨w, hw, hne_z, hne_1, rfl⟩
      refine ⟨w, hw, ?_, rfl⟩
      by_cases hzw : zStar = w₀
      · exact hzw ▸ hne_z
      · -- `w₀` is the head of `elems S_cut.wall` and `w₀ ≠ zStar`, so `w₁ = w₀`!
        cases hws : elems S_cut.wall with
        | nil =>
          obtain ⟨k, y, _, hlv⟩ := hw
          have := (mem_elems S_cut.wall w).mpr hlv.1
          rw [hws] at this; nomatch this
        | cons wh wt =>
          have hw0_eq : w₀ = wh := by simp [w₀, hws]
          have hne_wh : wh ≠ zStar := fun heq => hzw (heq.symm.trans hw0_eq.symm)
          have hw1_eq : w₁ = wh := by simp [w₁, hws, hne_wh]
          rw [hw0_eq, ← hw1_eq]; exact hne_1
    have hVA_le : (elems VA).length ≤ 2 * t - 1 := by
      cases hws : elems S_cut.wall with
      | nil =>
        have hnil : elems VA = [] := by
          cases hV : elems VA with
          | nil => rfl
          | cons x _ =>
            obtain ⟨w, ⟨k, y, _, hlv⟩, _, _⟩ := (mem_elems VA x).mp (hV ▸ List.mem_cons_self ..)
            have := (mem_elems S_cut.wall w).mpr hlv.1
            rw [hws] at this; nomatch this
        rw [hnil]; simp
      | cons wh wt =>
        have hw0_eq : w₀ = wh := by simp [w₀, hws]
        have hsub : ∀ x ∈ elems VA, x ∈ wt.map g := by
          intro x hx
          obtain ⟨w, ⟨k, y, _, hlv⟩, hne, rfl⟩ := (mem_elems VA x).mp hx
          have hmem : w ∈ wh :: wt := hws ▸ (mem_elems S_cut.wall w).mpr hlv.1
          rcases List.mem_cons.mp hmem with rfl | hwt
          · exact False.elim (hne hw0_eq.symm)
          · exact List.mem_map.mpr ⟨w, hwt, rfl⟩
        have hcov := cover (nodup_elems VA) hsub
        rw [List.length_map] at hcov
        have hwl : wt.length + 1 = setCard S_cut.wall := by
          change wt.length + 1 = (elems S_cut.wall).length; rw [hws]; simp
        omega
    let S₀A : Sample n := ⟨U, VA, fun y ⟨hp, hn⟩ => s.disjoint y ⟨hUs y hp, hVAs y hn⟩⟩
    let S₀T : Sample n := ⟨U, VT, fun y ⟨hp, hn⟩ => s.disjoint y ⟨hUs y hp, hVTs y hn⟩⟩
    have hsubA : Subsample s S₀A := ⟨hUs, hVAs⟩
    have hsubT : Subsample s S₀T := ⟨hUs, hVTs⟩
    have hTA : Subsample S₀A S₀T := ⟨fun _ h => h, hVT_sub_VA⟩
    obtain ⟨alA, alT, halA_nd, halA_3, halA_in, halA_abs, hedge_mA, hMA,
            halT_nd, halT_3, halT_in, halT_abs, hedge_mT, hMT, hal_mono⟩ :=
      anchor_edge_4t_pair D hbin hsubA hsubT hTA hedge
    let mA := addVerts4t s S₀A hsubA alA
    have hsub_mA : Subsample s mA := subsample_addVerts4t s S₀A hsubA alA
    obtain ⟨hPA_len, hNA_len, hpartA, hsz_mA⟩ := addVerts4t_counts s S₀A hsubA alA halA_nd halA_in
    let alPosA := alA.filter (fun x => decide (s.pos x))
    let alNegA := alA.filter (fun x => decide (s.neg x))
    let PA := elems mA.pos
    change PA.length = (elems U).length + alPosA.length at hPA_len
    change (elems mA.neg).length = (elems VA).length + alNegA.length at hNA_len
    change alPosA.length + alNegA.length = alA.length at hpartA
    change sampleSize mA = PA.length + (elems mA.neg).length at hsz_mA
    -- Absorption bound on `alA.length` and `alT.length` whenever `(elems U).length = 2 * t`!
    have habs_both : (elems U).length = 2 * t → alA.length ≤ 2 ∧ alT.length ≤ 2 := by
      intro hfull
      have ⟨y₀, hy₀U, hy₀i⟩ := bridge_exit_absorb_witness ht D hedge hO_wall
        (fun w hw => ⟨f w, Or.inl (hfp w hw), rfl⟩)
        (fun w hw => ⟨exitMinLvl S_cut U w, (htight w hw).2.1⟩) hfull
      exact ⟨halA_abs ⟨y₀, Or.inl hy₀U, hy₀i⟩, halT_abs ⟨y₀, Or.inl hy₀U, hy₀i⟩⟩
    by_cases hA_ok : sampleSize mA ≤ 4 * t
    · -- Branch 6A: Mode A fits in `4 * t`!
      let outSubA := PA.filter (fun x => decide (x ∈ alPosA))
      let uListA := PA.filter (fun x => decide (x ∉ outSubA))
      have huListA_iff : ∀ y, y ∈ uListA ↔ U y := by
        intro y
        simp only [uListA, outSubA, PA, alPosA, mA, addVerts4t, S₀A, List.mem_filter, mem_elems, decide_eq_true_eq]
        constructor
        · rintro ⟨hyU | ⟨hya, hyp⟩, hnot⟩
          · exact hyU
          · exact False.elim (hnot ⟨Or.inr ⟨hya, hyp⟩, hya, hyp⟩)
        · intro hyU
          exact ⟨Or.inl hyU, fun ⟨_, hya, _⟩ => (halA_in y hya).2 (Or.inl hyU)⟩
      have hUA_fun : (fun y => y ∈ uListA) = U := funext fun y => propext (huListA_iff y)
      have houtA_len : outSubA.length = alPosA.length := by
        have h1 : outSubA.length ≤ alPosA.length :=
          cover ((nodup_elems mA.pos).filter _) fun y hy => of_decide_eq_true (List.mem_filter.mp hy).2
        have h2 : alPosA.length ≤ outSubA.length :=
          cover (halA_nd.filter _) fun y hy =>
            List.mem_filter.mpr ⟨(mem_elems mA.pos y).mpr (Or.inr ⟨(List.mem_filter.mp hy).1,
              of_decide_eq_true (List.mem_filter.mp hy).2⟩), decide_eq_true hy⟩
        omega
      have houtA_edge : outSubA = (M_edge D mA pHi pLo).filter (fun x => decide (x ∈ alPosA)) := by
        dsimp [outSubA, M_edge]
        exact filter_filter_eq_of_imp PA _ _ fun x _ hx => by
          have hmem_ap := of_decide_eq_true hx
          have hmem_al := (List.mem_filter.mp hmem_ap).1
          have hxp : mA.pos x := Or.inr ⟨hmem_al, of_decide_eq_true (List.mem_filter.mp hmem_ap).2⟩
          have hpc := hMA x hmem_al hxp
          dsimp [M_edge] at hpc
          exact (List.mem_filter.mp hpc).2
      have houtA_le_M : outSubA.length ≤ (M_edge D mA pHi pLo).length := by
        rw [houtA_edge]; exact List.length_filter_le _ _
      have hPA_le : PA.length ≤ 2 * t + 2 := by
        by_cases hfull : (elems U).length = 2 * t
        · have := (habs_both hfull).1; omega
        · omega
      have hcfg_mem : CandVT4t.modeA (.bridge pHi pLo) uListA oList ∈ buildCandsVT4t D mA := by
        unfold buildCandsVT4t
        simp only [List.mem_append]; left; right
        rw [if_pos (by omega), List.mem_flatMap]
        refine ⟨(pHi, pLo), hedge_mA, ?_⟩
        unfold buildBucketVT4t
        rw [List.mem_flatMap]
        refine ⟨.bridge pHi pLo, List.mem_cons_self .., ?_⟩
        rw [List.mem_flatMap]
        refine ⟨outSubA.length, List.mem_range.mpr (by dsimp only; omega), ?_⟩
        have hcap_cond : 1 ≤ PA.length - outSubA.length ∧ PA.length - outSubA.length ≤ 2 * t := by omega
        rw [if_pos hcap_cond, List.mem_flatMap]
        refine ⟨outSubA, ?_, ?_⟩
        · rw [houtA_edge]; exact filter_mem_sublistsLen _ (M_edge D mA pHi pLo)
        · rw [List.mem_map]
          refine ⟨oList, ?_, rfl⟩
          change oList ∈ choices (exitHitFibers S_cut (fun y => y ∈ uListA))
          rw [hUA_fun]; exact hO_mem
      have hnear : ∀ w k y, w ≠ w₀ → s.neg y → exitLevel S_cut w k y →
          ∃ z, mA.neg z ∧ exitLevel S_cut w k z := fun w k y hne hyn hlv =>
        ⟨g w, Or.inl ⟨w, ⟨k, y, hyn, hlv⟩, hne, rfl⟩, hclose w k y hyn hlv⟩
      exact finish_modeA (.bridge pHi pLo) mA uListA oList O U hsub_mA huListA_iff hO_eq
        hl_c hr_s hlower hupper hnear (by change 1 ≤ PA.length; omega) hPA_le
        (by change PA.length + (elems mA.neg).length ≤ 4 * t; omega) hA_ok hcfg_mem
    · -- Branch 6B: Mode A exceeded `4 * t` → switch to 1-Gate `TightAt` (`mT`, exact size `4 * t`)!
      have hU_ge : (elems U).length = 2 * t ∨ (elems U).length = 2 * t - 1 := by
        by_cases hfull : (elems U).length = 2 * t
        · exact Or.inl hfull
        · omega
      have hVA_eq : (elems VA).length = 2 * t - 1 := by
        rcases hU_ge with hfull | hpred
        · have := (habs_both hfull).1; omega
        · omega
      have hwall_eq : setCard S_cut.wall = 2 * t := by
        have hle_VA : (elems VA).length ≤ setCard S_cut.wall - 1 := by
          cases hws : elems S_cut.wall with
          | nil =>
            have hnil : elems VA = [] := by
              cases hV : elems VA with
              | nil => rfl
              | cons x _ =>
                obtain ⟨w, ⟨k, y, _, hlv⟩, _, _⟩ := (mem_elems VA x).mp (hV ▸ List.mem_cons_self ..)
                have := (mem_elems S_cut.wall w).mpr hlv.1
                rw [hws] at this; nomatch this
            rw [hnil]; simp
          | cons wh wt =>
            have hw0_eq : w₀ = wh := by simp [w₀, hws]
            have hsub : ∀ x ∈ elems VA, x ∈ wt.map g := by
              intro x hx
              obtain ⟨w, ⟨k, y, _, hlv⟩, hne, rfl⟩ := (mem_elems VA x).mp hx
              have hmem : w ∈ wh :: wt := hws ▸ (mem_elems S_cut.wall w).mpr hlv.1
              rcases List.mem_cons.mp hmem with rfl | hwt
              · exact False.elim (hne hw0_eq.symm)
              · exact List.mem_map.mpr ⟨w, hwt, rfl⟩
            have hcov := cover (nodup_elems VA) hsub
            rw [List.length_map] at hcov
            have hwl : wt.length + 1 = setCard S_cut.wall := by
              change wt.length + 1 = (elems S_cut.wall).length; rw [hws]; simp
            omega
        omega
      -- `w₁ ∈ S_cut.wall` and `w₁ ≠ zStar`, and `(elems VT).length = 2 * t - 2`!
      have hzStar_wall : S_cut.wall zStar := hO_wall zStar (by rw [hO_eq]; exact hzStar_in)
      have hw1_props : S_cut.wall w₁ ∧ w₁ ≠ zStar := by
        let filt := (elems S_cut.wall).filter (fun w => decide (w ≠ zStar))
        cases hf : filt with
        | nil =>
          have hsub : ∀ x ∈ elems S_cut.wall, x ∈ ([zStar] : List (Fin n)) := by
            intro x hx
            by_cases heq : x = zStar
            · simp [heq]
            · have : x ∈ filt := List.mem_filter.mpr ⟨hx, decide_eq_true heq⟩
              rw [hf] at this; nomatch this
          have hcov := cover (nodup_elems S_cut.wall) hsub
          change setCard S_cut.wall ≤ 1 at hcov
          omega
        | cons wh _ =>
          have hw1_eq : w₁ = wh := by dsimp [w₁]; change filt.headD base = wh; rw [hf]; rfl
          have hmem : wh ∈ filt := hf ▸ List.mem_cons_self ..
          have hmf := List.mem_filter.mp hmem
          rw [hw1_eq]
          exact ⟨(mem_elems S_cut.wall wh).mp hmf.1, of_decide_eq_true hmf.2⟩
      have hVT_le : (elems VT).length ≤ 2 * t - 2 := by
        let wsKeep := ((elems S_cut.wall).erase zStar).erase w₁
        have hsub : ∀ x ∈ elems VT, x ∈ wsKeep.map g := by
          intro x hx
          obtain ⟨w, ⟨k, y, _, hlv⟩, hnez, hne1, rfl⟩ := (mem_elems VT x).mp hx
          have hm0 : w ∈ elems S_cut.wall := (mem_elems S_cut.wall w).mpr hlv.1
          have hm1 : w ∈ (elems S_cut.wall).erase zStar := (List.mem_erase_of_ne hnez).mpr hm0
          have hm2 : w ∈ wsKeep := (List.mem_erase_of_ne hne1).mpr hm1
          exact List.mem_map.mpr ⟨w, hm2, rfl⟩
        have hcov := cover (nodup_elems VT) hsub
        rw [List.length_map] at hcov
        have hz_mem : zStar ∈ elems S_cut.wall := (mem_elems S_cut.wall zStar).mpr hzStar_wall
        have hw1_mem : w₁ ∈ (elems S_cut.wall).erase zStar :=
          (List.mem_erase_of_ne hw1_props.2).mpr ((mem_elems S_cut.wall w₁).mpr hw1_props.1)
        have hlen1 : ((elems S_cut.wall).erase zStar).length = (elems S_cut.wall).length - 1 :=
          List.length_erase_of_mem hz_mem
        have hlen2 : wsKeep.length = ((elems S_cut.wall).erase zStar).length - 1 :=
          List.length_erase_of_mem hw1_mem
        change (elems S_cut.wall).length = 2 * t at hwall_eq
        omega
      have hVA_le_VT1 : (elems VA).length ≤ (elems VT).length + 1 := by
        let wDrop := if zStar = w₀ then w₁ else zStar
        have hsub : ∀ x ∈ elems VA, x ∈ g wDrop :: elems VT := by
          intro x hx
          obtain ⟨w, hw, hne0, rfl⟩ := (mem_elems VA x).mp hx
          by_cases hzw : zStar = w₀
          · by_cases hw1 : w = w₁
            · subst hw1; simp [wDrop, hzw]
            · exact List.mem_cons_of_mem _ ((mem_elems VT _).mpr ⟨w, hw, hzw ▸ hne0, hw1, rfl⟩)
          · by_cases hwz : w = zStar
            · subst hwz; simp [wDrop, hzw]
            · have hw1_eq_w0 : w₁ = w₀ := by
                cases hws : elems S_cut.wall with
                | nil =>
                  obtain ⟨k, y, _, hlv⟩ := hw
                  have := (mem_elems S_cut.wall w).mpr hlv.1
                  rw [hws] at this; nomatch this
                | cons wh wt =>
                  have hw0_eq : w₀ = wh := by simp [w₀, hws]
                  have hne_wh : wh ≠ zStar := fun heq => hzw (heq.symm.trans hw0_eq.symm)
                  simp [w₁, hws, hne_wh, hw0_eq]
              exact List.mem_cons_of_mem _ ((mem_elems VT _).mpr ⟨w, hw, hwz, hw1_eq_w0 ▸ hne0, rfl⟩)
        have hcov := cover (nodup_elems VA) hsub
        simp only [List.length_cons] at hcov; exact hcov
      have hVT_eq : (elems VT).length = 2 * t - 2 := by omega
      let mT := addVerts4t s S₀T hsubT alT
      have hsub_mT : Subsample s mT := subsample_addVerts4t s S₀T hsubT alT
      obtain ⟨hPT_len, hNT_len, hpartT, hsz_mT⟩ := addVerts4t_counts s S₀T hsubT alT halT_nd halT_in
      let alPosT := alT.filter (fun x => decide (s.pos x))
      let alNegT := alT.filter (fun x => decide (s.neg x))
      let PT := elems mT.pos
      change PT.length = (elems U).length + alPosT.length at hPT_len
      change (elems mT.neg).length = (elems VT).length + alNegT.length at hNT_len
      change alPosT.length + alNegT.length = alT.length at hpartT
      change sampleSize mT = PT.length + (elems mT.neg).length at hsz_mT
      -- Exact size `mT` = `4 * t` in BOTH subcases (`|U| = 2t, alT.length = 2` and `|U| = 2t - 1, alT.length = 3`)!
      have hsz_T_eq : (elems mT.pos).length + (elems mT.neg).length = 4 * t := by
        change PT.length + (elems mT.neg).length = 4 * t
        rcases hU_ge with hfull | hpred
        · have ⟨hA2, hT2⟩ := habs_both hfull; omega
        · omega
      have hPT_le : (elems mT.pos).length ≤ 2 * t + 2 := by
        rcases hU_ge with hfull | hpred
        · have ⟨_, hT2⟩ := habs_both hfull; omega
        · omega
      let outSubT := PT.filter (fun x => decide (x ∈ alPosT))
      let uListT := PT.filter (fun x => decide (x ∉ outSubT))
      have huListT_iff : ∀ y, y ∈ uListT ↔ U y := by
        intro y
        simp only [uListT, outSubT, PT, alPosT, mT, addVerts4t, S₀T, List.mem_filter, mem_elems, decide_eq_true_eq]
        constructor
        · rintro ⟨hyU | ⟨hya, hyp⟩, hnot⟩
          · exact hyU
          · exact False.elim (hnot ⟨Or.inr ⟨hya, hyp⟩, hya, hyp⟩)
        · intro hyU
          exact ⟨Or.inl hyU, fun ⟨_, hya, _⟩ => (halT_in y hya).2 (Or.inl hyU)⟩
      have hUT_fun : (fun y => y ∈ uListT) = U := funext fun y => propext (huListT_iff y)
      have houtT_len : outSubT.length = alPosT.length := by
        have h1 : outSubT.length ≤ alPosT.length :=
          cover ((nodup_elems mT.pos).filter _) fun y hy => of_decide_eq_true (List.mem_filter.mp hy).2
        have h2 : alPosT.length ≤ outSubT.length :=
          cover (halT_nd.filter _) fun y hy =>
            List.mem_filter.mpr ⟨(mem_elems mT.pos y).mpr (Or.inr ⟨(List.mem_filter.mp hy).1,
              of_decide_eq_true (List.mem_filter.mp hy).2⟩), decide_eq_true hy⟩
        omega
      have houtT_edge : outSubT = (M_edge D mT pHi pLo).filter (fun x => decide (x ∈ alPosT)) := by
        dsimp [outSubT, M_edge]
        exact filter_filter_eq_of_imp PT _ _ fun x _ hx => by
          have hmem_ap := of_decide_eq_true hx
          have hmem_al := (List.mem_filter.mp hmem_ap).1
          have hxp : mT.pos x := Or.inr ⟨hmem_al, of_decide_eq_true (List.mem_filter.mp hmem_ap).2⟩
          have hpc := hMT x hmem_al hxp
          dsimp [M_edge] at hpc
          exact (List.mem_filter.mp hpc).2
      let cfgT := CandVT4t.tight pHi pLo uListT oList zStar
      have hcfgT_mem : cfgT ∈ buildCandsVT4t D mT := by
        unfold buildCandsVT4t
        simp only [List.mem_append]; right
        rw [if_pos hsz_T_eq, List.mem_append]
        rcases hU_ge with hfull | hpred
        · left
          rw [if_pos (by omega : 2 * t ≤ PT.length ∧ PT.length ≤ 2 * t + 2), List.mem_flatMap]
          refine ⟨(pHi, pLo), hedge_mT, ?_⟩
          rw [List.mem_flatMap]
          have hlen_eq : outSubT.length = PT.length - 2 * t := by omega
          refine ⟨outSubT, ?_, ?_⟩
          · rw [← hlen_eq, houtT_edge]; exact filter_mem_sublistsLen _ (M_edge D mT pHi pLo)
          · rw [List.mem_flatMap]
            refine ⟨oList, ?_, List.mem_map.mpr ⟨zStar, hzStar_in, rfl⟩⟩
            change oList ∈ choices (exitHitFibers S_cut (fun y => y ∈ uListT))
            rw [hUT_fun]; exact hO_mem
        · right
          rw [if_pos (by omega : 2 * t - 1 ≤ PT.length ∧ PT.length ≤ 2 * t + 2), List.mem_flatMap]
          refine ⟨(pHi, pLo), hedge_mT, ?_⟩
          rw [List.mem_flatMap]
          have hlen_eq : outSubT.length = PT.length - (2 * t - 1) := by omega
          refine ⟨outSubT, ?_, ?_⟩
          · rw [← hlen_eq, houtT_edge]; exact filter_mem_sublistsLen _ (M_edge D mT pHi pLo)
          · rw [List.mem_flatMap]
            refine ⟨oList, ?_, List.mem_map.mpr ⟨zStar, hzStar_in, rfl⟩⟩
            change oList ∈ choices (exitHitFibers S_cut (fun y => y ∈ uListT))
            rw [hUT_fun]; exact hO_mem
      have havoid₁ : ∀ x, s.neg x → ¬ Ball G c₁ (r₁ : Int) x :=
        fun x hx hhit => hb_nat.2 x hx (hball_sub₁ x hhit)
      have htight_zStar : ExitTightSlack S_cut U zStar 0 c₁ r₁ := by
        intro i hi
        have hd := (dist_spec ⟨i, hi⟩).2 i hi
        omega
      have hval₁ : ValidCfgVT4t D mT cfgT c₁ r₁ := by
        dsimp [ValidCfgVT4t, cfgT]
        rw [hUT_fun, ← hO_eq]
        exact ⟨hl₁, hcore₁, fun y hy => havoid₁ y (hsub_mT.2 y hy), htight_zStar⟩
      have hex_sc : ∃ sc, ∃ c' r', ValidCfgVT4t D mT cfgT c' r' ∧
          excess1 G (cfgWStarVT4t D base cfgT) c' r' = sc := ⟨_, c₁, r₁, hval₁, rfl⟩
      obtain ⟨sc, ⟨c', r', hval', hsc'⟩, hmin⟩ := nat_least hex_sc
      have hmin' : ∀ c'' r'', ValidCfgVT4t D mT cfgT c'' r'' →
          excess1 G (cfgWStarVT4t D base cfgT) c' r' ≤ excess1 G (cfgWStarVT4t D base cfgT) c'' r'' :=
        fun c'' r'' hv => hsc'.symm ▸ hmin _ ⟨c'', r'', hv, rfl⟩
      have hp1T : 1 ≤ PT.length := by omega
      have htotT : PT.length + (elems mT.neg).length ≤ 4 * t := by omega
      let origT : OriginVT4t D base := ⟨mT, cfgT, hcfgT_mem, hp1T, hPT_le, htotT, c', r', hval', hmin'⟩
      have hlen_cands : (buildCandsVT4t D mT).length ≤ 2 ^ (b + 1) - 1 :=
        Nat.le_trans
          (Nat.le_trans (buildCandsVT4t_length_le ht D hbin mT hp1T)
            (vt4tStateBound_le_maxStatesVT4t t hp1T hPT_le htotT))
          (le_two_pow_varBits_sub_one _)
      have hne_mT : ∃ z, supp mT z := by
        cases hP : PT with
        | nil => rw [hP] at hp1T; simp at hp1T
        | cons z _ =>
          have hz : z ∈ elems mT.pos := by change z ∈ PT; rw [hP]; exact List.mem_cons_self ..
          exact ⟨z, Or.inl ((mem_elems mT.pos z).mp hz)⟩
      refine ⟨origT, hne_mT, hsub_mT, (by change sampleSize mT ≤ 4 * t; omega), encodeVarIdx_length_le hlen_cands hcfgT_mem, ?_⟩
      intro orig' heq_msg
      obtain ⟨heq_m, heq_bits⟩ := Prod.mk.inj heq_msg
      cases orig' with
      | mk small' cfg' mem' hp1' hp2' htot' c'' r'' val'' min'' =>
        dsimp [msgFn, origT] at heq_m heq_bits
        subst heq_m
        have hcfg_eq : cfg' = cfgT := encodeVarIdx_inj mem' hcfgT_mem heq_bits
        subst hcfg_eq
        dsimp [ValidCfgVT4t, cfgT] at val''
        rw [hUT_fun, ← hO_eq] at val''
        have hexc_le : excess1 G w₁ c'' r'' ≤ excess1 G w₁ c₁ r₁ := min'' c₁ r₁ hval₁
        have hnearT : ∀ w k y, w ≠ zStar → w ≠ zStar → w ≠ w₁ →
            s.neg y → exitLevel S_cut w k y → ∃ z, mT.neg z ∧ exitLevel S_cut w k z :=
          fun w k y hnez _ hne1 hyn hlv =>
            ⟨g w, Or.inl ⟨w, ⟨k, y, hyn, hlv⟩, hnez, hne1, rfl⟩, hclose w k y hyn hlv⟩
        exact ⟨fun y hy => val''.2.1 y (hlower y hy),
          excludes_exit_two_slack_and_min_excess (S := S_cut) (s := s) (U := U) (kept := mT.neg)
            (z₁ := zStar) (z₂ := zStar) (wStar := w₁) (c₁ := c₁) (δ₂ := 0) (r₁ := r₁) (r' := r'')
            havoid₁ (hcov₁ zStar hzStar_in).1 hzStar_eq (hcov₁ zStar hzStar_in).1 (by omega)
            val''.1 (fun y hy => hr_s y (Or.inr hy)) val''.2.2.2 val''.2.2.2 hexc_le hnearT val''.2.2.1⟩

/-! ### Sharp Proper Compression Corollaries (`t = 2, 3, 4, 5` and Uniform `5(t + 1)` for `t ≤ 3`) -/

/-- **Sharp Proper Compression for Treewidth `t = 2`**: `HasProperCompression G 15`
    (`k = 8, b = 7`, down from `18` in `Improved6`!). -/
theorem proper_compression_width_two {n : Nat} (hn : 1 ≤ n)
    (G : Graph n) (tw : TreewidthAtMost G 2) :
    HasProperCompression G 15 := by
  have hb : varBits (maxStatesVT4t 2) ≤ 7 := varBits_le_of_le (maxStatesVT4t_le_of_check chkVT4t_2)
  exact ⟨8, varBits (maxStatesVT4t 2), by omega, proper_point_budget_vt_4t (by decide) hn G tw⟩

/-- **Sharp Proper Compression for Treewidth `t = 3`**: `HasProperCompression G 20`
    (`k = 12, b = 8`, down from `24` in `Improved6`!). -/
theorem proper_compression_width_three {n : Nat} (hn : 1 ≤ n)
    (G : Graph n) (tw : TreewidthAtMost G 3) :
    HasProperCompression G 20 := by
  have hb : varBits (maxStatesVT4t 3) ≤ 8 := varBits_le_of_le (maxStatesVT4t_le_of_check chkVT4t_3)
  exact ⟨12, varBits (maxStatesVT4t 3), by omega, proper_point_budget_vt_4t (by decide) hn G tw⟩

/-- **Sharp Proper Compression for Treewidth `t = 4`**: `HasProperCompression G 26`
    (`k = 16, b = 10`, down from `29` in `Improved6`!). -/
theorem proper_compression_width_four {n : Nat} (hn : 1 ≤ n)
    (G : Graph n) (tw : TreewidthAtMost G 4) :
    HasProperCompression G 26 := by
  have hb : varBits (maxStatesVT4t 4) ≤ 10 := varBits_le_of_le (maxStatesVT4t_le_of_check chkVT4t_4)
  exact ⟨16, varBits (maxStatesVT4t 4), by omega, proper_point_budget_vt_4t (by decide) hn G tw⟩

/-- **Sharp Proper Compression for Treewidth `t = 5`**: `HasProperCompression G 31`
    (`k = 20, b = 11`, down from `34` in `Improved6`!). -/
theorem proper_compression_width_five {n : Nat} (hn : 1 ≤ n)
    (G : Graph n) (tw : TreewidthAtMost G 5) :
    HasProperCompression G 31 := by
  have hb : varBits (maxStatesVT4t 5) ≤ 11 := varBits_le_of_le (maxStatesVT4t_le_of_check chkVT4t_5)
  exact ⟨20, varBits (maxStatesVT4t 5), by omega, proper_point_budget_vt_4t (by decide) hn G tw⟩

/-- **Uniform `5(t + 1)` Proper Graph-Ball Sample Compression for all `t ≤ 3`**:
    - `t = 0`: `1 + 0 = 1 ≤ 5`
    - `t = 1`: `2 + 0 = 2 ≤ 10` (`ForestExact2`)
    - `t = 2`: `8 + 7 = 15 = 5(3)` (`proper_compression_width_two`)
    - `t = 3`: `12 + 8 = 20 = 5(4)` (`proper_compression_width_three`) -/
theorem proper_compression_5_le_3 {n t : Nat} (ht : t ≤ 3) (hn : 1 ≤ n)
    (G : Graph n) (tw : TreewidthAtMost G t) :
    HasProperCompression G (5 * (t + 1)) := by
  let base : Fin n := ⟨0, hn⟩
  match t with
  | 0 =>
    obtain ⟨C⟩ := width_zero base tw
    exact ⟨1, 0, by decide, ⟨C⟩⟩
  | 1 =>
    obtain ⟨C⟩ := ForestExact2.width_one_exact_2_0 hn G tw
    exact ⟨2, 0, by decide, ⟨C⟩⟩
  | 2 => exact proper_compression_width_two hn G tw
  | 3 => exact proper_compression_width_three hn G tw
  | _ + 4 => omega

end ProperVT4t



end Research.Compact.Improved5AndImproper4

#print axioms Research.Compact.Improved5AndImproper4.varWord_inj
#print axioms Research.Compact.Improved5AndImproper4.varWord_length_le
#print axioms Research.Compact.Improved5AndImproper4.bridge_exit_absorb_witness
#print axioms Research.Compact.Improved5AndImproper4.improper_point_budget_vt_2t_plus_2
#print axioms Research.Compact.Improved5AndImproper4.improper_compression_4_all
#print axioms Research.Compact.Improved5AndImproper4.proper_point_budget_vt_4t
#print axioms Research.Compact.Improved5AndImproper4.proper_compression_width_two
#print axioms Research.Compact.Improved5AndImproper4.proper_compression_width_three
#print axioms Research.Compact.Improved5AndImproper4.proper_compression_width_four
#print axioms Research.Compact.Improved5AndImproper4.proper_compression_width_five
#print axioms Research.Compact.Improved5AndImproper4.proper_compression_5_le_3
