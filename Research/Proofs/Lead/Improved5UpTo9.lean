import Research.Definitions
import Research.Proofs.Lead.Improved6
import Research.Proofs.Lead.Sub4tProper
import Research.Proofs.Lead.Improved5AndImproper4
import Research.Proofs.Lead.ForestExact2

/-!
# Uniform `5(t + 1)` Proper Graph-Ball Sample Compression for All `t ≤ 9`

This module pushes the `K = 5` proper graph-ball sample compression frontier from `t ≤ 3`
(`Improved5AndImproper4.lean`) all the way to **`t ≤ 9`** by combining:

1. **Sub-`4t` Proper Point Budget (`k = 4t - 1`) on Binary Virtual Trees**:
   Combining `Sub4tProper`'s 3-gate negative exclusion (`z₁` tight, `z₂` tight/1-slack, and `w₂`
   canonical min-excess gate) with `Improved5AndImproper4`'s binary virtual-tree locator and
   variable-length bitstrings (`varWord`/`varBits`, packing `2^(b+1) - 1` states into `≤ b` bits).

2. **Generalized `|U| ≥ t + 1` 1-Anchor Absorption (`bridge_exit_absorb_witness_ge`)**:
   On any non-degenerate bridge edge `(pHi, pLo) ∈ vEdges D.forest Fs` (`D.bags pHi ≠ D.bags pLo`),
   whenever `|U| ≥ t + 1`, the exit witness set `U` cannot be contained in `W_hi` (`|W_hi| ≤ t`),
   so some `x₀ ∈ O ∩ W_lo` exits into `Sub(pLo)`. This drops external anchors from `≤ 3` to `≤ 2`
   for BOTH `|U| = 2t` AND `|U| = 2t - 1`, eliminating `|U| = 2t - 1` from 2-gate Mode B (`tight2`).

3. **Strict `(M_lo_strict, M_hi_strict)` Endpoint Anchor Decomposition**:
   When `tight2` fires (`|U| = 2t`, `|VT2| = 2t - 3`, `|al| = 2`), the two anchors split cleanly
   into a lower anchor `a_lo ∈ M_lo_strict` (`∑_e |M_lo_strict e| ≤ |Q|`) and an upper anchor
   `a_hi ∈ M_hi_strict` (`|M_hi_strict e| ≤ 1`, `∑_e |M_hi_strict e| ≤ |Q|`), keeping `maxStatesVT4tM1 t`
   within `2^(b+1) - 1` for every `t ∈ {2..9}` and yielding `HasProperCompression G (5 * (t + 1))`
   for all `t ≤ 9`, plus the asymptotic variable-length bound `proper_compression_sub_506`.
-/

namespace Research.Compact.Improved5UpTo9

open Research Lead A0031 Nested UniqueHit PathAdhesion Improved8 Improved7 Improved6
  Sub4tProper LowerBound Improved5AndImproper4

/-! ## Section 1: Sample Color Flip, Generalized Absorption, and Bridge Endpoint Walls -/

section ColorFlipAndAbsorption

/-- Swap positive and negative labels of a sample `m`, preserving `supp` and `sampleHomes`. -/
def flipSample {n : Nat} (m : Sample n) : Sample n where
  pos := m.neg
  neg := m.pos
  disjoint := fun x ⟨hn, hp⟩ => m.disjoint x ⟨hp, hn⟩

/-- Collapse all support points of `m` into positive labels, preserving `supp` and `sampleHomes`. -/
def allPosSample {n : Nat} (m : Sample n) : Sample n where
  pos := fun x => m.pos x ∨ m.neg x
  neg := fun _ => False
  disjoint := fun _ h => h.2

@[simp] theorem flipSample_pos {n : Nat} (m : Sample n) : (flipSample m).pos = m.neg := rfl
@[simp] theorem flipSample_neg {n : Nat} (m : Sample n) : (flipSample m).neg = m.pos := rfl

theorem sampleHomes_flipSample {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (m : Sample n) :
    sampleHomes D (flipSample m) = sampleHomes D m := by
  funext i; apply propext
  constructor
  · rintro ⟨x, h, hx⟩; exact ⟨x, h.symm, hx⟩
  · rintro ⟨x, h, hx⟩; exact ⟨x, h.symm, hx⟩

theorem sampleHomes_allPosSample {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (m : Sample n) :
    sampleHomes D (allPosSample m) = sampleHomes D m := by
  funext i; apply propext
  constructor
  · rintro ⟨x, h | h, hx⟩
    · exact ⟨x, h, hx⟩
    · exact False.elim h
  · rintro ⟨x, h, hx⟩; exact ⟨x, Or.inl h, hx⟩

private theorem path_crosses_u9 {a : Nat} {T : Graph a} {R : Fin a → Prop}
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

private theorem bag_crosses_edge_u9 {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {p q i j : Fin a}
    (hpq : ParentStep D.forest p q) (hi : InSubtree D.forest q i) (hj : ¬ InSubtree D.forest q j)
    {x : Fin n} (hxi : D.bags i x) (hxj : D.bags j x) :
    D.bags p x ∧ D.bags q x := by
  obtain ⟨k, hk⟩ := D.occurrences_connected x i j hxi hxj
  obtain ⟨u, w, huw, hqu, hqw⟩ := path_crosses_u9 hk hi hj
  rcases huw.1 with hpar | hpar
  · exact False.elim (hqw (inSubtree_trans hqu (inSubtree_of_parent hpar)))
  · rcases hqu with rfl | hs
    · change D.forest.parent q = some w at hpar
      change D.forest.parent q = some p at hpq
      rw [hpq] at hpar; injection hpar with heq; subst heq
      exact ⟨huw.2.2, huw.2.1⟩
    · exact False.elim (hqw (strictAncestor_parent_cases hs hpar))

private theorem exit_path_stays_in_qHi'_u9 {n t a : Nat} {G : Graph n}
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
    exact hx₀_nwhi (bag_crosses_edge_u9 D hpq (Or.inr hqlo) hnj hx₀_lo hj)
  have hall_lo : ∀ v : Fin n, ¬ S.left v → (∃ i, InSubtree D.forest pLo' i ∧ D.bags i v) →
      ∀ j, D.bags j v → InSubtree D.forest pLo' j := by
    intro v hnl ⟨i, hi, hvi⟩ j hvj
    refine Classical.byContradiction fun hnj => ?_
    obtain ⟨m, hm⟩ := D.occurrences_connected v i j hvi hvj
    obtain ⟨u, w, huw, hiu, hlw⟩ := path_crosses_u9 hm hi hnj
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

/-- Every wall vertex of a non-degenerate bridge cut `evalVTCut D (.bridge pHi pLo)` lies in
    `D.bags pHi ∪ D.bags pLo`. -/
theorem bridge_wall_sub_endpoints {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {pHi pLo : Fin a}
    (hstr : StrictAncestor D.forest pHi pLo) (hne_bags : D.bags pHi ≠ D.bags pLo) :
    ∀ x, (evalVTCut D (.bridge pHi pLo)).wall x → D.bags pHi x ∨ D.bags pLo x := by
  classical
  let pHi' := botSameBag D pHi pLo
  let qHi' := Improved6.stepToward D.forest pHi' pLo
  let pLo' := topSameBag D pLo
  have hb := botSameBag_spec D hstr hne_bags
  have ht_top := topSameBag_spec D pLo
  have hqHi' := Improved6.stepToward_spec hb.2.1
  let R : Fin a → Prop := fun i => InSubtree D.forest qHi' i ∧ ¬ InSubtree D.forest pLo' i
  have hS_eq : evalVTCut D (.bridge pHi pLo) = regionCut D R := by
    dsimp [evalVTCut, R, pHi', qHi', pLo']
    rw [if_pos hstr, if_pos hne_bags]
  intro x hx
  rw [hS_eq] at hx
  have hsub := regionCut_wall_sub D R (fun y => D.bags pHi' y ∨ D.bags pLo' y) (by
    intro u w hadj hRu hRw y huy hwy
    rcases hadj with hp | hp
    · have hw1 := inSubtree_trans hRu.1 (inSubtree_of_parent hp)
      have hw2 := Classical.byContradiction fun hn => hRw ⟨hw1, hn⟩
      rcases hw2 with rfl | hs
      · exact Or.inr hwy
      · exact False.elim (hRu.2 (strictAncestor_parent_cases hs hp))
    · rcases hRu.1 with rfl | hs
      · change D.forest.parent qHi' = some w at hp
        have hpar' : D.forest.parent qHi' = some pHi' := hqHi'.1
        rw [hpar'] at hp; injection hp with heq; subst heq
        exact Or.inl hwy
      · have hw1 := strictAncestor_parent_cases hs hp
        have hw2 : ¬ InSubtree D.forest pLo' w :=
          fun h' => hRu.2 (inSubtree_trans h' (inSubtree_of_parent hp))
        exact False.elim (hRw ⟨hw1, hw2⟩)) x hx
  rcases hsub with h1 | h2
  · exact Or.inl (hb.2.2.1 ▸ h1)
  · exact Or.inr (ht_top.2.1 ▸ h2)

/-- **Generalized `|U| ≥ t + 1` 1-Anchor Absorption**:
    On any non-degenerate bridge edge `(pHi, pLo) ∈ vEdges D.forest Fs` (`D.bags pHi ≠ D.bags pLo`),
    whenever `|U| ≥ t + 1`, some `x₀ ∈ O ∩ W_lo` exits into `Sub(pLo)`, producing a witness
    `y₀ ∈ U` with `InSubtree D.forest pLo (home D y₀)`. -/
theorem bridge_exit_absorb_witness_ge {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {Fs : VertexSet a} {pHi pLo : Fin a}
    (hedge : (pHi, pLo) ∈ vEdges D.forest Fs)
    (hne_bags : D.bags pHi ≠ D.bags pLo)
    {O : VertexSet n} {f : Fin n → Fin n}
    (hO_wall : Subset O (evalVTCut D (.bridge pHi pLo)).wall)
    (hf_F : ∀ w, O w → Fs (home D (f w)))
    (hf_ex : ∀ w, O w → ∃ k, exitLevel (evalVTCut D (.bridge pHi pLo)) w k (f w))
    (hU_ge : t + 1 ≤ (elems (fun x => ∃ w, O w ∧ f w = x)).length) :
    ∃ y₀, (∃ w, O w ∧ f w = y₀) ∧ InSubtree D.forest pLo (home D y₀) := by
  classical
  let S := evalVTCut D (.bridge pHi pLo)
  let U : VertexSet n := fun x => ∃ w, O w ∧ f w = x
  have hU_ge' : t + 1 ≤ (elems U).length := hU_ge
  have hv := mem_vEdges.mp hedge
  have hstr : StrictAncestor D.forest pHi pLo := (vPar_some hv.2).1
  have hU_le_O : (elems U).length ≤ setCard O := by
    have hsub : ∀ x ∈ elems U, x ∈ (elems O).map f := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := (mem_elems U x).mp hx
      exact List.mem_map.mpr ⟨w, (mem_elems O w).mpr hw, rfl⟩
    have hcov := cover (nodup_elems U) hsub
    rw [List.length_map] at hcov
    exact hcov
  let pHi' := botSameBag D pHi pLo
  let qHi' := Improved6.stepToward D.forest pHi' pLo
  let pLo' := topSameBag D pLo
  have hb := botSameBag_spec D hstr hne_bags
  have ht_top := topSameBag_spec D pLo
  have hpLo'_strict : StrictAncestor D.forest pHi' pLo' :=
    topSameBag_below_ne D hb.2.1 (hb.2.2.1.symm ▸ hne_bags)
  let qLo' := (strictAncestor_exists_parent hpLo'_strict).choose
  have hqHi' := Improved6.stepToward_spec hb.2.1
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
  have hex_x₀ : ∃ x₀, O x₀ ∧ ¬ W_hi x₀ := by
    refine Classical.byContradiction fun hno => ?_
    have hsub1 : Subset O W_hi := fun x hx => Classical.byContradiction fun hn => hno ⟨x, hx, hn⟩
    have := setCard_mono hsub1
    omega
  obtain ⟨x₀, hx₀_O, hx₀_nwhi⟩ := hex_x₀
  have hx₀_wall : S.wall x₀ := hO_wall x₀ hx₀_O
  have hx₀_wlo : W_lo x₀ := (hsub_W x₀ hx₀_wall).resolve_left hx₀_nwhi
  have hqHi'_pLo' : InSubtree D.forest qHi' pLo' := by
    have h1 := Improved6.stepToward_spec hpLo'_strict
    have hqeq : Improved6.stepToward D.forest pHi' pLo' = qHi' :=
      Improved6.stepToward_unique hb.2.1 h1.1 (inSubtree_trans h1.2 ht_top.1)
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
    exit_path_stays_in_qHi'_u9 D hqHi'.1 hqHi'_strict_pLo' hx₀_wlo.1 hx₀_nwhi (k - 1) (f x₀) hpath
  have hstep_qHi' : InSubtree D.forest (Improved6.stepToward D.forest pHi pLo) qHi' := by
    have h1 : StrictAncestor D.forest pHi qHi' := by
      rcases hb.1 with heq | hs
      · rw [heq]; exact StrictAncestor.parent hqHi'.1
      · exact StrictAncestor.trans hs (StrictAncestor.parent hqHi'.1)
    obtain ⟨q', hq'p, hq'i⟩ := strictAncestor_exists_child h1
    have hq'lo : InSubtree D.forest q' pLo := inSubtree_trans hq'i hqHi'.2
    have hqeq : q' = Improved6.stepToward D.forest pHi pLo := Improved6.stepToward_unique hstr hq'p hq'lo
    exact hqeq ▸ hq'i
  have hhome_pLo : InSubtree D.forest pLo (home D (f x₀)) :=
    vEdge_active_in_step_below_pLo D hedge (hf_F x₀ hx₀_O) (inSubtree_trans hstep_qHi' hhome_qHi')
  exact ⟨f x₀, ⟨x₀, hx₀_O, rfl⟩, hhome_pLo⟩

end ColorFlipAndAbsorption

/-! ## Section 2: Strict `(M_lo_strict, M_hi_strict)` Endpoint Anchors & Exact Sum Bounds -/

section StrictEndpointAnchors

open Classical in
/-- Strict lower-endpoint positive anchor candidates for `pLo` (when `S₀` already meets `Sub(pLo)`). -/
noncomputable def M_lo_strict {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (m : Sample n) (pLo : Fin a) : List (Fin n) :=
  if sampleHomes D m pLo then
    if ∃ y, (m.pos y ∨ m.neg y) ∧ StrictAncestor D.forest pLo (home D y) then M_at D m pLo else []
  else M_br D m pLo

open Classical in
/-- Strict upper-endpoint positive anchor candidates for `(pHi, pLo)` (when `qHi` is active in `S₀`). -/
noncomputable def M_hi_strict {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (m : Sample n) (pHi pLo : Fin a) : List (Fin n) :=
  if sampleHomes D m pHi then
    if ¬ IsBranch D.forest (sampleHomes D m) pHi then M_at D m pHi else []
  else M_other D m pHi (Improved6.stepToward D.forest pHi pLo)

private theorem sum_length_le_of_fiber_bound_u9 {α β : Type} [DecidableEq β]
    (idx : List α) (P : List β) (L : α → List β) (c : Nat)
    (hnd : ∀ i ∈ idx, (L i).Nodup) (hsub : ∀ i ∈ idx, ∀ x ∈ L i, x ∈ P)
    (hfib : ∀ x ∈ P, (idx.filter (fun i => decide (x ∈ L i))).length ≤ c) :
    (idx.map fun i => (L i).length).sum ≤ c * P.length := by
  have h1_le : ∀ (A : List β), A.Nodup → (∀ x ∈ A, x ∈ P) →
      A.length ≤ (P.map fun x => if x ∈ A then 1 else 0).sum := by
    intro A hAnd hAsub
    have hfilt : ∀ (ys : List β), (ys.map fun x => if x ∈ A then 1 else 0).sum =
        (ys.filter (fun x => decide (x ∈ A))).length := by
      intro ys
      induction ys with
      | nil => simp
      | cons y tl ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        by_cases hy : y ∈ A <;> simp [hy, ih]; omega
    rw [hfilt P]
    exact cover hAnd (fun x hx => List.mem_filter.mpr ⟨hAsub x hx, decide_eq_true hx⟩)
  have hsum1 : (idx.map fun i => (L i).length).sum ≤
      (idx.map fun i => (P.map fun x => if x ∈ L i then 1 else 0).sum).sum := by
    have haux : ∀ (l : List α), (∀ i ∈ l, (L i).Nodup) → (∀ i ∈ l, ∀ x ∈ L i, x ∈ P) →
        (l.map fun i => (L i).length).sum ≤
        (l.map fun i => (P.map fun x => if x ∈ L i then 1 else 0).sum).sum := by
      intro l h1 h2
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have ha := h1_le (L a) (h1 a List.mem_cons_self) (h2 a List.mem_cons_self)
        have htl := ih (fun i hi => h1 i (List.mem_cons_of_mem a hi))
                       (fun i hi => h2 i (List.mem_cons_of_mem a hi))
        omega
    exact haux idx hnd hsub
  have hswap : ∀ (l : List α) (ys : List β),
      (l.map fun i => (ys.map fun x => if x ∈ L i then 1 else 0).sum).sum =
      (ys.map fun x => (l.filter (fun i => decide (x ∈ L i))).length).sum := by
    intro l ys
    induction l with
    | nil =>
      simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil]
      induction ys with
      | nil => simp
      | cons _ tl ih =>
        simp only [List.map_cons, List.sum_cons]
        omega
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      clear ih
      induction ys with
      | nil => simp
      | cons y tl' ih' =>
        simp only [List.map_cons, List.sum_cons]
        have hf : ((a :: tl).filter (fun i => decide (y ∈ L i))).length =
            (if y ∈ L a then 1 else 0) + (tl.filter (fun i => decide (y ∈ L i))).length := by
          rw [List.filter_cons]
          by_cases hy : y ∈ L a
          · simp [hy]; omega
          · simp [hy]
        omega
  have hsum2 : (P.map fun x => (idx.filter (fun i => decide (x ∈ L i))).length).sum ≤ c * P.length := by
    have haux : ∀ (ys : List β), (∀ x ∈ ys, (idx.filter (fun i => decide (x ∈ L i))).length ≤ c) →
        (ys.map fun x => (idx.filter (fun i => decide (x ∈ L i))).length).sum ≤ c * ys.length := by
      intro ys h
      induction ys with
      | nil => simp
      | cons y tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
        have hy := h y List.mem_cons_self
        have htl := ih (fun z hz => h z (List.mem_cons_of_mem y hz))
        omega
    exact haux P hfib
  rw [hswap idx P] at hsum1
  exact Nat.le_trans hsum1 hsum2

private theorem mem_M_br_props_u9 {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (m : Sample n) {u : Fin a} {x : Fin n}
    (hx : x ∈ M_br D m u) (huV : VTree D.forest (sampleHomes D m) u) :
    vPar D.forest (sampleHomes D m) (home D x) = some u ∧
    ∀ y, (m.pos y ∨ m.neg y) → ¬ StrictAncestor D.forest (home D x) (home D y) := by
  classical
  let Fm := sampleHomes D m
  simp only [M_br, List.mem_filter, decide_eq_true_eq] at hx
  obtain ⟨q, hqp, hqx, hqu⟩ := hx.2
  have hstr : StrictAncestor D.forest u (home D x) := by
    rcases hqx with rfl | hs
    · exact StrictAncestor.parent hqp
    · exact StrictAncestor.trans (StrictAncestor.parent hqp) hs
  constructor
  · rw [vPar_eq_some_iff]
    refine ⟨hstr, huV, ?_⟩
    intro w hw1 hw2 hwV
    obtain ⟨z, hzF, hzw⟩ := vTree_activeSub hwV
    obtain ⟨y, hym, hyh⟩ := hzF
    have hqw : InSubtree D.forest q w := by
      rcases inSubtree_comparable hqx (Or.inr hw2) with h | h
      · exact h
      · rcases h with rfl | hs
        · exact inSubtree_refl _ _
        · have := D.forest.parent_depth u q hqp
          have := strictAncestor_depth_lt hw1
          have := strictAncestor_depth_lt hs
          omega
    have hqy : InSubtree D.forest q (home D y) := inSubtree_trans hqw (hyh.symm ▸ hzw)
    have hyx : y = x := hqu y hym hqy
    have hwy : InSubtree D.forest w (home D y) := hyh.symm ▸ hzw
    have hwx : InSubtree D.forest w (home D x) := hyx ▸ hwy
    -- Wait: `hw2 : StrictAncestor w (home D x)` AND `hzw : InSubtree w z` (`z = home D y = home D x`)!
    -- Actually, we need `¬ VTree Fm w`: if `w` is in `VTree Fm`, then `hwV` gives `y` in `Sub(w)`!
    -- Since `y = x`, `home D x` is in `Sub(w)` which is already true; what contradicts `hwV` is:
    -- `w` can't be in `Fm` (if `Fm w`, then `∃ y', home D y' = w`, so `y' ∈ Sub(q)` hence `y' = x`, so `w = home D x`, contradicting `hw2`),
    -- and `w` can't be `IsBranch Fm w` (two disjoint child subtrees of `w` both contain vertices of `m` in `Sub(q)`, impossible since `x` is unique in `Sub(q)`!).
    rcases hwV with ⟨y', hy'm, hy'h⟩ | ⟨c1, c2, hc12, hpc1, hpc2, ⟨u1, ⟨y1, hy1m, hy1h⟩, hu1⟩, ⟨u2, ⟨y2, hy2m, hy2h⟩, hu2⟩⟩
    · have hqy' : InSubtree D.forest q (home D y') := hy'h.symm ▸ hqw
      have hy'x : y' = x := hqu y' hy'm hqy'
      have hweq : w = home D x := hy'x ▸ hy'h.symm
      have := strictAncestor_depth_lt (hweq ▸ hw2)
      omega
    · have hy1_in : InSubtree D.forest c1 (home D y1) := hy1h.symm ▸ hu1
      have hy2_in : InSubtree D.forest c2 (home D y2) := hy2h.symm ▸ hu2
      have hqy1 : InSubtree D.forest q (home D y1) := inSubtree_trans hqw (inSubtree_trans (inSubtree_of_parent hpc1) hy1_in)
      have hqy2 : InSubtree D.forest q (home D y2) := inSubtree_trans hqw (inSubtree_trans (inSubtree_of_parent hpc2) hy2_in)
      have h1 : y1 = x := hqu y1 hy1m hqy1
      have h2 : y2 = x := hqu y2 hy2m hqy2
      exact children_subtrees_disjoint hpc1 hpc2 hc12 (h1 ▸ hy1_in) (h2 ▸ hy2_in)
  · intro y hym hstr_y
    have hqy : InSubtree D.forest q (home D y) := inSubtree_trans hqx (Or.inr hstr_y)
    have hyx : y = x := hqu y hym hqy
    rw [hyx] at hstr_y
    have := strictAncestor_depth_lt hstr_y
    omega

private theorem mem_M_other_props_u9 {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (m : Sample n) {u q0 : Fin a} {x : Fin n}
    (hx : x ∈ M_other D m u q0) (huV : VTree D.forest (sampleHomes D m) u) :
    vPar D.forest (sampleHomes D m) (home D x) = some u ∧
    ∀ y, (m.pos y ∨ m.neg y) → ¬ StrictAncestor D.forest (home D x) (home D y) := by
  classical
  have hbr : x ∈ M_br D m u := by
    simp only [M_other, List.mem_filter, decide_eq_true_eq] at hx
    simp only [M_br, List.mem_filter, decide_eq_true_eq]
    obtain ⟨q', _, hqp, hqx, hqu⟩ := hx.2
    exact ⟨hx.1, q', hqp, hqx, hqu⟩
  exact mem_M_br_props_u9 D m hbr huV

private theorem unique_vchild_in_step_u9 {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {Fs : VertexSet a} {p q v1 v2 : Fin a}
    (hqp : ParentStep D.forest p q)
    (hv1 : (p, v1) ∈ vEdges D.forest Fs) (hv2 : (p, v2) ∈ vEdges D.forest Fs)
    (hs1 : Improved6.stepToward D.forest p v1 = q) (hs2 : Improved6.stepToward D.forest p v2 = q) :
    v1 = v2 := by
  classical
  have h1v := mem_vEdges.mp hv1
  have h2v := mem_vEdges.mp hv2
  have hp1v := vPar_some h1v.2
  have hp2v := vPar_some h2v.2
  have h1g : InSubtree D.forest q v1 := hs1 ▸ (Improved6.stepToward_spec hp1v.1).2
  have h2g : InSubtree D.forest q v2 := hs2 ▸ (Improved6.stepToward_spec hp2v.1).2
  refine Classical.byContradiction fun hne => ?_
  by_cases hc12 : InSubtree D.forest v1 v2
  · rcases hc12 with heq | hlt
    · exact hne heq
    · exact hp2v.2.2 v1 hp1v.1 hlt h1v.1
  · by_cases hc21 : InSubtree D.forest v2 v1
    · rcases hc21 with heq | hlt
      · exact hne heq.symm
      · exact hp1v.2.2 v2 hp2v.1 hlt h2v.1
    · let P : Nat → Prop := fun d =>
        ∃ l : Fin a, D.forest.depth l = a - d ∧ InSubtree D.forest l v1 ∧ InSubtree D.forest l v2
      have hexP : ∃ d, P d := ⟨a - D.forest.depth q, q,
        by have := D.forest.depth_lt q; omega, h1g, h2g⟩
      obtain ⟨d, ⟨l, hdl, hl1, hl2⟩, hmin⟩ := nat_least hexP
      have hl1s : StrictAncestor D.forest l v1 := by
        rcases hl1 with heq | hs
        · exact False.elim (hc12 (heq ▸ hl2))
        · exact hs
      have hl2s : StrictAncestor D.forest l v2 := by
        rcases hl2 with heq | hs
        · exact False.elim (hc21 (heq ▸ hl1))
        · exact hs
      obtain ⟨q1, hq1p, hq1i⟩ := strictAncestor_exists_child hl1s
      obtain ⟨q2, hq2p, hq2i⟩ := strictAncestor_exists_child hl2s
      have hq12 : q1 ≠ q2 := by
        intro heq; subst heq
        have := D.forest.parent_depth l q1 hq1p
        have := D.forest.depth_lt q1; have := D.forest.depth_lt l
        have := hmin (a - D.forest.depth q1) ⟨q1, by omega, hq1i, hq2i⟩
        omega
      have hlBr : IsBranch D.forest Fs l :=
        ⟨q1, q2, hq12, hq1p, hq2p,
          let ⟨x1, hx1, hi1⟩ := vTree_activeSub h1v.1; ⟨x1, hx1, inSubtree_trans hq1i hi1⟩,
          let ⟨x2, hx2, hi2⟩ := vTree_activeSub h2v.1; ⟨x2, hx2, inSubtree_trans hq2i hi2⟩⟩
      have hql : InSubtree D.forest q l := by
        rcases inSubtree_comparable h1g hl1 with h | h
        · exact h
        · rcases h with rfl | hs
          · exact inSubtree_refl _ _
          · have := strictAncestor_depth_lt hs
            have := D.forest.depth_lt q; have := D.forest.depth_lt l
            have := hmin (a - D.forest.depth q) ⟨q, by omega, h1g, h2g⟩
            omega
      have hpl : StrictAncestor D.forest p l := by
        rcases hql with rfl | hs
        · exact StrictAncestor.parent hqp
        · exact StrictAncestor.trans (StrictAncestor.parent hqp) hs
      exact hp1v.2.2 l hpl hl1s (Or.inr hlBr)

theorem M_lo_strict_nodup {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (m : Sample n) (pLo : Fin a) :
    (M_lo_strict D m pLo).Nodup := by
  classical
  unfold M_lo_strict
  by_cases h1 : sampleHomes D m pLo
  · rw [if_pos h1]
    by_cases h2 : ∃ y, (m.pos y ∨ m.neg y) ∧ StrictAncestor D.forest pLo (home D y)
    · rw [if_pos h2]; exact (nodup_elems m.pos).filter _
    · rw [if_neg h2]; exact List.nodup_nil
  · rw [if_neg h1]; exact (nodup_elems m.pos).filter _

theorem M_lo_strict_sub_pos {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (m : Sample n) (pLo : Fin a) :
    M_lo_strict D m pLo ⊆ elems m.pos := by
  classical
  unfold M_lo_strict
  by_cases h1 : sampleHomes D m pLo
  · rw [if_pos h1]
    by_cases h2 : ∃ y, (m.pos y ∨ m.neg y) ∧ StrictAncestor D.forest pLo (home D y)
    · rw [if_pos h2]; intro x hx; exact (List.mem_filter.mp hx).1
    · rw [if_neg h2]; intro _ h; nomatch h
  · rw [if_neg h1]; intro x hx; exact (List.mem_filter.mp hx).1

theorem M_lo_strict_length_le_two {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (hbin : IsBinary D.forest) (m : Sample n) (pLo : Fin a) :
    (M_lo_strict D m pLo).length ≤ 2 := by
  classical
  unfold M_lo_strict
  by_cases h1 : sampleHomes D m pLo
  · rw [if_pos h1]
    by_cases h2 : ∃ y, (m.pos y ∨ m.neg y) ∧ StrictAncestor D.forest pLo (home D y)
    · rw [if_pos h2]; exact Nat.le_trans (M_at_length_le_one D m pLo) (by omega)
    · rw [if_neg h2]; simp
  · rw [if_neg h1]; exact M_br_length_le_two D hbin m pLo

theorem M_hi_strict_nodup {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (m : Sample n) (pHi pLo : Fin a) :
    (M_hi_strict D m pHi pLo).Nodup := by
  classical
  unfold M_hi_strict
  by_cases h1 : sampleHomes D m pHi
  · rw [if_pos h1]
    by_cases h2 : ¬ IsBranch D.forest (sampleHomes D m) pHi
    · rw [if_pos h2]; exact (nodup_elems m.pos).filter _
    · rw [if_neg h2]; exact List.nodup_nil
  · rw [if_neg h1]; exact (nodup_elems m.pos).filter _

theorem M_hi_strict_sub_pos {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (m : Sample n) (pHi pLo : Fin a) :
    M_hi_strict D m pHi pLo ⊆ elems m.pos := by
  classical
  unfold M_hi_strict
  by_cases h1 : sampleHomes D m pHi
  · rw [if_pos h1]
    by_cases h2 : ¬ IsBranch D.forest (sampleHomes D m) pHi
    · rw [if_pos h2]; intro x hx; exact (List.mem_filter.mp hx).1
    · rw [if_neg h2]; intro _ h; nomatch h
  · rw [if_neg h1]; intro x hx; exact (List.mem_filter.mp hx).1


private theorem binary_child_eq_or {a : Nat} {F : ForestWitness a a} (hbin : IsBinary F)
    {u q1 q2 q3 : Fin a} (hne : q1 ≠ q2)
    (hp1 : ParentStep F u q1) (hp2 : ParentStep F u q2) (hp3 : ParentStep F u q3) :
    q3 = q1 ∨ q3 = q2 := by
  have hmem : ∀ q, ParentStep F u q → q ∈ childrenList F u := by
    intro q hp
    simp only [childrenList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact hp
  have h1 := hmem q1 hp1
  have h2 := hmem q2 hp2
  have h3 := hmem q3 hp3
  have hle := hbin u
  cases hc : childrenList F u with
  | nil => rw [hc] at h1; cases h1
  | cons c1 tl =>
    cases tl with
    | nil =>
      rw [hc] at h1 h2
      simp only [List.mem_singleton] at h1 h2
      exact False.elim (hne (h1.trans h2.symm))
    | cons c2 tl2 =>
      cases tl2 with
      | nil =>
        rw [hc] at h1 h2 h3
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2 h3
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact False.elim (hne rfl)
        · exact h3
        · exact h3.symm
        · exact False.elim (hne rfl)
      | cons c3 tl3 =>
        rw [hc] at hle
        simp at hle

theorem M_hi_strict_length_le_one {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (hbin : IsBinary D.forest) (m : Sample n)
    {pHi pLo : Fin a} (hstr : StrictAncestor D.forest pHi pLo) :
    (M_hi_strict D m pHi pLo).length ≤ 1 := by
  classical
  unfold M_hi_strict
  by_cases h1 : sampleHomes D m pHi
  · rw [if_pos h1]
    by_cases h2 : ¬ IsBranch D.forest (sampleHomes D m) pHi
    · rw [if_pos h2]; exact M_at_length_le_one D m pHi
    · rw [if_neg h2]; simp
  · rw [if_neg h1]
    have hnd : (M_other D m pHi (Improved6.stepToward D.forest pHi pLo)).Nodup := (nodup_elems m.pos).filter _
    have hst : ParentStep D.forest pHi (Improved6.stepToward D.forest pHi pLo) := (Improved6.stepToward_spec hstr).1
    have hall : ∀ x y, x ∈ M_other D m pHi (Improved6.stepToward D.forest pHi pLo) →
        y ∈ M_other D m pHi (Improved6.stepToward D.forest pHi pLo) → x = y := by
      intro x y hx hy
      simp only [M_other, List.mem_filter, decide_eq_true_eq] at hx hy
      obtain ⟨q1, hq1ne, hq1p, hq1x, hq1u⟩ := hx.2
      obtain ⟨q2, hq2ne, hq2p, hq2y, _⟩ := hy.2
      have hqeq : q1 = q2 := by
        rcases binary_child_eq_or hbin hq1ne hq1p hst hq2p with h | h
        · exact h.symm
        · exact False.elim (hq2ne h)
      have hyp : m.pos y := by simp [elems] at hy; exact hy.1
      exact (hq1u y (Or.inl hyp) (hqeq ▸ hq2y)).symm
    cases h : M_other D m pHi (Improved6.stepToward D.forest pHi pLo) with
    | nil => simp
    | cons a1 tl =>
      cases tl with
      | nil => simp
      | cons a2 tl2 =>
        rw [h] at hnd
        have hne : a1 ≠ a2 := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_cons_self ..)
        exact False.elim (hne (hall a1 a2 (h ▸ List.mem_cons_self ..)
          (h ▸ List.mem_cons_of_mem a1 (List.mem_cons_self ..))))

theorem M_lo_strict_sum_le {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (m : Sample n) :
    ((vEdges D.forest (sampleHomes D m)).map fun e => (M_lo_strict D m e.2).length).sum ≤
      (elems m.pos).length := by
  classical
  let Fm := sampleHomes D m
  let E := vEdges D.forest Fm
  have h1 := sum_length_le_of_fiber_bound_u9 E (elems m.pos) (fun e => M_lo_strict D m e.2) 1
    (fun e _ => M_lo_strict_nodup D m e.2)
    (fun e _ x hx => M_lo_strict_sub_pos D m e.2 hx)
    (fun x _ => by
      have hnd : (E.filter (fun e => decide (x ∈ M_lo_strict D m e.2))).Nodup :=
        (nodup_vEdges D.forest Fm).filter _
      have hall : ∀ e1 e2, e1 ∈ E.filter (fun e => decide (x ∈ M_lo_strict D m e.2)) →
          e2 ∈ E.filter (fun e => decide (x ∈ M_lo_strict D m e.2)) → e1 = e2 := by
        intro e1 e2 h1 h2
        simp only [List.mem_filter, decide_eq_true_eq] at h1 h2
        have he1 := mem_vEdges.mp h1.1
        have he2 := mem_vEdges.mp h2.1
        have hchar : ∀ e : Fin a × Fin a, e ∈ E → x ∈ M_lo_strict D m e.2 →
            (e.2 = home D x ∧ ∃ y, (m.pos y ∨ m.neg y) ∧ StrictAncestor D.forest (home D x) (home D y)) ∨
            (vPar D.forest Fm (home D x) = some e.2 ∧
              ∀ y, (m.pos y ∨ m.neg y) → ¬ StrictAncestor D.forest (home D x) (home D y)) := by
          intro e he hxm
          unfold M_lo_strict at hxm
          by_cases hFe : Fm e.2
          · rw [if_pos hFe] at hxm
            by_cases hst : ∃ y, (m.pos y ∨ m.neg y) ∧ StrictAncestor D.forest e.2 (home D y)
            · rw [if_pos hst] at hxm
              simp only [M_at, List.mem_filter, decide_eq_true_eq] at hxm
              exact Or.inl ⟨hxm.2.1.symm, hxm.2.1 ▸ hst⟩
            · rw [if_neg hst] at hxm; nomatch hxm
          · rw [if_neg hFe] at hxm
            exact Or.inr (mem_M_br_props_u9 D m hxm (mem_vEdges.mp he).1)
        rcases hchar e1 h1.1 h1.2 with ⟨h1eq, ⟨y, hym, hstr⟩⟩ | ⟨h1par, h1no⟩
        · rcases hchar e2 h2.1 h2.2 with ⟨h2eq, _⟩ | ⟨_, h2no⟩
          · have he2_eq : e1.2 = e2.2 := h1eq.trans h2eq.symm
            have he1_eq : e1.1 = e2.1 := by
              have p1 := he1.2; have p2 := he2.2
              rw [he2_eq] at p1; rw [p1] at p2; injection p2
            exact Prod.ext he1_eq he2_eq
          · exact False.elim (h2no y hym hstr)
        · rcases hchar e2 h2.1 h2.2 with ⟨_, ⟨y, hym, hstr⟩⟩ | ⟨h2par, _⟩
          · exact False.elim (h1no y hym hstr)
          · have he2_eq : e1.2 = e2.2 := by rw [h1par] at h2par; injection h2par
            have he1_eq : e1.1 = e2.1 := by
              have p1 := he1.2; have p2 := he2.2
              rw [he2_eq] at p1; rw [p1] at p2; injection p2
            exact Prod.ext he1_eq he2_eq
      cases hf : E.filter (fun e => decide (x ∈ M_lo_strict D m e.2)) with
      | nil => simp
      | cons a1 tl =>
        cases tl with
        | nil => simp
        | cons a2 tl2 =>
          rw [hf] at hnd
          have hne : a1 ≠ a2 := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_cons_self ..)
          exact False.elim (hne (hall a1 a2 (hf ▸ List.mem_cons_self ..)
            (hf ▸ List.mem_cons_of_mem a1 (List.mem_cons_self ..)))))
  simpa using h1

theorem M_hi_strict_sum_le {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (hbin : IsBinary D.forest) (m : Sample n) :
    ((vEdges D.forest (sampleHomes D m)).map fun e => (M_hi_strict D m e.1 e.2).length).sum ≤
      (elems m.pos).length := by
  classical
  let Fm := sampleHomes D m
  let E := vEdges D.forest Fm
  have h1 := sum_length_le_of_fiber_bound_u9 E (elems m.pos) (fun e => M_hi_strict D m e.1 e.2) 1
    (fun e _ => M_hi_strict_nodup D m e.1 e.2)
    (fun e _ x hx => M_hi_strict_sub_pos D m e.1 e.2 hx)
    (fun x _ => by
      have hnd : (E.filter (fun e => decide (x ∈ M_hi_strict D m e.1 e.2))).Nodup :=
        (nodup_vEdges D.forest Fm).filter _
      have hall : ∀ e1 e2, e1 ∈ E.filter (fun e => decide (x ∈ M_hi_strict D m e.1 e.2)) →
          e2 ∈ E.filter (fun e => decide (x ∈ M_hi_strict D m e.1 e.2)) → e1 = e2 := by
        intro e1 e2 h1 h2
        simp only [List.mem_filter, decide_eq_true_eq] at h1 h2
        have he1 := mem_vEdges.mp h1.1
        have he2 := mem_vEdges.mp h2.1
        have hp1 := vPar_some he1.2
        have hp2 := vPar_some he2.2
        have hchar : ∀ e : Fin a × Fin a, e ∈ E → x ∈ M_hi_strict D m e.1 e.2 →
            (e.1 = home D x ∧ ¬ IsBranch D.forest Fm (home D x) ∧
              ∃ y, (m.pos y ∨ m.neg y) ∧ StrictAncestor D.forest (home D x) (home D y)) ∨
            (vPar D.forest Fm (home D x) = some e.1 ∧
              (∃ q', q' ≠ Improved6.stepToward D.forest e.1 e.2 ∧ ParentStep D.forest e.1 q' ∧ InSubtree D.forest q' (home D x)) ∧
              ∀ y, (m.pos y ∨ m.neg y) → ¬ StrictAncestor D.forest (home D x) (home D y)) := by
          intro e he hxm
          have hpe := vPar_some (mem_vEdges.mp he).2
          unfold M_hi_strict at hxm
          by_cases hFe : Fm e.1
          · rw [if_pos hFe] at hxm
            by_cases hbr : ¬ IsBranch D.forest Fm e.1
            · rw [if_pos hbr] at hxm
              simp only [M_at, List.mem_filter, decide_eq_true_eq] at hxm
              obtain ⟨w, ⟨y, hym, hyh⟩, hwi⟩ := vTree_activeSub (mem_vEdges.mp he).1
              have hstr_y : StrictAncestor D.forest e.1 (home D y) := by
                rcases (hyh.symm ▸ hwi) with heq | hs
                · exact heq ▸ hpe.1
                · exact StrictAncestor.trans hpe.1 hs
              exact Or.inl ⟨hxm.2.1.symm, hxm.2.1 ▸ hbr, y, hym, hxm.2.1 ▸ hstr_y⟩
            · rw [if_neg hbr] at hxm; nomatch hxm
          · rw [if_neg hFe] at hxm
            have hprops := mem_M_other_props_u9 D m hxm hpe.2.1
            simp only [M_other, List.mem_filter, decide_eq_true_eq] at hxm
            obtain ⟨q', hq'ne, hq'p, hq'x, _⟩ := hxm.2
            exact Or.inr ⟨hprops.1, ⟨q', hq'ne, hq'p, hq'x⟩, hprops.2⟩
        rcases hchar e1 h1.1 h1.2 with ⟨h1eq, h1nbr, ⟨y, hym, hstr⟩⟩ | ⟨h1par, ⟨q1', hq1'ne, hq1'p, hq1'x⟩, h1no⟩
        · rcases hchar e2 h2.1 h2.2 with ⟨h2eq, _, _⟩ | ⟨_, _, h2no⟩
          · have he1_eq : e1.1 = e2.1 := h1eq.trans h2eq.symm
            have hs1 := Improved6.stepToward_spec hp1.1
            have hp2' : StrictAncestor D.forest e1.1 e2.2 := he1_eq ▸ hp2.1
            have hs2 := Improved6.stepToward_spec hp2'
            have hsteq : Improved6.stepToward D.forest e1.1 e1.2 = Improved6.stepToward D.forest e1.1 e2.2 := by
              refine Classical.byContradiction fun hne => ?_
              have hact1 : ActiveSub D.forest Fm (Improved6.stepToward D.forest e1.1 e1.2) := by
                obtain ⟨w, hw, hwi⟩ := vTree_activeSub he1.1
                exact ⟨w, hw, inSubtree_trans hs1.2 hwi⟩
              have hact2 : ActiveSub D.forest Fm (Improved6.stepToward D.forest e1.1 e2.2) := by
                obtain ⟨w, hw, hwi⟩ := vTree_activeSub he2.1
                exact ⟨w, hw, inSubtree_trans hs2.2 hwi⟩
              exact (h1eq ▸ h1nbr) ⟨_, _, hne, hs1.1, hs2.1, hact1, hact2⟩
            have he2_eq : e1.2 = e2.2 :=
              unique_vchild_in_step_u9 D hs1.1 h1.1 (by rw [he1_eq]; exact h2.1) rfl hsteq.symm
            exact Prod.ext he1_eq he2_eq
          · exact False.elim (h2no y hym hstr)
        · rcases hchar e2 h2.1 h2.2 with ⟨_, _, ⟨y, hym, hstr⟩⟩ | ⟨h2par, ⟨q2', hq2'ne, hq2'p, hq2'x⟩, _⟩
          · exact False.elim (h1no y hym hstr)
          · have he1_eq : e1.1 = e2.1 := by rw [h1par] at h2par; injection h2par
            have hq_eq : q1' = q2' := by
              have hq2'p' : ParentStep D.forest e1.1 q2' := he1_eq ▸ hq2'p
              refine Classical.byContradiction fun hne => ?_
              exact children_subtrees_disjoint hq1'p hq2'p' hne hq1'x hq2'x
            have hs1 := Improved6.stepToward_spec hp1.1
            have hp2' : StrictAncestor D.forest e1.1 e2.2 := he1_eq ▸ hp2.1
            have hs2 := Improved6.stepToward_spec hp2'
            have hsteq : Improved6.stepToward D.forest e1.1 e1.2 = Improved6.stepToward D.forest e1.1 e2.2 := by
              rcases binary_child_eq_or hbin hq1'ne hq1'p hs1.1 hs2.1 with h | h
              · exact False.elim ((he1_eq ▸ hq2'ne) (h.trans hq_eq).symm)
              · exact h.symm
            have he2_eq : e1.2 = e2.2 :=
              unique_vchild_in_step_u9 D hs1.1 h1.1 (by rw [he1_eq]; exact h2.1) rfl hsteq.symm
            exact Prod.ext he1_eq he2_eq
      cases hf : E.filter (fun e => decide (x ∈ M_hi_strict D m e.1 e.2)) with
      | nil => simp
      | cons a1 tl =>
        cases tl with
        | nil => simp
        | cons a2 tl2 =>
          rw [hf] at hnd
          have hne : a1 ≠ a2 := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_cons_self ..)
          exact False.elim (hne (hall a1 a2 (hf ▸ List.mem_cons_self ..)
            (hf ▸ List.mem_cons_of_mem a1 (List.mem_cons_self ..)))))
  simpa using h1

theorem M_edge_pos_add_neg_le_three {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (hbin : IsBinary D.forest) (m : Sample n)
    {pHi pLo : Fin a} (hstr : StrictAncestor D.forest pHi pLo) :
    (M_edge D m pHi pLo).length + (M_edge D (flipSample m) pHi pLo).length ≤ 3 := by
  classical
  let ma := allPosSample m
  have hFa : sampleHomes D ma = sampleHomes D m := sampleHomes_allPosSample D m
  have hFf : sampleHomes D (flipSample m) = sampleHomes D m := sampleHomes_flipSample D m
  have hsub_at : ∀ v x, (x ∈ M_at D m v ∨ x ∈ M_at D (flipSample m) v) → x ∈ M_at D ma v := by
    intro v x hx
    simp only [M_at, List.mem_filter, mem_elems, decide_eq_true_eq] at hx ⊢
    rcases hx with ⟨hp, hh, hu⟩ | ⟨hn, hh, hu⟩
    · refine ⟨Or.inl hp, hh, fun y hy hyh => hu y (by rcases hy with h | h; exact h; exact False.elim h) hyh⟩
    · refine ⟨Or.inr hn, hh, fun y hy hyh => hu y (by rcases hy with h | h; exact h.symm; exact False.elim h) hyh⟩
  have hsub_br : ∀ v x, (x ∈ M_br D m v ∨ x ∈ M_br D (flipSample m) v) → x ∈ M_br D ma v := by
    intro v x hx
    simp only [M_br, List.mem_filter, mem_elems, decide_eq_true_eq] at hx ⊢
    rcases hx with ⟨hp, q, hqp, hqx, hu⟩ | ⟨hn, q, hqp, hqx, hu⟩
    · refine ⟨Or.inl hp, q, hqp, hqx, fun y hy hyq => hu y (by rcases hy with h | h; exact h; exact False.elim h) hyq⟩
    · refine ⟨Or.inr hn, q, hqp, hqx, fun y hy hyq => hu y (by rcases hy with h | h; exact h.symm; exact False.elim h) hyq⟩
  have hsub_oth : ∀ v q0 x, (x ∈ M_other D m v q0 ∨ x ∈ M_other D (flipSample m) v q0) → x ∈ M_other D ma v q0 := by
    intro v q0 x hx
    simp only [M_other, List.mem_filter, mem_elems, decide_eq_true_eq] at hx ⊢
    rcases hx with ⟨hp, q, hne, hqp, hqx, hu⟩ | ⟨hn, q, hne, hqp, hqx, hu⟩
    · refine ⟨Or.inl hp, q, hne, hqp, hqx, fun y hy hyq => hu y (by rcases hy with h | h; exact h; exact False.elim h) hyq⟩
    · refine ⟨Or.inr hn, q, hne, hqp, hqx, fun y hy hyq => hu y (by rcases hy with h | h; exact h.symm; exact False.elim h) hyq⟩
  have hsub_edge : ∀ x, x ∈ M_edge D m pHi pLo ++ M_edge D (flipSample m) pHi pLo →
      x ∈ M_edge D ma pHi pLo := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · simp only [M_edge, List.mem_filter, mem_elems, decide_eq_true_eq] at h1 ⊢
      refine ⟨Or.inl h1.1, ?_⟩
      rw [hFa]
      rcases h1.2 with hlo | hhi
      · left; by_cases hF : sampleHomes D m pLo
        · rw [if_pos hF] at hlo ⊢; exact hsub_at pLo x (Or.inl hlo)
        · rw [if_neg hF] at hlo ⊢; exact hsub_br pLo x (Or.inl hlo)
      · right; by_cases hF : sampleHomes D m pHi
        · rw [if_pos hF] at hhi ⊢; exact hsub_at pHi x (Or.inl hhi)
        · rw [if_neg hF] at hhi ⊢; exact hsub_oth pHi _ x (Or.inl hhi)
    · simp only [M_edge, List.mem_filter, mem_elems, decide_eq_true_eq] at h2 ⊢
      refine ⟨Or.inr h2.1, ?_⟩
      rw [hFa]; rw [hFf] at h2
      rcases h2.2 with hlo | hhi
      · left; by_cases hF : sampleHomes D m pLo
        · rw [if_pos hF] at hlo ⊢; exact hsub_at pLo x (Or.inr hlo)
        · rw [if_neg hF] at hlo ⊢; exact hsub_br pLo x (Or.inr hlo)
      · right; by_cases hF : sampleHomes D m pHi
        · rw [if_pos hF] at hhi ⊢; exact hsub_at pHi x (Or.inr hhi)
        · rw [if_neg hF] at hhi ⊢; exact hsub_oth pHi _ x (Or.inr hhi)
  have hnd : (M_edge D m pHi pLo ++ M_edge D (flipSample m) pHi pLo).Nodup :=
    List.nodup_append.mpr ⟨(nodup_elems m.pos).filter _, (nodup_elems m.neg).filter _,
      fun x hx y hy heq => by
        subst heq
        exact m.disjoint x ⟨(mem_elems m.pos x).mp (List.mem_filter.mp hx).1,
                            (mem_elems m.neg x).mp (List.mem_filter.mp hy).1⟩⟩
  have hcov := cover hnd hsub_edge
  rw [List.length_append] at hcov
  exact Nat.le_trans hcov (M_edge_length_le_three D hbin ma hstr)

private theorem filter_ge_length_le_div {α : Type} (xs : List α) (f : α → Nat) (k S : Nat)
    (hk : 1 ≤ k) (hsum : (xs.map f).sum ≤ S) :
    (xs.filter (fun x => decide (k ≤ f x))).length ≤ S / k := by
  have hmul : ∀ ys : List α, k * (ys.filter (fun x => decide (k ≤ f x))).length ≤ (ys.map f).sum := by
    intro ys
    induction ys with
    | nil => simp
    | cons a tl ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      by_cases h : k ≤ f a
      · simp only [decide_eq_true h, ↓reduceIte, List.length_cons, Nat.mul_succ]
        omega
      · simp only [decide_eq_false h]
        change k * (tl.filter (fun x => decide (k ≤ f x))).length ≤ f a + (tl.map f).sum
        omega
  have hle : k * (xs.filter (fun x => decide (k ≤ f x))).length ≤ S := Nat.le_trans (hmul xs) hsum
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hle)

theorem filter_edges_neg_length_le {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (hbin : IsBinary D.forest) (m : Sample n) (alNeg : Nat) :
    ((vEdges D.forest (sampleHomes D m)).filter
      (fun e => decide (alNeg ≤ (M_edge D (flipSample m) e.1 e.2).length))).length ≤
    if alNeg = 0 then (vEdges D.forest (sampleHomes D m)).length
    else min (vEdges D.forest (sampleHomes D m)).length ((3 * (elems m.neg).length) / alNeg) := by
  split
  · exact List.length_filter_le _ _
  · next hne =>
    apply Nat.le_min.mpr
    refine ⟨List.length_filter_le _ _, ?_⟩
    have hsum : ((vEdges D.forest (sampleHomes D m)).map
        fun e => (M_edge D (flipSample m) e.1 e.2).length).sum ≤ 3 * (elems m.neg).length := by
      have h1 := M_edge_sum_le D hbin (flipSample m)
      rwa [sampleHomes_flipSample] at h1
    exact filter_ge_length_le_div _ _ alNeg _ (by omega) hsum

end StrictEndpointAnchors

/-! ## Section 3: `k = 4t - 1` Candidate List, Exact State Bound, and Kernel Checks (`t = 2..9`) -/

section ProperVT4tM1Bounds

/-- Candidate configuration for the `k = 4t - 1` proper binary virtual-tree compression scheme. -/
inductive CandVT4tM1 (a n : Nat)
  | modeA (sp : VTCutSpec a) (uList oList : List (Fin n))
  | tight1 (sp : VTCutSpec a) (uList oList : List (Fin n)) (z₁ : Fin n)
  | tight2 (pHi pLo : Fin a) (uList oList : List (Fin n)) (z₁ z₂ : Fin n) (δ₂ : Nat)
  deriving DecidableEq

/-- Helper: cap on edges having `≥ alNeg` negative edge-anchors. -/
def edgeNegCap (E neg alNeg : Nat) : Nat :=
  if alNeg = 0 then E else min E ((3 * neg) / alNeg)

/-- Exact state-count upper bound for the `k = 4t - 1` proper VT scheme at `(t, p, neg)`. -/
def vt4tM1StateBound (t p neg : Nat) : Nat :=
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
  let tTight1 :=
    if p + neg = 4 * t - 1 then
      let alNeg1 := neg - (2 * t - 2)
      let E1 := edgeNegCap E neg alNeg1
      let rMax1 := 3 - alNeg1
      let b2t :=
        if 2 * t ≤ p ∧ p ≤ 2 * t + 2 then
          (2 * t) * linBound E1 rMax1 (3 * p) (fun r => fastBinom r (p - 2 * t))
        else 0
      let b2tm1 :=
        if 2 * t - 1 ≤ p ∧ p ≤ 2 * t + 1 then
          (2 * (2 * t - 1)) * linBound E1 rMax1 (3 * p) (fun r => fastBinom r (p - (2 * t - 1)))
        else 0
      let b2_u2 :=
        if t = 2 ∧ 2 ≤ p ∧ p ≤ 5 then
          if p = 5 then 8 * min E1 p
          else 8 * linBound E1 rMax1 (3 * p) (fun r => fastBinom r (p - 2))
        else 0
      let b2_cb :=
        if t = 2 ∧ 3 ≤ p ∧ p ≤ 6 then
          let alNegCB := neg - 1
          let ECB := edgeNegCap E neg alNegCB
          let rMaxCB := 3 - alNegCB
          3 * linBound ECB rMaxCB (3 * p) (fun r => fastBinom r (p - 3))
        else 0
      b2t + b2tm1 + b2_u2 + b2_cb
    else 0
  let tTight2 :=
    if p + neg = 4 * t - 1 ∧ 2 * t ≤ p ∧ p ≤ 2 * t + 2 then
      let alPos2 := p - 2 * t
      let pairs2 :=
        if alPos2 = 0 then min E neg
        else if alPos2 = 1 then min p (2 * neg) + min p neg
        else p
      slackPairsCount (2 * t) * pairs2
    else 0
  tBag + tBr + tRoot + tCB + tBrg + tTight1 + tTight2

/-- Maximum state count of the `k = 4t - 1` proper VT scheme over all valid `(p, neg)` with
    `1 ≤ p ≤ 2t + 2` and `p + neg ≤ 4t - 1`. -/
def maxStatesVT4tM1 (t : Nat) : Nat :=
  maxUpTo (2 * t + 3) (fun p =>
    if p = 0 then 0
    else maxUpTo (4 * t) (fun neg =>
      if p + neg ≤ 4 * t - 1 then vt4tM1StateBound t p neg else 0) 0) 0

def checkStatesVT4tM1 (t B : Nat) : Bool :=
  decide (maxStatesVT4tM1 t ≤ B)

theorem maxStatesVT4tM1_le_of_check {t B : Nat} (h : checkStatesVT4tM1 t B = true) :
    maxStatesVT4tM1 t ≤ B :=
  of_decide_eq_true h

theorem vt4tM1StateBound_le_maxStatesVT4tM1 (t : Nat) {p neg : Nat}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2 * t + 2) (htot : p + neg ≤ 4 * t - 1) :
    vt4tM1StateBound t p neg ≤ maxStatesVT4tM1 t := by
  unfold maxStatesVT4tM1
  have h1 := (le_maxUpTo (2 * t + 3) (fun p =>
    if p = 0 then 0
    else maxUpTo (4 * t) (fun neg =>
      if p + neg ≤ 4 * t - 1 then vt4tM1StateBound t p neg else 0) 0) 0).2 p (by omega)
  have hp0 : p ≠ 0 := by omega
  simp only [hp0, ↓reduceIte] at h1
  have h2 := (le_maxUpTo (4 * t) (fun neg =>
    if p + neg ≤ 4 * t - 1 then vt4tM1StateBound t p neg else 0) 0).2 neg (by omega)
  simp only [htot, ↓reduceIte] at h2
  exact Nat.le_trans h2 h1

-- Kernel-verified state-count checks for `t = 2..9` (`maxStatesVT4tM1 t ≤ 2^(b+1) - 1`)!
theorem chkVT4tM1_2 : checkStatesVT4tM1 2 511 = true := by decide
theorem chkVT4tM1_3 : checkStatesVT4tM1 3 1023 = true := by decide
theorem chkVT4tM1_4 : checkStatesVT4tM1 4 2047 = true := by decide
theorem chkVT4tM1_5 : checkStatesVT4tM1 5 4095 = true := by decide
set_option maxRecDepth 200000 in
theorem chkVT4tM1_6 : checkStatesVT4tM1 6 8191 = true := by decide
set_option maxRecDepth 200000 in
theorem chkVT4tM1_7 : checkStatesVT4tM1 7 16383 = true := by decide
set_option maxRecDepth 400000 in
theorem chkVT4tM1_8 : checkStatesVT4tM1 8 32767 = true := by decide
set_option maxRecDepth 800000 in
theorem chkVT4tM1_9 : checkStatesVT4tM1 9 65535 = true := by decide


private theorem mem_choices_length_u9 {α : Type} :
    ∀ {cs : List (List α)} {o : List α}, o ∈ choices cs → o.length = cs.length
  | [], _, ho => by simp [choices] at ho; subst ho; rfl
  | c :: cs, o, ho => by
    simp only [choices, List.mem_flatMap, List.mem_map] at ho
    obtain ⟨x, _, o', ho', rfl⟩ := ho
    simp [mem_choices_length_u9 ho']

private theorem balProd_same_u9 : ∀ k, balProd k k = 1
  | 0 => rfl
  | k + 1 => by
    unfold balProd
    rw [Nat.div_self (Nat.succ_pos k)]
    simp [balProd_same_u9 k]

private theorem balProd_succ_self_u9 : ∀ k, 1 ≤ k → balProd (k + 1) k = 2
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
    exact balProd_succ_self_u9 (k + 1) (by omega)

private theorem balProd_pred_u9 {k : Nat} (hk : 2 ≤ k) : balProd k (k - 1) = 2 := by
  cases k with
  | zero => omega
  | succ m =>
    have hm : 1 ≤ m := by omega
    simpa using balProd_succ_self_u9 m hm

private theorem balProd_4_2_u9 : balProd 4 2 = 4 := by decide

private theorem innerJCap_mono_u9 {cap p r1 r2 j1 j2 : Nat}
    (hr : r1 ≤ r2) (hj : j1 ≤ j2) :
    innerJCap cap p r1 j1 ≤ innerJCap cap p r2 j2 := by
  unfold innerJCap
  have hstep : ∀ k1 k2 (f1 f2 : Nat → Nat), k1 ≤ k2 → (∀ i, f1 i ≤ f2 i) →
      sumUpTo k1 f1 ≤ sumUpTo k2 f2 := by
    intro k1 k2 f1 f2 hk hf
    have h1 : sumUpTo k1 f1 ≤ sumUpTo k1 f2 := by apply sumUpTo_le_sumUpTo; intro i _; exact hf i
    have h2 : ∀ d, sumUpTo k1 f2 ≤ sumUpTo (k1 + d) f2 := by
      intro d
      induction d with
      | zero => exact Nat.le_refl _
      | succ d ih =>
        rw [Nat.add_succ]
        change sumUpTo k1 f2 ≤ sumUpTo (k1 + d) f2 + f2 (k1 + d)
        omega
    have hkeq : k2 = k1 + (k2 - k1) := by omega
    rw [hkeq]
    exact Nat.le_trans h1 (h2 (k2 - k1))
  apply hstep _ _ _ _ (by omega)
  intro jOut
  split
  · apply Nat.mul_le_mul_right
    rw [← binom_eq_fastBinom, ← binom_eq_fastBinom]
    have hmono : ∀ n1 n2, n1 ≤ n2 → binom n1 jOut ≤ binom n2 jOut := by
      intro n1 n2 hle
      have h1 : ∀ m, binom m jOut ≤ binom (m + 1) jOut := fun m => by
        cases jOut with
        | zero => simp [binom]
        | succ j' => simp [binom]
      have h2 : ∀ d, binom n1 jOut ≤ binom (n1 + d) jOut := by
        intro d; induction d with
        | zero => exact Nat.le_refl _
        | succ d ih => rw [Nat.add_succ]; exact Nat.le_trans ih (h1 _)
      have heq : n2 = n1 + (n2 - n1) := by omega
      rw [heq]; exact h2 (n2 - n1)
    exact hmono r1 r2 hr
  · exact Nat.zero_le _

/-- Build Mode A candidates for a list of `VTCutSpec`s using `exitHitFibers`. -/
noncomputable def buildBucketVT4tM1 {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (cap jMax : Nat)
    (P posCands : List (Fin n)) (specs : List (VTCutSpec a)) :
    List (CandVT4tM1 a n) :=
  specs.flatMap fun sp =>
    (List.range (min posCands.length jMax + 1)).flatMap fun jOut =>
      if 1 ≤ P.length - jOut ∧ P.length - jOut ≤ cap then
        (sublistsLen jOut posCands).flatMap fun outSub =>
          let uList := P.filter (fun v => decide (v ∉ outSub))
          let U : VertexSet n := fun v => v ∈ uList
          (choices (exitHitFibers (evalVTCut D sp) U)).map fun oList =>
            CandVT4tM1.modeA sp uList oList
      else []

private theorem buildBucketVT4tM1_length_le {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (cap jMax : Nat)
    (P posCands : List (Fin n)) (specs : List (VTCutSpec a))
    (hP_nd : P.Nodup)
    (hpos_sub : posCands ⊆ P) (hpos_nd : posCands.Nodup)
    (hwall : ∀ sp ∈ specs, setCard (evalVTCut D sp).wall ≤ cap) :
    (buildBucketVT4tM1 D cap jMax P posCands specs).length ≤
      specs.length * innerJCap cap P.length posCands.length jMax := by
  classical
  unfold buildBucketVT4tM1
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

private theorem tight1_edge_flatMap_length_le {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (m : Sample n) (cap uLen mult : Nat)
    (huLen : uLen ≤ (elems m.pos).length)
    (specOf : Fin a × Fin a → VTCutSpec a)
    (hwall : ∀ e, setCard (evalVTCut D (specOf e)).wall ≤ cap)
    (hbal : balProd cap uLen * uLen ≤ mult)
    (e : Fin a × Fin a) :
    ((sublistsLen ((elems m.pos).length - uLen) (M_edge D m e.1 e.2)).flatMap fun outSub =>
      let uList := (elems m.pos).filter (fun v => decide (v ∉ outSub))
      let U : VertexSet n := fun v => v ∈ uList
      (choices (exitHitFibers (evalVTCut D (specOf e)) U)).flatMap fun oList =>
        oList.map fun zStar => CandVT4tM1.tight1 (specOf e) uList oList zStar).length ≤
    mult * fastBinom (M_edge D m e.1 e.2).length ((elems m.pos).length - uLen) := by
  classical
  have hP_nd : (elems m.pos).Nodup := nodup_elems m.pos
  have hsub_len : (sublistsLen ((elems m.pos).length - uLen) (M_edge D m e.1 e.2)).length =
      fastBinom (M_edge D m e.1 e.2).length ((elems m.pos).length - uLen) := by
    rw [sublistsLen_length, binom_eq_fastBinom]
  rw [Nat.mul_comm mult, ← hsub_len]
  refine flatMap_length_le (sublistsLen ((elems m.pos).length - uLen) (M_edge D m e.1 e.2)) _ mult ?_
  intro outSub houtSub
  have hout_len : outSub.length = (elems m.pos).length - uLen := mem_sublistsLen_length houtSub
  have hout_nd : outSub.Nodup := mem_sublistsLen_nodup ((nodup_elems m.pos).filter _) houtSub
  have hout_subP : outSub ⊆ elems m.pos := fun z hz => (List.mem_filter.mp (mem_sublistsLen_sub houtSub hz)).1
  let uList := (elems m.pos).filter (fun v => decide (v ∉ outSub))
  let U : VertexSet n := fun v => v ∈ uList
  have hu_len_eq : (elems U).length = uList.length := by
    have h1 : (elems U).length ≤ uList.length :=
      cover (nodup_elems U) fun v hv => (mem_elems U v).mp hv
    have h2 : uList.length ≤ (elems U).length :=
      cover (hP_nd.filter _) fun v hv => (mem_elems U v).mpr hv
    omega
  have hu_len : (elems U).length = uLen := by
    rw [hu_len_eq, filter_compl_length hP_nd hout_nd hout_subP, hout_len]; omega
  have hch_len : (choices (exitHitFibers (evalVTCut D (specOf e)) U)).length ≤ balProd cap uLen := by
    rw [choices_length, ← hu_len]
    have hlen_cs : ((exitHitFibers (evalVTCut D (specOf e)) U).map List.length).length = (elems U).length := by
      simp [exitHitFibers]
    rw [← hlen_cs]
    exact prod_le_balProd _ cap (Nat.le_trans (exitHitFibers_sum_le (evalVTCut D (specOf e)) U) (hwall e))
  have hfm := flatMap_length_le (choices (exitHitFibers (evalVTCut D (specOf e)) U))
    (fun oList => oList.map fun zStar => CandVT4tM1.tight1 (specOf e) uList oList zStar) uLen (by
      intro oList hoList
      rw [List.length_map, mem_choices_length_u9 hoList]
      simp [exitHitFibers, hu_len])
  exact Nat.le_trans hfm (Nat.le_trans (Nat.mul_le_mul_right uLen hch_len) hbal)

open Classical in
/-- Full candidate list for the `k = 4t - 1` proper binary virtual-tree compression scheme. -/
noncomputable def buildCandsVT4tM1 {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (m : Sample n) : List (CandVT4tM1 a n) :=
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
        buildBucketVT4tM1 D (t + 1) (1 - (N.length - t)) P (M_at D m v) (bagSpecs v)
    else []
  let cBr :=
    if N.length ≤ t + 2 then
      (elems (VBrOnly D.forest Fm)).flatMap fun v =>
        buildBucketVT4tM1 D (t + 1) (2 - (N.length - t)) P (M_br D m v) (brSpecs v)
    else []
  let cRoot :=
    if N.length ≤ t + 2 then
      ((elems Fm).filter (fun v => decide (vPar D.forest Fm v = none))).flatMap (fun v =>
        buildBucketVT4tM1 D (t + 1) (1 - (N.length - t)) P (M_at D m v) [VTCutSpec.copyAbove v]) ++
      ((elems (VBrOnly D.forest Fm)).filter (fun v => decide (vPar D.forest Fm v = none))).flatMap (fun v =>
        buildBucketVT4tM1 D (t + 1) (2 - (N.length - t)) P (M_br D m v) [VTCutSpec.copyAbove v])
    else []
  let E := vEdges D.forest Fm
  let cCB :=
    if N.length ≤ t + 3 then
      E.flatMap fun e =>
        buildBucketVT4tM1 D (t + 1) (3 - (N.length - t)) P (M_edge D m e.1 e.2)
          [VTCutSpec.copyBelow e.1 e.2]
    else []
  let cBrg :=
    if N.length ≤ 2 * t + 2 then
      E.flatMap fun e =>
        buildBucketVT4tM1 D (2 * t) (3 - (N.length - (2 * t - 1))) P (M_edge D m e.1 e.2)
          [VTCutSpec.bridge e.1 e.2]
    else []
  let cTight1 :=
    if P.length + N.length = 4 * t - 1 then
      let alNeg1 := N.length - (2 * t - 2)
      let E1 := E.filter (fun e => decide (alNeg1 ≤ (M_edge D (flipSample m) e.1 e.2).length))
      let b2t :=
        if 2 * t ≤ P.length ∧ P.length ≤ 2 * t + 2 then
          E1.flatMap fun e =>
            (sublistsLen (P.length - 2 * t) (M_edge D m e.1 e.2)).flatMap fun outSub =>
              let uList := P.filter (fun v => decide (v ∉ outSub))
              let U : VertexSet n := fun v => v ∈ uList
              (choices (exitHitFibers (evalVTCut D (.bridge e.1 e.2)) U)).flatMap fun oList =>
                oList.map fun zStar => CandVT4tM1.tight1 (.bridge e.1 e.2) uList oList zStar
        else []
      let b2tm1 :=
        if 2 * t - 1 ≤ P.length ∧ P.length ≤ 2 * t + 1 then
          E1.flatMap fun e =>
            (sublistsLen (P.length - (2 * t - 1)) (M_edge D m e.1 e.2)).flatMap fun outSub =>
              let uList := P.filter (fun v => decide (v ∉ outSub))
              let U : VertexSet n := fun v => v ∈ uList
              (choices (exitHitFibers (evalVTCut D (.bridge e.1 e.2)) U)).flatMap fun oList =>
                oList.map fun zStar => CandVT4tM1.tight1 (.bridge e.1 e.2) uList oList zStar
        else []
      let b2_u2 :=
        if t = 2 ∧ 2 ≤ P.length ∧ P.length ≤ 5 then
          E1.flatMap fun e =>
            (sublistsLen (P.length - 2) (M_edge D m e.1 e.2)).flatMap fun outSub =>
              let uList := P.filter (fun v => decide (v ∉ outSub))
              let U : VertexSet n := fun v => v ∈ uList
              (choices (exitHitFibers (evalVTCut D (.bridge e.1 e.2)) U)).flatMap fun oList =>
                oList.map fun zStar => CandVT4tM1.tight1 (.bridge e.1 e.2) uList oList zStar
        else []
      let b2_cb :=
        if t = 2 ∧ 3 ≤ P.length ∧ P.length ≤ 6 then
          let alNegCB := N.length - 1
          let ECB := E.filter (fun e => decide (alNegCB ≤ (M_edge D (flipSample m) e.1 e.2).length))
          ECB.flatMap fun e =>
            (sublistsLen (P.length - 3) (M_edge D m e.1 e.2)).flatMap fun outSub =>
              let uList := P.filter (fun v => decide (v ∉ outSub))
              let U : VertexSet n := fun v => v ∈ uList
              (choices (exitHitFibers (evalVTCut D (.copyBelow e.1 e.2)) U)).flatMap fun oList =>
                oList.map fun zStar => CandVT4tM1.tight1 (.copyBelow e.1 e.2) uList oList zStar
        else []
      b2t ++ b2tm1 ++ b2_u2 ++ b2_cb
    else []
  let cTight2 :=
    if P.length + N.length = 4 * t - 1 ∧ 2 * t ≤ P.length ∧ P.length ≤ 2 * t + 2 then
      let alPos2 := P.length - 2 * t
      let mkT2 (e : Fin a × Fin a) (outSub : List (Fin n)) : List (CandVT4tM1 a n) :=
        let uList := P.filter (fun v => decide (v ∉ outSub))
        let U : VertexSet n := fun v => v ∈ uList
        (choices (exitHitFibers (evalVTCut D (.bridge e.1 e.2)) U)).flatMap fun oList =>
          (buildSlackPairs oList).map fun pr =>
            CandVT4tM1.tight2 e.1 e.2 uList oList pr.1 pr.2.1 pr.2.2
      if alPos2 = 0 then
        let E0 := E.filter (fun e => decide (1 ≤ (M_hi_strict D (flipSample m) e.1 e.2).length))
        E0.flatMap fun e => mkT2 e []
      else if alPos2 = 1 then
        let E1a := E.filter (fun e => decide (1 ≤ (M_hi_strict D (flipSample m) e.1 e.2).length))
        let E1b := E.filter (fun e => decide (1 ≤ (M_lo_strict D (flipSample m) e.2).length))
        (E1a.flatMap fun e => (M_lo_strict D m e.2).flatMap fun a => mkT2 e [a]) ++
        (E1b.flatMap fun e => (M_hi_strict D m e.1 e.2).flatMap fun a => mkT2 e [a])
      else
        E.flatMap fun e =>
          (M_lo_strict D m e.2).flatMap fun aLo =>
            (M_hi_strict D m e.1 e.2).flatMap fun aHi =>
              mkT2 e [aLo, aHi]
    else []
  cBag ++ cBr ++ cRoot ++ cCB ++ cBrg ++ cTight1 ++ cTight2

private theorem sum_map_mul_le {α : Type} (l : List α) (f g : α → Nat) (c : Nat)
    (h : ∀ x ∈ l, f x ≤ c * g x) :
    (l.map f).sum ≤ c * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (List.mem_cons_self ..)
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    rw [Nat.mul_add]; omega

private theorem filter_map_sum_le {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) :
    ((l.filter p).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases h : p a <;> simp <;> omega

private theorem edgeNegCap_mono_E {E1 E2 neg alNeg : Nat} (hE : E1 ≤ E2) :
    edgeNegCap E1 neg alNeg ≤ edgeNegCap E2 neg alNeg := by
  unfold edgeNegCap
  split <;> omega

theorem buildCandsVT4tM1_length_le {n t a : Nat} {G : Graph n}
    (ht : 2 ≤ t) (D : TreeDecomposition n t a G) (hbin : IsBinary D.forest)
    (m : Sample n) (hpos : 1 ≤ (elems m.pos).length) :
    (buildCandsVT4tM1 D m).length ≤ vt4tM1StateBound t (elems m.pos).length (elems m.neg).length := by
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
  unfold buildCandsVT4tM1 vt4tM1StateBound
  simp only [List.length_append]
  -- Term 1: cBag
  have hT1 : (if N.length ≤ t + 1 then
      (elems Fm).flatMap (fun v =>
        buildBucketVT4tM1 D (t + 1) (1 - (N.length - t)) P (M_at D m v)
          ([VTCutSpec.bag v, if vPar D.forest Fm v = none then VTCutSpec.aboveRoot v else VTCutSpec.copyAbove v] ++
           ((childrenList D.forest v).filter (fun q => decide (¬ ActiveSub D.forest Fm q))).map (fun q => VTCutSpec.child v q)))
      else []).length ≤
      if N.length ≤ t + 1 then
        4 * linBound (P.length + N.length) 1 P.length (fun r => innerJCap (t + 1) P.length r (1 - (N.length - t)))
      else 0 := by
    split
    · rw [flatMap_length_eq_sum]
      have hterm : ∀ v ∈ elems Fm,
          (buildBucketVT4tM1 D (t + 1) (1 - (N.length - t)) P (M_at D m v)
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
          intro pHi pLo heq; rw [heq] at hsp
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hsp
          rcases hsp with (h1 | h2) | ⟨q, _, h3⟩
          · cases h1
          · split at h2 <;> cases h2
          · cases h3
        have hb := buildBucketVT4tM1_length_le D (t + 1) (1 - (N.length - t)) P (M_at D m v) _
          hP_nd (fun x hx => (List.mem_filter.mp hx).1) ((nodup_elems m.pos).filter _) hwall
        exact Nat.le_trans hb (Nat.mul_le_mul_right _ hlen4)
      exact Nat.le_trans (sum_map_mul_le (elems Fm) _ _ 4 hterm)
        (Nat.mul_le_mul_left 4
          (sum_le_linBound (elems Fm) (fun v => (M_at D m v).length)
            (fun r => innerJCap (t + 1) P.length r (1 - (N.length - t)))
            (P.length + N.length) 1 P.length
            hFm_len (fun v _ => M_at_length_le_one D m v) (M_at_sum_le D m)))
    · simp
  -- Term 2: cBr
  have hT2 : (if N.length ≤ t + 2 then
      (elems (VBrOnly D.forest Fm)).flatMap (fun v =>
        buildBucketVT4tM1 D (t + 1) (2 - (N.length - t)) P (M_br D m v)
          [VTCutSpec.bag v, if vPar D.forest Fm v = none then VTCutSpec.aboveRoot v else VTCutSpec.copyAbove v])
      else []).length ≤
      if N.length ≤ t + 2 then
        2 * linBound (P.length + N.length - 1) 2 P.length (fun r => innerJCap (t + 1) P.length r (2 - (N.length - t)))
      else 0 := by
    split
    · rw [flatMap_length_eq_sum]
      have hterm : ∀ v ∈ elems (VBrOnly D.forest Fm),
          (buildBucketVT4tM1 D (t + 1) (2 - (N.length - t)) P (M_br D m v)
            [VTCutSpec.bag v, if vPar D.forest Fm v = none then VTCutSpec.aboveRoot v else VTCutSpec.copyAbove v]).length ≤
          2 * innerJCap (t + 1) P.length (M_br D m v).length (2 - (N.length - t)) := by
        intro v _
        have hwall : ∀ sp ∈ [VTCutSpec.bag v, if vPar D.forest Fm v = none then VTCutSpec.aboveRoot v else VTCutSpec.copyAbove v],
            setCard (evalVTCut D sp).wall ≤ t + 1 := by
          intro sp hsp
          apply evalVTCut_wall_le_t_plus_1
          intro pHi pLo heq; rw [heq] at hsp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsp
          rcases hsp with h1 | h2
          · cases h1
          · split at h2 <;> cases h2
        simpa using buildBucketVT4tM1_length_le D (t + 1) (2 - (N.length - t)) P (M_br D m v) _
          hP_nd (fun x hx => (List.mem_filter.mp hx).1) ((nodup_elems m.pos).filter _) hwall
      exact Nat.le_trans (sum_map_mul_le (elems (VBrOnly D.forest Fm)) _ _ 2 hterm)
        (Nat.mul_le_mul_left 2
          (sum_le_linBound (elems (VBrOnly D.forest Fm)) (fun v => (M_br D m v).length)
            (fun r => innerJCap (t + 1) P.length r (2 - (N.length - t)))
            (P.length + N.length - 1) 2 P.length
            hBr_len (fun v _ => M_br_length_le_two D hbin m v) (M_br_sum_le D m)))
    · simp
  -- Term 3: cRoot
  have hT3 : (if N.length ≤ t + 2 then
      ((elems Fm).filter (fun v => decide (vPar D.forest Fm v = none))).flatMap (fun v =>
        buildBucketVT4tM1 D (t + 1) (1 - (N.length - t)) P (M_at D m v) [VTCutSpec.copyAbove v]) ++
      ((elems (VBrOnly D.forest Fm)).filter (fun v => decide (vPar D.forest Fm v = none))).flatMap (fun v =>
        buildBucketVT4tM1 D (t + 1) (2 - (N.length - t)) P (M_br D m v) [VTCutSpec.copyAbove v])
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
          (buildBucketVT4tM1 D (t + 1) (1 - (N.length - t)) P (M_at D m v) [VTCutSpec.copyAbove v]).length ≤
          innerJCap (t + 1) P.length (min 2 P.length) (2 - (N.length - t)) := by
        intro v _
        have hwall : ∀ sp ∈ [VTCutSpec.copyAbove v], setCard (evalVTCut D sp).wall ≤ t + 1 := by
          intro sp hsp; simp at hsp; subst hsp
          exact evalVTCut_wall_le_t_plus_1 D _ (fun _ _ h => by cases h)
        have hb := buildBucketVT4tM1_length_le D (t + 1) (1 - (N.length - t)) P (M_at D m v) _
          hP_nd (fun x hx => (List.mem_filter.mp hx).1) ((nodup_elems m.pos).filter _) hwall
        simp only [List.length_singleton, Nat.one_mul] at hb
        have hlen_m : (M_at D m v).length ≤ min 2 P.length := by
          have h1 := M_at_length_le_one D m v
          have h2 : (M_at D m v).length ≤ P.length := List.length_filter_le _ _
          omega
        exact Nat.le_trans hb (innerJCap_mono_u9 hlen_m (by omega))
      have h2_bound : ∀ v ∈ l2,
          (buildBucketVT4tM1 D (t + 1) (2 - (N.length - t)) P (M_br D m v) [VTCutSpec.copyAbove v]).length ≤
          innerJCap (t + 1) P.length (min 2 P.length) (2 - (N.length - t)) := by
        intro v _
        have hwall : ∀ sp ∈ [VTCutSpec.copyAbove v], setCard (evalVTCut D sp).wall ≤ t + 1 := by
          intro sp hsp; simp at hsp; subst hsp
          exact evalVTCut_wall_le_t_plus_1 D _ (fun _ _ h => by cases h)
        have hb := buildBucketVT4tM1_length_le D (t + 1) (2 - (N.length - t)) P (M_br D m v) _
          hP_nd (fun x hx => (List.mem_filter.mp hx).1) ((nodup_elems m.pos).filter _) hwall
        simp only [List.length_singleton, Nat.one_mul] at hb
        have hlen_m : (M_br D m v).length ≤ min 2 P.length := by
          have h1 := M_br_length_le_two D hbin m v
          have h2 : (M_br D m v).length ≤ P.length := List.length_filter_le _ _
          omega
        exact Nat.le_trans hb (innerJCap_mono_u9 hlen_m (Nat.le_refl _))
      have hb1 := flatMap_length_le l1 _ (innerJCap (t + 1) P.length (min 2 P.length) (2 - (N.length - t))) h1_bound
      have hb2 := flatMap_length_le l2 _ (innerJCap (t + 1) P.length (min 2 P.length) (2 - (N.length - t))) h2_bound
      have hcomb := Nat.add_le_add hb1 hb2
      rw [← Nat.add_mul] at hcomb
      exact Nat.le_trans hcomb (by simpa using Nat.mul_le_mul_right _ htot_le1)
    · simp
  -- Term 4: cCB
  have hT4 : (if N.length ≤ t + 3 then
      (vEdges D.forest Fm).flatMap (fun e =>
        buildBucketVT4tM1 D (t + 1) (3 - (N.length - t)) P (M_edge D m e.1 e.2) [VTCutSpec.copyBelow e.1 e.2])
      else []).length ≤
      if N.length ≤ t + 3 then
        linBound (2 * (P.length + N.length) - 2) 3 (3 * P.length) (fun r => innerJCap (t + 1) P.length r (3 - (N.length - t)))
      else 0 := by
    split
    · rw [flatMap_length_eq_sum]
      have hterm : ∀ e ∈ vEdges D.forest Fm,
          (buildBucketVT4tM1 D (t + 1) (3 - (N.length - t)) P (M_edge D m e.1 e.2) [VTCutSpec.copyBelow e.1 e.2]).length ≤
          innerJCap (t + 1) P.length (M_edge D m e.1 e.2).length (3 - (N.length - t)) := by
        intro e _
        have hwall : ∀ sp ∈ [VTCutSpec.copyBelow e.1 e.2], setCard (evalVTCut D sp).wall ≤ t + 1 := by
          intro sp hsp; simp at hsp; subst hsp
          exact evalVTCut_wall_le_t_plus_1 D _ (fun _ _ h => by cases h)
        simpa using buildBucketVT4tM1_length_le D (t + 1) (3 - (N.length - t)) P (M_edge D m e.1 e.2) _
          hP_nd (fun x hx => (List.mem_filter.mp hx).1) ((nodup_elems m.pos).filter _) hwall
      have hle_sum : ((vEdges D.forest Fm).map fun e =>
          (buildBucketVT4tM1 D (t + 1) (3 - (N.length - t)) P (M_edge D m e.1 e.2) [VTCutSpec.copyBelow e.1 e.2]).length).sum ≤
          ((vEdges D.forest Fm).map fun e => innerJCap (t + 1) P.length (M_edge D m e.1 e.2).length (3 - (N.length - t))).sum := by
        simpa using sum_map_mul_le (vEdges D.forest Fm) _ _ 1 (by intro e he; simpa using hterm e he)
      exact Nat.le_trans hle_sum
        (sum_le_linBound (vEdges D.forest Fm) (fun e => (M_edge D m e.1 e.2).length)
          (fun r => innerJCap (t + 1) P.length r (3 - (N.length - t)))
          (2 * (P.length + N.length) - 2) 3 (3 * P.length)
          hE_len
          (fun e he => M_edge_length_le_three D hbin m (vPar_some (mem_vEdges.mp he).2).1)
          (M_edge_sum_le D hbin m))
    · simp
  -- Term 5: cBrg
  have hT5 : (if N.length ≤ 2 * t + 2 then
      (vEdges D.forest Fm).flatMap (fun e =>
        buildBucketVT4tM1 D (2 * t) (3 - (N.length - (2 * t - 1))) P (M_edge D m e.1 e.2) [VTCutSpec.bridge e.1 e.2])
      else []).length ≤
      if N.length ≤ 2 * t + 2 then
        linBound (2 * (P.length + N.length) - 2) 3 (3 * P.length) (fun r => innerJCap (2 * t) P.length r (3 - (N.length - (2 * t - 1))))
      else 0 := by
    split
    · rw [flatMap_length_eq_sum]
      have hterm : ∀ e ∈ vEdges D.forest Fm,
          (buildBucketVT4tM1 D (2 * t) (3 - (N.length - (2 * t - 1))) P (M_edge D m e.1 e.2) [VTCutSpec.bridge e.1 e.2]).length ≤
          innerJCap (2 * t) P.length (M_edge D m e.1 e.2).length (3 - (N.length - (2 * t - 1))) := by
        intro e he
        have hwall : ∀ sp ∈ [VTCutSpec.bridge e.1 e.2], setCard (evalVTCut D sp).wall ≤ 2 * t := by
          intro sp hsp; simp at hsp; subst hsp
          exact evalVTCut_bridge_wall_le_2t ht1 D e.1 e.2
        simpa using buildBucketVT4tM1_length_le D (2 * t) (3 - (N.length - (2 * t - 1))) P (M_edge D m e.1 e.2) _
          hP_nd (fun x hx => (List.mem_filter.mp hx).1) ((nodup_elems m.pos).filter _) hwall
      have hle_sum : ((vEdges D.forest Fm).map fun e =>
          (buildBucketVT4tM1 D (2 * t) (3 - (N.length - (2 * t - 1))) P (M_edge D m e.1 e.2) [VTCutSpec.bridge e.1 e.2]).length).sum ≤
          ((vEdges D.forest Fm).map fun e => innerJCap (2 * t) P.length (M_edge D m e.1 e.2).length (3 - (N.length - (2 * t - 1)))).sum := by
        simpa using sum_map_mul_le (vEdges D.forest Fm) _ _ 1 (by intro e he; simpa using hterm e he)
      exact Nat.le_trans hle_sum
        (sum_le_linBound (vEdges D.forest Fm) (fun e => (M_edge D m e.1 e.2).length)
          (fun r => innerJCap (2 * t) P.length r (3 - (N.length - (2 * t - 1))))
          (2 * (P.length + N.length) - 2) 3 (3 * P.length)
          hE_len
          (fun e he => M_edge_length_le_three D hbin m (vPar_some (mem_vEdges.mp he).2).1)
          (M_edge_sum_le D hbin m))
    · simp
  -- Term 6: cTight1
  have hT6 : (if P.length + N.length = 4 * t - 1 then
      let alNeg1 := N.length - (2 * t - 2)
      let E1 := (vEdges D.forest Fm).filter (fun e => decide (alNeg1 ≤ (M_edge D (flipSample m) e.1 e.2).length))
      (if 2 * t ≤ P.length ∧ P.length ≤ 2 * t + 2 then
        E1.flatMap fun e =>
          (sublistsLen (P.length - 2 * t) (M_edge D m e.1 e.2)).flatMap fun outSub =>
            let uList := P.filter (fun v => decide (v ∉ outSub))
            let U : VertexSet n := fun v => v ∈ uList
            (choices (exitHitFibers (evalVTCut D (.bridge e.1 e.2)) U)).flatMap fun oList =>
              oList.map fun zStar => CandVT4tM1.tight1 (.bridge e.1 e.2) uList oList zStar
      else []) ++
      (if 2 * t - 1 ≤ P.length ∧ P.length ≤ 2 * t + 1 then
        E1.flatMap fun e =>
          (sublistsLen (P.length - (2 * t - 1)) (M_edge D m e.1 e.2)).flatMap fun outSub =>
            let uList := P.filter (fun v => decide (v ∉ outSub))
            let U : VertexSet n := fun v => v ∈ uList
            (choices (exitHitFibers (evalVTCut D (.bridge e.1 e.2)) U)).flatMap fun oList =>
              oList.map fun zStar => CandVT4tM1.tight1 (.bridge e.1 e.2) uList oList zStar
      else []) ++
      (if t = 2 ∧ 2 ≤ P.length ∧ P.length ≤ 5 then
        E1.flatMap fun e =>
          (sublistsLen (P.length - 2) (M_edge D m e.1 e.2)).flatMap fun outSub =>
            let uList := P.filter (fun v => decide (v ∉ outSub))
            let U : VertexSet n := fun v => v ∈ uList
            (choices (exitHitFibers (evalVTCut D (.bridge e.1 e.2)) U)).flatMap fun oList =>
              oList.map fun zStar => CandVT4tM1.tight1 (.bridge e.1 e.2) uList oList zStar
      else []) ++
      (if t = 2 ∧ 3 ≤ P.length ∧ P.length ≤ 6 then
        let alNegCB := N.length - 1
        let ECB := (vEdges D.forest Fm).filter (fun e => decide (alNegCB ≤ (M_edge D (flipSample m) e.1 e.2).length))
        ECB.flatMap fun e =>
          (sublistsLen (P.length - 3) (M_edge D m e.1 e.2)).flatMap fun outSub =>
            let uList := P.filter (fun v => decide (v ∉ outSub))
            let U : VertexSet n := fun v => v ∈ uList
            (choices (exitHitFibers (evalVTCut D (.copyBelow e.1 e.2)) U)).flatMap fun oList =>
              oList.map fun zStar => CandVT4tM1.tight1 (.copyBelow e.1 e.2) uList oList zStar
      else [])
      else []).length ≤
      if P.length + N.length = 4 * t - 1 then
        let alNeg1 := N.length - (2 * t - 2)
        let E1 := edgeNegCap (2 * (P.length + N.length) - 2) N.length alNeg1
        let rMax1 := 3 - alNeg1
        (if 2 * t ≤ P.length ∧ P.length ≤ 2 * t + 2 then
          (2 * t) * linBound E1 rMax1 (3 * P.length) (fun r => fastBinom r (P.length - 2 * t))
        else 0) +
        (if 2 * t - 1 ≤ P.length ∧ P.length ≤ 2 * t + 1 then
          (2 * (2 * t - 1)) * linBound E1 rMax1 (3 * P.length) (fun r => fastBinom r (P.length - (2 * t - 1)))
        else 0) +
        (if t = 2 ∧ 2 ≤ P.length ∧ P.length ≤ 5 then
          if P.length = 5 then 8 * min E1 P.length
          else 8 * linBound E1 rMax1 (3 * P.length) (fun r => fastBinom r (P.length - 2))
        else 0) +
        (if t = 2 ∧ 3 ≤ P.length ∧ P.length ≤ 6 then
          let alNegCB := N.length - 1
          let ECB := edgeNegCap (2 * (P.length + N.length) - 2) N.length alNegCB
          let rMaxCB := 3 - alNegCB
          3 * linBound ECB rMaxCB (3 * P.length) (fun r => fastBinom r (P.length - 3))
        else 0)
      else 0 := by
    split
    · next htot =>
      simp only [List.length_append]
      let alNeg1 := N.length - (2 * t - 2)
      let E1 := (vEdges D.forest Fm).filter (fun e => decide (alNeg1 ≤ (M_edge D (flipSample m) e.1 e.2).length))
      have hE1_len : E1.length ≤ edgeNegCap (2 * (P.length + N.length) - 2) N.length alNeg1 :=
        Nat.le_trans (filter_edges_neg_length_le D hbin m alNeg1) (edgeNegCap_mono_E hE_len)
      have hE1_rmax : ∀ e ∈ E1, (M_edge D m e.1 e.2).length ≤ 3 - alNeg1 := by
        intro e he
        have heE : e ∈ vEdges D.forest Fm := (List.mem_filter.mp he).1
        have hneg : alNeg1 ≤ (M_edge D (flipSample m) e.1 e.2).length := of_decide_eq_true (List.mem_filter.mp he).2
        have hsum3 := M_edge_pos_add_neg_le_three D hbin m (vPar_some (mem_vEdges.mp heE).2).1
        omega
      have hE1_sum : (E1.map fun e => (M_edge D m e.1 e.2).length).sum ≤ 3 * P.length :=
        Nat.le_trans (filter_map_sum_le _ _ _) (M_edge_sum_le D hbin m)
      -- b2t
      have hb2t : (if 2 * t ≤ P.length ∧ P.length ≤ 2 * t + 2 then
          E1.flatMap fun e =>
            (sublistsLen (P.length - 2 * t) (M_edge D m e.1 e.2)).flatMap fun outSub =>
              let uList := P.filter (fun v => decide (v ∉ outSub))
              let U : VertexSet n := fun v => v ∈ uList
              (choices (exitHitFibers (evalVTCut D (.bridge e.1 e.2)) U)).flatMap fun oList =>
                oList.map fun zStar => CandVT4tM1.tight1 (.bridge e.1 e.2) uList oList zStar
          else []).length ≤
          if 2 * t ≤ P.length ∧ P.length ≤ 2 * t + 2 then
            (2 * t) * linBound (edgeNegCap (2 * (P.length + N.length) - 2) N.length alNeg1) (3 - alNeg1) (3 * P.length)
              (fun r => fastBinom r (P.length - 2 * t))
          else 0 := by
        split
        · next hp =>
          rw [flatMap_length_eq_sum]
          have hterm : ∀ e ∈ E1, _ ≤ (2 * t) * fastBinom (M_edge D m e.1 e.2).length (P.length - 2 * t) := fun e _ =>
            tight1_edge_flatMap_length_le D m (2 * t) (2 * t) (2 * t) hp.1
              (fun e => .bridge e.1 e.2) (fun e => evalVTCut_bridge_wall_le_2t ht1 D e.1 e.2)
              (by rw [balProd_same_u9, Nat.one_mul]; exact Nat.le_refl _) e
          exact Nat.le_trans (sum_map_mul_le E1 _ _ (2 * t) hterm)
            (Nat.mul_le_mul_left (2 * t)
              (sum_le_linBound E1 (fun e => (M_edge D m e.1 e.2).length)
                (fun r => fastBinom r (P.length - 2 * t))
                _ (3 - alNeg1) (3 * P.length) hE1_len hE1_rmax hE1_sum))
        · simp
      -- b2tm1
      have hb2tm1 : (if 2 * t - 1 ≤ P.length ∧ P.length ≤ 2 * t + 1 then
          E1.flatMap fun e =>
            (sublistsLen (P.length - (2 * t - 1)) (M_edge D m e.1 e.2)).flatMap fun outSub =>
              let uList := P.filter (fun v => decide (v ∉ outSub))
              let U : VertexSet n := fun v => v ∈ uList
              (choices (exitHitFibers (evalVTCut D (.bridge e.1 e.2)) U)).flatMap fun oList =>
                oList.map fun zStar => CandVT4tM1.tight1 (.bridge e.1 e.2) uList oList zStar
          else []).length ≤
          if 2 * t - 1 ≤ P.length ∧ P.length ≤ 2 * t + 1 then
            (2 * (2 * t - 1)) * linBound (edgeNegCap (2 * (P.length + N.length) - 2) N.length alNeg1) (3 - alNeg1) (3 * P.length)
              (fun r => fastBinom r (P.length - (2 * t - 1)))
          else 0 := by
        split
        · next hp =>
          rw [flatMap_length_eq_sum]
          have hterm : ∀ e ∈ E1, _ ≤ (2 * (2 * t - 1)) * fastBinom (M_edge D m e.1 e.2).length (P.length - (2 * t - 1)) := fun e _ =>
            tight1_edge_flatMap_length_le D m (2 * t) (2 * t - 1) (2 * (2 * t - 1)) hp.1
              (fun e => .bridge e.1 e.2) (fun e => evalVTCut_bridge_wall_le_2t ht1 D e.1 e.2)
              (by rw [balProd_pred_u9 (by omega)]; exact Nat.le_refl _) e
          exact Nat.le_trans (sum_map_mul_le E1 _ _ (2 * (2 * t - 1)) hterm)
            (Nat.mul_le_mul_left (2 * (2 * t - 1))
              (sum_le_linBound E1 (fun e => (M_edge D m e.1 e.2).length)
                (fun r => fastBinom r (P.length - (2 * t - 1)))
                _ (3 - alNeg1) (3 * P.length) hE1_len hE1_rmax hE1_sum))
        · simp
      -- b2_u2
      have hb2_u2 : (if t = 2 ∧ 2 ≤ P.length ∧ P.length ≤ 5 then
          E1.flatMap fun e =>
            (sublistsLen (P.length - 2) (M_edge D m e.1 e.2)).flatMap fun outSub =>
              let uList := P.filter (fun v => decide (v ∉ outSub))
              let U : VertexSet n := fun v => v ∈ uList
              (choices (exitHitFibers (evalVTCut D (.bridge e.1 e.2)) U)).flatMap fun oList =>
                oList.map fun zStar => CandVT4tM1.tight1 (.bridge e.1 e.2) uList oList zStar
          else []).length ≤
          if t = 2 ∧ 2 ≤ P.length ∧ P.length ≤ 5 then
            if P.length = 5 then 8 * min (edgeNegCap (2 * (P.length + N.length) - 2) N.length alNeg1) P.length
            else 8 * linBound (edgeNegCap (2 * (P.length + N.length) - 2) N.length alNeg1) (3 - alNeg1) (3 * P.length)
              (fun r => fastBinom r (P.length - 2))
          else 0 := by
        split
        · next hp =>
          obtain ⟨ht2, hp2, hp5⟩ := hp
          rw [flatMap_length_eq_sum]
          have hterm : ∀ e ∈ E1, _ ≤ 8 * fastBinom (M_edge D m e.1 e.2).length (P.length - 2) := fun e _ =>
            tight1_edge_flatMap_length_le D m 4 2 8 hp2
              (fun e => .bridge e.1 e.2) (fun e => by dsimp only; have := evalVTCut_bridge_wall_le_2t ht1 D e.1 e.2; omega)
              (by rw [balProd_4_2_u9]; decide) e
          have hmul8 := sum_map_mul_le E1 _ _ 8 hterm
          split
          · next hpEq5 =>
            refine Nat.le_trans hmul8 (Nat.mul_le_mul_left 8 ?_)
            have hle_ind : ∀ e ∈ E1, fastBinom (M_edge D m e.1 e.2).length (P.length - 2) ≤
                if 3 ≤ (M_edge D m e.1 e.2).length then 1 else 0 := by
              intro e he
              have heE : e ∈ vEdges D.forest Fm := (List.mem_filter.mp he).1
              have hle3 := M_edge_length_le_three D hbin m (vPar_some (mem_vEdges.mp heE).2).1
              rw [hpEq5]
              have hsub : 5 - 2 = 3 := rfl
              rw [hsub, ← binom_eq_fastBinom]
              by_cases h3 : 3 ≤ (M_edge D m e.1 e.2).length
              · have heq3 : (M_edge D m e.1 e.2).length = 3 := by omega
                rw [if_pos h3, heq3]; decide
              · rw [if_neg h3]
                cases hlen : (M_edge D m e.1 e.2).length with
                | zero => decide
                | succ n => cases n with
                  | zero => decide
                  | succ n => cases n with
                    | zero => decide
                    | succ n => omega
            have hsum_ind : (E1.map fun e => fastBinom (M_edge D m e.1 e.2).length (P.length - 2)).sum ≤
                (E1.filter fun e => decide (3 ≤ (M_edge D m e.1 e.2).length)).length := by
              have haux : ∀ l : List (Fin a × Fin a),
                  (∀ e ∈ l, fastBinom (M_edge D m e.1 e.2).length (P.length - 2) ≤
                    if 3 ≤ (M_edge D m e.1 e.2).length then 1 else 0) →
                  (l.map fun e => fastBinom (M_edge D m e.1 e.2).length (P.length - 2)).sum ≤
                  (l.filter fun e => decide (3 ≤ (M_edge D m e.1 e.2).length)).length := by
                intro l hl
                induction l with
                | nil => simp
                | cons e tl ih =>
                  simp only [List.map_cons, List.sum_cons, List.filter_cons]
                  have he := hl e (List.mem_cons_self ..)
                  have htl := ih (fun e' he' => hl e' (List.mem_cons_of_mem e he'))
                  by_cases h3 : 3 ≤ (M_edge D m e.1 e.2).length
                  · simp [h3] at he ⊢; omega
                  · simp [h3] at he ⊢; omega
              exact haux E1 hle_ind
            have hfilt_le_E1 : (E1.filter fun e => decide (3 ≤ (M_edge D m e.1 e.2).length)).length ≤
                edgeNegCap (2 * (P.length + N.length) - 2) N.length alNeg1 :=
              Nat.le_trans (List.length_filter_le _ _) hE1_len
            have hfilt_le_P : (E1.filter fun e => decide (3 ≤ (M_edge D m e.1 e.2).length)).length ≤ P.length := by
              have hdiv := filter_ge_length_le_div E1 (fun e => (M_edge D m e.1 e.2).length) 3 (3 * P.length) (by omega) hE1_sum
              dsimp only at hdiv
              have h3p : (3 * P.length) / 3 = P.length := by omega
              omega
            exact Nat.le_trans hsum_ind (Nat.le_min.mpr ⟨hfilt_le_E1, hfilt_le_P⟩)
          · exact Nat.le_trans hmul8 (Nat.mul_le_mul_left 8
              (sum_le_linBound E1 (fun e => (M_edge D m e.1 e.2).length)
                (fun r => fastBinom r (P.length - 2))
                _ (3 - alNeg1) (3 * P.length) hE1_len hE1_rmax hE1_sum))
        · simp
      -- b2_cb
      have hb2_cb : (if t = 2 ∧ 3 ≤ P.length ∧ P.length ≤ 6 then
          let alNegCB := N.length - 1
          let ECB := (vEdges D.forest Fm).filter (fun e => decide (alNegCB ≤ (M_edge D (flipSample m) e.1 e.2).length))
          ECB.flatMap fun e =>
            (sublistsLen (P.length - 3) (M_edge D m e.1 e.2)).flatMap fun outSub =>
              let uList := P.filter (fun v => decide (v ∉ outSub))
              let U : VertexSet n := fun v => v ∈ uList
              (choices (exitHitFibers (evalVTCut D (.copyBelow e.1 e.2)) U)).flatMap fun oList =>
                oList.map fun zStar => CandVT4tM1.tight1 (.copyBelow e.1 e.2) uList oList zStar
          else []).length ≤
          if t = 2 ∧ 3 ≤ P.length ∧ P.length ≤ 6 then
            let alNegCB := N.length - 1
            let ECB := edgeNegCap (2 * (P.length + N.length) - 2) N.length alNegCB
            let rMaxCB := 3 - alNegCB
            3 * linBound ECB rMaxCB (3 * P.length) (fun r => fastBinom r (P.length - 3))
          else 0 := by
        split
        · next hp =>
          obtain ⟨ht2, hp3, hp6⟩ := hp
          let alNegCB := N.length - 1
          let ECB := (vEdges D.forest Fm).filter (fun e => decide (alNegCB ≤ (M_edge D (flipSample m) e.1 e.2).length))
          have hECB_len : ECB.length ≤ edgeNegCap (2 * (P.length + N.length) - 2) N.length alNegCB :=
            Nat.le_trans (filter_edges_neg_length_le D hbin m alNegCB) (edgeNegCap_mono_E hE_len)
          have hECB_rmax : ∀ e ∈ ECB, (M_edge D m e.1 e.2).length ≤ 3 - alNegCB := by
            intro e he
            have heE : e ∈ vEdges D.forest Fm := (List.mem_filter.mp he).1
            have hneg : alNegCB ≤ (M_edge D (flipSample m) e.1 e.2).length := of_decide_eq_true (List.mem_filter.mp he).2
            have hsum3 := M_edge_pos_add_neg_le_three D hbin m (vPar_some (mem_vEdges.mp heE).2).1
            omega
          have hECB_sum : (ECB.map fun e => (M_edge D m e.1 e.2).length).sum ≤ 3 * P.length :=
            Nat.le_trans (filter_map_sum_le _ _ _) (M_edge_sum_le D hbin m)
          rw [flatMap_length_eq_sum]
          have hterm : ∀ e ∈ ECB, _ ≤ 3 * fastBinom (M_edge D m e.1 e.2).length (P.length - 3) := fun e _ =>
            tight1_edge_flatMap_length_le D m 3 3 3 hp3
              (fun e => .copyBelow e.1 e.2)
              (fun e => by dsimp only; have := evalVTCut_wall_le_t_plus_1 D (.copyBelow e.1 e.2) (fun _ _ h => by cases h); omega)
              (by rw [balProd_same_u9, Nat.one_mul]; exact Nat.le_refl _) e
          exact Nat.le_trans (sum_map_mul_le ECB _ _ 3 hterm)
            (Nat.mul_le_mul_left 3
              (sum_le_linBound ECB (fun e => (M_edge D m e.1 e.2).length)
                (fun r => fastBinom r (P.length - 3))
                _ (3 - alNegCB) (3 * P.length) hECB_len hECB_rmax hECB_sum))
        · simp
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hb2t hb2tm1) hb2_u2) hb2_cb
    · simp
  -- Term 7: cTight2
  have hT7 : (if P.length + N.length = 4 * t - 1 ∧ 2 * t ≤ P.length ∧ P.length ≤ 2 * t + 2 then
      let alPos2 := P.length - 2 * t
      let mkT2 (e : Fin a × Fin a) (outSub : List (Fin n)) : List (CandVT4tM1 a n) :=
        let uList := P.filter (fun v => decide (v ∉ outSub))
        let U : VertexSet n := fun v => v ∈ uList
        (choices (exitHitFibers (evalVTCut D (.bridge e.1 e.2)) U)).flatMap fun oList =>
          (buildSlackPairs oList).map fun pr =>
            CandVT4tM1.tight2 e.1 e.2 uList oList pr.1 pr.2.1 pr.2.2
      if alPos2 = 0 then
        ((vEdges D.forest Fm).filter (fun e => decide (1 ≤ (M_hi_strict D (flipSample m) e.1 e.2).length))).flatMap fun e => mkT2 e []
      else if alPos2 = 1 then
        (((vEdges D.forest Fm).filter (fun e => decide (1 ≤ (M_hi_strict D (flipSample m) e.1 e.2).length))).flatMap fun e =>
          (M_lo_strict D m e.2).flatMap fun a => mkT2 e [a]) ++
        (((vEdges D.forest Fm).filter (fun e => decide (1 ≤ (M_lo_strict D (flipSample m) e.2).length))).flatMap fun e =>
          (M_hi_strict D m e.1 e.2).flatMap fun a => mkT2 e [a])
      else
        (vEdges D.forest Fm).flatMap fun e =>
          (M_lo_strict D m e.2).flatMap fun aLo =>
            (M_hi_strict D m e.1 e.2).flatMap fun aHi =>
              mkT2 e [aLo, aHi]
      else []).length ≤
      if P.length + N.length = 4 * t - 1 ∧ 2 * t ≤ P.length ∧ P.length ≤ 2 * t + 2 then
        let alPos2 := P.length - 2 * t
        let pairs2 :=
          if alPos2 = 0 then min (2 * (P.length + N.length) - 2) N.length
          else if alPos2 = 1 then min P.length (2 * N.length) + min P.length N.length
          else P.length
        slackPairsCount (2 * t) * pairs2
      else 0 := by
    split
    · next hcond =>
      obtain ⟨htot, hpLo, hpHi⟩ := hcond
      let mkT2 (e : Fin a × Fin a) (outSub : List (Fin n)) : List (CandVT4tM1 a n) :=
        let uList := P.filter (fun v => decide (v ∉ outSub))
        let U : VertexSet n := fun v => v ∈ uList
        (choices (exitHitFibers (evalVTCut D (.bridge e.1 e.2)) U)).flatMap fun oList =>
          (buildSlackPairs oList).map fun pr =>
            CandVT4tM1.tight2 e.1 e.2 uList oList pr.1 pr.2.1 pr.2.2
      have hmkT2_le : ∀ (e : Fin a × Fin a) (outSub : List (Fin n)),
          (P.filter (fun v => decide (v ∉ outSub))).length ≥ 2 * t →
          (mkT2 e outSub).length ≤ slackPairsCount (2 * t) := by
        intro e outSub huGe
        dsimp only [mkT2]
        let uList := P.filter (fun v => decide (v ∉ outSub))
        let U : VertexSet n := fun v => v ∈ uList
        have hu_len_eq : (elems U).length = uList.length := by
          have h1 : (elems U).length ≤ uList.length :=
            cover (nodup_elems U) fun v hv => (mem_elems U v).mp hv
          have h2 : uList.length ≤ (elems U).length :=
            cover (hP_nd.filter _) fun v hv => (mem_elems U v).mpr hv
          omega
        have hu_ge : 2 * t ≤ (elems U).length := by
          change 2 * t ≤ uList.length at huGe; omega
        have hwall : setCard (evalVTCut D (.bridge e.1 e.2)).wall ≤ 2 * t :=
          evalVTCut_bridge_wall_le_2t ht1 D e.1 e.2
        have hsum_le : ((exitHitFibers (evalVTCut D (.bridge e.1 e.2)) U).map List.length).sum ≤ 2 * t :=
          Nat.le_trans (exitHitFibers_sum_le _ U) hwall
        by_cases huEq : (elems U).length = 2 * t
        · have hch_le : (choices (exitHitFibers (evalVTCut D (.bridge e.1 e.2)) U)).length ≤ 1 := by
            rw [choices_length]
            have hlen_cs : ((exitHitFibers (evalVTCut D (.bridge e.1 e.2)) U).map List.length).length = 2 * t := by
              simp [exitHitFibers, huEq]
            have hb := prod_le_balProd ((exitHitFibers (evalVTCut D (.bridge e.1 e.2)) U).map List.length) (2 * t) hsum_le
            rw [hlen_cs, balProd_same_u9] at hb
            exact hb
          have hfm := flatMap_length_le (choices (exitHitFibers (evalVTCut D (.bridge e.1 e.2)) U))
            (fun oList => (buildSlackPairs oList).map fun pr => CandVT4tM1.tight2 e.1 e.2 uList oList pr.1 pr.2.1 pr.2.2)
            (slackPairsCount (2 * t)) (by
              intro oList hoList
              rw [List.length_map, buildSlackPairs_length, mem_choices_length_u9 hoList]
              simp [exitHitFibers, huEq])
          exact Nat.le_trans hfm (by simpa using Nat.mul_le_mul_right (slackPairsCount (2 * t)) hch_le)
        · -- If `|elems U| > 2t ≥ sum of fiber lengths`, some fiber is empty, so `choices = []`!
          have huGt : 2 * t < ((exitHitFibers (evalVTCut D (.bridge e.1 e.2)) U).map List.length).length := by
            simp [exitHitFibers]; omega
          have hprod0 : listProd ((exitHitFibers (evalVTCut D (.bridge e.1 e.2)) U).map List.length) = 0 := by
            have haux : ∀ l : List Nat, l.sum < l.length → listProd l = 0 := by
              intro l hl
              induction l with
              | nil => simp at hl
              | cons a tl ih =>
                simp only [List.sum_cons, List.length_cons, listProd] at hl ⊢
                cases a with
                | zero => simp
                | succ a' =>
                  rw [ih (by omega), Nat.mul_zero]
            exact haux _ (Nat.lt_of_le_of_lt hsum_le huGt)
          have hch0 : (choices (exitHitFibers (evalVTCut D (.bridge e.1 e.2)) U)).length = 0 := by
            rw [choices_length, hprod0]
          have hnil : choices (exitHitFibers (evalVTCut D (.bridge e.1 e.2)) U) = [] :=
            List.eq_nil_of_length_eq_zero hch0
          rw [hnil]; simp
      have hneg_hi_sum : ((vEdges D.forest Fm).map fun e => (M_hi_strict D (flipSample m) e.1 e.2).length).sum ≤ N.length := by
        have h1 := M_hi_strict_sum_le D hbin (flipSample m)
        rw [sampleHomes_flipSample] at h1
        exact h1
      have hneg_lo_sum : ((vEdges D.forest Fm).map fun e => (M_lo_strict D (flipSample m) e.2).length).sum ≤ N.length := by
        have h1 := M_lo_strict_sum_le D (flipSample m)
        rw [sampleHomes_flipSample] at h1
        exact h1
      have hEhi_len : ((vEdges D.forest Fm).filter (fun e => decide (1 ≤ (M_hi_strict D (flipSample m) e.1 e.2).length))).length ≤ N.length := by
        simpa using filter_ge_length_le_div (vEdges D.forest Fm)
          (fun e => (M_hi_strict D (flipSample m) e.1 e.2).length) 1 N.length (by omega) hneg_hi_sum
      have hElo_len : ((vEdges D.forest Fm).filter (fun e => decide (1 ≤ (M_lo_strict D (flipSample m) e.2).length))).length ≤ N.length := by
        simpa using filter_ge_length_le_div (vEdges D.forest Fm)
          (fun e => (M_lo_strict D (flipSample m) e.2).length) 1 N.length (by omega) hneg_lo_sum
      by_cases h0 : P.length - 2 * t = 0
      · simp only [h0, ↓reduceIte]
        have hE0_min : ((vEdges D.forest Fm).filter (fun e => decide (1 ≤ (M_hi_strict D (flipSample m) e.1 e.2).length))).length ≤
            min (2 * (P.length + N.length) - 2) N.length :=
          Nat.le_min.mpr ⟨Nat.le_trans (List.length_filter_le _ _) hE_len, hEhi_len⟩
        have hfm := flatMap_length_le ((vEdges D.forest Fm).filter (fun e => decide (1 ≤ (M_hi_strict D (flipSample m) e.1 e.2).length))) (fun e => mkT2 e []) (slackPairsCount (2 * t)) (by
          intro e _
          apply hmkT2_le
          have : P.filter (fun v => decide (v ∉ ([] : List (Fin n)))) = P := by simp
          rw [this]; omega)
        rw [Nat.mul_comm]
        exact Nat.le_trans hfm (Nat.mul_le_mul_right _ hE0_min)
      · by_cases h1 : P.length - 2 * t = 1
        · rw [if_neg h0, if_pos h1, List.length_append]
          let E1a := (vEdges D.forest Fm).filter (fun e => decide (1 ≤ (M_hi_strict D (flipSample m) e.1 e.2).length))
          let E1b := (vEdges D.forest Fm).filter (fun e => decide (1 ≤ (M_lo_strict D (flipSample m) e.2).length))
          have hfil1 : ∀ a : Fin n, 2 * t ≤ (P.filter (fun v => decide (v ∉ ([a] : List (Fin n))))).length := by
            intro a
            by_cases ha : a ∈ P
            · have hfc := filter_compl_length hP_nd (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) (fun z hz => by simp at hz; subst hz; exact ha)
              simp only [List.length_cons, List.length_nil] at hfc; omega
            · have : P.filter (fun v => decide (v ∉ ([a] : List (Fin n)))) = P := by
                apply List.filter_eq_self.mpr
                intro v hv; simp; intro heq; subst heq; exact ha hv
              rw [this]; omega
          have h1a : (E1a.flatMap fun e => (M_lo_strict D m e.2).flatMap fun a => mkT2 e [a]).length ≤
              slackPairsCount (2 * t) * min P.length (2 * N.length) := by
            rw [flatMap_length_eq_sum]
            have hterm : ∀ e ∈ E1a,
                ((M_lo_strict D m e.2).flatMap fun a => mkT2 e [a]).length ≤
                slackPairsCount (2 * t) * (M_lo_strict D m e.2).length := by
              intro e _
              rw [Nat.mul_comm]
              exact flatMap_length_le _ _ _ (fun a _ => hmkT2_le e [a] (hfil1 a))
            refine Nat.le_trans (sum_map_mul_le E1a _ _ (slackPairsCount (2 * t)) hterm) (Nat.mul_le_mul_left _ ?_)
            apply Nat.le_min.mpr
            refine ⟨Nat.le_trans (filter_map_sum_le _ _ _) (M_lo_strict_sum_le D m), ?_⟩
            have hle2 : (E1a.map fun e => (M_lo_strict D m e.2).length).sum ≤ 2 * E1a.length := by
              have haux : ∀ l : List (Fin a × Fin a), (∀ e ∈ l, (M_lo_strict D m e.2).length ≤ 2) →
                  (l.map fun e => (M_lo_strict D m e.2).length).sum ≤ 2 * l.length := by
                intro l hl
                induction l with
                | nil => simp
                | cons e tl ih =>
                  simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
                  have := hl e (List.mem_cons_self ..)
                  have := ih (fun e' he' => hl e' (List.mem_cons_of_mem e he'))
                  omega
              exact haux E1a (fun e he => M_lo_strict_length_le_two D hbin m e.2)
            exact Nat.le_trans hle2 (Nat.mul_le_mul_left 2 hEhi_len)
          have h1b : (E1b.flatMap fun e => (M_hi_strict D m e.1 e.2).flatMap fun a => mkT2 e [a]).length ≤
              slackPairsCount (2 * t) * min P.length N.length := by
            rw [flatMap_length_eq_sum]
            have hterm : ∀ e ∈ E1b,
                ((M_hi_strict D m e.1 e.2).flatMap fun a => mkT2 e [a]).length ≤
                slackPairsCount (2 * t) * (M_hi_strict D m e.1 e.2).length := by
              intro e _
              rw [Nat.mul_comm]
              exact flatMap_length_le _ _ _ (fun a _ => hmkT2_le e [a] (hfil1 a))
            refine Nat.le_trans (sum_map_mul_le E1b _ _ (slackPairsCount (2 * t)) hterm) (Nat.mul_le_mul_left _ ?_)
            apply Nat.le_min.mpr
            refine ⟨Nat.le_trans (filter_map_sum_le _ _ _) (M_hi_strict_sum_le D hbin m), ?_⟩
            have hle1 : (E1b.map fun e => (M_hi_strict D m e.1 e.2).length).sum ≤ E1b.length := by
              have haux : ∀ l : List (Fin a × Fin a), (∀ e ∈ l, (M_hi_strict D m e.1 e.2).length ≤ 1) →
                  (l.map fun e => (M_hi_strict D m e.1 e.2).length).sum ≤ l.length := by
                intro l hl
                induction l with
                | nil => simp
                | cons e tl ih =>
                  simp only [List.map_cons, List.sum_cons, List.length_cons]
                  have := hl e (List.mem_cons_self ..)
                  have := ih (fun e' he' => hl e' (List.mem_cons_of_mem e he'))
                  omega
              exact haux E1b (fun e he =>
                M_hi_strict_length_le_one D hbin m (vPar_some (mem_vEdges.mp (List.mem_filter.mp he).1).2).1)
            exact Nat.le_trans hle1 hElo_len
          dsimp only; rw [if_neg h0, if_pos h1, Nat.mul_add]; exact Nat.add_le_add h1a h1b
        · simp only [h0, h1, ↓reduceIte]
          have hpEq : P.length = 2 * t + 2 := by omega
          have hfil2 : ∀ a1 a2 : Fin n, 2 * t ≤ (P.filter (fun v => decide (v ∉ ([a1, a2] : List (Fin n))))).length := by
            intro a1 a2
            have hrem : ∀ l : List (Fin n), l.Nodup →
                l.length ≤ (l.filter (fun v => decide (v ∉ ([a1, a2] : List (Fin n))))).length + 2 := by
              intro l hnd
              have hsub : (l.filter (fun v => decide (v ∈ ([a1, a2] : List (Fin n))))).length ≤ 2 := by
                have h1 : (l.filter (fun v => decide (v ∈ ([a1, a2] : List (Fin n))))).length ≤ ([a1, a2] : List (Fin n)).length :=
                  cover (hnd.filter _) (fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2)
                simpa using h1
              have hpart : ∀ ys : List (Fin n),
                  (ys.filter (fun v => decide (v ∉ ([a1, a2] : List (Fin n))))).length +
                  (ys.filter (fun v => decide (v ∈ ([a1, a2] : List (Fin n))))).length = ys.length := by
                intro ys
                induction ys with
                | nil => simp
                | cons y tl ih =>
                  rw [List.filter_cons, List.filter_cons, List.length_cons]
                  by_cases hy : y ∈ ([a1, a2] : List (Fin n))
                  · have hny : ¬ (y ∉ ([a1, a2] : List (Fin n))) := fun h => h hy
                    rw [decide_eq_false hny, decide_eq_true hy]
                    simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
                    omega
                  · rw [decide_eq_true hy, decide_eq_false hy]
                    simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
                    omega
              have := hpart l
              omega
            have := hrem P hP_nd
            omega
          rw [flatMap_length_eq_sum]
          have hterm : ∀ e ∈ vEdges D.forest Fm,
              ((M_lo_strict D m e.2).flatMap fun aLo =>
                (M_hi_strict D m e.1 e.2).flatMap fun aHi => mkT2 e [aLo, aHi]).length ≤
              slackPairsCount (2 * t) * (M_lo_strict D m e.2).length := by
            intro e he
            have hhi1 : (M_hi_strict D m e.1 e.2).length ≤ 1 :=
              M_hi_strict_length_le_one D hbin m (vPar_some (mem_vEdges.mp he).2).1
            rw [Nat.mul_comm]
            refine flatMap_length_le (M_lo_strict D m e.2) _ (slackPairsCount (2 * t)) ?_
            intro aLo _
            have hfm := flatMap_length_le (M_hi_strict D m e.1 e.2) _ (slackPairsCount (2 * t))
              (fun aHi _ => hmkT2_le e [aLo, aHi] (hfil2 aLo aHi))
            exact Nat.le_trans hfm (by simpa using Nat.mul_le_mul_right (slackPairsCount (2 * t)) hhi1)
          exact Nat.le_trans (sum_map_mul_le (vEdges D.forest Fm) _ _ (slackPairsCount (2 * t)) hterm)
            (Nat.mul_le_mul_left _ (M_lo_strict_sum_le D m))
    · simp
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hT1 hT2) hT3) hT4) hT5) hT6) hT7

end ProperVT4tM1Bounds

/-! ## Section 4: `k = 4t - 1` Binary Virtual-Tree Proper Compression Theorem -/

section ProperVT4tM1Theorem

private theorem sampleHomes_mono_u9 {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {s₁ s₂ : Sample n} (hsub : Subsample s₁ s₂) :
    Subset (sampleHomes D s₂) (sampleHomes D s₁) := by
  rintro u ⟨x, hx, rfl⟩
  exact ⟨x, hx.elim (fun hp => Or.inl (hsub.1 x hp)) (fun hn => Or.inr (hsub.2 x hn)), rfl⟩

private theorem activeSub_mono_u9 {a : Nat} {F : ForestWitness a a} {X Y : VertexSet a}
    (hsub : Subset X Y) (u : Fin a) : ActiveSub F X u → ActiveSub F Y u := by
  rintro ⟨w, hw, hwu⟩
  exact ⟨w, hsub w hw, hwu⟩


private noncomputable def addVerts4tM1 {n : Nat} (s S₀ : Sample n) (_hsub : Subsample s S₀)
    (al : List (Fin n)) : Sample n :=
  ⟨fun y => S₀.pos y ∨ (y ∈ al ∧ s.pos y),
   fun y => S₀.neg y ∨ (y ∈ al ∧ s.neg y),
   fun y ⟨hp, hn⟩ => by
     have hsp : s.pos y := hp.elim (_hsub.1 y) (fun h => h.2)
     have hsn : s.neg y := hn.elim (_hsub.2 y) (fun h => h.2)
     exact s.disjoint y ⟨hsp, hsn⟩⟩

private theorem subsample_addVerts4tM1 {n : Nat} (s S₀ : Sample n) (hsub : Subsample s S₀)
    (al : List (Fin n)) : Subsample s (addVerts4tM1 s S₀ hsub al) :=
  ⟨fun y hy => hy.elim (hsub.1 y) (fun h => h.2),
   fun y hy => hy.elim (hsub.2 y) (fun h => h.2)⟩

open Classical in
private theorem addVerts4tM1_counts {n : Nat} (s S₀ : Sample n) (hsub : Subsample s S₀)
    (al : List (Fin n)) (hnd : al.Nodup)
    (hin : ∀ x ∈ al, (s.pos x ∨ s.neg x) ∧ ¬ (S₀.pos x ∨ S₀.neg x)) :
    let m := addVerts4tM1 s S₀ hsub al
    let alPos := al.filter (fun x => decide (s.pos x))
    let alNeg := al.filter (fun x => decide (s.neg x))
    (elems m.pos).length = (elems S₀.pos).length + alPos.length ∧
    (elems m.neg).length = (elems S₀.neg).length + alNeg.length ∧
    alPos.length + alNeg.length = al.length ∧
    sampleSize m = (elems m.pos).length + (elems m.neg).length := by
  classical
  let m := addVerts4tM1 s S₀ hsub al
  let alPos := al.filter (fun x => decide (s.pos x))
  let alNeg := al.filter (fun x => decide (s.neg x))
  have hP : (elems m.pos).length = (elems S₀.pos).length + alPos.length := by
    have hnd_app : (elems S₀.pos ++ alPos).Nodup :=
      List.nodup_append.mpr ⟨nodup_elems S₀.pos, hnd.filter _, fun x hx y hy heq => by
        subst heq
        exact (hin x (List.mem_filter.mp hy).1).2 (Or.inl ((mem_elems S₀.pos x).mp hx))⟩
    have h1 : (elems m.pos).length ≤ (elems S₀.pos ++ alPos).length :=
      cover (nodup_elems m.pos) fun y hy => by
        rcases (mem_elems m.pos y).mp hy with h0 | ⟨hya, hyp⟩
        · exact List.mem_append.mpr (Or.inl ((mem_elems S₀.pos y).mpr h0))
        · exact List.mem_append.mpr (Or.inr (List.mem_filter.mpr ⟨hya, decide_eq_true hyp⟩))
    have h2 : (elems S₀.pos ++ alPos).length ≤ (elems m.pos).length :=
      cover hnd_app fun y hy => by
        rcases List.mem_append.mp hy with h0 | hya
        · exact (mem_elems m.pos y).mpr (Or.inl ((mem_elems S₀.pos y).mp h0))
        · have hf := List.mem_filter.mp hya
          exact (mem_elems m.pos y).mpr (Or.inr ⟨hf.1, of_decide_eq_true hf.2⟩)
    rw [List.length_append] at h1 h2; omega
  have hN : (elems m.neg).length = (elems S₀.neg).length + alNeg.length := by
    have hnd_app : (elems S₀.neg ++ alNeg).Nodup :=
      List.nodup_append.mpr ⟨nodup_elems S₀.neg, hnd.filter _, fun x hx y hy heq => by
        subst heq
        exact (hin x (List.mem_filter.mp hy).1).2 (Or.inr ((mem_elems S₀.neg x).mp hx))⟩
    have h1 : (elems m.neg).length ≤ (elems S₀.neg ++ alNeg).length :=
      cover (nodup_elems m.neg) fun y hy => by
        rcases (mem_elems m.neg y).mp hy with h0 | ⟨hya, hyn⟩
        · exact List.mem_append.mpr (Or.inl ((mem_elems S₀.neg y).mpr h0))
        · exact List.mem_append.mpr (Or.inr (List.mem_filter.mpr ⟨hya, decide_eq_true hyn⟩))
    have h2 : (elems S₀.neg ++ alNeg).length ≤ (elems m.neg).length :=
      cover hnd_app fun y hy => by
        rcases List.mem_append.mp hy with h0 | hya
        · exact (mem_elems m.neg y).mpr (Or.inl ((mem_elems S₀.neg y).mp h0))
        · have hf := List.mem_filter.mp hya
          exact (mem_elems m.neg y).mpr (Or.inr ⟨hf.1, of_decide_eq_true hf.2⟩)
    rw [List.length_append] at h1 h2; omega
  have hpart : alPos.length + alNeg.length = al.length := by
    have hnd_app : (alPos ++ alNeg).Nodup :=
      List.nodup_append.mpr ⟨hnd.filter _, hnd.filter _, fun x hx y hy heq => by
        subst heq
        exact s.disjoint x ⟨of_decide_eq_true (List.mem_filter.mp hx).2,
          of_decide_eq_true (List.mem_filter.mp hy).2⟩⟩
    have h1 : al.length ≤ (alPos ++ alNeg).length :=
      cover hnd fun y hy => by
        rcases (hin y hy).1 with hp | hn
        · exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨hy, decide_eq_true hp⟩))
        · exact List.mem_append.mpr (Or.inr (List.mem_filter.mpr ⟨hy, decide_eq_true hn⟩))
    have h2 : (alPos ++ alNeg).length ≤ al.length :=
      cover hnd_app fun y hy => by
        rcases List.mem_append.mp hy with hp | hn
        · exact (List.mem_filter.mp hp).1
        · exact (List.mem_filter.mp hn).1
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
  exact ⟨hP, hN, hpart, hsz⟩

private theorem filter_headD_mem_pair {α : Type} [DecidableEq α] (l : List α) (base z : α) :
    l.headD base = z ∨ l.headD base = (l.filter (fun w => decide (w ≠ z))).headD base := by
  cases l with
  | nil => right; simp
  | cons hd tl =>
    by_cases h : hd = z
    · left; simp [h]
    · right; simp [h]

private theorem filter_filter_eq_of_imp_u9 {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) :
    l.filter p = (l.filter q).filter p := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.filter_cons]
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases hp : p a
    · cases hq : q a <;> simp [hp, ih']
    · have hq : q a = true := h a List.mem_cons_self hp
      simp [hp, hq, ih']

private theorem anchor_node_4tM1 {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {s S₀ : Sample n} (hsub : Subsample s S₀)
    {v : Fin a} (hFv : sampleHomes D s v) :
    ∃ al : List (Fin n),
      let m := addVerts4tM1 s S₀ hsub al
      al.Nodup ∧ al.length ≤ 1 ∧
      (∀ x ∈ al, (s.pos x ∨ s.neg x) ∧ ¬ (S₀.pos x ∨ S₀.neg x)) ∧
      sampleHomes D m v ∧
      ∀ x ∈ al, m.pos x → x ∈ M_at D m v := by
  classical
  by_cases h0 : sampleHomes D S₀ v
  · obtain ⟨y, hy, hyh⟩ := h0
    refine ⟨[], List.nodup_nil, by simp, (fun _ h => nomatch h),
      ⟨y, hy.elim (fun hp => Or.inl (Or.inl hp)) (fun hn => Or.inr (Or.inl hn)), hyh⟩,
      (fun _ h => nomatch h)⟩
  · obtain ⟨x, hx, hxh⟩ := hFv
    have hx_not0 : ¬ (S₀.pos x ∨ S₀.neg x) := fun h => h0 ⟨x, h, hxh⟩
    refine ⟨[x], List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, by simp,
      fun z hz => by simp at hz; subst z; exact ⟨hx, hx_not0⟩, ?_, ?_⟩
    · refine ⟨x, ?_, hxh⟩
      rcases hx with hp | hn
      · exact Or.inl (Or.inr ⟨List.mem_cons_self, hp⟩)
      · exact Or.inr (Or.inr ⟨List.mem_cons_self, hn⟩)
    · intro z hz hzp
      simp only [List.mem_singleton] at hz; subst z
      simp only [M_at, List.mem_filter, mem_elems, decide_eq_true_eq]
      refine ⟨hzp, hxh, ?_⟩
      intro y hy hyh
      rcases hy with (hp0 | ⟨hya, _⟩) | (hn0 | ⟨hya, _⟩)
      · exact False.elim (h0 ⟨y, Or.inl hp0, hyh⟩)
      · simp only [List.mem_singleton] at hya; exact hya
      · exact False.elim (h0 ⟨y, Or.inr hn0, hyh⟩)
      · simp only [List.mem_singleton] at hya; exact hya

private theorem anchor_branch_4tM1 {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {s S₀ : Sample n} (hsub : Subsample s S₀)
    {v : Fin a} (hBr : VBrOnly D.forest (sampleHomes D s) v) :
    ∃ al : List (Fin n),
      let m := addVerts4tM1 s S₀ hsub al
      al.Nodup ∧ al.length ≤ 2 ∧
      (∀ x ∈ al, (s.pos x ∨ s.neg x) ∧ ¬ (S₀.pos x ∨ S₀.neg x)) ∧
      VBrOnly D.forest (sampleHomes D m) v ∧
      ∀ x ∈ al, m.pos x → x ∈ M_br D m v := by
  classical
  obtain ⟨⟨c1, c2, hc12, hc1p, hc2p, ⟨u1, ⟨x1, hx1, hx1h⟩, hu1i⟩, ⟨u2, ⟨x2, hx2, hx2h⟩, hu2i⟩⟩, hnotFv⟩ := hBr
  let F0 := sampleHomes D S₀
  let a1 : List (Fin n) := if ActiveSub D.forest F0 c1 then [] else [x1]
  let a2 : List (Fin n) := if ActiveSub D.forest F0 c2 then [] else [x2]
  let al := a1 ++ a2
  have hdisj12 : x1 ≠ x2 := fun heq =>
    children_subtrees_disjoint hc1p hc2p hc12 (hx1h ▸ hu1i) (heq ▸ hx2h ▸ hu2i)
  have hnd : al.Nodup := by dsimp [al, a1, a2]; split <;> split <;> simp [hdisj12]
  have hlen : al.length ≤ 2 := by dsimp [al, a1, a2]; rw [List.length_append]; split <;> split <;> simp
  have hin : ∀ z ∈ al, (s.pos z ∨ s.neg z) ∧ ¬ (S₀.pos z ∨ S₀.neg z) := by
    intro z hz; dsimp [al, a1, a2] at hz; rw [List.mem_append] at hz
    rcases hz with h1 | h2
    · by_cases ha : ActiveSub D.forest F0 c1
      · rw [if_pos ha] at h1; simp at h1
      · rw [if_neg ha] at h1; simp at h1; subst z
        exact ⟨hx1, fun h0 => ha ⟨u1, ⟨x1, h0, hx1h⟩, hu1i⟩⟩
    · by_cases ha : ActiveSub D.forest F0 c2
      · rw [if_pos ha] at h2; simp at h2
      · rw [if_neg ha] at h2; simp at h2; subst z
        exact ⟨hx2, fun h0 => ha ⟨u2, ⟨x2, h0, hx2h⟩, hu2i⟩⟩
  let m := addVerts4tM1 s S₀ hsub al
  have hsub_m : Subsample s m := subsample_addVerts4tM1 s S₀ hsub al
  have hnotFm : ¬ sampleHomes D m v := fun h => hnotFv (sampleHomes_mono_u9 D hsub_m v h)
  have hBrm : VBrOnly D.forest (sampleHomes D m) v := by
    refine ⟨⟨c1, c2, hc12, hc1p, hc2p, ?_, ?_⟩, hnotFm⟩
    · by_cases ha : ActiveSub D.forest F0 c1
      · obtain ⟨w, ⟨y, hy, hyh⟩, hwi⟩ := ha
        exact ⟨w, ⟨y, hy.elim (fun hp => Or.inl (Or.inl hp)) (fun hn => Or.inr (Or.inl hn)), hyh⟩, hwi⟩
      · have hx1_al : x1 ∈ al := by dsimp [al, a1]; rw [List.mem_append, if_neg ha]; exact Or.inl List.mem_cons_self
        exact ⟨u1, ⟨x1, hx1.elim (fun hp => Or.inl (Or.inr ⟨hx1_al, hp⟩)) (fun hn => Or.inr (Or.inr ⟨hx1_al, hn⟩)), hx1h⟩, hu1i⟩
    · by_cases ha : ActiveSub D.forest F0 c2
      · obtain ⟨w, ⟨y, hy, hyh⟩, hwi⟩ := ha
        exact ⟨w, ⟨y, hy.elim (fun hp => Or.inl (Or.inl hp)) (fun hn => Or.inr (Or.inl hn)), hyh⟩, hwi⟩
      · have hx2_al : x2 ∈ al := by dsimp [al, a2]; rw [List.mem_append, if_neg ha]; exact Or.inr List.mem_cons_self
        exact ⟨u2, ⟨x2, hx2.elim (fun hp => Or.inl (Or.inr ⟨hx2_al, hp⟩)) (fun hn => Or.inr (Or.inr ⟨hx2_al, hn⟩)), hx2h⟩, hu2i⟩
  refine ⟨al, hnd, hlen, hin, hBrm, ?_⟩
  intro z hz hzp
  simp only [M_br, List.mem_filter, mem_elems, decide_eq_true_eq]
  refine ⟨hzp, ?_⟩
  dsimp [al, a1, a2] at hz; rw [List.mem_append] at hz
  rcases hz with h1 | h2
  · by_cases ha : ActiveSub D.forest F0 c1
    · rw [if_pos ha] at h1; simp at h1
    · rw [if_neg ha] at h1; simp at h1; subst z
      refine ⟨c1, hc1p, hx1h ▸ hu1i, ?_⟩
      intro y hy hyc
      have hy0_or_al : (S₀.pos y ∨ S₀.neg y) ∨ y ∈ al := by
        rcases hy with (hp0 | ⟨hya, _⟩) | (hn0 | ⟨hya, _⟩)
        · exact Or.inl (Or.inl hp0)
        · exact Or.inr hya
        · exact Or.inl (Or.inr hn0)
        · exact Or.inr hya
      rcases hy0_or_al with hy0 | hya
      · exact False.elim (ha ⟨home D y, ⟨y, hy0, rfl⟩, hyc⟩)
      · dsimp [al, a1, a2] at hya; rw [List.mem_append] at hya
        rcases hya with h1' | h2'
        · rw [if_neg ha] at h1'; simp at h1'; exact h1'
        · split at h2'
          · simp at h2'
          · simp at h2'; subst h2'
            exact False.elim (children_subtrees_disjoint hc1p hc2p hc12 hyc (hx2h ▸ hu2i))
  · by_cases ha : ActiveSub D.forest F0 c2
    · rw [if_pos ha] at h2; simp at h2
    · rw [if_neg ha] at h2; simp at h2; subst z
      refine ⟨c2, hc2p, hx2h ▸ hu2i, ?_⟩
      intro y hy hyc
      have hy0_or_al : (S₀.pos y ∨ S₀.neg y) ∨ y ∈ al := by
        rcases hy with (hp0 | ⟨hya, _⟩) | (hn0 | ⟨hya, _⟩)
        · exact Or.inl (Or.inl hp0)
        · exact Or.inr hya
        · exact Or.inl (Or.inr hn0)
        · exact Or.inr hya
      rcases hy0_or_al with hy0 | hya
      · exact False.elim (ha ⟨home D y, ⟨y, hy0, rfl⟩, hyc⟩)
      · dsimp [al, a1, a2] at hya; rw [List.mem_append] at hya
        rcases hya with h1' | h2'
        · split at h1'
          · simp at h1'
          · simp at h1'; subst h1'
            exact False.elim (children_subtrees_disjoint hc1p hc2p hc12 (hx1h ▸ hu1i) hyc)
        · rw [if_neg ha] at h2'; simp at h2'; exact h2'

/-- Monotone family of virtual-edge anchor constructors `(mkLo, mkHi)` for `k = 4t - 1`:
    works simultaneously for `S₀A`, `S₀T1`, and `S₀T2`, guarantees monotonicity of anchor counts,
    membership in `M_edge` (both pos & neg), AND membership in `M_lo_strict` / `M_hi_strict`
    (both pos & neg) whenever `S₀` meets `Sub(pLo)`. -/
private theorem anchor_edge_4tM1_family {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (hbin : IsBinary D.forest)
    {s : Sample n} {pHi pLo : Fin a}
    (hedge : (pHi, pLo) ∈ vEdges D.forest (sampleHomes D s)) :
    ∃ (mkLo mkHi : Sample n → List (Fin n)),
      (∀ (S₁ S₂ : Sample n), Subsample S₁ S₂ →
        (mkLo S₁).length ≤ (mkLo S₂).length ∧ (mkHi S₁).length ≤ (mkHi S₂).length) ∧
      (∀ (S₀ : Sample n) (hsub : Subsample s S₀),
        let alLo := mkLo S₀
        let alHi := mkHi S₀
        let al := alLo ++ alHi
        let m := addVerts4tM1 s S₀ hsub al
        al.Nodup ∧ alLo.length ≤ 2 ∧ alHi.length ≤ 1 ∧ al.length ≤ 3 ∧
        (∀ x ∈ al, (s.pos x ∨ s.neg x) ∧ ¬ (S₀.pos x ∨ S₀.neg x)) ∧
        ((∃ y₀, (S₀.pos y₀ ∨ S₀.neg y₀) ∧ InSubtree D.forest pLo (home D y₀)) → alLo.length ≤ 1) ∧
        (pHi, pLo) ∈ vEdges D.forest (sampleHomes D m) ∧
        (∀ x ∈ al, m.pos x → x ∈ M_edge D m pHi pLo) ∧
        (∀ x ∈ al, m.neg x → x ∈ M_edge D (flipSample m) pHi pLo) ∧
        ((∃ y₀, (S₀.pos y₀ ∨ S₀.neg y₀) ∧ InSubtree D.forest pLo (home D y₀)) →
          (∀ x ∈ alLo, m.pos x → x ∈ M_lo_strict D m pLo) ∧
          (∀ x ∈ alLo, m.neg x → x ∈ M_lo_strict D (flipSample m) pLo) ∧
          (∀ x ∈ alHi, m.pos x → x ∈ M_hi_strict D m pHi pLo) ∧
          (∀ x ∈ alHi, m.neg x → x ∈ M_hi_strict D (flipSample m) pHi pLo))) := by
  classical
  let Fs := sampleHomes D s
  obtain ⟨hV_lo_s, hpar_eq⟩ := mem_vEdges.mp hedge
  have hpar := vPar_some hpar_eq
  have hstr : StrictAncestor D.forest pHi pLo := hpar.1
  have hV_hi_s : VTree D.forest Fs pHi := hpar.2.1
  have hno_mid := hpar.2.2
  let qHi := Improved6.stepToward D.forest pHi pLo
  have hqHi : ParentStep D.forest pHi qHi ∧ InSubtree D.forest qHi pLo :=
    Improved6.stepToward_spec hstr
  -- Part 1: `mkLo : Sample n → List (Fin n)`
  have hLo : ∃ (mkLo : Sample n → List (Fin n)),
      (∀ (S₁ S₂ : Sample n), Subsample S₁ S₂ → (mkLo S₁).length ≤ (mkLo S₂).length) ∧
      (∀ (S₀ : Sample n) (hsub : Subsample s S₀),
        (mkLo S₀).Nodup ∧ (mkLo S₀).length ≤ 2 ∧
        (∀ x ∈ mkLo S₀, (s.pos x ∨ s.neg x) ∧ ¬ (S₀.pos x ∨ S₀.neg x) ∧ InSubtree D.forest pLo (home D x)) ∧
        ((∃ y₀, (S₀.pos y₀ ∨ S₀.neg y₀) ∧ InSubtree D.forest pLo (home D y₀)) → (mkLo S₀).length ≤ 1) ∧
        (∀ (m : Sample n), Subsample s m → (∀ y, S₀.pos y → m.pos y) → (∀ y, S₀.neg y → m.neg y) →
          (∀ x ∈ mkLo S₀, m.pos x ∨ m.neg x) → VTree D.forest (sampleHomes D m) pLo) ∧
        (∀ (alHi : List (Fin n)) (hsub0 : Subsample s S₀),
          (∀ z ∈ alHi, ¬ InSubtree D.forest pLo (home D z)) →
          let m := addVerts4tM1 s S₀ hsub0 (mkLo S₀ ++ alHi)
          (∀ x ∈ mkLo S₀,
            (m.pos x → x ∈ M_edge D m pHi pLo) ∧
            (m.neg x → x ∈ M_edge D (flipSample m) pHi pLo)) ∧
          ((∃ y₀, (S₀.pos y₀ ∨ S₀.neg y₀) ∧ InSubtree D.forest pLo (home D y₀)) →
            ∀ x ∈ mkLo S₀,
              (m.pos x → x ∈ M_lo_strict D m pLo) ∧
              (m.neg x → x ∈ M_lo_strict D (flipSample m) pLo)))) := by
    by_cases hFs_lo : Fs pLo
    · obtain ⟨x0, hx0, hx0h⟩ := hFs_lo
      let mkLo (S₀ : Sample n) : List (Fin n) := if sampleHomes D S₀ pLo then [] else [x0]
      refine ⟨mkLo, ?_, ?_⟩
      · intro S₁ S₂ h12
        dsimp [mkLo]
        by_cases h2 : sampleHomes D S₂ pLo
        · rw [if_pos h2, if_pos (sampleHomes_mono_u9 D h12 pLo h2)]; exact Nat.le_refl _
        · rw [if_neg h2]; split <;> simp
      · intro S₀ hsub
        refine ⟨by dsimp [mkLo]; split <;> simp, by dsimp [mkLo]; split <;> simp, ?_,
          fun _ => by dsimp [mkLo]; split <;> simp, ?_, ?_⟩
        · intro z hz; dsimp [mkLo] at hz
          by_cases h0 : sampleHomes D S₀ pLo
          · rw [if_pos h0] at hz; simp at hz
          · rw [if_neg h0] at hz; simp at hz; subst z
            exact ⟨hx0, fun h => h0 ⟨x0, h, hx0h⟩, hx0h ▸ inSubtree_refl _ _⟩
        · intro m _ hmP hmN hmal
          by_cases h0 : sampleHomes D S₀ pLo
          · obtain ⟨y, hy, hyh⟩ := h0
            exact Or.inl ⟨y, hy.elim (fun hp => Or.inl (hmP y hp)) (fun hn => Or.inr (hmN y hn)), hyh⟩
          · have hx0m : x0 ∈ mkLo S₀ := by dsimp [mkLo]; rw [if_neg h0]; exact List.mem_cons_self
            exact Or.inl ⟨x0, hmal x0 hx0m, hx0h⟩
        · intro alHi hsub0 hHi_out
          let m := addVerts4tM1 s S₀ hsub0 (mkLo S₀ ++ alHi)
          have hcore : ∀ x ∈ mkLo S₀, ¬ sampleHomes D S₀ pLo ∧ x = x0 ∧
              (∀ y, (m.pos y ∨ m.neg y) → home D y = pLo → y = x0) := by
            intro z hz
            by_cases h0 : sampleHomes D S₀ pLo
            · dsimp [mkLo] at hz; rw [if_pos h0] at hz; simp at hz
            · dsimp [mkLo] at hz; rw [if_neg h0] at hz; simp at hz; subst z
              refine ⟨h0, rfl, ?_⟩
              intro y hy hyh
              have hy0_or_al : (S₀.pos y ∨ S₀.neg y) ∨ y ∈ mkLo S₀ ++ alHi := by
                rcases hy with (hp0 | ⟨hya, _⟩) | (hn0 | ⟨hya, _⟩)
                · exact Or.inl (Or.inl hp0)
                · exact Or.inr hya
                · exact Or.inl (Or.inr hn0)
                · exact Or.inr hya
              rcases hy0_or_al with hy0 | hya
              · exact False.elim (h0 ⟨y, hy0, hyh⟩)
              · rcases List.mem_append.mp hya with h1 | h2
                · dsimp [mkLo] at h1; rw [if_neg h0] at h1; simp at h1; exact h1
                · exact False.elim (hHi_out y h2 (hyh ▸ inSubtree_refl _ _))
          constructor
          · intro x hx
            obtain ⟨h0, heqx, huniq⟩ := hcore x hx
            subst x
            have hFm_lo : sampleHomes D m pLo := ⟨x0, by
              rcases hx0 with hp | hn
              · exact Or.inl (Or.inr ⟨List.mem_append.mpr (Or.inl (by dsimp [mkLo]; rw [if_neg h0]; exact List.mem_cons_self)), hp⟩)
              · exact Or.inr (Or.inr ⟨List.mem_append.mpr (Or.inl (by dsimp [mkLo]; rw [if_neg h0]; exact List.mem_cons_self)), hn⟩), hx0h⟩
            constructor
            · intro hxp
              have hMat : x0 ∈ M_at D m pLo := by
                simp only [M_at, List.mem_filter, mem_elems, decide_eq_true_eq]
                exact ⟨hxp, hx0h, huniq⟩
              simp only [M_edge, List.mem_filter, mem_elems, decide_eq_true_eq]
              exact ⟨hxp, Or.inl (by rw [if_pos hFm_lo]; exact hMat)⟩
            · intro hxn
              have hFm_flip : sampleHomes D (flipSample m) pLo := by
                rw [sampleHomes_flipSample]; exact hFm_lo
              have hMat : x0 ∈ M_at D (flipSample m) pLo := by
                simp only [M_at, List.mem_filter, mem_elems, decide_eq_true_eq]
                exact ⟨hxn, hx0h, fun y hy => huniq y (by rcases hy with h1 | h2; exact Or.inr h1; exact Or.inl h2)⟩
              simp only [M_edge, List.mem_filter, mem_elems, decide_eq_true_eq]
              exact ⟨hxn, Or.inl (by rw [if_pos hFm_flip]; exact hMat)⟩
          · rintro ⟨y₀, hy₀0, hy₀i⟩ x hx
            obtain ⟨h0, heqx, huniq⟩ := hcore x hx
            subst x
            have hstr_y0 : StrictAncestor D.forest pLo (home D y₀) := by
              rcases hy₀i with heq | hs
              · exact False.elim (h0 ⟨y₀, hy₀0, heq.symm⟩)
              · exact hs
            have hy₀m : m.pos y₀ ∨ m.neg y₀ :=
              hy₀0.elim (fun hp => Or.inl (Or.inl hp)) (fun hn => Or.inr (Or.inl hn))
            have hFm_lo : sampleHomes D m pLo := ⟨x0, by
              rcases hx0 with hp | hn
              · exact Or.inl (Or.inr ⟨List.mem_append.mpr (Or.inl (by dsimp [mkLo]; rw [if_neg h0]; exact List.mem_cons_self)), hp⟩)
              · exact Or.inr (Or.inr ⟨List.mem_append.mpr (Or.inl (by dsimp [mkLo]; rw [if_neg h0]; exact List.mem_cons_self)), hn⟩), hx0h⟩
            constructor
            · intro hxp
              unfold M_lo_strict
              rw [if_pos hFm_lo, if_pos ⟨y₀, hy₀m, hstr_y0⟩]
              simp only [M_at, List.mem_filter, mem_elems, decide_eq_true_eq]
              exact ⟨hxp, hx0h, huniq⟩
            · intro hxn
              unfold M_lo_strict
              have hFm_flip : sampleHomes D (flipSample m) pLo := by
                rw [sampleHomes_flipSample]; exact hFm_lo
              have hex_flip : ∃ y, ((flipSample m).pos y ∨ (flipSample m).neg y) ∧ StrictAncestor D.forest pLo (home D y) :=
                ⟨y₀, by rcases hy₀m with h1 | h2; exact Or.inr h1; exact Or.inl h2, hstr_y0⟩
              rw [if_pos hFm_flip, if_pos hex_flip]
              simp only [M_at, List.mem_filter, mem_elems, decide_eq_true_eq]
              exact ⟨hxn, hx0h, fun y hy => huniq y (by rcases hy with h1 | h2; exact Or.inr h1; exact Or.inl h2)⟩
    · -- `¬ Fs pLo`: pure branch node `VBrOnly Fs pLo`
      have hBr_lo : IsBranch D.forest Fs pLo := hV_lo_s.resolve_left hFs_lo
      obtain ⟨c1, c2, hc12, hc1p, hc2p, ⟨u1, ⟨x1, hx1, hx1h⟩, hu1i⟩, ⟨u2, ⟨x2, hx2, hx2h⟩, hu2i⟩⟩ := hBr_lo
      let mkLo (S₀ : Sample n) : List (Fin n) :=
        (if ActiveSub D.forest (sampleHomes D S₀) c1 then [] else [x1]) ++
        (if ActiveSub D.forest (sampleHomes D S₀) c2 then [] else [x2])
      have hdisj12 : x1 ≠ x2 := fun heq =>
        children_subtrees_disjoint hc1p hc2p hc12 (hx1h ▸ hu1i) (heq ▸ hx2h ▸ hu2i)
      refine ⟨mkLo, ?_, ?_⟩
      · intro S₁ S₂ h12
        dsimp [mkLo]; rw [List.length_append, List.length_append]
        have h1 : (if ActiveSub D.forest (sampleHomes D S₁) c1 then ([] : List (Fin n)) else [x1]).length ≤
            (if ActiveSub D.forest (sampleHomes D S₂) c1 then ([] : List (Fin n)) else [x1]).length := by
          by_cases ha : ActiveSub D.forest (sampleHomes D S₂) c1
          · rw [if_pos ha, if_pos (activeSub_mono_u9 (sampleHomes_mono_u9 D h12) c1 ha)]; exact Nat.le_refl _
          · rw [if_neg ha]; split <;> simp
        have h2 : (if ActiveSub D.forest (sampleHomes D S₁) c2 then ([] : List (Fin n)) else [x2]).length ≤
            (if ActiveSub D.forest (sampleHomes D S₂) c2 then ([] : List (Fin n)) else [x2]).length := by
          by_cases ha : ActiveSub D.forest (sampleHomes D S₂) c2
          · rw [if_pos ha, if_pos (activeSub_mono_u9 (sampleHomes_mono_u9 D h12) c2 ha)]; exact Nat.le_refl _
          · rw [if_neg ha]; split <;> simp
        omega
      · intro S₀ hsub
        let F0 := sampleHomes D S₀
        have hnd : (mkLo S₀).Nodup := by dsimp [mkLo]; split <;> split <;> simp [hdisj12]
        have hlen2 : (mkLo S₀).length ≤ 2 := by dsimp [mkLo]; rw [List.length_append]; split <;> split <;> simp
        have hin : ∀ z ∈ mkLo S₀, (s.pos z ∨ s.neg z) ∧ ¬ (S₀.pos z ∨ S₀.neg z) ∧ InSubtree D.forest pLo (home D z) := by
          intro z hz; dsimp [mkLo] at hz; rw [List.mem_append] at hz
          rcases hz with h1 | h2
          · by_cases ha : ActiveSub D.forest F0 c1
            · rw [if_pos ha] at h1; simp at h1
            · rw [if_neg ha] at h1; simp at h1; subst z
              exact ⟨hx1, fun h0 => ha ⟨u1, ⟨x1, h0, hx1h⟩, hu1i⟩, inSubtree_trans (inSubtree_of_parent hc1p) (hx1h ▸ hu1i)⟩
          · by_cases ha : ActiveSub D.forest F0 c2
            · rw [if_pos ha] at h2; simp at h2
            · rw [if_neg ha] at h2; simp at h2; subst z
              exact ⟨hx2, fun h0 => ha ⟨u2, ⟨x2, h0, hx2h⟩, hu2i⟩, inSubtree_trans (inSubtree_of_parent hc2p) (hx2h ▸ hu2i)⟩
        have habs : (∃ y₀, (S₀.pos y₀ ∨ S₀.neg y₀) ∧ InSubtree D.forest pLo (home D y₀)) → (mkLo S₀).length ≤ 1 := by
          rintro ⟨y₀, hy₀, hy₀i⟩
          have hne_lo : home D y₀ ≠ pLo := fun heq => hFs_lo ⟨y₀, hy₀.elim (fun hp => Or.inl (hsub.1 y₀ hp)) (fun hn => Or.inr (hsub.2 y₀ hn)), heq⟩
          have hstr_lo : StrictAncestor D.forest pLo (home D y₀) := by
            rcases hy₀i with heq | hs
            · exact False.elim (hne_lo heq.symm)
            · exact hs
          obtain ⟨q₀, hq₀p, hq₀i⟩ := strictAncestor_exists_child hstr_lo
          rcases binary_child_eq_or hbin hc12 hc1p hc2p hq₀p with hq1 | hq2
          · have ha1 : ActiveSub D.forest F0 c1 := ⟨home D y₀, ⟨y₀, hy₀, rfl⟩, hq1 ▸ hq₀i⟩
            dsimp [mkLo]; rw [if_pos ha1, List.nil_append]; split <;> simp
          · have ha2 : ActiveSub D.forest F0 c2 := ⟨home D y₀, ⟨y₀, hy₀, rfl⟩, hq2 ▸ hq₀i⟩
            dsimp [mkLo]; rw [if_pos ha2, List.append_nil]; split <;> simp
        refine ⟨hnd, hlen2, hin, habs, ?_, ?_⟩
        · intro m _ hmP hmN hmal
          have hac1 : ActiveSub D.forest (sampleHomes D m) c1 := by
            by_cases ha : ActiveSub D.forest F0 c1
            · obtain ⟨w, ⟨y, hy, hyh⟩, hwi⟩ := ha
              exact ⟨w, ⟨y, hy.elim (fun hp => Or.inl (hmP y hp)) (fun hn => Or.inr (hmN y hn)), hyh⟩, hwi⟩
            · have hx1m : x1 ∈ mkLo S₀ := by dsimp [mkLo]; rw [List.mem_append, if_neg ha]; exact Or.inl List.mem_cons_self
              exact ⟨u1, ⟨x1, hmal x1 hx1m, hx1h⟩, hu1i⟩
          have hac2 : ActiveSub D.forest (sampleHomes D m) c2 := by
            by_cases ha : ActiveSub D.forest F0 c2
            · obtain ⟨w, ⟨y, hy, hyh⟩, hwi⟩ := ha
              exact ⟨w, ⟨y, hy.elim (fun hp => Or.inl (hmP y hp)) (fun hn => Or.inr (hmN y hn)), hyh⟩, hwi⟩
            · have hx2m : x2 ∈ mkLo S₀ := by dsimp [mkLo]; rw [List.mem_append, if_neg ha]; exact Or.inr List.mem_cons_self
              exact ⟨u2, ⟨x2, hmal x2 hx2m, hx2h⟩, hu2i⟩
          exact Or.inr ⟨c1, c2, hc12, hc1p, hc2p, hac1, hac2⟩
        · intro alHi hsub0 hHi_out
          let m := addVerts4tM1 s S₀ hsub0 (mkLo S₀ ++ alHi)
          have hnot_Fm_lo : ¬ sampleHomes D m pLo :=
            fun h => hFs_lo (sampleHomes_mono_u9 D (subsample_addVerts4tM1 s S₀ hsub0 _) pLo h)
          have hbr_pred : ∀ z ∈ mkLo S₀,
              ∃ q, ParentStep D.forest pLo q ∧ InSubtree D.forest q (home D z) ∧
                ∀ y, (m.pos y ∨ m.neg y) → InSubtree D.forest q (home D y) → y = z := by
            intro z hz; dsimp [mkLo] at hz; rw [List.mem_append] at hz
            rcases hz with h1 | h2
            · by_cases ha : ActiveSub D.forest F0 c1
              · rw [if_pos ha] at h1; simp at h1
              · rw [if_neg ha] at h1; simp at h1; subst z
                refine ⟨c1, hc1p, hx1h ▸ hu1i, ?_⟩
                intro y hy hyc
                have hy0_or_al : (S₀.pos y ∨ S₀.neg y) ∨ y ∈ mkLo S₀ ++ alHi := by
                  rcases hy with (hp0 | ⟨hya, _⟩) | (hn0 | ⟨hya, _⟩)
                  · exact Or.inl (Or.inl hp0)
                  · exact Or.inr hya
                  · exact Or.inl (Or.inr hn0)
                  · exact Or.inr hya
                rcases hy0_or_al with hy0 | hya
                · exact False.elim (ha ⟨home D y, ⟨y, hy0, rfl⟩, hyc⟩)
                · rcases List.mem_append.mp hya with hlo | hhi
                  · dsimp [mkLo] at hlo; rw [List.mem_append] at hlo
                    rcases hlo with h1' | h2'
                    · rw [if_neg ha] at h1'; simp at h1'; exact h1'
                    · split at h2'
                      · simp at h2'
                      · simp at h2'; subst h2'
                        exact False.elim (children_subtrees_disjoint hc1p hc2p hc12 hyc (hx2h ▸ hu2i))
                  · exact False.elim (hHi_out y hhi (inSubtree_trans (inSubtree_of_parent hc1p) hyc))
            · by_cases ha : ActiveSub D.forest F0 c2
              · rw [if_pos ha] at h2; simp at h2
              · rw [if_neg ha] at h2; simp at h2; subst z
                refine ⟨c2, hc2p, hx2h ▸ hu2i, ?_⟩
                intro y hy hyc
                have hy0_or_al : (S₀.pos y ∨ S₀.neg y) ∨ y ∈ mkLo S₀ ++ alHi := by
                  rcases hy with (hp0 | ⟨hya, _⟩) | (hn0 | ⟨hya, _⟩)
                  · exact Or.inl (Or.inl hp0)
                  · exact Or.inr hya
                  · exact Or.inl (Or.inr hn0)
                  · exact Or.inr hya
                rcases hy0_or_al with hy0 | hya
                · exact False.elim (ha ⟨home D y, ⟨y, hy0, rfl⟩, hyc⟩)
                · rcases List.mem_append.mp hya with hlo | hhi
                  · dsimp [mkLo] at hlo; rw [List.mem_append] at hlo
                    rcases hlo with h1' | h2'
                    · split at h1'
                      · simp at h1'
                      · simp at h1'; subst h1'
                        exact False.elim (children_subtrees_disjoint hc1p hc2p hc12 (hx1h ▸ hu1i) hyc)
                    · rw [if_neg ha] at h2'; simp at h2'; exact h2'
                  · exact False.elim (hHi_out y hhi (inSubtree_trans (inSubtree_of_parent hc2p) hyc))
          have hMbr_both : ∀ x ∈ mkLo S₀,
              (m.pos x → x ∈ M_br D m pLo) ∧
              (m.neg x → x ∈ M_br D (flipSample m) pLo) := by
            intro x hx
            obtain ⟨q, hqp, hqx, hqu⟩ := hbr_pred x hx
            constructor
            · intro hxp
              simp only [M_br, List.mem_filter, mem_elems, decide_eq_true_eq]
              exact ⟨hxp, q, hqp, hqx, hqu⟩
            · intro hxn
              simp only [M_br, List.mem_filter, mem_elems, decide_eq_true_eq]
              exact ⟨hxn, q, hqp, hqx, fun y hy => hqu y (by rcases hy with h1 | h2; exact Or.inr h1; exact Or.inl h2)⟩
          constructor
          · intro x hx
            exact ⟨fun hxp => by
                simp only [M_edge, List.mem_filter, mem_elems, decide_eq_true_eq]
                exact ⟨hxp, Or.inl (by rw [if_neg hnot_Fm_lo]; exact (hMbr_both x hx).1 hxp)⟩,
              fun hxn => by
                have hnf : ¬ sampleHomes D (flipSample m) pLo := by
                  rw [sampleHomes_flipSample]; exact hnot_Fm_lo
                simp only [M_edge, List.mem_filter, mem_elems, decide_eq_true_eq]
                exact ⟨hxn, Or.inl (by rw [if_neg hnf]; exact (hMbr_both x hx).2 hxn)⟩⟩
          · intro _ x hx
            constructor
            · intro hxp
              unfold M_lo_strict
              rw [if_neg hnot_Fm_lo]
              exact (hMbr_both x hx).1 hxp
            · intro hxn
              unfold M_lo_strict
              have hnf : ¬ sampleHomes D (flipSample m) pLo := by
                rw [sampleHomes_flipSample]; exact hnot_Fm_lo
              rw [if_neg hnf]
              exact (hMbr_both x hx).2 hxn
  -- Part 2: `mkHi : Sample n → List (Fin n)`
  have hHi : ∃ (mkHi : Sample n → List (Fin n)),
      (∀ (S₁ S₂ : Sample n), Subsample S₁ S₂ → (mkHi S₁).length ≤ (mkHi S₂).length) ∧
      (∀ (S₀ : Sample n) (hsub : Subsample s S₀),
        (mkHi S₀).Nodup ∧ (mkHi S₀).length ≤ 1 ∧
        (∀ x ∈ mkHi S₀, (s.pos x ∨ s.neg x) ∧ ¬ (S₀.pos x ∨ S₀.neg x) ∧ ¬ InSubtree D.forest qHi (home D x)) ∧
        (∀ (m : Sample n), Subsample s m → (∀ y, S₀.pos y → m.pos y) → (∀ y, S₀.neg y → m.neg y) →
          (∀ x ∈ mkHi S₀, m.pos x ∨ m.neg x) →
          ActiveSub D.forest (sampleHomes D m) qHi → VTree D.forest (sampleHomes D m) pHi) ∧
        (∀ (alLo : List (Fin n)) (hsub0 : Subsample s S₀),
          (∀ z ∈ alLo, InSubtree D.forest qHi (home D z)) →
          let m := addVerts4tM1 s S₀ hsub0 (alLo ++ mkHi S₀)
          (∀ x ∈ mkHi S₀,
            (m.pos x → x ∈ M_edge D m pHi pLo) ∧
            (m.neg x → x ∈ M_edge D (flipSample m) pHi pLo)) ∧
          ((∃ y₀, (S₀.pos y₀ ∨ S₀.neg y₀) ∧ InSubtree D.forest pLo (home D y₀)) →
            ∀ x ∈ mkHi S₀,
              (m.pos x → x ∈ M_hi_strict D m pHi pLo) ∧
              (m.neg x → x ∈ M_hi_strict D (flipSample m) pHi pLo)))) := by
    by_cases hFs_hi : Fs pHi
    · obtain ⟨x0, hx0, hx0h⟩ := hFs_hi
      have hx0_nq : ¬ InSubtree D.forest qHi (home D x0) := by
        intro hq
        have h1 := D.forest.parent_depth pHi qHi hqHi.1
        have h2 := inSubtree_depth_le hq
        rw [hx0h] at h2; omega
      let mkHi (S₀ : Sample n) : List (Fin n) := if VTree D.forest (sampleHomes D S₀) pHi then [] else [x0]
      refine ⟨mkHi, ?_, ?_⟩
      · intro S₁ S₂ h12
        dsimp [mkHi]
        by_cases h2 : VTree D.forest (sampleHomes D S₂) pHi
        · rw [if_pos h2, if_pos (vTree_mono (sampleHomes_mono_u9 D h12) pHi h2)]; exact Nat.le_refl _
        · rw [if_neg h2]; split <;> simp
      · intro S₀ hsub
        refine ⟨by dsimp [mkHi]; split <;> simp, by dsimp [mkHi]; split <;> simp, ?_, ?_, ?_⟩
        · intro z hz; dsimp [mkHi] at hz
          by_cases h0 : VTree D.forest (sampleHomes D S₀) pHi
          · rw [if_pos h0] at hz; simp at hz
          · rw [if_neg h0] at hz; simp at hz; subst z
            exact ⟨hx0, fun h => h0 (Or.inl ⟨x0, h, hx0h⟩), hx0_nq⟩
        · intro m _ hmP hmN hmal _
          by_cases h0 : VTree D.forest (sampleHomes D S₀) pHi
          · exact vTree_mono (fun u ⟨y, hy, hyh⟩ => ⟨y, hy.elim (fun hp => Or.inl (hmP y hp)) (fun hn => Or.inr (hmN y hn)), hyh⟩) pHi h0
          · have hx0m : x0 ∈ mkHi S₀ := by dsimp [mkHi]; rw [if_neg h0]; exact List.mem_cons_self
            exact Or.inl ⟨x0, hmal x0 hx0m, hx0h⟩
        · intro alLo hsub0 hLo_in_q
          let m := addVerts4tM1 s S₀ hsub0 (alLo ++ mkHi S₀)
          have hcore : ∀ x ∈ mkHi S₀, ¬ VTree D.forest (sampleHomes D S₀) pHi ∧ x = x0 ∧
              (∀ y, (m.pos y ∨ m.neg y) → home D y = pHi → y = x0) := by
            intro z hz
            by_cases h0 : VTree D.forest (sampleHomes D S₀) pHi
            · dsimp [mkHi] at hz; rw [if_pos h0] at hz; simp at hz
            · dsimp [mkHi] at hz; rw [if_neg h0] at hz; simp at hz; subst z
              refine ⟨h0, rfl, ?_⟩
              intro y hy hyh
              have hy0_or_al : (S₀.pos y ∨ S₀.neg y) ∨ y ∈ alLo ++ mkHi S₀ := by
                rcases hy with (hp0 | ⟨hya, _⟩) | (hn0 | ⟨hya, _⟩)
                · exact Or.inl (Or.inl hp0)
                · exact Or.inr hya
                · exact Or.inl (Or.inr hn0)
                · exact Or.inr hya
              rcases hy0_or_al with hy0 | hya
              · exact False.elim (h0 (Or.inl ⟨y, hy0, hyh⟩))
              · rcases List.mem_append.mp hya with h1 | h2
                · have hdep1 := D.forest.parent_depth pHi qHi hqHi.1
                  have hdep2 := inSubtree_depth_le (hLo_in_q y h1)
                  rw [hyh] at hdep2; omega
                · dsimp [mkHi] at h2; rw [if_neg h0] at h2; simp at h2; exact h2
          constructor
          · intro x hx
            obtain ⟨h0, heqx, huniq⟩ := hcore x hx
            subst x
            have hFm_hi : sampleHomes D m pHi := ⟨x0, by
              rcases hx0 with hp | hn
              · exact Or.inl (Or.inr ⟨List.mem_append.mpr (Or.inr (by dsimp [mkHi]; rw [if_neg h0]; exact List.mem_cons_self)), hp⟩)
              · exact Or.inr (Or.inr ⟨List.mem_append.mpr (Or.inr (by dsimp [mkHi]; rw [if_neg h0]; exact List.mem_cons_self)), hn⟩), hx0h⟩
            constructor
            · intro hxp
              have hMat : x0 ∈ M_at D m pHi := by
                simp only [M_at, List.mem_filter, mem_elems, decide_eq_true_eq]
                exact ⟨hxp, hx0h, huniq⟩
              simp only [M_edge, List.mem_filter, mem_elems, decide_eq_true_eq]
              exact ⟨hxp, Or.inr (by rw [if_pos hFm_hi]; exact hMat)⟩
            · intro hxn
              have hFm_flip : sampleHomes D (flipSample m) pHi := by
                rw [sampleHomes_flipSample]; exact hFm_hi
              have hMat : x0 ∈ M_at D (flipSample m) pHi := by
                simp only [M_at, List.mem_filter, mem_elems, decide_eq_true_eq]
                exact ⟨hxn, hx0h, fun y hy => huniq y (by rcases hy with h1 | h2; exact Or.inr h1; exact Or.inl h2)⟩
              simp only [M_edge, List.mem_filter, mem_elems, decide_eq_true_eq]
              exact ⟨hxn, Or.inr (by rw [if_pos hFm_flip]; exact hMat)⟩
          · rintro ⟨y₀, hy₀0, hy₀i⟩ x hx
            obtain ⟨h0, heqx, huniq⟩ := hcore x hx
            subst x
            have hFm_hi : sampleHomes D m pHi := ⟨x0, by
              rcases hx0 with hp | hn
              · exact Or.inl (Or.inr ⟨List.mem_append.mpr (Or.inr (by dsimp [mkHi]; rw [if_neg h0]; exact List.mem_cons_self)), hp⟩)
              · exact Or.inr (Or.inr ⟨List.mem_append.mpr (Or.inr (by dsimp [mkHi]; rw [if_neg h0]; exact List.mem_cons_self)), hn⟩), hx0h⟩
            have hnot_br : ¬ IsBranch D.forest (sampleHomes D m) pHi := by
              rintro ⟨c1, c2, hc12, hc1p, hc2p, ha1, ha2⟩
              have hex_c : ∃ c', c' ≠ qHi ∧ ParentStep D.forest pHi c' ∧ ActiveSub D.forest (sampleHomes D m) c' := by
                by_cases h1 : c1 = qHi
                · exact ⟨c2, h1 ▸ hc12.symm, hc2p, ha2⟩
                · exact ⟨c1, h1, hc1p, ha1⟩
              obtain ⟨c', hc'ne, hc'p, ⟨w, ⟨y, hym, hyh⟩, hwi⟩⟩ := hex_c
              have hy_c' : InSubtree D.forest c' (home D y) := hyh.symm ▸ hwi
              have hy0_or_al : (S₀.pos y ∨ S₀.neg y) ∨ y ∈ alLo ++ mkHi S₀ := by
                rcases hym with (hp0 | ⟨hya, _⟩) | (hn0 | ⟨hya, _⟩)
                · exact Or.inl (Or.inl hp0)
                · exact Or.inr hya
                · exact Or.inl (Or.inr hn0)
                · exact Or.inr hya
              have hy0 : S₀.pos y ∨ S₀.neg y := by
                rcases hy0_or_al with hS | hya
                · exact hS
                · rcases List.mem_append.mp hya with h1 | h2
                  · exact False.elim (children_subtrees_disjoint hc'p hqHi.1 hc'ne hy_c' (hLo_in_q y h1))
                  · dsimp [mkHi] at h2; rw [if_neg h0] at h2; simp at h2; subst y
                    have hdep1 := D.forest.parent_depth pHi c' hc'p
                    have hdep2 := inSubtree_depth_le hy_c'
                    rw [hx0h] at hdep2; omega
              have ha_c' : ActiveSub D.forest (sampleHomes D S₀) c' := ⟨home D y, ⟨y, hy0, rfl⟩, hy_c'⟩
              have ha_q : ActiveSub D.forest (sampleHomes D S₀) qHi :=
                ⟨home D y₀, ⟨y₀, hy₀0, rfl⟩, inSubtree_trans hqHi.2 hy₀i⟩
              exact h0 (Or.inr ⟨c', qHi, hc'ne, hc'p, hqHi.1, ha_c', ha_q⟩)
            constructor
            · intro hxp
              unfold M_hi_strict
              rw [if_pos hFm_hi, if_pos hnot_br]
              simp only [M_at, List.mem_filter, mem_elems, decide_eq_true_eq]
              exact ⟨hxp, hx0h, huniq⟩
            · intro hxn
              unfold M_hi_strict
              have hFm_flip : sampleHomes D (flipSample m) pHi := by
                rw [sampleHomes_flipSample]; exact hFm_hi
              have hnb_flip : ¬ IsBranch D.forest (sampleHomes D (flipSample m)) pHi := by
                rw [sampleHomes_flipSample]; exact hnot_br
              rw [if_pos hFm_flip, if_pos hnb_flip]
              simp only [M_at, List.mem_filter, mem_elems, decide_eq_true_eq]
              exact ⟨hxn, hx0h, fun y hy => huniq y (by rcases hy with h1 | h2; exact Or.inr h1; exact Or.inl h2)⟩
    · -- `¬ Fs pHi`: pure branch node in `Fs`
      have hBr_hi : IsBranch D.forest Fs pHi := hV_hi_s.resolve_left hFs_hi
      obtain ⟨c1, c2, hc12, hc1p, hc2p, ⟨u1, ⟨x1, hx1, hx1h⟩, hu1i⟩, ⟨u2, ⟨x2, hx2, hx2h⟩, hu2i⟩⟩ := hBr_hi
      have hex_other : ∃ c' u' x', c' ≠ qHi ∧ ParentStep D.forest pHi c' ∧
          (s.pos x' ∨ s.neg x') ∧ home D x' = u' ∧ InSubtree D.forest c' u' := by
        by_cases h1 : c1 = qHi
        · exact ⟨c2, u2, x2, h1 ▸ hc12.symm, hc2p, hx2, hx2h, hu2i⟩
        · exact ⟨c1, u1, x1, h1, hc1p, hx1, hx1h, hu1i⟩
      obtain ⟨c', u', x', hc'ne, hc'p, hx', hx'h, hu'i⟩ := hex_other
      have hx'_nq : ¬ InSubtree D.forest qHi (home D x') := fun hq =>
        children_subtrees_disjoint hc'p hqHi.1 hc'ne (hx'h ▸ hu'i) hq
      let mkHi (S₀ : Sample n) : List (Fin n) := if ActiveSub D.forest (sampleHomes D S₀) c' then [] else [x']
      refine ⟨mkHi, ?_, ?_⟩
      · intro S₁ S₂ h12
        dsimp [mkHi]
        by_cases ha : ActiveSub D.forest (sampleHomes D S₂) c'
        · rw [if_pos ha, if_pos (activeSub_mono_u9 (sampleHomes_mono_u9 D h12) c' ha)]; exact Nat.le_refl _
        · rw [if_neg ha]; split <;> simp
      · intro S₀ hsub
        refine ⟨by dsimp [mkHi]; split <;> simp, by dsimp [mkHi]; split <;> simp, ?_, ?_, ?_⟩
        · intro z hz; dsimp [mkHi] at hz
          by_cases ha : ActiveSub D.forest (sampleHomes D S₀) c'
          · rw [if_pos ha] at hz; simp at hz
          · rw [if_neg ha] at hz; simp at hz; subst z
            exact ⟨hx', fun h0 => ha ⟨u', ⟨x', h0, hx'h⟩, hu'i⟩, hx'_nq⟩
        · intro m _ hmP hmN hmal hqAct
          have hac' : ActiveSub D.forest (sampleHomes D m) c' := by
            by_cases ha : ActiveSub D.forest (sampleHomes D S₀) c'
            · obtain ⟨w, ⟨y, hy, hyh⟩, hwi⟩ := ha
              exact ⟨w, ⟨y, hy.elim (fun hp => Or.inl (hmP y hp)) (fun hn => Or.inr (hmN y hn)), hyh⟩, hwi⟩
            · have hx'm : x' ∈ mkHi S₀ := by dsimp [mkHi]; rw [if_neg ha]; exact List.mem_cons_self
              exact ⟨u', ⟨x', hmal x' hx'm, hx'h⟩, hu'i⟩
          exact Or.inr ⟨c', qHi, hc'ne, hc'p, hqHi.1, hac', hqAct⟩
        · intro alLo hsub0 hLo_in_q
          let m := addVerts4tM1 s S₀ hsub0 (alLo ++ mkHi S₀)
          have hnot_Fm_hi : ¬ sampleHomes D m pHi :=
            fun h => hFs_hi (sampleHomes_mono_u9 D (subsample_addVerts4tM1 s S₀ hsub0 _) pHi h)
          have hMoth_both : ∀ x ∈ mkHi S₀,
              (m.pos x → x ∈ M_other D m pHi qHi) ∧
              (m.neg x → x ∈ M_other D (flipSample m) pHi qHi) := by
            intro z hz
            by_cases ha : ActiveSub D.forest (sampleHomes D S₀) c'
            · dsimp [mkHi] at hz; rw [if_pos ha] at hz; simp at hz
            · dsimp [mkHi] at hz; rw [if_neg ha] at hz; simp at hz; subst z
              have huniq : ∀ y, (m.pos y ∨ m.neg y) → InSubtree D.forest c' (home D y) → y = x' := by
                intro y hy hyc
                have hy0_or_al : (S₀.pos y ∨ S₀.neg y) ∨ y ∈ alLo ++ mkHi S₀ := by
                  rcases hy with (hp0 | ⟨hya, _⟩) | (hn0 | ⟨hya, _⟩)
                  · exact Or.inl (Or.inl hp0)
                  · exact Or.inr hya
                  · exact Or.inl (Or.inr hn0)
                  · exact Or.inr hya
                rcases hy0_or_al with hy0 | hya
                · exact False.elim (ha ⟨home D y, ⟨y, hy0, rfl⟩, hyc⟩)
                · rcases List.mem_append.mp hya with h1 | h2
                  · exact False.elim (children_subtrees_disjoint hc'p hqHi.1 hc'ne hyc (hLo_in_q y h1))
                  · dsimp [mkHi] at h2; rw [if_neg ha] at h2; simp at h2; exact h2
              constructor
              · intro hxp
                simp only [M_other, List.mem_filter, mem_elems, decide_eq_true_eq]
                exact ⟨hxp, c', hc'ne, hc'p, hx'h ▸ hu'i, huniq⟩
              · intro hxn
                simp only [M_other, List.mem_filter, mem_elems, decide_eq_true_eq]
                exact ⟨hxn, c', hc'ne, hc'p, hx'h ▸ hu'i, fun y hy => huniq y (by rcases hy with h1 | h2; exact Or.inr h1; exact Or.inl h2)⟩
          constructor
          · intro x hx
            exact ⟨fun hxp => by
                simp only [M_edge, List.mem_filter, mem_elems, decide_eq_true_eq]
                exact ⟨hxp, Or.inr (by rw [if_neg hnot_Fm_hi]; exact (hMoth_both x hx).1 hxp)⟩,
              fun hxn => by
                have hnf : ¬ sampleHomes D (flipSample m) pHi := by
                  rw [sampleHomes_flipSample]; exact hnot_Fm_hi
                simp only [M_edge, List.mem_filter, mem_elems, decide_eq_true_eq]
                exact ⟨hxn, Or.inr (by rw [if_neg hnf]; exact (hMoth_both x hx).2 hxn)⟩⟩
          · intro _ x hx
            constructor
            · intro hxp
              unfold M_hi_strict
              rw [if_neg hnot_Fm_hi]
              exact (hMoth_both x hx).1 hxp
            · intro hxn
              unfold M_hi_strict
              have hnf : ¬ sampleHomes D (flipSample m) pHi := by
                rw [sampleHomes_flipSample]; exact hnot_Fm_hi
              rw [if_neg hnf]
              exact (hMoth_both x hx).2 hxn
  obtain ⟨mkLo, hLo_mono, hLo_spec⟩ := hLo
  obtain ⟨mkHi, hHi_mono, hHi_spec⟩ := hHi
  refine ⟨mkLo, mkHi, fun S₁ S₂ h12 => ⟨hLo_mono S₁ S₂ h12, hHi_mono S₁ S₂ h12⟩, ?_⟩
  intro S₀ hsub
  obtain ⟨hLo_nd, hLo_len2, hLo_in, hLo_abs, hLo_V, hLo_M⟩ := hLo_spec S₀ hsub
  obtain ⟨hHi_nd, hHi_len1, hHi_in, hHi_V, hHi_M⟩ := hHi_spec S₀ hsub
  let alLo := mkLo S₀
  let alHi := mkHi S₀
  let al := alLo ++ alHi
  let m := addVerts4tM1 s S₀ hsub al
  have hsub_m : Subsample s m := subsample_addVerts4tM1 s S₀ hsub al
  have hdisj_lh : ∀ x ∈ alLo, x ∉ alHi := fun x hxLo hxHi =>
    (hHi_in x hxHi).2.2 (inSubtree_trans hqHi.2 (hLo_in x hxLo).2.2)
  have hal_nd : al.Nodup := List.nodup_append.mpr ⟨hLo_nd, hHi_nd, fun x hx y hy heq =>
    hdisj_lh x hx (heq ▸ hy)⟩
  have hal_len3 : al.length ≤ 3 := by dsimp [al, alLo, alHi]; rw [List.length_append]; omega
  have hal_in : ∀ x ∈ al, (s.pos x ∨ s.neg x) ∧ ¬ (S₀.pos x ∨ S₀.neg x) := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact ⟨(hLo_in x h1).1, (hLo_in x h1).2.1⟩
    · exact ⟨(hHi_in x h2).1, (hHi_in x h2).2.1⟩
  have hmal : ∀ x ∈ al, m.pos x ∨ m.neg x := fun x hx =>
    (hal_in x hx).1.elim (fun hp => Or.inl (Or.inr ⟨hx, hp⟩)) (fun hn => Or.inr (Or.inr ⟨hx, hn⟩))
  have hV_lo : VTree D.forest (sampleHomes D m) pLo :=
    hLo_V m hsub_m (fun _ h => Or.inl h) (fun _ h => Or.inl h)
      (fun x hx => hmal x (List.mem_append.mpr (Or.inl hx)))
  have hqAct : ActiveSub D.forest (sampleHomes D m) qHi := by
    obtain ⟨w, hw, hwi⟩ := vTree_activeSub hV_lo
    exact ⟨w, hw, inSubtree_trans hqHi.2 hwi⟩
  have hV_hi : VTree D.forest (sampleHomes D m) pHi :=
    hHi_V m hsub_m (fun _ h => Or.inl h) (fun _ h => Or.inl h)
      (fun x hx => hmal x (List.mem_append.mpr (Or.inr hx))) hqAct
  have hedge_m : (pHi, pLo) ∈ vEdges D.forest (sampleHomes D m) := by
    rw [mem_vEdges]
    refine ⟨hV_lo, ?_⟩
    rw [vPar_eq_some_iff]
    refine ⟨hstr, hV_hi, fun z hzp hzl hVz => hno_mid z hzp hzl (vTree_mono (sampleHomes_mono_u9 D hsub_m) z hVz)⟩
  have hLo_M' := hLo_M alHi hsub (fun z hz hlo => (hHi_in z hz).2.2 (inSubtree_trans hqHi.2 hlo))
  have hHi_M' := hHi_M alLo hsub (fun z hz => inSubtree_trans hqHi.2 (hLo_in z hz).2.2)
  refine ⟨hal_nd, hLo_len2, hHi_len1, hal_len3, hal_in, hLo_abs, hedge_m, ?_, ?_, ?_⟩
  · intro x hx hxp
    rcases List.mem_append.mp hx with h1 | h2
    · exact (hLo_M'.1 x h1).1 hxp
    · exact (hHi_M'.1 x h2).1 hxp
  · intro x hx hxn
    rcases List.mem_append.mp hx with h1 | h2
    · exact (hLo_M'.1 x h1).2 hxn
    · exact (hHi_M'.1 x h2).2 hxn
  · intro hmeet
    exact ⟨fun x hx hxp => (hLo_M'.2 hmeet x hx).1 hxp,
           fun x hx hxn => (hLo_M'.2 hmeet x hx).2 hxn,
           fun x hx hxp => (hHi_M'.2 hmeet x hx).1 hxp,
           fun x hx hxn => (hHi_M'.2 hmeet x hx).2 hxn⟩

/-! ### Canonical `wStar`, `ValidCfgVT4tM1`, `OriginVT4tM1`, and Main `k = 4t - 1` Theorem -/

/-- Canonical wall vertex `wStar` for `excess1` minimization (zero extra bits). -/
noncomputable def cfgWStarVT4tM1 {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (base : Fin n) : CandVT4tM1 a n → Fin n
  | .modeA sp _ _ => (elems (evalVTCut D sp).wall).headD base
  | .tight1 sp _ _ z1 =>
      ((elems (evalVTCut D sp).wall).filter (fun w => decide (w ≠ z1))).headD base
  | .tight2 pHi pLo _ _ z1 z2 _ =>
      ((elems (evalVTCut D (.bridge pHi pLo)).wall).filter
        (fun w => decide (w ≠ z1 ∧ w ≠ z2))).headD base

/-- Decoder-checkable validity predicate for `(c', r')` given `(m, cfg)`. -/
def ValidCfgVT4tM1 {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (m : Sample n) : CandVT4tM1 a n → Fin n → Nat → Prop
  | .modeA sp uList oList, c', r' =>
      let S := evalVTCut D sp
      S.left c' ∧
      Subset (exitCore S (fun z => z ∈ oList) (fun y => y ∈ uList)) (Ball G c' (r' : Int)) ∧
      (∀ y, m.neg y → ¬ Ball G c' (r' : Int) y)
  | .tight1 sp uList oList z1, c', r' =>
      let S := evalVTCut D sp
      let U : VertexSet n := fun y => y ∈ uList
      S.left c' ∧
      Subset (exitCore S (fun z => z ∈ oList) U) (Ball G c' (r' : Int)) ∧
      (∀ y, m.neg y → ¬ Ball G c' (r' : Int) y) ∧
      ExitTightSlack S U z1 0 c' r'
  | .tight2 pHi pLo uList oList z1 z2 s2, c', r' =>
      let S := evalVTCut D (.bridge pHi pLo)
      let U : VertexSet n := fun y => y ∈ uList
      S.left c' ∧
      Subset (exitCore S (fun z => z ∈ oList) U) (Ball G c' (r' : Int)) ∧
      (∀ y, m.neg y → ¬ Ball G c' (r' : Int) y) ∧
      ExitTightSlack S U z1 0 c' r' ∧
      ExitTightSlack S U z2 s2 c' r'

private structure OriginVT4tM1 {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (base : Fin n) where
  small : Sample n
  cfg : CandVT4tM1 a n
  mem_cands : cfg ∈ buildCandsVT4tM1 D small
  hp1 : 1 ≤ (elems small.pos).length
  hp2 : (elems small.pos).length ≤ 2 * t + 2
  htot : (elems small.pos).length + (elems small.neg).length ≤ 4 * t - 1
  c : Fin n
  r : Nat
  valid : ValidCfgVT4tM1 D small cfg c r
  min_exc : ∀ c'' r'', ValidCfgVT4tM1 D small cfg c'' r'' →
    excess1 G (cfgWStarVT4tM1 D base cfg) c r ≤ excess1 G (cfgWStarVT4tM1 D base cfg) c'' r''

/-- **Main Proper `k = 4t - 1` Binary Virtual-Tree Compression Theorem** (for all `t ≥ 2`):
    Combines Mode A, 1-Anchor Absorption (`|U| ≥ t + 1`), 2-Gate `tight1`, 3-Gate `tight2`
    (with `M_lo_strict` / `M_hi_strict` zero-overhead anchor filtering), and variable-length
    bitstrings `varWord`. -/
private theorem arith_6a_neg_le {t v al n ap an : Nat} (ht : 2 ≤ t) (hv : v ≤ 2 * t - 1) (hal : al ≤ 3)
    (hn : n = v + an) (hpart : ap + an = al) : n ≤ 2 * t + 2 := by omega

private theorem arith_6b_cases {t w u v al p n ap an sz : Nat} (ht : 2 ≤ t) (hw : w ≤ 2 * t)
    (huw : u ≤ w) (hvw : v ≤ w - 1) (hal : al ≤ 3) (habs : t + 1 ≤ u → al ≤ 2)
    (hp : p = u + ap) (hn : n = v + an) (hpart : ap + an = al) (hsz : sz = p + n)
    (hnot : ¬ sz ≤ 4 * t - 1) :
    (u = 2 * t ∨ u = 2 * t - 1 ∨ (t = 2 ∧ u = 2)) ∧ w = 2 * t := by
  by_cases h : t + 1 ≤ u
  · have := habs h; omega
  · omega

private theorem arith_6b1_sz_eq {t u va vt1 alA alT1 pA nA apA anA szA pT1 nT1 apT1 anT1 szT1 : Nat}
    (hva_vt1 : va ≤ vt1 + 1) (hmono : alA ≤ alT1)
    (hpA : pA = u + apA) (hnA : nA = va + anA) (hpartA : apA + anA = alA) (hszA : szA = pA + nA)
    (hnotA : ¬ szA ≤ 4 * t - 1)
    (hpT1 : pT1 = u + apT1) (hnT1 : nT1 = vt1 + anT1) (hpartT1 : apT1 + anT1 = alT1) (hszT1 : szT1 = pT1 + nT1)
    (hokT1 : szT1 ≤ 4 * t - 1) :
    pT1 + nT1 = 4 * t - 1 := by omega

private theorem arith_6b1_range {t u al ap an p : Nat}
    (ht : 2 ≤ t) (hu : u = 2 * t - 1) (hal2 : al ≤ 2) (hp : p = u + ap) (hpart : ap + an = al) :
    2 * t - 1 ≤ p ∧ p ≤ 2 * t + 1 := by omega

private theorem arith_6b2_entry {t u vt1 alT1 pT1 nT1 apT1 anT1 szT1 : Nat}
    (ht : 2 ≤ t) (hu : u ≤ 2 * t) (hvt1 : vt1 ≤ 2 * t - 2) (hal3 : alT1 ≤ 3)
    (habs : t + 1 ≤ u → alT1 ≤ 2)
    (hpT1 : pT1 = u + apT1) (hnT1 : nT1 = vt1 + anT1) (hpartT1 : apT1 + anT1 = alT1) (hszT1 : szT1 = pT1 + nT1)
    (hnotT1 : ¬ szT1 ≤ 4 * t - 1) :
    u = 2 * t ∧ vt1 = 2 * t - 2 ∧ alT1 = 2 := by
  by_cases h : t + 1 ≤ u
  · have := habs h; omega
  · omega

private theorem arith_6b2_vt2 {t a b : Nat} (ht : 2 ≤ t) (ha : a = 2 * t - 2) (hb : b ≤ 2 * t - 3)
    (hab : a ≤ b + 1) : b = 2 * t - 3 := by omega

private theorem arith_6b2_lo_hi {aLo aHi t1 : Nat} (ht1 : t1 = 2) (hmono : t1 ≤ aLo + aHi)
    (hlo : aLo ≤ 1) (hhi : aHi ≤ 1) : aLo + aHi = 2 ∧ aLo = 1 ∧ aHi = 1 := by omega

private theorem arith_6b2_counts {t u v al p n ap an sz : Nat} (ht : 2 ≤ t) (hu : u = 2 * t)
    (hv : v = 2 * t - 3) (hal : al = 2) (hp : p = u + ap) (hn : n = v + an)
    (hpart : ap + an = al) (hsz : sz = p + n) :
    p + n = 4 * t - 1 ∧ (2 * t ≤ p ∧ p ≤ 2 * t + 2) ∧ 1 ≤ p ∧ p + n ≤ 4 * t - 1 ∧ sz ≤ 4 * t - 1 := by omega

theorem proper_point_budget_vt_4t_minus_1 {n t : Nat} (ht : 2 ≤ t) (hn : 1 ≤ n)
    (G : Graph n) (tw : TreewidthAtMost G t) :
    Nonempty (ProperCompression n G (4 * t - 1) (varBits (maxStatesVT4tM1 t))) := by
  classical
  have ht1 : 1 ≤ t := by omega
  let base : Fin n := ⟨0, hn⟩
  obtain ⟨a₀, ⟨D₀⟩⟩ := tw
  obtain ⟨a, D, hbin⟩ := exists_binary_tree_decomposition D₀
  let b := varBits (maxStatesVT4tM1 t)
  let msgFn (p : OriginVT4tM1 D base) : Msg n :=
    (p.small, encodeVarIdx (buildCandsVT4tM1 D p.small) p.cfg)
  apply of_fibers base msgFn (fun p => Ball G p.c (p.r : Int)) (fun _ => ⟨_, _, fun _ => Iff.rfl⟩)
  intro s ⟨B, ⟨c, r, hB⟩, hb⟩ ⟨x₀, hx₀⟩
  have hB_eq : B = Ball G c r := funext fun y => propext (hB y)
  subst hB_eq
  have hr_nonneg : 0 ≤ r := (hb.1 x₀ hx₀).1
  have hr_cast : ((r.toNat : Nat) : Int) = r := Int.toNat_of_nonneg hr_nonneg
  have hb_nat : Realizes (Ball G c (r.toNat : Int)) s := hr_cast.symm ▸ hb
  let Fs := sampleHomes D s
  have hFs_ne : ∃ u, Fs u := ⟨home D x₀, x₀, Or.inl hx₀, rfl⟩
  -- Helper 1: finish any Mode A witness (for any realizing ball `(c_cur, r_cur)`).
  have finish_modeA : ∀ (c_cur : Fin n) (r_cur : Nat),
      Realizes (Ball G c_cur (r_cur : Int)) s →
      ∀ (sp : VTCutSpec a) (m : Sample n) (uList oList : List (Fin n)) (O U : VertexSet n),
      let S_cut := evalVTCut D sp
      let w₀ := (elems S_cut.wall).headD base
      Subsample s m →
      (∀ y, y ∈ uList ↔ U y) →
      (O = fun z => z ∈ oList) →
      S_cut.left c_cur →
      Subset (supp s) S_cut.right →
      Subset s.pos (exitCore S_cut O U) →
      Subset (exitCore S_cut O U) (Ball G c_cur (r_cur : Int)) →
      (∀ w k y, w ≠ w₀ → s.neg y → exitLevel S_cut w k y → ∃ z, m.neg z ∧ exitLevel S_cut w k z) →
      1 ≤ (elems m.pos).length →
      (elems m.pos).length ≤ 2 * t + 2 →
      (elems m.pos).length + (elems m.neg).length ≤ 4 * t - 1 →
      sampleSize m ≤ 4 * t - 1 →
      CandVT4tM1.modeA sp uList oList ∈ buildCandsVT4tM1 D m →
      ∃ p : OriginVT4tM1 D base,
        (∃ z, supp p.small z) ∧ Subsample s p.small ∧
        sampleSize p.small ≤ 4 * t - 1 ∧ (msgFn p).2.length ≤ b ∧
        ∀ p', msgFn p' = msgFn p → Realizes (Ball G p'.c (p'.r : Int)) s := by
    intro c_cur r_cur hb_cur sp m uList oList O U S_cut w₀ hsub_m huList_iff hO_eq
      hl_c hr_s hlower hupper hnear hp1 hp2 htot hsz hcfg_mem
    let cfg := CandVT4tM1.modeA sp uList oList
    have hU_fun : (fun y => y ∈ uList) = U := funext fun y => propext (huList_iff y)
    have hval0 : ValidCfgVT4tM1 D m cfg c_cur r_cur := by
      dsimp [ValidCfgVT4tM1, cfg]
      rw [hU_fun, ← hO_eq]
      exact ⟨hl_c, hupper, fun y hy => hb_cur.2 y (hsub_m.2 y hy)⟩
    have hex_sc : ∃ sc, ∃ c' r', ValidCfgVT4tM1 D m cfg c' r' ∧
        excess1 G (cfgWStarVT4tM1 D base cfg) c' r' = sc := ⟨_, c_cur, r_cur, hval0, rfl⟩
    obtain ⟨sc, ⟨c', r', hval', hsc'⟩, hmin⟩ := nat_least hex_sc
    have hmin' : ∀ c'' r'', ValidCfgVT4tM1 D m cfg c'' r'' →
        excess1 G (cfgWStarVT4tM1 D base cfg) c' r' ≤ excess1 G (cfgWStarVT4tM1 D base cfg) c'' r'' :=
      fun c'' r'' hv => hsc'.symm ▸ hmin _ ⟨c'', r'', hv, rfl⟩
    let orig : OriginVT4tM1 D base := ⟨m, cfg, hcfg_mem, hp1, hp2, htot, c', r', hval', hmin'⟩
    have hlen_cands : (buildCandsVT4tM1 D m).length ≤ 2 ^ (b + 1) - 1 :=
      Nat.le_trans
        (Nat.le_trans (buildCandsVT4tM1_length_le ht D hbin m hp1)
          (vt4tM1StateBound_le_maxStatesVT4tM1 t hp1 hp2 htot))
        (le_two_pow_varBits_sub_one _)
    have hne_m : ∃ z, supp m z := by
      cases hP : elems m.pos with
      | nil => rw [hP] at hp1; simp at hp1
      | cons z _ => exact ⟨z, Or.inl ((mem_elems m.pos z).mp (hP ▸ List.mem_cons_self))⟩
    refine ⟨orig, hne_m, hsub_m, hsz, encodeVarIdx_length_le hlen_cands hcfg_mem, ?_⟩
    intro orig' heq_msg
    obtain ⟨heq_m, heq_bits⟩ := Prod.mk.inj heq_msg
    cases orig' with
    | mk small' cfg' mem' hp1' hp2' htot' c'' r'' val'' min'' =>
      dsimp [msgFn, orig] at heq_m heq_bits
      subst heq_m
      have hcfg_eq : cfg' = cfg := encodeVarIdx_inj mem' hcfg_mem heq_bits
      subst hcfg_eq
      dsimp [ValidCfgVT4tM1, cfg] at val''
      rw [hU_fun, ← hO_eq] at val''
      have hexc_le : excess1 G w₀ c'' r'' ≤ excess1 G w₀ c_cur r_cur := min'' c_cur r_cur hval0
      exact ⟨fun y hy => val''.2.1 y (hlower y hy),
        excludes_exit_min_excess (S := S_cut) (s := s) (kept := small'.neg)
          (wStar := w₀) (c₁ := c_cur) (r₁ := r_cur)
          hb_cur.2 val''.1 (fun y hy => hr_s y (Or.inr hy)) hexc_le hnear val''.2.2⟩
  -- Helper 2: finish any `tight1` witness (`z1` tight + `wStar1` min-excess).
  have finish_tight1 : ∀ (sp : VTCutSpec a) (m : Sample n) (uList oList : List (Fin n))
      (O U : VertexSet n) (c₁ : Fin n) (r₁ : Nat) (z1 : Fin n),
      let S_cut := evalVTCut D sp
      let w1 := ((elems S_cut.wall).filter (fun w => decide (w ≠ z1))).headD base
      Subsample s m →
      (∀ y, y ∈ uList ↔ U y) →
      (O = fun z => z ∈ oList) →
      S_cut.left c₁ →
      Subset (Ball G c₁ (r₁ : Int)) (Ball G c (r.toNat : Int)) →
      Subset (exitCore S_cut O U) (Ball G c₁ (r₁ : Int)) →
      Subset (supp s) S_cut.right →
      Subset s.pos (exitCore S_cut O U) →
      Within G r₁ c₁ z1 →
      r₁ = dist G c₁ z1 + (exitMinLvl S_cut U z1 - 1) →
      (∀ w k y, w ≠ z1 → w ≠ w1 → s.neg y → exitLevel S_cut w k y → ∃ z, m.neg z ∧ exitLevel S_cut w k z) →
      1 ≤ (elems m.pos).length →
      (elems m.pos).length ≤ 2 * t + 2 →
      (elems m.pos).length + (elems m.neg).length ≤ 4 * t - 1 →
      sampleSize m ≤ 4 * t - 1 →
      CandVT4tM1.tight1 sp uList oList z1 ∈ buildCandsVT4tM1 D m →
      ∃ p : OriginVT4tM1 D base,
        (∃ z, supp p.small z) ∧ Subsample s p.small ∧
        sampleSize p.small ≤ 4 * t - 1 ∧ (msgFn p).2.length ≤ b ∧
        ∀ p', msgFn p' = msgFn p → Realizes (Ball G p'.c (p'.r : Int)) s := by
    intro sp m uList oList O U c₁ r₁ z1 S_cut w1 hsub_m huList_iff hO_eq
      hl₁ hsub₁ hcore₁ hr_s hlower hw_z1 heq_z1 hnear hp1 hp2 htot hsz hcfg_mem
    let cfg := CandVT4tM1.tight1 sp uList oList z1
    have hU_fun : (fun y => y ∈ uList) = U := funext fun y => propext (huList_iff y)
    have havoid₁ : ∀ x, s.neg x → ¬ Ball G c₁ (r₁ : Int) x :=
      fun x hx hhit => hb_nat.2 x hx (hsub₁ x hhit)
    have htight_z1 : ExitTightSlack S_cut U z1 0 c₁ r₁ := by
      intro i hi
      have hd := (dist_spec ⟨i, hi⟩).2 i hi
      omega
    have hval₁ : ValidCfgVT4tM1 D m cfg c₁ r₁ := by
      dsimp [ValidCfgVT4tM1, cfg]
      rw [hU_fun, ← hO_eq]
      exact ⟨hl₁, hcore₁, fun y hy => havoid₁ y (hsub_m.2 y hy), htight_z1⟩
    have hex_sc : ∃ sc, ∃ c' r', ValidCfgVT4tM1 D m cfg c' r' ∧
        excess1 G (cfgWStarVT4tM1 D base cfg) c' r' = sc := ⟨_, c₁, r₁, hval₁, rfl⟩
    obtain ⟨sc, ⟨c', r', hval', hsc'⟩, hmin⟩ := nat_least hex_sc
    have hmin' : ∀ c'' r'', ValidCfgVT4tM1 D m cfg c'' r'' →
        excess1 G (cfgWStarVT4tM1 D base cfg) c' r' ≤ excess1 G (cfgWStarVT4tM1 D base cfg) c'' r'' :=
      fun c'' r'' hv => hsc'.symm ▸ hmin _ ⟨c'', r'', hv, rfl⟩
    let orig : OriginVT4tM1 D base := ⟨m, cfg, hcfg_mem, hp1, hp2, htot, c', r', hval', hmin'⟩
    have hlen_cands : (buildCandsVT4tM1 D m).length ≤ 2 ^ (b + 1) - 1 :=
      Nat.le_trans
        (Nat.le_trans (buildCandsVT4tM1_length_le ht D hbin m hp1)
          (vt4tM1StateBound_le_maxStatesVT4tM1 t hp1 hp2 htot))
        (le_two_pow_varBits_sub_one _)
    have hne_m : ∃ z, supp m z := by
      cases hP : elems m.pos with
      | nil => rw [hP] at hp1; simp at hp1
      | cons z _ => exact ⟨z, Or.inl ((mem_elems m.pos z).mp (hP ▸ List.mem_cons_self))⟩
    refine ⟨orig, hne_m, hsub_m, hsz, encodeVarIdx_length_le hlen_cands hcfg_mem, ?_⟩
    intro orig' heq_msg
    obtain ⟨heq_m, heq_bits⟩ := Prod.mk.inj heq_msg
    cases orig' with
    | mk small' cfg' mem' hp1' hp2' htot' c'' r'' val'' min'' =>
      dsimp [msgFn, orig] at heq_m heq_bits
      subst heq_m
      have hcfg_eq : cfg' = cfg := encodeVarIdx_inj mem' hcfg_mem heq_bits
      subst hcfg_eq
      dsimp [ValidCfgVT4tM1, cfg] at val''
      rw [hU_fun, ← hO_eq] at val''
      have hexc_le : excess1 G w1 c'' r'' ≤ excess1 G w1 c₁ r₁ := min'' c₁ r₁ hval₁
      have hnear' : ∀ w k y, w ≠ z1 → w ≠ z1 → w ≠ w1 → s.neg y → exitLevel S_cut w k y →
          ∃ z, small'.neg z ∧ exitLevel S_cut w k z :=
        fun w k y h1 _ h2 hyn hlv => hnear w k y h1 h2 hyn hlv
      exact ⟨fun y hy => val''.2.1 y (hlower y hy),
        excludes_exit_two_slack_and_min_excess (S := S_cut) (s := s) (U := U) (kept := small'.neg)
          (z₁ := z1) (z₂ := z1) (wStar := w1) (c₁ := c₁) (δ₂ := 0) (r₁ := r₁) (r' := r'')
          havoid₁ hw_z1 heq_z1 hw_z1 (by omega)
          val''.1 (fun y hy => hr_s y (Or.inr hy)) val''.2.2.2 val''.2.2.2 hexc_le hnear' val''.2.2.1⟩
  -- Helper 3: finish any `tight2` witness (`z1` tight + `z2` slack `s2` + `wStar2` min-excess).
  have finish_tight2 : ∀ (pHi pLo : Fin a) (m : Sample n) (uList oList : List (Fin n))
      (O U : VertexSet n) (c₁ : Fin n) (r₁ : Nat) (z1 z2 : Fin n) (s2 : Nat),
      let S_cut := evalVTCut D (.bridge pHi pLo)
      let w2 := ((elems S_cut.wall).filter (fun w => decide (w ≠ z1 ∧ w ≠ z2))).headD base
      Subsample s m →
      (∀ y, y ∈ uList ↔ U y) →
      (O = fun z => z ∈ oList) →
      S_cut.left c₁ →
      Subset (Ball G c₁ (r₁ : Int)) (Ball G c (r.toNat : Int)) →
      Subset (exitCore S_cut O U) (Ball G c₁ (r₁ : Int)) →
      Subset (supp s) S_cut.right →
      Subset s.pos (exitCore S_cut O U) →
      Within G r₁ c₁ z1 →
      r₁ = dist G c₁ z1 + (exitMinLvl S_cut U z1 - 1) →
      Within G r₁ c₁ z2 →
      r₁ = dist G c₁ z2 + (exitMinLvl S_cut U z2 - 1) + s2 →
      (∀ w k y, w ≠ z1 → w ≠ z2 → w ≠ w2 → s.neg y → exitLevel S_cut w k y → ∃ z, m.neg z ∧ exitLevel S_cut w k z) →
      1 ≤ (elems m.pos).length →
      (elems m.pos).length ≤ 2 * t + 2 →
      (elems m.pos).length + (elems m.neg).length ≤ 4 * t - 1 →
      sampleSize m ≤ 4 * t - 1 →
      CandVT4tM1.tight2 pHi pLo uList oList z1 z2 s2 ∈ buildCandsVT4tM1 D m →
      ∃ p : OriginVT4tM1 D base,
        (∃ z, supp p.small z) ∧ Subsample s p.small ∧
        sampleSize p.small ≤ 4 * t - 1 ∧ (msgFn p).2.length ≤ b ∧
        ∀ p', msgFn p' = msgFn p → Realizes (Ball G p'.c (p'.r : Int)) s := by
    intro pHi pLo m uList oList O U c₁ r₁ z1 z2 s2 S_cut w2 hsub_m huList_iff hO_eq
      hl₁ hsub₁ hcore₁ hr_s hlower hw_z1 heq_z1 hw_z2 heq_z2 hnear hp1 hp2 htot hsz hcfg_mem
    let cfg := CandVT4tM1.tight2 pHi pLo uList oList z1 z2 s2
    have hU_fun : (fun y => y ∈ uList) = U := funext fun y => propext (huList_iff y)
    have havoid₁ : ∀ x, s.neg x → ¬ Ball G c₁ (r₁ : Int) x :=
      fun x hx hhit => hb_nat.2 x hx (hsub₁ x hhit)
    have htight_z1 : ExitTightSlack S_cut U z1 0 c₁ r₁ := by
      intro i hi
      have hd := (dist_spec ⟨i, hi⟩).2 i hi
      omega
    have htight_z2 : ExitTightSlack S_cut U z2 s2 c₁ r₁ := by
      intro i hi
      have hd := (dist_spec ⟨i, hi⟩).2 i hi
      omega
    have hval₁ : ValidCfgVT4tM1 D m cfg c₁ r₁ := by
      dsimp [ValidCfgVT4tM1, cfg]
      rw [hU_fun, ← hO_eq]
      exact ⟨hl₁, hcore₁, fun y hy => havoid₁ y (hsub_m.2 y hy), htight_z1, htight_z2⟩
    have hex_sc : ∃ sc, ∃ c' r', ValidCfgVT4tM1 D m cfg c' r' ∧
        excess1 G (cfgWStarVT4tM1 D base cfg) c' r' = sc := ⟨_, c₁, r₁, hval₁, rfl⟩
    obtain ⟨sc, ⟨c', r', hval', hsc'⟩, hmin⟩ := nat_least hex_sc
    have hmin' : ∀ c'' r'', ValidCfgVT4tM1 D m cfg c'' r'' →
        excess1 G (cfgWStarVT4tM1 D base cfg) c' r' ≤ excess1 G (cfgWStarVT4tM1 D base cfg) c'' r'' :=
      fun c'' r'' hv => hsc'.symm ▸ hmin _ ⟨c'', r'', hv, rfl⟩
    let orig : OriginVT4tM1 D base := ⟨m, cfg, hcfg_mem, hp1, hp2, htot, c', r', hval', hmin'⟩
    have hlen_cands : (buildCandsVT4tM1 D m).length ≤ 2 ^ (b + 1) - 1 :=
      Nat.le_trans
        (Nat.le_trans (buildCandsVT4tM1_length_le ht D hbin m hp1)
          (vt4tM1StateBound_le_maxStatesVT4tM1 t hp1 hp2 htot))
        (le_two_pow_varBits_sub_one _)
    have hne_m : ∃ z, supp m z := by
      cases hP : elems m.pos with
      | nil => rw [hP] at hp1; simp at hp1
      | cons z _ => exact ⟨z, Or.inl ((mem_elems m.pos z).mp (hP ▸ List.mem_cons_self))⟩
    refine ⟨orig, hne_m, hsub_m, hsz, encodeVarIdx_length_le hlen_cands hcfg_mem, ?_⟩
    intro orig' heq_msg
    obtain ⟨heq_m, heq_bits⟩ := Prod.mk.inj heq_msg
    cases orig' with
    | mk small' cfg' mem' hp1' hp2' htot' c'' r'' val'' min'' =>
      dsimp [msgFn, orig] at heq_m heq_bits
      subst heq_m
      have hcfg_eq : cfg' = cfg := encodeVarIdx_inj mem' hcfg_mem heq_bits
      subst hcfg_eq
      dsimp [ValidCfgVT4tM1, cfg] at val''
      rw [hU_fun, ← hO_eq] at val''
      have hexc_le : excess1 G w2 c'' r'' ≤ excess1 G w2 c₁ r₁ := min'' c₁ r₁ hval₁
      exact ⟨fun y hy => val''.2.1 y (hlower y hy),
        excludes_exit_two_slack_and_min_excess (S := S_cut) (s := s) (U := U) (kept := small'.neg)
          (z₁ := z1) (z₂ := z2) (wStar := w2) (c₁ := c₁) (δ₂ := s2) (r₁ := r₁) (r' := r'')
          havoid₁ hw_z1 heq_z1 hw_z2 heq_z2
          val''.1 (fun y hy => hr_s y (Or.inr hy)) val''.2.2.2.1 val''.2.2.2.2 hexc_le hnear val''.2.2.1⟩
  -- Helper 4: assemble any non-bridge cut with `kMax ≤ 2` (`|m| ≤ 2t + 3 ≤ 4t - 1` for all `t ≥ 2`!).
  have supply_nonbridge : ∀ (c_cur : Fin n) (r_cur : Nat),
      Realizes (Ball G c_cur (r_cur : Int)) s →
      ∀ (sp : VTCutSpec a) (kMax : Nat),
      kMax ≤ 2 →
      setCard (evalVTCut D sp).wall ≤ t + 1 →
      (evalVTCut D sp).left c_cur →
      Subset (supp s) (evalVTCut D sp).right →
      (∀ (S₀ : Sample n) (hsub0 : Subsample s S₀),
        ∃ (al : List (Fin n)) (posCands : List (Fin n)) (specs : List (VTCutSpec a)),
          let m := addVerts4tM1 s S₀ hsub0 al
          al.Nodup ∧ al.length ≤ kMax ∧
          (∀ x ∈ al, (s.pos x ∨ s.neg x) ∧ ¬ (S₀.pos x ∨ S₀.neg x)) ∧
          (∀ x ∈ al, m.pos x → x ∈ posCands) ∧
          (∃ pred, posCands = (elems m.pos).filter pred) ∧
          sp ∈ specs ∧
          ((elems (addVerts4tM1 s S₀ hsub0 al).neg).length ≤ t + kMax →
            ∀ cand ∈ buildBucketVT4tM1 D (t + 1) (kMax - ((elems (addVerts4tM1 s S₀ hsub0 al).neg).length - t))
              (elems (addVerts4tM1 s S₀ hsub0 al).pos) posCands specs,
            cand ∈ buildCandsVT4tM1 D (addVerts4tM1 s S₀ hsub0 al))) →
      ∃ p : OriginVT4tM1 D base,
        (∃ z, supp p.small z) ∧ Subsample s p.small ∧
        sampleSize p.small ≤ 4 * t - 1 ∧ (msgFn p).2.length ≤ b ∧
        ∀ p', msgFn p' = msgFn p → Realizes (Ball G p'.c (p'.r : Int)) s := by
    intro c_cur r_cur hb_cur sp kMax hkMax_le hwall_le hl_c hr_s hanch
    let S_cut := evalVTCut D sp
    obtain ⟨O, f, oList, hO_wall, hfp, hlower, hupper, hU_card, hO_eq, hO_mem, _⟩ :=
      exit_positive_fibers_tight (S := S_cut) hb_cur hl_c (fun y hy => hr_s y (Or.inl hy))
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
            obtain ⟨w, ⟨k, y, _, hlv⟩, _, _⟩ := (mem_elems V' x).mp (hV ▸ List.mem_cons_self)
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
    let m := addVerts4tM1 s S₀ hsub0 al
    have hsub_m : Subsample s m := subsample_addVerts4tM1 s S₀ hsub0 al
    obtain ⟨hP_len, hN_len, hpart, hsz_m⟩ := addVerts4tM1_counts s S₀ hsub0 al hal_nd hal_in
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
      simp only [uList, outSub, P, alPos, m, addVerts4tM1, S₀, List.mem_filter, mem_elems, decide_eq_true_eq]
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
      exact filter_filter_eq_of_imp_u9 P _ _ fun x _ hx => by
        have hmem_ap := of_decide_eq_true hx
        have hmem_al := (List.mem_filter.mp hmem_ap).1
        have hxp : m.pos x := Or.inr ⟨hmem_al, of_decide_eq_true (List.mem_filter.mp hmem_ap).2⟩
        have hpc := hal_posC x hmem_al hxp
        rw [hpred] at hpc
        exact (List.mem_filter.mp hpc).2
    have hout_le_pc : outSub.length ≤ posCands.length := by
      rw [hout_pc]; exact List.length_filter_le _ _
    have hcfg_buck : CandVT4tM1.modeA sp uList oList ∈
        buildBucketVT4tM1 D (t + 1) (kMax - ((elems m.neg).length - t)) P posCands specs := by
      unfold buildBucketVT4tM1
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
    have hcfg_mem : CandVT4tM1.modeA sp uList oList ∈ buildCandsVT4tM1 D m :=
      hbuck_in (by dsimp only [m] at hN_len ⊢; omega) _ hcfg_buck
    have hnear : ∀ w k y, w ≠ w₀ → s.neg y → exitLevel S_cut w k y →
        ∃ z, m.neg z ∧ exitLevel S_cut w k z := fun w k y hne hyn hlv =>
      ⟨g w, Or.inl ⟨w, ⟨k, y, hyn, hlv⟩, hne, rfl⟩, hclose w k y hyn hlv⟩
    exact finish_modeA c_cur r_cur hb_cur sp m uList oList O U hsub_m huList_iff hO_eq
      hl_c hr_s hlower hupper hnear (by change 1 ≤ P.length; omega)
      (by change P.length ≤ 2 * t + 2; omega) (by change P.length + (elems m.neg).length ≤ 4 * t - 1; omega)
      (by omega) hcfg_mem
  -- Helper 5: supply `.bag v` for any `v ∈ VTree D.forest Fs` and any realizing ball `(c_cur, r_cur)` with `D.bags v c_cur`.
  have supply_bag : ∀ (v : Fin a) (c_cur : Fin n) (r_cur : Nat),
      VTree D.forest Fs v →
      Realizes (Ball G c_cur (r_cur : Int)) s →
      D.bags v c_cur →
      ∃ p : OriginVT4tM1 D base,
        (∃ z, supp p.small z) ∧ Subsample s p.small ∧
        sampleSize p.small ≤ 4 * t - 1 ∧ (msgFn p).2.length ≤ b ∧
        ∀ p', msgFn p' = msgFn p → Realizes (Ball G p'.c (p'.r : Int)) s := by
    intro v c_cur r_cur hVv hb_cur hc_bag
    have hl_c : (evalVTCut D (.bag v)).left c_cur := hc_bag
    have hr_s : Subset (supp s) (evalVTCut D (.bag v)).right := fun _ _ => trivial
    have hwall : setCard (evalVTCut D (.bag v)).wall ≤ t + 1 :=
      evalVTCut_wall_le_t_plus_1 D _ (fun _ _ h => by cases h)
    by_cases hFv : Fs v
    · exact supply_nonbridge c_cur r_cur hb_cur (.bag v) 1 (by omega) hwall hl_c hr_s fun S₀ hsub0 => by
        obtain ⟨al, hnd, hlen, hin, hFm, hM⟩ := anchor_node_4tM1 D hsub0 hFv
        let m := addVerts4tM1 s S₀ hsub0 al
        let specs := [VTCutSpec.bag v, if vPar D.forest (sampleHomes D m) v = none then VTCutSpec.aboveRoot v else VTCutSpec.copyAbove v] ++
          ((childrenList D.forest v).filter (fun q => decide (¬ ActiveSub D.forest (sampleHomes D m) q))).map (fun q => VTCutSpec.child v q)
        refine ⟨al, M_at D m v, specs, hnd, hlen, hin, hM, ⟨_, rfl⟩,
          List.mem_append.mpr (Or.inl List.mem_cons_self), ?_⟩
        intro hN cand hcand
        unfold buildCandsVT4tM1
        simp only [List.mem_append]; left; left; left; left; left; left
        rw [if_pos (by omega), List.mem_flatMap]
        exact ⟨v, (mem_elems _ _).mpr hFm, hcand⟩
    · have hBr : VBrOnly D.forest Fs v := ⟨hVv.resolve_left hFv, hFv⟩
      exact supply_nonbridge c_cur r_cur hb_cur (.bag v) 2 (Nat.le_refl 2) hwall hl_c hr_s fun S₀ hsub0 => by
        obtain ⟨al, hnd, hlen, hin, hBrm, hM⟩ := anchor_branch_4tM1 D hsub0 hBr
        let m := addVerts4tM1 s S₀ hsub0 al
        let specs := [VTCutSpec.bag v, if vPar D.forest (sampleHomes D m) v = none then VTCutSpec.aboveRoot v else VTCutSpec.copyAbove v]
        refine ⟨al, M_br D m v, specs, hnd, hlen, hin, hM, ⟨_, rfl⟩, List.mem_cons_self, ?_⟩
        intro hN cand hcand
        unfold buildCandsVT4tM1
        simp only [List.mem_append]; left; left; left; left; left; right
        rw [if_pos (by omega), List.mem_flatMap]
        exact ⟨v, (mem_elems _ _).mpr hBrm, hcand⟩
  -- Dispatch via `locate_vt` on `Fs = sampleHomes D s`!
  rcases locate_vt D hbin hFs_ne (home D c) with
    ⟨hV, hleft, _⟩ |
    ⟨rS, hV, hrS_none_s, hleft, hright⟩ |
    ⟨v, q, hFv, hq_par, hq_inact, hleft, hright⟩ |
    ⟨pLo, hV, _, hleft, hright⟩ |
    ⟨pHi, pLo, hedge, hleft, hright⟩ |
    ⟨pHi, pLo, hedge, hleft, hright⟩
  · -- Case 1: `.bag (home D c)`
    exact supply_bag (home D c) c r.toNat hV hb_nat (hleft.symm ▸ home_mem D c)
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
        have hVp : VTree D.forest Fs p := vTree_mono (sampleHomes_mono_u9 D hm) p hps.2.1
        exact False.elim (vPar_none hrS_none_s p hps.1 hVp)
    by_cases hFr : Fs rS
    · exact supply_nonbridge c r.toNat hb_nat (.aboveRoot rS) 1 (by omega) hwall hl_c hr_s fun S₀ hsub0 => by
        obtain ⟨al, hnd, hlen, hin, hFm, hM⟩ := anchor_node_4tM1 D hsub0 hFr
        let m := addVerts4tM1 s S₀ hsub0 al
        have hnone := hrS_none_m m (subsample_addVerts4tM1 s S₀ hsub0 al)
        let specs := [VTCutSpec.bag rS, if vPar D.forest (sampleHomes D m) rS = none then VTCutSpec.aboveRoot rS else VTCutSpec.copyAbove rS] ++
          ((childrenList D.forest rS).filter (fun q => decide (¬ ActiveSub D.forest (sampleHomes D m) q))).map (fun q => VTCutSpec.child rS q)
        have hsp_in : VTCutSpec.aboveRoot rS ∈ specs := by
          dsimp [specs]; rw [if_pos hnone]; simp
        refine ⟨al, M_at D m rS, specs, hnd, hlen, hin, hM, ⟨_, rfl⟩, hsp_in, ?_⟩
        intro hN cand hcand
        unfold buildCandsVT4tM1
        simp only [List.mem_append]; left; left; left; left; left; left
        rw [if_pos (by omega), List.mem_flatMap]
        exact ⟨rS, (mem_elems _ _).mpr hFm, hcand⟩
    · have hBr : VBrOnly D.forest Fs rS := ⟨hV.resolve_left hFr, hFr⟩
      exact supply_nonbridge c r.toNat hb_nat (.aboveRoot rS) 2 (Nat.le_refl 2) hwall hl_c hr_s fun S₀ hsub0 => by
        obtain ⟨al, hnd, hlen, hin, hBrm, hM⟩ := anchor_branch_4tM1 D hsub0 hBr
        let m := addVerts4tM1 s S₀ hsub0 al
        have hnone := hrS_none_m m (subsample_addVerts4tM1 s S₀ hsub0 al)
        let specs := [VTCutSpec.bag rS, if vPar D.forest (sampleHomes D m) rS = none then VTCutSpec.aboveRoot rS else VTCutSpec.copyAbove rS]
        have hsp_in : VTCutSpec.aboveRoot rS ∈ specs := by
          dsimp [specs]; rw [if_pos hnone]; simp
        refine ⟨al, M_br D m rS, specs, hnd, hlen, hin, hM, ⟨_, rfl⟩, hsp_in, ?_⟩
        intro hN cand hcand
        unfold buildCandsVT4tM1
        simp only [List.mem_append]; left; left; left; left; left; right
        rw [if_pos (by omega), List.mem_flatMap]
        exact ⟨rS, (mem_elems _ _).mpr hBrm, hcand⟩
  · -- Case 3: `.child v q`
    have hl_c : (evalVTCut D (.child v q)).left c := hleft c (home_mem D c)
    have hr_s : Subset (supp s) (evalVTCut D (.child v q)).right := fun y hy =>
      hright (home D y) ⟨y, hy, rfl⟩ y (home_mem D y)
    have hwall : setCard (evalVTCut D (.child v q)).wall ≤ t + 1 :=
      evalVTCut_wall_le_t_plus_1 D _ (fun _ _ h => by cases h)
    exact supply_nonbridge c r.toNat hb_nat (.child v q) 1 (by omega) hwall hl_c hr_s fun S₀ hsub0 => by
      obtain ⟨al, hnd, hlen, hin, hFm, hM⟩ := anchor_node_4tM1 D hsub0 hFv
      let m := addVerts4tM1 s S₀ hsub0 al
      have hq_inact_m : ¬ ActiveSub D.forest (sampleHomes D m) q := fun ha =>
        hq_inact (activeSub_mono_u9 (sampleHomes_mono_u9 D (subsample_addVerts4tM1 s S₀ hsub0 al)) q ha)
      let specs := [VTCutSpec.bag v, if vPar D.forest (sampleHomes D m) v = none then VTCutSpec.aboveRoot v else VTCutSpec.copyAbove v] ++
        ((childrenList D.forest v).filter (fun q' => decide (¬ ActiveSub D.forest (sampleHomes D m) q'))).map (fun q' => VTCutSpec.child v q')
      have hsp_in : VTCutSpec.child v q ∈ specs := by
        dsimp [specs]
        apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; rw [List.mem_map]
        refine ⟨q, List.mem_filter.mpr ⟨?_, decide_eq_true hq_inact_m⟩, rfl⟩
        simp only [childrenList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact hq_par
      refine ⟨al, M_at D m v, specs, hnd, hlen, hin, hM, ⟨_, rfl⟩, hsp_in, ?_⟩
      intro hN cand hcand
      unfold buildCandsVT4tM1
      simp only [List.mem_append]; left; left; left; left; left; left
      rw [if_pos (by omega), List.mem_flatMap]
      exact ⟨v, (mem_elems _ _).mpr hFm, hcand⟩
  · -- Case 4: `.copyAbove pLo`
    have hl_c : (evalVTCut D (.copyAbove pLo)).left c := hleft c (home_mem D c)
    have hr_s : Subset (supp s) (evalVTCut D (.copyAbove pLo)).right :=
      fun y hy => hright (home D y) ⟨y, hy, rfl⟩ y (home_mem D y)
    have hwall : setCard (evalVTCut D (.copyAbove pLo)).wall ≤ t + 1 :=
      evalVTCut_wall_le_t_plus_1 D _ (fun _ _ h => by cases h)
    by_cases hFlo : Fs pLo
    · exact supply_nonbridge c r.toNat hb_nat (.copyAbove pLo) 1 (by omega) hwall hl_c hr_s fun S₀ hsub0 => by
        obtain ⟨al, hnd, hlen, hin, hFm, hM⟩ := anchor_node_4tM1 D hsub0 hFlo
        let m := addVerts4tM1 s S₀ hsub0 al
        by_cases hpar : vPar D.forest (sampleHomes D m) pLo = none
        · refine ⟨al, M_at D m pLo, [VTCutSpec.copyAbove pLo], hnd, hlen, hin, hM, ⟨_, rfl⟩,
            List.mem_cons_self, ?_⟩
          intro hN cand hcand
          unfold buildCandsVT4tM1
          simp only [List.mem_append]; left; left; left; left; right
          rw [if_pos (by omega), List.mem_append]; left
          rw [List.mem_flatMap]
          exact ⟨pLo, List.mem_filter.mpr ⟨(mem_elems _ _).mpr hFm, decide_eq_true hpar⟩, hcand⟩
        · let specs := [VTCutSpec.bag pLo, if vPar D.forest (sampleHomes D m) pLo = none then VTCutSpec.aboveRoot pLo else VTCutSpec.copyAbove pLo] ++
            ((childrenList D.forest pLo).filter (fun q => decide (¬ ActiveSub D.forest (sampleHomes D m) q))).map (fun q => VTCutSpec.child pLo q)
          have hsp_in : VTCutSpec.copyAbove pLo ∈ specs := by
            dsimp [specs]; rw [if_neg hpar]; simp
          refine ⟨al, M_at D m pLo, specs, hnd, hlen, hin, hM, ⟨_, rfl⟩, hsp_in, ?_⟩
          intro hN cand hcand
          unfold buildCandsVT4tM1
          simp only [List.mem_append]; left; left; left; left; left; left
          rw [if_pos (by omega), List.mem_flatMap]
          exact ⟨pLo, (mem_elems _ _).mpr hFm, hcand⟩
    · have hBr : VBrOnly D.forest Fs pLo := ⟨hV.resolve_left hFlo, hFlo⟩
      exact supply_nonbridge c r.toNat hb_nat (.copyAbove pLo) 2 (Nat.le_refl 2) hwall hl_c hr_s fun S₀ hsub0 => by
        obtain ⟨al, hnd, hlen, hin, hBrm, hM⟩ := anchor_branch_4tM1 D hsub0 hBr
        let m := addVerts4tM1 s S₀ hsub0 al
        by_cases hpar : vPar D.forest (sampleHomes D m) pLo = none
        · refine ⟨al, M_br D m pLo, [VTCutSpec.copyAbove pLo], hnd, hlen, hin, hM, ⟨_, rfl⟩,
            List.mem_cons_self, ?_⟩
          intro hN cand hcand
          unfold buildCandsVT4tM1
          simp only [List.mem_append]; left; left; left; left; right
          rw [if_pos (by omega), List.mem_append]; right
          rw [List.mem_flatMap]
          exact ⟨pLo, List.mem_filter.mpr ⟨(mem_elems _ _).mpr hBrm, decide_eq_true hpar⟩, hcand⟩
        · let specs := [VTCutSpec.bag pLo, if vPar D.forest (sampleHomes D m) pLo = none then VTCutSpec.aboveRoot pLo else VTCutSpec.copyAbove pLo]
          have hsp_in : VTCutSpec.copyAbove pLo ∈ specs := by
            dsimp [specs]; rw [if_neg hpar]; simp
          refine ⟨al, M_br D m pLo, specs, hnd, hlen, hin, hM, ⟨_, rfl⟩, hsp_in, ?_⟩
          intro hN cand hcand
          unfold buildCandsVT4tM1
          simp only [List.mem_append]; left; left; left; left; left; right
          rw [if_pos (by omega), List.mem_flatMap]
          exact ⟨pLo, (mem_elems _ _).mpr hBrm, hcand⟩
  · -- Case 5: `.copyBelow pHi pLo` — Mode A (`t ≥ 3` or `|mA| ≤ 4t - 1`), else `tight1` (`b2_cb` at `t = 2`)!
    let S_cut := evalVTCut D (.copyBelow pHi pLo)
    have hl_c : S_cut.left c := hleft c (home_mem D c)
    have hr_s : Subset (supp s) S_cut.right :=
      fun y hy => hright (home D y) ⟨y, hy, rfl⟩ y (home_mem D y)
    have hwall_le : setCard S_cut.wall ≤ t + 1 :=
      evalVTCut_wall_le_t_plus_1 D _ (fun _ _ h => by cases h)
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
    have hU_le : (elems U).length ≤ t + 1 := Nat.le_trans hU_card hwall_le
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
    let VT1 : VertexSet n := fun x => ∃ w, ExitNeeds S_cut s w ∧ w ≠ zStar ∧ w ≠ w₁ ∧ g w = x
    have hVAs : Subset VA s.neg := by rintro _ ⟨w, hw, _, rfl⟩; exact hgn w hw
    have hVT1s : Subset VT1 s.neg := by rintro _ ⟨w, hw, _, _, rfl⟩; exact hgn w hw
    have hVT1_sub_VA : Subset VT1 VA := by
      rintro x ⟨w, hw, hne_z, hne_1, rfl⟩
      refine ⟨w, hw, ?_, rfl⟩
      rcases filter_headD_mem_pair (elems S_cut.wall) base zStar with h0 | h1
      · dsimp [w₀]; rw [h0]; exact hne_z
      · dsimp [w₀]; rw [h1]; exact hne_1
    have hVA_le_wall : (elems VA).length ≤ setCard S_cut.wall - 1 := by
      cases hws : elems S_cut.wall with
      | nil =>
        have hnil : elems VA = [] := by
          cases hV : elems VA with
          | nil => rfl
          | cons x _ =>
            obtain ⟨w, ⟨k, y, _, hlv⟩, _, _⟩ := (mem_elems VA x).mp (hV ▸ List.mem_cons_self)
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
    have hVA_le : (elems VA).length ≤ t := by omega
    let S₀A : Sample n := ⟨U, VA, fun y ⟨hp, hn⟩ => s.disjoint y ⟨hUs y hp, hVAs y hn⟩⟩
    let S₀T1 : Sample n := ⟨U, VT1, fun y ⟨hp, hn⟩ => s.disjoint y ⟨hUs y hp, hVT1s y hn⟩⟩
    have hsubA : Subsample s S₀A := ⟨hUs, hVAs⟩
    have hsubT1 : Subsample s S₀T1 := ⟨hUs, hVT1s⟩
    have hT1A : Subsample S₀A S₀T1 := ⟨fun _ h => h, hVT1_sub_VA⟩
    obtain ⟨mkLo, mkHi, hfam_mono, hfam_spec⟩ := anchor_edge_4tM1_family D hbin hedge
    obtain ⟨halA_nd, _, _, halA_3, halA_in, _, hedge_mA, hMA_pos, _, _⟩ := hfam_spec S₀A hsubA
    let alA := mkLo S₀A ++ mkHi S₀A
    change alA.length ≤ 3 at halA_3
    let mA := addVerts4tM1 s S₀A hsubA alA
    have hsub_mA : Subsample s mA := subsample_addVerts4tM1 s S₀A hsubA alA
    obtain ⟨hPA_len, hNA_len, hpartA, hsz_mA⟩ := addVerts4tM1_counts s S₀A hsubA alA halA_nd halA_in
    let alPosA := alA.filter (fun x => decide (s.pos x))
    let alNegA := alA.filter (fun x => decide (s.neg x))
    let PA := elems mA.pos
    change PA.length = (elems U).length + alPosA.length at hPA_len
    change (elems mA.neg).length = (elems VA).length + alNegA.length at hNA_len
    change alPosA.length + alNegA.length = alA.length at hpartA
    change sampleSize mA = PA.length + (elems mA.neg).length at hsz_mA
    by_cases hA_ok : sampleSize mA ≤ 4 * t - 1
    · -- Branch 5A: Mode A fits in `4 * t - 1`!
      let outSubA := PA.filter (fun x => decide (x ∈ alPosA))
      let uListA := PA.filter (fun x => decide (x ∉ outSubA))
      have huListA_iff : ∀ y, y ∈ uListA ↔ U y := by
        intro y
        simp only [uListA, outSubA, PA, alPosA, mA, addVerts4tM1, S₀A, List.mem_filter, mem_elems, decide_eq_true_eq]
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
        exact filter_filter_eq_of_imp_u9 PA _ _ fun x _ hx => by
          have hmem_ap := of_decide_eq_true hx
          have hmem_al := (List.mem_filter.mp hmem_ap).1
          have hxp : mA.pos x := Or.inr ⟨hmem_al, of_decide_eq_true (List.mem_filter.mp hmem_ap).2⟩
          have hpc := hMA_pos x hmem_al hxp
          dsimp [M_edge] at hpc
          exact (List.mem_filter.mp hpc).2
      have houtA_le_M : outSubA.length ≤ (M_edge D mA pHi pLo).length := by
        rw [houtA_edge]; exact List.length_filter_le _ _
      have hcfg_mem : CandVT4tM1.modeA (.copyBelow pHi pLo) uListA oList ∈ buildCandsVT4tM1 D mA := by
        unfold buildCandsVT4tM1
        simp only [List.mem_append]; left; left; left; right
        rw [if_pos (by omega), List.mem_flatMap]
        refine ⟨(pHi, pLo), hedge_mA, ?_⟩
        unfold buildBucketVT4tM1
        rw [List.mem_flatMap]
        refine ⟨.copyBelow pHi pLo, List.mem_cons_self, ?_⟩
        rw [List.mem_flatMap]
        refine ⟨outSubA.length, List.mem_range.mpr (by dsimp only; omega), ?_⟩
        have hcap_cond : 1 ≤ PA.length - outSubA.length ∧ PA.length - outSubA.length ≤ t + 1 := by omega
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
      exact finish_modeA c r.toNat hb_nat (.copyBelow pHi pLo) mA uListA oList O U hsub_mA huListA_iff hO_eq
        hl_c hr_s hlower hupper hnear (by change 1 ≤ PA.length; omega)
        (by change PA.length ≤ 2 * t + 2; omega)
        (by change PA.length + (elems mA.neg).length ≤ 4 * t - 1; omega) hA_ok hcfg_mem
    · -- Branch 5B: `t = 2`, `|U| = 3`, `|VA| = 2`, `alA.length = 3` → `tight1` (`b2_cb`, `|mT1| = 7`)!
      have ht2 : t = 2 := by omega
      have hU_eq3 : (elems U).length = 3 := by omega
      have hVA_eq2 : (elems VA).length = 2 := by omega
      have halA_eq3 : alA.length = 3 := by omega
      have hwall_eq3 : setCard S_cut.wall = 3 := by omega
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
          change setCard S_cut.wall ≤ 1 at hcov; omega
        | cons wh _ =>
          have hw1_eq : w₁ = wh := by dsimp [w₁]; change filt.headD base = wh; rw [hf]; rfl
          have hmf := List.mem_filter.mp (hf ▸ List.mem_cons_self)
          rw [hw1_eq]; exact ⟨(mem_elems S_cut.wall wh).mp hmf.1, of_decide_eq_true hmf.2⟩
      have hVT1_le1 : (elems VT1).length ≤ 1 := by
        let wsKeep := ((elems S_cut.wall).erase zStar).erase w₁
        have hsub : ∀ x ∈ elems VT1, x ∈ wsKeep.map g := by
          intro x hx
          obtain ⟨w, ⟨k, y, _, hlv⟩, hnez, hne1, rfl⟩ := (mem_elems VT1 x).mp hx
          have hm0 : w ∈ elems S_cut.wall := (mem_elems S_cut.wall w).mpr hlv.1
          exact List.mem_map.mpr ⟨w, (List.mem_erase_of_ne hne1).mpr ((List.mem_erase_of_ne hnez).mpr hm0), rfl⟩
        have hcov := cover (nodup_elems VT1) hsub
        rw [List.length_map] at hcov
        have hz_mem : zStar ∈ elems S_cut.wall := (mem_elems S_cut.wall zStar).mpr hzStar_wall
        have hw1_mem : w₁ ∈ (elems S_cut.wall).erase zStar :=
          (List.mem_erase_of_ne hw1_props.2).mpr ((mem_elems S_cut.wall w₁).mpr hw1_props.1)
        have h1 := List.length_erase_of_mem hz_mem
        have h2 := List.length_erase_of_mem hw1_mem
        dsimp only [wsKeep] at hcov
        change (elems S_cut.wall).length = 3 at hwall_eq3; omega
      have hVA_le_VT1 : (elems VA).length ≤ (elems VT1).length + 1 := by
        let wDrop := if w₀ = zStar then w₁ else zStar
        have hsub : ∀ x ∈ elems VA, x ∈ g wDrop :: elems VT1 := by
          intro x hx
          obtain ⟨w, hw, hne0, rfl⟩ := (mem_elems VA x).mp hx
          rcases filter_headD_mem_pair (elems S_cut.wall) base zStar with h0 | h1
          · have h0' : w₀ = zStar := h0
            by_cases hw1 : w = w₁
            · subst hw1; dsimp [wDrop]; rw [if_pos h0']; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ ((mem_elems VT1 _).mpr ⟨w, hw, h0' ▸ hne0, hw1, rfl⟩)
          · have h1' : w₀ = w₁ := h1
            by_cases hwz : w = zStar
            · subst w
              by_cases h0z : w₀ = zStar
              · exact False.elim (hne0 h0z.symm)
              · dsimp [wDrop]; rw [if_neg h0z]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ ((mem_elems VT1 _).mpr ⟨w, hw, hwz, h1' ▸ hne0, rfl⟩)
        have hcov := cover (nodup_elems VA) hsub
        simp only [List.length_cons] at hcov; exact hcov
      have hVT1_eq1 : (elems VT1).length = 1 := by omega
      obtain ⟨halT1_nd, _, _, halT1_3, halT1_in, _, hedge_mT1, hMT1_pos, hMT1_neg, _⟩ := hfam_spec S₀T1 hsubT1
      let alT1 := mkLo S₀T1 ++ mkHi S₀T1
      change alT1.length ≤ 3 at halT1_3
      have hal_mono : alA.length ≤ alT1.length := by
        have hm := hfam_mono S₀A S₀T1 hT1A
        dsimp [alA, alT1]; rw [List.length_append, List.length_append]; omega
      have halT1_eq3 : alT1.length = 3 := by omega
      let mT1 := addVerts4tM1 s S₀T1 hsubT1 alT1
      have hsub_mT1 : Subsample s mT1 := subsample_addVerts4tM1 s S₀T1 hsubT1 alT1
      obtain ⟨hPT1_len, hNT1_len, hpartT1, hsz_mT1⟩ := addVerts4tM1_counts s S₀T1 hsubT1 alT1 halT1_nd halT1_in
      let alPosT1 := alT1.filter (fun x => decide (s.pos x))
      let alNegT1 := alT1.filter (fun x => decide (s.neg x))
      let PT1 := elems mT1.pos
      change PT1.length = (elems U).length + alPosT1.length at hPT1_len
      change (elems mT1.neg).length = (elems VT1).length + alNegT1.length at hNT1_len
      change alPosT1.length + alNegT1.length = alT1.length at hpartT1
      change sampleSize mT1 = PT1.length + (elems mT1.neg).length at hsz_mT1
      let outSubT1 := PT1.filter (fun x => decide (x ∈ alPosT1))
      let uListT1 := PT1.filter (fun x => decide (x ∉ outSubT1))
      have huListT1_iff : ∀ y, y ∈ uListT1 ↔ U y := by
        intro y
        simp only [uListT1, outSubT1, PT1, alPosT1, mT1, addVerts4tM1, S₀T1, List.mem_filter, mem_elems, decide_eq_true_eq]
        constructor
        · rintro ⟨hyU | ⟨hya, hyp⟩, hnot⟩
          · exact hyU
          · exact False.elim (hnot ⟨Or.inr ⟨hya, hyp⟩, hya, hyp⟩)
        · intro hyU
          exact ⟨Or.inl hyU, fun ⟨_, hya, _⟩ => (halT1_in y hya).2 (Or.inl hyU)⟩
      have hUT1_fun : (fun y => y ∈ uListT1) = U := funext fun y => propext (huListT1_iff y)
      have houtT1_len : outSubT1.length = alPosT1.length := by
        have h1 : outSubT1.length ≤ alPosT1.length :=
          cover ((nodup_elems mT1.pos).filter _) fun y hy => of_decide_eq_true (List.mem_filter.mp hy).2
        have h2 : alPosT1.length ≤ outSubT1.length :=
          cover (halT1_nd.filter _) fun y hy =>
            List.mem_filter.mpr ⟨(mem_elems mT1.pos y).mpr (Or.inr ⟨(List.mem_filter.mp hy).1,
              of_decide_eq_true (List.mem_filter.mp hy).2⟩), decide_eq_true hy⟩
        omega
      have houtT1_edge : outSubT1 = (M_edge D mT1 pHi pLo).filter (fun x => decide (x ∈ alPosT1)) := by
        dsimp [outSubT1, M_edge]
        exact filter_filter_eq_of_imp_u9 PT1 _ _ fun x _ hx => by
          have hmem_ap := of_decide_eq_true hx
          have hmem_al := (List.mem_filter.mp hmem_ap).1
          have hxp : mT1.pos x := Or.inr ⟨hmem_al, of_decide_eq_true (List.mem_filter.mp hmem_ap).2⟩
          have hpc := hMT1_pos x hmem_al hxp
          dsimp [M_edge] at hpc
          exact (List.mem_filter.mp hpc).2
      have hneg_ge : alNegT1.length ≤ (M_edge D (flipSample mT1) pHi pLo).length :=
        cover (halT1_nd.filter _) fun x hx =>
          hMT1_neg x (List.mem_filter.mp hx).1 (Or.inr ⟨(List.mem_filter.mp hx).1, of_decide_eq_true (List.mem_filter.mp hx).2⟩)
      have hcfg_mem : CandVT4tM1.tight1 (.copyBelow pHi pLo) uListT1 oList zStar ∈ buildCandsVT4tM1 D mT1 := by
        unfold buildCandsVT4tM1
        simp only [List.mem_append]; left; right
        rw [if_pos (by change PT1.length + (elems mT1.neg).length = 4 * t - 1; omega)]
        simp only [List.mem_append]; right
        rw [if_pos (by change t = 2 ∧ 3 ≤ PT1.length ∧ PT1.length ≤ 6; refine ⟨ht2, ?_, ?_⟩ <;> omega), List.mem_flatMap]
        refine ⟨(pHi, pLo), List.mem_filter.mpr ⟨hedge_mT1, decide_eq_true (by dsimp only; omega)⟩, ?_⟩
        rw [List.mem_flatMap]
        have hlen_eq : outSubT1.length = PT1.length - 3 := by omega
        refine ⟨outSubT1, ?_, ?_⟩
        · rw [← hlen_eq, houtT1_edge]; exact filter_mem_sublistsLen _ (M_edge D mT1 pHi pLo)
        · rw [List.mem_flatMap]
          refine ⟨oList, ?_, List.mem_map.mpr ⟨zStar, hzStar_in, rfl⟩⟩
          change oList ∈ choices (exitHitFibers S_cut (fun y => y ∈ uListT1))
          rw [hUT1_fun]; exact hO_mem
      have hnearT1 : ∀ w k y, w ≠ zStar → w ≠ w₁ → s.neg y → exitLevel S_cut w k y →
          ∃ z, mT1.neg z ∧ exitLevel S_cut w k z := fun w k y hnez hne1 hyn hlv =>
        ⟨g w, Or.inl ⟨w, ⟨k, y, hyn, hlv⟩, hnez, hne1, rfl⟩, hclose w k y hyn hlv⟩
      exact finish_tight1 (.copyBelow pHi pLo) mT1 uListT1 oList O U c₁ r₁ zStar hsub_mT1 huListT1_iff hO_eq
        hl₁ hball_sub₁ hcore₁ hr_s hlower (hcov₁ zStar hzStar_in).1 hzStar_eq hnearT1
        (by change 1 ≤ PT1.length; omega) (by change PT1.length ≤ 2 * t + 2; omega)
        (by change PT1.length + (elems mT1.neg).length ≤ 4 * t - 1; omega)
        (by omega) hcfg_mem
  · -- Case 6: `.bridge pHi pLo` — Degenerate bag fallback + Mode A + `tight1` + Surrogate Wall Fallback + `tight2`!
    by_cases hdeg : D.bags pHi = D.bags pLo
    · -- Degenerate bridge: `evalVTCut D (.bridge pHi pLo) = singleBagCutVT D pHi`!
      have hc_bag : D.bags pHi c := by
        have hl := hleft c (home_mem D c)
        dsimp [evalVTCut] at hl
        have hstr := (vPar_some (mem_vEdges.mp hedge).2).1
        rw [if_pos hstr, if_neg (fun h => h hdeg)] at hl
        exact hl
      exact supply_bag pHi c r.toNat (vPar_some (mem_vEdges.mp hedge).2).2.1 hb_nat hc_bag
    · -- Non-degenerate bridge (`D.bags pHi ≠ D.bags pLo`)!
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
      change (elems U).length ≤ setCard S_cut.wall at hU_card
      have hU_le : (elems U).length ≤ 2 * t := Nat.le_trans hU_card hwall_le
      have hne_o : ∃ z, z ∈ oList := by
        obtain ⟨w, hwO, _⟩ := hlower x₀ hx₀
        exact ⟨w, by rw [hO_eq] at hwO; exact hwO⟩
      obtain ⟨c₁, r₁, z1, hl₁, hball_sub₁, hcore₁, hcov₁, hz1_in, hz1_eq, hnot_wall₁⟩ :=
        surrogate_shift S_cut O U oList hO_eq hO_wall
          (fun w hw => ⟨(htight w hw).1, f w, ⟨w, hw, rfl⟩, (htight w hw).2.1⟩)
          hne_o c r.toNat hl_c
          (fun w hw => by
            have hwO : O w := by rw [hO_eq]; exact hw
            exact ⟨(htight w hwO).2.2.1, (htight w hwO).2.2.2⟩)
      obtain ⟨g, hgn, hclose⟩ := exit_negatives S_cut s base
      let w₀ := (elems S_cut.wall).headD base
      let w₁ := ((elems S_cut.wall).filter (fun w => decide (w ≠ z1))).headD base
      let VA : VertexSet n := fun x => ∃ w, ExitNeeds S_cut s w ∧ w ≠ w₀ ∧ g w = x
      let VT1 : VertexSet n := fun x => ∃ w, ExitNeeds S_cut s w ∧ w ≠ z1 ∧ w ≠ w₁ ∧ g w = x
      have hVAs : Subset VA s.neg := by rintro _ ⟨w, hw, _, rfl⟩; exact hgn w hw
      have hVT1s : Subset VT1 s.neg := by rintro _ ⟨w, hw, _, _, rfl⟩; exact hgn w hw
      have hVT1_sub_VA : Subset VT1 VA := by
        rintro x ⟨w, hw, hne_z, hne_1, rfl⟩
        refine ⟨w, hw, ?_, rfl⟩
        rcases filter_headD_mem_pair (elems S_cut.wall) base z1 with h0 | h1
        · dsimp [w₀]; rw [h0]; exact hne_z
        · dsimp [w₀]; rw [h1]; exact hne_1
      have hVA_le_wall : (elems VA).length ≤ setCard S_cut.wall - 1 := by
        cases hws : elems S_cut.wall with
        | nil =>
          have hnil : elems VA = [] := by
            cases hV : elems VA with
            | nil => rfl
            | cons x _ =>
              obtain ⟨w, ⟨k, y, _, hlv⟩, _, _⟩ := (mem_elems VA x).mp (hV ▸ List.mem_cons_self)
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
      have hVA_le : (elems VA).length ≤ 2 * t - 1 := by omega
      let S₀A : Sample n := ⟨U, VA, fun y ⟨hp, hn⟩ => s.disjoint y ⟨hUs y hp, hVAs y hn⟩⟩
      let S₀T1 : Sample n := ⟨U, VT1, fun y ⟨hp, hn⟩ => s.disjoint y ⟨hUs y hp, hVT1s y hn⟩⟩
      have hsubA : Subsample s S₀A := ⟨hUs, hVAs⟩
      have hsubT1 : Subsample s S₀T1 := ⟨hUs, hVT1s⟩
      have hT1A : Subsample S₀A S₀T1 := ⟨fun _ h => h, hVT1_sub_VA⟩
      obtain ⟨mkLo, mkHi, hfam_mono, hfam_spec⟩ := anchor_edge_4tM1_family D hbin hedge
      -- Generalized 1-anchor absorption whenever `t + 1 ≤ (elems U).length`!
      have hmeet_of_ge : t + 1 ≤ (elems U).length →
          ∃ y₀, U y₀ ∧ InSubtree D.forest pLo (home D y₀) := fun hge =>
        bridge_exit_absorb_witness_ge D hedge hdeg hO_wall
          (fun w hw => ⟨f w, Or.inl (hfp w hw), rfl⟩)
          (fun w hw => ⟨exitMinLvl S_cut U w, (htight w hw).2.1⟩) hge
      obtain ⟨halA_nd, halLoA_2, halHiA_1, halA_3, halA_in, halLoA_abs, hedge_mA, hMA_pos, _, _⟩ :=
        hfam_spec S₀A hsubA
      let alA := mkLo S₀A ++ mkHi S₀A
      change alA.length ≤ 3 at halA_3
      have halA_abs : t + 1 ≤ (elems U).length → alA.length ≤ 2 := by
        intro hge
        obtain ⟨y₀, hy₀U, hy₀i⟩ := hmeet_of_ge hge
        have h1 := halLoA_abs ⟨y₀, Or.inl hy₀U, hy₀i⟩
        dsimp [alA]; rw [List.length_append]; omega
      let mA := addVerts4tM1 s S₀A hsubA alA
      have hsub_mA : Subsample s mA := subsample_addVerts4tM1 s S₀A hsubA alA
      obtain ⟨hPA_len, hNA_len, hpartA, hsz_mA⟩ := addVerts4tM1_counts s S₀A hsubA alA halA_nd halA_in
      let alPosA := alA.filter (fun x => decide (s.pos x))
      let alNegA := alA.filter (fun x => decide (s.neg x))
      let PA := elems mA.pos
      change PA.length = (elems U).length + alPosA.length at hPA_len
      change (elems mA.neg).length = (elems VA).length + alNegA.length at hNA_len
      change alPosA.length + alNegA.length = alA.length at hpartA
      change sampleSize mA = PA.length + (elems mA.neg).length at hsz_mA
      by_cases hA_ok : sampleSize mA ≤ 4 * t - 1
      · -- Branch 6A: Mode A fits in `4 * t - 1`!
        let outSubA := PA.filter (fun x => decide (x ∈ alPosA))
        let uListA := PA.filter (fun x => decide (x ∉ outSubA))
        have huListA_iff : ∀ y, y ∈ uListA ↔ U y := by
          intro y
          simp only [uListA, outSubA, PA, alPosA, mA, addVerts4tM1, S₀A, List.mem_filter, mem_elems, decide_eq_true_eq]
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
          exact filter_filter_eq_of_imp_u9 PA _ _ fun x _ hx => by
            have hmem_ap := of_decide_eq_true hx
            have hmem_al := (List.mem_filter.mp hmem_ap).1
            have hxp : mA.pos x := Or.inr ⟨hmem_al, of_decide_eq_true (List.mem_filter.mp hmem_ap).2⟩
            have hpc := hMA_pos x hmem_al hxp
            dsimp [M_edge] at hpc
            exact (List.mem_filter.mp hpc).2
        have houtA_le_M : outSubA.length ≤ (M_edge D mA pHi pLo).length := by
          rw [houtA_edge]; exact List.length_filter_le _ _
        have hPA_le : PA.length ≤ 2 * t + 2 := by
          by_cases hge : t + 1 ≤ (elems U).length
          · have := halA_abs hge; omega
          · omega
        have hcfg_mem : CandVT4tM1.modeA (.bridge pHi pLo) uListA oList ∈ buildCandsVT4tM1 D mA := by
          unfold buildCandsVT4tM1
          simp only [List.mem_append]; left; left; right
          rw [if_pos (arith_6a_neg_le ht hVA_le halA_3 hNA_len hpartA), List.mem_flatMap]
          refine ⟨(pHi, pLo), hedge_mA, ?_⟩
          unfold buildBucketVT4tM1
          rw [List.mem_flatMap]
          refine ⟨.bridge pHi pLo, List.mem_cons_self, ?_⟩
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
        exact finish_modeA c r.toNat hb_nat (.bridge pHi pLo) mA uListA oList O U hsub_mA huListA_iff hO_eq
          hl_c hr_s hlower hupper hnear (by change 1 ≤ PA.length; omega) hPA_le
          (by change PA.length + (elems mA.neg).length ≤ 4 * t - 1; omega) hA_ok hcfg_mem
      · -- Branch 6B: `sampleSize mA ≥ 4 * t`!
        obtain ⟨hcases_U, hwall_eq⟩ :=
          arith_6b_cases ht hwall_le hU_card hVA_le_wall halA_3 halA_abs hPA_len hNA_len hpartA hsz_mA hA_ok
        have hz1_wall : S_cut.wall z1 := hO_wall z1 (by rw [hO_eq]; exact hz1_in)
        have hw1_props : S_cut.wall w₁ ∧ w₁ ≠ z1 := by
          let filt := (elems S_cut.wall).filter (fun w => decide (w ≠ z1))
          cases hf : filt with
          | nil =>
            have hsub : ∀ x ∈ elems S_cut.wall, x ∈ ([z1] : List (Fin n)) := by
              intro x hx
              by_cases heq : x = z1
              · simp [heq]
              · have : x ∈ filt := List.mem_filter.mpr ⟨hx, decide_eq_true heq⟩
                rw [hf] at this; nomatch this
            have hcov := cover (nodup_elems S_cut.wall) hsub
            change setCard S_cut.wall ≤ 1 at hcov; omega
          | cons wh _ =>
            have hw1_eq : w₁ = wh := by dsimp [w₁]; change filt.headD base = wh; rw [hf]; rfl
            have hmf := List.mem_filter.mp (hf ▸ List.mem_cons_self)
            rw [hw1_eq]; exact ⟨(mem_elems S_cut.wall wh).mp hmf.1, of_decide_eq_true hmf.2⟩
        have hVT1_le : (elems VT1).length ≤ 2 * t - 2 := by
          let wsKeep := ((elems S_cut.wall).erase z1).erase w₁
          have hsub : ∀ x ∈ elems VT1, x ∈ wsKeep.map g := by
            intro x hx
            obtain ⟨w, ⟨k, y, _, hlv⟩, hnez, hne1, rfl⟩ := (mem_elems VT1 x).mp hx
            have hm0 : w ∈ elems S_cut.wall := (mem_elems S_cut.wall w).mpr hlv.1
            exact List.mem_map.mpr ⟨w, (List.mem_erase_of_ne hne1).mpr ((List.mem_erase_of_ne hnez).mpr hm0), rfl⟩
          have hcov := cover (nodup_elems VT1) hsub
          rw [List.length_map] at hcov
          have hz_mem : z1 ∈ elems S_cut.wall := (mem_elems S_cut.wall z1).mpr hz1_wall
          have hw1_mem : w₁ ∈ (elems S_cut.wall).erase z1 :=
            (List.mem_erase_of_ne hw1_props.2).mpr ((mem_elems S_cut.wall w₁).mpr hw1_props.1)
          have h1 := List.length_erase_of_mem hz_mem
          have h2 := List.length_erase_of_mem hw1_mem
          dsimp only [wsKeep] at hcov
          change (elems S_cut.wall).length = 2 * t at hwall_eq; omega
        have hVA_le_VT1 : (elems VA).length ≤ (elems VT1).length + 1 := by
          let wDrop := if w₀ = z1 then w₁ else z1
          have hsub : ∀ x ∈ elems VA, x ∈ g wDrop :: elems VT1 := by
            intro x hx
            obtain ⟨w, hw, hne0, rfl⟩ := (mem_elems VA x).mp hx
            rcases filter_headD_mem_pair (elems S_cut.wall) base z1 with h0 | h1
            · have h0' : w₀ = z1 := h0
              by_cases hw1 : w = w₁
              · subst hw1; dsimp [wDrop]; rw [if_pos h0']; exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ ((mem_elems VT1 _).mpr ⟨w, hw, h0' ▸ hne0, hw1, rfl⟩)
            · have h1' : w₀ = w₁ := h1
              by_cases hwz : w = z1
              · subst w
                by_cases h0z : w₀ = z1
                · exact False.elim (hne0 h0z.symm)
                · dsimp [wDrop]; rw [if_neg h0z]; exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ ((mem_elems VT1 _).mpr ⟨w, hw, hwz, h1' ▸ hne0, rfl⟩)
          have hcov := cover (nodup_elems VA) hsub
          simp only [List.length_cons] at hcov; exact hcov
        obtain ⟨halT1_nd, halLoT1_2, halHiT1_1, halT1_3, halT1_in, halLoT1_abs, hedge_mT1, hMT1_pos, hMT1_neg, _⟩ :=
          hfam_spec S₀T1 hsubT1
        let alT1 := mkLo S₀T1 ++ mkHi S₀T1
        change alT1.length ≤ 3 at halT1_3
        have halT1_mono : alA.length ≤ alT1.length := by
          have hm := hfam_mono S₀A S₀T1 hT1A
          dsimp [alA, alT1]; rw [List.length_append, List.length_append]; omega
        have halT1_abs : t + 1 ≤ (elems U).length → alT1.length ≤ 2 := by
          intro hge
          obtain ⟨y₀, hy₀U, hy₀i⟩ := hmeet_of_ge hge
          have h1 := halLoT1_abs ⟨y₀, Or.inl hy₀U, hy₀i⟩
          dsimp [alT1]; rw [List.length_append]; omega
        let mT1 := addVerts4tM1 s S₀T1 hsubT1 alT1
        have hsub_mT1 : Subsample s mT1 := subsample_addVerts4tM1 s S₀T1 hsubT1 alT1
        obtain ⟨hPT1_len, hNT1_len, hpartT1, hsz_mT1⟩ := addVerts4tM1_counts s S₀T1 hsubT1 alT1 halT1_nd halT1_in
        let alPosT1 := alT1.filter (fun x => decide (s.pos x))
        let alNegT1 := alT1.filter (fun x => decide (s.neg x))
        let PT1 := elems mT1.pos
        change PT1.length = (elems U).length + alPosT1.length at hPT1_len
        change (elems mT1.neg).length = (elems VT1).length + alNegT1.length at hNT1_len
        change alPosT1.length + alNegT1.length = alT1.length at hpartT1
        change sampleSize mT1 = PT1.length + (elems mT1.neg).length at hsz_mT1
        by_cases hT1_ok : sampleSize mT1 ≤ 4 * t - 1
        · -- Branch 6B1: `tight1` fits with EXACT size `4 * t - 1`!
          have hsz_T1_eq : PT1.length + (elems mT1.neg).length = 4 * t - 1 :=
            arith_6b1_sz_eq hVA_le_VT1 halT1_mono hPA_len hNA_len hpartA hsz_mA hA_ok hPT1_len hNT1_len hpartT1 hsz_mT1 hT1_ok
          have hPT1_le : PT1.length ≤ 2 * t + 2 := by
            rcases hcases_U with h1 | h2 | ⟨ht2, hu2⟩
            · have := halT1_abs (by omega); omega
            · have := halT1_abs (by omega); omega
            · omega
          let outSubT1 := PT1.filter (fun x => decide (x ∈ alPosT1))
          let uListT1 := PT1.filter (fun x => decide (x ∉ outSubT1))
          have huListT1_iff : ∀ y, y ∈ uListT1 ↔ U y := by
            intro y
            simp only [uListT1, outSubT1, PT1, alPosT1, mT1, addVerts4tM1, S₀T1, List.mem_filter, mem_elems, decide_eq_true_eq]
            constructor
            · rintro ⟨hyU | ⟨hya, hyp⟩, hnot⟩
              · exact hyU
              · exact False.elim (hnot ⟨Or.inr ⟨hya, hyp⟩, hya, hyp⟩)
            · intro hyU
              exact ⟨Or.inl hyU, fun ⟨_, hya, _⟩ => (halT1_in y hya).2 (Or.inl hyU)⟩
          have hUT1_fun : (fun y => y ∈ uListT1) = U := funext fun y => propext (huListT1_iff y)
          have houtT1_len : outSubT1.length = alPosT1.length := by
            have h1 : outSubT1.length ≤ alPosT1.length :=
              cover ((nodup_elems mT1.pos).filter _) fun y hy => of_decide_eq_true (List.mem_filter.mp hy).2
            have h2 : alPosT1.length ≤ outSubT1.length :=
              cover (halT1_nd.filter _) fun y hy =>
                List.mem_filter.mpr ⟨(mem_elems mT1.pos y).mpr (Or.inr ⟨(List.mem_filter.mp hy).1,
                  of_decide_eq_true (List.mem_filter.mp hy).2⟩), decide_eq_true hy⟩
            omega
          have houtT1_edge : outSubT1 = (M_edge D mT1 pHi pLo).filter (fun x => decide (x ∈ alPosT1)) := by
            dsimp [outSubT1, M_edge]
            exact filter_filter_eq_of_imp_u9 PT1 _ _ fun x _ hx => by
              have hmem_ap := of_decide_eq_true hx
              have hmem_al := (List.mem_filter.mp hmem_ap).1
              have hxp : mT1.pos x := Or.inr ⟨hmem_al, of_decide_eq_true (List.mem_filter.mp hmem_ap).2⟩
              have hpc := hMT1_pos x hmem_al hxp
              dsimp [M_edge] at hpc
              exact (List.mem_filter.mp hpc).2
          have hneg_ge : alNegT1.length ≤ (M_edge D (flipSample mT1) pHi pLo).length :=
            cover (halT1_nd.filter _) fun x hx =>
              hMT1_neg x (List.mem_filter.mp hx).1 (Or.inr ⟨(List.mem_filter.mp hx).1, of_decide_eq_true (List.mem_filter.mp hx).2⟩)
          have hE1_mem : (pHi, pLo) ∈ (vEdges D.forest (sampleHomes D mT1)).filter
              (fun e => decide ((elems mT1.neg).length - (2 * t - 2) ≤ (M_edge D (flipSample mT1) e.1 e.2).length)) :=
            List.mem_filter.mpr ⟨hedge_mT1, decide_eq_true (by dsimp only; omega)⟩
          have hcfg_mem : CandVT4tM1.tight1 (.bridge pHi pLo) uListT1 oList z1 ∈ buildCandsVT4tM1 D mT1 := by
            unfold buildCandsVT4tM1
            simp only [List.mem_append]; left; right
            rw [if_pos hsz_T1_eq]
            simp only [List.mem_append]
            rcases hcases_U with h1 | h2 | ⟨ht2, hu2⟩
            · left; left; left
              have hal2 := halT1_abs (by omega)
              rw [if_pos (by omega : 2 * t ≤ PT1.length ∧ PT1.length ≤ 2 * t + 2), List.mem_flatMap]
              refine ⟨(pHi, pLo), hE1_mem, ?_⟩
              rw [List.mem_flatMap]
              have hlen_eq : outSubT1.length = PT1.length - 2 * t := by omega
              refine ⟨outSubT1, ?_, ?_⟩
              · rw [← hlen_eq, houtT1_edge]; exact filter_mem_sublistsLen _ (M_edge D mT1 pHi pLo)
              · rw [List.mem_flatMap]
                refine ⟨oList, ?_, List.mem_map.mpr ⟨z1, hz1_in, rfl⟩⟩
                change oList ∈ choices (exitHitFibers S_cut (fun y => y ∈ uListT1))
                rw [hUT1_fun]; exact hO_mem
            · left; left; right
              have hal2 := halT1_abs (by omega)
              rw [if_pos (arith_6b1_range ht h2 hal2 hPT1_len hpartT1), List.mem_flatMap]
              refine ⟨(pHi, pLo), hE1_mem, ?_⟩
              rw [List.mem_flatMap]
              have hlen_eq : outSubT1.length = PT1.length - (2 * t - 1) := by omega
              refine ⟨outSubT1, ?_, ?_⟩
              · rw [← hlen_eq, houtT1_edge]; exact filter_mem_sublistsLen _ (M_edge D mT1 pHi pLo)
              · rw [List.mem_flatMap]
                refine ⟨oList, ?_, List.mem_map.mpr ⟨z1, hz1_in, rfl⟩⟩
                change oList ∈ choices (exitHitFibers S_cut (fun y => y ∈ uListT1))
                rw [hUT1_fun]; exact hO_mem
            · left; right
              rw [if_pos (by change t = 2 ∧ 2 ≤ PT1.length ∧ PT1.length ≤ 5; refine ⟨ht2, ?_, ?_⟩ <;> omega), List.mem_flatMap]
              refine ⟨(pHi, pLo), hE1_mem, ?_⟩
              rw [List.mem_flatMap]
              have hlen_eq : outSubT1.length = PT1.length - 2 := by omega
              refine ⟨outSubT1, ?_, ?_⟩
              · rw [← hlen_eq, houtT1_edge]; exact filter_mem_sublistsLen _ (M_edge D mT1 pHi pLo)
              · rw [List.mem_flatMap]
                refine ⟨oList, ?_, List.mem_map.mpr ⟨z1, hz1_in, rfl⟩⟩
                change oList ∈ choices (exitHitFibers S_cut (fun y => y ∈ uListT1))
                rw [hUT1_fun]; exact hO_mem
          have hnearT1 : ∀ w k y, w ≠ z1 → w ≠ w₁ → s.neg y → exitLevel S_cut w k y →
              ∃ z, mT1.neg z ∧ exitLevel S_cut w k z := fun w k y hnez hne1 hyn hlv =>
            ⟨g w, Or.inl ⟨w, ⟨k, y, hyn, hlv⟩, hnez, hne1, rfl⟩, hclose w k y hyn hlv⟩
          exact finish_tight1 (.bridge pHi pLo) mT1 uListT1 oList O U c₁ r₁ z1 hsub_mT1 huListT1_iff hO_eq
            hl₁ hball_sub₁ hcore₁ hr_s hlower (hcov₁ z1 hz1_in).1 hz1_eq hnearT1
            (by change 1 ≤ PT1.length; omega) hPT1_le
            (by change PT1.length + (elems mT1.neg).length ≤ 4 * t - 1; omega)
            hT1_ok hcfg_mem
        · -- Branch 6B2: `sampleSize mT1 = 4 * t`, forcing `|U| = 2 * t`, `|VT1| = 2 * t - 2`, `alT1.length = 2`!
          obtain ⟨hU_full, hVT1_eq, halT1_eq2⟩ :=
            arith_6b2_entry ht hU_le hVT1_le halT1_3 halT1_abs hPT1_len hNT1_len hpartT1 hsz_mT1 hT1_ok
          have hb₁_real : Realizes (Ball G c₁ (r₁ : Int)) s :=
            ⟨fun y hy => hcore₁ y (hlower y hy), fun y hy hhit => hb_nat.2 y hy (hball_sub₁ y hhit)⟩
          by_cases hc₁_wall : S_cut.wall c₁
          · -- Surrogate center `c₁` landed on `S_cut.wall` → dispatch to `supply_bag` on `pHi` or `pLo`!
            rcases bridge_wall_sub_endpoints D (vPar_some (mem_vEdges.mp hedge).2).1 hdeg c₁ hc₁_wall with hbagHi | hbagLo
            · exact supply_bag pHi c₁ r₁ (vPar_some (mem_vEdges.mp hedge).2).2.1 hb₁_real hbagHi
            · exact supply_bag pLo c₁ r₁ (mem_vEdges.mp hedge).1 hb₁_real hbagLo
          · -- `¬ S_cut.wall c₁` → 3-Gate `tight2` (`|mT2| = 4 * t - 1`)!
            obtain ⟨z2, δ₂, hz2_in, hz2_ne, hδ₂_le, hz2_eq⟩ := hnot_wall₁ hc₁_wall
            -- Canonical ordering when `δ₂ = 0` so `(z1', z2', δ₂) ∈ buildSlackPairs oList`!
            let z1' : Fin n := if δ₂ = 0 then (if z1.val < z2.val then z1 else z2) else z1
            let z2' : Fin n := if δ₂ = 0 then (if z1.val < z2.val then z2 else z1) else z2
            have hz1'_in : z1' ∈ oList := by dsimp [z1']; split <;> (try split) <;> assumption
            have hz2'_in : z2' ∈ oList := by dsimp [z2']; split <;> (try split) <;> assumption
            have hz12'_ne : z1' ≠ z2' := by
              dsimp [z1', z2']; split
              · split
                · exact hz2_ne.symm
                · exact hz2_ne
              · exact hz2_ne.symm
            have hz1'_eq : r₁ = dist G c₁ z1' + (exitMinLvl S_cut U z1' - 1) := by
              dsimp [z1']
              by_cases hd0 : δ₂ = 0
              · rw [if_pos hd0]; split
                · exact hz1_eq
                · omega
              · rw [if_neg hd0]; exact hz1_eq
            have hz2'_eq : r₁ = dist G c₁ z2' + (exitMinLvl S_cut U z2' - 1) + δ₂ := by
              dsimp [z2']
              by_cases hd0 : δ₂ = 0
              · rw [if_pos hd0]; split
                · exact hz2_eq
                · omega
              · rw [if_neg hd0]; exact hz2_eq
            have hpr_mem : (z1', z2', δ₂) ∈ buildSlackPairs oList := by
              by_cases hd0 : δ₂ = 0
              · have heq_p : (z1', z2', δ₂) = if z1.val < z2.val then (z1, z2, 0) else (z2, z1, 0) := by
                  dsimp [z1', z2']; rw [if_pos hd0, if_pos hd0, hd0]; split <;> rfl
                rw [heq_p]
                exact mem_buildSlackPairs_zero hz1_in hz2_in hz2_ne.symm
              · have hd1 : δ₂ = 1 := by omega
                have heq_p : (z1', z2', δ₂) = (z1, z2, 1) := by
                  dsimp [z1', z2']; rw [if_neg hd0, if_neg hd0, hd1]
                rw [heq_p]
                exact mem_buildSlackPairs_one hz1_in hz2_in hz2_ne.symm
            have hne_pair_iff : ∀ w, (w ≠ z1' ∧ w ≠ z2') ↔ (w ≠ z1 ∧ w ≠ z2) := by
              intro w; dsimp [z1', z2']
              by_cases hd0 : δ₂ = 0
              · rw [if_pos hd0, if_pos hd0]; split
                · rfl
                · exact and_comm
              · rw [if_neg hd0, if_neg hd0]
            let w₂ := ((elems S_cut.wall).filter (fun w => decide (w ≠ z1' ∧ w ≠ z2'))).headD base
            let VT2 : VertexSet n := fun x => ∃ w, ExitNeeds S_cut s w ∧ w ≠ z1' ∧ w ≠ z2' ∧ w ≠ w₂ ∧ g w = x
            have hVT2s : Subset VT2 s.neg := by rintro _ ⟨w, hw, _, _, _, rfl⟩; exact hgn w hw
            have hVT2_sub_VT1 : Subset VT2 VT1 := by
              rintro x ⟨w, hw, hne1', hne2', hnew2, rfl⟩
              have ⟨hnez1, hnez2⟩ := (hne_pair_iff w).mp ⟨hne1', hne2'⟩
              refine ⟨w, hw, hnez1, ?_, rfl⟩
              have hfilt_eq : ((elems S_cut.wall).filter (fun u => decide (u ≠ z1))).filter (fun u => decide (u ≠ z2)) =
                  (elems S_cut.wall).filter (fun u => decide (u ≠ z1' ∧ u ≠ z2')) := by
                rw [List.filter_filter]
                congr 1; funext u
                by_cases hu : u ≠ z1 ∧ u ≠ z2
                · have hu' := (hne_pair_iff u).mpr hu
                  simp [hu.1, hu.2, hu'.1, hu'.2]
                · have hu' : ¬ (u ≠ z1' ∧ u ≠ z2') := fun h => hu ((hne_pair_iff u).mp h)
                  by_cases h1 : u = z1
                  · subst h1; simp [hu']
                  · by_cases h2 : u = z2
                    · subst h2; simp [hu']
                    · exact False.elim (hu ⟨h1, h2⟩)
              rcases filter_headD_mem_pair ((elems S_cut.wall).filter (fun u => decide (u ≠ z1))) base z2 with h0 | h1
              · have h0' : w₁ = z2 := h0
                exact h0'.symm ▸ hnez2
              · rw [hfilt_eq] at h1
                have h1' : w₁ = w₂ := h1
                exact h1'.symm ▸ hnew2
            have hz1'_wall : S_cut.wall z1' := hO_wall z1' (by rw [hO_eq]; exact hz1'_in)
            have hz2'_wall : S_cut.wall z2' := hO_wall z2' (by rw [hO_eq]; exact hz2'_in)
            have hw2_props : S_cut.wall w₂ ∧ w₂ ≠ z1' ∧ w₂ ≠ z2' := by
              let filt := (elems S_cut.wall).filter (fun w => decide (w ≠ z1' ∧ w ≠ z2'))
              cases hf : filt with
              | nil =>
                have hsub : ∀ x ∈ elems S_cut.wall, x ∈ ([z1', z2'] : List (Fin n)) := by
                  intro x hx
                  by_cases h1 : x = z1'
                  · simp [h1]
                  · by_cases h2 : x = z2'
                    · simp [h2]
                    · have : x ∈ filt := List.mem_filter.mpr ⟨hx, decide_eq_true ⟨h1, h2⟩⟩
                      rw [hf] at this; nomatch this
                have hcov := cover (nodup_elems S_cut.wall) hsub
                change setCard S_cut.wall ≤ 2 at hcov; omega
              | cons wh _ =>
                have hw2_eq : w₂ = wh := by dsimp [w₂]; change filt.headD base = wh; rw [hf]; rfl
                have hmf := List.mem_filter.mp (hf ▸ List.mem_cons_self)
                rw [hw2_eq]
                have hp := of_decide_eq_true hmf.2
                exact ⟨(mem_elems S_cut.wall wh).mp hmf.1, hp.1, hp.2⟩
            have hVT2_le : (elems VT2).length ≤ 2 * t - 3 := by
              let wsKeep := (((elems S_cut.wall).erase z1').erase z2').erase w₂
              have hsub : ∀ x ∈ elems VT2, x ∈ wsKeep.map g := by
                intro x hx
                obtain ⟨w, ⟨k, y, _, hlv⟩, h1, h2, h3, rfl⟩ := (mem_elems VT2 x).mp hx
                have hm0 : w ∈ elems S_cut.wall := (mem_elems S_cut.wall w).mpr hlv.1
                exact List.mem_map.mpr ⟨w,
                  (List.mem_erase_of_ne h3).mpr ((List.mem_erase_of_ne h2).mpr ((List.mem_erase_of_ne h1).mpr hm0)), rfl⟩
              have hcov := cover (nodup_elems VT2) hsub
              rw [List.length_map] at hcov
              have hm1 : z1' ∈ elems S_cut.wall := (mem_elems S_cut.wall z1').mpr hz1'_wall
              have hm2 : z2' ∈ (elems S_cut.wall).erase z1' :=
                (List.mem_erase_of_ne hz12'_ne.symm).mpr ((mem_elems S_cut.wall z2').mpr hz2'_wall)
              have hm3 : w₂ ∈ ((elems S_cut.wall).erase z1').erase z2' :=
                (List.mem_erase_of_ne hw2_props.2.2).mpr
                  ((List.mem_erase_of_ne hw2_props.2.1).mpr ((mem_elems S_cut.wall w₂).mpr hw2_props.1))
              have hl1 := List.length_erase_of_mem hm1
              have hl2 := List.length_erase_of_mem hm2
              have hl3 := List.length_erase_of_mem hm3
              dsimp only [wsKeep] at hcov
              change (elems S_cut.wall).length = 2 * t at hwall_eq; omega
            have hVT1_le_VT2 : (elems VT1).length ≤ (elems VT2).length + 1 := by
              let wDrop := if w₁ = z2 then w₂ else z2
              have hfilt_eq : ((elems S_cut.wall).filter (fun u => decide (u ≠ z1))).filter (fun u => decide (u ≠ z2)) =
                  (elems S_cut.wall).filter (fun u => decide (u ≠ z1' ∧ u ≠ z2')) := by
                rw [List.filter_filter]
                congr 1; funext u
                by_cases hu : u ≠ z1 ∧ u ≠ z2
                · have hu' := (hne_pair_iff u).mpr hu
                  simp [hu.1, hu.2, hu'.1, hu'.2]
                · have hu' : ¬ (u ≠ z1' ∧ u ≠ z2') := fun h => hu ((hne_pair_iff u).mp h)
                  by_cases h1 : u = z1
                  · subst h1; simp [hu']
                  · by_cases h2 : u = z2
                    · subst h2; simp [hu']
                    · exact False.elim (hu ⟨h1, h2⟩)
              have hsub : ∀ x ∈ elems VT1, x ∈ g wDrop :: elems VT2 := by
                intro x hx
                obtain ⟨w, hw, hnez1, hnew1, rfl⟩ := (mem_elems VT1 x).mp hx
                rcases filter_headD_mem_pair ((elems S_cut.wall).filter (fun u => decide (u ≠ z1))) base z2 with h0 | h1
                · have h0' : w₁ = z2 := h0
                  by_cases hw2 : w = w₂
                  · subst hw2; dsimp [wDrop]; rw [if_pos h0']; exact List.mem_cons_self
                  · have hne2 : w ≠ z2 := h0' ▸ hnew1
                    have ⟨h1', h2'⟩ := (hne_pair_iff w).mpr ⟨hnez1, hne2⟩
                    exact List.mem_cons_of_mem _ ((mem_elems VT2 _).mpr ⟨w, hw, h1', h2', hw2, rfl⟩)
                · rw [hfilt_eq] at h1
                  have hw12_eq : w₁ = w₂ := h1
                  by_cases hwz2 : w = z2
                  · subst w
                    by_cases h1z2 : w₁ = z2
                    · exact False.elim (hnew1 h1z2.symm)
                    · dsimp [wDrop]; rw [if_neg h1z2]; exact List.mem_cons_self
                  · have ⟨h1', h2'⟩ := (hne_pair_iff w).mpr ⟨hnez1, hwz2⟩
                    exact List.mem_cons_of_mem _ ((mem_elems VT2 _).mpr ⟨w, hw, h1', h2', hw12_eq ▸ hnew1, rfl⟩)
              have hcov := cover (nodup_elems VT1) hsub
              simp only [List.length_cons] at hcov; exact hcov
            have hVT2_eq : (elems VT2).length = 2 * t - 3 :=
              arith_6b2_vt2 ht hVT1_eq hVT2_le hVT1_le_VT2
            let S₀T2 : Sample n := ⟨U, VT2, fun y ⟨hp, hn⟩ => s.disjoint y ⟨hUs y hp, hVT2s y hn⟩⟩
            have hsubT2 : Subsample s S₀T2 := ⟨hUs, hVT2s⟩
            have hT2T1 : Subsample S₀T1 S₀T2 := ⟨fun _ h => h, hVT2_sub_VT1⟩
            obtain ⟨halT2_nd, halLoT2_2, halHiT2_1, halT2_3, halT2_in, halLoT2_abs, hedge_mT2, _, _, hstrictT2⟩ :=
              hfam_spec S₀T2 hsubT2
            obtain ⟨y₀, hy₀U, hy₀i⟩ := hmeet_of_ge (by rw [hU_full]; exact Nat.add_le_add_left ht1 t |> fun h => by simpa [Nat.two_mul] using h)
            have hmeetT2 : ∃ y₀, (S₀T2.pos y₀ ∨ S₀T2.neg y₀) ∧ InSubtree D.forest pLo (home D y₀) :=
              ⟨y₀, Or.inl hy₀U, hy₀i⟩
            have halLoT2_le1 : (mkLo S₀T2).length ≤ 1 := halLoT2_abs hmeetT2
            let alLoT2 := mkLo S₀T2
            let alHiT2 := mkHi S₀T2
            let alT2 := alLoT2 ++ alHiT2
            have halT2_mono : alT1.length ≤ alLoT2.length + alHiT2.length := by
              have hm := hfam_mono S₀T1 S₀T2 hT2T1
              dsimp [alT1, alLoT2, alHiT2]; rw [List.length_append]; exact Nat.add_le_add hm.1 hm.2
            obtain ⟨halT2_sum, halLoT2_eq1, halHiT2_eq1⟩ :=
              arith_6b2_lo_hi halT1_eq2 halT2_mono halLoT2_le1 halHiT2_1
            have halT2_eq2 : alT2.length = 2 := by
              dsimp [alT2]; rw [List.length_append]; exact halT2_sum
            obtain ⟨aLo, haLo_eq⟩ : ∃ aLo, alLoT2 = [aLo] := by
              cases h : alLoT2 with
              | nil => rw [h] at halLoT2_eq1; simp at halLoT2_eq1
              | cons a tl =>
                cases tl with
                | nil => exact ⟨a, rfl⟩
                | cons _ _ => rw [h] at halLoT2_eq1; simp at halLoT2_eq1
            obtain ⟨aHi, haHi_eq⟩ : ∃ aHi, alHiT2 = [aHi] := by
              cases h : alHiT2 with
              | nil => rw [h] at halHiT2_eq1; simp at halHiT2_eq1
              | cons a tl =>
                cases tl with
                | nil => exact ⟨a, rfl⟩
                | cons _ _ => rw [h] at halHiT2_eq1; simp at halHiT2_eq1
            have halT2_eq_pair : alT2 = [aLo, aHi] := by dsimp [alT2]; rw [haLo_eq, haHi_eq]; rfl
            let mT2 := addVerts4tM1 s S₀T2 hsubT2 alT2
            have hsub_mT2 : Subsample s mT2 := subsample_addVerts4tM1 s S₀T2 hsubT2 alT2
            obtain ⟨hPT2_len, hNT2_len, hpartT2, hsz_mT2⟩ := addVerts4tM1_counts s S₀T2 hsubT2 alT2 halT2_nd halT2_in
            let alPosT2 := alT2.filter (fun x => decide (s.pos x))
            let alNegT2 := alT2.filter (fun x => decide (s.neg x))
            let PT2 := elems mT2.pos
            change PT2.length = (elems U).length + alPosT2.length at hPT2_len
            change (elems mT2.neg).length = (elems VT2).length + alNegT2.length at hNT2_len
            change alPosT2.length + alNegT2.length = alT2.length at hpartT2
            change sampleSize mT2 = PT2.length + (elems mT2.neg).length at hsz_mT2
            obtain ⟨htotT2, hPT2_range, hPT2_pos1, htotT2_le, hszT2_le⟩ :=
              arith_6b2_counts ht hU_full hVT2_eq halT2_eq2 hPT2_len hNT2_len hpartT2 hsz_mT2
            obtain ⟨hMLo_pos, hMLo_neg, hMHi_pos, hMHi_neg⟩ := hstrictT2 hmeetT2
            have haLo_mem : aLo ∈ alLoT2 := haLo_eq ▸ List.mem_cons_self
            have haHi_mem : aHi ∈ alHiT2 := haHi_eq ▸ List.mem_cons_self
            have haLo_al : aLo ∈ alT2 := halT2_eq_pair ▸ List.mem_cons_self
            have haHi_al : aHi ∈ alT2 := halT2_eq_pair ▸ List.mem_cons_of_mem _ List.mem_cons_self
            have haLo_in := halT2_in aLo haLo_al
            have haHi_in := halT2_in aHi haHi_al
            have hmkT2_mem : ∀ (outSub : List (Fin n)),
                (∀ y, y ∈ PT2.filter (fun v => decide (v ∉ outSub)) ↔ U y) →
                CandVT4tM1.tight2 pHi pLo (PT2.filter (fun v => decide (v ∉ outSub))) oList z1' z2' δ₂ ∈
                  (choices (exitHitFibers S_cut (fun v => v ∈ PT2.filter (fun v => decide (v ∉ outSub))))).flatMap
                    (fun oL => (buildSlackPairs oL).map fun pr =>
                      CandVT4tM1.tight2 pHi pLo (PT2.filter (fun v => decide (v ∉ outSub))) oL pr.1 pr.2.1 pr.2.2) := by
              intro outSub hiff
              have hfun : (fun v => v ∈ PT2.filter (fun v => decide (v ∉ outSub))) = U :=
                funext fun v => propext (hiff v)
              rw [List.mem_flatMap]
              refine ⟨oList, ?_, List.mem_map.mpr ⟨(z1', z2', δ₂), hpr_mem, rfl⟩⟩
              rw [hfun]; exact hO_mem
            have hnearT2 : ∀ w k y, w ≠ z1' → w ≠ z2' → w ≠ w₂ → s.neg y → exitLevel S_cut w k y →
                ∃ z, mT2.neg z ∧ exitLevel S_cut w k z := fun w k y h1 h2 h3 hyn hlv =>
              ⟨g w, Or.inl ⟨w, ⟨k, y, hyn, hlv⟩, h1, h2, h3, rfl⟩, hclose w k y hyn hlv⟩
            rcases haLo_in.1 with haLo_p | haLo_n <;> rcases haHi_in.1 with haHi_p | haHi_n
            · -- Both positive: `alPos2 = 2`, `outSub = [aLo, aHi]`
              have hpos2 : PT2.length - 2 * t = 2 := by
                have : alPosT2 = [aLo, aHi] := by simp [alPosT2, halT2_eq_pair, haLo_p, haHi_p]
                rw [this, hU_full] at hPT2_len; simp only [List.length_cons, List.length_nil] at hPT2_len
                rw [hPT2_len]; exact Nat.add_sub_cancel_left (2 * t) 2
              let outSub := [aLo, aHi]
              let uList := PT2.filter (fun v => decide (v ∉ outSub))
              have hu_iff : ∀ y, y ∈ uList ↔ U y := by
                intro y
                simp only [uList, outSub, PT2, mT2, addVerts4tM1, S₀T2, halT2_eq_pair, List.mem_filter, mem_elems, decide_eq_true_eq]
                constructor
                · rintro ⟨hyU | ⟨hya, _⟩, hnot⟩
                  · exact hyU
                  · exact False.elim (hnot hya)
                · intro hyU
                  refine ⟨Or.inl hyU, fun hmem => ?_⟩
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                  rcases hmem with rfl | rfl
                  · exact haLo_in.2 (Or.inl hyU)
                  · exact haHi_in.2 (Or.inl hyU)
              have hcfg_mem : CandVT4tM1.tight2 pHi pLo uList oList z1' z2' δ₂ ∈ buildCandsVT4tM1 D mT2 := by
                unfold buildCandsVT4tM1
                simp only [List.mem_append]; right
                rw [if_pos ⟨htotT2, hPT2_range.1, hPT2_range.2⟩]
                rw [if_neg (by rw [hpos2]; decide : ¬ PT2.length - 2 * t = 0), if_neg (by rw [hpos2]; decide : ¬ PT2.length - 2 * t = 1)]
                rw [List.mem_flatMap]
                refine ⟨(pHi, pLo), hedge_mT2, List.mem_flatMap.mpr ⟨aLo, hMLo_pos aLo haLo_mem (Or.inr ⟨haLo_al, haLo_p⟩),
                  List.mem_flatMap.mpr ⟨aHi, hMHi_pos aHi haHi_mem (Or.inr ⟨haHi_al, haHi_p⟩), hmkT2_mem outSub hu_iff⟩⟩⟩
              exact finish_tight2 pHi pLo mT2 uList oList O U c₁ r₁ z1' z2' δ₂ hsub_mT2 hu_iff hO_eq
                hl₁ hball_sub₁ hcore₁ hr_s hlower (hcov₁ z1' hz1'_in).1 hz1'_eq
                (hcov₁ z2' hz2'_in).1 hz2'_eq hnearT2
                hPT2_pos1 hPT2_range.2 htotT2_le hszT2_le hcfg_mem
            · -- `aLo` pos, `aHi` neg: `alPos2 = 1`, branch `E1a`, `outSub = [aLo]`
              have hhi_notp : ¬ s.pos aHi := fun hp => s.disjoint aHi ⟨hp, haHi_n⟩
              have hpos1 : PT2.length - 2 * t = 1 := by
                have : alPosT2 = [aLo] := by simp [alPosT2, halT2_eq_pair, haLo_p, hhi_notp]
                rw [this, hU_full] at hPT2_len; simp only [List.length_cons, List.length_nil] at hPT2_len
                rw [hPT2_len]; exact Nat.add_sub_cancel_left (2 * t) 1
              let outSub := [aLo]
              let uList := PT2.filter (fun v => decide (v ∉ outSub))
              have hu_iff : ∀ y, y ∈ uList ↔ U y := by
                intro y
                simp only [uList, outSub, PT2, mT2, addVerts4tM1, S₀T2, halT2_eq_pair, List.mem_filter, mem_elems, decide_eq_true_eq]
                constructor
                · rintro ⟨hyU | ⟨hya, hyp⟩, hnot⟩
                  · exact hyU
                  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hya hnot
                    rcases hya with rfl | rfl
                    · exact False.elim (hnot rfl)
                    · exact False.elim (hhi_notp hyp)
                · intro hyU
                  refine ⟨Or.inl hyU, fun hmem => ?_⟩
                  simp only [List.mem_singleton] at hmem; subst hmem
                  exact haLo_in.2 (Or.inl hyU)
              have hE1a_mem : (pHi, pLo) ∈ (vEdges D.forest (sampleHomes D mT2)).filter
                  (fun e => decide (1 ≤ (M_hi_strict D (flipSample mT2) e.1 e.2).length)) := by
                refine List.mem_filter.mpr ⟨hedge_mT2, decide_eq_true ?_⟩
                have hm := hMHi_neg aHi haHi_mem (Or.inr ⟨haHi_al, haHi_n⟩)
                cases h : M_hi_strict D (flipSample mT2) pHi pLo with
                | nil => rw [h] at hm; nomatch hm
                | cons _ _ => simp
              have hcfg_mem : CandVT4tM1.tight2 pHi pLo uList oList z1' z2' δ₂ ∈ buildCandsVT4tM1 D mT2 := by
                unfold buildCandsVT4tM1
                simp only [List.mem_append]; right
                rw [if_pos ⟨htotT2, hPT2_range.1, hPT2_range.2⟩]
                rw [if_neg (by rw [hpos1]; decide : ¬ PT2.length - 2 * t = 0), if_pos hpos1, List.mem_append]
                left
                rw [List.mem_flatMap]
                refine ⟨(pHi, pLo), hE1a_mem, List.mem_flatMap.mpr
                  ⟨aLo, hMLo_pos aLo haLo_mem (Or.inr ⟨haLo_al, haLo_p⟩), hmkT2_mem outSub hu_iff⟩⟩
              exact finish_tight2 pHi pLo mT2 uList oList O U c₁ r₁ z1' z2' δ₂ hsub_mT2 hu_iff hO_eq
                hl₁ hball_sub₁ hcore₁ hr_s hlower (hcov₁ z1' hz1'_in).1 hz1'_eq
                (hcov₁ z2' hz2'_in).1 hz2'_eq hnearT2
                hPT2_pos1 hPT2_range.2 htotT2_le hszT2_le hcfg_mem
            · -- `aLo` neg, `aHi` pos: `alPos2 = 1`, branch `E1b`, `outSub = [aHi]`
              have hlo_notp : ¬ s.pos aLo := fun hp => s.disjoint aLo ⟨hp, haLo_n⟩
              have hpos1 : PT2.length - 2 * t = 1 := by
                have : alPosT2 = [aHi] := by simp [alPosT2, halT2_eq_pair, hlo_notp, haHi_p]
                rw [this, hU_full] at hPT2_len; simp only [List.length_cons, List.length_nil] at hPT2_len
                rw [hPT2_len]; exact Nat.add_sub_cancel_left (2 * t) 1
              let outSub := [aHi]
              let uList := PT2.filter (fun v => decide (v ∉ outSub))
              have hu_iff : ∀ y, y ∈ uList ↔ U y := by
                intro y
                simp only [uList, outSub, PT2, mT2, addVerts4tM1, S₀T2, halT2_eq_pair, List.mem_filter, mem_elems, decide_eq_true_eq]
                constructor
                · rintro ⟨hyU | ⟨hya, hyp⟩, hnot⟩
                  · exact hyU
                  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hya hnot
                    rcases hya with rfl | rfl
                    · exact False.elim (hlo_notp hyp)
                    · exact False.elim (hnot rfl)
                · intro hyU
                  refine ⟨Or.inl hyU, fun hmem => ?_⟩
                  simp only [List.mem_singleton] at hmem; subst hmem
                  exact haHi_in.2 (Or.inl hyU)
              have hE1b_mem : (pHi, pLo) ∈ (vEdges D.forest (sampleHomes D mT2)).filter
                  (fun e => decide (1 ≤ (M_lo_strict D (flipSample mT2) e.2).length)) := by
                refine List.mem_filter.mpr ⟨hedge_mT2, decide_eq_true ?_⟩
                have hm := hMLo_neg aLo haLo_mem (Or.inr ⟨haLo_al, haLo_n⟩)
                cases h : M_lo_strict D (flipSample mT2) pLo with
                | nil => rw [h] at hm; nomatch hm
                | cons _ _ => simp
              have hcfg_mem : CandVT4tM1.tight2 pHi pLo uList oList z1' z2' δ₂ ∈ buildCandsVT4tM1 D mT2 := by
                unfold buildCandsVT4tM1
                simp only [List.mem_append]; right
                rw [if_pos ⟨htotT2, hPT2_range.1, hPT2_range.2⟩]
                rw [if_neg (by rw [hpos1]; decide : ¬ PT2.length - 2 * t = 0), if_pos hpos1, List.mem_append]
                right
                rw [List.mem_flatMap]
                refine ⟨(pHi, pLo), hE1b_mem, List.mem_flatMap.mpr
                  ⟨aHi, hMHi_pos aHi haHi_mem (Or.inr ⟨haHi_al, haHi_p⟩), hmkT2_mem outSub hu_iff⟩⟩
              exact finish_tight2 pHi pLo mT2 uList oList O U c₁ r₁ z1' z2' δ₂ hsub_mT2 hu_iff hO_eq
                hl₁ hball_sub₁ hcore₁ hr_s hlower (hcov₁ z1' hz1'_in).1 hz1'_eq
                (hcov₁ z2' hz2'_in).1 hz2'_eq hnearT2
                hPT2_pos1 hPT2_range.2 htotT2_le hszT2_le hcfg_mem
            · -- Both negative: `alPos2 = 0`, branch `E0`, `outSub = []`
              have hlo_notp : ¬ s.pos aLo := fun hp => s.disjoint aLo ⟨hp, haLo_n⟩
              have hhi_notp : ¬ s.pos aHi := fun hp => s.disjoint aHi ⟨hp, haHi_n⟩
              have hpos0 : PT2.length - 2 * t = 0 := by
                have : alPosT2 = [] := by simp [alPosT2, halT2_eq_pair, hlo_notp, hhi_notp]
                rw [this, hU_full] at hPT2_len; simp only [List.length_nil, Nat.add_zero] at hPT2_len
                rw [hPT2_len]; exact Nat.sub_self (2 * t)
              let outSub : List (Fin n) := []
              let uList := PT2.filter (fun v => decide (v ∉ outSub))
              have hu_iff : ∀ y, y ∈ uList ↔ U y := by
                intro y
                simp only [uList, outSub, PT2, mT2, addVerts4tM1, S₀T2, halT2_eq_pair, List.mem_filter, mem_elems, decide_eq_true_eq]
                constructor
                · rintro ⟨hyU | ⟨hya, hyp⟩, _⟩
                  · exact hyU
                  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hya
                    rcases hya with rfl | rfl
                    · exact False.elim (hlo_notp hyp)
                    · exact False.elim (hhi_notp hyp)
                · intro hyU
                  exact ⟨Or.inl hyU, List.not_mem_nil⟩
              have hE0_mem : (pHi, pLo) ∈ (vEdges D.forest (sampleHomes D mT2)).filter
                  (fun e => decide (1 ≤ (M_hi_strict D (flipSample mT2) e.1 e.2).length)) := by
                refine List.mem_filter.mpr ⟨hedge_mT2, decide_eq_true ?_⟩
                have hm := hMHi_neg aHi haHi_mem (Or.inr ⟨haHi_al, haHi_n⟩)
                cases h : M_hi_strict D (flipSample mT2) pHi pLo with
                | nil => rw [h] at hm; nomatch hm
                | cons _ _ => simp
              have hcfg_mem : CandVT4tM1.tight2 pHi pLo uList oList z1' z2' δ₂ ∈ buildCandsVT4tM1 D mT2 := by
                unfold buildCandsVT4tM1
                simp only [List.mem_append]; right
                rw [if_pos ⟨htotT2, hPT2_range.1, hPT2_range.2⟩]
                rw [if_pos hpos0, List.mem_flatMap]
                exact ⟨(pHi, pLo), hE0_mem, hmkT2_mem outSub hu_iff⟩
              exact finish_tight2 pHi pLo mT2 uList oList O U c₁ r₁ z1' z2' δ₂ hsub_mT2 hu_iff hO_eq
                hl₁ hball_sub₁ hcore₁ hr_s hlower (hcov₁ z1' hz1'_in).1 hz1'_eq
                (hcov₁ z2' hz2'_in).1 hz2'_eq hnearT2
                hPT2_pos1 hPT2_range.2 htotT2_le hszT2_le hcfg_mem

end ProperVT4tM1Theorem

/-! ## Section 5: Sharp `K = 5` Corollaries (`t ≤ 9`) and Variable-Length Asymptotics -/

section SharpCorollariesAndAsymptotics

/-- Treewidth `t = 2`: proper sample compression with total size `15 = 5(2 + 1)`
    (`k = 7` points, `b = 8` bits). -/
theorem proper_compression_width_two_15 {n : Nat} (hn : 1 ≤ n)
    (G : Graph n) (tw : TreewidthAtMost G 2) :
    HasProperCompression G 15 := by
  have hb : varBits (maxStatesVT4tM1 2) ≤ 8 :=
    varBits_le_of_le (maxStatesVT4tM1_le_of_check chkVT4tM1_2)
  exact ⟨7, varBits (maxStatesVT4tM1 2), by omega, proper_point_budget_vt_4t_minus_1 (by decide) hn G tw⟩

/-- Treewidth `t = 3`: proper sample compression with total size `20 = 5(3 + 1)`
    (`k = 11` points, `b = 9` bits). -/
theorem proper_compression_width_three_20 {n : Nat} (hn : 1 ≤ n)
    (G : Graph n) (tw : TreewidthAtMost G 3) :
    HasProperCompression G 20 := by
  have hb : varBits (maxStatesVT4tM1 3) ≤ 9 :=
    varBits_le_of_le (maxStatesVT4tM1_le_of_check chkVT4tM1_3)
  exact ⟨11, varBits (maxStatesVT4tM1 3), by omega, proper_point_budget_vt_4t_minus_1 (by decide) hn G tw⟩

/-- Treewidth `t = 4`: proper sample compression with total size `25 = 5(4 + 1)`
    (`k = 15` points, `b = 10` bits). -/
theorem proper_compression_width_four_25 {n : Nat} (hn : 1 ≤ n)
    (G : Graph n) (tw : TreewidthAtMost G 4) :
    HasProperCompression G 25 := by
  have hb : varBits (maxStatesVT4tM1 4) ≤ 10 :=
    varBits_le_of_le (maxStatesVT4tM1_le_of_check chkVT4tM1_4)
  exact ⟨15, varBits (maxStatesVT4tM1 4), by omega, proper_point_budget_vt_4t_minus_1 (by decide) hn G tw⟩

/-- Treewidth `t = 5`: proper sample compression with total size `30 = 5(5 + 1)`
    (`k = 19` points, `b = 11` bits). -/
theorem proper_compression_width_five_30 {n : Nat} (hn : 1 ≤ n)
    (G : Graph n) (tw : TreewidthAtMost G 5) :
    HasProperCompression G 30 := by
  have hb : varBits (maxStatesVT4tM1 5) ≤ 11 :=
    varBits_le_of_le (maxStatesVT4tM1_le_of_check chkVT4tM1_5)
  exact ⟨19, varBits (maxStatesVT4tM1 5), by omega, proper_point_budget_vt_4t_minus_1 (by decide) hn G tw⟩

/-- Treewidth `t = 6`: proper sample compression with total size `35 = 5(6 + 1)`
    (`k = 23` points, `b = 12` bits). -/
theorem proper_compression_width_six_35 {n : Nat} (hn : 1 ≤ n)
    (G : Graph n) (tw : TreewidthAtMost G 6) :
    HasProperCompression G 35 := by
  have hb : varBits (maxStatesVT4tM1 6) ≤ 12 :=
    varBits_le_of_le (maxStatesVT4tM1_le_of_check chkVT4tM1_6)
  exact ⟨23, varBits (maxStatesVT4tM1 6), by omega, proper_point_budget_vt_4t_minus_1 (by decide) hn G tw⟩

/-- Treewidth `t = 7`: proper sample compression with total size `40 = 5(7 + 1)`
    (`k = 27` points, `b = 13` bits). -/
theorem proper_compression_width_seven_40 {n : Nat} (hn : 1 ≤ n)
    (G : Graph n) (tw : TreewidthAtMost G 7) :
    HasProperCompression G 40 := by
  have hb : varBits (maxStatesVT4tM1 7) ≤ 13 :=
    varBits_le_of_le (maxStatesVT4tM1_le_of_check chkVT4tM1_7)
  exact ⟨27, varBits (maxStatesVT4tM1 7), by omega, proper_point_budget_vt_4t_minus_1 (by decide) hn G tw⟩

/-- Treewidth `t = 8`: proper sample compression with total size `45 = 5(8 + 1)`
    (`k = 31` points, `b = 14` bits). -/
theorem proper_compression_width_eight_45 {n : Nat} (hn : 1 ≤ n)
    (G : Graph n) (tw : TreewidthAtMost G 8) :
    HasProperCompression G 45 := by
  have hb : varBits (maxStatesVT4tM1 8) ≤ 14 :=
    varBits_le_of_le (maxStatesVT4tM1_le_of_check chkVT4tM1_8)
  exact ⟨31, varBits (maxStatesVT4tM1 8), by omega, proper_point_budget_vt_4t_minus_1 (by decide) hn G tw⟩

/-- Treewidth `t = 9`: proper sample compression with total size `50 = 5(9 + 1)`
    (`k = 35` points, `b = 15` bits). -/
theorem proper_compression_width_nine_50 {n : Nat} (hn : 1 ≤ n)
    (G : Graph n) (tw : TreewidthAtMost G 9) :
    HasProperCompression G 50 := by
  have hb : varBits (maxStatesVT4tM1 9) ≤ 15 :=
    varBits_le_of_le (maxStatesVT4tM1_le_of_check chkVT4tM1_9)
  exact ⟨35, varBits (maxStatesVT4tM1 9), by omega, proper_point_budget_vt_4t_minus_1 (by decide) hn G tw⟩

/-- Uniform `K = 5` proper graph-ball sample compression for all treewidths `t ≤ 9`. -/
theorem proper_compression_5_le_9 {n t : Nat} (ht : t ≤ 9) (hn : 1 ≤ n)
    (G : Graph n) (tw : TreewidthAtMost G t) :
    HasProperCompression G (5 * (t + 1)) := by
  match t with
  | 0 => exact ⟨1, 0, by omega, width_zero ⟨0, hn⟩ tw⟩
  | 1 => exact ⟨2, 0, by omega, ForestExact2.width_one_exact_2_0 hn G tw⟩
  | 2 => exact proper_compression_width_two_15 hn G tw
  | 3 => exact proper_compression_width_three_20 hn G tw
  | 4 => exact proper_compression_width_four_25 hn G tw
  | 5 => exact proper_compression_width_five_30 hn G tw
  | 6 => exact proper_compression_width_six_35 hn G tw
  | 7 => exact proper_compression_width_seven_40 hn G tw
  | 8 => exact proper_compression_width_eight_45 hn G tw
  | 9 => exact proper_compression_width_nine_50 hn G tw
  | _ + 10 => omega

private theorem maxUpTo_le_u9 (m : Nat) (f : Nat → Nat) (acc B : Nat)
    (hacc : acc ≤ B) (hf : ∀ i < m, f i ≤ B) :
    maxUpTo m f acc ≤ B := by
  induction m generalizing acc with
  | zero => exact hacc
  | succ m ih =>
    simp only [maxUpTo]
    exact ih (max acc (f m)) (Nat.max_le.mpr ⟨hacc, hf m (Nat.lt_succ_self m)⟩)
      (fun i hi => hf i (Nat.lt_succ_of_lt hi))

private theorem ceilDiv_le_self_u9 (a b : Nat) (hb : 1 ≤ b) : ceilDiv a b ≤ a := by
  unfold ceilDiv
  cases a with
  | zero =>
    have hlt : 0 + b - 1 < b := by omega
    rw [Nat.div_eq_of_lt hlt]
    exact Nat.le_refl 0
  | succ a' =>
    apply Nat.div_le_of_le_mul
    have h1 : (b - 1) * 1 ≤ (b - 1) * (a' + 1) := Nat.mul_le_mul_left (b - 1) (by omega)
    have h2 : (b - 1) * (a' + 1) + (a' + 1) = b * (a' + 1) := by
      have hsucc : b - 1 + 1 = b := by omega
      calc (b - 1) * (a' + 1) + (a' + 1) = (b - 1) * (a' + 1) + 1 * (a' + 1) := by rw [Nat.one_mul]
      _ = (b - 1 + 1) * (a' + 1) := by rw [← Nat.add_mul]
      _ = b * (a' + 1) := by rw [hsucc]
    omega

private theorem linBound_le_mul_u9 {N maxR S B : Nat} {f : Nat → Nat}
    (hf : ∀ r ≤ maxR, f r ≤ B) :
    linBound N maxR S f ≤ N * (maxR + 1) * B := by
  unfold linBound
  have h0 : f 0 ≤ B := hf 0 (Nat.zero_le _)
  have hsl : linSlope f maxR ≤ B := by
    unfold linSlope
    apply maxUpTo_le_u9 (maxR + 1) _ 0 B (Nat.zero_le B)
    intro r hr
    by_cases hr0 : r = 0
    · simp [hr0]
    · simp only [hr0, ↓reduceIte]
      exact Nat.le_trans (ceilDiv_le_self_u9 (f r - f 0) r (by omega))
        (Nat.le_trans (Nat.sub_le _ _) (hf r (by omega)))
  have h1 : N * f 0 ≤ N * B := Nat.mul_le_mul_left N h0
  have h2 : min (N * maxR) S * linSlope f maxR ≤ (N * maxR) * B :=
    Nat.mul_le_mul (Nat.min_le_left _ _) hsl
  have h3 : N * B + (N * maxR) * B = N * (maxR + 1) * B := by
    calc N * B + (N * maxR) * B = (N + N * maxR) * B := by rw [← Nat.add_mul]
    _ = (N * 1 + N * maxR) * B := by rw [Nat.mul_one]
    _ = (N * (1 + maxR)) * B := by rw [← Nat.mul_add]
    _ = N * (maxR + 1) * B := by rw [Nat.add_comm 1 maxR]
  omega

private theorem sumUpTo_le_u9 {m : Nat} {f g : Nat → Nat}
    (h : ∀ i < m, f i ≤ g i) : sumUpTo m f ≤ sumUpTo m g := by
  induction m with
  | zero => simp [sumUpTo]
  | succ m ih =>
    simp only [sumUpTo]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h m (Nat.lt_succ_self m))

private theorem sumUpTo_mono_u9 {m1 m2 : Nat} (h : m1 ≤ m2) (f : Nat → Nat) :
    sumUpTo m1 f ≤ sumUpTo m2 f := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => simp only [sumUpTo]; omega

private theorem sumUpTo_mul_right_u9 (m : Nat) (f : Nat → Nat) (c : Nat) :
    sumUpTo m (fun i => f i * c) = sumUpTo m f * c := by
  induction m with
  | zero => simp [sumUpTo]
  | succ m ih => simp only [sumUpTo, ih, Nat.add_mul]

private theorem sumUpTo_fastBinom_le_eight {r : Nat} (hr : r ≤ 3) :
    sumUpTo (r + 1) (fastBinom r) ≤ 8 := by
  match r with
  | 0 | 1 | 2 | 3 => decide
  | _ + 4 => omega

private theorem fastBinom_le_three_u9 {r k : Nat} (hr : r ≤ 3) :
    fastBinom r k ≤ 3 := by
  match r with
  | 0 | 1 | 2 | 3 =>
    match k with
    | 0 | 1 | 2 | 3 => decide
    | _ + 4 => simp [fastBinom, binom]
  | _ + 4 => omega

private theorem innerJCap_le_eight_maxProd_u9 {cap p r jMax M : Nat}
    (hr : r ≤ 3) (hcap : maxProd cap ≤ M) :
    innerJCap cap p r jMax ≤ 8 * M := by
  unfold innerJCap
  have h1 : sumUpTo (min r jMax + 1) (fun jOut =>
      if 1 ≤ p - jOut ∧ p - jOut ≤ cap then fastBinom r jOut * fastBalProd cap (p - jOut) else 0) ≤
      sumUpTo (min r jMax + 1) (fun jOut => fastBinom r jOut * M) := by
    apply sumUpTo_le_u9
    intro jOut _
    split
    · rw [← balProd_eq_fastBalProd]
      exact Nat.mul_le_mul_left _ (Nat.le_trans (balProd_le_maxProd (p - jOut) cap) hcap)
    · exact Nat.zero_le _
  have h2 : sumUpTo (min r jMax + 1) (fun jOut => fastBinom r jOut * M) ≤
      sumUpTo (r + 1) (fun jOut => fastBinom r jOut * M) :=
    sumUpTo_mono_u9 (Nat.succ_le_succ (Nat.min_le_left _ _)) _
  calc sumUpTo (min r jMax + 1) (fun jOut =>
          if 1 ≤ p - jOut ∧ p - jOut ≤ cap then fastBinom r jOut * fastBalProd cap (p - jOut) else 0)
      ≤ sumUpTo (r + 1) (fun jOut => fastBinom r jOut * M) := Nat.le_trans h1 h2
    _ = sumUpTo (r + 1) (fastBinom r) * M := sumUpTo_mul_right_u9 (r + 1) (fastBinom r) M
    _ ≤ 8 * M := Nat.mul_le_mul_right M (sumUpTo_fastBinom_le_eight hr)

private theorem slackPairsCount_le_two_sq_u9 : ∀ u : Nat, slackPairsCount u ≤ 2 * (u * u)
  | 0 => by decide
  | k + 1 => by
    have ih := slackPairsCount_le_two_sq_u9 k
    dsimp [slackPairsCount]
    have hsq : 2 * ((k + 1) * (k + 1)) = 2 * (k * k) + 4 * k + 2 := by
      simp [Nat.mul_add, Nat.add_mul]; omega
    omega

private theorem edgeNegCap_le_u9 (E neg alNeg : Nat) : edgeNegCap E neg alNeg ≤ E := by
  unfold edgeNegCap
  split
  · exact Nat.le_refl E
  · exact Nat.min_le_left _ _

private theorem maxProd_le_three_pow_u9 : ∀ m : Nat, maxProd m ≤ 3 ^ ((m + 2) / 3) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 | 1 | 2 | 3 | 4 => decide
    | m + 5 =>
      have h1 := ih (m + 2) (by omega)
      have hdiv : (m + 5 + 2) / 3 = (m + 2 + 2) / 3 + 1 := by omega
      rw [hdiv, Nat.pow_succ, Nat.mul_comm]
      simp only [maxProd]
      exact Nat.mul_le_mul_left 3 h1

private theorem mul_const_tt (a b t : Nat) : (a * t) * (b * t) = (a * b) * (t * t) := by
  rw [Nat.mul_assoc, Nat.mul_left_comm t b t, ← Nat.mul_assoc, ← Nat.mul_assoc]

private theorem cube_2t_plus_4 (t : Nat) :
    (2 * t + 4) * (2 * t + 4) * (2 * t + 4) =
    8 * (t * t * t) + 48 * (t * t) + 96 * t + 64 := by
  have hsq : (2 * t + 4) * (2 * t + 4) = 4 * (t * t) + 16 * t + 16 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, mul_const_tt 2 2 t]
    omega
  rw [hsq, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  have h1 : 4 * (t * t) * (2 * t) = 8 * (t * t * t) := by
    rw [Nat.mul_assoc 4 (t * t), Nat.mul_left_comm (t * t) 2 t, ← Nat.mul_assoc 4 2]
  have h2 : 4 * (t * t) * 4 = 16 * (t * t) := by
    rw [Nat.mul_comm (4 * (t * t)) 4, ← Nat.mul_assoc 4 4]
  have h3 : 16 * t * (2 * t) = 32 * (t * t) := mul_const_tt 16 2 t
  omega

/-- Asymptotic state-count upper bound: for all `t ≥ 2`, `maxStatesVT4tM1 t ≤ sub4tPoly t * 3^⌊(2t+2)/3⌋`. -/
theorem maxStatesVT4tM1_le_sub4tPoly_three_pow (t : Nat) (ht : 2 ≤ t) :
    maxStatesVT4tM1 t ≤ sub4tPoly t * 3 ^ ((2 * t + 2) / 3) := by
  have hM_le : maxProd (2 * t) ≤ 3 ^ ((2 * t + 2) / 3) := maxProd_le_three_pow_u9 (2 * t)
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left (sub4tPoly t) hM_le)
  unfold maxStatesVT4tM1
  apply maxUpTo_le_u9 (2 * t + 3) _ 0 _ (Nat.zero_le _)
  intro p hp
  by_cases hp0 : p = 0
  · simp [hp0]
  · simp only [hp0, ↓reduceIte]
    apply maxUpTo_le_u9 (4 * t) _ 0 _ (Nat.zero_le _)
    intro neg hneg
    by_cases htot : p + neg ≤ 4 * t - 1
    · simp only [htot, ↓reduceIte]
      let M := maxProd (2 * t)
      have hMpos : 1 ≤ M := maxProd_pos (2 * t)
      have hMt1 : maxProd (t + 1) ≤ M := maxProd_mono (by omega)
      unfold vt4tM1StateBound
      dsimp only
      have hF : p + neg ≤ 4 * t := by omega
      have hE : 2 * (p + neg) - 2 ≤ 8 * t := by omega
      have hBag : (if neg ≤ t + 1 then
            4 * linBound (p + neg) 1 p (fun r => innerJCap (t + 1) p r (1 - (neg - t)))
          else 0) ≤ 256 * t * M := by
        split
        · have h1 := linBound_le_mul_u9 (N := p + neg) (maxR := 1) (S := p) (B := 8 * M)
            (f := fun r => innerJCap (t + 1) p r (1 - (neg - t)))
            (fun r hr => innerJCap_le_eight_maxProd_u9 (r := r) (by omega) hMt1)
          have h2 : 4 * ((p + neg) * 2 * (8 * M)) ≤ 4 * (4 * t * 2 * (8 * M)) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right (8 * M) (Nat.mul_le_mul_right 2 hF))
          have h3 : 4 * (4 * t * 2 * (8 * M)) = 256 * t * M := by
            have : 4 * (4 * t * 2 * (8 * M)) = (4 * 4 * 2 * 8) * t * M := by ac_rfl
            exact this
          exact Nat.le_trans (Nat.mul_le_mul_left 4 h1) (h3 ▸ h2)
        · exact Nat.zero_le _
      have hBr : (if neg ≤ t + 2 then
            2 * linBound (p + neg - 1) 2 p (fun r => innerJCap (t + 1) p r (2 - (neg - t)))
          else 0) ≤ 192 * t * M := by
        split
        · have h1 := linBound_le_mul_u9 (N := p + neg - 1) (maxR := 2) (S := p) (B := 8 * M)
            (f := fun r => innerJCap (t + 1) p r (2 - (neg - t)))
            (fun r hr => innerJCap_le_eight_maxProd_u9 (r := r) (by omega) hMt1)
          have h2 : 2 * ((p + neg - 1) * 3 * (8 * M)) ≤ 2 * (4 * t * 3 * (8 * M)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (8 * M) (Nat.mul_le_mul_right 3 (by omega)))
          have h3 : 2 * (4 * t * 3 * (8 * M)) = 192 * t * M := by
            have : 2 * (4 * t * 3 * (8 * M)) = (2 * 4 * 3 * 8) * t * M := by ac_rfl
            exact this
          exact Nat.le_trans (Nat.mul_le_mul_left 2 h1) (h3 ▸ h2)
        · exact Nat.zero_le _
      have hRoot : (if neg ≤ t + 2 then
            innerJCap (t + 1) p (min 2 p) (2 - (neg - t))
          else 0) ≤ 8 * M := by
        split
        · exact innerJCap_le_eight_maxProd_u9 (Nat.le_trans (Nat.min_le_left _ _) (by decide)) hMt1
        · exact Nat.zero_le _
      have hCB : (if neg ≤ t + 3 then
            linBound (2 * (p + neg) - 2) 3 (3 * p) (fun r => innerJCap (t + 1) p r (3 - (neg - t)))
          else 0) ≤ 256 * t * M := by
        split
        · have h1 := linBound_le_mul_u9 (N := 2 * (p + neg) - 2) (maxR := 3) (S := 3 * p) (B := 8 * M)
            (f := fun r => innerJCap (t + 1) p r (3 - (neg - t)))
            (fun r hr => innerJCap_le_eight_maxProd_u9 hr hMt1)
          have h2 : (2 * (p + neg) - 2) * 4 * (8 * M) ≤ 8 * t * 4 * (8 * M) :=
            Nat.mul_le_mul_right (8 * M) (Nat.mul_le_mul_right 4 hE)
          have h3 : 8 * t * 4 * (8 * M) = 256 * t * M := by
            have : 8 * t * 4 * (8 * M) = (8 * 4 * 8) * t * M := by ac_rfl
            exact this
          exact Nat.le_trans h1 (h3 ▸ h2)
        · exact Nat.zero_le _
      have hBrg : (if neg ≤ 2 * t + 2 then
            linBound (2 * (p + neg) - 2) 3 (3 * p)
              (fun r => innerJCap (2 * t) p r (3 - (neg - (2 * t - 1))))
          else 0) ≤ 256 * t * M := by
        split
        · have h1 := linBound_le_mul_u9 (N := 2 * (p + neg) - 2) (maxR := 3) (S := 3 * p) (B := 8 * M)
            (f := fun r => innerJCap (2 * t) p r (3 - (neg - (2 * t - 1))))
            (fun r hr => innerJCap_le_eight_maxProd_u9 hr (Nat.le_refl M))
          have h2 : (2 * (p + neg) - 2) * 4 * (8 * M) ≤ 8 * t * 4 * (8 * M) :=
            Nat.mul_le_mul_right (8 * M) (Nat.mul_le_mul_right 4 hE)
          have h3 : 8 * t * 4 * (8 * M) = 256 * t * M := by
            have : 8 * t * 4 * (8 * M) = (8 * 4 * 8) * t * M := by ac_rfl
            exact this
          exact Nat.le_trans h1 (h3 ▸ h2)
        · exact Nat.zero_le _
      have hLinBinom : ∀ (E' rM k : Nat), E' ≤ 8 * t → rM ≤ 3 →
          linBound E' rM (3 * p) (fun r => fastBinom r k) ≤ 96 * t := by
        intro E' rM k hE' hrM
        have h1 := linBound_le_mul_u9 (N := E') (maxR := rM) (S := 3 * p) (B := 3)
          (f := fun r => fastBinom r k)
          (fun r hr => fastBinom_le_three_u9 (Nat.le_trans hr hrM))
        have h2 : E' * (rM + 1) * 3 ≤ (8 * t) * 4 * 3 :=
          Nat.mul_le_mul_right 3 (Nat.mul_le_mul hE' (by omega))
        have h3 : (8 * t) * 4 * 3 = 96 * t := by omega
        exact Nat.le_trans h1 (h3 ▸ h2)
      have hTight1 : (if p + neg = 4 * t - 1 then
            (if 2 * t ≤ p ∧ p ≤ 2 * t + 2 then
              2 * t * linBound (edgeNegCap (2 * (p + neg) - 2) neg (neg - (2 * t - 2)))
                (3 - (neg - (2 * t - 2))) (3 * p) (fun r => fastBinom r (p - 2 * t))
            else 0) +
            (if 2 * t - 1 ≤ p ∧ p ≤ 2 * t + 1 then
              2 * (2 * t - 1) * linBound (edgeNegCap (2 * (p + neg) - 2) neg (neg - (2 * t - 2)))
                (3 - (neg - (2 * t - 2))) (3 * p) (fun r => fastBinom r (p - (2 * t - 1)))
            else 0) +
            (if t = 2 ∧ 2 ≤ p ∧ p ≤ 5 then
              if p = 5 then 8 * min (edgeNegCap (2 * (p + neg) - 2) neg (neg - (2 * t - 2))) p
              else 8 * linBound (edgeNegCap (2 * (p + neg) - 2) neg (neg - (2 * t - 2)))
                (3 - (neg - (2 * t - 2))) (3 * p) (fun r => fastBinom r (p - 2))
            else 0) +
            (if t = 2 ∧ 3 ≤ p ∧ p ≤ 6 then
              3 * linBound (edgeNegCap (2 * (p + neg) - 2) neg (neg - 1))
                (3 - (neg - 1)) (3 * p) (fun r => fastBinom r (p - 3))
            else 0)
          else 0) ≤ (576 * (t * t) + 1056 * t) * M := by
        split
        · have hE1 : edgeNegCap (2 * (p + neg) - 2) neg (neg - (2 * t - 2)) ≤ 8 * t :=
            Nat.le_trans (edgeNegCap_le_u9 _ _ _) hE
          have hECB : edgeNegCap (2 * (p + neg) - 2) neg (neg - 1) ≤ 8 * t :=
            Nat.le_trans (edgeNegCap_le_u9 _ _ _) hE
          have hr1 : 3 - (neg - (2 * t - 2)) ≤ 3 := by omega
          have hrCB : 3 - (neg - 1) ≤ 3 := by omega
          have hb1 : (if 2 * t ≤ p ∧ p ≤ 2 * t + 2 then
                2 * t * linBound (edgeNegCap (2 * (p + neg) - 2) neg (neg - (2 * t - 2)))
                  (3 - (neg - (2 * t - 2))) (3 * p) (fun r => fastBinom r (p - 2 * t))
              else 0) ≤ 192 * (t * t) := by
            split
            · have := Nat.mul_le_mul_left (2 * t) (hLinBinom _ _ (p - 2 * t) hE1 hr1)
              have hmul : 2 * t * (96 * t) = 192 * (t * t) := mul_const_tt 2 96 t
              omega
            · exact Nat.zero_le _
          have hb2 : (if 2 * t - 1 ≤ p ∧ p ≤ 2 * t + 1 then
                2 * (2 * t - 1) * linBound (edgeNegCap (2 * (p + neg) - 2) neg (neg - (2 * t - 2)))
                  (3 - (neg - (2 * t - 2))) (3 * p) (fun r => fastBinom r (p - (2 * t - 1)))
              else 0) ≤ 384 * (t * t) := by
            split
            · have h1 := Nat.mul_le_mul (by omega : 2 * (2 * t - 1) ≤ 4 * t)
                (hLinBinom _ _ (p - (2 * t - 1)) hE1 hr1)
              have hmul : 4 * t * (96 * t) = 384 * (t * t) := mul_const_tt 4 96 t
              omega
            · exact Nat.zero_le _
          have hb3 : (if t = 2 ∧ 2 ≤ p ∧ p ≤ 5 then
                if p = 5 then 8 * min (edgeNegCap (2 * (p + neg) - 2) neg (neg - (2 * t - 2))) p
                else 8 * linBound (edgeNegCap (2 * (p + neg) - 2) neg (neg - (2 * t - 2)))
                  (3 - (neg - (2 * t - 2))) (3 * p) (fun r => fastBinom r (p - 2))
              else 0) ≤ 768 * t := by
            split
            · split
              · have := Nat.min_le_left (edgeNegCap (2 * (p + neg) - 2) neg (neg - (2 * t - 2))) p
                omega
              · have := Nat.mul_le_mul_left 8 (hLinBinom _ _ (p - 2) hE1 hr1); omega
            · exact Nat.zero_le _
          have hb4 : (if t = 2 ∧ 3 ≤ p ∧ p ≤ 6 then
                3 * linBound (edgeNegCap (2 * (p + neg) - 2) neg (neg - 1))
                  (3 - (neg - 1)) (3 * p) (fun r => fastBinom r (p - 3))
              else 0) ≤ 288 * t := by
            split
            · have := Nat.mul_le_mul_left 3 (hLinBinom _ _ (p - 3) hECB hrCB); omega
            · exact Nat.zero_le _
          have hmulM : (576 * (t * t) + 1056 * t) * 1 ≤ (576 * (t * t) + 1056 * t) * M :=
            Nat.mul_le_mul_left _ hMpos
          omega
        · exact Nat.zero_le _
      have hTight2 : (if p + neg = 4 * t - 1 ∧ 2 * t ≤ p ∧ p ≤ 2 * t + 2 then
            slackPairsCount (2 * t) *
              (if p - 2 * t = 0 then min (2 * (p + neg) - 2) neg
               else if p - 2 * t = 1 then min p (2 * neg) + min p neg
               else p)
          else 0) ≤ 64 * (t * t * t) * M := by
        split
        · have hs : slackPairsCount (2 * t) ≤ 8 * (t * t) := by
            have h1 := slackPairsCount_le_two_sq_u9 (2 * t)
            have h2 : 2 * (2 * t * (2 * t)) = 8 * (t * t) := by
              rw [mul_const_tt 2 2 t, ← Nat.mul_assoc]
            omega
          have hpairs : (if p - 2 * t = 0 then min (2 * (p + neg) - 2) neg
               else if p - 2 * t = 1 then min p (2 * neg) + min p neg
               else p) ≤ 8 * t := by
            split
            · exact Nat.le_trans (Nat.min_le_left _ _) hE
            · split
              · have := Nat.min_le_left p (2 * neg)
                have := Nat.min_le_left p neg
                omega
              · omega
          have h1 := Nat.mul_le_mul hs hpairs
          have h2 : 8 * (t * t) * (8 * t) = 64 * (t * t * t) := by
            rw [Nat.mul_assoc 8 (t * t), Nat.mul_left_comm (t * t) 8 t, ← Nat.mul_assoc 8 8]
          have hmulM : 64 * (t * t * t) * 1 ≤ 64 * (t * t * t) * M :=
            Nat.mul_le_mul_left _ hMpos
          omega
        · exact Nat.zero_le _
      have hpoly : 64 * (t * t * t) + 576 * (t * t) + 2016 * t + 8 ≤ sub4tPoly t := by
        unfold sub4tPoly
        dsimp only
        have hge80 : 80 ≤ (40 * t + 80) + 64 * (t * t) := by omega
        have h1 : 12 * (((2 * t + 4) * (2 * t + 4) * (2 * t + 4)) * 80) ≤
            12 * (((2 * t + 4) * (2 * t + 4) * (2 * t + 4)) * ((40 * t + 80) + 64 * (t * t))) :=
          Nat.mul_le_mul_left 12 (Nat.mul_le_mul_left _ hge80)
        refine Nat.le_trans ?_ h1
        rw [cube_2t_plus_4 t]
        simp only [Nat.add_mul, Nat.mul_add]
        omega
      have hsum_le :
          256 * t * M + 192 * t * M + 8 * M + 256 * t * M + 256 * t * M +
            (576 * (t * t) + 1056 * t) * M + 64 * (t * t * t) * M ≤ sub4tPoly t * M := by
        have hcoeff :
            256 * t * M + 192 * t * M + 8 * M + 256 * t * M + 256 * t * M +
              (576 * (t * t) + 1056 * t) * M + 64 * (t * t * t) * M =
            (64 * (t * t * t) + 576 * (t * t) + 2016 * t + 8) * M := by
          simp only [← Nat.add_mul]
          congr 1
          omega
        rw [hcoeff]
        exact Nat.mul_le_mul_right M hpoly
      exact Nat.le_trans
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (Nat.add_le_add hBag hBr) hRoot) hCB) hBrg) hTight1) hTight2)
        hsum_le
    · simp only [htot, ↓reduceIte]; exact Nat.zero_le _

/-- Asymptotic sub-`5.06 t` proper sample compression theorem using variable-length bitstrings
    (`k = 4t - 1` points + `varBits (sub4tPoly t * 3^⌊(2t+2)/3⌋)` bits, shaving 1 bit asymptotically
    over fixed-length `ceilLog2` encoding). -/
theorem proper_compression_sub_506 {n t : Nat} (ht : 1 ≤ t) (hn : 1 ≤ n)
    (G : Graph n) (tw : TreewidthAtMost G t) :
    HasProperCompression G ((4 * t - 1) + varBits (sub4tPoly t * 3 ^ ((2 * t + 2) / 3))) := by
  by_cases ht1 : t = 1
  · subst ht1
    exact ⟨2, 0, by omega, ForestExact2.width_one_exact_2_0 hn G tw⟩
  · have ht2 : 2 ≤ t := by omega
    have h1 := maxStatesVT4tM1_le_sub4tPoly_three_pow t ht2
    have h2 : varBits (maxStatesVT4tM1 t) ≤ varBits (sub4tPoly t * 3 ^ ((2 * t + 2) / 3)) :=
      varBits_le_of_le (Nat.le_trans h1 (le_two_pow_varBits_sub_one _))
    exact ⟨4 * t - 1, varBits (maxStatesVT4tM1 t), by omega,
      proper_point_budget_vt_4t_minus_1 ht2 hn G tw⟩

end SharpCorollariesAndAsymptotics

end Research.Compact.Improved5UpTo9

#print axioms Research.Compact.Improved5UpTo9.proper_point_budget_vt_4t_minus_1
#print axioms Research.Compact.Improved5UpTo9.proper_compression_width_two_15
#print axioms Research.Compact.Improved5UpTo9.proper_compression_width_three_20
#print axioms Research.Compact.Improved5UpTo9.proper_compression_width_four_25
#print axioms Research.Compact.Improved5UpTo9.proper_compression_width_five_30
#print axioms Research.Compact.Improved5UpTo9.proper_compression_width_six_35
#print axioms Research.Compact.Improved5UpTo9.proper_compression_width_seven_40
#print axioms Research.Compact.Improved5UpTo9.proper_compression_width_eight_45
#print axioms Research.Compact.Improved5UpTo9.proper_compression_width_nine_50
#print axioms Research.Compact.Improved5UpTo9.proper_compression_5_le_9
#print axioms Research.Compact.Improved5UpTo9.maxStatesVT4tM1_le_sub4tPoly_three_pow
#print axioms Research.Compact.Improved5UpTo9.proper_compression_sub_506
