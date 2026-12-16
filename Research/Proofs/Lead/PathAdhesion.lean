import Research.Proofs.Lead.TreeReduction2t

namespace Research.Compact.PathAdhesion
open Lead A0031 A0031.Sweep UniqueHit Tree2t

/-!
# Tree-Path Adhesion Decomposition for `2t`-Trimmed Separators

In `TreeReduction2t.lean`, separating a band around `home D c` between two gate bags
`pLo = rep D lo base` and `pHi = rep D hi base` used `(t + 1)²` independent trim index
pairs `(dLo, dHi)` on the `2t`-wall tier.

Here we exploit the global tree topology of `D.forest`:
1. If `lo = 0` (`pLo = home D u`) and `c ∈ D.bags pLo`, a single 1-anchor bag `.oneBag u`
   (wall size `≤ t + 1`) already covers `c`.
2. In unbounded-top sweeps (`.oneFull`, `.twoTop`), `hi = top a` satisfies
   `rep D (top a) x = rep D (top a) base` for *every* vertex `x`, so no upper gate `pHi`
   is needed at all (`aboveLoCut`, single trimmed wall of size `≤ t`).
3. For bounded two-gate bands (`pLo, pHi`), consider the connected component `C` of
   `home D c` in `T \ {pLo, pHi}`:
   - If `pLo = pHi` or `C` does not touch `pHi`, `onlyLoCut` separates `C` using a
     **single** trimmed bag at `pLo` of wall size `≤ t`.
   - If `C` does not touch `pLo`, `onlyHiCut` separates `C` using a **single** trimmed
     bag at `pHi` of wall size `≤ t`.
   - If `pLo ≠ pHi` and `C` touches **both** `pLo` and `pHi`, acyclicity of `D.forest`
     forces `C` to be the unique interior bridge component along the tree path between
     `pLo` and `pHi`: its exit neighbor `qLo` adjacent to `pLo` is deterministically
     `stepToward D pLo pHi`, and its exit neighbor `qHi` adjacent to `pHi` is
     deterministically `stepToward D pHi pLo`. The resulting `bridgeCut` has wall
     `(bags pLo ∩ bags qLo) ∪ (bags pHi ∩ bags qHi)` of size `≤ 2t` with **multiplicity 1**
     (zero `(dLo, dHi)` parameters), collapsing the `2t`-wall tier from `O(t²)` modes to
     the constant `{0, 2, 1}`.
-/

section CardinalityAndTreePath

theorem setCard_mono {n : Nat} {X Y : VertexSet n} (h : Subset X Y) :
    setCard X ≤ setCard Y := by
  classical
  unfold setCard
  generalize List.finRange n = xs
  induction xs with
  | nil => simp
  | cons a xs ih =>
    by_cases hx : X a <;> by_cases hy : Y a <;> simp_all <;>
      first | omega | exact False.elim (hy (h a hx))

theorem setCard_union_le {n : Nat} {X Y Z : VertexSet n}
    (h : ∀ x, X x → Y x ∨ Z x) : setCard X ≤ setCard Y + setCard Z := by
  classical
  unfold setCard
  generalize List.finRange n = xs
  induction xs with
  | nil => simp
  | cons a xs ih =>
    by_cases hx : X a <;> by_cases hy : Y a <;> by_cases hz : Z a <;> simp_all <;>
      first | omega | exact False.elim ((h a hx).elim hy hz)

private theorem strictAncestor_depth_lt {a h : Nat} (F : ForestWitness a h) {u v : Fin a}
    (hsa : StrictAncestor F u v) : F.depth u < F.depth v := by
  induction hsa with
  | @parent x y hxy =>
    have := F.parent_depth x y hxy
    omega
  | @trans _ _ _ _ _ ih1 ih2 =>
    omega

private def ancStep {a : Nat} (par : Fin a → Option (Fin a)) : Nat → Fin a → Fin a
  | 0, x => x
  | k + 1, x => match par x with
    | none => x
    | some u => ancStep par k u

private theorem ancStep_inSubtree {a h : Nat} (F : ForestWitness a h) :
    ∀ (k : Nat) (x : Fin a), InSubtree F (ancStep F.parent k x) x
  | 0, _ => Or.inl rfl
  | k + 1, x => by
    cases hp : F.parent x with
    | none => simp [ancStep, hp]; exact Or.inl rfl
    | some u =>
      simp only [ancStep, hp]
      rcases ancStep_inSubtree F k u with heq | hsa
      · rw [← heq]; exact Or.inr (.parent hp)
      · exact Or.inr (.trans hsa (.parent hp))

private theorem ancStep_depth {a h : Nat} (F : ForestWitness a h) :
    ∀ (k : Nat) (x : Fin a), k ≤ F.depth x →
      F.depth (ancStep F.parent k x) = F.depth x - k
  | 0, _, _ => rfl
  | k + 1, x, hk => by
    cases hp : F.parent x with
    | none =>
      have := F.root_depth x hp
      omega
    | some u =>
      simp only [ancStep, hp]
      have hdu := F.parent_depth u x hp
      have ih := ancStep_depth F k u (by omega)
      omega

private theorem ancStep_parent_at_gap {a h : Nat} (F : ForestWitness a h) :
    ∀ (k : Nat) {p target : Fin a},
      StrictAncestor F p target →
      F.depth target = F.depth p + 1 + k →
      ParentStep F p (ancStep F.parent k target)
  | 0, p, target, hsa, hdep => by
    dsimp [ancStep]
    obtain ⟨u, hpu, hrel⟩ := strictAncestor_iff_parent.mp hsa
    rcases hrel with rfl | hstrict
    · exact hpu
    · have hlt := strictAncestor_depth_lt F hstrict
      have hdt := F.parent_depth u target hpu
      omega
  | k + 1, p, target, hsa, hdep => by
    obtain ⟨u, hpu, hrel⟩ := strictAncestor_iff_parent.mp hsa
    have hsome : F.parent target = some u := hpu
    simp only [ancStep, hsome]
    have hdt := F.parent_depth u target hpu
    rcases hrel with rfl | hstrict
    · omega
    · exact ancStep_parent_at_gap F k hstrict (by omega)

theorem root_inSubtree_all {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (x : Fin a) :
    InSubtree D.forest D.root x := by
  have hsub := ancStep_inSubtree D.forest (D.forest.depth x) x
  have hdep := ancStep_depth D.forest (D.forest.depth x) x (Nat.le_refl _)
  have hzero : D.forest.depth (ancStep D.forest.parent (D.forest.depth x) x) = 0 := by omega
  cases hp : D.forest.parent (ancStep D.forest.parent (D.forest.depth x) x) with
  | none =>
    have hr := (D.root_unique _).mp hp
    rw [hr] at hsub
    exact hsub
  | some u =>
    have hdu := D.forest.parent_depth u _ hp
    omega

/-- Deterministic first step from `p` toward `target` in the tree `D.forest`. -/
noncomputable def stepToward {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (p target : Fin a) : Fin a := by
  classical
  exact if StrictAncestor D.forest p target then
    ancStep D.forest.parent (D.forest.depth target - (D.forest.depth p + 1)) target
  else
    (D.forest.parent p).getD p

theorem stepToward_spec {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {p target : Fin a} (hne : p ≠ target) :
    (StrictAncestor D.forest p target ∧
      ParentStep D.forest p (stepToward D p target) ∧
      InSubtree D.forest (stepToward D p target) target) ∨
    (¬ StrictAncestor D.forest p target ∧
      ParentStep D.forest (stepToward D p target) p) := by
  classical
  by_cases hsa : StrictAncestor D.forest p target
  · left
    have hlt := strictAncestor_depth_lt D.forest hsa
    let k := D.forest.depth target - (D.forest.depth p + 1)
    have hstep_eq : stepToward D p target = ancStep D.forest.parent k target := by
      simp [stepToward, hsa, k]
    rw [hstep_eq]
    refine ⟨hsa, ?_, ancStep_inSubtree D.forest k target⟩
    exact ancStep_parent_at_gap D.forest k hsa (by omega)
  · right
    have hstep_eq : stepToward D p target = (D.forest.parent p).getD p := by
      simp [stepToward, hsa]
    rw [hstep_eq]
    refine ⟨hsa, ?_⟩
    cases hp : D.forest.parent p with
    | some u =>
      simp
      exact hp
    | none =>
      have hr : p = D.root := (D.root_unique p).mp hp
      subst hr
      rcases root_inSubtree_all D target with heq | hstrict
      · exact False.elim (hne heq.symm)
      · exact False.elim (hsa hstrict)

/-- If a component of `T \ {p₁, p₂}` (`p₁ ≠ p₂`) touches both `p₁` at `q₁` and `p₂` at `q₂`,
    then `q₁` is uniquely `stepToward D p₁ p₂`. -/
theorem bridge_exit_eq_stepToward {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {p₁ p₂ q₁ q₂ : Fin a} (hne : p₁ ≠ p₂)
    {r : Nat}
    (hw : Within (avoidGraph D.forest (fun i => i = p₁ ∨ i = p₂)) r q₁ q₂)
    (ha₁ : ParentAdj D.forest q₁ p₁)
    (ha₂ : ParentAdj D.forest q₂ p₂)
    (hq₂_ne : q₂ ≠ p₁) :
    q₁ = stepToward D p₁ p₂ := by
  let P : Fin a → Prop := fun i => i = p₁ ∨ i = p₂
  have hp₁ : P p₁ := Or.inl rfl
  rcases stepToward_spec D hne with ⟨_, hpq_star, hsub_t⟩ | ⟨hnot_sa, hqp_star⟩
  · let qStar := stepToward D p₁ p₂
    have hsub_q₂ : InSubtree D.forest qStar q₂ :=
      (inSubtree_adj hpq_star ha₂ hq₂_ne hne.symm).mpr hsub_t
    have hsub_q₁ : InSubtree D.forest qStar q₁ :=
      (within_inSubtree hp₁ hpq_star (within_reverse hw)).mp hsub_q₂
    rcases ha₁ with hq₁p₁ | hp₁q₁
    · have hsa_bad : StrictAncestor D.forest qStar p₁ := by
        rcases hsub_q₁ with rfl | hst
        · exact .parent hq₁p₁
        · exact .trans hst (.parent hq₁p₁)
      have hlt := strictAncestor_depth_lt D.forest hsa_bad
      have hdep := D.forest.parent_depth p₁ qStar hpq_star
      omega
    · rcases hsub_q₁ with rfl | hst
      · rfl
      · have hlt := strictAncestor_depth_lt D.forest hst
        have h1 := D.forest.parent_depth p₁ qStar hpq_star
        have h2 := D.forest.parent_depth p₁ q₁ hp₁q₁
        omega
  · rcases ha₁ with hq₁p₁ | hp₁q₁
    · have e1 : D.forest.parent p₁ = some q₁ := hq₁p₁
      have e2 : D.forest.parent p₁ = some (stepToward D p₁ p₂) := hqp_star
      exact Option.some.inj (e1.symm.trans e2)
    · have hsub_q₂ : InSubtree D.forest q₁ q₂ :=
        (within_inSubtree hp₁ hp₁q₁ hw).mp (Or.inl rfl)
      have hsub_p₂ : InSubtree D.forest q₁ p₂ :=
        (inSubtree_adj hp₁q₁ ha₂ hq₂_ne hne.symm).mp hsub_q₂
      have hsa_bad : StrictAncestor D.forest p₁ p₂ := by
        rcases hsub_p₂ with rfl | hst
        · exact .parent hp₁q₁
        · exact .trans (.parent hp₁q₁) hst
      exact False.elim (hnot_sa hsa_bad)

end CardinalityAndTreePath

section SafeAdhesionAndComponentCuts

/-- Total adhesion set: `bags p ∩ bags q` when `q` and `p` are tree-adjacent in a reduced
    decomposition (otherwise empty), guaranteeing cardinality `≤ t` unconditionally. -/
noncomputable def safeAdhesion {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (p q : Fin a) : VertexSet n := by
  classical
  exact if ParentAdj D.forest q p ∧ D.bags p ≠ D.bags q ∧ 1 ≤ t then
    fun v => D.bags p v ∧ D.bags q v
  else
    fun _ => False

theorem safeAdhesion_wall_bound {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (p q : Fin a) :
    setCard (safeAdhesion D p q) ≤ t := by
  classical
  dsimp [safeAdhesion]
  by_cases h : ParentAdj D.forest q p ∧ D.bags p ≠ D.bags q ∧ 1 ≤ t
  · rw [if_pos h]
    obtain ⟨hadj, hne_bag, ht⟩ := h
    let ws := elems (D.bags p)
    have hws_len : ws.length ≤ t + 1 := D.width_bound p
    by_cases hfull : t < ws.length
    · have hex_diff : ∃ z ∈ ws, ¬ D.bags q z := by
        apply Classical.byContradiction
        intro hno
        have hall : ∀ z ∈ ws, D.bags q z := fun z hz =>
          Classical.byContradiction fun hnq => hno ⟨z, hz, hnq⟩
        have hsub_pq : ws ⊆ elems (D.bags q) := fun z hz => (mem_elems _ _).mpr (hall z hz)
        have hq_len : (elems (D.bags q)).length ≤ t + 1 := D.width_bound q
        have hall_rev : ∀ y, D.bags q y → D.bags p y := by
          intro y hy
          apply Classical.byContradiction
          intro hnp
          have hy_not_ws : y ∉ ws := fun hm => hnp ((mem_elems _ _).mp hm)
          have hnd_cons : (y :: ws).Nodup := List.nodup_cons.mpr ⟨hy_not_ws, nodup_elems _⟩
          have hsub_cons : (y :: ws) ⊆ elems (D.bags q) := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact (mem_elems _ _).mpr hy
            · exact hsub_pq hx'
          have hbad := cover hnd_cons hsub_cons
          simp only [List.length_cons] at hbad
          omega
        apply hne_bag
        funext x; apply propext
        exact ⟨fun hp => hall x ((mem_elems _ _).mpr hp), hall_rev x⟩
      obtain ⟨z, hz_ws, hnq_z⟩ := hex_diff
      have hcov : setCard (fun v => D.bags p v ∧ D.bags q v) ≤ (ws.erase z).length := by
        apply card_cover _ (ws.erase z)
        intro v ⟨hpv, hqv⟩
        have hv_ne : v ≠ z := fun e => hnq_z (e ▸ hqv)
        exact (List.mem_erase_of_ne hv_ne).mpr ((mem_elems _ _).mpr hpv)
      have herase : (ws.erase z).length = ws.length - 1 := List.length_erase_of_mem hz_ws
      change setCard (fun v => D.bags p v ∧ D.bags q v) ≤ t
      omega
    · have hmono : setCard (fun v => D.bags p v ∧ D.bags q v) ≤ setCard (D.bags p) :=
        setCard_mono (fun _ hv => hv.1)
      change ws.length ≤ t + 1 at hws_len
      have : setCard (D.bags p) ≤ t := by change ws.length ≤ t; omega
      omega
  · rw [if_neg h]
    have hzero : setCard (fun _ : Fin n => False) = 0 := by
      have : elems (fun _ : Fin n => False) = [] :=
        List.eq_nil_iff_forall_not_mem.mpr fun x hx => (mem_elems _ x).mp hx
      exact congrArg List.length this
    rw [hzero]
    exact Nat.zero_le t

private theorem stable_avoid_rep {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {base i j : Fin a} (k : Nat)
    (he : ParentAdj D.forest i j)
    (hi : i ≠ rep D k base) (hj : j ≠ rep D k base) :
    rep D k i = rep D k base ↔ rep D k j = rep D k base := by
  have one {x y : Fin a} (hxy : ParentStep D.forest x y)
      (hx : x ≠ rep D k base) (hy : y ≠ rep D k base) :
      rep D k x = rep D k base ↔ rep D k y = rep D k base := by
    rcases edge D hxy k with h | ⟨px, py⟩
    · rw [h]
    · rw [px, py]
      exact ⟨fun e => False.elim (hx e), fun e => False.elim (hy e)⟩
  rcases he with hij | hji
  · exact one hij hi hj
  · exact (one hji hj hi).symm

/-- Unbounded-top single-trimmed-gate cut around `pLo = rep D lo base` (wall size `≤ t`). -/
noncomputable def aboveLoCut {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (base : Fin a) (lo : Nat) (dLo : Fin (t + 1)) : Cut G :=
  let pLo := rep D lo base
  let gLo := trimBag D pLo dLo
  let P : Fin a → Prop := fun i => i = pLo
  let T_int := avoidGraph D.forest P
  let Bad (q : Fin a) : Prop :=
    ParentAdj D.forest q pLo ∧ ∃ v, D.bags q v ∧ D.bags pLo v ∧ ¬ gLo v
  let Good (i : Fin a) : Prop :=
    rep D lo i ≠ pLo ∧ ¬ P i ∧ ¬ ∃ r q, Within T_int r i q ∧ Bad q
  { left := fun v => gLo v ∨ Good (home D v)
    right := fun v => gLo v ∨ ¬ Good (home D v)
    edge := by
      intro x y hxy
      obtain ⟨k, hkx, hky⟩ := D.edge_covered x y hxy
      have stays_good : ∀ {v : Fin n} {i j : Fin a},
          ¬ gLo v → D.bags i v → D.bags j v → (Good i ↔ Good j) := by
        intro v i j hnw hbi hbj
        obtain ⟨r, hwalk⟩ := D.occurrences_connected v i j hbi hbj
        have step_good : ∀ {b c : Fin a},
            ParentAdj D.forest b c → D.bags b v → D.bags c v → Good b → Good c := by
          intro b c hbc hbb hbc_v ⟨hrep_b, hnp_b, hnobad_b⟩
          have hnp_c : ¬ P c := by
            intro hc_eq
            change c = pLo at hc_eq
            subst hc_eq
            exact hnobad_b ⟨0, b, rfl, hbc, v, hbb, hbc_v, hnw⟩
          have hrep_c : rep D lo c ≠ pLo := fun e =>
            hrep_b ((stable_avoid_rep D lo hbc hnp_b hnp_c).mpr e)
          refine ⟨hrep_c, hnp_c, ?_⟩
          rintro ⟨r', q, hw_cq, hbad_q⟩
          have hadj_bc : T_int.adj b c := ⟨hbc, hnp_b, hnp_c⟩
          exact hnobad_b ⟨r' + 1, q, Or.inr ⟨c, hadj_bc, hw_cq⟩, hbad_q⟩
        let G_occ : Graph a := Graph.mk
          (fun b c => (ParentStep D.forest b c ∨ ParentStep D.forest c b) ∧ D.bags b v ∧ D.bags c v)
          (fun b c h => ⟨h.1.symm, h.2.2, h.2.1⟩)
          (fun b h => parentAdj_irrefl b h.1)
        change Within G_occ r i j at hwalk
        have walk_imp : ∀ {m : Nat} {b c : Fin a}, Within G_occ m b c → (Good b ↔ Good c) := by
          intro m
          induction m with
          | zero => intro b c h; cases h; exact Iff.rfl
          | succ m ih =>
            intro b c h
            rcases h with h | ⟨z, hz, hzc⟩
            · exact ih h
            · have hbz : Good b ↔ Good z :=
                ⟨step_good hz.1 hz.2.1 hz.2.2, step_good hz.1.symm hz.2.2 hz.2.1⟩
              exact hbz.trans (ih hzc)
        exact walk_imp hwalk
      have side (v : Fin n) (hv : D.bags k v) : gLo v ∨ (Good (home D v) ↔ Good k) :=
        Classical.or_iff_not_imp_left.mpr fun hnw =>
          stays_good hnw ((D.vertex_covered v).choose_spec) hv
      by_cases hk_good : Good k
      · exact Or.inl ⟨(side x hkx).imp_right (·.mpr hk_good),
                      (side y hky).imp_right (·.mpr hk_good)⟩
      · exact Or.inr ⟨(side x hkx).imp_right (fun h g => hk_good (h.mp g)),
                      (side y hky).imp_right (fun h g => hk_good (h.mp g))⟩ }

theorem aboveLoCut_wall_bound {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (base : Fin a) (lo : Nat) (dLo : Fin (t + 1)) :
    setCard (aboveLoCut D base lo dLo).wall ≤ t := by
  have hsub : Subset (aboveLoCut D base lo dLo).wall (trimBag D (rep D lo base) dLo) := by
    intro x ⟨hl, hr⟩
    rcases hl with hg | hgood
    · exact hg
    · rcases hr with hg | hngood
      · exact hg
      · exact False.elim (hngood hgood)
  exact Nat.le_trans (setCard_mono hsub) (trimBag_wall_bound D (rep D lo base) dLo)

/-- Bounded-band single-trimmed-gate cut for components not touching `pHi` (or when `pLo = pHi`);
    wall size `≤ t`. -/
noncomputable def onlyLoCut {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (base : Fin a) (lo hi : Nat) (dLo : Fin (t + 1)) : Cut G :=
  let pLo := rep D lo base
  let pHi := rep D hi base
  let gLo := trimBag D pLo dLo
  let P : Fin a → Prop := fun i => i = pLo ∨ i = pHi
  let T_int := avoidGraph D.forest P
  let Bad (q : Fin a) : Prop :=
    (pLo ≠ pHi ∧ ParentAdj D.forest q pHi) ∨
    (ParentAdj D.forest q pLo ∧ ∃ v, D.bags q v ∧ D.bags pLo v ∧ ¬ gLo v)
  let Good (i : Fin a) : Prop :=
    band D base lo hi i ∧ ¬ P i ∧ ¬ ∃ r q, Within T_int r i q ∧ Bad q
  { left := fun v => gLo v ∨ Good (home D v)
    right := fun v => gLo v ∨ ¬ Good (home D v)
    edge := by
      intro x y hxy
      obtain ⟨k, hkx, hky⟩ := D.edge_covered x y hxy
      have stays_good : ∀ {v : Fin n} {i j : Fin a},
          ¬ gLo v → D.bags i v → D.bags j v → (Good i ↔ Good j) := by
        intro v i j hnw hbi hbj
        obtain ⟨r, hwalk⟩ := D.occurrences_connected v i j hbi hbj
        have step_good : ∀ {b c : Fin a},
            ParentAdj D.forest b c → D.bags b v → D.bags c v → Good b → Good c := by
          intro b c hbc hbb hbc_v ⟨hband_b, hnp_b, hnobad_b⟩
          have hnp_c : ¬ P c := by
            rintro (rfl | rfl)
            · exact hnobad_b ⟨0, b, rfl, Or.inr ⟨hbc, v, hbb, hbc_v, hnw⟩⟩
            · by_cases heq : pLo = pHi
              · rw [← heq] at hbc hbc_v
                exact hnobad_b ⟨0, b, rfl, Or.inr ⟨hbc, v, hbb, hbc_v, hnw⟩⟩
              · exact hnobad_b ⟨0, b, rfl, Or.inl ⟨heq, hbc⟩⟩
          have hband_c : band D base lo hi c := by
            have h1 := (stable_avoid_rep D hi hbc (fun e => hnp_b (Or.inr e))
              (fun e => hnp_c (Or.inr e))).mp hband_b.1
            have h2 : rep D lo c ≠ rep D lo base := fun e =>
              hband_b.2 ((stable_avoid_rep D lo hbc (fun e' => hnp_b (Or.inl e'))
                (fun e' => hnp_c (Or.inl e'))).mpr e)
            exact ⟨h1, h2⟩
          refine ⟨hband_c, hnp_c, ?_⟩
          rintro ⟨r', q, hw_cq, hbad_q⟩
          have hadj_bc : T_int.adj b c := ⟨hbc, hnp_b, hnp_c⟩
          exact hnobad_b ⟨r' + 1, q, Or.inr ⟨c, hadj_bc, hw_cq⟩, hbad_q⟩
        let G_occ : Graph a := Graph.mk
          (fun b c => (ParentStep D.forest b c ∨ ParentStep D.forest c b) ∧ D.bags b v ∧ D.bags c v)
          (fun b c h => ⟨h.1.symm, h.2.2, h.2.1⟩)
          (fun b h => parentAdj_irrefl b h.1)
        change Within G_occ r i j at hwalk
        have walk_imp : ∀ {m : Nat} {b c : Fin a}, Within G_occ m b c → (Good b ↔ Good c) := by
          intro m
          induction m with
          | zero => intro b c h; cases h; exact Iff.rfl
          | succ m ih =>
            intro b c h
            rcases h with h | ⟨z, hz, hzc⟩
            · exact ih h
            · have hbz : Good b ↔ Good z :=
                ⟨step_good hz.1 hz.2.1 hz.2.2, step_good hz.1.symm hz.2.2 hz.2.1⟩
              exact hbz.trans (ih hzc)
        exact walk_imp hwalk
      have side (v : Fin n) (hv : D.bags k v) : gLo v ∨ (Good (home D v) ↔ Good k) :=
        Classical.or_iff_not_imp_left.mpr fun hnw =>
          stays_good hnw ((D.vertex_covered v).choose_spec) hv
      by_cases hk_good : Good k
      · exact Or.inl ⟨(side x hkx).imp_right (·.mpr hk_good),
                      (side y hky).imp_right (·.mpr hk_good)⟩
      · exact Or.inr ⟨(side x hkx).imp_right (fun h g => hk_good (h.mp g)),
                      (side y hky).imp_right (fun h g => hk_good (h.mp g))⟩ }

theorem onlyLoCut_wall_bound {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (base : Fin a) (lo hi : Nat) (dLo : Fin (t + 1)) :
    setCard (onlyLoCut D base lo hi dLo).wall ≤ t := by
  have hsub : Subset (onlyLoCut D base lo hi dLo).wall (trimBag D (rep D lo base) dLo) := by
    intro x ⟨hl, hr⟩
    rcases hl with hg | hgood
    · exact hg
    · rcases hr with hg | hngood
      · exact hg
      · exact False.elim (hngood hgood)
  exact Nat.le_trans (setCard_mono hsub) (trimBag_wall_bound D (rep D lo base) dLo)

/-- Bounded-band single-trimmed-gate cut for components (`pLo ≠ pHi`) not touching `pLo`;
    wall size `≤ t`. -/
noncomputable def onlyHiCut {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (base : Fin a) (lo hi : Nat) (dHi : Fin (t + 1)) : Cut G :=
  let pLo := rep D lo base
  let pHi := rep D hi base
  let gHi := trimBag D pHi dHi
  let P : Fin a → Prop := fun i => i = pLo ∨ i = pHi
  let T_int := avoidGraph D.forest P
  let Bad (q : Fin a) : Prop :=
    ParentAdj D.forest q pLo ∨
    (ParentAdj D.forest q pHi ∧ ∃ v, D.bags q v ∧ D.bags pHi v ∧ ¬ gHi v)
  let Good (i : Fin a) : Prop :=
    band D base lo hi i ∧ ¬ P i ∧ ¬ ∃ r q, Within T_int r i q ∧ Bad q
  { left := fun v => gHi v ∨ Good (home D v)
    right := fun v => gHi v ∨ ¬ Good (home D v)
    edge := by
      intro x y hxy
      obtain ⟨k, hkx, hky⟩ := D.edge_covered x y hxy
      have stays_good : ∀ {v : Fin n} {i j : Fin a},
          ¬ gHi v → D.bags i v → D.bags j v → (Good i ↔ Good j) := by
        intro v i j hnw hbi hbj
        obtain ⟨r, hwalk⟩ := D.occurrences_connected v i j hbi hbj
        have step_good : ∀ {b c : Fin a},
            ParentAdj D.forest b c → D.bags b v → D.bags c v → Good b → Good c := by
          intro b c hbc hbb hbc_v ⟨hband_b, hnp_b, hnobad_b⟩
          have hnp_c : ¬ P c := by
            rintro (rfl | rfl)
            · exact hnobad_b ⟨0, b, rfl, Or.inl hbc⟩
            · exact hnobad_b ⟨0, b, rfl, Or.inr ⟨hbc, v, hbb, hbc_v, hnw⟩⟩
          have hband_c : band D base lo hi c := by
            have h1 := (stable_avoid_rep D hi hbc (fun e => hnp_b (Or.inr e))
              (fun e => hnp_c (Or.inr e))).mp hband_b.1
            have h2 : rep D lo c ≠ rep D lo base := fun e =>
              hband_b.2 ((stable_avoid_rep D lo hbc (fun e' => hnp_b (Or.inl e'))
                (fun e' => hnp_c (Or.inl e'))).mpr e)
            exact ⟨h1, h2⟩
          refine ⟨hband_c, hnp_c, ?_⟩
          rintro ⟨r', q, hw_cq, hbad_q⟩
          have hadj_bc : T_int.adj b c := ⟨hbc, hnp_b, hnp_c⟩
          exact hnobad_b ⟨r' + 1, q, Or.inr ⟨c, hadj_bc, hw_cq⟩, hbad_q⟩
        let G_occ : Graph a := Graph.mk
          (fun b c => (ParentStep D.forest b c ∨ ParentStep D.forest c b) ∧ D.bags b v ∧ D.bags c v)
          (fun b c h => ⟨h.1.symm, h.2.2, h.2.1⟩)
          (fun b h => parentAdj_irrefl b h.1)
        change Within G_occ r i j at hwalk
        have walk_imp : ∀ {m : Nat} {b c : Fin a}, Within G_occ m b c → (Good b ↔ Good c) := by
          intro m
          induction m with
          | zero => intro b c h; cases h; exact Iff.rfl
          | succ m ih =>
            intro b c h
            rcases h with h | ⟨z, hz, hzc⟩
            · exact ih h
            · have hbz : Good b ↔ Good z :=
                ⟨step_good hz.1 hz.2.1 hz.2.2, step_good hz.1.symm hz.2.2 hz.2.1⟩
              exact hbz.trans (ih hzc)
        exact walk_imp hwalk
      have side (v : Fin n) (hv : D.bags k v) : gHi v ∨ (Good (home D v) ↔ Good k) :=
        Classical.or_iff_not_imp_left.mpr fun hnw =>
          stays_good hnw ((D.vertex_covered v).choose_spec) hv
      by_cases hk_good : Good k
      · exact Or.inl ⟨(side x hkx).imp_right (·.mpr hk_good),
                      (side y hky).imp_right (·.mpr hk_good)⟩
      · exact Or.inr ⟨(side x hkx).imp_right (fun h g => hk_good (h.mp g)),
                      (side y hky).imp_right (fun h g => hk_good (h.mp g))⟩ }

theorem onlyHiCut_wall_bound {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (base : Fin a) (lo hi : Nat) (dHi : Fin (t + 1)) :
    setCard (onlyHiCut D base lo hi dHi).wall ≤ t := by
  have hsub : Subset (onlyHiCut D base lo hi dHi).wall (trimBag D (rep D hi base) dHi) := by
    intro x ⟨hl, hr⟩
    rcases hl with hg | hgood
    · exact hg
    · rcases hr with hg | hngood
      · exact hg
      · exact False.elim (hngood hgood)
  exact Nat.le_trans (setCard_mono hsub) (trimBag_wall_bound D (rep D hi base) dHi)

/-- Parameter-free deterministic bridge cut for the unique tree-path interior component
    between `pLo` and `pHi` (`pLo ≠ pHi`); wall size `≤ 2t` with multiplicity `1`. -/
noncomputable def bridgeCut {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (base : Fin a) (lo hi : Nat) : Cut G :=
  let pLo := rep D lo base
  let pHi := rep D hi base
  let gLo := safeAdhesion D pLo (stepToward D pLo pHi)
  let gHi := safeAdhesion D pHi (stepToward D pHi pLo)
  let gWall : VertexSet n := fun v => gLo v ∨ gHi v
  let P : Fin a → Prop := fun i => i = pLo ∨ i = pHi
  let T_int := avoidGraph D.forest P
  let Bad (q : Fin a) : Prop :=
    (ParentAdj D.forest q pLo ∧ ∃ v, D.bags q v ∧ D.bags pLo v ∧ ¬ gLo v) ∨
    (ParentAdj D.forest q pHi ∧ ∃ v, D.bags q v ∧ D.bags pHi v ∧ ¬ gHi v)
  let Good (i : Fin a) : Prop :=
    band D base lo hi i ∧ ¬ P i ∧ ¬ ∃ r q, Within T_int r i q ∧ Bad q
  { left := fun v => gWall v ∨ Good (home D v)
    right := fun v => gWall v ∨ ¬ Good (home D v)
    edge := by
      intro x y hxy
      obtain ⟨k, hkx, hky⟩ := D.edge_covered x y hxy
      have stays_good : ∀ {v : Fin n} {i j : Fin a},
          ¬ gWall v → D.bags i v → D.bags j v → (Good i ↔ Good j) := by
        intro v i j hnw hbi hbj
        obtain ⟨r, hwalk⟩ := D.occurrences_connected v i j hbi hbj
        have step_good : ∀ {b c : Fin a},
            ParentAdj D.forest b c → D.bags b v → D.bags c v → Good b → Good c := by
          intro b c hbc hbb hbc_v ⟨hband_b, hnp_b, hnobad_b⟩
          have hnp_c : ¬ P c := by
            rintro (rfl | rfl)
            · exact hnobad_b ⟨0, b, rfl, Or.inl ⟨hbc, v, hbb, hbc_v, fun h => hnw (Or.inl h)⟩⟩
            · exact hnobad_b ⟨0, b, rfl, Or.inr ⟨hbc, v, hbb, hbc_v, fun h => hnw (Or.inr h)⟩⟩
          have hband_c : band D base lo hi c := by
            have h1 := (stable_avoid_rep D hi hbc (fun e => hnp_b (Or.inr e))
              (fun e => hnp_c (Or.inr e))).mp hband_b.1
            have h2 : rep D lo c ≠ rep D lo base := fun e =>
              hband_b.2 ((stable_avoid_rep D lo hbc (fun e' => hnp_b (Or.inl e'))
                (fun e' => hnp_c (Or.inl e'))).mpr e)
            exact ⟨h1, h2⟩
          refine ⟨hband_c, hnp_c, ?_⟩
          rintro ⟨r', q, hw_cq, hbad_q⟩
          have hadj_bc : T_int.adj b c := ⟨hbc, hnp_b, hnp_c⟩
          exact hnobad_b ⟨r' + 1, q, Or.inr ⟨c, hadj_bc, hw_cq⟩, hbad_q⟩
        let G_occ : Graph a := Graph.mk
          (fun b c => (ParentStep D.forest b c ∨ ParentStep D.forest c b) ∧ D.bags b v ∧ D.bags c v)
          (fun b c h => ⟨h.1.symm, h.2.2, h.2.1⟩)
          (fun b h => parentAdj_irrefl b h.1)
        change Within G_occ r i j at hwalk
        have walk_imp : ∀ {m : Nat} {b c : Fin a}, Within G_occ m b c → (Good b ↔ Good c) := by
          intro m
          induction m with
          | zero => intro b c h; cases h; exact Iff.rfl
          | succ m ih =>
            intro b c h
            rcases h with h | ⟨z, hz, hzc⟩
            · exact ih h
            · have hbz : Good b ↔ Good z :=
                ⟨step_good hz.1 hz.2.1 hz.2.2, step_good hz.1.symm hz.2.2 hz.2.1⟩
              exact hbz.trans (ih hzc)
        exact walk_imp hwalk
      have side (v : Fin n) (hv : D.bags k v) : gWall v ∨ (Good (home D v) ↔ Good k) :=
        Classical.or_iff_not_imp_left.mpr fun hnw =>
          stays_good hnw ((D.vertex_covered v).choose_spec) hv
      by_cases hk_good : Good k
      · exact Or.inl ⟨(side x hkx).imp_right (·.mpr hk_good),
                      (side y hky).imp_right (·.mpr hk_good)⟩
      · exact Or.inr ⟨(side x hkx).imp_right (fun h g => hk_good (h.mp g)),
                      (side y hky).imp_right (fun h g => hk_good (h.mp g))⟩ }

theorem bridgeCut_wall_bound {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (base : Fin a) (lo hi : Nat) :
    setCard (bridgeCut D base lo hi).wall ≤ 2 * t := by
  have hsub : ∀ x, (bridgeCut D base lo hi).wall x →
      safeAdhesion D (rep D lo base) (stepToward D (rep D lo base) (rep D hi base)) x ∨
      safeAdhesion D (rep D hi base) (stepToward D (rep D hi base) (rep D lo base)) x := by
    intro x ⟨hl, hr⟩
    rcases hl with hg | hgood
    · exact hg
    · rcases hr with hg | hngood
      · exact hg
      · exact False.elim (hngood hgood)
  have hcard := setCard_union_le hsub
  have b1 := safeAdhesion_wall_bound D (rep D lo base) (stepToward D (rep D lo base) (rep D hi base))
  have b2 := safeAdhesion_wall_bound D (rep D hi base) (stepToward D (rep D hi base) (rep D lo base))
  omega

end SafeAdhesionAndComponentCuts

section PathCutSpecAndLocator

/-- 3-tier cut descriptors stratified into wall caps `t`, `t + 1`, and `2 * t`. -/
inductive PathCutSpec (n t : Nat) where
  -- Tier `t` (single trimmed bag, wall size `≤ t`):
  | oneFullTrim (x : Fin n) (d : Fin (t + 1))
  | twoTopTrim (x y : Fin n) (d : Fin (t + 1))
  | twoLo0OnlyLo (x y : Fin n) (d : Fin (t + 1))
  | twoLo0OnlyHi (x y : Fin n) (d : Fin (t + 1))
  | twoLo1OnlyLo (x y : Fin n) (d : Fin (t + 1))
  | twoLo1OnlyHi (x y : Fin n) (d : Fin (t + 1))
  | threeOnlyLo (x y z : Fin n) (d : Fin (t + 1))
  | threeOnlyHi (x y z : Fin n) (d : Fin (t + 1))
  -- Tier `t + 1` (single full bag, wall size `≤ t + 1`; `lo = 0` `.bagLo` pruned via `.oneBag`):
  | oneBag (x : Fin n)
  | twoTopBagLo (x y : Fin n)
  | twoLo0BagHi (x y : Fin n)
  | twoLo1BagHi (x y : Fin n)
  | threeBagLo (x y z : Fin n)
  | threeBagHi (x y z : Fin n)
  -- Tier `2 * t` (parameter-free deterministic tree-path bridge, wall size `≤ 2 * t`):
  | twoLo0Bridge (x y : Fin n)
  | twoLo1Bridge (x y : Fin n)
  | threeBridge (x y z : Fin n)
  deriving DecidableEq

def PathCutSpec.verts {n t : Nat} : PathCutSpec n t → List (Fin n)
  | .oneFullTrim x _ => [x]
  | .twoTopTrim x y _ => [x, y]
  | .twoLo0OnlyLo x y _ => [x, y]
  | .twoLo0OnlyHi x y _ => [x, y]
  | .twoLo1OnlyLo x y _ => [x, y]
  | .twoLo1OnlyHi x y _ => [x, y]
  | .threeOnlyLo x y z _ => [x, y, z]
  | .threeOnlyHi x y z _ => [x, y, z]
  | .oneBag x => [x]
  | .twoTopBagLo x y => [x, y]
  | .twoLo0BagHi x y => [x, y]
  | .twoLo1BagHi x y => [x, y]
  | .threeBagLo x y z => [x, y, z]
  | .threeBagHi x y z => [x, y, z]
  | .twoLo0Bridge x y => [x, y]
  | .twoLo1Bridge x y => [x, y]
  | .threeBridge x y z => [x, y, z]

def PathCutSpec.Ordered {n t : Nat} : PathCutSpec n t → Prop
  | .oneFullTrim _ _ => True
  | .twoTopTrim x y _ => x.val < y.val
  | .twoLo0OnlyLo x y _ => x.val < y.val
  | .twoLo0OnlyHi x y _ => x.val < y.val
  | .twoLo1OnlyLo x y _ => x.val < y.val
  | .twoLo1OnlyHi x y _ => x.val < y.val
  | .threeOnlyLo x y z _ => x.val < y.val ∧ y.val < z.val
  | .threeOnlyHi x y z _ => x.val < y.val ∧ y.val < z.val
  | .oneBag _ => True
  | .twoTopBagLo x y => x.val < y.val
  | .twoLo0BagHi x y => x.val < y.val
  | .twoLo1BagHi x y => x.val < y.val
  | .threeBagLo x y z => x.val < y.val ∧ y.val < z.val
  | .threeBagHi x y z => x.val < y.val ∧ y.val < z.val
  | .twoLo0Bridge x y => x.val < y.val
  | .twoLo1Bridge x y => x.val < y.val
  | .threeBridge x y z => x.val < y.val ∧ y.val < z.val

noncomputable def evalPathCut {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) : PathCutSpec n t → Cut G
  | .oneFullTrim x d => aboveLoCut D (home D x) 0 d
  | .twoTopTrim x y d => aboveLoCut D (home D x) (join D (home D x) (home D y)) d
  | .twoLo0OnlyLo x y d => onlyLoCut D (home D x) 0 (join D (home D x) (home D y) - 1) d
  | .twoLo0OnlyHi x y d => onlyHiCut D (home D x) 0 (join D (home D x) (home D y) - 1) d
  | .twoLo1OnlyLo x y d => onlyLoCut D (home D y) 0 (join D (home D y) (home D x) - 1) d
  | .twoLo1OnlyHi x y d => onlyHiCut D (home D y) 0 (join D (home D y) (home D x) - 1) d
  | .threeOnlyLo x y z d =>
    let p := threeParams D x y z
    onlyLoCut D p.1 p.2.1 p.2.2 d
  | .threeOnlyHi x y z d =>
    let p := threeParams D x y z
    onlyHiCut D p.1 p.2.1 p.2.2 d
  | .oneBag x => singleBagCut D (home D x)
  | .twoTopBagLo x y => singleBagCut D (rep D (join D (home D x) (home D y)) (home D x))
  | .twoLo0BagHi x y => singleBagCut D (rep D (join D (home D x) (home D y) - 1) (home D x))
  | .twoLo1BagHi x y => singleBagCut D (rep D (join D (home D y) (home D x) - 1) (home D y))
  | .threeBagLo x y z =>
    let p := threeParams D x y z
    singleBagCut D (rep D p.2.1 p.1)
  | .threeBagHi x y z =>
    let p := threeParams D x y z
    singleBagCut D (rep D p.2.2 p.1)
  | .twoLo0Bridge x y => bridgeCut D (home D x) 0 (join D (home D x) (home D y) - 1)
  | .twoLo1Bridge x y => bridgeCut D (home D y) 0 (join D (home D y) (home D x) - 1)
  | .threeBridge x y z =>
    let p := threeParams D x y z
    bridgeCut D p.1 p.2.1 p.2.2

def specsTrim (t : Nat) {n : Nat} : Nat → List (Fin n) → List (PathCutSpec n t)
  | 1, [x] => (List.finRange (t + 1)).map (.oneFullTrim x)
  | 2, [x, y] =>
    (List.finRange (t + 1)).map (.twoTopTrim x y) ++
    (List.finRange (t + 1)).map (.twoLo0OnlyLo x y) ++
    (List.finRange (t + 1)).map (.twoLo0OnlyHi x y) ++
    (List.finRange (t + 1)).map (.twoLo1OnlyLo x y) ++
    (List.finRange (t + 1)).map (.twoLo1OnlyHi x y)
  | 3, [x, y, z] =>
    (List.finRange (t + 1)).map (.threeOnlyLo x y z) ++
    (List.finRange (t + 1)).map (.threeOnlyHi x y z)
  | _, _ => []

def specsBag (t : Nat) {n : Nat} : Nat → List (Fin n) → List (PathCutSpec n t)
  | 1, [x] => [.oneBag x]
  | 2, [x, y] => [.twoTopBagLo x y, .twoLo0BagHi x y, .twoLo1BagHi x y]
  | 3, [x, y, z] => [.threeBagLo x y z, .threeBagHi x y z]
  | _, _ => []

def specsBridge (t : Nat) {n : Nat} : Nat → List (Fin n) → List (PathCutSpec n t)
  | 2, [x, y] => [.twoLo0Bridge x y, .twoLo1Bridge x y]
  | 3, [x, y, z] => [.threeBridge x y z]
  | _, _ => []

def mTrimPath (t : Nat) : Nat → Nat
  | 1 => t + 1
  | 2 => 5 * (t + 1)
  | 3 => 2 * (t + 1)
  | _ => 0

def mBagPath : Nat → Nat
  | 1 => 1
  | 2 => 3
  | 3 => 2
  | _ => 0

def mBridgePath : Nat → Nat
  | 2 => 2
  | 3 => 1
  | _ => 0

theorem specsTrim_length_le {n : Nat} (t r : Nat) (xs : List (Fin n)) :
    (specsTrim t r xs).length ≤ mTrimPath t r := by
  match r, xs with
  | 1, [_] => simp [specsTrim, mTrimPath]
  | 2, [_, _] => simp [specsTrim, mTrimPath]; omega
  | 3, [_, _, _] => simp [specsTrim, mTrimPath]; omega
  | 1, [] | 1, _ :: _ :: _ => simp [specsTrim, mTrimPath]
  | 2, [] | 2, [_] | 2, _ :: _ :: _ :: _ => simp [specsTrim, mTrimPath]
  | 3, [] | 3, [_] | 3, [_, _] | 3, _ :: _ :: _ :: _ :: _ => simp [specsTrim, mTrimPath]
  | 0, _ | _ + 4, _ => simp [specsTrim, mTrimPath]

theorem specsBag_length_le {n : Nat} (t r : Nat) (xs : List (Fin n)) :
    (specsBag t r xs).length ≤ mBagPath r := by
  match r, xs with
  | 1, [_] | 2, [_, _] | 3, [_, _, _] => simp [specsBag, mBagPath]
  | 1, [] | 1, _ :: _ :: _ => simp [specsBag, mBagPath]
  | 2, [] | 2, [_] | 2, _ :: _ :: _ :: _ => simp [specsBag, mBagPath]
  | 3, [] | 3, [_] | 3, [_, _] | 3, _ :: _ :: _ :: _ :: _ => simp [specsBag, mBagPath]
  | 0, _ | _ + 4, _ => simp [specsBag, mBagPath]

theorem specsBridge_length_le {n : Nat} (t r : Nat) (xs : List (Fin n)) :
    (specsBridge t r xs).length ≤ mBridgePath r := by
  match r, xs with
  | 2, [_, _] | 3, [_, _, _] => simp [specsBridge, mBridgePath]
  | 2, [] | 2, [_] | 2, _ :: _ :: _ :: _ => simp [specsBridge, mBridgePath]
  | 3, [] | 3, [_] | 3, [_, _] | 3, _ :: _ :: _ :: _ :: _ => simp [specsBridge, mBridgePath]
  | 0, _ | 1, _ | _ + 4, _ => simp [specsBridge, mBridgePath]

theorem specsTrim_wall_bound {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (r : Nat) (xs : List (Fin n)) :
    ∀ sp ∈ specsTrim t r xs, setCard (evalPathCut D sp).wall ≤ t := by
  intro sp hsp
  match r, xs with
  | 1, [x] =>
    simp [specsTrim] at hsp
    obtain ⟨d, rfl⟩ := hsp
    exact aboveLoCut_wall_bound D _ _ d
  | 2, [x, y] =>
    simp only [specsTrim, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hsp
    rcases hsp with (((⟨d, rfl⟩ | ⟨d, rfl⟩) | ⟨d, rfl⟩) | ⟨d, rfl⟩) | ⟨d, rfl⟩
    · exact aboveLoCut_wall_bound D _ _ d
    · exact onlyLoCut_wall_bound D _ _ _ d
    · exact onlyHiCut_wall_bound D _ _ _ d
    · exact onlyLoCut_wall_bound D _ _ _ d
    · exact onlyHiCut_wall_bound D _ _ _ d
  | 3, [x, y, z] =>
    simp only [specsTrim, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hsp
    rcases hsp with ⟨d, rfl⟩ | ⟨d, rfl⟩
    · exact onlyLoCut_wall_bound D _ _ _ d
    · exact onlyHiCut_wall_bound D _ _ _ d
  | 1, [] | 1, _ :: _ :: _ | 2, [] | 2, [_] | 2, _ :: _ :: _ :: _
  | 3, [] | 3, [_] | 3, [_, _] | 3, _ :: _ :: _ :: _ :: _
  | 0, _ | _ + 4, _ => simp [specsTrim] at hsp

theorem specsBag_wall_bound {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (r : Nat) (xs : List (Fin n)) :
    ∀ sp ∈ specsBag t r xs, setCard (evalPathCut D sp).wall ≤ t + 1 := by
  intro sp hsp
  match r, xs with
  | 1, [x] =>
    simp [specsBag] at hsp; subst hsp; exact singleBagCut_wall_bound D _
  | 2, [x, y] =>
    simp [specsBag] at hsp
    rcases hsp with rfl | rfl | rfl <;> exact singleBagCut_wall_bound D _
  | 3, [x, y, z] =>
    simp [specsBag] at hsp
    rcases hsp with rfl | rfl <;> exact singleBagCut_wall_bound D _
  | 1, [] | 1, _ :: _ :: _ | 2, [] | 2, [_] | 2, _ :: _ :: _ :: _
  | 3, [] | 3, [_] | 3, [_, _] | 3, _ :: _ :: _ :: _ :: _
  | 0, _ | _ + 4, _ => simp [specsBag] at hsp

theorem specsBridge_wall_bound {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (r : Nat) (xs : List (Fin n)) :
    ∀ sp ∈ specsBridge t r xs, setCard (evalPathCut D sp).wall ≤ 2 * t := by
  intro sp hsp
  match r, xs with
  | 2, [x, y] =>
    simp [specsBridge] at hsp
    rcases hsp with rfl | rfl <;> exact bridgeCut_wall_bound D _ _ _
  | 3, [x, y, z] =>
    simp [specsBridge] at hsp; subst hsp; exact bridgeCut_wall_bound D _ _ _
  | 2, [] | 2, [_] | 2, _ :: _ :: _ :: _
  | 3, [] | 3, [_] | 3, [_, _] | 3, _ :: _ :: _ :: _ :: _
  | 0, _ | 1, _ | _ + 4, _ => simp [specsBridge] at hsp

private theorem choose_aboveLo {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G)
    (hne_bags : ∀ p q, ParentStep D.forest p q → D.bags p ≠ D.bags q)
    (ht : 1 ≤ t) {S : VertexSet n} {c : Fin n} (base : Fin a) (lo : Nat)
    (hband_c : band D base lo (top a) (home D c))
    (hband_S : ∀ x, S x → ¬ band D base lo (top a) (home D x))
    (hnot_lo : ¬ D.bags (rep D lo base) c) :
    ∃ dLo : Fin (t + 1),
      (aboveLoCut D base lo dLo).left c ∧
      Subset S (aboveLoCut D base lo dLo).right := by
  classical
  let pLo := rep D lo base
  let P : Fin a → Prop := fun i => i = pLo
  let T_int := avoidGraph D.forest P
  have hc_not_P : ¬ P (home D c) := by
    intro e
    change home D c = rep D lo base at e
    have hcov : D.bags (home D c) c := (D.vertex_covered c).choose_spec
    rw [e] at hcov
    exact hnot_lo hcov
  have h_choose : ∃ dLo : Fin (t + 1),
      ∀ r q, Within T_int r (home D c) q → ParentAdj D.forest q pLo →
        ∀ v, D.bags q v → D.bags pLo v → trimBag D pLo dLo v := by
    by_cases hex : ∃ r q, Within T_int r (home D c) q ∧ ParentAdj D.forest q pLo
    · obtain ⟨r₀, q₀, hw₀, ha₀⟩ := hex
      obtain ⟨dLo, hdLo⟩ := exists_trimBag_omitting D hne_bags ha₀ ht
      refine ⟨dLo, fun r q hw ha => ?_⟩
      have hq_eq : q = q₀ := unique_exit_neighbor (P := P) rfl hw hw₀ ha ha₀
      subst hq_eq; exact hdLo
    · exact ⟨⟨0, by omega⟩, fun r q hw ha => False.elim (hex ⟨r, q, hw, ha⟩)⟩
  obtain ⟨dLo, hdLo⟩ := h_choose
  refine ⟨dLo, ?_, ?_⟩
  · right
    refine ⟨hband_c.2, hc_not_P, ?_⟩
    rintro ⟨r, q, hw, ha, v, hqv, hpv, hng⟩
    exact hng (hdLo r q hw ha v hqv hpv)
  · intro x hx
    right
    intro hgood
    have htop : rep D (top a) (home D x) = rep D (top a) base :=
      (same D).mpr (bounded D (home D x) base)
    exact hband_S x hx ⟨htop, hgood.1⟩

private theorem choose_bounded_band {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G)
    (hne_bags : ∀ p q, ParentStep D.forest p q → D.bags p ≠ D.bags q)
    (ht : 1 ≤ t) {S : VertexSet n} {c : Fin n} (base : Fin a) (lo hi : Nat)
    (hband_c : band D base lo hi (home D c))
    (hband_S : ∀ x, S x → ¬ band D base lo hi (home D x))
    (hnot_lo : ¬ D.bags (rep D lo base) c)
    (hnot_hi : ¬ D.bags (rep D hi base) c) :
    (∃ dLo : Fin (t + 1),
      (onlyLoCut D base lo hi dLo).left c ∧ Subset S (onlyLoCut D base lo hi dLo).right) ∨
    (∃ dHi : Fin (t + 1),
      (onlyHiCut D base lo hi dHi).left c ∧ Subset S (onlyHiCut D base lo hi dHi).right) ∨
    ((bridgeCut D base lo hi).left c ∧ Subset S (bridgeCut D base lo hi).right) := by
  classical
  let pLo := rep D lo base
  let pHi := rep D hi base
  let P : Fin a → Prop := fun i => i = pLo ∨ i = pHi
  let T_int := avoidGraph D.forest P
  have hc_not_P : ¬ P (home D c) := by
    rintro (he | he)
    · change home D c = rep D lo base at he
      have hcov : D.bags (home D c) c := (D.vertex_covered c).choose_spec
      rw [he] at hcov; exact hnot_lo hcov
    · change home D c = rep D hi base at he
      have hcov : D.bags (home D c) c := (D.vertex_covered c).choose_spec
      rw [he] at hcov; exact hnot_hi hcov
  by_cases h_only_lo : pLo = pHi ∨ ¬ ∃ r q, Within T_int r (home D c) q ∧ ParentAdj D.forest q pHi
  · have h_choose : ∃ dLo : Fin (t + 1),
        ∀ r q, Within T_int r (home D c) q → ParentAdj D.forest q pLo →
          ∀ v, D.bags q v → D.bags pLo v → trimBag D pLo dLo v := by
      by_cases hex : ∃ r q, Within T_int r (home D c) q ∧ ParentAdj D.forest q pLo
      · obtain ⟨r₀, q₀, hw₀, ha₀⟩ := hex
        obtain ⟨dLo, hdLo⟩ := exists_trimBag_omitting D hne_bags ha₀ ht
        refine ⟨dLo, fun r q hw ha => ?_⟩
        have hq_eq : q = q₀ := unique_exit_neighbor (P := P) (Or.inl rfl) hw hw₀ ha ha₀
        subst hq_eq; exact hdLo
      · exact ⟨⟨0, by omega⟩, fun r q hw ha => False.elim (hex ⟨r, q, hw, ha⟩)⟩
    obtain ⟨dLo, hdLo⟩ := h_choose
    left
    refine ⟨dLo, ?_, ?_⟩
    · right
      refine ⟨hband_c, hc_not_P, ?_⟩
      rintro ⟨r, q, hw, (⟨hne, haHi⟩ | ⟨haLo, v, hqv, hpv, hng⟩)⟩
      · rcases h_only_lo with heq | hnoHi
        · exact hne heq
        · exact hnoHi ⟨r, q, hw, haHi⟩
      · exact hng (hdLo r q hw haLo v hqv hpv)
    · intro x hx; right; intro hgood; exact hband_S x hx hgood.1
  · have hp_ne : pLo ≠ pHi := fun e => h_only_lo (Or.inl e)
    have hex_hi : ∃ r q, Within T_int r (home D c) q ∧ ParentAdj D.forest q pHi :=
      Classical.byContradiction fun hno => h_only_lo (Or.inr hno)
    by_cases hex_lo : ∃ r q, Within T_int r (home D c) q ∧ ParentAdj D.forest q pLo
    · -- Both exits exist: deterministic `bridgeCut`!
      right; right
      obtain ⟨r₁, q₁, hw₁, ha₁⟩ := hex_lo
      obtain ⟨r₂, q₂, hw₂, ha₂⟩ := hex_hi
      have end_not_P : ∀ {m : Nat} {u w : Fin a}, ¬ P u → Within T_int m u w → ¬ P w := by
        intro m
        induction m with
        | zero => intro u w hu h; cases h; exact hu
        | succ m ih =>
          intro u w hu h
          rcases h with h | ⟨y, hy, hyw⟩
          · exact ih hu h
          · exact ih hy.2.2 hyw
      have hq₁_not_P : ¬ P q₁ := end_not_P hc_not_P hw₁
      have hq₂_not_P : ¬ P q₂ := end_not_P hc_not_P hw₂
      have hw_12 : Within T_int (r₁ + r₂) q₁ q₂ := within_join (within_reverse hw₁) hw₂
      have hw_21 : Within T_int (r₂ + r₁) q₂ q₁ := within_join (within_reverse hw₂) hw₁
      have hq₁_star : q₁ = stepToward D pLo pHi :=
        bridge_exit_eq_stepToward D hp_ne hw_12 ha₁ ha₂ (fun e => hq₂_not_P (Or.inl e))
      have hq₂_star : q₂ = stepToward D pHi pLo :=
        bridge_exit_eq_stepToward D hp_ne.symm
          (by
            have hcongr : avoidGraph D.forest (fun i => i = pHi ∨ i = pLo) = T_int := by
              dsimp [T_int, P, avoidGraph]
              congr 1; funext i; funext j; apply propext
              simp [or_comm]
            rw [hcongr]; exact hw_21)
          ha₂ ha₁ (fun e => hq₁_not_P (Or.inr e))
      have hne_bag_adj : ∀ {x y : Fin a}, ParentAdj D.forest x y → D.bags y ≠ D.bags x := by
        intro x y hxy
        rcases hxy with h1 | h2
        · exact fun e => hne_bags x y h1 e.symm
        · exact hne_bags y x h2
      refine ⟨?_, ?_⟩
      · right
        refine ⟨hband_c, hc_not_P, ?_⟩
        rintro ⟨r, q, hw, (⟨ha, v, hqv, hpv, hng⟩ | ⟨ha, v, hqv, hpv, hng⟩)⟩
        · have hq_eq : q = q₁ := unique_exit_neighbor (P := P) (Or.inl rfl) hw hw₁ ha ha₁
          subst hq_eq
          apply hng
          have hnb : D.bags pLo ≠ D.bags q := hne_bag_adj ha
          rw [hq₁_star] at ha hnb hqv
          dsimp [safeAdhesion]
          rw [if_pos ⟨ha, hnb, ht⟩]
          exact ⟨hpv, hqv⟩
        · have hq_eq : q = q₂ := unique_exit_neighbor (P := P) (Or.inr rfl) hw hw₂ ha ha₂
          subst hq_eq
          apply hng
          have hnb : D.bags pHi ≠ D.bags q := hne_bag_adj ha
          rw [hq₂_star] at ha hnb hqv
          dsimp [safeAdhesion]
          rw [if_pos ⟨ha, hnb, ht⟩]
          exact ⟨hpv, hqv⟩
      · intro x hx; right; intro hgood; exact hband_S x hx hgood.1
    · -- Only `pHi` exit exists: `onlyHiCut`!
      obtain ⟨r₀, q₀, hw₀, ha₀⟩ := hex_hi
      obtain ⟨dHi, hdHi⟩ := exists_trimBag_omitting D hne_bags ha₀ ht
      right; left
      refine ⟨dHi, ?_, ?_⟩
      · right
        refine ⟨hband_c, hc_not_P, ?_⟩
        rintro ⟨r, q, hw, (haLo | ⟨haHi, v, hqv, hpv, hng⟩)⟩
        · exact hex_lo ⟨r, q, hw, haLo⟩
        · have hq_eq : q = q₀ := unique_exit_neighbor (P := P) (Or.inr rfl) hw hw₀ haHi ha₀
          subst hq_eq
          exact hng (hdHi v hqv hpv)
      · intro x hx; right; intro hgood; exact hband_S x hx hgood.1

/-- Master 3-tier tree-path locator: separates `c` from any nonempty `S` using
    at most 3 unordered canonical anchors in `S`, stratified into wall caps
    `t` (`specsTrim`), `t + 1` (`specsBag`), and `2 * t` (`specsBridge`). -/
theorem locate_path_2t {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G)
    (hne_bags : ∀ p q, ParentStep D.forest p q → D.bags p ≠ D.bags q)
    (ht : 1 ≤ t) (S : VertexSet n) (c : Fin n) (hne : ∃ x, S x) :
    ∃ sp : PathCutSpec n t,
      sp.Ordered ∧
      sp.verts.length ∈ ([1, 2, 3] : List Nat) ∧
      (sp ∈ specsTrim t sp.verts.length sp.verts ∨
       sp ∈ specsBag t sp.verts.length sp.verts ∨
       sp ∈ specsBridge t sp.verts.length sp.verts) ∧
      (∀ v ∈ sp.verts, S v) ∧
      (evalPathCut D sp).left c ∧
      Subset S (evalPathCut D sp).right := by
  classical
  obtain ⟨spec, hord, hmem, hcase⟩ := locate_unordered_params D S c hne
  rcases hcase with ⟨u, rfl, hbag⟩ | ⟨base, lo, hi, hsp, hbc, hbs⟩
  · refine ⟨.oneBag u, trivial, by simp [PathCutSpec.verts],
            Or.inr (Or.inl (by simp [PathCutSpec.verts, specsBag])),
            hmem, hbag, fun _ _ => trivial⟩
  · cases spec with
    | oneBag _ => simp [specParams] at hsp
    | oneFull u =>
      simp only [specParams, Option.some.injEq, Prod.mk.injEq] at hsp
      obtain ⟨rfl, rfl, rfl⟩ := hsp
      have hu : S u := hmem u (by simp [AnchorSpec.verts])
      by_cases h_in_lo : D.bags (home D u) c
      · refine ⟨.oneBag u, trivial, by simp [PathCutSpec.verts],
                Or.inr (Or.inl (by simp [PathCutSpec.verts, specsBag])),
                by intro v hv; simp [PathCutSpec.verts] at hv; subst hv; exact hu,
                h_in_lo, fun _ _ => trivial⟩
      · obtain ⟨dLo, hl, hr⟩ := choose_aboveLo D hne_bags ht (home D u) 0 hbc hbs h_in_lo
        refine ⟨.oneFullTrim u dLo, trivial, by simp [PathCutSpec.verts],
                Or.inl (by simp [PathCutSpec.verts, specsTrim]),
                hmem, hl, hr⟩
    | twoTop x y =>
      simp only [specParams, Option.some.injEq, Prod.mk.injEq] at hsp
      obtain ⟨rfl, rfl, rfl⟩ := hsp
      change x.val < y.val at hord
      by_cases h_in_lo : D.bags (rep D (join D (home D x) (home D y)) (home D x)) c
      · refine ⟨.twoTopBagLo x y, hord, by simp [PathCutSpec.verts],
                Or.inr (Or.inl (by simp [PathCutSpec.verts, specsBag])),
                hmem, h_in_lo, fun _ _ => trivial⟩
      · obtain ⟨dLo, hl, hr⟩ := choose_aboveLo D hne_bags ht (home D x)
          (join D (home D x) (home D y)) hbc hbs h_in_lo
        refine ⟨.twoTopTrim x y dLo, hord, by simp [PathCutSpec.verts],
                Or.inl (by simp [PathCutSpec.verts, specsTrim]),
                hmem, hl, hr⟩
    | twoLo0 x y =>
      simp only [specParams, Option.some.injEq, Prod.mk.injEq] at hsp
      obtain ⟨rfl, rfl, rfl⟩ := hsp
      change x.val < y.val at hord
      have hx : S x := hmem x (by simp [AnchorSpec.verts])
      by_cases h_in_lo : D.bags (home D x) c
      · refine ⟨.oneBag x, trivial, by simp [PathCutSpec.verts],
                Or.inr (Or.inl (by simp [PathCutSpec.verts, specsBag])),
                by intro v hv; simp [PathCutSpec.verts] at hv; subst hv; exact hx,
                h_in_lo, fun _ _ => trivial⟩
      · by_cases h_in_hi : D.bags (rep D (join D (home D x) (home D y) - 1) (home D x)) c
        · refine ⟨.twoLo0BagHi x y, hord, by simp [PathCutSpec.verts],
                  Or.inr (Or.inl (by simp [PathCutSpec.verts, specsBag])),
                  hmem, h_in_hi, fun _ _ => trivial⟩
        · rcases choose_bounded_band D hne_bags ht (home D x) 0
            (join D (home D x) (home D y) - 1) hbc hbs h_in_lo h_in_hi with
            ⟨dLo, hl, hr⟩ | ⟨dHi, hl, hr⟩ | ⟨hl, hr⟩
          · refine ⟨.twoLo0OnlyLo x y dLo, hord, by simp [PathCutSpec.verts],
                    Or.inl (by simp [PathCutSpec.verts, specsTrim]), hmem, hl, hr⟩
          · refine ⟨.twoLo0OnlyHi x y dHi, hord, by simp [PathCutSpec.verts],
                    Or.inl (by simp [PathCutSpec.verts, specsTrim]), hmem, hl, hr⟩
          · refine ⟨.twoLo0Bridge x y, hord, by simp [PathCutSpec.verts],
                    Or.inr (Or.inr (by simp [PathCutSpec.verts, specsBridge])), hmem, hl, hr⟩
    | twoLo1 x y =>
      simp only [specParams, Option.some.injEq, Prod.mk.injEq] at hsp
      obtain ⟨rfl, rfl, rfl⟩ := hsp
      change x.val < y.val at hord
      have hy : S y := hmem y (by simp [AnchorSpec.verts])
      by_cases h_in_lo : D.bags (home D y) c
      · refine ⟨.oneBag y, trivial, by simp [PathCutSpec.verts],
                Or.inr (Or.inl (by simp [PathCutSpec.verts, specsBag])),
                by intro v hv; simp [PathCutSpec.verts] at hv; subst hv; exact hy,
                h_in_lo, fun _ _ => trivial⟩
      · by_cases h_in_hi : D.bags (rep D (join D (home D y) (home D x) - 1) (home D y)) c
        · refine ⟨.twoLo1BagHi x y, hord, by simp [PathCutSpec.verts],
                  Or.inr (Or.inl (by simp [PathCutSpec.verts, specsBag])),
                  hmem, h_in_hi, fun _ _ => trivial⟩
        · rcases choose_bounded_band D hne_bags ht (home D y) 0
            (join D (home D y) (home D x) - 1) hbc hbs h_in_lo h_in_hi with
            ⟨dLo, hl, hr⟩ | ⟨dHi, hl, hr⟩ | ⟨hl, hr⟩
          · refine ⟨.twoLo1OnlyLo x y dLo, hord, by simp [PathCutSpec.verts],
                    Or.inl (by simp [PathCutSpec.verts, specsTrim]), hmem, hl, hr⟩
          · refine ⟨.twoLo1OnlyHi x y dHi, hord, by simp [PathCutSpec.verts],
                    Or.inl (by simp [PathCutSpec.verts, specsTrim]), hmem, hl, hr⟩
          · refine ⟨.twoLo1Bridge x y, hord, by simp [PathCutSpec.verts],
                    Or.inr (Or.inr (by simp [PathCutSpec.verts, specsBridge])), hmem, hl, hr⟩
    | threeSym x y z =>
      simp only [specParams, Option.some.injEq] at hsp
      have hbase : (threeParams D x y z).1 = base := congrArg Prod.fst hsp
      have hlo : (threeParams D x y z).2.1 = lo := congrArg (fun p => p.2.1) hsp
      have hhi : (threeParams D x y z).2.2 = hi := congrArg (fun p => p.2.2) hsp
      subst hbase; subst hlo; subst hhi
      change x.val < y.val ∧ y.val < z.val at hord
      by_cases h_in_lo : D.bags (rep D (threeParams D x y z).2.1 (threeParams D x y z).1) c
      · refine ⟨.threeBagLo x y z, hord, by simp [PathCutSpec.verts],
                Or.inr (Or.inl (by simp [PathCutSpec.verts, specsBag])),
                hmem, h_in_lo, fun _ _ => trivial⟩
      · by_cases h_in_hi : D.bags (rep D (threeParams D x y z).2.2 (threeParams D x y z).1) c
        · refine ⟨.threeBagHi x y z, hord, by simp [PathCutSpec.verts],
                  Or.inr (Or.inl (by simp [PathCutSpec.verts, specsBag])),
                  hmem, h_in_hi, fun _ _ => trivial⟩
        · rcases choose_bounded_band D hne_bags ht (threeParams D x y z).1
            (threeParams D x y z).2.1 (threeParams D x y z).2.2 hbc hbs h_in_lo h_in_hi with
            ⟨dLo, hl, hr⟩ | ⟨dHi, hl, hr⟩ | ⟨hl, hr⟩
          · refine ⟨.threeOnlyLo x y z dLo, hord, by simp [PathCutSpec.verts],
                    Or.inl (by simp [PathCutSpec.verts, specsTrim]), hmem, hl, hr⟩
          · refine ⟨.threeOnlyHi x y z dHi, hord, by simp [PathCutSpec.verts],
                    Or.inl (by simp [PathCutSpec.verts, specsTrim]), hmem, hl, hr⟩
          · refine ⟨.threeBridge x y z, hord, by simp [PathCutSpec.verts],
                    Or.inr (Or.inr (by simp [PathCutSpec.verts, specsBridge])), hmem, hl, hr⟩

end PathCutSpecAndLocator
end Research.Compact.PathAdhesion
