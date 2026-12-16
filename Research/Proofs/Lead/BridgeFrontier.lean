import Research.Proofs.Lead.ProperPositiveLowerBound

namespace Research.Compact.BridgeFrontier
open Lead Nested UniqueHit Tree2t Forest1 PathAdhesion Improved8 LowerBound
  ExactVCDimAndSeparation Improved7 ProperNegativeLowerBound ProperPositiveLowerBound

/-!
# Sharp `k_pos ≥ t - 3` Positive-Witness Lower Bound & `2t - 6` Split-Budget Barrier
for Proper Graph-Ball Compression

This module eliminates the factor-of-2 apex doubling of `ProperPositiveLowerBound.lean`
(`posSpiderGraph`, treewidth `2d + 1`, `k_pos ≥ (t - 3) / 2`) by introducing the
**shortcut-guarded exact-sum apex-spider graph** `sharpPosSpiderGraph d L`:

- Apices: `Option (Fin d)` — only `d` ray apices `h_0, ..., h_{d-1}` plus `1` single global
  negative apex `apexW` (`d + 1` apices total).
- Every internal leg vertex `hLeg s j x` on the path from `spiderCenter s` to `h_j` carries a
  private hanging path `uLeg s j x` of length `2M + 1` directly to `apexW`.
  Deleting the `d + 1` apices leaves a forest, giving **`TreewidthAtMost (sharpPosSpiderGraph d L) (d + 2)`**!
- Because `dist(hLeg s j x, apexW) = 2M + 1`, stepping `x + 1` units from `spiderCenter s` along
  leg `k` caps `rad ≤ 2M` while gaining at most `+(x + 1)` slack on coordinate `k` and losing
  `-(x + 1)` on every other coordinate `j ≠ k` (`d - 1 ≥ 1` coordinates), preserving the
  exact-sum contradiction `∑_j q_j ≤ M` with zero apex doubling.

Main results:
1. **`proper_pos_points_sharp_linear_lower_bound`**:
   For every `t ≥ 4` and every auxiliary bit budget `b : Nat`, there exists a nonempty graph `G`
   with `TreewidthAtMost G t` admitting NO proper compression scheme with `kPos + 4 ≤ t`
   positive witnesses (forcing **`kPos ≥ t - 3`**), for any total point budget `k : Nat`.
2. **`proper_split_budget_two_t_lower_bound`**:
   On `disjUnion G_neg G_pos` (`TreewidthAtMost G t`), for every `t ≥ 4` and every `b : Nat`,
   every proper compression scheme `C` with `PosPointsAtMost C kPos` and `NegPointsAtMost C kNeg`
   satisfies simultaneously `t ≤ kNeg + 3`, `t ≤ kPos + 3`, and **`2 * t ≤ kPos + kNeg + 6`**
   (doubling the positive slope and pushing the split-budget lower bound from `3/2 * t` to `2t - 6`,
   nearly `2×` the VC-dimension `t + 1`).
3. **`proper_split_budget_beats_vcdim_from_8`**:
   For every `t ≥ 8` and every bit budget `b : Nat`, `t + 1 < kPos + kNeg`.
-/

/-! ## Section 1: List, Sum & Graph-Walk Helpers -/

section Helpers

private theorem nodup_map_injB {α β : Type} (f : α → β) (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: as, h => by
    obtain ⟨ha, htail⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_injB f hinj htail⟩
    intro hmem
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
    exact ha (hinj b a hfb ▸ hb)

private theorem nodup_append_disjointB {α : Type} {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hd : ∀ x, x ∈ l₁ → x ∈ l₂ → False) :
    (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => simpa using h₂
  | cons a xs ih =>
    obtain ⟨ha, hxs⟩ := List.nodup_cons.mp h₁
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih hxs (fun x hx => hd x (List.mem_cons_of_mem a hx))⟩
    intro hmem
    rcases List.mem_append.mp hmem with h | h
    · exact ha h
    · exact hd a List.mem_cons_self h

private theorem nodup_flatMap_disjB {α β : Type} {xs : List α} (f : α → List β)
    (hxs : xs.Nodup) (hf : ∀ x ∈ xs, (f x).Nodup)
    (hdisj : ∀ x ∈ xs, ∀ y ∈ xs, ∀ z, z ∈ f x → z ∈ f y → x = y) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    obtain ⟨ha, htail⟩ := List.nodup_cons.mp hxs
    rw [List.flatMap_cons]
    refine nodup_append_disjointB (hf a List.mem_cons_self)
      (ih htail (fun x hx => hf x (List.mem_cons_of_mem a hx))
        (fun x hx y hy z zx zy =>
          hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) z zx zy))
      ?_
    intro z hza hzrest
    obtain ⟨b, hb, hzb⟩ := List.mem_flatMap.mp hzrest
    have eq := hdisj a List.mem_cons_self b (List.mem_cons_of_mem a hb) z hza hzb
    exact ha (eq ▸ hb)

private theorem finRange_nodupB : ∀ m : Nat, (List.finRange m).Nodup
  | 0 => List.nodup_nil
  | m + 1 => by
    rw [List.finRange_succ, List.nodup_cons]
    exact ⟨by simp [Fin.succ_ne_zero],
           nodup_map_injB Fin.succ (fun _ _ e => Fin.succ_inj.mp e) (finRange_nodupB m)⟩

private theorem sum_map_constB {α : Type} (xs : List α) (f : α → Nat) (C : Nat)
    (hf : ∀ x ∈ xs, f x = C) : (xs.map f).sum = xs.length * C := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons,
               hf a List.mem_cons_self,
               ih (fun x hx => hf x (List.mem_cons_of_mem a hx))]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem pow_mono_baseB {a b : Nat} (hab : a ≤ b) :
    ∀ r : Nat, a ^ r ≤ b ^ r
  | 0 => Nat.le_refl 1
  | r + 1 => by
    simp only [Nat.pow_succ]
    exact Nat.mul_le_mul (pow_mono_baseB hab r) hab

private theorem pow_mono_expB {L : Nat} (hL : 1 ≤ L) {a b : Nat} (hab : a ≤ b) :
    L ^ a ≤ L ^ b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    rw [Nat.pow_succ]
    exact Nat.le_trans ih (Nat.le_mul_of_pos_right _ hL)

private def findIdxOfB {α : Type} [DecidableEq α] : List α → α → Nat
  | [], _ => 0
  | a :: as, x => if x = a then 0 else findIdxOfB as x + 1

private theorem findIdxOfB_lt {α : Type} [DecidableEq α] :
    ∀ {xs : List α} {x : α}, x ∈ xs → findIdxOfB xs x < xs.length
  | [], _, h => nomatch h
  | a :: as, x, h => by
    dsimp [findIdxOfB]
    by_cases hxa : x = a
    · simp [hxa]
    · rw [if_neg hxa]
      have htail : x ∈ as := (List.mem_cons.mp h).resolve_left hxa
      have ih := findIdxOfB_lt htail
      simp; omega

private theorem getElem_findIdxOfB {α : Type} [DecidableEq α] :
    ∀ {xs : List α} {x : α} (h : x ∈ xs),
      xs[findIdxOfB xs x]'(findIdxOfB_lt h) = x
  | [], _, h => nomatch h
  | a :: as, x, h => by
    by_cases hxa : x = a
    · subst hxa; simp [findIdxOfB]
    · have htail : x ∈ as := (List.mem_cons.mp h).resolve_left hxa
      have ih := getElem_findIdxOfB htail
      simp only [findIdxOfB, if_neg hxa, List.getElem_cons_succ]
      exact ih

private theorem findIdxOfB_getElem {α : Type} [DecidableEq α] :
    ∀ (xs : List α), xs.Nodup → ∀ (i : Nat) (hi : i < xs.length),
      findIdxOfB xs (xs[i]'hi) = i
  | [], _, _, hi => by simp at hi
  | a :: as, hnd, 0, _ => by simp [findIdxOfB]
  | a :: as, hnd, i + 1, hi => by
    obtain ⟨ha, htail⟩ := List.nodup_cons.mp hnd
    have hi' : i < as.length := by simp at hi; exact hi
    have hne : as[i]'hi' ≠ a := fun e => ha (e ▸ List.getElem_mem hi')
    simp only [List.getElem_cons_succ, findIdxOfB, if_neg hne]
    rw [findIdxOfB_getElem as htail i hi']

private theorem within_symmB {n : Nat} {G : Graph n} :
    ∀ {r : Nat} {u v : Fin n}, Within G r u v → Within G r v u
  | 0, _, _, rfl => rfl
  | r + 1, _, _, Or.inl h => Or.inl (within_symmB h)
  | r + 1, u, _, Or.inr ⟨x, hux, hxv⟩ => by
    have h1 := within_symmB hxv
    have h2 : Within G 1 x u := Or.inr ⟨u, G.symmetric u x hux, rfl⟩
    simpa [Nat.add_comm] using within_join h1 h2

private theorem within_stepB {n : Nat} {G : Graph n} {u v : Fin n} (h : G.adj u v) :
    Within G 1 u v :=
  Or.inr ⟨v, h, rfl⟩

private theorem phi_le_withinB {n : Nat} {G : Graph n} (f : Fin n → Nat)
    (hlip : ∀ u v, G.adj u v → f v ≤ f u + 1) :
    ∀ (d : Nat) (u v : Fin n), Within G d u v → f v ≤ f u + d
  | 0, _, _, rfl => by omega
  | d + 1, u, v, Or.inl h => by
    have := phi_le_withinB f hlip d u v h; omega
  | d + 1, u, v, Or.inr ⟨x, hux, hxv⟩ => by
    have h1 := hlip u x hux
    have h2 := phi_le_withinB f hlip d x v hxv
    omega

private theorem sum_map_leB {α : Type} (xs : List α) (f g : α → Nat)
    (hle : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    have ha := hle a List.mem_cons_self
    have has := ih (fun x hx => hle x (List.mem_cons_of_mem a hx))
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem sum_le_eq_imp_all_eqB {α : Type} (xs : List α) (f g : α → Nat)
    (hle : ∀ x ∈ xs, f x ≤ g x) (hsum : (xs.map f).sum = (xs.map g).sum) :
    ∀ x ∈ xs, f x = g x := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons a as ih =>
    have ha := hle a List.mem_cons_self
    have htail_le : ∀ x ∈ as, f x ≤ g x := fun x hx => hle x (List.mem_cons_of_mem a hx)
    have hsum_tail_le := sum_map_leB as f g htail_le
    simp only [List.map_cons, List.sum_cons] at hsum
    have ha_eq : f a = g a := by omega
    have htail_eq : (as.map f).sum = (as.map g).sum := by omega
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ha_eq
    · exact ih htail_le htail_eq x hmem

private theorem sum_swap_shiftB {α : Type} [DecidableEq α] :
    ∀ (xs : List α), xs.Nodup →
      ∀ (f : α → Nat) (k j₁ : α) (δ : Nat),
        k ∈ xs → j₁ ∈ xs → k ≠ j₁ → δ ≤ f j₁ →
        (xs.map (fun x => if x = k then f x + δ else if x = j₁ then f x - δ else f x)).sum =
          (xs.map f).sum := by
  intro xs hnd f k j₁ δ hk hj₁ hne hδ
  have aux : ∀ (ys : List α), ys.Nodup →
      (ys.map (fun x => if x = k then f x + δ else if x = j₁ then f x - δ else f x)).sum +
        (if j₁ ∈ ys then δ else 0) =
      (ys.map f).sum + (if k ∈ ys then δ else 0) := by
    intro ys hynd
    induction ys with
    | nil => simp
    | cons a rest ih =>
      obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hynd
      have hih := ih hrest
      simp only [List.map_cons, List.sum_cons, List.mem_cons]
      by_cases hak : a = k
      · subst hak
        have haj : a ≠ j₁ := hne
        have hnotk : a ∉ rest := ha
        rw [if_pos rfl]
        by_cases hjr : j₁ ∈ rest
        · rw [if_pos hjr, if_neg hnotk] at hih
          rw [if_pos (Or.inr hjr), if_pos (Or.inl rfl)]
          omega
        · rw [if_neg hjr, if_neg hnotk] at hih
          rw [if_neg (by rintro (h | h); exact haj h.symm; exact hjr h), if_pos (Or.inl rfl)]
          omega
      · rw [if_neg hak]
        by_cases haj : a = j₁
        · subst haj
          have hnotj : a ∉ rest := ha
          rw [if_pos rfl]
          by_cases hkr : k ∈ rest
          · rw [if_neg hnotj, if_pos hkr] at hih
            rw [if_pos (Or.inl rfl), if_pos (Or.inr hkr)]
            omega
          · rw [if_neg hnotj, if_neg hkr] at hih
            rw [if_pos (Or.inl rfl), if_neg (by rintro (rfl | h); exact hak rfl; exact hkr h)]
            omega
        · rw [if_neg haj]
          by_cases hjr : j₁ ∈ rest <;> by_cases hkr : k ∈ rest
          · rw [if_pos hjr, if_pos hkr] at hih
            rw [if_pos (Or.inr hjr), if_pos (Or.inr hkr)]; omega
          · rw [if_pos hjr, if_neg hkr] at hih
            rw [if_pos (Or.inr hjr),
                if_neg (by rintro (rfl | h); exact hak rfl; exact hkr h)]; omega
          · rw [if_neg hjr, if_pos hkr] at hih
            rw [if_neg (by rintro (rfl | h); exact haj rfl; exact hjr h),
                if_pos (Or.inr hkr)]; omega
          · rw [if_neg hjr, if_neg hkr] at hih
            rw [if_neg (by rintro (rfl | h); exact haj rfl; exact hjr h),
                if_neg (by rintro (rfl | h); exact hak rfl; exact hkr h)]; omega
  have h := aux xs hnd
  rw [if_pos hj₁, if_pos hk] at h
  omega

end Helpers

/-! ## Section 2: Shortcut-Guarded Exact-Sum Apex-Spider Graph (`tw ≤ d + 2`) -/

section SharpPosSpider

/-- Leg length `2 * (d * L) - spR s j` from `spiderCenter s` to apex `h_j`. -/
def sharpLegLen {d L : Nat} (hL : 1 ≤ L) (s : Fin (spCount d L)) (j : Fin d) : Nat :=
  2 * (d * L) - spR hL s j

theorem sharpLegLen_bounds {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (s : Fin (spCount d L)) (j : Fin d) :
    d * L + 1 ≤ sharpLegLen hL s j ∧ sharpLegLen hL s j ≤ 2 * (d * L) - 1 := by
  have hr := spR_bounds hd hL s j
  dsimp [sharpLegLen]
  omega

/-- Non-apex vertices of `sharpPosSpiderGraph d L` (inducing a forest after deleting the
    `d + 1` apices `{apexW} ∪ {h_0, ..., h_{d-1}}`). -/
inductive SharpTreeVert (d L : Nat) where
  | rootAnchor
  | hwLeg (j : Fin d) (x : Fin (d * L))
  | hRay (j : Fin d) (x : Fin (d * L))
  | spiderCenter (s : Fin (spCount d L))
  | wLeg (s : Fin (spCount d L)) (y : Fin (2 * (d * L)))
  | hLeg (s : Fin (spCount d L)) (j : Fin d) (x : Fin (2 * (d * L)))
  | uLeg (s : Fin (spCount d L)) (j : Fin d) (x : Fin (2 * (d * L))) (y : Fin (2 * (d * L)))
  deriving DecidableEq

/-- Full vertex type: `d + 1` apices (`Option (Fin d)`, where `none` is `apexW` and `some j` is `h_j`)
    plus `SharpTreeVert d L`. -/
abbrev SharpVert (d L : Nat) := Sum (Option (Fin d)) (SharpTreeVert d L)

def sharpParent {d L : Nat} (hL : 1 ≤ L) : SharpTreeVert d L → Option (SharpTreeVert d L)
  | .rootAnchor => none
  | .hwLeg j x =>
    if _ : x.val = 0 then none
    else some (.hwLeg j ⟨x.val - 1, by omega⟩)
  | .hRay j x =>
    if _ : x.val = 0 then none
    else some (.hRay j ⟨x.val - 1, by omega⟩)
  | .spiderCenter _ => none
  | .wLeg s y =>
    if _ : y.val = 0 then some (.spiderCenter s)
    else some (.wLeg s ⟨y.val - 1, by omega⟩)
  | .hLeg s j x =>
    if _ : x.val < sharpLegLen hL s j - 1 then
      if _ : x.val = 0 then some (.spiderCenter s)
      else some (.hLeg s j ⟨x.val - 1, by omega⟩)
    else none
  | .uLeg s j x y =>
    if _ : x.val < sharpLegLen hL s j - 1 then
      if _ : y.val = 0 then some (.hLeg s j x)
      else some (.uLeg s j x ⟨y.val - 1, by omega⟩)
    else none

def sharpApexTouch {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L) :
    Option (Fin d) → SharpTreeVert d L → Prop
  | none, tv =>
    have hM : 2 ≤ d * L := by have := Nat.mul_le_mul hd hL; omega
    (∃ j : Fin d, tv = .hwLeg j ⟨0, by omega⟩) ∨
    (∃ s : Fin (spCount d L), tv = .wLeg s ⟨2 * (d * L) - 1, by omega⟩) ∨
    (∃ (s : Fin (spCount d L)) (j : Fin d) (x : Fin (2 * (d * L))),
      x.val < sharpLegLen hL s j - 1 ∧ tv = .uLeg s j x ⟨2 * (d * L) - 1, by omega⟩)
  | some j, tv =>
    have hM : 2 ≤ d * L := by have := Nat.mul_le_mul hd hL; omega
    tv = .hwLeg j ⟨d * L - 1, by omega⟩ ∨
    tv = .hRay j ⟨0, by omega⟩ ∨
    ∃ s : Fin (spCount d L),
      have hleg := sharpLegLen_bounds hd hL s j
      tv = .hLeg s j ⟨sharpLegLen hL s j - 2, by omega⟩

def sharpDepth {d L : Nat} (hL : 1 ≤ L) : SharpTreeVert d L → Nat
  | .rootAnchor => 0
  | .hwLeg _ x => 1 + x.val
  | .hRay _ x => 1 + x.val
  | .spiderCenter _ => 1
  | .wLeg _ y => 2 + y.val
  | .hLeg s j x =>
    if x.val < sharpLegLen hL s j - 1 then 2 + x.val else 1
  | .uLeg s j x y =>
    if x.val < sharpLegLen hL s j - 1 then 3 + x.val + y.val else 1

theorem sharpDepth_sharpParent {d L : Nat} (hL : 1 ≤ L) {tv p : SharpTreeVert d L}
    (hp : sharpParent hL tv = some p) : sharpDepth hL tv = sharpDepth hL p + 1 := by
  cases tv with
  | rootAnchor => cases hp
  | hwLeg j x =>
    dsimp [sharpParent] at hp
    split at hp
    · cases hp
    · injection hp with e; subst e; dsimp [sharpDepth]; omega
  | hRay j x =>
    dsimp [sharpParent] at hp
    split at hp
    · cases hp
    · injection hp with e; subst e; dsimp [sharpDepth]; omega
  | spiderCenter _ => cases hp
  | wLeg s y =>
    dsimp [sharpParent] at hp
    split at hp
    · injection hp with e; subst e; dsimp [sharpDepth]; omega
    · injection hp with e; subst e; dsimp [sharpDepth]; omega
  | hLeg s j x =>
    dsimp [sharpParent] at hp
    split at hp
    · next hact =>
      split at hp
      · injection hp with e; subst e; dsimp [sharpDepth]; rw [if_pos hact]; omega
      · injection hp with e; subst e
        have hprev : x.val - 1 < sharpLegLen hL s j - 1 := by omega
        dsimp [sharpDepth]; rw [if_pos hact, if_pos hprev]; omega
    · cases hp
  | uLeg s j x y =>
    dsimp [sharpParent] at hp
    split at hp
    · next hact =>
      split at hp
      · injection hp with e; subst e
        dsimp [sharpDepth]; rw [if_pos hact, if_pos hact]; omega
      · injection hp with e; subst e
        dsimp [sharpDepth]; rw [if_pos hact, if_pos hact]; omega
    · cases hp

theorem sharpDepth_one_of_ne_root {d L : Nat} (hL : 1 ≤ L) {tv : SharpTreeVert d L}
    (hne : tv ≠ .rootAnchor) (hnone : sharpParent hL tv = none) : sharpDepth hL tv = 1 := by
  cases tv with
  | rootAnchor => exact False.elim (hne rfl)
  | hwLeg _ x =>
    dsimp [sharpParent] at hnone
    split at hnone
    · next hx0 => dsimp [sharpDepth]; omega
    · cases hnone
  | hRay _ x =>
    dsimp [sharpParent] at hnone
    split at hnone
    · next hx0 => dsimp [sharpDepth]; omega
    · cases hnone
  | spiderCenter _ => rfl
  | wLeg _ _ => dsimp [sharpParent] at hnone; split at hnone <;> cases hnone
  | hLeg s j x =>
    dsimp [sharpParent] at hnone
    split at hnone
    · split at hnone <;> cases hnone
    · next hnact => dsimp [sharpDepth]; rw [if_neg hnact]
  | uLeg s j x y =>
    dsimp [sharpParent] at hnone
    split at hnone
    · split at hnone <;> cases hnone
    · next hnact => dsimp [sharpDepth]; rw [if_neg hnact]

def allSharpTreeVerts (d L : Nat) : List (SharpTreeVert d L) :=
  [.rootAnchor] ++
  ((List.finRange d).flatMap fun j =>
    (List.finRange (d * L)).map (SharpTreeVert.hwLeg j)) ++
  ((List.finRange d).flatMap fun j =>
    (List.finRange (d * L)).map (SharpTreeVert.hRay j)) ++
  ((List.finRange (spCount d L)).map SharpTreeVert.spiderCenter) ++
  ((List.finRange (spCount d L)).flatMap fun s =>
    (List.finRange (2 * (d * L))).map (SharpTreeVert.wLeg s)) ++
  ((List.finRange (spCount d L)).flatMap fun s =>
    (List.finRange d).flatMap fun j =>
      (List.finRange (2 * (d * L))).map (SharpTreeVert.hLeg s j)) ++
  ((List.finRange (spCount d L)).flatMap fun s =>
    (List.finRange d).flatMap fun j =>
      (List.finRange (2 * (d * L))).flatMap fun x =>
        (List.finRange (2 * (d * L))).map (SharpTreeVert.uLeg s j x))

theorem mem_allSharpTreeVerts {d L : Nat} (tv : SharpTreeVert d L) :
    tv ∈ allSharpTreeVerts d L := by
  unfold allSharpTreeVerts
  cases tv with
  | rootAnchor => simp
  | hwLeg j x =>
    simp only [List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
      ⟨j, List.mem_finRange j, x, List.mem_finRange x, rfl⟩)))))
  | hRay j x =>
    simp only [List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
      ⟨j, List.mem_finRange j, x, List.mem_finRange x, rfl⟩))))
  | spiderCenter s =>
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨s, List.mem_finRange s, rfl⟩)))
  | wLeg s y =>
    simp only [List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inl (Or.inl (Or.inr ⟨s, List.mem_finRange s, y, List.mem_finRange y, rfl⟩))
  | hLeg s j x =>
    simp only [List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inl (Or.inr ⟨s, List.mem_finRange s, j, List.mem_finRange j, x, List.mem_finRange x, rfl⟩)
  | uLeg s j x y =>
    simp only [List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inr ⟨s, List.mem_finRange s, j, List.mem_finRange j, x, List.mem_finRange x,
      y, List.mem_finRange y, rfl⟩

theorem allSharpTreeVerts_nodup (d L : Nat) : (allSharpTreeVerts d L).Nodup := by
  unfold allSharpTreeVerts
  have nd0 : ([SharpTreeVert.rootAnchor (d := d) (L := L)]).Nodup := by simp
  have nd1 : ((List.finRange d).flatMap fun j =>
      (List.finRange (d * L)).map (SharpTreeVert.hwLeg j)).Nodup := by
    apply nodup_flatMap_disjB _ (finRange_nodupB _)
    · intro j _; exact nodup_map_injB _ (fun _ _ e => by injection e) (finRange_nodupB _)
    · intro j₁ _ j₂ _ z h1 h2
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
      obtain ⟨_, _, e⟩ := List.mem_map.mp h2
      injection e with hj _; exact hj.symm
  have nd2 : ((List.finRange d).flatMap fun j =>
      (List.finRange (d * L)).map (SharpTreeVert.hRay (L := L) j)).Nodup := by
    apply nodup_flatMap_disjB _ (finRange_nodupB _)
    · intro j _; exact nodup_map_injB _ (fun _ _ e => by injection e) (finRange_nodupB _)
    · intro j₁ _ j₂ _ z h1 h2
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
      obtain ⟨_, _, e⟩ := List.mem_map.mp h2
      injection e with hj _; exact hj.symm
  have nd3 : ((List.finRange (spCount d L)).map (SharpTreeVert.spiderCenter (d := d) (L := L))).Nodup :=
    nodup_map_injB _ (fun _ _ e => by injection e) (finRange_nodupB _)
  have nd4 : ((List.finRange (spCount d L)).flatMap fun s =>
      (List.finRange (2 * (d * L))).map (SharpTreeVert.wLeg s)).Nodup := by
    apply nodup_flatMap_disjB _ (finRange_nodupB _)
    · intro s _; exact nodup_map_injB _ (fun _ _ e => by injection e) (finRange_nodupB _)
    · intro s₁ _ s₂ _ z h1 h2
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
      obtain ⟨_, _, e⟩ := List.mem_map.mp h2
      injection e with hs _; exact hs.symm
  have nd5 : ((List.finRange (spCount d L)).flatMap fun s =>
      (List.finRange d).flatMap fun j =>
        (List.finRange (2 * (d * L))).map (SharpTreeVert.hLeg s j)).Nodup := by
    apply nodup_flatMap_disjB _ (finRange_nodupB _)
    · intro s _
      apply nodup_flatMap_disjB _ (finRange_nodupB _)
      · intro j _; exact nodup_map_injB _ (fun _ _ e => by injection e) (finRange_nodupB _)
      · intro j₁ _ j₂ _ z h1 h2
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
        obtain ⟨_, _, e⟩ := List.mem_map.mp h2
        injection e with _ hj _; exact hj.symm
    · intro s₁ _ s₂ _ z h1 h2
      obtain ⟨_, _, hm1⟩ := List.mem_flatMap.mp h1
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm1
      obtain ⟨_, _, hm2⟩ := List.mem_flatMap.mp h2
      obtain ⟨_, _, e⟩ := List.mem_map.mp hm2
      injection e with hs _ _; exact hs.symm
  have nd6 : ((List.finRange (spCount d L)).flatMap fun s =>
      (List.finRange d).flatMap fun j =>
        (List.finRange (2 * (d * L))).flatMap fun x =>
          (List.finRange (2 * (d * L))).map (SharpTreeVert.uLeg s j x)).Nodup := by
    apply nodup_flatMap_disjB _ (finRange_nodupB _)
    · intro s _
      apply nodup_flatMap_disjB _ (finRange_nodupB _)
      · intro j _
        apply nodup_flatMap_disjB _ (finRange_nodupB _)
        · intro x _; exact nodup_map_injB _ (fun _ _ e => by injection e) (finRange_nodupB _)
        · intro x₁ _ x₂ _ z h1 h2
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
          obtain ⟨_, _, e⟩ := List.mem_map.mp h2
          injection e with _ _ hx _; exact hx.symm
      · intro j₁ _ j₂ _ z h1 h2
        obtain ⟨_, _, hm1⟩ := List.mem_flatMap.mp h1
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm1
        obtain ⟨_, _, hm2⟩ := List.mem_flatMap.mp h2
        obtain ⟨_, _, e⟩ := List.mem_map.mp hm2
        injection e with _ hj _ _; exact hj.symm
    · intro s₁ _ s₂ _ z h1 h2
      obtain ⟨_, _, hm1⟩ := List.mem_flatMap.mp h1
      obtain ⟨_, _, hm1'⟩ := List.mem_flatMap.mp hm1
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm1'
      obtain ⟨_, _, hm2⟩ := List.mem_flatMap.mp h2
      obtain ⟨_, _, hm2'⟩ := List.mem_flatMap.mp hm2
      obtain ⟨_, _, e⟩ := List.mem_map.mp hm2'
      injection e with hs _ _ _; exact hs.symm
  -- Classify each list by constructor tag for clean disjointness
  let tag : SharpTreeVert d L → Nat
    | .rootAnchor => 0
    | .hwLeg _ _ => 1
    | .hRay _ _ => 2
    | .spiderCenter _ => 3
    | .wLeg _ _ => 4
    | .hLeg _ _ _ => 5
    | .uLeg _ _ _ _ => 6
  have ht0 : ∀ z ∈ ([SharpTreeVert.rootAnchor (d := d) (L := L)]), tag z = 0 := by
    intro z hz; rw [List.mem_singleton] at hz; subst hz; rfl
  have ht1 : ∀ z ∈ ((List.finRange d).flatMap fun j =>
      (List.finRange (d * L)).map (SharpTreeVert.hwLeg j)), tag z = 1 := by
    intro z hz
    obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp hz
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm; rfl
  have ht2 : ∀ z ∈ ((List.finRange d).flatMap fun j =>
      (List.finRange (d * L)).map (SharpTreeVert.hRay (L := L) j)), tag z = 2 := by
    intro z hz
    obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp hz
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm; rfl
  have ht3 : ∀ z ∈ ((List.finRange (spCount d L)).map (SharpTreeVert.spiderCenter (d := d) (L := L))),
      tag z = 3 := by
    intro z hz; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz; rfl
  have ht4 : ∀ z ∈ ((List.finRange (spCount d L)).flatMap fun s =>
      (List.finRange (2 * (d * L))).map (SharpTreeVert.wLeg s)), tag z = 4 := by
    intro z hz
    obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp hz
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm; rfl
  have ht5 : ∀ z ∈ ((List.finRange (spCount d L)).flatMap fun s =>
      (List.finRange d).flatMap fun j =>
        (List.finRange (2 * (d * L))).map (SharpTreeVert.hLeg s j)), tag z = 5 := by
    intro z hz
    obtain ⟨_, _, hm1⟩ := List.mem_flatMap.mp hz
    obtain ⟨_, _, hm2⟩ := List.mem_flatMap.mp hm1
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm2; rfl
  have ht6 : ∀ z ∈ ((List.finRange (spCount d L)).flatMap fun s =>
      (List.finRange d).flatMap fun j =>
        (List.finRange (2 * (d * L))).flatMap fun x =>
          (List.finRange (2 * (d * L))).map (SharpTreeVert.uLeg s j x)), tag z = 6 := by
    intro z hz
    obtain ⟨_, _, hm1⟩ := List.mem_flatMap.mp hz
    obtain ⟨_, _, hm2⟩ := List.mem_flatMap.mp hm1
    obtain ⟨_, _, hm3⟩ := List.mem_flatMap.mp hm2
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm3; rfl
  refine nodup_append_disjointB (nodup_append_disjointB (nodup_append_disjointB
    (nodup_append_disjointB (nodup_append_disjointB (nodup_append_disjointB
      nd0 nd1 ?_) nd2 ?_) nd3 ?_) nd4 ?_) nd5 ?_) nd6 ?_
  · intro z h0 h1; have := ht0 z h0; have := ht1 z h1; omega
  · intro z h01 h2
    have h2' := ht2 z h2
    rcases List.mem_append.mp h01 with h0 | h1
    · have := ht0 z h0; omega
    · have := ht1 z h1; omega
  · intro z h012 h3
    have h3' := ht3 z h3
    rcases List.mem_append.mp h012 with h01 | h2
    · rcases List.mem_append.mp h01 with h0 | h1
      · have := ht0 z h0; omega
      · have := ht1 z h1; omega
    · have := ht2 z h2; omega
  · intro z h0123 h4
    have h4' := ht4 z h4
    rcases List.mem_append.mp h0123 with h012 | h3
    · rcases List.mem_append.mp h012 with h01 | h2
      · rcases List.mem_append.mp h01 with h0 | h1
        · have := ht0 z h0; omega
        · have := ht1 z h1; omega
      · have := ht2 z h2; omega
    · have := ht3 z h3; omega
  · intro z h01234 h5
    have h5' := ht5 z h5
    rcases List.mem_append.mp h01234 with h0123 | h4
    · rcases List.mem_append.mp h0123 with h012 | h3
      · rcases List.mem_append.mp h012 with h01 | h2
        · rcases List.mem_append.mp h01 with h0 | h1
          · have := ht0 z h0; omega
          · have := ht1 z h1; omega
        · have := ht2 z h2; omega
      · have := ht3 z h3; omega
    · have := ht4 z h4; omega
  · intro z h012345 h6
    have h6' := ht6 z h6
    rcases List.mem_append.mp h012345 with h01234 | h5
    · rcases List.mem_append.mp h01234 with h0123 | h4
      · rcases List.mem_append.mp h0123 with h012 | h3
        · rcases List.mem_append.mp h012 with h01 | h2
          · rcases List.mem_append.mp h01 with h0 | h1
            · have := ht0 z h0; omega
            · have := ht1 z h1; omega
          · have := ht2 z h2; omega
        · have := ht3 z h3; omega
      · have := ht4 z h4; omega
    · have := ht5 z h5; omega

def allSharpVerts (d L : Nat) : List (SharpVert d L) :=
  [.inl none] ++
  ((List.finRange d).map fun j => Sum.inl (some j)) ++
  ((allSharpTreeVerts d L).map Sum.inr)

theorem mem_allSharpVerts {d L : Nat} (v : SharpVert d L) : v ∈ allSharpVerts d L := by
  unfold allSharpVerts
  cases v with
  | inl ax =>
    cases ax with
    | none => simp
    | some j =>
      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
        (List.mem_map_of_mem (List.mem_finRange j)))))
  | inr tv =>
    exact List.mem_append.mpr (Or.inr (List.mem_map_of_mem (mem_allSharpTreeVerts tv)))

theorem allSharpVerts_nodup (d L : Nat) : (allSharpVerts d L).Nodup := by
  unfold allSharpVerts
  have nd0 : ([Sum.inl (none : Option (Fin d))] : List (SharpVert d L)).Nodup := by simp
  have nd1 : ((List.finRange d).map (fun j => (Sum.inl (some j) : SharpVert d L))).Nodup :=
    nodup_map_injB _ (fun _ _ e => by injection e with e'; injection e') (finRange_nodupB d)
  have nd2 : ((allSharpTreeVerts d L).map (Sum.inr : SharpTreeVert d L → SharpVert d L)).Nodup :=
    nodup_map_injB _ (fun _ _ e => by injection e) (allSharpTreeVerts_nodup d L)
  refine nodup_append_disjointB (nodup_append_disjointB nd0 nd1 ?_) nd2 ?_
  · intro z h0 h1
    rw [List.mem_singleton] at h0; subst h0
    obtain ⟨_, _, e⟩ := List.mem_map.mp h1; cases e
  · intro z h01 h2
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2
    rcases List.mem_append.mp h01 with h0 | h1
    · rw [List.mem_singleton] at h0; cases h0
    · obtain ⟨_, _, e⟩ := List.mem_map.mp h1; cases e

abbrev sharpBagCount (d L : Nat) : Nat := (allSharpTreeVerts d L).length
abbrev sharpVertCount (d L : Nat) : Nat := (allSharpVerts d L).length

def toSharpTreeVert {d L : Nat} (u : Fin (sharpBagCount d L)) : SharpTreeVert d L :=
  (allSharpTreeVerts d L)[u.val]'u.isLt

def ofSharpTreeVert {d L : Nat} (tv : SharpTreeVert d L) : Fin (sharpBagCount d L) :=
  ⟨findIdxOfB (allSharpTreeVerts d L) tv, findIdxOfB_lt (mem_allSharpTreeVerts tv)⟩

@[simp] theorem toSharpTreeVert_ofSharpTreeVert {d L : Nat} (tv : SharpTreeVert d L) :
    toSharpTreeVert (ofSharpTreeVert tv) = tv :=
  getElem_findIdxOfB (mem_allSharpTreeVerts tv)

@[simp] theorem ofSharpTreeVert_toSharpTreeVert {d L : Nat} (u : Fin (sharpBagCount d L)) :
    ofSharpTreeVert (toSharpTreeVert u) = u :=
  Fin.ext (findIdxOfB_getElem (allSharpTreeVerts d L) (allSharpTreeVerts_nodup d L) u.val u.isLt)

def toSharpVert {d L : Nat} (u : Fin (sharpVertCount d L)) : SharpVert d L :=
  (allSharpVerts d L)[u.val]'u.isLt

def ofSharpVert {d L : Nat} (v : SharpVert d L) : Fin (sharpVertCount d L) :=
  ⟨findIdxOfB (allSharpVerts d L) v, findIdxOfB_lt (mem_allSharpVerts v)⟩

@[simp] theorem toSharpVert_ofSharpVert {d L : Nat} (v : SharpVert d L) :
    toSharpVert (ofSharpVert v) = v :=
  getElem_findIdxOfB (mem_allSharpVerts v)

@[simp] theorem ofSharpVert_toSharpVert {d L : Nat} (u : Fin (sharpVertCount d L)) :
    ofSharpVert (toSharpVert u) = u :=
  Fin.ext (findIdxOfB_getElem (allSharpVerts d L) (allSharpVerts_nodup d L) u.val u.isLt)

theorem sharpDepth_lt_sharpBagCount {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L) (tv : SharpTreeVert d L) :
    sharpDepth hL tv < sharpBagCount d L := by
  have hM : 2 ≤ d * L := by have := Nat.mul_le_mul hd hL; omega
  have hS_pos : 1 ≤ spCount d L := by
    rw [spCount_eq]
    exact Nat.le_trans (by simp) (pow_mono_baseB hL (d - 1))
  have hlen : 1 + d * (d * L) + d * (d * L) + spCount d L +
      spCount d L * (2 * (d * L)) ≤ sharpBagCount d L := by
    unfold sharpBagCount allSharpTreeVerts
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
               List.length_finRange]
    have hfl1 : ((List.finRange d).flatMap fun j =>
        (List.finRange (d * L)).map (SharpTreeVert.hwLeg j)).length = d * (d * L) := by
      rw [flatMap_length_eq_sum,
          sum_map_constB _ _ (d * L) (fun _ _ => by simp),
          List.length_finRange]
    have hfl2 : ((List.finRange d).flatMap fun j =>
        (List.finRange (d * L)).map (SharpTreeVert.hRay (L := L) j)).length = d * (d * L) := by
      rw [flatMap_length_eq_sum,
          sum_map_constB _ _ (d * L) (fun _ _ => by simp),
          List.length_finRange]
    have hfl3 : ((List.finRange (spCount d L)).flatMap fun s =>
        (List.finRange (2 * (d * L))).map (SharpTreeVert.wLeg s)).length =
        spCount d L * (2 * (d * L)) := by
      rw [flatMap_length_eq_sum,
          sum_map_constB _ _ (2 * (d * L)) (fun _ _ => by simp),
          List.length_finRange]
    rw [hfl1, hfl2, hfl3]
    omega
  have h6M : 6 * (d * L) + 2 ≤ sharpBagCount d L := by
    have h1 : 2 * (d * L) ≤ d * (d * L) := Nat.mul_le_mul_right _ hd
    have h2 : 1 * (2 * (d * L)) ≤ spCount d L * (2 * (d * L)) := Nat.mul_le_mul_right _ hS_pos
    omega
  cases tv with
  | rootAnchor => dsimp [sharpDepth]; omega
  | hwLeg _ x => dsimp [sharpDepth]; have := x.isLt; omega
  | hRay _ x => dsimp [sharpDepth]; have := x.isLt; omega
  | spiderCenter _ => dsimp [sharpDepth]; omega
  | wLeg _ y => dsimp [sharpDepth]; have := y.isLt; omega
  | hLeg _ _ x => dsimp [sharpDepth]; have := x.isLt; split <;> omega
  | uLeg _ _ x y => dsimp [sharpDepth]; have := x.isLt; have := y.isLt; split <;> omega

def sharpVertAdj {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L) :
    SharpVert d L → SharpVert d L → Prop
  | .inr tv₁, .inr tv₂ => sharpParent hL tv₁ = some tv₂ ∨ sharpParent hL tv₂ = some tv₁
  | .inl ax, .inr tv => sharpApexTouch hd hL ax tv
  | .inr tv, .inl ax => sharpApexTouch hd hL ax tv
  | .inl _, .inl _ => False

/-- The shortcut-guarded exact-sum apex-spider graph of treewidth `≤ d + 2`. -/
def sharpPosSpiderGraph (d L : Nat) (hd : 2 ≤ d) (hL : 1 ≤ L) : Graph (sharpVertCount d L) where
  adj := fun u v => sharpVertAdj hd hL (toSharpVert u) (toSharpVert v)
  symmetric := by
    intro u v h
    cases hu : toSharpVert u <;> cases hv : toSharpVert v <;> simp only [hu, hv, sharpVertAdj] at h ⊢
    · exact h
    · exact h
    · exact h.symm
  loopless := by
    intro u h
    cases hu : toSharpVert u with
    | inl _ => simp [hu, sharpVertAdj] at h
    | inr tv =>
      simp only [hu, sharpVertAdj] at h
      rcases h with hp | hp <;> (have := sharpDepth_sharpParent hL hp; omega)

theorem sharpVertCount_pos (d L : Nat) : 1 ≤ sharpVertCount d L := by
  have hmem := mem_allSharpVerts (d := d) (L := L) (.inl none)
  cases h : allSharpVerts d L with
  | nil => rw [h] at hmem; cases hmem
  | cons _ _ => unfold sharpVertCount; rw [h]; simp

/-- `sharpPosSpiderGraph d L hd hL` has treewidth at most `d + 2`. -/
theorem sharpPosSpiderGraph_treewidth (d L : Nat) (hd : 2 ≤ d) (hL : 1 ≤ L) :
    TreewidthAtMost (sharpPosSpiderGraph d L hd hL) (d + 2) := by
  let a := sharpBagCount d L
  let rootTV : SharpTreeVert d L := .rootAnchor
  let rootIdx : Fin a := ofSharpTreeVert rootTV
  have hroot_depth : sharpDepth hL rootTV = 0 := rfl
  let parentFn (i : Fin a) : Option (Fin a) :=
    let tv := toSharpTreeVert i
    if tv = rootTV then none
    else match sharpParent hL tv with
      | some p => some (ofSharpTreeVert p)
      | none => some rootIdx
  let F : ForestWitness a a := {
    parent := parentFn
    depth := fun i => sharpDepth hL (toSharpTreeVert i)
    depth_lt := fun i => sharpDepth_lt_sharpBagCount hd hL (toSharpTreeVert i)
    root_depth := by
      intro i hi
      dsimp [parentFn] at hi
      split at hi
      · next heq => rw [heq]; rfl
      · split at hi <;> cases hi
    parent_depth := by
      intro u v huv
      dsimp [parentFn] at huv
      split at huv
      · cases huv
      · next hne =>
        split at huv
        · next p hp =>
          injection huv with hu; subst hu
          rw [toSharpTreeVert_ofSharpTreeVert]
          exact sharpDepth_sharpParent hL hp
        · next hnone =>
          injection huv with hu; subst hu
          rw [toSharpTreeVert_ofSharpTreeVert, hroot_depth]
          exact sharpDepth_one_of_ne_root hL hne hnone
  }
  let bagFn (i : Fin a) (v : Fin (sharpVertCount d L)) : Prop :=
    match toSharpVert v with
    | .inl _ => True
    | .inr tv => tv = toSharpTreeVert i ∨ sharpParent hL (toSharpTreeVert i) = some tv
  let idxTree : Graph a := Graph.mk
    (fun i j => ParentStep F i j ∨ ParentStep F j i)
    (fun _ _ h => h.symm)
    (by
      intro i h
      rcases h with h | h <;> (have := F.parent_depth i i h; omega))
  have walk_to_root : ∀ (k : Nat) (i : Fin a), F.depth i ≤ k →
      ∃ r, Within (Graph.mk (fun x y => idxTree.adj x y ∧ True ∧ True)
        (fun x y h => ⟨idxTree.symmetric x y h.1, trivial, trivial⟩)
        (fun x h => idxTree.loopless x h.1)) r i rootIdx := by
    intro k
    induction k with
    | zero =>
      intro i hdi
      have hnone : F.parent i = none := by
        cases hp : F.parent i with
        | none => rfl
        | some p => have := F.parent_depth p i hp; omega
      dsimp [F, parentFn] at hnone
      split at hnone
      · next heq =>
        have hi_eq : i = rootIdx := by rw [← ofSharpTreeVert_toSharpTreeVert i, heq]
        subst hi_eq; exact ⟨0, rfl⟩
      · split at hnone <;> cases hnone
    | succ k ih =>
      intro i hdi
      cases hp : F.parent i with
      | none =>
        dsimp [F, parentFn] at hp
        split at hp
        · next heq =>
          have hi_eq : i = rootIdx := by rw [← ofSharpTreeVert_toSharpTreeVert i, heq]
          subst hi_eq; exact ⟨0, rfl⟩
        · split at hp <;> cases hp
      | some p =>
        have hpd := F.parent_depth p i hp
        obtain ⟨r, hr⟩ := ih p (by omega)
        exact ⟨r + 1, Or.inr ⟨p, ⟨Or.inr hp, trivial, trivial⟩, hr⟩⟩
  refine ⟨a, ⟨{
    forest := F
    root := rootIdx
    root_unique := by
      intro i
      dsimp [F, parentFn]
      constructor
      · intro hi
        split at hi
        · next heq => rw [← ofSharpTreeVert_toSharpTreeVert i, heq]
        · split at hi <;> cases hi
      · intro hi
        subst hi
        rw [toSharpTreeVert_ofSharpTreeVert, if_pos rfl]
    bags := bagFn
    vertex_covered := by
      intro v
      cases hv : toSharpVert v with
      | inl _ => exact ⟨rootIdx, by simp [bagFn, hv]⟩
      | inr tv => exact ⟨ofSharpTreeVert tv, by simp [bagFn, hv]⟩
    edge_covered := by
      intro u v hadj
      dsimp [sharpPosSpiderGraph] at hadj
      cases hu : toSharpVert u with
      | inl _ =>
        cases hv : toSharpVert v with
        | inl _ => rw [hu, hv] at hadj; cases hadj
        | inr tv => exact ⟨ofSharpTreeVert tv, by simp [bagFn, hu], by simp [bagFn, hv]⟩
      | inr tv₁ =>
        cases hv : toSharpVert v with
        | inl _ => exact ⟨ofSharpTreeVert tv₁, by simp [bagFn, hu], by simp [bagFn, hv]⟩
        | inr tv₂ =>
          rw [hu, hv] at hadj
          rcases hadj with hp12 | hp21
          · exact ⟨ofSharpTreeVert tv₁, by simp [bagFn, hu], by simp [bagFn, hv, hp12]⟩
          · exact ⟨ofSharpTreeVert tv₂, by simp [bagFn, hu, hp21], by simp [bagFn, hv]⟩
    width_bound := by
      intro i
      let apList : List (Fin (sharpVertCount d L)) :=
        ofSharpVert (.inl none) :: ((List.finRange d).map fun j => ofSharpVert (L := L) (.inl (some j)))
      let selfList : List (Fin (sharpVertCount d L)) := [ofSharpVert (.inr (toSharpTreeVert i))]
      let parList : List (Fin (sharpVertCount d L)) := match sharpParent hL (toSharpTreeVert i) with
        | none => []
        | some p => [ofSharpVert (.inr p)]
      have hc := card_cover (bagFn i) (apList ++ selfList ++ parList) ?_
      · have hpar_len : parList.length ≤ 1 := by
          dsimp [parList]; split <;> simp
        simp only [List.length_append, apList, selfList, List.length_map,
                   List.length_cons, List.length_finRange, List.length_nil] at hc
        omega
      · intro v hv
        dsimp [bagFn] at hv
        cases htv : toSharpVert v with
        | inl ax =>
          have hv_eq : v = ofSharpVert (L := L) (.inl ax) := by rw [← ofSharpVert_toSharpVert v, htv]
          rw [hv_eq]
          cases ax with
          | none =>
            exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl List.mem_cons_self)))
          | some j =>
            exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
              (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_finRange j))))))
        | inr tv =>
          rw [htv] at hv
          have hv_eq : v = ofSharpVert (.inr tv) := by rw [← ofSharpVert_toSharpVert v, htv]
          rw [hv_eq]
          rcases hv with rfl | hp
          · simp [selfList]
          · simp [parList, hp]
    occurrences_connected := by
      intro v i₁ i₂ h₁ h₂
      cases htv : toSharpVert v with
      | inl _ =>
        have hbag_all : ∀ x, bagFn x v := fun x => by simp [bagFn, htv]
        let subG := Graph.mk (fun x y => idxTree.adj x y ∧ bagFn x v ∧ bagFn y v)
          (fun x y h => ⟨idxTree.symmetric x y h.1, h.2.2, h.2.1⟩)
          (fun x h => idxTree.loopless x h.1)
        have lift_walk : ∀ {r x y},
            Within (Graph.mk (fun a b => idxTree.adj a b ∧ True ∧ True)
              (fun a b h => ⟨idxTree.symmetric a b h.1, trivial, trivial⟩)
              (fun a h => idxTree.loopless a h.1)) r x y →
            Within subG r x y := by
          intro r
          induction r with
          | zero => intro x y h; exact h
          | succ r ih =>
            intro x y h
            rcases h with h | ⟨w, hw, hwy⟩
            · exact Or.inl (ih h)
            · exact Or.inr ⟨w, ⟨hw.1, hbag_all x, hbag_all w⟩, ih hwy⟩
        obtain ⟨r₁, hr₁⟩ := walk_to_root (F.depth i₁) i₁ (Nat.le_refl _)
        obtain ⟨r₂, hr₂⟩ := walk_to_root (F.depth i₂) i₂ (Nat.le_refl _)
        exact ⟨r₁ + r₂, within_join (lift_walk hr₁) (within_symmB (lift_walk hr₂))⟩
      | inr tv =>
        have hc₁ : tv = toSharpTreeVert i₁ ∨ sharpParent hL (toSharpTreeVert i₁) = some tv := by
          simpa [bagFn, htv] using h₁
        have hc₂ : tv = toSharpTreeVert i₂ ∨ sharpParent hL (toSharpTreeVert i₂) = some tv := by
          simpa [bagFn, htv] using h₂
        let subG := Graph.mk (fun x y => idxTree.adj x y ∧ bagFn x v ∧ bagFn y v)
          (fun x y h => ⟨idxTree.symmetric x y h.1, h.2.2, h.2.1⟩)
          (fun x h => idxTree.loopless x h.1)
        let center : Fin a := ofSharpTreeVert tv
        have hbag_center : bagFn center v := by simp [bagFn, htv, center]
        have to_center : ∀ (i : Fin a),
            (tv = toSharpTreeVert i ∨ sharpParent hL (toSharpTreeVert i) = some tv) →
            ∃ r, Within subG r i center := by
          intro i hci
          rcases hci with rfl | hp
          · exact ⟨0, by simp [center]; rfl⟩
          · have hne_root : toSharpTreeVert i ≠ rootTV := by
              intro heq; rw [heq] at hp; cases hp
            have hpar : F.parent i = some center := by
              dsimp [F, parentFn]
              rw [if_neg hne_root, hp]
            have hbag_i : bagFn i v := by simp [bagFn, htv, hp]
            exact ⟨1, Or.inr ⟨center, ⟨Or.inr hpar, hbag_i, hbag_center⟩, rfl⟩⟩
        obtain ⟨r₁, hr₁⟩ := to_center i₁ hc₁
        obtain ⟨r₂, hr₂⟩ := to_center i₂ hc₂
        exact ⟨r₁ + r₂, within_join hr₁ (within_symmB hr₂)⟩
  }⟩⟩

/-! ### Exact 1-Lipschitz Distance Lower-Bound Potentials on `sharpPosSpiderGraph d L` -/

private def capMinB (a b : Nat) : Nat := if a ≤ b then a else b

/-- 1-Lipschitz lower bound on `dist(apexW, v)` in `sharpPosSpiderGraph d L`. -/
def sharpPhiFromW {d L : Nat} (hL : 1 ≤ L) : SharpVert d L → Nat
  | .inl none => 0
  | .inl (some _) => d * L + 1
  | .inr .rootAnchor => 0
  | .inr (.hwLeg _ x) => x.val + 1
  | .inr (.hRay _ x) => d * L + 2 + x.val
  | .inr (.spiderCenter _) => 2 * (d * L) + 1
  | .inr (.wLeg _ y) => 2 * (d * L) - y.val
  | .inr (.hLeg s j x) =>
    if x.val < sharpLegLen hL s j - 1 then
      capMinB (2 * (d * L) + 1) (d * L + 1 + (sharpLegLen hL s j - 1 - x.val))
    else 0
  | .inr (.uLeg s j x y) =>
    if x.val < sharpLegLen hL s j - 1 then
      capMinB (2 * (d * L) - y.val)
        (capMinB (2 * (d * L) + 1) (d * L + 1 + (sharpLegLen hL s j - 1 - x.val)) + y.val + 1)
    else 0

private theorem sharpPhiFromW_lip_parent {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L)
    {tv p : SharpTreeVert d L} (hp : sharpParent hL tv = some p) :
    sharpPhiFromW hL (.inr tv) ≤ sharpPhiFromW hL (.inr p) + 1 ∧
    sharpPhiFromW hL (.inr p) ≤ sharpPhiFromW hL (.inr tv) + 1 := by
  have hM : 2 ≤ d * L := by have := Nat.mul_le_mul hd hL; omega
  cases tv with
  | rootAnchor => cases hp
  | hwLeg j x =>
    dsimp [sharpParent] at hp; split at hp
    · cases hp
    · injection hp with e; subst e; dsimp [sharpPhiFromW]; omega
  | hRay j x =>
    dsimp [sharpParent] at hp; split at hp
    · cases hp
    · injection hp with e; subst e; dsimp [sharpPhiFromW]; omega
  | spiderCenter _ => cases hp
  | wLeg s y =>
    have hy := y.isLt
    dsimp [sharpParent] at hp; split at hp
    · injection hp with e; subst e; dsimp [sharpPhiFromW]; omega
    · injection hp with e; subst e; dsimp [sharpPhiFromW]; omega
  | hLeg s j x =>
    have hleg := sharpLegLen_bounds hd hL s j
    dsimp [sharpParent] at hp
    split at hp
    · next hact =>
      split at hp
      · next hx0 =>
        injection hp with e; subst e
        dsimp [sharpPhiFromW, capMinB]
        rw [if_pos hact]
        split <;> omega
      · next hxne =>
        injection hp with e; subst e
        have hprev : x.val - 1 < sharpLegLen hL s j - 1 := by omega
        dsimp [sharpPhiFromW, capMinB]
        rw [if_pos hact, if_pos hprev]
        split <;> split <;> omega
    · cases hp
  | uLeg s j x y =>
    have hy := y.isLt
    have hleg := sharpLegLen_bounds hd hL s j
    dsimp [sharpParent] at hp
    split at hp
    · next hact =>
      split at hp
      · next hy0 =>
        injection hp with e; subst e
        dsimp [sharpPhiFromW, capMinB]
        rw [if_pos hact, if_pos hact]
        split <;> split <;> omega
      · next hyne =>
        injection hp with e; subst e
        dsimp [sharpPhiFromW, capMinB]
        rw [if_pos hact, if_pos hact]
        split <;> split <;> split <;> omega
    · cases hp

private theorem sharpPhiFromW_lip {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (u v : Fin (sharpVertCount d L)) (hadj : (sharpPosSpiderGraph d L hd hL).adj u v) :
    sharpPhiFromW hL (toSharpVert v) ≤ sharpPhiFromW hL (toSharpVert u) + 1 := by
  have hM : 2 ≤ d * L := by have := Nat.mul_le_mul hd hL; omega
  dsimp [sharpPosSpiderGraph] at hadj
  cases hu : toSharpVert u with
  | inl ax =>
    cases hv : toSharpVert v with
    | inl _ => rw [hu, hv] at hadj; cases hadj
    | inr tv =>
      rw [hu, hv] at hadj
      cases ax with
      | none =>
        rcases hadj with ⟨j, rfl⟩ | ⟨s, rfl⟩ | ⟨s, j, x, hact, rfl⟩
        · dsimp [sharpPhiFromW]; omega
        · dsimp [sharpPhiFromW]; omega
        · dsimp [sharpPhiFromW, capMinB]; rw [if_pos hact]; split <;> split <;> omega
      | some j =>
        rcases hadj with rfl | rfl | ⟨s, rfl⟩
        · dsimp [sharpPhiFromW]; omega
        · dsimp [sharpPhiFromW]; omega
        · have hleg := sharpLegLen_bounds hd hL s j
          dsimp [sharpPhiFromW, capMinB]
          rw [if_pos (by omega)]
          split <;> omega
  | inr tv₁ =>
    cases hv : toSharpVert v with
    | inl ax =>
      rw [hu, hv] at hadj
      cases ax with
      | none =>
        rcases hadj with ⟨j, rfl⟩ | ⟨s, rfl⟩ | ⟨s, j, x, hact, rfl⟩
        · dsimp [sharpPhiFromW]; omega
        · dsimp [sharpPhiFromW]; omega
        · dsimp [sharpPhiFromW, capMinB]; rw [if_pos hact]; split <;> split <;> omega
      | some j =>
        rcases hadj with rfl | rfl | ⟨s, rfl⟩
        · dsimp [sharpPhiFromW]; omega
        · dsimp [sharpPhiFromW]; omega
        · have hleg := sharpLegLen_bounds hd hL s j
          dsimp [sharpPhiFromW, capMinB]
          rw [if_pos (by omega)]
          split <;> omega
    | inr tv₂ =>
      rw [hu, hv] at hadj
      rcases hadj with hp | hp
      · exact (sharpPhiFromW_lip_parent hd hL hp).2
      · exact (sharpPhiFromW_lip_parent hd hL hp).1

/-- 1-Lipschitz lower bound on `dist(apexH j₀, v)` in `sharpPosSpiderGraph d L`. -/
def sharpPhiFromApex {d L : Nat} (hL : 1 ≤ L) (j₀ : Fin d) : SharpVert d L → Nat
  | .inl none => d * L + 1
  | .inl (some j) => if j = j₀ then 0 else 2 * (d * L) + 2
  | .inr .rootAnchor => 0
  | .inr (.hwLeg j x) =>
    if j = j₀ then d * L - x.val else d * L + 2 + x.val
  | .inr (.hRay j x) =>
    if j = j₀ then x.val + 1 else 2 * (d * L) + 2 + x.val + 1
  | .inr (.spiderCenter s) => sharpLegLen hL s j₀
  | .inr (.wLeg s y) =>
    capMinB (sharpLegLen hL s j₀ + y.val + 1) (d * L + 1 + (2 * (d * L) - y.val))
  | .inr (.hLeg s j x) =>
    if x.val < sharpLegLen hL s j - 1 then
      if j = j₀ then sharpLegLen hL s j₀ - 1 - x.val
      else capMinB (sharpLegLen hL s j₀ + x.val + 1)
                   (2 * (d * L) + 2 + (sharpLegLen hL s j - 1 - x.val))
    else 0
  | .inr (.uLeg s j x y) =>
    if x.val < sharpLegLen hL s j - 1 then
      let hVal :=
        if j = j₀ then sharpLegLen hL s j₀ - 1 - x.val
        else capMinB (sharpLegLen hL s j₀ + x.val + 1)
                     (2 * (d * L) + 2 + (sharpLegLen hL s j - 1 - x.val))
      capMinB (hVal + y.val + 1) (d * L + 1 + (2 * (d * L) - y.val))
    else 0

private theorem sharpPhiFromApex_lip_parent {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L) (j₀ : Fin d)
    {tv p : SharpTreeVert d L} (hp : sharpParent hL tv = some p) :
    sharpPhiFromApex hL j₀ (.inr tv) ≤ sharpPhiFromApex hL j₀ (.inr p) + 1 ∧
    sharpPhiFromApex hL j₀ (.inr p) ≤ sharpPhiFromApex hL j₀ (.inr tv) + 1 := by
  have hM : 2 ≤ d * L := by have := Nat.mul_le_mul hd hL; omega
  cases tv with
  | rootAnchor => cases hp
  | hwLeg j x =>
    have hx := x.isLt
    dsimp [sharpParent] at hp; split at hp
    · cases hp
    · injection hp with e; subst e; dsimp [sharpPhiFromApex]; split <;> omega
  | hRay j x =>
    dsimp [sharpParent] at hp; split at hp
    · cases hp
    · injection hp with e; subst e; dsimp [sharpPhiFromApex]; split <;> omega
  | spiderCenter _ => cases hp
  | wLeg s y =>
    have hy := y.isLt
    have hleg := sharpLegLen_bounds hd hL s j₀
    dsimp [sharpParent] at hp; split at hp
    · injection hp with e; subst e; dsimp [sharpPhiFromApex, capMinB]; split <;> omega
    · injection hp with e; subst e; dsimp [sharpPhiFromApex, capMinB]; split <;> split <;> omega
  | hLeg s j x =>
    have hleg_j := sharpLegLen_bounds hd hL s j
    have hleg_0 := sharpLegLen_bounds hd hL s j₀
    dsimp [sharpParent] at hp
    split at hp
    · next hact =>
      split at hp
      · next hx0 =>
        injection hp with e; subst e
        dsimp [sharpPhiFromApex, capMinB]
        rw [if_pos hact]
        by_cases hj : j = j₀
        · subst hj; rw [if_pos rfl]; omega
        · rw [if_neg hj]; split <;> omega
      · next hxne =>
        injection hp with e; subst e
        have hprev : x.val - 1 < sharpLegLen hL s j - 1 := by omega
        dsimp [sharpPhiFromApex, capMinB]
        rw [if_pos hact, if_pos hprev]
        by_cases hj : j = j₀
        · subst hj; rw [if_pos rfl, if_pos rfl]; omega
        · rw [if_neg hj, if_neg hj]; split <;> split <;> omega
    · cases hp
  | uLeg s j x y =>
    have hy := y.isLt
    have hleg_j := sharpLegLen_bounds hd hL s j
    have hleg_0 := sharpLegLen_bounds hd hL s j₀
    dsimp [sharpParent] at hp
    split at hp
    · next hact =>
      split at hp
      · next hy0 =>
        injection hp with e; subst e
        dsimp [sharpPhiFromApex, capMinB]
        rw [if_pos hact, if_pos hact]
        by_cases hj : j = j₀
        · subst hj; rw [if_pos rfl]; split <;> omega
        · rw [if_neg hj]; split <;> split <;> omega
      · next hyne =>
        injection hp with e; subst e
        dsimp [sharpPhiFromApex, capMinB]
        rw [if_pos hact, if_pos hact]
        by_cases hj : j = j₀
        · subst hj; rw [if_pos rfl]; split <;> split <;> omega
        · rw [if_neg hj]; split <;> split <;> split <;> omega
    · cases hp

private theorem sharpPhiFromApex_lip {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L) (j₀ : Fin d)
    (u v : Fin (sharpVertCount d L)) (hadj : (sharpPosSpiderGraph d L hd hL).adj u v) :
    sharpPhiFromApex hL j₀ (toSharpVert v) ≤ sharpPhiFromApex hL j₀ (toSharpVert u) + 1 := by
  have hM : 2 ≤ d * L := by have := Nat.mul_le_mul hd hL; omega
  dsimp [sharpPosSpiderGraph] at hadj
  cases hu : toSharpVert u with
  | inl ax =>
    cases hv : toSharpVert v with
    | inl _ => rw [hu, hv] at hadj; cases hadj
    | inr tv =>
      rw [hu, hv] at hadj
      cases ax with
      | none =>
        rcases hadj with ⟨j, rfl⟩ | ⟨s, rfl⟩ | ⟨s, j, x, hact, rfl⟩
        · dsimp [sharpPhiFromApex]; split <;> omega
        · have hleg := sharpLegLen_bounds hd hL s j₀
          dsimp [sharpPhiFromApex, capMinB]; split <;> omega
        · have hleg_j := sharpLegLen_bounds hd hL s j
          have hleg_0 := sharpLegLen_bounds hd hL s j₀
          dsimp [sharpPhiFromApex, capMinB]; rw [if_pos hact]
          by_cases hj : j = j₀
          · subst hj; rw [if_pos rfl]; split <;> omega
          · rw [if_neg hj]; split <;> split <;> omega
      | some j =>
        rcases hadj with rfl | rfl | ⟨s, rfl⟩
        · dsimp [sharpPhiFromApex]; split <;> omega
        · dsimp [sharpPhiFromApex]; split <;> omega
        · have hleg_j := sharpLegLen_bounds hd hL s j
          have hleg_0 := sharpLegLen_bounds hd hL s j₀
          dsimp [sharpPhiFromApex, capMinB]
          by_cases hj : j = j₀
          · subst hj; rw [if_pos rfl, if_pos (by omega), if_pos rfl]; omega
          · rw [if_neg hj, if_pos (by omega), if_neg hj]; split <;> omega
  | inr tv₁ =>
    cases hv : toSharpVert v with
    | inl ax =>
      rw [hu, hv] at hadj
      cases ax with
      | none =>
        rcases hadj with ⟨j, rfl⟩ | ⟨s, rfl⟩ | ⟨s, j, x, hact, rfl⟩
        · dsimp [sharpPhiFromApex]; split <;> omega
        · have hleg := sharpLegLen_bounds hd hL s j₀
          dsimp [sharpPhiFromApex, capMinB]; split <;> omega
        · have hleg_j := sharpLegLen_bounds hd hL s j
          have hleg_0 := sharpLegLen_bounds hd hL s j₀
          dsimp [sharpPhiFromApex, capMinB]; rw [if_pos hact]
          by_cases hj : j = j₀
          · subst hj; rw [if_pos rfl]; split <;> omega
          · rw [if_neg hj]; split <;> split <;> omega
      | some j =>
        rcases hadj with rfl | rfl | ⟨s, rfl⟩
        · dsimp [sharpPhiFromApex]; split <;> omega
        · dsimp [sharpPhiFromApex]; split <;> omega
        · have hleg_j := sharpLegLen_bounds hd hL s j
          have hleg_0 := sharpLegLen_bounds hd hL s j₀
          dsimp [sharpPhiFromApex, capMinB]
          by_cases hj : j = j₀
          · subst hj; rw [if_pos rfl, if_pos (by omega), if_pos rfl]; omega
          · rw [if_neg hj, if_pos (by omega), if_neg hj]; split <;> omega
    | inr tv₂ =>
      rw [hu, hv] at hadj
      rcases hadj with hp | hp
      · exact (sharpPhiFromApex_lip_parent hd hL j₀ hp).2
      · exact (sharpPhiFromApex_lip_parent hd hL j₀ hp).1

/-- 1-Lipschitz lower bound on `dist(hRay j₀ (q - 1), v)` in `sharpPosSpiderGraph d L`. -/
def sharpPhiFromY {d L : Nat} (hL : 1 ≤ L) (j₀ : Fin d) (q : Nat) : SharpVert d L → Nat
  | .inr (.hRay j x) =>
    if j = j₀ then (if x.val + 1 ≤ q then q - (x.val + 1) else (x.val + 1) - q)
    else q + (2 * (d * L) + 2 + x.val + 1)
  | v => q + sharpPhiFromApex hL j₀ v

private theorem sharpPhiFromY_lip {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (j₀ : Fin d) (q : Nat) (hq : 1 ≤ q)
    (u v : Fin (sharpVertCount d L)) (hadj : (sharpPosSpiderGraph d L hd hL).adj u v) :
    sharpPhiFromY hL j₀ q (toSharpVert v) ≤ sharpPhiFromY hL j₀ q (toSharpVert u) + 1 := by
  have hlip := sharpPhiFromApex_lip hd hL j₀ u v hadj
  dsimp [sharpPosSpiderGraph] at hadj
  cases hu : toSharpVert u with
  | inr tv₁ =>
    cases tv₁ with
    | hRay j₁ x₁ =>
      cases hv : toSharpVert v with
      | inl ax =>
        rw [hu, hv] at hadj
        cases ax with
        | none =>
          rcases hadj with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
        | some j₂ =>
          rcases hadj with h | h | ⟨_, h⟩
          · cases h
          · injection h with hj hx
            subst hj
            have hx0 : x₁.val = 0 := congrArg Fin.val hx
            dsimp [sharpPhiFromY, sharpPhiFromApex]
            by_cases hj0 : j₁ = j₀
            · subst hj0; rw [if_pos rfl, if_pos rfl, if_pos (by omega)]; omega
            · rw [if_neg hj0, if_neg hj0]; omega
          · cases h
      | inr tv₂ =>
        rw [hu, hv] at hadj
        cases tv₂ with
        | hRay j₂ x₂ =>
          rcases hadj with hp | hp
          · dsimp [sharpParent] at hp
            split at hp
            · cases hp
            · injection hp with e; injection e with hj hx
              subst hj
              have hxv : x₁.val - 1 = x₂.val := congrArg Fin.val hx
              dsimp [sharpPhiFromY]
              by_cases hj0 : j₁ = j₀
              · subst hj0; rw [if_pos rfl, if_pos rfl]; split <;> split <;> omega
              · rw [if_neg hj0, if_neg hj0]; omega
          · dsimp [sharpParent] at hp
            split at hp
            · cases hp
            · injection hp with e; injection e with hj hx
              subst hj
              have hxv : x₂.val - 1 = x₁.val := congrArg Fin.val hx
              dsimp [sharpPhiFromY]
              by_cases hj0 : j₂ = j₀
              · subst hj0; rw [if_pos rfl, if_pos rfl]; split <;> split <;> omega
              · rw [if_neg hj0, if_neg hj0]; omega
        | rootAnchor =>
          rcases hadj with hp | hp
          · dsimp [sharpParent] at hp; split at hp <;> cases hp
          · cases hp
        | hwLeg _ _ =>
          rcases hadj with hp | hp
          · dsimp [sharpParent] at hp; split at hp <;> cases hp
          · dsimp [sharpParent] at hp; split at hp <;> cases hp
        | spiderCenter _ =>
          rcases hadj with hp | hp
          · dsimp [sharpParent] at hp; split at hp <;> cases hp
          · cases hp
        | wLeg _ _ =>
          rcases hadj with hp | hp
          · dsimp [sharpParent] at hp; split at hp <;> cases hp
          · dsimp [sharpParent] at hp; split at hp <;> cases hp
        | hLeg _ _ _ =>
          rcases hadj with hp | hp
          · dsimp [sharpParent] at hp; split at hp <;> cases hp
          · dsimp [sharpParent] at hp; split at hp
            · split at hp <;> cases hp
            · cases hp
        | uLeg _ _ _ _ =>
          rcases hadj with hp | hp
          · dsimp [sharpParent] at hp; split at hp <;> cases hp
          · dsimp [sharpParent] at hp; split at hp
            · split at hp <;> cases hp
            · cases hp
    | _ =>
      cases hv : toSharpVert v with
      | inr tv₂ =>
        cases tv₂ with
        | hRay j₂ x₂ =>
          rw [hu, hv] at hadj
          rcases hadj with hp | hp
          · dsimp [sharpParent] at hp
            first
            | cases hp
            | (split at hp <;> cases hp)
            | (split at hp
               · split at hp <;> cases hp
               · cases hp)
          · dsimp [sharpParent] at hp; split at hp <;> cases hp
        | _ =>
          rw [hu, hv] at hlip
          dsimp [sharpPhiFromY]; omega
      | inl _ =>
        rw [hu, hv] at hlip
        dsimp [sharpPhiFromY]; omega
  | inl ax =>
    cases hv : toSharpVert v with
    | inl _ => rw [hu, hv] at hadj; cases hadj
    | inr tv₂ =>
      cases tv₂ with
      | hRay j₂ x₂ =>
        rw [hu, hv] at hadj
        cases ax with
        | none =>
          rcases hadj with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
        | some j₁ =>
          rcases hadj with h | h | ⟨_, h⟩
          · cases h
          · injection h with hj hx
            subst hj
            have hx0 : x₂.val = 0 := congrArg Fin.val hx
            dsimp [sharpPhiFromY, sharpPhiFromApex]
            by_cases hj0 : j₂ = j₀
            · subst hj0; rw [if_pos rfl, if_pos rfl, if_pos (by omega)]; omega
            · rw [if_neg hj0, if_neg hj0]; omega
          · cases h
      | _ =>
        rw [hu, hv] at hlip
        dsimp [sharpPhiFromY]; omega

/-! ### Explicit Walk Lemmas on `sharpPosSpiderGraph d L` -/

private theorem sharpAdj_parent {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L) {tv p : SharpTreeVert d L}
    (hp : sharpParent hL tv = some p) :
    (sharpPosSpiderGraph d L hd hL).adj (ofSharpVert (.inr tv)) (ofSharpVert (.inr p)) := by
  dsimp [sharpPosSpiderGraph]
  rw [toSharpVert_ofSharpVert, toSharpVert_ofSharpVert]
  exact Or.inl hp

private theorem sharpAdj_touch {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L)
    {ax : Option (Fin d)} {tv : SharpTreeVert d L} (ht : sharpApexTouch hd hL ax tv) :
    (sharpPosSpiderGraph d L hd hL).adj (ofSharpVert (.inl ax)) (ofSharpVert (.inr tv)) := by
  dsimp [sharpPosSpiderGraph]
  rw [toSharpVert_ofSharpVert, toSharpVert_ofSharpVert]
  exact ht

private theorem within_sharpHwLeg_down {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L) (j : Fin d) :
    ∀ (x : Nat) (hx : x < d * L),
      Within (sharpPosSpiderGraph d L hd hL) (x + 1)
        (ofSharpVert (.inr (.hwLeg j ⟨x, hx⟩))) (ofSharpVert (.inl none))
  | 0, hx => by
    have hM : 2 ≤ d * L := by have := Nat.mul_le_mul hd hL; omega
    exact within_stepB ((sharpPosSpiderGraph d L hd hL).symmetric _ _
      (sharpAdj_touch hd hL (ax := none) (Or.inl ⟨j, rfl⟩)))
  | x + 1, hx => by
    have hgp : sharpParent hL (.hwLeg j ⟨x + 1, hx⟩) = some (.hwLeg j ⟨x, by omega⟩) := rfl
    have h1 := within_stepB (sharpAdj_parent hd hL hgp)
    have h2 := within_sharpHwLeg_down hd hL j x (by omega)
    simpa [Nat.add_comm 1 (x + 1)] using within_join h1 h2

private theorem within_sharpH_to_apexW {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L) (j : Fin d) :
    Within (sharpPosSpiderGraph d L hd hL) (d * L + 1)
      (ofSharpVert (.inl (some j))) (ofSharpVert (.inl none)) := by
  have hM : 2 ≤ d * L := by have := Nat.mul_le_mul hd hL; omega
  have h1 := within_stepB (sharpAdj_touch hd hL (ax := some j) (Or.inl rfl))
  have h2 := within_sharpHwLeg_down hd hL j (d * L - 1) (by omega)
  have htot := within_join h1 h2
  have hlen : 1 + (d * L - 1 + 1) = d * L + 1 := by omega
  rw [hlen] at htot
  exact htot

private theorem within_sharpWLeg_up {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L) (s : Fin (spCount d L)) :
    ∀ (r y : Nat) (hry : y + r < 2 * (d * L)),
      Within (sharpPosSpiderGraph d L hd hL) r
        (ofSharpVert (.inr (.wLeg s ⟨y, by omega⟩)))
        (ofSharpVert (.inr (.wLeg s ⟨y + r, hry⟩)))
  | 0, _, _ => rfl
  | r + 1, y, hry => by
    have prev := within_sharpWLeg_up hd hL s r y (by omega)
    have hgp : sharpParent hL (.wLeg s ⟨y + r + 1, hry⟩) = some (.wLeg s ⟨y + r, by omega⟩) := rfl
    have h1 := within_stepB ((sharpPosSpiderGraph d L hd hL).symmetric _ _ (sharpAdj_parent hd hL hgp))
    simpa [Nat.add_assoc] using within_join prev h1

private theorem within_sharpWLeg_to_apexW {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (s : Fin (spCount d L)) (y : Fin (2 * (d * L))) :
    Within (sharpPosSpiderGraph d L hd hL) (2 * (d * L) - y.val)
      (ofSharpVert (.inr (.wLeg s y))) (ofSharpVert (.inl none)) := by
  have hM : 2 ≤ d * L := by have := Nat.mul_le_mul hd hL; omega
  have hy := y.isLt
  have hup := within_sharpWLeg_up hd hL s (2 * (d * L) - 1 - y.val) y.val (by omega)
  have heq1 : (⟨y.val, by omega⟩ : Fin (2 * (d * L))) = y := Fin.ext rfl
  have heq2 : (⟨y.val + (2 * (d * L) - 1 - y.val), by omega⟩ : Fin (2 * (d * L))) =
      ⟨2 * (d * L) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [heq1, heq2] at hup
  have hlast := within_stepB ((sharpPosSpiderGraph d L hd hL).symmetric _ _
    (sharpAdj_touch hd hL (ax := none) (Or.inr (Or.inl ⟨s, rfl⟩))))
  have htot := within_join hup hlast
  have hlen : 2 * (d * L) - 1 - y.val + 1 = 2 * (d * L) - y.val := by omega
  rw [hlen] at htot
  exact htot

private theorem within_sharpCenter_to_apexW {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (s : Fin (spCount d L)) :
    Within (sharpPosSpiderGraph d L hd hL) (2 * (d * L) + 1)
      (ofSharpVert (.inr (.spiderCenter s))) (ofSharpVert (.inl none)) := by
  have hM : 2 ≤ d * L := by have := Nat.mul_le_mul hd hL; omega
  have hgp : sharpParent hL (.wLeg s ⟨0, by omega⟩) = some (.spiderCenter s) := rfl
  have h1 := within_stepB ((sharpPosSpiderGraph d L hd hL).symmetric _ _ (sharpAdj_parent hd hL hgp))
  have h2 := within_sharpWLeg_to_apexW hd hL s ⟨0, by omega⟩
  have htot := within_join h1 h2
  have hlen : 1 + (2 * (d * L) - 0) = 2 * (d * L) + 1 := by omega
  rw [hlen] at htot
  exact htot

private theorem within_sharpULeg_up {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (s : Fin (spCount d L)) (j : Fin d) (x : Fin (2 * (d * L)))
    (hact : x.val < sharpLegLen hL s j - 1) :
    ∀ (r y : Nat) (hry : y + r < 2 * (d * L)),
      Within (sharpPosSpiderGraph d L hd hL) r
        (ofSharpVert (.inr (.uLeg s j x ⟨y, by omega⟩)))
        (ofSharpVert (.inr (.uLeg s j x ⟨y + r, hry⟩)))
  | 0, _, _ => rfl
  | r + 1, y, hry => by
    have prev := within_sharpULeg_up hd hL s j x hact r y (by omega)
    have hgp : sharpParent hL (.uLeg s j x ⟨y + r + 1, hry⟩) =
        some (.uLeg s j x ⟨y + r, by omega⟩) := by
      dsimp [sharpParent]; rw [if_pos hact]
    have h1 := within_stepB ((sharpPosSpiderGraph d L hd hL).symmetric _ _ (sharpAdj_parent hd hL hgp))
    simpa [Nat.add_assoc] using within_join prev h1

private theorem within_sharpULeg_to_apexW {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (s : Fin (spCount d L)) (j : Fin d) (x y : Fin (2 * (d * L)))
    (hact : x.val < sharpLegLen hL s j - 1) :
    Within (sharpPosSpiderGraph d L hd hL) (2 * (d * L) - y.val)
      (ofSharpVert (.inr (.uLeg s j x y))) (ofSharpVert (.inl none)) := by
  have hM : 2 ≤ d * L := by have := Nat.mul_le_mul hd hL; omega
  have hy := y.isLt
  have hup := within_sharpULeg_up hd hL s j x hact (2 * (d * L) - 1 - y.val) y.val (by omega)
  have heq1 : (⟨y.val, by omega⟩ : Fin (2 * (d * L))) = y := Fin.ext rfl
  have heq2 : (⟨y.val + (2 * (d * L) - 1 - y.val), by omega⟩ : Fin (2 * (d * L))) =
      ⟨2 * (d * L) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [heq1, heq2] at hup
  have hlast := within_stepB ((sharpPosSpiderGraph d L hd hL).symmetric _ _
    (sharpAdj_touch hd hL (ax := none) (Or.inr (Or.inr ⟨s, j, x, hact, rfl⟩))))
  have htot := within_join hup hlast
  have hlen : 2 * (d * L) - 1 - y.val + 1 = 2 * (d * L) - y.val := by omega
  rw [hlen] at htot
  exact htot

private theorem within_sharpHLeg_to_apexW {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (s : Fin (spCount d L)) (j : Fin d) (x : Fin (2 * (d * L)))
    (hact : x.val < sharpLegLen hL s j - 1) :
    Within (sharpPosSpiderGraph d L hd hL) (2 * (d * L) + 1)
      (ofSharpVert (.inr (.hLeg s j x))) (ofSharpVert (.inl none)) := by
  have hM : 2 ≤ d * L := by have := Nat.mul_le_mul hd hL; omega
  have hgp : sharpParent hL (.uLeg s j x ⟨0, by omega⟩) = some (.hLeg s j x) := by
    dsimp [sharpParent]; rw [if_pos hact]
  have h1 := within_stepB ((sharpPosSpiderGraph d L hd hL).symmetric _ _ (sharpAdj_parent hd hL hgp))
  have h2 := within_sharpULeg_to_apexW hd hL s j x ⟨0, by omega⟩ hact
  have htot := within_join h1 h2
  have hlen : 1 + (2 * (d * L) - 0) = 2 * (d * L) + 1 := by omega
  rw [hlen] at htot
  exact htot

private theorem within_sharpHLeg_to_center {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (s : Fin (spCount d L)) (j : Fin d) :
    ∀ (x : Nat) (hx : x < sharpLegLen hL s j - 1),
      have hleg := sharpLegLen_bounds hd hL s j
      Within (sharpPosSpiderGraph d L hd hL) (x + 1)
        (ofSharpVert (.inr (.hLeg s j ⟨x, by omega⟩))) (ofSharpVert (.inr (.spiderCenter s)))
  | 0, hx => by
    have hleg := sharpLegLen_bounds hd hL s j
    have hgp : sharpParent hL (.hLeg s j ⟨0, by omega⟩) = some (.spiderCenter s) := by
      dsimp [sharpParent]; rw [if_pos hx]
    exact within_stepB (sharpAdj_parent hd hL hgp)
  | x + 1, hx => by
    have hleg := sharpLegLen_bounds hd hL s j
    have hgp : sharpParent hL (.hLeg s j ⟨x + 1, by omega⟩) =
        some (.hLeg s j ⟨x, by omega⟩) := by
      dsimp [sharpParent]; rw [if_pos hx]
    have h1 := within_stepB (sharpAdj_parent hd hL hgp)
    have h2 := within_sharpHLeg_to_center hd hL s j x (by omega)
    simpa [Nat.add_comm 1 (x + 1)] using within_join h1 h2

private theorem within_sharpHRay_up {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L) (j : Fin d) :
    ∀ (r a : Nat) (hra : a + r < d * L),
      Within (sharpPosSpiderGraph d L hd hL) r
        (ofSharpVert (.inr (.hRay j ⟨a, by omega⟩)))
        (ofSharpVert (.inr (.hRay j ⟨a + r, hra⟩)))
  | 0, _, _ => rfl
  | r + 1, a, hra => by
    have prev := within_sharpHRay_up hd hL j r a (by omega)
    have hgp : sharpParent hL (.hRay j ⟨a + r + 1, hra⟩) =
        some (.hRay j ⟨a + r, by omega⟩) := rfl
    have h1 := within_stepB ((sharpPosSpiderGraph d L hd hL).symmetric _ _ (sharpAdj_parent hd hL hgp))
    simpa [Nat.add_assoc] using within_join prev h1

private theorem within_sharpH_to_hRay {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (j : Fin d) (x : Fin (d * L)) :
    Within (sharpPosSpiderGraph d L hd hL) (x.val + 1)
      (ofSharpVert (.inl (some j))) (ofSharpVert (.inr (.hRay j x))) := by
  have hM : 2 ≤ d * L := by have := Nat.mul_le_mul hd hL; omega
  have h0 := within_stepB (sharpAdj_touch hd hL (ax := some j) (Or.inr (Or.inl rfl)))
  have hup := within_sharpHRay_up hd hL j x.val 0 (by have := x.isLt; omega)
  have heq : (⟨0 + x.val, by have := x.isLt; omega⟩ : Fin (d * L)) = x := Fin.ext (by dsimp; omega)
  rw [heq] at hup
  simpa [Nat.add_comm] using within_join h0 hup

private theorem within_sharpCenter_hRay_exact {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (s : Fin (spCount d L)) (j : Fin d) :
    have hr := spR_bounds hd hL s j
    Within (sharpPosSpiderGraph d L hd hL) (2 * (d * L))
      (ofSharpVert (.inr (.spiderCenter s)))
      (ofSharpVert (.inr (.hRay j ⟨spR hL s j - 1, by omega⟩))) := by
  have hM : 2 ≤ d * L := by have := Nat.mul_le_mul hd hL; omega
  have hr := spR_bounds hd hL s j
  have hleg := sharpLegLen_bounds hd hL s j
  have h1 := within_symmB (within_sharpHLeg_to_center hd hL s j (sharpLegLen hL s j - 2) (by omega))
  have h2 := within_stepB ((sharpPosSpiderGraph d L hd hL).symmetric _ _
    (sharpAdj_touch hd hL (ax := some j) (Or.inr (Or.inr ⟨s, rfl⟩))))
  have h3 := within_sharpH_to_hRay hd hL j ⟨spR hL s j - 1, by omega⟩
  have htot := within_join (within_join h1 h2) h3
  have hlen : (sharpLegLen hL s j - 2 + 1) + 1 + (spR hL s j - 1 + 1) = 2 * (d * L) := by
    dsimp [sharpLegLen]; omega
  rw [hlen] at htot
  exact htot

/-! ### Sharp Exact-Sum Spider Samples: Realizability & Pairwise Ball-Incompatibility -/

/-- Sample `sharpSample s` on `sharpPosSpiderGraph d L`:
    positive set `{hRay j (spR s j - 1) | j ∈ Fin d}` and single negative vertex `{apexW}`! -/
def sharpSample {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L) (s : Fin (spCount d L)) :
    Sample (sharpVertCount d L) where
  pos := fun v => ∃ (j : Fin d),
    have hr := spR_bounds hd hL s j
    v = ofSharpVert (.inr (.hRay j ⟨spR hL s j - 1, by omega⟩))
  neg := fun v => v = ofSharpVert (.inl none)
  disjoint := by
    intro v ⟨⟨j, hv⟩, hneg⟩
    rw [hv] at hneg
    have := congrArg toSharpVert hneg
    simp at this

theorem sharpSample_realizable {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (s : Fin (spCount d L)) :
    Realizable (sharpPosSpiderGraph d L hd hL) (sharpSample hd hL s) := by
  let G := sharpPosSpiderGraph d L hd hL
  let c := ofSharpVert (d := d) (L := L) (.inr (.spiderCenter s))
  let R : Int := Int.ofNat (2 * (d * L))
  refine ⟨Ball G c R, ⟨c, R, fun _ => Iff.rfl⟩, ?_, ?_⟩
  · intro v ⟨j, hv⟩
    subst hv
    exact ⟨Int.natCast_nonneg _, within_sharpCenter_hRay_exact hd hL s j⟩
  · intro v hneg ⟨_, hw⟩
    subst hneg
    have hphi := phi_le_withinB (fun u => sharpPhiFromW hL (toSharpVert u))
      (sharpPhiFromW_lip hd hL) (2 * (d * L)) (ofSharpVert (.inl none)) c
      (within_symmB (by simpa [R] using hw))
    dsimp [c] at hphi
    rw [toSharpVert_ofSharpVert, toSharpVert_ofSharpVert] at hphi
    dsimp [sharpPhiFromW] at hphi
    omega

theorem sharpSample_incompat {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (s₁ s₂ : Fin (spCount d L)) (hne : s₁ ≠ s₂)
    (B : VertexSet (sharpVertCount d L)) (hB : IsBall (sharpPosSpiderGraph d L hd hL) B)
    (h1 : Realizes B (sharpSample hd hL s₁)) (h2 : Realizes B (sharpSample hd hL s₂)) : False := by
  have hM : 2 ≤ d * L := by have := Nat.mul_le_mul hd hL; omega
  let G := sharpPosSpiderGraph d L hd hL
  obtain ⟨c, r, hBeq⟩ := hB
  have hpos_mem : ∀ (j : Fin d),
      have hr1 := spR_bounds hd hL s₁ j
      have hr2 := spR_bounds hd hL s₂ j
      Ball G c r (ofSharpVert (.inr (.hRay j ⟨spR hL s₁ j - 1, by omega⟩))) ∧
      Ball G c r (ofSharpVert (.inr (.hRay j ⟨spR hL s₂ j - 1, by omega⟩))) := by
    intro j
    exact ⟨(hBeq _).mp (h1.1 _ ⟨j, rfl⟩), (hBeq _).mp (h2.1 _ ⟨j, rfl⟩)⟩
  have h0_mem := (hpos_mem ⟨0, by omega⟩).1
  have hr_nonneg : 0 ≤ r := h0_mem.1
  let rad := r.toNat
  -- `apexW` is NOT in `Ball G c r`, so any walk from `c` to `apexW` of length `D` forces `rad < D`.
  have hnoW : ∀ D : Nat, Within G D c (ofSharpVert (.inl none)) → rad < D := by
    intro D hwD
    apply Classical.byContradiction
    intro hge
    have hwR : Within G rad c (ofSharpVert (.inl none)) := within_mono hwD (by omega)
    exact h1.2 _ rfl ((hBeq _).mpr ⟨hr_nonneg, hwR⟩)
  -- For every `j : Fin d`, pick `otherFin j ≠ j` (exists since `2 ≤ d`).
  let otherFin (k : Fin d) : Fin d :=
    if k.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have otherFin_ne : ∀ k : Fin d, otherFin k ≠ k := by
    intro k h
    have hv := congrArg Fin.val h
    dsimp [otherFin] at hv
    by_cases hk0 : k.val = 0
    · rw [if_pos hk0] at hv; dsimp at hv; omega
    · rw [if_neg hk0] at hv; dsimp at hv; omega
  -- Let `q j := max (spR s₁ j) (spR s₂ j)`.
  let q (j : Fin d) : Nat := max (spR hL s₁ j) (spR hL s₂ j)
  have hq_bounds : ∀ j : Fin d, 1 ≤ q j ∧ q j ≤ d * L - 1 := by
    intro j
    have hr1 := spR_bounds hd hL s₁ j
    have hr2 := spR_bounds hd hL s₂ j
    dsimp [q]; omega
  have hrad_fromY : ∀ j : Fin d, sharpPhiFromY hL j (q j) (toSharpVert c) ≤ rad := by
    intro j
    have hq1 := (hq_bounds j).1
    have hqM := (hq_bounds j).2
    have hreach : Within G rad c (ofSharpVert (.inr (.hRay j ⟨q j - 1, by omega⟩))) := by
      have hm := hpos_mem j
      by_cases hle : spR hL s₁ j ≤ spR hL s₂ j
      · have hqeq : q j = spR hL s₂ j := Nat.max_eq_right hle
        have hfeq : (⟨q j - 1, by omega⟩ : Fin (d * L)) = ⟨spR hL s₂ j - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hfeq]; exact hm.2.2
      · have hqeq : q j = spR hL s₁ j := Nat.max_eq_left (by omega)
        have hfeq : (⟨q j - 1, by omega⟩ : Fin (d * L)) = ⟨spR hL s₁ j - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hfeq]; exact hm.1.2
    have hphi := phi_le_withinB (fun u => sharpPhiFromY hL j (q j) (toSharpVert u))
      (sharpPhiFromY_lip hd hL j (q j) hq1) rad
      (ofSharpVert (.inr (.hRay j ⟨q j - 1, by omega⟩))) c (within_symmB hreach)
    dsimp only at hphi
    rw [toSharpVert_ofSharpVert] at hphi
    have hzero : sharpPhiFromY hL j (q j) (.inr (.hRay j ⟨q j - 1, by omega⟩)) = 0 := by
      dsimp [sharpPhiFromY]; rw [if_pos rfl, if_pos (by omega)]; omega
    rw [hzero] at hphi
    omega
  -- Core contradiction: `∑_j q j ≤ d * L` is impossible when `s₁ ≠ s₂`.
  have no_sum_le : ¬ (((List.finRange d).map q).sum ≤ d * L) := by
    intro hsum_le
    have hle1 : ∀ j ∈ List.finRange d, spR hL s₁ j ≤ q j := fun j _ => Nat.le_max_left _ _
    have hle2 : ∀ j ∈ List.finRange d, spR hL s₂ j ≤ q j := fun j _ => Nat.le_max_right _ _
    have hsum1_le := sum_map_leB (List.finRange d) (spR hL s₁) q hle1
    rw [spR_sum hd hL s₁] at hsum1_le
    have hsum_eq : ((List.finRange d).map q).sum = d * L := by omega
    have heq1 := sum_le_eq_imp_all_eqB (List.finRange d) (spR hL s₁) q hle1
      (by rw [spR_sum hd hL s₁, hsum_eq])
    have heq2 := sum_le_eq_imp_all_eqB (List.finRange d) (spR hL s₂) q hle2
      (by rw [spR_sum hd hL s₂, hsum_eq])
    have hs_eq : s₁ = s₂ := spR_eq_imp_eq hL fun j => by
      rw [heq1 j (List.mem_finRange j), ← heq2 j (List.mem_finRange j)]
    exact hne hs_eq
  -- Shifted-domination contradiction: if `q k ≤ spR sStar k + δ` and `∀ j ≠ k, q j + δ ≤ spR sStar j`,
  -- then `∑_j q j ≤ ∑_j spR sStar j = d * L`, contradiction!
  have no_dom_shift : ∀ (sStar : Fin (spCount d L)) (k : Fin d) (δ : Nat),
      q k ≤ spR hL sStar k + δ →
      (∀ j : Fin d, j ≠ k → q j + δ ≤ spR hL sStar j) → False := by
    intro sStar k δ hk hall
    let j₁ := otherFin k
    have hkj₁ : k ≠ j₁ := (otherFin_ne k).symm
    have hj₁_le : q j₁ + δ ≤ spR hL sStar j₁ := hall j₁ (otherFin_ne k)
    let g (j : Fin d) : Nat :=
      if j = k then spR hL sStar j + δ
      else if j = j₁ then spR hL sStar j - δ
      else spR hL sStar j
    have hq_le_g : ∀ j ∈ List.finRange d, q j ≤ g j := by
      intro j _
      dsimp [g]
      by_cases hjk : j = k
      · subst hjk; rw [if_pos rfl]; exact hk
      · rw [if_neg hjk]
        have hj := hall j hjk
        by_cases hjj₁ : j = j₁
        · subst hjj₁; rw [if_pos rfl]; omega
        · rw [if_neg hjj₁]; omega
    have hsum_qg := sum_map_leB (List.finRange d) q g hq_le_g
    have hsum_g : ((List.finRange d).map g).sum = ((List.finRange d).map (spR hL sStar)).sum :=
      sum_swap_shiftB (List.finRange d) (finRange_nodupB d) (spR hL sStar) k j₁ δ
        (List.mem_finRange k) (List.mem_finRange j₁) hkj₁ (by omega)
    rw [spR_sum hd hL sStar] at hsum_g
    exact no_sum_le (by omega)
  -- Helper for isolated vertices (contradicts reaching `hRay 0 ...`).
  have no_isolated : (∀ w : Fin (sharpVertCount d L), ¬ G.adj c w) →
      (∀ (j : Fin d) (x : Fin (d * L)), toSharpVert c ≠ .inr (.hRay j x)) → False := by
    intro hiso hne_ray
    have hreach_eq : ∀ r0 : Nat, ∀ v : Fin (sharpVertCount d L), Within G r0 c v → v = c := by
      intro r0
      induction r0 with
      | zero => intro v h; exact h.symm
      | succ r0 ih =>
        intro v h
        rcases h with h | ⟨z, hcz, _⟩
        · exact ih v h
        · exact False.elim (hiso z hcz)
    have hray_eq := hreach_eq rad _ h0_mem.2
    have := congrArg toSharpVert hray_eq
    rw [toSharpVert_ofSharpVert] at this
    exact hne_ray _ _ this.symm
  -- Case split on `toSharpVert c`:
  cases hc : toSharpVert c with
  | inl ax =>
    have hc_eq : c = ofSharpVert (.inl ax) := by rw [← ofSharpVert_toSharpVert c, hc]
    cases ax with
    | none =>
      have hrad_lt : rad < 0 := hnoW 0 (by rw [hc_eq]; rfl)
      omega
    | some k =>
      have hrad_lt : rad < d * L + 1 := hnoW (d * L + 1) (hc_eq ▸ within_sharpH_to_apexW hd hL k)
      let j := otherFin k
      have hkj : k ≠ j := (otherFin_ne k).symm
      have hy := hrad_fromY j
      rw [hc] at hy
      dsimp [sharpPhiFromY, sharpPhiFromApex] at hy
      rw [if_neg hkj] at hy
      have hq1 := (hq_bounds j).1
      omega
  | inr tv =>
    have hc_eq : c = ofSharpVert (.inr tv) := by rw [← ofSharpVert_toSharpVert c, hc]
    cases tv with
    | rootAnchor =>
      refine no_isolated (fun w hadj => ?_) (fun _ _ h => by rw [hc] at h; cases h)
      dsimp [G, sharpPosSpiderGraph] at hadj
      rw [hc] at hadj
      cases hw : toSharpVert w with
      | inl ax =>
        rw [hw] at hadj
        cases ax with
        | none => rcases hadj with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
        | some _ => rcases hadj with h | h | ⟨_, h⟩ <;> cases h
      | inr tv₂ =>
        rw [hw] at hadj
        rcases hadj with hp | hp
        · cases hp
        · cases tv₂ with
          | rootAnchor => cases hp
          | hwLeg _ _ => dsimp [sharpParent] at hp; split at hp <;> cases hp
          | hRay _ _ => dsimp [sharpParent] at hp; split at hp <;> cases hp
          | spiderCenter _ => cases hp
          | wLeg _ _ => dsimp [sharpParent] at hp; split at hp <;> cases hp
          | hLeg _ _ _ => dsimp [sharpParent] at hp; split at hp; (split at hp <;> cases hp); cases hp
          | uLeg _ _ _ _ => dsimp [sharpParent] at hp; split at hp; (split at hp <;> cases hp); cases hp
    | hwLeg k x =>
      have hrad_lt : rad < x.val + 1 :=
        hnoW (x.val + 1) (hc_eq ▸ within_sharpHwLeg_down hd hL k x.val x.isLt)
      let j := otherFin k
      have hkj : k ≠ j := (otherFin_ne k).symm
      have hy := hrad_fromY j
      rw [hc] at hy
      dsimp [sharpPhiFromY, sharpPhiFromApex] at hy
      rw [if_neg hkj] at hy
      have hq1 := (hq_bounds j).1
      omega
    | hRay k x =>
      have w1 := within_symmB (within_sharpH_to_hRay hd hL k x)
      have w2 := within_sharpH_to_apexW hd hL k
      have hrad_lt : rad < (x.val + 1) + (d * L + 1) :=
        hnoW _ (hc_eq ▸ within_join w1 w2)
      let j := otherFin k
      have hkj : k ≠ j := (otherFin_ne k).symm
      have hy := hrad_fromY j
      rw [hc] at hy
      dsimp [sharpPhiFromY] at hy
      rw [if_neg hkj] at hy
      have hq1 := (hq_bounds j).1
      omega
    | spiderCenter sStar =>
      have hrad_lt : rad < 2 * (d * L) + 1 :=
        hnoW (2 * (d * L) + 1) (hc_eq ▸ within_sharpCenter_to_apexW hd hL sStar)
      refine no_dom_shift sStar ⟨0, by omega⟩ 0 ?_ (fun j _ => ?_)
      · have hy := hrad_fromY ⟨0, by omega⟩
        rw [hc] at hy
        dsimp [sharpPhiFromY, sharpPhiFromApex, sharpLegLen] at hy
        have hr := spR_bounds hd hL sStar ⟨0, by omega⟩
        omega
      · have hy := hrad_fromY j
        rw [hc] at hy
        dsimp [sharpPhiFromY, sharpPhiFromApex, sharpLegLen] at hy
        have hr := spR_bounds hd hL sStar j
        omega
    | wLeg sStar y =>
      have hy_lt := y.isLt
      have hrad_lt : rad < 2 * (d * L) - y.val :=
        hnoW (2 * (d * L) - y.val) (hc_eq ▸ within_sharpWLeg_to_apexW hd hL sStar y)
      refine no_dom_shift sStar ⟨0, by omega⟩ 0 ?_ (fun j _ => ?_)
      · have hy := hrad_fromY ⟨0, by omega⟩
        rw [hc] at hy
        dsimp [sharpPhiFromY, sharpPhiFromApex, capMinB, sharpLegLen] at hy
        have hr := spR_bounds hd hL sStar ⟨0, by omega⟩
        split at hy <;> omega
      · have hy := hrad_fromY j
        rw [hc] at hy
        dsimp [sharpPhiFromY, sharpPhiFromApex, capMinB, sharpLegLen] at hy
        have hr := spR_bounds hd hL sStar j
        split at hy <;> omega
    | hLeg sStar k x =>
      by_cases hact : x.val < sharpLegLen hL sStar k - 1
      · have hrad_lt : rad < 2 * (d * L) + 1 :=
          hnoW (2 * (d * L) + 1) (hc_eq ▸ within_sharpHLeg_to_apexW hd hL sStar k x hact)
        refine no_dom_shift sStar k (x.val + 1) ?_ (fun j hjk => ?_)
        · have hy := hrad_fromY k
          rw [hc] at hy
          dsimp [sharpPhiFromY, sharpPhiFromApex] at hy
          rw [if_pos hact, if_pos rfl] at hy
          dsimp [sharpLegLen] at hy
          have hr := spR_bounds hd hL sStar k
          omega
        · have hy := hrad_fromY j
          rw [hc] at hy
          dsimp [sharpPhiFromY, sharpPhiFromApex] at hy
          rw [if_pos hact, if_neg (Ne.symm hjk)] at hy
          dsimp [capMinB, sharpLegLen] at hy
          have hr_j := spR_bounds hd hL sStar j
          have hr_k := spR_bounds hd hL sStar k
          split at hy <;> omega
      · -- Inactive `hLeg` vertex is isolated in `G`.
        refine no_isolated (fun w hadj => ?_) (fun _ _ h => by rw [hc] at h; cases h)
        dsimp [G, sharpPosSpiderGraph] at hadj
        rw [hc] at hadj
        cases hw : toSharpVert w with
        | inl ax =>
          rw [hw] at hadj
          cases ax with
          | none => rcases hadj with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
          | some j₁ =>
            rcases hadj with h | h | ⟨s₁', h⟩
            · cases h
            · cases h
            · injection h with hs hj hx
              subst hs; subst hj
              have hleg := sharpLegLen_bounds hd hL sStar k
              have hxv : x.val = sharpLegLen hL sStar k - 2 := congrArg Fin.val hx
              omega
        | inr tv₂ =>
          rw [hw] at hadj
          rcases hadj with hp | hp
          · dsimp [sharpParent] at hp; rw [if_neg hact] at hp; cases hp
          · cases tv₂ with
            | rootAnchor => cases hp
            | hwLeg _ _ => dsimp [sharpParent] at hp; split at hp <;> cases hp
            | hRay _ _ => dsimp [sharpParent] at hp; split at hp <;> cases hp
            | spiderCenter _ => cases hp
            | wLeg _ _ => dsimp [sharpParent] at hp; split at hp <;> cases hp
            | hLeg s' j' x' =>
              dsimp [sharpParent] at hp
              split at hp
              · next hact' =>
                split at hp
                · cases hp
                · injection hp with e; injection e with hs hj hx
                  subst hs; subst hj
                  have hxv : x'.val - 1 = x.val := congrArg Fin.val hx
                  omega
              · cases hp
            | uLeg s' j' x' y' =>
              dsimp [sharpParent] at hp
              split at hp
              · next hact' =>
                split at hp
                · injection hp with e; injection e with hs hj hx
                  subst hs; subst hj; subst hx
                  exact hact hact'
                · cases hp
              · cases hp
    | uLeg sStar k x y =>
      by_cases hact : x.val < sharpLegLen hL sStar k - 1
      · have hy_lt := y.isLt
        have hrad_lt : rad < 2 * (d * L) - y.val :=
          hnoW (2 * (d * L) - y.val) (hc_eq ▸ within_sharpULeg_to_apexW hd hL sStar k x y hact)
        refine no_dom_shift sStar k (x.val + 1) ?_ (fun j hjk => ?_)
        · have hy := hrad_fromY k
          rw [hc] at hy
          dsimp [sharpPhiFromY, sharpPhiFromApex] at hy
          rw [if_pos hact, if_pos rfl] at hy
          dsimp [capMinB, sharpLegLen] at hy
          have hr := spR_bounds hd hL sStar k
          split at hy <;> omega
        · have hy := hrad_fromY j
          rw [hc] at hy
          dsimp [sharpPhiFromY, sharpPhiFromApex] at hy
          rw [if_pos hact, if_neg (Ne.symm hjk)] at hy
          dsimp [capMinB, sharpLegLen] at hy
          have hr_j := spR_bounds hd hL sStar j
          have hr_k := spR_bounds hd hL sStar k
          split at hy <;> split at hy <;> omega
      · -- Inactive `uLeg` vertex is isolated in `G`.
        refine no_isolated (fun w hadj => ?_) (fun _ _ h => by rw [hc] at h; cases h)
        dsimp [G, sharpPosSpiderGraph] at hadj
        rw [hc] at hadj
        cases hw : toSharpVert w with
        | inl ax =>
          rw [hw] at hadj
          cases ax with
          | none =>
            rcases hadj with ⟨_, h⟩ | ⟨_, h⟩ | ⟨s', j', x', hact', h⟩
            · cases h
            · cases h
            · injection h with hs hj hx _
              subst hs; subst hj; subst hx
              exact hact hact'
          | some _ => rcases hadj with h | h | ⟨_, h⟩ <;> cases h
        | inr tv₂ =>
          rw [hw] at hadj
          rcases hadj with hp | hp
          · dsimp [sharpParent] at hp; rw [if_neg hact] at hp; cases hp
          · cases tv₂ with
            | rootAnchor => cases hp
            | hwLeg _ _ => dsimp [sharpParent] at hp; split at hp <;> cases hp
            | hRay _ _ => dsimp [sharpParent] at hp; split at hp <;> cases hp
            | spiderCenter _ => cases hp
            | wLeg _ _ => dsimp [sharpParent] at hp; split at hp <;> cases hp
            | hLeg _ _ _ => dsimp [sharpParent] at hp; split at hp; (split at hp <;> cases hp); cases hp
            | uLeg s' j' x' y' =>
              dsimp [sharpParent] at hp
              split at hp
              · next hact' =>
                split at hp
                · cases hp
                · injection hp with e; injection e with hs hj hx _
                  subst hs; subst hj; subst hx
                  exact hact hact'
              · cases hp

/-- **Sharp Linear `k_pos ≥ t - 3` Positive-Witness Lower Bound for Proper Compression**:
    For EVERY treewidth `t ≥ 4` and EVERY bit budget `b : Nat` (arbitrarily large!), there exists
    a nonempty graph `G` with `TreewidthAtMost G t` admitting NO proper sample compression scheme
    with `kPos + 4 ≤ t` positive witnesses (forcing `kPos ≥ t - 3`), regardless of how large the
    total point budget `k : Nat` or negative-witness budget is. -/
theorem proper_pos_points_sharp_linear_lower_bound (t b : Nat) (ht : 4 ≤ t) :
    ∃ (n : Nat) (G : Graph n),
      1 ≤ n ∧ TreewidthAtMost G t ∧
      ∀ (k kPos : Nat), kPos + 4 ≤ t →
        ¬ ∃ C : ProperCompression n G k b, PosPointsAtMost C kPos := by
  let d := t - 2
  have hd : 2 ≤ d := by omega
  have hd2 : d + 2 = t := by omega
  let C_const := 2 * (d - 1) * ((d * d) ^ (d - 2)) * (2 ^ (b + 1))
  let L := C_const + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  let n := sharpVertCount d L
  let G := sharpPosSpiderGraph d L hd hL
  refine ⟨n, G, sharpVertCount_pos d L, hd2 ▸ sharpPosSpiderGraph_treewidth d L hd hL, ?_⟩
  intro k kPos hkPos
  have hk_le : kPos ≤ d - 2 := by omega
  let P_list : List (Fin n) :=
    (List.finRange d).flatMap fun j =>
      (List.finRange (d * L)).map fun x => ofSharpVert (.inr (.hRay j x))
  let N_list : List (Fin n) := [ofSharpVert (.inl none)]
  apply no_proper_pos_compression_of_incompat (k := k) (b := b) (kPos := kPos)
    P_list N_list (sharpSample hd hL)
  · exact sharpSample_realizable hd hL
  · intro s v ⟨j, hv⟩; subst hv
    dsimp [P_list]
    rw [List.mem_flatMap]
    exact ⟨j, List.mem_finRange j, List.mem_map_of_mem (List.mem_finRange _)⟩
  · intro s v hneg; subst hneg
    exact List.mem_cons_self
  · exact sharpSample_incompat hd hL
  · have hN_len : N_list.length = 1 := rfl
    have hP_len : P_list.length = (d * d) * L := by
      dsimp [P_list]
      rw [flatMap_length_eq_sum,
          sum_map_constB _ _ (d * L) (fun _ _ => by simp),
          List.length_finRange, Nat.mul_assoc]
    have hP_pos : 1 ≤ (d * d) * L := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hL
    have hmaxP : max 1 P_list.length = (d * d) * L := by rw [hP_len]; omega
    rw [hN_len, hmaxP, spCount_eq]
    have hmul_pow : ∀ (a u r : Nat), (a * u) ^ r = (a ^ r) * (u ^ r) := by
      intro a u r
      induction r with
      | zero => simp
      | succ r ih =>
        simp only [Nat.pow_succ, ih]
        rw [← Nat.mul_assoc, Nat.mul_assoc (a ^ r) (u ^ r) a,
            Nat.mul_comm (u ^ r) a, ← Nat.mul_assoc (a ^ r) a (u ^ r),
            Nat.mul_assoc ((a ^ r) * a) (u ^ r) u]
    have hcap : 2 ^ 1 * (kPos + 1) * (((d * d) * L) ^ kPos) * 2 ^ (b + 1) ≤
        C_const * (L ^ (d - 2)) := by
      have hk1 : kPos + 1 ≤ d - 1 := by omega
      have hpow_le : ((d * d) * L) ^ kPos ≤ ((d * d) * L) ^ (d - 2) :=
        pow_mono_expB hP_pos hk_le
      calc
        2 ^ 1 * (kPos + 1) * (((d * d) * L) ^ kPos) * 2 ^ (b + 1)
          ≤ 2 * (d - 1) * (((d * d) * L) ^ (d - 2)) * 2 ^ (b + 1) := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hk1) hpow_le)
        _ = 2 * (d - 1) * (((d * d) ^ (d - 2)) * (L ^ (d - 2))) * 2 ^ (b + 1) := by
            rw [hmul_pow]
        _ = C_const * (L ^ (d - 2)) := by
            dsimp [C_const]
            rw [← Nat.mul_assoc (2 * (d - 1)) ((d * d) ^ (d - 2)) (L ^ (d - 2)),
                Nat.mul_assoc (2 * (d - 1) * ((d * d) ^ (d - 2))) (L ^ (d - 2)) (2 ^ (b + 1)),
                Nat.mul_comm (L ^ (d - 2)) (2 ^ (b + 1)),
                ← Nat.mul_assoc]
    have hLd2_pos : 1 ≤ L ^ (d - 2) := by
      have := pow_mono_baseB hL (d - 2); simpa using this
    have hstrict : C_const * (L ^ (d - 2)) < L ^ (d - 1) := by
      have hpow_split : L ^ (d - 1) = L * (L ^ (d - 2)) := by
        have hd1 : d - 1 = (d - 2) + 1 := by omega
        rw [hd1, Nat.pow_succ, Nat.mul_comm]
      have hL_split : L * (L ^ (d - 2)) = C_const * (L ^ (d - 2)) + L ^ (d - 2) := by
        dsimp [L]; rw [Nat.add_mul, Nat.one_mul]
      rw [hpow_split, hL_split]
      omega
    exact Nat.lt_of_le_of_lt hcap hstrict

end SharpPosSpider

/-! ## Section 3: Combined `2t - 6` Split Positive+Negative Budget Lower Bound -/

section CombinedTwoTLowerBound

/-- **Combined `2t - 6` Split Positive+Negative Budget Lower Bound**:
    For every treewidth `t ≥ 4` and every auxiliary bit budget `b : Nat`, there exists a
    finite nonempty graph `G` (the disjoint union `G_neg ⊔ G_pos`) with `TreewidthAtMost G t`
    such that EVERY proper compression scheme `C : ProperCompression n G k b` with
    `PosPointsAtMost C kPos` and `NegPointsAtMost C kNeg` satisfies simultaneously:
    - `t ≤ kNeg + 3` (`kNeg ≥ t - 3`),
    - `t ≤ kPos + 3` (`kPos ≥ t - 3`), and therefore
    - `2 * t ≤ kPos + kNeg + 6` (nearly `2×` the VC-dimension `t + 1`). -/
theorem proper_split_budget_two_t_lower_bound (t b : Nat) (ht : 4 ≤ t) :
    ∃ (n : Nat) (G : Graph n),
      1 ≤ n ∧ TreewidthAtMost G t ∧
      ∀ (k kPos kNeg : Nat),
        (∃ C : ProperCompression n G k b, PosPointsAtMost C kPos ∧ NegPointsAtMost C kNeg) →
        t ≤ kNeg + 3 ∧ t ≤ kPos + 3 ∧ 2 * t ≤ kPos + kNeg + 6 := by
  obtain ⟨n₁, G₁, hn₁, htw₁, hno₁⟩ := proper_neg_points_linear_lower_bound t b ht
  obtain ⟨n₂, G₂, hn₂, htw₂, hno₂⟩ := proper_pos_points_sharp_linear_lower_bound t b ht
  refine ⟨n₁ + n₂, disjUnion G₁ G₂, by omega, disjUnion_treewidth htw₁ htw₂, ?_⟩
  intro k kPos kNeg ⟨C, hpos, hneg⟩
  obtain ⟨C₁, _, hneg₁⟩ := restrictLeft_proper hn₁ C hpos hneg
  obtain ⟨C₂, hpos₂, _⟩ := restrictRight_proper hn₂ C hpos hneg
  have hneg_lb : t ≤ kNeg + 3 := by
    apply Classical.byContradiction
    intro hlt
    exact hno₁ k kNeg (by omega) ⟨C₁, hneg₁⟩
  have hpos_lb : t ≤ kPos + 3 := by
    apply Classical.byContradiction
    intro hlt
    exact hno₂ k kPos (by omega) ⟨C₂, hpos₂⟩
  exact ⟨hneg_lb, hpos_lb, by omega⟩

/-- Corollary: for all `t ≥ 8` and any bit budget `b`, the sum of worst-case positive and
    negative witness budgets `kPos + kNeg` strictly exceeds the VC-dimension `t + 1`. -/
theorem proper_split_budget_beats_vcdim_from_8 (t b : Nat) (ht : 8 ≤ t) :
    ∃ (n : Nat) (G : Graph n),
      1 ≤ n ∧ TreewidthAtMost G t ∧
      ∀ (k kPos kNeg : Nat),
        (∃ C : ProperCompression n G k b, PosPointsAtMost C kPos ∧ NegPointsAtMost C kNeg) →
        t + 1 < kPos + kNeg := by
  obtain ⟨n, G, hn, htw, hlb⟩ := proper_split_budget_two_t_lower_bound t b (by omega)
  refine ⟨n, G, hn, htw, ?_⟩
  intro k kPos kNeg hC
  have ⟨_, _, hsum⟩ := hlb k kPos kNeg hC
  omega

end CombinedTwoTLowerBound

end Research.Compact.BridgeFrontier
