import Research.Proofs.Lead.ProperNegativeLowerBound

namespace Research.Compact.ProperPositiveLowerBound
open Lead Nested UniqueHit Tree2t Forest1 PathAdhesion Improved8 LowerBound
  ExactVCDimAndSeparation Improved7 ProperNegativeLowerBound

/-!
# Unconditional Linear `Ω(t)` Positive-Witness Lower Bound & `3/2 * t` Split-Budget Barrier
for Proper Graph-Ball Compression

This module establishes two unconditional lower bounds for proper graph-ball sample compression
on graphs of treewidth at most `t`:

1. **Unconditional Linear `Ω(t)` Positive-Witness Lower Bound**
   (`proper_pos_points_linear_lower_bound`):
   Via the **paired exact-sum apex-spider graph** `posSpiderGraph d L` of treewidth `≤ 2d + 1`,
   for every `t ≥ 5` and every auxiliary bit budget `b : Nat`, there exists a nonempty graph `G`
   with `TreewidthAtMost G t` admitting NO proper compression scheme with `2 * kPos + 5 ≤ t`
   positive witnesses (forcing `kPos ≥ (t - 3) / 2`), regardless of how large the total point
   budget `k` or negative-witness budget `kNeg` is.

2. **Combined `3/2 * t` Split Positive+Negative Budget Lower Bound**
   (`proper_split_budget_three_halves_lower_bound`):
   On the disjoint union `disjUnion G_neg G_pos` (`TreewidthAtMost (disjUnion G_neg G_pos) t`),
   for every `t ≥ 5` and every bit budget `b : Nat`, EVERY proper compression scheme `C` with
   `PosPointsAtMost C kPos` and `NegPointsAtMost C kNeg` satisfies simultaneously
   `t ≤ kNeg + 3` and `t ≤ 2 * kPos + 4`, hence `3 * t ≤ 2 * (kPos + kNeg) + 10`
   (strictly exceeding `t + 1` for all `t ≥ 13`).
-/

/-! ## Section 1: Positive-Witness Predicate & Master Pigeonhole Lemma -/

section PositiveWitnessPigeonhole

/-- A proper sample compression scheme uses at most `kPos` positive points on every realizable sample. -/
def PosPointsAtMost {n : Nat} {G : Graph n} {k b : Nat}
    (C : ProperCompression n G k b) (kPos : Nat) : Prop :=
  ∀ s, Realizable G s → setCard (C.compress s).1.pos ≤ kPos

private theorem nodup_map_injP {α β : Type} (f : α → β) (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: as, h => by
    obtain ⟨ha, htail⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_injP f hinj htail⟩
    intro hmem
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
    exact ha (hinj b a hfb ▸ hb)

private theorem nodup_append_disjointP {α : Type} {l₁ l₂ : List α}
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

private theorem nodup_flatMap_disjP {α β : Type} {xs : List α} (f : α → List β)
    (hxs : xs.Nodup) (hf : ∀ x ∈ xs, (f x).Nodup)
    (hdisj : ∀ x ∈ xs, ∀ y ∈ xs, ∀ z, z ∈ f x → z ∈ f y → x = y) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    obtain ⟨ha, htail⟩ := List.nodup_cons.mp hxs
    rw [List.flatMap_cons]
    refine nodup_append_disjointP (hf a List.mem_cons_self)
      (ih htail (fun x hx => hf x (List.mem_cons_of_mem a hx))
        (fun x hx y hy z zx zy =>
          hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) z zx zy))
      ?_
    intro z hza hzrest
    obtain ⟨b, hb, hzb⟩ := List.mem_flatMap.mp hzrest
    have eq := hdisj a List.mem_cons_self b (List.mem_cons_of_mem a hb) z hza hzb
    exact ha (eq ▸ hb)

private theorem finRange_nodupP : ∀ m : Nat, (List.finRange m).Nodup
  | 0 => List.nodup_nil
  | m + 1 => by
    rw [List.finRange_succ, List.nodup_cons]
    exact ⟨by simp [Fin.succ_ne_zero],
           nodup_map_injP Fin.succ (fun _ _ e => Fin.succ_inj.mp e) (finRange_nodupP m)⟩

private theorem sum_map_constP {α : Type} (xs : List α) (f : α → Nat) (C : Nat)
    (hf : ∀ x ∈ xs, f x = C) : (xs.map f).sum = xs.length * C := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons,
               hf a List.mem_cons_self,
               ih (fun x hx => hf x (List.mem_cons_of_mem a hx))]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem pow_mono_baseP {a b : Nat} (hab : a ≤ b) :
    ∀ r : Nat, a ^ r ≤ b ^ r
  | 0 => Nat.le_refl 1
  | r + 1 => by
    simp only [Nat.pow_succ]
    exact Nat.mul_le_mul (pow_mono_baseP hab r) hab

private theorem pow_mono_expP {L : Nat} (hL : 1 ≤ L) {a b : Nat} (hab : a ≤ b) :
    L ^ a ≤ L ^ b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    rw [Nat.pow_succ]
    exact Nat.le_trans ih (Nat.le_mul_of_pos_right _ hL)

private def allSublistsP {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (allSublistsP xs).map (x :: ·) ++ allSublistsP xs

private theorem allSublistsP_length {α : Type} :
    ∀ (xs : List α), (allSublistsP xs).length = 2 ^ xs.length
  | [] => rfl
  | _ :: xs => by
    simp only [allSublistsP, List.length_append, List.length_map, List.length_cons,
               allSublistsP_length xs, Nat.pow_succ]
    omega

private theorem filter_mem_allSublistsP {α : Type} (pred : α → Bool) :
    ∀ (xs : List α), xs.filter pred ∈ allSublistsP xs
  | [] => by simp [allSublistsP]
  | x :: xs => by
    have ih := filter_mem_allSublistsP pred xs
    by_cases h : pred x
    · simp only [List.filter_cons, h, ↓reduceIte, allSublistsP, List.mem_append, List.mem_map]
      exact Or.inl ⟨xs.filter pred, ih, rfl⟩
    · simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, allSublistsP, List.mem_append]
      exact Or.inr ih

private def sublistsLenP {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | r + 1, x :: xs => (sublistsLenP r xs).map (x :: ·) ++ sublistsLenP (r + 1) xs

private def binomP : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, r + 1 => binomP m r + binomP m (r + 1)

private theorem sublistsLenP_length {α : Type} :
    ∀ (r : Nat) (xs : List α), (sublistsLenP r xs).length = binomP xs.length r
  | 0, _ => by simp [sublistsLenP, binomP]
  | _ + 1, [] => by simp [sublistsLenP, binomP]
  | r + 1, _ :: xs => by
    simp [sublistsLenP, binomP, sublistsLenP_length r xs, sublistsLenP_length (r + 1) xs]

private theorem filter_mem_sublistsLenP {α : Type} (pred : α → Bool) :
    ∀ (xs : List α), xs.filter pred ∈ sublistsLenP (xs.filter pred).length xs
  | [] => by simp [sublistsLenP]
  | x :: xs => by
    have ih := filter_mem_sublistsLenP pred xs
    by_cases h : pred x
    · simp only [List.filter_cons, h, ↓reduceIte, List.length_cons, sublistsLenP,
                 List.mem_append, List.mem_map]
      exact Or.inl ⟨xs.filter pred, ih, rfl⟩
    · simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte]
      cases hlen : (xs.filter pred).length with
      | zero =>
        rw [List.length_eq_zero_iff.mp hlen]
        simp [sublistsLenP]
      | succ r =>
        rw [hlen] at ih
        simp only [sublistsLenP, List.mem_append]
        exact Or.inr ih

private theorem binomP_le_pow : ∀ (L r : Nat), binomP L r ≤ L ^ r
  | _, 0 => by simp [binomP]
  | 0, r + 1 => by simp [binomP]
  | L + 1, r + 1 => by
    simp only [binomP]
    have ih1 := binomP_le_pow L r
    have ih2 := binomP_le_pow L (r + 1)
    have hmono : L ^ r ≤ (L + 1) ^ r := pow_mono_baseP (by omega) r
    have h1 : binomP L r + binomP L (r + 1) ≤ (L + 1) ^ r + L * (L + 1) ^ r := by
      have h2 : L ^ (r + 1) ≤ L * (L + 1) ^ r := by
        rw [Nat.pow_succ, Nat.mul_comm]
        exact Nat.mul_le_mul_left L hmono
      omega
    have hsplit : (L + 1) ^ (r + 1) = (L + 1) ^ r + L * (L + 1) ^ r := by
      rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.add_comm, Nat.mul_comm ((L + 1) ^ r) L]
    omega

private def allBitWordsP : Nat → List (List Bool)
  | 0 => [[]]
  | d + 1 => (allBitWordsP d).map (false :: ·) ++ (allBitWordsP d).map (true :: ·)

private theorem allBitWordsP_length : ∀ d : Nat, (allBitWordsP d).length = 2 ^ d
  | 0 => rfl
  | d + 1 => by
    simp only [allBitWordsP, List.length_append, List.length_map, allBitWordsP_length d,
               Nat.pow_succ]
    omega

private theorem mem_allBitWordsP : ∀ (bs : List Bool), bs ∈ allBitWordsP bs.length
  | [] => by simp [allBitWordsP]
  | false :: bs => by
    simp only [List.length_cons, allBitWordsP, List.mem_append, List.mem_map]
    exact Or.inl ⟨bs, mem_allBitWordsP bs, rfl⟩
  | true :: bs => by
    simp only [List.length_cons, allBitWordsP, List.mem_append, List.mem_map]
    exact Or.inr ⟨bs, mem_allBitWordsP bs, rfl⟩

private def allBitListsUpToP (b : Nat) : List (List Bool) :=
  (List.range (b + 1)).flatMap allBitWordsP

private theorem mem_allBitListsUpToP {b : Nat} {bs : List Bool} (hb : bs.length ≤ b) :
    bs ∈ allBitListsUpToP b := by
  unfold allBitListsUpToP
  rw [List.mem_flatMap]
  exact ⟨bs.length, List.mem_range.mpr (by omega), mem_allBitWordsP bs⟩

private theorem allBitListsUpToP_length_le :
    ∀ b : Nat, (allBitListsUpToP b).length ≤ 2 ^ (b + 1)
  | 0 => by decide
  | b + 1 => by
    unfold allBitListsUpToP
    rw [List.range_succ, List.flatMap_append, List.length_append]
    have ih := allBitListsUpToP_length_le b
    unfold allBitListsUpToP at ih
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, allBitWordsP_length,
               Nat.pow_succ]
    omega

private def allProperPosMsgReprs {n : Nat} (Pc Nc : List (Fin n)) (kPos b : Nat) :
    List (List (Fin n) × List (Fin n) × List Bool) :=
  (allSublistsP Nc).flatMap fun N =>
    (List.range (kPos + 1)).flatMap fun rPos =>
      (sublistsLenP rPos Pc).flatMap fun P =>
        (allBitListsUpToP b).map fun bits => (P, N, bits)

private theorem allProperPosMsgReprs_length_le {n : Nat} (Pc Nc : List (Fin n)) (kPos b : Nat) :
    (allProperPosMsgReprs Pc Nc kPos b).length ≤
      (2 ^ Nc.length) * (kPos + 1) * ((max 1 Pc.length) ^ kPos) * (2 ^ (b + 1)) := by
  let M := max 1 Pc.length
  have hM1 : 1 ≤ M := Nat.le_max_left 1 Pc.length
  have hPcM : Pc.length ≤ M := Nat.le_max_right 1 Pc.length
  unfold allProperPosMsgReprs
  have h1 : (allSublistsP Nc).length = 2 ^ Nc.length := allSublistsP_length Nc
  have hrhs : (2 ^ Nc.length) * (kPos + 1) * (M ^ kPos) * (2 ^ (b + 1)) =
      (allSublistsP Nc).length * ((kPos + 1) * (M ^ kPos) * (2 ^ (b + 1))) := by
    rw [h1, ← Nat.mul_assoc, ← Nat.mul_assoc]
  change _ ≤ (2 ^ Nc.length) * (kPos + 1) * (M ^ kPos) * (2 ^ (b + 1))
  rw [hrhs]
  apply flatMap_length_le (allSublistsP Nc) _ ((kPos + 1) * (M ^ kPos) * (2 ^ (b + 1)))
  intro N _
  have h2 : (List.range (kPos + 1)).length = kPos + 1 := List.length_range
  have hrhs2 : (kPos + 1) * (M ^ kPos) * (2 ^ (b + 1)) =
      (List.range (kPos + 1)).length * ((M ^ kPos) * (2 ^ (b + 1))) := by
    rw [h2, ← Nat.mul_assoc]
  rw [hrhs2]
  apply flatMap_length_le (List.range (kPos + 1)) _ ((M ^ kPos) * (2 ^ (b + 1)))
  intro rPos hrPos
  have hr_le : rPos ≤ kPos := by have := List.mem_range.mp hrPos; omega
  refine Nat.le_trans (flatMap_length_le (sublistsLenP rPos Pc) _ (2 ^ (b + 1)) ?_) ?_
  · intro P _
    rw [List.length_map]
    exact allBitListsUpToP_length_le b
  · rw [sublistsLenP_length]
    apply Nat.mul_le_mul_right
    calc
      binomP Pc.length rPos ≤ Pc.length ^ rPos := binomP_le_pow Pc.length rPos
      _ ≤ M ^ rPos := pow_mono_baseP hPcM rPos
      _ ≤ M ^ kPos := pow_mono_expP hM1 hr_le

/-- Master pigeonhole impossibility theorem for proper positive-witness compression:
    if a family `samples : Fin S → Sample n` of realizable samples has positive supports inside
    `P_list`, negative supports inside `N_list`, and no single graph ball realizes two distinct
    samples, then whenever `(2^|N_list|) * (kPos + 1) * (max 1 |P_list|)^kPos * 2^(b+1) < S`,
    no `ProperCompression n G k b` can have `PosPointsAtMost C kPos` (for ANY `k : Nat`). -/
theorem no_proper_pos_compression_of_incompat {n k b kPos S : Nat} {G : Graph n}
    (P_list N_list : List (Fin n)) (samples : Fin S → Sample n)
    (hreal : ∀ i : Fin S, Realizable G (samples i))
    (hpos_sub : ∀ (i : Fin S) (v : Fin n), (samples i).pos v → v ∈ P_list)
    (hneg_sub : ∀ (i : Fin S) (v : Fin n), (samples i).neg v → v ∈ N_list)
    (hincompat : ∀ i j : Fin S, i ≠ j →
      ∀ B : VertexSet n, IsBall G B → Realizes B (samples i) → Realizes B (samples j) → False)
    (hcount : (2 ^ N_list.length) * (kPos + 1) * ((max 1 P_list.length) ^ kPos) * (2 ^ (b + 1)) < S) :
    ¬ ∃ C : ProperCompression n G k b, PosPointsAtMost C kPos := by
  classical
  rintro ⟨C, hpos_bound⟩
  let Pc := elems (fun v => v ∈ P_list)
  let Nc := elems (fun v => v ∈ N_list)
  have hPc_le : Pc.length ≤ P_list.length :=
    cover (nodup_elems _) (ys := P_list) (fun v hv => (mem_elems _ v).mp hv)
  have hNc_le : Nc.length ≤ N_list.length :=
    cover (nodup_elems _) (ys := N_list) (fun v hv => (mem_elems _ v).mp hv)
  let repr (i : Fin S) : List (Fin n) × List (Fin n) × List Bool :=
    let z := C.compress (samples i)
    (elems z.1.pos, elems z.1.neg, z.2)
  have hinj : ∀ i₁ i₂ : Fin S, repr i₁ = repr i₂ → i₁ = i₂ := by
    intro i₁ i₂ heq
    apply Classical.byContradiction
    intro hne
    obtain ⟨hP, hN_bits⟩ := Prod.mk.inj heq
    obtain ⟨hN, hbits⟩ := Prod.mk.inj hN_bits
    let z₁ := C.compress (samples i₁)
    let z₂ := C.compress (samples i₂)
    change elems z₁.1.pos = elems z₂.1.pos at hP
    change elems z₁.1.neg = elems z₂.1.neg at hN
    change z₁.2 = z₂.2 at hbits
    have hpos_eq : z₁.1.pos = z₂.1.pos := funext fun v => propext <| by
      rw [← mem_elems z₁.1.pos v, ← mem_elems z₂.1.pos v, hP]
    have hneg_eq : z₁.1.neg = z₂.1.neg := funext fun v => propext <| by
      rw [← mem_elems z₁.1.neg v, ← mem_elems z₂.1.neg v, hN]
    have hsample_ext : ∀ {s₁ s₂ : Sample n}, s₁.pos = s₂.pos → s₁.neg = s₂.neg → s₁ = s₂ := by
      intro ⟨p₁, n₁, _⟩ ⟨p₂, n₂, _⟩ hp hn
      dsimp at hp hn; subst hp; subst hn; rfl
    have hz_eq : z₁ = z₂ := Prod.ext (hsample_ext hpos_eq hneg_eq) hbits
    have hball : IsBall G (C.reconstruct z₁) := C.proper z₁
    have hcorr1 : Realizes (C.reconstruct z₁) (samples i₁) := C.correct (samples i₁) (hreal i₁)
    have hcorr2 : Realizes (C.reconstruct z₁) (samples i₂) := by
      rw [hz_eq]; exact C.correct (samples i₂) (hreal i₂)
    exact hincompat i₁ i₂ hne (C.reconstruct z₁) hball hcorr1 hcorr2
  have hrepr_nodup : ((List.finRange S).map repr).Nodup :=
    nodup_map_injP repr hinj (finRange_nodupP S)
  have hrepr_sub : (List.finRange S).map repr ⊆ allProperPosMsgReprs Pc Nc kPos b := by
    intro item hitem
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hitem
    have hr := hreal i
    let z := C.compress (samples i)
    have hret := C.retained (samples i) hr
    have hbts := C.bits_bound (samples i) hr
    have hpos_le : (elems z.1.pos).length ≤ kPos := hpos_bound (samples i) hr
    have hP_eq : elems z.1.pos = Pc.filter (fun v => decide (z.1.pos v)) := by
      dsimp [Pc, elems]
      rw [List.filter_filter]
      apply List.filter_congr
      intro v _
      by_cases hp : z.1.pos v
      · have hvP : v ∈ P_list := hpos_sub i v (hret.1 v hp)
        simp [hp, hvP]
      · simp [hp]
    have hN_eq : elems z.1.neg = Nc.filter (fun v => decide (z.1.neg v)) := by
      dsimp [Nc, elems]
      rw [List.filter_filter]
      apply List.filter_congr
      intro v _
      by_cases hn : z.1.neg v
      · have hvN : v ∈ N_list := hneg_sub i v (hret.2 v hn)
        simp [hn, hvN]
      · simp [hn]
    unfold allProperPosMsgReprs
    rw [List.mem_flatMap]
    refine ⟨elems z.1.neg, ?_, ?_⟩
    · rw [hN_eq]; exact filter_mem_allSublistsP _ Nc
    · rw [List.mem_flatMap]
      refine ⟨(elems z.1.pos).length, List.mem_range.mpr (by omega), ?_⟩
      rw [List.mem_flatMap]
      refine ⟨elems z.1.pos, ?_, ?_⟩
      · rw [hP_eq]; exact filter_mem_sublistsLenP _ Pc
      · rw [List.mem_map]
        exact ⟨z.2, mem_allBitListsUpToP hbts, rfl⟩
  have hcov := cover hrepr_nodup hrepr_sub
  rw [List.length_map, List.length_finRange] at hcov
  have hcap := allProperPosMsgReprs_length_le Pc Nc kPos b
  have hpowN : 2 ^ Nc.length ≤ 2 ^ N_list.length := pow_mono_expP (by decide) hNc_le
  have hmaxP : max 1 Pc.length ≤ max 1 P_list.length := by omega
  have hpowP : (max 1 Pc.length) ^ kPos ≤ (max 1 P_list.length) ^ kPos :=
    pow_mono_baseP hmaxP kPos
  have hcap2 : (allProperPosMsgReprs Pc Nc kPos b).length ≤
      (2 ^ N_list.length) * (kPos + 1) * ((max 1 P_list.length) ^ kPos) * (2 ^ (b + 1)) := by
    refine Nat.le_trans hcap ?_
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ hpowN) hpowP)
  omega

end PositiveWitnessPigeonhole

/-! ## Section 2: Paired Exact-Sum Apex-Spider Graph & Linear `Ω(t)` Positive-Witness Lower Bound -/

section PairedExactSumApexSpider

private def findIdxOfP {α : Type} [DecidableEq α] : List α → α → Nat
  | [], _ => 0
  | a :: as, x => if x = a then 0 else findIdxOfP as x + 1

private theorem findIdxOfP_lt {α : Type} [DecidableEq α] :
    ∀ {xs : List α} {x : α}, x ∈ xs → findIdxOfP xs x < xs.length
  | [], _, h => nomatch h
  | a :: as, x, h => by
    dsimp [findIdxOfP]
    by_cases hxa : x = a
    · simp [hxa]
    · rw [if_neg hxa]
      have htail : x ∈ as := (List.mem_cons.mp h).resolve_left hxa
      have ih := findIdxOfP_lt htail
      simp; omega

private theorem getElem_findIdxOfP {α : Type} [DecidableEq α] :
    ∀ {xs : List α} {x : α} (h : x ∈ xs),
      xs[findIdxOfP xs x]'(findIdxOfP_lt h) = x
  | [], _, h => nomatch h
  | a :: as, x, h => by
    by_cases hxa : x = a
    · subst hxa; simp [findIdxOfP]
    · have htail : x ∈ as := (List.mem_cons.mp h).resolve_left hxa
      have ih := getElem_findIdxOfP htail
      simp only [findIdxOfP, if_neg hxa, List.getElem_cons_succ]
      exact ih

private theorem findIdxOfP_getElem {α : Type} [DecidableEq α] :
    ∀ (xs : List α), xs.Nodup → ∀ (i : Nat) (hi : i < xs.length),
      findIdxOfP xs (xs[i]'hi) = i
  | [], _, _, hi => by simp at hi
  | a :: as, hnd, 0, _ => by simp [findIdxOfP]
  | a :: as, hnd, i + 1, hi => by
    obtain ⟨ha, htail⟩ := List.nodup_cons.mp hnd
    have hi' : i < as.length := by simp at hi; exact hi
    have hne : as[i]'hi' ≠ a := fun e => ha (e ▸ List.getElem_mem hi')
    simp only [List.getElem_cons_succ, findIdxOfP, if_neg hne]
    rw [findIdxOfP_getElem as htail i hi']

private theorem within_symmP {n : Nat} {G : Graph n} :
    ∀ {r : Nat} {u v : Fin n}, Within G r u v → Within G r v u
  | 0, _, _, rfl => rfl
  | r + 1, _, _, Or.inl h => Or.inl (within_symmP h)
  | r + 1, u, _, Or.inr ⟨x, hux, hxv⟩ => by
    have h1 := within_symmP hxv
    have h2 : Within G 1 x u := Or.inr ⟨u, G.symmetric u x hux, rfl⟩
    simpa [Nat.add_comm] using within_join h1 h2

private theorem within_stepP {n : Nat} {G : Graph n} {u v : Fin n} (h : G.adj u v) :
    Within G 1 u v :=
  Or.inr ⟨v, h, rfl⟩

private theorem phi_le_withinP {n : Nat} {G : Graph n} (f : Fin n → Nat)
    (hlip : ∀ u v, G.adj u v → f v ≤ f u + 1) :
    ∀ (d : Nat) (u v : Fin n), Within G d u v → f v ≤ f u + d
  | 0, _, _, rfl => by omega
  | d + 1, u, v, Or.inl h => by
    have := phi_le_withinP f hlip d u v h; omega
  | d + 1, u, v, Or.inr ⟨x, hux, hxv⟩ => by
    have h1 := hlip u x hux
    have h2 := phi_le_withinP f hlip d x v hxv
    omega

private theorem sum_le_eq_imp_all_eqP {α : Type} (xs : List α) (f g : α → Nat)
    (hle : ∀ x ∈ xs, f x ≤ g x) (hsum : (xs.map f).sum = (xs.map g).sum) :
    ∀ x ∈ xs, f x = g x := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons a as ih =>
    have ha := hle a List.mem_cons_self
    have htail_le : ∀ x ∈ as, f x ≤ g x := fun x hx => hle x (List.mem_cons_of_mem a hx)
    have hsum_tail_le : (as.map f).sum ≤ (as.map g).sum := by
      clear ih hsum hle ha
      induction as with
      | nil => exact Nat.le_refl 0
      | cons b bs ihb =>
        have hb := htail_le b List.mem_cons_self
        have hbs := ihb (fun x hx => htail_le x (List.mem_cons_of_mem b hx))
        simp only [List.map_cons, List.sum_cons]
        omega
    simp only [List.map_cons, List.sum_cons] at hsum
    have ha_eq : f a = g a := by omega
    have htail_eq : (as.map f).sum = (as.map g).sum := by omega
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ha_eq
    · exact ih htail_le htail_eq x hmem

/-- Pair index `j / 2 ∈ Fin d` for apex `j ∈ Fin (2 * d)`. -/
def posPairIdx {d : Nat} (j : Fin (2 * d)) : Fin d :=
  ⟨j.val / 2, by have := j.isLt; omega⟩

/-- Partner apex `j ⊕ 1 ∈ Fin (2 * d)` in the same pair as `j`. -/
def posPartner {d : Nat} (j : Fin (2 * d)) : Fin (2 * d) :=
  ⟨if j.val % 2 = 0 then j.val + 1 else j.val - 1, by have := j.isLt; split <;> omega⟩

theorem posPartner_ne {d : Nat} (j : Fin (2 * d)) : posPartner j ≠ j := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [posPartner] at hv
  split at hv <;> omega

theorem posPairIdx_partner {d : Nat} (j : Fin (2 * d)) :
    posPairIdx (posPartner j) = posPairIdx j := by
  apply Fin.ext
  dsimp [posPairIdx, posPartner]
  split <;> omega

/-- Paired exact-sum coordinate `r_j(s) = spR s (j / 2)`. -/
def posR {d L : Nat} (hL : 1 ≤ L) (s : Fin (spCount d L)) (j : Fin (2 * d)) : Nat :=
  spR hL s (posPairIdx j)

theorem posR_bounds {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (s : Fin (spCount d L)) (j : Fin (2 * d)) :
    1 ≤ posR hL s j ∧ posR hL s j ≤ d * L - 1 :=
  spR_bounds hd hL s (posPairIdx j)

/-- Leg length `2 * (d * L) - posR s j` from `spiderCenter s` to apex `h_j`. -/
def posLegLen {d L : Nat} (hL : 1 ≤ L) (s : Fin (spCount d L)) (j : Fin (2 * d)) : Nat :=
  2 * (d * L) - posR hL s j

theorem posLegLen_bounds {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (s : Fin (spCount d L)) (j : Fin (2 * d)) :
    d * L + 1 ≤ posLegLen hL s j ∧ posLegLen hL s j ≤ 2 * (d * L) - 1 := by
  have hr := posR_bounds hd hL s j
  dsimp [posLegLen]
  omega

/-- Non-apex vertices of the paired exact-sum apex-spider graph (inducing a forest after deleting
    the `2 * d` apices `{h_0, ..., h_{2d-1}}`). -/
inductive PosTreeVert (d L : Nat) where
  | baseW
  | hwLeg (j : Fin (2 * d)) (k : Fin (d * L))
  | wLeg (s : Fin (spCount d L)) (k : Fin (2 * (d * L)))
  | spiderCenter (s : Fin (spCount d L))
  | hLeg (s : Fin (spCount d L)) (j : Fin (2 * d)) (k : Fin (2 * (d * L)))
  | hRay (j : Fin (2 * d)) (x : Fin (d * L))
  deriving DecidableEq

/-- Full vertex type: `2 * d` apices (`Fin (2 * d)`) plus `PosTreeVert d L`. -/
abbrev PosVert (d L : Nat) := Sum (Fin (2 * d)) (PosTreeVert d L)

def posParent {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L) : PosTreeVert d L → Option (PosTreeVert d L)
  | .baseW => none
  | .hwLeg j k =>
    if _ : k.val = 0 then some .baseW
    else some (.hwLeg j ⟨k.val - 1, by omega⟩)
  | .wLeg s k =>
    if _ : k.val = 0 then some .baseW
    else some (.wLeg s ⟨k.val - 1, by omega⟩)
  | .spiderCenter s =>
    have hM : 2 ≤ d * L := by have := Nat.mul_le_mul hd hL; omega
    some (.wLeg s ⟨2 * (d * L) - 1, by omega⟩)
  | .hLeg s j k =>
    if _ : k.val < posLegLen hL s j - 1 then
      if _ : k.val = 0 then some (.spiderCenter s)
      else some (.hLeg s j ⟨k.val - 1, by omega⟩)
    else none
  | .hRay j x =>
    if _ : x.val = 0 then none
    else some (.hRay j ⟨x.val - 1, by omega⟩)

def posApexTouch {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L) :
    Fin (2 * d) → PosTreeVert d L → Prop
  | j, tv =>
    have hM : 2 ≤ d * L := by have := Nat.mul_le_mul hd hL; omega
    tv = .hwLeg j ⟨d * L - 1, by omega⟩ ∨
    tv = .hRay j ⟨0, by omega⟩ ∨
    ∃ s : Fin (spCount d L),
      have hleg := posLegLen_bounds hd hL s j
      tv = .hLeg s j ⟨posLegLen hL s j - 2, by omega⟩

def posDepth {d L : Nat} (hL : 1 ≤ L) : PosTreeVert d L → Nat
  | .baseW => 0
  | .hwLeg _ k => k.val + 1
  | .wLeg _ k => k.val + 1
  | .spiderCenter _ => 2 * (d * L) + 1
  | .hLeg s j k =>
    if k.val < posLegLen hL s j - 1 then 2 * (d * L) + 2 + k.val else 1
  | .hRay _ x => 1 + x.val

theorem posDepth_posParent {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L) {tv p : PosTreeVert d L}
    (hp : posParent hd hL tv = some p) : posDepth hL tv = posDepth hL p + 1 := by
  have hM : 2 ≤ d * L := by have := Nat.mul_le_mul hd hL; omega
  cases tv with
  | baseW => cases hp
  | hwLeg j k =>
    dsimp [posParent] at hp
    split at hp
    · injection hp with e; subst e; dsimp [posDepth]; omega
    · injection hp with e; subst e; dsimp [posDepth]; omega
  | wLeg s k =>
    dsimp [posParent] at hp
    split at hp
    · injection hp with e; subst e; dsimp [posDepth]; omega
    · injection hp with e; subst e; dsimp [posDepth]; omega
  | spiderCenter s =>
    dsimp [posParent] at hp
    injection hp with e; subst e; dsimp [posDepth]; omega
  | hLeg s j k =>
    dsimp [posParent] at hp
    split at hp
    · next hact =>
      split at hp
      · next hk0 =>
        injection hp with e; subst e
        dsimp [posDepth]; rw [if_pos hact]; omega
      · next hkne =>
        injection hp with e; subst e
        have hprev : k.val - 1 < posLegLen hL s j - 1 := by omega
        dsimp [posDepth]; rw [if_pos hact, if_pos hprev]; omega
    · cases hp
  | hRay j x =>
    dsimp [posParent] at hp
    split at hp
    · cases hp
    · injection hp with e; subst e; dsimp [posDepth]; omega

theorem posDepth_pos_of_ne_root {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L) {tv : PosTreeVert d L}
    (hne : tv ≠ .baseW) (hnone : posParent hd hL tv = none) : posDepth hL tv = 1 := by
  cases tv with
  | baseW => exact False.elim (hne rfl)
  | hwLeg _ _ => dsimp [posParent] at hnone; split at hnone <;> cases hnone
  | wLeg _ _ => dsimp [posParent] at hnone; split at hnone <;> cases hnone
  | spiderCenter _ => dsimp [posParent] at hnone; cases hnone
  | hLeg s j k =>
    dsimp [posParent] at hnone
    split at hnone
    · split at hnone <;> cases hnone
    · next hnact => dsimp [posDepth]; rw [if_neg hnact]
  | hRay _ x =>
    dsimp [posParent] at hnone
    split at hnone
    · next hx0 => dsimp [posDepth]; omega
    · cases hnone

def allPosTreeVerts (d L : Nat) : List (PosTreeVert d L) :=
  [.baseW] ++
  ((List.finRange (2 * d)).flatMap fun j =>
    (List.finRange (d * L)).map (PosTreeVert.hwLeg j)) ++
  ((List.finRange (spCount d L)).flatMap fun s =>
    (List.finRange (2 * (d * L))).map (PosTreeVert.wLeg s)) ++
  ((List.finRange (spCount d L)).map PosTreeVert.spiderCenter) ++
  ((List.finRange (spCount d L)).flatMap fun s =>
    (List.finRange (2 * d)).flatMap fun j =>
      (List.finRange (2 * (d * L))).map (PosTreeVert.hLeg s j)) ++
  ((List.finRange (2 * d)).flatMap fun j =>
    (List.finRange (d * L)).map (PosTreeVert.hRay j))

theorem mem_allPosTreeVerts {d L : Nat} (tv : PosTreeVert d L) : tv ∈ allPosTreeVerts d L := by
  unfold allPosTreeVerts
  cases tv with
  | baseW => simp
  | hwLeg j k =>
    simp only [List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j, List.mem_finRange j, k, List.mem_finRange k, rfl⟩))))
  | wLeg s k =>
    simp only [List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨s, List.mem_finRange s, k, List.mem_finRange k, rfl⟩)))
  | spiderCenter s =>
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inr ⟨s, List.mem_finRange s, rfl⟩))
  | hLeg s j k =>
    simp only [List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inl (Or.inr ⟨s, List.mem_finRange s, j, List.mem_finRange j, k, List.mem_finRange k, rfl⟩)
  | hRay j x =>
    simp only [List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inr ⟨j, List.mem_finRange j, x, List.mem_finRange x, rfl⟩

theorem allPosTreeVerts_nodup (d L : Nat) : (allPosTreeVerts d L).Nodup := by
  unfold allPosTreeVerts
  have nd0 : ([PosTreeVert.baseW (d := d) (L := L)]).Nodup := by simp
  have nd1 : ((List.finRange (2 * d)).flatMap fun j =>
      (List.finRange (d * L)).map (PosTreeVert.hwLeg j)).Nodup := by
    apply nodup_flatMap_disjP _ (finRange_nodupP _)
    · intro j _
      exact nodup_map_injP _ (fun _ _ e => by injection e) (finRange_nodupP _)
    · intro j₁ _ j₂ _ z h1 h2
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
      obtain ⟨_, _, e⟩ := List.mem_map.mp h2
      injection e with hj _; exact hj.symm
  have nd2 : ((List.finRange (spCount d L)).flatMap fun s =>
      (List.finRange (2 * (d * L))).map (PosTreeVert.wLeg s)).Nodup := by
    apply nodup_flatMap_disjP _ (finRange_nodupP _)
    · intro s _
      exact nodup_map_injP _ (fun _ _ e => by injection e) (finRange_nodupP _)
    · intro s₁ _ s₂ _ z h1 h2
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
      obtain ⟨_, _, e⟩ := List.mem_map.mp h2
      injection e with hs _; exact hs.symm
  have nd3 : ((List.finRange (spCount d L)).map (PosTreeVert.spiderCenter (d := d) (L := L))).Nodup :=
    nodup_map_injP _ (fun _ _ e => by injection e) (finRange_nodupP _)
  have nd4 : ((List.finRange (spCount d L)).flatMap fun s =>
      (List.finRange (2 * d)).flatMap fun j =>
        (List.finRange (2 * (d * L))).map (PosTreeVert.hLeg s j)).Nodup := by
    apply nodup_flatMap_disjP _ (finRange_nodupP _)
    · intro s _
      apply nodup_flatMap_disjP _ (finRange_nodupP _)
      · intro j _
        exact nodup_map_injP _ (fun _ _ e => by injection e) (finRange_nodupP _)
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
  have nd5 : ((List.finRange (2 * d)).flatMap fun j =>
      (List.finRange (d * L)).map (PosTreeVert.hRay (L := L) j)).Nodup := by
    apply nodup_flatMap_disjP _ (finRange_nodupP _)
    · intro j _
      exact nodup_map_injP _ (fun _ _ e => by injection e) (finRange_nodupP _)
    · intro j₁ _ j₂ _ z h1 h2
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
      obtain ⟨_, _, e⟩ := List.mem_map.mp h2
      injection e with hj _; exact hj.symm
  refine nodup_append_disjointP (nodup_append_disjointP (nodup_append_disjointP
    (nodup_append_disjointP (nodup_append_disjointP nd0 nd1 ?_) nd2 ?_) nd3 ?_) nd4 ?_) nd5 ?_
  · intro z h0 h1
    rw [List.mem_singleton] at h0; subst h0
    obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp h1
    obtain ⟨_, _, e⟩ := List.mem_map.mp hm; cases e
  · intro z h01 h2
    obtain ⟨_, _, hm2⟩ := List.mem_flatMap.mp h2
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm2
    rcases List.mem_append.mp h01 with h0 | h1
    · rw [List.mem_singleton] at h0; cases h0
    · obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp h1
      obtain ⟨_, _, e⟩ := List.mem_map.mp hm; cases e
  · intro z h012 h3
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h3
    rcases List.mem_append.mp h012 with h01 | h2
    · rcases List.mem_append.mp h01 with h0 | h1
      · rw [List.mem_singleton] at h0; cases h0
      · obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp h1
        obtain ⟨_, _, e⟩ := List.mem_map.mp hm; cases e
    · obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp h2
      obtain ⟨_, _, e⟩ := List.mem_map.mp hm; cases e
  · intro z h0123 h4
    obtain ⟨_, _, hm4⟩ := List.mem_flatMap.mp h4
    obtain ⟨_, _, hm4'⟩ := List.mem_flatMap.mp hm4
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm4'
    rcases List.mem_append.mp h0123 with h012 | h3
    · rcases List.mem_append.mp h012 with h01 | h2
      · rcases List.mem_append.mp h01 with h0 | h1
        · rw [List.mem_singleton] at h0; cases h0
        · obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp h1
          obtain ⟨_, _, e⟩ := List.mem_map.mp hm; cases e
      · obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp h2
        obtain ⟨_, _, e⟩ := List.mem_map.mp hm; cases e
    · obtain ⟨_, _, e⟩ := List.mem_map.mp h3; cases e
  · intro z h01234 h5
    obtain ⟨_, _, hm5⟩ := List.mem_flatMap.mp h5
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm5
    rcases List.mem_append.mp h01234 with h0123 | h4
    · rcases List.mem_append.mp h0123 with h012 | h3
      · rcases List.mem_append.mp h012 with h01 | h2
        · rcases List.mem_append.mp h01 with h0 | h1
          · rw [List.mem_singleton] at h0; cases h0
          · obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp h1
            obtain ⟨_, _, e⟩ := List.mem_map.mp hm; cases e
        · obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp h2
          obtain ⟨_, _, e⟩ := List.mem_map.mp hm; cases e
      · obtain ⟨_, _, e⟩ := List.mem_map.mp h3; cases e
    · obtain ⟨_, _, hm4⟩ := List.mem_flatMap.mp h4
      obtain ⟨_, _, hm4'⟩ := List.mem_flatMap.mp hm4
      obtain ⟨_, _, e⟩ := List.mem_map.mp hm4'; cases e

def allPosVerts (d L : Nat) : List (PosVert d L) :=
  ((List.finRange (2 * d)).map Sum.inl) ++ ((allPosTreeVerts d L).map Sum.inr)

theorem mem_allPosVerts {d L : Nat} (v : PosVert d L) : v ∈ allPosVerts d L := by
  unfold allPosVerts
  cases v with
  | inl j => exact List.mem_append.mpr (Or.inl (List.mem_map_of_mem (List.mem_finRange j)))
  | inr tv => exact List.mem_append.mpr (Or.inr (List.mem_map_of_mem (mem_allPosTreeVerts tv)))

theorem allPosVerts_nodup (d L : Nat) : (allPosVerts d L).Nodup := by
  unfold allPosVerts
  refine nodup_append_disjointP
    (nodup_map_injP _ (fun _ _ e => by injection e) (finRange_nodupP (2 * d)))
    (nodup_map_injP _ (fun _ _ e => by injection e) (allPosTreeVerts_nodup d L)) ?_
  intro z h1 h2
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
  obtain ⟨_, _, e⟩ := List.mem_map.mp h2
  cases e

abbrev posBagCount (d L : Nat) : Nat := (allPosTreeVerts d L).length
abbrev posVertCount (d L : Nat) : Nat := (allPosVerts d L).length

def toPosTreeVert {d L : Nat} (u : Fin (posBagCount d L)) : PosTreeVert d L :=
  (allPosTreeVerts d L)[u.val]'u.isLt

def ofPosTreeVert {d L : Nat} (tv : PosTreeVert d L) : Fin (posBagCount d L) :=
  ⟨findIdxOfP (allPosTreeVerts d L) tv, findIdxOfP_lt (mem_allPosTreeVerts tv)⟩

@[simp] theorem toPosTreeVert_ofPosTreeVert {d L : Nat} (tv : PosTreeVert d L) :
    toPosTreeVert (ofPosTreeVert tv) = tv :=
  getElem_findIdxOfP (mem_allPosTreeVerts tv)

@[simp] theorem ofPosTreeVert_toPosTreeVert {d L : Nat} (u : Fin (posBagCount d L)) :
    ofPosTreeVert (toPosTreeVert u) = u :=
  Fin.ext (findIdxOfP_getElem (allPosTreeVerts d L) (allPosTreeVerts_nodup d L) u.val u.isLt)

def toPosVert {d L : Nat} (u : Fin (posVertCount d L)) : PosVert d L :=
  (allPosVerts d L)[u.val]'u.isLt

def ofPosVert {d L : Nat} (v : PosVert d L) : Fin (posVertCount d L) :=
  ⟨findIdxOfP (allPosVerts d L) v, findIdxOfP_lt (mem_allPosVerts v)⟩

@[simp] theorem toPosVert_ofPosVert {d L : Nat} (v : PosVert d L) :
    toPosVert (ofPosVert v) = v :=
  getElem_findIdxOfP (mem_allPosVerts v)

@[simp] theorem ofPosVert_toPosVert {d L : Nat} (u : Fin (posVertCount d L)) :
    ofPosVert (toPosVert u) = u :=
  Fin.ext (findIdxOfP_getElem (allPosVerts d L) (allPosVerts_nodup d L) u.val u.isLt)

theorem posDepth_lt_posBagCount {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L) (tv : PosTreeVert d L) :
    posDepth hL tv < posBagCount d L := by
  have hM : 2 ≤ d * L := by have := Nat.mul_le_mul hd hL; omega
  have hS_pos : 1 ≤ spCount d L := by
    rw [spCount_eq]
    exact Nat.le_trans (by simp) (pow_mono_baseP hL (d - 1))
  have hlen : 1 + (2 * d) * (d * L) + spCount d L * (2 * (d * L)) + spCount d L +
      spCount d L * ((2 * d) * (2 * (d * L))) ≤ posBagCount d L := by
    unfold posBagCount allPosTreeVerts
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
               List.length_finRange]
    have hfl1 : ((List.finRange (2 * d)).flatMap fun j =>
        (List.finRange (d * L)).map (PosTreeVert.hwLeg j)).length = (2 * d) * (d * L) := by
      rw [flatMap_length_eq_sum,
          sum_map_constP _ _ (d * L) (fun _ _ => by simp),
          List.length_finRange]
    have hfl2 : ((List.finRange (spCount d L)).flatMap fun s =>
        (List.finRange (2 * (d * L))).map (PosTreeVert.wLeg s)).length =
        spCount d L * (2 * (d * L)) := by
      rw [flatMap_length_eq_sum,
          sum_map_constP _ _ (2 * (d * L)) (fun _ _ => by simp),
          List.length_finRange]
    have hfl3 : ((List.finRange (spCount d L)).flatMap fun s =>
        (List.finRange (2 * d)).flatMap fun j =>
          (List.finRange (2 * (d * L))).map (PosTreeVert.hLeg s j)).length =
        spCount d L * ((2 * d) * (2 * (d * L))) := by
      rw [flatMap_length_eq_sum]
      refine Eq.trans (sum_map_constP _ _ ((2 * d) * (2 * (d * L))) ?_) (by simp)
      intro s _
      rw [flatMap_length_eq_sum,
          sum_map_constP _ _ (2 * (d * L)) (fun _ _ => by simp),
          List.length_finRange]
    rw [hfl1, hfl2, hfl3]
    omega
  have h5M : 4 * (d * L) + 3 ≤ posBagCount d L := by
    have h1 : 4 * (d * L) ≤ (2 * d) * (d * L) := Nat.mul_le_mul_right _ (by omega)
    have h2 : 1 * (2 * (d * L)) ≤ spCount d L * (2 * (d * L)) := Nat.mul_le_mul_right _ hS_pos
    omega
  cases tv with
  | baseW => dsimp [posDepth]; omega
  | hwLeg _ k => dsimp [posDepth]; have := k.isLt; omega
  | wLeg _ k => dsimp [posDepth]; have := k.isLt; omega
  | spiderCenter _ => dsimp [posDepth]; omega
  | hLeg _ _ k => dsimp [posDepth]; have := k.isLt; split <;> omega
  | hRay _ x => dsimp [posDepth]; have := x.isLt; omega

def posVertAdj {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L) : PosVert d L → PosVert d L → Prop
  | .inr tv₁, .inr tv₂ => posParent hd hL tv₁ = some tv₂ ∨ posParent hd hL tv₂ = some tv₁
  | .inl j, .inr tv => posApexTouch hd hL j tv
  | .inr tv, .inl j => posApexTouch hd hL j tv
  | .inl _, .inl _ => False

/-- The paired exact-sum apex-spider graph of treewidth `≤ 2 * d + 1`. -/
def posSpiderGraph (d L : Nat) (hd : 2 ≤ d) (hL : 1 ≤ L) : Graph (posVertCount d L) where
  adj := fun u v => posVertAdj hd hL (toPosVert u) (toPosVert v)
  symmetric := by
    intro u v h
    cases hu : toPosVert u <;> cases hv : toPosVert v <;> simp only [hu, hv, posVertAdj] at h ⊢
    · exact h
    · exact h
    · exact h.symm
  loopless := by
    intro u h
    cases hu : toPosVert u with
    | inl _ => simp [hu, posVertAdj] at h
    | inr tv =>
      simp only [hu, posVertAdj] at h
      rcases h with hp | hp <;> (have := posDepth_posParent hd hL hp; omega)

theorem posVertCount_pos (d L : Nat) : 1 ≤ posVertCount d L := by
  have hmem := mem_allPosVerts (d := d) (L := L) (.inr .baseW)
  cases h : allPosVerts d L with
  | nil => rw [h] at hmem; cases hmem
  | cons _ _ => unfold posVertCount; rw [h]; simp

/-- `posSpiderGraph d L hd hL` has treewidth at most `2 * d + 1`. -/
theorem posSpiderGraph_treewidth (d L : Nat) (hd : 2 ≤ d) (hL : 1 ≤ L) :
    TreewidthAtMost (posSpiderGraph d L hd hL) (2 * d + 1) := by
  let a := posBagCount d L
  let rootTV : PosTreeVert d L := .baseW
  let rootIdx : Fin a := ofPosTreeVert rootTV
  have hroot_depth : posDepth hL rootTV = 0 := rfl
  let parentFn (i : Fin a) : Option (Fin a) :=
    let tv := toPosTreeVert i
    if tv = rootTV then none
    else match posParent hd hL tv with
      | some p => some (ofPosTreeVert p)
      | none => some rootIdx
  let F : ForestWitness a a := {
    parent := parentFn
    depth := fun i => posDepth hL (toPosTreeVert i)
    depth_lt := fun i => posDepth_lt_posBagCount hd hL (toPosTreeVert i)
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
          rw [toPosTreeVert_ofPosTreeVert]
          exact posDepth_posParent hd hL hp
        · next hnone =>
          injection huv with hu; subst hu
          rw [toPosTreeVert_ofPosTreeVert, hroot_depth]
          exact posDepth_pos_of_ne_root hd hL hne hnone
  }
  let bagFn (i : Fin a) (v : Fin (posVertCount d L)) : Prop :=
    match toPosVert v with
    | .inl _ => True
    | .inr tv => tv = toPosTreeVert i ∨ posParent hd hL (toPosTreeVert i) = some tv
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
        have hi_eq : i = rootIdx := by rw [← ofPosTreeVert_toPosTreeVert i, heq]
        subst hi_eq; exact ⟨0, rfl⟩
      · split at hnone <;> cases hnone
    | succ k ih =>
      intro i hdi
      cases hp : F.parent i with
      | none =>
        dsimp [F, parentFn] at hp
        split at hp
        · next heq =>
          have hi_eq : i = rootIdx := by rw [← ofPosTreeVert_toPosTreeVert i, heq]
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
        · next heq => rw [← ofPosTreeVert_toPosTreeVert i, heq]
        · split at hi <;> cases hi
      · intro hi
        subst hi
        rw [toPosTreeVert_ofPosTreeVert, if_pos rfl]
    bags := bagFn
    vertex_covered := by
      intro v
      cases hv : toPosVert v with
      | inl _ => exact ⟨rootIdx, by simp [bagFn, hv]⟩
      | inr tv => exact ⟨ofPosTreeVert tv, by simp [bagFn, hv]⟩
    edge_covered := by
      intro u v hadj
      dsimp [posSpiderGraph] at hadj
      cases hu : toPosVert u with
      | inl _ =>
        cases hv : toPosVert v with
        | inl _ => rw [hu, hv] at hadj; cases hadj
        | inr tv => exact ⟨ofPosTreeVert tv, by simp [bagFn, hu], by simp [bagFn, hv]⟩
      | inr tv₁ =>
        cases hv : toPosVert v with
        | inl _ => exact ⟨ofPosTreeVert tv₁, by simp [bagFn, hu], by simp [bagFn, hv]⟩
        | inr tv₂ =>
          rw [hu, hv] at hadj
          rcases hadj with hp12 | hp21
          · exact ⟨ofPosTreeVert tv₁, by simp [bagFn, hu], by simp [bagFn, hv, hp12]⟩
          · exact ⟨ofPosTreeVert tv₂, by simp [bagFn, hu, hp21], by simp [bagFn, hv]⟩
    width_bound := by
      intro i
      let apList : List (Fin (posVertCount d L)) :=
        (List.finRange (2 * d)).map fun j => ofPosVert (L := L) (.inl j)
      let selfList : List (Fin (posVertCount d L)) := [ofPosVert (.inr (toPosTreeVert i))]
      let parList : List (Fin (posVertCount d L)) := match posParent hd hL (toPosTreeVert i) with
        | none => []
        | some p => [ofPosVert (.inr p)]
      have hc := card_cover (bagFn i) (apList ++ selfList ++ parList) ?_
      · have hpar_len : parList.length ≤ 1 := by
          dsimp [parList]; split <;> simp
        simp only [List.length_append, apList, selfList, List.length_map,
                   List.length_cons, List.length_finRange, List.length_nil] at hc
        omega
      · intro v hv
        dsimp [bagFn] at hv
        cases htv : toPosVert v with
        | inl j =>
          have hv_eq : v = ofPosVert (L := L) (.inl j) := by rw [← ofPosVert_toPosVert v, htv]
          rw [hv_eq]
          exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
            (List.mem_map_of_mem (List.mem_finRange j)))))
        | inr tv =>
          rw [htv] at hv
          have hv_eq : v = ofPosVert (.inr tv) := by rw [← ofPosVert_toPosVert v, htv]
          rw [hv_eq]
          rcases hv with rfl | hp
          · simp [selfList]
          · simp [parList, hp]
    occurrences_connected := by
      intro v i₁ i₂ h₁ h₂
      cases htv : toPosVert v with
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
        exact ⟨r₁ + r₂, within_join (lift_walk hr₁) (within_symmP (lift_walk hr₂))⟩
      | inr tv =>
        have hc₁ : tv = toPosTreeVert i₁ ∨ posParent hd hL (toPosTreeVert i₁) = some tv := by
          simpa [bagFn, htv] using h₁
        have hc₂ : tv = toPosTreeVert i₂ ∨ posParent hd hL (toPosTreeVert i₂) = some tv := by
          simpa [bagFn, htv] using h₂
        let j := ofPosTreeVert tv
        have hj_in : bagFn j v := by simp [bagFn, htv, j]
        let subG := Graph.mk (fun x y => idxTree.adj x y ∧ bagFn x v ∧ bagFn y v)
          (fun x y h => ⟨idxTree.symmetric x y h.1, h.2.2, h.2.1⟩)
          (fun x h => idxTree.loopless x h.1)
        have step_to_j : ∀ i, bagFn i v →
            (tv = toPosTreeVert i ∨ posParent hd hL (toPosTreeVert i) = some tv) →
            ∃ r, Within subG r i j := by
          intro i hi_in hcase
          rcases hcase with heq | hgp
          · have hi_eq : i = j := by rw [← ofPosTreeVert_toPosTreeVert i, ← heq]
            subst hi_eq; exact ⟨0, rfl⟩
          · have hne_root : toPosTreeVert i ≠ rootTV := by
              intro e; rw [e] at hgp; simp [rootTV, posParent] at hgp
            have hpar : F.parent i = some j := by
              dsimp [F, parentFn]
              rw [if_neg hne_root, hgp]
            exact ⟨1, Or.inr ⟨j, ⟨Or.inr hpar, hi_in, hj_in⟩, rfl⟩⟩
        obtain ⟨r₁, hr₁⟩ := step_to_j i₁ h₁ hc₁
        obtain ⟨r₂, hr₂⟩ := step_to_j i₂ h₂ hc₂
        exact ⟨r₁ + r₂, within_join hr₁ (within_symmP hr₂)⟩
  }⟩⟩

/-! ### Two 1-Lipschitz Potentials (`posPhiFromW`, `posPhiFromY`) -/

private def posPhiFromW {d L : Nat} (hL : 1 ≤ L) : PosVert d L → Nat
  | .inl _ => d * L + 1
  | .inr .baseW => 0
  | .inr (.hwLeg _ k) => k.val + 1
  | .inr (.wLeg _ k) => k.val + 1
  | .inr (.spiderCenter _) => 2 * (d * L) + 1
  | .inr (.hLeg s j k) =>
    if k.val < posLegLen hL s j - 1 then
      capMin (2 * (d * L) + 1 + (k.val + 1)) ((d * L + 1) + (posLegLen hL s j - 1 - k.val))
    else 0
  | .inr (.hRay _ x) => d * L + 1 + (x.val + 1)

private theorem posPhiFromW_lip {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L) :
    ∀ u v : Fin (posVertCount d L), (posSpiderGraph d L hd hL).adj u v →
      posPhiFromW hL (toPosVert v) ≤ posPhiFromW hL (toPosVert u) + 1 := by
  have hM : 2 ≤ d * L := by have := Nat.mul_le_mul hd hL; omega
  have hpar : ∀ {tv p : PosTreeVert d L}, posParent hd hL tv = some p →
      posPhiFromW hL (.inr tv) ≤ posPhiFromW hL (.inr p) + 1 ∧
      posPhiFromW hL (.inr p) ≤ posPhiFromW hL (.inr tv) + 1 := by
    intro tv p hp
    cases tv with
    | baseW => cases hp
    | hwLeg j k =>
      dsimp [posParent] at hp
      split at hp
      · injection hp with e; subst e; dsimp [posPhiFromW]; omega
      · injection hp with e; subst e; dsimp [posPhiFromW]; omega
    | wLeg s k =>
      dsimp [posParent] at hp
      split at hp
      · injection hp with e; subst e; dsimp [posPhiFromW]; omega
      · injection hp with e; subst e; dsimp [posPhiFromW]; omega
    | spiderCenter s =>
      dsimp [posParent] at hp
      injection hp with e; subst e; dsimp [posPhiFromW]; omega
    | hLeg s j k =>
      have hleg := posLegLen_bounds hd hL s j
      dsimp [posParent] at hp
      split at hp
      · next hact =>
        split at hp
        · next hk0 =>
          injection hp with e; subst e
          dsimp [posPhiFromW, capMin]; rw [if_pos hact]; split <;> omega
        · next hkne =>
          injection hp with e; subst e
          have hprev : k.val - 1 < posLegLen hL s j - 1 := by omega
          dsimp [posPhiFromW, capMin]; rw [if_pos hact, if_pos hprev]
          split <;> split <;> omega
      · cases hp
    | hRay j x =>
      dsimp [posParent] at hp
      split at hp
      · cases hp
      · injection hp with e; subst e; dsimp [posPhiFromW]; omega
  have htouch : ∀ {j : Fin (2 * d)} {tv : PosTreeVert d L}, posApexTouch hd hL j tv →
      posPhiFromW hL (.inl j) ≤ posPhiFromW hL (.inr tv) + 1 ∧
      posPhiFromW hL (.inr tv) ≤ posPhiFromW hL (.inl j) + 1 := by
    intro j tv ht
    rcases ht with rfl | rfl | ⟨s, rfl⟩
    · dsimp [posPhiFromW]; omega
    · dsimp [posPhiFromW]; omega
    · have hleg := posLegLen_bounds hd hL s j
      have hact : posLegLen hL s j - 2 < posLegLen hL s j - 1 := by omega
      dsimp [posPhiFromW, capMin]; rw [if_pos hact]; split <;> omega
  intro u v hadj
  dsimp [posSpiderGraph] at hadj
  cases hu : toPosVert u with
  | inl j =>
    cases hv : toPosVert v with
    | inl _ => rw [hu, hv] at hadj; cases hadj
    | inr tv => rw [hu, hv] at hadj; exact (htouch hadj).2
  | inr tv₁ =>
    cases hv : toPosVert v with
    | inl j => rw [hu, hv] at hadj; exact (htouch hadj).1
    | inr tv₂ =>
      rw [hu, hv] at hadj
      rcases hadj with hp | hp
      · exact (hpar hp).2
      · exact (hpar hp).1

/-- Distance lower-bound potential from apex `h_{j₀}` (for all vertices outside `hRay j₀`). -/
private def posPhiFromApex {d L : Nat} (hL : 1 ≤ L) (j₀ : Fin (2 * d)) : PosVert d L → Nat
  | .inl j => if j = j₀ then 0 else 2 * (d * L) + 2
  | .inr .baseW => d * L + 1
  | .inr (.hwLeg j k) =>
    if j = j₀ then d * L - k.val else d * L + 1 + (k.val + 1)
  | .inr (.wLeg s k) =>
    capMin (d * L + 1 + (k.val + 1)) (posLegLen hL s j₀ + (2 * (d * L) - k.val))
  | .inr (.spiderCenter s) => posLegLen hL s j₀
  | .inr (.hLeg s j k) =>
    if k.val < posLegLen hL s j - 1 then
      if j = j₀ then posLegLen hL s j₀ - 1 - k.val
      else capMin (posLegLen hL s j₀ + (k.val + 1))
                  ((2 * (d * L) + 2) + (posLegLen hL s j - 1 - k.val))
    else 0
  | .inr (.hRay j x) =>
    if j = j₀ then x.val + 1 else 2 * (d * L) + 2 + (x.val + 1)

/-- Distance lower-bound potential from `hRay j₀ (q - 1)` (where `1 ≤ q`). -/
private def posPhiFromY {d L : Nat} (hL : 1 ≤ L) (j₀ : Fin (2 * d)) (q : Nat) : PosVert d L → Nat
  | .inr (.hRay j x) =>
    if j = j₀ then
      if x.val + 1 ≤ q then q - (x.val + 1) else (x.val + 1) - q
    else q + (2 * (d * L) + 2 + (x.val + 1))
  | v => q + posPhiFromApex hL j₀ v

private theorem posPhiFromApex_lip {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L) (j₀ : Fin (2 * d)) :
    ∀ u v : Fin (posVertCount d L), (posSpiderGraph d L hd hL).adj u v →
      posPhiFromApex hL j₀ (toPosVert v) ≤ posPhiFromApex hL j₀ (toPosVert u) + 1 := by
  have hM : 2 ≤ d * L := by have := Nat.mul_le_mul hd hL; omega
  have hpar : ∀ {tv p : PosTreeVert d L}, posParent hd hL tv = some p →
      posPhiFromApex hL j₀ (.inr tv) ≤ posPhiFromApex hL j₀ (.inr p) + 1 ∧
      posPhiFromApex hL j₀ (.inr p) ≤ posPhiFromApex hL j₀ (.inr tv) + 1 := by
    intro tv p hp
    cases tv with
    | baseW => cases hp
    | hwLeg j k =>
      have hk := k.isLt
      dsimp [posParent] at hp
      split at hp
      · next hk0 =>
        injection hp with e; subst e
        dsimp [posPhiFromApex]; by_cases hj : j = j₀ <;> simp [hj, hk0] <;> omega
      · next hkne =>
        injection hp with e; subst e
        dsimp [posPhiFromApex]; by_cases hj : j = j₀ <;> simp [hj] <;> omega
    | wLeg s k =>
      have hk := k.isLt
      have hleg0 := posLegLen_bounds hd hL s j₀
      dsimp [posParent] at hp
      split at hp
      · next hk0 =>
        injection hp with e; subst e
        dsimp [posPhiFromApex, capMin]; split <;> omega
      · next hkne =>
        injection hp with e; subst e
        dsimp [posPhiFromApex, capMin]; split <;> split <;> omega
    | spiderCenter s =>
      have hleg0 := posLegLen_bounds hd hL s j₀
      dsimp [posParent] at hp
      injection hp with e; subst e
      dsimp [posPhiFromApex, capMin]; split <;> omega
    | hLeg s j k =>
      have hleg := posLegLen_bounds hd hL s j
      have hleg0 := posLegLen_bounds hd hL s j₀
      dsimp [posParent] at hp
      split at hp
      · next hact =>
        split at hp
        · next hk0 =>
          injection hp with e; subst e
          dsimp [posPhiFromApex]; rw [if_pos hact]
          by_cases hj : j = j₀
          · subst hj; simp [hk0]; omega
          · simp only [hj, ↓reduceIte, hk0]; dsimp [capMin]; split <;> omega
        · next hkne =>
          injection hp with e; subst e
          have hprev : k.val - 1 < posLegLen hL s j - 1 := by omega
          dsimp [posPhiFromApex]; rw [if_pos hact, if_pos hprev]
          by_cases hj : j = j₀
          · subst hj; simp; omega
          · simp only [hj, ↓reduceIte]; dsimp [capMin]; split <;> split <;> omega
      · cases hp
    | hRay j x =>
      dsimp [posParent] at hp
      split at hp
      · cases hp
      · injection hp with e; subst e
        dsimp [posPhiFromApex]; by_cases hj : j = j₀ <;> simp [hj] <;> omega
  have htouch : ∀ {j : Fin (2 * d)} {tv : PosTreeVert d L}, posApexTouch hd hL j tv →
      posPhiFromApex hL j₀ (.inl j) ≤ posPhiFromApex hL j₀ (.inr tv) + 1 ∧
      posPhiFromApex hL j₀ (.inr tv) ≤ posPhiFromApex hL j₀ (.inl j) + 1 := by
    intro j tv ht
    rcases ht with rfl | rfl | ⟨s, rfl⟩
    · dsimp [posPhiFromApex]; by_cases hj : j = j₀ <;> simp [hj] <;> omega
    · dsimp [posPhiFromApex]; by_cases hj : j = j₀ <;> simp [hj] <;> omega
    · have hleg := posLegLen_bounds hd hL s j
      have hleg0 := posLegLen_bounds hd hL s j₀
      have hact : posLegLen hL s j - 2 < posLegLen hL s j - 1 := by omega
      dsimp [posPhiFromApex]; rw [if_pos hact]
      by_cases hj : j = j₀
      · subst hj; simp; omega
      · simp only [hj, ↓reduceIte]; dsimp [capMin]; split <;> omega
  intro u v hadj
  dsimp [posSpiderGraph] at hadj
  cases hu : toPosVert u with
  | inl j =>
    cases hv : toPosVert v with
    | inl _ => rw [hu, hv] at hadj; cases hadj
    | inr tv => rw [hu, hv] at hadj; exact (htouch hadj).2
  | inr tv₁ =>
    cases hv : toPosVert v with
    | inl j => rw [hu, hv] at hadj; exact (htouch hadj).1
    | inr tv₂ =>
      rw [hu, hv] at hadj
      rcases hadj with hp | hp
      · exact (hpar hp).2
      · exact (hpar hp).1

private theorem posPhiFromY_lip {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (j₀ : Fin (2 * d)) (q : Nat) (hq : 1 ≤ q) :
    ∀ u v : Fin (posVertCount d L), (posSpiderGraph d L hd hL).adj u v →
      posPhiFromY hL j₀ q (toPosVert v) ≤ posPhiFromY hL j₀ q (toPosVert u) + 1 := by
  have hM : 2 ≤ d * L := by have := Nat.mul_le_mul hd hL; omega
  have hshift : ∀ w : PosVert d L, (∀ x, w ≠ .inr (.hRay j₀ x)) →
      posPhiFromY hL j₀ q w = q + posPhiFromApex hL j₀ w := by
    intro w hw
    cases w with
    | inl _ => rfl
    | inr tv =>
      cases tv with
      | hRay j x =>
        have hne : j ≠ j₀ := fun e => hw x (by rw [e])
        dsimp [posPhiFromY, posPhiFromApex]; rw [if_neg hne, if_neg hne]
      | baseW => rfl
      | hwLeg _ _ => rfl
      | wLeg _ _ => rfl
      | spiderCenter _ => rfl
      | hLeg _ _ _ => rfl
  intro u v hadj
  by_cases hu : ∃ x, toPosVert u = .inr (.hRay j₀ x)
  · obtain ⟨x, hux⟩ := hu
    dsimp [posSpiderGraph] at hadj
    rw [hux] at hadj
    cases hv : toPosVert v with
    | inl j =>
      rw [hv] at hadj
      rcases hadj with e | e | ⟨_, e⟩
      · cases e
      · injection e with hj hx
        subst hj
        have hx0 : x.val = 0 := congrArg Fin.val hx
        rw [hux]
        dsimp [posPhiFromY, posPhiFromApex]
        simp only [↓reduceIte, hx0]
        split <;> omega
      · cases e
    | inr tv =>
      rw [hv] at hadj
      rcases hadj with hp | hp
      · dsimp [posParent] at hp
        split at hp
        · cases hp
        · injection hp with e; subst e
          rw [hux]
          dsimp [posPhiFromY]; simp only [↓reduceIte]; split <;> split <;> omega
      · cases tv with
        | baseW => cases hp
        | hwLeg _ _ => dsimp [posParent] at hp; split at hp <;> (injection hp with e; cases e)
        | wLeg _ _ => dsimp [posParent] at hp; split at hp <;> (injection hp with e; cases e)
        | spiderCenter _ => dsimp [posParent] at hp; injection hp with e; cases e
        | hLeg _ _ _ =>
          dsimp [posParent] at hp
          split at hp
          · split at hp <;> (injection hp with e; cases e)
          · cases hp
        | hRay j' x' =>
          dsimp [posParent] at hp
          split at hp
          · cases hp
          · injection hp with e
            injection e with hj hx
            subst hj
            have hxv : x'.val - 1 = x.val := congrArg Fin.val hx
            rw [hux]
            dsimp [posPhiFromY]; simp only [↓reduceIte]; split <;> split <;> omega
  · by_cases hv : ∃ x, toPosVert v = .inr (.hRay j₀ x)
    · obtain ⟨x, hvx⟩ := hv
      have hadj' := (posSpiderGraph d L hd hL).symmetric u v hadj
      dsimp [posSpiderGraph] at hadj'
      rw [hvx] at hadj'
      cases hu' : toPosVert u with
      | inl j =>
        rw [hu'] at hadj'
        rcases hadj' with e | e | ⟨_, e⟩
        · cases e
        · injection e with hj hx
          subst hj
          have hx0 : x.val = 0 := congrArg Fin.val hx
          rw [hvx]
          dsimp [posPhiFromY, posPhiFromApex]
          simp only [↓reduceIte, hx0]
          split <;> omega
        · cases e
      | inr tv =>
        rw [hu'] at hadj'
        rcases hadj' with hp | hp
        · dsimp [posParent] at hp
          split at hp
          · cases hp
          · injection hp with e; subst e
            exact False.elim (hu ⟨⟨x.val - 1, by omega⟩, hu'⟩)
        · cases tv with
          | baseW => cases hp
          | hwLeg _ _ => dsimp [posParent] at hp; split at hp <;> (injection hp with e; cases e)
          | wLeg _ _ => dsimp [posParent] at hp; split at hp <;> (injection hp with e; cases e)
          | spiderCenter _ => dsimp [posParent] at hp; injection hp with e; cases e
          | hLeg _ _ _ =>
            dsimp [posParent] at hp
            split at hp
            · split at hp <;> (injection hp with e; cases e)
            · cases hp
          | hRay j' x' =>
            dsimp [posParent] at hp
            split at hp
            · cases hp
            · injection hp with e; injection e with hj _
              subst hj
              exact False.elim (hu ⟨x', hu'⟩)
    · rw [hshift (toPosVert u) (fun x e => hu ⟨x, e⟩),
          hshift (toPosVert v) (fun x e => hv ⟨x, e⟩)]
      have hlip := posPhiFromApex_lip hd hL j₀ u v hadj
      omega

/-! ### Explicit Walks in `posSpiderGraph` -/

private theorem posAdj_parent {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L) {tv p : PosTreeVert d L}
    (hp : posParent hd hL tv = some p) :
    (posSpiderGraph d L hd hL).adj (ofPosVert (.inr tv)) (ofPosVert (.inr p)) := by
  dsimp [posSpiderGraph]; rw [toPosVert_ofPosVert, toPosVert_ofPosVert]; exact Or.inl hp

private theorem posAdj_touch {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L)
    {j : Fin (2 * d)} {tv : PosTreeVert d L} (ht : posApexTouch hd hL j tv) :
    (posSpiderGraph d L hd hL).adj (ofPosVert (.inl j)) (ofPosVert (.inr tv)) := by
  dsimp [posSpiderGraph]; rw [toPosVert_ofPosVert, toPosVert_ofPosVert]; exact ht

private theorem within_hwLeg_down {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L) (j : Fin (2 * d)) :
    ∀ (k : Nat) (hk : k < d * L),
      Within (posSpiderGraph d L hd hL) (k + 1)
        (ofPosVert (.inr (.hwLeg j ⟨k, hk⟩))) (ofPosVert (.inr .baseW))
  | 0, hk => within_stepP (posAdj_parent hd hL rfl)
  | k + 1, hk => by
    have h1 := within_stepP (posAdj_parent hd hL (show posParent hd hL (.hwLeg j ⟨k + 1, hk⟩) =
      some (.hwLeg j ⟨k, by omega⟩) from rfl))
    have h2 := within_hwLeg_down hd hL j k (by omega)
    simpa [Nat.add_comm 1 (k + 1)] using within_join h1 h2

private theorem within_h_to_baseW {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L) (j : Fin (2 * d)) :
    Within (posSpiderGraph d L hd hL) (d * L + 1)
      (ofPosVert (.inl j)) (ofPosVert (.inr .baseW)) := by
  have hM : 2 ≤ d * L := by have := Nat.mul_le_mul hd hL; omega
  have h1 := within_stepP (posAdj_touch hd hL (j := j) (Or.inl rfl))
  have h2 := within_hwLeg_down hd hL j (d * L - 1) (by omega)
  have htot := within_join h1 h2
  have hlen : 1 + (d * L - 1 + 1) = d * L + 1 := by omega
  rw [hlen] at htot
  exact htot

private theorem within_wLeg_down {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (s : Fin (spCount d L)) :
    ∀ (k : Nat) (hk : k < 2 * (d * L)),
      Within (posSpiderGraph d L hd hL) (k + 1)
        (ofPosVert (.inr (.wLeg s ⟨k, hk⟩))) (ofPosVert (.inr .baseW))
  | 0, hk => within_stepP (posAdj_parent hd hL rfl)
  | k + 1, hk => by
    have h1 := within_stepP (posAdj_parent hd hL (show posParent hd hL (.wLeg s ⟨k + 1, hk⟩) =
      some (.wLeg s ⟨k, by omega⟩) from rfl))
    have h2 := within_wLeg_down hd hL s k (by omega)
    simpa [Nat.add_comm 1 (k + 1)] using within_join h1 h2

private theorem within_center_baseW {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (s : Fin (spCount d L)) :
    Within (posSpiderGraph d L hd hL) (2 * (d * L) + 1)
      (ofPosVert (.inr (.spiderCenter s))) (ofPosVert (.inr .baseW)) := by
  have hM : 2 ≤ d * L := by have := Nat.mul_le_mul hd hL; omega
  have h1 := within_stepP (posAdj_parent hd hL (show posParent hd hL (.spiderCenter s) =
    some (.wLeg s ⟨2 * (d * L) - 1, by omega⟩) from rfl))
  have h2 := within_wLeg_down hd hL s (2 * (d * L) - 1) (by omega)
  have htot := within_join h1 h2
  have hlen : 1 + (2 * (d * L) - 1 + 1) = 2 * (d * L) + 1 := by omega
  rw [hlen] at htot
  exact htot

private theorem within_posHLeg_to_center {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (s : Fin (spCount d L)) (j : Fin (2 * d)) :
    ∀ (k : Nat) (hk : k < posLegLen hL s j - 1),
      have hleg := posLegLen_bounds hd hL s j
      Within (posSpiderGraph d L hd hL) (k + 1)
        (ofPosVert (.inr (.hLeg s j ⟨k, by omega⟩))) (ofPosVert (.inr (.spiderCenter s)))
  | 0, hk => by
    have hleg := posLegLen_bounds hd hL s j
    have hgp : posParent hd hL (.hLeg s j ⟨0, by omega⟩) = some (.spiderCenter s) := by
      dsimp [posParent]; rw [if_pos hk]
    exact within_stepP (posAdj_parent hd hL hgp)
  | k + 1, hk => by
    have hleg := posLegLen_bounds hd hL s j
    have hgp : posParent hd hL (.hLeg s j ⟨k + 1, by omega⟩) =
        some (.hLeg s j ⟨k, by omega⟩) := by
      dsimp [posParent]; rw [if_pos hk]
    have h1 := within_stepP (posAdj_parent hd hL hgp)
    have h2 := within_posHLeg_to_center hd hL s j k (by omega)
    simpa [Nat.add_comm 1 (k + 1)] using within_join h1 h2

private theorem within_posHLeg_up {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (s : Fin (spCount d L)) (j : Fin (2 * d)) :
    ∀ (r k : Nat) (hrk : k + r < posLegLen hL s j - 1),
      have hleg := posLegLen_bounds hd hL s j
      Within (posSpiderGraph d L hd hL) r
        (ofPosVert (.inr (.hLeg s j ⟨k, by omega⟩)))
        (ofPosVert (.inr (.hLeg s j ⟨k + r, by omega⟩)))
  | 0, _, _ => rfl
  | r + 1, k, hrk => by
    have hleg := posLegLen_bounds hd hL s j
    have prev := within_posHLeg_up hd hL s j r k (by omega)
    have hgp : posParent hd hL (.hLeg s j ⟨k + r + 1, by omega⟩) =
        some (.hLeg s j ⟨k + r, by omega⟩) := by
      dsimp [posParent]; rw [if_pos (by omega)]
    have h1 := within_stepP ((posSpiderGraph d L hd hL).symmetric _ _ (posAdj_parent hd hL hgp))
    simpa [Nat.add_assoc] using within_join prev h1

private theorem within_posHLeg_to_h {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (s : Fin (spCount d L)) (j : Fin (2 * d)) (k : Fin (2 * (d * L)))
    (hact : k.val < posLegLen hL s j - 1) :
    Within (posSpiderGraph d L hd hL) (posLegLen hL s j - 1 - k.val)
      (ofPosVert (.inr (.hLeg s j k))) (ofPosVert (.inl j)) := by
  have hleg := posLegLen_bounds hd hL s j
  have hup := within_posHLeg_up hd hL s j (posLegLen hL s j - 2 - k.val) k.val (by omega)
  have heq1 : (⟨k.val, by omega⟩ : Fin (2 * (d * L))) = k := Fin.ext rfl
  have heq2 : (⟨k.val + (posLegLen hL s j - 2 - k.val), by omega⟩ : Fin (2 * (d * L))) =
      ⟨posLegLen hL s j - 2, by omega⟩ := Fin.ext (by dsimp; omega)
  dsimp only at hup
  rw [heq1, heq2] at hup
  have hlast := within_stepP ((posSpiderGraph d L hd hL).symmetric _ _
    (posAdj_touch hd hL (j := j) (Or.inr (Or.inr ⟨s, rfl⟩))))
  have htot := within_join hup hlast
  have hlen : posLegLen hL s j - 2 - k.val + 1 = posLegLen hL s j - 1 - k.val := by omega
  rw [hlen] at htot
  exact htot

private theorem within_posHRay_up {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L) (j : Fin (2 * d)) :
    ∀ (r a : Nat) (hra : a + r < d * L),
      Within (posSpiderGraph d L hd hL) r
        (ofPosVert (.inr (.hRay j ⟨a, by omega⟩)))
        (ofPosVert (.inr (.hRay j ⟨a + r, hra⟩)))
  | 0, _, _ => rfl
  | r + 1, a, hra => by
    have prev := within_posHRay_up hd hL j r a (by omega)
    have hgp : posParent hd hL (.hRay j ⟨a + r + 1, hra⟩) =
        some (.hRay j ⟨a + r, by omega⟩) := rfl
    have h1 := within_stepP ((posSpiderGraph d L hd hL).symmetric _ _ (posAdj_parent hd hL hgp))
    simpa [Nat.add_assoc] using within_join prev h1

private theorem within_h_to_posHRay {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (j : Fin (2 * d)) (x : Fin (d * L)) :
    Within (posSpiderGraph d L hd hL) (x.val + 1)
      (ofPosVert (.inl j)) (ofPosVert (.inr (.hRay j x))) := by
  have hM : 2 ≤ d * L := by have := Nat.mul_le_mul hd hL; omega
  have h0 := within_stepP (posAdj_touch hd hL (j := j) (Or.inr (Or.inl rfl)))
  have hup := within_posHRay_up hd hL j x.val 0 (by have := x.isLt; omega)
  have heq : (⟨0 + x.val, by have := x.isLt; omega⟩ : Fin (d * L)) = x := Fin.ext (by dsimp; omega)
  rw [heq] at hup
  simpa [Nat.add_comm] using within_join h0 hup

private theorem within_center_posHRay_exact {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (s : Fin (spCount d L)) (j : Fin (2 * d)) :
    have hr := posR_bounds hd hL s j
    Within (posSpiderGraph d L hd hL) (2 * (d * L))
      (ofPosVert (.inr (.spiderCenter s)))
      (ofPosVert (.inr (.hRay j ⟨posR hL s j - 1, by omega⟩))) := by
  have hM : 2 ≤ d * L := by have := Nat.mul_le_mul hd hL; omega
  have hr := posR_bounds hd hL s j
  have hleg := posLegLen_bounds hd hL s j
  have h1 := within_symmP (within_posHLeg_to_center hd hL s j (posLegLen hL s j - 2) (by omega))
  have h2 := within_stepP ((posSpiderGraph d L hd hL).symmetric _ _
    (posAdj_touch hd hL (j := j) (Or.inr (Or.inr ⟨s, rfl⟩))))
  have h3 := within_h_to_posHRay hd hL j ⟨posR hL s j - 1, by omega⟩
  have htot := within_join (within_join h1 h2) h3
  have hlen : (posLegLen hL s j - 2 + 1) + 1 + (posR hL s j - 1 + 1) = 2 * (d * L) := by
    dsimp [posLegLen]; omega
  rw [hlen] at htot
  exact htot

/-! ### Paired Exact-Sum Spider Samples: Realizability & Pairwise Ball-Incompatibility -/

/-- Sample `posSample s` on `posSpiderGraph d L`:
    positive set `{hRay j (posR s j - 1) | j ∈ Fin (2 * d)}` and single negative vertex `{baseW}`! -/
def posSample {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L) (s : Fin (spCount d L)) :
    Sample (posVertCount d L) where
  pos := fun v => ∃ (j : Fin (2 * d)),
    have hr := posR_bounds hd hL s j
    v = ofPosVert (.inr (.hRay j ⟨posR hL s j - 1, by omega⟩))
  neg := fun v => v = ofPosVert (.inr .baseW)
  disjoint := by
    intro v ⟨⟨j, hv⟩, hneg⟩
    rw [hv] at hneg
    have := congrArg toPosVert hneg
    simp at this

theorem posSample_realizable {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (s : Fin (spCount d L)) :
    Realizable (posSpiderGraph d L hd hL) (posSample hd hL s) := by
  let G := posSpiderGraph d L hd hL
  let c := ofPosVert (d := d) (L := L) (.inr (.spiderCenter s))
  let R : Int := Int.ofNat (2 * (d * L))
  refine ⟨Ball G c R, ⟨c, R, fun _ => Iff.rfl⟩, ?_, ?_⟩
  · intro v ⟨j, hv⟩
    subst hv
    exact ⟨Int.natCast_nonneg _, within_center_posHRay_exact hd hL s j⟩
  · intro v hneg ⟨_, hw⟩
    subst hneg
    have hphi := phi_le_withinP (fun u => posPhiFromW hL (toPosVert u))
      (posPhiFromW_lip hd hL) (2 * (d * L)) (ofPosVert (.inr .baseW)) c
      (within_symmP (by simpa [R] using hw))
    dsimp [c] at hphi
    rw [toPosVert_ofPosVert, toPosVert_ofPosVert] at hphi
    dsimp [posPhiFromW] at hphi
    omega

theorem posSample_incompat {d L : Nat} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (s₁ s₂ : Fin (spCount d L)) (hne : s₁ ≠ s₂)
    (B : VertexSet (posVertCount d L)) (hB : IsBall (posSpiderGraph d L hd hL) B)
    (h1 : Realizes B (posSample hd hL s₁)) (h2 : Realizes B (posSample hd hL s₂)) : False := by
  have hM : 2 ≤ d * L := by have := Nat.mul_le_mul hd hL; omega
  let G := posSpiderGraph d L hd hL
  obtain ⟨c, r, hBeq⟩ := hB
  have hpos_mem : ∀ (j : Fin (2 * d)),
      have hr1 := posR_bounds hd hL s₁ j
      have hr2 := posR_bounds hd hL s₂ j
      Ball G c r (ofPosVert (.inr (.hRay j ⟨posR hL s₁ j - 1, by omega⟩))) ∧
      Ball G c r (ofPosVert (.inr (.hRay j ⟨posR hL s₂ j - 1, by omega⟩))) := by
    intro j
    exact ⟨(hBeq _).mp (h1.1 _ ⟨j, rfl⟩), (hBeq _).mp (h2.1 _ ⟨j, rfl⟩)⟩
  have h0_mem := (hpos_mem ⟨0, by omega⟩).1
  have hr_nonneg : 0 ≤ r := h0_mem.1
  let rad := r.toNat
  -- `baseW` is NOT in `Ball G c r`, so any walk from `c` to `baseW` of length `D` forces `rad < D`.
  have hnoW : ∀ D : Nat, Within G D c (ofPosVert (.inr .baseW)) → rad < D := by
    intro D hwD
    apply Classical.byContradiction
    intro hge
    have hwR : Within G rad c (ofPosVert (.inr .baseW)) := within_mono hwD (by omega)
    exact h1.2 _ rfl ((hBeq _).mpr ⟨hr_nonneg, hwR⟩)
  -- For every apex `j`, let `q j := max (posR s₁ j) (posR s₂ j)`.
  -- Then `Within G rad c (hRay j (q j - 1))`, giving `posPhiFromY j (q j) (toPosVert c) ≤ rad`.
  let q (j : Fin (2 * d)) : Nat := max (posR hL s₁ j) (posR hL s₂ j)
  have hq_bounds : ∀ j : Fin (2 * d), 1 ≤ q j ∧ q j ≤ d * L - 1 := by
    intro j
    have hr1 := posR_bounds hd hL s₁ j
    have hr2 := posR_bounds hd hL s₂ j
    dsimp [q]; omega
  have hrad_fromY : ∀ j : Fin (2 * d), posPhiFromY hL j (q j) (toPosVert c) ≤ rad := by
    intro j
    have hq1 := (hq_bounds j).1
    have hqM := (hq_bounds j).2
    have hreach : Within G rad c (ofPosVert (.inr (.hRay j ⟨q j - 1, by omega⟩))) := by
      have hm := hpos_mem j
      by_cases hle : posR hL s₁ j ≤ posR hL s₂ j
      · have hqeq : q j = posR hL s₂ j := Nat.max_eq_right hle
        have hfeq : (⟨q j - 1, by omega⟩ : Fin (d * L)) = ⟨posR hL s₂ j - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hfeq]; exact hm.2.2
      · have hqeq : q j = posR hL s₁ j := Nat.max_eq_left (by omega)
        have hfeq : (⟨q j - 1, by omega⟩ : Fin (d * L)) = ⟨posR hL s₁ j - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hfeq]; exact hm.1.2
    have hphi := phi_le_withinP (fun u => posPhiFromY hL j (q j) (toPosVert u))
      (posPhiFromY_lip hd hL j (q j) hq1) rad
      (ofPosVert (.inr (.hRay j ⟨q j - 1, by omega⟩))) c (within_symmP hreach)
    dsimp only at hphi
    rw [toPosVert_ofPosVert] at hphi
    have hzero : posPhiFromY hL j (q j) (.inr (.hRay j ⟨q j - 1, by omega⟩)) = 0 := by
      dsimp [posPhiFromY]; rw [if_pos rfl, if_pos (by omega)]; omega
    rw [hzero] at hphi
    omega
  -- Key contradiction lemma: no spider `sStar` can dominate `max (spR s₁ i) (spR s₂ i)` on all `i`.
  have no_dom : ∀ sStar : Fin (spCount d L),
      ¬ (∀ i : Fin d, max (spR hL s₁ i) (spR hL s₂ i) ≤ spR hL sStar i) := by
    intro sStar hdom
    have hle1 : ∀ i ∈ List.finRange d, spR hL s₁ i ≤ spR hL sStar i := fun i _ =>
      Nat.le_trans (Nat.le_max_left _ _) (hdom i)
    have hle2 : ∀ i ∈ List.finRange d, spR hL s₂ i ≤ spR hL sStar i := fun i _ =>
      Nat.le_trans (Nat.le_max_right _ _) (hdom i)
    have heq1 := sum_le_eq_imp_all_eqP (List.finRange d) (spR hL s₁) (spR hL sStar) hle1
      (by rw [spR_sum hd hL s₁, spR_sum hd hL sStar])
    have heq2 := sum_le_eq_imp_all_eqP (List.finRange d) (spR hL s₂) (spR hL sStar) hle2
      (by rw [spR_sum hd hL s₂, spR_sum hd hL sStar])
    have hs_eq : s₁ = s₂ := spR_eq_imp_eq hL fun i => by
      rw [heq1 i (List.mem_finRange i), ← heq2 i (List.mem_finRange i)]
    exact hne hs_eq
  -- Case split on `toPosVert c`:
  cases hc : toPosVert c with
  | inl k =>
    have hc_eq : c = ofPosVert (.inl k) := by rw [← ofPosVert_toPosVert c, hc]
    have hrad_lt : rad < d * L + 1 := hnoW (d * L + 1) (hc_eq ▸ within_h_to_baseW hd hL k)
    let j := posPartner k
    have hkj : k ≠ j := (posPartner_ne k).symm
    have hy := hrad_fromY j
    rw [hc] at hy
    dsimp [posPhiFromY, posPhiFromApex] at hy
    rw [if_neg hkj] at hy
    have hq1 := (hq_bounds j).1
    omega
  | inr tv =>
    have hc_eq : c = ofPosVert (.inr tv) := by rw [← ofPosVert_toPosVert c, hc]
    cases tv with
    | baseW =>
      have hrad_lt : rad < 0 := hnoW 0 (by rw [hc_eq]; rfl)
      omega
    | hwLeg k x =>
      have hrad_lt : rad < x.val + 1 :=
        hnoW (x.val + 1) (hc_eq ▸ within_hwLeg_down hd hL k x.val x.isLt)
      let j := posPartner k
      have hkj : k ≠ j := (posPartner_ne k).symm
      have hy := hrad_fromY j
      rw [hc] at hy
      dsimp [posPhiFromY, posPhiFromApex] at hy
      rw [if_neg hkj] at hy
      have hq1 := (hq_bounds j).1
      omega
    | hRay k x =>
      have w1 := within_symmP (within_h_to_posHRay hd hL k x)
      have w2 := within_h_to_baseW hd hL k
      have hrad_lt : rad < (x.val + 1) + (d * L + 1) :=
        hnoW _ (hc_eq ▸ within_join w1 w2)
      let j := posPartner k
      have hkj : k ≠ j := (posPartner_ne k).symm
      have hy := hrad_fromY j
      rw [hc] at hy
      dsimp [posPhiFromY] at hy
      rw [if_neg hkj] at hy
      have hq1 := (hq_bounds j).1
      omega
    | wLeg sStar x =>
      have hx := x.isLt
      have hrad_lt : rad < x.val + 1 :=
        hnoW (x.val + 1) (hc_eq ▸ within_wLeg_down hd hL sStar x.val x.isLt)
      refine no_dom sStar fun i => ?_
      let j : Fin (2 * d) := ⟨2 * i.val, by have := i.isLt; omega⟩
      have hj_pair : posPairIdx j = i := Fin.ext (by dsimp [posPairIdx, j]; omega)
      have hy := hrad_fromY j
      rw [hc] at hy
      dsimp [posPhiFromY, posPhiFromApex, capMin] at hy
      have hq1 := (hq_bounds j).1
      have hleg := posLegLen_bounds hd hL sStar j
      split at hy
      · omega
      · dsimp [q, posLegLen, posR] at hy
        rw [hj_pair] at hy
        omega
    | spiderCenter sStar =>
      have hrad_lt : rad < 2 * (d * L) + 1 :=
        hnoW (2 * (d * L) + 1) (hc_eq ▸ within_center_baseW hd hL sStar)
      refine no_dom sStar fun i => ?_
      let j : Fin (2 * d) := ⟨2 * i.val, by have := i.isLt; omega⟩
      have hj_pair : posPairIdx j = i := Fin.ext (by dsimp [posPairIdx, j]; omega)
      have hy := hrad_fromY j
      rw [hc] at hy
      dsimp [posPhiFromY, posPhiFromApex, q, posLegLen, posR] at hy
      rw [hj_pair] at hy
      have hr := spR_bounds hd hL sStar i
      omega
    | hLeg sStar k x =>
      by_cases hact : x.val < posLegLen hL sStar k - 1
      · have hleg_k := posLegLen_bounds hd hL sStar k
        -- Upper bound 1 on `rad`: walk via `spiderCenter sStar` to `baseW`.
        have w_to_c := within_posHLeg_to_center hd hL sStar k x.val hact
        have heqx : (⟨x.val, by omega⟩ : Fin (2 * (d * L))) = x := Fin.ext rfl
        dsimp only at w_to_c
        rw [heqx] at w_to_c
        have hrad_via_c : rad < (x.val + 1) + (2 * (d * L) + 1) :=
          hnoW _ (hc_eq ▸ within_join w_to_c (within_center_baseW hd hL sStar))
        -- Upper bound 2 on `rad`: walk via apex `k` to `baseW`.
        have w_to_h := within_posHLeg_to_h hd hL sStar k x hact
        have hrad_via_h : rad < (posLegLen hL sStar k - 1 - x.val) + (d * L + 1) :=
          hnoW _ (hc_eq ▸ within_join w_to_h (within_h_to_baseW hd hL k))
        -- For every pair `i : Fin d`, pick the member `j ≠ k` of pair `i`!
        refine no_dom sStar fun i => ?_
        let j0 : Fin (2 * d) := ⟨2 * i.val, by have := i.isLt; omega⟩
        let j1 : Fin (2 * d) := ⟨2 * i.val + 1, by have := i.isLt; omega⟩
        let j : Fin (2 * d) := if k = j0 then j1 else j0
        have hkj : k ≠ j := by
          dsimp [j]
          split
          · next h =>
            intro h2; rw [h] at h2
            have hv := congrArg Fin.val h2
            dsimp [j0, j1] at hv; omega
          · next h => exact h
        have hj_pair : posPairIdx j = i := by
          apply Fin.ext
          dsimp [j, posPairIdx]
          split <;> (dsimp [j0, j1]; omega)
        have hy := hrad_fromY j
        rw [hc] at hy
        dsimp [posPhiFromY, posPhiFromApex] at hy
        rw [if_pos hact, if_neg hkj] at hy
        dsimp [capMin] at hy
        have hq1 := (hq_bounds j).1
        have hleg_j := posLegLen_bounds hd hL sStar j
        split at hy
        · dsimp [q, posLegLen, posR] at hy
          rw [hj_pair] at hy
          have hr := spR_bounds hd hL sStar i
          omega
        · omega
      · -- Inactive `hLeg` vertex is isolated in `G`, contradicting `Within G rad c (hRay ...)`.
        have hiso : ∀ w : Fin (posVertCount d L), ¬ G.adj c w := by
          intro w hadj
          dsimp [G, posSpiderGraph] at hadj
          rw [hc] at hadj
          cases hw : toPosVert w with
          | inl j₁ =>
            rw [hw] at hadj
            rcases hadj with heq | heq | ⟨s₁', heq⟩
            · cases heq
            · cases heq
            · injection heq with hs hj hx
              subst hs; subst hj
              have hleg := posLegLen_bounds hd hL sStar k
              have hxv : x.val = posLegLen hL sStar k - 2 := congrArg Fin.val hx
              omega
          | inr tv₂ =>
            rw [hw] at hadj
            rcases hadj with hp | hp
            · dsimp [posParent] at hp; rw [if_neg hact] at hp; cases hp
            · cases tv₂ with
              | baseW => cases hp
              | hwLeg _ _ => dsimp [posParent] at hp; split at hp <;> (injection hp with e; cases e)
              | wLeg _ _ => dsimp [posParent] at hp; split at hp <;> (injection hp with e; cases e)
              | spiderCenter _ => dsimp [posParent] at hp; injection hp with e; cases e
              | hRay _ _ =>
                dsimp [posParent] at hp; split at hp
                · cases hp
                · injection hp with e; cases e
              | hLeg s' j' x' =>
                dsimp [posParent] at hp
                split at hp
                · next hact' =>
                  split at hp
                  · injection hp with e; cases e
                  · injection hp with e
                    injection e with hs hj hx
                    subst hs; subst hj
                    have hxv : x'.val - 1 = x.val := congrArg Fin.val hx
                    omega
                · cases hp
        have hreach_eq : ∀ r0 : Nat, ∀ v : Fin (posVertCount d L), Within G r0 c v → v = c := by
          intro r0
          induction r0 with
          | zero => intro v h; exact h.symm
          | succ r0 ih =>
            intro v h
            rcases h with h | ⟨z, hcz, _⟩
            · exact ih v h
            · exact False.elim (hiso z hcz)
        have hray_eq := hreach_eq rad _ h0_mem.2
        have := congrArg toPosVert hray_eq
        rw [toPosVert_ofPosVert, hc] at this
        cases this

/-- **Unconditional Linear `Ω(t)` Positive-Witness Lower Bound for Proper Compression**:
    For EVERY treewidth `t ≥ 5` and EVERY bit budget `b : Nat` (arbitrarily large!), there exists
    a nonempty graph `G` with `TreewidthAtMost G t` admitting NO proper sample compression scheme
    with `2 * kPos + 5 ≤ t` positive witnesses (forcing `kPos ≥ (t - 3) / 2`), regardless of how
    large the total point budget `k : Nat` or negative-witness budget is. -/
theorem proper_pos_points_linear_lower_bound (t b : Nat) (ht : 5 ≤ t) :
    ∃ (n : Nat) (G : Graph n),
      1 ≤ n ∧ TreewidthAtMost G t ∧
      ∀ (k kPos : Nat), 2 * kPos + 5 ≤ t →
        ¬ ∃ C : ProperCompression n G k b, PosPointsAtMost C kPos := by
  let d := (t - 1) / 2
  have hd : 2 ≤ d := by omega
  have h2d1 : 2 * d + 1 ≤ t := by omega
  let C_const := 2 * (d - 1) * ((2 * d * d) ^ (d - 2)) * (2 ^ (b + 1))
  let L := C_const + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  let n := posVertCount d L
  let G := posSpiderGraph d L hd hL
  refine ⟨n, G, posVertCount_pos d L, treewidth_mono (posSpiderGraph_treewidth d L hd hL) h2d1, ?_⟩
  intro k kPos hkPos
  have hk_le : kPos ≤ d - 2 := by omega
  let P_list : List (Fin n) :=
    (List.finRange (2 * d)).flatMap fun j =>
      (List.finRange (d * L)).map fun x => ofPosVert (.inr (.hRay j x))
  let N_list : List (Fin n) := [ofPosVert (.inr .baseW)]
  apply no_proper_pos_compression_of_incompat (k := k) (b := b) (kPos := kPos)
    P_list N_list (posSample hd hL)
  · exact posSample_realizable hd hL
  · intro s v ⟨j, hv⟩; subst hv
    dsimp [P_list]
    rw [List.mem_flatMap]
    exact ⟨j, List.mem_finRange j, List.mem_map_of_mem (List.mem_finRange _)⟩
  · intro s v hneg; subst hneg
    exact List.mem_cons_self
  · exact posSample_incompat hd hL
  · have hN_len : N_list.length = 1 := rfl
    have hP_len : P_list.length = (2 * d * d) * L := by
      dsimp [P_list]
      rw [flatMap_length_eq_sum,
          sum_map_constP _ _ (d * L) (fun _ _ => by simp),
          List.length_finRange]
      simp only [Nat.mul_assoc]
    have hP_pos : 1 ≤ (2 * d * d) * L :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) hL
    have hmaxP : max 1 P_list.length = (2 * d * d) * L := by rw [hP_len]; omega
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
    have hcap : 2 ^ 1 * (kPos + 1) * (((2 * d * d) * L) ^ kPos) * 2 ^ (b + 1) ≤
        C_const * (L ^ (d - 2)) := by
      have hk1 : kPos + 1 ≤ d - 1 := by omega
      have hpow_le : ((2 * d * d) * L) ^ kPos ≤ ((2 * d * d) * L) ^ (d - 2) :=
        pow_mono_expP hP_pos hk_le
      calc
        2 ^ 1 * (kPos + 1) * (((2 * d * d) * L) ^ kPos) * 2 ^ (b + 1)
          ≤ 2 * (d - 1) * (((2 * d * d) * L) ^ (d - 2)) * 2 ^ (b + 1) := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hk1) hpow_le)
        _ = 2 * (d - 1) * (((2 * d * d) ^ (d - 2)) * (L ^ (d - 2))) * 2 ^ (b + 1) := by
            rw [hmul_pow]
        _ = C_const * (L ^ (d - 2)) := by
            dsimp [C_const]
            rw [← Nat.mul_assoc (2 * (d - 1)) ((2 * d * d) ^ (d - 2)) (L ^ (d - 2)),
                Nat.mul_assoc (2 * (d - 1) * ((2 * d * d) ^ (d - 2))) (L ^ (d - 2)) (2 ^ (b + 1)),
                Nat.mul_comm (L ^ (d - 2)) (2 ^ (b + 1)),
                ← Nat.mul_assoc]
    have hLd2_pos : 1 ≤ L ^ (d - 2) := by
      have := pow_mono_baseP hL (d - 2); simpa using this
    have hstrict : C_const * (L ^ (d - 2)) < L ^ (d - 1) := by
      have hpow_split : L ^ (d - 1) = L * (L ^ (d - 2)) := by
        have hd1 : d - 1 = (d - 2) + 1 := by omega
        rw [hd1, Nat.pow_succ, Nat.mul_comm]
      have hL_split : L * (L ^ (d - 2)) = C_const * (L ^ (d - 2)) + L ^ (d - 2) := by
        dsimp [L]; rw [Nat.add_mul, Nat.one_mul]
      rw [hpow_split, hL_split]
      omega
    exact Nat.lt_of_le_of_lt hcap hstrict

end PairedExactSumApexSpider

/-! ## Section 3: Disjoint Union Treewidth & Proper Compression Restriction -/

section DisjointUnion

/-- Disjoint union `G₁ ⊔ G₂` of two graphs on `n₁` and `n₂` vertices. -/
def disjUnion {n₁ n₂ : Nat} (G₁ : Graph n₁) (G₂ : Graph n₂) : Graph (n₁ + n₂) where
  adj u v :=
    if hu : u.val < n₁ then
      if hv : v.val < n₁ then G₁.adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ else False
    else
      if hv : v.val < n₁ then False
      else G₂.adj ⟨u.val - n₁, by omega⟩ ⟨v.val - n₁, by omega⟩
  symmetric := by
    intro u v h
    by_cases hu : u.val < n₁ <;> by_cases hv : v.val < n₁
    · simp only [hu, hv, ↓reduceDIte] at h ⊢
      exact G₁.symmetric _ _ h
    · simp only [hu, hv, ↓reduceDIte] at h
    · simp only [hu, hv, ↓reduceDIte] at h
    · simp only [hu, hv, ↓reduceDIte] at h ⊢
      exact G₂.symmetric _ _ h
  loopless := by
    intro u h
    by_cases hu : u.val < n₁
    · simp only [hu, ↓reduceDIte] at h
      exact G₁.loopless _ h
    · simp only [hu, ↓reduceDIte] at h
      exact G₂.loopless _ h

/-- Treewidth is preserved under disjoint union: `tw(G₁ ⊔ G₂) ≤ max(tw(G₁), tw(G₂))`. -/
theorem disjUnion_treewidth {n₁ n₂ t : Nat} {G₁ : Graph n₁} {G₂ : Graph n₂}
    (h1 : TreewidthAtMost G₁ t) (h2 : TreewidthAtMost G₂ t) :
    TreewidthAtMost (disjUnion G₁ G₂) t := by
  obtain ⟨a₁, ⟨D₁⟩⟩ := h1
  obtain ⟨a₂, ⟨D₂⟩⟩ := h2
  have ha₁_pos : 1 ≤ a₁ := Nat.lt_of_le_of_lt (Nat.zero_le _) D₁.root.isLt
  have ha₂_pos : 1 ≤ a₂ := Nat.lt_of_le_of_lt (Nat.zero_le _) D₂.root.isLt
  let rootAll : Fin (a₁ + a₂) := ⟨D₁.root.val, by have := D₁.root.isLt; omega⟩
  let parentAll (i : Fin (a₁ + a₂)) : Option (Fin (a₁ + a₂)) :=
    if hi : i.val < a₁ then
      match D₁.forest.parent ⟨i.val, hi⟩ with
      | none => none
      | some p => some ⟨p.val, by have := p.isLt; omega⟩
    else
      match D₂.forest.parent ⟨i.val - a₁, by omega⟩ with
      | none => some rootAll
      | some p => some ⟨p.val + a₁, by have := p.isLt; omega⟩
  let depthAll (i : Fin (a₁ + a₂)) : Nat :=
    if hi : i.val < a₁ then D₁.forest.depth ⟨i.val, hi⟩
    else D₂.forest.depth ⟨i.val - a₁, by omega⟩ + 1
  let F : ForestWitness (a₁ + a₂) (a₁ + a₂) := {
    parent := parentAll
    depth := depthAll
    depth_lt := by
      intro i
      dsimp [depthAll]
      split
      · next hi => have := D₁.forest.depth_lt ⟨i.val, hi⟩; omega
      · next hi => have := D₂.forest.depth_lt ⟨i.val - a₁, by omega⟩; omega
    root_depth := by
      intro i hp
      dsimp [parentAll] at hp
      dsimp [depthAll]
      split at hp
      · next hi =>
        rw [dif_pos hi]
        cases h1p : D₁.forest.parent ⟨i.val, hi⟩ with
        | none => exact D₁.forest.root_depth _ h1p
        | some _ => rw [h1p] at hp; cases hp
      · next hi =>
        cases h2p : D₂.forest.parent ⟨i.val - a₁, by omega⟩ with
        | none => rw [h2p] at hp; cases hp
        | some _ => rw [h2p] at hp; cases hp
    parent_depth := by
      intro u v huv
      dsimp [parentAll] at huv
      dsimp [depthAll]
      split at huv
      · next hv =>
        rw [dif_pos hv]
        cases h1p : D₁.forest.parent ⟨v.val, hv⟩ with
        | none => rw [h1p] at huv; cases huv
        | some p =>
          rw [h1p] at huv
          injection huv with hu
          subst hu
          have hp_lt : p.val < a₁ := p.isLt
          rw [dif_pos hp_lt]
          exact D₁.forest.parent_depth p ⟨v.val, hv⟩ h1p
      · next hv =>
        rw [dif_neg hv]
        cases h2p : D₂.forest.parent ⟨v.val - a₁, by omega⟩ with
        | none =>
          rw [h2p] at huv
          injection huv with hu
          subst hu
          have hr1_lt : D₁.root.val < a₁ := D₁.root.isLt
          dsimp [rootAll]
          rw [dif_pos hr1_lt]
          have hd1 : D₁.forest.depth D₁.root = 0 :=
            D₁.forest.root_depth D₁.root ((D₁.root_unique D₁.root).mpr rfl)
          have hd2 : D₂.forest.depth ⟨v.val - a₁, by omega⟩ = 0 :=
            D₂.forest.root_depth _ h2p
          rw [hd1, hd2]
        | some p =>
          rw [h2p] at huv
          injection huv with hu
          subst hu
          have hnot : ¬ (p.val + a₁ < a₁) := by omega
          rw [dif_neg hnot]
          have hsub : (⟨(p.val + a₁) - a₁, by have := p.isLt; omega⟩ : Fin a₂) = p :=
            Fin.ext (by dsimp; omega)
          rw [hsub]
          have := D₂.forest.parent_depth p ⟨v.val - a₁, by omega⟩ h2p
          omega
  }
  let bagAll (i : Fin (a₁ + a₂)) (v : Fin (n₁ + n₂)) : Prop :=
    if hi : i.val < a₁ then
      if hv : v.val < n₁ then D₁.bags ⟨i.val, hi⟩ ⟨v.val, hv⟩ else False
    else
      if hv : v.val < n₁ then False
      else D₂.bags ⟨i.val - a₁, by omega⟩ ⟨v.val - n₁, by omega⟩
  let idxTreeAll : Graph (a₁ + a₂) := Graph.mk
    (fun i j => ParentStep F i j ∨ ParentStep F j i)
    (fun _ _ h => h.symm)
    (by intro i h; rcases h with h | h <;> (have := F.parent_depth i i h; omega))
  let idxTree1 : Graph a₁ := Graph.mk
    (fun i j => ParentStep D₁.forest i j ∨ ParentStep D₁.forest j i)
    (fun _ _ h => h.symm)
    (by intro i h; rcases h with h | h <;> (have := D₁.forest.parent_depth i i h; omega))
  let idxTree2 : Graph a₂ := Graph.mk
    (fun i j => ParentStep D₂.forest i j ∨ ParentStep D₂.forest j i)
    (fun _ _ h => h.symm)
    (by intro i h; rcases h with h | h <;> (have := D₂.forest.parent_depth i i h; omega))
  refine ⟨a₁ + a₂, ⟨{
    forest := F
    root := rootAll
    root_unique := by
      intro i
      dsimp [F, parentAll]
      constructor
      · intro hp
        split at hp
        · next hi =>
          cases h1p : D₁.forest.parent ⟨i.val, hi⟩ with
          | none =>
            have hreq := (D₁.root_unique ⟨i.val, hi⟩).mp h1p
            exact Fin.ext (by simpa [rootAll] using congrArg Fin.val hreq)
          | some _ => rw [h1p] at hp; cases hp
        · next hi =>
          cases h2p : D₂.forest.parent ⟨i.val - a₁, by omega⟩ with
          | none => rw [h2p] at hp; cases hp
          | some _ => rw [h2p] at hp; cases hp
      · intro hi
        subst hi
        have hr1 : D₁.root.val < a₁ := D₁.root.isLt
        dsimp [rootAll]
        rw [dif_pos hr1]
        have hnone := (D₁.root_unique D₁.root).mpr rfl
        rw [hnone]
    bags := bagAll
    vertex_covered := by
      intro v
      by_cases hv : v.val < n₁
      · obtain ⟨i, hi⟩ := D₁.vertex_covered ⟨v.val, hv⟩
        refine ⟨⟨i.val, by have := i.isLt; omega⟩, ?_⟩
        dsimp [bagAll]
        rw [dif_pos i.isLt, dif_pos hv]
        exact hi
      · obtain ⟨i, hi⟩ := D₂.vertex_covered ⟨v.val - n₁, by omega⟩
        refine ⟨⟨i.val + a₁, by have := i.isLt; omega⟩, ?_⟩
        dsimp [bagAll]
        rw [dif_neg (by omega), dif_neg hv]
        have heq : (⟨(i.val + a₁) - a₁, by have := i.isLt; omega⟩ : Fin a₂) = i :=
          Fin.ext (by dsimp; omega)
        rw [heq]; exact hi
    edge_covered := by
      intro u v hadj
      dsimp [disjUnion] at hadj
      by_cases hu : u.val < n₁ <;> by_cases hv : v.val < n₁
      · simp only [hu, hv, ↓reduceDIte] at hadj
        obtain ⟨i, hiu, hiv⟩ := D₁.edge_covered _ _ hadj
        refine ⟨⟨i.val, by have := i.isLt; omega⟩, ?_, ?_⟩
        · dsimp [bagAll]; rw [dif_pos i.isLt, dif_pos hu]; exact hiu
        · dsimp [bagAll]; rw [dif_pos i.isLt, dif_pos hv]; exact hiv
      · simp only [hu, hv, ↓reduceDIte] at hadj
      · simp only [hu, hv, ↓reduceDIte] at hadj
      · simp only [hu, hv, ↓reduceDIte] at hadj
        obtain ⟨i, hiu, hiv⟩ := D₂.edge_covered _ _ hadj
        refine ⟨⟨i.val + a₁, by have := i.isLt; omega⟩, ?_, ?_⟩
        · dsimp [bagAll]; rw [dif_neg (by omega), dif_neg hu]
          have heq : (⟨(i.val + a₁) - a₁, by have := i.isLt; omega⟩ : Fin a₂) = i :=
            Fin.ext (by dsimp; omega)
          rw [heq]; exact hiu
        · dsimp [bagAll]; rw [dif_neg (by omega), dif_neg hv]
          have heq : (⟨(i.val + a₁) - a₁, by have := i.isLt; omega⟩ : Fin a₂) = i :=
            Fin.ext (by dsimp; omega)
          rw [heq]; exact hiv
    width_bound := by
      classical
      intro i
      by_cases hi : i.val < a₁
      · let b1 := elems (D₁.bags ⟨i.val, hi⟩)
        let mapped := b1.map (fun v : Fin n₁ => (⟨v.val, by have := v.isLt; omega⟩ : Fin (n₁ + n₂)))
        have hc := card_cover (bagAll i) mapped (by
          intro v hv
          dsimp [bagAll] at hv
          rw [dif_pos hi] at hv
          split at hv
          · next hvn =>
            rw [List.mem_map]
            exact ⟨⟨v.val, hvn⟩, (mem_elems _ _).mpr hv, Fin.ext rfl⟩
          · cases hv)
        have hlen : mapped.length = setCard (D₁.bags ⟨i.val, hi⟩) := by
          dsimp [mapped, b1, elems, setCard]; rw [List.length_map]
        have hw1 := D₁.width_bound ⟨i.val, hi⟩
        omega
      · let b2 := elems (D₂.bags ⟨i.val - a₁, by omega⟩)
        let mapped := b2.map (fun v : Fin n₂ => (⟨v.val + n₁, by have := v.isLt; omega⟩ : Fin (n₁ + n₂)))
        have hc := card_cover (bagAll i) mapped (by
          intro v hv
          dsimp [bagAll] at hv
          rw [dif_neg hi] at hv
          split at hv
          · cases hv
          · next hvn =>
            rw [List.mem_map]
            exact ⟨⟨v.val - n₁, by omega⟩, (mem_elems _ _).mpr hv, Fin.ext (by dsimp; omega)⟩)
        have hlen : mapped.length = setCard (D₂.bags ⟨i.val - a₁, by omega⟩) := by
          dsimp [mapped, b2, elems, setCard]; rw [List.length_map]
        have hw2 := D₂.width_bound ⟨i.val - a₁, by omega⟩
        omega
    occurrences_connected := by
      intro v i₁ i₂ h₁ h₂
      let subAll := Graph.mk (fun x y => idxTreeAll.adj x y ∧ bagAll x v ∧ bagAll y v)
        (fun x y h => ⟨idxTreeAll.symmetric x y h.1, h.2.2, h.2.1⟩)
        (fun x h => idxTreeAll.loopless x h.1)
      by_cases hv : v.val < n₁
      · have hi₁ : i₁.val < a₁ := by
          dsimp [bagAll] at h₁; split at h₁
          · assumption
          · exact False.elim h₁
        have hi₂ : i₂.val < a₁ := by
          dsimp [bagAll] at h₂; split at h₂
          · assumption
          · exact False.elim h₂
        have hb₁ : D₁.bags ⟨i₁.val, hi₁⟩ ⟨v.val, hv⟩ := by
          dsimp [bagAll] at h₁; rw [dif_pos hi₁, dif_pos hv] at h₁; exact h₁
        have hb₂ : D₁.bags ⟨i₂.val, hi₂⟩ ⟨v.val, hv⟩ := by
          dsimp [bagAll] at h₂; rw [dif_pos hi₂, dif_pos hv] at h₂; exact h₂
        obtain ⟨r, hr⟩ := D₁.occurrences_connected ⟨v.val, hv⟩ ⟨i₁.val, hi₁⟩ ⟨i₂.val, hi₂⟩ hb₁ hb₂
        have lift1 : ∀ {k : Nat} {x y : Fin a₁},
            Within (Graph.mk (fun p q => idxTree1.adj p q ∧ D₁.bags p ⟨v.val, hv⟩ ∧ D₁.bags q ⟨v.val, hv⟩)
              (fun p q h => ⟨idxTree1.symmetric p q h.1, h.2.2, h.2.1⟩)
              (fun p h => idxTree1.loopless p h.1)) k x y →
            Within subAll k ⟨x.val, by have := x.isLt; omega⟩ ⟨y.val, by have := y.isLt; omega⟩ := by
          intro k
          induction k with
          | zero => intro x y h; dsimp [Within] at h ⊢; subst h; rfl
          | succ k ih =>
            intro x y h
            rcases h with h | ⟨w, hxw, hwy⟩
            · exact Or.inl (ih h)
            · refine Or.inr ⟨⟨w.val, by have := w.isLt; omega⟩, ⟨?_, ?_, ?_⟩, ih hwy⟩
              · rcases hxw.1 with hp | hp
                · left; dsimp [ParentStep, F, parentAll]; rw [dif_pos w.isLt, hp]
                · right; dsimp [ParentStep, F, parentAll]; rw [dif_pos x.isLt, hp]
              · dsimp [bagAll]; rw [dif_pos x.isLt, dif_pos hv]; exact hxw.2.1
              · dsimp [bagAll]; rw [dif_pos w.isLt, dif_pos hv]; exact hxw.2.2
        exact ⟨r, lift1 hr⟩
      · have hi₁ : ¬ i₁.val < a₁ := by
          intro hlt; dsimp [bagAll] at h₁; rw [dif_pos hlt, dif_neg hv] at h₁; cases h₁
        have hi₂ : ¬ i₂.val < a₁ := by
          intro hlt; dsimp [bagAll] at h₂; rw [dif_pos hlt, dif_neg hv] at h₂; cases h₂
        have hb₁ : D₂.bags ⟨i₁.val - a₁, by omega⟩ ⟨v.val - n₁, by omega⟩ := by
          dsimp [bagAll] at h₁; rw [dif_neg hi₁, dif_neg hv] at h₁; exact h₁
        have hb₂ : D₂.bags ⟨i₂.val - a₁, by omega⟩ ⟨v.val - n₁, by omega⟩ := by
          dsimp [bagAll] at h₂; rw [dif_neg hi₂, dif_neg hv] at h₂; exact h₂
        obtain ⟨r, hr⟩ := D₂.occurrences_connected ⟨v.val - n₁, by omega⟩
          ⟨i₁.val - a₁, by omega⟩ ⟨i₂.val - a₁, by omega⟩ hb₁ hb₂
        have lift2 : ∀ {k : Nat} {x y : Fin a₂},
            Within (Graph.mk (fun p q => idxTree2.adj p q ∧ D₂.bags p ⟨v.val - n₁, by omega⟩ ∧
              D₂.bags q ⟨v.val - n₁, by omega⟩)
              (fun p q h => ⟨idxTree2.symmetric p q h.1, h.2.2, h.2.1⟩)
              (fun p h => idxTree2.loopless p h.1)) k x y →
            Within subAll k ⟨x.val + a₁, by have := x.isLt; omega⟩ ⟨y.val + a₁, by have := y.isLt; omega⟩ := by
          intro k
          induction k with
          | zero => intro x y h; exact Fin.ext (by have := congrArg Fin.val h; dsimp; omega)
          | succ k ih =>
            intro x y h
            rcases h with h | ⟨w, hxw, hwy⟩
            · exact Or.inl (ih h)
            · refine Or.inr ⟨⟨w.val + a₁, by have := w.isLt; omega⟩, ⟨?_, ?_, ?_⟩, ih hwy⟩
              · rcases hxw.1 with hp | hp
                · left; dsimp [ParentStep, F, parentAll]; rw [dif_neg (by omega)]
                  have heqw : (⟨(w.val + a₁) - a₁, by have := w.isLt; omega⟩ : Fin a₂) = w :=
                    Fin.ext (by dsimp; omega)
                  rw [heqw, hp]
                · right; dsimp [ParentStep, F, parentAll]; rw [dif_neg (by omega)]
                  have heqx : (⟨(x.val + a₁) - a₁, by have := x.isLt; omega⟩ : Fin a₂) = x :=
                    Fin.ext (by dsimp; omega)
                  rw [heqx, hp]
              · dsimp [bagAll]; rw [dif_neg (by omega), dif_neg hv]
                have heqx : (⟨(x.val + a₁) - a₁, by have := x.isLt; omega⟩ : Fin a₂) = x :=
                  Fin.ext (by dsimp; omega)
                rw [heqx]; exact hxw.2.1
              · dsimp [bagAll]; rw [dif_neg (by omega), dif_neg hv]
                have heqw : (⟨(w.val + a₁) - a₁, by have := w.isLt; omega⟩ : Fin a₂) = w :=
                  Fin.ext (by dsimp; omega)
                rw [heqw]; exact hxw.2.2
        have hres := lift2 hr
        have heq1 : (⟨i₁.val - a₁ + a₁, by omega⟩ : Fin (a₁ + a₂)) = i₁ := Fin.ext (by dsimp; omega)
        have heq2 : (⟨i₂.val - a₁ + a₁, by omega⟩ : Fin (a₁ + a₂)) = i₂ := Fin.ext (by dsimp; omega)
        rw [heq1, heq2] at hres
        exact ⟨r, hres⟩
  }⟩⟩

private theorem within_disjUnion_left {n₁ n₂ : Nat} {G₁ : Graph n₁} {G₂ : Graph n₂} :
    ∀ {r : Nat} {u v : Fin n₁},
      Within G₁ r u v ↔
      Within (disjUnion G₁ G₂) r ⟨u.val, by omega⟩ ⟨v.val, by omega⟩
  | 0, u, v => by
    dsimp [Within]
    constructor
    · intro h; subst h; rfl
    · intro h; exact Fin.ext (by simpa using congrArg Fin.val h)
  | r + 1, u, v => by
    constructor
    · intro h
      rcases h with h | ⟨x, hux, hxv⟩
      · exact Or.inl ((within_disjUnion_left (G₁ := G₁) (G₂ := G₂)).mp h)
      · refine Or.inr ⟨⟨x.val, by omega⟩, ?_, (within_disjUnion_left (G₁ := G₁) (G₂ := G₂)).mp hxv⟩
        simp [disjUnion, u.isLt, x.isLt, hux]
    · intro h
      rcases h with h | ⟨x, hux, hxv⟩
      · exact Or.inl ((within_disjUnion_left (G₁ := G₁) (G₂ := G₂)).mpr h)
      · dsimp [disjUnion] at hux
        rw [dif_pos u.isLt] at hux
        split at hux
        · next hx =>
          exact Or.inr ⟨⟨x.val, hx⟩, hux, (within_disjUnion_left (G₁ := G₁) (G₂ := G₂)).mpr hxv⟩
        · cases hux

private theorem within_disjUnion_right {n₁ n₂ : Nat} {G₁ : Graph n₁} {G₂ : Graph n₂} :
    ∀ {r : Nat} {u v : Fin n₂},
      Within G₂ r u v ↔
      Within (disjUnion G₁ G₂) r ⟨u.val + n₁, by omega⟩ ⟨v.val + n₁, by omega⟩
  | 0, u, v => by
    dsimp [Within]
    constructor
    · intro h; subst h; rfl
    · intro h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  | r + 1, u, v => by
    constructor
    · intro h
      rcases h with h | ⟨x, hux, hxv⟩
      · exact Or.inl ((within_disjUnion_right (G₁ := G₁) (G₂ := G₂)).mp h)
      · refine Or.inr ⟨⟨x.val + n₁, by omega⟩, ?_, (within_disjUnion_right (G₁ := G₁) (G₂ := G₂)).mp hxv⟩
        dsimp [disjUnion]; rw [dif_neg (by omega), dif_neg (by omega)]
        have hequ : (⟨u.val + n₁ - n₁, by omega⟩ : Fin n₂) = u := Fin.ext (by dsimp; omega)
        have heqx : (⟨x.val + n₁ - n₁, by omega⟩ : Fin n₂) = x := Fin.ext (by dsimp; omega)
        rw [hequ, heqx]; exact hux
    · intro h
      rcases h with h | ⟨x, hux, hxv⟩
      · exact Or.inl ((within_disjUnion_right (G₁ := G₁) (G₂ := G₂)).mpr h)
      · dsimp [disjUnion] at hux
        rw [dif_neg (by omega)] at hux
        split at hux
        · cases hux
        · next hx =>
          have hequ : (⟨u.val + n₁ - n₁, by omega⟩ : Fin n₂) = u := Fin.ext (by dsimp; omega)
          rw [hequ] at hux
          have heqx : (⟨x.val - n₁ + n₁, by omega⟩ : Fin (n₁ + n₂)) = x := Fin.ext (by dsimp; omega)
          rw [← heqx] at hxv
          exact Or.inr ⟨⟨x.val - n₁, by omega⟩, hux,
            (within_disjUnion_right (G₁ := G₁) (G₂ := G₂)).mpr hxv⟩

private theorem not_within_disjUnion_cross {n₁ n₂ : Nat} {G₁ : Graph n₁} {G₂ : Graph n₂} :
    ∀ {r : Nat} {u v : Fin (n₁ + n₂)},
      Within (disjUnion G₁ G₂) r u v → (u.val < n₁ ↔ v.val < n₁)
  | 0, _, _, rfl => Iff.rfl
  | r + 1, u, v, Or.inl h => not_within_disjUnion_cross h
  | r + 1, u, v, Or.inr ⟨x, hux, hxv⟩ => by
    have h1 : u.val < n₁ ↔ x.val < n₁ := by
      dsimp [disjUnion] at hux
      by_cases hu : u.val < n₁ <;> by_cases hx : x.val < n₁ <;>
        simp [hu, hx] at hux ⊢
    exact h1.trans (not_within_disjUnion_cross hxv)

private def embedSampleLeft {n₁ n₂ : Nat} (s : Sample n₁) : Sample (n₁ + n₂) where
  pos v := ∃ h : v.val < n₁, s.pos ⟨v.val, h⟩
  neg v := ∃ h : v.val < n₁, s.neg ⟨v.val, h⟩
  disjoint v := by rintro ⟨⟨h, hp⟩, ⟨_, hn⟩⟩; exact s.disjoint ⟨v.val, h⟩ ⟨hp, hn⟩

private def restrictSampleLeft {n₁ n₂ : Nat} (s : Sample (n₁ + n₂)) : Sample n₁ where
  pos v := s.pos ⟨v.val, by omega⟩
  neg v := s.neg ⟨v.val, by omega⟩
  disjoint v := fun h => s.disjoint ⟨v.val, by omega⟩ h

private def embedSampleRight {n₁ n₂ : Nat} (s : Sample n₂) : Sample (n₁ + n₂) where
  pos v := ∃ h : ¬ v.val < n₁, s.pos ⟨v.val - n₁, by omega⟩
  neg v := ∃ h : ¬ v.val < n₁, s.neg ⟨v.val - n₁, by omega⟩
  disjoint v := by rintro ⟨⟨h, hp⟩, ⟨_, hn⟩⟩; exact s.disjoint ⟨v.val - n₁, by omega⟩ ⟨hp, hn⟩

private def restrictSampleRight {n₁ n₂ : Nat} (s : Sample (n₁ + n₂)) : Sample n₂ where
  pos v := s.pos ⟨v.val + n₁, by omega⟩
  neg v := s.neg ⟨v.val + n₁, by omega⟩
  disjoint v := fun h => s.disjoint ⟨v.val + n₁, by omega⟩ h

private theorem setCard_restrict_left {n₁ n₂ : Nat} (S : VertexSet (n₁ + n₂)) :
    setCard (fun v : Fin n₁ => S ⟨v.val, by omega⟩) ≤ setCard S := by
  classical
  let xs := (elems (fun v : Fin n₁ => S ⟨v.val, by omega⟩)).map
    (fun v : Fin n₁ => (⟨v.val, by omega⟩ : Fin (n₁ + n₂)))
  have hnd : xs.Nodup :=
    nodup_map_injP (fun v : Fin n₁ => (⟨v.val, by omega⟩ : Fin (n₁ + n₂)))
      (fun _ _ e => Fin.ext (by simpa using congrArg Fin.val e)) (nodup_elems _)
  have hsub : xs ⊆ elems S := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact (mem_elems S _).mpr ((mem_elems _ v).mp hv)
  have hcov := cover hnd hsub
  rw [List.length_map] at hcov
  exact hcov

private theorem setCard_restrict_right {n₁ n₂ : Nat} (S : VertexSet (n₁ + n₂)) :
    setCard (fun v : Fin n₂ => S ⟨v.val + n₁, by omega⟩) ≤ setCard S := by
  classical
  let xs := (elems (fun v : Fin n₂ => S ⟨v.val + n₁, by omega⟩)).map
    (fun v : Fin n₂ => (⟨v.val + n₁, by omega⟩ : Fin (n₁ + n₂)))
  have hnd : xs.Nodup :=
    nodup_map_injP (fun v : Fin n₂ => (⟨v.val + n₁, by omega⟩ : Fin (n₁ + n₂)))
      (fun _ _ e => Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega))
      (nodup_elems _)
  have hsub : xs ⊆ elems S := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact (mem_elems S _).mpr ((mem_elems _ v).mp hv)
  have hcov := cover hnd hsub
  rw [List.length_map] at hcov
  exact hcov

/-- Restrict a proper compression scheme on `disjUnion G₁ G₂` to the left component `G₁`,
    preserving both `PosPointsAtMost` and `NegPointsAtMost`. -/
theorem restrictLeft_proper {n₁ n₂ k b kPos kNeg : Nat} {G₁ : Graph n₁} {G₂ : Graph n₂}
    (hn₁ : 1 ≤ n₁)
    (C : ProperCompression (n₁ + n₂) (disjUnion G₁ G₂) k b)
    (hpos : PosPointsAtMost C kPos) (hneg : NegPointsAtMost C kNeg) :
    ∃ C₁ : ProperCompression n₁ G₁ k b, PosPointsAtMost C₁ kPos ∧ NegPointsAtMost C₁ kNeg := by
  have hreal_embed : ∀ s : Sample n₁, Realizable G₁ s →
      Realizable (disjUnion G₁ G₂) (embedSampleLeft (n₂ := n₂) s) := by
    intro s ⟨B, ⟨c, r, hBeq⟩, hBp, hBn⟩
    let c' : Fin (n₁ + n₂) := ⟨c.val, by omega⟩
    refine ⟨Ball (disjUnion G₁ G₂) c' r, ⟨c', r, fun _ => Iff.rfl⟩, ?_, ?_⟩
    · intro v ⟨hv, hvp⟩
      have hBmem : Ball G₁ c r ⟨v.val, hv⟩ := (hBeq _).mp (hBp _ hvp)
      exact ⟨hBmem.1, (within_disjUnion_left (G₁ := G₁) (G₂ := G₂)).mp hBmem.2⟩
    · intro v ⟨hv, hvn⟩ ⟨hr, hw⟩
      have hBmem : Ball G₁ c r ⟨v.val, hv⟩ :=
        ⟨hr, (within_disjUnion_left (G₁ := G₁) (G₂ := G₂)).mpr hw⟩
      exact hBn _ hvn ((hBeq _).mpr hBmem)
  let C₁ : ProperCompression n₁ G₁ k b := {
    compress := fun s =>
      let z := C.compress (embedSampleLeft (n₂ := n₂) s)
      (restrictSampleLeft z.1, z.2)
    reconstruct := fun z =>
      let B := C.reconstruct (embedSampleLeft (n₂ := n₂) z.1, z.2)
      fun v => B ⟨v.val, by omega⟩
    retained := by
      intro s hr
      have hret := C.retained (embedSampleLeft (n₂ := n₂) s) (hreal_embed s hr)
      constructor
      · intro v hv
        obtain ⟨_, hp⟩ := hret.1 ⟨v.val, by omega⟩ hv
        exact hp
      · intro v hv
        obtain ⟨_, hn⟩ := hret.2 ⟨v.val, by omega⟩ hv
        exact hn
    points_bound := by
      intro s hr
      dsimp only [sampleSize, restrictSampleLeft]
      exact Nat.le_trans
        (setCard_restrict_left (fun v => (C.compress (embedSampleLeft (n₂ := n₂) s)).1.pos v ∨ (C.compress (embedSampleLeft (n₂ := n₂) s)).1.neg v))
        (C.points_bound (embedSampleLeft (n₂ := n₂) s) (hreal_embed s hr))
    bits_bound := by
      intro s hr
      exact C.bits_bound (embedSampleLeft (n₂ := n₂) s) (hreal_embed s hr)
    correct := by
      intro s hr
      have hrE := hreal_embed s hr
      have hret := C.retained (embedSampleLeft (n₂ := n₂) s) hrE
      have hcorr := C.correct (embedSampleLeft (n₂ := n₂) s) hrE
      let z := C.compress (embedSampleLeft (n₂ := n₂) s)
      have hz_eq : embedSampleLeft (n₂ := n₂) (restrictSampleLeft z.1) = z.1 := by
        cases hzs : z.1 with
        | mk zp zn zdisj =>
          have hp_eq : (embedSampleLeft (n₂ := n₂) (restrictSampleLeft ⟨zp, zn, zdisj⟩)).pos = zp := by
            funext v; apply propext
            constructor
            · rintro ⟨_, h⟩; exact h
            · intro h
              have hv := hret.1 v (by rw [hzs]; exact h)
              exact ⟨hv.1, h⟩
          have hn_eq : (embedSampleLeft (n₂ := n₂) (restrictSampleLeft ⟨zp, zn, zdisj⟩)).neg = zn := by
            funext v; apply propext
            constructor
            · rintro ⟨_, h⟩; exact h
            · intro h
              have hv := hret.2 v (by rw [hzs]; exact h)
              exact ⟨hv.1, h⟩
          cases hemb : embedSampleLeft (n₂ := n₂) (restrictSampleLeft ⟨zp, zn, zdisj⟩) with
          | mk ep en edisj =>
            rw [hemb] at hp_eq hn_eq
            dsimp at hp_eq hn_eq
            subst hp_eq; subst hn_eq; rfl
      have hrec_eq : C.reconstruct (embedSampleLeft (n₂ := n₂) (restrictSampleLeft z.1), z.2) =
          C.reconstruct z := by
        rw [hz_eq]
      constructor
      · intro v hv
        change C.reconstruct (embedSampleLeft (n₂ := n₂) (restrictSampleLeft z.1), z.2)
          ⟨v.val, by omega⟩
        rw [hrec_eq]
        exact hcorr.1 ⟨v.val, by omega⟩ ⟨v.isLt, hv⟩
      · intro v hv
        change ¬ C.reconstruct (embedSampleLeft (n₂ := n₂) (restrictSampleLeft z.1), z.2)
          ⟨v.val, by omega⟩
        rw [hrec_eq]
        exact hcorr.2 ⟨v.val, by omega⟩ ⟨v.isLt, hv⟩
    proper := by
      intro z
      obtain ⟨c, r, hBeq⟩ := C.proper (embedSampleLeft (n₂ := n₂) z.1, z.2)
      by_cases hc : c.val < n₁
      · refine ⟨⟨c.val, hc⟩, r, fun v => ?_⟩
        dsimp only
        rw [hBeq ⟨v.val, by omega⟩]
        dsimp [Ball]
        constructor
        · rintro ⟨hr, hw⟩
          exact ⟨hr, (within_disjUnion_left (G₁ := G₁) (G₂ := G₂)).mpr hw⟩
        · rintro ⟨hr, hw⟩
          exact ⟨hr, (within_disjUnion_left (G₁ := G₁) (G₂ := G₂)).mp hw⟩
      · refine ⟨⟨0, hn₁⟩, (-1 : Int), fun v => ?_⟩
        dsimp only
        rw [hBeq ⟨v.val, by omega⟩]
        dsimp [Ball]
        constructor
        · rintro ⟨_, hw⟩
          have hiff := not_within_disjUnion_cross hw
          exact False.elim (hc (hiff.mpr v.isLt))
        · rintro ⟨hge, _⟩; omega
  }
  refine ⟨C₁, ?_, ?_⟩
  · intro s hr
    exact Nat.le_trans (setCard_restrict_left _)
      (hpos (embedSampleLeft (n₂ := n₂) s) (hreal_embed s hr))
  · intro s hr
    exact Nat.le_trans (setCard_restrict_left _)
      (hneg (embedSampleLeft (n₂ := n₂) s) (hreal_embed s hr))

/-- Restrict a proper compression scheme on `disjUnion G₁ G₂` to the right component `G₂`,
    preserving both `PosPointsAtMost` and `NegPointsAtMost`. -/
theorem restrictRight_proper {n₁ n₂ k b kPos kNeg : Nat} {G₁ : Graph n₁} {G₂ : Graph n₂}
    (hn₂ : 1 ≤ n₂)
    (C : ProperCompression (n₁ + n₂) (disjUnion G₁ G₂) k b)
    (hpos : PosPointsAtMost C kPos) (hneg : NegPointsAtMost C kNeg) :
    ∃ C₂ : ProperCompression n₂ G₂ k b, PosPointsAtMost C₂ kPos ∧ NegPointsAtMost C₂ kNeg := by
  have hreal_embed : ∀ s : Sample n₂, Realizable G₂ s →
      Realizable (disjUnion G₁ G₂) (embedSampleRight (n₁ := n₁) s) := by
    intro s ⟨B, ⟨c, r, hBeq⟩, hBp, hBn⟩
    let c' : Fin (n₁ + n₂) := ⟨c.val + n₁, by omega⟩
    refine ⟨Ball (disjUnion G₁ G₂) c' r, ⟨c', r, fun _ => Iff.rfl⟩, ?_, ?_⟩
    · intro v ⟨hv, hvp⟩
      have hBmem : Ball G₂ c r ⟨v.val - n₁, by omega⟩ := (hBeq _).mp (hBp _ hvp)
      have hw := (within_disjUnion_right (G₁ := G₁) (G₂ := G₂)).mp hBmem.2
      have hveq : (⟨v.val - n₁ + n₁, by omega⟩ : Fin (n₁ + n₂)) = v := Fin.ext (by dsimp; omega)
      rw [hveq] at hw
      exact ⟨hBmem.1, hw⟩
    · intro v ⟨hv, hvn⟩ ⟨hr, hw⟩
      have hveq : (⟨v.val - n₁ + n₁, by omega⟩ : Fin (n₁ + n₂)) = v := Fin.ext (by dsimp; omega)
      rw [← hveq] at hw
      have hBmem : Ball G₂ c r ⟨v.val - n₁, by omega⟩ :=
        ⟨hr, (within_disjUnion_right (G₁ := G₁) (G₂ := G₂)).mpr hw⟩
      exact hBn _ hvn ((hBeq _).mpr hBmem)
  let C₂ : ProperCompression n₂ G₂ k b := {
    compress := fun s =>
      let z := C.compress (embedSampleRight (n₁ := n₁) s)
      (restrictSampleRight z.1, z.2)
    reconstruct := fun z =>
      let B := C.reconstruct (embedSampleRight (n₁ := n₁) z.1, z.2)
      fun v => B ⟨v.val + n₁, by omega⟩
    retained := by
      intro s hr
      have hret := C.retained (embedSampleRight (n₁ := n₁) s) (hreal_embed s hr)
      constructor
      · intro v hv
        obtain ⟨_, hp⟩ := hret.1 ⟨v.val + n₁, by omega⟩ hv
        have heqv : (⟨v.val + n₁ - n₁, by omega⟩ : Fin n₂) = v := Fin.ext (by dsimp; omega)
        rwa [heqv] at hp
      · intro v hv
        obtain ⟨_, hn⟩ := hret.2 ⟨v.val + n₁, by omega⟩ hv
        have heqv : (⟨v.val + n₁ - n₁, by omega⟩ : Fin n₂) = v := Fin.ext (by dsimp; omega)
        rwa [heqv] at hn
    points_bound := by
      intro s hr
      dsimp only [sampleSize, restrictSampleRight]
      exact Nat.le_trans
        (setCard_restrict_right (fun v => (C.compress (embedSampleRight (n₁ := n₁) s)).1.pos v ∨ (C.compress (embedSampleRight (n₁ := n₁) s)).1.neg v))
        (C.points_bound (embedSampleRight (n₁ := n₁) s) (hreal_embed s hr))
    bits_bound := by
      intro s hr
      exact C.bits_bound (embedSampleRight (n₁ := n₁) s) (hreal_embed s hr)
    correct := by
      intro s hr
      have hrE := hreal_embed s hr
      have hret := C.retained (embedSampleRight (n₁ := n₁) s) hrE
      have hcorr := C.correct (embedSampleRight (n₁ := n₁) s) hrE
      let z := C.compress (embedSampleRight (n₁ := n₁) s)
      have hz_eq : embedSampleRight (n₁ := n₁) (restrictSampleRight z.1) = z.1 := by
        cases hzs : z.1 with
        | mk zp zn zdisj =>
          have hp_eq : (embedSampleRight (n₁ := n₁) (restrictSampleRight ⟨zp, zn, zdisj⟩)).pos = zp := by
            funext v; apply propext
            constructor
            · rintro ⟨hv, h⟩
              dsimp [restrictSampleRight] at h
              have heqv : (⟨v.val - n₁ + n₁, by omega⟩ : Fin (n₁ + n₂)) = v :=
                Fin.ext (by dsimp; omega)
              rwa [heqv] at h
            · intro h
              have hv := (hret.1 v (by rw [hzs]; exact h)).1
              have heqv : (⟨v.val - n₁ + n₁, by omega⟩ : Fin (n₁ + n₂)) = v :=
                Fin.ext (by dsimp; omega)
              exact ⟨hv, by dsimp [restrictSampleRight]; rwa [heqv]⟩
          have hn_eq : (embedSampleRight (n₁ := n₁) (restrictSampleRight ⟨zp, zn, zdisj⟩)).neg = zn := by
            funext v; apply propext
            constructor
            · rintro ⟨hv, h⟩
              dsimp [restrictSampleRight] at h
              have heqv : (⟨v.val - n₁ + n₁, by omega⟩ : Fin (n₁ + n₂)) = v :=
                Fin.ext (by dsimp; omega)
              rwa [heqv] at h
            · intro h
              have hv := (hret.2 v (by rw [hzs]; exact h)).1
              have heqv : (⟨v.val - n₁ + n₁, by omega⟩ : Fin (n₁ + n₂)) = v :=
                Fin.ext (by dsimp; omega)
              exact ⟨hv, by dsimp [restrictSampleRight]; rwa [heqv]⟩
          cases hemb : embedSampleRight (n₁ := n₁) (restrictSampleRight ⟨zp, zn, zdisj⟩) with
          | mk ep en edisj =>
            rw [hemb] at hp_eq hn_eq
            dsimp at hp_eq hn_eq
            subst hp_eq; subst hn_eq; rfl
      have hrec_eq : C.reconstruct (embedSampleRight (n₁ := n₁) (restrictSampleRight z.1), z.2) =
          C.reconstruct z := by
        rw [hz_eq]
      constructor
      · intro v hv
        change C.reconstruct (embedSampleRight (n₁ := n₁) (restrictSampleRight z.1), z.2)
          ⟨v.val + n₁, by omega⟩
        rw [hrec_eq]
        have heqv : (⟨v.val + n₁ - n₁, by omega⟩ : Fin n₂) = v := Fin.ext (by dsimp; omega)
        exact hcorr.1 ⟨v.val + n₁, by omega⟩ ⟨by dsimp; omega, by rwa [heqv]⟩
      · intro v hv
        change ¬ C.reconstruct (embedSampleRight (n₁ := n₁) (restrictSampleRight z.1), z.2)
          ⟨v.val + n₁, by omega⟩
        rw [hrec_eq]
        have heqv : (⟨v.val + n₁ - n₁, by omega⟩ : Fin n₂) = v := Fin.ext (by dsimp; omega)
        exact hcorr.2 ⟨v.val + n₁, by omega⟩ ⟨by dsimp; omega, by rwa [heqv]⟩
    proper := by
      intro z
      obtain ⟨c, r, hBeq⟩ := C.proper (embedSampleRight (n₁ := n₁) z.1, z.2)
      by_cases hc : c.val < n₁
      · refine ⟨⟨0, hn₂⟩, (-1 : Int), fun v => ?_⟩
        dsimp only
        rw [hBeq ⟨v.val + n₁, by omega⟩]
        dsimp [Ball]
        constructor
        · rintro ⟨_, hw⟩
          have hiff := not_within_disjUnion_cross hw
          have hlt := hiff.mp hc
          dsimp at hlt
          omega
        · rintro ⟨hge, _⟩; omega
      · refine ⟨⟨c.val - n₁, by omega⟩, r, fun v => ?_⟩
        dsimp only
        rw [hBeq ⟨v.val + n₁, by omega⟩]
        dsimp [Ball]
        have hceq : (⟨c.val - n₁ + n₁, by omega⟩ : Fin (n₁ + n₂)) = c := Fin.ext (by dsimp; omega)
        constructor
        · rintro ⟨hr, hw⟩
          rw [← hceq] at hw
          exact ⟨hr, (within_disjUnion_right (G₁ := G₁) (G₂ := G₂)).mpr hw⟩
        · rintro ⟨hr, hw⟩
          have hw' := (within_disjUnion_right (G₁ := G₁) (G₂ := G₂)).mp hw
          rw [hceq] at hw'
          exact ⟨hr, hw'⟩
  }
  refine ⟨C₂, ?_, ?_⟩
  · intro s hr
    exact Nat.le_trans (setCard_restrict_right _)
      (hpos (embedSampleRight (n₁ := n₁) s) (hreal_embed s hr))
  · intro s hr
    exact Nat.le_trans (setCard_restrict_right _)
      (hneg (embedSampleRight (n₁ := n₁) s) (hreal_embed s hr))

end DisjointUnion

/-! ## Section 4: Combined `3/2 * t` Split Positive+Negative Budget Lower Bound -/

section CombinedSplitBudgetLowerBound

/-- **Combined `3/2 * t` Split Positive+Negative Budget Lower Bound**:
    For every treewidth `t ≥ 5` and every auxiliary bit budget `b : Nat`, there exists a
    finite nonempty graph `G` (the disjoint union `G_neg ⊔ G_pos`) with `TreewidthAtMost G t`
    such that EVERY proper compression scheme `C : ProperCompression n G k b` with
    `PosPointsAtMost C kPos` and `NegPointsAtMost C kNeg` satisfies simultaneously:
    - `t ≤ kNeg + 3` (`kNeg ≥ t - 3`),
    - `t ≤ 2 * kPos + 4` (`kPos ≥ (t - 3) / 2`), and therefore
    - `3 * t ≤ 2 * (kPos + kNeg) + 10` (strictly exceeding `t + 1` for all `t ≥ 13`). -/
theorem proper_split_budget_three_halves_lower_bound (t b : Nat) (ht : 5 ≤ t) :
    ∃ (n : Nat) (G : Graph n),
      1 ≤ n ∧ TreewidthAtMost G t ∧
      ∀ (k kPos kNeg : Nat),
        (∃ C : ProperCompression n G k b, PosPointsAtMost C kPos ∧ NegPointsAtMost C kNeg) →
        t ≤ kNeg + 3 ∧ t ≤ 2 * kPos + 4 ∧ 3 * t ≤ 2 * (kPos + kNeg) + 10 := by
  obtain ⟨n₁, G₁, hn₁, htw₁, hno₁⟩ := proper_neg_points_linear_lower_bound t b (by omega)
  obtain ⟨n₂, G₂, hn₂, htw₂, hno₂⟩ := proper_pos_points_linear_lower_bound t b ht
  refine ⟨n₁ + n₂, disjUnion G₁ G₂, by omega, disjUnion_treewidth htw₁ htw₂, ?_⟩
  intro k kPos kNeg ⟨C, hpos, hneg⟩
  obtain ⟨C₁, _, hneg₁⟩ := restrictLeft_proper hn₁ C hpos hneg
  obtain ⟨C₂, hpos₂, _⟩ := restrictRight_proper hn₂ C hpos hneg
  have hneg_lb : t ≤ kNeg + 3 := by
    apply Classical.byContradiction
    intro hlt
    exact hno₁ k kNeg (by omega) ⟨C₁, hneg₁⟩
  have hpos_lb : t ≤ 2 * kPos + 4 := by
    apply Classical.byContradiction
    intro hlt
    exact hno₂ k kPos (by omega) ⟨C₂, hpos₂⟩
  exact ⟨hneg_lb, hpos_lb, by omega⟩

/-- Corollary: for all `t ≥ 13` and any bit budget `b`, the sum of worst-case positive and
    negative witness budgets `kPos + kNeg` strictly exceeds the VC-dimension `t + 1`. -/
theorem proper_split_budget_beats_vcdim (t b : Nat) (ht : 13 ≤ t) :
    ∃ (n : Nat) (G : Graph n),
      1 ≤ n ∧ TreewidthAtMost G t ∧
      ∀ (k kPos kNeg : Nat),
        (∃ C : ProperCompression n G k b, PosPointsAtMost C kPos ∧ NegPointsAtMost C kNeg) →
        t + 1 < kPos + kNeg := by
  obtain ⟨n, G, hn, htw, hlb⟩ := proper_split_budget_three_halves_lower_bound t b (by omega)
  refine ⟨n, G, hn, htw, ?_⟩
  intro k kPos kNeg hC
  have ⟨_, _, hsum⟩ := hlb k kPos kNeg hC
  omega

end CombinedSplitBudgetLowerBound

end Research.Compact.ProperPositiveLowerBound
