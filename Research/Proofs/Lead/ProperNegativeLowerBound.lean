import Research.Proofs.Lead.LowerBound
import Research.Proofs.Lead.ExactVCDimAndSeparation
import Research.Proofs.Lead.Improved7

namespace Research.Compact.ProperNegativeLowerBound
open Lead Nested UniqueHit Tree2t Forest1 PathAdhesion Improved8 LowerBound ExactVCDimAndSeparation Improved7

/-!
# Unconditional Linear `Ω(t)` Negative-Witness Lower Bounds for Proper Graph-Ball Compression

This module establishes that **properness** forces linearly many negative sample witnesses
(`k_neg = Ω(t)`) for graph-ball sample compression on treewidth-`t` graphs—even with an
**arbitrarily large** total point budget `k` and **arbitrarily large** auxiliary bit budget `b`—
in sharp contrast to *improper* compression, which requires `k_neg = 0` negative witnesses for
every treewidth `t ≥ 1`.

Main results:
1. **`no_positive_only_proper_ge_2` / `no_proper_positive_only_ge_2`** (Sharp `t ≥ 2` Dichotomy):
   On `K_{2, M}` (`TreewidthAtMost (k2mGraph M) 2`), for every `t ≥ 2` and every bit budget `b`,
   no proper compression scheme with `0` negative witnesses exists for ANY point budget `k`.
2. **`proper_neg_points_linear_lower_bound`** (Unconditional Linear `Ω(t)` Negative-Witness Bound):
   Via an exact-sum apex-spider graph of treewidth `≤ t`, for every `t ≥ 4` and every bit budget
   `b`, there exists a nonempty graph `G` with `TreewidthAtMost G t` admitting NO proper
   compression scheme with `kNeg ≤ t - 4` negative witnesses (forcing `k_neg ≥ t - 3`) for ANY
   point budget `k`.
3. **`improper_positive_only_2t_plus_3`** & **`proper_vs_improper_neg_witness_separation`**:
   Certifies that improper compression on every `TreewidthAtMost G t` (`t ≥ 1`) graph succeeds
   with `k_neg = 0` (positive-only, `k ≤ 2t + 3`), isolating properness as the exact cause of
   the `Ω(t)` negative-witness barrier.
-/

/-! ## Section 1: Negative-Witness Predicates & Master Pigeonhole Lemma -/

section NegativeWitnessPigeonhole

/-- A proper sample compression scheme uses at most `kNeg` negative points on every realizable sample. -/
def NegPointsAtMost {n : Nat} {G : Graph n} {k b : Nat}
    (C : ProperCompression n G k b) (kNeg : Nat) : Prop :=
  ∀ s, Realizable G s → setCard (C.compress s).1.neg ≤ kNeg

/-- A general (possibly improper) sample compression scheme uses at most `kNeg` negative points
    on every realizable sample. -/
def SampleNegPointsAtMost {n : Nat} {G : Graph n} {k b : Nat}
    (C : SampleCompression n G k b) (kNeg : Nat) : Prop :=
  ∀ s, Realizable G s → setCard (C.compress s).1.neg ≤ kNeg

theorem negPointsAtMost_zero_iff_positiveOnly {n k b : Nat} {G : Graph n}
    (C : ProperCompression n G k b) :
    NegPointsAtMost C 0 ↔ ProperPositiveOnly C := by
  classical
  constructor
  · intro h s hr v hv
    have hcard := h s hr
    have hmem : v ∈ elems (C.compress s).1.neg := (mem_elems _ v).mpr hv
    have hpos : 1 ≤ (elems (C.compress s).1.neg).length := by
      cases he : elems (C.compress s).1.neg with
      | nil => rw [he] at hmem; cases hmem
      | cons _ _ => simp
    change (elems (C.compress s).1.neg).length ≤ 0 at hcard
    omega
  · intro h s hr
    have hc := card_cover (C.compress s).1.neg [] (fun v hv => False.elim (h s hr v hv))
    simpa using hc

theorem sampleNegPointsAtMost_zero_iff_positiveOnly {n k b : Nat} {G : Graph n}
    (C : SampleCompression n G k b) :
    SampleNegPointsAtMost C 0 ↔ PositiveOnly C := by
  classical
  constructor
  · intro h s hr v hv
    have hcard := h s hr
    have hmem : v ∈ elems (C.compress s).1.neg := (mem_elems _ v).mpr hv
    have hpos : 1 ≤ (elems (C.compress s).1.neg).length := by
      cases he : elems (C.compress s).1.neg with
      | nil => rw [he] at hmem; cases hmem
      | cons _ _ => simp
    change (elems (C.compress s).1.neg).length ≤ 0 at hcard
    omega
  · intro h s hr
    have hc := card_cover (C.compress s).1.neg [] (fun v hv => False.elim (h s hr v hv))
    simpa using hc

theorem treewidth_mono {n t₁ t₂ : Nat} {G : Graph n}
    (htw : TreewidthAtMost G t₁) (hle : t₁ ≤ t₂) : TreewidthAtMost G t₂ := by
  obtain ⟨a, ⟨D⟩⟩ := htw
  exact ⟨a, ⟨{
    forest := D.forest
    root := D.root
    root_unique := D.root_unique
    bags := D.bags
    vertex_covered := D.vertex_covered
    edge_covered := D.edge_covered
    width_bound := fun i => Nat.le_trans (D.width_bound i) (by omega)
    occurrences_connected := D.occurrences_connected
  }⟩⟩

private theorem nodup_map_inj' {α β : Type} (f : α → β) (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: as, h => by
    obtain ⟨ha, htail⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_inj' f hinj htail⟩
    intro hmem
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
    exact ha (hinj b a hfb ▸ hb)

private theorem nodup_append_disjoint' {α : Type} {l₁ l₂ : List α}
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

private theorem nodup_flatMap_disj' {α β : Type} {xs : List α} (f : α → List β)
    (hxs : xs.Nodup) (hf : ∀ x ∈ xs, (f x).Nodup)
    (hdisj : ∀ x ∈ xs, ∀ y ∈ xs, ∀ z, z ∈ f x → z ∈ f y → x = y) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    obtain ⟨ha, htail⟩ := List.nodup_cons.mp hxs
    rw [List.flatMap_cons]
    refine nodup_append_disjoint' (hf a List.mem_cons_self)
      (ih htail (fun x hx => hf x (List.mem_cons_of_mem a hx))
        (fun x hx y hy z zx zy =>
          hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) z zx zy))
      ?_
    intro z hza hzrest
    obtain ⟨b, hb, hzb⟩ := List.mem_flatMap.mp hzrest
    have eq := hdisj a List.mem_cons_self b (List.mem_cons_of_mem a hb) z hza hzb
    exact ha (eq ▸ hb)

private theorem finRange_nodup' : ∀ m : Nat, (List.finRange m).Nodup
  | 0 => List.nodup_nil
  | m + 1 => by
    rw [List.finRange_succ, List.nodup_cons]
    exact ⟨by simp [Fin.succ_ne_zero],
           nodup_map_inj' Fin.succ (fun _ _ e => Fin.succ_inj.mp e) (finRange_nodup' m)⟩

private theorem sum_map_const' {α : Type} (xs : List α) (f : α → Nat) (C : Nat)
    (hf : ∀ x ∈ xs, f x = C) : (xs.map f).sum = xs.length * C := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons,
               hf a List.mem_cons_self,
               ih (fun x hx => hf x (List.mem_cons_of_mem a hx))]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem pow_mono_base' {a b : Nat} (hab : a ≤ b) :
    ∀ r : Nat, a ^ r ≤ b ^ r
  | 0 => Nat.le_refl 1
  | r + 1 => by
    simp only [Nat.pow_succ]
    exact Nat.mul_le_mul (pow_mono_base' hab r) hab

private theorem pow_mono_exp' {L : Nat} (hL : 1 ≤ L) {a b : Nat} (hab : a ≤ b) :
    L ^ a ≤ L ^ b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    rw [Nat.pow_succ]
    exact Nat.le_trans ih (Nat.le_mul_of_pos_right _ hL)

private def allSublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (allSublists xs).map (x :: ·) ++ allSublists xs

private theorem allSublists_length {α : Type} :
    ∀ (xs : List α), (allSublists xs).length = 2 ^ xs.length
  | [] => rfl
  | _ :: xs => by
    simp only [allSublists, List.length_append, List.length_map, List.length_cons,
               allSublists_length xs, Nat.pow_succ]
    omega

private theorem filter_mem_allSublists {α : Type} (pred : α → Bool) :
    ∀ (xs : List α), xs.filter pred ∈ allSublists xs
  | [] => by simp [allSublists]
  | x :: xs => by
    have ih := filter_mem_allSublists pred xs
    by_cases h : pred x
    · simp only [List.filter_cons, h, ↓reduceIte, allSublists, List.mem_append, List.mem_map]
      exact Or.inl ⟨xs.filter pred, ih, rfl⟩
    · simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, allSublists, List.mem_append]
      exact Or.inr ih

private def sublistsLenN {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | r + 1, x :: xs => (sublistsLenN r xs).map (x :: ·) ++ sublistsLenN (r + 1) xs

private def binomN : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, r + 1 => binomN m r + binomN m (r + 1)

private theorem sublistsLenN_length {α : Type} :
    ∀ (r : Nat) (xs : List α), (sublistsLenN r xs).length = binomN xs.length r
  | 0, _ => by simp [sublistsLenN, binomN]
  | _ + 1, [] => by simp [sublistsLenN, binomN]
  | r + 1, _ :: xs => by
    simp [sublistsLenN, binomN, sublistsLenN_length r xs, sublistsLenN_length (r + 1) xs]

private theorem filter_mem_sublistsLenN {α : Type} (pred : α → Bool) :
    ∀ (xs : List α), xs.filter pred ∈ sublistsLenN (xs.filter pred).length xs
  | [] => by simp [sublistsLenN]
  | x :: xs => by
    have ih := filter_mem_sublistsLenN pred xs
    by_cases h : pred x
    · simp only [List.filter_cons, h, ↓reduceIte, List.length_cons, sublistsLenN,
                 List.mem_append, List.mem_map]
      exact Or.inl ⟨xs.filter pred, ih, rfl⟩
    · simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte]
      cases hlen : (xs.filter pred).length with
      | zero =>
        rw [List.length_eq_zero_iff.mp hlen]
        simp [sublistsLenN]
      | succ r =>
        rw [hlen] at ih
        simp only [sublistsLenN, List.mem_append]
        exact Or.inr ih

private theorem binomN_le_pow : ∀ (L r : Nat), binomN L r ≤ L ^ r
  | _, 0 => by simp [binomN]
  | 0, r + 1 => by simp [binomN]
  | L + 1, r + 1 => by
    simp only [binomN]
    have ih1 := binomN_le_pow L r
    have ih2 := binomN_le_pow L (r + 1)
    have hmono : L ^ r ≤ (L + 1) ^ r := pow_mono_base' (by omega) r
    have h1 : binomN L r + binomN L (r + 1) ≤ (L + 1) ^ r + L * (L + 1) ^ r := by
      have h2 : L ^ (r + 1) ≤ L * (L + 1) ^ r := by
        rw [Nat.pow_succ, Nat.mul_comm]
        exact Nat.mul_le_mul_left L hmono
      omega
    have hsplit : (L + 1) ^ (r + 1) = (L + 1) ^ r + L * (L + 1) ^ r := by
      rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.add_comm, Nat.mul_comm ((L + 1) ^ r) L]
    omega

private def allBitWordsN : Nat → List (List Bool)
  | 0 => [[]]
  | d + 1 => (allBitWordsN d).map (false :: ·) ++ (allBitWordsN d).map (true :: ·)

private theorem allBitWordsN_length : ∀ d : Nat, (allBitWordsN d).length = 2 ^ d
  | 0 => rfl
  | d + 1 => by
    simp only [allBitWordsN, List.length_append, List.length_map, allBitWordsN_length d,
               Nat.pow_succ]
    omega

private theorem mem_allBitWordsN : ∀ (bs : List Bool), bs ∈ allBitWordsN bs.length
  | [] => by simp [allBitWordsN]
  | false :: bs => by
    simp only [List.length_cons, allBitWordsN, List.mem_append, List.mem_map]
    exact Or.inl ⟨bs, mem_allBitWordsN bs, rfl⟩
  | true :: bs => by
    simp only [List.length_cons, allBitWordsN, List.mem_append, List.mem_map]
    exact Or.inr ⟨bs, mem_allBitWordsN bs, rfl⟩

private def allBitListsUpToN (b : Nat) : List (List Bool) :=
  (List.range (b + 1)).flatMap allBitWordsN

private theorem mem_allBitListsUpToN {b : Nat} {bs : List Bool} (hb : bs.length ≤ b) :
    bs ∈ allBitListsUpToN b := by
  unfold allBitListsUpToN
  rw [List.mem_flatMap]
  exact ⟨bs.length, List.mem_range.mpr (by omega), mem_allBitWordsN bs⟩

private theorem allBitListsUpToN_length_le :
    ∀ b : Nat, (allBitListsUpToN b).length ≤ 2 ^ (b + 1)
  | 0 => by decide
  | b + 1 => by
    unfold allBitListsUpToN
    rw [List.range_succ, List.flatMap_append, List.length_append]
    have ih := allBitListsUpToN_length_le b
    unfold allBitListsUpToN at ih
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, allBitWordsN_length,
               Nat.pow_succ]
    omega

private def allProperMsgReprs {n : Nat} (Pc Nc : List (Fin n)) (kNeg b : Nat) :
    List (List (Fin n) × List (Fin n) × List Bool) :=
  (allSublists Pc).flatMap fun P =>
    (List.range (kNeg + 1)).flatMap fun rNeg =>
      (sublistsLenN rNeg Nc).flatMap fun N =>
        (allBitListsUpToN b).map fun bits => (P, N, bits)

private theorem allProperMsgReprs_length_le {n : Nat} (Pc Nc : List (Fin n)) (kNeg b : Nat) :
    (allProperMsgReprs Pc Nc kNeg b).length ≤
      (2 ^ Pc.length) * (kNeg + 1) * ((max 1 Nc.length) ^ kNeg) * (2 ^ (b + 1)) := by
  let M := max 1 Nc.length
  have hM1 : 1 ≤ M := Nat.le_max_left 1 Nc.length
  have hNcM : Nc.length ≤ M := Nat.le_max_right 1 Nc.length
  unfold allProperMsgReprs
  have h1 : (allSublists Pc).length = 2 ^ Pc.length := allSublists_length Pc
  have hrhs : (2 ^ Pc.length) * (kNeg + 1) * (M ^ kNeg) * (2 ^ (b + 1)) =
      (allSublists Pc).length * ((kNeg + 1) * (M ^ kNeg) * (2 ^ (b + 1))) := by
    rw [h1, ← Nat.mul_assoc, ← Nat.mul_assoc]
  change _ ≤ (2 ^ Pc.length) * (kNeg + 1) * (M ^ kNeg) * (2 ^ (b + 1))
  rw [hrhs]
  apply flatMap_length_le (allSublists Pc) _ ((kNeg + 1) * (M ^ kNeg) * (2 ^ (b + 1)))
  intro P _
  have h2 : (List.range (kNeg + 1)).length = kNeg + 1 := List.length_range
  have hrhs2 : (kNeg + 1) * (M ^ kNeg) * (2 ^ (b + 1)) =
      (List.range (kNeg + 1)).length * ((M ^ kNeg) * (2 ^ (b + 1))) := by
    rw [h2, ← Nat.mul_assoc]
  rw [hrhs2]
  apply flatMap_length_le (List.range (kNeg + 1)) _ ((M ^ kNeg) * (2 ^ (b + 1)))
  intro rNeg hrNeg
  have hr_le : rNeg ≤ kNeg := by have := List.mem_range.mp hrNeg; omega
  refine Nat.le_trans (flatMap_length_le (sublistsLenN rNeg Nc) _ (2 ^ (b + 1)) ?_) ?_
  · intro N _
    rw [List.length_map]
    exact allBitListsUpToN_length_le b
  · rw [sublistsLenN_length]
    apply Nat.mul_le_mul_right
    calc
      binomN Nc.length rNeg ≤ Nc.length ^ rNeg := binomN_le_pow Nc.length rNeg
      _ ≤ M ^ rNeg := pow_mono_base' hNcM rNeg
      _ ≤ M ^ kNeg := pow_mono_exp' hM1 hr_le

/-- Master pigeonhole impossibility theorem for proper negative-witness compression:
    if a family `samples : Fin S → Sample n` of realizable samples has positive supports inside
    `P_list`, negative supports inside `N_list`, and no single graph ball realizes two distinct
    samples, then whenever `(2^|P_list|) * (kNeg + 1) * (max 1 |N_list|)^kNeg * 2^(b+1) < S`,
    no `ProperCompression n G k b` can have `NegPointsAtMost C kNeg` (for ANY `k : Nat`). -/
theorem no_proper_neg_compression_of_incompat {n k b kNeg S : Nat} {G : Graph n}
    (P_list N_list : List (Fin n)) (samples : Fin S → Sample n)
    (hreal : ∀ i : Fin S, Realizable G (samples i))
    (hpos_sub : ∀ (i : Fin S) (v : Fin n), (samples i).pos v → v ∈ P_list)
    (hneg_sub : ∀ (i : Fin S) (v : Fin n), (samples i).neg v → v ∈ N_list)
    (hincompat : ∀ i j : Fin S, i ≠ j →
      ∀ B : VertexSet n, IsBall G B → Realizes B (samples i) → Realizes B (samples j) → False)
    (hcount : (2 ^ P_list.length) * (kNeg + 1) * ((max 1 N_list.length) ^ kNeg) * (2 ^ (b + 1)) < S) :
    ¬ ∃ C : ProperCompression n G k b, NegPointsAtMost C kNeg := by
  classical
  rintro ⟨C, hneg_bound⟩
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
    nodup_map_inj' repr hinj (finRange_nodup' S)
  have hrepr_sub : (List.finRange S).map repr ⊆ allProperMsgReprs Pc Nc kNeg b := by
    intro item hitem
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hitem
    have hr := hreal i
    let z := C.compress (samples i)
    have hret := C.retained (samples i) hr
    have hbts := C.bits_bound (samples i) hr
    have hneg_le : (elems z.1.neg).length ≤ kNeg := hneg_bound (samples i) hr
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
    unfold allProperMsgReprs
    rw [List.mem_flatMap]
    refine ⟨elems z.1.pos, ?_, ?_⟩
    · rw [hP_eq]; exact filter_mem_allSublists _ Pc
    · rw [List.mem_flatMap]
      refine ⟨(elems z.1.neg).length, List.mem_range.mpr (by omega), ?_⟩
      rw [List.mem_flatMap]
      refine ⟨elems z.1.neg, ?_, ?_⟩
      · rw [hN_eq]; exact filter_mem_sublistsLenN _ Nc
      · rw [List.mem_map]
        exact ⟨z.2, mem_allBitListsUpToN hbts, rfl⟩
  have hcov := cover hrepr_nodup hrepr_sub
  rw [List.length_map, List.length_finRange] at hcov
  have hcap := allProperMsgReprs_length_le Pc Nc kNeg b
  have hpowP : 2 ^ Pc.length ≤ 2 ^ P_list.length := pow_mono_exp' (by decide) hPc_le
  have hmaxN : max 1 Nc.length ≤ max 1 N_list.length := by omega
  have hpowN : (max 1 Nc.length) ^ kNeg ≤ (max 1 N_list.length) ^ kNeg :=
    pow_mono_base' hmaxN kNeg
  have hcap2 : (allProperMsgReprs Pc Nc kNeg b).length ≤
      (2 ^ P_list.length) * (kNeg + 1) * ((max 1 N_list.length) ^ kNeg) * (2 ^ (b + 1)) := by
    refine Nat.le_trans hcap ?_
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ hpowP) hpowN)
  omega

end NegativeWitnessPigeonhole

/-! ## Section 2: Sharp `t ≥ 2` Positive-Only Impossibility (`K_{2, M}` Dichotomy) -/

section K2MDichotomy

/-- Complete bipartite graph `K_{2, M}` on `M + 2` vertices:
    vertices `0, 1` are the two apices `{a, b}` and vertices `2, ..., M + 1` are the `M`
    degree-2 vertices adjacent to both `0` and `1`. -/
def k2mGraph (M : Nat) : Graph (M + 2) where
  adj u v := (u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2)
  symmetric _ _ h := h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)
  loopless _ h := by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

theorem k2mGraph_treewidth_two {M : Nat} (hM : 1 ≤ M) :
    TreewidthAtMost (k2mGraph M) 2 := by
  let Fstar : ForestWitness M M := {
    parent := fun i => if i.val = 0 then none else some ⟨0, hM⟩
    depth := fun i => if i.val = 0 then 0 else 1
    depth_lt := fun i => by
      split
      · omega
      · next hne => have := i.isLt; omega
    root_depth := fun i hi => by split at hi <;> simp_all
    parent_depth := fun u v huv => by
      split at huv
      · cases huv
      · next hne => injection huv with hu; subst hu; simp [hne]
  }
  let bagFn (i : Fin M) (v : Fin (M + 2)) : Prop :=
    v.val = 0 ∨ v.val = 1 ∨ v.val = i.val + 2
  let idxTree : Graph M := Graph.mk
    (fun i j => ParentStep Fstar i j ∨ ParentStep Fstar j i)
    (fun _ _ h => h.symm)
    (by
      intro i h
      rcases h with h | h <;> (have := Fstar.parent_depth i i h; omega))
  refine ⟨M, ⟨{
    forest := Fstar
    root := ⟨0, hM⟩
    root_unique := fun v => by
      constructor
      · intro hv; dsimp [Fstar] at hv; split at hv
        · next h0 => exact Fin.ext h0
        · cases hv
      · intro hv; subst hv; simp [Fstar]
    bags := bagFn
    vertex_covered := fun v => by
      by_cases hv : v.val < 2
      · refine ⟨⟨0, hM⟩, ?_⟩
        dsimp [bagFn]; omega
      · refine ⟨⟨v.val - 2, by have := v.isLt; omega⟩, ?_⟩
        dsimp [bagFn]; omega
    edge_covered := fun u v hadj => by
      rcases hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · refine ⟨⟨v.val - 2, by have := v.isLt; omega⟩, ?_, ?_⟩
        · dsimp [bagFn]; omega
        · dsimp [bagFn]; omega
      · refine ⟨⟨u.val - 2, by have := u.isLt; omega⟩, ?_, ?_⟩
        · dsimp [bagFn]; omega
        · dsimp [bagFn]; omega
    width_bound := fun i => by
      have hc := card_cover (bagFn i)
        [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨i.val + 2, by omega⟩] (by
          intro v hv
          dsimp [bagFn] at hv
          rcases hv with h0 | h1 | h2
          · exact List.mem_cons.mpr (Or.inl (Fin.ext h0))
          · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (Fin.ext h1))))
          · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (Fin.ext h2)))))))
      simpa using hc
    occurrences_connected := fun v i₁ i₂ h₁ h₂ => by
      let subG := Graph.mk
        (fun x y => idxTree.adj x y ∧ bagFn x v ∧ bagFn y v)
        (fun x y h => ⟨idxTree.symmetric x y h.1, h.2.2, h.2.1⟩)
        (fun x h => idxTree.loopless x h.1)
      by_cases hv : v.val < 2
      · have hbag_all : ∀ x, bagFn x v := fun x => by dsimp [bagFn]; omega
        have step_root : ∀ x : Fin M, ∃ r, Within subG r x ⟨0, hM⟩ := by
          intro x
          by_cases hx0 : x.val = 0
          · have : x = ⟨0, hM⟩ := Fin.ext hx0
            subst this; exact ⟨0, rfl⟩
          · have hpar : Fstar.parent x = some ⟨0, hM⟩ := by dsimp [Fstar]; rw [if_neg hx0]
            exact ⟨1, Or.inr ⟨⟨0, hM⟩, ⟨Or.inr hpar, hbag_all x, hbag_all _⟩, rfl⟩⟩
        obtain ⟨r₁, hr₁⟩ := step_root i₁
        obtain ⟨r₂, hr₂⟩ := step_root i₂
        have hr₂_sym : Within subG r₂ ⟨0, hM⟩ i₂ := by
          have aux : ∀ {d : Nat} {x y : Fin M}, Within subG d x y → Within subG d y x := by
            intro d
            induction d with
            | zero => intro x y h; exact h.symm
            | succ d ih =>
              intro x y h
              rcases h with h | ⟨w, hxw, hwy⟩
              · exact Or.inl (ih h)
              · have h1 := ih hwy
                have h2 : Within subG 1 w x := Or.inr ⟨x, subG.symmetric x w hxw, rfl⟩
                simpa [Nat.add_comm] using within_join h1 h2
          exact aux hr₂
        exact ⟨r₁ + r₂, within_join hr₁ hr₂_sym⟩
      · have heq1 : i₁.val + 2 = v.val := by dsimp [bagFn] at h₁; omega
        have heq2 : i₂.val + 2 = v.val := by dsimp [bagFn] at h₂; omega
        have hi : i₁ = i₂ := Fin.ext (by omega)
        subst hi
        exact ⟨0, rfl⟩
  }⟩⟩

/-- Sample `s_i` on `K_{2, M}`: positive set `{0, 1}` and negative set `{v_j | j ≠ i}`. -/
def k2mSample (M : Nat) (i : Fin M) : Sample (M + 2) where
  pos := fun v => v.val < 2
  neg := fun v => 2 ≤ v.val ∧ v.val ≠ i.val + 2
  disjoint := fun _ ⟨hp, hn⟩ => by omega

theorem k2mSample_realizable (M : Nat) (i : Fin M) :
    Realizable (k2mGraph M) (k2mSample M i) := by
  let c : Fin (M + 2) := ⟨i.val + 2, by omega⟩
  refine ⟨Ball (k2mGraph M) c 1, ⟨c, 1, fun _ => Iff.rfl⟩, ?_, ?_⟩
  · intro v hv
    refine ⟨by decide, Or.inr ⟨v, ?_, rfl⟩⟩
    exact Or.inr ⟨by dsimp [c]; omega, hv⟩
  · intro v ⟨hv2, hvne⟩ ⟨_, hw⟩
    rcases hw with rfl | ⟨x, hcx, hxv⟩
    · exact hvne rfl
    · cases hxv
      rcases hcx with ⟨h1, _⟩ | ⟨_, h2⟩
      · dsimp [c] at h1; omega
      · omega

theorem k2mSample_incompat {M : Nat} (hM : 1 ≤ M) (i j : Fin M) (hne : i ≠ j)
    (B : VertexSet (M + 2)) (hB : IsBall (k2mGraph M) B)
    (hi : Realizes B (k2mSample M i)) (hj : Realizes B (k2mSample M j)) : False := by
  obtain ⟨c, r, hBeq⟩ := hB
  have h0 : Ball (k2mGraph M) c r ⟨0, by omega⟩ := (hBeq _).mp (hi.1 _ (by dsimp [k2mSample]; omega))
  have h1 : Ball (k2mGraph M) c r ⟨1, by omega⟩ := (hBeq _).mp (hi.1 _ (by dsimp [k2mSample]; omega))
  have hr : 0 ≤ r := h0.1
  have hno_v : ∀ l : Fin M, ¬ Ball (k2mGraph M) c r ⟨l.val + 2, by omega⟩ := by
    intro l hmem
    have hBl : B ⟨l.val + 2, by omega⟩ := (hBeq _).mpr hmem
    by_cases hli : l = i
    · have hlj : l ≠ j := fun e => hne (hli ▸ e)
      exact hj.2 _ ⟨by dsimp; omega, fun e => hlj (Fin.ext (by dsimp at e; omega))⟩ hBl
    · exact hi.2 _ ⟨by dsimp; omega, fun e => hli (Fin.ext (by dsimp at e; omega))⟩ hBl
  by_cases hc : c.val < 2
  · have hpos_rad : 1 ≤ r.toNat := by
      by_cases hc0 : c.val = 0
      · cases hrad : r.toNat with
        | zero =>
          have hw := h1.2
          rw [hrad] at hw
          dsimp [Within] at hw
          have : c.val = 1 := congrArg Fin.val hw
          omega
        | succ _ => omega
      · cases hrad : r.toNat with
        | zero =>
          have hw := h0.2
          rw [hrad] at hw
          dsimp [Within] at hw
          have : c.val = 0 := congrArg Fin.val hw
          omega
        | succ _ => omega
    have hw1 : Within (k2mGraph M) 1 c ⟨2, by omega⟩ :=
      Or.inr ⟨⟨2, by omega⟩, Or.inl ⟨hc, by dsimp; omega⟩, rfl⟩
    have hwR : Within (k2mGraph M) r.toNat c ⟨2, by omega⟩ := within_mono hw1 hpos_rad
    exact hno_v ⟨0, hM⟩ ⟨hr, hwR⟩
  · have hself : Within (k2mGraph M) r.toNat c ⟨(c.val - 2) + 2, by omega⟩ := by
      have hceq : c = ⟨(c.val - 2) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [← hceq]
      exact within_mono (show Within (k2mGraph M) 0 c c from rfl) (Nat.zero_le _)
    exact hno_v ⟨c.val - 2, by have := c.isLt; omega⟩ ⟨hr, hself⟩

/-- **Sharp `t ≥ 2` Positive-Only Impossibility (`K_{2, M}` Dichotomy)**:
    For EVERY treewidth `t ≥ 2` and EVERY bit budget `b : Nat`, there exists a nonempty graph `G`
    with `TreewidthAtMost G t` admitting NO proper compression scheme with `0` negative witnesses
    (`NegPointsAtMost C 0`), regardless of how large the point budget `k : Nat` is. -/
theorem no_positive_only_proper_ge_2 (t b : Nat) (ht : 2 ≤ t) :
    ∃ (n : Nat) (G : Graph n),
      1 ≤ n ∧ TreewidthAtMost G t ∧
      ∀ (k : Nat), ¬ ∃ C : ProperCompression n G k b, NegPointsAtMost C 0 := by
  let M := 4 * 2 ^ (b + 1) + 1
  have hM : 1 ≤ M := Nat.succ_pos _
  refine ⟨M + 2, k2mGraph M, by omega, treewidth_mono (k2mGraph_treewidth_two hM) ht, ?_⟩
  intro k
  let P_list : List (Fin (M + 2)) := [⟨0, by omega⟩, ⟨1, by omega⟩]
  let N_list : List (Fin (M + 2)) := List.finRange (M + 2)
  apply no_proper_neg_compression_of_incompat (k := k) (b := b) (kNeg := 0)
    P_list N_list (k2mSample M)
  · exact k2mSample_realizable M
  · intro i v hv
    dsimp [k2mSample] at hv
    by_cases hv0 : v.val = 0
    · exact List.mem_cons.mpr (Or.inl (Fin.ext hv0))
    · have hv1 : v.val = 1 := by omega
      exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (Fin.ext hv1))))
  · intro _ v _
    exact List.mem_finRange v
  · exact k2mSample_incompat hM
  · dsimp [P_list, N_list, M]
    simp

/-- Equivalent `ProperPositiveOnly` statement of `no_positive_only_proper_ge_2`. -/
theorem no_proper_positive_only_ge_2 (t b : Nat) (ht : 2 ≤ t) :
    ∃ (n : Nat) (G : Graph n),
      1 ≤ n ∧ TreewidthAtMost G t ∧
      ∀ (k : Nat), ¬ ∃ C : ProperCompression n G k b, ProperPositiveOnly C := by
  obtain ⟨n, G, hn, htw, hno⟩ := no_positive_only_proper_ge_2 t b ht
  refine ⟨n, G, hn, htw, ?_⟩
  intro k ⟨C, hpos⟩
  exact hno k ⟨C, (negPointsAtMost_zero_iff_positiveOnly C).mpr hpos⟩

end K2MDichotomy

/-! ## Section 3: Exact-Sum Apex-Spider Graph & Linear `Ω(t)` Negative-Witness Lower Bound -/

section ExactSumApexSpider

private def findIdxOfN {α : Type} [DecidableEq α] : List α → α → Nat
  | [], _ => 0
  | a :: as, x => if x = a then 0 else findIdxOfN as x + 1

private theorem findIdxOfN_lt {α : Type} [DecidableEq α] :
    ∀ {xs : List α} {x : α}, x ∈ xs → findIdxOfN xs x < xs.length
  | [], _, h => nomatch h
  | a :: as, x, h => by
    dsimp [findIdxOfN]
    by_cases hxa : x = a
    · simp [hxa]
    · rw [if_neg hxa]
      have htail : x ∈ as := (List.mem_cons.mp h).resolve_left hxa
      have ih := findIdxOfN_lt htail
      simp; omega

private theorem getElem_findIdxOfN {α : Type} [DecidableEq α] :
    ∀ {xs : List α} {x : α} (h : x ∈ xs),
      xs[findIdxOfN xs x]'(findIdxOfN_lt h) = x
  | [], _, h => nomatch h
  | a :: as, x, h => by
    by_cases hxa : x = a
    · subst hxa; simp [findIdxOfN]
    · have htail : x ∈ as := (List.mem_cons.mp h).resolve_left hxa
      have ih := getElem_findIdxOfN htail
      simp only [findIdxOfN, if_neg hxa, List.getElem_cons_succ]
      exact ih

private theorem findIdxOfN_getElem {α : Type} [DecidableEq α] :
    ∀ (xs : List α), xs.Nodup → ∀ (i : Nat) (hi : i < xs.length),
      findIdxOfN xs (xs[i]'hi) = i
  | [], _, _, hi => by simp at hi
  | a :: as, hnd, 0, _ => by simp [findIdxOfN]
  | a :: as, hnd, i + 1, hi => by
    obtain ⟨ha, htail⟩ := List.nodup_cons.mp hnd
    have hi' : i < as.length := by simp at hi; exact hi
    have hne : as[i]'hi' ≠ a := fun e => ha (e ▸ List.getElem_mem hi')
    simp only [List.getElem_cons_succ, findIdxOfN, if_neg hne]
    rw [findIdxOfN_getElem as htail i hi']

private theorem within_symmN {n : Nat} {G : Graph n} :
    ∀ {r : Nat} {u v : Fin n}, Within G r u v → Within G r v u
  | 0, _, _, rfl => rfl
  | r + 1, _, _, Or.inl h => Or.inl (within_symmN h)
  | r + 1, u, _, Or.inr ⟨x, hux, hxv⟩ => by
    have h1 := within_symmN hxv
    have h2 : Within G 1 x u := Or.inr ⟨u, G.symmetric u x hux, rfl⟩
    simpa [Nat.add_comm] using within_join h1 h2

private theorem within_stepN {n : Nat} {G : Graph n} {u v : Fin n} (h : G.adj u v) :
    Within G 1 u v :=
  Or.inr ⟨v, h, rfl⟩

private theorem phi_le_withinN {n : Nat} {G : Graph n} (f : Fin n → Nat)
    (hlip : ∀ u v, G.adj u v → f v ≤ f u + 1) :
    ∀ (d : Nat) (u v : Fin n), Within G d u v → f v ≤ f u + d
  | 0, _, _, rfl => by omega
  | d + 1, u, v, Or.inl h => by
    have := phi_le_withinN f hlip d u v h; omega
  | d + 1, u, v, Or.inr ⟨x, hux, hxv⟩ => by
    have h1 := hlip u x hux
    have h2 := phi_le_withinN f hlip d x v hxv
    omega

private theorem list_eq_of_getD_eq' {α : Type} (d : α) :
    ∀ {xs ys : List α}, xs.length = ys.length →
      (∀ i < xs.length, xs.getD i d = ys.getD i d) → xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | x :: xs, y :: ys, hlen, hall => by
    have h0 := hall 0 (by simp)
    simp at h0
    subst h0
    congr 1
    apply list_eq_of_getD_eq' d (by simp at hlen; exact hlen)
    intro i hi
    exact hall (i + 1) (by simp; omega)

/-- Number of exact-sum spiders for `m` rays and parameter `L`: `L^(m - 1)`. -/
abbrev spCount (m L : Nat) : Nat := (tuples (m - 1) L).length

theorem spCount_eq (m L : Nat) : spCount m L = L ^ (m - 1) :=
  tuples_length (m - 1) L

def spTuple {m L : Nat} (s : Fin (spCount m L)) : List (Fin L) :=
  (tuples (m - 1) L)[s.val]'s.isLt

theorem spTuple_length {m L : Nat} (s : Fin (spCount m L)) :
    (spTuple s).length = m - 1 :=
  mem_tuples_length (List.getElem_mem s.isLt)

def spPrefixCoord {m L : Nat} (hL : 1 ≤ L) (s : Fin (spCount m L)) (idx : Nat) : Nat :=
  ((spTuple s).getD idx ⟨0, hL⟩).val + 1

theorem spPrefixCoord_bounds {m L : Nat} (hL : 1 ≤ L) (s : Fin (spCount m L)) (idx : Nat) :
    1 ≤ spPrefixCoord hL s idx ∧ spPrefixCoord hL s idx ≤ L := by
  dsimp [spPrefixCoord]
  have hlt := ((spTuple s).getD idx ⟨0, hL⟩).isLt
  omega

def spPrefixSum {m L : Nat} (hL : 1 ≤ L) (s : Fin (spCount m L)) : Nat :=
  ((List.range (m - 1)).map (spPrefixCoord hL s)).sum

private theorem sum_map_bounds {α : Type} (xs : List α) (f : α → Nat) (lo hi : Nat)
    (h : ∀ x ∈ xs, lo ≤ f x ∧ f x ≤ hi) :
    xs.length * lo ≤ (xs.map f).sum ∧ (xs.map f).sum ≤ xs.length * hi := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have ha := h a List.mem_cons_self
    have has := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem spPrefixSum_bounds {m L : Nat} (hL : 1 ≤ L) (s : Fin (spCount m L)) :
    m - 1 ≤ spPrefixSum hL s ∧ spPrefixSum hL s ≤ (m - 1) * L := by
  have hb := sum_map_bounds (List.range (m - 1)) (spPrefixCoord hL s) 1 L
    (fun idx _ => spPrefixCoord_bounds hL s idx)
  rw [List.length_range, Nat.mul_one] at hb
  exact hb

/-- Exact-sum coordinates `r_0, ..., r_{m-1}` with `∑_j r_j = m * L` and `1 ≤ r_j ≤ m * L - 1`. -/
def spR {m L : Nat} (hL : 1 ≤ L) (s : Fin (spCount m L)) (j : Fin m) : Nat :=
  if j.val < m - 1 then spPrefixCoord hL s j.val
  else m * L - spPrefixSum hL s

theorem spR_bounds {m L : Nat} (hm : 2 ≤ m) (hL : 1 ≤ L)
    (s : Fin (spCount m L)) (j : Fin m) :
    1 ≤ spR hL s j ∧ spR hL s j ≤ m * L - 1 := by
  dsimp [spR]
  by_cases hj : j.val < m - 1
  · rw [if_pos hj]
    have hb := spPrefixCoord_bounds hL s j.val
    have h2L : 2 * L ≤ m * L := Nat.mul_le_mul_right L hm
    omega
  · rw [if_neg hj]
    have hps := spPrefixSum_bounds hL s
    have hmul : (m - 1) * L + L = m * L := by
      have h1 : (m - 1) * L + L = ((m - 1) + 1) * L := by rw [Nat.add_mul, Nat.one_mul]
      rw [h1, show (m - 1) + 1 = m by omega]
    omega

private theorem map_finRange_eq_map_range (m : Nat) (f : Nat → Nat) :
    ((List.finRange m).map (fun j : Fin m => f j.val)) = (List.range m).map f := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [List.finRange_succ_last, List.range_succ, List.map_append, List.map_append,
        List.map_map, List.map_cons, List.map_nil, List.map_cons, List.map_nil]
    have hcomp : ((fun j : Fin (k + 1) => f j.val) ∘ Fin.castSucc) = (fun j : Fin k => f j.val) := rfl
    rw [hcomp, ih]; simp

theorem spR_sum {m L : Nat} (hm : 2 ≤ m) (hL : 1 ≤ L) (s : Fin (spCount m L)) :
    ((List.finRange m).map (spR hL s)).sum = m * L := by
  have hm_eq : m = (m - 1) + 1 := by omega
  let f : Nat → Nat := fun idx =>
    if idx < m - 1 then spPrefixCoord hL s idx else m * L - spPrefixSum hL s
  have hmap : (List.finRange m).map (spR hL s) = (List.range m).map f := by
    have : (spR hL s) = (fun j : Fin m => f j.val) := rfl
    rw [this, map_finRange_eq_map_range]
  rw [hmap]
  have hsplit : ((List.range m).map f).sum =
      ((List.range (m - 1)).map f).sum + ([m - 1].map f).sum := by
    have h1 : List.range m = List.range (m - 1) ++ [m - 1] := by
      rw [← List.range_succ]
      exact congrArg List.range (by omega)
    rw [h1, List.map_append, List.sum_append]
  rw [hsplit]
  have hpref : (List.range (m - 1)).map f = (List.range (m - 1)).map (spPrefixCoord hL s) := by
    apply List.map_congr_left
    intro idx hidx
    have hlt : idx < m - 1 := List.mem_range.mp hidx
    dsimp [f]; rw [if_pos hlt]
  rw [hpref]
  have hlast : ([m - 1].map f).sum = m * L - spPrefixSum hL s := by
    simp [f]
  rw [hlast]
  have hps := spPrefixSum_bounds hL s
  have hmul : (m - 1) * L + L = m * L := by
    have h1 : (m - 1) * L + L = ((m - 1) + 1) * L := by rw [Nat.add_mul, Nat.one_mul]
    rw [h1, show (m - 1) + 1 = m by omega]
  change spPrefixSum hL s + (m * L - spPrefixSum hL s) = m * L
  omega

theorem spR_eq_imp_eq {m L : Nat} (hL : 1 ≤ L) {s₁ s₂ : Fin (spCount m L)}
    (heq : ∀ j : Fin m, spR hL s₁ j = spR hL s₂ j) : s₁ = s₂ := by
  have htup_eq : spTuple s₁ = spTuple s₂ := by
    apply list_eq_of_getD_eq' ⟨0, hL⟩ (by rw [spTuple_length, spTuple_length])
    intro idx hidx
    rw [spTuple_length] at hidx
    have hj := heq ⟨idx, by omega⟩
    dsimp [spR] at hj
    rw [if_pos hidx, if_pos hidx] at hj
    dsimp [spPrefixCoord] at hj
    exact Fin.ext (by omega)
  have e1 := findIdxOfN_getElem (tuples (m - 1) L) (tuples_nodup (m - 1) L) s₁.val s₁.isLt
  have e2 := findIdxOfN_getElem (tuples (m - 1) L) (tuples_nodup (m - 1) L) s₂.val s₂.isLt
  change findIdxOfN (tuples (m - 1) L) (spTuple s₁) = s₁.val at e1
  change findIdxOfN (tuples (m - 1) L) (spTuple s₂) = s₂.val at e2
  rw [htup_eq, e2] at e1
  exact Fin.ext e1.symm

private theorem sum_le_eq_imp_all_eq {α : Type} (xs : List α) (f g : α → Nat)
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

def spLegLen {m L : Nat} (hL : 1 ≤ L) (s : Fin (spCount m L)) (j : Fin m) : Nat :=
  2 * (m * L) - spR hL s j

theorem spLegLen_bounds {m L : Nat} (hm : 2 ≤ m) (hL : 1 ≤ L)
    (s : Fin (spCount m L)) (j : Fin m) :
    m * L + 1 ≤ spLegLen hL s j ∧ spLegLen hL s j ≤ 2 * (m * L) - 1 := by
  have hr := spR_bounds hm hL s j
  dsimp [spLegLen]
  omega

/-- Non-apex vertices of the exact-sum apex-spider graph (inducing a forest after deleting
    the `m + 1` apices `{z', h_0, ..., h_{m-1}}`). -/
inductive SpTreeVert (m L : Nat) where
  | baseZ
  | zLeg (s : Fin (spCount m L)) (k : Fin (2 * (m * L) - 1))
  | spiderCenter (s : Fin (spCount m L))
  | zpLeg (s : Fin (spCount m L)) (k : Fin (2 * (m * L) - 1))
  | hLeg (s : Fin (spCount m L)) (j : Fin m) (k : Fin (2 * (m * L)))
  | hRay (j : Fin m) (d : Fin (m * L))
  deriving DecidableEq

/-- Full vertex type: `m + 1` apices (`Option (Fin m)`, where `none` is `z'` and `some j` is `h_j`)
    plus `SpTreeVert m L`. -/
abbrev SpVert (m L : Nat) := Sum (Option (Fin m)) (SpTreeVert m L)

def spParent {m L : Nat} (hm : 2 ≤ m) (hL : 1 ≤ L) : SpTreeVert m L → Option (SpTreeVert m L)
  | .baseZ => none
  | .zLeg s k =>
    if _ : k.val = 0 then some .baseZ
    else some (.zLeg s ⟨k.val - 1, by omega⟩)
  | .spiderCenter s =>
    have hM : 2 ≤ m * L := by
      have : 2 * 1 ≤ m * L := Nat.mul_le_mul hm hL
      omega
    some (.zLeg s ⟨2 * (m * L) - 2, by omega⟩)
  | .zpLeg s k =>
    if _ : k.val = 0 then some (.spiderCenter s)
    else some (.zpLeg s ⟨k.val - 1, by omega⟩)
  | .hLeg s j k =>
    if _ : k.val < spLegLen hL s j - 1 then
      if _ : k.val = 0 then some (.spiderCenter s)
      else some (.hLeg s j ⟨k.val - 1, by omega⟩)
    else none
  | .hRay j d =>
    if _ : d.val = 0 then none
    else some (.hRay j ⟨d.val - 1, by omega⟩)

def spApexTouch {m L : Nat} (hm : 2 ≤ m) (hL : 1 ≤ L) :
    Option (Fin m) → SpTreeVert m L → Prop
  | none, tv =>
    have hM : 2 ≤ m * L := by have := Nat.mul_le_mul hm hL; omega
    ∃ s : Fin (spCount m L), tv = .zpLeg s ⟨2 * (m * L) - 2, by omega⟩
  | some j, tv =>
    have hM : 2 ≤ m * L := by have := Nat.mul_le_mul hm hL; omega
    tv = .hRay j ⟨0, by omega⟩ ∨
      ∃ s : Fin (spCount m L),
        have hleg := spLegLen_bounds hm hL s j
        tv = .hLeg s j ⟨spLegLen hL s j - 2, by omega⟩

def spDepth {m L : Nat} (hL : 1 ≤ L) : SpTreeVert m L → Nat
  | .baseZ => 0
  | .zLeg _ k => k.val + 1
  | .spiderCenter _ => 2 * (m * L)
  | .zpLeg _ k => 2 * (m * L) + 1 + k.val
  | .hLeg s j k =>
    if k.val < spLegLen hL s j - 1 then 2 * (m * L) + 1 + k.val else 1
  | .hRay _ d => 1 + d.val

theorem spDepth_spParent {m L : Nat} (hm : 2 ≤ m) (hL : 1 ≤ L) {tv p : SpTreeVert m L}
    (hp : spParent hm hL tv = some p) : spDepth hL tv = spDepth hL p + 1 := by
  have hM : 2 ≤ m * L := by have := Nat.mul_le_mul hm hL; omega
  cases tv with
  | baseZ => cases hp
  | zLeg s k =>
    dsimp [spParent] at hp
    split at hp
    · injection hp with e; subst e; dsimp [spDepth]; omega
    · injection hp with e; subst e; dsimp [spDepth]; omega
  | spiderCenter s =>
    dsimp [spParent] at hp
    injection hp with e; subst e; dsimp [spDepth]; omega
  | zpLeg s k =>
    dsimp [spParent] at hp
    split at hp
    · injection hp with e; subst e; dsimp [spDepth]; omega
    · injection hp with e; subst e; dsimp [spDepth]; omega
  | hLeg s j k =>
    dsimp [spParent] at hp
    split at hp
    · next hact =>
      split at hp
      · next hk0 =>
        injection hp with e; subst e
        dsimp [spDepth]; rw [if_pos hact]; omega
      · next hkne =>
        injection hp with e; subst e
        have hprev : k.val - 1 < spLegLen hL s j - 1 := by omega
        dsimp [spDepth]; rw [if_pos hact, if_pos hprev]; omega
    · cases hp
  | hRay j d =>
    dsimp [spParent] at hp
    split at hp
    · cases hp
    · injection hp with e; subst e; dsimp [spDepth]; omega

theorem spDepth_pos_of_ne_root {m L : Nat} (hm : 2 ≤ m) (hL : 1 ≤ L) {tv : SpTreeVert m L}
    (hne : tv ≠ .baseZ) (hnone : spParent hm hL tv = none) : spDepth hL tv = 1 := by
  cases tv with
  | baseZ => exact False.elim (hne rfl)
  | zLeg s k => dsimp [spParent] at hnone; split at hnone <;> cases hnone
  | spiderCenter s => dsimp [spParent] at hnone; cases hnone
  | zpLeg s k => dsimp [spParent] at hnone; split at hnone <;> cases hnone
  | hLeg s j k =>
    dsimp [spParent] at hnone
    split at hnone
    · split at hnone <;> cases hnone
    · next hnact => dsimp [spDepth]; rw [if_neg hnact]
  | hRay j d =>
    dsimp [spParent] at hnone
    split at hnone
    · next hd0 => dsimp [spDepth]; omega
    · cases hnone

def allSpTreeVerts (m L : Nat) : List (SpTreeVert m L) :=
  [.baseZ] ++
  ((List.finRange (spCount m L)).flatMap fun s =>
    (List.finRange (2 * (m * L) - 1)).map (SpTreeVert.zLeg s)) ++
  ((List.finRange (spCount m L)).map SpTreeVert.spiderCenter) ++
  ((List.finRange (spCount m L)).flatMap fun s =>
    (List.finRange (2 * (m * L) - 1)).map (SpTreeVert.zpLeg s)) ++
  ((List.finRange (spCount m L)).flatMap fun s =>
    (List.finRange m).flatMap fun j =>
      (List.finRange (2 * (m * L))).map (SpTreeVert.hLeg s j)) ++
  ((List.finRange m).flatMap fun j =>
    (List.finRange (m * L)).map (SpTreeVert.hRay j))

theorem mem_allSpTreeVerts {m L : Nat} (tv : SpTreeVert m L) : tv ∈ allSpTreeVerts m L := by
  unfold allSpTreeVerts
  cases tv with
  | baseZ => simp
  | zLeg s k =>
    simp only [List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨s, List.mem_finRange s, k, List.mem_finRange k, rfl⟩))))
  | spiderCenter s =>
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨s, List.mem_finRange s, rfl⟩)))
  | zpLeg s k =>
    simp only [List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inl (Or.inl (Or.inr ⟨s, List.mem_finRange s, k, List.mem_finRange k, rfl⟩))
  | hLeg s j k =>
    simp only [List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inl (Or.inr ⟨s, List.mem_finRange s, j, List.mem_finRange j, k, List.mem_finRange k, rfl⟩)
  | hRay j d =>
    simp only [List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inr ⟨j, List.mem_finRange j, d, List.mem_finRange d, rfl⟩

theorem allSpTreeVerts_nodup (m L : Nat) : (allSpTreeVerts m L).Nodup := by
  unfold allSpTreeVerts
  have nd0 : ([SpTreeVert.baseZ (m := m) (L := L)]).Nodup := by simp
  have nd1 : ((List.finRange (spCount m L)).flatMap fun s =>
      (List.finRange (2 * (m * L) - 1)).map (SpTreeVert.zLeg s)).Nodup := by
    apply nodup_flatMap_disj' _ (finRange_nodup' _)
    · intro s _
      exact nodup_map_inj' _ (fun _ _ e => by injection e) (finRange_nodup' _)
    · intro s₁ _ s₂ _ z h1 h2
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
      obtain ⟨_, _, e⟩ := List.mem_map.mp h2
      injection e with hs _; exact hs.symm
  have nd2 : ((List.finRange (spCount m L)).map (SpTreeVert.spiderCenter (m := m) (L := L))).Nodup :=
    nodup_map_inj' _ (fun _ _ e => by injection e) (finRange_nodup' _)
  have nd3 : ((List.finRange (spCount m L)).flatMap fun s =>
      (List.finRange (2 * (m * L) - 1)).map (SpTreeVert.zpLeg s)).Nodup := by
    apply nodup_flatMap_disj' _ (finRange_nodup' _)
    · intro s _
      exact nodup_map_inj' _ (fun _ _ e => by injection e) (finRange_nodup' _)
    · intro s₁ _ s₂ _ z h1 h2
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
      obtain ⟨_, _, e⟩ := List.mem_map.mp h2
      injection e with hs _; exact hs.symm
  have nd4 : ((List.finRange (spCount m L)).flatMap fun s =>
      (List.finRange m).flatMap fun j =>
        (List.finRange (2 * (m * L))).map (SpTreeVert.hLeg s j)).Nodup := by
    apply nodup_flatMap_disj' _ (finRange_nodup' _)
    · intro s _
      apply nodup_flatMap_disj' _ (finRange_nodup' _)
      · intro j _
        exact nodup_map_inj' _ (fun _ _ e => by injection e) (finRange_nodup' _)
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
  have nd5 : ((List.finRange m).flatMap fun j =>
      (List.finRange (m * L)).map (SpTreeVert.hRay (L := L) j)).Nodup := by
    apply nodup_flatMap_disj' _ (finRange_nodup' _)
    · intro j _
      exact nodup_map_inj' _ (fun _ _ e => by injection e) (finRange_nodup' _)
    · intro j₁ _ j₂ _ z h1 h2
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
      obtain ⟨_, _, e⟩ := List.mem_map.mp h2
      injection e with hj _; exact hj.symm
  refine nodup_append_disjoint' (nodup_append_disjoint' (nodup_append_disjoint'
    (nodup_append_disjoint' (nodup_append_disjoint' nd0 nd1 ?_) nd2 ?_) nd3 ?_) nd4 ?_) nd5 ?_
  · intro z h0 h1
    rw [List.mem_singleton] at h0; subst h0
    obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp h1
    obtain ⟨_, _, e⟩ := List.mem_map.mp hm; cases e
  · intro z h01 h2
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2
    rcases List.mem_append.mp h01 with h0 | h1
    · rw [List.mem_singleton] at h0; cases h0
    · obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp h1
      obtain ⟨_, _, e⟩ := List.mem_map.mp hm; cases e
  · intro z h012 h3
    obtain ⟨_, _, hm3⟩ := List.mem_flatMap.mp h3
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm3
    rcases List.mem_append.mp h012 with h01 | h2
    · rcases List.mem_append.mp h01 with h0 | h1
      · rw [List.mem_singleton] at h0; cases h0
      · obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp h1
        obtain ⟨_, _, e⟩ := List.mem_map.mp hm; cases e
    · obtain ⟨_, _, e⟩ := List.mem_map.mp h2; cases e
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
      · obtain ⟨_, _, e⟩ := List.mem_map.mp h2; cases e
    · obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp h3
      obtain ⟨_, _, e⟩ := List.mem_map.mp hm; cases e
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
        · obtain ⟨_, _, e⟩ := List.mem_map.mp h2; cases e
      · obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp h3
        obtain ⟨_, _, e⟩ := List.mem_map.mp hm; cases e
    · obtain ⟨_, _, hm4⟩ := List.mem_flatMap.mp h4
      obtain ⟨_, _, hm4'⟩ := List.mem_flatMap.mp hm4
      obtain ⟨_, _, e⟩ := List.mem_map.mp hm4'; cases e

def allSpApices (m : Nat) : List (Option (Fin m)) :=
  none :: (List.finRange m).map some

theorem mem_allSpApices {m : Nat} (a : Option (Fin m)) : a ∈ allSpApices m := by
  cases a with
  | none => exact List.mem_cons_self
  | some j => exact List.mem_cons_of_mem none (List.mem_map_of_mem (List.mem_finRange j))

theorem allSpApices_nodup (m : Nat) : (allSpApices m).Nodup := by
  rw [allSpApices, List.nodup_cons]
  refine ⟨?_, nodup_map_inj' some (fun _ _ e => by injection e) (finRange_nodup' m)⟩
  intro hmem
  obtain ⟨_, _, e⟩ := List.mem_map.mp hmem
  cases e

def allSpVerts (m L : Nat) : List (SpVert m L) :=
  ((allSpApices m).map Sum.inl) ++ ((allSpTreeVerts m L).map Sum.inr)

theorem mem_allSpVerts {m L : Nat} (v : SpVert m L) : v ∈ allSpVerts m L := by
  unfold allSpVerts
  cases v with
  | inl a => exact List.mem_append.mpr (Or.inl (List.mem_map_of_mem (mem_allSpApices a)))
  | inr tv => exact List.mem_append.mpr (Or.inr (List.mem_map_of_mem (mem_allSpTreeVerts tv)))

theorem allSpVerts_nodup (m L : Nat) : (allSpVerts m L).Nodup := by
  unfold allSpVerts
  refine nodup_append_disjoint'
    (nodup_map_inj' _ (fun _ _ e => by injection e) (allSpApices_nodup m))
    (nodup_map_inj' _ (fun _ _ e => by injection e) (allSpTreeVerts_nodup m L)) ?_
  intro z h1 h2
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
  obtain ⟨_, _, e⟩ := List.mem_map.mp h2
  cases e

abbrev spBagCount (m L : Nat) : Nat := (allSpTreeVerts m L).length
abbrev spVertCount (m L : Nat) : Nat := (allSpVerts m L).length

def toSpTreeVert {m L : Nat} (u : Fin (spBagCount m L)) : SpTreeVert m L :=
  (allSpTreeVerts m L)[u.val]'u.isLt

def ofSpTreeVert {m L : Nat} (tv : SpTreeVert m L) : Fin (spBagCount m L) :=
  ⟨findIdxOfN (allSpTreeVerts m L) tv, findIdxOfN_lt (mem_allSpTreeVerts tv)⟩

@[simp] theorem toSpTreeVert_ofSpTreeVert {m L : Nat} (tv : SpTreeVert m L) :
    toSpTreeVert (ofSpTreeVert tv) = tv :=
  getElem_findIdxOfN (mem_allSpTreeVerts tv)

@[simp] theorem ofSpTreeVert_toSpTreeVert {m L : Nat} (u : Fin (spBagCount m L)) :
    ofSpTreeVert (toSpTreeVert u) = u :=
  Fin.ext (findIdxOfN_getElem (allSpTreeVerts m L) (allSpTreeVerts_nodup m L) u.val u.isLt)

def toSpVert {m L : Nat} (u : Fin (spVertCount m L)) : SpVert m L :=
  (allSpVerts m L)[u.val]'u.isLt

def ofSpVert {m L : Nat} (v : SpVert m L) : Fin (spVertCount m L) :=
  ⟨findIdxOfN (allSpVerts m L) v, findIdxOfN_lt (mem_allSpVerts v)⟩

@[simp] theorem toSpVert_ofSpVert {m L : Nat} (v : SpVert m L) :
    toSpVert (ofSpVert v) = v :=
  getElem_findIdxOfN (mem_allSpVerts v)

@[simp] theorem ofSpVert_toSpVert {m L : Nat} (u : Fin (spVertCount m L)) :
    ofSpVert (toSpVert u) = u :=
  Fin.ext (findIdxOfN_getElem (allSpVerts m L) (allSpVerts_nodup m L) u.val u.isLt)

theorem spDepth_lt_spBagCount {m L : Nat} (hm : 2 ≤ m) (hL : 1 ≤ L) (tv : SpTreeVert m L) :
    spDepth hL tv < spBagCount m L := by
  have hM : 2 ≤ m * L := by have := Nat.mul_le_mul hm hL; omega
  have hS_pos : 1 ≤ spCount m L := by
    rw [spCount_eq]
    exact Nat.le_trans (by simp) (pow_mono_base' hL (m - 1))
  have hlen : 1 + spCount m L * (2 * (m * L) - 1) + spCount m L +
      spCount m L * (2 * (m * L) - 1) + spCount m L * (m * (2 * (m * L))) ≤ spBagCount m L := by
    unfold spBagCount allSpTreeVerts
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
               List.length_finRange]
    have hfl1 : ((List.finRange (spCount m L)).flatMap fun s =>
        (List.finRange (2 * (m * L) - 1)).map (SpTreeVert.zLeg s)).length =
        spCount m L * (2 * (m * L) - 1) := by
      rw [flatMap_length_eq_sum,
          sum_map_const' _ _ (2 * (m * L) - 1) (fun _ _ => by simp),
          List.length_finRange]
    have hfl2 : ((List.finRange (spCount m L)).flatMap fun s =>
        (List.finRange (2 * (m * L) - 1)).map (SpTreeVert.zpLeg s)).length =
        spCount m L * (2 * (m * L) - 1) := by
      rw [flatMap_length_eq_sum,
          sum_map_const' _ _ (2 * (m * L) - 1) (fun _ _ => by simp),
          List.length_finRange]
    have hfl3 : ((List.finRange (spCount m L)).flatMap fun s =>
        (List.finRange m).flatMap fun j =>
          (List.finRange (2 * (m * L))).map (SpTreeVert.hLeg s j)).length =
        spCount m L * (m * (2 * (m * L))) := by
      rw [flatMap_length_eq_sum]
      refine Eq.trans (sum_map_const' _ _ (m * (2 * (m * L))) ?_) (by simp)
      intro s _
      rw [flatMap_length_eq_sum,
          sum_map_const' _ _ (2 * (m * L)) (fun _ _ => by simp),
          List.length_finRange]
    rw [hfl1, hfl2, hfl3]
    omega
  have h4M : 4 * (m * L) + 1 ≤ spBagCount m L := by
    have h1 : 1 * (2 * (m * L) - 1) ≤ spCount m L * (2 * (m * L) - 1) :=
      Nat.mul_le_mul_right _ hS_pos
    have h2 : 1 * (2 * (2 * (m * L))) ≤ spCount m L * (m * (2 * (m * L))) :=
      Nat.mul_le_mul hS_pos (Nat.mul_le_mul_right _ hm)
    omega
  cases tv with
  | baseZ => dsimp [spDepth]; omega
  | zLeg _ k => dsimp [spDepth]; have := k.isLt; omega
  | spiderCenter _ => dsimp [spDepth]; omega
  | zpLeg _ k => dsimp [spDepth]; have := k.isLt; omega
  | hLeg _ _ k => dsimp [spDepth]; have := k.isLt; split <;> omega
  | hRay _ d => dsimp [spDepth]; have := d.isLt; omega

def spVertAdj {m L : Nat} (hm : 2 ≤ m) (hL : 1 ≤ L) : SpVert m L → SpVert m L → Prop
  | .inr tv₁, .inr tv₂ => spParent hm hL tv₁ = some tv₂ ∨ spParent hm hL tv₂ = some tv₁
  | .inl a, .inr tv => spApexTouch hm hL a tv
  | .inr tv, .inl a => spApexTouch hm hL a tv
  | .inl _, .inl _ => False

/-- The exact-sum apex-spider graph of treewidth `≤ m + 2`. -/
def spiderGraph (m L : Nat) (hm : 2 ≤ m) (hL : 1 ≤ L) : Graph (spVertCount m L) where
  adj := fun u v => spVertAdj hm hL (toSpVert u) (toSpVert v)
  symmetric := by
    intro u v h
    cases hu : toSpVert u <;> cases hv : toSpVert v <;> simp only [hu, hv, spVertAdj] at h ⊢
    · exact h
    · exact h
    · exact h.symm
  loopless := by
    intro u h
    cases hu : toSpVert u with
    | inl _ => simp [hu, spVertAdj] at h
    | inr tv =>
      simp only [hu, spVertAdj] at h
      rcases h with hp | hp <;> (have hd := spDepth_spParent hm hL hp; omega)

theorem spVertCount_pos (m L : Nat) : 1 ≤ spVertCount m L := by
  have hmem := mem_allSpVerts (m := m) (L := L) (.inr .baseZ)
  cases h : allSpVerts m L with
  | nil => rw [h] at hmem; cases hmem
  | cons _ _ => unfold spVertCount; rw [h]; simp

/-- `spiderGraph m L hm hL` has treewidth at most `m + 2`. -/
theorem spiderGraph_treewidth (m L : Nat) (hm : 2 ≤ m) (hL : 1 ≤ L) :
    TreewidthAtMost (spiderGraph m L hm hL) (m + 2) := by
  let a := spBagCount m L
  let rootTV : SpTreeVert m L := .baseZ
  let rootIdx : Fin a := ofSpTreeVert rootTV
  have hroot_depth : spDepth hL rootTV = 0 := rfl
  let parentFn (i : Fin a) : Option (Fin a) :=
    let tv := toSpTreeVert i
    if tv = rootTV then none
    else match spParent hm hL tv with
      | some p => some (ofSpTreeVert p)
      | none => some rootIdx
  let F : ForestWitness a a := {
    parent := parentFn
    depth := fun i => spDepth hL (toSpTreeVert i)
    depth_lt := fun i => spDepth_lt_spBagCount hm hL (toSpTreeVert i)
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
          rw [toSpTreeVert_ofSpTreeVert]
          exact spDepth_spParent hm hL hp
        · next hnone =>
          injection huv with hu; subst hu
          rw [toSpTreeVert_ofSpTreeVert, hroot_depth]
          exact spDepth_pos_of_ne_root hm hL hne hnone
  }
  let bagFn (i : Fin a) (v : Fin (spVertCount m L)) : Prop :=
    match toSpVert v with
    | .inl _ => True
    | .inr tv => tv = toSpTreeVert i ∨ spParent hm hL (toSpTreeVert i) = some tv
  let idxTree : Graph a := Graph.mk
    (fun i j => ParentStep F i j ∨ ParentStep F j i)
    (fun _ _ h => h.symm)
    (by
      intro i h
      rcases h with h | h <;> (have := F.parent_depth i i h; omega))
  have walk_to_root : ∀ (d : Nat) (i : Fin a), F.depth i ≤ d →
      ∃ r, Within (Graph.mk (fun x y => idxTree.adj x y ∧ True ∧ True)
        (fun x y h => ⟨idxTree.symmetric x y h.1, trivial, trivial⟩)
        (fun x h => idxTree.loopless x h.1)) r i rootIdx := by
    intro d
    induction d with
    | zero =>
      intro i hd
      have hnone : F.parent i = none := by
        cases hp : F.parent i with
        | none => rfl
        | some p => have := F.parent_depth p i hp; omega
      dsimp [F, parentFn] at hnone
      split at hnone
      · next heq =>
        have hi_eq : i = rootIdx := by rw [← ofSpTreeVert_toSpTreeVert i, heq]
        subst hi_eq; exact ⟨0, rfl⟩
      · split at hnone <;> cases hnone
    | succ d ih =>
      intro i hd
      cases hp : F.parent i with
      | none =>
        dsimp [F, parentFn] at hp
        split at hp
        · next heq =>
          have hi_eq : i = rootIdx := by rw [← ofSpTreeVert_toSpTreeVert i, heq]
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
        · next heq => rw [← ofSpTreeVert_toSpTreeVert i, heq]
        · split at hi <;> cases hi
      · intro hi
        subst hi
        rw [toSpTreeVert_ofSpTreeVert, if_pos rfl]
    bags := bagFn
    vertex_covered := by
      intro v
      cases hv : toSpVert v with
      | inl _ => exact ⟨rootIdx, by simp [bagFn, hv]⟩
      | inr tv => exact ⟨ofSpTreeVert tv, by simp [bagFn, hv]⟩
    edge_covered := by
      intro u v hadj
      dsimp [spiderGraph] at hadj
      cases hu : toSpVert u with
      | inl _ =>
        cases hv : toSpVert v with
        | inl _ => rw [hu, hv] at hadj; cases hadj
        | inr tv => exact ⟨ofSpTreeVert tv, by simp [bagFn, hu], by simp [bagFn, hv]⟩
      | inr tv₁ =>
        cases hv : toSpVert v with
        | inl _ => exact ⟨ofSpTreeVert tv₁, by simp [bagFn, hu], by simp [bagFn, hv]⟩
        | inr tv₂ =>
          rw [hu, hv] at hadj
          rcases hadj with hp12 | hp21
          · exact ⟨ofSpTreeVert tv₁, by simp [bagFn, hu], by simp [bagFn, hv, hp12]⟩
          · exact ⟨ofSpTreeVert tv₂, by simp [bagFn, hu, hp21], by simp [bagFn, hv]⟩
    width_bound := by
      intro i
      let apList : List (Fin (spVertCount m L)) :=
        (allSpApices m).map fun ax => ofSpVert (L := L) (.inl ax)
      let selfList : List (Fin (spVertCount m L)) := [ofSpVert (.inr (toSpTreeVert i))]
      let parList : List (Fin (spVertCount m L)) := match spParent hm hL (toSpTreeVert i) with
        | none => []
        | some p => [ofSpVert (.inr p)]
      have hc := card_cover (bagFn i) (apList ++ selfList ++ parList) ?_
      · have hpar_len : parList.length ≤ 1 := by
          dsimp [parList]; split <;> simp
        simp only [List.length_append, apList, allSpApices, selfList, List.length_map,
                   List.length_cons, List.length_finRange, List.length_nil] at hc
        omega
      · intro v hv
        dsimp [bagFn] at hv
        cases htv : toSpVert v with
        | inl ax =>
          have hv_eq : v = ofSpVert (L := L) (.inl ax) := by rw [← ofSpVert_toSpVert v, htv]
          rw [hv_eq]
          exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
            (List.mem_map_of_mem (mem_allSpApices ax)))))
        | inr tv =>
          rw [htv] at hv
          have hv_eq : v = ofSpVert (.inr tv) := by rw [← ofSpVert_toSpVert v, htv]
          rw [hv_eq]
          rcases hv with rfl | hp
          · simp [selfList]
          · simp [parList, hp]
    occurrences_connected := by
      intro v i₁ i₂ h₁ h₂
      cases htv : toSpVert v with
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
        exact ⟨r₁ + r₂, within_join (lift_walk hr₁) (within_symmN (lift_walk hr₂))⟩
      | inr tv =>
        have hc₁ : tv = toSpTreeVert i₁ ∨ spParent hm hL (toSpTreeVert i₁) = some tv := by
          simpa [bagFn, htv] using h₁
        have hc₂ : tv = toSpTreeVert i₂ ∨ spParent hm hL (toSpTreeVert i₂) = some tv := by
          simpa [bagFn, htv] using h₂
        let j := ofSpTreeVert tv
        have hj_in : bagFn j v := by simp [bagFn, htv, j]
        let subG := Graph.mk (fun x y => idxTree.adj x y ∧ bagFn x v ∧ bagFn y v)
          (fun x y h => ⟨idxTree.symmetric x y h.1, h.2.2, h.2.1⟩)
          (fun x h => idxTree.loopless x h.1)
        have step_to_j : ∀ i, bagFn i v →
            (tv = toSpTreeVert i ∨ spParent hm hL (toSpTreeVert i) = some tv) →
            ∃ r, Within subG r i j := by
          intro i hi_in hcase
          rcases hcase with heq | hgp
          · have hi_eq : i = j := by rw [← ofSpTreeVert_toSpTreeVert i, ← heq]
            subst hi_eq; exact ⟨0, rfl⟩
          · have hne_root : toSpTreeVert i ≠ rootTV := by
              intro e; rw [e] at hgp; simp [rootTV, spParent] at hgp
            have hpar : F.parent i = some j := by
              dsimp [F, parentFn]
              rw [if_neg hne_root, hgp]
            exact ⟨1, Or.inr ⟨j, ⟨Or.inr hpar, hi_in, hj_in⟩, rfl⟩⟩
        obtain ⟨r₁, hr₁⟩ := step_to_j i₁ h₁ hc₁
        obtain ⟨r₂, hr₂⟩ := step_to_j i₂ h₂ hc₂
        exact ⟨r₁ + r₂, within_join hr₁ (within_symmN hr₂)⟩
  }⟩⟩

/-! ### Three 1-Lipschitz Potentials (`phiCenter`, `phiFromZ`, `phiFromZp`) -/

private def spPhiCenter {m L : Nat} (hL : 1 ≤ L) (s₀ : Fin (spCount m L)) : SpVert m L → Nat
  | .inl none => 2 * (m * L)
  | .inl (some j) => 2 * (m * L) - spR hL s₀ j
  | .inr .baseZ => 2 * (m * L)
  | .inr (.hRay j d) => (2 * (m * L) - spR hL s₀ j) + (d.val + 1)
  | .inr (.spiderCenter s) => if s = s₀ then 0 else 2 * (m * L) + 2
  | .inr (.zLeg s k) =>
    if s = s₀ then 2 * (m * L) - 1 - k.val
    else capMin (2 * (m * L) + 2) (2 * (m * L) + (k.val + 1))
  | .inr (.zpLeg s k) =>
    if s = s₀ then k.val + 1
    else capMin (2 * (m * L) + 2) (2 * (m * L) + (2 * (m * L) - 1 - k.val))
  | .inr (.hLeg s j k) =>
    if k.val < spLegLen hL s j - 1 then
      if s = s₀ then k.val + 1
      else capMin (2 * (m * L) + 2) ((2 * (m * L) - spR hL s₀ j) + (spLegLen hL s j - 1 - k.val))
    else 0

private def spPhiFromZ {m L : Nat} (hL : 1 ≤ L) : SpVert m L → Nat
  | .inl none => 4 * (m * L)
  | .inl (some _) => 3 * (m * L)
  | .inr .baseZ => 0
  | .inr (.zLeg _ k) => k.val + 1
  | .inr (.spiderCenter _) => 2 * (m * L)
  | .inr (.zpLeg _ k) => 2 * (m * L) + (k.val + 1)
  | .inr (.hLeg s j k) =>
    if k.val < spLegLen hL s j - 1 then capMin (3 * (m * L)) (2 * (m * L) + (k.val + 1))
    else 0
  | .inr (.hRay _ _) => 3 * (m * L)

private def spPhiFromZp {m L : Nat} (hL : 1 ≤ L) : SpVert m L → Nat
  | .inl none => 0
  | .inl (some _) => 3 * (m * L)
  | .inr .baseZ => 4 * (m * L)
  | .inr (.zLeg _ k) => 2 * (m * L) + (2 * (m * L) - 1 - k.val)
  | .inr (.spiderCenter _) => 2 * (m * L)
  | .inr (.zpLeg _ k) => 2 * (m * L) - 1 - k.val
  | .inr (.hLeg s j k) =>
    if k.val < spLegLen hL s j - 1 then capMin (3 * (m * L)) (2 * (m * L) + (k.val + 1))
    else 0
  | .inr (.hRay _ _) => 3 * (m * L)

private theorem spPhiCenter_lip {m L : Nat} (hm : 2 ≤ m) (hL : 1 ≤ L) (s₀ : Fin (spCount m L)) :
    ∀ u v : Fin (spVertCount m L), (spiderGraph m L hm hL).adj u v →
      spPhiCenter hL s₀ (toSpVert v) ≤ spPhiCenter hL s₀ (toSpVert u) + 1 := by
  have hM : 2 ≤ m * L := by have := Nat.mul_le_mul hm hL; omega
  have hpar : ∀ {tv p : SpTreeVert m L}, spParent hm hL tv = some p →
      spPhiCenter hL s₀ (.inr tv) ≤ spPhiCenter hL s₀ (.inr p) + 1 ∧
      spPhiCenter hL s₀ (.inr p) ≤ spPhiCenter hL s₀ (.inr tv) + 1 := by
    intro tv p hp
    cases tv with
    | baseZ => cases hp
    | zLeg s k =>
      have hk := k.isLt
      dsimp [spParent] at hp
      split at hp
      · next hk0 =>
        injection hp with e; subst e
        dsimp [spPhiCenter]
        by_cases hs : s = s₀
        · subst hs; simp [hk0]; omega
        · simp only [hs, ↓reduceIte, hk0]; dsimp [capMin]; split <;> omega
      · next hkne =>
        injection hp with e; subst e
        dsimp [spPhiCenter]
        by_cases hs : s = s₀
        · simp [hs]; omega
        · simp only [hs, ↓reduceIte]; dsimp [capMin]; split <;> split <;> omega
    | spiderCenter s =>
      dsimp [spParent] at hp
      injection hp with e; subst e
      dsimp [spPhiCenter]
      by_cases hs : s = s₀
      · simp [hs]; omega
      · simp only [hs, ↓reduceIte]; dsimp [capMin]; split <;> omega
    | zpLeg s k =>
      have hk := k.isLt
      dsimp [spParent] at hp
      split at hp
      · next hk0 =>
        injection hp with e; subst e
        dsimp [spPhiCenter]
        by_cases hs : s = s₀
        · subst hs; simp [hk0]
        · simp only [hs, ↓reduceIte, hk0]; dsimp [capMin]; split <;> omega
      · next hkne =>
        injection hp with e; subst e
        dsimp [spPhiCenter]
        by_cases hs : s = s₀
        · simp [hs]; omega
        · simp only [hs, ↓reduceIte]; dsimp [capMin]; split <;> split <;> omega
    | hLeg s j k =>
      have hleg := spLegLen_bounds hm hL s j
      have hr0 := spR_bounds hm hL s₀ j
      dsimp [spParent] at hp
      split at hp
      · next hact =>
        split at hp
        · next hk0 =>
          injection hp with e; subst e
          dsimp [spPhiCenter]; rw [if_pos hact]
          by_cases hs : s = s₀
          · simp [hs, hk0]
          · simp only [hs, ↓reduceIte, hk0]; dsimp [capMin]; split <;> omega
        · next hkne =>
          injection hp with e; subst e
          have hprev : k.val - 1 < spLegLen hL s j - 1 := by omega
          dsimp [spPhiCenter]; rw [if_pos hact, if_pos hprev]
          by_cases hs : s = s₀
          · simp [hs]; omega
          · simp only [hs, ↓reduceIte]; dsimp [capMin]; split <;> split <;> omega
      · cases hp
    | hRay j d =>
      dsimp [spParent] at hp
      split at hp
      · cases hp
      · injection hp with e; subst e; dsimp [spPhiCenter]; omega
  have htouch : ∀ {ax : Option (Fin m)} {tv : SpTreeVert m L}, spApexTouch hm hL ax tv →
      spPhiCenter hL s₀ (.inl ax) ≤ spPhiCenter hL s₀ (.inr tv) + 1 ∧
      spPhiCenter hL s₀ (.inr tv) ≤ spPhiCenter hL s₀ (.inl ax) + 1 := by
    intro ax tv ht
    cases ax with
    | none =>
      obtain ⟨s, rfl⟩ := ht
      dsimp [spPhiCenter]
      by_cases hs : s = s₀
      · simp [hs]; omega
      · simp only [hs, ↓reduceIte]; dsimp [capMin]; split <;> omega
    | some j =>
      have hr0 := spR_bounds hm hL s₀ j
      rcases ht with rfl | ⟨s, rfl⟩
      · dsimp [spPhiCenter]; omega
      · have hleg := spLegLen_bounds hm hL s j
        have hact : spLegLen hL s j - 2 < spLegLen hL s j - 1 := by omega
        dsimp [spPhiCenter]; rw [if_pos hact]
        by_cases hs : s = s₀
        · subst hs; simp [spLegLen]; omega
        · simp only [hs, ↓reduceIte]; dsimp [capMin]; split <;> omega
  intro u v hadj
  dsimp [spiderGraph] at hadj
  cases hu : toSpVert u with
  | inl ax =>
    cases hv : toSpVert v with
    | inl _ => rw [hu, hv] at hadj; cases hadj
    | inr tv => rw [hu, hv] at hadj; exact (htouch hadj).2
  | inr tv₁ =>
    cases hv : toSpVert v with
    | inl ax => rw [hu, hv] at hadj; exact (htouch hadj).1
    | inr tv₂ =>
      rw [hu, hv] at hadj
      rcases hadj with hp | hp
      · exact (hpar hp).2
      · exact (hpar hp).1

private theorem spPhiFromZ_lip {m L : Nat} (hm : 2 ≤ m) (hL : 1 ≤ L) :
    ∀ u v : Fin (spVertCount m L), (spiderGraph m L hm hL).adj u v →
      spPhiFromZ hL (toSpVert v) ≤ spPhiFromZ hL (toSpVert u) + 1 := by
  have hM : 2 ≤ m * L := by have := Nat.mul_le_mul hm hL; omega
  have hpar : ∀ {tv p : SpTreeVert m L}, spParent hm hL tv = some p →
      spPhiFromZ hL (.inr tv) ≤ spPhiFromZ hL (.inr p) + 1 ∧
      spPhiFromZ hL (.inr p) ≤ spPhiFromZ hL (.inr tv) + 1 := by
    intro tv p hp
    cases tv with
    | baseZ => cases hp
    | zLeg s k =>
      dsimp [spParent] at hp
      split at hp
      · injection hp with e; subst e; dsimp [spPhiFromZ]; omega
      · injection hp with e; subst e; dsimp [spPhiFromZ]; omega
    | spiderCenter s =>
      dsimp [spParent] at hp
      injection hp with e; subst e; dsimp [spPhiFromZ]; omega
    | zpLeg s k =>
      dsimp [spParent] at hp
      split at hp
      · injection hp with e; subst e; dsimp [spPhiFromZ]; omega
      · injection hp with e; subst e; dsimp [spPhiFromZ]; omega
    | hLeg s j k =>
      dsimp [spParent] at hp
      split at hp
      · next hact =>
        split at hp
        · next hk0 =>
          injection hp with e; subst e
          dsimp [spPhiFromZ, capMin]; rw [if_pos hact]; split <;> omega
        · next hkne =>
          injection hp with e; subst e
          have hprev : k.val - 1 < spLegLen hL s j - 1 := by omega
          dsimp [spPhiFromZ, capMin]; rw [if_pos hact, if_pos hprev]
          split <;> split <;> omega
      · cases hp
    | hRay j d =>
      dsimp [spParent] at hp
      split at hp
      · cases hp
      · injection hp with e; subst e; dsimp [spPhiFromZ]; omega
  have htouch : ∀ {ax : Option (Fin m)} {tv : SpTreeVert m L}, spApexTouch hm hL ax tv →
      spPhiFromZ hL (.inl ax) ≤ spPhiFromZ hL (.inr tv) + 1 ∧
      spPhiFromZ hL (.inr tv) ≤ spPhiFromZ hL (.inl ax) + 1 := by
    intro ax tv ht
    cases ax with
    | none =>
      obtain ⟨s, rfl⟩ := ht
      dsimp [spPhiFromZ]; omega
    | some j =>
      rcases ht with rfl | ⟨s, rfl⟩
      · dsimp [spPhiFromZ]; omega
      · have hleg := spLegLen_bounds hm hL s j
        have hact : spLegLen hL s j - 2 < spLegLen hL s j - 1 := by omega
        dsimp [spPhiFromZ, capMin]; rw [if_pos hact]; split <;> omega
  intro u v hadj
  dsimp [spiderGraph] at hadj
  cases hu : toSpVert u with
  | inl ax =>
    cases hv : toSpVert v with
    | inl _ => rw [hu, hv] at hadj; cases hadj
    | inr tv => rw [hu, hv] at hadj; exact (htouch hadj).2
  | inr tv₁ =>
    cases hv : toSpVert v with
    | inl ax => rw [hu, hv] at hadj; exact (htouch hadj).1
    | inr tv₂ =>
      rw [hu, hv] at hadj
      rcases hadj with hp | hp
      · exact (hpar hp).2
      · exact (hpar hp).1

private theorem spPhiFromZp_lip {m L : Nat} (hm : 2 ≤ m) (hL : 1 ≤ L) :
    ∀ u v : Fin (spVertCount m L), (spiderGraph m L hm hL).adj u v →
      spPhiFromZp hL (toSpVert v) ≤ spPhiFromZp hL (toSpVert u) + 1 := by
  have hM : 2 ≤ m * L := by have := Nat.mul_le_mul hm hL; omega
  have hpar : ∀ {tv p : SpTreeVert m L}, spParent hm hL tv = some p →
      spPhiFromZp hL (.inr tv) ≤ spPhiFromZp hL (.inr p) + 1 ∧
      spPhiFromZp hL (.inr p) ≤ spPhiFromZp hL (.inr tv) + 1 := by
    intro tv p hp
    cases tv with
    | baseZ => cases hp
    | zLeg s k =>
      have hk := k.isLt
      dsimp [spParent] at hp
      split at hp
      · injection hp with e; subst e; dsimp [spPhiFromZp]; omega
      · injection hp with e; subst e; dsimp [spPhiFromZp]; omega
    | spiderCenter s =>
      dsimp [spParent] at hp
      injection hp with e; subst e; dsimp [spPhiFromZp]; omega
    | zpLeg s k =>
      have hk := k.isLt
      dsimp [spParent] at hp
      split at hp
      · injection hp with e; subst e; dsimp [spPhiFromZp]; omega
      · injection hp with e; subst e; dsimp [spPhiFromZp]; omega
    | hLeg s j k =>
      dsimp [spParent] at hp
      split at hp
      · next hact =>
        split at hp
        · next hk0 =>
          injection hp with e; subst e
          dsimp [spPhiFromZp, capMin]; rw [if_pos hact]; split <;> omega
        · next hkne =>
          injection hp with e; subst e
          have hprev : k.val - 1 < spLegLen hL s j - 1 := by omega
          dsimp [spPhiFromZp, capMin]; rw [if_pos hact, if_pos hprev]
          split <;> split <;> omega
      · cases hp
    | hRay j d =>
      dsimp [spParent] at hp
      split at hp
      · cases hp
      · injection hp with e; subst e; dsimp [spPhiFromZp]; omega
  have htouch : ∀ {ax : Option (Fin m)} {tv : SpTreeVert m L}, spApexTouch hm hL ax tv →
      spPhiFromZp hL (.inl ax) ≤ spPhiFromZp hL (.inr tv) + 1 ∧
      spPhiFromZp hL (.inr tv) ≤ spPhiFromZp hL (.inl ax) + 1 := by
    intro ax tv ht
    cases ax with
    | none =>
      obtain ⟨s, rfl⟩ := ht
      dsimp [spPhiFromZp]; omega
    | some j =>
      rcases ht with rfl | ⟨s, rfl⟩
      · dsimp [spPhiFromZp]; omega
      · have hleg := spLegLen_bounds hm hL s j
        have hact : spLegLen hL s j - 2 < spLegLen hL s j - 1 := by omega
        dsimp [spPhiFromZp, capMin]; rw [if_pos hact]; split <;> omega
  intro u v hadj
  dsimp [spiderGraph] at hadj
  cases hu : toSpVert u with
  | inl ax =>
    cases hv : toSpVert v with
    | inl _ => rw [hu, hv] at hadj; cases hadj
    | inr tv => rw [hu, hv] at hadj; exact (htouch hadj).2
  | inr tv₁ =>
    cases hv : toSpVert v with
    | inl ax => rw [hu, hv] at hadj; exact (htouch hadj).1
    | inr tv₂ =>
      rw [hu, hv] at hadj
      rcases hadj with hp | hp
      · exact (hpar hp).2
      · exact (hpar hp).1

/-! ### Explicit Walks in `spiderGraph` -/

private theorem spAdj_parent {m L : Nat} (hm : 2 ≤ m) (hL : 1 ≤ L) {tv p : SpTreeVert m L}
    (hp : spParent hm hL tv = some p) :
    (spiderGraph m L hm hL).adj (ofSpVert (.inr tv)) (ofSpVert (.inr p)) := by
  dsimp [spiderGraph]; rw [toSpVert_ofSpVert, toSpVert_ofSpVert]; exact Or.inl hp

private theorem spAdj_touch {m L : Nat} (hm : 2 ≤ m) (hL : 1 ≤ L)
    {ax : Option (Fin m)} {tv : SpTreeVert m L} (ht : spApexTouch hm hL ax tv) :
    (spiderGraph m L hm hL).adj (ofSpVert (.inl ax)) (ofSpVert (.inr tv)) := by
  dsimp [spiderGraph]; rw [toSpVert_ofSpVert, toSpVert_ofSpVert]; exact ht

private theorem within_zLeg_down {m L : Nat} (hm : 2 ≤ m) (hL : 1 ≤ L)
    (s : Fin (spCount m L)) :
    ∀ (k : Nat) (hk : k < 2 * (m * L) - 1),
      Within (spiderGraph m L hm hL) (k + 1)
        (ofSpVert (.inr (.zLeg s ⟨k, hk⟩))) (ofSpVert (.inr .baseZ))
  | 0, hk =>
    within_stepN (spAdj_parent hm hL rfl)
  | k + 1, hk => by
    have h1 := within_stepN (spAdj_parent hm hL (show spParent hm hL (.zLeg s ⟨k + 1, hk⟩) =
      some (.zLeg s ⟨k, by omega⟩) from rfl))
    have h2 := within_zLeg_down hm hL s k (by omega)
    simpa [Nat.add_comm 1 (k + 1)] using within_join h1 h2

private theorem within_zLeg_up {m L : Nat} (hm : 2 ≤ m) (hL : 1 ≤ L)
    (s : Fin (spCount m L)) :
    ∀ (d : Nat) (k : Fin (2 * (m * L) - 1)) (hd : k.val + d < 2 * (m * L) - 1),
      Within (spiderGraph m L hm hL) d
        (ofSpVert (.inr (.zLeg s k)))
        (ofSpVert (.inr (.zLeg s ⟨k.val + d, hd⟩)))
  | 0, k, _ => rfl
  | d + 1, k, hd => by
    have prev := within_zLeg_up hm hL s d k (by omega)
    have hgp : spParent hm hL (.zLeg s ⟨k.val + d + 1, by omega⟩) =
        some (.zLeg s ⟨k.val + d, by omega⟩) := rfl
    have h1 := within_stepN ((spiderGraph m L hm hL).symmetric _ _ (spAdj_parent hm hL hgp))
    simpa [Nat.add_assoc] using within_join prev h1

private theorem within_zLeg_to_center {m L : Nat} (hm : 2 ≤ m) (hL : 1 ≤ L)
    (s : Fin (spCount m L)) (k : Fin (2 * (m * L) - 1)) :
    Within (spiderGraph m L hm hL) (2 * (m * L) - 1 - k.val)
      (ofSpVert (.inr (.zLeg s k))) (ofSpVert (.inr (.spiderCenter s))) := by
  have hM : 2 ≤ m * L := by have := Nat.mul_le_mul hm hL; omega
  have hk := k.isLt
  have hup := within_zLeg_up hm hL s (2 * (m * L) - 2 - k.val) k (by omega)
  have heq : (⟨k.val + (2 * (m * L) - 2 - k.val), by omega⟩ : Fin (2 * (m * L) - 1)) =
      ⟨2 * (m * L) - 2, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [heq] at hup
  have hlast := within_stepN ((spiderGraph m L hm hL).symmetric _ _
    (spAdj_parent hm hL (show spParent hm hL (.spiderCenter s) =
      some (.zLeg s ⟨2 * (m * L) - 2, by omega⟩) from rfl)))
  have htot := within_join hup hlast
  have hlen : 2 * (m * L) - 2 - k.val + 1 = 2 * (m * L) - 1 - k.val := by omega
  rw [hlen] at htot
  exact htot

private theorem within_center_baseZ {m L : Nat} (hm : 2 ≤ m) (hL : 1 ≤ L)
    (s : Fin (spCount m L)) :
    Within (spiderGraph m L hm hL) (2 * (m * L))
      (ofSpVert (.inr (.spiderCenter s))) (ofSpVert (.inr .baseZ)) := by
  have hM : 2 ≤ m * L := by have := Nat.mul_le_mul hm hL; omega
  have h1 := within_stepN (spAdj_parent hm hL (show spParent hm hL (.spiderCenter s) =
    some (.zLeg s ⟨2 * (m * L) - 2, by omega⟩) from rfl))
  have h2 := within_zLeg_down hm hL s (2 * (m * L) - 2) (by omega)
  have htot := within_join h1 h2
  have hlen : 1 + (2 * (m * L) - 2 + 1) = 2 * (m * L) := by omega
  rw [hlen] at htot
  exact htot

private theorem within_zpLeg_to_center {m L : Nat} (hm : 2 ≤ m) (hL : 1 ≤ L)
    (s : Fin (spCount m L)) :
    ∀ (k : Nat) (hk : k < 2 * (m * L) - 1),
      Within (spiderGraph m L hm hL) (k + 1)
        (ofSpVert (.inr (.zpLeg s ⟨k, hk⟩))) (ofSpVert (.inr (.spiderCenter s)))
  | 0, hk => within_stepN (spAdj_parent hm hL rfl)
  | k + 1, hk => by
    have h1 := within_stepN (spAdj_parent hm hL (show spParent hm hL (.zpLeg s ⟨k + 1, hk⟩) =
      some (.zpLeg s ⟨k, by omega⟩) from rfl))
    have h2 := within_zpLeg_to_center hm hL s k (by omega)
    simpa [Nat.add_comm 1 (k + 1)] using within_join h1 h2

private theorem within_center_apexZp {m L : Nat} (hm : 2 ≤ m) (hL : 1 ≤ L)
    (s : Fin (spCount m L)) :
    Within (spiderGraph m L hm hL) (2 * (m * L))
      (ofSpVert (.inr (.spiderCenter s))) (ofSpVert (.inl none)) := by
  have hM : 2 ≤ m * L := by have := Nat.mul_le_mul hm hL; omega
  have h1 := within_symmN (within_zpLeg_to_center hm hL s (2 * (m * L) - 2) (by omega))
  have h2 := within_stepN ((spiderGraph m L hm hL).symmetric _ _
    (spAdj_touch hm hL (ax := none) ⟨s, rfl⟩))
  have htot := within_join h1 h2
  have hlen : 2 * (m * L) - 2 + 1 + 1 = 2 * (m * L) := by omega
  rw [hlen] at htot
  exact htot

private theorem within_hLeg_to_center {m L : Nat} (hm : 2 ≤ m) (hL : 1 ≤ L)
    (s : Fin (spCount m L)) (j : Fin m) :
    ∀ (k : Nat) (hk : k < spLegLen hL s j - 1),
      have hleg := spLegLen_bounds hm hL s j
      Within (spiderGraph m L hm hL) (k + 1)
        (ofSpVert (.inr (.hLeg s j ⟨k, by omega⟩))) (ofSpVert (.inr (.spiderCenter s)))
  | 0, hk => by
    have hleg := spLegLen_bounds hm hL s j
    have hgp : spParent hm hL (.hLeg s j ⟨0, by omega⟩) = some (.spiderCenter s) := by
      dsimp [spParent]; rw [if_pos hk]
    exact within_stepN (spAdj_parent hm hL hgp)
  | k + 1, hk => by
    have hleg := spLegLen_bounds hm hL s j
    have hgp : spParent hm hL (.hLeg s j ⟨k + 1, by omega⟩) =
        some (.hLeg s j ⟨k, by omega⟩) := by
      dsimp [spParent]; rw [if_pos hk]
    have h1 := within_stepN (spAdj_parent hm hL hgp)
    have h2 := within_hLeg_to_center hm hL s j k (by omega)
    simpa [Nat.add_comm 1 (k + 1)] using within_join h1 h2

private theorem within_hLeg_up {m L : Nat} (hm : 2 ≤ m) (hL : 1 ≤ L)
    (s : Fin (spCount m L)) (j : Fin m) :
    ∀ (d k : Nat) (hdk : k + d < spLegLen hL s j - 1),
      have hleg := spLegLen_bounds hm hL s j
      Within (spiderGraph m L hm hL) d
        (ofSpVert (.inr (.hLeg s j ⟨k, by omega⟩)))
        (ofSpVert (.inr (.hLeg s j ⟨k + d, by omega⟩)))
  | 0, _, _ => rfl
  | d + 1, k, hdk => by
    have hleg := spLegLen_bounds hm hL s j
    have prev := within_hLeg_up hm hL s j d k (by omega)
    have hgp : spParent hm hL (.hLeg s j ⟨k + d + 1, by omega⟩) =
        some (.hLeg s j ⟨k + d, by omega⟩) := by
      dsimp [spParent]; rw [if_pos (by omega)]
    have h1 := within_stepN ((spiderGraph m L hm hL).symmetric _ _ (spAdj_parent hm hL hgp))
    simpa [Nat.add_assoc] using within_join prev h1

private theorem within_hLeg_to_h {m L : Nat} (hm : 2 ≤ m) (hL : 1 ≤ L)
    (s : Fin (spCount m L)) (j : Fin m) (k : Fin (2 * (m * L)))
    (hact : k.val < spLegLen hL s j - 1) :
    Within (spiderGraph m L hm hL) (spLegLen hL s j - 1 - k.val)
      (ofSpVert (.inr (.hLeg s j k))) (ofSpVert (.inl (some j))) := by
  have hleg := spLegLen_bounds hm hL s j
  have hup := within_hLeg_up hm hL s j (spLegLen hL s j - 2 - k.val) k.val (by omega)
  have heq1 : (⟨k.val, by omega⟩ : Fin (2 * (m * L))) = k := Fin.ext rfl
  have heq2 : (⟨k.val + (spLegLen hL s j - 2 - k.val), by omega⟩ : Fin (2 * (m * L))) =
      ⟨spLegLen hL s j - 2, by omega⟩ := Fin.ext (by dsimp; omega)
  dsimp only at hup
  rw [heq1, heq2] at hup
  have hlast := within_stepN ((spiderGraph m L hm hL).symmetric _ _
    (spAdj_touch hm hL (ax := some j) (Or.inr ⟨s, rfl⟩)))
  have htot := within_join hup hlast
  have hlen : spLegLen hL s j - 2 - k.val + 1 = spLegLen hL s j - 1 - k.val := by omega
  rw [hlen] at htot
  exact htot

private theorem within_hRay_up {m L : Nat} (hm : 2 ≤ m) (hL : 1 ≤ L) (j : Fin m) :
    ∀ (d a : Nat) (had : a + d < m * L),
      Within (spiderGraph m L hm hL) d
        (ofSpVert (.inr (.hRay j ⟨a, by omega⟩)))
        (ofSpVert (.inr (.hRay j ⟨a + d, had⟩)))
  | 0, _, _ => rfl
  | d + 1, a, had => by
    have prev := within_hRay_up hm hL j d a (by omega)
    have hgp : spParent hm hL (.hRay j ⟨a + d + 1, had⟩) =
        some (.hRay j ⟨a + d, by omega⟩) := rfl
    have h1 := within_stepN ((spiderGraph m L hm hL).symmetric _ _ (spAdj_parent hm hL hgp))
    simpa [Nat.add_assoc] using within_join prev h1

private theorem within_h_to_hRay {m L : Nat} (hm : 2 ≤ m) (hL : 1 ≤ L)
    (j : Fin m) (d : Fin (m * L)) :
    Within (spiderGraph m L hm hL) (d.val + 1)
      (ofSpVert (.inl (some j))) (ofSpVert (.inr (.hRay j d))) := by
  have hM : 2 ≤ m * L := by have := Nat.mul_le_mul hm hL; omega
  have h0 := within_stepN (spAdj_touch hm hL (ax := some j) (Or.inl rfl))
  have hup := within_hRay_up hm hL j d.val 0 (by have := d.isLt; omega)
  have heq : (⟨0 + d.val, by have := d.isLt; omega⟩ : Fin (m * L)) = d := Fin.ext (by dsimp; omega)
  rw [heq] at hup
  simpa [Nat.add_comm] using within_join h0 hup

private theorem within_center_hRay_exact {m L : Nat} (hm : 2 ≤ m) (hL : 1 ≤ L)
    (s : Fin (spCount m L)) (j : Fin m) :
    have hr := spR_bounds hm hL s j
    Within (spiderGraph m L hm hL) (2 * (m * L))
      (ofSpVert (.inr (.spiderCenter s)))
      (ofSpVert (.inr (.hRay j ⟨spR hL s j - 1, by omega⟩))) := by
  have hM : 2 ≤ m * L := by have := Nat.mul_le_mul hm hL; omega
  have hr := spR_bounds hm hL s j
  have hleg := spLegLen_bounds hm hL s j
  have h1 := within_symmN (within_hLeg_to_center hm hL s j (spLegLen hL s j - 2) (by omega))
  have h2 := within_stepN ((spiderGraph m L hm hL).symmetric _ _
    (spAdj_touch hm hL (ax := some j) (Or.inr ⟨s, rfl⟩)))
  have h3 := within_h_to_hRay hm hL j ⟨spR hL s j - 1, by omega⟩
  have htot := within_join (within_join h1 h2) h3
  have hlen : (spLegLen hL s j - 2 + 1) + 1 + (spR hL s j - 1 + 1) = 2 * (m * L) := by
    dsimp [spLegLen]; omega
  rw [hlen] at htot
  exact htot

/-! ### Exact-Sum Spider Samples: Realizability & Pairwise Ball-Incompatibility -/

/-- Sample `s_r` on `spiderGraph`: positive set `{baseZ, apexZ'}` (size 2!) and negative set
    `{hRay j d | spR s j < d + 1}`. -/
def spiderSample {m L : Nat} (hL : 1 ≤ L) (s : Fin (spCount m L)) :
    Sample (spVertCount m L) where
  pos := fun v => v = ofSpVert (.inr .baseZ) ∨ v = ofSpVert (.inl none)
  neg := fun v => ∃ (j : Fin m) (d : Fin (m * L)),
    v = ofSpVert (.inr (.hRay j d)) ∧ spR hL s j < d.val + 1
  disjoint := by
    intro v ⟨hp, ⟨j, d, hv, _⟩⟩; subst hv
    rcases hp with e | e
    · have := congrArg toSpVert e; simp at this
    · have := congrArg toSpVert e; simp at this

theorem spiderSample_realizable {m L : Nat} (hm : 2 ≤ m) (hL : 1 ≤ L)
    (s : Fin (spCount m L)) :
    Realizable (spiderGraph m L hm hL) (spiderSample hL s) := by
  let G := spiderGraph m L hm hL
  let c := ofSpVert (m := m) (L := L) (.inr (.spiderCenter s))
  let R : Int := Int.ofNat (2 * (m * L))
  refine ⟨Ball G c R, ⟨c, R, fun _ => Iff.rfl⟩, ?_, ?_⟩
  · intro v hv
    refine ⟨Int.natCast_nonneg _, ?_⟩
    rcases hv with rfl | rfl
    · exact within_center_baseZ hm hL s
    · exact within_center_apexZp hm hL s
  · intro v ⟨j, d, hv, hlt⟩ ⟨_, hw⟩; subst hv
    have hphi := phi_le_withinN (fun u => spPhiCenter hL s (toSpVert u))
      (spPhiCenter_lip hm hL s) (2 * (m * L)) c (ofSpVert (.inr (.hRay j d))) (by simpa [R] using hw)
    dsimp [c] at hphi
    rw [toSpVert_ofSpVert, toSpVert_ofSpVert] at hphi
    dsimp [spPhiCenter] at hphi
    rw [if_pos rfl] at hphi
    have hr := spR_bounds hm hL s j
    omega

theorem spiderSample_incompat {m L : Nat} (hm : 2 ≤ m) (hL : 1 ≤ L)
    (s₁ s₂ : Fin (spCount m L)) (hne : s₁ ≠ s₂)
    (B : VertexSet (spVertCount m L)) (hB : IsBall (spiderGraph m L hm hL) B)
    (h1 : Realizes B (spiderSample hL s₁)) (h2 : Realizes B (spiderSample hL s₂)) : False := by
  have hM : 2 ≤ m * L := by have := Nat.mul_le_mul hm hL; omega
  let G := spiderGraph m L hm hL
  obtain ⟨c, r, hBeq⟩ := hB
  have hZ : Ball G c r (ofSpVert (.inr .baseZ)) := (hBeq _).mp (h1.1 _ (Or.inl rfl))
  have hZp : Ball G c r (ofSpVert (.inl none)) := (hBeq _).mp (h1.1 _ (Or.inr rfl))
  have hr_nonneg : 0 ≤ r := hZ.1
  let rad := r.toNat
  have hwZ : Within G rad c (ofSpVert (.inr .baseZ)) := hZ.2
  have hwZp : Within G rad c (ofSpVert (.inl none)) := hZp.2
  -- Lower bounds on `rad` from `spPhiFromZ` and `spPhiFromZp`
  have hrad_Z : spPhiFromZ hL (toSpVert c) ≤ rad := by
    have h := phi_le_withinN (fun u => spPhiFromZ hL (toSpVert u))
      (spPhiFromZ_lip hm hL) rad (ofSpVert (.inr .baseZ)) c (within_symmN hwZ)
    dsimp only at h
    rw [toSpVert_ofSpVert] at h
    change spPhiFromZ hL (toSpVert c) ≤ 0 + rad at h
    omega
  have hrad_Zp : spPhiFromZp hL (toSpVert c) ≤ rad := by
    have h := phi_le_withinN (fun u => spPhiFromZp hL (toSpVert u))
      (spPhiFromZp_lip hm hL) rad (ofSpVert (.inl none)) c (within_symmN hwZp)
    dsimp only at h
    rw [toSpVert_ofSpVert] at h
    change spPhiFromZp hL (toSpVert c) ≤ 0 + rad at h
    omega
  -- Fact A: `c` cannot reach the tip `hRay j (M - 1)` of ANY ray `j`.
  have factA : ∀ j : Fin m, ¬ Within G rad c (ofSpVert (.inr (.hRay j ⟨m * L - 1, by omega⟩))) := by
    intro j hw
    have hr1 := spR_bounds hm hL s₁ j
    have hmem : B (ofSpVert (.inr (.hRay j ⟨m * L - 1, by omega⟩))) := (hBeq _).mpr ⟨hr_nonneg, hw⟩
    exact h1.2 _ ⟨j, ⟨m * L - 1, by omega⟩, rfl, by dsimp; omega⟩ hmem
  -- Fact B: For NO spider `s*` can `c` simultaneously reach `hRay j (r* j - 1)` for all `j`.
  have factB : ∀ sStar : Fin (spCount m L),
      ¬ (∀ j : Fin m, have hr := spR_bounds hm hL sStar j
          Within G rad c (ofSpVert (.inr (.hRay j ⟨spR hL sStar j - 1, by omega⟩)))) := by
    intro sStar hall
    have hle1 : ∀ j ∈ List.finRange m, spR hL sStar j ≤ spR hL s₁ j := by
      intro j _
      apply Classical.byContradiction
      intro hgt
      have hr := spR_bounds hm hL sStar j
      have hmem : B (ofSpVert (.inr (.hRay j ⟨spR hL sStar j - 1, by omega⟩))) :=
        (hBeq _).mpr ⟨hr_nonneg, hall j⟩
      exact h1.2 _ ⟨j, ⟨spR hL sStar j - 1, by omega⟩, rfl, by dsimp; omega⟩ hmem
    have hle2 : ∀ j ∈ List.finRange m, spR hL sStar j ≤ spR hL s₂ j := by
      intro j _
      apply Classical.byContradiction
      intro hgt
      have hr := spR_bounds hm hL sStar j
      have hmem : B (ofSpVert (.inr (.hRay j ⟨spR hL sStar j - 1, by omega⟩))) :=
        (hBeq _).mpr ⟨hr_nonneg, hall j⟩
      exact h2.2 _ ⟨j, ⟨spR hL sStar j - 1, by omega⟩, rfl, by dsimp; omega⟩ hmem
    have heq1 := sum_le_eq_imp_all_eq (List.finRange m) (spR hL sStar) (spR hL s₁) hle1
      (by rw [spR_sum hm hL sStar, spR_sum hm hL s₁])
    have heq2 := sum_le_eq_imp_all_eq (List.finRange m) (spR hL sStar) (spR hL s₂) hle2
      (by rw [spR_sum hm hL sStar, spR_sum hm hL s₂])
    have hs_eq : s₁ = s₂ := spR_eq_imp_eq hL fun j => by
      rw [← heq1 j (List.mem_finRange j), heq2 j (List.mem_finRange j)]
    exact hne hs_eq
  -- Case split on `toSpVert c`:
  cases hc : toSpVert c with
  | inl ax =>
    have hc_eq : c = ofSpVert (.inl ax) := by rw [← ofSpVert_toSpVert c, hc]
    cases ax with
    | none =>
      -- `c = apexZ'`, so `4 * M ≤ rad`
      rw [hc] at hrad_Z; dsimp [spPhiFromZ] at hrad_Z
      refine factB s₁ fun j => ?_
      have hr := spR_bounds hm hL s₁ j
      rw [hc_eq]
      have w1 := within_symmN (within_center_apexZp hm hL s₁)
      have w2 := within_center_hRay_exact hm hL s₁ j
      exact within_mono (within_join w1 w2) (by omega)
    | some j =>
      -- `c = h_j`, so `3 * M ≤ rad`
      rw [hc] at hrad_Z; dsimp [spPhiFromZ] at hrad_Z
      refine factA j ?_
      rw [hc_eq]
      exact within_mono (within_h_to_hRay hm hL j ⟨m * L - 1, by omega⟩) (by omega)
  | inr tv =>
    have hc_eq : c = ofSpVert (.inr tv) := by rw [← ofSpVert_toSpVert c, hc]
    cases tv with
    | baseZ =>
      -- `c = baseZ`, so `4 * M ≤ rad`
      rw [hc] at hrad_Zp; dsimp [spPhiFromZp] at hrad_Zp
      refine factB s₁ fun j => ?_
      have hr := spR_bounds hm hL s₁ j
      rw [hc_eq]
      have w1 := within_symmN (within_center_baseZ hm hL s₁)
      have w2 := within_center_hRay_exact hm hL s₁ j
      exact within_mono (within_join w1 w2) (by omega)
    | zLeg sStar k =>
      -- `2 * M + (2 * M - 1 - k) ≤ rad`
      rw [hc] at hrad_Zp; dsimp [spPhiFromZp] at hrad_Zp
      refine factB sStar fun j => ?_
      have hr := spR_bounds hm hL sStar j
      rw [hc_eq]
      have w1 := within_zLeg_to_center hm hL sStar k
      have w2 := within_center_hRay_exact hm hL sStar j
      exact within_mono (within_join w1 w2) (by omega)
    | spiderCenter sStar =>
      -- `2 * M ≤ rad`
      rw [hc] at hrad_Z; dsimp [spPhiFromZ] at hrad_Z
      refine factB sStar fun j => ?_
      have hr := spR_bounds hm hL sStar j
      rw [hc_eq]
      exact within_mono (within_center_hRay_exact hm hL sStar j) (by omega)
    | zpLeg sStar k =>
      -- `2 * M + (k + 1) ≤ rad`
      rw [hc] at hrad_Z; dsimp [spPhiFromZ] at hrad_Z
      refine factB sStar fun j => ?_
      have hr := spR_bounds hm hL sStar j
      rw [hc_eq]
      have w1 := within_zpLeg_to_center hm hL sStar k.val k.isLt
      have w2 := within_center_hRay_exact hm hL sStar j
      exact within_mono (within_join w1 w2) (by omega)
    | hLeg sStar j₀ k =>
      by_cases hact : k.val < spLegLen hL sStar j₀ - 1
      · rw [hc] at hrad_Z; dsimp [spPhiFromZ, capMin] at hrad_Z
        rw [if_pos hact] at hrad_Z
        by_cases hmid : 3 * (m * L) ≤ 2 * (m * L) + (k.val + 1)
        · -- `3 * M ≤ rad`, reach tip of ray `j₀` in `< 2 * M` steps
          rw [if_pos hmid] at hrad_Z
          refine factA j₀ ?_
          rw [hc_eq]
          have hleg := spLegLen_bounds hm hL sStar j₀
          have w1 := within_hLeg_to_h hm hL sStar j₀ k hact
          have w2 := within_h_to_hRay hm hL j₀ ⟨m * L - 1, by omega⟩
          exact within_mono (within_join w1 w2) (by omega)
        · -- `2 * M + (k + 1) ≤ rad`, reach `spiderCenter sStar` in `k + 1` steps
          rw [if_neg hmid] at hrad_Z
          refine factB sStar fun j => ?_
          have hr := spR_bounds hm hL sStar j
          have hleg := spLegLen_bounds hm hL sStar j₀
          rw [hc_eq]
          have w1 := within_hLeg_to_center hm hL sStar j₀ k.val hact
          have heq : (⟨k.val, by omega⟩ : Fin (2 * (m * L))) = k := Fin.ext rfl
          dsimp only at w1
          rw [heq] at w1
          have w2 := within_center_hRay_exact hm hL sStar j
          exact within_mono (within_join w1 w2) (by omega)
      · -- Inactive `hLeg` vertex is isolated in `G`, contradicting `Within G rad c baseZ`
        have hiso : ∀ w : Fin (spVertCount m L), ¬ G.adj c w := by
          intro w hadj
          dsimp [G, spiderGraph] at hadj
          rw [hc] at hadj
          cases hw : toSpVert w with
          | inl ax =>
            rw [hw] at hadj
            cases ax with
            | none =>
              obtain ⟨_, heq⟩ := hadj; cases heq
            | some j₁ =>
              rcases hadj with heq | ⟨s₁', heq⟩
              · cases heq
              · injection heq with hs hj hk
                subst hs; subst hj
                have hleg := spLegLen_bounds hm hL sStar j₀
                have hkv : k.val = spLegLen hL sStar j₀ - 2 := congrArg Fin.val hk
                omega
          | inr tv₂ =>
            rw [hw] at hadj
            rcases hadj with hp | hp
            · dsimp [spParent] at hp; rw [if_neg hact] at hp; cases hp
            · cases tv₂ with
              | baseZ => cases hp
              | zLeg _ _ => dsimp [spParent] at hp; split at hp <;> (injection hp with e; cases e)
              | spiderCenter _ => dsimp [spParent] at hp; injection hp with e; cases e
              | zpLeg _ _ => dsimp [spParent] at hp; split at hp <;> (injection hp with e; cases e)
              | hRay _ _ =>
                dsimp [spParent] at hp; split at hp
                · cases hp
                · injection hp with e; cases e
              | hLeg s' j' k' =>
                dsimp [spParent] at hp
                split at hp
                · next hact' =>
                  split at hp
                  · injection hp with e; cases e
                  · injection hp with e
                    injection e with hs hj hk
                    subst hs; subst hj
                    have hkv : k'.val - 1 = k.val := congrArg Fin.val hk
                    omega
                · cases hp
        have hreach_eq : ∀ d : Nat, ∀ v : Fin (spVertCount m L), Within G d c v → v = c := by
          intro d
          induction d with
          | zero => intro v h; exact h.symm
          | succ d ih =>
            intro v h
            rcases h with h | ⟨x, hcx, _⟩
            · exact ih v h
            · exact False.elim (hiso x hcx)
        have hbase_eq := hreach_eq rad (ofSpVert (.inr .baseZ)) hwZ
        have := congrArg toSpVert hbase_eq
        rw [toSpVert_ofSpVert, hc] at this
        cases this
    | hRay j d =>
      -- `3 * M ≤ rad`, reach tip of ray `j` in `≤ M` steps
      rw [hc] at hrad_Z; dsimp [spPhiFromZ] at hrad_Z
      refine factA j ?_
      rw [hc_eq]
      have hd := d.isLt
      have w := within_hRay_up hm hL j (m * L - 1 - d.val) d.val (by omega)
      have heq1 : (⟨d.val, by omega⟩ : Fin (m * L)) = d := Fin.ext rfl
      have heq2 : (⟨d.val + (m * L - 1 - d.val), by omega⟩ : Fin (m * L)) =
          ⟨m * L - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq1, heq2] at w
      exact within_mono w (by omega)

/-- **Unconditional Linear `Ω(t)` Negative-Witness Lower Bound for Proper Compression**:
    For EVERY treewidth `t ≥ 4` and EVERY bit budget `b : Nat` (arbitrarily large!), there exists
    a nonempty graph `G` with `TreewidthAtMost G t` admitting NO proper sample compression scheme
    with `kNeg ≤ t - 4` negative witnesses (i.e., forcing `k_neg ≥ t - 3`), regardless of how
    large the total point budget `k : Nat` is. -/
theorem proper_neg_points_linear_lower_bound (t b : Nat) (ht : 4 ≤ t) :
    ∃ (n : Nat) (G : Graph n),
      1 ≤ n ∧ TreewidthAtMost G t ∧
      ∀ (k kNeg : Nat), kNeg + 4 ≤ t →
        ¬ ∃ C : ProperCompression n G k b, NegPointsAtMost C kNeg := by
  let m := t - 2
  have hm : 2 ≤ m := by omega
  have hm2 : m + 2 = t := by omega
  let C_const := 4 * (m - 1) * ((m * m) ^ (m - 2)) * (2 ^ (b + 1))
  let L := C_const + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  let n := spVertCount m L
  let G := spiderGraph m L hm hL
  refine ⟨n, G, spVertCount_pos m L, hm2 ▸ spiderGraph_treewidth m L hm hL, ?_⟩
  intro k kNeg hkNeg
  have hk_le : kNeg ≤ m - 2 := by omega
  let P_list : List (Fin n) := [ofSpVert (.inr .baseZ), ofSpVert (.inl none)]
  let N_list : List (Fin n) :=
    (List.finRange m).flatMap fun j =>
      (List.finRange (m * L)).map fun d => ofSpVert (.inr (.hRay j d))
  apply no_proper_neg_compression_of_incompat (k := k) (b := b) (kNeg := kNeg)
    P_list N_list (spiderSample hL)
  · exact spiderSample_realizable hm hL
  · intro s v hv
    rcases hv with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  · intro s v ⟨j, d, hv, _⟩; subst hv
    dsimp [N_list]
    rw [List.mem_flatMap]
    exact ⟨j, List.mem_finRange j, List.mem_map_of_mem (List.mem_finRange d)⟩
  · exact spiderSample_incompat hm hL
  · have hP_len : P_list.length = 2 := rfl
    have hN_len : N_list.length = (m * m) * L := by
      dsimp [N_list]
      rw [flatMap_length_eq_sum,
          sum_map_const' _ _ (m * L) (fun _ _ => by simp),
          List.length_finRange, Nat.mul_assoc]
    have hN_pos : 1 ≤ (m * m) * L := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hL
    have hmaxN : max 1 N_list.length = (m * m) * L := by rw [hN_len]; omega
    rw [hP_len, hmaxN, spCount_eq]
    have hmul_pow : ∀ (a u d : Nat), (a * u) ^ d = (a ^ d) * (u ^ d) := by
      intro a u d
      induction d with
      | zero => simp
      | succ d ih =>
        simp only [Nat.pow_succ, ih]
        rw [← Nat.mul_assoc, Nat.mul_assoc (a ^ d) (u ^ d) a,
            Nat.mul_comm (u ^ d) a, ← Nat.mul_assoc (a ^ d) a (u ^ d),
            Nat.mul_assoc ((a ^ d) * a) (u ^ d) u]
    have hcap : 2 ^ 2 * (kNeg + 1) * (((m * m) * L) ^ kNeg) * 2 ^ (b + 1) ≤
        C_const * (L ^ (m - 2)) := by
      have hk1 : kNeg + 1 ≤ m - 1 := by omega
      have hpow_le : ((m * m) * L) ^ kNeg ≤ ((m * m) * L) ^ (m - 2) :=
        pow_mono_exp' hN_pos hk_le
      calc
        2 ^ 2 * (kNeg + 1) * (((m * m) * L) ^ kNeg) * 2 ^ (b + 1)
          ≤ 4 * (m - 1) * (((m * m) * L) ^ (m - 2)) * 2 ^ (b + 1) := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hk1) hpow_le)
        _ = 4 * (m - 1) * (((m * m) ^ (m - 2)) * (L ^ (m - 2))) * 2 ^ (b + 1) := by
            rw [hmul_pow]
        _ = C_const * (L ^ (m - 2)) := by
            dsimp [C_const]
            rw [← Nat.mul_assoc (4 * (m - 1)) ((m * m) ^ (m - 2)) (L ^ (m - 2)),
                Nat.mul_assoc (4 * (m - 1) * ((m * m) ^ (m - 2))) (L ^ (m - 2)) (2 ^ (b + 1)),
                Nat.mul_comm (L ^ (m - 2)) (2 ^ (b + 1)),
                ← Nat.mul_assoc]
    have hLm2_pos : 1 ≤ L ^ (m - 2) := by
      have := pow_mono_base' hL (m - 2); simpa using this
    have hstrict : C_const * (L ^ (m - 2)) < L ^ (m - 1) := by
      have hpow_split : L ^ (m - 1) = L * (L ^ (m - 2)) := by
        have hm1 : m - 1 = (m - 2) + 1 := by omega
        rw [hm1, Nat.pow_succ, Nat.mul_comm]
      have hL_split : L * (L ^ (m - 2)) = C_const * (L ^ (m - 2)) + L ^ (m - 2) := by
        dsimp [L]; rw [Nat.add_mul, Nat.one_mul]
      rw [hpow_split, hL_split]
      omega
    exact Nat.lt_of_le_of_lt hcap hstrict

end ExactSumApexSpider

/-! ## Section 4: Positive-Only Improper Upper Bound & Full Proper-vs-Improper Separation -/

section ProperVsImproperNegSeparation

private def blankSampleN (n : Nat) : Sample n :=
  ⟨fun _ => False, fun _ => False, fun _ h => h.1⟩

private theorem of_fibers_improper_posOnly {n : Nat} {G : Graph n} {I : Type}
    (msg : I → Msg n) (out : I → VertexSet n) {k b : Nat}
    (hpos_only : ∀ i, ∀ v, ¬ (msg i).1.neg v)
    (supply : ∀ s, Realizable G s → (∃ x, s.pos x) → ∃ i,
      (∃ x, supp (msg i).1 x) ∧ Subsample s (msg i).1 ∧ sampleSize (msg i).1 ≤ k ∧
      (msg i).2.length ≤ b ∧ ∀ j, msg j = msg i → Realizes (out j) s) :
    ∃ C : SampleCompression n G k b, SampleNegPointsAtMost C 0 := by
  classical
  let D (m : Msg n) : VertexSet n :=
    if e : (∃ x, supp m.1 x) ∧ ∃ i, msg i = m then out e.2.choose else fun _ => False
  have get (s : Sample n) (hs : Realizable G s) : ∃ m : Msg n,
      Subsample s m.1 ∧ sampleSize m.1 ≤ k ∧ m.2.length ≤ b ∧
      (∀ v, ¬ m.1.neg v) ∧ Realizes (D m) s := by
    by_cases hp : ∃ x, s.pos x
    · obtain ⟨i, ne, ret, pt, bi, all⟩ := supply s hs hp
      refine ⟨msg i, ret, pt, bi, hpos_only i, ?_⟩
      have e : (∃ x, supp (msg i).1 x) ∧ ∃ j, msg j = msg i := ⟨ne, i, rfl⟩
      simpa only [D, dif_pos e] using all e.2.choose e.2.choose_spec
    · refine ⟨(blankSampleN n, []), ⟨fun _ h => h.elim, fun _ h => h.elim⟩, ?_,
              Nat.zero_le _, fun _ h => h, ?_⟩
      · exact Nat.le_trans (card_cover _ [] (fun _ h => h.elim False.elim False.elim)) (Nat.zero_le k)
      · have no : ¬ ∃ x, supp (blankSampleN n) x := by simp [supp, blankSampleN]
        simp only [D, no, false_and, dif_neg, not_false_eq_true]
        exact ⟨fun x hx => (hp ⟨x, hx⟩).elim, fun _ _ h => h⟩
  let Cfn (s : Sample n) := if h : Realizable G s then (get s h).choose else (blankSampleN n, [])
  have ok (s : Sample n) (h : Realizable G s) :
      Subsample s (Cfn s).1 ∧ sampleSize (Cfn s).1 ≤ k ∧ (Cfn s).2.length ≤ b ∧
      (∀ v, ¬ (Cfn s).1.neg v) ∧ Realizes (D (Cfn s)) s := by
    simpa only [Cfn, dif_pos h] using (get s h).choose_spec
  let C : SampleCompression n G k b := {
    compress := Cfn
    reconstruct := D
    retained := fun s h => (ok s h).1
    points_bound := fun s h => (ok s h).2.1
    bits_bound := fun s h => (ok s h).2.2.1
    correct := fun s h => (ok s h).2.2.2.2
  }
  refine ⟨C, (sampleNegPointsAtMost_zero_iff_positiveOnly C).mpr ?_⟩
  intro s h v
  exact (ok s h).2.2.2.1 v

private inductive IncListFin' {n : Nat} : List (Fin n) → Prop where
  | nil : IncListFin' []
  | cons {a : Fin n} {xs : List (Fin n)} :
      (∀ x ∈ xs, a.val < x.val) → IncListFin' xs → IncListFin' (a :: xs)

private theorem incListFin'_filter {n : Nat} (pred : Fin n → Bool) :
    ∀ {xs : List (Fin n)}, IncListFin' xs → IncListFin' (xs.filter pred)
  | [], .nil => .nil
  | a :: xs, .cons hlt htail => by
    simp only [List.filter_cons]
    split
    · exact .cons (fun x hx => hlt x (List.mem_filter.mp hx).1) (incListFin'_filter pred htail)
    · exact incListFin'_filter pred htail

private theorem incListFin'_map_succ {m : Nat} :
    ∀ {xs : List (Fin m)}, IncListFin' xs → IncListFin' (xs.map Fin.succ)
  | [], .nil => .nil
  | a :: xs, .cons hlt htail => by
    rw [List.map_cons]
    refine .cons ?_ (incListFin'_map_succ htail)
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := hlt y hy
    simp [Fin.val_succ]; omega

private theorem incListFin'_finRange : ∀ (n : Nat), IncListFin' (List.finRange n)
  | 0 => .nil
  | m + 1 => by
    rw [List.finRange_succ]
    refine .cons ?_ (incListFin'_map_succ (incListFin'_finRange m))
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    simp [Fin.val_succ]

private theorem incListFin'_eq_of_mem_iff {n : Nat} :
    ∀ {xs ys : List (Fin n)}, IncListFin' xs → IncListFin' ys →
      (∀ v, v ∈ xs ↔ v ∈ ys) → xs = ys
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => by cases (h b).mpr List.mem_cons_self
  | a :: _, [], _, _, h => by cases (h a).mp List.mem_cons_self
  | a :: xs, b :: ys, .cons ha hta, .cons hb htb, h => by
    have hab : a = b := by
      rcases List.mem_cons.mp ((h a).mp List.mem_cons_self) with rfl | hays
      · rfl
      · rcases List.mem_cons.mp ((h b).mpr List.mem_cons_self) with hba | hbxs
        · exact hba.symm
        · have h1 := ha b hbxs; have h2 := hb a hays; omega
    subst hab
    congr 1
    apply incListFin'_eq_of_mem_iff hta htb
    intro v
    constructor
    · intro hv
      have hne : v ≠ a := fun e => by subst e; exact Nat.lt_irrefl _ (ha v hv)
      exact (List.mem_cons.mp ((h v).mp (List.mem_cons_of_mem a hv))).resolve_left hne
    · intro hv
      have hne : v ≠ a := fun e => by subst e; exact Nat.lt_irrefl _ (hb v hv)
      exact (List.mem_cons.mp ((h v).mpr (List.mem_cons_of_mem a hv))).resolve_left hne

private theorem filter_compl_length' {α : Type} [DecidableEq α] {P Q : List α}
    (hP : P.Nodup) (hQ : Q.Nodup) (hsub : Q ⊆ P) :
    (P.filter (fun v => decide (v ∉ Q))).length = P.length - Q.length := by
  have hsplit : (P.filter (fun v => decide (v ∈ Q))).length +
      (P.filter (fun v => decide (v ∉ Q))).length = P.length := by
    clear hP hQ hsub
    induction P with
    | nil => simp
    | cons x xs ih =>
      by_cases hx : x ∈ Q
      · simp only [List.filter_cons, List.length_cons, hx, not_true_eq_false, decide_false,
                   decide_true, Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [List.filter_cons, List.length_cons, hx, not_false_eq_true, decide_false,
                   decide_true, Bool.false_eq_true, ↓reduceIte]; omega
  have hQ_eq : (P.filter (fun v => decide (v ∈ Q))).length = Q.length := by
    apply Nat.le_antisymm
    · exact cover (hP.filter _) (fun v hv => decide_eq_true_eq.mp (List.mem_filter.mp hv).2)
    · exact cover hQ (fun v hv => List.mem_filter.mpr ⟨hsub hv, decide_eq_true hv⟩)
  omega

private theorem filter_mem_sublistsLen' {α : Type} (pred : α → Bool) :
    ∀ (xs : List α), xs.filter pred ∈ sublistsLen (xs.filter pred).length xs
  | [] => by simp [sublistsLen]
  | x :: xs => by
    have ih := filter_mem_sublistsLen' pred xs
    by_cases h : pred x
    · simp only [List.filter_cons, h, ↓reduceIte, List.length_cons, sublistsLen,
                 List.mem_append, List.mem_map]
      exact Or.inl ⟨xs.filter pred, ih, rfl⟩
    · simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte]
      cases hlen : (xs.filter pred).length with
      | zero => rw [List.length_eq_zero_iff.mp hlen]; simp [sublistsLen]
      | succ r =>
        rw [hlen] at ih
        simp only [sublistsLen, List.mem_append]
        exact Or.inr ih

private structure OriginImproperPos {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) where
  small : Sample n
  pos_only : ∀ v, ¬ small.neg v
  cfg : PathCutSpec n t × List (Fin n) × List (Fin n)
  mem_cands : cfg ∈ buildCandsImproper D small
  sz_pos : (elems small.pos).length ≤ 2 * t + 3

/-- Explicit positive-only (`k_neg = 0`) improper ball compression for EVERY `t ≥ 1`,
    with `k = 2t + 3` positive points and `b = ceilLog2 (maxStatesImproper t)` bits. -/
theorem improper_positive_only_2t_plus_3 {n t : Nat} (ht : 1 ≤ t)
    (G : Graph n) (tw : TreewidthAtMost G t) :
    ∃ C : SampleCompression n G (2 * t + 3) (ceilLog2 (maxStatesImproper t)),
      SampleNegPointsAtMost C 0 := by
  classical
  obtain ⟨a₀, ⟨D₀⟩⟩ := tw
  obtain ⟨a, D, hne_bags⟩ := reduce_td D₀
  let b := ceilLog2 (maxStatesImproper t)
  let msgFn (p : OriginImproperPos D) : Msg n :=
    (p.small, encodeIdx b (buildCandsImproper D p.small) p.cfg)
  let outFn (p : OriginImproperPos D) : VertexSet n :=
    core (evalPathCut D p.cfg.1) (fun z => z ∈ p.cfg.2.2) (fun y => y ∈ p.cfg.2.1)
  apply of_fibers_improper_posOnly msgFn outFn (fun p => p.pos_only)
  intro s ⟨B, ⟨c, r, hB⟩, hb⟩ ⟨x₀, hx₀⟩
  have hB_eq : B = Ball G c r := funext fun y => propext (hB y)
  subst hB_eq
  obtain ⟨sp, hord, hr_mem, hsp_in, hsp_pos, hleft, hright_pos⟩ :=
    locate_path_2t D hne_bags ht s.pos c ⟨x₀, hx₀⟩
  let al := sp.verts
  have hal_nd : al.Nodup := nodup_path_verts hord
  let S_cut := evalPathCut D sp
  obtain ⟨O, f, oList, hO_wall, hfp, hlower, hupper, hU_card, hO_eq, hO_mem⟩ :=
    positive_fibers (S := S_cut) hb hleft hright_pos
  let U : VertexSet n := fun x => ∃ z, O z ∧ f z = x
  have up : Subset U s.pos := by rintro _ ⟨z, hz, rfl⟩; exact hfp z hz
  let m : Sample n :=
    ⟨fun y => U y ∨ y ∈ al,
     fun _ => False,
     fun _ h => h.2⟩
  have hret : Subsample s m :=
    ⟨fun y z => z.elim (up y) (hsp_pos y), fun _ h => h.elim⟩
  have hal_len : al.length ≤ 3 := by
    change al.length ∈ [1, 2, 3] at hr_mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_mem
    rcases hr_mem with h1 | h2 | h3 <;> omega
  have hal_ne : ∃ v, v ∈ al := by
    cases h_al : al with
    | nil =>
      have : al.length ∈ [1, 2, 3] := hr_mem
      rw [h_al] at this; simp at this
    | cons v _ => exact ⟨v, List.mem_cons_self⟩
  obtain ⟨v_anc, hv_anc⟩ := hal_ne
  have hv_supp_m : supp m v_anc := Or.inl (Or.inr hv_anc)
  let ws := elems S_cut.wall
  have hwall_2t : setCard S_cut.wall ≤ 2 * t := by
    rcases hsp_in with h1 | h2 | h3
    · exact Nat.le_trans (specsTrim_wall_bound D _ _ sp h1) (by omega)
    · exact Nat.le_trans (specsBag_wall_bound D _ _ sp h2) (by omega)
    · exact specsBridge_wall_bound D _ _ sp h3
  have hws_len : ws.length ≤ 2 * t := hwall_2t
  let P := elems m.pos
  have hsz_pos : P.length ≤ 2 * t + 3 := by
    have hc := cover (nodup_elems m.pos) (ys := al ++ ws.map f) fun y hy => by
      rcases (mem_elems m.pos y).mp hy with ⟨z, hz, rfl⟩ | hmem
      · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
          ⟨z, (mem_elems _ _).mpr (hO_wall z hz), rfl⟩))
      · exact List.mem_append.mpr (Or.inl hmem)
    simp only [List.length_append, List.length_map] at hc
    dsimp [P]; omega
  have hsz_supp : sampleSize m ≤ 2 * t + 3 := by
    have heq_supp : supp m = m.pos := by
      funext y; apply propext; simp [supp, m]
    change setCard (supp m) ≤ 2 * t + 3
    rw [heq_supp]
    exact hsz_pos
  let posSub := P.filter (fun v => decide (v ∈ al))
  have hal_P : ∀ v ∈ al, v ∈ P ∨ v ∈ ([] : List (Fin n)) := fun v hv =>
    Or.inl ((mem_elems m.pos v).mpr (Or.inr hv))
  have hcanon_eq : canonSet posSub [] = al := by
    have := canonSet_path_verts hord (P := P) (N := []) hal_P
    simpa using this
  have hposSub_eq_al : posSub.length = al.length := by
    have h1 : posSub ⊆ al := fun v hv => decide_eq_true_eq.mp (List.mem_filter.mp hv).2
    have h2 : al ⊆ posSub := fun v hv =>
      List.mem_filter.mpr ⟨(mem_elems m.pos v).mpr (Or.inr hv), decide_eq_true hv⟩
    exact Nat.le_antisymm (cover ((nodup_elems m.pos).filter _) h1) (cover hal_nd h2)
  let outSub := posSub.filter (fun v => decide (¬ U v))
  let uList := P.filter (fun v => decide (v ∉ outSub))
  have huList_iff : ∀ v, v ∈ uList ↔ U v := by
    intro v
    simp only [uList, outSub, posSub, P, List.mem_filter, mem_elems, decide_eq_true_eq]
    constructor
    · rintro ⟨hmpos, hnot⟩
      rcases hmpos with hU | hval
      · exact hU
      · apply Classical.byContradiction
        intro hnU
        exact hnot ⟨⟨Or.inr hval, hval⟩, hnU⟩
    · intro hU
      exact ⟨Or.inl hU, fun ⟨_, hnU⟩ => hnU hU⟩
  have hU_fun_eq : (fun v => v ∈ uList) = U := funext fun v => propext (huList_iff v)
  have hout_nd : outSub.Nodup := ((nodup_elems m.pos).filter _).filter _
  have hout_subP : outSub ⊆ P := fun v hv => (List.mem_filter.mp (List.mem_filter.mp hv).1).1
  have huList_len : uList.length = P.length - outSub.length :=
    filter_compl_length' (nodup_elems m.pos) hout_nd hout_subP
  have helemsU_eq : elems U = uList := by
    have hP_in : IncListFin' P := incListFin'_filter _ (incListFin'_finRange n)
    apply incListFin'_eq_of_mem_iff
      (incListFin'_filter _ (incListFin'_finRange n))
      (incListFin'_filter _ hP_in)
    intro v
    change v ∈ elems U ↔ v ∈ uList
    rw [mem_elems, huList_iff]
  have hmem_bucket : ∀ (cap : Nat) (specs : List (PathCutSpec n t)),
      setCard S_cut.wall ≤ cap → sp ∈ specs →
      (sp, uList, oList) ∈
        buildBucketImproper cap al.length P posSub specs (evalPathCut D) := by
    intro cap specs hcap hsp_mem
    unfold buildBucketImproper
    rw [List.mem_flatMap]
    refine ⟨sp, hsp_mem, ?_⟩
    rw [List.mem_flatMap]
    have hout_le : outSub.length ≤ posSub.length :=
      cover hout_nd (ys := posSub) (fun v hv => (List.mem_filter.mp hv).1)
    refine ⟨outSub.length, List.mem_range.mpr (by omega), ?_⟩
    have hP_minus : P.length - outSub.length ≤ cap := by
      rw [← huList_len, ← helemsU_eq]
      exact Nat.le_trans hU_card hcap
    rw [if_pos hP_minus, List.mem_flatMap]
    refine ⟨outSub, filter_mem_sublistsLen' _ posSub, ?_⟩
    rw [List.mem_map]
    refine ⟨oList, ?_, rfl⟩
    change oList ∈ choices (hitFibers S_cut (fun v => v ∈ uList))
    rw [hU_fun_eq]; exact hO_mem
  have hcfg_mem : (sp, uList, oList) ∈ buildCandsImproper D m := by
    unfold buildCandsImproper
    rw [List.mem_flatMap]
    refine ⟨al.length, hr_mem, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨posSub, hposSub_eq_al ▸ filter_mem_sublistsLen' _ P, ?_⟩
    rw [hcanon_eq]
    simp only [List.mem_append]
    rcases hsp_in with h1 | h2 | h3
    · exact Or.inl (Or.inl (hmem_bucket t _ (specsTrim_wall_bound D _ _ sp h1) h1))
    · exact Or.inl (Or.inr (hmem_bucket (t + 1) _ (specsBag_wall_bound D _ _ sp h2) h2))
    · exact Or.inr (hmem_bucket (2 * t) _ (specsBridge_wall_bound D _ _ sp h3) h3)
  let p₀ : OriginImproperPos D := ⟨m, fun _ h => h, (sp, uList, oList), hcfg_mem, hsz_pos⟩
  have hlen_cands : (buildCandsImproper D m).length ≤ 2 ^ b := by
    have h1 := buildCandsImproper_length_le D m
    have h2 := stateBoundImproper_le_maxStates t hsz_pos
    have h3 := le_two_pow_ceilLog2 (maxStatesImproper t)
    exact Nat.le_trans (Nat.le_trans h1 h2) h3
  refine ⟨p₀, ⟨v_anc, hv_supp_m⟩, hret, hsz_supp,
          Nat.le_of_eq (encodeIdx_length b (buildCandsImproper D m) (sp, uList, oList)), ?_⟩
  intro q hq
  have hms : q.small = p₀.small := congrArg Prod.fst hq
  have hbits : encodeIdx b (buildCandsImproper D q.small) q.cfg =
      encodeIdx b (buildCandsImproper D p₀.small) p₀.cfg := congrArg Prod.snd hq
  rw [hms] at hbits
  have hq_mem' : q.cfg ∈ buildCandsImproper D p₀.small := hms ▸ q.mem_cands
  have hcfg_eq : q.cfg = p₀.cfg := encodeIdx_inj hlen_cands hq_mem' p₀.mem_cands hbits
  have hout_eq : outFn q = core S_cut O U := by
    dsimp [outFn]
    rw [hcfg_eq]
    dsimp [p₀, S_cut]
    rw [hU_fun_eq]
    rw [← hO_eq]
  rw [hout_eq]
  exact ⟨fun x hx => hlower x hx, fun x hx hcore => hb.2 x hx (hupper x hcore)⟩

/-- **Complete Proper vs. Improper Negative-Witness Separation**:
    1. **Improper (`k_neg = 0` for all `t ≥ 1`)**: Every graph `G` with `TreewidthAtMost G t`
       admits a positive-only improper compression scheme with `2t + 3` positive points, `0`
       negative points (`SampleNegPointsAtMost C 0`), and `ceilLog2 (maxStatesImproper t)` bits.
    2. **Proper (`k_neg ≥ 1` for all `t ≥ 2`)**: For every `t ≥ 2` and every bit budget `b`,
       there exists a nonempty `TreewidthAtMost G t` graph admitting NO positive-only proper
       compression (`NegPointsAtMost C 0`) for any `k : Nat`.
    3. **Proper (`k_neg ≥ t - 3 = Ω(t)` for all `t ≥ 4`)**: For every `t ≥ 4` and every bit
       budget `b`, there exists a nonempty `TreewidthAtMost G t` graph admitting NO proper
       compression with `kNeg ≤ t - 4` negative points for any `k : Nat`. -/
theorem proper_vs_improper_neg_witness_separation :
    (∀ (n t : Nat), 1 ≤ t → ∀ G : Graph n, TreewidthAtMost G t →
      ∃ C : SampleCompression n G (2 * t + 3) (ceilLog2 (maxStatesImproper t)),
        SampleNegPointsAtMost C 0) ∧
    (∀ (t b : Nat), 2 ≤ t →
      ∃ (n : Nat) (G : Graph n), 1 ≤ n ∧ TreewidthAtMost G t ∧
        ∀ (k : Nat), ¬ ∃ C : ProperCompression n G k b, NegPointsAtMost C 0) ∧
    (∀ (t b : Nat), 4 ≤ t →
      ∃ (n : Nat) (G : Graph n), 1 ≤ n ∧ TreewidthAtMost G t ∧
        ∀ (k kNeg : Nat), kNeg + 4 ≤ t →
          ¬ ∃ C : ProperCompression n G k b, NegPointsAtMost C kNeg) :=
  ⟨fun _ _ ht G tw => improper_positive_only_2t_plus_3 ht G tw,
   fun t b ht => no_positive_only_proper_ge_2 t b ht,
   fun t b ht => proper_neg_points_linear_lower_bound t b ht⟩

end ProperVsImproperNegSeparation

end Research.Compact.ProperNegativeLowerBound
