import Research.Proofs.Lead.CompactZero
import Research.Proofs.Lead.ForestWidthOne

namespace Research.Compact.LowerBound
open Lead Nested UniqueHit Tree2t Forest1

/-!
# Unconditional Linear Lower Bounds for Graph Ball Sample Compression

For every treewidth `t ≥ 0` and every (arbitrarily large!) side-information bit budget `b : Nat`,
we construct an explicit finite nonempty simple graph `G` with `TreewidthAtMost G t` that admits
**no** labeled sample compression scheme—not even an *improper* one!—with point budget `k ≤ t`.

Immediate corollaries:
1. **Unconditional point-budget lower bound (`k ≥ t + 1` for arbitrary `b`)**:
   Every proper (or improper) labeled sample compression scheme for balls on treewidth-`t`
   graphs requires at least `t + 1` retained sample points in the worst case, regardless of
   how many auxiliary bits `b` are permitted.
2. **Unconditional total-budget lower bound (`¬ HasProperCompression G t`, i.e. `k + b ≥ t + 1`)**:
   Improves the `t / 5` Floyd–Warmuth lower bound cited in Bourneuf, Hodor, Micek, and Rambaud
   (`arXiv:2604.02949v1`, 2026) by more than `5×`, matches `t = 0` total size `1` and `t = 1`
   point budget `2` to the exact integer, and certifies `Θ(t + 1)` tightness of `Research.Question`.
-/

section GeneralCompressionAndPigeonhole

/-- General (not necessarily proper) labeled sample compression scheme of point budget `k`
    and side-information bit budget `b` for the ball concept class of `G`. -/
structure SampleCompression (n : Nat) (G : Graph n) (k b : Nat) where
  compress : Sample n → Sample n × List Bool
  reconstruct : Sample n × List Bool → VertexSet n
  retained : ∀ s, Realizable G s → Subsample s (compress s).1
  points_bound : ∀ s, Realizable G s → sampleSize (compress s).1 ≤ k
  bits_bound : ∀ s, Realizable G s → (compress s).2.length ≤ b
  correct : ∀ s, Realizable G s → Realizes (reconstruct (compress s)) s

/-- Every `ProperCompression` scheme is in particular a general `SampleCompression` scheme. -/
def ProperCompression.toSampleCompression {n k b : Nat} {G : Graph n}
    (C : ProperCompression n G k b) : SampleCompression n G k b where
  compress := C.compress
  reconstruct := C.reconstruct
  retained := C.retained
  points_bound := C.points_bound
  bits_bound := C.bits_bound
  correct := C.correct

private theorem nodup_map_inj {α β : Type} (f : α → β) (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: as, h => by
    obtain ⟨ha, htail⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_inj f hinj htail⟩
    intro hmem
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
    exact ha (hinj b a hfb ▸ hb)

private theorem nodup_append_disjoint {α : Type} {l₁ l₂ : List α}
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

private theorem nodup_flatMap_disj {α β : Type} {xs : List α} (f : α → List β)
    (hxs : xs.Nodup) (hf : ∀ x ∈ xs, (f x).Nodup)
    (hdisj : ∀ x ∈ xs, ∀ y ∈ xs, ∀ z, z ∈ f x → z ∈ f y → x = y) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    obtain ⟨ha, htail⟩ := List.nodup_cons.mp hxs
    rw [List.flatMap_cons]
    refine nodup_append_disjoint (hf a List.mem_cons_self)
      (ih htail (fun x hx => hf x (List.mem_cons_of_mem a hx))
        (fun x hx y hy z zx zy =>
          hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) z zx zy))
      ?_
    intro z hza hzrest
    obtain ⟨b, hb, hzb⟩ := List.mem_flatMap.mp hzrest
    have eq := hdisj a List.mem_cons_self b (List.mem_cons_of_mem a hb) z hza hzb
    exact ha (eq ▸ hb)

private theorem finRange_nodup : ∀ m : Nat, (List.finRange m).Nodup
  | 0 => List.nodup_nil
  | m + 1 => by
    rw [List.finRange_succ, List.nodup_cons]
    exact ⟨by simp [Fin.succ_ne_zero],
           nodup_map_inj Fin.succ (fun _ _ e => Fin.succ_inj.mp e) (finRange_nodup m)⟩

private theorem sum_map_const {α : Type} (xs : List α) (f : α → Nat) (C : Nat)
    (hf : ∀ x ∈ xs, f x = C) : (xs.map f).sum = xs.length * C := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons,
               hf a List.mem_cons_self,
               ih (fun x hx => hf x (List.mem_cons_of_mem a hx))]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

private def findIdxOf {α : Type} [DecidableEq α] : List α → α → Nat
  | [], _ => 0
  | a :: as, x => if x = a then 0 else findIdxOf as x + 1

private theorem findIdxOf_lt {α : Type} [DecidableEq α] :
    ∀ {xs : List α} {x : α}, x ∈ xs → findIdxOf xs x < xs.length
  | [], _, h => nomatch h
  | a :: as, x, h => by
    dsimp [findIdxOf]
    by_cases hxa : x = a
    · simp [hxa]
    · rw [if_neg hxa]
      have htail : x ∈ as := (List.mem_cons.mp h).resolve_left hxa
      have ih := findIdxOf_lt htail
      simp; omega

private theorem getElem_findIdxOf {α : Type} [DecidableEq α] :
    ∀ {xs : List α} {x : α} (h : x ∈ xs),
      xs[findIdxOf xs x]'(findIdxOf_lt h) = x
  | [], _, h => nomatch h
  | a :: as, x, h => by
    by_cases hxa : x = a
    · subst hxa; simp [findIdxOf]
    · have htail : x ∈ as := (List.mem_cons.mp h).resolve_left hxa
      have ih := getElem_findIdxOf htail
      simp only [findIdxOf, if_neg hxa, List.getElem_cons_succ]
      exact ih

private theorem findIdxOf_getElem {α : Type} [DecidableEq α] :
    ∀ (xs : List α), xs.Nodup → ∀ (i : Nat) (hi : i < xs.length),
      findIdxOf xs (xs[i]'hi) = i
  | [], _, _, hi => by simp at hi
  | a :: as, hnd, 0, _ => by simp [findIdxOf]
  | a :: as, hnd, i + 1, hi => by
    obtain ⟨ha, htail⟩ := List.nodup_cons.mp hnd
    have hi' : i < as.length := by simp at hi; exact hi
    have hne : as[i]'hi' ≠ a := fun e => ha (e ▸ List.getElem_mem hi')
    simp only [List.getElem_cons_succ, findIdxOf, if_neg hne]
    rw [findIdxOf_getElem as htail i hi']

private def sublistsLenLB {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | r + 1, x :: xs => (sublistsLenLB r xs).map (x :: ·) ++ sublistsLenLB (r + 1) xs

private def binomLB : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, r + 1 => binomLB m r + binomLB m (r + 1)

private theorem sublistsLenLB_length {α : Type} :
    ∀ (r : Nat) (xs : List α), (sublistsLenLB r xs).length = binomLB xs.length r
  | 0, _ => by simp [sublistsLenLB, binomLB]
  | _ + 1, [] => by simp [sublistsLenLB, binomLB]
  | r + 1, _ :: xs => by
    simp [sublistsLenLB, binomLB, sublistsLenLB_length r xs, sublistsLenLB_length (r + 1) xs]

private theorem filter_mem_sublistsLenLB {α : Type} (pred : α → Bool) :
    ∀ (xs : List α), xs.filter pred ∈ sublistsLenLB (xs.filter pred).length xs
  | [] => by simp [sublistsLenLB]
  | x :: xs => by
    have ih := filter_mem_sublistsLenLB pred xs
    by_cases h : pred x
    · simp only [List.filter_cons, h, ↓reduceIte, List.length_cons, sublistsLenLB,
                 List.mem_append, List.mem_map]
      exact Or.inl ⟨xs.filter pred, ih, rfl⟩
    · simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte]
      cases hlen : (xs.filter pred).length with
      | zero =>
        rw [List.length_eq_zero_iff.mp hlen]
        simp [sublistsLenLB]
      | succ r =>
        rw [hlen] at ih
        simp only [sublistsLenLB, List.mem_append]
        exact Or.inr ih

private theorem pow_mono_base {a b : Nat} (hab : a ≤ b) :
    ∀ r : Nat, a ^ r ≤ b ^ r
  | 0 => Nat.le_refl 1
  | r + 1 => by
    simp only [Nat.pow_succ]
    exact Nat.mul_le_mul (pow_mono_base hab r) hab

private theorem pow_mono_exp {L : Nat} (hL : 1 ≤ L) {a b : Nat} (hab : a ≤ b) :
    L ^ a ≤ L ^ b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    rw [Nat.pow_succ]
    exact Nat.le_trans ih (Nat.le_mul_of_pos_right _ hL)

private theorem binomLB_le_pow :
    ∀ (L r : Nat), binomLB L r ≤ L ^ r
  | _, 0 => by simp [binomLB]
  | 0, r + 1 => by simp [binomLB]
  | L + 1, r + 1 => by
    simp only [binomLB]
    have ih1 := binomLB_le_pow L r
    have ih2 := binomLB_le_pow L (r + 1)
    have hmono : L ^ r ≤ (L + 1) ^ r := pow_mono_base (by omega) r
    have h1 : binomLB L r + binomLB L (r + 1) ≤ (L + 1) ^ r + L * (L + 1) ^ r := by
      have h2 : L ^ (r + 1) ≤ L * (L + 1) ^ r := by
        rw [Nat.pow_succ, Nat.mul_comm]
        exact Nat.mul_le_mul_left L hmono
      omega
    have hsplit : (L + 1) ^ (r + 1) = (L + 1) ^ r + L * (L + 1) ^ r := by
      rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.add_comm, Nat.mul_comm ((L + 1) ^ r) L]
    omega

private def allBitWords : Nat → List (List Bool)
  | 0 => [[]]
  | d + 1 => (allBitWords d).map (false :: ·) ++ (allBitWords d).map (true :: ·)

private theorem allBitWords_length :
    ∀ d : Nat, (allBitWords d).length = 2 ^ d
  | 0 => rfl
  | d + 1 => by
    simp only [allBitWords, List.length_append, List.length_map, allBitWords_length d,
               Nat.pow_succ]
    omega

private theorem mem_allBitWords :
    ∀ (bs : List Bool), bs ∈ allBitWords bs.length
  | [] => by simp [allBitWords]
  | false :: bs => by
    simp only [List.length_cons, allBitWords, List.mem_append, List.mem_map]
    exact Or.inl ⟨bs, mem_allBitWords bs, rfl⟩
  | true :: bs => by
    simp only [List.length_cons, allBitWords, List.mem_append, List.mem_map]
    exact Or.inr ⟨bs, mem_allBitWords bs, rfl⟩

private def allBitListsUpTo (b : Nat) : List (List Bool) :=
  (List.range (b + 1)).flatMap allBitWords

private theorem mem_allBitListsUpTo {b : Nat} {bs : List Bool} (hb : bs.length ≤ b) :
    bs ∈ allBitListsUpTo b := by
  unfold allBitListsUpTo
  rw [List.mem_flatMap]
  exact ⟨bs.length, List.mem_range.mpr (by omega), mem_allBitWords bs⟩

private theorem allBitListsUpTo_length_le :
    ∀ b : Nat, (allBitListsUpTo b).length ≤ 2 ^ (b + 1)
  | 0 => by decide
  | b + 1 => by
    unfold allBitListsUpTo
    rw [List.range_succ, List.flatMap_append, List.length_append]
    have ih := allBitListsUpTo_length_le b
    unfold allBitListsUpTo at ih
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, allBitWords_length,
               Nat.pow_succ]
    omega

private def allMsgReprs {n : Nat} (Yc : List (Fin n)) (k b : Nat) :
    List (List (Fin n) × List (Fin n) × List Bool) :=
  (List.range (k + 1)).flatMap fun rPos =>
    (List.range (k + 1 - rPos)).flatMap fun rNeg =>
      (sublistsLenLB rPos Yc).flatMap fun P =>
        (sublistsLenLB rNeg Yc).flatMap fun N =>
          (allBitListsUpTo b).map fun bits => (P, N, bits)

private theorem allMsgReprs_length_le {n : Nat} (Yc : List (Fin n)) (hL : 1 ≤ Yc.length)
    (k b : Nat) :
    (allMsgReprs Yc k b).length ≤ (k + 1) * (k + 1) * (Yc.length ^ k) * (2 ^ (b + 1)) := by
  let L := Yc.length
  unfold allMsgReprs
  have h_outer : (List.range (k + 1)).length = k + 1 := List.length_range
  have hrhs : (k + 1) * (k + 1) * (L ^ k) * (2 ^ (b + 1)) =
      (List.range (k + 1)).length * ((k + 1) * (L ^ k) * (2 ^ (b + 1))) := by
    rw [h_outer, ← Nat.mul_assoc, ← Nat.mul_assoc]
  change _ ≤ (k + 1) * (k + 1) * (L ^ k) * (2 ^ (b + 1))
  rw [hrhs]
  apply flatMap_length_le (List.range (k + 1)) _ ((k + 1) * (L ^ k) * (2 ^ (b + 1)))
  intro rPos hrPos
  have h_rneg : (List.range (k + 1 - rPos)).length ≤ k + 1 := by
    rw [List.length_range]; omega
  refine Nat.le_trans (flatMap_length_le (List.range (k + 1 - rPos)) _
    ((L ^ k) * (2 ^ (b + 1))) ?_) ?_
  · intro rNeg hrNeg
    have hsum_le : rPos + rNeg ≤ k := by have := List.mem_range.mp hrNeg; omega
    refine Nat.le_trans (flatMap_length_le (sublistsLenLB rPos Yc) _
      ((L ^ rNeg) * (2 ^ (b + 1))) ?_) ?_
    · intro P _
      refine Nat.le_trans (flatMap_length_le (sublistsLenLB rNeg Yc) _ (2 ^ (b + 1)) ?_) ?_
      · intro N _
        rw [List.length_map]
        exact allBitListsUpTo_length_le b
      · rw [sublistsLenLB_length]
        exact Nat.mul_le_mul_right _ (binomLB_le_pow L rNeg)
    · rw [sublistsLenLB_length, ← Nat.mul_assoc]
      apply Nat.mul_le_mul_right
      calc
        binomLB L rPos * (L ^ rNeg)
          ≤ (L ^ rPos) * (L ^ rNeg) := Nat.mul_le_mul_right _ (binomLB_le_pow L rPos)
        _ = L ^ (rPos + rNeg) := (Nat.pow_add L rPos rNeg).symm
        _ ≤ L ^ k := pow_mono_exp hL hsum_le
  · rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h_rneg)

private noncomputable def traceOn {n : Nat} (Y : List (Fin n)) (B : VertexSet n) : List Bool := by
  classical
  exact Y.map fun y => decide (B y)

private theorem traceOn_eq_imp_mem_iff {n : Nat} {Y : List (Fin n)} {B₁ B₂ : VertexSet n}
    (heq : traceOn Y B₁ = traceOn Y B₂) {y : Fin n} (hy : y ∈ Y) :
    B₁ y ↔ B₂ y := by
  classical
  induction Y with
  | nil => cases hy
  | cons a as ih =>
    dsimp [traceOn] at heq
    injection heq with ha has
    rcases List.mem_cons.mp hy with rfl | hrest
    · simpa [decide_eq_decide] using ha
    · exact ih has hrest

private def sampleOn {n : Nat} (Y : List (Fin n)) (B : VertexSet n) : Sample n where
  pos := fun v => v ∈ Y ∧ B v
  neg := fun v => v ∈ Y ∧ ¬ B v
  disjoint := fun _ ⟨hp, hn⟩ => hn.2 hp.2

/-- Master pigeonhole impossibility theorem: if `G` realizes a family `Bs` of balls with pairwise
    distinct traces on a nonempty target list `Y`, and `(k + 1)^2 * |Y|^k * 2^(b + 1) < |Bs|`,
    then `SampleCompression n G k b` has no inhabitants. -/
theorem no_sample_compression_of_traces {n k b : Nat} {G : Graph n}
    (Y : List (Fin n)) (Bs : List (VertexSet n))
    (hY_ne : ∃ y, y ∈ Y)
    (hBalls : ∀ B ∈ Bs, IsBall G B)
    (hTraces : (Bs.map (traceOn Y)).Nodup)
    (hCount : (k + 1) * (k + 1) * (Y.length ^ k) * (2 ^ (b + 1)) < Bs.length) :
    ¬ Nonempty (SampleCompression n G k b) := by
  classical
  rintro ⟨C⟩
  let Yc := elems (fun v => v ∈ Y)
  have hYc_pos : 1 ≤ Yc.length := by
    obtain ⟨y₀, hy₀⟩ := hY_ne
    have hmem : y₀ ∈ Yc := (mem_elems _ y₀).mpr hy₀
    cases h : Yc with
    | nil => rw [h] at hmem; cases hmem
    | cons _ _ => simp
  have hYc_le : Yc.length ≤ Y.length :=
    cover (nodup_elems _) (ys := Y) (fun v hv => (mem_elems _ v).mp hv)
  let repr (B : VertexSet n) : List (Fin n) × List (Fin n) × List Bool :=
    let z := C.compress (sampleOn Y B)
    (elems z.1.pos, elems z.1.neg, z.2)
  have hreal : ∀ B ∈ Bs, Realizable G (sampleOn Y B) := by
    intro B hB
    exact ⟨B, hBalls B hB, fun _ hp => hp.2, fun _ hn => hn.2⟩
  have hrec_trace : ∀ B ∈ Bs,
      traceOn Y (C.reconstruct (C.compress (sampleOn Y B))) = traceOn Y B := by
    intro B hB
    dsimp [traceOn]
    apply List.map_congr_left
    intro y hy
    have hcorr := C.correct (sampleOn Y B) (hreal B hB)
    by_cases hBy : B y
    · have hp : C.reconstruct (C.compress (sampleOn Y B)) y := hcorr.1 y ⟨hy, hBy⟩
      simp [hBy, hp]
    · have hn : ¬ C.reconstruct (C.compress (sampleOn Y B)) y := hcorr.2 y ⟨hy, hBy⟩
      simp [hBy, hn]
  have hrepr_nodup : (Bs.map repr).Nodup := by
    have aux : ∀ (xs : List (VertexSet n)),
        (∀ B ∈ xs, B ∈ Bs) → (xs.map (traceOn Y)).Nodup → (xs.map repr).Nodup := by
      intro xs hsub hnd
      induction xs with
      | nil => exact List.nodup_nil
      | cons B₁ rest ih =>
        rw [List.map_cons, List.nodup_cons] at hnd ⊢
        refine ⟨?_, ih (fun B hB => hsub B (List.mem_cons_of_mem B₁ hB)) hnd.2⟩
        intro hmem
        obtain ⟨B₂, hB₂_rest, heq_repr⟩ := List.mem_map.mp hmem
        have hB₁ : B₁ ∈ Bs := hsub B₁ List.mem_cons_self
        have hB₂ : B₂ ∈ Bs := hsub B₂ (List.mem_cons_of_mem B₁ hB₂_rest)
        obtain ⟨hP, hN_bits⟩ := Prod.mk.inj heq_repr
        obtain ⟨hN, hbits⟩ := Prod.mk.inj hN_bits
        let z₁ := C.compress (sampleOn Y B₁)
        let z₂ := C.compress (sampleOn Y B₂)
        change elems z₂.1.pos = elems z₁.1.pos at hP
        change elems z₂.1.neg = elems z₁.1.neg at hN
        change z₂.2 = z₁.2 at hbits
        have hP := hP.symm; have hN := hN.symm; have hbits := hbits.symm
        have hpos_eq : z₁.1.pos = z₂.1.pos := funext fun v => propext <| by
          rw [← mem_elems z₁.1.pos v, ← mem_elems z₂.1.pos v, hP]
        have hneg_eq : z₁.1.neg = z₂.1.neg := funext fun v => propext <| by
          rw [← mem_elems z₁.1.neg v, ← mem_elems z₂.1.neg v, hN]
        have hsample_ext : ∀ {s₁ s₂ : Sample n}, s₁.pos = s₂.pos → s₁.neg = s₂.neg → s₁ = s₂ := by
          intro ⟨p₁, n₁, _⟩ ⟨p₂, n₂, _⟩ hp hn
          dsimp at hp hn; subst hp; subst hn; rfl
        have hsample_eq : z₁.1 = z₂.1 := hsample_ext hpos_eq hneg_eq
        have hz_eq : z₁ = z₂ := Prod.ext hsample_eq hbits
        have htr_eq : traceOn Y B₁ = traceOn Y B₂ := by
          rw [← hrec_trace B₁ hB₁, ← hrec_trace B₂ hB₂]
          change traceOn Y (C.reconstruct z₁) = traceOn Y (C.reconstruct z₂)
          rw [hz_eq]
        exact hnd.1 (htr_eq ▸ List.mem_map_of_mem hB₂_rest)
    exact aux Bs (fun _ h => h) hTraces
  have hrepr_sub : Bs.map repr ⊆ allMsgReprs Yc k b := by
    intro item hitem
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hitem
    have hr := hreal B hB
    let z := C.compress (sampleOn Y B)
    have hret := C.retained (sampleOn Y B) hr
    have hpts := C.points_bound (sampleOn Y B) hr
    have hbts := C.bits_bound (sampleOn Y B) hr
    have hP_eq : elems z.1.pos = Yc.filter (fun v => decide (z.1.pos v)) := by
      dsimp [Yc, elems]
      rw [List.filter_filter]
      apply List.filter_congr
      intro v _
      by_cases hp : z.1.pos v
      · have hvY : v ∈ Y := (hret.1 v hp).1
        simp [hp, hvY]
      · simp [hp]
    have hN_eq : elems z.1.neg = Yc.filter (fun v => decide (z.1.neg v)) := by
      dsimp [Yc, elems]
      rw [List.filter_filter]
      apply List.filter_congr
      intro v _
      by_cases hn : z.1.neg v
      · have hvY : v ∈ Y := (hret.2 v hn).1
        simp [hn, hvY]
      · simp [hn]
    have hPN_nd : (elems z.1.pos ++ elems z.1.neg).Nodup :=
      nodup_append_disjoint (nodup_elems _) (nodup_elems _) fun v hp hn =>
        z.1.disjoint v ⟨(mem_elems _ v).mp hp, (mem_elems _ v).mp hn⟩
    have hPN_sub : elems z.1.pos ++ elems z.1.neg ⊆ elems (fun v => z.1.pos v ∨ z.1.neg v) := by
      intro v hv
      rcases List.mem_append.mp hv with hp | hn
      · exact (mem_elems _ v).mpr (Or.inl ((mem_elems _ v).mp hp))
      · exact (mem_elems _ v).mpr (Or.inr ((mem_elems _ v).mp hn))
    have hPN_len : (elems z.1.pos).length + (elems z.1.neg).length ≤ k := by
      have hcov := cover hPN_nd hPN_sub
      rw [List.length_append] at hcov
      change (elems (fun v => z.1.pos v ∨ z.1.neg v)).length ≤ k at hpts
      omega
    unfold allMsgReprs
    rw [List.mem_flatMap]
    refine ⟨(elems z.1.pos).length, List.mem_range.mpr (by omega), ?_⟩
    rw [List.mem_flatMap]
    refine ⟨(elems z.1.neg).length, List.mem_range.mpr (by omega), ?_⟩
    rw [List.mem_flatMap]
    refine ⟨elems z.1.pos, ?_, ?_⟩
    · rw [hP_eq]; exact filter_mem_sublistsLenLB _ Yc
    · rw [List.mem_flatMap]
      refine ⟨elems z.1.neg, ?_, ?_⟩
      · rw [hN_eq]; exact filter_mem_sublistsLenLB _ Yc
      · rw [List.mem_map]
        exact ⟨z.2, mem_allBitListsUpTo hbts, rfl⟩
  have hcov_msgs := cover hrepr_nodup hrepr_sub
  rw [List.length_map] at hcov_msgs
  have hcap := allMsgReprs_length_le Yc hYc_pos k b
  have hmono_k : Yc.length ^ k ≤ Y.length ^ k := pow_mono_base hYc_le k
  have hcap2 : (allMsgReprs Yc k b).length ≤
      (k + 1) * (k + 1) * (Y.length ^ k) * (2 ^ (b + 1)) := by
    refine Nat.le_trans hcap ?_
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmono_k)
  omega

end GeneralCompressionAndPigeonhole

section ZeroTreewidthLowerBound

def edgelessGraph (n : Nat) : Graph n where
  adj := fun _ _ => False
  symmetric := fun _ _ h => h
  loopless := fun _ h => h

theorem edgeless_treewidth_zero {n : Nat} (hn : 1 ≤ n) :
    TreewidthAtMost (edgelessGraph n) 0 := by
  refine ⟨n, ⟨{
    forest := {
      parent := fun i => if i.val = 0 then none else some ⟨0, hn⟩
      depth := fun i => if i.val = 0 then 0 else 1
      depth_lt := fun i => by
        split
        · omega
        · next hne =>
          have : 1 < n := by have := i.isLt; omega
          omega
      root_depth := fun i hi => by split at hi <;> simp_all
      parent_depth := fun u v huv => by
        split at huv
        · cases huv
        · next hne =>
          injection huv with hu
          subst hu
          simp [hne]
    }
    root := ⟨0, hn⟩
    root_unique := fun v => by
      constructor
      · intro hv; dsimp at hv; split at hv
        · next h0 => exact Fin.ext h0
        · cases hv
      · intro hv; subst hv; simp
    bags := fun i v => v = i
    vertex_covered := fun v => ⟨v, rfl⟩
    edge_covered := fun _ _ h => False.elim h
    width_bound := fun i => by
      have hc := card_cover (fun v : Fin n => v = i) [i] (by intro v hv; simp [hv])
      simpa using hc
    occurrences_connected := fun v => by
      intro i j hi hj
      subst hi; subst hj
      exact ⟨0, rfl⟩
  }⟩⟩

theorem lower_bound_tw_zero (b : Nat) :
    let n := 2 ^ (b + 1) + 1
    1 ≤ n ∧ TreewidthAtMost (edgelessGraph n) 0 ∧
      ¬ Nonempty (SampleCompression n (edgelessGraph n) 0 b) := by
  intro n
  have hn : 1 ≤ n := Nat.succ_pos _
  refine ⟨hn, edgeless_treewidth_zero hn, ?_⟩
  let G := edgelessGraph n
  let Y := List.finRange n
  let Bs : List (VertexSet n) := Y.map fun c => Ball G c 0
  apply no_sample_compression_of_traces Y Bs
  · exact ⟨⟨0, hn⟩, List.mem_finRange _⟩
  · intro B hB
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hB
    exact ⟨c, 0, fun _ => Iff.rfl⟩
  · have hball_iff : ∀ c v : Fin n, Ball G c 0 v ↔ v = c := by
      intro c v
      dsimp [Ball, Within]
      exact ⟨fun h => h.2.symm, fun h => ⟨by decide, h.symm⟩⟩
    rw [List.map_map]
    refine nodup_map_inj _ ?_ (finRange_nodup n)
    intro c₁ c₂ htr
    have hiff : Ball G c₁ 0 c₁ ↔ Ball G c₂ 0 c₁ :=
      traceOn_eq_imp_mem_iff htr (List.mem_finRange c₁)
    rw [hball_iff, hball_iff] at hiff
    exact hiff.mp rfl
  · dsimp [Y, Bs, n]
    simp only [List.length_map, List.length_finRange]
    omega

end ZeroTreewidthLowerBound

section PositiveTreewidthApexSpiderConstruction

private theorem within_symm {n : Nat} {G : Graph n} :
    ∀ {r : Nat} {u v : Fin n}, Within G r u v → Within G r v u
  | 0, _, _, rfl => rfl
  | r + 1, _, _, Or.inl h => Or.inl (within_symm h)
  | r + 1, u, _, Or.inr ⟨x, hux, hxv⟩ => by
    have h1 := within_symm hxv
    have h2 : Within G 1 x u := Or.inr ⟨u, G.symmetric u x hux, rfl⟩
    simpa [Nat.add_comm] using within_join h1 h2

/-- All length-`d` tuples over `Fin M`. -/
def tuples (d M : Nat) : List (List (Fin M)) :=
  choices (List.replicate d (List.finRange M))

theorem tuples_length (d M : Nat) : (tuples d M).length = M ^ d := by
  dsimp [tuples]
  rw [choices_length]
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [List.replicate_succ, List.map_cons, List.length_finRange, listProd, ih,
               Nat.pow_succ, Nat.mul_comm]

theorem mem_tuples_length {d M : Nat} :
    ∀ {xs : List (Fin M)}, xs ∈ tuples d M → xs.length = d := by
  unfold tuples
  induction d with
  | zero =>
    intro xs h
    simp [choices] at h
    subst h; rfl
  | succ d ih =>
    intro xs h
    simp only [List.replicate_succ, choices, List.mem_flatMap, List.mem_map] at h
    obtain ⟨a, _, tail, htail, rfl⟩ := h
    simp [ih htail]

theorem tuples_nodup (d M : Nat) : (tuples d M).Nodup := by
  unfold tuples
  induction d with
  | zero => simp [choices]
  | succ d ih =>
    simp only [List.replicate_succ, choices]
    apply nodup_flatMap_disj _ (finRange_nodup M)
    · intro x _
      exact nodup_map_inj (x :: ·) (fun _ _ e => (List.cons.inj e).2) ih
    · intro x _ y _ z hzx hzy
      obtain ⟨_, _, e1⟩ := List.mem_map.mp hzx
      obtain ⟨_, _, e2⟩ := List.mem_map.mp hzy
      subst e1
      exact (List.cons.inj e2).1.symm

abbrev spiderCount (m M : Nat) : Nat := (tuples (m + 2) M).length

def tupleAt {m M : Nat} (s : Fin (spiderCount m M)) : List (Fin M) :=
  (tuples (m + 2) M)[s.val]'s.isLt

theorem tupleAt_length {m M : Nat} (s : Fin (spiderCount m M)) :
    (tupleAt s).length = m + 2 :=
  mem_tuples_length (List.getElem_mem s.isLt)

def coordAt {m M : Nat} (hM : 1 ≤ M) (s : Fin (spiderCount m M)) (idx : Nat) : Nat :=
  ((tupleAt s).getD idx ⟨0, hM⟩).val + 1

theorem coordAt_bounds {m M : Nat} (hM : 1 ≤ M) (s : Fin (spiderCount m M)) (idx : Nat) :
    1 ≤ coordAt hM s idx ∧ coordAt hM s idx ≤ M := by
  dsimp [coordAt]
  have hlt := ((tupleAt s).getD idx ⟨0, hM⟩).isLt
  omega

def rLOf {m M : Nat} (hM : 1 ≤ M) (s : Fin (spiderCount m M)) : Nat := coordAt hM s 0
def rROf {m M : Nat} (hM : 1 ≤ M) (s : Fin (spiderCount m M)) : Nat := coordAt hM s 1
def rApexOf {m M : Nat} (hM : 1 ≤ M) (s : Fin (spiderCount m M)) (i : Fin m) : Nat :=
  coordAt hM s (i.val + 2)

def xOf {m M : Nat} (hM : 1 ≤ M) (s : Fin (spiderCount m M)) : Nat :=
  M + rROf hM s - rLOf hM s

def radOf {m M : Nat} (hM : 1 ≤ M) (s : Fin (spiderCount m M)) : Nat :=
  7 * M + rLOf hM s + rROf hM s

def legLenOf {m M : Nat} (hM : 1 ≤ M) (s : Fin (spiderCount m M)) (i : Fin m) : Nat :=
  radOf hM s - rApexOf hM s i

theorem xOf_bounds {m M : Nat} (hM : 1 ≤ M) (s : Fin (spiderCount m M)) :
    1 ≤ xOf hM s ∧ xOf hM s ≤ 2 * M - 1 := by
  have hL := coordAt_bounds hM s 0
  have hR := coordAt_bounds hM s 1
  dsimp [xOf, rLOf, rROf]; omega

theorem legLenOf_bounds {m M : Nat} (hM : 1 ≤ M) (s : Fin (spiderCount m M)) (i : Fin m) :
    6 * M + 2 ≤ legLenOf hM s i ∧ legLenOf hM s i ≤ 9 * M - 1 := by
  have hL := coordAt_bounds hM s 0
  have hR := coordAt_bounds hM s 1
  have hA := coordAt_bounds hM s (i.val + 2)
  dsimp [legLenOf, radOf, rLOf, rROf, rApexOf]; omega

/-- Non-apex vertices of `G_{m, M}` (inducing a forest in `G_{m, M} \ Apices`). -/
inductive TreeVert (m M : Nat) where
  | basePath (z : Fin (6 * M + 1))
  | spineLeg (s : Fin (spiderCount m M)) (k : Fin (6 * M - 1))
  | spiderCenter (s : Fin (spiderCount m M))
  | apexLeg (s : Fin (spiderCount m M)) (i : Fin m) (k : Fin (9 * M))
  | apexRay (i : Fin m) (j : Fin M)
  deriving DecidableEq

/-- Full vertex type of `G_{m, M}`: `m` apices (`.inl i`) plus `TreeVert m M` (`.inr tv`). -/
abbrev Vert (m M : Nat) := Sum (Fin m) (TreeVert m M)

/-- Parent pointer of the forest `G_{m, M} \ Apices`. -/
def gParent {m M : Nat} (hM : 1 ≤ M) : TreeVert m M → Option (TreeVert m M)
  | .basePath z =>
    if _ : z.val = 0 then none
    else some (.basePath ⟨z.val - 1, by omega⟩)
  | .spineLeg s k =>
    if _ : k.val = 0 then
      have hx := xOf_bounds hM s
      some (.basePath ⟨2 * M + xOf hM s, by omega⟩)
    else
      some (.spineLeg s ⟨k.val - 1, by omega⟩)
  | .spiderCenter s =>
    some (.spineLeg s ⟨6 * M - 2, by omega⟩)
  | .apexLeg s i k =>
    if _ : k.val < legLenOf hM s i - 1 then
      if _ : k.val = 0 then some (.spiderCenter s)
      else some (.apexLeg s i ⟨k.val - 1, by omega⟩)
    else
      none
  | .apexRay i j =>
    if _ : j.val = 0 then none
    else some (.apexRay i ⟨j.val - 1, by omega⟩)

/-- Direct attachments between apex `i` and `TreeVert m M`. -/
def apexTouch {m M : Nat} (hM : 1 ≤ M) (i : Fin m) (tv : TreeVert m M) : Prop :=
  tv = .apexRay i ⟨0, hM⟩ ∨
    ∃ s : Fin (spiderCount m M),
      have hleg := legLenOf_bounds hM s i
      tv = .apexLeg s i ⟨legLenOf hM s i - 2, by omega⟩

/-- Closed-form depth on the tree decomposition index tree (rooted at `basePath 0`). -/
def fDepth {m M : Nat} (hM : 1 ≤ M) : TreeVert m M → Nat
  | .basePath z => z.val
  | .spineLeg s k => (2 * M + xOf hM s) + 1 + k.val
  | .spiderCenter s => (2 * M + xOf hM s) + 6 * M
  | .apexLeg s i k =>
    if k.val < legLenOf hM s i - 1 then
      (2 * M + xOf hM s) + 6 * M + 1 + k.val
    else 1
  | .apexRay _ j => 1 + j.val

theorem fDepth_gParent {m M : Nat} (hM : 1 ≤ M) {tv p : TreeVert m M}
    (hp : gParent hM tv = some p) : fDepth hM tv = fDepth hM p + 1 := by
  cases tv with
  | basePath z =>
    dsimp [gParent] at hp
    split at hp
    · cases hp
    · injection hp with e; subst e; dsimp [fDepth]; omega
  | spineLeg s k =>
    dsimp [gParent] at hp
    split at hp
    · injection hp with e; subst e; dsimp [fDepth]; omega
    · injection hp with e; subst e; dsimp [fDepth]; omega
  | spiderCenter s =>
    dsimp [gParent] at hp
    injection hp with e; subst e; dsimp [fDepth]; omega
  | apexLeg s i k =>
    dsimp [gParent] at hp
    split at hp
    · next hact =>
      split at hp
      · next hk0 =>
        injection hp with e; subst e
        dsimp [fDepth]; rw [if_pos hact]; omega
      · next hkne =>
        injection hp with e; subst e
        have hprev : k.val - 1 < legLenOf hM s i - 1 := by omega
        dsimp [fDepth]; rw [if_pos hact, if_pos hprev]; omega
    · cases hp
  | apexRay i j =>
    dsimp [gParent] at hp
    split at hp
    · cases hp
    · injection hp with e; subst e; dsimp [fDepth]; omega

theorem fDepth_pos_of_ne_root {m M : Nat} (hM : 1 ≤ M) {tv : TreeVert m M}
    (hne : tv ≠ .basePath ⟨0, by omega⟩) (hnone : gParent hM tv = none) :
    fDepth hM tv = 1 := by
  cases tv with
  | basePath z =>
    dsimp [gParent] at hnone
    split at hnone
    · next hz0 =>
      exact False.elim (hne (congrArg TreeVert.basePath (Fin.ext hz0)))
    · cases hnone
  | spineLeg s k =>
    dsimp [gParent] at hnone
    split at hnone <;> cases hnone
  | spiderCenter s =>
    dsimp [gParent] at hnone; cases hnone
  | apexLeg s i k =>
    dsimp [gParent] at hnone
    split at hnone
    · split at hnone <;> cases hnone
    · next hnact => dsimp [fDepth]; rw [if_neg hnact]
  | apexRay i j =>
    dsimp [gParent] at hnone
    split at hnone
    · next hj0 => dsimp [fDepth]; omega
    · cases hnone

/-- Complete duplicate-free enumeration of `TreeVert m M`, starting with `basePath 0`. -/
def allTreeVerts (m M : Nat) : List (TreeVert m M) :=
  ((List.finRange (6 * M + 1)).map TreeVert.basePath) ++
  ((List.finRange (spiderCount m M)).flatMap fun s =>
    (List.finRange (6 * M - 1)).map (TreeVert.spineLeg s)) ++
  ((List.finRange (spiderCount m M)).map TreeVert.spiderCenter) ++
  ((List.finRange (spiderCount m M)).flatMap fun s =>
    (List.finRange m).flatMap fun i =>
      (List.finRange (9 * M)).map (TreeVert.apexLeg s i)) ++
  ((List.finRange m).flatMap fun i =>
    (List.finRange M).map (TreeVert.apexRay i))

theorem mem_allTreeVerts {m M : Nat} (tv : TreeVert m M) : tv ∈ allTreeVerts m M := by
  unfold allTreeVerts
  cases tv with
  | basePath z =>
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inl (Or.inl ⟨z, List.mem_finRange z, rfl⟩)))
  | spineLeg s k =>
    simp only [List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨s, List.mem_finRange s, k, List.mem_finRange k, rfl⟩)))
  | spiderCenter s =>
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inr ⟨s, List.mem_finRange s, rfl⟩))
  | apexLeg s i k =>
    simp only [List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inl (Or.inr ⟨s, List.mem_finRange s, i, List.mem_finRange i,
                          k, List.mem_finRange k, rfl⟩)
  | apexRay i j =>
    simp only [List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inr ⟨i, List.mem_finRange i, j, List.mem_finRange j, rfl⟩

theorem allTreeVerts_nodup (m M : Nat) : (allTreeVerts m M).Nodup := by
  unfold allTreeVerts
  have nd1 : ((List.finRange (6 * M + 1)).map (TreeVert.basePath (m := m))).Nodup :=
    nodup_map_inj _ (fun _ _ e => by injection e) (finRange_nodup _)
  have nd2 : ((List.finRange (spiderCount m M)).flatMap fun s =>
      (List.finRange (6 * M - 1)).map (TreeVert.spineLeg s)).Nodup := by
    apply nodup_flatMap_disj _ (finRange_nodup _)
    · intro s _
      exact nodup_map_inj _ (fun _ _ e => by injection e) (finRange_nodup _)
    · intro s₁ _ s₂ _ z h1 h2
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
      obtain ⟨_, _, e⟩ := List.mem_map.mp h2
      injection e with hs _; exact hs.symm
  have nd3 : ((List.finRange (spiderCount m M)).map (TreeVert.spiderCenter (M := M))).Nodup :=
    nodup_map_inj _ (fun _ _ e => by injection e) (finRange_nodup _)
  have nd4 : ((List.finRange (spiderCount m M)).flatMap fun s =>
      (List.finRange m).flatMap fun i =>
        (List.finRange (9 * M)).map (TreeVert.apexLeg s i)).Nodup := by
    apply nodup_flatMap_disj _ (finRange_nodup _)
    · intro s _
      apply nodup_flatMap_disj _ (finRange_nodup _)
      · intro i _
        exact nodup_map_inj _ (fun _ _ e => by injection e) (finRange_nodup _)
      · intro i₁ _ i₂ _ z h1 h2
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
        obtain ⟨_, _, e⟩ := List.mem_map.mp h2
        injection e with _ hi _; exact hi.symm
    · intro s₁ _ s₂ _ z h1 h2
      obtain ⟨_, _, hm1⟩ := List.mem_flatMap.mp h1
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm1
      obtain ⟨_, _, hm2⟩ := List.mem_flatMap.mp h2
      obtain ⟨_, _, e⟩ := List.mem_map.mp hm2
      injection e with hs _ _; exact hs.symm
  have nd5 : ((List.finRange m).flatMap fun i =>
      (List.finRange M).map (TreeVert.apexRay (M := M) i)).Nodup := by
    apply nodup_flatMap_disj _ (finRange_nodup _)
    · intro i _
      exact nodup_map_inj _ (fun _ _ e => by injection e) (finRange_nodup _)
    · intro i₁ _ i₂ _ z h1 h2
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
      obtain ⟨_, _, e⟩ := List.mem_map.mp h2
      injection e with hi _; exact hi.symm
  refine nodup_append_disjoint (nodup_append_disjoint (nodup_append_disjoint
    (nodup_append_disjoint nd1 nd2 ?_) nd3 ?_) nd4 ?_) nd5 ?_
  · intro z h1 h2
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
    obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp h2
    obtain ⟨_, _, e⟩ := List.mem_map.mp hm; cases e
  · intro z h12 h3
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h3
    rcases List.mem_append.mp h12 with h1 | h2
    · obtain ⟨_, _, e⟩ := List.mem_map.mp h1; cases e
    · obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp h2
      obtain ⟨_, _, e⟩ := List.mem_map.mp hm; cases e
  · intro z h123 h4
    obtain ⟨_, _, hm4⟩ := List.mem_flatMap.mp h4
    obtain ⟨_, _, hm4'⟩ := List.mem_flatMap.mp hm4
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm4'
    rcases List.mem_append.mp h123 with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · obtain ⟨_, _, e⟩ := List.mem_map.mp h1; cases e
      · obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp h2
        obtain ⟨_, _, e⟩ := List.mem_map.mp hm; cases e
    · obtain ⟨_, _, e⟩ := List.mem_map.mp h3; cases e
  · intro z h1234 h5
    obtain ⟨_, _, hm5⟩ := List.mem_flatMap.mp h5
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm5
    rcases List.mem_append.mp h1234 with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · obtain ⟨_, _, e⟩ := List.mem_map.mp h1; cases e
        · obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp h2
          obtain ⟨_, _, e⟩ := List.mem_map.mp hm; cases e
      · obtain ⟨_, _, e⟩ := List.mem_map.mp h3; cases e
    · obtain ⟨_, _, hm4⟩ := List.mem_flatMap.mp h4
      obtain ⟨_, _, hm4'⟩ := List.mem_flatMap.mp hm4
      obtain ⟨_, _, e⟩ := List.mem_map.mp hm4'; cases e

def allVerts (m M : Nat) : List (Vert m M) :=
  ((List.finRange m).map Sum.inl) ++ ((allTreeVerts m M).map Sum.inr)

theorem mem_allVerts {m M : Nat} (v : Vert m M) : v ∈ allVerts m M := by
  unfold allVerts
  cases v with
  | inl i => exact List.mem_append.mpr (Or.inl (List.mem_map_of_mem (List.mem_finRange i)))
  | inr tv => exact List.mem_append.mpr (Or.inr (List.mem_map_of_mem (mem_allTreeVerts tv)))

theorem allVerts_nodup (m M : Nat) : (allVerts m M).Nodup := by
  unfold allVerts
  refine nodup_append_disjoint
    (nodup_map_inj _ (fun _ _ e => by injection e) (finRange_nodup m))
    (nodup_map_inj _ (fun _ _ e => by injection e) (allTreeVerts_nodup m M)) ?_
  intro z h1 h2
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
  obtain ⟨_, _, e⟩ := List.mem_map.mp h2
  cases e

abbrev bagCount (m M : Nat) : Nat := (allTreeVerts m M).length
abbrev vertCount (m M : Nat) : Nat := (allVerts m M).length

def toTreeVert {m M : Nat} (u : Fin (bagCount m M)) : TreeVert m M :=
  (allTreeVerts m M)[u.val]'u.isLt

def ofTreeVert {m M : Nat} (tv : TreeVert m M) : Fin (bagCount m M) :=
  ⟨findIdxOf (allTreeVerts m M) tv, findIdxOf_lt (mem_allTreeVerts tv)⟩

@[simp] theorem toTreeVert_ofTreeVert {m M : Nat} (tv : TreeVert m M) :
    toTreeVert (ofTreeVert tv) = tv :=
  getElem_findIdxOf (mem_allTreeVerts tv)

@[simp] theorem ofTreeVert_toTreeVert {m M : Nat} (u : Fin (bagCount m M)) :
    ofTreeVert (toTreeVert u) = u :=
  Fin.ext (findIdxOf_getElem (allTreeVerts m M) (allTreeVerts_nodup m M) u.val u.isLt)

def toVert {m M : Nat} (u : Fin (vertCount m M)) : Vert m M :=
  (allVerts m M)[u.val]'u.isLt

def ofVert {m M : Nat} (v : Vert m M) : Fin (vertCount m M) :=
  ⟨findIdxOf (allVerts m M) v, findIdxOf_lt (mem_allVerts v)⟩

@[simp] theorem toVert_ofVert {m M : Nat} (v : Vert m M) :
    toVert (ofVert v) = v :=
  getElem_findIdxOf (mem_allVerts v)

@[simp] theorem ofVert_toVert {m M : Nat} (u : Fin (vertCount m M)) :
    ofVert (toVert u) = u :=
  Fin.ext (findIdxOf_getElem (allVerts m M) (allVerts_nodup m M) u.val u.isLt)

theorem fDepth_lt_bagCount {m M : Nat} (hM : 1 ≤ M) (tv : TreeVert m M) :
    fDepth hM tv < bagCount m M := by
  have hS_pos : 1 ≤ spiderCount m M := by
    rw [spiderCount, tuples_length]
    exact Nat.le_trans (by simp) (pow_mono_base hM (m + 2))
  have hlen_base :
      6 * M + 1 + spiderCount m M * (6 * M - 1) + spiderCount m M +
        spiderCount m M * (m * (9 * M)) ≤ bagCount m M := by
    unfold bagCount allTreeVerts
    simp only [List.length_append, List.length_map, List.length_finRange]
    have hfl1 : ((List.finRange (spiderCount m M)).flatMap fun s =>
        (List.finRange (6 * M - 1)).map (TreeVert.spineLeg s)).length =
        spiderCount m M * (6 * M - 1) := by
      rw [flatMap_length_eq_sum,
          sum_map_const _ _ (6 * M - 1) (fun _ _ => by simp),
          List.length_finRange]
    have hfl2 : ((List.finRange (spiderCount m M)).flatMap fun s =>
        (List.finRange m).flatMap fun i =>
          (List.finRange (9 * M)).map (TreeVert.apexLeg s i)).length =
        spiderCount m M * (m * (9 * M)) := by
      rw [flatMap_length_eq_sum]
      refine Eq.trans (sum_map_const _ _ (m * (9 * M)) ?_) (by simp)
      intro s _
      rw [flatMap_length_eq_sum,
          sum_map_const _ _ (9 * M) (fun _ _ => by simp),
          List.length_finRange]
    rw [hfl1, hfl2]
    omega
  have h12M : 12 * M + 1 ≤ bagCount m M := by
    have : 1 * (6 * M - 1) ≤ spiderCount m M * (6 * M - 1) :=
      Nat.mul_le_mul_right _ hS_pos
    omega
  cases tv with
  | basePath z =>
    dsimp [fDepth]; have := z.isLt; omega
  | spineLeg s k =>
    dsimp [fDepth]; have hx := xOf_bounds hM s; have hk := k.isLt; omega
  | spiderCenter s =>
    dsimp [fDepth]; have hx := xOf_bounds hM s; omega
  | apexLeg s i k =>
    have hm_pos : 1 ≤ m := by have := i.isLt; omega
    have h21M : 21 * M + 1 ≤ bagCount m M := by
      have h1 : 1 * (1 * (9 * M)) ≤ spiderCount m M * (m * (9 * M)) :=
        Nat.mul_le_mul hS_pos (Nat.mul_le_mul_right _ hm_pos)
      have h2 : 1 * (6 * M - 1) ≤ spiderCount m M * (6 * M - 1) :=
        Nat.mul_le_mul_right _ hS_pos
      omega
    dsimp [fDepth]
    have hx := xOf_bounds hM s
    have hk := k.isLt
    split <;> omega
  | apexRay _ j =>
    dsimp [fDepth]; have hj := j.isLt; omega

/-- Adjacency on `Vert m M`. -/
def vertAdj {m M : Nat} (hM : 1 ≤ M) : Vert m M → Vert m M → Prop
  | .inr tv₁, .inr tv₂ => gParent hM tv₁ = some tv₂ ∨ gParent hM tv₂ = some tv₁
  | .inl i, .inr tv => apexTouch hM i tv
  | .inr tv, .inl i => apexTouch hM i tv
  | .inl _, .inl _ => False

def lowerBoundGraph (m M : Nat) (hM : 1 ≤ M) : Graph (vertCount m M) where
  adj := fun u v => vertAdj hM (toVert u) (toVert v)
  symmetric := by
    intro u v h
    cases hu : toVert u <;> cases hv : toVert v <;> simp only [hu, hv, vertAdj] at h ⊢
    · exact h
    · exact h
    · exact h.symm
  loopless := by
    intro u h
    cases hu : toVert u with
    | inl _ => simp [hu, vertAdj] at h
    | inr tv =>
      simp only [hu, vertAdj] at h
      rcases h with hp | hp <;>
        (have hd := fDepth_gParent hM hp; omega)

theorem vertCount_pos (m M : Nat) (hM : 1 ≤ M) : 1 ≤ vertCount m M := by
  have hmem := mem_allVerts (m := m) (M := M) (.inr (.basePath ⟨0, by omega⟩))
  cases h : allVerts m M with
  | nil => rw [h] at hmem; cases hmem
  | cons _ _ => unfold vertCount; rw [h]; simp

/-- `lowerBoundGraph m M hM` has treewidth at most `m + 1`. -/
theorem lowerBoundGraph_treewidth (m M : Nat) (hM : 1 ≤ M) :
    TreewidthAtMost (lowerBoundGraph m M hM) (m + 1) := by
  let a := bagCount m M
  let rootTV : TreeVert m M := .basePath ⟨0, by omega⟩
  let rootIdx : Fin a := ofTreeVert rootTV
  have hroot_depth : fDepth hM rootTV = 0 := rfl
  let parentFn (i : Fin a) : Option (Fin a) :=
    let tv := toTreeVert i
    if tv = rootTV then none
    else match gParent hM tv with
      | some p => some (ofTreeVert p)
      | none => some rootIdx
  let F : ForestWitness a a := {
    parent := parentFn
    depth := fun i => fDepth hM (toTreeVert i)
    depth_lt := fun i => fDepth_lt_bagCount hM (toTreeVert i)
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
          injection huv with hu
          subst hu
          rw [toTreeVert_ofTreeVert]
          exact fDepth_gParent hM hp
        · next hnone =>
          injection huv with hu
          subst hu
          rw [toTreeVert_ofTreeVert, hroot_depth]
          exact fDepth_pos_of_ne_root hM hne hnone
  }
  let bagFn (i : Fin a) (v : Fin (vertCount m M)) : Prop :=
    match toVert v with
    | .inl _ => True
    | .inr tv => tv = toTreeVert i ∨ gParent hM (toTreeVert i) = some tv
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
        have hi_eq : i = rootIdx := by rw [← ofTreeVert_toTreeVert i, heq]
        subst hi_eq; exact ⟨0, rfl⟩
      · split at hnone <;> cases hnone
    | succ d ih =>
      intro i hd
      cases hp : F.parent i with
      | none =>
        dsimp [F, parentFn] at hp
        split at hp
        · next heq =>
          have hi_eq : i = rootIdx := by rw [← ofTreeVert_toTreeVert i, heq]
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
        · next heq => rw [← ofTreeVert_toTreeVert i, heq]
        · split at hi <;> cases hi
      · intro hi
        subst hi
        rw [toTreeVert_ofTreeVert, if_pos rfl]
    bags := bagFn
    vertex_covered := by
      intro v
      cases hv : toVert v with
      | inl _ => exact ⟨rootIdx, by simp [bagFn, hv]⟩
      | inr tv => exact ⟨ofTreeVert tv, by simp [bagFn, hv]⟩
    edge_covered := by
      intro u v hadj
      dsimp [lowerBoundGraph] at hadj
      cases hu : toVert u with
      | inl _ =>
        cases hv : toVert v with
        | inl _ => rw [hu, hv] at hadj; cases hadj
        | inr tv =>
          exact ⟨ofTreeVert tv, by simp [bagFn, hu], by simp [bagFn, hv]⟩
      | inr tv₁ =>
        cases hv : toVert v with
        | inl _ =>
          exact ⟨ofTreeVert tv₁, by simp [bagFn, hu], by simp [bagFn, hv]⟩
        | inr tv₂ =>
          rw [hu, hv] at hadj
          rcases hadj with hp12 | hp21
          · exact ⟨ofTreeVert tv₁, by simp [bagFn, hu],
                   by simp [bagFn, hv, hp12]⟩
          · exact ⟨ofTreeVert tv₂, by simp [bagFn, hu, hp21],
                   by simp [bagFn, hv]⟩
    width_bound := by
      intro i
      let apList : List (Fin (vertCount m M)) :=
        (List.finRange m).map fun idx => ofVert (M := M) (.inl idx)
      let selfList : List (Fin (vertCount m M)) := [ofVert (.inr (toTreeVert i))]
      let parList : List (Fin (vertCount m M)) := match gParent hM (toTreeVert i) with
        | none => []
        | some p => [ofVert (.inr p)]
      have hc := card_cover (bagFn i) (apList ++ selfList ++ parList) ?_
      · have hpar_len : parList.length ≤ 1 := by
          dsimp [parList]; split <;> simp
        simp only [List.length_append, apList, selfList, List.length_map,
                   List.length_finRange, List.length_cons, List.length_nil] at hc
        omega
      · intro v hv
        dsimp [bagFn] at hv
        cases htv : toVert v with
        | inl idx =>
          have hv_eq : v = ofVert (M := M) (.inl idx) := by rw [← ofVert_toVert v, htv]
          rw [hv_eq]
          simp [apList]
        | inr tv =>
          rw [htv] at hv
          have hv_eq : v = ofVert (.inr tv) := by rw [← ofVert_toVert v, htv]
          rw [hv_eq]
          rcases hv with rfl | hp
          · simp [selfList]
          · simp [parList, hp]
    occurrences_connected := by
      intro v i₁ i₂ h₁ h₂
      cases htv : toVert v with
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
        exact ⟨r₁ + r₂, within_join (lift_walk hr₁) (within_symm (lift_walk hr₂))⟩
      | inr tv =>
        have hc₁ : tv = toTreeVert i₁ ∨ gParent hM (toTreeVert i₁) = some tv := by
          simpa [bagFn, htv] using h₁
        have hc₂ : tv = toTreeVert i₂ ∨ gParent hM (toTreeVert i₂) = some tv := by
          simpa [bagFn, htv] using h₂
        let j := ofTreeVert tv
        have hj_in : bagFn j v := by simp [bagFn, htv, j]
        let subG := Graph.mk (fun x y => idxTree.adj x y ∧ bagFn x v ∧ bagFn y v)
          (fun x y h => ⟨idxTree.symmetric x y h.1, h.2.2, h.2.1⟩)
          (fun x h => idxTree.loopless x h.1)
        have step_to_j : ∀ i, bagFn i v →
            (tv = toTreeVert i ∨ gParent hM (toTreeVert i) = some tv) →
            ∃ r, Within subG r i j := by
          intro i hi_in hcase
          rcases hcase with heq | hgp
          · have hi_eq : i = j := by rw [← ofTreeVert_toTreeVert i, ← heq]
            subst hi_eq; exact ⟨0, rfl⟩
          · have hne_root : toTreeVert i ≠ rootTV := by
              intro e; rw [e] at hgp; simp [rootTV, gParent] at hgp
            have hpar : F.parent i = some j := by
              dsimp [F, parentFn]
              rw [if_neg hne_root, hgp]
            exact ⟨1, Or.inr ⟨j, ⟨Or.inr hpar, hi_in, hj_in⟩, rfl⟩⟩
        obtain ⟨r₁, hr₁⟩ := step_to_j i₁ h₁ hc₁
        obtain ⟨r₂, hr₂⟩ := step_to_j i₂ h₂ hc₂
        exact ⟨r₁ + r₂, within_join hr₁ (within_symm hr₂)⟩
  }⟩⟩

/-! ### Exact Ball Realization on the `(m + 2)M` Target Vertices via 1-Lipschitz Potential -/

def absDiff (a b : Nat) : Nat := if a ≤ b then b - a else a - b
def capMin (a b : Nat) : Nat := if a ≤ b then a else b

def phi {m M : Nat} (hM : 1 ≤ M) (s₀ : Fin (spiderCount m M)) : Vert m M → Nat
  | .inl i => legLenOf hM s₀ i
  | .inr (.basePath z) => 6 * M + absDiff z.val (2 * M + xOf hM s₀)
  | .inr (.apexRay i j) => legLenOf hM s₀ i + (j.val + 1)
  | .inr (.spiderCenter s) => if s = s₀ then 0 else 12 * M
  | .inr (.spineLeg s k) =>
    if s = s₀ then 6 * M - 1 - k.val
    else capMin (12 * M) ((6 * M + absDiff (xOf hM s) (xOf hM s₀)) + (k.val + 1))
  | .inr (.apexLeg s i k) =>
    if k.val < legLenOf hM s i - 1 then
      if s = s₀ then k.val + 1
      else capMin (12 * M) (legLenOf hM s₀ i + (legLenOf hM s i - 1 - k.val))
    else 0

private theorem phi_gParent_lip {m M : Nat} (hM : 1 ≤ M) (s₀ : Fin (spiderCount m M))
    {tv p : TreeVert m M} (hp : gParent hM tv = some p) :
    phi hM s₀ (.inr tv) ≤ phi hM s₀ (.inr p) + 1 ∧
      phi hM s₀ (.inr p) ≤ phi hM s₀ (.inr tv) + 1 := by
  have hx₀ := xOf_bounds hM s₀
  cases tv with
  | basePath z =>
    dsimp [gParent] at hp
    split at hp
    · cases hp
    · injection hp with e; subst e
      dsimp [phi, absDiff]; split <;> split <;> omega
  | spineLeg s k =>
    have hxs := xOf_bounds hM s
    have hk := k.isLt
    dsimp [gParent] at hp
    split at hp
    · next hk0 =>
      injection hp with e; subst e
      dsimp [phi]
      by_cases hs : s = s₀
      · subst hs; simp [absDiff, hk0]; omega
      · simp only [hs, ↓reduceIte, hk0]
        dsimp [absDiff, capMin]
        split <;> split <;> split <;> omega
    · next hkne =>
      injection hp with e; subst e
      dsimp [phi]
      by_cases hs : s = s₀
      · simp [hs]; omega
      · simp only [hs, ↓reduceIte]
        dsimp [absDiff, capMin]
        split <;> split <;> split <;> omega
  | spiderCenter s =>
    have hxs := xOf_bounds hM s
    dsimp [gParent] at hp
    injection hp with e; subst e
    dsimp [phi]
    by_cases hs : s = s₀
    · simp [hs]; omega
    · simp only [hs, ↓reduceIte]
      dsimp [absDiff, capMin]
      split <;> split <;> omega
  | apexLeg s i k =>
    have hl₀ := legLenOf_bounds hM s₀ i
    have hls := legLenOf_bounds hM s i
    dsimp [gParent] at hp
    split at hp
    · next hact =>
      split at hp
      · next hk0 =>
        injection hp with e; subst e
        dsimp [phi]
        rw [if_pos hact]
        by_cases hs : s = s₀
        · simp [hs, hk0]
        · simp only [hs, ↓reduceIte, hk0]
          dsimp [capMin]; split <;> omega
      · next hkne =>
        injection hp with e; subst e
        have hprev : k.val - 1 < legLenOf hM s i - 1 := by omega
        dsimp [phi]
        rw [if_pos hact, if_pos hprev]
        by_cases hs : s = s₀
        · simp [hs]; omega
        · simp only [hs, ↓reduceIte]
          dsimp [capMin]; split <;> split <;> omega
    · cases hp
  | apexRay i j =>
    dsimp [gParent] at hp
    split at hp
    · cases hp
    · injection hp with e; subst e; dsimp [phi]; omega

private theorem phi_apexTouch_lip {m M : Nat} (hM : 1 ≤ M) (s₀ : Fin (spiderCount m M))
    {i : Fin m} {tv : TreeVert m M} (ht : apexTouch hM i tv) :
    phi hM s₀ (.inl i) ≤ phi hM s₀ (.inr tv) + 1 ∧
      phi hM s₀ (.inr tv) ≤ phi hM s₀ (.inl i) + 1 := by
  have hl₀ := legLenOf_bounds hM s₀ i
  rcases ht with rfl | ⟨s, rfl⟩
  · dsimp [phi]; omega
  · have hls := legLenOf_bounds hM s i
    have hact : legLenOf hM s i - 2 < legLenOf hM s i - 1 := by omega
    dsimp [phi]
    rw [if_pos hact]
    by_cases hs : s = s₀
    · subst hs; simp; omega
    · simp only [hs, ↓reduceIte]
      dsimp [capMin]; split <;> omega

private theorem phi_lip {m M : Nat} (hM : 1 ≤ M) (s₀ : Fin (spiderCount m M)) :
    ∀ u v : Fin (vertCount m M), (lowerBoundGraph m M hM).adj u v →
      phi hM s₀ (toVert v) ≤ phi hM s₀ (toVert u) + 1 := by
  intro u v hadj
  dsimp [lowerBoundGraph] at hadj
  cases hu : toVert u with
  | inl i =>
    cases hv : toVert v with
    | inl _ => rw [hu, hv] at hadj; cases hadj
    | inr tv =>
      rw [hu, hv] at hadj
      exact (phi_apexTouch_lip hM s₀ hadj).2
  | inr tv₁ =>
    cases hv : toVert v with
    | inl i =>
      rw [hu, hv] at hadj
      exact (phi_apexTouch_lip hM s₀ hadj).1
    | inr tv₂ =>
      rw [hu, hv] at hadj
      rcases hadj with hp | hp
      · exact (phi_gParent_lip hM s₀ hp).2
      · exact (phi_gParent_lip hM s₀ hp).1

private theorem phi_le_within {n : Nat} {G : Graph n} (f : Fin n → Nat)
    (hlip : ∀ u v, G.adj u v → f v ≤ f u + 1) :
    ∀ (d : Nat) (u v : Fin n), Within G d u v → f v ≤ f u + d
  | 0, _, _, rfl => by omega
  | d + 1, u, v, Or.inl h => by
    have := phi_le_within f hlip d u v h; omega
  | d + 1, u, v, Or.inr ⟨x, hux, hxv⟩ => by
    have h1 := hlip u x hux
    have h2 := phi_le_within f hlip d x v hxv
    omega

/-! ### Explicit Walks Witnessing Positive Reachability -/

private theorem adj_of_gParent {m M : Nat} (hM : 1 ≤ M) {tv p : TreeVert m M}
    (hp : gParent hM tv = some p) :
    (lowerBoundGraph m M hM).adj (ofVert (.inr tv)) (ofVert (.inr p)) := by
  dsimp [lowerBoundGraph]
  rw [toVert_ofVert, toVert_ofVert]
  exact Or.inl hp

private theorem adj_of_apexTouch {m M : Nat} (hM : 1 ≤ M) {i : Fin m} {tv : TreeVert m M}
    (ht : apexTouch hM i tv) :
    (lowerBoundGraph m M hM).adj (ofVert (.inl i)) (ofVert (.inr tv)) := by
  dsimp [lowerBoundGraph]
  rw [toVert_ofVert, toVert_ofVert]
  exact ht

private theorem within_step_edge {n : Nat} {G : Graph n} {u v : Fin n} (h : G.adj u v) :
    Within G 1 u v :=
  Or.inr ⟨v, h, rfl⟩

private theorem within_basePath_up (m : Nat) {M : Nat} (hM : 1 ≤ M) :
    ∀ (steps a : Nat) (hab : a + steps < 6 * M + 1),
      Within (lowerBoundGraph m M hM) steps
        (ofVert (m := m) (.inr (.basePath ⟨a, by omega⟩)))
        (ofVert (m := m) (.inr (.basePath ⟨a + steps, hab⟩)))
  | 0, _, _ => rfl
  | d + 1, a, hab => by
    have prev := within_basePath_up m hM d a (by omega)
    have hgp : gParent (m := m) hM (.basePath ⟨a + d + 1, hab⟩) =
        some (.basePath ⟨a + d, by omega⟩) := rfl
    have hadj := (lowerBoundGraph m M hM).symmetric _ _ (adj_of_gParent hM hgp)
    have hfin := within_join prev (within_step_edge hadj)
    simpa [Nat.add_assoc] using hfin

private theorem within_basePath {m M : Nat} (hM : 1 ≤ M) (a b : Fin (6 * M + 1)) :
    Within (lowerBoundGraph m M hM) (absDiff a.val b.val)
      (ofVert (.inr (.basePath a))) (ofVert (.inr (.basePath b))) := by
  dsimp [absDiff]
  by_cases hab : a.val ≤ b.val
  · rw [if_pos hab]
    have heq : a.val + (b.val - a.val) = b.val := by omega
    have hw := within_basePath_up m hM (b.val - a.val) a.val (by omega)
    have hfb : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (6 * M + 1)) = b := Fin.ext heq
    rw [hfb] at hw
    exact hw
  · rw [if_neg hab]
    have heq : b.val + (a.val - b.val) = a.val := by omega
    have hw := within_basePath_up m hM (a.val - b.val) b.val (by omega)
    have hfa : (⟨b.val + (a.val - b.val), by omega⟩ : Fin (6 * M + 1)) = a := Fin.ext heq
    rw [hfa] at hw
    exact within_symm hw

private theorem within_spider_to_spineAttach {m M : Nat} (hM : 1 ≤ M)
    (s : Fin (spiderCount m M)) :
    have hx := xOf_bounds hM s
    Within (lowerBoundGraph m M hM) (6 * M)
      (ofVert (.inr (.spiderCenter s)))
      (ofVert (.inr (.basePath ⟨2 * M + xOf hM s, by omega⟩))) := by
  have hx := xOf_bounds hM s
  have walk_leg : ∀ (d : Nat) (hd : d < 6 * M - 1),
      Within (lowerBoundGraph m M hM) d
        (ofVert (.inr (.spineLeg s ⟨d, hd⟩)))
        (ofVert (.inr (.spineLeg s ⟨0, by omega⟩))) := by
    intro d
    induction d with
    | zero => intro _; exact rfl
    | succ d ih =>
      intro hd
      have hgp : gParent hM (.spineLeg s ⟨d + 1, hd⟩) = some (.spineLeg s ⟨d, by omega⟩) := rfl
      have h1 := within_step_edge (adj_of_gParent hM hgp)
      have h2 := ih (by omega)
      simpa [Nat.add_comm 1 d] using within_join h1 h2
  have h_center : Within (lowerBoundGraph m M hM) 1
      (ofVert (.inr (.spiderCenter s)))
      (ofVert (.inr (.spineLeg s ⟨6 * M - 2, by omega⟩))) :=
    within_step_edge (adj_of_gParent hM rfl)
  have h_mid := walk_leg (6 * M - 2) (by omega)
  have hgp0 : gParent hM (.spineLeg s ⟨0, by omega⟩) =
      some (.basePath ⟨2 * M + xOf hM s, by omega⟩) := rfl
  have h_end := within_step_edge (adj_of_gParent hM hgp0)
  have h_tot := within_join (within_join h_center h_mid) h_end
  have hlen : 1 + (6 * M - 2) + 1 = 6 * M := by omega
  rw [hlen] at h_tot
  exact h_tot

private theorem within_spider_to_apexRay {m M : Nat} (hM : 1 ≤ M)
    (s : Fin (spiderCount m M)) (i : Fin m) (j : Fin M) :
    Within (lowerBoundGraph m M hM) (legLenOf hM s i + (j.val + 1))
      (ofVert (.inr (.spiderCenter s)))
      (ofVert (.inr (.apexRay i j))) := by
  have hleg := legLenOf_bounds hM s i
  let G := lowerBoundGraph m M hM
  have walk_aleg : ∀ (d : Nat) (hd : d < legLenOf hM s i - 1),
      Within G d
        (ofVert (.inr (.apexLeg s i ⟨0, by omega⟩)))
        (ofVert (.inr (.apexLeg s i ⟨d, by omega⟩))) := by
    intro d
    induction d with
    | zero => intro _; exact rfl
    | succ d ih =>
      intro hd
      have prev := ih (by omega)
      have hgp : gParent hM (.apexLeg s i ⟨d + 1, by omega⟩) =
          some (.apexLeg s i ⟨d, by omega⟩) := by
        dsimp [gParent]
        rw [if_pos hd]
      exact within_join prev (within_step_edge (G.symmetric _ _ (adj_of_gParent hM hgp)))
  have hgp0 : gParent hM (.apexLeg s i ⟨0, by omega⟩) = some (.spiderCenter s) := by
    dsimp [gParent]
    have h0 : 0 < legLenOf hM s i - 1 := by omega
    rw [if_pos h0]
  have h_start : Within G 1 (ofVert (.inr (.spiderCenter s)))
      (ofVert (.inr (.apexLeg s i ⟨0, by omega⟩))) :=
    within_step_edge (G.symmetric _ _ (adj_of_gParent hM hgp0))
  have h_mid := walk_aleg (legLenOf hM s i - 2) (by omega)
  have h_touch : Within G 1
      (ofVert (.inr (.apexLeg s i ⟨legLenOf hM s i - 2, by omega⟩)))
      (ofVert (.inl i)) :=
    within_step_edge (G.symmetric _ _ (adj_of_apexTouch hM (Or.inr ⟨s, rfl⟩)))
  have h_to_apex := within_join (within_join h_start h_mid) h_touch
  have hlen1 : 1 + (legLenOf hM s i - 2) + 1 = legLenOf hM s i := by omega
  rw [hlen1] at h_to_apex
  have h_ray0 : Within G 1 (ofVert (.inl i)) (ofVert (.inr (.apexRay i ⟨0, hM⟩))) :=
    within_step_edge (adj_of_apexTouch hM (Or.inl rfl))
  have walk_ray : ∀ (d : Nat) (hd : d < M),
      Within G d
        (ofVert (.inr (.apexRay i ⟨0, hM⟩)))
        (ofVert (.inr (.apexRay i ⟨d, hd⟩))) := by
    intro d
    induction d with
    | zero => intro _; exact rfl
    | succ d ih =>
      intro hd
      have prev := ih (by omega)
      have hgp : gParent hM (.apexRay i ⟨d + 1, hd⟩) =
          some (.apexRay i ⟨d, by omega⟩) := rfl
      exact within_join prev (within_step_edge (G.symmetric _ _ (adj_of_gParent hM hgp)))
  have h_ray := within_join h_ray0 (walk_ray j.val j.isLt)
  have hfin := within_join h_to_apex h_ray
  have hlen2 : legLenOf hM s i + (1 + j.val) = legLenOf hM s i + (j.val + 1) := by omega
  rw [hlen2] at hfin
  exact hfin

/-! ### Target Vertex Family `Y` and Exact Ball Membership Equivalence -/

def yLeft {m M : Nat} (j : Fin M) : Fin (vertCount m M) :=
  have hj := j.isLt
  ofVert (.inr (.basePath ⟨2 * M - 2 * (j.val + 1), by omega⟩))

def yRight {m M : Nat} (j : Fin M) : Fin (vertCount m M) :=
  have hj := j.isLt
  ofVert (.inr (.basePath ⟨4 * M + 2 * (j.val + 1), by omega⟩))

def yApex {m M : Nat} (i : Fin m) (j : Fin M) : Fin (vertCount m M) :=
  ofVert (.inr (.apexRay i j))

def spiderBall {m M : Nat} (hM : 1 ≤ M) (s : Fin (spiderCount m M)) :
    VertexSet (vertCount m M) :=
  Ball (lowerBoundGraph m M hM) (ofVert (.inr (.spiderCenter s))) (Int.ofNat (radOf hM s))

theorem spiderBall_yLeft_iff {m M : Nat} (hM : 1 ≤ M)
    (s : Fin (spiderCount m M)) (j : Fin M) :
    spiderBall hM s (yLeft j) ↔ j.val + 1 ≤ rLOf hM s := by
  have hx := xOf_bounds hM s
  have hL := coordAt_bounds hM s 0
  have hR := coordAt_bounds hM s 1
  have hj := j.isLt
  dsimp [spiderBall, Ball]
  constructor
  · rintro ⟨_, hw⟩
    have hphi := phi_le_within (fun u => phi hM s (toVert u)) (phi_lip hM s) (radOf hM s)
      (ofVert (.inr (.spiderCenter s))) (yLeft j) (by simpa using hw)
    dsimp [yLeft] at hphi
    rw [toVert_ofVert, toVert_ofVert] at hphi
    dsimp [phi, absDiff] at hphi
    rw [if_pos rfl, if_pos (by omega)] at hphi
    dsimp [xOf, radOf, rLOf, rROf] at hphi hL hR ⊢
    omega
  · intro hle
    refine ⟨Int.natCast_nonneg _, ?_⟩
    have h1 := within_spider_to_spineAttach hM s
    have h2 := within_basePath (m := m) hM ⟨2 * M + xOf hM s, by omega⟩
      ⟨2 * M - 2 * (j.val + 1), by omega⟩
    have hjoin := within_join h1 h2
    have hdist : 6 * M + absDiff (2 * M + xOf hM s) (2 * M - 2 * (j.val + 1)) ≤ radOf hM s := by
      dsimp [absDiff]
      rw [if_neg (by omega)]
      dsimp [xOf, radOf, rLOf, rROf] at hL hR hle ⊢
      omega
    simpa [yLeft] using within_mono hjoin hdist

theorem spiderBall_yRight_iff {m M : Nat} (hM : 1 ≤ M)
    (s : Fin (spiderCount m M)) (j : Fin M) :
    spiderBall hM s (yRight j) ↔ j.val + 1 ≤ rROf hM s := by
  have hx := xOf_bounds hM s
  have hL := coordAt_bounds hM s 0
  have hR := coordAt_bounds hM s 1
  have hj := j.isLt
  dsimp [spiderBall, Ball]
  constructor
  · rintro ⟨_, hw⟩
    have hphi := phi_le_within (fun u => phi hM s (toVert u)) (phi_lip hM s) (radOf hM s)
      (ofVert (.inr (.spiderCenter s))) (yRight j) (by simpa using hw)
    dsimp [yRight] at hphi
    rw [toVert_ofVert, toVert_ofVert] at hphi
    dsimp [phi, absDiff] at hphi
    rw [if_pos rfl, if_neg (by omega)] at hphi
    dsimp [xOf, radOf, rLOf, rROf] at hphi hL hR ⊢
    omega
  · intro hle
    refine ⟨Int.natCast_nonneg _, ?_⟩
    have h1 := within_spider_to_spineAttach hM s
    have h2 := within_basePath (m := m) hM ⟨2 * M + xOf hM s, by omega⟩
      ⟨4 * M + 2 * (j.val + 1), by omega⟩
    have hjoin := within_join h1 h2
    have hdist : 6 * M + absDiff (2 * M + xOf hM s) (4 * M + 2 * (j.val + 1)) ≤ radOf hM s := by
      dsimp [absDiff]
      rw [if_pos (by omega)]
      dsimp [xOf, radOf, rLOf, rROf] at hL hR hle ⊢
      omega
    simpa [yRight] using within_mono hjoin hdist

theorem spiderBall_yApex_iff {m M : Nat} (hM : 1 ≤ M)
    (s : Fin (spiderCount m M)) (i : Fin m) (j : Fin M) :
    spiderBall hM s (yApex i j) ↔ j.val + 1 ≤ rApexOf hM s i := by
  have hL := coordAt_bounds hM s 0
  have hR := coordAt_bounds hM s 1
  have hA := coordAt_bounds hM s (i.val + 2)
  have hj := j.isLt
  dsimp [spiderBall, Ball]
  constructor
  · rintro ⟨_, hw⟩
    have hphi := phi_le_within (fun u => phi hM s (toVert u)) (phi_lip hM s) (radOf hM s)
      (ofVert (.inr (.spiderCenter s))) (yApex i j) (by simpa using hw)
    dsimp [yApex] at hphi
    rw [toVert_ofVert, toVert_ofVert] at hphi
    dsimp [phi] at hphi
    rw [if_pos rfl] at hphi
    dsimp [legLenOf, radOf, rLOf, rROf, rApexOf] at hphi hL hR hA ⊢
    omega
  · intro hle
    refine ⟨Int.natCast_nonneg _, ?_⟩
    have hw := within_spider_to_apexRay hM s i j
    have hdist : legLenOf hM s i + (j.val + 1) ≤ radOf hM s := by
      dsimp [legLenOf, radOf, rLOf, rROf, rApexOf] at hL hR hA hle ⊢
      omega
    simpa [yApex] using within_mono hw hdist

def targetList (m M : Nat) : List (Fin (vertCount m M)) :=
  ((List.finRange M).map (yLeft (m := m))) ++
  ((List.finRange M).map (yRight (m := m))) ++
  ((List.finRange m).flatMap fun i => (List.finRange M).map (yApex i))

theorem targetList_length (m M : Nat) :
    (targetList m M).length = (m + 2) * M := by
  unfold targetList
  simp only [List.length_append, List.length_map, List.length_finRange]
  rw [flatMap_length_eq_sum,
      sum_map_const _ _ M (fun _ _ => by simp),
      List.length_finRange, Nat.add_mul, Nat.mul_comm 2 M]
  omega

private theorem list_eq_of_getD_eq {α : Type} (d : α) :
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
    apply list_eq_of_getD_eq d (by simp at hlen; exact hlen)
    intro i hi
    exact hall (i + 1) (by simp; omega)

theorem spiderBalls_traces_nodup (m M : Nat) (hM : 1 ≤ M) :
    (((List.finRange (spiderCount m M)).map (spiderBall hM)).map
      (traceOn (targetList m M))).Nodup := by
  let Y := targetList m M
  have inj : ∀ s₁ s₂ : Fin (spiderCount m M),
      traceOn Y (spiderBall hM s₁) = traceOn Y (spiderBall hM s₂) → s₁ = s₂ := by
    intro s₁ s₂ htr
    have hcoord_eq : ∀ idx < m + 2, coordAt hM s₁ idx = coordAt hM s₂ idx := by
      intro idx hidx
      match idx with
      | 0 =>
        have b1 := coordAt_bounds hM s₁ 0
        have b2 := coordAt_bounds hM s₂ 0
        have hiff : ∀ j : Fin M, j.val + 1 ≤ rLOf hM s₁ ↔ j.val + 1 ≤ rLOf hM s₂ := by
          intro j
          have hjY : yLeft (m := m) j ∈ Y := by
            unfold Y targetList
            simp only [List.mem_append, List.mem_map]
            exact Or.inl (Or.inl ⟨j, List.mem_finRange j, rfl⟩)
          rw [← spiderBall_yLeft_iff hM s₁ j, ← spiderBall_yLeft_iff hM s₂ j]
          exact traceOn_eq_imp_mem_iff htr hjY
        have le12 := (hiff ⟨rLOf hM s₁ - 1, by dsimp [rLOf] at b1 ⊢; omega⟩).mp
          (by dsimp [rLOf] at b1 ⊢; omega)
        have le21 := (hiff ⟨rLOf hM s₂ - 1, by dsimp [rLOf] at b2 ⊢; omega⟩).mpr
          (by dsimp [rLOf] at b2 ⊢; omega)
        dsimp [rLOf] at b1 b2 le12 le21
        omega
      | 1 =>
        have b1 := coordAt_bounds hM s₁ 1
        have b2 := coordAt_bounds hM s₂ 1
        have hiff : ∀ j : Fin M, j.val + 1 ≤ rROf hM s₁ ↔ j.val + 1 ≤ rROf hM s₂ := by
          intro j
          have hjY : yRight (m := m) j ∈ Y := by
            unfold Y targetList
            simp only [List.mem_append, List.mem_map]
            exact Or.inl (Or.inr ⟨j, List.mem_finRange j, rfl⟩)
          rw [← spiderBall_yRight_iff hM s₁ j, ← spiderBall_yRight_iff hM s₂ j]
          exact traceOn_eq_imp_mem_iff htr hjY
        have le12 := (hiff ⟨rROf hM s₁ - 1, by dsimp [rROf] at b1 ⊢; omega⟩).mp
          (by dsimp [rROf] at b1 ⊢; omega)
        have le21 := (hiff ⟨rROf hM s₂ - 1, by dsimp [rROf] at b2 ⊢; omega⟩).mpr
          (by dsimp [rROf] at b2 ⊢; omega)
        dsimp [rROf] at b1 b2 le12 le21
        omega
      | i + 2 =>
        have hi : i < m := by omega
        let fi : Fin m := ⟨i, hi⟩
        have b1 := coordAt_bounds hM s₁ (i + 2)
        have b2 := coordAt_bounds hM s₂ (i + 2)
        have hiff : ∀ j : Fin M, j.val + 1 ≤ rApexOf hM s₁ fi ↔ j.val + 1 ≤ rApexOf hM s₂ fi := by
          intro j
          have hjY : yApex fi j ∈ Y := by
            unfold Y targetList
            simp only [List.mem_append, List.mem_flatMap, List.mem_map]
            exact Or.inr ⟨fi, List.mem_finRange fi, j, List.mem_finRange j, rfl⟩
          rw [← spiderBall_yApex_iff hM s₁ fi j, ← spiderBall_yApex_iff hM s₂ fi j]
          exact traceOn_eq_imp_mem_iff htr hjY
        have le12 := (hiff ⟨rApexOf hM s₁ fi - 1, by dsimp [rApexOf, fi] at b1 ⊢; omega⟩).mp
          (by dsimp [rApexOf, fi] at b1 ⊢; omega)
        have le21 := (hiff ⟨rApexOf hM s₂ fi - 1, by dsimp [rApexOf, fi] at b2 ⊢; omega⟩).mpr
          (by dsimp [rApexOf, fi] at b2 ⊢; omega)
        dsimp [rApexOf, fi] at b1 b2 le12 le21
        omega
    have htup_eq : tupleAt s₁ = tupleAt s₂ := by
      apply list_eq_of_getD_eq ⟨0, hM⟩ (by rw [tupleAt_length, tupleAt_length])
      intro idx hidx
      rw [tupleAt_length] at hidx
      have hc := hcoord_eq idx hidx
      dsimp [coordAt] at hc
      exact Fin.ext (by omega)
    have e1 := findIdxOf_getElem (tuples (m + 2) M) (tuples_nodup (m + 2) M) s₁.val s₁.isLt
    have e2 := findIdxOf_getElem (tuples (m + 2) M) (tuples_nodup (m + 2) M) s₂.val s₂.isLt
    change findIdxOf (tuples (m + 2) M) (tupleAt s₁) = s₁.val at e1
    change findIdxOf (tuples (m + 2) M) (tupleAt s₂) = s₂.val at e2
    rw [htup_eq, e2] at e1
    exact Fin.ext e1.symm
  rw [List.map_map]
  exact nodup_map_inj _ inj (finRange_nodup (spiderCount m M))

end PositiveTreewidthApexSpiderConstruction

section MainLowerBoundTheorems

/-- **Unconditional Point-Budget Lower Bound (`k ≥ t + 1` for arbitrary bit budget `b`)**:
    For every treewidth `t ≥ 0` and every side-information bit budget `b : Nat` (arbitrarily large!),
    there exists a finite nonempty graph `G` with `TreewidthAtMost G t` admitting **no** labeled
    sample compression scheme (not even an improper one!) with `k ≤ t` sample points and `b` bits. -/
theorem point_budget_lower_bound (t b : Nat) :
    ∃ (n : Nat) (G : Graph n),
      1 ≤ n ∧ TreewidthAtMost G t ∧
      ∀ k ≤ t, ¬ Nonempty (SampleCompression n G k b) := by
  match t with
  | 0 =>
    obtain ⟨hn, htw, hempty⟩ := lower_bound_tw_zero b
    refine ⟨2 ^ (b + 1) + 1, edgelessGraph (2 ^ (b + 1) + 1), hn, htw, ?_⟩
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    exact hempty
  | m + 1 =>
    let t' := m + 1
    let C := (t' + 1) * (t' + 1) * ((t' + 1) ^ t') * (2 ^ (b + 1))
    let M := C + 1
    have hM : 1 ≤ M := Nat.succ_pos _
    let n := vertCount m M
    let G := lowerBoundGraph m M hM
    refine ⟨n, G, vertCount_pos m M hM, lowerBoundGraph_treewidth m M hM, ?_⟩
    intro k hk
    let Y := targetList m M
    let Bs := (List.finRange (spiderCount m M)).map (spiderBall hM)
    apply no_sample_compression_of_traces Y Bs
    · exact ⟨yLeft (m := m) ⟨0, hM⟩, by
        unfold Y targetList
        simp only [List.mem_append, List.mem_map]
        exact Or.inl (Or.inl ⟨⟨0, hM⟩, List.mem_finRange _, rfl⟩)⟩
    · intro B hB
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hB
      exact ⟨ofVert (.inr (.spiderCenter s)), Int.ofNat (radOf hM s), fun _ => Iff.rfl⟩
    · exact spiderBalls_traces_nodup m M hM
    · rw [targetList_length, List.length_map, List.length_finRange, spiderCount, tuples_length]
      have hY_pos : 1 ≤ (m + 2) * M := Nat.mul_pos (by omega) hM
      have hk1 : (k + 1) * (k + 1) ≤ (t' + 1) * (t' + 1) :=
        Nat.mul_le_mul (by dsimp [t']; omega) (by dsimp [t']; omega)
      have hpow_k : ((m + 2) * M) ^ k ≤ ((t' + 1) * M) ^ t' := by
        have heq_t : m + 2 = t' + 1 := rfl
        rw [heq_t]
        exact pow_mono_exp hY_pos hk
      have hmul_pow : ∀ (a u d : Nat), (a * u) ^ d = (a ^ d) * (u ^ d) := by
        intro a u d
        induction d with
        | zero => simp
        | succ d ih =>
          simp only [Nat.pow_succ, ih]
          rw [← Nat.mul_assoc, Nat.mul_assoc (a ^ d) (u ^ d) a,
              Nat.mul_comm (u ^ d) a, ← Nat.mul_assoc (a ^ d) a (u ^ d),
              Nat.mul_assoc ((a ^ d) * a) (u ^ d) u]
      have hcap : (k + 1) * (k + 1) * (((m + 2) * M) ^ k) * (2 ^ (b + 1)) ≤ C * (M ^ t') := by
        calc
          (k + 1) * (k + 1) * (((m + 2) * M) ^ k) * (2 ^ (b + 1))
            ≤ (t' + 1) * (t' + 1) * (((t' + 1) * M) ^ t') * (2 ^ (b + 1)) := by
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hk1 hpow_k)
          _ = (t' + 1) * (t' + 1) * (((t' + 1) ^ t') * (M ^ t')) * (2 ^ (b + 1)) := by
              rw [hmul_pow]
          _ = C * (M ^ t') := by
              dsimp [C]
              rw [← Nat.mul_assoc ((t' + 1) * (t' + 1)) ((t' + 1) ^ t') (M ^ t'),
                  Nat.mul_assoc ((t' + 1) * (t' + 1) * ((t' + 1) ^ t')) (M ^ t') (2 ^ (b + 1)),
                  Nat.mul_comm (M ^ t') (2 ^ (b + 1)),
                  ← Nat.mul_assoc]
      have hMt_pos : 1 ≤ M ^ t' := by
        have : 1 ^ t' ≤ M ^ t' := pow_mono_base hM t'
        simpa using this
      have hstrict : C * (M ^ t') < M ^ (m + 2) := by
        have hm2 : M ^ (m + 2) = M * (M ^ t') := by
          change M ^ (t' + 1) = M * (M ^ t')
          rw [Nat.pow_succ, Nat.mul_comm]
        have hMC : M * (M ^ t') = C * (M ^ t') + M ^ t' := by
          change (C + 1) * (M ^ t') = C * (M ^ t') + M ^ t'
          rw [Nat.add_mul, Nat.one_mul]
        rw [hm2, hMC]
        omega
      exact Nat.lt_of_le_of_lt hcap hstrict

/-- Corollary for `ProperCompression`: for every `t ≥ 0` and every bit budget `b : Nat`, there exists
    a finite nonempty graph `G` of treewidth `≤ t` admitting no `ProperCompression n G k b` with `k ≤ t`. -/
theorem no_proper_compression_le_t_points (t b : Nat) :
    ∃ (n : Nat) (G : Graph n),
      1 ≤ n ∧ TreewidthAtMost G t ∧
      ∀ k ≤ t, ¬ Nonempty (ProperCompression n G k b) := by
  obtain ⟨n, G, hn, htw, himp⟩ := point_budget_lower_bound t b
  refine ⟨n, G, hn, htw, ?_⟩
  intro k hk ⟨C⟩
  exact himp k hk ⟨ProperCompression.toSampleCompression C⟩

/-- **Unconditional Total-Budget Lower Bound (`budget ≥ t + 1`)**:
    For every `t ≥ 0`, there exists a finite nonempty graph `G` with `TreewidthAtMost G t`
    such that `¬ HasProperCompression G t` (forcing total compression size `k + b ≥ t + 1`,
    improving the `t / 5` Floyd–Warmuth bound by `> 5×`). -/
theorem total_budget_lower_bound (t : Nat) :
    ∃ (n : Nat) (G : Graph n),
      1 ≤ n ∧ TreewidthAtMost G t ∧ ¬ HasProperCompression G t := by
  obtain ⟨n, G, hn, htw, himp⟩ := point_budget_lower_bound t t
  refine ⟨n, G, hn, htw, ?_⟩
  rintro ⟨k, b, hkb, ⟨C⟩⟩
  have hk : k ≤ t := by omega
  have hb : b ≤ t := by omega
  let C_pad : SampleCompression n G k t := {
    compress := C.compress
    reconstruct := C.reconstruct
    retained := C.retained
    points_bound := C.points_bound
    bits_bound := fun s hs => Nat.le_trans (C.bits_bound s hs) hb
    correct := C.correct
  }
  exact himp k hk ⟨C_pad⟩

/-- Exact integer tightness for `t = 0`: every `TreewidthAtMost G 0` graph has proper compression
    of budget `1`, and there exists a `TreewidthAtMost G 0` graph with no proper compression of budget `0`. -/
theorem tight_treewidth_zero :
    (∀ (n : Nat), 1 ≤ n → ∀ G : Graph n, TreewidthAtMost G 0 → HasProperCompression G 1) ∧
    (∃ (n : Nat) (G : Graph n), 1 ≤ n ∧ TreewidthAtMost G 0 ∧ ¬ HasProperCompression G 0) :=
  ⟨fun _ hn _ tw => ⟨1, 0, by decide, width_zero ⟨0, hn⟩ tw⟩,
   total_budget_lower_bound 0⟩

/-- Exact point-budget tightness for `t = 1` (forests): every `TreewidthAtMost G 1` graph admits
    a proper compression scheme with `(k, b) = (2, 1)` (only `2` sample points and `1` bit, total `3`),
    while for **every** bit budget `b : Nat` there exists a `TreewidthAtMost G 1` graph admitting
    no sample compression scheme with `k ≤ 1` sample point. -/
theorem tight_treewidth_one :
    (∀ (n : Nat), 1 ≤ n → ∀ G : Graph n, TreewidthAtMost G 1 →
      Nonempty (ProperCompression n G 2 1)) ∧
    (∀ b : Nat, ∃ (n : Nat) (G : Graph n), 1 ≤ n ∧ TreewidthAtMost G 1 ∧
      ∀ k ≤ 1, ¬ Nonempty (SampleCompression n G k b)) :=
  ⟨fun _ hn _ tw => width_one ⟨0, hn⟩ tw,
   point_budget_lower_bound 1⟩

end MainLowerBoundTheorems
end Research.Compact.LowerBound
