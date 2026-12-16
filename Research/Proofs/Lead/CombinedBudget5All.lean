import Research.Definitions
import Research.Proofs.Lead.Improved5UpTo9

/-!
# Uniform `K = 5` Combined-Budget Proper Graph-Ball Compression for All `t ≥ 0`
# and Asymptotic `4t + O(log t)` / `(2 + (4/3) log₂ 3) t + O(log t)` Bounds

Under the standard combined-budget proper compression model (where every retained
sample vertex and every auxiliary bit each cost `1` unit toward a single per-sample
budget `sampleSize s' + bits.length ≤ m`):

1. **For `t ≤ 9`**: Immediate from `Improved5UpTo9.proper_compression_5_le_9` via
   `hasCombinedProperCompression_of_hasProperCompression`.

2. **Power-of-2 & Steiner Product Tradeoff**:
   For any list of fiber sizes `hs : List Nat`,
   - `2 ^ hs.length * listProd hs ≤ 2 ^ hs.sum` (since `2 * h ≤ 2 ^ h` for all `h`),
   - `2 ^ hs.length * listProd hs ≤ 3 ^ ((2 * hs.sum + 2) / 3)` (Steiner product bound).
   Consequently, on any cut `S` of wall size `≤ cap` and active witness set `U`,
   `2 ^ |U| * |choices (hitFibers S U)| ≤ 2 ^ cap`.

3. **Variable-Length Per-Sample Virtual-Tree Encoding (`t ≥ 2`)**:
   Using the 5 normal binary virtual-tree candidate buckets (`buildCandsComb`, without
   needing any `4t + 2` tight casework) and `varWord` indexing into `buildCandsComb D m`,
   every realizable sample `s` admits a retained subsample `m` (`|m| ≤ 4t + 3`) and
   candidate `cfg ∈ buildCandsComb D m` satisfying
   `2 ^ (sampleSize m) * (buildCandsComb D m).length ≤ (88 * t + 67) * 2 ^ (4 * t + 3)`.
   This immediately yields:
   - `combined_proper_compression_asymptotic_4t`:
     `HasCombinedProperCompression G (4 * t + 3 + Nat.log2 (88 * t + 67))` for all `t ≥ 2`,
   - `combined_proper_compression_asymptotic_412`:
     `HasCombinedProperCompression G (2 * t + 3 + Nat.log2 ((88 * t + 67) * 3 ^ ((4 * t + 2) / 3)) + 1)` for all `t ≥ 2`,
   - `combined_proper_compression_5_ge_7`:
     `HasCombinedProperCompression G (5 * (t + 1))` for all `t ≥ 7` (since `88 * t + 67 < 2 ^ (t + 3)`),
   - **`combined_proper_compression_5_all`**:
     `HasCombinedProperCompression G (5 * (t + 1))` for **ALL `t ≥ 0`**.
-/

namespace Research.Compact.CombinedBudget5All

open Research Lead A0031 Nested UniqueHit PathAdhesion Improved8 Improved7 Improved6
  Improved5AndImproper4 Improved5UpTo9

section Definitions

/-- Combined-budget proper sample compression scheme for balls of `G`: every retained
    vertex and every auxiliary bit counts `1` toward the single per-sample budget `m`. -/
structure CombinedProperCompression (n : Nat) (G : Graph n) (m : Nat) where
  compress : Sample n → Sample n × List Bool
  reconstruct : Sample n × List Bool → VertexSet n
  retained : ∀ s, Realizable G s → Subsample s (compress s).1
  total_bound : ∀ s, Realizable G s → sampleSize (compress s).1 + (compress s).2.length ≤ m
  correct : ∀ s, Realizable G s → Realizes (reconstruct (compress s)) s
  proper : ∀ z, IsBall G (reconstruct z)

/-- Existence of a combined-budget proper sample compression scheme of total size `≤ m`. -/
def HasCombinedProperCompression {n : Nat} (G : Graph n) (m : Nat) : Prop :=
  Nonempty (CombinedProperCompression n G m)

/-- Every separate-budget proper compression scheme of budget `m` is a combined-budget
    proper compression scheme of budget `m`. -/
theorem hasCombinedProperCompression_of_hasProperCompression {n m : Nat} {G : Graph n}
    (h : HasProperCompression G m) : HasCombinedProperCompression G m := by
  rcases h with ⟨k, b, hkb, ⟨C⟩⟩
  exact ⟨⟨C.compress, C.reconstruct, C.retained,
    fun s hs => Nat.le_trans (Nat.add_le_add (C.points_bound s hs) (C.bits_bound s hs)) hkb,
    C.correct, C.proper⟩⟩

/-- Monotonicity of combined-budget proper compression in the budget `m`. -/
theorem hasCombinedProperCompression_mono {n m₁ m₂ : Nat} {G : Graph n}
    (h : HasCombinedProperCompression G m₁) (hle : m₁ ≤ m₂) :
    HasCombinedProperCompression G m₂ := by
  rcases h with ⟨C⟩
  exact ⟨⟨C.compress, C.reconstruct, C.retained,
    fun s hs => Nat.le_trans (C.total_bound s hs) hle,
    C.correct, C.proper⟩⟩

private def blankSample {n : Nat} : Sample n :=
  ⟨fun _ => False, fun _ => False, fun _ h => h.1⟩

/-- Fiber-based constructor for `CombinedProperCompression` (analog of `Compact.of_fibers`). -/
theorem of_fibers_combined {n m : Nat} {G : Graph n} (base : Fin n) {I : Type}
    (msg : I → Msg n) (out : I → VertexSet n)
    (proper : ∀ i, IsBall G (out i))
    (supply : ∀ s, Realizable G s → (∃ x, s.pos x) → ∃ i,
      (∃ x, supp (msg i).1 x) ∧ Subsample s (msg i).1 ∧
      sampleSize (msg i).1 + (msg i).2.length ≤ m ∧
      ∀ j, msg j = msg i → Realizes (out j) s) :
    Nonempty (CombinedProperCompression n G m) := by
  classical
  let D (z : Msg n) : VertexSet n :=
    if e : (∃ x, supp z.1 x) ∧ ∃ i, msg i = z then out e.2.choose else fun _ => False
  have get (s : Sample n) (hs : Realizable G s) : ∃ z : Msg n,
      Subsample s z.1 ∧ sampleSize z.1 + z.2.length ≤ m ∧ Realizes (D z) s := by
    by_cases hp : ∃ x, s.pos x
    · obtain ⟨i, ne, ret, tot, all⟩ := supply s hs hp
      refine ⟨msg i, ret, tot, ?_⟩
      have e : (∃ x, supp (msg i).1 x) ∧ ∃ j, msg j = msg i := ⟨ne, i, rfl⟩
      simpa only [D, dif_pos e] using all e.2.choose e.2.choose_spec
    · refine ⟨(blankSample, []), ⟨fun _ h => h.elim, fun _ h => h.elim⟩, ?_, ?_⟩
      · have h0 : sampleSize (blankSample : Sample n) = 0 :=
          Nat.eq_zero_of_le_zero (card_cover _ [] (fun _ h => h.elim False.elim False.elim))
        simp [h0]
      · have no : ¬ ∃ x, supp (blankSample : Sample n) x := by simp [supp, blankSample]
        simp only [D, no, false_and, dif_neg, not_false_eq_true]
        exact ⟨fun x hx => (hp ⟨x, hx⟩).elim, fun _ _ h => h⟩
  let C (s : Sample n) := if h : Realizable G s then (get s h).choose else (blankSample, [])
  have ok (s : Sample n) (h : Realizable G s) :
      Subsample s (C s).1 ∧ sampleSize (C s).1 + (C s).2.length ≤ m ∧ Realizes (D (C s)) s := by
    simpa only [C, dif_pos h] using (get s h).choose_spec
  refine ⟨⟨C, D, fun s h => (ok s h).1, fun s h => (ok s h).2.1, fun s h => (ok s h).2.2, ?_⟩⟩
  intro z
  dsimp only [D]
  split
  · exact proper _
  · exact empty_ball G base

end Definitions

section ProductBounds

/-- Elementary inequality `2 * h ≤ 2 ^ h` for every natural number `h`. -/
theorem two_mul_le_two_pow (h : Nat) : 2 * h ≤ 2 ^ h := by
  induction h with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k' =>
      have hpow : 2 ≤ 2 ^ (k' + 1) := by
        have h1 : 1 ≤ 2 ^ k' := Nat.one_le_pow _ _ (by omega)
        rw [Nat.pow_succ]; omega
      rw [Nat.pow_succ]
      omega

/-- Exact power-of-2 product tradeoff: `2 ^ hs.length * listProd hs ≤ 2 ^ hs.sum`. -/
theorem two_pow_mul_prod_le_two_pow (hs : List Nat) :
    2 ^ hs.length * listProd hs ≤ 2 ^ hs.sum := by
  induction hs with
  | nil => simp [listProd]
  | cons h hs ih =>
    simp only [List.length_cons, listProd, List.sum_cons]
    have h1 : 2 ^ (hs.length + 1) * (h * listProd hs) =
        (2 * h) * (2 ^ hs.length * listProd hs) := by
      rw [Nat.pow_succ]
      calc (2 ^ hs.length * 2) * (h * listProd hs)
          = 2 ^ hs.length * (2 * (h * listProd hs)) := Nat.mul_assoc _ _ _
        _ = 2 ^ hs.length * ((2 * h) * listProd hs) := by rw [← Nat.mul_assoc 2 h]
        _ = (2 * h) * (2 ^ hs.length * listProd hs) := by
            rw [Nat.mul_left_comm (2 ^ hs.length) (2 * h)]
    rw [h1, Nat.pow_add]
    exact Nat.mul_le_mul (two_mul_le_two_pow h) ih

private theorem listProd_map_two_mul (hs : List Nat) :
    listProd (hs.map (2 * ·)) = 2 ^ hs.length * listProd hs := by
  induction hs with
  | nil => simp [listProd]
  | cons h hs ih =>
    simp only [List.map_cons, listProd, List.length_cons, ih, Nat.pow_succ]
    calc (2 * h) * (2 ^ hs.length * listProd hs)
        = 2 ^ hs.length * ((2 * h) * listProd hs) := Nat.mul_left_comm _ _ _
      _ = 2 ^ hs.length * (2 * (h * listProd hs)) := by rw [Nat.mul_assoc 2 h]
      _ = (2 ^ hs.length * 2) * (h * listProd hs) := (Nat.mul_assoc _ _ _).symm

private theorem sum_map_two_mul (hs : List Nat) :
    (hs.map (2 * ·)).sum = 2 * hs.sum := by
  induction hs with
  | nil => simp
  | cons h hs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

/-- Steiner product bound: `2 ^ hs.length * listProd hs ≤ 3 ^ ((2 * hs.sum + 2) / 3)`. -/
theorem two_pow_mul_prod_le_three_pow (hs : List Nat) :
    2 ^ hs.length * listProd hs ≤ 3 ^ ((2 * hs.sum + 2) / 3) := by
  rw [← listProd_map_two_mul hs]
  exact Nat.le_trans
    (prod_le_maxProd (hs.map (2 * ·)) (m := 2 * hs.sum) (by rw [sum_map_two_mul]; exact Nat.le_refl _))
    (maxProd_le_three_pow (2 * hs.sum))

/-- On any cut `S` of wall size `≤ cap`, `2 ^ |U| * |choices (hitFibers S U)| ≤ 2 ^ cap`. -/
theorem two_pow_mul_choices_hitFibers_le {n : Nat} {G : Graph n}
    (S : Cut G) (U : VertexSet n) (cap : Nat) (hwall : setCard S.wall ≤ cap) :
    2 ^ (elems U).length * (choices (hitFibers S U)).length ≤ 2 ^ cap := by
  rw [choices_length]
  have hlen : ((hitFibers S U).map List.length).length = (elems U).length := by
    simp [hitFibers]
  rw [← hlen]
  exact Nat.le_trans
    (two_pow_mul_prod_le_two_pow ((hitFibers S U).map List.length))
    (Nat.pow_le_pow_right (by omega) (Nat.le_trans (hitFibers_sum_le S U) hwall))

/-- `2 ^ (2 * t) ≤ 3 ^ ((4 * t + 2) / 3)` for every `t : Nat`. -/
theorem two_pow_two_mul_le_three_pow (t : Nat) :
    2 ^ (2 * t) ≤ 3 ^ ((4 * t + 2) / 3) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    match t with
    | 0 | 1 | 2 => decide
    | t + 3 =>
      have h := ih t (by omega)
      have h1 : 2 ^ (2 * (t + 3)) = 64 * 2 ^ (2 * t) := by
        have : 2 * (t + 3) = 2 * t + 6 := by omega
        rw [this, Nat.pow_add, Nat.mul_comm]
      have h2 : (4 * (t + 3) + 2) / 3 = (4 * t + 2) / 3 + 4 := by omega
      rw [h1, h2, Nat.pow_add, Nat.mul_comm _ (3 ^ 4)]
      exact Nat.mul_le_mul (by decide : 64 ≤ 3 ^ 4) h

/-- For all `t ≥ 7`, `88 * t + 67 < 2 ^ (t + 3)`. -/
theorem poly_lt_two_pow {t : Nat} (ht : 7 ≤ t) :
    88 * t + 67 < 2 ^ (t + 3) := by
  induction t with
  | zero => omega
  | succ k ih =>
    by_cases hk : 7 ≤ k
    · have ih' := ih hk
      have hpow : 2 ^ (k + 1 + 3) = 2 ^ (k + 3) + 2 ^ (k + 3) := by
        have : k + 1 + 3 = (k + 3) + 1 := by omega
        rw [this, Nat.pow_succ]; omega
      omega
    · have hk6 : k = 6 := by omega
      subst hk6; decide

/-- Combined variable-length coding bound: if `sLen ≤ B` and `2 ^ sLen * M < 2 ^ (B + 1)`,
    then every index `idx < M` encodes via `varWord` with total cost `sLen + (varWord idx).length ≤ B`. -/
theorem varWord_combined_bound {sLen M B idx : Nat}
    (hs : sLen ≤ B) (hM : 2 ^ sLen * M < 2 ^ (B + 1)) (hidx : idx < M) :
    sLen + (varWord idx).length ≤ B := by
  have hsplit : 2 ^ (B + 1) = 2 ^ sLen * 2 ^ (B - sLen + 1) := by
    rw [← Nat.pow_add]
    congr 1; omega
  rw [hsplit] at hM
  have hpos : 0 < 2 ^ sLen := Nat.pow_pos (by omega)
  have hM_lt : M < 2 ^ (B - sLen + 1) := Nat.lt_of_mul_lt_mul_left hM
  have hidx_lt : idx < 2 ^ (B - sLen + 1) - 1 := by omega
  have hlen : (varWord idx).length ≤ B - sLen := varWord_length_le (B - sLen) idx hidx_lt
  omega

/-- `Nat.log2` upper bound: for `1 ≤ x`, `x < 2 ^ (Nat.log2 x + 1)`. -/
private theorem lt_two_pow_log2_succ {x : Nat} (hx : 1 ≤ x) :
    x < 2 ^ (Nat.log2 x + 1) := by
  exact (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)

/-- `Nat.log2` monotonicity on `Nat`. -/
private theorem log2_mono {a b : Nat} (hab : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le ha) hab)

end ProductBounds

section CandidateBounds

private theorem nodup_length_le_of_subset_cb {α : Type} {l1 l2 : List α}
    (h1 : l1.Nodup) (hsub : ∀ x, x ∈ l1 → x ∈ l2) : l1.length ≤ l2.length := by
  classical
  induction l1 generalizing l2 with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, hxs⟩ := List.nodup_cons.mp h1
    have ham : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hlt : (l2.erase a).length + 1 = l2.length := by
      have := List.length_erase_of_mem ham
      have hpos : 0 < l2.length := List.length_pos_of_mem ham
      omega
    have hsub' : ∀ x, x ∈ xs → x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => ha (h ▸ hx)
      exact List.mem_erase_of_ne hne |>.mpr (hsub x (List.mem_cons_of_mem a hx))
    have := ih hxs hsub'
    simp only [List.length_cons]
    omega

private theorem length_filter_cons_decide_cb {α : Type} (p : α → Prop) [DecidablePred p]
    (x : α) (xs : List α) :
    ((x :: xs).filter (fun y => decide (p y))).length =
      (if p x then 1 else 0) + (xs.filter (fun y => decide (p y))).length := by
  by_cases hx : p x <;> simp [hx]; omega

private theorem flatMap_mul_length_le {α β : Type} (xs : List α) (f : α → List β) (K M : Nat)
    (h : ∀ x ∈ xs, K * (f x).length ≤ M) :
    K * (xs.flatMap f).length ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_add]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (xs.length * M) M]
    exact Nat.add_le_add hx hxs

private theorem sum_binom_le_two_pow (r k : Nat) (hr : r ≤ 3) :
    sumUpTo (min r k + 1) (fun j => fastBinom r j) ≤ 2 ^ r := by
  have hmono : ∀ n m (f : Nat → Nat), n ≤ m → sumUpTo n f ≤ sumUpTo m f := by
    intro n m f hnm
    induction hnm with
    | refl => exact Nat.le_refl _
    | step _ ih => simp only [sumUpTo]; omega
  refine Nat.le_trans (hmono _ (r + 1) _ (by omega)) ?_
  match r with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | _ + 4 => omega

/-- Core combined-budget bucket bound: multiplying `(buildBucketVT ...).length` by
    `2 ^ (P.length + Nlen)` absorbs `2 ^ |U|` into the fiber product `2 ^ cap` and
    absorbs `2 ^ jOut` into `2 ^ (Nlen + jOut) ≤ 2 ^ boundN`. -/
theorem two_pow_mul_buildBucketVT_length_le {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (cap jMax Nlen boundN maxR : Nat)
    (P posCands : List (Fin n)) (specs : List (VTCutSpec a))
    (hP_nd : P.Nodup) (hpos_sub : posCands ⊆ P) (hpos_nd : posCands.Nodup)
    (hmaxR : posCands.length ≤ maxR) (hmaxR3 : maxR ≤ 3)
    (hNJ : Nlen + jMax ≤ boundN)
    (hwall : ∀ sp ∈ specs, setCard (evalVTCut D sp).wall ≤ cap) :
    2 ^ (P.length + Nlen) * (buildBucketVT D cap jMax P posCands specs).length ≤
      specs.length * (2 ^ maxR * 2 ^ (boundN + cap)) := by
  classical
  unfold buildBucketVT
  apply flatMap_mul_length_le specs _ (2 ^ (P.length + Nlen)) (2 ^ maxR * 2 ^ (boundN + cap))
  intro sp hsp
  have hrange : 2 ^ (P.length + Nlen) *
      ((List.range (min posCands.length jMax + 1)).flatMap fun jOut =>
        if 1 ≤ P.length - jOut ∧ P.length - jOut ≤ cap then
          (sublistsLen jOut posCands).flatMap fun outSub =>
            let uList := P.filter (fun v => decide (v ∉ outSub))
            let U : VertexSet n := fun v => v ∈ uList
            (choices (hitFibers (evalVTCut D sp) U)).map fun oList =>
              CandVT.normal sp uList oList
        else []).length ≤
      sumUpTo (min posCands.length jMax + 1) (fun jOut =>
        fastBinom posCands.length jOut * 2 ^ (boundN + cap)) := by
    rw [flatMap_length_eq_sum, list_range_map_sum]
    have hdist : ∀ m (f : Nat → Nat),
        2 ^ (P.length + Nlen) * sumUpTo m f = sumUpTo m (fun j => 2 ^ (P.length + Nlen) * f j) := by
      intro m f
      induction m with
      | zero => simp [sumUpTo]
      | succ k ih => simp only [sumUpTo, Nat.mul_add, ih]
    rw [hdist]
    apply sumUpTo_le_sumUpTo
    intro jOut hjOut
    by_cases hcap : 1 ≤ P.length - jOut ∧ P.length - jOut ≤ cap
    · simp only [hcap, and_self, ↓reduceIte]
      have hsub_len : (sublistsLen jOut posCands).length = fastBinom posCands.length jOut := by
        rw [sublistsLen_length, binom_eq_fastBinom]
      rw [← hsub_len]
      apply flatMap_mul_length_le (sublistsLen jOut posCands) _
        (2 ^ (P.length + Nlen)) (2 ^ (boundN + cap))
      intro outSub houtSub
      simp only [List.length_map]
      have hout_len : outSub.length = jOut := mem_sublistsLen_length houtSub
      have hout_nd : outSub.Nodup := mem_sublistsLen_nodup hpos_nd houtSub
      have hout_subP : outSub ⊆ P := fun z hz => hpos_sub (mem_sublistsLen_sub houtSub hz)
      let uList := P.filter (fun v => decide (v ∉ outSub))
      let U : VertexSet n := fun v => v ∈ uList
      have hu_len_eq : (elems U).length = uList.length := by
        have h1 := nodup_length_le_of_subset_cb (nodup_elems U) (fun v hv => by
          simp only [elems, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hv; exact hv)
        have h2 : uList.length ≤ (elems U).length :=
          nodup_length_le_of_subset_cb (hP_nd.filter _) (fun v hv => by simp [elems, U, hv])
        omega
      have hu_len : (elems U).length = P.length - jOut := by
        rw [hu_len_eq, filter_compl_length hP_nd hout_nd hout_subP, hout_len]
      have hpow_split : 2 ^ (P.length + Nlen) = 2 ^ (Nlen + jOut) * 2 ^ (elems U).length := by
        rw [← Nat.pow_add]
        congr 1; omega
      rw [hpow_split, Nat.mul_assoc]
      have hfib := two_pow_mul_choices_hitFibers_le (evalVTCut D sp) U cap (hwall sp hsp)
      have hNJ' : Nlen + jOut ≤ boundN := by omega
      have hpowN : 2 ^ (Nlen + jOut) ≤ 2 ^ boundN := Nat.pow_le_pow_right (by omega) hNJ'
      rw [Nat.pow_add 2 boundN cap]
      exact Nat.mul_le_mul hpowN hfib
    · simp only [hcap, ↓reduceIte, List.length_nil, Nat.mul_zero, Nat.zero_le]
  refine Nat.le_trans hrange ?_
  have hfactor : ∀ m (f : Nat → Nat) (C : Nat),
      sumUpTo m (fun j => f j * C) = sumUpTo m f * C := by
    intro m f C
    induction m with
    | zero => simp [sumUpTo]
    | succ k ih => simp only [sumUpTo, ih, Nat.add_mul]
  rw [hfactor]
  apply Nat.mul_le_mul_right
  exact Nat.le_trans
    (sum_binom_le_two_pow posCands.length jMax (by omega))
    (Nat.pow_le_pow_right (by omega) hmaxR)

open Classical in
/-- Simplified 5-bucket binary virtual-tree candidate list (normal cases only, no tight case). -/
noncomputable def buildCandsComb {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (m : Sample n) : List (CandVT a n) :=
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
    if N.length ≤ t + 2 then
      (elems Fm).flatMap fun v =>
        buildBucketVT D (t + 1) (1 - (N.length - (t + 1))) P (M_at D m v) (bagSpecs v)
    else []
  let cBr :=
    if N.length ≤ t + 3 then
      (elems (VBrOnly D.forest Fm)).flatMap fun v =>
        buildBucketVT D (t + 1) (2 - (N.length - (t + 1))) P (M_br D m v) (brSpecs v)
    else []
  let cRoot :=
    if N.length ≤ t + 3 then
      ((elems Fm).filter (fun v => decide (vPar D.forest Fm v = none))).flatMap (fun v =>
        buildBucketVT D (t + 1) (1 - (N.length - (t + 1))) P (M_at D m v) [VTCutSpec.copyAbove v]) ++
      ((elems (VBrOnly D.forest Fm)).filter (fun v => decide (vPar D.forest Fm v = none))).flatMap (fun v =>
        buildBucketVT D (t + 1) (2 - (N.length - (t + 1))) P (M_br D m v) [VTCutSpec.copyAbove v])
    else []
  let E := vEdges D.forest Fm
  let cCB :=
    if N.length ≤ t + 4 then
      E.flatMap fun e =>
        buildBucketVT D (t + 1) (3 - (N.length - (t + 1))) P (M_edge D m e.1 e.2)
          [VTCutSpec.copyBelow e.1 e.2]
    else []
  let cBrg :=
    if N.length ≤ 2 * t + 3 then
      E.flatMap fun e =>
        buildBucketVT D (2 * t) (3 - (N.length - 2 * t)) P (M_edge D m e.1 e.2)
          [VTCutSpec.bridge e.1 e.2]
    else []
  cBag ++ cBr ++ cRoot ++ cCB ++ cBrg

/-- Main combined-budget candidate-count bound: for every `t ≥ 2` and every nonempty
    binary virtual-tree sample `m` with `|m| ≤ 4t + 3`,
    `2 ^ |m| * (buildCandsComb D m).length ≤ (88 * t + 67) * 2 ^ (4 * t + 3)`. -/
theorem two_pow_mul_buildCandsComb_length_le {n t a : Nat} {G : Graph n}
    (ht : 2 ≤ t) (D : TreeDecomposition n t a G) (hbin : IsBinary D.forest)
    (m : Sample n) (hpos : 1 ≤ (elems m.pos).length)
    (htot : (elems m.pos).length + (elems m.neg).length ≤ 4 * t + 3) :
    2 ^ ((elems m.pos).length + (elems m.neg).length) * (buildCandsComb D m).length ≤
      (88 * t + 67) * 2 ^ (4 * t + 3) := by
  classical
  let P := elems m.pos
  let N := elems m.neg
  let Fm := sampleHomes D m
  let F := P.length + N.length
  have hP_nd : P.Nodup := nodup_elems m.pos
  have hFm_ne : ∃ u, Fm u := by
    cases hP : P with
    | nil => change 1 ≤ P.length at hpos; rw [hP] at hpos; simp at hpos
    | cons x _ =>
      have hxm : m.pos x := by
        have : x ∈ P := hP ▸ List.mem_cons_self ..
        simp [P, elems] at this; exact this
      exact ⟨home D x, x, Or.inl hxm, rfl⟩
  have hFm_len : (elems Fm).length ≤ F := card_sampleHomes_le D m
  have hBr_len : (elems (VBrOnly D.forest Fm)).length ≤ F := by
    have h1 := card_vBrOnly_add_one_le D.forest D.root D.root_unique hFm_ne
    have h2 : setCard Fm ≤ F := hFm_len
    change setCard (VBrOnly D.forest Fm) ≤ F
    omega
  have hE_len : (vEdges D.forest Fm).length ≤ 2 * F := by
    have h1 := vEdges_length_le D.forest D.root D.root_unique hFm_ne
    have h2 : setCard Fm ≤ F := hFm_len
    omega
  -- Helper: at most 1 root in `Fm` and at most 1 root in `VBrOnly`
  obtain ⟨r0, _, _, _, hr0_uniq⟩ := exists_unique_vRoot D.forest D.root D.root_unique hFm_ne
  have hRootFm_len : ((elems Fm).filter (fun v => decide (vPar D.forest Fm v = none))).length ≤ 1 := by
    have hsub : ∀ v, v ∈ (elems Fm).filter (fun v => decide (vPar D.forest Fm v = none)) → v ∈ [r0] := by
      intro v hv
      simp only [List.mem_filter, mem_elems, decide_eq_true_eq] at hv
      simp [hr0_uniq v (Or.inl hv.1) hv.2]
    exact nodup_length_le_of_subset_cb ((nodup_elems Fm).filter _) hsub
  have hRootBr_len : ((elems (VBrOnly D.forest Fm)).filter (fun v => decide (vPar D.forest Fm v = none))).length ≤ 1 := by
    have hsub : ∀ v, v ∈ (elems (VBrOnly D.forest Fm)).filter (fun v => decide (vPar D.forest Fm v = none)) → v ∈ [r0] := by
      intro v hv
      simp only [List.mem_filter, mem_elems, decide_eq_true_eq] at hv
      simp [hr0_uniq v (Or.inr hv.1.1) hv.2]
    exact nodup_length_le_of_subset_cb ((nodup_elems (VBrOnly D.forest Fm)).filter _) hsub
  -- Wall bounds for non-bridge specs
  have hwall_nonbridge : ∀ sp : VTCutSpec a, (∀ x y, sp ≠ .bridge x y) →
      setCard (evalVTCut D sp).wall ≤ t + 1 :=
    fun sp hnb => evalVTCut_wall_le_t_plus_1 D sp hnb
  -- Power comparisons for `t ≥ 2`: `2t + 7 ≤ 4t + 3`
  have hp3 : 16 * 2 ^ (2 * t + 3) ≤ 2 ^ (4 * t + 3) := by
    have : 16 * 2 ^ (2 * t + 3) = 2 ^ (2 * t + 7) := by
      rw [show (16 : Nat) = 2 ^ 4 by decide, ← Nat.pow_add]; congr 1; omega
    rw [this]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hp4 : 8 * 2 ^ (2 * t + 4) ≤ 2 ^ (4 * t + 3) := by
    have : 8 * 2 ^ (2 * t + 4) = 2 ^ (2 * t + 7) := by
      rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_add]; congr 1; omega
    rw [this]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hp5 : 4 * 2 ^ (2 * t + 5) ≤ 2 ^ (4 * t + 3) := by
    have : 4 * 2 ^ (2 * t + 5) = 2 ^ (2 * t + 7) := by
      rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add]; congr 1; omega
    rw [this]; exact Nat.pow_le_pow_right (by omega) (by omega)
  -- Unfold `buildCandsComb` and bound each of the 5 buckets
  unfold buildCandsComb
  dsimp only
  simp only [List.length_append, Nat.mul_add]
  -- Bucket 1: `cBag` ≤ `F * 2^(4t + 3)`
  have hBag : 2 ^ F * (if N.length ≤ t + 2 then
      (elems Fm).flatMap (fun v =>
        buildBucketVT D (t + 1) (1 - (N.length - (t + 1))) P (M_at D m v)
          ([VTCutSpec.bag v, if vPar D.forest Fm v = none then VTCutSpec.aboveRoot v else VTCutSpec.copyAbove v] ++
           ((childrenList D.forest v).filter (fun q => decide (¬ ActiveSub D.forest Fm q))).map (fun q => VTCutSpec.child v q)))
      else []).length ≤ F * 2 ^ (4 * t + 3) := by
    split
    next hN =>
      have h1 := flatMap_mul_length_le (elems Fm) _ (2 ^ F) (4 * (2 ^ 1 * 2 ^ ((t + 2) + (t + 1)))) (fun v _ => by
        have hb := two_pow_mul_buildBucketVT_length_le D (t + 1) (1 - (N.length - (t + 1))) N.length (t + 2) 1
          P (M_at D m v)
          ([VTCutSpec.bag v, if vPar D.forest Fm v = none then VTCutSpec.aboveRoot v else VTCutSpec.copyAbove v] ++
           ((childrenList D.forest v).filter (fun q => decide (¬ ActiveSub D.forest Fm q))).map (fun q => VTCutSpec.child v q))
          hP_nd
          (fun x hx => (List.mem_filter.mp hx).1)
          (hP_nd.filter _)
          (M_at_length_le_one D m v) (by omega) (by omega)
          (fun sp hsp => hwall_nonbridge sp (by
            intro x y heq; subst heq
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hsp
            rcases hsp with (h | h) | ⟨_, _, h⟩
            · cases h
            · split at h <;> cases h
            · cases h))
        have hslen : ([VTCutSpec.bag v, if vPar D.forest Fm v = none then VTCutSpec.aboveRoot v else VTCutSpec.copyAbove v] ++
            ((childrenList D.forest v).filter (fun q => decide (¬ ActiveSub D.forest Fm q))).map (fun q => VTCutSpec.child v q)).length ≤ 4 := by
          simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
          have hch := List.length_filter_le (fun q => decide (¬ ActiveSub D.forest Fm q)) (childrenList D.forest v)
          have hb2 := hbin v
          omega
        exact Nat.le_trans hb (Nat.mul_le_mul_right _ hslen))
      refine Nat.le_trans h1 ?_
      have h2 : 4 * (2 ^ 1 * 2 ^ ((t + 2) + (t + 1))) ≤ 2 ^ (4 * t + 3) := by
        have : (t + 2) + (t + 1) = 2 * t + 3 := by omega
        rw [this]; omega
      exact Nat.mul_le_mul hFm_len h2
    next => simp only [List.length_nil, Nat.mul_zero, Nat.zero_le]
  -- Bucket 2: `cBr` ≤ `F * 2^(4t + 3)`
  have hBr : 2 ^ F * (if N.length ≤ t + 3 then
      (elems (VBrOnly D.forest Fm)).flatMap (fun v =>
        buildBucketVT D (t + 1) (2 - (N.length - (t + 1))) P (M_br D m v)
          [VTCutSpec.bag v, if vPar D.forest Fm v = none then VTCutSpec.aboveRoot v else VTCutSpec.copyAbove v])
      else []).length ≤ F * 2 ^ (4 * t + 3) := by
    split
    next hN =>
      have h1 := flatMap_mul_length_le (elems (VBrOnly D.forest Fm)) _ (2 ^ F)
        (2 * (2 ^ 2 * 2 ^ ((t + 3) + (t + 1)))) (fun v _ => by
        have hb := two_pow_mul_buildBucketVT_length_le D (t + 1) (2 - (N.length - (t + 1))) N.length (t + 3) 2
          P (M_br D m v)
          [VTCutSpec.bag v, if vPar D.forest Fm v = none then VTCutSpec.aboveRoot v else VTCutSpec.copyAbove v]
          hP_nd
          (fun x hx => (List.mem_filter.mp hx).1)
          (hP_nd.filter _)
          (M_br_length_le_two D hbin m v) (by omega) (by omega)
          (fun sp hsp => hwall_nonbridge sp (by
            intro x y heq; subst heq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hsp
            rcases hsp with h | h
            · cases h
            · split at h <;> cases h))
        simpa using hb)
      refine Nat.le_trans h1 ?_
      have h2 : 2 * (2 ^ 2 * 2 ^ ((t + 3) + (t + 1))) ≤ 2 ^ (4 * t + 3) := by
        have : (t + 3) + (t + 1) = 2 * t + 4 := by omega
        rw [this]; omega
      exact Nat.mul_le_mul hBr_len h2
    next => simp only [List.length_nil, Nat.mul_zero, Nat.zero_le]
  -- Bucket 3: `cRoot` ≤ `1 * 2^(4t + 3)`
  have hRoot : 2 ^ F * (if N.length ≤ t + 3 then
      ((elems Fm).filter (fun v => decide (vPar D.forest Fm v = none))).flatMap (fun v =>
        buildBucketVT D (t + 1) (1 - (N.length - (t + 1))) P (M_at D m v) [VTCutSpec.copyAbove v]) ++
      ((elems (VBrOnly D.forest Fm)).filter (fun v => decide (vPar D.forest Fm v = none))).flatMap (fun v =>
        buildBucketVT D (t + 1) (2 - (N.length - (t + 1))) P (M_br D m v) [VTCutSpec.copyAbove v])
      else []).length ≤ 1 * 2 ^ (4 * t + 3) := by
    split
    next hN =>
      rw [List.length_append, Nat.mul_add]
      have hR1 := flatMap_mul_length_le ((elems Fm).filter (fun v => decide (vPar D.forest Fm v = none))) _
        (2 ^ F) (1 * (2 ^ 1 * 2 ^ ((t + 3) + (t + 1)))) (fun v _ => by
        exact two_pow_mul_buildBucketVT_length_le D (t + 1) (1 - (N.length - (t + 1))) N.length (t + 3) 1
          P (M_at D m v) [VTCutSpec.copyAbove v] hP_nd
          (fun x hx => (List.mem_filter.mp hx).1)
          (hP_nd.filter _)
          (M_at_length_le_one D m v) (by omega) (by omega)
          (fun sp hsp => hwall_nonbridge sp (by intro x y heq; subst heq; simp at hsp)))
      have hR2 := flatMap_mul_length_le ((elems (VBrOnly D.forest Fm)).filter (fun v => decide (vPar D.forest Fm v = none))) _
        (2 ^ F) (1 * (2 ^ 2 * 2 ^ ((t + 3) + (t + 1)))) (fun v _ => by
        exact two_pow_mul_buildBucketVT_length_le D (t + 1) (2 - (N.length - (t + 1))) N.length (t + 3) 2
          P (M_br D m v) [VTCutSpec.copyAbove v] hP_nd
          (fun x hx => (List.mem_filter.mp hx).1)
          (hP_nd.filter _)
          (M_br_length_le_two D hbin m v) (by omega) (by omega)
          (fun sp hsp => hwall_nonbridge sp (by intro x y heq; subst heq; simp at hsp)))
      have hR1' := Nat.le_trans hR1 (Nat.mul_le_mul_right _ hRootFm_len)
      have hR2' := Nat.le_trans hR2 (Nat.mul_le_mul_right _ hRootBr_len)
      have h2t4 : (t + 3) + (t + 1) = 2 * t + 4 := by omega
      rw [h2t4] at hR1' hR2'
      omega
    next => simp only [List.length_nil, Nat.mul_zero, Nat.zero_le]
  -- Bucket 4: `cCB` ≤ `(4 * F) * 2^(4t + 3)`
  have hCB : 2 ^ F * (if N.length ≤ t + 4 then
      (vEdges D.forest Fm).flatMap (fun e =>
        buildBucketVT D (t + 1) (3 - (N.length - (t + 1))) P (M_edge D m e.1 e.2)
          [VTCutSpec.copyBelow e.1 e.2])
      else []).length ≤ (4 * F) * 2 ^ (4 * t + 3) := by
    split
    next hN =>
      have h1 := flatMap_mul_length_le (vEdges D.forest Fm) _ (2 ^ F)
        (1 * (2 ^ 3 * 2 ^ ((t + 4) + (t + 1)))) (fun e he => by
        exact two_pow_mul_buildBucketVT_length_le D (t + 1) (3 - (N.length - (t + 1))) N.length (t + 4) 3
          P (M_edge D m e.1 e.2) [VTCutSpec.copyBelow e.1 e.2] hP_nd
          (fun x hx => (List.mem_filter.mp hx).1)
          (hP_nd.filter _)
          (M_edge_length_le_three D hbin m (vPar_some (mem_vEdges.mp he).2).1) (by omega) (by omega)
          (fun sp hsp => hwall_nonbridge sp (by intro x y heq; subst heq; simp at hsp)))
      refine Nat.le_trans h1 ?_
      have h2 : 1 * (2 ^ 3 * 2 ^ ((t + 4) + (t + 1))) ≤ 2 * 2 ^ (4 * t + 3) := by
        have : (t + 4) + (t + 1) = 2 * t + 5 := by omega
        rw [this]; omega
      calc (vEdges D.forest Fm).length * (1 * (2 ^ 3 * 2 ^ ((t + 4) + (t + 1))))
          ≤ (2 * F) * (2 * 2 ^ (4 * t + 3)) := Nat.mul_le_mul hE_len h2
        _ = (4 * F) * 2 ^ (4 * t + 3) := by rw [← Nat.mul_assoc]; congr 1; omega
    next => simp only [List.length_nil, Nat.mul_zero, Nat.zero_le]
  -- Bucket 5: `cBrg` ≤ `(16 * F) * 2^(4t + 3)`
  have hBrg : 2 ^ F * (if N.length ≤ 2 * t + 3 then
      (vEdges D.forest Fm).flatMap (fun e =>
        buildBucketVT D (2 * t) (3 - (N.length - 2 * t)) P (M_edge D m e.1 e.2)
          [VTCutSpec.bridge e.1 e.2])
      else []).length ≤ (16 * F) * 2 ^ (4 * t + 3) := by
    split
    next hN =>
      have h1 := flatMap_mul_length_le (vEdges D.forest Fm) _ (2 ^ F)
        (1 * (2 ^ 3 * 2 ^ ((2 * t + 3) + 2 * t))) (fun e he => by
        exact two_pow_mul_buildBucketVT_length_le D (2 * t) (3 - (N.length - 2 * t)) N.length (2 * t + 3) 3
          P (M_edge D m e.1 e.2) [VTCutSpec.bridge e.1 e.2] hP_nd
          (fun x hx => (List.mem_filter.mp hx).1)
          (hP_nd.filter _)
          (M_edge_length_le_three D hbin m (vPar_some (mem_vEdges.mp he).2).1) (by omega) (by omega)
          (fun sp hsp => by
            simp only [List.mem_singleton] at hsp; subst hsp
            exact evalVTCut_bridge_wall_le_2t (by omega) D e.1 e.2))
      refine Nat.le_trans h1 ?_
      have h2t3 : (2 * t + 3) + 2 * t = 4 * t + 3 := by omega
      rw [h2t3]
      have h3 : (vEdges D.forest Fm).length * (1 * (2 ^ 3 * 2 ^ (4 * t + 3))) ≤
          (2 * F) * (8 * 2 ^ (4 * t + 3)) :=
        Nat.mul_le_mul hE_len (by simp)
      refine Nat.le_trans h3 ?_
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    next => simp only [List.length_nil, Nat.mul_zero, Nat.zero_le]
  -- Combine all 5 buckets: `(1 + 1 + 4 + 16) * F + 1 = 22 * F + 1 ≤ 88 * t + 67`
  have hsum :
      F * 2 ^ (4 * t + 3) + F * 2 ^ (4 * t + 3) + 1 * 2 ^ (4 * t + 3) +
      (4 * F) * 2 ^ (4 * t + 3) + (16 * F) * 2 ^ (4 * t + 3) ≤
      (88 * t + 67) * 2 ^ (4 * t + 3) := by
    have hlhs :
        F * 2 ^ (4 * t + 3) + F * 2 ^ (4 * t + 3) + 1 * 2 ^ (4 * t + 3) +
        (4 * F) * 2 ^ (4 * t + 3) + (16 * F) * 2 ^ (4 * t + 3) =
        (22 * F + 1) * 2 ^ (4 * t + 3) := by
      simp only [← Nat.add_mul]
      congr 1; omega
    rw [hlhs]
    exact Nat.mul_le_mul_right _ (by dsimp [F, P, N]; omega)
  dsimp only [F, P, N, Fm] at hBag hBr hRoot hCB hBrg hsum
  omega

end CandidateBounds

section AnchoringHelpers

private theorem subsample_addVerts_cb {n : Nat} (s S₀ : Sample n) (hsub : Subsample s S₀)
    (al : List (Fin n)) : Subsample s (addVerts s S₀ hsub al) :=
  ⟨fun y h => h.elim (hsub.1 y) And.right, fun y h => h.elim (hsub.2 y) And.right⟩

private theorem sampleHomes_mono_cb {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {s m : Sample n} (hsub : Subsample s m) :
    ∀ u, sampleHomes D m u → sampleHomes D s u := by
  intro u ⟨x, hx, hxu⟩
  exact ⟨x, hx.elim (fun hp => Or.inl (hsub.1 x hp)) (fun hn => Or.inr (hsub.2 x hn)), hxu⟩

private theorem activeSub_mono_cb {a : Nat} (F : ForestWitness a a) {S1 S2 : VertexSet a}
    (hsub : ∀ u, S1 u → S2 u) {v : Fin a} (h : ActiveSub F S1 v) : ActiveSub F S2 v :=
  let ⟨u, hu, huv⟩ := h; ⟨u, hsub u hu, huv⟩

private theorem vPar_none_of_sub_cb {a : Nat} (F : ForestWitness a a) {S1 S2 : VertexSet a}
    (hsub : ∀ u, S1 u → S2 u) {v : Fin a} (h : vPar F S2 v = none) :
    vPar F S1 v = none := by
  cases hp : vPar F S1 v with
  | none => rfl
  | some w =>
    have hw := vPar_some hp
    exact False.elim (vPar_none h w hw.1 (vTree_mono hsub _ hw.2.1))

private theorem vEdge_of_sub_cb {a : Nat} (F : ForestWitness a a) {S1 S2 : VertexSet a}
    (hsub : ∀ u, S1 u → S2 u) {pHi pLo : Fin a}
    (he : (pHi, pLo) ∈ vEdges F S2) (hHi : VTree F S1 pHi) (hLo : VTree F S1 pLo) :
    (pHi, pLo) ∈ vEdges F S1 := by
  have hv := mem_vEdges.mp he
  have hvp := vPar_some hv.2
  rw [mem_vEdges]
  refine ⟨hLo, ?_⟩
  rw [vPar_eq_some_iff]
  refine ⟨hvp.1, hHi, fun w h1 h2 hw1 => hvp.2.2 w h1 h2 (vTree_mono hsub _ hw1)⟩

open Classical in
private theorem addVerts_pos_neg_bounds_cb {n : Nat} {s S₀ : Sample n} (hsub : Subsample s S₀)
    {al : List (Fin n)} (hal_nd : al.Nodup)
    (hal_in : ∀ x ∈ al, (s.pos x ∨ s.neg x) ∧ ¬ (S₀.pos x ∨ S₀.neg x)) :
    (al.filter (fun x => decide (s.pos x))).length +
      (al.filter (fun x => decide (s.neg x))).length = al.length ∧
    (elems (addVerts s S₀ hsub al).pos).length =
      (elems S₀.pos).length + (al.filter (fun x => decide (s.pos x))).length ∧
    (elems (addVerts s S₀ hsub al).neg).length =
      (elems S₀.neg).length + (al.filter (fun x => decide (s.neg x))).length ∧
    sampleSize (addVerts s S₀ hsub al) =
      (elems (addVerts s S₀ hsub al).pos).length + (elems (addVerts s S₀ hsub al).neg).length := by
  classical
  let m := addVerts s S₀ hsub al
  let posAl := al.filter (fun x => decide (s.pos x))
  let negAl := al.filter (fun x => decide (s.neg x))
  change posAl.length + negAl.length = al.length ∧
    (elems m.pos).length = (elems S₀.pos).length + posAl.length ∧
    (elems m.neg).length = (elems S₀.neg).length + negAl.length ∧
    sampleSize m = (elems m.pos).length + (elems m.neg).length
  have hpart : posAl.length + negAl.length = al.length := by
    have hgen : ∀ l : List (Fin n), (∀ x ∈ l, s.pos x ∨ s.neg x) →
        (l.filter (fun x => decide (s.pos x))).length +
        (l.filter (fun x => decide (s.neg x))).length = l.length := by
      intro l hl
      induction l with
      | nil => simp
      | cons a xs ih =>
        have ha := hl a (List.mem_cons_self ..)
        have hxs := ih (fun z hz => hl z (List.mem_cons_of_mem a hz))
        rw [length_filter_cons_decide_cb s.pos a xs, length_filter_cons_decide_cb s.neg a xs, List.length_cons]
        rcases ha with hp | hn
        · have hnn : ¬ s.neg a := fun h => s.disjoint a ⟨hp, h⟩
          simp only [hp, hnn, ↓reduceIte]; omega
        · have hnp : ¬ s.pos a := fun h => s.disjoint a ⟨h, hn⟩
          simp only [hn, hnp, ↓reduceIte]; omega
    exact hgen al (fun x hx => (hal_in x hx).1)
  have hnd_append : ∀ {l1 l2 : List (Fin n)}, l1.Nodup → l2.Nodup →
      (∀ x, x ∈ l1 → x ∈ l2 → False) → (l1 ++ l2).Nodup := by
    intro l1 l2 h1 h2 hdisj
    induction l1 with
    | nil => simpa using h2
    | cons a xs ih =>
      obtain ⟨ha, hxs⟩ := List.nodup_cons.mp h1
      rw [List.cons_append, List.nodup_cons]
      refine ⟨fun hm => ?_, ih hxs (fun y hy => hdisj y (List.mem_cons_of_mem a hy))⟩
      rcases List.mem_append.mp hm with h | h
      · exact ha h
      · exact hdisj a (List.mem_cons_self ..) h
  have hpos_eq : (elems m.pos).length = (elems S₀.pos).length + posAl.length := by
    have hnd : (elems S₀.pos ++ posAl).Nodup :=
      hnd_append (nodup_elems S₀.pos) (hal_nd.filter _) (fun x h1 h2 =>
        (hal_in x (List.mem_filter.mp h2).1).2 (Or.inl ((mem_elems S₀.pos x).mp h1)))
    have h1 : (elems m.pos).length ≤ (elems S₀.pos ++ posAl).length :=
      nodup_length_le_of_subset_cb (nodup_elems m.pos) (fun x hx => by
        rw [List.mem_append]
        rcases (mem_elems m.pos x).mp hx with hS0 | ⟨hxal, hxp⟩
        · exact Or.inl ((mem_elems S₀.pos x).mpr hS0)
        · exact Or.inr (by simp [posAl, hxal, hxp]))
    have h2 : (elems S₀.pos ++ posAl).length ≤ (elems m.pos).length :=
      nodup_length_le_of_subset_cb hnd (fun x hx => by
        rw [mem_elems]
        rcases List.mem_append.mp hx with h1 | h2
        · exact Or.inl ((mem_elems S₀.pos x).mp h1)
        · simp only [posAl, List.mem_filter, decide_eq_true_eq] at h2
          exact Or.inr h2)
    rw [List.length_append] at h1 h2; omega
  have hneg_eq : (elems m.neg).length = (elems S₀.neg).length + negAl.length := by
    have hnd : (elems S₀.neg ++ negAl).Nodup :=
      hnd_append (nodup_elems S₀.neg) (hal_nd.filter _) (fun x h1 h2 =>
        (hal_in x (List.mem_filter.mp h2).1).2 (Or.inr ((mem_elems S₀.neg x).mp h1)))
    have h1 : (elems m.neg).length ≤ (elems S₀.neg ++ negAl).length :=
      nodup_length_le_of_subset_cb (nodup_elems m.neg) (fun x hx => by
        rw [List.mem_append]
        rcases (mem_elems m.neg x).mp hx with hS0 | ⟨hxal, hxn⟩
        · exact Or.inl ((mem_elems S₀.neg x).mpr hS0)
        · exact Or.inr (by simp [negAl, hxal, hxn]))
    have h2 : (elems S₀.neg ++ negAl).length ≤ (elems m.neg).length :=
      nodup_length_le_of_subset_cb hnd (fun x hx => by
        rw [mem_elems]
        rcases List.mem_append.mp hx with h1 | h2
        · exact Or.inl ((mem_elems S₀.neg x).mp h1)
        · simp only [negAl, List.mem_filter, decide_eq_true_eq] at h2
          exact Or.inr h2)
    rw [List.length_append] at h1 h2; omega
  have hsz_eq : sampleSize m = (elems m.pos).length + (elems m.neg).length := by
    have hnd : (elems m.pos ++ elems m.neg).Nodup :=
      hnd_append (nodup_elems m.pos) (nodup_elems m.neg) (fun x h1 h2 =>
        m.disjoint x ⟨(mem_elems m.pos x).mp h1, (mem_elems m.neg x).mp h2⟩)
    have h1 : sampleSize m ≤ (elems m.pos ++ elems m.neg).length :=
      nodup_length_le_of_subset_cb (nodup_elems (fun v => m.pos v ∨ m.neg v)) (fun x hx => by
        rw [List.mem_append]
        rcases (mem_elems _ x).mp hx with hp | hn
        · exact Or.inl ((mem_elems m.pos x).mpr hp)
        · exact Or.inr ((mem_elems m.neg x).mpr hn))
    have h2 : (elems m.pos ++ elems m.neg).length ≤ sampleSize m :=
      nodup_length_le_of_subset_cb hnd (fun x hx => by
        change x ∈ elems (fun v => m.pos v ∨ m.neg v)
        rw [mem_elems]
        rcases List.mem_append.mp hx with h1 | h2
        · exact Or.inl ((mem_elems m.pos x).mp h1)
        · exact Or.inr ((mem_elems m.neg x).mp h2))
    rw [List.length_append] at h1 h2; omega
  exact ⟨hpart, hpos_eq, hneg_eq, hsz_eq⟩

private theorem anchor_node_cb {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {s S₀ : Sample n} (hsub : Subsample s S₀)
    {v : Fin a} (hv : sampleHomes D s v) :
    ∃ al : List (Fin n), al.Nodup ∧ al.length ≤ 1 ∧
      (∀ x ∈ al, (s.pos x ∨ s.neg x) ∧ ¬ (S₀.pos x ∨ S₀.neg x) ∧ home D x = v) ∧
      (∀ x ∈ al, ∀ y, (S₀.pos y ∨ S₀.neg y) → home D y ≠ v) ∧
      sampleHomes D (addVerts s S₀ hsub al) v ∧
      (∀ x ∈ al, (addVerts s S₀ hsub al).pos x → x ∈ M_at D (addVerts s S₀ hsub al) v) := by
  classical
  by_cases h0 : sampleHomes D S₀ v
  · refine ⟨[], List.nodup_nil, by simp, (fun _ h => nomatch h), (fun _ h => nomatch h), ?_, (fun _ h => nomatch h)⟩
    obtain ⟨x, hx, hxv⟩ := h0
    exact ⟨x, hx.elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h)), hxv⟩
  · obtain ⟨a0, ha0_s, ha0_h⟩ := hv
    have ha0_not0 : ¬ (S₀.pos a0 ∨ S₀.neg a0) := fun h => h0 ⟨a0, h, ha0_h⟩
    refine ⟨[a0], (by simp), by simp, ?_, ?_, ?_, ?_⟩
    · intro x hx; simp at hx; subst hx; exact ⟨ha0_s, ha0_not0, ha0_h⟩
    · intro _ _ y hy hyv; exact h0 ⟨y, hy, hyv⟩
    · refine ⟨a0, ?_, ha0_h⟩
      rcases ha0_s with hp | hn
      · exact Or.inl (Or.inr ⟨List.mem_cons_self .., hp⟩)
      · exact Or.inr (Or.inr ⟨List.mem_cons_self .., hn⟩)
    · intro x hx hxp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      simp only [M_at, List.mem_filter, mem_elems, decide_eq_true_eq]
      refine ⟨hxp, ha0_h, ?_⟩
      intro y hy hyv
      rcases hy with (hS0 | ⟨hyal, _⟩) | (hS0 | ⟨hyal, _⟩)
      · exact False.elim (h0 ⟨y, Or.inl hS0, hyv⟩)
      · simp at hyal; exact hyal
      · exact False.elim (h0 ⟨y, Or.inr hS0, hyv⟩)
      · simp at hyal; exact hyal

private theorem anchor_branch_cb {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {s S₀ : Sample n} (hsub : Subsample s S₀)
    {v : Fin a} (hv : VBrOnly D.forest (sampleHomes D s) v) :
    ∃ al : List (Fin n), al.Nodup ∧ al.length ≤ 2 ∧
      (∀ x ∈ al, (s.pos x ∨ s.neg x) ∧ ¬ (S₀.pos x ∨ S₀.neg x) ∧ StrictAncestor D.forest v (home D x)) ∧
      VBrOnly D.forest (sampleHomes D (addVerts s S₀ hsub al)) v ∧
      (∀ x ∈ al, (addVerts s S₀ hsub al).pos x → x ∈ M_br D (addVerts s S₀ hsub al) v) ∧
      (∀ x ∈ al, ∃ q, ParentStep D.forest v q ∧ InSubtree D.forest q (home D x) ∧
        (∀ y, (S₀.pos y ∨ S₀.neg y) → ¬ InSubtree D.forest q (home D y)) ∧
        (∀ y ∈ al, InSubtree D.forest q (home D y) → y = x)) := by
  classical
  obtain ⟨⟨c1, c2, hc12, hp1, hp2, ⟨u1, ⟨a1, ha1_s, ha1_h⟩, hu1⟩, ⟨u2, ⟨a2, ha2_s, ha2_h⟩, hu2⟩⟩, hnotF⟩ := hv
  have ha1_in : InSubtree D.forest c1 (home D a1) := ha1_h.symm ▸ hu1
  have ha2_in : InSubtree D.forest c2 (home D a2) := ha2_h.symm ▸ hu2
  have ha1_str : StrictAncestor D.forest v (home D a1) := by
    rcases ha1_in with rfl | hs
    · exact StrictAncestor.parent hp1
    · exact StrictAncestor.trans (StrictAncestor.parent hp1) hs
  have ha2_str : StrictAncestor D.forest v (home D a2) := by
    rcases ha2_in with rfl | hs
    · exact StrictAncestor.parent hp2
    · exact StrictAncestor.trans (StrictAncestor.parent hp2) hs
  let al1 : List (Fin n) := if ActiveSub D.forest (sampleHomes D S₀) c1 then [] else [a1]
  let al2 : List (Fin n) := if ActiveSub D.forest (sampleHomes D S₀) c2 then [] else [a2]
  let al := al1 ++ al2
  have ha12_ne : a1 ≠ a2 := fun heq =>
    children_subtrees_disjoint hp1 hp2 hc12 ha1_in (heq ▸ ha2_in)
  have hal_nd : al.Nodup := by
    dsimp [al, al1, al2]
    split <;> split <;> simp [ha12_ne]
  have hal_len : al.length ≤ 2 := by
    dsimp [al, al1, al2]
    split <;> split <;> simp
  have hal_in_s : ∀ x ∈ al, (s.pos x ∨ s.neg x) ∧ ¬ (S₀.pos x ∨ S₀.neg x) ∧ StrictAncestor D.forest v (home D x) := by
    intro x hx
    rw [List.mem_append] at hx
    rcases hx with h1 | h2
    · dsimp [al1] at h1
      split at h1
      · nomatch h1
      · rename_i hnot1
        simp at h1; subst h1
        exact ⟨ha1_s, fun h => hnot1 ⟨home D x, ⟨x, h, rfl⟩, ha1_in⟩, ha1_str⟩
    · dsimp [al2] at h2
      split at h2
      · nomatch h2
      · rename_i hnot2
        simp at h2; subst h2
        exact ⟨ha2_s, fun h => hnot2 ⟨home D x, ⟨x, h, rfl⟩, ha2_in⟩, ha2_str⟩
  have hmem_m : ∀ {x : Fin n}, x ∈ al → s.pos x ∨ s.neg x →
      (addVerts s S₀ hsub al).pos x ∨ (addVerts s S₀ hsub al).neg x := by
    intro x hx hsx
    rcases hsx with hp | hn
    · exact Or.inl (Or.inr ⟨hx, hp⟩)
    · exact Or.inr (Or.inr ⟨hx, hn⟩)
  have hq_prop : ∀ x ∈ al, ∃ q, ParentStep D.forest v q ∧ InSubtree D.forest q (home D x) ∧
      (∀ y, (S₀.pos y ∨ S₀.neg y) → ¬ InSubtree D.forest q (home D y)) ∧
      (∀ y ∈ al, InSubtree D.forest q (home D y) → y = x) := by
    intro x hx
    rw [List.mem_append] at hx
    rcases hx with h1 | h2
    · dsimp [al1] at h1
      split at h1
      · nomatch h1
      · rename_i hnot1
        simp at h1; subst h1
        refine ⟨c1, hp1, ha1_in, fun y hy hy1 => hnot1 ⟨home D y, ⟨y, hy, rfl⟩, hy1⟩, ?_⟩
        intro y hy hy1
        rw [List.mem_append] at hy
        rcases hy with hy1' | hy2'
        · dsimp [al1] at hy1'; rw [if_neg hnot1] at hy1'; simp at hy1'; exact hy1'
        · dsimp [al2] at hy2'
          split at hy2'
          · nomatch hy2'
          · simp at hy2'; subst hy2'
            exact False.elim (children_subtrees_disjoint hp1 hp2 hc12 hy1 ha2_in)
    · dsimp [al2] at h2
      split at h2
      · nomatch h2
      · rename_i hnot2
        simp at h2; subst h2
        refine ⟨c2, hp2, ha2_in, fun y hy hy2 => hnot2 ⟨home D y, ⟨y, hy, rfl⟩, hy2⟩, ?_⟩
        intro y hy hy2
        rw [List.mem_append] at hy
        rcases hy with hy1' | hy2'
        · dsimp [al1] at hy1'
          split at hy1'
          · nomatch hy1'
          · simp at hy1'; subst hy1'
            exact False.elim (children_subtrees_disjoint hp1 hp2 hc12 ha1_in hy2)
        · dsimp [al2] at hy2'; rw [if_neg hnot2] at hy2'; simp at hy2'; exact hy2'
  have hMbr : ∀ x ∈ al, (addVerts s S₀ hsub al).pos x → x ∈ M_br D (addVerts s S₀ hsub al) v := by
    intro x hx hxp
    obtain ⟨q, hqp, hqx, hqS0, hqal⟩ := hq_prop x hx
    simp only [M_br, List.mem_filter, mem_elems, decide_eq_true_eq]
    refine ⟨hxp, q, hqp, hqx, ?_⟩
    intro y hy hyq
    rcases hy with (hS0 | ⟨hyal, _⟩) | (hS0 | ⟨hyal, _⟩)
    · exact False.elim (hqS0 y (Or.inl hS0) hyq)
    · exact hqal y hyal hyq
    · exact False.elim (hqS0 y (Or.inr hS0) hyq)
    · exact hqal y hyal hyq
  have hbr_m : VBrOnly D.forest (sampleHomes D (addVerts s S₀ hsub al)) v := by
    refine ⟨⟨c1, c2, hc12, hp1, hp2, ?_, ?_⟩,
      fun h => hnotF (sampleHomes_mono_cb D (subsample_addVerts_cb s S₀ hsub al) v h)⟩
    · by_cases h1 : ActiveSub D.forest (sampleHomes D S₀) c1
      · obtain ⟨w, ⟨y, hy, hyw⟩, hcw⟩ := h1
        exact ⟨w, ⟨y, hy.elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h)), hyw⟩, hcw⟩
      · have ha1_mem : a1 ∈ al := List.mem_append.mpr (Or.inl (by dsimp [al1]; rw [if_neg h1]; exact List.mem_cons_self ..))
        exact ⟨home D a1, ⟨a1, hmem_m ha1_mem ha1_s, rfl⟩, ha1_in⟩
    · by_cases h2 : ActiveSub D.forest (sampleHomes D S₀) c2
      · obtain ⟨w, ⟨y, hy, hyw⟩, hcw⟩ := h2
        exact ⟨w, ⟨y, hy.elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h)), hyw⟩, hcw⟩
      · have ha2_mem : a2 ∈ al := List.mem_append.mpr (Or.inr (by dsimp [al2]; rw [if_neg h2]; exact List.mem_cons_self ..))
        exact ⟨home D a2, ⟨a2, hmem_m ha2_mem ha2_s, rfl⟩, ha2_in⟩
  exact ⟨al, hal_nd, hal_len, hal_in_s, hbr_m, hMbr, hq_prop⟩

private theorem anchor_edge_cb {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {s S₀ : Sample n} (hsub : Subsample s S₀)
    {pHi pLo : Fin a} (he : (pHi, pLo) ∈ vEdges D.forest (sampleHomes D s)) :
    ∃ al : List (Fin n), al.Nodup ∧ al.length ≤ 3 ∧
      (∀ x ∈ al, (s.pos x ∨ s.neg x) ∧ ¬ (S₀.pos x ∨ S₀.neg x)) ∧
      (pHi, pLo) ∈ vEdges D.forest (sampleHomes D (addVerts s S₀ hsub al)) ∧
      (∀ x ∈ al, (addVerts s S₀ hsub al).pos x → x ∈ M_edge D (addVerts s S₀ hsub al) pHi pLo) := by
  classical
  let Fs := sampleHomes D s
  obtain ⟨hpLo_V, hpLo_par⟩ := mem_vEdges.mp he
  obtain ⟨hstr, hpHi_V, _⟩ := vPar_some hpLo_par
  let qHi := stepToward D.forest pHi pLo
  obtain ⟨hqHi_p, hqHi_lo⟩ := stepToward_spec hstr
  have hstep1 : ∃ alLo : List (Fin n), alLo.Nodup ∧ alLo.length ≤ 2 ∧
      (∀ x ∈ alLo, (s.pos x ∨ s.neg x) ∧ ¬ (S₀.pos x ∨ S₀.neg x) ∧ InSubtree D.forest pLo (home D x)) ∧
      VTree D.forest (sampleHomes D (addVerts s S₀ hsub alLo)) pLo ∧
      (∀ (alHi : List (Fin n)), (∀ z ∈ alHi, ¬ InSubtree D.forest pLo (home D z)) →
        let m := addVerts s S₀ hsub (alLo ++ alHi)
        ∀ x ∈ alLo, m.pos x → x ∈ M_edge D m pHi pLo) := by
    by_cases hFlo : Fs pLo
    · obtain ⟨alLo, hnd, hlen, hins, hnoS0, hFm, _⟩ := anchor_node_cb D hsub hFlo
      refine ⟨alLo, hnd, by omega,
        fun x hx => ⟨(hins x hx).1, (hins x hx).2.1, (hins x hx).2.2 ▸ inSubtree_refl _ _⟩,
        Or.inl hFm, ?_⟩
      intro alHi hhi_out m x hx hxp
      have hxh : home D x = pLo := (hins x hx).2.2
      have hFm_lo : sampleHomes D m pLo := ⟨x, Or.inl hxp, hxh⟩
      simp only [M_edge, List.mem_filter, mem_elems, decide_eq_true_eq]
      refine ⟨hxp, Or.inl ?_⟩
      rw [if_pos hFm_lo]
      simp only [M_at, List.mem_filter, mem_elems, decide_eq_true_eq]
      refine ⟨hxp, hxh, ?_⟩
      intro y hy hyv
      rcases hy with (hS0 | ⟨hyal, _⟩) | (hS0 | ⟨hyal, _⟩)
      · exact False.elim (hnoS0 x hx y (Or.inl hS0) hyv)
      · rcases List.mem_append.mp hyal with h1 | h2
        · cases hall : alLo with
          | nil => rw [hall] at hx; nomatch hx
          | cons a0 tl =>
            cases tl with
            | nil => rw [hall] at hx h1; simp at hx h1; rw [hx, h1]
            | cons _ _ => rw [hall] at hlen; simp at hlen
        · exact False.elim (hhi_out y h2 (hyv ▸ inSubtree_refl _ _))
      · exact False.elim (hnoS0 x hx y (Or.inr hS0) hyv)
      · rcases List.mem_append.mp hyal with h1 | h2
        · cases hall : alLo with
          | nil => rw [hall] at hx; nomatch hx
          | cons a0 tl =>
            cases tl with
            | nil => rw [hall] at hx h1; simp at hx h1; rw [hx, h1]
            | cons _ _ => rw [hall] at hlen; simp at hlen
        · exact False.elim (hhi_out y h2 (hyv ▸ inSubtree_refl _ _))
    · have hBrLo : VBrOnly D.forest Fs pLo := ⟨hpLo_V.resolve_left hFlo, hFlo⟩
      obtain ⟨alLo, hnd, hlen, hins, hFm, _, hq_prop⟩ := anchor_branch_cb D hsub hBrLo
      refine ⟨alLo, hnd, hlen,
        fun x hx => ⟨(hins x hx).1, (hins x hx).2.1, Or.inr (hins x hx).2.2⟩,
        Or.inr hFm.1, ?_⟩
      intro alHi hhi_out m x hx hxp
      have hnotFm_lo : ¬ sampleHomes D m pLo := fun h =>
        hFlo (sampleHomes_mono_cb D (subsample_addVerts_cb s S₀ hsub (alLo ++ alHi)) pLo h)
      obtain ⟨q, hqp, hqx, hqS0, hqal⟩ := hq_prop x hx
      simp only [M_edge, List.mem_filter, mem_elems, decide_eq_true_eq]
      refine ⟨hxp, Or.inl ?_⟩
      rw [if_neg hnotFm_lo]
      simp only [M_br, List.mem_filter, mem_elems, decide_eq_true_eq]
      refine ⟨hxp, q, hqp, hqx, ?_⟩
      intro y hy hyq
      have hy_lo : InSubtree D.forest pLo (home D y) := inSubtree_trans (inSubtree_of_parent hqp) hyq
      rcases hy with (hS0 | ⟨hyal, _⟩) | (hS0 | ⟨hyal, _⟩)
      · exact False.elim (hqS0 y (Or.inl hS0) hyq)
      · rcases List.mem_append.mp hyal with h1 | h2
        · exact hqal y h1 hyq
        · exact False.elim (hhi_out y h2 hy_lo)
      · exact False.elim (hqS0 y (Or.inr hS0) hyq)
      · rcases List.mem_append.mp hyal with h1 | h2
        · exact hqal y h1 hyq
        · exact False.elim (hhi_out y h2 hy_lo)
  obtain ⟨alLo, hndLo, hlenLo, hinsLo, hVLo, hlo_props⟩ := hstep1
  have hstep2 : ∃ alHi : List (Fin n), alHi.Nodup ∧ alHi.length ≤ 1 ∧
      (∀ z ∈ alHi, (s.pos z ∨ s.neg z) ∧ ¬ (S₀.pos z ∨ S₀.neg z) ∧ ¬ InSubtree D.forest qHi (home D z)) ∧
      VTree D.forest (sampleHomes D (addVerts s S₀ hsub (alLo ++ alHi))) pHi ∧
      (∀ z ∈ alHi, (addVerts s S₀ hsub (alLo ++ alHi)).pos z →
        z ∈ M_edge D (addVerts s S₀ hsub (alLo ++ alHi)) pHi pLo) := by
    by_cases hFhi : Fs pHi
    · by_cases h0 : sampleHomes D S₀ pHi
      · refine ⟨[], List.nodup_nil, by simp, (fun _ h => nomatch h), ?_, (fun _ h => nomatch h)⟩
        obtain ⟨y, hy, hyh⟩ := h0
        exact Or.inl ⟨y, hy.elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h)), hyh⟩
      · obtain ⟨aHi, haHi_s, haHi_h⟩ := hFhi
        have haHi_not0 : ¬ (S₀.pos aHi ∨ S₀.neg aHi) := fun h => h0 ⟨aHi, h, haHi_h⟩
        have haHi_notq : ¬ InSubtree D.forest qHi (home D aHi) := by
          intro hq
          have h1 := D.forest.parent_depth pHi qHi hqHi_p
          have h2 := inSubtree_depth_le hq
          rw [haHi_h] at h2; omega
        refine ⟨[aHi], (by simp), by simp, ?_, ?_, ?_⟩
        · intro z hz; simp at hz; subst hz; exact ⟨haHi_s, haHi_not0, haHi_notq⟩
        · refine Or.inl ⟨aHi, ?_, haHi_h⟩
          have hmem : aHi ∈ alLo ++ [aHi] := List.mem_append.mpr (Or.inr (List.mem_cons_self ..))
          rcases haHi_s with hp | hn
          · exact Or.inl (Or.inr ⟨hmem, hp⟩)
          · exact Or.inr (Or.inr ⟨hmem, hn⟩)
        · intro z hz hzp
          have hz_eq : z = aHi := by simpa using hz
          subst hz_eq
          have hFm_hi : sampleHomes D (addVerts s S₀ hsub (alLo ++ [z])) pHi :=
            ⟨z, Or.inl hzp, haHi_h⟩
          simp only [M_edge, List.mem_filter, mem_elems, decide_eq_true_eq]
          refine ⟨hzp, Or.inr ?_⟩
          rw [if_pos hFm_hi]
          simp only [M_at, List.mem_filter, mem_elems, decide_eq_true_eq]
          refine ⟨hzp, haHi_h, ?_⟩
          intro y hy hyh
          rcases hy with (hS0 | ⟨hyal, _⟩) | (hS0 | ⟨hyal, _⟩)
          · exact False.elim (h0 ⟨y, Or.inl hS0, hyh⟩)
          · rcases List.mem_append.mp hyal with h1 | h2
            · have hyl := (hinsLo y h1).2.2
              have h1d := strictAncestor_depth_lt hstr
              have h2d := inSubtree_depth_le hyl
              rw [hyh] at h2d; omega
            · simp at h2; exact h2
          · exact False.elim (h0 ⟨y, Or.inr hS0, hyh⟩)
          · rcases List.mem_append.mp hyal with h1 | h2
            · have hyl := (hinsLo y h1).2.2
              have h1d := strictAncestor_depth_lt hstr
              have h2d := inSubtree_depth_le hyl
              rw [hyh] at h2d; omega
            · simp at h2; exact h2
    · have hBrHi : IsBranch D.forest Fs pHi := hpHi_V.resolve_left hFhi
      obtain ⟨c1, c2, hc12, hp1, hp2, ha1, ha2⟩ := hBrHi
      have hex_other : ∃ q', q' ≠ qHi ∧ ParentStep D.forest pHi q' ∧ ActiveSub D.forest Fs q' := by
        by_cases h1 : c1 = qHi
        · exact ⟨c2, fun h2 => hc12 (h1.trans h2.symm), hp2, ha2⟩
        · exact ⟨c1, h1, hp1, ha1⟩
      obtain ⟨q', hq'ne, hq'p, ⟨u', ⟨aHi, haHi_s, haHi_h⟩, hu'⟩⟩ := hex_other
      have haHi_in : InSubtree D.forest q' (home D aHi) := haHi_h.symm ▸ hu'
      have haHi_notq : ¬ InSubtree D.forest qHi (home D aHi) := fun hq =>
        children_subtrees_disjoint hq'p hqHi_p hq'ne haHi_in hq
      have hact_qHi : ∀ (m : Sample n), VTree D.forest (sampleHomes D m) pLo →
          ActiveSub D.forest (sampleHomes D m) qHi := by
        intro m hVm
        obtain ⟨w, hw, hlow⟩ := vTree_activeSub hVm
        exact ⟨w, hw, inSubtree_trans hqHi_lo hlow⟩
      have hVLo_sub : ∀ (alHi : List (Fin n)),
          VTree D.forest (sampleHomes D (addVerts s S₀ hsub (alLo ++ alHi))) pLo := by
        intro alHi
        refine vTree_mono (fun u ⟨y, hy, hyu⟩ => ⟨y, ?_, hyu⟩) _ hVLo
        rcases hy with (h1 | ⟨h1, h2⟩) | (h1 | ⟨h1, h2⟩)
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr ⟨List.mem_append.mpr (Or.inl h1), h2⟩)
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr ⟨List.mem_append.mpr (Or.inl h1), h2⟩)
      by_cases h0 : ActiveSub D.forest (sampleHomes D S₀) q'
      · refine ⟨[], List.nodup_nil, by simp, (fun _ h => nomatch h), ?_, (fun _ h => nomatch h)⟩
        obtain ⟨w, ⟨y, hy, hyw⟩, hqw⟩ := h0
        have ha_q' : ActiveSub D.forest (sampleHomes D (addVerts s S₀ hsub (alLo ++ []))) q' :=
          ⟨w, ⟨y, hy.elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h)), hyw⟩, hqw⟩
        exact Or.inr ⟨qHi, q', Ne.symm hq'ne, hqHi_p, hq'p, hact_qHi _ (hVLo_sub []), ha_q'⟩
      · have haHi_not0 : ¬ (S₀.pos aHi ∨ S₀.neg aHi) := fun h => h0 ⟨home D aHi, ⟨aHi, h, rfl⟩, haHi_in⟩
        refine ⟨[aHi], (by simp), by simp, ?_, ?_, ?_⟩
        · intro z hz; simp at hz; subst hz; exact ⟨haHi_s, haHi_not0, haHi_notq⟩
        · have hmem : aHi ∈ alLo ++ [aHi] := List.mem_append.mpr (Or.inr (List.mem_cons_self ..))
          have ha_q' : ActiveSub D.forest (sampleHomes D (addVerts s S₀ hsub (alLo ++ [aHi]))) q' := by
            refine ⟨home D aHi, ⟨aHi, ?_, rfl⟩, haHi_in⟩
            rcases haHi_s with hp | hn
            · exact Or.inl (Or.inr ⟨hmem, hp⟩)
            · exact Or.inr (Or.inr ⟨hmem, hn⟩)
          exact Or.inr ⟨qHi, q', Ne.symm hq'ne, hqHi_p, hq'p, hact_qHi _ (hVLo_sub [aHi]), ha_q'⟩
        · intro z hz hzp
          have hz_eq : z = aHi := by simpa using hz
          subst hz_eq
          have hnotFm_hi : ¬ sampleHomes D (addVerts s S₀ hsub (alLo ++ [z])) pHi := fun h =>
            hFhi (sampleHomes_mono_cb D (subsample_addVerts_cb s S₀ hsub (alLo ++ [z])) pHi h)
          simp only [M_edge, List.mem_filter, mem_elems, decide_eq_true_eq]
          refine ⟨hzp, Or.inr ?_⟩
          rw [if_neg hnotFm_hi]
          simp only [M_other, List.mem_filter, mem_elems, decide_eq_true_eq]
          refine ⟨hzp, q', hq'ne, hq'p, haHi_in, ?_⟩
          intro y hy hyq'
          rcases hy with (hS0 | ⟨hyal, _⟩) | (hS0 | ⟨hyal, _⟩)
          · exact False.elim (h0 ⟨home D y, ⟨y, Or.inl hS0, rfl⟩, hyq'⟩)
          · rcases List.mem_append.mp hyal with h1 | h2
            · have hyqHi : InSubtree D.forest qHi (home D y) := inSubtree_trans hqHi_lo (hinsLo y h1).2.2
              exact False.elim (children_subtrees_disjoint hq'p hqHi_p hq'ne hyq' hyqHi)
            · simp at h2; exact h2
          · exact False.elim (h0 ⟨home D y, ⟨y, Or.inr hS0, rfl⟩, hyq'⟩)
          · rcases List.mem_append.mp hyal with h1 | h2
            · have hyqHi : InSubtree D.forest qHi (home D y) := inSubtree_trans hqHi_lo (hinsLo y h1).2.2
              exact False.elim (children_subtrees_disjoint hq'p hqHi_p hq'ne hyq' hyqHi)
            · simp at h2; exact h2
  obtain ⟨alHi, hndHi, hlenHi, hinsHi, hVHi, hhi_props⟩ := hstep2
  have hhi_not_lo : ∀ z ∈ alHi, ¬ InSubtree D.forest pLo (home D z) := fun z hz hlo =>
    (hinsHi z hz).2.2 (inSubtree_trans hqHi_lo hlo)
  let al := alLo ++ alHi
  have hal_nd : al.Nodup := by
    have hdisj : ∀ x, x ∈ alLo → x ∈ alHi → False := fun x h1 h2 =>
      hhi_not_lo x h2 (hinsLo x h1).2.2
    exact List.nodup_append.mpr ⟨hndLo, hndHi, fun x hx y hy heq => hdisj x hx (heq ▸ hy)⟩
  have hal_len : al.length ≤ 3 := by simp [al]; omega
  have hal_in_s : ∀ x ∈ al, (s.pos x ∨ s.neg x) ∧ ¬ (S₀.pos x ∨ S₀.neg x) := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact ⟨(hinsLo x h1).1, (hinsLo x h1).2.1⟩
    · exact ⟨(hinsHi x h2).1, (hinsHi x h2).2.1⟩
  have hVLo_al : VTree D.forest (sampleHomes D (addVerts s S₀ hsub al)) pLo := by
    refine vTree_mono (fun u ⟨y, hy, hyu⟩ => ⟨y, ?_, hyu⟩) _ hVLo
    rcases hy with (h1 | ⟨h1, h2⟩) | (h1 | ⟨h1, h2⟩)
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr ⟨List.mem_append.mpr (Or.inl h1), h2⟩)
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨List.mem_append.mpr (Or.inl h1), h2⟩)
  have hedge_m : (pHi, pLo) ∈ vEdges D.forest (sampleHomes D (addVerts s S₀ hsub al)) :=
    vEdge_of_sub_cb D.forest (sampleHomes_mono_cb D (subsample_addVerts_cb s S₀ hsub al)) he hVHi hVLo_al
  refine ⟨al, hal_nd, hal_len, hal_in_s, hedge_m, ?_⟩
  intro x hx hxp
  rcases List.mem_append.mp hx with h1 | h2
  · exact hlo_props alHi hhi_not_lo x h1 hxp
  · exact hhi_props x h2 hxp

end AnchoringHelpers

section MainTheorems

private structure OriginComb {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) where
  small : Sample n
  cfg : CandVT a n
  mem : cfg ∈ buildCandsComb D small
  c : Fin n
  r : Int
  left : match cfg with
    | .normal sp _ _ => (evalVTCut D sp).left c
    | .tight _ _ _ _ _ => False
  inner : match cfg with
    | .normal sp uList oList =>
        Subset (core (evalVTCut D sp) (fun z => z ∈ oList) (fun y => y ∈ uList)) (Ball G c r)
    | .tight _ _ _ _ _ => False
  avoid : ∀ y, small.neg y → ¬ Ball G c r y

/-- Asymptotic `4t + O(log t)` combined-budget proper graph-ball compression for all `t ≥ 2`:
    exact budget `4 * t + 3 + Nat.log2 (88 * t + 67)`. -/
theorem combined_proper_compression_asymptotic_4t {n t : Nat} (ht : 2 ≤ t) (hn : 1 ≤ n)
    (G : Graph n) (tw : TreewidthAtMost G t) :
    HasCombinedProperCompression G (4 * t + 3 + Nat.log2 (88 * t + 67)) := by
  classical
  let base : Fin n := ⟨0, hn⟩
  let B : Nat := 4 * t + 3 + Nat.log2 (88 * t + 67)
  obtain ⟨a₀, ⟨D₀⟩⟩ := tw
  obtain ⟨a, D, hbin⟩ := exists_binary_tree_decomposition D₀
  let msgFn (p : OriginComb D) : Msg n :=
    (p.small, varWord ((buildCandsComb D p.small).idxOf p.cfg))
  apply of_fibers_combined base msgFn (fun p => Ball G p.c p.r) (fun _ => ⟨_, _, fun _ => Iff.rfl⟩)
  intro s ⟨BallS, ⟨c, r, hBallS⟩, hb⟩ ⟨x₀, hx₀⟩
  have hB_eq : BallS = Ball G c r := funext fun y => propext (hBallS y)
  subst hB_eq
  let Fs := sampleHomes D s
  have hFs_ne : ∃ u, Fs u := ⟨home D x₀, x₀, Or.inl hx₀, rfl⟩
  -- Helper: assemble a normal `OriginComb` and prove total budget `≤ B`
  have mk_normal : ∀ (sp : VTCutSpec a) (cap maxAl : Nat)
      (hcap_le : setCard (evalVTCut D sp).wall ≤ cap)
      (hleft : (evalVTCut D sp).left c)
      (hright : ∀ y, (s.pos y ∨ s.neg y) → (evalVTCut D sp).right y)
      (hbuild : ∀ (U V : VertexSet n) (hU : Subset U s.pos) (hV : Subset V s.neg)
          (hU_pos : 1 ≤ (elems U).length) (hU_cap : (elems U).length ≤ cap)
          (hV_cap : (elems V).length ≤ cap),
        let S₀ : Sample n := ⟨U, V, fun y ⟨hp, hn⟩ => s.disjoint y ⟨hU y hp, hV y hn⟩⟩
        let hsub0 : Subsample s S₀ := ⟨hU, hV⟩
        ∃ al : List (Fin n), al.Nodup ∧ al.length ≤ maxAl ∧
          (∀ x ∈ al, (s.pos x ∨ s.neg x) ∧ ¬ (S₀.pos x ∨ S₀.neg x)) ∧
          let m := addVerts s S₀ hsub0 al
          (elems m.pos).length + (elems m.neg).length ≤ 4 * t + 3 ∧
          ∀ (oList : List (Fin n)),
            oList ∈ choices (hitFibers (evalVTCut D sp) U) →
            let uList := (elems m.pos).filter (fun v => decide (v ∉ (al.filter fun x => decide (s.pos x))))
            CandVT.normal sp uList oList ∈ buildCandsComb D m),
      ∃ p : OriginComb D, (∃ x, supp (msgFn p).1 x) ∧ Subsample s (msgFn p).1 ∧
        sampleSize (msgFn p).1 + (msgFn p).2.length ≤ B ∧
        ∀ q, msgFn q = msgFn p → Realizes (Ball G q.c q.r) s := by
    intro sp cap maxAl hcap_le hleft hright hbuild
    let S_cut := evalVTCut D sp
    obtain ⟨O, f, oList, _, hfp, hlower, hupper, hU_card, hO_eq, hO_mem⟩ :=
      positive_fibers (S := S_cut) hb hleft (fun y hp => hright y (Or.inl hp))
    obtain ⟨g, hgn, hclose⟩ := negatives S_cut s c
    let U : VertexSet n := fun x => ∃ z, O z ∧ f z = x
    let V : VertexSet n := fun x => ∃ z, Needs S_cut s z ∧ g z = x
    have hU : Subset U s.pos := by rintro _ ⟨z, hz, rfl⟩; exact hfp z hz
    have hV : Subset V s.neg := by rintro _ ⟨z, hz, rfl⟩; exact hgn z hz
    have hU_pos : 1 ≤ (elems U).length := by
      obtain ⟨z₀, hz₀, _⟩ := hlower x₀ hx₀
      have hmem : f z₀ ∈ elems U := (mem_elems U _).mpr ⟨z₀, hz₀, rfl⟩
      cases heu : elems U with
      | nil => rw [heu] at hmem; nomatch hmem
      | cons _ _ => simp
    have hU_cap : (elems U).length ≤ cap := Nat.le_trans hU_card hcap_le
    have hV_cap : (elems V).length ≤ cap := by
      have hc : (elems V).length ≤ ((elems S_cut.wall).map g).length :=
        nodup_length_le_of_subset_cb (nodup_elems V) (fun y hy => by
          obtain ⟨z, ⟨k, p', _, hit⟩, rfl⟩ := (mem_elems V y).mp hy
          exact List.mem_map.mpr ⟨z, (mem_elems _ _).mpr hit.1, rfl⟩)
      rw [List.length_map] at hc
      exact Nat.le_trans hc hcap_le
    let S₀ : Sample n := ⟨U, V, fun y ⟨hp, hn⟩ => s.disjoint y ⟨hU y hp, hV y hn⟩⟩
    let hsub0 : Subsample s S₀ := ⟨hU, hV⟩
    obtain ⟨al, hal_nd, _, hal_in, hszT, hcfg_mem⟩ :=
      hbuild U V hU hV hU_pos hU_cap hV_cap
    let m := addVerts s S₀ hsub0 al
    have ⟨_, hpos_eq, _, hsz_eq⟩ := addVerts_pos_neg_bounds_cb hsub0 hal_nd hal_in
    dsimp only [S₀] at hpos_eq
    change (elems m.pos).length = (elems U).length + (al.filter (fun x => decide (s.pos x))).length at hpos_eq
    change sampleSize m = (elems m.pos).length + (elems m.neg).length at hsz_eq
    let posAl := al.filter (fun x => decide (s.pos x))
    let uList := (elems m.pos).filter (fun v => decide (v ∉ posAl))
    have huList_iff : ∀ v, v ∈ uList ↔ U v := by
      intro v
      simp only [uList, posAl, m, addVerts, S₀, List.mem_filter, mem_elems, decide_eq_true_eq]
      constructor
      · rintro ⟨hU' | ⟨hval, hsp⟩, hnot⟩
        · exact hU'
        · exact False.elim (hnot ⟨hval, hsp⟩)
      · intro hUv
        exact ⟨Or.inl hUv, fun ⟨hval, _⟩ => (hal_in v hval).2 (Or.inl hUv)⟩
    have hU_fun_eq : (fun v => v ∈ uList) = U := funext fun v => propext (huList_iff v)
    have hO_fun_eq : (fun z => z ∈ oList) = O := hO_eq.symm
    have hpos1 : 1 ≤ (elems m.pos).length := by omega
    have hm_ne : ∃ x, supp m x := by
      cases hp : elems m.pos with
      | nil => rw [hp] at hpos1; simp at hpos1
      | cons x _ => exact ⟨x, Or.inl ((mem_elems m.pos x).mp (hp ▸ List.mem_cons_self ..))⟩
    let cfg := CandVT.normal sp uList oList
    have hcfg_in : cfg ∈ buildCandsComb D m := hcfg_mem oList hO_mem
    change (elems m.pos).length + (elems m.neg).length ≤ 4 * t + 3 at hszT
    let orig : OriginComb D :=
      ⟨m, cfg, hcfg_in, c, r, hleft,
       by dsimp [cfg]; simpa only [hO_fun_eq, hU_fun_eq] using hupper,
       fun y hz => hb.2 y ((subsample_addVerts_cb s S₀ hsub0 al).2 y hz)⟩
    -- Combined budget bound via `two_pow_mul_buildCandsComb_length_le` + `varWord_combined_bound`
    have htot_bound : sampleSize m + (varWord ((buildCandsComb D m).idxOf cfg)).length ≤ B := by
      have hmul := two_pow_mul_buildCandsComb_length_le ht D hbin m hpos1 hszT
      have hpoly_lt : 88 * t + 67 < 2 ^ (Nat.log2 (88 * t + 67) + 1) :=
        lt_two_pow_log2_succ (by omega)
      have hprod_lt : (88 * t + 67) * 2 ^ (4 * t + 3) < 2 ^ (B + 1) := by
        have hpow_eq : 2 ^ (B + 1) = 2 ^ (Nat.log2 (88 * t + 67) + 1) * 2 ^ (4 * t + 3) := by
          rw [← Nat.pow_add]; congr 1; dsimp [B]; omega
        rw [hpow_eq]
        exact Nat.mul_lt_mul_of_pos_right hpoly_lt (Nat.pow_pos (by omega))
      have hM_lt : 2 ^ (sampleSize m) * (buildCandsComb D m).length < 2 ^ (B + 1) := by
        rw [hsz_eq]
        exact Nat.lt_of_le_of_lt hmul hprod_lt
      have hidx_lt : (buildCandsComb D m).idxOf cfg < (buildCandsComb D m).length :=
        List.idxOf_lt_length_iff.mpr hcfg_in
      have hs_le : sampleSize m ≤ B := by rw [hsz_eq]; dsimp [B]; omega
      exact varWord_combined_bound hs_le hM_lt hidx_lt
    refine ⟨orig, hm_ne, subsample_addVerts_cb s S₀ hsub0 al, htot_bound, ?_⟩
    intro orig' heq_msg
    obtain ⟨heq_m, heq_bits⟩ := Prod.mk.inj heq_msg
    change orig'.small = m at heq_m
    cases orig' with
    | mk small' cfg' mem' c' r' left' inner' avoid' =>
      dsimp [msgFn, orig] at heq_m heq_bits
      subst heq_m
      have hidx_eq : (buildCandsComb D m).idxOf cfg' = (buildCandsComb D m).idxOf cfg :=
        varWord_inj heq_bits
      have hcfg_eq : cfg' = cfg := idxOf_inj mem' hcfg_in hidx_eq
      subst hcfg_eq
      dsimp [cfg] at left' inner' avoid' ⊢
      rw [hO_fun_eq, hU_fun_eq] at inner'
      refine ⟨fun y hy => inner' y (hlower y hy),
              excludes left' (fun y hz => hright y (Or.inr hz)) ?_ avoid'⟩
      intro z k y hy hit
      exact ⟨g z, Or.inl ⟨z, ⟨k, y, hy, hit⟩, rfl⟩, hclose z k y hy hit⟩
  -- Helper: membership in `buildBucketVT` when `posAl ⊆ posCands`
  have hmem_bucket : ∀ (cap jMax : Nat) (m : Sample n) (U : VertexSet n)
      (al : List (Fin n)) (posCands : List (Fin n)) (specs : List (VTCutSpec a))
      (sp : VTCutSpec a) (oList : List (Fin n)),
      sp ∈ specs →
      (∀ x ∈ al, (s.pos x ∨ s.neg x) ∧ ¬ U x) →
      (∀ v, v ∈ elems m.pos ↔ U v ∨ (v ∈ al ∧ s.pos v)) →
      let posAl := al.filter (fun x => decide (s.pos x))
      posAl.length ≤ jMax →
      1 ≤ (elems U).length → (elems U).length ≤ cap →
      (∀ x ∈ posAl, x ∈ posCands) →
      posCands ⊆ elems m.pos →
      posCands.Nodup →
      oList ∈ choices (hitFibers (evalVTCut D sp) U) →
      CandVT.normal sp ((elems m.pos).filter (fun v => decide (v ∉ posAl))) oList ∈
        buildBucketVT D cap jMax (elems m.pos) posCands specs := by
    intro cap jMax m U al posCands specs sp oList hsp hal_notU hmpos posAl
      hjMax hU1 hUcap hposAl_sub hpc_sub hpc_nd hoList
    let outSub := posCands.filter (fun v => decide (v ∈ posAl))
    have hout_iff : ∀ v, v ∈ outSub ↔ v ∈ posAl := by
      intro v; simp only [outSub, List.mem_filter, decide_eq_true_eq]
      exact ⟨And.right, fun h => ⟨hposAl_sub v h, h⟩⟩
    have huList_eq : (elems m.pos).filter (fun v => decide (v ∉ outSub)) =
        (elems m.pos).filter (fun v => decide (v ∉ posAl)) := by
      congr 1; funext v; simp [hout_iff v]
    have hu_iff : ∀ v, v ∈ (elems m.pos).filter (fun v => decide (v ∉ posAl)) ↔ U v := by
      intro v
      simp only [List.mem_filter, decide_eq_true_eq, hmpos v, posAl]
      constructor
      · rintro ⟨hU | ⟨hal, hsp⟩, hnot⟩
        · exact hU
        · exact False.elim (hnot ⟨hal, hsp⟩)
      · intro hU
        exact ⟨Or.inl hU, fun ⟨hal, _⟩ => (hal_notU v hal).2 hU⟩
    have hU_fun_eq : (fun v => v ∈ (elems m.pos).filter (fun v => decide (v ∉ outSub))) = U := by
      rw [huList_eq]; exact funext fun v => propext (hu_iff v)
    have hout_nd : outSub.Nodup := hpc_nd.filter _
    have hout_subP : outSub ⊆ elems m.pos := fun v hv => hpc_sub (List.mem_filter.mp hv).1
    have hout_le_pc : outSub.length ≤ posCands.length := List.length_filter_le _ _
    have hout_le_j : outSub.length ≤ jMax := by
      have h1 : outSub.length ≤ posAl.length :=
        nodup_length_le_of_subset_cb hout_nd (fun v hv => (hout_iff v).mp hv)
      omega
    have hu_len_eq : ((elems m.pos).filter (fun v => decide (v ∉ outSub))).length = (elems U).length := by
      have h1 : ((elems m.pos).filter (fun v => decide (v ∉ outSub))).length ≤ (elems U).length :=
        nodup_length_le_of_subset_cb ((nodup_elems m.pos).filter _) (fun v hv => by
          rw [mem_elems, ← hU_fun_eq]; exact hv)
      have h2 : (elems U).length ≤ ((elems m.pos).filter (fun v => decide (v ∉ outSub))).length :=
        nodup_length_le_of_subset_cb (nodup_elems U) (fun v hv => by
          have := (mem_elems U v).mp hv; rw [← hU_fun_eq] at this; exact this)
      omega
    have hP_sub : (elems m.pos).length - outSub.length = (elems U).length := by
      rw [← filter_compl_length (nodup_elems m.pos) hout_nd hout_subP, hu_len_eq]
    unfold buildBucketVT
    rw [List.mem_flatMap]
    refine ⟨sp, hsp, List.mem_flatMap.mpr ⟨outSub.length, List.mem_range.mpr (by omega), ?_⟩⟩
    rw [if_pos (by omega : 1 ≤ (elems m.pos).length - outSub.length ∧ (elems m.pos).length - outSub.length ≤ cap)]
    rw [List.mem_flatMap]
    refine ⟨outSub, filter_mem_sublistsLen _ posCands, ?_⟩
    rw [List.mem_map]
    refine ⟨oList, ?_, by rw [huList_eq]⟩
    change oList ∈ choices (hitFibers (evalVTCut D sp) (fun v => v ∈ (elems m.pos).filter (fun v => decide (v ∉ outSub))))
    rw [hU_fun_eq]; exact hoList
  have hhome_bag : ∀ y, D.bags (home D y) y := fun y => home_mem D y
  -- 6-case binary virtual-tree location (all normal, no tight case!)
  rcases locate_vt D hbin hFs_ne (home D c) with
    ⟨hbcV, hbcL, hbcR⟩ |
    ⟨rS, hrS_V, hrS_none, hL, hR⟩ |
    ⟨v, q, hvF, hqp, hqin, hL, hR⟩ |
    ⟨pLo, hpLo_V, _, hL, hR⟩ |
    ⟨pHi, pLo, he, hL, hR⟩ |
    ⟨pHi, pLo, he, hL, hR⟩
  · -- Case 1: `.bag (home D c)`
    let v := home D c
    have hwall : setCard (evalVTCut D (.bag v)).wall ≤ t + 1 :=
      evalVTCut_wall_le_t_plus_1 D (.bag v) (fun _ _ h => by cases h)
    have hleft : (evalVTCut D (.bag v)).left c := by rw [hbcL]; exact hhome_bag c
    have hright : ∀ y, (s.pos y ∨ s.neg y) → (evalVTCut D (.bag v)).right y := fun y _ => hbcR y
    by_cases hvF : Fs v
    · apply mk_normal (.bag v) (t + 1) 1 hwall hleft hright
      intro U V hU hV hU1 hUc hVc S₀ hsub0
      obtain ⟨al, hal_nd, hal_len, hal_in, _, hvFm, hMat⟩ := anchor_node_cb D hsub0 hvF
      have ⟨hpart, hpos_eq, hneg_eq, _⟩ := addVerts_pos_neg_bounds_cb hsub0 hal_nd (fun x hx => ⟨(hal_in x hx).1, (hal_in x hx).2.1⟩)
      change (elems (addVerts s S₀ hsub0 al).pos).length = (elems U).length + _ at hpos_eq
      change (elems (addVerts s S₀ hsub0 al).neg).length = (elems V).length + _ at hneg_eq
      refine ⟨al, hal_nd, hal_len, fun x hx => ⟨(hal_in x hx).1, (hal_in x hx).2.1⟩, by omega, ?_⟩
      intro oList hoList
      let m := addVerts s S₀ hsub0 al
      change (elems m.pos).length = _ at hpos_eq; change (elems m.neg).length = _ at hneg_eq
      unfold buildCandsComb
      rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append]
      left; left; left; left
      rw [if_pos (by omega : (elems m.neg).length ≤ t + 2), List.mem_flatMap]
      refine ⟨v, (mem_elems _ _).mpr hvFm, ?_⟩
      apply hmem_bucket (t + 1) (1 - ((elems m.neg).length - (t + 1))) m U al (M_at D m v) _ (.bag v) oList
      · simp
      · intro x hx; exact ⟨(hal_in x hx).1, fun h => (hal_in x hx).2.1 (Or.inl h)⟩
      · intro y; exact mem_elems m.pos y
      · omega
      · exact hU1
      · exact hUc
      · intro x hx; simp only [List.mem_filter, decide_eq_true_eq] at hx
        exact hMat x hx.1 (Or.inr hx)
      · intro x hx; exact (List.mem_filter.mp hx).1
      · exact (nodup_elems m.pos).filter _
      · exact hoList
    · have hvBr : VBrOnly D.forest Fs v := ⟨hbcV.resolve_left hvF, hvF⟩
      apply mk_normal (.bag v) (t + 1) 2 hwall hleft hright
      intro U V hU hV hU1 hUc hVc S₀ hsub0
      obtain ⟨al, hal_nd, hal_len, hal_in, hvFm, hMbr, _⟩ := anchor_branch_cb D hsub0 hvBr
      have ⟨hpart, hpos_eq, hneg_eq, _⟩ := addVerts_pos_neg_bounds_cb hsub0 hal_nd (fun x hx => ⟨(hal_in x hx).1, (hal_in x hx).2.1⟩)
      change (elems (addVerts s S₀ hsub0 al).pos).length = (elems U).length + _ at hpos_eq
      change (elems (addVerts s S₀ hsub0 al).neg).length = (elems V).length + _ at hneg_eq
      refine ⟨al, hal_nd, hal_len, fun x hx => ⟨(hal_in x hx).1, (hal_in x hx).2.1⟩, by omega, ?_⟩
      intro oList hoList
      let m := addVerts s S₀ hsub0 al
      change (elems m.pos).length = _ at hpos_eq; change (elems m.neg).length = _ at hneg_eq
      unfold buildCandsComb
      rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append]
      left; left; left; right
      rw [if_pos (by omega : (elems m.neg).length ≤ t + 3), List.mem_flatMap]
      refine ⟨v, (mem_elems _ _).mpr hvFm, ?_⟩
      apply hmem_bucket (t + 1) (2 - ((elems m.neg).length - (t + 1))) m U al (M_br D m v) _ (.bag v) oList
      · simp
      · intro x hx; exact ⟨(hal_in x hx).1, fun h => (hal_in x hx).2.1 (Or.inl h)⟩
      · intro y; exact mem_elems m.pos y
      · omega
      · exact hU1
      · exact hUc
      · intro x hx; simp only [List.mem_filter, decide_eq_true_eq] at hx
        exact hMbr x hx.1 (Or.inr hx)
      · intro x hx; exact (List.mem_filter.mp hx).1
      · exact (nodup_elems m.pos).filter _
      · exact hoList
  · -- Case 2: `.aboveRoot rS`
    have hwall : setCard (evalVTCut D (.aboveRoot rS)).wall ≤ t + 1 :=
      evalVTCut_wall_le_t_plus_1 D (.aboveRoot rS) (fun _ _ h => by cases h)
    have hleft : (evalVTCut D (.aboveRoot rS)).left c := hL c (hhome_bag c)
    have hright : ∀ y, (s.pos y ∨ s.neg y) → (evalVTCut D (.aboveRoot rS)).right y :=
      fun y hy => hR (home D y) ⟨y, hy, rfl⟩ y (hhome_bag y)
    by_cases hrF : Fs rS
    · apply mk_normal (.aboveRoot rS) (t + 1) 1 hwall hleft hright
      intro U V hU hV hU1 hUc hVc S₀ hsub0
      obtain ⟨al, hal_nd, hal_len, hal_in, _, hrFm, hMat⟩ := anchor_node_cb D hsub0 hrF
      have ⟨hpart, hpos_eq, hneg_eq, _⟩ := addVerts_pos_neg_bounds_cb hsub0 hal_nd (fun x hx => ⟨(hal_in x hx).1, (hal_in x hx).2.1⟩)
      change (elems (addVerts s S₀ hsub0 al).pos).length = (elems U).length + _ at hpos_eq
      change (elems (addVerts s S₀ hsub0 al).neg).length = (elems V).length + _ at hneg_eq
      refine ⟨al, hal_nd, hal_len, fun x hx => ⟨(hal_in x hx).1, (hal_in x hx).2.1⟩, by omega, ?_⟩
      intro oList hoList
      let m := addVerts s S₀ hsub0 al
      change (elems m.pos).length = _ at hpos_eq; change (elems m.neg).length = _ at hneg_eq
      have hrNone : vPar D.forest (sampleHomes D m) rS = none :=
        vPar_none_of_sub_cb D.forest (sampleHomes_mono_cb D (subsample_addVerts_cb s S₀ hsub0 al)) hrS_none
      unfold buildCandsComb
      rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append]
      left; left; left; left
      rw [if_pos (by omega : (elems m.neg).length ≤ t + 2), List.mem_flatMap]
      refine ⟨rS, (mem_elems _ _).mpr hrFm, ?_⟩
      apply hmem_bucket (t + 1) (1 - ((elems m.neg).length - (t + 1))) m U al (M_at D m rS) _ (.aboveRoot rS) oList
      · dsimp only [m] at hrNone; simp [hrNone]
      · intro x hx; exact ⟨(hal_in x hx).1, fun h => (hal_in x hx).2.1 (Or.inl h)⟩
      · intro y; exact mem_elems m.pos y
      · omega
      · exact hU1
      · exact hUc
      · intro x hx; simp only [List.mem_filter, decide_eq_true_eq] at hx
        exact hMat x hx.1 (Or.inr hx)
      · intro x hx; exact (List.mem_filter.mp hx).1
      · exact (nodup_elems m.pos).filter _
      · exact hoList
    · have hrBr : VBrOnly D.forest Fs rS := ⟨hrS_V.resolve_left hrF, hrF⟩
      apply mk_normal (.aboveRoot rS) (t + 1) 2 hwall hleft hright
      intro U V hU hV hU1 hUc hVc S₀ hsub0
      obtain ⟨al, hal_nd, hal_len, hal_in, hrFm, hMbr, _⟩ := anchor_branch_cb D hsub0 hrBr
      have ⟨hpart, hpos_eq, hneg_eq, _⟩ := addVerts_pos_neg_bounds_cb hsub0 hal_nd (fun x hx => ⟨(hal_in x hx).1, (hal_in x hx).2.1⟩)
      change (elems (addVerts s S₀ hsub0 al).pos).length = (elems U).length + _ at hpos_eq
      change (elems (addVerts s S₀ hsub0 al).neg).length = (elems V).length + _ at hneg_eq
      refine ⟨al, hal_nd, hal_len, fun x hx => ⟨(hal_in x hx).1, (hal_in x hx).2.1⟩, by omega, ?_⟩
      intro oList hoList
      let m := addVerts s S₀ hsub0 al
      change (elems m.pos).length = _ at hpos_eq; change (elems m.neg).length = _ at hneg_eq
      have hrNone : vPar D.forest (sampleHomes D m) rS = none :=
        vPar_none_of_sub_cb D.forest (sampleHomes_mono_cb D (subsample_addVerts_cb s S₀ hsub0 al)) hrS_none
      unfold buildCandsComb
      rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append]
      left; left; left; right
      rw [if_pos (by omega : (elems m.neg).length ≤ t + 3), List.mem_flatMap]
      refine ⟨rS, (mem_elems _ _).mpr hrFm, ?_⟩
      apply hmem_bucket (t + 1) (2 - ((elems m.neg).length - (t + 1))) m U al (M_br D m rS) _ (.aboveRoot rS) oList
      · dsimp only [m] at hrNone; simp [hrNone]
      · intro x hx; exact ⟨(hal_in x hx).1, fun h => (hal_in x hx).2.1 (Or.inl h)⟩
      · intro y; exact mem_elems m.pos y
      · omega
      · exact hU1
      · exact hUc
      · intro x hx; simp only [List.mem_filter, decide_eq_true_eq] at hx
        exact hMbr x hx.1 (Or.inr hx)
      · intro x hx; exact (List.mem_filter.mp hx).1
      · exact (nodup_elems m.pos).filter _
      · exact hoList
  · -- Case 3: `.child v q`
    have hwall : setCard (evalVTCut D (.child v q)).wall ≤ t + 1 :=
      evalVTCut_wall_le_t_plus_1 D (.child v q) (fun _ _ h => by cases h)
    have hleft : (evalVTCut D (.child v q)).left c := hL c (hhome_bag c)
    have hright : ∀ y, (s.pos y ∨ s.neg y) → (evalVTCut D (.child v q)).right y :=
      fun y hy => hR (home D y) ⟨y, hy, rfl⟩ y (hhome_bag y)
    apply mk_normal (.child v q) (t + 1) 1 hwall hleft hright
    intro U V hU hV hU1 hUc hVc S₀ hsub0
    obtain ⟨al, hal_nd, hal_len, hal_in, _, hvFm, hMat⟩ := anchor_node_cb D hsub0 hvF
    have ⟨hpart, hpos_eq, hneg_eq, _⟩ := addVerts_pos_neg_bounds_cb hsub0 hal_nd (fun x hx => ⟨(hal_in x hx).1, (hal_in x hx).2.1⟩)
    change (elems (addVerts s S₀ hsub0 al).pos).length = (elems U).length + _ at hpos_eq
    change (elems (addVerts s S₀ hsub0 al).neg).length = (elems V).length + _ at hneg_eq
    refine ⟨al, hal_nd, hal_len, fun x hx => ⟨(hal_in x hx).1, (hal_in x hx).2.1⟩, by omega, ?_⟩
    intro oList hoList
    let m := addVerts s S₀ hsub0 al
    change (elems m.pos).length = _ at hpos_eq; change (elems m.neg).length = _ at hneg_eq
    have hqin_m : ¬ ActiveSub D.forest (sampleHomes D m) q := fun h =>
      hqin (activeSub_mono_cb D.forest (sampleHomes_mono_cb D (subsample_addVerts_cb s S₀ hsub0 al)) h)
    unfold buildCandsComb
    rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append]
    left; left; left; left
    rw [if_pos (by omega : (elems m.neg).length ≤ t + 2), List.mem_flatMap]
    refine ⟨v, (mem_elems _ _).mpr hvFm, ?_⟩
    apply hmem_bucket (t + 1) (1 - ((elems m.neg).length - (t + 1))) m U al (M_at D m v) _ (.child v q) oList
    · simp only [List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact Or.inr ⟨q, ⟨mem_childrenList.mpr hqp, hqin_m⟩, rfl⟩
    · intro x hx; exact ⟨(hal_in x hx).1, fun h => (hal_in x hx).2.1 (Or.inl h)⟩
    · intro y; exact mem_elems m.pos y
    · omega
    · exact hU1
    · exact hUc
    · intro x hx; simp only [List.mem_filter, decide_eq_true_eq] at hx
      exact hMat x hx.1 (Or.inr hx)
    · intro x hx; exact (List.mem_filter.mp hx).1
    · exact (nodup_elems m.pos).filter _
    · exact hoList
  · -- Case 4: `.copyAbove pLo`
    have hwall : setCard (evalVTCut D (.copyAbove pLo)).wall ≤ t + 1 :=
      evalVTCut_wall_le_t_plus_1 D (.copyAbove pLo) (fun _ _ h => by cases h)
    have hleft : (evalVTCut D (.copyAbove pLo)).left c := hL c (hhome_bag c)
    have hright : ∀ y, (s.pos y ∨ s.neg y) → (evalVTCut D (.copyAbove pLo)).right y :=
      fun y hy => hR (home D y) ⟨y, hy, rfl⟩ y (hhome_bag y)
    by_cases hFlo : Fs pLo
    · apply mk_normal (.copyAbove pLo) (t + 1) 1 hwall hleft hright
      intro U V hU hV hU1 hUc hVc S₀ hsub0
      obtain ⟨al, hal_nd, hal_len, hal_in, _, hvFm, hMat⟩ := anchor_node_cb D hsub0 hFlo
      have ⟨hpart, hpos_eq, hneg_eq, _⟩ := addVerts_pos_neg_bounds_cb hsub0 hal_nd (fun x hx => ⟨(hal_in x hx).1, (hal_in x hx).2.1⟩)
      change (elems (addVerts s S₀ hsub0 al).pos).length = (elems U).length + _ at hpos_eq
      change (elems (addVerts s S₀ hsub0 al).neg).length = (elems V).length + _ at hneg_eq
      refine ⟨al, hal_nd, hal_len, fun x hx => ⟨(hal_in x hx).1, (hal_in x hx).2.1⟩, by omega, ?_⟩
      intro oList hoList
      let m := addVerts s S₀ hsub0 al
      change (elems m.pos).length = _ at hpos_eq; change (elems m.neg).length = _ at hneg_eq
      unfold buildCandsComb
      rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append]
      by_cases hpar_m : vPar D.forest (sampleHomes D m) pLo = none
      · left; left; right
        rw [if_pos (by omega : (elems m.neg).length ≤ t + 3), List.mem_append]
        left
        rw [List.mem_flatMap]
        refine ⟨pLo, List.mem_filter.mpr ⟨(mem_elems _ _).mpr hvFm, decide_eq_true hpar_m⟩, ?_⟩
        apply hmem_bucket (t + 1) (1 - ((elems m.neg).length - (t + 1))) m U al (M_at D m pLo) _ (.copyAbove pLo) oList
        · simp
        · intro x hx; exact ⟨(hal_in x hx).1, fun h => (hal_in x hx).2.1 (Or.inl h)⟩
        · intro y; exact mem_elems m.pos y
        · omega
        · exact hU1
        · exact hUc
        · intro x hx; simp only [List.mem_filter, decide_eq_true_eq] at hx
          exact hMat x hx.1 (Or.inr hx)
        · intro x hx; exact (List.mem_filter.mp hx).1
        · exact (nodup_elems m.pos).filter _
        · exact hoList
      · left; left; left; left
        rw [if_pos (by omega : (elems m.neg).length ≤ t + 2), List.mem_flatMap]
        refine ⟨pLo, (mem_elems _ _).mpr hvFm, ?_⟩
        apply hmem_bucket (t + 1) (1 - ((elems m.neg).length - (t + 1))) m U al (M_at D m pLo) _ (.copyAbove pLo) oList
        · dsimp only [m] at hpar_m; simp [hpar_m]
        · intro x hx; exact ⟨(hal_in x hx).1, fun h => (hal_in x hx).2.1 (Or.inl h)⟩
        · intro y; exact mem_elems m.pos y
        · omega
        · exact hU1
        · exact hUc
        · intro x hx; simp only [List.mem_filter, decide_eq_true_eq] at hx
          exact hMat x hx.1 (Or.inr hx)
        · intro x hx; exact (List.mem_filter.mp hx).1
        · exact (nodup_elems m.pos).filter _
        · exact hoList
    · have hBrLo : VBrOnly D.forest Fs pLo := ⟨hpLo_V.resolve_left hFlo, hFlo⟩
      apply mk_normal (.copyAbove pLo) (t + 1) 2 hwall hleft hright
      intro U V hU hV hU1 hUc hVc S₀ hsub0
      obtain ⟨al, hal_nd, hal_len, hal_in, hvFm, hMbr, _⟩ := anchor_branch_cb D hsub0 hBrLo
      have ⟨hpart, hpos_eq, hneg_eq, _⟩ := addVerts_pos_neg_bounds_cb hsub0 hal_nd (fun x hx => ⟨(hal_in x hx).1, (hal_in x hx).2.1⟩)
      change (elems (addVerts s S₀ hsub0 al).pos).length = (elems U).length + _ at hpos_eq
      change (elems (addVerts s S₀ hsub0 al).neg).length = (elems V).length + _ at hneg_eq
      refine ⟨al, hal_nd, hal_len, fun x hx => ⟨(hal_in x hx).1, (hal_in x hx).2.1⟩, by omega, ?_⟩
      intro oList hoList
      let m := addVerts s S₀ hsub0 al
      change (elems m.pos).length = _ at hpos_eq; change (elems m.neg).length = _ at hneg_eq
      unfold buildCandsComb
      rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append]
      by_cases hpar_m : vPar D.forest (sampleHomes D m) pLo = none
      · left; left; right
        rw [if_pos (by omega : (elems m.neg).length ≤ t + 3), List.mem_append]
        right
        rw [List.mem_flatMap]
        refine ⟨pLo, List.mem_filter.mpr ⟨(mem_elems _ _).mpr hvFm, decide_eq_true hpar_m⟩, ?_⟩
        apply hmem_bucket (t + 1) (2 - ((elems m.neg).length - (t + 1))) m U al (M_br D m pLo) _ (.copyAbove pLo) oList
        · simp
        · intro x hx; exact ⟨(hal_in x hx).1, fun h => (hal_in x hx).2.1 (Or.inl h)⟩
        · intro y; exact mem_elems m.pos y
        · omega
        · exact hU1
        · exact hUc
        · intro x hx; simp only [List.mem_filter, decide_eq_true_eq] at hx
          exact hMbr x hx.1 (Or.inr hx)
        · intro x hx; exact (List.mem_filter.mp hx).1
        · exact (nodup_elems m.pos).filter _
        · exact hoList
      · left; left; left; right
        rw [if_pos (by omega : (elems m.neg).length ≤ t + 3), List.mem_flatMap]
        refine ⟨pLo, (mem_elems _ _).mpr hvFm, ?_⟩
        apply hmem_bucket (t + 1) (2 - ((elems m.neg).length - (t + 1))) m U al (M_br D m pLo) _ (.copyAbove pLo) oList
        · dsimp only [m] at hpar_m; simp [hpar_m]
        · intro x hx; exact ⟨(hal_in x hx).1, fun h => (hal_in x hx).2.1 (Or.inl h)⟩
        · intro y; exact mem_elems m.pos y
        · omega
        · exact hU1
        · exact hUc
        · intro x hx; simp only [List.mem_filter, decide_eq_true_eq] at hx
          exact hMbr x hx.1 (Or.inr hx)
        · intro x hx; exact (List.mem_filter.mp hx).1
        · exact (nodup_elems m.pos).filter _
        · exact hoList
  · -- Case 5: `.copyBelow pHi pLo`
    have hwall : setCard (evalVTCut D (.copyBelow pHi pLo)).wall ≤ t + 1 :=
      evalVTCut_wall_le_t_plus_1 D (.copyBelow pHi pLo) (fun _ _ h => by cases h)
    have hleft : (evalVTCut D (.copyBelow pHi pLo)).left c := hL c (hhome_bag c)
    have hright : ∀ y, (s.pos y ∨ s.neg y) → (evalVTCut D (.copyBelow pHi pLo)).right y :=
      fun y hy => hR (home D y) ⟨y, hy, rfl⟩ y (hhome_bag y)
    apply mk_normal (.copyBelow pHi pLo) (t + 1) 3 hwall hleft hright
    intro U V hU hV hU1 hUc hVc S₀ hsub0
    obtain ⟨al, hal_nd, hal_len, hal_in, hedge_m, hMedge⟩ := anchor_edge_cb D hsub0 he
    have ⟨hpart, hpos_eq, hneg_eq, _⟩ := addVerts_pos_neg_bounds_cb hsub0 hal_nd hal_in
    change (elems (addVerts s S₀ hsub0 al).pos).length = (elems U).length + _ at hpos_eq
    change (elems (addVerts s S₀ hsub0 al).neg).length = (elems V).length + _ at hneg_eq
    refine ⟨al, hal_nd, hal_len, hal_in, by omega, ?_⟩
    intro oList hoList
    let m := addVerts s S₀ hsub0 al
    change (elems m.pos).length = _ at hpos_eq; change (elems m.neg).length = _ at hneg_eq
    unfold buildCandsComb
    rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append]
    left; right
    rw [if_pos (by omega : (elems m.neg).length ≤ t + 4), List.mem_flatMap]
    refine ⟨(pHi, pLo), hedge_m, ?_⟩
    apply hmem_bucket (t + 1) (3 - ((elems m.neg).length - (t + 1))) m U al (M_edge D m pHi pLo) _ (.copyBelow pHi pLo) oList
    · simp
    · intro x hx; exact ⟨(hal_in x hx).1, fun h => (hal_in x hx).2 (Or.inl h)⟩
    · intro y; exact mem_elems m.pos y
    · omega
    · exact hU1
    · exact hUc
    · intro x hx; simp only [List.mem_filter, decide_eq_true_eq] at hx
      exact hMedge x hx.1 (Or.inr hx)
    · intro x hx; exact (List.mem_filter.mp hx).1
    · exact (nodup_elems m.pos).filter _
    · exact hoList
  · -- Case 6: `.bridge pHi pLo` (completely normal under combined budget!)
    have hwall : setCard (evalVTCut D (.bridge pHi pLo)).wall ≤ 2 * t :=
      evalVTCut_bridge_wall_le_2t (by omega) D pHi pLo
    have hleft : (evalVTCut D (.bridge pHi pLo)).left c := hL c (hhome_bag c)
    have hright : ∀ y, (s.pos y ∨ s.neg y) → (evalVTCut D (.bridge pHi pLo)).right y :=
      fun y hy => hR (home D y) ⟨y, hy, rfl⟩ y (hhome_bag y)
    apply mk_normal (.bridge pHi pLo) (2 * t) 3 hwall hleft hright
    intro U V hU hV hU1 hUc hVc S₀ hsub0
    obtain ⟨al, hal_nd, hal_len, hal_in, hedge_m, hMedge⟩ := anchor_edge_cb D hsub0 he
    have ⟨hpart, hpos_eq, hneg_eq, _⟩ := addVerts_pos_neg_bounds_cb hsub0 hal_nd hal_in
    change (elems (addVerts s S₀ hsub0 al).pos).length = (elems U).length + _ at hpos_eq
    change (elems (addVerts s S₀ hsub0 al).neg).length = (elems V).length + _ at hneg_eq
    refine ⟨al, hal_nd, hal_len, hal_in, by omega, ?_⟩
    intro oList hoList
    let m := addVerts s S₀ hsub0 al
    change (elems m.pos).length = _ at hpos_eq; change (elems m.neg).length = _ at hneg_eq
    unfold buildCandsComb
    rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append]
    right
    rw [if_pos (by omega : (elems m.neg).length ≤ 2 * t + 3), List.mem_flatMap]
    refine ⟨(pHi, pLo), hedge_m, ?_⟩
    apply hmem_bucket (2 * t) (3 - ((elems m.neg).length - 2 * t)) m U al (M_edge D m pHi pLo) _ (.bridge pHi pLo) oList
    · simp
    · intro x hx; exact ⟨(hal_in x hx).1, fun h => (hal_in x hx).2 (Or.inl h)⟩
    · intro y; exact mem_elems m.pos y
    · omega
    · exact hU1
    · exact hUc
    · intro x hx; simp only [List.mem_filter, decide_eq_true_eq] at hx
      exact hMedge x hx.1 (Or.inr hx)
    · intro x hx; exact (List.mem_filter.mp hx).1
    · exact (nodup_elems m.pos).filter _
    · exact hoList

/-- Asymptotic `(2 + (4/3) log₂ 3) t + O(log t) ≈ 4.1133 t + O(log t)` combined-budget
    proper graph-ball compression bound for all `t ≥ 2` (immediate corollary of the
    stronger `4t + O(log t)` bound `combined_proper_compression_asymptotic_4t`). -/
theorem combined_proper_compression_asymptotic_412 {n t : Nat} (ht : 2 ≤ t) (hn : 1 ≤ n)
    (G : Graph n) (tw : TreewidthAtMost G t) :
    HasCombinedProperCompression G (2 * t + 3 + Nat.log2 ((88 * t + 67) * 3 ^ ((4 * t + 2) / 3)) + 1) := by
  refine hasCombinedProperCompression_mono (combined_proper_compression_asymptotic_4t ht hn G tw) ?_
  have h1 : 2 ^ (Nat.log2 (88 * t + 67) + 2 * t) ≤ (88 * t + 67) * 3 ^ ((4 * t + 2) / 3) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul (Nat.log2_self_le (by omega)) (two_pow_two_mul_le_three_pow t)
  have h2 : Nat.log2 (88 * t + 67) + 2 * t ≤ Nat.log2 ((88 * t + 67) * 3 ^ ((4 * t + 2) / 3)) := by
    have hpos : (88 * t + 67) * 3 ^ ((4 * t + 2) / 3) ≠ 0 := by
      have : 0 < 3 ^ ((4 * t + 2) / 3) := Nat.pow_pos (by omega)
      exact Nat.ne_of_gt (Nat.mul_pos (by omega) this)
    exact (Nat.le_log2 hpos).mpr h1
  omega

/-- Uniform `K = 5` combined-budget proper graph-ball compression for all `t ≥ 7`. -/
theorem combined_proper_compression_5_ge_7 {n t : Nat} (ht : 7 ≤ t) (hn : 1 ≤ n)
    (G : Graph n) (tw : TreewidthAtMost G t) :
    HasCombinedProperCompression G (5 * (t + 1)) := by
  refine hasCombinedProperCompression_mono (combined_proper_compression_asymptotic_4t (by omega) hn G tw) ?_
  have hlt : 88 * t + 67 < 2 ^ (t + 3) := poly_lt_two_pow ht
  have hlog : Nat.log2 (88 * t + 67) < t + 3 :=
    (Nat.log2_lt (by omega)).mpr hlt
  omega

/-- **Uniform `K = 5` Combined-Budget Proper Graph-Ball Compression for ALL `t ≥ 0`**:
    Every graph of treewidth `≤ t` on `n ≥ 1` vertices admits a combined-budget proper
    ball compression scheme of total per-sample size `sampleSize s' + bits.length ≤ 5(t + 1)`. -/
theorem combined_proper_compression_5_all {n t : Nat} (hn : 1 ≤ n)
    (G : Graph n) (tw : TreewidthAtMost G t) :
    HasCombinedProperCompression G (5 * (t + 1)) := by
  by_cases ht : t ≤ 9
  · exact hasCombinedProperCompression_of_hasProperCompression
      (proper_compression_5_le_9 ht hn G tw)
  · exact combined_proper_compression_5_ge_7 (by omega) hn G tw

end MainTheorems

end Research.Compact.CombinedBudget5All

#print axioms Research.Compact.CombinedBudget5All.hasCombinedProperCompression_of_hasProperCompression
#print axioms Research.Compact.CombinedBudget5All.two_pow_mul_prod_le_two_pow
#print axioms Research.Compact.CombinedBudget5All.two_pow_mul_prod_le_three_pow
#print axioms Research.Compact.CombinedBudget5All.two_pow_mul_buildCandsComb_length_le
#print axioms Research.Compact.CombinedBudget5All.combined_proper_compression_asymptotic_4t
#print axioms Research.Compact.CombinedBudget5All.combined_proper_compression_asymptotic_412
#print axioms Research.Compact.CombinedBudget5All.combined_proper_compression_5_ge_7
#print axioms Research.Compact.CombinedBudget5All.combined_proper_compression_5_all
