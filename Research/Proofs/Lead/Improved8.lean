import Research.Proofs.Lead.CompactZero
import Research.Proofs.Lead.ForestWidthOne
import Research.Question

namespace Research.Compact.Improved8
open Lead Nested UniqueHit Tree2t Forest1

section Combinatorics

def sublistsLen {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | r + 1, x :: xs => (sublistsLen r xs).map (x :: ·) ++ sublistsLen (r + 1) xs

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, r + 1 => binom m r + binom m (r + 1)

theorem sublistsLen_length {α : Type} :
    ∀ (r : Nat) (xs : List α), (sublistsLen r xs).length = binom xs.length r
  | 0, _ => by simp [sublistsLen, binom]
  | _ + 1, [] => by simp [sublistsLen, binom]
  | r + 1, _ :: xs => by
    simp [sublistsLen, binom, sublistsLen_length r xs, sublistsLen_length (r + 1) xs]

theorem mem_sublistsLen_sub {α : Type} :
    ∀ {r : Nat} {xs ys : List α}, ys ∈ sublistsLen r xs → ys ⊆ xs
  | 0, _, ys, h => by simp [sublistsLen] at h; subst h; simp
  | _ + 1, [], _, h => by simp [sublistsLen] at h
  | r + 1, x :: xs, ys, h => by
    simp only [sublistsLen, List.mem_append, List.mem_map] at h
    rcases h with ⟨zs, hzs, rfl⟩ | h2
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hzs'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (mem_sublistsLen_sub hzs hzs')
    · intro z hz
      exact List.mem_cons_of_mem x (mem_sublistsLen_sub h2 hz)

theorem mem_sublistsLen_length {α : Type} :
    ∀ {r : Nat} {xs ys : List α}, ys ∈ sublistsLen r xs → ys.length = r
  | 0, _, ys, h => by simp [sublistsLen] at h; subst h; rfl
  | _ + 1, [], _, h => by simp [sublistsLen] at h
  | r + 1, x :: xs, ys, h => by
    simp only [sublistsLen, List.mem_append, List.mem_map] at h
    rcases h with ⟨zs, hzs, rfl⟩ | h2
    · simp [mem_sublistsLen_length hzs]
    · exact mem_sublistsLen_length h2

theorem mem_sublistsLen_nodup {α : Type} :
    ∀ {r : Nat} {xs ys : List α}, xs.Nodup → ys ∈ sublistsLen r xs → ys.Nodup
  | 0, _, ys, _, h => by simp [sublistsLen] at h; subst h; simp
  | _ + 1, [], _, _, h => by simp [sublistsLen] at h
  | r + 1, x :: xs, ys, hnd, h => by
    obtain ⟨hx, htail⟩ := List.nodup_cons.mp hnd
    simp only [sublistsLen, List.mem_append, List.mem_map] at h
    rcases h with ⟨zs, hzs, rfl⟩ | h2
    · refine List.nodup_cons.mpr ⟨?_, mem_sublistsLen_nodup htail hzs⟩
      intro hmem
      exact hx (mem_sublistsLen_sub hzs hmem)
    · exact mem_sublistsLen_nodup htail h2

theorem filter_mem_sublistsLen {α : Type} (pred : α → Bool) :
    ∀ (xs : List α), xs.filter pred ∈ sublistsLen (xs.filter pred).length xs
  | [] => by simp [sublistsLen]
  | x :: xs => by
    have ih := filter_mem_sublistsLen pred xs
    by_cases h : pred x
    · simp only [List.filter_cons, h, ↓reduceIte, List.length_cons, sublistsLen,
                 List.mem_append, List.mem_map]
      exact Or.inl ⟨xs.filter pred, ih, rfl⟩
    · simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte]
      cases hlen : (xs.filter pred).length with
      | zero =>
        rw [List.length_eq_zero_iff.mp hlen]
        simp [sublistsLen]
      | succ r =>
        rw [hlen] at ih
        simp only [sublistsLen, List.mem_append]
        exact Or.inr ih

theorem filter_part_length {α : Type} (pred : α → Bool) :
    ∀ (xs : List α),
      (xs.filter (fun v => !pred v)).length + (xs.filter pred).length = xs.length
  | [] => rfl
  | x :: xs => by
    have ih := filter_part_length pred xs
    by_cases h : pred x <;> simp [h] <;> omega

theorem filter_compl_length {α : Type} [DecidableEq α] {P out : List α}
    (hP : P.Nodup) (hout : out.Nodup) (hsub : out ⊆ P) :
    (P.filter (fun v => decide (v ∉ out))).length = P.length - out.length := by
  have hpart : (P.filter (fun v => decide (v ∉ out))).length +
      (P.filter (fun v => decide (v ∈ out))).length = P.length := by
    have := filter_part_length (fun v => decide (v ∈ out)) P
    have hcongr : P.filter (fun v => !decide (v ∈ out)) = P.filter (fun v => decide (v ∉ out)) := by
      apply List.filter_congr
      intro v _; by_cases hv : v ∈ out <;> simp [hv]
    rw [← hcongr]; exact this
  have hin : P.filter (fun v => decide (v ∈ out)) ⊆ out := by
    intro v hv; simp at hv; exact hv.2
  have hout_in : out ⊆ P.filter (fun v => decide (v ∈ out)) := by
    intro v hv; simp [hsub hv, hv]
  have l1 := cover (hP.filter _) hin
  have l2 := cover hout hout_in
  omega

/-- Constant-time binomial evaluation for degrees `0..3` (avoids Pascal recursion blowup in `decide`). -/
def fastBinom (m : Nat) : Nat → Nat
  | 0 => 1
  | 1 => m
  | 2 => m * (m - 1) / 2
  | 3 => m * (m - 1) * (m - 2) / 6
  | r + 4 => binom m (r + 4)

theorem binom_zero_right (m : Nat) : binom m 0 = 1 := by
  cases m <;> rfl

theorem binom_one_right (m : Nat) : binom m 1 = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hb : binom (m + 1) 1 = binom m 0 + binom m 1 := rfl
    rw [hb, binom_zero_right, ih]
    omega

private theorem two_mul_binom_two_eq (m : Nat) : 2 * binom m 2 = m * (m - 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hb : binom (m + 1) 2 = binom m 1 + binom m 2 := rfl
    rw [hb, binom_one_right, Nat.mul_add, ih]
    cases m with
    | zero => rfl
    | succ k =>
      change 2 * (k + 1) + (k + 1) * k = (k + 2) * (k + 1)
      rw [Nat.mul_comm (k + 1) k, ← Nat.add_mul]
      congr 1; omega

private theorem six_mul_binom_three_eq (m : Nat) : 6 * binom m 3 = m * (m - 1) * (m - 2) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hb : binom (m + 1) 3 = binom m 2 + binom m 3 := rfl
    have h6_2 : 6 * binom m 2 = 3 * (m * (m - 1)) := by
      have : 6 * binom m 2 = 3 * (2 * binom m 2) := by rw [← Nat.mul_assoc]
      rw [this, two_mul_binom_two_eq]
    rw [hb, Nat.mul_add, h6_2, ih]
    match m with
    | 0 | 1 => rfl
    | k + 2 =>
      change 3 * ((k + 2) * (k + 1)) + (k + 2) * (k + 1) * k = (k + 3) * (k + 2) * (k + 1)
      rw [Nat.mul_comm ((k + 2) * (k + 1)) k, ← Nat.add_mul, Nat.mul_assoc (k + 3) (k + 2) (k + 1)]
      have : 3 + k = k + 3 := by omega
      rw [this]

theorem binom_eq_fastBinom (m r : Nat) : binom m r = fastBinom m r := by
  match r with
  | 0 => exact binom_zero_right m
  | 1 => exact binom_one_right m
  | 2 =>
    dsimp [fastBinom]
    rw [← two_mul_binom_two_eq m, Nat.mul_div_right _ (by decide)]
  | 3 =>
    dsimp [fastBinom]
    rw [← six_mul_binom_three_eq m, Nat.mul_div_right _ (by decide)]
  | _ + 4 => rfl

theorem fastBinom_zero_right (m : Nat) : fastBinom m 0 = 1 := rfl
theorem fastBinom_one_right (m : Nat) : fastBinom m 1 = m := rfl

theorem two_mul_fastBinom_two (m : Nat) : 2 * fastBinom m 2 ≤ m * m := by
  rw [← binom_eq_fastBinom, two_mul_binom_two_eq]
  exact Nat.mul_le_mul_left m (Nat.sub_le m 1)

theorem six_mul_fastBinom_three (m : Nat) : 6 * fastBinom m 3 ≤ m * m * m := by
  rw [← binom_eq_fastBinom, six_mul_binom_three_eq]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left m (Nat.sub_le m 1)) (Nat.sub_le m 2)

private theorem binom_step_mono (m : Nat) : ∀ r : Nat, binom m r ≤ binom (m + 1) r
  | 0 => by simp [binom]
  | r + 1 => by simp only [binom]; omega

theorem fastBinom_mono {a b : Nat} (hab : a ≤ b) (r : Nat) :
    fastBinom a r ≤ fastBinom b r := by
  rw [← binom_eq_fastBinom, ← binom_eq_fastBinom]
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m _ ih => exact Nat.le_trans ih (binom_step_mono m r)

noncomputable def ceilLog2 (N : Nat) : Nat :=
  (nat_least (p := fun b => N ≤ 2 ^ b) ⟨N, Nat.le_of_lt Nat.lt_two_pow_self⟩).choose

theorem le_two_pow_ceilLog2 (N : Nat) : N ≤ 2 ^ ceilLog2 N :=
  (nat_least (p := fun b => N ≤ 2 ^ b) ⟨N, Nat.le_of_lt Nat.lt_two_pow_self⟩).choose_spec.1

theorem ceilLog2_le {N b : Nat} (h : N ≤ 2 ^ b) : ceilLog2 N ≤ b :=
  (nat_least (p := fun d => N ≤ 2 ^ d) ⟨N, Nat.le_of_lt Nat.lt_two_pow_self⟩).choose_spec.2 b h

/-- Primitive-recursive balanced integer-partition product (zero list allocation). -/
def balProd : Nat → Nat → Nat
  | _, 0 => 1
  | cap, o + 1 => (cap / (o + 1)) * balProd (cap - cap / (o + 1)) o

private theorem mul_le_balanced_pair {c d q : Nat}
    (h : (c ≤ q ∧ q ≤ d) ∨ (d ≤ q ∧ q ≤ c)) :
    c * d ≤ q * (c + d - q) := by
  have core : ∀ {a b s : Nat}, a ≤ s → s ≤ b → a * b ≤ s * (a + b - s) := by
    intro a b s has hsb
    generalize hu : s - a = u
    generalize hv : b - s = v
    have hs : s = a + u := by omega
    have hb : b = a + u + v := by omega
    have habs : a + b - s = a + v := by omega
    rw [habs, hs, hb]
    rw [Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm u a]
    omega
  rcases h with ⟨hcq, hqd⟩ | ⟨hdq, hqc⟩
  · exact core hcq hqd
  · rw [Nat.mul_comm c d, Nat.add_comm c d]
    exact core hdq hqc

theorem mul_balProd_sub :
    ∀ (o cap c : Nat), c ≤ cap → c * balProd (cap - c) o ≤ balProd cap (o + 1)
  | 0, cap, c, hc => by
    simp [balProd]
    exact hc
  | m + 1, cap, c, hc => by
    simp only [balProd]
    have hq_div := Nat.div_add_mod cap (m + 2)
    have hq_mod : cap % (m + 2) < m + 2 := Nat.mod_lt cap (by omega)
    have hd_div := Nat.div_add_mod (cap - c) (m + 1)
    have hd_mod : (cap - c) % (m + 1) < m + 1 := Nat.mod_lt (cap - c) (by omega)
    have hd_le : (cap - c) / (m + 1) ≤ cap - c := Nat.div_le_self (cap - c) (m + 1)
    change c * (((cap - c) / (m + 1)) * balProd (cap - c - (cap - c) / (m + 1)) m) ≤
      (cap / (m + 2)) * balProd (cap - cap / (m + 2)) (m + 1)
    generalize hq_eq : cap / (m + 2) = q at hq_div ⊢
    generalize hd_eq : (cap - c) / (m + 1) = d at hd_div hd_le ⊢
    have hq_split : (m + 2) * q = (m + 1) * q + q := Nat.succ_mul (m + 1) q
    rw [hq_split] at hq_div
    have hcd_cap : c + d ≤ cap := by omega
    have hord : (c ≤ q ∧ q ≤ d) ∨ (d ≤ q ∧ q ≤ c) := by
      by_cases hcq : c ≤ q
      · left
        refine ⟨hcq, ?_⟩
        have hlt_mul : (m + 1) * q < (m + 1) * (d + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
          omega
        have hlt : q < d + 1 := Nat.lt_of_mul_lt_mul_left hlt_mul
        omega
      · right
        have hqc : q + 1 ≤ c := by omega
        refine ⟨?_, by omega⟩
        have hlt_mul : (m + 1) * d < (m + 1) * (q + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
          omega
        have hlt : d < q + 1 := Nat.lt_of_mul_lt_mul_left hlt_mul
        omega
    have hq_le_cd : q ≤ c + d := by
      rcases hord with ⟨_, hqd⟩ | ⟨_, hqc⟩ <;> omega
    have hpair : c * d ≤ q * (c + d - q) := mul_le_balanced_pair hord
    have hsub_eq : cap - c - d = (cap - q) - (c + d - q) := by omega
    have ih := mul_balProd_sub m (cap - q) (c + d - q) (by omega)
    rw [← hsub_eq] at ih
    calc
      c * (d * balProd (cap - c - d) m)
        = (c * d) * balProd (cap - c - d) m := (Nat.mul_assoc c d _).symm
      _ ≤ (q * (c + d - q)) * balProd (cap - c - d) m := Nat.mul_le_mul_right _ hpair
      _ = q * ((c + d - q) * balProd (cap - c - d) m) := Nat.mul_assoc q _ _
      _ ≤ q * balProd (cap - q) (m + 1) := Nat.mul_le_mul_left q ih

theorem prod_le_balProd :
    ∀ (cs : List Nat) (cap : Nat), cs.sum ≤ cap → listProd cs ≤ balProd cap cs.length
  | [], _, _ => Nat.le_refl 1
  | c :: cs, cap, hsum => by
    simp only [List.sum_cons, listProd, List.length_cons] at hsum ⊢
    have ih := prod_le_balProd cs (cap - c) (by omega)
    exact Nat.le_trans (Nat.mul_le_mul_left c ih) (mul_balProd_sub cs.length cap c (by omega))

theorem balProd_le_maxProd :
    ∀ (o cap : Nat), balProd cap o ≤ maxProd cap
  | 0, cap => maxProd_pos cap
  | o + 1, cap => by
    simp only [balProd]
    have h1 := balProd_le_maxProd o (cap - cap / (o + 1))
    have h2 := mul_maxProd_sub (cap / (o + 1)) cap (Nat.div_le_self cap (o + 1))
    exact Nat.le_trans (Nat.mul_le_mul_left _ h1) h2

def sumUpTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => sumUpTo k f + f k

theorem list_range_map_sum (n : Nat) (f : Nat → Nat) :
    ((List.range n).map f).sum = sumUpTo n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp [sumUpTo]

theorem sumUpTo_le_sumUpTo (n : Nat) (f g : Nat → Nat)
    (h : ∀ i < n, f i ≤ g i) : sumUpTo n f ≤ sumUpTo n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumUpTo]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h k (by omega))

def maxUpTo : Nat → (Nat → Nat) → Nat → Nat
  | 0, _, acc => acc
  | k + 1, f, acc => maxUpTo k f (Nat.max acc (f k))

theorem le_maxUpTo (n : Nat) (f : Nat → Nat) :
    ∀ (acc : Nat), acc ≤ maxUpTo n f acc ∧ ∀ i < n, f i ≤ maxUpTo n f acc := by
  induction n with
  | zero => intro acc; exact ⟨Nat.le_refl acc, fun _ hi => by omega⟩
  | succ k ih =>
    intro acc
    obtain ⟨h1, h2⟩ := ih (Nat.max acc (f k))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, ?_⟩
    intro i hi
    by_cases hik : i = k
    · subst hik; exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 i (by omega)

theorem maxUpTo_le (n : Nat) (f : Nat → Nat) (M : Nat) :
    ∀ (acc : Nat), acc ≤ M → (∀ i < n, f i ≤ M) → maxUpTo n f acc ≤ M := by
  induction n with
  | zero => intro acc hacc _; exact hacc
  | succ k ih =>
    intro acc hacc hf
    exact ih (Nat.max acc (f k))
      (Nat.max_le.mpr ⟨hacc, hf k (by omega)⟩)
      (fun i hi => hf i (by omega))

def allUpTo : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, p => match p k with | false => false | true => allUpTo k p

theorem of_allUpTo {n : Nat} {p : Nat → Bool} (h : allUpTo n p = true) :
    ∀ i < n, p i = true := by
  induction n with
  | zero => intro _ hi; omega
  | succ k ih =>
    dsimp [allUpTo] at h
    cases hpk : p k with
    | false => rw [hpk] at h; cases h
    | true =>
      rw [hpk] at h
      intro i hi
      by_cases hik : i = k
      · subst hik; exact hpk
      · exact ih h i (by omega)

end Combinatorics

section CanonicalOrder

private inductive IncList {n : Nat} : List (Fin n) → Prop where
  | nil : IncList []
  | cons {a : Fin n} {as : List (Fin n)} :
      (∀ x ∈ as, a.val < x.val) → IncList as → IncList (a :: as)

private theorem incList_nodup {n : Nat} :
    ∀ {xs : List (Fin n)}, IncList xs → xs.Nodup
  | [], .nil => List.nodup_nil
  | _ :: _, .cons hlt htail =>
    List.nodup_cons.mpr ⟨fun hm => Nat.lt_irrefl _ (hlt _ hm), incList_nodup htail⟩

private theorem incList_filter {n : Nat} (pred : Fin n → Bool) :
    ∀ {xs : List (Fin n)}, IncList xs → IncList (xs.filter pred)
  | [], .nil => .nil
  | a :: as, .cons hlt htail => by
    by_cases hp : pred a
    · simp only [List.filter_cons, hp, ↓reduceIte]
      refine .cons (fun x hx => ?_) (incList_filter pred htail)
      exact hlt x (List.mem_filter.mp hx).1
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
      exact incList_filter pred htail

private theorem incList_map_succ {m : Nat} :
    ∀ {xs : List (Fin m)}, IncList xs → IncList (xs.map Fin.succ)
  | [], .nil => .nil
  | _ :: _, .cons hlt htail => by
    rw [List.map_cons]
    refine .cons ?_ (incList_map_succ htail)
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := hlt y hy
    simp; omega

private theorem incList_finRange : ∀ (n : Nat), IncList (List.finRange n)
  | 0 => .nil
  | m + 1 => by
    rw [List.finRange_succ]
    refine .cons ?_ (incList_map_succ (incList_finRange m))
    intro x hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    simp

private theorem incList_eq_of_mem_iff {n : Nat} :
    ∀ {xs ys : List (Fin n)}, IncList xs → IncList ys →
      (∀ v, v ∈ xs ↔ v ∈ ys) → xs = ys
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hiff => False.elim (List.not_mem_nil ((hiff b).mpr List.mem_cons_self))
  | a :: _, [], _, _, hiff => False.elim (List.not_mem_nil ((hiff a).mp List.mem_cons_self))
  | a :: as, b :: bs, .cons ha hta, .cons hb htb, hiff => by
    have hab : a = b := by
      have h1 : a ∈ b :: bs := (hiff a).mp List.mem_cons_self
      have h2 : b ∈ a :: as := (hiff b).mpr List.mem_cons_self
      rcases List.mem_cons.mp h1 with h_eq | ha_bs
      · exact h_eq
      · rcases List.mem_cons.mp h2 with h_eq | hb_as
        · exact h_eq.symm
        · have l1 := hb a ha_bs
          have l2 := ha b hb_as
          omega
    subst hab
    congr 1
    apply incList_eq_of_mem_iff hta htb
    intro v
    constructor
    · intro hv
      have hne : v ≠ a := by have := ha v hv; intro e; subst e; omega
      exact (List.mem_cons.mp ((hiff v).mp (List.mem_cons_of_mem a hv))).resolve_left hne
    · intro hv
      have hne : v ≠ a := by have := hb v hv; intro e; subst e; omega
      exact (List.mem_cons.mp ((hiff v).mpr (List.mem_cons_of_mem a hv))).resolve_left hne

def canonSet {n : Nat} (xs ys : List (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (fun v => decide (v ∈ xs ∨ v ∈ ys))

private theorem incList_spec {n : Nat} {spec : AnchorSpec n} (hord : spec.Ordered) :
    IncList spec.verts := by
  cases spec with
  | oneBag x => exact .cons (by simp) .nil
  | oneFull x => exact .cons (by simp) .nil
  | twoTop x y =>
    exact .cons (by intro v hv; simp at hv; subst hv; exact hord) (.cons (by simp) .nil)
  | twoLo0 x y =>
    exact .cons (by intro v hv; simp at hv; subst hv; exact hord) (.cons (by simp) .nil)
  | twoLo1 x y =>
    exact .cons (by intro v hv; simp at hv; subst hv; exact hord) (.cons (by simp) .nil)
  | threeSym x y z =>
    refine .cons ?_ (.cons ?_ (.cons (by simp) .nil))
    · intro v hv; simp at hv; rcases hv with rfl | rfl
      · exact hord.1
      · exact Nat.lt_trans hord.1 hord.2
    · intro v hv; simp at hv; subst hv; exact hord.2

theorem nodup_spec_verts {n : Nat} {spec : AnchorSpec n} (hord : spec.Ordered) :
    spec.verts.Nodup :=
  incList_nodup (incList_spec hord)

theorem canonSet_spec_verts {n : Nat} {spec : AnchorSpec n} (hord : spec.Ordered)
    {P N : List (Fin n)} (hsub : ∀ v ∈ spec.verts, v ∈ P ∨ v ∈ N) :
    canonSet (P.filter (fun v => decide (v ∈ spec.verts)))
             (N.filter (fun v => decide (v ∈ spec.verts))) = spec.verts := by
  dsimp [canonSet]
  apply incList_eq_of_mem_iff (incList_filter _ (incList_finRange n)) (incList_spec hord)
  intro v
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro (⟨_, hv⟩ | ⟨_, hv⟩) <;> exact hv
  · intro hv
    rcases hsub v hv with hp | hn
    · exact Or.inl ⟨hp, hv⟩
    · exact Or.inr ⟨hn, hv⟩

end CanonicalOrder

section GenericTwoCapScheme

def innerJBound (cap p rPos : Nat) : Nat :=
  sumUpTo (rPos + 1) fun jOut =>
    if p - jOut ≤ cap then fastBinom rPos jOut * balProd cap (p - jOut) else 0

def bucketBound (cap : Nat) (mult : Nat → Nat) (r rPos p neg : Nat) : Nat :=
  if neg - (r - rPos) ≤ cap then mult r * innerJBound cap p rPos else 0

def stateBoundR (q w : Nat) (mLo mHi : Nat → Nat) (r p neg : Nat) : Nat :=
  sumUpTo (r + 1) fun rPos =>
    fastBinom p rPos * (fastBinom neg (r - rPos) *
      (bucketBound q mLo r rPos p neg + bucketBound w mHi r rPos p neg))

def stateBound2Cap (q w : Nat) (mLo mHi : Nat → Nat) (p neg : Nat) : Nat :=
  stateBoundR q w mLo mHi 1 p neg +
  stateBoundR q w mLo mHi 2 p neg +
  stateBoundR q w mLo mHi 3 p neg

def maxStates2Cap (q w : Nat) (mLo mHi : Nat → Nat) : Nat :=
  let k := 2 * w + 3
  maxUpTo (w + 4) (fun p =>
    maxUpTo (w + 4) (fun neg =>
      if p + neg ≤ k then stateBound2Cap q w mLo mHi p neg else 0) 1) 1

def checkStatesLe (q w : Nat) (mLo mHi : Nat → Nat) (B : Nat) : Bool :=
  let k := 2 * w + 3
  allUpTo (w + 4) fun p =>
    allUpTo (w + 4) fun neg =>
      if p + neg ≤ k then decide (stateBound2Cap q w mLo mHi p neg ≤ B) else true

theorem maxStates2Cap_le_of_check {q w : Nat} {mLo mHi : Nat → Nat} {B : Nat}
    (hB : 1 ≤ B) (hc : checkStatesLe q w mLo mHi B = true) :
    maxStates2Cap q w mLo mHi ≤ B := by
  dsimp [maxStates2Cap]
  apply maxUpTo_le (w + 4) _ B 1 hB
  intro p hp
  apply maxUpTo_le (w + 4) _ B 1 hB
  intro neg hneg
  have h1 := of_allUpTo hc p hp
  have h2 := of_allUpTo h1 neg hneg
  by_cases hsum : p + neg ≤ 2 * w + 3
  · simp only [hsum, ↓reduceIte, decide_eq_true_eq] at h2 ⊢
    exact h2
  · simp only [hsum, ↓reduceIte]
    exact Nat.zero_le B

def term1D (cap : Nat) (mult : Nat → Nat) (r rPos p negMax : Nat) : Nat :=
  let d := r - rPos
  let nEff := if negMax ≤ cap + d then negMax else cap + d
  fastBinom nEff d * (mult r * innerJBound cap p rPos)

def stateBound1DR (q w : Nat) (mLo mHi : Nat → Nat) (r p negMax : Nat) : Nat :=
  sumUpTo (r + 1) fun rPos =>
    fastBinom p rPos * (term1D q mLo r rPos p negMax + term1D w mHi r rPos p negMax)

def checkStates1D (q w : Nat) (mLo mHi : Nat → Nat) (B : Nat) : Bool :=
  let k := 2 * w + 3
  allUpTo (w + 4) fun p =>
    let negMax := if w + 3 ≤ k - p then w + 3 else k - p
    decide (stateBound1DR q w mLo mHi 1 p negMax +
            stateBound1DR q w mLo mHi 2 p negMax +
            stateBound1DR q w mLo mHi 3 p negMax ≤ B)

theorem maxStates2Cap_le_of_check1D {q w : Nat} {mLo mHi : Nat → Nat} {B : Nat}
    (hB : 1 ≤ B) (hc : checkStates1D q w mLo mHi B = true) :
    maxStates2Cap q w mLo mHi ≤ B := by
  dsimp [maxStates2Cap]
  apply maxUpTo_le (w + 4) _ B 1 hB
  intro p hp
  apply maxUpTo_le (w + 4) _ B 1 hB
  intro neg hneg
  have h1 := of_allUpTo hc p hp
  by_cases hsum : p + neg ≤ 2 * w + 3
  · simp only [hsum, ↓reduceIte]
    simp only [decide_eq_true_eq] at h1
    let negMax := if w + 3 ≤ (2 * w + 3) - p then w + 3 else (2 * w + 3) - p
    have hneg_le : neg ≤ negMax := by dsimp [negMax]; split <;> omega
    have boundR : ∀ r : Nat,
        stateBoundR q w mLo mHi r p neg ≤ stateBound1DR q w mLo mHi r p negMax := by
      intro r
      dsimp [stateBoundR, stateBound1DR]
      apply sumUpTo_le_sumUpTo
      intro rPos _
      rw [Nat.mul_add (fastBinom neg (r - rPos))]
      apply Nat.mul_le_mul_left
      have bkt_le : ∀ (cap : Nat) (mult : Nat → Nat),
          fastBinom neg (r - rPos) * bucketBound cap mult r rPos p neg ≤
            term1D cap mult r rPos p negMax := by
        intro cap mult
        unfold bucketBound term1D
        dsimp only
        by_cases hcap : neg - (r - rPos) ≤ cap
        · rw [if_pos hcap]
          have hneff : neg ≤ (if negMax ≤ cap + (r - rPos) then negMax else cap + (r - rPos)) := by
            split <;> omega
          exact Nat.mul_le_mul_right _ (fastBinom_mono hneff (r - rPos))
        · rw [if_neg hcap, Nat.mul_zero]
          exact Nat.zero_le _
      exact Nat.add_le_add (bkt_le q mLo) (bkt_le w mHi)
    have b1 := boundR 1; have b2 := boundR 2; have b3 := boundR 3
    unfold stateBound2Cap
    dsimp only [negMax] at b1 b2 b3
    omega
  · simp only [hsum, ↓reduceIte]
    exact Nat.zero_le B

theorem stateBound2Cap_le_maxStates (q w : Nat) (mLo mHi : Nat → Nat) {p neg : Nat}
    (hp : p ≤ w + 3) (hneg : neg ≤ w + 3) (hsum : p + neg ≤ 2 * w + 3) :
    stateBound2Cap q w mLo mHi p neg ≤ maxStates2Cap q w mLo mHi := by
  dsimp [maxStates2Cap]
  have outer := (le_maxUpTo (w + 4) (fun p' =>
    maxUpTo (w + 4) (fun neg' =>
      if p' + neg' ≤ 2 * w + 3 then stateBound2Cap q w mLo mHi p' neg' else 0) 1) 1).2
    p (by omega)
  have inner := (le_maxUpTo (w + 4) (fun neg' =>
    if p + neg' ≤ 2 * w + 3 then stateBound2Cap q w mLo mHi p neg' else 0) 1).2
    neg (by omega)
  simp only [hsum, ↓reduceIte] at inner
  exact Nat.le_trans inner outer

noncomputable def buildBucket {n : Nat} {G : Graph n} {Spec : Type}
    (cap r rPos : Nat) (P N posSub : List (Fin n))
    (specs : List Spec) (evalCut : Spec → Cut G) :
    List (Spec × List (Fin n) × List (Fin n)) :=
  if N.length - (r - rPos) ≤ cap then
    specs.flatMap fun sp =>
      (List.range (rPos + 1)).flatMap fun jOut =>
        if P.length - jOut ≤ cap then
          (sublistsLen jOut posSub).flatMap fun outSub =>
            let uList := P.filter (fun v => decide (v ∉ outSub))
            let U : VertexSet n := fun v => v ∈ uList
            (choices (hitFibers (evalCut sp) U)).map fun oList =>
              (sp, uList, oList)
        else []
  else []

noncomputable def buildCands2Cap {n : Nat} {G : Graph n} {Spec : Type}
    (q w : Nat)
    (specsLo specsHi : Nat → List (Fin n) → List Spec)
    (evalCut : Spec → Cut G)
    (m : Sample n) : List (Spec × List (Fin n) × List (Fin n)) :=
  let P := elems m.pos
  let N := elems m.neg
  ([1, 2, 3] : List Nat).flatMap fun r =>
    (List.range (r + 1)).flatMap fun rPos =>
      (sublistsLen rPos P).flatMap fun posSub =>
        (sublistsLen (r - rPos) N).flatMap fun negSub =>
          let cs := canonSet posSub negSub
          buildBucket q r rPos P N posSub (specsLo r cs) evalCut ++
          buildBucket w r rPos P N posSub (specsHi r cs) evalCut

private theorem buildBucket_length_le {n : Nat} {G : Graph n} {Spec : Type}
    (cap r rPos : Nat) (P N posSub : List (Fin n))
    (specs : List Spec) (evalCut : Spec → Cut G) (mult : Nat → Nat)
    (hP_in : IncList P) (hP_nd : P.Nodup) (hpos_len : posSub.length = rPos)
    (hpos_sub : posSub ⊆ P) (hpos_nd : posSub.Nodup)
    (hmult : specs.length ≤ mult r)
    (hwall : ∀ sp ∈ specs, setCard (evalCut sp).wall ≤ cap) :
    (buildBucket cap r rPos P N posSub specs evalCut).length ≤
      bucketBound cap mult r rPos P.length N.length := by
  classical
  unfold buildBucket bucketBound
  by_cases hneg_cap : N.length - (r - rPos) ≤ cap
  · simp only [hneg_cap, ↓reduceIte]
    have hmul_comm : specs.length * innerJBound cap P.length rPos ≤
        mult r * innerJBound cap P.length rPos := Nat.mul_le_mul_right _ hmult
    refine Nat.le_trans (flatMap_length_le specs _ (innerJBound cap P.length rPos) ?_) hmul_comm
    intro sp hsp
    rw [flatMap_length_eq_sum, list_range_map_sum]
    dsimp [innerJBound]
    apply sumUpTo_le_sumUpTo
    intro jOut _
    by_cases hcap : P.length - jOut ≤ cap
    · simp only [hcap, ↓reduceIte]
      have hsub_len : (sublistsLen jOut posSub).length = fastBinom rPos jOut := by
        rw [sublistsLen_length, hpos_len, binom_eq_fastBinom]
      rw [← hsub_len]
      apply flatMap_length_le (sublistsLen jOut posSub) _ (balProd cap (P.length - jOut))
      intro outSub houtSub
      simp only [List.length_map]
      have hout_len : outSub.length = jOut := mem_sublistsLen_length houtSub
      have hout_nd : outSub.Nodup := mem_sublistsLen_nodup hpos_nd houtSub
      have hout_subP : outSub ⊆ P := fun z hz => hpos_sub (mem_sublistsLen_sub houtSub hz)
      let uList := P.filter (fun v => decide (v ∉ outSub))
      let U : VertexSet n := fun v => v ∈ uList
      have hu_eq : elems U = uList := by
        unfold elems
        apply incList_eq_of_mem_iff
          (incList_filter _ (incList_finRange n))
          (incList_filter _ hP_in)
        intro v
        simp [U, uList]
      have hu_len : (elems U).length = P.length - jOut := by
        rw [hu_eq, filter_compl_length hP_nd hout_nd hout_subP, hout_len]
      rw [choices_length, ← hu_len]
      have hlen_cs : ((hitFibers (evalCut sp) U).map List.length).length = (elems U).length := by
        simp [hitFibers]
      rw [← hlen_cs]
      exact prod_le_balProd _ cap
        (Nat.le_trans (hitFibers_sum_le (evalCut sp) U) (hwall sp hsp))
    · simp [hcap]
  · simp [hneg_cap]

theorem buildCands2Cap_length_le {n : Nat} {G : Graph n} {Spec : Type}
    (q w : Nat)
    (specsLo specsHi : Nat → List (Fin n) → List Spec)
    (evalCut : Spec → Cut G) (mLo mHi : Nat → Nat)
    (hmLo : ∀ r xs, (specsLo r xs).length ≤ mLo r)
    (hmHi : ∀ r xs, (specsHi r xs).length ≤ mHi r)
    (hwLo : ∀ r xs, ∀ sp ∈ specsLo r xs, setCard (evalCut sp).wall ≤ q)
    (hwHi : ∀ r xs, ∀ sp ∈ specsHi r xs, setCard (evalCut sp).wall ≤ w)
    (m : Sample n) :
    (buildCands2Cap q w specsLo specsHi evalCut m).length ≤
      stateBound2Cap q w mLo mHi (elems m.pos).length (elems m.neg).length := by
  classical
  let P := elems m.pos
  let N := elems m.neg
  have hP_in : IncList P := incList_filter _ (incList_finRange n)
  have hP_nd : P.Nodup := nodup_elems m.pos
  have bound_r : ∀ r : Nat,
      ((List.range (r + 1)).flatMap fun rPos =>
        (sublistsLen rPos P).flatMap fun posSub =>
          (sublistsLen (r - rPos) N).flatMap fun negSub =>
            let cs := canonSet posSub negSub
            buildBucket q r rPos P N posSub (specsLo r cs) evalCut ++
            buildBucket w r rPos P N posSub (specsHi r cs) evalCut).length ≤
      stateBoundR q w mLo mHi r P.length N.length := by
    intro r
    rw [flatMap_length_eq_sum, list_range_map_sum]
    dsimp [stateBoundR]
    apply sumUpTo_le_sumUpTo
    intro rPos _
    have hplen : (sublistsLen rPos P).length = fastBinom P.length rPos := by
      rw [sublistsLen_length, binom_eq_fastBinom]
    rw [← hplen]
    apply flatMap_length_le (sublistsLen rPos P) _
      (fastBinom N.length (r - rPos) *
        (bucketBound q mLo r rPos P.length N.length +
         bucketBound w mHi r rPos P.length N.length))
    intro posSub hposSub
    have hpos_len : posSub.length = rPos := mem_sublistsLen_length hposSub
    have hpos_sub : posSub ⊆ P := mem_sublistsLen_sub hposSub
    have hpos_nd : posSub.Nodup := mem_sublistsLen_nodup hP_nd hposSub
    have hnlen : (sublistsLen (r - rPos) N).length = fastBinom N.length (r - rPos) := by
      rw [sublistsLen_length, binom_eq_fastBinom]
    rw [← hnlen]
    apply flatMap_length_le (sublistsLen (r - rPos) N) _
      (bucketBound q mLo r rPos P.length N.length +
       bucketBound w mHi r rPos P.length N.length)
    intro negSub _
    rw [List.length_append]
    exact Nat.add_le_add
      (buildBucket_length_le q r rPos P N posSub _ evalCut mLo
        hP_in hP_nd hpos_len hpos_sub hpos_nd (hmLo r _) (hwLo r _))
      (buildBucket_length_le w r rPos P N posSub _ evalCut mHi
        hP_in hP_nd hpos_len hpos_sub hpos_nd (hmHi r _) (hwHi r _))
  unfold buildCands2Cap stateBound2Cap
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
  have b1 := bound_r 1
  have b2 := bound_r 2
  have b3 := bound_r 3
  dsimp only [P, N] at b1 b2 b3
  omega

private structure Origin2Cap {n : Nat} {G : Graph n} {Spec : Type}
    (q w : Nat) (specsLo specsHi : Nat → List (Fin n) → List Spec)
    (evalCut : Spec → Cut G) where
  small : Sample n
  cfg : Spec × List (Fin n) × List (Fin n)
  mem_cands : cfg ∈ buildCands2Cap q w specsLo specsHi evalCut small
  sz_pos : (elems small.pos).length ≤ w + 3
  sz_neg : (elems small.neg).length ≤ w + 3
  sz_tot : (elems small.pos).length + (elems small.neg).length ≤ 2 * w + 3
  c : Fin n
  r : Int
  left : (evalCut cfg.1).left c
  inner : Subset (core (evalCut cfg.1) (fun z => z ∈ cfg.2.2) (fun y => y ∈ cfg.2.1)) (Ball G c r)
  avoid : ∀ y, small.neg y → ¬ Ball G c r y

theorem generic_two_cap_scheme {n : Nat} {G : Graph n} (base : Fin n)
    {Spec : Type} [DecidableEq Spec]
    (q w : Nat) (hqw : q ≤ w)
    (verts : Spec → List (Fin n))
    (specsLo specsHi : Nat → List (Fin n) → List Spec)
    (evalCut : Spec → Cut G) (mLo mHi : Nat → Nat)
    (hmLo : ∀ r xs, (specsLo r xs).length ≤ mLo r)
    (hmHi : ∀ r xs, (specsHi r xs).length ≤ mHi r)
    (hwLo : ∀ r xs, ∀ sp ∈ specsLo r xs, setCard (evalCut sp).wall ≤ q)
    (hwHi : ∀ r xs, ∀ sp ∈ specsHi r xs, setCard (evalCut sp).wall ≤ w)
    (hlocate : ∀ (S : VertexSet n) (c : Fin n), (∃ x, S x) →
      ∃ sp : Spec,
        let al := verts sp
        al.length ∈ ([1, 2, 3] : List Nat) ∧
        al.Nodup ∧
        (sp ∈ specsLo al.length al ∨ sp ∈ specsHi al.length al) ∧
        (∀ P N : List (Fin n), (∀ v ∈ al, v ∈ P ∨ v ∈ N) →
          canonSet (P.filter (fun v => decide (v ∈ al)))
                   (N.filter (fun v => decide (v ∈ al))) = al) ∧
        (∀ v ∈ al, S v) ∧
        (evalCut sp).left c ∧
        Subset S (evalCut sp).right) :
    Nonempty (ProperCompression n G (2 * w + 3) (ceilLog2 (maxStates2Cap q w mLo mHi))) := by
  classical
  let b := ceilLog2 (maxStates2Cap q w mLo mHi)
  let msgFn (p : Origin2Cap q w specsLo specsHi evalCut) : Msg n :=
    (p.small, encodeIdx b (buildCands2Cap q w specsLo specsHi evalCut p.small) p.cfg)
  apply of_fibers base msgFn (fun p => Ball G p.c p.r) (fun _ => ⟨_, _, fun _ => Iff.rfl⟩)
  intro s ⟨B, ⟨c, r, hB⟩, hb⟩ ⟨x₀, hx₀⟩
  have hB_eq : B = Ball G c r := funext fun y => propext (hB y)
  subst hB_eq
  obtain ⟨sp, hr_mem, hal_nd, hsp_in, hcanon, hsp_S, hleft, hright⟩ :=
    hlocate (supp s) c ⟨x₀, Or.inl hx₀⟩
  let al := verts sp
  let S_cut := evalCut sp
  obtain ⟨O, f, oList, hO_wall, hfp, hlower, hupper, hU_card, hO_eq, hO_mem⟩ :=
    positive_fibers (S := S_cut) hb hleft (fun y hp => hright y (Or.inl hp))
  obtain ⟨g, hgn, hclose⟩ := negatives S_cut s c
  let U : VertexSet n := fun x => ∃ z, O z ∧ f z = x
  let V : VertexSet n := fun x => ∃ z, Needs S_cut s z ∧ g z = x
  have up : Subset U s.pos := by rintro _ ⟨z, hz, rfl⟩; exact hfp z hz
  have vn : Subset V s.neg := by rintro _ ⟨z, hz, rfl⟩; exact hgn z hz
  let m : Sample n :=
    ⟨fun y => U y ∨ y ∈ al ∧ s.pos y,
     fun y => V y ∨ y ∈ al ∧ s.neg y,
     fun y ⟨hp, hn⟩ => s.disjoint y ⟨hp.elim (up y) And.right, hn.elim (vn y) And.right⟩⟩
  have hret : Subsample s m :=
    ⟨fun y z => z.elim (up y) And.right, fun y z => z.elim (vn y) And.right⟩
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
  have hv_supp_m : supp m v_anc := by
    rcases hsp_S v_anc hv_anc with hp | hn
    · exact Or.inl (Or.inr ⟨hv_anc, hp⟩)
    · exact Or.inr (Or.inr ⟨hv_anc, hn⟩)
  let ws := elems S_cut.wall
  have hwall_w : setCard S_cut.wall ≤ w := by
    rcases hsp_in with hlo | hhi
    · exact Nat.le_trans (hwLo _ _ sp hlo) hqw
    · exact hwHi _ _ sp hhi
  have hws_len : ws.length ≤ w := hwall_w
  let P := elems m.pos
  let N := elems m.neg
  have hsz_pos : P.length ≤ w + 3 := by
    have hc := cover (nodup_elems m.pos) (ys := al ++ ws.map f) fun y hy => by
      rcases (mem_elems m.pos y).mp hy with ⟨z, hz, rfl⟩ | ⟨hmem, _⟩
      · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
          ⟨z, (mem_elems _ _).mpr (hO_wall z hz), rfl⟩))
      · exact List.mem_append.mpr (Or.inl hmem)
    simp only [List.length_append, List.length_map] at hc
    dsimp [P]; omega
  have hsz_neg : N.length ≤ w + 3 := by
    have hc := cover (nodup_elems m.neg) (ys := al ++ ws.map g) fun y hy => by
      rcases (mem_elems m.neg y).mp hy with ⟨z, ⟨k, p', _, hit⟩, rfl⟩ | ⟨hmem, _⟩
      · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
          ⟨z, (mem_elems _ _).mpr hit.1, rfl⟩))
      · exact List.mem_append.mpr (Or.inl hmem)
    simp only [List.length_append, List.length_map] at hc
    dsimp [N]; omega
  have hsz_supp : sampleSize m ≤ 2 * w + 3 := by
    have hc := card_cover (supp m) (al ++ ws.map f ++ ws.map g) fun y hy => by
      rcases hy with (⟨z, hz, rfl⟩ | ⟨hmem, _⟩) | (⟨z, ⟨k, p', _, hit⟩, rfl⟩ | ⟨hmem, _⟩)
      · simp only [List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨z, (mem_elems _ _).mpr (hO_wall z hz), rfl⟩)
      · simp only [List.mem_append]; exact Or.inl (Or.inl hmem)
      · simp only [List.mem_append, List.mem_map]
        exact Or.inr ⟨z, (mem_elems _ _).mpr hit.1, rfl⟩
      · simp only [List.mem_append]; exact Or.inl (Or.inl hmem)
    simp only [List.length_append, List.length_map] at hc
    change setCard (supp m) ≤ 2 * w + 3
    omega
  have hnd_append_disj : ∀ {xs ys : List (Fin n)}, xs.Nodup → ys.Nodup →
      (∀ v, v ∈ xs → v ∈ ys → False) → (xs ++ ys).Nodup := by
    intro xs ys h1 h2 hdisj
    induction xs with
    | nil => simpa using h2
    | cons a as ih =>
      obtain ⟨ha, htail⟩ := List.nodup_cons.mp h1
      rw [List.cons_append, List.nodup_cons]
      refine ⟨?_, ih htail (fun v hv => hdisj v (List.mem_cons_of_mem a hv))⟩
      intro hmem
      rcases List.mem_append.mp hmem with h | h
      · exact ha h
      · exact hdisj a List.mem_cons_self h
  have hsz_tot : P.length + N.length ≤ 2 * w + 3 := by
    have hnd_pn : (P ++ N).Nodup :=
      hnd_append_disj (nodup_elems m.pos) (nodup_elems m.neg) fun v hp hn =>
        m.disjoint v ⟨(mem_elems m.pos v).mp hp, (mem_elems m.neg v).mp hn⟩
    have hsub_pn : P ++ N ⊆ elems (supp m) := by
      intro v hv
      rcases List.mem_append.mp hv with hp | hn
      · exact (mem_elems _ _).mpr (Or.inl ((mem_elems _ _).mp hp))
      · exact (mem_elems _ _).mpr (Or.inr ((mem_elems _ _).mp hn))
    have hcov := cover hnd_pn hsub_pn
    rw [List.length_append] at hcov
    change (elems (supp m)).length ≤ 2 * w + 3 at hsz_supp
    omega
  let posSub := P.filter (fun v => decide (v ∈ al))
  let negSub := N.filter (fun v => decide (v ∈ al))
  have hal_PN : ∀ v ∈ al, v ∈ P ∨ v ∈ N := by
    intro v hv
    rcases hsp_S v hv with hp | hn
    · exact Or.inl ((mem_elems m.pos v).mpr (Or.inr ⟨hv, hp⟩))
    · exact Or.inr ((mem_elems m.neg v).mpr (Or.inr ⟨hv, hn⟩))
  have hcanon_eq : canonSet posSub negSub = al := hcanon P N hal_PN
  have hpart_al : posSub.length + negSub.length = al.length := by
    have hnd_p : posSub.Nodup := (nodup_elems m.pos).filter _
    have hnd_n : negSub.Nodup := (nodup_elems m.neg).filter _
    have hnd_pn : (posSub ++ negSub).Nodup :=
      hnd_append_disj hnd_p hnd_n fun v hp hn =>
        m.disjoint v ⟨(mem_elems m.pos v).mp (List.mem_filter.mp hp).1,
                      (mem_elems m.neg v).mp (List.mem_filter.mp hn).1⟩
    have h1 : posSub ++ negSub ⊆ al := by
      intro v hv
      rcases List.mem_append.mp hv with hp | hn
      · exact (by simpa [posSub] using hp : v ∈ P ∧ v ∈ al).2
      · exact (by simpa [negSub] using hn : v ∈ N ∧ v ∈ al).2
    have h2 : al ⊆ posSub ++ negSub := by
      intro v hv
      rcases hal_PN v hv with hp | hn
      · exact List.mem_append.mpr (Or.inl (by simp [posSub, hp, hv]))
      · exact List.mem_append.mpr (Or.inr (by simp [negSub, hn, hv]))
    have hal_nd' : al.Nodup := hal_nd
    have l1 : (posSub ++ negSub).length ≤ al.length := cover hnd_pn h1
    have l2 : al.length ≤ (posSub ++ negSub).length := cover hal_nd' h2
    have lsum : (posSub ++ negSub).length = posSub.length + negSub.length := List.length_append
    omega
  let outSub := posSub.filter (fun v => decide (¬ U v))
  let uList := P.filter (fun v => decide (v ∉ outSub))
  have huList_iff : ∀ v, v ∈ uList ↔ U v := by
    intro v
    simp only [uList, outSub, posSub, P, List.mem_filter, mem_elems, decide_eq_true_eq]
    constructor
    · rintro ⟨hmpos, hnot⟩
      rcases hmpos with hU | ⟨hval, hspos⟩
      · exact hU
      · apply Classical.byContradiction
        intro hnU
        exact hnot ⟨⟨Or.inr ⟨hval, hspos⟩, hval⟩, hnU⟩
    · intro hU
      refine ⟨Or.inl hU, ?_⟩
      rintro ⟨_, hnU⟩
      exact hnU hU
  have hU_fun_eq : (fun v => v ∈ uList) = U := funext fun v => propext (huList_iff v)
  have hout_nd : outSub.Nodup := ((nodup_elems m.pos).filter _).filter _
  have hout_subP : outSub ⊆ P := fun v hv =>
    (List.mem_filter.mp (List.mem_filter.mp hv).1).1
  have huList_len : uList.length = P.length - outSub.length :=
    filter_compl_length (nodup_elems m.pos) hout_nd hout_subP
  have helemsU_eq : elems U = uList := by
    have hP_in : IncList P := incList_filter _ (incList_finRange n)
    have hU_in : IncList (elems U) := incList_filter _ (incList_finRange n)
    have hu_in : IncList uList := incList_filter _ hP_in
    apply incList_eq_of_mem_iff hU_in hu_in
    intro v
    rw [mem_elems, huList_iff]
  have hneg_minus : ∀ cap : Nat, setCard S_cut.wall ≤ cap →
      N.length - (al.length - posSub.length) ≤ cap := by
    intro cap hcap
    have hneg_len_eq : al.length - posSub.length = negSub.length := by omega
    rw [hneg_len_eq]
    have hcovN := cover (nodup_elems m.neg) (ys := negSub ++ ws.map g) fun y hy => by
      by_cases hy_al : y ∈ al
      · exact List.mem_append.mpr (Or.inl (by simp [negSub, N, hy, hy_al]))
      · rcases (mem_elems m.neg y).mp hy with ⟨z, ⟨k, p', _, hit⟩, rfl⟩ | ⟨hmem, _⟩
        · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
            ⟨z, (mem_elems _ _).mpr hit.1, rfl⟩))
        · exact False.elim (hy_al hmem)
    simp only [List.length_append, List.length_map] at hcovN
    have hws_cap : ws.length ≤ cap := hcap
    dsimp [N]; omega
  have hmem_bucket : ∀ (cap : Nat) (specs : List Spec),
      setCard S_cut.wall ≤ cap → sp ∈ specs →
      (sp, uList, oList) ∈
        buildBucket cap al.length posSub.length P N posSub specs evalCut := by
    intro cap specs hcap hsp_mem
    unfold buildBucket
    rw [if_pos (hneg_minus cap hcap), List.mem_flatMap]
    refine ⟨sp, hsp_mem, ?_⟩
    rw [List.mem_flatMap]
    have hout_le : outSub.length ≤ posSub.length :=
      cover hout_nd (ys := posSub) (fun v hv => (List.mem_filter.mp hv).1)
    refine ⟨outSub.length, List.mem_range.mpr (by omega), ?_⟩
    have hP_minus : P.length - outSub.length ≤ cap := by
      rw [← huList_len, ← helemsU_eq]
      exact Nat.le_trans hU_card hcap
    rw [if_pos hP_minus, List.mem_flatMap]
    refine ⟨outSub, filter_mem_sublistsLen _ posSub, ?_⟩
    rw [List.mem_map]
    refine ⟨oList, ?_, rfl⟩
    change oList ∈ choices (hitFibers S_cut (fun v => v ∈ uList))
    rw [hU_fun_eq]
    exact hO_mem
  have hcfg_mem : (sp, uList, oList) ∈ buildCands2Cap q w specsLo specsHi evalCut m := by
    unfold buildCands2Cap
    rw [List.mem_flatMap]
    refine ⟨al.length, hr_mem, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨posSub.length, List.mem_range.mpr (by omega), ?_⟩
    rw [List.mem_flatMap]
    refine ⟨posSub, filter_mem_sublistsLen _ P, ?_⟩
    rw [List.mem_flatMap]
    have hneg_eq : al.length - posSub.length = negSub.length := by omega
    refine ⟨negSub, hneg_eq ▸ filter_mem_sublistsLen _ N, ?_⟩
    dsimp only
    rw [hcanon_eq, List.mem_append]
    rcases hsp_in with hlo | hhi
    · exact Or.inl (hmem_bucket q _ (hwLo _ _ sp hlo) hlo)
    · exact Or.inr (hmem_bucket w _ (hwHi _ _ sp hhi) hhi)
  have hO_fun_eq : (fun z => z ∈ oList) = O := hO_eq.symm
  let orig : Origin2Cap q w specsLo specsHi evalCut :=
    ⟨m, (sp, uList, oList), hcfg_mem, hsz_pos, hsz_neg, hsz_tot, c, r, hleft,
     by simpa only [hO_fun_eq, hU_fun_eq] using hupper,
     fun y hz => hb.2 y (hret.2 y hz)⟩
  refine ⟨orig, ⟨v_anc, hv_supp_m⟩, hret, hsz_supp, Nat.le_of_eq (encodeIdx_length _ _ _), ?_⟩
  intro orig' heq_msg
  obtain ⟨heq_m, heq_bits⟩ := Prod.mk.inj heq_msg
  change orig'.small = m at heq_m
  cases orig' with
  | mk small' cfg' mem' szp' szn' szt' c' r' left' inner' avoid' =>
    dsimp [msgFn, orig] at heq_m heq_bits
    subst heq_m
    have hlen_cands :
        (buildCands2Cap q w specsLo specsHi evalCut m).length ≤ 2 ^ b := by
      have l1 := buildCands2Cap_length_le q w specsLo specsHi evalCut mLo mHi
        hmLo hmHi hwLo hwHi m
      have l2 := stateBound2Cap_le_maxStates q w mLo mHi hsz_pos hsz_neg hsz_tot
      exact Nat.le_trans (Nat.le_trans l1 l2) (le_two_pow_ceilLog2 _)
    have hcfg_eq : cfg' = (sp, uList, oList) :=
      encodeIdx_inj hlen_cands mem' hcfg_mem heq_bits
    subst hcfg_eq
    dsimp at left' inner' avoid' ⊢
    rw [hO_fun_eq, hU_fun_eq] at inner'
    refine ⟨fun y hy => inner' y (hlower y hy),
            excludes left' (fun y hz => hright y (Or.inr hz)) ?_ avoid'⟩
    intro z k y hy hit
    exact ⟨g z, Or.inl ⟨z, ⟨k, y, hy, hit⟩, rfl⟩, hclose z k y hy hit⟩

end GenericTwoCapScheme

section ConcreteInstantiations

-- 1. 2(t+1)-wall instantiation (all t ≥ 0):
def specsLo2q {n : Nat} : Nat → List (Fin n) → List (AnchorSpec n)
  | 1, [x] => [.oneBag x]
  | _, _ => []

def specsHi2q {n : Nat} : Nat → List (Fin n) → List (AnchorSpec n)
  | 1, [x] => [.oneFull x]
  | 2, [x, y] => [.twoTop x y, .twoLo0 x y, .twoLo1 x y]
  | 3, [x, y, z] => [.threeSym x y z]
  | _, _ => []

def mLo2q : Nat → Nat | 1 => 1 | _ => 0
def mHi2q : Nat → Nat | 1 => 1 | 2 => 3 | 3 => 1 | _ => 0

def maxStates2q (q : Nat) : Nat := maxStates2Cap q (2 * q) mLo2q mHi2q
def checkStates2q (q B : Nat) : Bool := checkStatesLe q (2 * q) mLo2q mHi2q B

theorem maxStates2q_le_of_check {q B : Nat} (hB : 1 ≤ B) (hc : checkStates2q q B = true) :
    maxStates2q q ≤ B :=
  maxStates2Cap_le_of_check hB hc

def checkStates2q1D (q B : Nat) : Bool := checkStates1D q (2 * q) mLo2q mHi2q B

theorem maxStates2q_le_of_check1D {q B : Nat} (hB : 1 ≤ B) (hc : checkStates2q1D q B = true) :
    maxStates2q q ≤ B :=
  maxStates2Cap_le_of_check1D hB hc

theorem scheme_2q {n t : Nat} (base : Fin n) (G : Graph n) (tw : TreewidthAtMost G t) :
    Nonempty (ProperCompression n G (4 * (t + 1) + 3) (ceilLog2 (maxStates2q (t + 1)))) := by
  obtain ⟨a, ⟨D⟩⟩ := tw
  have hlen : 2 * (2 * (t + 1)) + 3 = 4 * (t + 1) + 3 := by omega
  rw [← hlen]
  apply generic_two_cap_scheme base (t + 1) (2 * (t + 1)) (by omega)
    AnchorSpec.verts specsLo2q specsHi2q (evalCut2q D) mLo2q mHi2q
  · intro r xs
    match r, xs with
    | 1, [_] => simp [specsLo2q, mLo2q]
    | 1, [] | 1, _ :: _ :: _ => simp [specsLo2q, mLo2q]
    | 0, _ | _ + 2, _ => simp [specsLo2q, mLo2q]
  · intro r xs
    match r, xs with
    | 1, [_] => simp [specsHi2q, mHi2q]
    | 2, [_, _] => simp [specsHi2q, mHi2q]
    | 3, [_, _, _] => simp [specsHi2q, mHi2q]
    | 1, [] | 1, _ :: _ :: _ => simp [specsHi2q, mHi2q]
    | 2, [] | 2, [_] | 2, _ :: _ :: _ :: _ => simp [specsHi2q, mHi2q]
    | 3, [] | 3, [_] | 3, [_, _] | 3, _ :: _ :: _ :: _ :: _ => simp [specsHi2q, mHi2q]
    | 0, _ | _ + 4, _ => simp [specsHi2q, mHi2q]
  · intro r xs sp hsp
    match r, xs with
    | 1, [x] =>
      simp [specsLo2q] at hsp; subst hsp
      exact evalCut2q_wall_bound D (.oneBag x)
    | 1, [] | 1, _ :: _ :: _ | 0, _ | _ + 2, _ => simp [specsLo2q] at hsp
  · intro r xs sp hsp
    have hwb := evalCut2q_wall_bound D sp
    cases sp <;> first | (match r, xs with
      | 1, [_] | 2, [_, _] | 3, [_, _, _] => simp [specsHi2q] at hsp
      | 1, [] | 1, _ :: _ :: _ | 2, [] | 2, [_] | 2, _ :: _ :: _ :: _
      | 3, [] | 3, [_] | 3, [_, _] | 3, _ :: _ :: _ :: _ :: _
      | 0, _ | _ + 4, _ => simp [specsHi2q] at hsp) | exact hwb
  · intro S c hne
    obtain ⟨sp, hord, hmem, hleft, hright⟩ := locate_2q D S c hne
    refine ⟨sp, ?_, nodup_spec_verts hord, ?_, fun P N hsub => canonSet_spec_verts hord hsub,
            hmem, hleft, hright⟩
    · cases sp <;> simp [AnchorSpec.verts]
    · cases sp <;> simp [AnchorSpec.verts, specsLo2q, specsHi2q]

-- 2. 2t-trimmed-wall instantiation (t ≥ 1):
def sweepSpecsOf {n : Nat} : Nat → List (Fin n) → List (AnchorSpec n)
  | 1, [x] => [.oneFull x]
  | 2, [x, y] => [.twoTop x y, .twoLo0 x y, .twoLo1 x y]
  | 3, [x, y, z] => [.threeSym x y z]
  | _, _ => []

def specsLo2t {n : Nat} (t : Nat) (r : Nat) (xs : List (Fin n)) : List (AnchorTrimSpec n t) :=
  (match r, xs with | 1, [x] => [.oneBag x] | _, _ => []) ++
  (sweepSpecsOf r xs).flatMap fun sp => [.trimmed sp .bagLo, .trimmed sp .bagHi]

def bothModes (t : Nat) : List (TrimMode t) :=
  (List.finRange (t + 1)).flatMap fun dLo =>
    (List.finRange (t + 1)).map fun dHi => .both dLo dHi

theorem bothModes_length (t : Nat) : (bothModes t).length = (t + 1) * (t + 1) := by
  dsimp [bothModes]
  rw [flatMap_length_eq_sum]
  have hmap : ((List.finRange (t + 1)).map fun dLo =>
      ((List.finRange (t + 1)).map fun dHi => TrimMode.both dLo dHi).length) =
      (List.finRange (t + 1)).map (fun _ => t + 1) := by
    apply List.map_congr_left; intro _ _; simp
  rw [hmap]
  have hconst : ∀ (ys : List (Fin (t + 1))), (ys.map fun _ => t + 1).sum = ys.length * (t + 1) := by
    intro ys; induction ys with
    | nil => simp
    | cons _ as ih => simp [ih, Nat.add_mul, Nat.add_comm]
  rw [hconst, List.length_finRange]

def specsHi2t {n : Nat} (t : Nat) (r : Nat) (xs : List (Fin n)) : List (AnchorTrimSpec n t) :=
  (sweepSpecsOf r xs).flatMap fun sp =>
    (bothModes t).map fun mode => .trimmed sp mode

def mLo2t : Nat → Nat | 1 => 3 | 2 => 6 | 3 => 2 | _ => 0
def mHi2t (t : Nat) : Nat → Nat
  | 1 => (t + 1) * (t + 1)
  | 2 => 3 * ((t + 1) * (t + 1))
  | 3 => (t + 1) * (t + 1)
  | _ => 0

def maxStates2t (t : Nat) : Nat := maxStates2Cap (t + 1) (2 * t) mLo2t (mHi2t t)
def checkStates2t (t B : Nat) : Bool := checkStatesLe (t + 1) (2 * t) mLo2t (mHi2t t) B

theorem maxStates2t_le_of_check {t B : Nat} (hB : 1 ≤ B) (hc : checkStates2t t B = true) :
    maxStates2t t ≤ B :=
  maxStates2Cap_le_of_check hB hc

private theorem sweepSpecsOf_len {n : Nat} (r : Nat) (xs : List (Fin n)) :
    (sweepSpecsOf r xs).length ≤ match r with | 1 => 1 | 2 => 3 | 3 => 1 | _ => 0 := by
  match r, xs with
  | 1, [_] | 2, [_, _] | 3, [_, _, _] => simp [sweepSpecsOf]
  | 1, [] | 1, _ :: _ :: _ => simp [sweepSpecsOf]
  | 2, [] | 2, [_] | 2, _ :: _ :: _ :: _ => simp [sweepSpecsOf]
  | 3, [] | 3, [_] | 3, [_, _] | 3, _ :: _ :: _ :: _ :: _ => simp [sweepSpecsOf]
  | 0, _ | _ + 4, _ => simp [sweepSpecsOf]

theorem scheme_2t {n t : Nat} (ht : 1 ≤ t) (base : Fin n) (G : Graph n)
    (tw : TreewidthAtMost G t) :
    Nonempty (ProperCompression n G (4 * t + 3) (ceilLog2 (maxStates2t t))) := by
  obtain ⟨a₀, ⟨D₀⟩⟩ := tw
  obtain ⟨a, D, hne_bags⟩ := reduce_td D₀
  have hlen : 2 * (2 * t) + 3 = 4 * t + 3 := by omega
  rw [← hlen]
  apply generic_two_cap_scheme base (t + 1) (2 * t) (by omega)
    AnchorTrimSpec.verts (specsLo2t t) (specsHi2t t) (evalCut2t D) mLo2t (mHi2t t)
  · intro r xs
    dsimp [specsLo2t]
    rw [List.length_append]
    have hfl : ((sweepSpecsOf r xs).flatMap fun sp : AnchorSpec n =>
        ([.trimmed sp .bagLo, .trimmed sp .bagHi] : List (AnchorTrimSpec n t))).length ≤
        (sweepSpecsOf r xs).length * 2 :=
      flatMap_length_le (sweepSpecsOf r xs) _ 2 (fun _ _ => by simp)
    have hsl := sweepSpecsOf_len r xs
    match r, xs with
    | 1, [_] => simp [mLo2t] at hsl hfl ⊢; omega
    | 1, [] | 1, _ :: _ :: _ => simp [mLo2t] at hsl hfl ⊢; omega
    | 2, _ => simp [mLo2t] at hsl hfl ⊢; omega
    | 3, _ => simp [mLo2t] at hsl hfl ⊢; omega
    | 0, _ | _ + 4, _ => simp [sweepSpecsOf, mLo2t]
  · intro r xs
    dsimp [specsHi2t]
    have hfl : ((sweepSpecsOf r xs).flatMap fun sp : AnchorSpec n =>
        (bothModes t).map fun mode => AnchorTrimSpec.trimmed sp mode).length ≤
        (sweepSpecsOf r xs).length * ((t + 1) * (t + 1)) :=
      flatMap_length_le (sweepSpecsOf r xs) _ ((t + 1) * (t + 1))
        (fun _ _ => by simp [bothModes_length])
    have hsl := sweepSpecsOf_len r xs
    match r with
    | 1 =>
      have : (sweepSpecsOf 1 xs).length * ((t + 1) * (t + 1)) ≤ 1 * ((t + 1) * (t + 1)) :=
        Nat.mul_le_mul_right _ hsl
      dsimp [mHi2t]; omega
    | 2 =>
      have : (sweepSpecsOf 2 xs).length * ((t + 1) * (t + 1)) ≤ 3 * ((t + 1) * (t + 1)) :=
        Nat.mul_le_mul_right _ hsl
      dsimp [mHi2t]; omega
    | 3 =>
      have : (sweepSpecsOf 3 xs).length * ((t + 1) * (t + 1)) ≤ 1 * ((t + 1) * (t + 1)) :=
        Nat.mul_le_mul_right _ hsl
      dsimp [mHi2t]; omega
    | 0 => simp [sweepSpecsOf, mHi2t]
    | _ + 4 => simp [sweepSpecsOf, mHi2t]
  · intro r xs ats hats
    have hwb := evalCut2t_wall_bound D ats
    dsimp [specsLo2t] at hats
    rcases List.mem_append.mp hats with h1 | h2
    · match r, xs with
      | 1, [x] => simp at h1; subst h1; exact hwb
      | 1, [] | 1, _ :: _ :: _ | 0, _ | _ + 2, _ => simp at h1
    · obtain ⟨sp, _, hm⟩ := List.mem_flatMap.mp h2
      simp at hm
      rcases hm with rfl | rfl <;> exact hwb
  · intro r xs ats hats
    have hwb := evalCut2t_wall_bound D ats
    dsimp [specsHi2t] at hats
    obtain ⟨sp, _, hm⟩ := List.mem_flatMap.mp hats
    obtain ⟨mode, hmode, rfl⟩ := List.mem_map.mp hm
    dsimp [bothModes] at hmode
    obtain ⟨dLo, _, hm2⟩ := List.mem_flatMap.mp hmode
    obtain ⟨dHi, _, rfl⟩ := List.mem_map.mp hm2
    exact hwb
  · intro S c hne
    obtain ⟨ats, hord, hmem, hleft, hright⟩ := locate_2t D hne_bags ht S c hne
    cases ats with
    | oneBag u =>
      refine ⟨.oneBag u, by simp [AnchorTrimSpec.verts], by simp [AnchorTrimSpec.verts],
              Or.inl (by simp [AnchorTrimSpec.verts, specsLo2t]),
              fun P N hsub => canonSet_spec_verts (spec := .oneBag u) trivial hsub,
              hmem, hleft, hright⟩
    | trimmed sp mode =>
      obtain ⟨hsw, hsp_ord⟩ := hord
      have hsp_in_sweep : sp ∈ sweepSpecsOf sp.verts.length sp.verts := by
        cases sp with
        | oneBag _ => exact False.elim hsw
        | _ => simp [AnchorSpec.verts, sweepSpecsOf]
      refine ⟨.trimmed sp mode, ?_, nodup_spec_verts hsp_ord, ?_,
              fun P N hsub => canonSet_spec_verts hsp_ord hsub, hmem, hleft, hright⟩
      · cases sp with
        | oneBag _ => exact False.elim hsw
        | _ => simp [AnchorTrimSpec.verts, AnchorSpec.verts]
      · cases mode with
        | bagLo =>
          left; dsimp [AnchorTrimSpec.verts, specsLo2t]
          exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨sp, hsp_in_sweep, by simp⟩))
        | bagHi =>
          left; dsimp [AnchorTrimSpec.verts, specsLo2t]
          exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨sp, hsp_in_sweep, by simp⟩))
        | both dLo dHi =>
          right; dsimp [AnchorTrimSpec.verts, specsHi2t]
          refine List.mem_flatMap.mpr ⟨sp, hsp_in_sweep, List.mem_map.mpr ⟨.both dLo dHi, ?_, rfl⟩⟩
          dsimp [bothModes]
          exact List.mem_flatMap.mpr ⟨dLo, List.mem_finRange dLo,
            List.mem_map.mpr ⟨dHi, List.mem_finRange dHi, rfl⟩⟩

end ConcreteInstantiations

section SymbolicAndFinalBounds

def simplePoly (k : Nat) : Nat := 4 * k + 6 * k * k + 2 * k * k * k

def simpleCap (q : Nat) : Nat := simplePoly (4 * q + 3) * maxProd (2 * q)

private theorem innerJBound_le_pow_maxProd (cap p : Nat) :
    ∀ rPos ∈ ([0, 1, 2, 3] : List Nat),
      innerJBound cap p rPos ≤ (2 ^ rPos) * maxProd cap := by
  intro rPos hr
  have hterm : ∀ jOut < rPos + 1,
      (if p - jOut ≤ cap then fastBinom rPos jOut * balProd cap (p - jOut) else 0) ≤
      fastBinom rPos jOut * maxProd cap := by
    intro jOut _
    split
    · exact Nat.mul_le_mul_left _ (balProd_le_maxProd _ cap)
    · exact Nat.zero_le _
  have hsum := sumUpTo_le_sumUpTo (rPos + 1) _
    (fun jOut => fastBinom rPos jOut * maxProd cap) hterm
  dsimp [innerJBound]
  refine Nat.le_trans hsum ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    (simp only [sumUpTo, fastBinom]; omega)

private theorem term_bound {a b c K M : Nat} (h : c ≤ K * M) :
    a * (b * c) ≤ (K * a * b) * M := by
  calc
    a * (b * c) = (a * b) * c := (Nat.mul_assoc a b c).symm
    _ ≤ (a * b) * (K * M) := Nat.mul_le_mul_left _ h
    _ = ((a * b) * K) * M := (Nat.mul_assoc _ K M).symm
    _ = (K * (a * b)) * M := by rw [Nat.mul_comm (a * b) K]
    _ = (K * a * b) * M := by rw [← Nat.mul_assoc K a b]

theorem maxStates2q_le_simpleCap (q : Nat) : maxStates2q q ≤ simpleCap q := by
  dsimp [maxStates2q, maxStates2Cap]
  have hcap_pos : 1 ≤ simpleCap q := by
    dsimp [simpleCap, simplePoly]
    have hmp := maxProd_pos (2 * q)
    exact Nat.mul_pos (by omega) hmp
  apply maxUpTo_le (2 * q + 4) _ (simpleCap q) 1 hcap_pos
  intro p _
  apply maxUpTo_le (2 * q + 4) _ (simpleCap q) 1 hcap_pos
  intro neg _
  generalize hk_eq : 2 * (2 * q) + 3 = k
  by_cases hsum : p + neg ≤ k
  · simp only [hsum, ↓reduceIte]
    have hk_val : k = 4 * q + 3 := by omega
    have hmp_mono : maxProd q ≤ maxProd (2 * q) := maxProd_mono (by omega)
    have b_lo : ∀ r rPos, rPos ∈ ([0, 1, 2, 3] : List Nat) →
        bucketBound q mLo2q r rPos p neg ≤ mLo2q r * ((2 ^ rPos) * maxProd (2 * q)) := by
      intro r rPos hrp
      unfold bucketBound
      split
      · refine Nat.mul_le_mul_left _ (Nat.le_trans (innerJBound_le_pow_maxProd q p rPos hrp)
          (Nat.mul_le_mul_left _ hmp_mono))
      · exact Nat.zero_le _
    have b_hi : ∀ r rPos, rPos ∈ ([0, 1, 2, 3] : List Nat) →
        bucketBound (2 * q) mHi2q r rPos p neg ≤ mHi2q r * ((2 ^ rPos) * maxProd (2 * q)) := by
      intro r rPos hrp
      unfold bucketBound
      split
      · exact Nat.mul_le_mul_left _ (innerJBound_le_pow_maxProd (2 * q) p rPos hrp)
      · exact Nat.zero_le _
    unfold stateBound2Cap
    -- r = 1:
    have r1 : stateBoundR q (2 * q) mLo2q mHi2q 1 p neg ≤ (4 * k) * maxProd (2 * q) := by
      have b10l := b_lo 1 0 (by simp); have b10h := b_hi 1 0 (by simp)
      have b11l := b_lo 1 1 (by simp); have b11h := b_hi 1 1 (by simp)
      dsimp only [stateBoundR, sumUpTo, mLo2q, mHi2q] at b10l b10h b11l b11h ⊢
      have h10 := term_bound (a := fastBinom p 0) (b := fastBinom neg 1)
        (K := 2) (M := maxProd (2 * q))
        (c := bucketBound q mLo2q 1 0 p neg + bucketBound (2 * q) mHi2q 1 0 p neg) (by omega)
      have h11 := term_bound (a := fastBinom p 1) (b := fastBinom neg 0)
        (K := 4) (M := maxProd (2 * q))
        (c := bucketBound q mLo2q 1 1 p neg + bucketBound (2 * q) mHi2q 1 1 p neg) (by omega)
      change 0 + fastBinom p 0 * (fastBinom neg 1 * _) +
          fastBinom p 1 * (fastBinom neg 0 * _) ≤ _
      simp only [fastBinom_zero_right, fastBinom_one_right, Nat.mul_one, Nat.one_mul] at h10 h11 ⊢
      have hlin : 2 * neg + 4 * p ≤ 4 * k := by omega
      have hcomb : (2 * neg) * maxProd (2 * q) + (4 * p) * maxProd (2 * q) =
          (2 * neg + 4 * p) * maxProd (2 * q) := (Nat.add_mul _ _ _).symm
      have hfin := Nat.mul_le_mul_right (maxProd (2 * q)) hlin
      omega
    -- r = 2:
    have r2 : stateBoundR q (2 * q) mLo2q mHi2q 2 p neg ≤ (6 * k * k) * maxProd (2 * q) := by
      have b20l := b_lo 2 0 (by simp); have b20h := b_hi 2 0 (by simp)
      have b21l := b_lo 2 1 (by simp); have b21h := b_hi 2 1 (by simp)
      have b22l := b_lo 2 2 (by simp); have b22h := b_hi 2 2 (by simp)
      dsimp only [stateBoundR, sumUpTo, mLo2q, mHi2q] at b20l b20h b21l b21h b22l b22h ⊢
      have h20 := term_bound (a := fastBinom p 0) (b := fastBinom neg 2)
        (K := 3) (M := maxProd (2 * q))
        (c := bucketBound q mLo2q 2 0 p neg + bucketBound (2 * q) mHi2q 2 0 p neg) (by omega)
      have h21 := term_bound (a := fastBinom p 1) (b := fastBinom neg 1)
        (K := 6) (M := maxProd (2 * q))
        (c := bucketBound q mLo2q 2 1 p neg + bucketBound (2 * q) mHi2q 2 1 p neg) (by omega)
      have h22 := term_bound (a := fastBinom p 2) (b := fastBinom neg 0)
        (K := 12) (M := maxProd (2 * q))
        (c := bucketBound q mLo2q 2 2 p neg + bucketBound (2 * q) mHi2q 2 2 p neg) (by omega)
      change 0 + fastBinom p 0 * (fastBinom neg 2 * _) +
          fastBinom p 1 * (fastBinom neg 1 * _) +
          fastBinom p 2 * (fastBinom neg 0 * _) ≤ _
      simp only [fastBinom_zero_right, fastBinom_one_right, Nat.mul_one, Nat.one_mul] at h20 h21 h22 ⊢
      have hc_neg2 := two_mul_fastBinom_two neg
      have hc_p2 := two_mul_fastBinom_two p
      have hpoly2 : 3 * fastBinom neg 2 + 6 * p * neg + 12 * fastBinom p 2 ≤ 6 * k * k := by
        have hsq : (p + neg) * (p + neg) ≤ k * k := Nat.mul_le_mul hsum hsum
        have hexp : (p + neg) * (p + neg) = p * p + 2 * (p * neg) + neg * neg := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm neg p]
          omega
        have e1 : 6 * p * neg = 6 * (p * neg) := Nat.mul_assoc 6 p neg
        have e2 : 6 * k * k = 6 * (k * k) := Nat.mul_assoc 6 k k
        omega
      have hsum_mp : (3 * fastBinom neg 2) * maxProd (2 * q) +
          (6 * p * neg) * maxProd (2 * q) +
          (12 * fastBinom p 2) * maxProd (2 * q) =
          (3 * fastBinom neg 2 + 6 * p * neg + 12 * fastBinom p 2) * maxProd (2 * q) := by
        rw [← Nat.add_mul, ← Nat.add_mul]
      have hfin := Nat.mul_le_mul_right (maxProd (2 * q)) hpoly2
      omega
    -- r = 3:
    have r3 : stateBoundR q (2 * q) mLo2q mHi2q 3 p neg ≤ (2 * k * k * k) * maxProd (2 * q) := by
      have b30l := b_lo 3 0 (by simp); have b30h := b_hi 3 0 (by simp)
      have b31l := b_lo 3 1 (by simp); have b31h := b_hi 3 1 (by simp)
      have b32l := b_lo 3 2 (by simp); have b32h := b_hi 3 2 (by simp)
      have b33l := b_lo 3 3 (by simp); have b33h := b_hi 3 3 (by simp)
      dsimp only [stateBoundR, sumUpTo, mLo2q, mHi2q] at b30l b30h b31l b31h b32l b32h b33l b33h ⊢
      have h30 := term_bound (a := fastBinom p 0) (b := fastBinom neg 3)
        (K := 1) (M := maxProd (2 * q))
        (c := bucketBound q mLo2q 3 0 p neg + bucketBound (2 * q) mHi2q 3 0 p neg) (by omega)
      have h31 := term_bound (a := fastBinom p 1) (b := fastBinom neg 2)
        (K := 2) (M := maxProd (2 * q))
        (c := bucketBound q mLo2q 3 1 p neg + bucketBound (2 * q) mHi2q 3 1 p neg) (by omega)
      have h32 := term_bound (a := fastBinom p 2) (b := fastBinom neg 1)
        (K := 4) (M := maxProd (2 * q))
        (c := bucketBound q mLo2q 3 2 p neg + bucketBound (2 * q) mHi2q 3 2 p neg) (by omega)
      have h33 := term_bound (a := fastBinom p 3) (b := fastBinom neg 0)
        (K := 8) (M := maxProd (2 * q))
        (c := bucketBound q mLo2q 3 3 p neg + bucketBound (2 * q) mHi2q 3 3 p neg) (by omega)
      change 0 + fastBinom p 0 * (fastBinom neg 3 * _) +
          fastBinom p 1 * (fastBinom neg 2 * _) +
          fastBinom p 2 * (fastBinom neg 1 * _) +
          fastBinom p 3 * (fastBinom neg 0 * _) ≤ _
      simp only [fastBinom_zero_right, fastBinom_one_right, Nat.mul_one, Nat.one_mul] at h30 h31 h32 h33 ⊢
      have hc_neg3 := six_mul_fastBinom_three neg
      have hc_p3 := six_mul_fastBinom_three p
      have hc_neg2 := two_mul_fastBinom_two neg
      have hc_p2 := two_mul_fastBinom_two p
      have hpoly3 : fastBinom neg 3 + 2 * p * fastBinom neg 2 + 4 * fastBinom p 2 * neg +
          8 * fastBinom p 3 ≤ 2 * k * k * k := by
        have hcub : (p + neg) * (p + neg) * (p + neg) ≤ k * k * k :=
          Nat.mul_le_mul (Nat.mul_le_mul hsum hsum) hsum
        have hsq : (p + neg) * (p + neg) = p * p + 2 * (p * neg) + neg * neg := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm neg p]
          omega
        have hexp : (p + neg) * (p + neg) * (p + neg) =
            p * p * p + 3 * (p * p * neg) + 3 * (p * (neg * neg)) + neg * neg * neg := by
          rw [hsq, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
          have e1 : 2 * (p * neg) * p = 2 * (p * p * neg) := by
            rw [Nat.mul_assoc 2 (p * neg) p, Nat.mul_comm (p * neg) p, ← Nat.mul_assoc p p neg]
          have e2 : 2 * (p * neg) * neg = 2 * (p * (neg * neg)) := by
            rw [Nat.mul_assoc 2 (p * neg) neg, Nat.mul_assoc p neg neg]
          have e3 : neg * neg * p = p * (neg * neg) := Nat.mul_comm (neg * neg) p
          rw [e1, e2, e3]
          omega
        have t1 : 6 * (2 * p * fastBinom neg 2) ≤ 6 * (p * (neg * neg)) := by
          have : 2 * p * fastBinom neg 2 = p * (2 * fastBinom neg 2) := by
            rw [Nat.mul_comm 2 p, Nat.mul_assoc]
          rw [this]; exact Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left p hc_neg2)
        have t2 : 6 * (4 * fastBinom p 2 * neg) ≤ 12 * (p * p * neg) := by
          have e_lhs : 6 * (4 * fastBinom p 2 * neg) = (6 * 4) * fastBinom p 2 * neg := by
            rw [← Nat.mul_assoc 6 (4 * fastBinom p 2) neg, ← Nat.mul_assoc 6 4 _]
          have e_rhs : 12 * ((2 * fastBinom p 2) * neg) = (12 * 2) * fastBinom p 2 * neg := by
            rw [← Nat.mul_assoc 12 (2 * fastBinom p 2) neg, ← Nat.mul_assoc 12 2 _]
          have e_mid : 6 * (4 * fastBinom p 2 * neg) = 12 * ((2 * fastBinom p 2) * neg) :=
            Eq.trans e_lhs e_rhs.symm
          rw [e_mid]; exact Nat.mul_le_mul_left 12 (Nat.mul_le_mul_right neg hc_p2)
        have t3 : 6 * (8 * fastBinom p 3) ≤ 8 * (p * p * p) := by
          have : 6 * (8 * fastBinom p 3) = 8 * (6 * fastBinom p 3) := by
            rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm 6 8]
          rw [this]; exact Nat.mul_le_mul_left 8 hc_p3
        have hk3 : 2 * k * k * k = 2 * (k * k * k) := by
          rw [Nat.mul_assoc 2 k k, Nat.mul_assoc 2 (k * k) k]
        omega
      have hsum_mp : fastBinom neg 3 * maxProd (2 * q) +
          (2 * p * fastBinom neg 2) * maxProd (2 * q) +
          (4 * fastBinom p 2 * neg) * maxProd (2 * q) +
          (8 * fastBinom p 3) * maxProd (2 * q) =
          (fastBinom neg 3 + 2 * p * fastBinom neg 2 + 4 * fastBinom p 2 * neg +
            8 * fastBinom p 3) * maxProd (2 * q) := by
        rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
      have hfin := Nat.mul_le_mul_right (maxProd (2 * q)) hpoly3
      omega
    dsimp [simpleCap, simplePoly]
    rw [← hk_val]
    have htot : (4 * k) * maxProd (2 * q) + (6 * k * k) * maxProd (2 * q) +
        (2 * k * k * k) * maxProd (2 * q) =
        (4 * k + 6 * k * k + 2 * k * k * k) * maxProd (2 * q) := by
      rw [← Nat.add_mul, ← Nat.add_mul]
    omega
  · simp [hsum]

private theorem maxProd_add_two (m : Nat) : maxProd (m + 2) ≤ 3 * maxProd m := by
  match m with
  | 0 | 1 | 2 => decide
  | m + 3 =>
    change 3 * maxProd (m + 2) ≤ 3 * maxProd (m + 3)
    exact Nat.mul_le_mul_left 3 (maxProd_mono (by omega))

private theorem maxProd_add_six (m : Nat) (hm : 2 ≤ m) :
    maxProd (m + 6) = 9 * maxProd m := by
  match m with
  | 0 | 1 => omega
  | k + 2 =>
    have h1 : (k + 2) + 6 = (k + 3) + 5 := by omega
    rw [h1]
    simp only [maxProd]
    omega

private theorem mul_pair (a b u : Nat) : (a * u) * (b * u) = (a * b) * (u * u) := by
  rw [← Nat.mul_assoc, Nat.mul_assoc a u b, Nat.mul_comm u b,
      ← Nat.mul_assoc a b u, Nat.mul_assoc (a * b) u u]

private theorem mul_triple (a b c u : Nat) :
    ((a * u) * (b * u)) * (c * u) = (a * b * c) * (u * u * u) := by
  rw [mul_pair a b u, ← Nat.mul_assoc, Nat.mul_assoc (a * b) (u * u) c,
      Nat.mul_comm (u * u) c, ← Nat.mul_assoc (a * b) c (u * u),
      Nat.mul_assoc (a * b * c) (u * u) u]

private theorem three_mul_simplePoly_step {k : Nat} (hk : 12 ≤ k) :
    3 * simplePoly (k + 4) ≤ 8 * simplePoly k := by
  dsimp [simplePoly]
  let x := k + 4
  have a1 : 3 * x ≤ 4 * k := by dsimp [x]; omega
  have a2 : 6 * x ≤ 9 * k := by dsimp [x]; omega
  have a3 : 4 * x ≤ 6 * k := by dsimp [x]; omega
  have sq : 18 * (x * x) ≤ 36 * (k * k) := by
    have h := Nat.mul_le_mul a1 a2
    rw [mul_pair, mul_pair] at h
    exact h
  have cub : 36 * (x * x * x) ≤ 96 * (k * k * k) := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul a1 a1) a3
    rw [mul_triple, mul_triple] at h
    exact h
  change 3 * (4 * x + 6 * x * x + 2 * x * x * x) ≤ 8 * (4 * k + 6 * k * k + 2 * k * k * k)
  rw [Nat.mul_assoc 6 x x, Nat.mul_assoc 2 x x, Nat.mul_assoc 2 (x * x) x,
      Nat.mul_assoc 6 k k, Nat.mul_assoc 2 k k, Nat.mul_assoc 2 (k * k) k]
  have lin : 3 * (4 * x) ≤ 8 * (4 * k) := by dsimp [x]; omega
  omega

private theorem nine_mul_simplePoly_step3 {k : Nat} (hk : 36 ≤ k) :
    9 * simplePoly (k + 12) ≤ 64 * simplePoly k := by
  dsimp [simplePoly]
  let y := k + 12
  have a1 : 3 * y ≤ 4 * k := by dsimp [y]; omega
  have sq : 9 * (y * y) ≤ 16 * (k * k) := by
    have h := Nat.mul_le_mul a1 a1
    rw [mul_pair, mul_pair] at h
    exact h
  have cub : 27 * (y * y * y) ≤ 64 * (k * k * k) := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul a1 a1) a1
    rw [mul_triple, mul_triple] at h
    exact h
  change 9 * (4 * y + 6 * y * y + 2 * y * y * y) ≤ 64 * (4 * k + 6 * k * k + 2 * k * k * k)
  rw [Nat.mul_assoc 6 y y, Nat.mul_assoc 2 y y, Nat.mul_assoc 2 (y * y) y,
      Nat.mul_assoc 6 k k, Nat.mul_assoc 2 k k, Nat.mul_assoc 2 (k * k) k]
  have lin : 9 * (4 * y) ≤ 64 * (4 * k) := by dsimp [y]; omega
  omega

private theorem simpleCap_step (q : Nat) (hq : 3 ≤ q) :
    simpleCap (q + 1) ≤ 8 * simpleCap q := by
  dsimp [simpleCap]
  have hk1 : 4 * (q + 1) + 3 = (4 * q + 3) + 4 := by omega
  rw [hk1]
  have hp := three_mul_simplePoly_step (k := 4 * q + 3) (by omega)
  have hm : maxProd (2 * (q + 1)) ≤ 3 * maxProd (2 * q) := by
    have : 2 * (q + 1) = 2 * q + 2 := by omega
    rw [this]; exact maxProd_add_two (2 * q)
  calc
    simplePoly ((4 * q + 3) + 4) * maxProd (2 * (q + 1))
      ≤ simplePoly ((4 * q + 3) + 4) * (3 * maxProd (2 * q)) := Nat.mul_le_mul_left _ hm
    _ = (3 * simplePoly ((4 * q + 3) + 4)) * maxProd (2 * q) := by
        rw [← Nat.mul_assoc, Nat.mul_comm _ 3]
    _ ≤ (8 * simplePoly (4 * q + 3)) * maxProd (2 * q) := Nat.mul_le_mul_right _ hp
    _ = 8 * (simplePoly (4 * q + 3) * maxProd (2 * q)) := Nat.mul_assoc 8 _ _

private theorem simpleCap_step3 (q : Nat) (hq : 9 ≤ q) :
    simpleCap (q + 3) ≤ 64 * simpleCap q := by
  dsimp [simpleCap]
  have hk3 : 4 * (q + 3) + 3 = (4 * q + 3) + 12 := by omega
  have h2q : 2 * (q + 3) = 2 * q + 6 := by omega
  rw [hk3, h2q, maxProd_add_six (2 * q) (by omega)]
  have hp := nine_mul_simplePoly_step3 (k := 4 * q + 3) (by omega)
  calc
    simplePoly ((4 * q + 3) + 12) * (9 * maxProd (2 * q))
      = (9 * simplePoly ((4 * q + 3) + 12)) * maxProd (2 * q) := by
        rw [← Nat.mul_assoc, Nat.mul_comm _ 9]
    _ ≤ (64 * simplePoly (4 * q + 3)) * maxProd (2 * q) := Nat.mul_le_mul_right _ hp
    _ = 64 * (simplePoly (4 * q + 3) * maxProd (2 * q)) := Nat.mul_assoc 64 _ _

theorem simpleCap_le_8q_budget (d : Nat) :
    simpleCap (d + 7) ≤ 2 ^ (4 * (d + 7) - 3) := by
  induction d with
  | zero => decide
  | succ d ih =>
    have hst := simpleCap_step (d + 7) (by omega)
    have hpow : 2 ^ (4 * (d + 1 + 7) - 3) = 16 * 2 ^ (4 * (d + 7) - 3) := by
      have : 4 * (d + 1 + 7) - 3 = (4 * (d + 7) - 3) + 4 := by omega
      rw [this, Nat.pow_add, Nat.mul_comm]
    rw [hpow]
    have hstep_eq : (d + 7) + 1 = d + 1 + 7 := by omega
    rw [← hstep_eq]
    exact Nat.le_trans hst (Nat.le_trans (Nat.mul_le_mul_left 8 ih) (by omega))

theorem simpleCap_le_7q_budget (d : Nat) :
    simpleCap (d + 11) ≤ 2 ^ (3 * (d + 11) - 3) := by
  induction d with
  | zero => decide
  | succ d ih =>
    have hst := simpleCap_step (d + 11) (by omega)
    have hpow : 2 ^ (3 * (d + 1 + 11) - 3) = 8 * 2 ^ (3 * (d + 11) - 3) := by
      have : 3 * (d + 1 + 11) - 3 = (3 * (d + 11) - 3) + 3 := by omega
      rw [this, Nat.pow_add, Nat.mul_comm]
    rw [hpow]
    have hstep_eq : (d + 11) + 1 = d + 1 + 11 := by omega
    rw [← hstep_eq]
    exact Nat.le_trans hst (Nat.mul_le_mul_left 8 ih)

theorem simpleCap_le_6q_budget (d : Nat) :
    simpleCap (d + 26) ≤ 2 ^ (2 * (d + 26) - 3) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    match d with
    | 0 | 1 | 2 => decide
    | d + 3 =>
      have prev := ih d (by omega)
      have hst := simpleCap_step3 (d + 26) (by omega)
      have hpow : 2 ^ (2 * (d + 3 + 26) - 3) = 64 * 2 ^ (2 * (d + 26) - 3) := by
        have : 2 * (d + 3 + 26) - 3 = (2 * (d + 26) - 3) + 6 := by omega
        rw [this, Nat.pow_add, Nat.mul_comm]
      rw [hpow]
      have hstep_eq : (d + 26) + 3 = d + 3 + 26 := by omega
      rw [← hstep_eq]
      exact Nat.le_trans hst (Nat.mul_le_mul_left 64 prev)

/-- Uniform proper compression of total size at most `8(t + 1)` for every `t ≥ 0`
    (dropping the constant `K` in `Research.Question` from `15` to `8`, strictly below `10`). -/
theorem proper_compression_8 (n t : Nat) (hn : 1 ≤ n) (G : Graph n)
    (tw : TreewidthAtMost G t) : HasProperCompression G (8 * (t + 1)) := by
  let base : Fin n := ⟨0, hn⟩
  match t with
  | 0 => exact ⟨1, 0, by decide, width_zero base tw⟩
  | 1 => exact ⟨2, 1, by decide, width_one base tw⟩
  | 2 =>
    have hb : ceilLog2 (maxStates2t 2) ≤ 13 :=
      ceilLog2_le (maxStates2t_le_of_check (by decide) (by decide))
    exact ⟨11, ceilLog2 (maxStates2t 2), by omega, scheme_2t (by decide) base G tw⟩
  | 3 =>
    have hb : ceilLog2 (maxStates2t 3) ≤ 16 :=
      ceilLog2_le (maxStates2t_le_of_check (by decide) (by decide))
    exact ⟨15, ceilLog2 (maxStates2t 3), by omega, scheme_2t (by decide) base G tw⟩
  | 4 =>
    have hb : ceilLog2 (maxStates2q 5) ≤ 16 :=
      ceilLog2_le (maxStates2q_le_of_check (by decide) (by decide))
    exact ⟨23, ceilLog2 (maxStates2q 5), by omega, scheme_2q base G tw⟩
  | 5 =>
    have hb : ceilLog2 (maxStates2q 6) ≤ 18 :=
      ceilLog2_le (maxStates2q_le_of_check1D (by decide) (by decide))
    exact ⟨27, ceilLog2 (maxStates2q 6), by omega, scheme_2q base G tw⟩
  | d + 6 =>
    have hq : (d + 6) + 1 = d + 7 := by omega
    have hle : maxStates2q ((d + 6) + 1) ≤ 2 ^ (4 * (d + 7) - 3) := by
      rw [hq]
      exact Nat.le_trans (maxStates2q_le_simpleCap (d + 7)) (simpleCap_le_8q_budget d)
    have hb : ceilLog2 (maxStates2q ((d + 6) + 1)) ≤ 4 * (d + 7) - 3 := ceilLog2_le hle
    exact ⟨4 * ((d + 6) + 1) + 3, ceilLog2 (maxStates2q ((d + 6) + 1)), by omega,
           scheme_2q base G tw⟩

/-- Main target theorem: `Research.Question` witnessed with explicit constant `K = 8`. -/
theorem graph_ball_compression_8 : Question :=
  ⟨8, by decide, proper_compression_8⟩

/-- Tighter `7(t + 1)` uniform bound for every treewidth `t ≥ 7` (and `t ∈ {0, 1}`). -/
theorem proper_compression_7_ge_7 (n t : Nat) (hn : 1 ≤ n) (ht : 7 ≤ t)
    (G : Graph n) (tw : TreewidthAtMost G t) : HasProperCompression G (7 * (t + 1)) := by
  let base : Fin n := ⟨0, hn⟩
  match t with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => omega
  | 7 =>
    have hb : ceilLog2 (maxStates2q 8) ≤ 21 :=
      ceilLog2_le (maxStates2q_le_of_check1D (by decide) (by decide))
    exact ⟨35, ceilLog2 (maxStates2q 8), by omega, scheme_2q base G tw⟩
  | 8 =>
    have hb : ceilLog2 (maxStates2q 9) ≤ 23 :=
      ceilLog2_le (maxStates2q_le_of_check1D (by decide) (by decide))
    exact ⟨39, ceilLog2 (maxStates2q 9), by omega, scheme_2q base G tw⟩
  | 9 =>
    have hb : ceilLog2 (maxStates2q 10) ≤ 24 :=
      ceilLog2_le (maxStates2q_le_of_check1D (by decide) (by decide))
    exact ⟨43, ceilLog2 (maxStates2q 10), by omega, scheme_2q base G tw⟩
  | d + 10 =>
    have hq : (d + 10) + 1 = d + 11 := by omega
    have hle : maxStates2q ((d + 10) + 1) ≤ 2 ^ (3 * (d + 11) - 3) := by
      rw [hq]
      exact Nat.le_trans (maxStates2q_le_simpleCap (d + 11)) (simpleCap_le_7q_budget d)
    have hb : ceilLog2 (maxStates2q ((d + 10) + 1)) ≤ 3 * (d + 11) - 3 := ceilLog2_le hle
    exact ⟨4 * ((d + 10) + 1) + 3, ceilLog2 (maxStates2q ((d + 10) + 1)), by omega,
           scheme_2q base G tw⟩

private theorem chk2q_20 : checkStates2q1D 20 (2 ^ 37) = true := by decide
private theorem chk2q_21 : checkStates2q1D 21 (2 ^ 39) = true := by decide
private theorem chk2q_22 : checkStates2q1D 22 (2 ^ 40) = true := by decide
private theorem chk2q_23 : checkStates2q1D 23 (2 ^ 41) = true := by decide
private theorem chk2q_24 : checkStates2q1D 24 (2 ^ 42) = true := by decide
private theorem chk2q_25 : checkStates2q1D 25 (2 ^ 44) = true := by decide

/-- Tighter `6(t + 1)` uniform bound for every treewidth `t ≥ 19` (and `t ∈ {0, 1}`). -/
theorem proper_compression_6_ge_19 (n t : Nat) (hn : 1 ≤ n) (ht : 19 ≤ t)
    (G : Graph n) (tw : TreewidthAtMost G t) : HasProperCompression G (6 * (t + 1)) := by
  let base : Fin n := ⟨0, hn⟩
  match t with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => omega
  | 19 =>
    have hb : ceilLog2 (maxStates2q 20) ≤ 37 :=
      ceilLog2_le (maxStates2q_le_of_check1D (by decide) chk2q_20)
    exact ⟨83, ceilLog2 (maxStates2q 20), by omega, scheme_2q base G tw⟩
  | 20 =>
    have hb : ceilLog2 (maxStates2q 21) ≤ 39 :=
      ceilLog2_le (maxStates2q_le_of_check1D (by decide) chk2q_21)
    exact ⟨87, ceilLog2 (maxStates2q 21), by omega, scheme_2q base G tw⟩
  | 21 =>
    have hb : ceilLog2 (maxStates2q 22) ≤ 40 :=
      ceilLog2_le (maxStates2q_le_of_check1D (by decide) chk2q_22)
    exact ⟨91, ceilLog2 (maxStates2q 22), by omega, scheme_2q base G tw⟩
  | 22 =>
    have hb : ceilLog2 (maxStates2q 23) ≤ 41 :=
      ceilLog2_le (maxStates2q_le_of_check1D (by decide) chk2q_23)
    exact ⟨95, ceilLog2 (maxStates2q 23), by omega, scheme_2q base G tw⟩
  | 23 =>
    have hb : ceilLog2 (maxStates2q 24) ≤ 42 :=
      ceilLog2_le (maxStates2q_le_of_check1D (by decide) chk2q_24)
    exact ⟨99, ceilLog2 (maxStates2q 24), by omega, scheme_2q base G tw⟩
  | 24 =>
    have hb : ceilLog2 (maxStates2q 25) ≤ 44 :=
      ceilLog2_le (maxStates2q_le_of_check1D (by decide) chk2q_25)
    exact ⟨103, ceilLog2 (maxStates2q 25), by omega, scheme_2q base G tw⟩
  | d + 25 =>
    have hq : (d + 25) + 1 = d + 26 := by omega
    have hle : maxStates2q ((d + 25) + 1) ≤ 2 ^ (2 * (d + 26) - 3) := by
      rw [hq]
      exact Nat.le_trans (maxStates2q_le_simpleCap (d + 26)) (simpleCap_le_6q_budget d)
    have hb : ceilLog2 (maxStates2q ((d + 25) + 1)) ≤ 2 * (d + 26) - 3 := ceilLog2_le hle
    exact ⟨4 * ((d + 25) + 1) + 3, ceilLog2 (maxStates2q ((d + 25) + 1)), by omega,
           scheme_2q base G tw⟩

/-- Asymptotic `(4 + (2/3) log_2 3)(t + 1) + O(log t) ≈ 5.057(t + 1) + O(log t)` bound
    for all `t ≥ 0`. -/
theorem proper_compression_asymptotic (n t : Nat) (hn : 1 ≤ n) (G : Graph n)
    (tw : TreewidthAtMost G t) :
    HasProperCompression G
      ((4 * (t + 1) + 3) +
        ceilLog2 (simplePoly (4 * (t + 1) + 3) * 3 ^ ((2 * (t + 1) + 2) / 3))) := by
  let base : Fin n := ⟨0, hn⟩
  have h1 : maxStates2q (t + 1) ≤ simpleCap (t + 1) := maxStates2q_le_simpleCap (t + 1)
  have h2 : simpleCap (t + 1) ≤ simplePoly (4 * (t + 1) + 3) * 3 ^ ((2 * (t + 1) + 2) / 3) :=
    Nat.mul_le_mul_left _ (maxProd_le_three_pow (2 * (t + 1)))
  have hb : ceilLog2 (maxStates2q (t + 1)) ≤
      ceilLog2 (simplePoly (4 * (t + 1) + 3) * 3 ^ ((2 * (t + 1) + 2) / 3)) :=
    ceilLog2_le (Nat.le_trans (Nat.le_trans h1 h2) (le_two_pow_ceilLog2 _))
  exact ⟨4 * (t + 1) + 3, ceilLog2 (maxStates2q (t + 1)), by omega, scheme_2q base G tw⟩

end SymbolicAndFinalBounds
end Research.Compact.Improved8
