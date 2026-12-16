import Research.Proofs.Lead.CompactCard
import Research.Proofs.Lead.LevelGeometry

namespace Research.Compact.UniqueHit
open Lead Nested

section Codec

def word : Nat → Nat → List Bool
  | 0, _ => []
  | d + 1, x => decide (x % 2 = 1) :: word d (x / 2)

@[simp] theorem word_length (d x : Nat) : (word d x).length = d := by
  induction d generalizing x <;> simp [word, *]

theorem word_eq {d x y : Nat} (hx : x < 2 ^ d) (hy : y < 2 ^ d) (e : word d x = word d y) : x = y := by
  induction d generalizing x y with
  | zero => simp at *; omega
  | succ d ih =>
    simp only [word, List.cons.injEq, decide_eq_decide] at e
    simp only [Nat.pow_succ] at hx hy
    have := ih (by omega : x / 2 < 2 ^ d) (by omega : y / 2 < 2 ^ d) e.2
    rcases e with ⟨p, _⟩; omega

theorem idxOf_inj {α : Type} [DecidableEq α] {l : List α} {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (h : l.idxOf x = l.idxOf y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons z l ih =>
    by_cases x = z <;> by_cases y = z <;>
      simp_all [List.idxOf_cons, Bool.cond_eq_ite, eq_comm (a := z)]

def encodeIdx {α : Type} [DecidableEq α] (b : Nat) (xs : List α) (x : α) : List Bool :=
  word b (xs.idxOf x)

@[simp] theorem encodeIdx_length {α : Type} [DecidableEq α] (b : Nat) (xs : List α) (x : α) :
    (encodeIdx b xs x).length = b :=
  word_length b _

theorem encodeIdx_inj {α : Type} [DecidableEq α] {b : Nat} {xs : List α} {x y : α}
    (hb : xs.length ≤ 2 ^ b) (hx : x ∈ xs) (hy : y ∈ xs)
    (heq : encodeIdx b xs x = encodeIdx b xs y) : x = y := by
  have lx : xs.idxOf x < 2 ^ b := Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr hx) hb
  have ly : xs.idxOf y < 2 ^ b := Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr hy) hb
  exact idxOf_inj hx hy (word_eq lx ly heq)

end Codec

section ProductBounds

def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

def choices {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | L :: Ls => L.flatMap fun x => (choices Ls).map (x :: ·)

theorem mem_choices {α : Type} :
    ∀ {Ls : List (List α)} {xs : List α} (hlen : xs.length = Ls.length),
      (∀ i : Fin xs.length, xs[i] ∈ Ls[i.val]'(by omega)) →
      xs ∈ choices Ls
  | [], [], _, _ => by simp [choices]
  | _ :: _, [], hlen, _ => by simp at hlen
  | [], _ :: _, hlen, _ => by simp at hlen
  | L :: Ls, x :: xs, hlen, hmem => by
    have hlen' : xs.length = Ls.length := by simp at hlen; exact hlen
    simp only [choices, List.mem_flatMap, List.mem_map]
    refine ⟨x, hmem ⟨0, by simp⟩, xs, ?_, rfl⟩
    apply mem_choices hlen'
    intro i
    exact hmem ⟨i.val + 1, by simp⟩

theorem flatMap_length_eq_sum {α β : Type} (xs : List α) (f : α → List β) :
    (xs.flatMap f).length = (xs.map (fun x => (f x).length)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, ih]

theorem flatMap_length_le {α β : Type} (xs : List α) (f : α → List β) (M : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ M) :
    (xs.flatMap f).length ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (xs.length * M) M]
    exact Nat.add_le_add hx hxs

theorem choices_length {α : Type} (Ls : List (List α)) :
    (choices Ls).length = listProd (Ls.map List.length) := by
  induction Ls with
  | nil => simp [choices, listProd]
  | cons L Ls ih =>
    simp only [choices, List.map_cons, listProd]
    rw [flatMap_length_eq_sum]
    have hconst : ∀ (M : Nat) (ys : List α), (ys.map fun _ => M).sum = ys.length * M := by
      intro M ys
      induction ys with
      | nil => simp
      | cons _ ys ihy =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, ihy]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have hmap : (L.map fun x => ((choices Ls).map (x :: ·)).length) = L.map (fun _ => (choices Ls).length) := by
      apply List.map_congr_left
      intro _ _; simp
    rw [hmap, hconst, ih]

def maxProd : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | m + 5 => 3 * maxProd (m + 2)

theorem maxProd_pos (m : Nat) : 1 ≤ maxProd m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 | 1 | 2 | 3 | 4 => decide
    | m + 5 =>
      have := ih (m + 2) (by omega)
      simp only [maxProd]; omega

theorem maxProd_mono : ∀ {a b : Nat}, a ≤ b → maxProd a ≤ maxProd b := by
  intro a b hab
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    match b with
    | 0 => match a with | 0 => decide | _ + 1 => omega
    | 1 =>
      match a with
      | 0 | 1 => decide
      | a + 2 => omega
    | 2 =>
      match a with
      | 0 | 1 | 2 => decide
      | a + 3 => omega
    | 3 =>
      match a with
      | 0 | 1 | 2 | 3 => decide
      | a + 4 => omega
    | 4 =>
      match a with
      | 0 | 1 | 2 | 3 | 4 => decide
      | a + 5 => omega
    | b + 5 =>
      match a with
      | 0 => have := maxProd_pos (b + 2); simp only [maxProd]; omega
      | 1 => have := maxProd_pos (b + 2); simp only [maxProd]; omega
      | 2 =>
        have := ih (b + 2) (by omega) (a := 2) (by omega)
        simp only [maxProd] at *; omega
      | 3 =>
        have := maxProd_pos (b + 2)
        simp only [maxProd]; omega
      | 4 =>
        have := ih (b + 2) (by omega) (a := 2) (by omega)
        simp only [maxProd] at *; omega
      | a + 5 =>
        have := ih (b + 2) (by omega) (a := a + 2) (by omega)
        simp only [maxProd]; omega

private theorem two_mul_maxProd (m : Nat) (hm : 2 ≤ m) :
    2 * maxProd (m - 2) ≤ maxProd m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 | 1 => omega
    | 2 | 3 | 4 | 5 | 6 => decide
    | m + 7 =>
      have h := ih (m + 4) (by omega) (by omega)
      change 2 * maxProd (m + 2) ≤ maxProd (m + 4) at h
      change 2 * (3 * maxProd (m + 2)) ≤ 3 * maxProd (m + 4)
      omega

private theorem three_mul_maxProd (m : Nat) (hm : 3 ≤ m) :
    3 * maxProd (m - 3) ≤ maxProd m := by
  match m with
  | 0 | 1 | 2 => omega
  | 3 | 4 => decide
  | m + 5 => simp [maxProd]

theorem mul_maxProd_sub (c m : Nat) (hc : c ≤ m) :
    c * maxProd (m - c) ≤ maxProd m := by
  induction c using Nat.strongRecOn generalizing m with
  | ind c ih =>
    match c with
    | 0 => simp
    | 1 => simpa using maxProd_mono (by omega : m - 1 ≤ m)
    | 2 => exact two_mul_maxProd m hc
    | 3 => exact three_mul_maxProd m hc
    | 4 =>
      have h1 := two_mul_maxProd (m - 2) (by omega)
      have h2 := two_mul_maxProd m (by omega)
      have heq : m - 2 - 2 = m - 4 := by omega
      rw [heq] at h1
      omega
    | c + 5 =>
      have hrec := ih (c + 2) (by omega) (m - 3) (by omega)
      have hsub : m - 3 - (c + 2) = m - (c + 5) := by omega
      rw [hsub] at hrec
      have h3 := three_mul_maxProd m (by omega)
      have hlin : (c + 5) * maxProd (m - (c + 5)) ≤ 3 * ((c + 2) * maxProd (m - (c + 5))) := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (by omega : c + 5 ≤ 3 * (c + 2))
      omega

theorem prod_le_maxProd : ∀ (cs : List Nat) {m : Nat}, cs.sum ≤ m → listProd cs ≤ maxProd m
  | [], m, _ => by simpa [listProd] using maxProd_pos m
  | c :: cs, m, hsum => by
    simp only [List.sum_cons, listProd] at hsum ⊢
    have htail := prod_le_maxProd cs (m := m - c) (by omega)
    exact Nat.le_trans (Nat.mul_le_mul_left c htail) (mul_maxProd_sub c m (by omega))

theorem maxProd_le_three_pow (m : Nat) : maxProd m ≤ 3 ^ ((m + 2) / 3) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 | 1 | 2 | 3 | 4 => decide
    | m + 5 =>
      have h := ih (m + 2) (by omega)
      have hdiv : (m + 5 + 2) / 3 = (m + 2 + 2) / 3 + 1 := by omega
      rw [hdiv, Nat.pow_succ, Nat.mul_comm _ 3]
      simp only [maxProd]
      exact Nat.mul_le_mul_left 3 h

def dpRows (W : Nat) : Nat → List Nat
  | 0 => List.replicate (W + 1) 1
  | o + 1 =>
    let prev := dpRows W o
    (List.range (W + 1)).map fun w =>
      (List.range (w + 1)).foldl (fun acc c => Nat.max acc (c * prev.getD (w - c) 0)) 0

@[simp] theorem dpRows_length (W o : Nat) : (dpRows W o).length = W + 1 := by
  cases o <;> simp [dpRows]

private theorem le_foldl_max {α : Type} (xs : List α) (f : α → Nat) :
    ∀ {init : Nat}, init ≤ xs.foldl (fun acc x => Nat.max acc (f x)) init ∧
      ∀ x ∈ xs, f x ≤ xs.foldl (fun acc x => Nat.max acc (f x)) init := by
  induction xs with
  | nil => intro init; exact ⟨Nat.le_refl _, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons a xs ih =>
    intro init
    obtain ⟨h1, h2⟩ := ih (init := Nat.max init (f a))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 x hx'

private theorem foldl_max_le {α : Type} (xs : List α) (f : α → Nat) (M : Nat) :
    ∀ {init : Nat}, init ≤ M → (∀ x ∈ xs, f x ≤ M) →
      xs.foldl (fun acc x => Nat.max acc (f x)) init ≤ M := by
  induction xs with
  | nil => intro init hi _; exact hi
  | cons a xs ih =>
    intro init hi hall
    apply ih
    · exact Nat.max_le.mpr ⟨hi, hall a List.mem_cons_self⟩
    · intro x hx; exact hall x (List.mem_cons_of_mem a hx)

private theorem getD_map_range (n : Nat) (f : Nat → Nat) (i : Nat) (hi : i < n) :
    ((List.range n).map f).getD i 0 = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

theorem prod_le_dpRows (W : Nat) :
    ∀ (cs : List Nat) {w : Nat}, cs.sum ≤ w → w ≤ W →
      listProd cs ≤ (dpRows W cs.length).getD w 0
  | [], w, _, hw => by
    have hlt : w < W + 1 := by omega
    simp [listProd, dpRows, List.getD_eq_getElem?_getD, hlt]
  | c :: cs, w, hsum, hw => by
    simp only [List.sum_cons, listProd, List.length_cons] at hsum ⊢
    have ih := prod_le_dpRows W cs (w := w - c) (by omega) (by omega)
    dsimp only [dpRows]
    rw [getD_map_range (W + 1) _ w (by omega)]
    have hmem : c ∈ List.range (w + 1) := List.mem_range.mpr (by omega)
    have hstep := (le_foldl_max (List.range (w + 1))
      (fun x => x * (dpRows W cs.length).getD (w - x) 0) (init := 0)).2 c hmem
    exact Nat.le_trans (Nat.mul_le_mul_left c ih) hstep

theorem dpRows_le_maxProd (W : Nat) :
    ∀ (o : Nat) {w : Nat}, w ≤ W → (dpRows W o).getD w 0 ≤ maxProd w
  | 0, w, hw => by
    have hlt : w < W + 1 := by omega
    simp [dpRows, List.getD_eq_getElem?_getD, hlt, maxProd_pos]
  | o + 1, w, hw => by
    dsimp only [dpRows]
    rw [getD_map_range (W + 1) _ w (by omega)]
    apply foldl_max_le _ _ (maxProd w) (Nat.zero_le _)
    intro c hc
    have hcw : c ≤ w := by have := List.mem_range.mp hc; omega
    have hprev := dpRows_le_maxProd W o (w := w - c) (by omega)
    exact Nat.le_trans (Nat.mul_le_mul_left c hprev) (mul_maxProd_sub c w hcw)

end ProductBounds

section UniqueHitFibers
variable {n : Nat} {G : Graph n}

def Reach (S : Cut G) (U : VertexSet n) (w : Fin n) : Prop :=
  ∃ k y, U y ∧ level S w k y

noncomputable def minLvl (S : Cut G) (U : VertexSet n) (w : Fin n) : Nat := by
  classical
  exact if h : Reach S U w then (nat_least h).choose else 0

def UniqueHit (S : Cut G) (U : VertexSet n) (y w : Fin n) : Prop :=
  Reach S U w ∧ U y ∧ level S w (minLvl S U w) y ∧
    ∀ z, U z → level S w (minLvl S U w) z → z = y

theorem uniqueHit_disjoint {S : Cut G} {U : VertexSet n} {y₁ y₂ w : Fin n}
    (h₁ : UniqueHit S U y₁ w) (h₂ : UniqueHit S U y₂ w) : y₁ = y₂ :=
  h₂.2.2.2 y₁ h₁.2.1 h₁.2.2.1

theorem uniqueHit_wall {S : Cut G} {U : VertexSet n} {y w : Fin n}
    (h : UniqueHit S U y w) : S.wall w :=
  h.2.2.1.1

noncomputable def hitFibers (S : Cut G) (U : VertexSet n) : List (List (Fin n)) :=
  (elems U).map fun y => elems (UniqueHit S U y)

theorem nodup_elems (P : VertexSet n) : (elems P).Nodup := by
  unfold elems
  have hnd : (List.finRange n).Nodup := by
    clear P
    induction n with
    | zero => simp
    | succ m ih =>
      rw [List.finRange_succ, List.nodup_cons]
      exact ⟨by simp [Fin.succ_ne_zero], ih.map Fin.succ (fun _ _ ne e => ne (Fin.succ_inj.mp e))⟩
  exact hnd.filter _

private theorem nodup_append_disj {α : Type} {l₁ l₂ : List α}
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

private theorem nodup_flatMap_disjoint {α β : Type} {xs : List α} (f : α → List β)
    (hxs : xs.Nodup) (hf : ∀ x ∈ xs, (f x).Nodup)
    (hdisj : ∀ x ∈ xs, ∀ y ∈ xs, ∀ z, z ∈ f x → z ∈ f y → x = y) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, htail⟩ := List.nodup_cons.mp hxs
    rw [List.flatMap_cons]
    refine nodup_append_disj (hf a List.mem_cons_self)
      (ih htail (fun x hx => hf x (List.mem_cons_of_mem a hx))
        (fun x hx y hy z zx zy =>
          hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) z zx zy))
      ?_
    intro z hza hzrest
    obtain ⟨b, hb, hzb⟩ := List.mem_flatMap.mp hzrest
    have eq := hdisj a List.mem_cons_self b (List.mem_cons_of_mem a hb) z hza hzb
    exact ha (eq ▸ hb)

theorem hitFibers_sum_le (S : Cut G) (U : VertexSet n) :
    ((hitFibers S U).map List.length).sum ≤ setCard S.wall := by
  have hlen : ((hitFibers S U).map List.length).sum =
      ((elems U).flatMap (fun y => elems (UniqueHit S U y))).length := by
    rw [flatMap_length_eq_sum]
    simp [hitFibers, List.map_map, Function.comp_def]
  rw [hlen]
  have hnd : ((elems U).flatMap (fun y => elems (UniqueHit S U y))).Nodup := by
    apply nodup_flatMap_disjoint _ (nodup_elems U) (fun _ _ => nodup_elems _)
    intro y₁ _ y₂ _ w hw₁ hw₂
    exact uniqueHit_disjoint ((mem_elems _ _).mp hw₁) ((mem_elems _ _).mp hw₂)
  exact cover hnd (ys := elems S.wall) fun w hw => by
    obtain ⟨y, _, hwy⟩ := List.mem_flatMap.mp hw
    exact (mem_elems _ _).mpr (uniqueHit_wall ((mem_elems _ _).mp hwy))

theorem hitFibers_choices_le_dp (S : Cut G) (U : VertexSet n) (W : Nat)
    (hw : setCard S.wall ≤ W) :
    (choices (hitFibers S U)).length ≤ (dpRows W (elems U).length).getD (setCard S.wall) 0 := by
  rw [choices_length]
  have hlen : ((hitFibers S U).map List.length).length = (elems U).length := by simp [hitFibers]
  rw [← hlen]
  exact prod_le_dpRows W _ (hitFibers_sum_le S U) hw

theorem hitFibers_choices_le_maxProd (S : Cut G) (U : VertexSet n) :
    (choices (hitFibers S U)).length ≤ maxProd (setCard S.wall) := by
  rw [choices_length]
  exact prod_le_maxProd _ (hitFibers_sum_le S U)

theorem positive_fibers {S : Cut G} {s : Sample n} {c : Fin n} {r : Int}
    (hb : Realizes (Ball G c r) s) (hl : S.left c) (hr : Subset s.pos S.right) :
    ∃ (O : VertexSet n) (f : Fin n → Fin n) (O_list : List (Fin n)),
      let U : VertexSet n := fun x => ∃ w, O w ∧ f w = x
      Subset O S.wall ∧
      (∀ w, O w → s.pos (f w)) ∧
      Subset s.pos (core S O U) ∧
      Subset (core S O U) (Ball G c r) ∧
      (elems U).length ≤ setCard S.wall ∧
      (O = fun z => z ∈ O_list) ∧
      O_list ∈ choices (hitFibers S U) := by
  classical
  let cap w := if Within G r.toNat c w then r.toNat - dist G c w + 1 else 0
  have start : Covers (level S) s.pos cap := by
    intro x hx
    have bx := (hb.1 x hx).2
    obtain ⟨w, i, j, hw, hi, hj, _⟩ := S.split hl (hr x hx) bx
    have reach := within_mono hi (by omega : i ≤ r.toNat)
    have := (dist_spec ⟨_, hi⟩).2 _ hi
    exact ⟨w, hw, by simp [cap, reach], within_mono hj (by simp [cap, reach]; omega)⟩
  obtain ⟨v, le, cov, priv⟩ := privatize (F := level S)
    (fun w k l h x ⟨hw, hk, p⟩ => ⟨hw, by omega, within_mono p (by omega)⟩) start
  let O : VertexSet n := fun w => 0 < v w
  let f (w : Fin n) : Fin n := if h : 0 < v w then (priv w h).choose else c
  let U : VertexSet n := fun x => ∃ w, O w ∧ f w = x
  have spec (w : Fin n) (h : O w) :
      s.pos (f w) ∧ ∀ j k, level S j k (f w) → (if j = w then v j ≤ k else v j < k) := by
    simpa [O, f, h] using (priv w h).choose_spec
  have own (w : Fin n) (h : O w) : level S w (v w) (f w) := by
    obtain ⟨j, hit⟩ := cov _ (spec w h).1
    have m := (spec w h).2 j _ hit
    by_cases e : j = w
    · exact e ▸ hit
    · simp [e] at m
  have f_inj {w₁ w₂ : Fin n} (h₁ : O w₁) (h₂ : O w₂) (heq : f w₁ = f w₂) : w₁ = w₂ := by
    have hit : level S w₂ (v w₂) (f w₁) := heq ▸ own w₂ h₂
    have m := (spec w₁ h₁).2 w₂ (v w₂) hit
    by_cases e : w₂ = w₁
    · exact e.symm
    · simp [e] at m
  have uhit (w : Fin n) (h : O w) : UniqueHit S U (f w) w := by
    have hreach : Reach S U w := ⟨v w, f w, ⟨w, h, rfl⟩, own w h⟩
    let ml := (nat_least hreach).choose
    have hchoose : (∃ y, U y ∧ level S w ml y) ∧ ∀ k, (∃ y, U y ∧ level S w k y) → ml ≤ k :=
      (nat_least hreach).choose_spec
    have hmin_eq : minLvl S U w = v w := by
      have hml : minLvl S U w = ml := by simp [minLvl, hreach, ml]
      rw [hml]
      apply Nat.le_antisymm
      · exact hchoose.2 (v w) ⟨f w, ⟨w, h, rfl⟩, own w h⟩
      · obtain ⟨y, ⟨w', hw', rfl⟩, hy⟩ := hchoose.1
        have m := (spec w' hw').2 w ml hy
        by_cases e : w = w'
        · subst e; simp at m; exact m
        · simp [e] at m; omega
    refine ⟨hreach, ⟨w, h, rfl⟩, hmin_eq ▸ own w h, ?_⟩
    rintro z ⟨w', hw', rfl⟩ hz
    rw [hmin_eq] at hz
    have m := (spec w' hw').2 w (v w) hz
    by_cases e : w = w'
    · subst e; rfl
    · simp [e] at m
  let inv (y : Fin n) : Fin n := if hy : U y then hy.choose else c
  have inv_spec {y : Fin n} (hy : U y) : O (inv y) ∧ f (inv y) = y := by
    simpa [inv, hy] using hy.choose_spec
  let O_list : List (Fin n) := (elems U).map inv
  have hO_eq : O = fun z => z ∈ O_list := by
    funext z; apply propext
    constructor
    · intro hz
      have hfz : f z ∈ elems U := (mem_elems U _).mpr ⟨z, hz, rfl⟩
      have hspec := inv_spec ⟨z, hz, rfl⟩
      have heq : inv (f z) = z := f_inj hspec.1 hz hspec.2
      exact List.mem_map.mpr ⟨f z, hfz, heq⟩
    · intro hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (show z ∈ (elems U).map inv from hz)
      exact (inv_spec ((mem_elems U y).mp hy)).1
  have hU_card : (elems U).length ≤ setCard S.wall := by
    have hcov := cover (nodup_elems U) (ys := (elems S.wall).map f) fun y hy => by
      obtain ⟨w, hw, rfl⟩ := (mem_elems U y).mp hy
      exact List.mem_map.mpr ⟨w, (mem_elems S.wall w).mpr (own w hw).1, rfl⟩
    have hlen : ((elems S.wall).map f).length = setCard S.wall := by
      simp only [List.length_map]; rfl
    omega
  have hO_mem : O_list ∈ choices (hitFibers S U) := by
    apply mem_choices (by dsimp [O_list, hitFibers]; simp)
    intro i
    have hi_lt : i.val < (elems U).length := by
      have := i.isLt; dsimp [O_list] at this; simp at this; exact this
    have hy : U ((elems U)[i.val]'hi_lt) := (mem_elems U _).mp (List.getElem_mem hi_lt)
    obtain ⟨hOi, hfi⟩ := inv_spec hy
    have hm : inv ((elems U)[i.val]'hi_lt) ∈ elems (UniqueHit S U ((elems U)[i.val]'hi_lt)) := by
      apply (mem_elems _ _).mpr
      simpa [hfi] using uhit (inv _) hOi
    dsimp [O_list, hitFibers]
    simpa using hm
  refine ⟨O, f, O_list, fun w h => (own w h).1, fun w h => (spec w h).1, ?_, ?_, hU_card, hO_eq, hO_mem⟩
  · intro x hx
    obtain ⟨j, hit⟩ := cov _ hx
    refine ⟨j, hit.2.1, ?_⟩
    rintro k _ ⟨w, act, rfl⟩ seen
    have m := (spec w act).2 j k seen
    have hle : v j ≤ k := by split at m <;> omega
    exact ⟨hit.1, Nat.lt_of_lt_of_le hit.2.1 hle, within_mono hit.2.2 (Nat.sub_le_sub_right hle 1)⟩
  · rintro x ⟨w, act, all⟩
    have act0 : 0 < v w := act
    have ⟨_, hk, path⟩ := all _ _ ⟨w, act, rfl⟩ (own w act)
    have e : v w ≤ if Within G r.toNat c w then r.toNat - dist G c w + 1 else 0 := le w
    split at e
    next z =>
      have ds := dist_spec ⟨_, z⟩
      have := ds.2 _ z
      exact ⟨(hb.1 _ (spec w act).1).1, within_mono (within_join ds.1 path) (by omega)⟩
    next => omega

end UniqueHitFibers
end Research.Compact.UniqueHit
