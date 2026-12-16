import Research.Question
namespace Research.Compact.Sharp6
open Research
theorem nodup_finRange (n : Nat) : (List.finRange n).Nodup := by { induction n with | zero => { simp } | succ m ih => { rw [List.finRange_succ, List.nodup_cons]; exact ⟨by simp [Fin.succ_ne_zero], ih.map Fin.succ fun _ _ ne e => ne (Fin.succ_inj.mp e)⟩ } }
noncomputable def elems {n : Nat} (P : VertexSet n) : List (Fin n) := by { classical exact (List.finRange n).filter fun v => decide (P v) }
theorem mem_elems {n : Nat} (P : VertexSet n) (v : Fin n) : v ∈ elems P ↔ P v := by { classical simp [elems] }
theorem nodup_elems {n : Nat} (P : VertexSet n) : (elems P).Nodup := by { classical exact (nodup_finRange n).filter _ }
theorem setCard_eq {n : Nat} (P : VertexSet n) : setCard P = (elems P).length := by { classical rfl }
theorem nodup_sub_len {α : Type} [DecidableEq α] : ∀ {xs ys : List α}, xs.Nodup → (∀ x, x ∈ xs → x ∈ ys) → xs.length ≤ ys.length | [], _, _, _ => Nat.zero_le _ | a :: xs, ys, hnd, hsub => by { obtain ⟨ha, hxs⟩ := List.nodup_cons.mp hnd; have hmem : a ∈ ys := hsub a List.mem_cons_self; have hsub' : ∀ x, x ∈ xs → x ∈ ys.erase a := fun x hx => (List.mem_erase_of_ne (fun e : x = a => ha (e ▸ hx))).mpr (hsub x (List.mem_cons_of_mem a hx)); have hle := nodup_sub_len hxs hsub'; have her : (ys.erase a).length + 1 = ys.length := by { rw [List.length_erase_of_mem hmem]; have := List.length_pos_of_mem hmem; omega }; simp; omega }
theorem card_le {n : Nat} {P Q : VertexSet n} (h : Subset P Q) : setCard P ≤ setCard Q := by { rw [setCard_eq, setCard_eq]; exact nodup_sub_len (nodup_elems P) fun x hx => (mem_elems Q x).mpr (h x ((mem_elems P x).mp hx)) }
theorem card_lt {n : Nat} {P Q : VertexSet n} (h : Subset P Q) {z : Fin n} (hq : Q z) (hp : ¬ P z) : setCard P < setCard Q := by { rw [setCard_eq, setCard_eq]; have hnd : (z :: elems P).Nodup := List.nodup_cons.mpr ⟨fun hm => hp ((mem_elems P z).mp hm), nodup_elems P⟩; have hle := nodup_sub_len hnd (ys := elems Q) fun x hx => by { rcases List.mem_cons.mp hx with rfl | hx; { exact (mem_elems Q x).mpr hq }; { exact (mem_elems Q x).mpr (h x ((mem_elems P x).mp hx)) } }; simpa using hle }
theorem card_union_le {n : Nat} (P Q : VertexSet n) : setCard (fun v => P v ∨ Q v) ≤ setCard P + setCard Q := by { classical have aux : ∀ l : List (Fin n), (l.filter fun v => decide (P v ∨ Q v)).length ≤ (l.filter fun v => decide (P v)).length + (l.filter fun v => decide (Q v)).length := by { intro l; induction l with | nil => { simp } | cons a l ih => { rw [List.filter_cons, List.filter_cons, List.filter_cons]; by_cases hp : P a <;> by_cases hq : Q a <;> simp only [hp, hq, or_true, or_false, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega } }; simpa [setCard] using aux (List.finRange n) }
theorem card_empty {n : Nat} : setCard (fun _ : Fin n => False) = 0 := by { classical simp [setCard] }
theorem card_singleton {n : Nat} (x : Fin n) : setCard (fun v => v = x) = 1 := by { rw [setCard_eq]; have h1 : (elems (fun v => v = x)).length ≤ ([x] : List (Fin n)).length := nodup_sub_len (nodup_elems _) fun y hy => by { simp [(mem_elems _ y).mp hy] }; have h2 : 0 < (elems (fun v => v = x)).length := List.length_pos_of_mem ((mem_elems _ x).mpr rfl); simp at h1; omega }
theorem within_mono {n : Nat} {G : Graph n} : ∀ {r s : Nat} {u v : Fin n}, Within G r u v → r ≤ s → Within G s u v | _, 0, _, _, h, hrs => by cases Nat.le_zero.mp hrs; exact h | r, s + 1, _, _, h, hrs => if e : r = s + 1 then e ▸ h else Or.inl (within_mono h (by omega))
theorem within_trans {n : Nat} {G : Graph n} : ∀ {r s : Nat} {u v w : Fin n}, Within G r u v → Within G s v w → Within G (r + s) u w | 0, s, _, _, _, huv, hvw => by subst huv; simpa using hvw | r + 1, s, _, _, _, Or.inl h, hvw => by { rw [Nat.succ_add]; exact Or.inl (within_trans h hvw) } | r + 1, s, _, _, _, Or.inr ⟨x, hux, hxv⟩, hvw => by { rw [Nat.succ_add]; exact Or.inr ⟨x, hux, within_trans hxv hvw⟩ }
theorem within_symm {n : Nat} {G : Graph n} : ∀ {r : Nat} {u v : Fin n}, Within G r u v → Within G r v u | 0, _, _, h => h.symm | r + 1, _, _, Or.inl h => Or.inl (within_symm h) | r + 1, u, v, Or.inr ⟨x, hux, hxv⟩ => by { have hstep : Within G 1 x u := Or.inr ⟨u, G.symmetric u x hux, rfl⟩; simpa [Nat.add_comm] using within_trans (within_symm hxv) hstep }
theorem nat_least {P : Nat → Prop} (h : ∃ k, P k) : ∃ k, P k ∧ ∀ m, P m → k ≤ m := by { classical obtain ⟨k, hk⟩ := h; refine Nat.strongRecOn (motive := fun k => P k → ∃ k', P k' ∧ ∀ m, P m → k' ≤ m) k (fun k ih hk => ?_) hk; by_cases hlt : ∃ m < k, P m; { obtain ⟨m, hmk, hm⟩ := hlt; exact ih m hmk hm }; { exact ⟨k, hk, fun m hm => if hle : k ≤ m then hle else False.elim (hlt ⟨m, by omega, hm⟩)⟩ } }
structure Cut {n : Nat} (G : Graph n) where mk :: (left : VertexSet n) (right : VertexSet n) (wall : VertexSet n) (wall_left : Subset wall left) (wall_right : Subset wall right) (split : ∀ {u v : Fin n} {i : Nat}, left u → right v → Within G i u v → ∃ w l m, wall w ∧ Within G l u w ∧ Within G m w v ∧ l + m ≤ i)
def varWord : Nat → List Bool | 0 => [] | k + 1 => decide (k % 2 = 1) :: varWord (k / 2)
theorem varWord_len : ∀ {b k : Nat}, k < 2 ^ (b + 1) - 1 → (varWord k).length ≤ b | _, 0, _ => by simp [varWord] | 0, k + 1, hk => by simp at hk | b + 1, k + 1, hk => by { simp only [varWord, List.length_cons]; have h1 : k / 2 < 2 ^ (b + 1) - 1 := by { have : 2 ^ (b + 2) = 2 * 2 ^ (b + 1) := by { rw [Nat.pow_succ]; omega }; have hpos : 1 ≤ 2 ^ (b + 1) := Nat.one_le_two_pow; omega }; exact Nat.succ_le_succ (varWord_len h1) }
theorem varWord_inj : ∀ {x y : Nat}, varWord x = varWord y → x = y | 0, 0, _ => rfl | 0, _ + 1, h => by simp [varWord] at h | _ + 1, 0, h => by simp [varWord] at h | x + 1, y + 1, h => by { simp only [varWord, List.cons.injEq, decide_eq_decide] at h; have := varWord_inj h.2; omega }
def listProd : List Nat → Nat | [] => 1 | x :: xs => x * listProd xs
def choices {α : Type} : List (List α) → List (List α) | [] => [[]] | L :: Ls => L.flatMap fun x => (choices Ls).map (x :: ·)
theorem mem_choices {α : Type} : ∀ {Ls : List (List α)} {xs : List α} (hlen : xs.length = Ls.length), (∀ i : Fin xs.length, xs[i] ∈ Ls[i.val]'(by omega)) → xs ∈ choices Ls | [], [], _, _ => by simp [choices] | _ :: _, [], h, _ => by simp at h | [], _ :: _, h, _ => by simp at h | L :: Ls, x :: xs, hlen, hmem => by { have hlen' : xs.length = Ls.length := by { simpa using hlen }; simp only [choices, List.mem_flatMap, List.mem_map]; exact ⟨x, hmem ⟨0, by simp⟩, xs, mem_choices hlen' fun i => hmem ⟨i.val + 1, by simp⟩, rfl⟩ }
theorem flatMap_len_sum {α β : Type} (xs : List α) (f : α → List β) : (xs.flatMap f).length = (xs.map fun x => (f x).length).sum := by { induction xs with | nil => { simp } | cons a xs ih => { simp [ih] } }
theorem choices_len {α : Type} (Ls : List (List α)) : (choices Ls).length = listProd (Ls.map List.length) := by { induction Ls with | nil => { simp [choices, listProd] } | cons L Ls ih => { rw [choices, flatMap_len_sum, List.map_cons, listProd, ← ih]; have : ∀ xs : List α, (xs.map fun _ => (choices Ls).length).sum = xs.length * (choices Ls).length := by { intro xs; induction xs with | nil => { simp } | cons _ xs i => { simp [i, Nat.succ_mul, Nat.add_comm] } }; simpa [List.map_map, Function.comp_def] using this L } }
def maxProd : Nat → Nat | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | m + 5 => 3 * maxProd (m + 2)
theorem maxProd_mono {a b : Nat} (h : a ≤ b) : maxProd a ≤ maxProd b := by { induction h with | refl => exact Nat.le_refl _ | step _ ih => exact Nat.le_trans ih ((show ∀ k, maxProd k ≤ maxProd (k + 1) from fun k => Nat.strongRecOn k fun k ihk => match k with | 0 | 1 | 2 | 3 | 4 => by decide | m + 5 => by simp only [maxProd]; exact Nat.mul_le_mul_left 3 (ihk (m + 2) (by omega))) _) }
theorem two_mul_maxProd : ∀ m, 2 ≤ m → 2 * maxProd (m - 2) ≤ maxProd m | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => by decide | m + 7, _ => by { have ih := two_mul_maxProd (m + 4) (by omega); have hm : maxProd (m + 7) = 3 * maxProd (m + 4) := rfl; have hs : maxProd (m + 7 - 2) = 3 * maxProd (m + 4 - 2) := rfl; rw [hm, hs]; omega }
theorem mul_maxProd_le (c : Nat) : ∀ m, c ≤ m → c * maxProd (m - c) ≤ maxProd m := by { refine Nat.strongRecOn (motive := fun c => ∀ m, c ≤ m → c * maxProd (m - c) ≤ maxProd m) c fun c ih m hcm => ?_; match c with | 0 => { simp } | 1 => { simpa using maxProd_mono (by omega : m - 1 ≤ m) } | 2 => { exact two_mul_maxProd m hcm } | 3 => { match m with | 3 | 4 => { decide } | m + 5 => { exact Nat.le_refl _ } } | c + 4 => { have h2 := two_mul_maxProd m (by omega); have hrest := ih (c + 2) (by omega) (m - 2) (by omega); have hmul : (c + 4) * maxProd (m - (c + 4)) ≤ 2 * ((c + 2) * maxProd ((m - 2) - (c + 2))) := by { have heq : m - (c + 4) = (m - 2) - (c + 2) := by { omega }; rw [heq, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega) }; exact Nat.le_trans hmul (Nat.le_trans (Nat.mul_le_mul_left 2 hrest) h2) } }
theorem prod_le_maxProd : ∀ (cs : List Nat) {m : Nat}, cs.sum ≤ m → listProd cs ≤ maxProd m | [], m, _ => by simpa [listProd] using (show ∀ k, 1 ≤ maxProd k from fun k => Nat.strongRecOn k fun k ih => match k with | 0 | 1 | 2 | 3 | 4 => by decide | j + 5 => by change 1 ≤ 3 * maxProd (j + 2); have := ih (j + 2) (by omega); omega) m | c :: cs, m, hsum => by { simp only [List.sum_cons] at hsum; have h1 := prod_le_maxProd cs (m := m - c) (by omega); exact Nat.le_trans (Nat.mul_le_mul_left c h1) (mul_maxProd_le c m (by omega)) }
private theorem maxProd_add5 (m : Nat) : maxProd (m + 5) = 3 * maxProd (m + 2) := by simp [maxProd]
private theorem maxProd_vals : maxProd 4 = 4 ∧ maxProd 5 = 6 ∧ maxProd 6 = 9 ∧ maxProd 7 = 12 := by decide
def level {n : Nat} {G : Graph n} (S : Cut G) (w : Fin n) (k : Nat) (x : Fin n) : Prop := S.wall w ∧ 0 < k ∧ Within G (k - 1) w x
def sumFin {n : Nat} (v : Fin n → Nat) : Nat := ((List.finRange n).map v).sum
theorem sumFin_dec {n : Nat} (v : Fin n → Nat) (w : Fin n) (hw : 0 < v w) : sumFin (fun j => if j = w then v w - 1 else v j) < sumFin v := by { have aux : ∀ l : List (Fin n), w ∈ l → l.Nodup → (l.map fun j => if j = w then v w - 1 else v j).sum < (l.map v).sum := by { intro l hm hnd; induction l with | nil => { simp at hm } | cons a l ih => { obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd; rcases List.mem_cons.mp hm with rfl | hm; { have hsame : (l.map fun j => if j = w then v w - 1 else v j) = l.map v := List.map_congr_left fun j hj => by { simp [show j ≠ w from fun e => ha (e ▸ hj)] }; simp only [List.map_cons, ↓reduceIte, List.sum_cons, hsame]; omega }; { have hne : a ≠ w := fun e => ha (e ▸ hm); have := ih hm hl; simp [hne]; omega } } }; exact aux (List.finRange n) (List.mem_finRange w) (nodup_finRange n) }
theorem privatize {n : Nat} {G : Graph n} {S : Cut G} {P : VertexSet n} {cap : Fin n → Nat} (hcov : ∀ x, P x → ∃ w, level S w (cap w) x) : ∃ v : Fin n → Nat, (∀ w, v w ≤ cap w) ∧ (∀ x, P x → ∃ w, level S w (v w) x) ∧ ∀ w, 0 < v w → ∃ x, P x ∧ ∀ j k, level S j k x → (if j = w then v j ≤ k else v j < k) := by { classical suffices ∀ s (v : Fin n → Nat), sumFin v = s → (∀ w, v w ≤ cap w) → (∀ x, P x → ∃ w, level S w (v w) x) → ∃ v' : Fin n → Nat, (∀ w, v' w ≤ cap w) ∧ (∀ x, P x → ∃ w, level S w (v' w) x) ∧ ∀ w, 0 < v' w → ∃ x, P x ∧ ∀ j k, level S j k x → (if j = w then v' j ≤ k else v' j < k) by { exact this (sumFin cap) cap rfl (fun _ => Nat.le_refl _) hcov }; intro s; refine Nat.strongRecOn (motive := fun s => ∀ (v : Fin n → Nat), sumFin v = s → (∀ w, v w ≤ cap w) → (∀ x, P x → ∃ w, level S w (v w) x) → ∃ v' : Fin n → Nat, (∀ w, v' w ≤ cap w) ∧ (∀ x, P x → ∃ w, level S w (v' w) x) ∧ ∀ w, 0 < v' w → ∃ x, P x ∧ ∀ j k, level S j k x → (if j = w then v' j ≤ k else v' j < k)) s fun s ih v hsum hle hc => ?_; by_cases hall : ∀ w, 0 < v w → ∃ x, P x ∧ ∀ j k, level S j k x → (if j = w then v j ≤ k else v j < k); { exact ⟨v, hle, hc, hall⟩ }; { have hex : ∃ w, 0 < v w ∧ ∀ x, P x → ∃ j k, level S j k x ∧ ¬ (if j = w then v j ≤ k else v j < k) := Classical.byContradiction fun hn => hall fun w hw => Classical.byContradiction fun hx => hn ⟨w, hw, fun x hpx => Classical.byContradiction fun hj => hx ⟨x, hpx, fun j k hjk => Classical.byContradiction fun hb => hj ⟨j, k, hjk, hb⟩⟩⟩; obtain ⟨w, hw, hbad⟩ := hex; let v' : Fin n → Nat := fun j => if j = w then v w - 1 else v j; refine ih (sumFin v') (hsum ▸ sumFin_dec v w hw) v' rfl (fun j => by dsimp [v']; by_cases e : j = w <;> simp [e]; subst e; have := hle j; omega; exact hle j) fun x hpx => ?_; obtain ⟨j, k, hjk, hnot⟩ := hbad x hpx; have hk0 : 0 < k := hjk.2.1; by_cases hjw : j = w; { subst hjw; simp at hnot; exact ⟨j, hjk.1, by dsimp [v']; simp; omega, within_mono hjk.2.2 (by dsimp [v']; simp; omega)⟩ }; { simp [hjw] at hnot; exact ⟨j, hjk.1, by dsimp [v']; simp [hjw]; omega, within_mono hjk.2.2 (by dsimp [v']; simp [hjw]; omega)⟩ } } }
def Reach {n : Nat} {G : Graph n} (S : Cut G) (U : VertexSet n) (w : Fin n) : Prop := ∃ k y, U y ∧ level S w k y
noncomputable def minLvl {n : Nat} {G : Graph n} (S : Cut G) (U : VertexSet n) (w : Fin n) : Nat := by { classical exact if h : Reach S U w then (nat_least h).choose else 0 }
def UniqueHit {n : Nat} {G : Graph n} (S : Cut G) (U : VertexSet n) (y w : Fin n) : Prop := Reach S U w ∧ U y ∧ level S w (minLvl S U w) y ∧ ∀ z, U z → level S w (minLvl S U w) z → z = y
noncomputable def hitFibers {n : Nat} {G : Graph n} (S : Cut G) (U : VertexSet n) : List (List (Fin n)) := (elems U).map fun y => elems (UniqueHit S U y)
theorem hitFibers_sum_le {n : Nat} {G : Graph n} (S : Cut G) (U : VertexSet n) : ((hitFibers S U).map List.length).sum ≤ setCard S.wall := by { have hlen : ((hitFibers S U).map List.length).sum = ((elems U).flatMap fun y => elems (UniqueHit S U y)).length := by { rw [flatMap_len_sum]; simp [hitFibers, List.map_map, Function.comp_def] }; rw [hlen, setCard_eq]; have hnd : ∀ xs : List (Fin n), xs.Nodup → (xs.flatMap fun y => elems (UniqueHit S U y)).Nodup := by { intro xs hxs; induction xs with | nil => { simp } | cons a xs ih => { obtain ⟨ha, htail⟩ := List.nodup_cons.mp hxs; rw [List.flatMap_cons]; have hdisj : ∀ z, z ∈ elems (UniqueHit S U a) → z ∈ xs.flatMap (fun y => elems (UniqueHit S U y)) → False := by { intro z hza hzr; obtain ⟨b, hb, hzb⟩ := List.mem_flatMap.mp hzr; have h1 := (mem_elems _ z).mp hza; have h2 := (mem_elems _ z).mp hzb; exact ha ((h2.2.2.2 a h1.2.1 h1.2.2.1) ▸ hb) }; have app_nd : ∀ l₁ l₂ : List (Fin n), l₁.Nodup → l₂.Nodup → (∀ z, z ∈ l₁ → z ∈ l₂ → False) → (l₁ ++ l₂).Nodup := by { intro l₁ l₂ h₁ h₂ hd; induction l₁ with | nil => { simpa using h₂ } | cons x l₁ i => { obtain ⟨hx, hl₁⟩ := List.nodup_cons.mp h₁; rw [List.cons_append, List.nodup_cons]; exact ⟨fun hm => (List.mem_append.mp hm).elim hx (hd x List.mem_cons_self), i hl₁ fun z hz => hd z (List.mem_cons_of_mem x hz)⟩ } }; exact app_nd _ _ (nodup_elems _) (ih htail) hdisj } }; exact nodup_sub_len (hnd (elems U) (nodup_elems U)) fun w hw => by { obtain ⟨y, _, hwy⟩ := List.mem_flatMap.mp hw; exact (mem_elems _ _).mpr ((mem_elems _ _).mp hwy).2.2.1.1 } }
def core {n : Nat} {G : Graph n} (S : Cut G) (O U : VertexSet n) : VertexSet n := fun x => ∃ w, O w ∧ level S w (minLvl S U w) x
theorem positive_fibers {n : Nat} {G : Graph n} {S : Cut G} {s : Sample n} {c : Fin n} {r : Int} (hb : Realizes (Ball G c r) s) (hl : S.left c) (hr : Subset s.pos S.right) : ∃ (O : VertexSet n) (U : VertexSet n) (O_list : List (Fin n)), Subset O S.wall ∧ Subset U s.pos ∧ Subset s.pos (core S O U) ∧ Subset (core S O U) (Ball G c r) ∧ setCard U ≤ setCard S.wall ∧ (∀ z, O z ↔ z ∈ O_list) ∧ O_list ∈ choices (hitFibers S U) := by { classical let cap (w : Fin n) : Nat := if h : ∃ l, Within G l c w ∧ l ≤ r.toNat then r.toNat - (nat_least h).choose + 1 else 0; have hcov : ∀ x, s.pos x → ∃ w, level S w (cap w) x := by { intro x hx; obtain ⟨w, l, m, hw, hl', hm', hlm⟩ := S.split hl (hr x hx) (hb.1 x hx).2; have hex : ∃ l', Within G l' c w ∧ l' ≤ r.toNat := ⟨l, hl', by omega⟩; have hmin : (nat_least hex).choose ≤ l := (nat_least hex).choose_spec.2 l ⟨hl', by omega⟩; have hcap_eq : cap w = r.toNat - (nat_least hex).choose + 1 := by { simp [cap, hex] }; exact ⟨w, hw, by rw [hcap_eq]; omega, within_mono hm' (by rw [hcap_eq]; omega)⟩ }; obtain ⟨v, hle, hvc, hpriv⟩ := privatize hcov; let O : VertexSet n := fun w => 0 < v w; let f (w : Fin n) : Fin n := if h : O w then (hpriv w h).choose else c; let U : VertexSet n := fun x => ∃ w, O w ∧ f w = x; have hspec (w : Fin n) (h : O w) : s.pos (f w) ∧ ∀ j k, level S j k (f w) → (if j = w then v j ≤ k else v j < k) := by { simpa [O, f, h] using (hpriv w h).choose_spec }; have hown (w : Fin n) (h : O w) : level S w (v w) (f w) := by { obtain ⟨j, hj⟩ := hvc (f w) (hspec w h).1; have := (hspec w h).2 j (v j) hj; by_cases e : j = w; { subst e; exact hj }; { simp [e] at this } }; have hmin_eq (w : Fin n) (h : O w) : minLvl S U w = v w := by { have hreach : Reach S U w := ⟨v w, f w, ⟨w, h, rfl⟩, hown w h⟩; have hsp := (nat_least hreach).choose_spec; have h1 : (nat_least hreach).choose ≤ v w := hsp.2 (v w) ⟨f w, ⟨w, h, rfl⟩, hown w h⟩; obtain ⟨y, ⟨w', hw', rfl⟩, hy⟩ := hsp.1; have h2 := (hspec w' hw').2 w _ hy; have h3 : v w ≤ (nat_least hreach).choose := by { by_cases e : w = w'; { subst e; simpa using h2 }; { have hlt : v w < (nat_least hreach).choose := by { simpa [e] using h2 }; omega } }; simp only [minLvl, hreach, ↓reduceDIte]; exact Nat.le_antisymm h1 h3 }; have huh (w : Fin n) (h : O w) : UniqueHit S U (f w) w := by { have hreach : Reach S U w := ⟨v w, f w, ⟨w, h, rfl⟩, hown w h⟩; refine ⟨hreach, ⟨w, h, rfl⟩, hmin_eq w h ▸ hown w h, fun z ⟨w', hw', hz⟩ hlev => ?_⟩; subst hz; rw [hmin_eq w h] at hlev; have h2 := (hspec w' hw').2 w (v w) hlev; by_cases e : w = w'; { subst e; rfl }; { simp [e] at h2 } }; have hcardU : setCard U ≤ setCard S.wall := by { rw [setCard_eq, setCard_eq]; have hlen : (elems U).length ≤ ((elems U).map fun y => (elems (UniqueHit S U y)).length).sum := by { have aux : ∀ l : List (Fin n), (∀ y ∈ l, 1 ≤ (elems (UniqueHit S U y)).length) → l.length ≤ (l.map fun y => (elems (UniqueHit S U y)).length).sum := by { intro l hl; induction l with | nil => { simp } | cons a l ih => { have h1 := hl a List.mem_cons_self; have h2 := ih fun y hy => hl y (List.mem_cons_of_mem a hy); simp; omega } }; exact aux (elems U) fun y hy => by { obtain ⟨w, hw, rfl⟩ := (mem_elems U y).mp hy; exact List.length_pos_of_mem ((mem_elems _ _).mpr (huh w hw)) } }; have hsum := hitFibers_sum_le S U; simp only [hitFibers, List.map_map, Function.comp_def, setCard_eq] at hsum; omega }; let inv (y : Fin n) : Fin n := if h : ∃ w, O w ∧ f w = y then h.choose else c; let O_list : List (Fin n) := (elems U).map inv; have hinv (w : Fin n) (hw : O w) : inv (f w) = w := by { have hex : ∃ w', O w' ∧ f w' = f w := ⟨w, hw, rfl⟩; simp only [inv, hex, ↓reduceDIte]; have h1 := hex.choose_spec; have h2 := (hspec hex.choose h1.1).2 w (v w) (h1.2.symm ▸ hown w hw); by_cases e : w = hex.choose; { exact e.symm }; { simp [e] at h2 } }; have hcore_ball : Subset (core S O U) (Ball G c r) := by { intro x ⟨w, hw, hlev⟩; rw [hmin_eq w hw] at hlev; have hvle : v w ≤ cap w := hle w; have hcap : 0 < cap w := by { omega }; have hex : ∃ l, Within G l c w ∧ l ≤ r.toNat := Classical.byContradiction fun hn => by { simp [cap, hn] at hcap }; have hsp := (nat_least hex).choose_spec; have hr0 : 0 ≤ r := (hb.1 (f w) (hspec w hw).1).1; have hcap_eq : cap w = r.toNat - (nat_least hex).choose + 1 := by { simp [cap, hex] }; exact ⟨hr0, within_mono (within_trans hsp.1.1 hlev.2.2) (by rw [hcap_eq] at hvle; omega)⟩ }; refine ⟨O, U, O_list, fun w hw => (hown w hw).1, fun x ⟨w, hw, h⟩ => h ▸ (hspec w hw).1, fun x hx => by obtain ⟨w, hw⟩ := hvc x hx; exact ⟨w, hw.2.1, (hmin_eq w hw.2.1).symm ▸ hw⟩, hcore_ball, hcardU, fun z => ⟨fun hz => List.mem_map.mpr ⟨f z, (mem_elems U _).mpr ⟨z, hz, rfl⟩, hinv z hz⟩, fun hm => by { obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm; obtain ⟨w, hw, rfl⟩ := (mem_elems U y).mp hy; rwa [hinv w hw] }⟩, mem_choices (by simp [O_list, hitFibers]) fun i => by { change (O_list)[i.val] ∈ (hitFibers S U)[i.val]'(by simp [hitFibers]; simpa [O_list] using i.isLt); simp only [O_list, hitFibers, List.getElem_map]; have hy : (elems U)[i.val]'(by simpa [O_list] using i.isLt) ∈ elems U := List.getElem_mem _; obtain ⟨w, hw, heq⟩ := (mem_elems U _).mp hy; rw [← heq, hinv w hw]; exact (mem_elems _ _).mpr (huh w hw) }⟩ }
theorem nearest_neg {n : Nat} {G : Graph n} (S : Cut G) (s : Sample n) : ∃ V : VertexSet n, Subset V s.neg ∧ setCard V ≤ setCard S.wall ∧ ∀ z, s.neg z → S.right z → ∀ w k, S.wall w → Within G k w z → ∃ y, V y ∧ Within G k w y := by { classical let P (w : Fin n) (k : Nat) : Prop := ∃ z, s.neg z ∧ S.right z ∧ Within G k w z; let pick (w : Fin n) (h : S.wall w ∧ ∃ k, P w k) : Fin n := ((nat_least h.2).choose_spec.1).choose; let V : VertexSet n := fun y => ∃ w : Fin n, ∃ h : S.wall w ∧ ∃ k, P w k, pick w h = y; have hsub : Subset V s.neg := fun y ⟨w, h, hy⟩ => hy ▸ ((nat_least h.2).choose_spec.1).choose_spec.1; have hcard : setCard V ≤ setCard S.wall := by { rw [setCard_eq, setCard_eq]; let ws := (elems S.wall).filter fun w => decide (∃ k, P w k); have hws : ws.length ≤ (elems S.wall).length := List.length_filter_le _ _; let ys := ws.filterMap fun w => if h : S.wall w ∧ ∃ k, P w k then some (pick w h) else none; have hys : ys.length ≤ ws.length := List.length_filterMap_le _ _; have hcov : ∀ y, y ∈ elems V → y ∈ ys := by { intro y hy; obtain ⟨w, h, rfl⟩ := (mem_elems V y).mp hy; exact List.mem_filterMap.mpr ⟨w, List.mem_filter.mpr ⟨(mem_elems _ _).mpr h.1, by simp [h.2]⟩, by simp [h]⟩ }; exact Nat.le_trans (nodup_sub_len (nodup_elems V) hcov) (Nat.le_trans hys hws) }; refine ⟨V, hsub, hcard, fun z hzn hzr w k hw hwk => ?_⟩; have hex : ∃ k', P w k' := ⟨k, z, hzn, hzr, hwk⟩; have hsp := (nat_least hex).choose_spec; exact ⟨pick w ⟨hw, hex⟩, ⟨w, ⟨hw, hex⟩, rfl⟩, within_mono hsp.1.choose_spec.2.2 (hsp.2 k ⟨z, hzn, hzr, hwk⟩)⟩ }
theorem core_reconstruct {n : Nat} {G : Graph n} {S : Cut G} {s : Sample n} {O U V : VertexSet n} {c' : Fin n} {r' : Int} (hpos : Subset s.pos (core S O U)) (hneg : ∀ z, s.neg z → S.right z → ∀ w k, S.wall w → Within G k w z → ∃ y, V y ∧ Within G k w y) (hrn : Subset s.neg S.right) (hl' : S.left c') (hcore : Subset (core S O U) (Ball G c' r')) (hv : ∀ y, V y → ¬ Ball G c' r' y) : Realizes (Ball G c' r') s := by { refine ⟨fun x hx => hcore x (hpos x hx), fun z hzn hbz => ?_⟩; obtain ⟨w, l, m, hw, hl, hm, hlm⟩ := S.split hl' (hrn z hzn) hbz.2; obtain ⟨y, hyv, hwy⟩ := hneg z hzn (hrn z hzn) w m hw hm; exact hv y hyv ⟨hbz.1, within_mono (within_trans hl hwy) hlm⟩ }
def InSub {a : Nat} (F : ForestWitness a a) (p x : Fin a) : Prop := p = x ∨ StrictAncestor F p x
theorem strict_depth {a : Nat} {F : ForestWitness a a} {u v : Fin a} (h : StrictAncestor F u v) : F.depth u < F.depth v := by { induction h with | parent hp => { have := F.parent_depth _ _ hp; omega } | trans _ _ i1 i2 => { omega } }
theorem insub_depth {a : Nat} {F : ForestWitness a a} {u v : Fin a} (h : InSub F u v) : F.depth u ≤ F.depth v := h.elim (fun e => e ▸ Nat.le_refl _) (fun hs => Nat.le_of_lt (strict_depth hs))
theorem insub_trans {a : Nat} {F : ForestWitness a a} {u v w : Fin a} (h1 : InSub F u v) (h2 : InSub F v w) : InSub F u w := by { rcases h1 with rfl | h1; { exact h2 }; rcases h2 with rfl | h2; { exact Or.inr h1 }; exact Or.inr (StrictAncestor.trans h1 h2) }
theorem strict_parent_le {a : Nat} {F : ForestWitness a a} {u v p : Fin a} (h : StrictAncestor F u v) (hp : F.parent v = some p) : InSub F u p := by { induction h with | parent h' => { change F.parent _ = some _ at h'; rw [hp] at h'; cases h'; exact Or.inl rfl } | trans h1 _ _ i2 => { exact insub_trans (Or.inr h1) (i2 hp) } }
theorem strict_ex_parent {a : Nat} {F : ForestWitness a a} {u v : Fin a} (h : StrictAncestor F u v) : ∃ p, ParentStep F p v ∧ InSub F u p := by { cases hp : F.parent v with | none => { have := F.root_depth v hp; have := strict_depth h; omega } | some p => { exact ⟨p, hp, strict_parent_le h hp⟩ } }
theorem strict_ex_child {a : Nat} {F : ForestWitness a a} {u v : Fin a} (h : StrictAncestor F u v) : ∃ q, ParentStep F u q ∧ InSub F q v := by { induction h with | parent hp => { exact ⟨_, hp, Or.inl rfl⟩ } | trans _ h2 i1 _ => { obtain ⟨q, hq, hqv⟩ := i1; exact ⟨q, hq, insub_trans hqv (Or.inr h2)⟩ } }
theorem root_insub {a : Nat} (F : ForestWitness a a) (r : Fin a) (hr : ∀ v, F.parent v = none ↔ v = r) (x : Fin a) : InSub F r x := by { refine Nat.strongRecOn (motive := fun d => ∀ x, F.depth x = d → InSub F r x) (F.depth x) (fun d ih x hx => ?_) x rfl; cases hp : F.parent x with | none => { exact ((hr x).mp hp) ▸ Or.inl rfl } | some p => { have hdp := F.parent_depth p x hp; exact insub_trans (ih (F.depth p) (by omega) p rfl) (Or.inr (StrictAncestor.parent hp)) } }
theorem anc_total {a : Nat} {F : ForestWitness a a} {u v x : Fin a} (hu : InSub F u x) (hv : InSub F v x) : InSub F u v ∨ InSub F v u := by { refine Nat.strongRecOn (motive := fun d => ∀ x, F.depth x = d → InSub F u x → InSub F v x → InSub F u v ∨ InSub F v u) (F.depth x) (fun d ih x hx hu hv => ?_) x rfl hu hv; rcases hu with rfl | hu; { exact Or.inr hv }; rcases hv with rfl | hv; { exact Or.inl (Or.inr hu) }; obtain ⟨p, hp, hup⟩ := strict_ex_parent hu; have hdp := F.parent_depth p x hp; exact ih (F.depth p) (by omega) p rfl hup (strict_parent_le hv hp) }
theorem children_disj {a : Nat} {F : ForestWitness a a} {p q1 q2 x : Fin a} (h1 : ParentStep F p q1) (h2 : ParentStep F p q2) (hne : q1 ≠ q2) (hx1 : InSub F q1 x) (hx2 : InSub F q2 x) : False := by { have hd1 := F.parent_depth p q1 h1; have hd2 := F.parent_depth p q2 h2; rcases anc_total hx1 hx2 with h | h; { rcases h with rfl | hs; { exact hne rfl }; have := strict_depth hs; omega }; { rcases h with rfl | hs; { exact hne rfl }; have := strict_depth hs; omega } }
noncomputable def stepToward {a : Nat} (F : ForestWitness a a) (u v : Fin a) : Fin a := by { classical exact if h : StrictAncestor F u v then (strict_ex_child h).choose else v }
theorem stepToward_spec {a : Nat} {F : ForestWitness a a} {u v : Fin a} (h : StrictAncestor F u v) : ParentStep F u (stepToward F u v) ∧ InSub F (stepToward F u v) v := by { classical simpa [stepToward, h] using (strict_ex_child h).choose_spec }
theorem stepToward_uniq {a : Nat} {F : ForestWitness a a} {u v q : Fin a} (h : StrictAncestor F u v) (hq : ParentStep F u q) (hqv : InSub F q v) : q = stepToward F u v := by { obtain ⟨hp, hi⟩ := stepToward_spec h; exact Classical.byContradiction fun hne => children_disj hq hp hne hqv hi }
def childrenList {a : Nat} (F : ForestWitness a a) (u : Fin a) : List (Fin a) := (List.finRange a).filter fun c => decide (F.parent c = some u)
theorem mem_childrenList {a : Nat} {F : ForestWitness a a} {u c : Fin a} : c ∈ childrenList F u ↔ ParentStep F u c := by { simp [childrenList, ParentStep] }
def IsBinary {a : Nat} (F : ForestWitness a a) : Prop := ∀ u, (childrenList F u).length ≤ 2
def binEnc {a : Nat} (u : Fin a) (k : Fin (a + 1)) : Fin (a * (a + 1)) := ⟨u.val * (a + 1) + k.val, by { have : (u.val + 1) * (a + 1) ≤ a * (a + 1) := Nat.mul_le_mul_right _ u.isLt; rw [Nat.add_mul, Nat.one_mul] at this; omega }⟩
def binFst {a : Nat} (x : Fin (a * (a + 1))) : Fin a := ⟨x.val / (a + 1), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (Nat.mul_comm a (a + 1)))⟩
def binSnd {a : Nat} (x : Fin (a * (a + 1))) : Fin (a + 1) := ⟨x.val % (a + 1), Nat.mod_lt _ (Nat.succ_pos a)⟩
theorem binFst_enc {a : Nat} (u : Fin a) (k : Fin (a + 1)) : binFst (binEnc u k) = u := by { apply Fin.ext; simp only [binFst, binEnc]; rw [Nat.mul_comm u.val (a + 1), Nat.mul_add_div (Nat.succ_pos a), Nat.div_eq_of_lt k.isLt, Nat.add_zero] }
theorem binSnd_enc {a : Nat} (u : Fin a) (k : Fin (a + 1)) : binSnd (binEnc u k) = k := by { apply Fin.ext; simp only [binSnd, binEnc]; rw [Nat.mul_comm u.val (a + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt] }
theorem binEnc_fst_snd {a : Nat} (x : Fin (a * (a + 1))) : binEnc (binFst x) (binSnd x) = x := by { apply Fin.ext; simp only [binEnc, binFst, binSnd]; have := Nat.div_add_mod x.val (a + 1); rw [Nat.mul_comm]; exact this }
def baseDepthAux {a : Nat} (F : ForestWitness a a) : Nat → Fin a → Nat | 0, _ => 0 | f + 1, u => match F.parent u with | none => 0 | some p => baseDepthAux F f p + u.val + 2
def baseDepth {a : Nat} (F : ForestWitness a a) (u : Fin a) : Nat := baseDepthAux F (F.depth u) u
theorem baseDepth_le {a : Nat} (F : ForestWitness a a) : ∀ d (u : Fin a), F.depth u = d → baseDepth F u ≤ (a + 1) * d | 0, u, hd => by simp [baseDepth, hd, baseDepthAux] | d + 1, u, hd => by { simp only [baseDepth, hd, baseDepthAux]; cases hp : F.parent u with | none => { simp } | some p => { have hdp := F.parent_depth p u hp; have ih := baseDepth_le F d p (by omega); have : baseDepthAux F d p = baseDepth F p := by { simp [baseDepth, show F.depth p = d by omega] }; dsimp only; rw [this, Nat.mul_succ]; omega } }
theorem binTD {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) : ∃ (a' : Nat) (D' : TreeDecomposition n t a' G), IsBinary D'.forest := by { let par (x : Fin (a * (a + 1))) : Option (Fin (a * (a + 1))) := (let u := binFst x; let k := binSnd x; if k.val = 0 then (D.forest.parent u).map fun p => binEnc p ⟨u.val + 1, Nat.succ_lt_succ u.isLt⟩ else some (binEnc u ⟨k.val - 1, by omega⟩)); let dep (x : Fin (a * (a + 1))) : Nat := baseDepth D.forest (binFst x) + (binSnd x).val; let F' : ForestWitness (a * (a + 1)) (a * (a + 1)) := { parent := par, depth := dep, depth_lt := fun x => by { dsimp [dep]; have h1 := baseDepth_le D.forest (D.forest.depth (binFst x)) (binFst x) rfl; have h2 := D.forest.depth_lt (binFst x); have h3 := (binSnd x).isLt; have h4 : (a + 1) * D.forest.depth (binFst x) + a ≤ (a + 1) * (a - 1) + a := Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) a; have h5 : (a + 1) * (a - 1) + (a + 1) = a * (a + 1) := by { rw [← Nat.mul_succ, show (a - 1).succ = a by omega, Nat.mul_comm] }; omega }, root_depth := fun x hx => by { dsimp [par, dep] at hx ⊢; by_cases hk : (binSnd x).val = 0; { simp only [hk, ↓reduceIte, Option.map_eq_none_iff] at hx; simp [hk, baseDepth, D.forest.root_depth _ hx, baseDepthAux] }; { simp [hk] at hx } }, parent_depth := fun y x hxy => by { dsimp [par, dep] at hxy ⊢; by_cases hk : (binSnd x).val = 0; { simp only [hk, ↓reduceIte] at hxy; cases hp : D.forest.parent (binFst x) with | none => { simp [hp] at hxy } | some p => { simp only [hp, Option.map_some, Option.some.injEq] at hxy; subst hxy; rw [binFst_enc, binSnd_enc]; have hdp := D.forest.parent_depth p (binFst x) hp; simp only [baseDepth, hdp, baseDepthAux, hp, hk]; omega } }; { simp only [hk, ↓reduceIte, Option.some.injEq] at hxy; subst hxy; rw [binFst_enc, binSnd_enc]; dsimp only; omega } }}; let T' : Graph (a * (a + 1)) := ⟨fun i j => ParentStep F' i j ∨ ParentStep F' j i, fun _ _ h => h.symm, fun i h => by rcases h with h | h <;> (have := F'.parent_depth i i h; omega)⟩; let bags' (x : Fin (a * (a + 1))) : VertexSet n := D.bags (binFst x); have hchain : ∀ (u : Fin a) (k : Fin (a + 1)) (v : Fin n), D.bags u v → ∃ r, Within (Graph.mk (fun x y => T'.adj x y ∧ bags' x v ∧ bags' y v) (fun _ _ h => ⟨T'.symmetric _ _ h.1, h.2.2, h.2.1⟩) (fun _ h => T'.loopless _ h.1)) r (binEnc u k) (binEnc u ⟨0, Nat.succ_pos a⟩) := by { intro u ⟨k, hk⟩ v hv; induction k with | zero => { exact ⟨0, rfl⟩ } | succ k ih => { obtain ⟨r, hr⟩ := ih (by omega); have hstep : ParentStep F' (binEnc u ⟨k, by omega⟩) (binEnc u ⟨k + 1, hk⟩) := by { change par (binEnc u ⟨k + 1, hk⟩) = some (binEnc u ⟨k, by omega⟩); simp [par, binFst_enc, binSnd_enc] }; exact ⟨r + 1, Or.inr ⟨binEnc u ⟨k, by omega⟩, ⟨Or.inr hstep, by simp [bags', binFst_enc, hv], by simp [bags', binFst_enc, hv]⟩, hr⟩⟩ } }; refine ⟨a * (a + 1), { forest := F', root := binEnc D.root ⟨0, Nat.succ_pos a⟩, root_unique := fun x => by { constructor; { intro hx; dsimp [F', par] at hx; by_cases hk : (binSnd x).val = 0; { simp only [hk, ↓reduceIte, Option.map_eq_none_iff] at hx; have hr := (D.root_unique _).mp hx; rw [← binEnc_fst_snd x, hr]; congr 1; exact Fin.ext hk }; { simp [hk] at hx } }; { rintro rfl; simp [F', par, binFst_enc, binSnd_enc, (D.root_unique _).mpr rfl] } }, bags := bags', vertex_covered := fun v => by { obtain ⟨i, hi⟩ := D.vertex_covered v; exact ⟨binEnc i ⟨0, Nat.succ_pos a⟩, by simpa [bags', binFst_enc] using hi⟩ }, edge_covered := fun u v huv => by { obtain ⟨i, h1, h2⟩ := D.edge_covered u v huv; exact ⟨binEnc i ⟨0, Nat.succ_pos a⟩, by simpa [bags', binFst_enc] using h1, by simpa [bags', binFst_enc] using h2⟩ }, width_bound := fun x => D.width_bound (binFst x), occurrences_connected := fun v i j hi hj => by { let Gv : Graph (a * (a + 1)) := ⟨fun x y => T'.adj x y ∧ bags' x v ∧ bags' y v, fun _ _ h => ⟨T'.symmetric _ _ h.1, h.2.2, h.2.1⟩, fun _ h => T'.loopless _ h.1⟩; obtain ⟨r1, hr1⟩ := hchain (binFst i) (binSnd i) v hi; obtain ⟨r2, hr2⟩ := hchain (binFst j) (binSnd j) v hj; rw [binEnc_fst_snd i] at hr1; rw [binEnc_fst_snd j] at hr2; obtain ⟨r0, hr0⟩ := D.occurrences_connected v (binFst i) (binFst j) hi hj; have lift : ∀ {r} {x y : Fin a}, Within (Graph.mk (fun p q => (ParentStep D.forest p q ∨ ParentStep D.forest q p) ∧ D.bags p v ∧ D.bags q v) (fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩) (fun p h => by rcases h.1 with h | h <;> (have := D.forest.parent_depth p p h; omega))) r x y → ∃ r', Within Gv r' (binEnc x ⟨0, Nat.succ_pos a⟩) (binEnc y ⟨0, Nat.succ_pos a⟩) := by { intro r; induction r with | zero => { intro x y h; cases h; exact ⟨0, rfl⟩ } | succ r ih => { intro x y h; rcases h with h | ⟨z, hxz, hzy⟩; { exact ih h }; { obtain ⟨r', hr'⟩ := ih hzy; have hedge : ∀ {p q : Fin a}, ParentStep D.forest p q → D.bags p v → D.bags q v → ∃ r'', Within Gv r'' (binEnc p ⟨0, Nat.succ_pos a⟩) (binEnc q ⟨0, Nat.succ_pos a⟩) := by { intro p q hpq hpv hqv; obtain ⟨rc, hrc⟩ := hchain p ⟨q.val + 1, Nat.succ_lt_succ q.isLt⟩ v hpv; have hstep : ParentStep F' (binEnc p ⟨q.val + 1, Nat.succ_lt_succ q.isLt⟩) (binEnc q ⟨0, Nat.succ_pos a⟩) := by { change par (binEnc q ⟨0, Nat.succ_pos a⟩) = _; simp [par, binFst_enc, binSnd_enc, show D.forest.parent q = some p from hpq] }; exact ⟨rc + 1, within_trans (within_symm hrc) (Or.inr ⟨binEnc q ⟨0, Nat.succ_pos a⟩, ⟨Or.inl hstep, by simp [bags', binFst_enc, hpv], by simp [bags', binFst_enc, hqv]⟩, rfl⟩)⟩ }; rcases hxz.1 with hpq | hqp; { obtain ⟨r'', hr''⟩ := hedge hpq hxz.2.1 hxz.2.2; exact ⟨r'' + r', within_trans hr'' hr'⟩ }; { obtain ⟨r'', hr''⟩ := hedge hqp hxz.2.2 hxz.2.1; exact ⟨r'' + r', within_trans (within_symm hr'') hr'⟩ } } } }; obtain ⟨r', hr'⟩ := lift hr0; exact ⟨r1 + r' + r2, within_trans (within_trans hr1 hr') (within_symm hr2)⟩ }}, ?_⟩; intro x; let c1 : List (Fin (a * (a + 1))) := if h : (binSnd x).val + 1 < a + 1 then [binEnc (binFst x) ⟨(binSnd x).val + 1, h⟩] else []; let c2 : List (Fin (a * (a + 1))) := if h : 0 < (binSnd x).val then [binEnc ⟨(binSnd x).val - 1, by have := (binSnd x).isLt; omega⟩ ⟨0, Nat.succ_pos a⟩] else []; have hsub : ∀ y ∈ childrenList F' x, y ∈ c1 ++ c2 := by { intro y hy; have hpy : par y = some x := (mem_childrenList.mp hy); dsimp [par] at hpy; by_cases hk : (binSnd y).val = 0; { simp only [hk, ↓reduceIte] at hpy; cases hp : D.forest.parent (binFst y) with | none => { simp [hp] at hpy } | some p => { simp only [hp, Option.map_some, Option.some.injEq] at hpy; have hsnd : (binSnd x).val = (binFst y).val + 1 := by { rw [← hpy, binSnd_enc] }; have hpos : 0 < (binSnd x).val := by { omega }; apply List.mem_append_right; simp only [c2, hpos, ↓reduceDIte, List.mem_singleton]; rw [← binEnc_fst_snd y]; congr 1; { apply Fin.ext; simp; omega }; { exact Fin.ext hk } } }; { simp only [hk, ↓reduceIte, Option.some.injEq] at hpy; have hfst : binFst x = binFst y := by { rw [← hpy, binFst_enc] }; have hsnd : (binSnd x).val = (binSnd y).val - 1 := by { rw [← hpy, binSnd_enc] }; have hlt : (binSnd x).val + 1 < a + 1 := by { have := (binSnd y).isLt; omega }; apply List.mem_append_left; simp only [c1, hlt, ↓reduceDIte, List.mem_singleton]; rw [← binEnc_fst_snd y, hfst]; congr 1; apply Fin.ext; simp; omega } }; have hlen := nodup_sub_len ((nodup_finRange _).filter _) hsub; have hc1 : c1.length ≤ 1 := by { dsimp [c1]; split <;> simp }; have hc2 : c2.length ≤ 1 := by { dsimp [c2]; split <;> simp }; rw [List.length_append] at hlen; change (childrenList F' x).length ≤ 2; dsimp [childrenList] at hlen ⊢; omega }
def ActiveSub {a : Nat} (F : ForestWitness a a) (S : VertexSet a) (u : Fin a) : Prop := ∃ x, S x ∧ InSub F u x
def IsBranch {a : Nat} (F : ForestWitness a a) (S : VertexSet a) (u : Fin a) : Prop := ∃ q1 q2, ParentStep F u q1 ∧ ParentStep F u q2 ∧ q1 ≠ q2 ∧ ActiveSub F S q1 ∧ ActiveSub F S q2
def VTree {a : Nat} (F : ForestWitness a a) (S : VertexSet a) (u : Fin a) : Prop := S u ∨ IsBranch F S u
def VBrOnly {a : Nat} (F : ForestWitness a a) (S : VertexSet a) (u : Fin a) : Prop := IsBranch F S u ∧ ¬ S u
theorem vTree_active {a : Nat} {F : ForestWitness a a} {S : VertexSet a} {u : Fin a} (h : VTree F S u) : ActiveSub F S u := by { rcases h with h | ⟨q1, _, hp1, _, _, ⟨x, hx, hqx⟩, _⟩; { exact ⟨u, h, Or.inl rfl⟩ }; { exact ⟨x, hx, insub_trans (Or.inr (StrictAncestor.parent hp1)) hqx⟩ } }
noncomputable def vPar {a : Nat} (F : ForestWitness a a) (S : VertexSet a) (v : Fin a) : Option (Fin a) := by { classical exact if h : ∃ p, VTree F S p ∧ StrictAncestor F p v then let P (d : Nat) : Prop := ∃ p, VTree F S p ∧ StrictAncestor F p v ∧ F.depth p = a - d; have hex : ∃ d, P d := by { obtain ⟨p, hp, hst⟩ := h; exact ⟨a - F.depth p, p, hp, hst, by have := F.depth_lt p; omega⟩ }; some (nat_least hex).choose_spec.1.choose else none }
theorem vPar_eq_some_iff {a : Nat} {F : ForestWitness a a} {S : VertexSet a} {v p : Fin a} : vPar F S v = some p ↔ VTree F S p ∧ StrictAncestor F p v ∧ ∀ w, VTree F S w → StrictAncestor F p w → ¬ StrictAncestor F w v := by { classical constructor; { intro hv; have hex0 : ∃ q, VTree F S q ∧ StrictAncestor F q v := Classical.byContradiction fun hn => by { simp [vPar, hn] at hv }; let P (d : Nat) : Prop := ∃ q, VTree F S q ∧ StrictAncestor F q v ∧ F.depth q = a - d; have hex : ∃ d, P d := by { obtain ⟨q, hq, hst⟩ := hex0; exact ⟨a - F.depth q, q, hq, hst, by have := F.depth_lt q; omega⟩ }; simp only [vPar, hex0, ↓reduceDIte, Option.some.injEq] at hv; have hsp := (nat_least hex).choose_spec.1.choose_spec; have hmin := (nat_least hex).choose_spec.2; rw [hv] at hsp; refine ⟨hsp.1, hsp.2.1, fun w hw hpw hwv => ?_⟩; have hle := hmin (a - F.depth w) ⟨w, hw, hwv, by have := F.depth_lt w; omega⟩; have := strict_depth hpw; have := F.depth_lt w; have := F.depth_lt p; omega }; { rintro ⟨hp, hpv, hmax⟩; have hex0 : ∃ q, VTree F S q ∧ StrictAncestor F q v := ⟨p, hp, hpv⟩; let P (d : Nat) : Prop := ∃ q, VTree F S q ∧ StrictAncestor F q v ∧ F.depth q = a - d; have hex : ∃ d, P d := ⟨a - F.depth p, p, hp, hpv, by have := F.depth_lt p; omega⟩; simp only [vPar, hex0, ↓reduceDIte, Option.some.injEq]; let p' := (nat_least hex).choose_spec.1.choose; have hsp : VTree F S p' ∧ StrictAncestor F p' v ∧ F.depth p' = a - (nat_least hex).choose := (nat_least hex).choose_spec.1.choose_spec; have hmin := (nat_least hex).choose_spec.2 (a - F.depth p) ⟨p, hp, hpv, by have := F.depth_lt p; omega⟩; rcases anc_total (Or.inr hsp.2.1) (Or.inr hpv) with h | h; { rcases h with rfl | hs; { rfl }; have := strict_depth hs; have := F.depth_lt p; have := F.depth_lt p'; omega }; { rcases h with rfl | hs; { rfl }; exact False.elim (hmax p' hsp.1 hs hsp.2.1) } } }
theorem vPar_eq_none_iff {a : Nat} {F : ForestWitness a a} {S : VertexSet a} {v : Fin a} : vPar F S v = none ↔ ∀ p, VTree F S p → ¬ StrictAncestor F p v := by { classical constructor; { intro h p hp hst; have hex : ∃ q, VTree F S q ∧ StrictAncestor F q v := ⟨p, hp, hst⟩; simp [vPar, hex] at h }; { intro h; have hn : ¬ ∃ q, VTree F S q ∧ StrictAncestor F q v := fun ⟨q, hq, hst⟩ => h q hq hst; simp [vPar, hn] } }
theorem exists_vRoot {a : Nat} (F : ForestWitness a a) (r0 : Fin a) (hr0 : ∀ v, F.parent v = none ↔ v = r0) {S : VertexSet a} (hne : ∃ x, S x) : ∃ r, VTree F S r ∧ (∀ x, S x → InSub F r x) ∧ vPar F S r = none := by { classical have hex : ∃ d, ∃ u, (∀ x, S x → InSub F u x) ∧ F.depth u = a - d := ⟨a - F.depth r0, r0, fun x _ => root_insub F r0 hr0 x, by have := F.depth_lt r0; omega⟩; obtain ⟨d, ⟨r, hr1, hr2⟩, hmin⟩ := nat_least hex; have hvt : VTree F S r := by { by_cases hsr : S r; { exact Or.inl hsr }; right; obtain ⟨x0, hx0⟩ := hne; have hst0 : StrictAncestor F r x0 := (hr1 x0 hx0).resolve_left fun e => hsr (e ▸ hx0); let q1 := stepToward F r x0; obtain ⟨hp1, hq1x⟩ := stepToward_spec hst0; have hex2 : ∃ x, S x ∧ ¬ InSub F q1 x := Classical.byContradiction fun hn => by { have hall : ∀ x, S x → InSub F q1 x := fun x hx => Classical.byContradiction fun h => hn ⟨x, hx, h⟩; have hle := hmin (a - F.depth q1) ⟨q1, hall, by have := F.depth_lt q1; omega⟩; have := F.parent_depth r q1 hp1; have := F.depth_lt q1; have := F.depth_lt r; omega }; obtain ⟨x2, hx2, hnq1⟩ := hex2; have hst2 : StrictAncestor F r x2 := (hr1 x2 hx2).resolve_left fun e => hsr (e ▸ hx2); let q2 := stepToward F r x2; obtain ⟨hp2, hq2x⟩ := stepToward_spec hst2; exact ⟨q1, q2, hp1, hp2, fun e => hnq1 (e ▸ hq2x), ⟨x0, hx0, hq1x⟩, ⟨x2, hx2, hq2x⟩⟩ }; refine ⟨r, hvt, hr1, vPar_eq_none_iff.mpr fun p hp hpr => ?_⟩; rcases hp with hsp | ⟨q1, q2, hp1, hp2, hne12, ⟨s1, hs1, hq1s⟩, ⟨s2, hs2, hq2s⟩⟩; { have := insub_depth (hr1 p hsp); have := strict_depth hpr; omega }; { have hq := stepToward_spec hpr; have hr1' := insub_trans hq.2 (hr1 s1 hs1); have hr2' := insub_trans hq.2 (hr1 s2 hs2); by_cases e : stepToward F p r = q1; { exact children_disj hq.1 hp2 (e ▸ hne12) hr2' hq2s }; { exact children_disj hq.1 hp1 e hr1' hq1s } } }
theorem card_vBrOnly_lt {a : Nat} (F : ForestWitness a a) : ∀ k (S : VertexSet a), setCard S = k → (∃ x, S x) → setCard (VBrOnly F S) + 1 ≤ k := by { classical intro k; refine Nat.strongRecOn (motive := fun k => ∀ S : VertexSet a, setCard S = k → (∃ x, S x) → setCard (VBrOnly F S) + 1 ≤ k) k fun k ih S hcard hne => ?_; by_cases hbr : ∃ v, VBrOnly F S v; { have hex : ∃ d, ∃ v, VBrOnly F S v ∧ F.depth v = a - d := by { obtain ⟨v, hv⟩ := hbr; exact ⟨a - F.depth v, v, hv, by have := F.depth_lt v; omega⟩ }; obtain ⟨d, ⟨v, hv1, hv2⟩, hmin⟩ := nat_least hex; obtain ⟨⟨q1, q2, hp1, hp2, hne12, ⟨s1, hs1, hq1s⟩, ⟨s2, hs2, hq2s⟩⟩, _⟩ := hv1; let S' : VertexSet a := fun x => S x ∧ ¬ InSub F q1 x; have hsubS : Subset S' S := fun _ h => h.1; have hltS : setCard S' < setCard S := card_lt hsubS hs1 fun h => h.2 hq1s; have hneS' : ∃ x, S' x := ⟨s2, hs2, fun h => children_disj hp1 hp2 hne12 h hq2s⟩; have hbr_sub : Subset (VBrOnly F S) (fun w => w = v ∨ VBrOnly F S' w) := by { intro w hw; by_cases e : w = v; { exact Or.inl e }; right; refine ⟨?_, fun h => hw.2 h.1⟩; obtain ⟨c1, c2, hc1, hc2, hnec, ha1, ha2⟩ := hw.1; have act' : ∀ c, ParentStep F w c → ActiveSub F S c → ActiveSub F S' c := by { intro c hc ⟨y, hy, hcy⟩; by_cases hyq : InSub F q1 y; { rcases anc_total hcy hyq with h | h; { rcases anc_total (insub_trans (Or.inr (StrictAncestor.parent hc)) h) (Or.inr (StrictAncestor.parent hp1)) with h' | h'; { refine ⟨s2, ⟨hs2, fun h2 => children_disj hp1 hp2 hne12 h2 hq2s⟩, ?_⟩; have hwv : StrictAncestor F w v := by { rcases h' with rfl | hs; { exact False.elim (e rfl) }; exact hs }; have hcv : InSub F c v := by { have hst : StrictAncestor F w q1 := StrictAncestor.trans hwv (StrictAncestor.parent hp1); have hc_eq := stepToward_uniq hst hc h; have hv_eq := stepToward_uniq hst (stepToward_spec hwv).1 (insub_trans (stepToward_spec hwv).2 (Or.inr (StrictAncestor.parent hp1))); rw [hc_eq, ← hv_eq]; exact (stepToward_spec hwv).2 }; exact insub_trans hcv (insub_trans (Or.inr (StrictAncestor.parent hp2)) hq2s) }; { have hvw : StrictAncestor F v w := by { rcases h' with rfl | hs; { exact False.elim (e rfl) }; exact hs }; have hle := hmin (a - F.depth w) ⟨w, hw, by have := F.depth_lt w; omega⟩; have := strict_depth hvw; have := F.depth_lt w; have := F.depth_lt v; omega } }; { have hvw : StrictAncestor F v w := by { rcases h with rfl | hs; { change F.parent q1 = some v at hp1; change F.parent q1 = some w at hc; rw [hp1] at hc; cases hc; exact False.elim (e rfl) }; { exact match insub_trans (Or.inr (StrictAncestor.parent hp1)) (strict_parent_le hs hc) with | Or.inl he => (False.elim (e he.symm)) | Or.inr hs' => (hs') } }; have hle := hmin (a - F.depth w) ⟨w, hw, by have := F.depth_lt w; omega⟩; have := strict_depth hvw; have := F.depth_lt w; have := F.depth_lt v; omega } }; { exact ⟨y, ⟨hy, hyq⟩, hcy⟩ } }; exact ⟨c1, c2, hc1, hc2, hnec, act' c1 hc1 ha1, act' c2 hc2 ha2⟩ }; have h1 := ih (setCard S') (by omega) S' rfl hneS'; have h2 := Nat.le_trans (card_le hbr_sub) (card_union_le _ _); rw [card_singleton] at h2; omega }; { have hz : setCard (VBrOnly F S) = 0 := by { have hsub : Subset (VBrOnly F S) (fun _ => False) := fun v hv => hbr ⟨v, hv⟩; have := card_le hsub; rw [card_empty] at this; omega }; obtain ⟨x, hx⟩ := hne; have hpos : 1 ≤ setCard S := by { have := card_le (P := fun y => y = x) (Q := S) (fun y e => e ▸ hx); rw [card_singleton] at this; exact this }; omega } }
noncomputable def vEdges {a : Nat} (F : ForestWitness a a) (S : VertexSet a) : List (Fin a × Fin a) := (elems (VTree F S)).filterMap fun v => (vPar F S v).map (·, v)
theorem mem_vEdges {a : Nat} {F : ForestWitness a a} {S : VertexSet a} {p v : Fin a} : (p, v) ∈ vEdges F S ↔ VTree F S v ∧ vPar F S v = some p := by { simp only [vEdges, List.mem_filterMap, mem_elems]; constructor; { rintro ⟨w, hw, hmap⟩; cases hp : vPar F S w with | none => { simp [hp] at hmap } | some q => { simp [hp] at hmap; rcases hmap with ⟨rfl, rfl⟩; exact ⟨hw, hp⟩ } }; { rintro ⟨hv, hp⟩; exact ⟨v, hv, by simp [hp]⟩ } }
theorem mem_vEdges_prod {a : Nat} {F : ForestWitness a a} {S : VertexSet a} {e : Fin a × Fin a} : e ∈ vEdges F S ↔ VTree F S e.2 ∧ vPar F S e.2 = some e.1 := mem_vEdges
theorem vEdges_len_le {a : Nat} (F : ForestWitness a a) (r0 : Fin a) (hr0 : ∀ v, F.parent v = none ↔ v = r0) {S : VertexSet a} (hne : ∃ x, S x) : (vEdges F S).length + 2 ≤ 2 * setCard S := by { obtain ⟨r, hvt_r, _, hpar_r⟩ := exists_vRoot F r0 hr0 hne; let L := (elems (VTree F S)).filter fun v => decide (v ≠ r); have hlen1 : (vEdges F S).length ≤ L.length := by { have h1 : (vEdges F S).length = ((elems (VTree F S)).filter fun v => (vPar F S v).isSome).length := by { unfold vEdges; have aux : ∀ xs : List (Fin a), (xs.filterMap fun v => (vPar F S v).map (·, v)).length = (xs.filter fun v => (vPar F S v).isSome).length := by { intro xs; induction xs with | nil => { simp } | cons x xs ih => { cases h : vPar F S x <;> simp [ih, h] } }; exact aux _ }; rw [h1]; exact nodup_sub_len ((nodup_elems _).filter _) fun v hv => by { simp only [List.mem_filter, L, decide_eq_true_eq] at hv ⊢; exact ⟨hv.1, fun e => by subst e; simp [hpar_r] at hv⟩ } }; have hlen2 : L.length < setCard (VTree F S) := by { rw [setCard_eq]; have hnd : (r :: L).Nodup := List.nodup_cons.mpr ⟨by simp [L], (nodup_elems _).filter _⟩; have hle := nodup_sub_len hnd (ys := elems (VTree F S)) fun x hx => by { rcases List.mem_cons.mp hx with rfl | hx; { exact (mem_elems _ _).mpr hvt_r }; { exact (List.mem_filter.mp hx).1 } }; simpa using hle }; have hvt_card : setCard (VTree F S) ≤ setCard S + setCard (VBrOnly F S) := by { have hsub : Subset (VTree F S) (fun u => S u ∨ VBrOnly F S u) := fun u hu => by { classical by_cases hs : S u; { exact Or.inl hs }; exact Or.inr ⟨hu.resolve_left hs, hs⟩ }; exact Nat.le_trans (card_le hsub) (card_union_le _ _) }; have hbr := card_vBrOnly_lt F (setCard S) S rfl hne; omega }
theorem path_crosses {a : Nat} {T : Graph a} {R : Fin a → Prop} {k : Nat} {i j : Fin a} (hp : Within T k i j) (hi : R i) (hj : ¬ R j) : ∃ u v, T.adj u v ∧ R u ∧ ¬ R v := by { induction k generalizing i with | zero => { exact False.elim (hj (hp ▸ hi)) } | succ k ih => { rcases hp with h | ⟨z, hiz, hzj⟩; { exact ih h hi }; { by_cases hz : R z; { exact ih hzj hz }; exact ⟨i, z, hiz, hi, hz⟩ } } }
def regionCut {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (R : Fin a → Prop) (W : VertexSet n) (hbd : ∀ u v, (ParentStep D.forest u v ∨ ParentStep D.forest v u) → R u → ¬ R v → ∀ x, D.bags u x → D.bags v x → W x) : Cut G := { left := fun x => W x ∨ ∃ i, R i ∧ D.bags i x, right := fun x => W x ∨ ∃ j, ¬ R j ∧ D.bags j x, wall := W, wall_left := fun _ h => Or.inl h, wall_right := fun _ h => Or.inl h, split := by { have hcross : ∀ x, (∃ i, R i ∧ D.bags i x) → (∃ j, ¬ R j ∧ D.bags j x) → W x := by { rintro x ⟨i, hi, hxi⟩ ⟨j, hj, hxj⟩; obtain ⟨k, hk⟩ := D.occurrences_connected x i j hxi hxj; obtain ⟨u, v, hadj, hRu, hRv⟩ := path_crosses hk hi hj; exact hbd u v hadj.1 hRu hRv x hadj.2.1 hadj.2.2 }; intro x y k hx hy hxy; induction k generalizing x with | zero => { cases hxy; rcases hx with hw | h1; { exact ⟨y, 0, 0, hw, rfl, rfl, Nat.le_refl _⟩ }; rcases hy with hw | h2; { exact ⟨y, 0, 0, hw, rfl, rfl, Nat.le_refl _⟩ }; exact ⟨y, 0, 0, hcross y h1 h2, rfl, rfl, Nat.le_refl _⟩ } | succ k ih => { rcases hxy with h | ⟨z, hxz, hzy⟩; { obtain ⟨w, l, m, hw, hl, hm, hlm⟩ := ih hx h; exact ⟨w, l, m, hw, hl, hm, by omega⟩ }; { rcases hx with hw | h1; { exact ⟨x, 0, k + 1, hw, rfl, Or.inr ⟨z, hxz, hzy⟩, by omega⟩ }; { obtain ⟨m, hmx, hmz⟩ := D.edge_covered x z hxz; by_cases hRm : R m; { obtain ⟨w, l, m', hw, hl, hm', hlm⟩ := ih (Or.inr ⟨m, hRm, hmz⟩) hzy; exact ⟨w, l + 1, m', hw, Or.inr ⟨z, hxz, hl⟩, hm', by omega⟩ }; { exact ⟨x, 0, k + 1, hcross x h1 ⟨m, hRm, hmx⟩, rfl, Or.inr ⟨z, hxz, hzy⟩, by omega⟩ } } } } } }
theorem card_inter_lt {n t : Nat} {A B : VertexSet n} (ha : setCard A ≤ t + 1) (hb : setCard B ≤ t + 1) (hne : A ≠ B) : setCard (fun v => A v ∧ B v) ≤ t := by { classical have hex : ∃ z, (A z ∧ ¬ B z) ∨ (B z ∧ ¬ A z) := Classical.byContradiction fun h => hne (funext fun z => propext ⟨fun h1 => Classical.byContradiction fun h2 => h ⟨z, Or.inl ⟨h1, h2⟩⟩, fun h2 => Classical.byContradiction fun h1 => h ⟨z, Or.inr ⟨h2, h1⟩⟩⟩); obtain ⟨z, ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩⟩ := hex; { have := card_lt (P := fun v => A v ∧ B v) (Q := A) (fun _ h => h.1) hz1 fun h => hz2 h.2; omega }; { have := card_lt (P := fun v => A v ∧ B v) (Q := B) (fun _ h => h.2) hz1 fun h => hz2 h.1; omega } }
noncomputable def topSameBagAux {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (v : Fin a) : Nat → Fin a → Fin a | 0, u => u | f + 1, u => match D.forest.parent u with | none => u | some p => by classical exact if D.bags p = D.bags v then topSameBagAux D v f p else u
noncomputable def topSameBag {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (v : Fin a) : Fin a := topSameBagAux D v a v
theorem topSameBag_spec {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (v : Fin a) : let r := topSameBag D v; InSub D.forest r v ∧ D.bags r = D.bags v ∧ ∀ p, D.forest.parent r = some p → D.bags p ≠ D.bags v := by { classical suffices ∀ f u, D.forest.depth u ≤ f → D.bags u = D.bags v → let r := topSameBagAux D v f u; InSub D.forest r u ∧ D.bags r = D.bags v ∧ ∀ p, D.forest.parent r = some p → D.bags p ≠ D.bags v from this a v (Nat.le_of_lt (D.forest.depth_lt v)) rfl; intro f; induction f with | zero => { intro u hdu hbu; exact ⟨Or.inl rfl, hbu, fun p hp => by have := D.forest.parent_depth p u hp; omega⟩ } | succ f ih => { intro u hdu hbu; simp only [topSameBagAux]; cases hp : D.forest.parent u with | none => { exact ⟨Or.inl rfl, hbu, fun p h => by rw [hp] at h; cases h⟩ } | some p => { have hdp := D.forest.parent_depth p u hp; by_cases hbp : D.bags p = D.bags v; { simp only [hbp, ↓reduceIte]; obtain ⟨h1, h2, h3⟩ := ih p (by omega) hbp; exact ⟨insub_trans h1 (Or.inr (StrictAncestor.parent hp)), h2, h3⟩ }; { simp only [hbp, ↓reduceIte]; exact ⟨Or.inl rfl, hbu, fun q hq => by rw [hp] at hq; cases hq; exact hbp⟩ } } } }
theorem topSameBag_below {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) {u v : Fin a} (huv : StrictAncestor D.forest u v) (hne : D.bags u ≠ D.bags v) : StrictAncestor D.forest u (topSameBag D v) := by { classical suffices ∀ f x, D.forest.depth x ≤ f → StrictAncestor D.forest u x → D.bags x = D.bags v → StrictAncestor D.forest u (topSameBagAux D v f x) from this a v (Nat.le_of_lt (D.forest.depth_lt v)) huv rfl; intro f; induction f with | zero => { intro x hdx hux _; have := strict_depth hux; omega } | succ f ih => { intro x hdx hux hbx; simp only [topSameBagAux]; cases hp : D.forest.parent x with | none => { obtain ⟨q, hq, _⟩ := strict_ex_parent hux; change D.forest.parent x = some q at hq; rw [hp] at hq; cases hq } | some p => { have hdp := D.forest.parent_depth p x hp; by_cases hbp : D.bags p = D.bags v; { simp only [hbp, ↓reduceIte]; rcases strict_parent_le hux hp with rfl | hs; { exact False.elim (hne hbp) }; { exact ih p (by omega) hs hbp } }; { simp only [hbp, ↓reduceIte]; exact hux } } } }
noncomputable def botSameBag {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (pHi pLo : Fin a) : Fin a := by { classical exact if h : InSub D.forest pHi pLo then let P (d : Nat) : Prop := ∃ u, D.forest.depth u = a - d ∧ InSub D.forest pHi u ∧ InSub D.forest u pLo ∧ D.bags u = D.bags pHi; have hex : ∃ d, P d := ⟨a - D.forest.depth pHi, pHi, by have := D.forest.depth_lt pHi; omega, Or.inl rfl, h, rfl⟩; (nat_least hex).choose_spec.1.choose else pHi }
theorem botSameBag_spec {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) {pHi pLo : Fin a} (h : StrictAncestor D.forest pHi pLo) (hne : D.bags pHi ≠ D.bags pLo) : let pHi' := botSameBag D pHi pLo; InSub D.forest pHi pHi' ∧ StrictAncestor D.forest pHi' pLo ∧ D.bags pHi' = D.bags pHi ∧ D.bags (stepToward D.forest pHi' pLo) ≠ D.bags pHi' := by { classical have hi : InSub D.forest pHi pLo := Or.inr h; let P (d : Nat) : Prop := ∃ u, D.forest.depth u = a - d ∧ InSub D.forest pHi u ∧ InSub D.forest u pLo ∧ D.bags u = D.bags pHi; have hex : ∃ d, P d := ⟨a - D.forest.depth pHi, pHi, by have := D.forest.depth_lt pHi; omega, Or.inl rfl, hi, rfl⟩; have hdef : botSameBag D pHi pLo = (nat_least hex).choose_spec.1.choose := by { unfold botSameBag; rw [dif_pos hi] }; let pHi' := botSameBag D pHi pLo; have hsp : D.forest.depth pHi' = a - (nat_least hex).choose ∧ InSub D.forest pHi pHi' ∧ InSub D.forest pHi' pLo ∧ D.bags pHi' = D.bags pHi := by { simpa [pHi', ← hdef] using (nat_least hex).choose_spec.1.choose_spec }; have hmin := (nat_least hex).choose_spec.2; have hst : StrictAncestor D.forest pHi' pLo := hsp.2.2.1.resolve_left fun e => hne (by rw [← hsp.2.2.2, e]); refine ⟨hsp.2.1, hst, hsp.2.2.2, fun hqeq => ?_⟩; obtain ⟨hpq, hqlo⟩ := stepToward_spec hst; have hlt1 := D.forest.depth_lt (stepToward D.forest pHi' pLo); have hlt2 := D.forest.depth_lt pHi'; have hle := hmin (a - D.forest.depth (stepToward D.forest pHi' pLo)) ⟨stepToward D.forest pHi' pLo, by omega, insub_trans hsp.2.1 (Or.inr (StrictAncestor.parent hpq)), hqlo, hqeq.trans hsp.2.2.2⟩; have := D.forest.parent_depth _ _ hpq; omega }
def cutAboveRoot {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (r : Fin a) : Cut G := regionCut D (fun i => ¬ InSub D.forest r i) (D.bags r) fun u v hadj hRu hRv _ _ hvx => by { have hrv : InSub D.forest r v := Classical.byContradiction hRv; rcases hadj with hp | hp; { rcases hrv with rfl | hs; { exact hvx }; exact False.elim (hRu (strict_parent_le hs hp)) }; { exact False.elim (hRu (insub_trans hrv (Or.inr (StrictAncestor.parent hp)))) } }
def cutChild {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (v q : Fin a) (hq : ParentStep D.forest v q) : Cut G := regionCut D (fun i => InSub D.forest q i) (D.bags v) fun u w hadj hRu hRw _ _ hwx => by { rcases hadj with hp | hp; { exact False.elim (hRw (insub_trans hRu (Or.inr (StrictAncestor.parent hp)))) }; { rcases hRu with rfl | hs; { change D.forest.parent q = some w at hp; change D.forest.parent q = some v at hq; rw [hq] at hp; cases hp; exact hwx }; { exact False.elim (hRw (strict_parent_le hs hp)) } } }
def cutCopyAbove {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (v : Fin a) : Cut G := regionCut D (fun i => InSub D.forest (topSameBag D v) i ∧ ¬ InSub D.forest v i) (D.bags v) fun u w hadj hRu hRw _ hux hwx => by { have hv' := topSameBag_spec D v; rcases hadj with hp | hp; { have hw1 := insub_trans hRu.1 (Or.inr (StrictAncestor.parent hp)); have hw2 : InSub D.forest v w := Classical.byContradiction fun h => hRw ⟨hw1, h⟩; rcases hw2 with rfl | hs; { exact hwx }; exact False.elim (hRu.2 (strict_parent_le hs hp)) }; { rcases hRu.1 with rfl | hs; { rw [hv'.2.1] at hux; exact hux }; { exact False.elim (hRw ⟨strict_parent_le hs hp, fun h => hRu.2 (insub_trans h (Or.inr (StrictAncestor.parent hp)))⟩) } } }
noncomputable def cutCopyBelow {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (pHi pLo : Fin a) (h : StrictAncestor D.forest pHi pLo) : Cut G := by { classical exact if hne : D.bags pHi ≠ D.bags pLo then let qHi := stepToward D.forest pHi pLo; let pHi' := botSameBag D pHi pLo; let qHi' := stepToward D.forest pHi' pLo; regionCut D (fun i => InSub D.forest qHi i ∧ ¬ InSub D.forest qHi' i) (D.bags pHi) fun u w hadj hRu hRw _ hux hwx => by { have hq1 := stepToward_spec h; have hb := botSameBag_spec D h hne; have hq2 := stepToward_spec hb.2.1; rcases hadj with hp | hp; { have hw1 := insub_trans hRu.1 (Or.inr (StrictAncestor.parent hp)); have hw2 : InSub D.forest qHi' w := Classical.byContradiction fun hn => hRw ⟨hw1, hn⟩; rcases hw2 with rfl | hs; { change D.forest.parent _ = some u at hp; have hpar : D.forest.parent _ = some pHi' := hq2.1; rw [hpar] at hp; cases hp; rw [hb.2.2.1] at hux; exact hux }; { exact False.elim (hRu.2 (strict_parent_le hs hp)) } }; { rcases hRu.1 with rfl | hs; { change D.forest.parent _ = some w at hp; have hpar : D.forest.parent _ = some pHi := hq1.1; rw [hpar] at hp; cases hp; exact hwx }; { exact False.elim (hRw ⟨strict_parent_le hs hp, fun h' => hRu.2 (insub_trans h' (Or.inr (StrictAncestor.parent hp)))⟩) } } } else let qHi := stepToward D.forest pHi pLo; regionCut D (fun i => InSub D.forest qHi i ∧ ¬ InSub D.forest pLo i) (D.bags pHi) fun u w hadj hRu hRw _ _ hwx => by { have heq : D.bags pHi = D.bags pLo := Classical.byContradiction hne; have hq1 := stepToward_spec h; rcases hadj with hp | hp; { have hw1 := insub_trans hRu.1 (Or.inr (StrictAncestor.parent hp)); have hw2 : InSub D.forest pLo w := Classical.byContradiction fun hn => hRw ⟨hw1, hn⟩; rcases hw2 with rfl | hs; { rw [heq]; exact hwx }; exact False.elim (hRu.2 (strict_parent_le hs hp)) }; { rcases hRu.1 with rfl | hs; { change D.forest.parent _ = some w at hp; have hpar : D.forest.parent _ = some pHi := hq1.1; rw [hpar] at hp; cases hp; exact hwx }; { exact False.elim (hRw ⟨strict_parent_le hs hp, fun h' => hRu.2 (insub_trans h' (Or.inr (StrictAncestor.parent hp)))⟩) } } } }
noncomputable def cutBridgeTop {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (pHi pLo : Fin a) (h : StrictAncestor D.forest pHi pLo) (hne : D.bags pHi ≠ D.bags pLo) : Cut G := let pHi' := botSameBag D pHi pLo; let qHi' := stepToward D.forest pHi' pLo; regionCut D (fun i => InSub D.forest qHi' i) (fun x => D.bags pHi' x ∧ D.bags qHi' x) fun u w hadj hRu hRw _ hux hwx => by { have hb := botSameBag_spec D h hne; have hq2 := stepToward_spec hb.2.1; rcases hadj with hp | hp; { exact False.elim (hRw (insub_trans hRu (Or.inr (StrictAncestor.parent hp)))) }; { rcases hRu with rfl | hs; { change D.forest.parent _ = some w at hp; have hpar : D.forest.parent _ = some pHi' := hq2.1; rw [hpar] at hp; cases hp; exact ⟨hwx, hux⟩ }; { exact False.elim (hRw (strict_parent_le hs hp)) } } }
noncomputable def cutBridgeBot {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (pHi pLo : Fin a) (h : StrictAncestor D.forest pHi pLo) (hne : D.bags pHi ≠ D.bags pLo) : Cut G := let pLo' := topSameBag D pLo; let parLo := (strict_ex_parent (topSameBag_below D h hne)).choose; regionCut D (fun i => ¬ InSub D.forest pLo' i) (fun x => D.bags parLo x ∧ D.bags pLo' x) fun u w hadj hRu hRw _ hux hwx => by { have hpar : ParentStep D.forest parLo pLo' := (strict_ex_parent (topSameBag_below D h hne)).choose_spec.1; have hw_in : InSub D.forest pLo' w := Classical.byContradiction hRw; rcases hadj with hp | hp; { rcases hw_in with rfl | hs; { change D.forest.parent _ = some u at hp; change D.forest.parent _ = some parLo at hpar; rw [hpar] at hp; cases hp; exact ⟨hux, hwx⟩ }; { exact False.elim (hRu (strict_parent_le hs hp)) } }; { exact False.elim (hRu (insub_trans hw_in (Or.inr (StrictAncestor.parent hp)))) } }
noncomputable def cutBridge {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (pHi pLo : Fin a) (h : StrictAncestor D.forest pHi pLo) (hne : D.bags pHi ≠ D.bags pLo) : Cut G := let pHi' := botSameBag D pHi pLo; let qHi' := stepToward D.forest pHi' pLo; let pLo' := topSameBag D pLo; let parLo := (strict_ex_parent (topSameBag_below D h hne)).choose; regionCut D (fun i => InSub D.forest qHi' i ∧ ¬ InSub D.forest pLo' i) (fun x => (D.bags pHi' x ∧ D.bags qHi' x) ∨ (D.bags parLo x ∧ D.bags pLo' x)) fun u w hadj hRu hRw _ hux hwx => by { have hb := botSameBag_spec D h hne; have hq2 := stepToward_spec hb.2.1; have hpar : ParentStep D.forest parLo pLo' := (strict_ex_parent (topSameBag_below D h hne)).choose_spec.1; rcases hadj with hp | hp; { have hw1 := insub_trans hRu.1 (Or.inr (StrictAncestor.parent hp)); have hw2 : InSub D.forest pLo' w := Classical.byContradiction fun hn => hRw ⟨hw1, hn⟩; rcases hw2 with rfl | hs; { change D.forest.parent _ = some u at hp; change D.forest.parent _ = some parLo at hpar; rw [hpar] at hp; cases hp; exact Or.inr ⟨hux, hwx⟩ }; { exact False.elim (hRu.2 (strict_parent_le hs hp)) } }; { rcases hRu.1 with rfl | hs; { change D.forest.parent _ = some w at hp; have hpar' : D.forest.parent _ = some pHi' := hq2.1; rw [hpar'] at hp; cases hp; exact Or.inl ⟨hwx, hux⟩ }; { exact False.elim (hRw ⟨strict_parent_le hs hp, fun h' => hRu.2 (insub_trans h' (Or.inr (StrictAncestor.parent hp)))⟩) } } }
theorem cutBridgeTop_wall_le {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) {pHi pLo : Fin a} (h : StrictAncestor D.forest pHi pLo) (hne : D.bags pHi ≠ D.bags pLo) : setCard (cutBridgeTop D pHi pLo h hne).wall ≤ t := card_inter_lt (D.width_bound _) (D.width_bound _) (botSameBag_spec D h hne).2.2.2.symm
theorem cutBridgeBot_wall_le {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) {pHi pLo : Fin a} (h : StrictAncestor D.forest pHi pLo) (hne : D.bags pHi ≠ D.bags pLo) : setCard (cutBridgeBot D pHi pLo h hne).wall ≤ t := by { have hsp := (strict_ex_parent (topSameBag_below D h hne)).choose_spec; have hts := topSameBag_spec D pLo; exact card_inter_lt (D.width_bound _) (D.width_bound _) (fun heq => hts.2.2 _ hsp.1 (heq.trans hts.2.1)) }
noncomputable def home {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (v : Fin n) : Fin a := (D.vertex_covered v).choose
theorem home_mem {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (v : Fin n) : D.bags (home D v) v := (D.vertex_covered v).choose_spec
def sampleHomes {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (m : Sample n) : VertexSet a := fun u => ∃ x, (m.pos x ∨ m.neg x) ∧ home D x = u
theorem card_sampleHomes_le {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (m : Sample n) : setCard (sampleHomes D m) ≤ (elems m.pos).length + (elems m.neg).length := by { rw [setCard_eq]; let ys := (elems m.pos ++ elems m.neg).map (home D); have hsub : ∀ u ∈ elems (sampleHomes D m), u ∈ ys := by { intro u hu; obtain ⟨x, hx, rfl⟩ := (mem_elems _ _).mp hu; exact List.mem_map.mpr ⟨x, List.mem_append.mpr (hx.elim (fun h => Or.inl ((mem_elems _ _).mpr h)) (fun h => Or.inr ((mem_elems _ _).mpr h))), rfl⟩ }; have h1 := nodup_sub_len (nodup_elems _) hsub; simp [ys] at h1; exact h1 }
theorem locate_cut {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (hbin : IsBinary D.forest) {S : VertexSet a} (hne : ∃ u, S u) (b_c : Fin a) : (∃ v, VTree D.forest S v ∧ b_c = v) ∨ (∃ r, VTree D.forest S r ∧ vPar D.forest S r = none ∧ ¬ InSub D.forest r b_c ∧ ∀ u, S u → InSub D.forest r u) ∨ (∃ v q, S v ∧ ParentStep D.forest v q ∧ InSub D.forest q b_c ∧ ∀ u, S u → ¬ InSub D.forest q u) ∨ (∃ v, VTree D.forest S v ∧ InSub D.forest (topSameBag D v) b_c ∧ ¬ InSub D.forest v b_c ∧ ∀ u, S u → ¬ (InSub D.forest (topSameBag D v) u ∧ ¬ InSub D.forest v u)) ∨ (∃ pHi pLo, (pHi, pLo) ∈ vEdges D.forest S ∧ ∃ h : StrictAncestor D.forest pHi pLo, (∀ u, S u → ¬ (InSub D.forest (stepToward D.forest pHi pLo) u ∧ ¬ InSub D.forest pLo u)) ∧ ((∀ x, D.bags b_c x → (cutCopyBelow D pHi pLo h).left x) ∨ (∃ _ : D.bags pHi ≠ D.bags pLo, InSub D.forest (stepToward D.forest (botSameBag D pHi pLo) pLo) b_c ∧ ¬ InSub D.forest (topSameBag D pLo) b_c))) := by { classical obtain ⟨r, hvt_r, hr_all, hr_par⟩ := exists_vRoot D.forest D.root D.root_unique hne; by_cases hrc : InSub D.forest r b_c; { have hex : ∃ d, ∃ u, VTree D.forest S u ∧ InSub D.forest u b_c ∧ D.forest.depth u = a - d := ⟨a - D.forest.depth r, r, hvt_r, hrc, by have := D.forest.depth_lt r; omega⟩; obtain ⟨d, ⟨u, hu_vt, hu_c, hu_dep⟩, hmin⟩ := nat_least hex; rcases hu_c with rfl | hst_uc; { exact Or.inl ⟨u, hu_vt, rfl⟩ }; { let q := stepToward D.forest u b_c; obtain ⟨hp_uq, hq_c⟩ := stepToward_spec hst_uc; by_cases hact : ActiveSub D.forest S q; { have hexv : ∃ dv, ∃ v, VTree D.forest S v ∧ InSub D.forest q v ∧ D.forest.depth v = dv := by { obtain ⟨x, hx, hqx⟩ := hact; exact ⟨D.forest.depth x, x, Or.inl hx, hqx, rfl⟩ }; obtain ⟨dv, ⟨v, hv_vt, hqv, hv_dep⟩, hminv⟩ := nat_least hexv; have hst_uv : StrictAncestor D.forest u v := match insub_trans (Or.inr (StrictAncestor.parent hp_uq)) hqv with | Or.inl e => (by have := D.forest.parent_depth u q hp_uq; have := insub_depth hqv; subst e; omega) | Or.inr hs => (hs); have hq_eq : stepToward D.forest u v = q := (stepToward_uniq hst_uv hp_uq hqv).symm; have hpar_uv : vPar D.forest S v = some u := by { refine vPar_eq_some_iff.mpr ⟨hu_vt, hst_uv, fun w hw huw hwv => ?_⟩; have hqw : InSub D.forest q w := by { have hq' := stepToward_spec huw; have heq := stepToward_uniq hst_uv hq'.1 (insub_trans hq'.2 (Or.inr hwv)); rw [hq_eq] at heq; rw [← heq]; exact hq'.2 }; have hle := hminv (D.forest.depth w) ⟨w, hw, hqw, rfl⟩; have := strict_depth hwv; omega }; have hnoS : ∀ x, S x → ¬ (InSub D.forest q x ∧ ¬ InSub D.forest v x) := by { intro x hx ⟨hqx, hnvx⟩; have hex_anc : ∃ da, ∃ w, InSub D.forest q w ∧ InSub D.forest w v ∧ InSub D.forest w x ∧ D.forest.depth w = a - da := ⟨a - D.forest.depth q, q, Or.inl rfl, hqv, hqx, by have := D.forest.depth_lt q; omega⟩; obtain ⟨da, ⟨w, hqw, hwv, hwx, hw_dep⟩, hmina⟩ := nat_least hex_anc; have hne_wv : w ≠ v := fun e => hnvx (e ▸ hwx); have hst_wv : StrictAncestor D.forest w v := hwv.resolve_left hne_wv; have hvt_w : VTree D.forest S w := by { by_cases hsw : S w; { exact Or.inl hsw }; right; have hst_wx : StrictAncestor D.forest w x := hwx.resolve_left fun e => hsw (e ▸ hx); let c1 := stepToward D.forest w v; let c2 := stepToward D.forest w x; obtain ⟨hp1, hc1v⟩ := stepToward_spec hst_wv; obtain ⟨hp2, hc2x⟩ := stepToward_spec hst_wx; have hne12 : c1 ≠ c2 := fun e => by { have hle := hmina (a - D.forest.depth c1) ⟨c1, insub_trans hqw (Or.inr (StrictAncestor.parent hp1)), hc1v, e ▸ hc2x, by have := D.forest.depth_lt c1; omega⟩; have := D.forest.parent_depth w c1 hp1; have := D.forest.depth_lt c1; have := D.forest.depth_lt w; omega }; obtain ⟨yv, hyv, hvy⟩ := vTree_active hv_vt; exact ⟨c1, c2, hp1, hp2, hne12, ⟨yv, hyv, insub_trans hc1v hvy⟩, ⟨x, hx, hc2x⟩⟩ }; have hle := hminv (D.forest.depth w) ⟨w, hvt_w, hqw, rfl⟩; have := strict_depth hst_wv; omega }; have hnv_c : ¬ InSub D.forest v b_c := fun hvc => by { have hle := hmin (a - D.forest.depth v) ⟨v, hv_vt, hvc, by have := D.forest.depth_lt v; omega⟩; have := strict_depth hst_uv; have := D.forest.depth_lt v; have := D.forest.depth_lt u; omega }; by_cases hbag : D.bags u = D.bags v; { right; right; right; right; refine ⟨u, v, mem_vEdges.mpr ⟨hv_vt, hpar_uv⟩, hst_uv, by simpa [hq_eq] using hnoS, Or.inl fun x hx => ?_⟩; have hne_f : ¬ (D.bags u ≠ D.bags v) := fun h => h hbag; simp only [cutCopyBelow, hne_f, ↓reduceDIte, regionCut]; exact Or.inr ⟨b_c, ⟨hq_eq ▸ hq_c, hnv_c⟩, hx⟩ }; { have hb := botSameBag_spec D hst_uv hbag; have hq' := stepToward_spec hb.2.1; let qHi' := stepToward D.forest (botSameBag D u v) v; let pLo' := topSameBag D v; by_cases hq'c : InSub D.forest qHi' b_c; { by_cases hp'c : InSub D.forest pLo' b_c; { right; right; right; left; refine ⟨v, hv_vt, hp'c, hnv_c, fun x hx ⟨h1, h2⟩ => hnoS x hx ⟨?_, h2⟩⟩; have hup' := topSameBag_below D hst_uv hbag; have hqp' : InSub D.forest q pLo' := by { have hs := stepToward_spec hup'; have heq := stepToward_uniq hst_uv hs.1 (insub_trans hs.2 (topSameBag_spec D v).1); rw [hq_eq] at heq; rw [← heq]; exact hs.2 }; exact insub_trans hqp' h1 }; { right; right; right; right; exact ⟨u, v, mem_vEdges.mpr ⟨hv_vt, hpar_uv⟩, hst_uv, by simpa [hq_eq] using hnoS, Or.inr ⟨hbag, hq'c, hp'c⟩⟩ } }; { right; right; right; right; refine ⟨u, v, mem_vEdges.mpr ⟨hv_vt, hpar_uv⟩, hst_uv, by simpa [hq_eq] using hnoS, Or.inl fun x hx => ?_⟩; simp only [cutCopyBelow, dif_pos hbag, regionCut]; exact Or.inr ⟨b_c, ⟨hq_eq ▸ hq_c, hq'c⟩, hx⟩ } } }; { have hsu : S u := by { rcases hu_vt with hs | ⟨c1, c2, hp1, hp2, hne12, ha1, ha2⟩; { exact hs }; { have hlen := hbin u; have hm1 : c1 ∈ childrenList D.forest u := mem_childrenList.mpr hp1; have hm2 : c2 ∈ childrenList D.forest u := mem_childrenList.mpr hp2; have hmq : q ∈ childrenList D.forest u := mem_childrenList.mpr hp_uq; have hq12 : q = c1 ∨ q = c2 := Classical.byContradiction fun h => by { have hnd : ([q, c1, c2] : List (Fin a)).Nodup := by { simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]; exact ⟨⟨fun e => h (Or.inl e), fun e => h (Or.inr e)⟩, hne12, not_false⟩ }; have := nodup_sub_len hnd (ys := childrenList D.forest u) fun z hz => by { rcases List.mem_cons.mp hz with rfl | hz; { exact hmq }; rcases List.mem_cons.mp hz with rfl | hz; { exact hm1 }; simp at hz; subst hz; exact hm2 }; simp at this; omega }; rcases hq12 with rfl | rfl; { exact False.elim (hact ha1) }; { exact False.elim (hact ha2) } } }; right; right; left; exact ⟨u, q, hsu, hp_uq, hq_c, fun x hx hqx => hact ⟨x, hx, hqx⟩⟩ } } }; { right; left; exact ⟨r, hvt_r, hr_par, hrc, hr_all⟩ } }
noncomputable def M_at {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (m : Sample n) (v : Fin a) : List (Fin n) := by { classical exact (elems m.pos).filter fun x => decide (home D x = v ∧ ∀ y, (m.pos y ∨ m.neg y) → home D y = v → y = x) }
noncomputable def M_br {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (m : Sample n) (v : Fin a) : List (Fin n) := by { classical exact (elems m.pos).filter fun x => decide (∃ q, ParentStep D.forest v q ∧ InSub D.forest q (home D x) ∧ ∀ y, (m.pos y ∨ m.neg y) → InSub D.forest q (home D y) → y = x) }
noncomputable def M_other {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (m : Sample n) (pHi qHi : Fin a) : List (Fin n) := by { classical exact (elems m.pos).filter fun x => decide (∃ q', q' ≠ qHi ∧ ParentStep D.forest pHi q' ∧ InSub D.forest q' (home D x) ∧ ∀ y, (m.pos y ∨ m.neg y) → InSub D.forest q' (home D y) → y = x) }
noncomputable def M_edge {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (m : Sample n) (pHi pLo : Fin a) : List (Fin n) := by { classical let Fm := sampleHomes D m; exact (elems m.pos).filter fun x => decide ((if Fm pLo then x ∈ M_at D m pLo else x ∈ M_br D m pLo) ∨ (if Fm pHi then x ∈ M_at D m pHi else x ∈ M_other D m pHi (stepToward D.forest pHi pLo))) }
theorem sum_filter_le_mul {α β : Type} (L : List β) (P : List α) (R : β → α → Bool) (c : Nat) (h : ∀ x ∈ P, (L.filter fun b => R b x).length ≤ c) : (L.map fun b => (P.filter fun x => R b x).length).sum ≤ c * P.length := by { have hswap : ∀ (L' : List β) (P' : List α), (L'.map fun b => (P'.filter fun x => R b x).length).sum = (P'.map fun x => (L'.filter fun b => R b x).length).sum := by { intro L'; induction L' with | nil => { intro P'; induction P' with | nil => simp | cons _ _ ih => simpa using ih } | cons b L' ih => { intro P'; simp only [List.map_cons, List.sum_cons, ih]; induction P' with | nil => { simp } | cons x P' ihp => { rw [List.filter_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.filter_cons]; cases hbx : R b x <;> simp <;> omega } } }; rw [hswap L P]; clear hswap; induction P with | nil => { simp } | cons x P ih => { have h1 := h x List.mem_cons_self; have h2 := ih fun y hy => h y (List.mem_cons_of_mem x hy); simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]; omega } }
theorem M_at_len_le {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (m : Sample n) (v : Fin a) : (M_at D m v).length ≤ 1 := by { classical have hnd : (M_at D m v).Nodup := (nodup_elems m.pos).filter _; cases h : M_at D m v with | nil => { simp } | cons x xs => { cases xs with | nil => { simp } | cons y ys => { rw [h] at hnd; have hx : x ∈ M_at D m v := h ▸ List.mem_cons_self; have hy : y ∈ M_at D m v := h ▸ List.mem_cons_of_mem x List.mem_cons_self; simp only [M_at, List.mem_filter, mem_elems, decide_eq_true_eq] at hx hy; exact False.elim ((List.nodup_cons.mp hnd).1 (by rw [hy.2.2 x (Or.inl hx.1) hx.2.1]; exact List.mem_cons_self)) } } }
theorem M_br_len_le {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (hbin : IsBinary D.forest) (m : Sample n) (v : Fin a) : (M_br D m v).length ≤ 2 := by { classical have hnd : (M_br D m v).Nodup := (nodup_elems m.pos).filter _; let pick (x : Fin n) : Fin a := if h : ∃ q, ParentStep D.forest v q ∧ InSub D.forest q (home D x) then h.choose else v; have hsub : ∀ x ∈ M_br D m v, pick x ∈ childrenList D.forest v := by { intro x hx; simp only [M_br, List.mem_filter, mem_elems, decide_eq_true_eq] at hx; obtain ⟨q, hp, hq, _⟩ := hx.2; have hex : ∃ q', ParentStep D.forest v q' ∧ InSub D.forest q' (home D x) := ⟨q, hp, hq⟩; simp only [pick, hex, ↓reduceDIte]; exact mem_childrenList.mpr hex.choose_spec.1 }; have hinj : ∀ x ∈ M_br D m v, ∀ y ∈ M_br D m v, pick x = pick y → x = y := by { intro x hx y hy hpeq; simp only [M_br, List.mem_filter, mem_elems, decide_eq_true_eq] at hx hy; obtain ⟨qx, hpx, hqx, hux⟩ := hx.2; obtain ⟨qy, hpy, hqy, _⟩ := hy.2; have hex1 : ∃ q', ParentStep D.forest v q' ∧ InSub D.forest q' (home D x) := ⟨qx, hpx, hqx⟩; have hex2 : ∃ q', ParentStep D.forest v q' ∧ InSub D.forest q' (home D y) := ⟨qy, hpy, hqy⟩; simp only [pick, hex1, hex2, ↓reduceDIte] at hpeq; have hqeq : hex1.choose = qx := Classical.byContradiction fun hne => children_disj hex1.choose_spec.1 hpx hne hex1.choose_spec.2 hqx; exact (hux y (Or.inl hy.1) (hqeq ▸ hpeq ▸ hex2.choose_spec.2)).symm }; have hnd' : ((M_br D m v).map pick).Nodup := by { have aux : ∀ l : List (Fin n), l.Nodup → (∀ x ∈ l, ∀ y ∈ l, pick x = pick y → x = y) → (l.map pick).Nodup := by { intro l hl hi; induction l with | nil => { simp } | cons a l ih => { obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl; rw [List.map_cons, List.nodup_cons]; exact ⟨fun hm => by obtain ⟨b, hb, hba⟩ := List.mem_map.mp hm; exact ha ((hi a List.mem_cons_self b (List.mem_cons_of_mem a hb) hba.symm) ▸ hb), ih hl' fun x hx y hy => hi x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)⟩ } }; exact aux _ hnd hinj }; have hle := nodup_sub_len hnd' fun q hq => by { obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq; exact hsub x hx }; rw [List.length_map] at hle; exact Nat.le_trans hle (hbin v) }
theorem M_other_len_le {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (hbin : IsBinary D.forest) (m : Sample n) (pHi qHi : Fin a) (hq : ParentStep D.forest pHi qHi) : (M_other D m pHi qHi).length ≤ 1 := by { classical have hnd : (M_other D m pHi qHi).Nodup := (nodup_elems m.pos).filter _; cases h : M_other D m pHi qHi with | nil => { simp } | cons x xs => { cases xs with | nil => { simp } | cons y ys => { rw [h] at hnd; have hx : x ∈ M_other D m pHi qHi := h ▸ List.mem_cons_self; have hy : y ∈ M_other D m pHi qHi := h ▸ List.mem_cons_of_mem x List.mem_cons_self; simp only [M_other, List.mem_filter, mem_elems, decide_eq_true_eq] at hx hy; obtain ⟨qx, hnqx, hpx, hix, hux⟩ := hx.2; obtain ⟨qy, hnqy, hpy, hiy, _⟩ := hy.2; have hqeq : qx = qy := Classical.byContradiction fun hne => by { have hnd3 : ([qHi, qx, qy] : List (Fin a)).Nodup := by { simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]; exact ⟨⟨hnqx.symm, hnqy.symm⟩, hne, not_false⟩ }; have hle := nodup_sub_len hnd3 (ys := childrenList D.forest pHi) fun z hz => by { rcases List.mem_cons.mp hz with rfl | hz; { exact mem_childrenList.mpr hq }; rcases List.mem_cons.mp hz with rfl | hz; { exact mem_childrenList.mpr hpx }; simp at hz; subst hz; exact mem_childrenList.mpr hpy }; have := hbin pHi; simp at hle; omega }; exact False.elim ((List.nodup_cons.mp hnd).1 (by rw [hux y (Or.inl hy.1) (hqeq ▸ hiy)]; exact List.mem_cons_self)) } } }
theorem M_edge_len_le {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (hbin : IsBinary D.forest) (m : Sample n) {pHi pLo : Fin a} (h : StrictAncestor D.forest pHi pLo) : (M_edge D m pHi pLo).length ≤ 3 := by { classical let L1 := if sampleHomes D m pLo then M_at D m pLo else M_br D m pLo; let L2 := if sampleHomes D m pHi then M_at D m pHi else M_other D m pHi (stepToward D.forest pHi pLo); have hsub : ∀ x ∈ M_edge D m pHi pLo, x ∈ L1 ++ L2 := by { intro x hx; simp only [M_edge, List.mem_filter, decide_eq_true_eq] at hx; exact List.mem_append.mpr (hx.2.elim (fun h1 => Or.inl (by dsimp [L1]; split <;> simp_all)) (fun h2 => Or.inr (by dsimp [L2]; split <;> simp_all))) }; have h1 : L1.length ≤ 2 := by { dsimp [L1]; by_cases hlo : sampleHomes D m pLo; { simp only [hlo, ↓reduceIte]; exact Nat.le_trans (M_at_len_le D m pLo) (by omega) }; { simp only [hlo, ↓reduceIte]; exact M_br_len_le D hbin m pLo } }; have h2 : L2.length ≤ 1 := by { dsimp [L2]; by_cases hhi : sampleHomes D m pHi; { simp only [hhi, ↓reduceIte]; exact M_at_len_le D m pHi }; { simp only [hhi, ↓reduceIte]; exact M_other_len_le D hbin m pHi _ (stepToward_spec h).1 } }; have := nodup_sub_len ((nodup_elems m.pos).filter _) hsub; rw [List.length_append] at this; change (M_edge D m pHi pLo).length ≤ 3; dsimp [M_edge] at this ⊢; omega }
theorem sum_M_at_le {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (m : Sample n) : ((elems (sampleHomes D m)).map fun v => (M_at D m v).length).sum ≤ (elems m.pos).length := by { classical have := sum_filter_le_mul (elems (sampleHomes D m)) (elems m.pos) (fun v x => decide (home D x = v ∧ ∀ y, (m.pos y ∨ m.neg y) → home D y = v → y = x)) 1 fun x _ => by { have hsub : ∀ v ∈ (elems (sampleHomes D m)).filter (fun v => decide (home D x = v ∧ ∀ y, (m.pos y ∨ m.neg y) → home D y = v → y = x)), v ∈ [home D x] := by { intro v hv; simp only [List.mem_filter, decide_eq_true_eq] at hv; simp [hv.2.1] }; exact Nat.le_trans (nodup_sub_len ((nodup_elems _).filter _) hsub) (by simp) }; simpa [M_at] using this }
theorem M_br_unique_node {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (m : Sample n) {v1 v2 : Fin a} {x : Fin n} (h1 : VBrOnly D.forest (sampleHomes D m) v1) (h2 : VBrOnly D.forest (sampleHomes D m) v2) (hx1 : x ∈ M_br D m v1) (hx2 : x ∈ M_br D m v2) : v1 = v2 := by { classical simp only [M_br, List.mem_filter, mem_elems, decide_eq_true_eq] at hx1 hx2; obtain ⟨q1, hp1, hq1x, hu1⟩ := hx1.2; obtain ⟨q2, hp2, hq2x, hu2⟩ := hx2.2; have h1x : InSub D.forest v1 (home D x) := insub_trans (Or.inr (StrictAncestor.parent hp1)) hq1x; have h2x : InSub D.forest v2 (home D x) := insub_trans (Or.inr (StrictAncestor.parent hp2)) hq2x; rcases anc_total h1x h2x with h | h; { rcases h with rfl | hs; { rfl }; obtain ⟨c1, c2, hc1, hc2, hnec, ⟨_, ⟨y1, hy1, rfl⟩, hc1y⟩, ⟨_, ⟨y2, hy2, rfl⟩, hc2y⟩⟩ := h2.1; have hq1v2 : InSub D.forest q1 v2 := by { have hst : StrictAncestor D.forest v1 (home D x) := StrictAncestor.trans hs (h2x.resolve_left fun e => h2.2 ⟨x, Or.inl hx1.1, e.symm⟩); have hq := stepToward_spec hs; have he1 := stepToward_uniq hst hp1 hq1x; have he2 := stepToward_uniq hst hq.1 (insub_trans hq.2 h2x); rw [he1, ← he2]; exact hq.2 }; have e1 := hu1 y1 hy1 (insub_trans hq1v2 (insub_trans (Or.inr (StrictAncestor.parent hc1)) hc1y)); have e2 := hu1 y2 hy2 (insub_trans hq1v2 (insub_trans (Or.inr (StrictAncestor.parent hc2)) hc2y)); subst e1; subst e2; exact False.elim (children_disj hc1 hc2 hnec hc1y hc2y) }; { rcases h with rfl | hs; { rfl }; obtain ⟨c1, c2, hc1, hc2, hnec, ⟨_, ⟨y1, hy1, rfl⟩, hc1y⟩, ⟨_, ⟨y2, hy2, rfl⟩, hc2y⟩⟩ := h1.1; have hq2v1 : InSub D.forest q2 v1 := by { have hst : StrictAncestor D.forest v2 (home D x) := StrictAncestor.trans hs (h1x.resolve_left fun e => h1.2 ⟨x, Or.inl hx1.1, e.symm⟩); have hq := stepToward_spec hs; have he1 := stepToward_uniq hst hp2 hq2x; have he2 := stepToward_uniq hst hq.1 (insub_trans hq.2 h1x); rw [he1, ← he2]; exact hq.2 }; have e1 := hu2 y1 hy1 (insub_trans hq2v1 (insub_trans (Or.inr (StrictAncestor.parent hc1)) hc1y)); have e2 := hu2 y2 hy2 (insub_trans hq2v1 (insub_trans (Or.inr (StrictAncestor.parent hc2)) hc2y)); subst e1; subst e2; exact False.elim (children_disj hc1 hc2 hnec hc1y hc2y) } }
theorem sum_M_br_le {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (m : Sample n) : ((elems (VBrOnly D.forest (sampleHomes D m))).map fun v => (M_br D m v).length).sum ≤ (elems m.pos).length := by { classical have := sum_filter_le_mul (elems (VBrOnly D.forest (sampleHomes D m))) (elems m.pos) (fun v x => decide (x ∈ M_br D m v)) 1 fun x _ => by { have hnd := (nodup_elems (VBrOnly D.forest (sampleHomes D m))).filter (fun v => decide (x ∈ M_br D m v)); cases h : (elems (VBrOnly D.forest (sampleHomes D m))).filter (fun v => decide (x ∈ M_br D m v)) with | nil => { simp } | cons v1 vs => { cases vs with | nil => { simp } | cons v2 _ => { rw [h] at hnd; have hv1 : v1 ∈ (elems (VBrOnly D.forest (sampleHomes D m))).filter (fun v => decide (x ∈ M_br D m v)) := h ▸ List.mem_cons_self; have hv2 : v2 ∈ (elems (VBrOnly D.forest (sampleHomes D m))).filter (fun v => decide (x ∈ M_br D m v)) := h ▸ List.mem_cons_of_mem v1 List.mem_cons_self; simp only [List.mem_filter, mem_elems, decide_eq_true_eq] at hv1 hv2; exact False.elim ((List.nodup_cons.mp hnd).1 (by rw [M_br_unique_node D m hv1.1 hv2.1 hv1.2 hv2.2]; exact List.mem_cons_self)) } } }; have heq : ∀ v, (M_br D m v).length = ((elems m.pos).filter fun x => decide (x ∈ M_br D m v)).length := fun v => by { congr 1; dsimp only [M_br]; exact List.filter_congr fun x hx => by simp [List.mem_filter, hx] }; simpa [heq] using this }
theorem vEdge_stepToward_inj {a : Nat} {F : ForestWitness a a} {S : VertexSet a} {u v1 v2 : Fin a} (h1 : (u, v1) ∈ vEdges F S) (h2 : (u, v2) ∈ vEdges F S) (heq : stepToward F u v1 = stepToward F u v2) : v1 = v2 := by { classical have hm1 := mem_vEdges.mp h1; have hm2 := mem_vEdges.mp h2; have hp1 := vPar_eq_some_iff.mp hm1.2; have hp2 := vPar_eq_some_iff.mp hm2.2; have hq1 := stepToward_spec hp1.2.1; have hq2 := stepToward_spec hp2.2.1; exact Classical.byContradiction fun hne => by { obtain ⟨x1, hx1, hv1x⟩ := vTree_active hm1.1; obtain ⟨x2, hx2, hv2x⟩ := vTree_active hm2.1; have hlt_q := F.depth_lt (stepToward F u v1); have hhex : ∃ d, ∃ w, InSub F (stepToward F u v1) w ∧ InSub F w v1 ∧ InSub F w v2 ∧ F.depth w = a - d := ⟨a - F.depth (stepToward F u v1), stepToward F u v1, Or.inl rfl, hq1.2, heq ▸ hq2.2, by omega⟩; obtain ⟨d, ⟨w, hqw, hw1, hw2, hdw⟩, hmin⟩ := nat_least hhex; have hst_uw : StrictAncestor F u w := (insub_trans (Or.inr (StrictAncestor.parent hq1.1)) hqw).resolve_left fun e => by { have := F.parent_depth _ _ hq1.1; have := insub_depth hqw; subst e; omega }; rcases hw1 with he1' | hs1; { exact hp2.2.2 v1 hm1.1 (he1' ▸ hst_uw) ((he1' ▸ hw2).resolve_left hne) }; { rcases hw2 with he2' | hs2; { exact hp1.2.2 v2 hm2.1 (he2' ▸ hst_uw) (he2' ▸ hs1) }; { have hvt_w : VTree F S w := by { by_cases hsw : S w; { exact Or.inl hsw }; right; let c1 := stepToward F w v1; let c2 := stepToward F w v2; obtain ⟨hc1, h1'⟩ := stepToward_spec hs1; obtain ⟨hc2, h2'⟩ := stepToward_spec hs2; have hne12 : c1 ≠ c2 := fun e => by { have hle := hmin (a - F.depth c1) ⟨c1, insub_trans hqw (Or.inr (StrictAncestor.parent hc1)), h1', e ▸ h2', by have := F.depth_lt c1; omega⟩; have := F.parent_depth w c1 hc1; have := F.depth_lt c1; have := F.depth_lt w; omega }; exact ⟨c1, c2, hc1, hc2, hne12, ⟨x1, hx1, insub_trans h1' hv1x⟩, ⟨x2, hx2, insub_trans h2' hv2x⟩⟩ }; exact hp1.2.2 w hvt_w hst_uw hs1 } } } }
theorem nodup_vEdges {a : Nat} (F : ForestWitness a a) (S : VertexSet a) : (vEdges F S).Nodup := by { have aux : ∀ l : List (Fin a), l.Nodup → (l.filterMap fun v => (vPar F S v).map (·, v)).Nodup := by { intro l hl; induction l with | nil => { simp } | cons v l ih => { obtain ⟨hv, hl'⟩ := List.nodup_cons.mp hl; cases hp : vPar F S v with | none => { simpa [List.filterMap_cons, hp] using ih hl' } | some p => { simp only [List.filterMap_cons, hp, Option.map_some, List.nodup_cons]; refine ⟨fun hm => ?_, ih hl'⟩; obtain ⟨w, hw, hwm⟩ := List.mem_filterMap.mp hm; cases hpw : vPar F S w with | none => { simp [hpw] at hwm } | some q => { simp [hpw] at hwm; exact hv (hwm.2 ▸ hw) } } } }; exact aux _ (nodup_elems _) }
theorem vEdges_out_le_two {a : Nat} {F : ForestWitness a a} (hbin : IsBinary F) (S : VertexSet a) (u : Fin a) : ((vEdges F S).filter fun e => decide (e.1 = u)).length ≤ 2 := by { classical let L := (vEdges F S).filter fun e => decide (e.1 = u); let f (e : Fin a × Fin a) : Fin a := stepToward F e.1 e.2; have hinj : ∀ e1 ∈ L, ∀ e2 ∈ L, f e1 = f e2 → e1 = e2 := by { rintro ⟨u1, v1⟩ h1 ⟨u2, v2⟩ h2 hfeq; simp only [L, List.mem_filter, decide_eq_true_eq] at h1 h2; have hu1 : u1 = u := h1.2; have hu2 : u2 = u := h2.2; subst hu1; subst hu2; exact Prod.ext rfl (vEdge_stepToward_inj h1.1 h2.1 hfeq) }; have hnd' : (L.map f).Nodup := by { have aux : ∀ l : List (Fin a × Fin a), l.Nodup → (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup := by { intro l hl hi; induction l with | nil => { simp } | cons x l ih => { obtain ⟨hx, hl'⟩ := List.nodup_cons.mp hl; rw [List.map_cons, List.nodup_cons]; exact ⟨fun hm => by obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm; exact hx ((hi x List.mem_cons_self y (List.mem_cons_of_mem x hy) hyx.symm) ▸ hy), ih hl' fun a ha b hb => hi a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb)⟩ } }; exact aux L ((nodup_vEdges F S).filter _) hinj }; have hle := nodup_sub_len hnd' (ys := childrenList F u) fun q hq => by { obtain ⟨⟨u1, v1⟩, he, rfl⟩ := List.mem_map.mp hq; simp only [L, List.mem_filter, decide_eq_true_eq] at he; have hu1 : u1 = u := he.2; subst hu1; exact mem_childrenList.mpr (stepToward_spec (vPar_eq_some_iff.mp (mem_vEdges.mp he.1).2).2.1).1 }; rw [List.length_map] at hle; exact Nat.le_trans hle (hbin u) }
theorem sum_M_edge_le {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (hbin : IsBinary D.forest) (m : Sample n) : ((vEdges D.forest (sampleHomes D m)).map fun e => (M_edge D m e.1 e.2).length).sum ≤ 3 * (elems m.pos).length := by { classical let Fm := sampleHomes D m; have hndE := nodup_vEdges D.forest Fm; have hbound : ∀ x ∈ elems m.pos, ((vEdges D.forest Fm).filter fun e => decide (x ∈ M_edge D m e.1 e.2)).length ≤ 3 := by { intro x hxp; let E_x := (vEdges D.forest Fm).filter fun e => decide (x ∈ M_edge D m e.1 e.2); have hle_at_in : ∀ u : Fin a, ((vEdges D.forest Fm).filter fun e => decide (e.2 = u)).length ≤ 1 := fun u => by { have hnd1 := hndE.filter (fun e => decide (e.2 = u)); cases h : (vEdges D.forest Fm).filter (fun e => decide (e.2 = u)) with | nil => { simp } | cons e1 es => { cases es with | nil => { simp } | cons e2 _ => { rw [h] at hnd1; have h1 : e1 ∈ (vEdges D.forest Fm).filter (fun e => decide (e.2 = u)) := h ▸ List.mem_cons_self; have h2 : e2 ∈ (vEdges D.forest Fm).filter (fun e => decide (e.2 = u)) := h ▸ List.mem_cons_of_mem e1 List.mem_cons_self; simp only [List.mem_filter, mem_vEdges_prod, decide_eq_true_eq] at h1 h2; have he2 : e1.2 = e2.2 := h1.2.trans h2.2.symm; have he1 : e1.1 = e2.1 := by { have p1 := h1.1.2; have p2 := h2.1.2; rw [he2] at p1; rw [p1] at p2; exact Option.some.inj p2 }; exact False.elim ((List.nodup_cons.mp hnd1).1 ((Prod.ext he1 he2) ▸ List.mem_cons_self)) } } }; by_cases hbr : ∃ v, VBrOnly D.forest Fm v ∧ x ∈ M_br D m v; { obtain ⟨v0, hv0_br, hx_br⟩ := hbr; let A1 := (vEdges D.forest Fm).filter fun e => decide (e.2 = home D x); let A2 := (vEdges D.forest Fm).filter fun e => decide (e.2 = v0); let A3 := (vEdges D.forest Fm).filter fun e => decide (e.1 = v0 ∧ e.2 ≠ home D x); have hsub : ∀ e ∈ E_x, e ∈ A1 ++ A2 ++ A3 := by { intro e he; simp only [E_x, List.mem_filter, mem_vEdges_prod, decide_eq_true_eq, M_edge] at he; rcases he.2.2 with hlo | hhi; { by_cases hfm : Fm e.2; { dsimp only [Fm] at hfm; simp only [hfm, ↓reduceIte, M_at, List.mem_filter, decide_eq_true_eq] at hlo; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mpr ⟨mem_vEdges_prod.mpr he.1, by simp [hlo.2.1]⟩)) }; { dsimp only [Fm] at hfm; simp only [hfm, ↓reduceIte] at hlo; have heq := M_br_unique_node D m ⟨he.1.1.resolve_left hfm, hfm⟩ hv0_br hlo hx_br; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨mem_vEdges_prod.mpr he.1, by simp [heq]⟩)) } }; { by_cases hfm : Fm e.1; { dsimp only [Fm] at hfm; simp only [hfm, ↓reduceIte, M_at, List.mem_filter, decide_eq_true_eq] at hhi; exfalso; have hp_e := vPar_eq_some_iff.mp he.1.2; obtain ⟨z, ⟨y, hy, rfl⟩, hzy⟩ := vTree_active he.1.1; have hst_xy : StrictAncestor D.forest (home D x) (home D y) := (insub_trans (Or.inr (hhi.2.1 ▸ hp_e.2.1)) hzy).resolve_left fun e' => by { have := strict_depth (hhi.2.1 ▸ hp_e.2.1); have := insub_depth hzy; rw [e'] at *; omega }; simp only [M_br, List.mem_filter, decide_eq_true_eq] at hx_br; obtain ⟨q0, _, hq0x, hu0⟩ := hx_br.2; have hyx := hu0 y hy (insub_trans hq0x (Or.inr hst_xy)); subst hyx; have := strict_depth hst_xy; omega }; { dsimp only [Fm] at hfm; simp only [hfm, ↓reduceIte, M_other, List.mem_filter, decide_eq_true_eq] at hhi; obtain ⟨q', hneq', hpq', hq'x, hu'⟩ := hhi.2; have hbr1 : VBrOnly D.forest Fm e.1 := ⟨(vPar_eq_some_iff.mp he.1.2).1.resolve_left hfm, hfm⟩; have hmem_br : x ∈ M_br D m e.1 := by { simp only [M_br, List.mem_filter, decide_eq_true_eq]; exact ⟨hxp, q', hpq', hq'x, hu'⟩ }; have heq := M_br_unique_node D m hbr1 hv0_br hmem_br hx_br; have hne_lo : e.2 ≠ home D x := fun e2 => by { have hq_e := stepToward_spec (vPar_eq_some_iff.mp he.1.2).2.1; exact children_disj hq_e.1 hpq' hneq'.symm (e2 ▸ hq_e.2) hq'x }; exact List.mem_append_right _ (List.mem_filter.mpr ⟨mem_vEdges_prod.mpr he.1, by simp [heq, hne_lo]⟩) } } }; have hA3 : A3.length ≤ 1 := by { have hnd3 : A3.Nodup := hndE.filter _; cases h : A3 with | nil => { simp } | cons e1 es => { cases es with | nil => { simp } | cons e2 _ => { rw [h] at hnd3; have h1 : e1 ∈ A3 := h ▸ List.mem_cons_self; have h2 : e2 ∈ A3 := h ▸ List.mem_cons_of_mem e1 List.mem_cons_self; simp only [A3, List.mem_filter, mem_vEdges_prod, decide_eq_true_eq] at h1 h2; simp only [M_br, List.mem_filter, decide_eq_true_eq] at hx_br; obtain ⟨q0, hp0, hq0x, hu0⟩ := hx_br.2; have hne_q : ∀ e : Fin a × Fin a, (VTree D.forest Fm e.2 ∧ vPar D.forest Fm e.2 = some e.1) → e.1 = v0 → e.2 ≠ home D x → stepToward D.forest e.1 e.2 ≠ q0 := by { intro e he he1 he2 eq0; have hqe := stepToward_spec (vPar_eq_some_iff.mp he.2).2.1; obtain ⟨_, ⟨y, hy, rfl⟩, hye⟩ := vTree_active he.1; have hyx := hu0 y hy (insub_trans (eq0 ▸ hqe.2) hye); subst hyx; rcases hye with heq' | hs; { exact he2 heq' }; rcases he.1 with ⟨z, hz, hze⟩ | ⟨c1, c2, hc1, hc2, hnec, ⟨_, ⟨y1, hy1, rfl⟩, hy1c⟩, ⟨_, ⟨y2, hy2, rfl⟩, hy2c⟩⟩; { have hzy := hu0 z hz (hze.symm ▸ eq0 ▸ hqe.2); subst hzy; rw [hze] at hs; have := strict_depth hs; omega }; { have e1' := hu0 y1 hy1 (insub_trans (eq0 ▸ hqe.2) (insub_trans (Or.inr (StrictAncestor.parent hc1)) hy1c)); have e2' := hu0 y2 hy2 (insub_trans (eq0 ▸ hqe.2) (insub_trans (Or.inr (StrictAncestor.parent hc2)) hy2c)); subst e1'; subst e2'; exact children_disj hc1 hc2 hnec hy1c hy2c } }; have hq1 := stepToward_spec (vPar_eq_some_iff.mp h1.1.2).2.1; have hq2 := stepToward_spec (vPar_eq_some_iff.mp h2.1.2).2.1; have hne_q1 := hne_q e1 h1.1 h1.2.1 h1.2.2; have hne_q2 := hne_q e2 h2.1 h2.2.1 h2.2.2; have hq12 : stepToward D.forest e1.1 e1.2 = stepToward D.forest e2.1 e2.2 := Classical.byContradiction fun hne => by { have hnd_c : ([q0, stepToward D.forest e1.1 e1.2, stepToward D.forest e2.1 e2.2] : List (Fin a)).Nodup := by { simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]; exact ⟨⟨hne_q1.symm, hne_q2.symm⟩, hne, not_false⟩ }; have hle := nodup_sub_len hnd_c (ys := childrenList D.forest v0) fun z hz => by { rcases List.mem_cons.mp hz with rfl | hz; { exact mem_childrenList.mpr hp0 }; rcases List.mem_cons.mp hz with rfl | hz; { exact mem_childrenList.mpr (h1.2.1 ▸ hq1.1) }; simp at hz; subst hz; exact mem_childrenList.mpr (h2.2.1 ▸ hq2.1) }; have := hbin v0; simp at hle; omega }; rcases e1 with ⟨u1, v1⟩; rcases e2 with ⟨u2, v2⟩; dsimp only at h1 h2 hq12; have hu1 : u1 = v0 := h1.2.1; have hu2 : u2 = v0 := h2.2.1; subst hu1; subst hu2; have hv12 := vEdge_stepToward_inj (mem_vEdges.mpr h1.1) (mem_vEdges.mpr h2.1) hq12; subst hv12; exact False.elim ((List.nodup_cons.mp hnd3).1 List.mem_cons_self) } } }; have hlen := nodup_sub_len (hndE.filter _) hsub; have hA1 : A1.length ≤ 1 := hle_at_in (home D x); have hA2 : A2.length ≤ 1 := hle_at_in v0; rw [List.length_append, List.length_append] at hlen; omega }; { let A1 := (vEdges D.forest Fm).filter fun e => decide (e.2 = home D x); let A2 := (vEdges D.forest Fm).filter fun e => decide (e.1 = home D x); have hsub : ∀ e ∈ E_x, e ∈ A1 ++ A2 := by { intro e he; simp only [E_x, List.mem_filter, mem_vEdges_prod, decide_eq_true_eq, M_edge] at he; rcases he.2.2 with hlo | hhi; { by_cases hfm : Fm e.2; { dsimp only [Fm] at hfm; simp only [hfm, ↓reduceIte, M_at, List.mem_filter, decide_eq_true_eq] at hlo; exact List.mem_append_left _ (List.mem_filter.mpr ⟨mem_vEdges_prod.mpr he.1, by simp [hlo.2.1]⟩) }; { dsimp only [Fm] at hfm; simp only [hfm, ↓reduceIte] at hlo; exact False.elim (hbr ⟨e.2, ⟨he.1.1.resolve_left hfm, hfm⟩, hlo⟩) } }; { by_cases hfm : Fm e.1; { dsimp only [Fm] at hfm; simp only [hfm, ↓reduceIte, M_at, List.mem_filter, decide_eq_true_eq] at hhi; exact List.mem_append_right _ (List.mem_filter.mpr ⟨mem_vEdges_prod.mpr he.1, by simp [hhi.2.1]⟩) }; { dsimp only [Fm] at hfm; simp only [hfm, ↓reduceIte, M_other, List.mem_filter, decide_eq_true_eq] at hhi; obtain ⟨q', _, hpq', hq'x, hu'⟩ := hhi.2; exact False.elim (hbr ⟨e.1, ⟨(vPar_eq_some_iff.mp he.1.2).1.resolve_left hfm, hfm⟩, by simp only [M_br, List.mem_filter, decide_eq_true_eq]; exact ⟨hxp, q', hpq', hq'x, hu'⟩⟩) } } }; have hlen := nodup_sub_len (hndE.filter _) hsub; have hA1 : A1.length ≤ 1 := hle_at_in (home D x); have hA2 : A2.length ≤ 2 := vEdges_out_le_two hbin Fm (home D x); rw [List.length_append] at hlen; omega } }; have := sum_filter_le_mul (vEdges D.forest Fm) (elems m.pos) (fun e x => decide (x ∈ M_edge D m e.1 e.2)) 3 hbound; have heq : ∀ e : Fin a × Fin a, (M_edge D m e.1 e.2).length = ((elems m.pos).filter fun x => decide (x ∈ M_edge D m e.1 e.2)).length := fun e => by { congr 1; dsimp only [M_edge]; exact List.filter_congr fun x hx => by simp [List.mem_filter, hx] }; simpa [heq] using this }
def allSublists {α : Type} : List α → List (List α) | [] => [[]] | a :: xs => let r := allSublists xs; r ++ r.map (a :: ·)
theorem mem_allSublists_filter {α : Type} (p : α → Bool) : ∀ M : List α, M.filter p ∈ allSublists M | [] => by simp [allSublists] | a :: xs => by { simp only [List.filter_cons, allSublists]; cases p a; { exact List.mem_append_left _ (mem_allSublists_filter p xs) }; { exact List.mem_append_right _ (List.mem_map.mpr ⟨xs.filter p, mem_allSublists_filter p xs, rfl⟩) } }
def sublistsFilt {α : Type} (W p jMax : Nat) (M : List α) : List (List α) := (allSublists M).filter fun s => decide (s.length ≤ jMax ∧ p - s.length ≤ W)
theorem two_pow_mul_listProd : ∀ hs : List Nat, 2 ^ hs.length * listProd hs ≤ 2 ^ hs.sum | [] => by simp [listProd] | 0 :: tl => by simp [listProd] | (k + 1) :: tl => by { simp only [List.length_cons, List.sum_cons, listProd]; have h1 : ∀ m : Nat, 1 ≤ m → 2 * m ≤ 2 ^ m := fun m hm => by { induction hm with | refl => decide | @step j hj ih => change 1 ≤ j at hj; rw [Nat.pow_succ]; omega }; have h1 := h1 (k + 1) (by omega); have h2 := two_pow_mul_listProd tl; have heq : 2 ^ (tl.length + 1) * ((k + 1) * listProd tl) = (2 * (k + 1)) * (2 ^ tl.length * listProd tl) := by { rw [Nat.pow_succ]; ac_rfl }; rw [heq, Nat.pow_add, Nat.mul_comm (2 ^ (k + 1))]; have hmul := Nat.mul_le_mul h1 h2; rw [Nat.mul_comm (2 ^ (k + 1))] at hmul; exact hmul }
theorem pow_cancel_le {u W ps C : Nat} (h1 : 2 ^ u * C ≤ 2 ^ W) (h2 : ps ≤ u) : C ≤ 2 ^ (W - ps) := by { cases C with | zero => { exact Nat.zero_le _ } | succ c => { have hpu : 2 ^ ps ≤ 2 ^ u := Nat.pow_le_pow_right (by omega) h2; have huW : u ≤ W := Classical.byContradiction fun h => by { have hlt : 2 ^ W < 2 ^ u := Nat.pow_lt_pow_right (by omega) (by omega); have hm : 2 ^ u * 1 ≤ 2 ^ u * (c + 1) := Nat.mul_le_mul_left _ (by omega); omega }; have hW : 2 ^ W = 2 ^ ps * 2 ^ (W - ps) := by { rw [← Nat.pow_add, show ps + (W - ps) = W by omega] }; exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.mul_le_mul_right _ hpu) (hW ▸ h1)) (Nat.two_pow_pos ps) } }
theorem choices_hit_pow {n : Nat} {G : Graph n} (S : Cut G) {uList : List (Fin n)} (hnd : uList.Nodup) : 2 ^ uList.length * (choices (hitFibers S (fun x => x ∈ uList))).length ≤ 2 ^ setCard S.wall := by { rw [choices_len]; have heml : (elems (fun x => x ∈ uList)).length = uList.length := Nat.le_antisymm (nodup_sub_len (nodup_elems _) fun x hx => (mem_elems _ x).mp hx) (nodup_sub_len hnd fun x hx => (mem_elems _ x).mpr hx); have hlen : ((hitFibers S (fun x => x ∈ uList)).map List.length).length = uList.length := by { simp [hitFibers, heml] }; have h1 := two_pow_mul_listProd ((hitFibers S (fun x => x ∈ uList)).map List.length); rw [hlen] at h1; exact Nat.le_trans h1 (Nat.pow_le_pow_right (by omega) (hitFibers_sum_le S _)) }
def termC (W p jMax mp k : Nat) : Nat := if k ≤ jMax ∧ p - k ≤ W then min mp (2 ^ (W - (p - k))) else 0
def c0C (W p jMax mp : Nat) : Nat := termC W p jMax mp 0
def slC (W p jMax mp : Nat) : Nat := termC W p jMax mp 1 + termC W p jMax mp 2 + termC W p jMax mp 3
theorem filter_map_sum {α : Type} (q : α → Bool) (w : α → Nat) : ∀ xs : List α, ((xs.filter q).map w).sum = (xs.map fun x => if q x then w x else 0).sum | [] => rfl | x :: xs => by { rw [List.filter_cons, List.map_cons, List.sum_cons, ← filter_map_sum q w xs]; cases q x <;> simp }
theorem sublistsFilt_comb_len {α : Type} (W p jMax mp : Nat) : ∀ M : List α, M.length ≤ 3 → ((sublistsFilt W p jMax M).map fun L => min mp (2 ^ (W - (p - L.length)))).sum ≤ c0C W p jMax mp + slC W p jMax mp * M.length | [], _ => by { simp [sublistsFilt, allSublists, filter_map_sum, c0C, slC, termC] } | [a], _ => by { simp only [sublistsFilt, allSublists, filter_map_sum, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, Nat.zero_add, decide_eq_true_eq, c0C, slC, termC]; omega } | [a, b], _ => by { simp only [sublistsFilt, allSublists, filter_map_sum, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, decide_eq_true_eq, c0C, slC, termC]; omega } | [a, b, c], _ => by { simp only [sublistsFilt, allSublists, filter_map_sum, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, decide_eq_true_eq, c0C, slC, termC]; omega } | _ :: _ :: _ :: _ :: _, h => by simp at h
theorem flatMap_len_le {α β : Type} (xs : List α) (f : α → List β) (B : Nat) (h : ∀ x ∈ xs, (f x).length ≤ B) : (xs.flatMap f).length ≤ xs.length * B := by { induction xs with | nil => { simp } | cons a xs ih => { simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm _ B]; exact Nat.add_le_add (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx)) } }
theorem flatMap_len_sum_le {α β : Type} (xs : List α) (f : α → List β) (g : α → Nat) (h : ∀ x ∈ xs, (f x).length ≤ g x) : (xs.flatMap f).length ≤ (xs.map g).sum := by { rw [flatMap_len_sum]; induction xs with | nil => { simp } | cons a xs ih => { simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx)) } }
inductive Cand {n : Nat} (G : Graph n) : Type | bag (c : Fin n) | cut (S : Cut G) (uList oList : List (Fin n)) | bridge (STop SBot SAll : Cut G) (uTop uBot o1 o2 : List (Fin n))
noncomputable def evalCand {n : Nat} {G : Graph n} (hn : 1 ≤ n) (m : Sample n) : Cand G → VertexSet n | .bag c => by { classical exact if h : ∃ r : Nat, ∀ x, m.pos x → Within G r c x then Ball G c ((nat_least h).choose : Int) else Ball G ⟨0, hn⟩ (-1) } | .cut S uList oList => by { classical exact if h : ∃ cr : Fin n × Int, S.left cr.1 ∧ Subset (core S (fun w => w ∈ oList) (fun x => x ∈ uList)) (Ball G cr.1 cr.2) ∧ ∀ y, m.neg y → ¬ Ball G cr.1 cr.2 y then Ball G h.choose.1 h.choose.2 else Ball G ⟨0, hn⟩ (-1) } | .bridge STop SBot SAll uTop uBot o1 o2 => by { classical exact if h : ∃ cr : Fin n × Int, SAll.left cr.1 ∧ Subset (core STop (fun w => w ∈ o1) (fun x => x ∈ uTop)) (Ball G cr.1 cr.2) ∧ Subset (core SBot (fun w => w ∈ o2) (fun x => x ∈ uBot)) (Ball G cr.1 cr.2) ∧ ∀ y, m.neg y → ¬ Ball G cr.1 cr.2 y then Ball G h.choose.1 h.choose.2 else Ball G ⟨0, hn⟩ (-1) }
theorem evalCand_isBall {n : Nat} {G : Graph n} (hn : 1 ≤ n) (m : Sample n) (cd : Cand G) : IsBall G (evalCand hn m cd) := by { classical cases cd with | bag c => { dsimp [evalCand]; split; { exact ⟨c, _, fun _ => Iff.rfl⟩ }; { exact ⟨⟨0, hn⟩, -1, fun _ => Iff.rfl⟩ } } | cut S uList oList => { dsimp [evalCand]; split; { exact ⟨_, _, fun _ => Iff.rfl⟩ }; { exact ⟨⟨0, hn⟩, -1, fun _ => Iff.rfl⟩ } } | bridge STop SBot SAll uTop uBot o1 o2 => { dsimp [evalCand]; split; { exact ⟨_, _, fun _ => Iff.rfl⟩ }; { exact ⟨⟨0, hn⟩, -1, fun _ => Iff.rfl⟩ } } }
noncomputable def cutCands {n : Nat} {G : Graph n} (W : Nat) (jMax : Nat) (P M : List (Fin n)) (S : Cut G) : List (Cand G) := (sublistsFilt W P.length jMax M).flatMap fun outSub => let uList := P.filter fun x => decide (x ∉ outSub); (choices (hitFibers S (fun x => x ∈ uList))).map fun oList => Cand.cut S uList oList
theorem filter_compl_ge {n : Nat} {P : List (Fin n)} (hP : P.Nodup) (outSub : List (Fin n)) : P.length - outSub.length ≤ (P.filter fun x => decide (x ∉ outSub)).length := by { have hcov : ∀ x, x ∈ P → x ∈ (P.filter fun x => decide (x ∉ outSub)) ++ outSub := fun x hx => by { by_cases h : x ∈ outSub; { exact List.mem_append_right _ h }; { exact List.mem_append_left _ (List.mem_filter.mpr ⟨hx, by simp [h]⟩) } }; have hle := nodup_sub_len hP hcov; rw [List.length_append] at hle; omega }
theorem cutCands_comb_le {n : Nat} {G : Graph n} {W jMax : Nat} {P M : List (Fin n)} {S : Cut G} (hP : P.Nodup) (hM : M.length ≤ 3) (hW : setCard S.wall ≤ W) : (cutCands W jMax P M S).length ≤ c0C W P.length jMax (maxProd W) + slC W P.length jMax (maxProd W) * M.length := by { unfold cutCands; refine Nat.le_trans (flatMap_len_sum_le _ _ (fun outSub => min (maxProd W) (2 ^ (W - (P.length - outSub.length)))) fun outSub _ => ?_) (sublistsFilt_comb_len W P.length jMax (maxProd W) M hM); rw [List.length_map]; let uList := P.filter fun x => decide (x ∉ outSub); have hnd : uList.Nodup := hP.filter _; have h1 : (choices (hitFibers S (fun x => x ∈ uList))).length ≤ maxProd W := by { rw [choices_len]; exact prod_le_maxProd _ (Nat.le_trans (hitFibers_sum_le S _) hW) }; have h2 : (choices (hitFibers S (fun x => x ∈ uList))).length ≤ 2 ^ (W - (P.length - outSub.length)) := pow_cancel_le (Nat.le_trans (choices_hit_pow S hnd) (Nat.pow_le_pow_right (by omega) hW)) (filter_compl_ge hP outSub); exact Nat.le_min.mpr ⟨h1, h2⟩ }
def jmBrg (t p neg : Nat) : Nat := min (max (2 - (neg - 2 * t)) (if p ≤ t + 3 ∧ neg ≤ t + 3 then 3 - (neg - t) else 0)) (p - 1)
noncomputable def buildCands {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (m : Sample n) : List (Cand G) := by { classical let P := elems m.pos; let N := elems m.neg; let Fm := sampleHomes D m; let F := P.length + N.length; let Wcb := if t = 1 then 1 else t + 1; let cBag : List (Cand G) := if F ≤ 3 then (elems (VTree D.forest Fm)).flatMap fun v => (elems (D.bags v)).map Cand.bag else []; let cFm : List (Cand G) := (if P.length ≤ t + 2 ∧ N.length ≤ t + 2 then let jm := min (1 - (N.length - (t + 1))) (P.length - 1); (elems Fm).flatMap fun v => cutCands (t + 1) jm P (M_at D m v) (cutCopyAbove D v) ++ (childrenList D.forest v).flatMap fun q => if hq : ParentStep D.forest v q then cutCands (t + 1) jm P (M_at D m v) (cutChild D v q hq) else [] else []); let cBr : List (Cand G) := (if P.length ≤ t + 3 ∧ N.length ≤ t + 3 then let jm := min (2 - (N.length - (t + 1))) (P.length - 1); (elems (VBrOnly D.forest Fm)).flatMap fun v => cutCands (t + 1) jm P (M_br D m v) (cutCopyAbove D v) else []); let cRoot : List (Cand G) := (if P.length ≤ t + 3 ∧ N.length ≤ t + 3 then let jm := min (2 - (N.length - (t + 1))) (P.length - 1); if hr : ∃ r, VTree D.forest Fm r ∧ vPar D.forest Fm r = none then let r := hr.choose; let Mr := if Fm r then M_at D m r else M_br D m r; cutCands (t + 1) jm P Mr (cutAboveRoot D r) else [] else []); let cCB : List (Cand G) := (if P.length ≤ Wcb + 3 ∧ N.length ≤ Wcb + 3 ∧ (t ≠ 1 ∨ F ≤ 5) then let jm := min (3 - (N.length - Wcb)) (P.length - 1); (vEdges D.forest Fm).flatMap fun e => if h : StrictAncestor D.forest e.1 e.2 ∧ setCard (D.bags e.1) ≤ Wcb then cutCands Wcb jm P (M_edge D m e.1 e.2) (cutCopyBelow D e.1 e.2 h.1) else [] else []); let cBrg : List (Cand G) := (if P.length ≤ 2 * t + 2 ∧ N.length ≤ 2 * t + 2 then let jm := jmBrg t P.length N.length; (vEdges D.forest Fm).flatMap fun e => if h : StrictAncestor D.forest e.1 e.2 then if hne : D.bags e.1 ≠ D.bags e.2 then let STop := cutBridgeTop D e.1 e.2 h hne; let SBot := cutBridgeBot D e.1 e.2 h hne; let SAll := cutBridge D e.1 e.2 h hne; (sublistsFilt (2 * t) P.length jm (M_edge D m e.1 e.2)).flatMap fun outSub => let uList := P.filter fun x => decide (x ∉ outSub); let uTop := uList.filter fun x => decide (¬ InSub D.forest e.2 (home D x)); let uBot := uList.filter fun x => decide (InSub D.forest e.2 (home D x)); (choices (hitFibers STop (fun x => x ∈ uTop))).flatMap fun o1 => (choices (hitFibers SBot (fun x => x ∈ uBot))).map fun o2 => Cand.bridge STop SBot SAll uTop uBot o1 o2 else [] else [] else []); exact cBag ++ cFm ++ cBr ++ cRoot ++ cCB ++ cBrg }
def boundFormulaComb (t p neg : Nat) : Nat := let F := p + neg; let E := 2 * F - 2; let mp1 := maxProd (t + 1); let mpb := maxProd t * maxProd t; let Wcb := if t = 1 then 1 else t + 1; let mpcb := maxProd Wcb; let t0 := if F ≤ 3 then (2 * F - 1) * (t + 1) else 0; let jm1 := min (1 - (neg - (t + 1))) (p - 1); let t1 := if p ≤ t + 2 ∧ neg ≤ t + 2 then 3 * (c0C (t + 1) p jm1 mp1 * F + slC (t + 1) p jm1 mp1 * p) else 0; let jm2 := min (2 - (neg - (t + 1))) (p - 1); let t2 := if p ≤ t + 3 ∧ neg ≤ t + 3 then c0C (t + 1) p jm2 mp1 * (F - 1) + slC (t + 1) p jm2 mp1 * p + c0C (t + 1) p jm2 mp1 + slC (t + 1) p jm2 mp1 * 2 else 0; let jm3 := min (3 - (neg - Wcb)) (p - 1); let t3 := if p ≤ Wcb + 3 ∧ neg ≤ Wcb + 3 ∧ (t ≠ 1 ∨ F ≤ 5) then c0C Wcb p jm3 mpcb * E + slC Wcb p jm3 mpcb * (3 * p) else 0; let jm4 := jmBrg t p neg; let t4 := if p ≤ 2 * t + 2 ∧ neg ≤ 2 * t + 2 then c0C (2 * t) p jm4 mpb * E + slC (2 * t) p jm4 mpb * (3 * p) else 0; t0 + t1 + t2 + t3 + t4
def maxStates (t : Nat) : Nat := 5 * (t + 1) + (26 * t + 84) * maxProd (t + 1) + (26 * t + 20) * (maxProd t * maxProd t)
theorem jmBrg_ge2 {t p neg ap an : Nat} (hn : neg ≤ 2 * t + an) (ha : ap + an ≤ 2) (hp : ap ≤ p - 1) : ap ≤ jmBrg t p neg := by { unfold jmBrg; split <;> omega }
theorem jmBrg_ge3 {t p neg ap an : Nat} (hp_le : p ≤ t + 3) (hn_le : neg ≤ t + an) (ha : ap + an ≤ 3) (hp : ap ≤ p - 1) : ap ≤ jmBrg t p neg := by { unfold jmBrg; rw [if_pos ⟨hp_le, by omega⟩]; omega }
theorem wcb_sz_ok {t u v a : Nat} (ht : 1 ≤ t) (hu : u ≤ if t = 1 then 1 else t + 1) (hv : v ≤ if t = 1 then 1 else t + 1) (ha : a ≤ 3) : u + v + a ≤ 4 * t + 2 := by { by_cases h1 : t = 1; { subst h1; simp only [↓reduceIte] at hu hv; omega }; { simp only [h1, ↓reduceIte] at hu hv; omega } }
theorem wcb_f_ok {u v p n ap an a : Nat} (hp : p ≤ u + ap) (hn : n ≤ v + an) (hap : ap + an ≤ a) (ha : a ≤ 3) (hu : u ≤ 1) (hv : v ≤ 1) : p + n ≤ 5 := by omega
private def checkCapSmall (t cap maxPN : Nat) : Bool :=
  (List.range maxPN).all fun p' =>
    let p := p' + 1
    (List.range (min (maxPN + 1) (4 * t + 3 - p))).all fun neg =>
      decide (boundFormulaComb t p neg ≤ cap)

private def checkCombSmall (t C maxPN : Nat) : Bool :=
  (List.range maxPN).all fun p' =>
    let p := p' + 1
    (List.range (min (maxPN + 1) (4 * t + 3 - p))).all fun neg =>
      decide (2 ^ (p + neg) * boundFormulaComb t p neg ≤ C * 2 ^ (4 * t + 2))

private theorem check_small_all :
    checkCapSmall 1 63 6 = true ∧ checkCapSmall 2 255 6 = true ∧ checkCapSmall 3 1023 8 = true ∧
    checkCombSmall 1 31 6 = true ∧ checkCombSmall 2 46 6 = true := by decide

private theorem all_range_spec {m : Nat} {f : Nat → Bool} (h : (List.range m).all f = true) {x : Nat} (hx : x < m) :
    f x = true := List.all_eq_true.mp h x (List.mem_range.mpr hx)

attribute [irreducible] maxProd

private theorem c0C_le_if (W p jm mp : Nat) : c0C W p jm mp ≤ (if p ≤ W then 1 else 0) * mp := by
  unfold c0C termC; split
  · rename_i h; rw [if_pos (by omega), Nat.one_mul]; exact Nat.min_le_left _ _
  · exact Nat.zero_le _

private theorem slC_le_k (W p jm mp k : Nat) (hk : jm ≤ k) (hk3 : k ≤ 3) : slC W p jm mp ≤ k * mp := by
  unfold slC termC
  have h1 : (if 1 ≤ jm ∧ p - 1 ≤ W then min mp (2 ^ (W - (p - 1))) else 0) ≤ (if 1 ≤ k then 1 else 0) * mp := by
    split; { rename_i h; rw [if_pos (Nat.le_trans h.1 hk), Nat.one_mul]; exact Nat.min_le_left _ _ }; { exact Nat.zero_le _ }
  have h2 : (if 2 ≤ jm ∧ p - 2 ≤ W then min mp (2 ^ (W - (p - 2))) else 0) ≤ (if 2 ≤ k then 1 else 0) * mp := by
    split; { rename_i h; rw [if_pos (Nat.le_trans h.1 hk), Nat.one_mul]; exact Nat.min_le_left _ _ }; { exact Nat.zero_le _ }
  have h3 : (if 3 ≤ jm ∧ p - 3 ≤ W then min mp (2 ^ (W - (p - 3))) else 0) ≤ (if 3 ≤ k then 1 else 0) * mp := by
    split; { rename_i h; rw [if_pos (Nat.le_trans h.1 hk), Nat.one_mul]; exact Nat.min_le_left _ _ }; { exact Nat.zero_le _ }
  have hadd := Nat.add_le_add (Nat.add_le_add h1 h2) h3
  rw [← Nat.add_mul, ← Nat.add_mul] at hadd
  refine Nat.le_trans hadd (Nat.mul_le_mul_right mp ?_)
  clear h1 h2 h3 hadd; split <;> split <;> split <;> omega

private theorem lin_c0_sl (W p jm mp k a b C : Nat) (hk : jm ≤ k) (hk3 : k ≤ 3)
    (hC : (if p ≤ W then a else 0) + k * b ≤ C) :
    c0C W p jm mp * a + slC W p jm mp * b ≤ C * mp := by
  have h1 : c0C W p jm mp * a ≤ (if p ≤ W then a else 0) * mp := by
    have := Nat.mul_le_mul_right a (c0C_le_if W p jm mp)
    rw [Nat.mul_right_comm] at this
    refine Nat.le_trans this (Nat.mul_le_mul_right mp ?_); split <;> omega
  have h2 : slC W p jm mp * b ≤ (k * b) * mp := by
    have := Nat.mul_le_mul_right b (slC_le_k W p jm mp k hk hk3)
    rw [Nat.mul_right_comm] at this; exact this
  have h3 := Nat.add_le_add h1 h2
  rw [← Nat.add_mul] at h3
  exact Nat.le_trans h3 (Nat.mul_le_mul_right mp hC)

theorem boundFormulaComb_le_maxStates {t p neg : Nat} :
    boundFormulaComb t p neg ≤ maxStates t := by
  unfold boundFormulaComb maxStates; dsimp only
  let mp1 := maxProd (t + 1); let mpb := maxProd t * maxProd t
  let Wcb := if t = 1 then 1 else t + 1
  have h0 : (if p + neg ≤ 3 then (2 * (p + neg) - 1) * (t + 1) else 0) ≤ 5 * (t + 1) := by
    split; exact Nat.mul_le_mul_right _ (by omega); exact Nat.zero_le _
  have h1 : (if p ≤ t + 2 ∧ neg ≤ t + 2 then
      3 * (c0C (t + 1) p (min (1 - (neg - (t + 1))) (p - 1)) mp1 * (p + neg) +
        slC (t + 1) p (min (1 - (neg - (t + 1))) (p - 1)) mp1 * p) else 0) ≤ (9 * t + 18) * mp1 := by
    clear h0; split
    · have hl := lin_c0_sl (t + 1) p (min (1 - (neg - (t + 1))) (p - 1)) mp1 1 (p + neg) p (3 * t + 6)
        (by omega) (by decide) (by split <;> omega)
      have hm := Nat.mul_le_mul_left 3 hl; rw [← Nat.mul_assoc] at hm
      exact Nat.le_trans hm (Nat.mul_le_mul_right mp1 (by omega))
    · exact Nat.zero_le _
  have h2 : (if p ≤ t + 3 ∧ neg ≤ t + 3 then
      c0C (t + 1) p (min (2 - (neg - (t + 1))) (p - 1)) mp1 * (p + neg - 1) +
        slC (t + 1) p (min (2 - (neg - (t + 1))) (p - 1)) mp1 * p +
        c0C (t + 1) p (min (2 - (neg - (t + 1))) (p - 1)) mp1 +
        slC (t + 1) p (min (2 - (neg - (t + 1))) (p - 1)) mp1 * 2 else 0) ≤ (4 * t + 16) * mp1 := by
    clear h0 h1; split
    · let jm2 := min (2 - (neg - (t + 1))) (p - 1)
      let c0 := c0C (t + 1) p jm2 mp1; let sl := slC (t + 1) p jm2 mp1
      have heq : c0 * (p + neg - 1) + sl * p + c0 + sl * 2 = c0 * ((p + neg - 1) + 1) + sl * (p + 2) := by
        simp only [Nat.mul_add, Nat.mul_one]; ac_rfl
      rw [heq]; exact lin_c0_sl (t + 1) p jm2 mp1 2 ((p + neg - 1) + 1) (p + 2) (4 * t + 16)
        (by omega) (by decide) (by split <;> omega)
    · exact Nat.zero_le _
  have h3 : (if p ≤ Wcb + 3 ∧ neg ≤ Wcb + 3 ∧ (t ≠ 1 ∨ p + neg ≤ 5) then
      c0C Wcb p (min (3 - (neg - Wcb)) (p - 1)) (maxProd Wcb) * (2 * (p + neg) - 2) +
        slC Wcb p (min (3 - (neg - Wcb)) (p - 1)) (maxProd Wcb) * (3 * p) else 0) ≤ (13 * t + 50) * mp1 := by
    clear h0 h1 h2
    by_cases hc : p ≤ Wcb + 3 ∧ neg ≤ Wcb + 3 ∧ (t ≠ 1 ∨ p + neg ≤ 5)
    · rw [if_pos hc]
      have hW : Wcb ≤ t + 1 := by dsimp only [Wcb]; split <;> omega
      have hl := lin_c0_sl Wcb p (min (3 - (neg - Wcb)) (p - 1)) (maxProd Wcb) 3 (2 * (p + neg) - 2) (3 * p) (13 * t + 50)
        (by omega) (by decide) (by split <;> omega)
      exact Nat.le_trans hl (Nat.mul_le_mul_left _ (maxProd_mono hW))
    · rw [if_neg hc]; exact Nat.zero_le _
  have h4 : (if p ≤ 2 * t + 2 ∧ neg ≤ 2 * t + 2 then
      c0C (2 * t) p (jmBrg t p neg) mpb * (2 * (p + neg) - 2) +
        slC (2 * t) p (jmBrg t p neg) mpb * (3 * p) else 0) ≤ (26 * t + 20) * mpb := by
    clear h0 h1 h2 h3; split
    · exact lin_c0_sl (2 * t) p (jmBrg t p neg) mpb 3 (2 * (p + neg) - 2) (3 * p) (26 * t + 20)
        (by unfold jmBrg; split <;> omega) (by decide) (by split <;> omega)
    · exact Nat.zero_le _
  have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h0 h1) h2) h3) h4
  have hrhs : 5 * (t + 1) + (9 * t + 18) * mp1 + (4 * t + 16) * mp1 + (13 * t + 50) * mp1 + (26 * t + 20) * mpb =
      5 * (t + 1) + (26 * t + 84) * mp1 + (26 * t + 20) * mpb := by
    rw [Nat.add_assoc (5 * (t + 1)), Nat.add_assoc (5 * (t + 1)), ← Nat.add_mul, ← Nat.add_mul]
    congr 2; congr 1; omega
  rw [hrhs] at hsum; exact hsum

private theorem maxStates_le_cap : ∀ k, 4 ≤ k → maxStates k ≤ 2 ^ (2 * k + 4) - 1 := by
  intro k; refine Nat.strongRecOn k fun k ih hk => ?_
  obtain ⟨hm4, hm5, hm6, hm7⟩ := maxProd_vals
  have hcases : k = 4 ∨ k = 5 ∨ k = 6 ∨ ∃ m, k = m + 7 := if h6 : k ≤ 6 then (by omega) else Or.inr (Or.inr (Or.inr ⟨k - 7, by omega⟩))
  rcases hcases with rfl | rfl | rfl | ⟨m, rfl⟩
  · unfold maxStates
    have hp2 : 2 ^ (2 * 4 + 4) = 64 * 64 := by rw [show 2 * 4 + 4 = 6 + 6 from rfl, Nat.pow_add]
    rw [hm4, hm5, hp2]; omega
  · unfold maxStates
    have hp2 : 2 ^ (2 * 5 + 4) = 128 * 128 := by rw [show 2 * 5 + 4 = 7 + 7 from rfl, Nat.pow_add]
    rw [hm5, hm6, hp2]; omega
  · unfold maxStates
    have hp2 : 2 ^ (2 * 6 + 4) = 256 * 256 := by rw [show 2 * 6 + 4 = 8 + 8 from rfl, Nat.pow_add]
    rw [hm6, hm7, hp2]; omega
  · have ih' := ih (m + 4) (by omega) (by omega)
    unfold maxStates at ih' ⊢
    have hmp1 : maxProd (m + 7 + 1) = 3 * maxProd (m + 4 + 1) := by
      rw [show m + 7 + 1 = (m + 3) + 5 by omega, maxProd_add5, show m + 3 + 2 = m + 4 + 1 by omega]
    have hmp0 : maxProd (m + 7) = 3 * maxProd (m + 4) := by
      rw [show m + 7 = (m + 2) + 5 by omega, maxProd_add5, show m + 2 + 2 = m + 4 by omega]
    have hpow : 2 ^ (2 * (m + 7) + 4) = 64 * 2 ^ (2 * (m + 4) + 4) := by
      have he : 2 * (m + 7) + 4 = (2 * (m + 4) + 4) + 6 := by omega
      rw [he, Nat.pow_add, Nat.mul_comm]
    have hpos : 1 ≤ 2 ^ (2 * (m + 4) + 4) := Nat.one_le_two_pow
    have hsq : maxProd (m + 7) * maxProd (m + 7) = 9 * (maxProd (m + 4) * maxProd (m + 4)) := by
      rw [hmp0]
      have : ∀ x : Nat, 3 * x * (3 * x) = 9 * (x * x) := fun x => by
        rw [Nat.mul_assoc, ← Nat.mul_assoc x 3 x, Nat.mul_comm x 3, Nat.mul_assoc 3 x x, ← Nat.mul_assoc]
      exact this _
    rw [hmp1, hsq, hpow]
    have h1 : 5 * (m + 7 + 1) ≤ 18 * (5 * (m + 4 + 1)) := by omega
    have h2 : (26 * (m + 7) + 84) * (3 * maxProd (m + 4 + 1)) ≤ 18 * ((26 * (m + 4) + 84) * maxProd (m + 4 + 1)) := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    have h3 : (26 * (m + 7) + 20) * (9 * (maxProd (m + 4) * maxProd (m + 4))) ≤
        18 * ((26 * (m + 4) + 20) * (maxProd (m + 4) * maxProd (m + 4))) := by
      let M := maxProd (m + 4) * maxProd (m + 4)
      change (26 * (m + 7) + 20) * (9 * M) ≤ 18 * ((26 * (m + 4) + 20) * M)
      rw [← Nat.mul_assoc (26 * (m + 7) + 20) 9 M, ← Nat.mul_assoc 18 (26 * (m + 4) + 20) M]
      exact Nat.mul_le_mul_right M (by omega)
    have hsum := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    rw [← Nat.mul_add, ← Nat.mul_add] at hsum
    omega

theorem boundFormulaComb_le_cap_sharp {t p neg : Nat} (ht : 1 ≤ t) (hp : 1 ≤ p) (htot : p + neg ≤ 4 * t + 2) :
    boundFormulaComb t p neg ≤ 2 ^ (2 * t + 4) - 1 := by
  by_cases ht3 : t ≤ 3
  · have hcases : t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · have h1 := all_range_spec (all_range_spec check_small_all.1 (show p - 1 < 6 by omega)) (show neg < min 7 (7 - (p - 1 + 1)) by omega)
      rw [show p - 1 + 1 = p by omega] at h1; exact of_decide_eq_true h1
    · by_cases hle : p ≤ 6 ∧ neg ≤ 6
      · have h1 := all_range_spec (all_range_spec check_small_all.2.1 (show p - 1 < 6 by omega)) (show neg < min 7 (11 - (p - 1 + 1)) by omega)
        rw [show p - 1 + 1 = p by omega] at h1; exact of_decide_eq_true h1
      · unfold boundFormulaComb; dsimp only
        have h0 : ¬ (p + neg ≤ 3) := by omega
        have h1 : ¬ (p ≤ 4 ∧ neg ≤ 4) := by omega
        have h2 : ¬ (p ≤ 5 ∧ neg ≤ 5) := by omega
        simp [h0, h1, h2, hle]
    · by_cases hle : p ≤ 8 ∧ neg ≤ 8
      · have h1 := all_range_spec (all_range_spec check_small_all.2.2.1 (show p - 1 < 8 by omega)) (show neg < min 9 (15 - (p - 1 + 1)) by omega)
        rw [show p - 1 + 1 = p by omega] at h1; exact of_decide_eq_true h1
      · unfold boundFormulaComb; dsimp only
        have h0 : ¬ (p + neg ≤ 3) := by omega
        have h1 : ¬ (p ≤ 5 ∧ neg ≤ 5) := by omega
        have h2 : ¬ (p ≤ 6 ∧ neg ≤ 6) := by omega
        have h3 : ¬ (p ≤ 7 ∧ neg ≤ 7) := by omega
        simp [h0, h1, h2, h3, hle]
  · exact Nat.le_trans boundFormulaComb_le_maxStates (maxStates_le_cap t (by omega))

theorem pow_mul_boundFormulaComb_sharp {t p neg : Nat} (ht : 1 ≤ t) (hp : 1 ≤ p) (htot : p + neg ≤ 4 * t + 2) :
    2 ^ (p + neg) * boundFormulaComb t p neg ≤ (15 * t + 16) * 2 ^ (4 * t + 2) := by
  by_cases ht2 : t ≤ 2
  · have hcases : t = 1 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl
    · have h1 := all_range_spec (all_range_spec check_small_all.2.2.2.1 (show p - 1 < 6 by omega)) (show neg < min 7 (7 - (p - 1 + 1)) by omega)
      rw [show p - 1 + 1 = p by omega] at h1; exact of_decide_eq_true h1
    · by_cases hle : p ≤ 6 ∧ neg ≤ 6
      · have h1 := all_range_spec (all_range_spec check_small_all.2.2.2.2 (show p - 1 < 6 by omega)) (show neg < min 7 (11 - (p - 1 + 1)) by omega)
        rw [show p - 1 + 1 = p by omega] at h1; exact of_decide_eq_true h1
      · unfold boundFormulaComb; dsimp only
        have h0 : ¬ (p + neg ≤ 3) := by omega
        have h1 : ¬ (p ≤ 4 ∧ neg ≤ 4) := by omega
        have h2 : ¬ (p ≤ 5 ∧ neg ≤ 5) := by omega
        simp [h0, h1, h2, hle]
  · have ht3 : 3 ≤ t := by omega
    have ht1 : t ≠ 1 := by omega
    let F := p + neg
    have hterm : ∀ W jm mp k E, (k ≤ jm → neg + W + k ≤ E) → 2 ^ F * termC W p jm mp k ≤ 2 ^ E := by
      intro W jm mp k E hk; unfold termC; split
      · rename_i h; refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.min_le_right _ _)) ?_
        rw [← Nat.pow_add]; have := hk h.1; exact Nat.pow_le_pow_right (by omega) (by omega)
      · exact Nat.zero_le _
    have hlin : ∀ W jm mp a b C E, (0 ≤ jm → neg + W ≤ E) →
        (∀ k, 1 ≤ k → k ≤ 3 → k ≤ jm → neg + W + k ≤ E) → a + 3 * b ≤ C →
        2 ^ F * (c0C W p jm mp * a + slC W p jm mp * b) ≤ C * 2 ^ E := by
      intro W jm mp a b C E h0k hsk hC
      have hc0 : 2 ^ F * c0C W p jm mp ≤ 2 ^ E := hterm W jm mp 0 E h0k
      have hsl : 2 ^ F * slC W p jm mp ≤ 3 * 2 ^ E := by
        unfold slC; simp only [Nat.mul_add]
        have s1 := hterm W jm mp 1 E (hsk 1 (by decide) (by decide))
        have s2 := hterm W jm mp 2 E (hsk 2 (by decide) (by decide))
        have s3 := hterm W jm mp 3 E (hsk 3 (by decide) (by decide))
        omega
      have e1 : 2 ^ F * (c0C W p jm mp * a) ≤ a * 2 ^ E := by
        have : 2 ^ F * (c0C W p jm mp * a) = a * (2 ^ F * c0C W p jm mp) := by ac_rfl
        rw [this]; exact Nat.mul_le_mul_left a hc0
      have e2 : 2 ^ F * (slC W p jm mp * b) ≤ (3 * b) * 2 ^ E := by
        have : 2 ^ F * (slC W p jm mp * b) = b * (2 ^ F * slC W p jm mp) := by ac_rfl
        rw [this]; have hm := Nat.mul_le_mul_left b hsl
        have heq : b * (3 * 2 ^ E) = (3 * b) * 2 ^ E := by rw [← Nat.mul_assoc, Nat.mul_comm b 3]
        rw [heq] at hm; exact hm
      rw [Nat.mul_add]
      refine Nat.le_trans (Nat.add_le_add e1 e2) ?_
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hC
    have hscale : ∀ A B S E, A ≤ B * S → S ≤ 2 ^ (4 * t + 2 - E) → E ≤ 4 * t + 2 → A * 2 ^ E ≤ B * 2 ^ (4 * t + 2) := by
      intro A B S E hAB hS hE
      have h1 := Nat.le_trans hAB (Nat.mul_le_mul_left B hS)
      have h2 := Nat.mul_le_mul_right (2 ^ E) h1
      rw [Nat.mul_assoc, ← Nat.pow_add, show 4 * t + 2 - E + E = 4 * t + 2 by omega] at h2
      exact h2
    have h0 : 2 ^ F * (if F ≤ 3 then (2 * F - 1) * (t + 1) else 0) ≤ 2 ^ (4 * t + 2) := by
      split
      · rename_i hF3
        have hF8 : 2 ^ F ≤ 8 := Nat.pow_le_pow_right (by omega) hF3
        have h5 : 2 ^ F * ((2 * F - 1) * (t + 1)) ≤ 40 * (t + 1) := by
          rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul hF8 (show 2 * F - 1 ≤ 5 by omega)) (by decide))
        have hg : ∀ k, 3 ≤ k → 40 * (k + 1) ≤ 2 ^ (4 * k + 2) := fun k hk => by
          induction hk with
          | refl => decide
          | @step m hm ih =>
            rw [show 4 * (m + 1) + 2 = (4 * m + 2) + 4 by omega, Nat.pow_add]; change _ ≤ _ * 16; omega
        exact Nat.le_trans h5 (hg t ht3)
      · simp
    have h1 : 2 ^ F * (if p ≤ t + 2 ∧ neg ≤ t + 2 then
        3 * (c0C (t + 1) p (min (1 - (neg - (t + 1))) (p - 1)) (maxProd (t + 1)) * F +
          slC (t + 1) p (min (1 - (neg - (t + 1))) (p - 1)) (maxProd (t + 1)) * p) else 0) ≤ 3 * 2 ^ (4 * t + 2) := by
      clear h0; split
      · let jm1 := min (1 - (neg - (t + 1))) (p - 1)
        have hl := hlin (t + 1) jm1 (maxProd (t + 1)) F p (5 * t + 10) (2 * t + 3)
          (fun _ => by omega) (fun k _ _ hk => by dsimp only [jm1] at hk; omega) (by dsimp only [F]; omega)
        have hm := Nat.mul_le_mul_left 3 hl
        have heql : 2 ^ F * (3 * (c0C (t + 1) p jm1 (maxProd (t + 1)) * F + slC (t + 1) p jm1 (maxProd (t + 1)) * p)) =
            3 * (2 ^ F * (c0C (t + 1) p jm1 (maxProd (t + 1)) * F + slC (t + 1) p jm1 (maxProd (t + 1)) * p)) := by ac_rfl
        rw [heql]
        have hm' : 3 * (2 ^ F * (c0C (t + 1) p jm1 (maxProd (t + 1)) * F + slC (t + 1) p jm1 (maxProd (t + 1)) * p)) ≤
            (3 * (5 * t + 10)) * 2 ^ (2 * t + 3) := by rw [Nat.mul_assoc]; exact hm
        have hsc : (3 * (5 * t + 10)) * 2 ^ (2 * t + 3) ≤ 3 * 2 ^ (4 * t + 2) := by
          refine hscale (3 * (5 * t + 10)) 3 (8 * t + 2) (2 * t + 3) (by omega) ?_ (by omega)
          have hg : ∀ k, 3 ≤ k → 8 * k + 2 ≤ 2 ^ (2 * k - 1) := fun k hk => by
            induction hk with
            | refl => decide
            | @step m hm ih =>
              have : 3 ≤ m := hm
              rw [show 2 * (m + 1) - 1 = (2 * m - 1) + 2 by omega, Nat.pow_add]; change _ ≤ _ * 4; omega
          simpa [show 4 * t + 2 - (2 * t + 3) = 2 * t - 1 by omega] using hg t ht3
        exact Nat.le_trans hm' hsc
      · simp
    have h2 : 2 ^ F * (if p ≤ t + 3 ∧ neg ≤ t + 3 then
        c0C (t + 1) p (min (2 - (neg - (t + 1))) (p - 1)) (maxProd (t + 1)) * (F - 1) +
          slC (t + 1) p (min (2 - (neg - (t + 1))) (p - 1)) (maxProd (t + 1)) * p +
          c0C (t + 1) p (min (2 - (neg - (t + 1))) (p - 1)) (maxProd (t + 1)) +
          slC (t + 1) p (min (2 - (neg - (t + 1))) (p - 1)) (maxProd (t + 1)) * 2 else 0) ≤ 2 * 2 ^ (4 * t + 2) := by
      clear h0 h1; split
      · let jm2 := min (2 - (neg - (t + 1))) (p - 1)
        let c0 := c0C (t + 1) p jm2 (maxProd (t + 1)); let sl := slC (t + 1) p jm2 (maxProd (t + 1))
        have heq : c0 * (F - 1) + sl * p + c0 + sl * 2 = c0 * ((F - 1) + 1) + sl * (p + 2) := by
          simp only [Nat.mul_add, Nat.mul_one]; ac_rfl
        rw [heq]
        have hc0 : 2 ^ F * c0 ≤ 2 ^ (2 * t + 4) := hterm (t + 1) jm2 (maxProd (t + 1)) 0 (2 * t + 4) (fun _ => by omega)
        have hsl : 2 ^ F * sl ≤ 2 * 2 ^ (2 * t + 4) := by
          dsimp only [sl]; unfold slC
          have ht30 : termC (t + 1) p jm2 (maxProd (t + 1)) 3 = 0 := by unfold termC; rw [if_neg (by dsimp only [jm2]; omega)]
          rw [ht30, Nat.add_zero, Nat.mul_add]
          have s1 := hterm (t + 1) jm2 (maxProd (t + 1)) 1 (2 * t + 4) (fun hk => by dsimp only [jm2] at hk; omega)
          have s2 := hterm (t + 1) jm2 (maxProd (t + 1)) 2 (2 * t + 4) (fun hk => by dsimp only [jm2] at hk; omega)
          omega
        rw [Nat.mul_add]
        have e1 : 2 ^ F * (c0 * ((F - 1) + 1)) ≤ ((F - 1) + 1) * 2 ^ (2 * t + 4) := by
          have : 2 ^ F * (c0 * ((F - 1) + 1)) = ((F - 1) + 1) * (2 ^ F * c0) := by ac_rfl
          rw [this]; exact Nat.mul_le_mul_left _ hc0
        have e2 : 2 ^ F * (sl * (p + 2)) ≤ (2 * (p + 2)) * 2 ^ (2 * t + 4) := by
          have : 2 ^ F * (sl * (p + 2)) = (p + 2) * (2 ^ F * sl) := by ac_rfl
          rw [this]; have hm := Nat.mul_le_mul_left (p + 2) hsl
          have heq2 : (p + 2) * (2 * 2 ^ (2 * t + 4)) = (2 * (p + 2)) * 2 ^ (2 * t + 4) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (p + 2) 2]
          rw [heq2] at hm; exact hm
        have hl : 2 ^ F * (c0 * ((F - 1) + 1)) + 2 ^ F * (sl * (p + 2)) ≤ (4 * t + 16) * 2 ^ (2 * t + 4) := by
          have hs := Nat.add_le_add e1 e2; rw [← Nat.add_mul] at hs
          exact Nat.le_trans hs (Nat.mul_le_mul_right _ (by dsimp only [F]; omega))
        refine Nat.le_trans hl (hscale (4 * t + 16) 2 (8 * t - 8) (2 * t + 4) (by omega) ?_ (by omega))
        have hg : ∀ k, 3 ≤ k → 8 * k - 8 ≤ 2 ^ (2 * k - 2) := fun k hk => by
          induction hk with
          | refl => decide
          | @step m hm ih =>
            have : 3 ≤ m := hm
            rw [show 2 * (m + 1) - 2 = (2 * m - 2) + 2 by omega, Nat.pow_add]; change _ ≤ _ * 4; omega
        simpa [show 4 * t + 2 - (2 * t + 4) = 2 * t - 2 by omega] using hg t ht3
      · simp
    have h3 : 2 ^ F * (if p ≤ (if t = 1 then 1 else t + 1) + 3 ∧ neg ≤ (if t = 1 then 1 else t + 1) + 3 ∧ (t ≠ 1 ∨ F ≤ 5) then
        c0C (if t = 1 then 1 else t + 1) p (min (3 - (neg - (if t = 1 then 1 else t + 1))) (p - 1)) (maxProd (if t = 1 then 1 else t + 1)) * (2 * F - 2) +
          slC (if t = 1 then 1 else t + 1) p (min (3 - (neg - (if t = 1 then 1 else t + 1))) (p - 1)) (maxProd (if t = 1 then 1 else t + 1)) * (3 * p) else 0) ≤
        (4 * t) * 2 ^ (4 * t + 2) := by
      clear h0 h1 h2; simp only [ht1, ↓reduceIte]; split
      · let jm3 := min (3 - (neg - (t + 1))) (p - 1)
        refine Nat.le_trans (hlin (t + 1) jm3 (maxProd (t + 1)) (2 * F - 2) (3 * p) (13 * t + 50) (2 * t + 5)
          (fun _ => by omega) (fun k _ _ hk => by dsimp only [jm3] at hk; omega) (by dsimp only [F]; omega))
          (hscale (13 * t + 50) (4 * t) 8 (2 * t + 5) (by omega) ?_ (by omega))
        exact Nat.le_trans (show 8 ≤ 2 ^ 3 from Nat.le_refl _) (Nat.pow_le_pow_right (by omega) (by omega))
      · simp
    have h4 : 2 ^ F * (if p ≤ 2 * t + 2 ∧ neg ≤ 2 * t + 2 then
        c0C (2 * t) p (jmBrg t p neg) (maxProd t * maxProd t) * (2 * F - 2) +
          slC (2 * t) p (jmBrg t p neg) (maxProd t * maxProd t) * (3 * p) else 0) ≤ (11 * t + 10) * 2 ^ (4 * t + 2) := by
      clear h0 h1 h2 h3; split
      · let mpb := maxProd t * maxProd t; let jm := jmBrg t p neg
        have hj3_neg : 3 ≤ jm → neg ≤ t ∧ p ≤ t + 3 := fun hk => by
          unfold jm jmBrg at hk; split at hk <;> omega
        have hj2_neg : 2 ≤ jm → neg ≤ 2 * t := fun hk => by
          unfold jm jmBrg at hk; split at hk <;> omega
        have hj1_neg : 1 ≤ jm → neg ≤ 2 * t + 1 := fun hk => by
          unfold jm jmBrg at hk; split at hk <;> omega
        unfold slC
        by_cases hn2 : neg = 2 * t + 2
        · have hs0 : termC (2 * t) p jm mpb 1 + termC (2 * t) p jm mpb 2 + termC (2 * t) p jm mpb 3 = 0 := by
            unfold termC
            rw [if_neg (fun h => by have := hj1_neg h.1; omega),
                if_neg (fun h => by have := hj2_neg h.1; omega),
                if_neg (fun h => by have := (hj3_neg h.1).1; omega)]
          rw [hs0, Nat.zero_mul, Nat.add_zero]
          have hc0 : 2 ^ F * c0C (2 * t) p jm mpb ≤ 2 ^ (4 * t + 2) := hterm (2 * t) jm mpb 0 (4 * t + 2) (fun _ => by omega)
          have : 2 ^ F * (c0C (2 * t) p jm mpb * (2 * F - 2)) = (2 * F - 2) * (2 ^ F * c0C (2 * t) p jm mpb) := by ac_rfl
          rw [this]; exact Nat.le_trans (Nat.mul_le_mul_left _ hc0) (Nat.mul_le_mul_right _ (by dsimp only [F]; omega))
        · by_cases hn1 : neg = 2 * t + 1
          · have hs23 : termC (2 * t) p jm mpb 2 = 0 ∧ termC (2 * t) p jm mpb 3 = 0 := by
              unfold termC
              exact ⟨if_neg (fun h => by have := hj2_neg h.1; omega), if_neg (fun h => by have := (hj3_neg h.1).1; omega)⟩
            rw [hs23.1, hs23.2, Nat.add_zero, Nat.add_zero]
            have hc0 : 2 ^ F * c0C (2 * t) p jm mpb ≤ 2 ^ (4 * t + 1) := hterm (2 * t) jm mpb 0 (4 * t + 1) (fun _ => by omega)
            have hs1 : 2 ^ F * termC (2 * t) p jm mpb 1 ≤ 2 ^ (4 * t + 2) := hterm (2 * t) jm mpb 1 (4 * t + 2) (fun _ => by omega)
            have hpw : 2 ^ (4 * t + 2) = 2 * 2 ^ (4 * t + 1) := by
              rw [show 4 * t + 2 = (4 * t + 1) + 1 by omega, Nat.pow_succ]; omega
            rw [Nat.mul_add]
            have e1 : 2 ^ F * (c0C (2 * t) p jm mpb * (2 * F - 2)) ≤ (2 * F - 2) * 2 ^ (4 * t + 1) := by
              have : 2 ^ F * (c0C (2 * t) p jm mpb * (2 * F - 2)) = (2 * F - 2) * (2 ^ F * c0C (2 * t) p jm mpb) := by ac_rfl
              rw [this]; exact Nat.mul_le_mul_left _ hc0
            have e2 : 2 ^ F * (termC (2 * t) p jm mpb 1 * (3 * p)) ≤ (6 * p) * 2 ^ (4 * t + 1) := by
              have : 2 ^ F * (termC (2 * t) p jm mpb 1 * (3 * p)) = (3 * p) * (2 ^ F * termC (2 * t) p jm mpb 1) := by ac_rfl
              rw [this]; have hm := Nat.mul_le_mul_left (3 * p) hs1
              have heq : (3 * p) * (2 * 2 ^ (4 * t + 1)) = (6 * p) * 2 ^ (4 * t + 1) := by rw [← Nat.mul_assoc]; congr 1; omega
              rw [hpw, heq] at hm; exact hm
            refine Nat.le_trans (Nat.add_le_add e1 e2) ?_
            rw [← Nat.add_mul, hpw, ← Nat.mul_assoc]
            exact Nat.mul_le_mul_right _ (by dsimp only [F]; omega)
          · have hc0 : 2 ^ F * c0C (2 * t) p jm mpb ≤ 2 ^ (4 * t) := hterm (2 * t) jm mpb 0 (4 * t) (fun _ => by omega)
            have hs1 : 2 ^ F * termC (2 * t) p jm mpb 1 ≤ 2 ^ (4 * t + 1) := hterm (2 * t) jm mpb 1 (4 * t + 1) (fun _ => by omega)
            have hs2 : 2 ^ F * termC (2 * t) p jm mpb 2 ≤ 2 ^ (4 * t + 2) := hterm (2 * t) jm mpb 2 (4 * t + 2) (fun _ => by omega)
            have hs3 : 2 ^ F * termC (2 * t) p jm mpb 3 ≤ (if p ≤ t + 3 then 1 else 0) * 2 ^ (4 * t) := by
              by_cases h3 : 3 ≤ jm
              · rw [if_pos (hj3_neg h3).2, Nat.one_mul]
                exact hterm (2 * t) jm mpb 3 (4 * t) (fun _ => by have := (hj3_neg h3).1; omega)
              · unfold termC; rw [if_neg (fun h => h3 h.1)]; exact Nat.zero_le _
            have hp1 : 2 ^ (4 * t + 1) = 2 * 2 ^ (4 * t) := by rw [Nat.pow_succ]; omega
            have hp2 : 2 ^ (4 * t + 2) = 4 * 2 ^ (4 * t) := by rw [Nat.pow_add]; omega
            have hdist : 2 ^ F * (c0C (2 * t) p jm mpb * (2 * F - 2) +
                (termC (2 * t) p jm mpb 1 + termC (2 * t) p jm mpb 2 + termC (2 * t) p jm mpb 3) * (3 * p)) =
                2 ^ F * (c0C (2 * t) p jm mpb * (2 * F - 2)) +
                ((2 ^ F * (termC (2 * t) p jm mpb 1 * (3 * p)) + 2 ^ F * (termC (2 * t) p jm mpb 2 * (3 * p))) +
                 2 ^ F * (termC (2 * t) p jm mpb 3 * (3 * p))) := by
              simp only [Nat.add_mul, Nat.mul_add]
            rw [hdist]
            have e0 : 2 ^ F * (c0C (2 * t) p jm mpb * (2 * F - 2)) ≤ (2 * F - 2) * 2 ^ (4 * t) := by
              have : 2 ^ F * (c0C (2 * t) p jm mpb * (2 * F - 2)) = (2 * F - 2) * (2 ^ F * c0C (2 * t) p jm mpb) := by ac_rfl
              rw [this]; exact Nat.mul_le_mul_left _ hc0
            have e1 : 2 ^ F * (termC (2 * t) p jm mpb 1 * (3 * p)) ≤ (6 * p) * 2 ^ (4 * t) := by
              have : 2 ^ F * (termC (2 * t) p jm mpb 1 * (3 * p)) = (3 * p) * (2 ^ F * termC (2 * t) p jm mpb 1) := by ac_rfl
              rw [this]; have hm := Nat.mul_le_mul_left (3 * p) hs1
              have heq : (3 * p) * (2 * 2 ^ (4 * t)) = (6 * p) * 2 ^ (4 * t) := by rw [← Nat.mul_assoc]; congr 1; omega
              rw [hp1, heq] at hm; exact hm
            have e2 : 2 ^ F * (termC (2 * t) p jm mpb 2 * (3 * p)) ≤ (12 * p) * 2 ^ (4 * t) := by
              have : 2 ^ F * (termC (2 * t) p jm mpb 2 * (3 * p)) = (3 * p) * (2 ^ F * termC (2 * t) p jm mpb 2) := by ac_rfl
              rw [this]; have hm := Nat.mul_le_mul_left (3 * p) hs2
              have heq : (3 * p) * (4 * 2 ^ (4 * t)) = (12 * p) * 2 ^ (4 * t) := by rw [← Nat.mul_assoc]; congr 1; omega
              rw [hp2, heq] at hm; exact hm
            have e3 : 2 ^ F * (termC (2 * t) p jm mpb 3 * (3 * p)) ≤ (if p ≤ t + 3 then 3 * p else 0) * 2 ^ (4 * t) := by
              have : 2 ^ F * (termC (2 * t) p jm mpb 3 * (3 * p)) = (3 * p) * (2 ^ F * termC (2 * t) p jm mpb 3) := by ac_rfl
              rw [this]; have hm := Nat.mul_le_mul_left (3 * p) hs3
              have hm' : (3 * p) * ((if p ≤ t + 3 then 1 else 0) * 2 ^ (4 * t)) = ((3 * p) * (if p ≤ t + 3 then 1 else 0)) * 2 ^ (4 * t) :=
                (Nat.mul_assoc _ _ _).symm
              rw [hm'] at hm
              exact Nat.le_trans hm (Nat.mul_le_mul_right _ (by split <;> omega))
            have esum := Nat.add_le_add e0 (Nat.add_le_add (Nat.add_le_add e1 e2) e3)
            rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul] at esum
            refine Nat.le_trans esum ?_
            rw [hp2, ← Nat.mul_assoc]
            refine Nat.mul_le_mul_right _ ?_
            dsimp only [F]; split <;> omega
      · simp
    unfold boundFormulaComb; dsimp only
    rw [Nat.mul_add (2 ^ F), Nat.mul_add (2 ^ F), Nat.mul_add (2 ^ F), Nat.mul_add (2 ^ F)]
    have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h0 h1) h2) h3) h4
    refine Nat.le_trans hsum ?_
    have heq : 2 ^ (4 * t + 2) + 3 * 2 ^ (4 * t + 2) + 2 * 2 ^ (4 * t + 2) +
        (4 * t) * 2 ^ (4 * t + 2) + (11 * t + 10) * 2 ^ (4 * t + 2) =
        (1 + 3 + 2 + (4 * t) + (11 * t + 10)) * 2 ^ (4 * t + 2) := by
      simp only [Nat.add_mul, Nat.one_mul]
    rw [heq]; exact Nat.mul_le_mul_right _ (by omega)
theorem buildCands_len_le_comb {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (hbin : IsBinary D.forest) (m : Sample n) (hpos : 1 ≤ (elems m.pos).length) : (buildCands D m).length ≤ boundFormulaComb t (elems m.pos).length (elems m.neg).length := by { classical let P := elems m.pos; let N := elems m.neg; let Fm := sampleHomes D m; have hPnd : P.Nodup := nodup_elems m.pos; have hFm_ne : ∃ u, Fm u := by { cases hP : elems m.pos with | nil => { simp [hP] at hpos } | cons x _ => { exact ⟨home D x, x, Or.inl ((mem_elems m.pos x).mp (by rw [hP]; exact List.mem_cons_self)), rfl⟩ } }; have hFm_len : (elems Fm).length ≤ P.length + N.length := by { rw [← setCard_eq]; exact card_sampleHomes_le D m }; have hBr_len : (elems (VBrOnly D.forest Fm)).length ≤ P.length + N.length - 1 := by { have := card_vBrOnly_lt D.forest (setCard Fm) Fm rfl hFm_ne; rw [setCard_eq, setCard_eq] at this; omega }; have hE_len : (vEdges D.forest Fm).length ≤ 2 * (P.length + N.length) - 2 := by { have := vEdges_len_le D.forest D.root D.root_unique hFm_ne; rw [setCard_eq] at this; omega }; have hVT_len : (elems (VTree D.forest Fm)).length ≤ 2 * (P.length + N.length) - 1 := by { have h1 : setCard (VTree D.forest Fm) ≤ setCard Fm + setCard (VBrOnly D.forest Fm) := Nat.le_trans (card_le fun u hu => if h : Fm u then Or.inl h else Or.inr ⟨hu.resolve_left h, h⟩) (card_union_le _ _); rw [setCard_eq, setCard_eq, setCard_eq] at h1; omega }; have hsum_lin : ∀ {α : Type} (L : List α) (g : α → Nat) (c0 sl : Nat), (L.map fun x => c0 + sl * g x).sum = c0 * L.length + sl * (L.map g).sum := by { intro α L g c0 sl; induction L with | nil => { simp } | cons x L ih => { simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.mul_succ, Nat.mul_add]; omega } }; unfold buildCands boundFormulaComb; dsimp only; simp only [List.length_append]; let mp1 := maxProd (t + 1); let mpb := maxProd t * maxProd t; let Wcb := if t = 1 then 1 else t + 1; let mpcb := maxProd Wcb; have hB0 : (if P.length + N.length ≤ 3 then (elems (VTree D.forest Fm)).flatMap (fun v => (elems (D.bags v)).map (@Cand.bag n G)) else []).length ≤ if P.length + N.length ≤ 3 then (2 * (P.length + N.length) - 1) * (t + 1) else 0 := by { split; { refine Nat.le_trans (flatMap_len_le _ _ (t + 1) fun v _ => by { rw [List.length_map, ← setCard_eq]; exact D.width_bound v }) (Nat.mul_le_mul_right _ hVT_len) }; { simp } }; have hB1 : (if P.length ≤ t + 2 ∧ N.length ≤ t + 2 then (elems Fm).flatMap (fun v => cutCands (t + 1) (min (1 - (N.length - (t + 1))) (P.length - 1)) P (M_at D m v) (cutCopyAbove D v) ++ (childrenList D.forest v).flatMap fun q => if hq : ParentStep D.forest v q then cutCands (t + 1) (min (1 - (N.length - (t + 1))) (P.length - 1)) P (M_at D m v) (cutChild D v q hq) else []) else []).length ≤ if P.length ≤ t + 2 ∧ N.length ≤ t + 2 then 3 * (c0C (t + 1) P.length (min (1 - (N.length - (t + 1))) (P.length - 1)) mp1 * (P.length + N.length) + slC (t + 1) P.length (min (1 - (N.length - (t + 1))) (P.length - 1)) mp1 * P.length) else 0 := by { split; { let jm := min (1 - (N.length - (t + 1))) (P.length - 1); let c0 := c0C (t + 1) P.length jm mp1; let sl := slC (t + 1) P.length jm mp1; refine Nat.le_trans (flatMap_len_sum_le (elems Fm) _ (fun v => 3 * (c0 + sl * (M_at D m v).length)) fun v _ => ?_) ?_; { rw [List.length_append]; have ha : (cutCands (t + 1) jm P (M_at D m v) (cutCopyAbove D v)).length ≤ c0 + sl * (M_at D m v).length := cutCands_comb_le (S := cutCopyAbove D v) hPnd (Nat.le_trans (M_at_len_le D m v) (by omega)) (D.width_bound v); have hb : ((childrenList D.forest v).flatMap fun q => if hq : ParentStep D.forest v q then cutCands (t + 1) jm P (M_at D m v) (cutChild D v q hq) else []).length ≤ 2 * (c0 + sl * (M_at D m v).length) := by { refine Nat.le_trans (flatMap_len_le _ _ (c0 + sl * (M_at D m v).length) fun q _ => ?_) (Nat.mul_le_mul_right _ (hbin v)); split; { exact cutCands_comb_le (S := cutChild D v q _) hPnd (Nat.le_trans (M_at_len_le D m v) (by omega)) (D.width_bound v) }; { simp } }; dsimp only [jm, c0, sl] at *; omega }; { have hfac : ∀ L : List (Fin a), (L.map fun v => 3 * (c0 + sl * (M_at D m v).length)).sum = 3 * (L.map fun v => c0 + sl * (M_at D m v).length).sum := fun L => by { induction L with | nil => simp | cons _ _ ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, ← Nat.mul_add] }; rw [hfac, hsum_lin]; exact Nat.mul_le_mul_left 3 (Nat.add_le_add (Nat.mul_le_mul_left c0 hFm_len) (Nat.mul_le_mul_left sl (sum_M_at_le D m))) } }; { simp } }; have hB23 : (if P.length ≤ t + 3 ∧ N.length ≤ t + 3 then (elems (VBrOnly D.forest Fm)).flatMap (fun v => cutCands (t + 1) (min (2 - (N.length - (t + 1))) (P.length - 1)) P (M_br D m v) (cutCopyAbove D v)) else []).length + (if P.length ≤ t + 3 ∧ N.length ≤ t + 3 then if hr : ∃ r, VTree D.forest Fm r ∧ vPar D.forest Fm r = none then cutCands (t + 1) (min (2 - (N.length - (t + 1))) (P.length - 1)) P (if Fm hr.choose then M_at D m hr.choose else M_br D m hr.choose) (cutAboveRoot D hr.choose) else [] else []).length ≤ if P.length ≤ t + 3 ∧ N.length ≤ t + 3 then c0C (t + 1) P.length (min (2 - (N.length - (t + 1))) (P.length - 1)) mp1 * (P.length + N.length - 1) + slC (t + 1) P.length (min (2 - (N.length - (t + 1))) (P.length - 1)) mp1 * P.length + c0C (t + 1) P.length (min (2 - (N.length - (t + 1))) (P.length - 1)) mp1 + slC (t + 1) P.length (min (2 - (N.length - (t + 1))) (P.length - 1)) mp1 * 2 else 0 := by { split; { let jm := min (2 - (N.length - (t + 1))) (P.length - 1); let c0 := c0C (t + 1) P.length jm mp1; let sl := slC (t + 1) P.length jm mp1; have hbr : ((elems (VBrOnly D.forest Fm)).flatMap fun v => cutCands (t + 1) jm P (M_br D m v) (cutCopyAbove D v)).length ≤ c0 * (P.length + N.length - 1) + sl * P.length := by { refine Nat.le_trans (flatMap_len_sum_le _ _ (fun v => c0 + sl * (M_br D m v).length) fun v _ => cutCands_comb_le (S := cutCopyAbove D v) hPnd (Nat.le_trans (M_br_len_le D hbin m v) (by omega)) (D.width_bound v)) ?_; rw [hsum_lin]; exact Nat.add_le_add (Nat.mul_le_mul_left c0 hBr_len) (Nat.mul_le_mul_left sl (sum_M_br_le D m)) }; have hrt : (if hr : ∃ r, VTree D.forest Fm r ∧ vPar D.forest Fm r = none then cutCands (t + 1) jm P (if Fm hr.choose then M_at D m hr.choose else M_br D m hr.choose) (cutAboveRoot D hr.choose) else []).length ≤ c0 + sl * 2 := by { split; { rename_i hr; have hMr : (if Fm hr.choose then M_at D m hr.choose else M_br D m hr.choose).length ≤ 2 := by { split; { exact Nat.le_trans (M_at_len_le D m _) (by omega) }; { exact M_br_len_le D hbin m _ } }; exact Nat.le_trans (cutCands_comb_le (S := cutAboveRoot D hr.choose) hPnd (Nat.le_trans hMr (by omega)) (D.width_bound _)) (Nat.add_le_add_left (Nat.mul_le_mul_left sl hMr) c0) }; { simp } }; have h12 := Nat.add_le_add hbr hrt; rw [← Nat.add_assoc] at h12; exact h12 }; { simp } }; have hB4 : (if P.length ≤ Wcb + 3 ∧ N.length ≤ Wcb + 3 ∧ (t ≠ 1 ∨ P.length + N.length ≤ 5) then (vEdges D.forest Fm).flatMap (fun e => if h : StrictAncestor D.forest e.1 e.2 ∧ setCard (D.bags e.1) ≤ Wcb then cutCands Wcb (min (3 - (N.length - Wcb)) (P.length - 1)) P (M_edge D m e.1 e.2) (cutCopyBelow D e.1 e.2 h.1) else []) else []).length ≤ if P.length ≤ Wcb + 3 ∧ N.length ≤ Wcb + 3 ∧ (t ≠ 1 ∨ P.length + N.length ≤ 5) then c0C Wcb P.length (min (3 - (N.length - Wcb)) (P.length - 1)) mpcb * (2 * (P.length + N.length) - 2) + slC Wcb P.length (min (3 - (N.length - Wcb)) (P.length - 1)) mpcb * (3 * P.length) else 0 := by { split; { let jm := min (3 - (N.length - Wcb)) (P.length - 1); let c0 := c0C Wcb P.length jm mpcb; let sl := slC Wcb P.length jm mpcb; refine Nat.le_trans (flatMap_len_sum_le _ _ (fun e => c0 + sl * (M_edge D m e.1 e.2).length) fun e _ => ?_) ?_; { split; { rename_i h; have hwall : setCard (cutCopyBelow D e.1 e.2 h.1).wall ≤ Wcb := by { unfold cutCopyBelow; split <;> exact h.2 }; exact cutCands_comb_le (S := cutCopyBelow D e.1 e.2 h.1) hPnd (M_edge_len_le D hbin m h.1) hwall }; { simp } }; { rw [hsum_lin]; exact Nat.add_le_add (Nat.mul_le_mul_left c0 hE_len) (Nat.mul_le_mul_left sl (sum_M_edge_le D hbin m)) } }; { simp } }; have hB5 : (if P.length ≤ 2 * t + 2 ∧ N.length ≤ 2 * t + 2 then (vEdges D.forest Fm).flatMap (fun e => if h : StrictAncestor D.forest e.1 e.2 then if hne : D.bags e.1 ≠ D.bags e.2 then let STop := cutBridgeTop D e.1 e.2 h hne; let SBot := cutBridgeBot D e.1 e.2 h hne; let SAll := cutBridge D e.1 e.2 h hne; (sublistsFilt (2 * t) P.length (jmBrg t P.length N.length) (M_edge D m e.1 e.2)).flatMap fun outSub => let uList := P.filter fun x => decide (x ∉ outSub); let uTop := uList.filter fun x => decide (¬ InSub D.forest e.2 (home D x)); let uBot := uList.filter fun x => decide (InSub D.forest e.2 (home D x)); (choices (hitFibers STop (fun x => x ∈ uTop))).flatMap fun o1 => (choices (hitFibers SBot (fun x => x ∈ uBot))).map fun o2 => Cand.bridge STop SBot SAll uTop uBot o1 o2 else [] else []) else []).length ≤ if P.length ≤ 2 * t + 2 ∧ N.length ≤ 2 * t + 2 then c0C (2 * t) P.length (jmBrg t P.length N.length) mpb * (2 * (P.length + N.length) - 2) + slC (2 * t) P.length (jmBrg t P.length N.length) mpb * (3 * P.length) else 0 := by { split; { let jm := jmBrg t P.length N.length; let c0 := c0C (2 * t) P.length jm mpb; let sl := slC (2 * t) P.length jm mpb; refine Nat.le_trans (flatMap_len_sum_le _ _ (fun e => c0 + sl * (M_edge D m e.1 e.2).length) fun e _ => ?_) ?_; { split; { rename_i h; split; { rename_i hne; let STop := cutBridgeTop D e.1 e.2 h hne; let SBot := cutBridgeBot D e.1 e.2 h hne; have hWT : setCard STop.wall ≤ t := cutBridgeTop_wall_le D h hne; have hWB : setCard SBot.wall ≤ t := cutBridgeBot_wall_le D h hne; refine Nat.le_trans (flatMap_len_sum_le _ _ (fun outSub => min mpb (2 ^ (2 * t - (P.length - outSub.length)))) fun outSub _ => ?_) (sublistsFilt_comb_len (2 * t) P.length jm mpb (M_edge D m e.1 e.2) (M_edge_len_le D hbin m h)); let uList := P.filter fun x => decide (x ∉ outSub); let q : Fin n → Bool := fun x => decide (InSub D.forest e.2 (home D x)); let uTop := uList.filter fun x => decide (¬ InSub D.forest e.2 (home D x)); let uBot := uList.filter q; have huTop_eq : uTop = uList.filter fun x => !q x := by { apply List.filter_congr; intro x _; simp [q] }; let C1 := (choices (hitFibers STop (fun x => x ∈ uTop))).length; let C2 := (choices (hitFibers SBot (fun x => x ∈ uBot))).length; have hprod : ((choices (hitFibers STop (fun x => x ∈ uTop))).flatMap fun o1 => (choices (hitFibers SBot (fun x => x ∈ uBot))).map fun o2 => Cand.bridge STop SBot (cutBridge D e.1 e.2 h hne) uTop uBot o1 o2).length ≤ C1 * C2 := flatMap_len_le _ _ C2 fun _ _ => by { simp [C2] }; have hmp_le : C1 * C2 ≤ mpb := by { have h1 : C1 ≤ maxProd t := by { dsimp only [C1]; rw [choices_len]; exact prod_le_maxProd _ (Nat.le_trans (hitFibers_sum_le STop _) hWT) }; have h2 : C2 ≤ maxProd t := by { dsimp only [C2]; rw [choices_len]; exact prod_le_maxProd _ (Nat.le_trans (hitFibers_sum_le SBot _) hWB) }; exact Nat.mul_le_mul h1 h2 }; have hpow_le : C1 * C2 ≤ 2 ^ (2 * t - (P.length - outSub.length)) := by { have hndU : uList.Nodup := hPnd.filter _; have hp1 : 2 ^ uTop.length * C1 ≤ 2 ^ t := Nat.le_trans (choices_hit_pow (uList := uTop) STop (hndU.filter _)) (Nat.pow_le_pow_right (by omega) hWT); have hp2 : 2 ^ uBot.length * C2 ≤ 2 ^ t := Nat.le_trans (choices_hit_pow (uList := uBot) SBot (hndU.filter _)) (Nat.pow_le_pow_right (by omega) hWB); have hsumU : uTop.length + uBot.length = uList.length := by { rw [huTop_eq]; clear hp1 hp2 hprod hmp_le huTop_eq; dsimp only [uBot]; induction uList with | nil => rfl | cons a xs ih => simp only [List.filter_cons]; cases q a <;> simp <;> omega }; have hmul : 2 ^ uList.length * (C1 * C2) ≤ 2 ^ (2 * t) := by { have heq : 2 ^ uList.length * (C1 * C2) = (2 ^ uTop.length * C1) * (2 ^ uBot.length * C2) := by { rw [← hsumU, Nat.pow_add]; ac_rfl }; rw [heq]; refine Nat.le_trans (Nat.mul_le_mul hp1 hp2) ?_; rw [← Nat.pow_add, Nat.two_mul]; exact Nat.le_refl _ }; exact pow_cancel_le hmul (filter_compl_ge hPnd outSub) }; exact Nat.le_trans hprod (Nat.le_min.mpr ⟨hmp_le, hpow_le⟩) }; { simp } }; { simp } }; { rw [hsum_lin]; exact Nat.add_le_add (Nat.mul_le_mul_left c0 hE_len) (Nat.mul_le_mul_left sl (sum_M_edge_le D hbin m)) } }; { simp } }; dsimp only [P, N, Fm, mp1, mpb, Wcb, mpcb] at hB0 hB1 hB23 hB4 hB5; have h0123 := Nat.add_le_add (Nat.add_le_add hB0 hB1) hB23; rw [← Nat.add_assoc] at h0123; exact Nat.add_le_add (Nat.add_le_add h0123 hB4) hB5 }
theorem nodup_filter {α : Type} (p : α → Bool) {L : List α} (h : L.Nodup) : (L.filter p).Nodup := by { induction L with | nil => { exact List.nodup_nil } | cons a L ih => { rw [List.nodup_cons] at h; rw [List.filter_cons]; split; { exact List.nodup_cons.mpr ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩ }; { exact ih h.2 } } }
theorem sampleSize_eq {n : Nat} (m : Sample n) : sampleSize m = (elems m.pos).length + (elems m.neg).length := by { classical unfold sampleSize; rw [setCard_eq]; have hfeq : ∀ (P : VertexSet n) [DecidablePred P], (elems P).length = ((List.finRange n).filter fun v => decide (P v)).length := by { intro P inst; unfold elems; congr 1; apply List.filter_congr; intro x _; by_cases hx : P x <;> simp [hx] }; rw [hfeq, hfeq, hfeq]; have hdisj : ∀ L : List (Fin n), (L.filter fun v => decide (m.pos v ∨ m.neg v)).length = (L.filter fun v => decide (m.pos v)).length + (L.filter fun v => decide (m.neg v)).length := fun L => by { induction L with | nil => { simp } | cons a L ih => { simp only [List.filter_cons]; by_cases hp : m.pos a; { have hn : ¬ m.neg a := fun h => m.disjoint a ⟨hp, h⟩; simp only [hp, hn, or_false, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons, ih]; omega }; { by_cases hn : m.neg a; { simp only [hp, hn, false_or, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons, ih]; omega }; { simp only [hp, hn, or_self, decide_false, Bool.false_eq_true, ↓reduceIte, ih] } } } }; exact hdisj (List.finRange n) }
open Classical in
theorem filter_pos_neg_sum {n : Nat} (s : Sample n) (A : List (Fin n)) : (A.filter fun a => decide (s.pos a)).length + (A.filter fun a => decide (s.neg a)).length ≤ A.length := by { induction A with | nil => { simp } | cons a A ih => { simp only [List.filter_cons, List.length_cons]; by_cases hp : s.pos a; { have hn : ¬ s.neg a := fun h => s.disjoint a ⟨hp, h⟩; simp only [hp, hn, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega }; { by_cases hn : s.neg a; { simp only [hp, hn, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega }; { simp only [hp, hn, decide_false, Bool.false_eq_true, ↓reduceIte]; omega } } } }
open Classical in
theorem sample_from_sets {n : Nat} (s : Sample n) (U V : VertexSet n) (A : List (Fin n)) (hU : Subset U s.pos) (hV : Subset V s.neg) (_hA : ∀ a ∈ A, s.pos a ∨ s.neg a) : ∃ m : Sample n, Subsample s m ∧ (∀ x, m.pos x ↔ U x ∨ (x ∈ A ∧ s.pos x)) ∧ (∀ y, m.neg y ↔ V y ∨ (y ∈ A ∧ s.neg y)) ∧ (elems m.pos).length ≤ setCard U + (A.filter fun a => decide (s.pos a)).length ∧ (elems m.neg).length ≤ setCard V + (A.filter fun a => decide (s.neg a)).length ∧ (elems m.pos).length + (elems m.neg).length ≤ setCard U + setCard V + A.length := by { classical let m : Sample n := { pos := fun x => U x ∨ (x ∈ A ∧ s.pos x), neg := fun y => V y ∨ (y ∈ A ∧ s.neg y), disjoint := fun v ⟨hp, hn⟩ => s.disjoint v ⟨hp.elim (hU v) And.right, hn.elim (hV v) And.right⟩ }; have hsub : Subsample s m := ⟨fun x hx => hx.elim (hU x) And.right, fun y hy => hy.elim (hV y) And.right⟩; have hcard_or : ∀ (P : VertexSet n) (L : List (Fin n)), (elems (fun x => P x ∨ x ∈ L)).length ≤ setCard P + L.length := fun P L => by { have hcov : ∀ x, x ∈ elems (fun x => P x ∨ x ∈ L) → x ∈ elems P ++ L := fun x hx => by { rcases (mem_elems _ x).mp hx with hp | hl; { exact List.mem_append_left _ ((mem_elems _ x).mpr hp) }; { exact List.mem_append_right _ hl } }; have hle := nodup_sub_len (nodup_elems _) hcov; rw [List.length_append, ← setCard_eq] at hle; exact hle }; have hmp : (elems m.pos).length ≤ setCard U + (A.filter fun a => decide (s.pos a)).length := by { have heq : m.pos = fun x => U x ∨ x ∈ A.filter fun a => decide (s.pos a) := by { funext x; exact propext ⟨fun h => h.elim Or.inl (fun ⟨ha, hp⟩ => Or.inr (List.mem_filter.mpr ⟨ha, by simp [hp]⟩)), fun h => h.elim Or.inl (fun hm => Or.inr ⟨(List.mem_filter.mp hm).1, by simpa using (List.mem_filter.mp hm).2⟩)⟩ }; rw [heq]; exact hcard_or U _ }; have hmn : (elems m.neg).length ≤ setCard V + (A.filter fun a => decide (s.neg a)).length := by { have heq : m.neg = fun y => V y ∨ y ∈ A.filter fun a => decide (s.neg a) := by { funext y; exact propext ⟨fun h => h.elim Or.inl (fun ⟨ha, hn⟩ => Or.inr (List.mem_filter.mpr ⟨ha, by simp [hn]⟩)), fun h => h.elim Or.inl (fun hm => Or.inr ⟨(List.mem_filter.mp hm).1, by simpa using (List.mem_filter.mp hm).2⟩)⟩ }; rw [heq]; exact hcard_or V _ }; have hsplitA := filter_pos_neg_sum s A; exact ⟨m, hsub, fun _ => Iff.rfl, fun _ => Iff.rfl, hmp, hmn, by omega⟩ }
noncomputable def pickCell {n : Nat} (s : Sample n) (UV : VertexSet n) (C : Fin n → Prop) (h : ∃ y, (s.pos y ∨ s.neg y) ∧ C y) : List (Fin n) := by { classical exact if ∃ y, UV y ∧ C y then [] else [h.choose] }
theorem pickCell_len {n : Nat} (s : Sample n) (UV : VertexSet n) (C : Fin n → Prop) (h : ∃ y, (s.pos y ∨ s.neg y) ∧ C y) : (pickCell s UV C h).length ≤ 1 := by { classical unfold pickCell; split <;> simp }
theorem pickCell_mem {n : Nat} (s : Sample n) (UV : VertexSet n) (C : Fin n → Prop) (h : ∃ y, (s.pos y ∨ s.neg y) ∧ C y) {a : Fin n} (ha : a ∈ pickCell s UV C h) : (s.pos a ∨ s.neg a) ∧ C a ∧ (∀ y, UV y → ¬ C y) ∧ (∀ b ∈ pickCell s UV C h, b = a) := by { classical unfold pickCell at ha ⊢; split at ha; { simp at ha }; { rename_i hno; simp only [List.mem_singleton] at ha; subst ha; refine ⟨h.choose_spec.1, h.choose_spec.2, fun y hy hcy => hno ⟨y, hy, hcy⟩, fun b hb => ?_⟩; rw [if_neg hno] at hb; simpa using hb } }
theorem pickCell_cov {n : Nat} (s : Sample n) (UV : VertexSet n) (C : Fin n → Prop) (h : ∃ y, (s.pos y ∨ s.neg y) ∧ C y) : ∃ y, (UV y ∨ y ∈ pickCell s UV C h) ∧ C y := by { classical unfold pickCell; split; { rename_i hex; obtain ⟨y, hy, hcy⟩ := hex; exact ⟨y, Or.inl hy, hcy⟩ }; { exact ⟨h.choose, Or.inr List.mem_cons_self, h.choose_spec.2⟩ } }
theorem M_at_nodup {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (m : Sample n) (v : Fin a) : (M_at D m v).Nodup := nodup_filter _ (nodup_elems m.pos)
theorem M_br_nodup {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (m : Sample n) (v : Fin a) : (M_br D m v).Nodup := nodup_filter _ (nodup_elems m.pos)
theorem M_edge_nodup {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (m : Sample n) (pHi pLo : Fin a) : (M_edge D m pHi pLo).Nodup := nodup_filter _ (nodup_elems m.pos)
theorem sampleHomes_mono {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) {s m : Sample n} (hsub : Subsample s m) : Subset (sampleHomes D m) (sampleHomes D s) := fun _ ⟨z, hz, hzu⟩ => ⟨z, hz.elim (fun h => Or.inl (hsub.1 z h)) (fun h => Or.inr (hsub.2 z h)), hzu⟩
theorem vTree_mono {a : Nat} (F : ForestWitness a a) {S1 S2 : VertexSet a} (hsub : Subset S2 S1) : Subset (VTree F S2) (VTree F S1) := fun v hv => hv.elim (fun h => Or.inl (hsub v h)) fun ⟨q1, q2, hp1, hp2, hne, ⟨u1, hu1, hq1⟩, ⟨u2, hu2, hq2⟩⟩ => Or.inr ⟨q1, q2, hp1, hp2, hne, ⟨u1, hsub u1 hu1, hq1⟩, ⟨u2, hsub u2 hu2, hq2⟩⟩
theorem vRoot_unique {a : Nat} (F : ForestWitness a a) {S : VertexSet a} {r r' : Fin a} (hr : VTree F S r) (hr_all : ∀ u, S u → InSub F r u) (hr' : VTree F S r') (hr'_par : vPar F S r' = none) : r' = r := by { have hact : ∃ u, S u ∧ InSub F r' u := by { rcases hr' with hSr' | ⟨q1, _, hp1, _, _, ⟨u, hu, hqu⟩, _⟩; { exact ⟨r', hSr', Or.inl rfl⟩ }; { exact ⟨u, hu, insub_trans (Or.inr (StrictAncestor.parent hp1)) hqu⟩ } }; obtain ⟨u, hu, hr'u⟩ := hact; rcases anc_total hr'u (hr_all u hu) with h1 | h2; { rcases h1 with rfl | hst; { rfl }; { rcases hr' with hSr' | ⟨q1, q2, hp1, hp2, hne, ⟨u1, hu1, hq1u⟩, ⟨u2, hu2, hq2u⟩⟩; { have := strict_depth hst; have := insub_depth (hr_all r' hSr'); omega }; { have hq := stepToward_spec hst; have hst1 : StrictAncestor F r' u1 := match insub_trans (Or.inr (StrictAncestor.parent hp1)) hq1u with | Or.inl e => (by have := F.parent_depth _ _ hp1; have := insub_depth hq1u; subst e; omega) | Or.inr s => (s); have hst2 : StrictAncestor F r' u2 := match insub_trans (Or.inr (StrictAncestor.parent hp2)) hq2u with | Or.inl e => (by have := F.parent_depth _ _ hp2; have := insub_depth hq2u; subst e; omega) | Or.inr s => (s); have h1' : q1 = stepToward F r' r := (stepToward_uniq hst1 hp1 hq1u).trans (stepToward_uniq hst1 hq.1 (insub_trans hq.2 (hr_all u1 hu1))).symm; have h2' : q2 = stepToward F r' r := (stepToward_uniq hst2 hp2 hq2u).trans (stepToward_uniq hst2 hq.1 (insub_trans hq.2 (hr_all u2 hu2))).symm; exact False.elim (hne (h1'.trans h2'.symm)) } } }; { rcases h2 with rfl | hst; { rfl }; { exact False.elim (vPar_eq_none_iff.mp hr'_par r hr hst) } } }
theorem mem_vEdges_of_sub {a : Nat} (F : ForestWitness a a) {S1 S2 : VertexSet a} {pHi pLo : Fin a} (hsub : Subset S2 S1) (hst : StrictAncestor F pHi pLo) (hno : ∀ u, S1 u → ¬ (InSub F (stepToward F pHi pLo) u ∧ ¬ InSub F pLo u)) (hhi : VTree F S2 pHi) (hlo : VTree F S2 pLo) : (pHi, pLo) ∈ vEdges F S2 := by { refine mem_vEdges.mpr ⟨hlo, vPar_eq_some_iff.mpr ⟨hhi, hst, fun w hw hhiw hwlo => ?_⟩⟩; have hqw : InSub F (stepToward F pHi pLo) w := by { have hq := stepToward_spec hhiw; rw [← stepToward_uniq hst hq.1 (insub_trans hq.2 (Or.inr hwlo))]; exact hq.2 }; have hnotlo : ¬ InSub F pLo w := fun hle => by { have := strict_depth hwlo; have := insub_depth hle; omega }; rcases hw with hSw | ⟨q1, q2, hp1, hp2, hne, ⟨u1, hu1, hq1u⟩, ⟨u2, hu2, hq2u⟩⟩; { exact hno w (hsub w hSw) ⟨hqw, hnotlo⟩ }; { have hst' := stepToward_spec hwlo; have h1 : q1 = stepToward F w pLo := Classical.byContradiction fun hne1 => hno u1 (hsub u1 hu1) ⟨insub_trans hqw (insub_trans (Or.inr (StrictAncestor.parent hp1)) hq1u), fun hlo1 => children_disj hp1 hst'.1 hne1 hq1u (insub_trans hst'.2 hlo1)⟩; have h2 : q2 = stepToward F w pLo := Classical.byContradiction fun hne2 => hno u2 (hsub u2 hu2) ⟨insub_trans hqw (insub_trans (Or.inr (StrictAncestor.parent hp2)) hq2u), fun hlo2 => children_disj hp2 hst'.1 hne2 hq2u (insub_trans hst'.2 hlo2)⟩; exact hne (h1.trans h2.symm) } }
private theorem pickAt_ext {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G)
    (s : Sample n) (U V : VertexSet n) (v : Fin a) (hv : sampleHomes D s v) :
    ∃ A : List (Fin n), A.length ≤ 1 ∧ (∀ a ∈ A, (s.pos a ∨ s.neg a) ∧ home D a = v) ∧
      ∀ (AHi : List (Fin n)) (m : Sample n), (∀ a ∈ AHi, home D a ≠ v) →
        (∀ x, m.pos x ↔ U x ∨ (x ∈ A ++ AHi ∧ s.pos x)) →
        (∀ y, m.neg y ↔ V y ∨ (y ∈ A ++ AHi ∧ s.neg y)) →
        sampleHomes D m v ∧ (∀ x, m.pos x → ¬ U x → x ∈ A → x ∈ M_at D m v) := by
  classical
  obtain ⟨a0, ha0, ha0v⟩ := hv
  let UV : VertexSet n := fun z => U z ∨ V z
  let A := pickCell s UV (fun z => home D z = v) ⟨a0, ha0, ha0v⟩
  refine ⟨A, pickCell_len s UV _ _, fun a ha => ⟨(pickCell_mem s UV _ _ ha).1, (pickCell_mem s UV _ _ ha).2.1⟩,
    fun AHi m hAHi hmpos hmneg => ?_⟩
  have hFmv : sampleHomes D m v := by
    obtain ⟨y, hy, hyv⟩ := pickCell_cov s UV (fun z => home D z = v) ⟨a0, ha0, ha0v⟩
    rcases hy with (hu | hv') | ha
    · exact ⟨y, Or.inl ((hmpos y).mpr (Or.inl hu)), hyv⟩
    · exact ⟨y, Or.inr ((hmneg y).mpr (Or.inl hv')), hyv⟩
    · exact ⟨y, (pickCell_mem s UV _ _ ha).1.elim
        (fun hp => Or.inl ((hmpos y).mpr (Or.inr ⟨List.mem_append_left _ ha, hp⟩)))
        (fun hn' => Or.inr ((hmneg y).mpr (Or.inr ⟨List.mem_append_left _ ha, hn'⟩))), hyv⟩
  refine ⟨hFmv, fun x hmx hnu hxa => ?_⟩
  have ⟨_, hxv, hnoUV, huniqA⟩ := pickCell_mem s UV _ _ hxa
  refine List.mem_filter.mpr ⟨(mem_elems _ _).mpr hmx, decide_eq_true ⟨hxv, fun y hym hyv => ?_⟩⟩
  have hyA : y ∈ A ++ AHi := by
    rcases hym with hyp | hyn
    · exact ((hmpos y).mp hyp).elim (fun hu => False.elim (hnoUV y (Or.inl hu) hyv)) And.left
    · exact ((hmneg y).mp hyn).elim (fun hv' => False.elim (hnoUV y (Or.inr hv') hyv)) And.left
  exact (List.mem_append.mp hyA).elim (huniqA y) (fun h2 => False.elim (hAHi y h2 hyv))

theorem pickAt_anchor {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G)
    (s : Sample n) (U V : VertexSet n) (v : Fin a) (hv : sampleHomes D s v) :
    ∃ A : List (Fin n), A.length ≤ 1 ∧ (∀ a ∈ A, s.pos a ∨ s.neg a) ∧
      ∀ m : Sample n, (∀ x, m.pos x ↔ U x ∨ (x ∈ A ∧ s.pos x)) →
        (∀ y, m.neg y ↔ V y ∨ (y ∈ A ∧ s.neg y)) →
        sampleHomes D m v ∧ (∀ x, m.pos x → ¬ U x → x ∈ M_at D m v) := by
  obtain ⟨A, hlen, hAs, hAm⟩ := pickAt_ext D s U V v hv
  refine ⟨A, hlen, fun a ha => (hAs a ha).1, fun m hmp hmn => ?_⟩
  have hmp' : ∀ x, m.pos x ↔ U x ∨ (x ∈ A ++ [] ∧ s.pos x) := by simpa using hmp
  have hmn' : ∀ y, m.neg y ↔ V y ∨ (y ∈ A ++ [] ∧ s.neg y) := by simpa using hmn
  obtain ⟨h1, h2⟩ := hAm [] m (fun _ h => False.elim (List.not_mem_nil h)) hmp' hmn'
  exact ⟨h1, fun x hx hnu => h2 x hx hnu (((hmp x).mp hx).resolve_left hnu).1⟩

private theorem pickBr_ext {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G)
    (s : Sample n) (U V : VertexSet n) (hUs : Subset U s.pos) (hVs : Subset V s.neg)
    (v : Fin a) (hbr : VBrOnly D.forest (sampleHomes D s) v) :
    ∃ A : List (Fin n), A.length ≤ 2 ∧ (∀ a ∈ A, (s.pos a ∨ s.neg a) ∧ InSub D.forest v (home D a)) ∧
      ((∃ z, (U z ∨ V z) ∧ InSub D.forest v (home D z)) → A.length ≤ 1) ∧
      ∀ (AHi : List (Fin n)) (m : Sample n), Subsample s m → (∀ a ∈ AHi, ¬ InSub D.forest v (home D a)) →
        (∀ x, m.pos x ↔ U x ∨ (x ∈ A ++ AHi ∧ s.pos x)) →
        (∀ y, m.neg y ↔ V y ∨ (y ∈ A ++ AHi ∧ s.neg y)) →
        VBrOnly D.forest (sampleHomes D m) v ∧ (∀ x, m.pos x → ¬ U x → x ∈ A → x ∈ M_br D m v) := by
  classical
  obtain ⟨⟨q1, q2, hp1, hp2, hne12, ⟨u1, ⟨a1, ha1, ha1u⟩, hq1⟩, ⟨u2, ⟨a2, ha2, ha2u⟩, hq2⟩⟩, hnotv⟩ := hbr
  let UV : VertexSet n := fun z => U z ∨ V z
  have hpair : ∃ p1 p2 : Fin a, ParentStep D.forest v p1 ∧ ParentStep D.forest v p2 ∧ p1 ≠ p2 ∧
      (∃ y, (s.pos y ∨ s.neg y) ∧ InSub D.forest p1 (home D y)) ∧
      (∃ y, (s.pos y ∨ s.neg y) ∧ InSub D.forest p2 (home D y)) ∧
      ((∃ z, UV z ∧ InSub D.forest v (home D z)) → ∃ z, UV z ∧ InSub D.forest p1 (home D z)) := by
    by_cases hex : ∃ z, UV z ∧ InSub D.forest v (home D z)
    · obtain ⟨z, hzUV, hvz⟩ := hex
      have hzs : s.pos z ∨ s.neg z := hzUV.elim (fun h => Or.inl (hUs z h)) (fun h => Or.inr (hVs z h))
      have hst : StrictAncestor D.forest v (home D z) := hvz.resolve_left (fun heq => hnotv ⟨z, hzs, heq.symm⟩)
      have hqz := stepToward_spec hst
      by_cases hqz1 : stepToward D.forest v (home D z) = q1
      · exact ⟨q1, q2, hp1, hp2, hne12, ⟨a1, ha1, ha1u ▸ hq1⟩, ⟨a2, ha2, ha2u ▸ hq2⟩, fun _ => ⟨z, hzUV, hqz1 ▸ hqz.2⟩⟩
      · exact ⟨_, q1, hqz.1, hp1, hqz1, ⟨z, hzs, hqz.2⟩, ⟨a1, ha1, ha1u ▸ hq1⟩, fun _ => ⟨z, hzUV, hqz.2⟩⟩
    · exact ⟨q1, q2, hp1, hp2, hne12, ⟨a1, ha1, ha1u ▸ hq1⟩, ⟨a2, ha2, ha2u ▸ hq2⟩, fun h => False.elim (hex h)⟩
  obtain ⟨p1, p2, hpp1, hpp2, hne12', hex1, hex2, hhit1⟩ := hpair
  let C1 : Fin n → Prop := fun z => InSub D.forest p1 (home D z)
  let C2 : Fin n → Prop := fun z => InSub D.forest p2 (home D z)
  let A1 := pickCell s UV C1 hex1; let A2 := pickCell s UV C2 hex2; let A := A1 ++ A2
  refine ⟨A, by dsimp only [A, A1, A2]; rw [List.length_append]; have := pickCell_len s UV C1 hex1; have := pickCell_len s UV C2 hex2; omega,
    fun a ha => (List.mem_append.mp ha).elim
      (fun h => ⟨(pickCell_mem s UV C1 hex1 h).1, insub_trans (Or.inr (StrictAncestor.parent hpp1)) (pickCell_mem s UV C1 hex1 h).2.1⟩)
      (fun h => ⟨(pickCell_mem s UV C2 hex2 h).1, insub_trans (Or.inr (StrictAncestor.parent hpp2)) (pickCell_mem s UV C2 hex2 h).2.1⟩),
    fun hex => by
      have hA1 : A1 = [] := by unfold A1 pickCell; rw [if_pos (hhit1 hex)]
      rw [show A = A1 ++ A2 from rfl, hA1, List.nil_append]; exact pickCell_len s UV C2 hex2,
    fun AHi m hsub hAHi hmpos hmneg => ?_⟩
  have hact : ∀ (q : Fin a) (hexq : ∃ y, (s.pos y ∨ s.neg y) ∧ InSub D.forest q (home D y)),
      (∀ a ∈ pickCell s UV (fun z => InSub D.forest q (home D z)) hexq, a ∈ A) → ActiveSub D.forest (sampleHomes D m) q :=
    fun q hexq hsubq => by
      obtain ⟨y, hy, hqy⟩ := pickCell_cov s UV (fun z => InSub D.forest q (home D z)) hexq
      have hym : m.pos y ∨ m.neg y := by
        rcases hy with (hu | hv') | ha
        · exact Or.inl ((hmpos y).mpr (Or.inl hu))
        · exact Or.inr ((hmneg y).mpr (Or.inl hv'))
        · exact (pickCell_mem s UV _ hexq ha).1.elim
            (fun hp => Or.inl ((hmpos y).mpr (Or.inr ⟨List.mem_append_left _ (hsubq y ha), hp⟩)))
            (fun hn' => Or.inr ((hmneg y).mpr (Or.inr ⟨List.mem_append_left _ (hsubq y ha), hn'⟩)))
      exact ⟨home D y, ⟨y, hym, rfl⟩, hqy⟩
  refine ⟨⟨⟨p1, p2, hpp1, hpp2, hne12', hact p1 hex1 (fun _ => List.mem_append_left _),
    hact p2 hex2 (fun _ => List.mem_append_right _)⟩, fun h => hnotv (sampleHomes_mono D hsub v h)⟩,
    fun x hmx hnu hxa => ?_⟩
  refine List.mem_filter.mpr ⟨(mem_elems _ _).mpr hmx, decide_eq_true ?_⟩
  rcases List.mem_append.mp hxa with ha1 | ha2
  · have ⟨_, hxc1, hnoUV, huniq1⟩ := pickCell_mem s UV C1 hex1 ha1
    refine ⟨p1, hpp1, hxc1, fun y hym hyc1 => ?_⟩
    have hyA : y ∈ A ++ AHi := by
      rcases hym with hyp | hyn
      · exact ((hmpos y).mp hyp).elim (fun hu => False.elim (hnoUV y (Or.inl hu) hyc1)) And.left
      · exact ((hmneg y).mp hyn).elim (fun hv' => False.elim (hnoUV y (Or.inr hv') hyc1)) And.left
    rcases List.mem_append.mp hyA with hay | hayhi
    · exact (List.mem_append.mp hay).elim (huniq1 y)
        (fun hay2 => False.elim (children_disj hpp1 hpp2 hne12' hyc1 (pickCell_mem s UV C2 hex2 hay2).2.1))
    · exact False.elim (hAHi y hayhi (insub_trans (Or.inr (StrictAncestor.parent hpp1)) hyc1))
  · have ⟨_, hxc2, hnoUV, huniq2⟩ := pickCell_mem s UV C2 hex2 ha2
    refine ⟨p2, hpp2, hxc2, fun y hym hyc2 => ?_⟩
    have hyA : y ∈ A ++ AHi := by
      rcases hym with hyp | hyn
      · exact ((hmpos y).mp hyp).elim (fun hu => False.elim (hnoUV y (Or.inl hu) hyc2)) And.left
      · exact ((hmneg y).mp hyn).elim (fun hv' => False.elim (hnoUV y (Or.inr hv') hyc2)) And.left
    rcases List.mem_append.mp hyA with hay | hayhi
    · exact (List.mem_append.mp hay).elim
        (fun hay1 => False.elim (children_disj hpp1 hpp2 hne12' (pickCell_mem s UV C1 hex1 hay1).2.1 hyc2))
        (huniq2 y)
    · exact False.elim (hAHi y hayhi (insub_trans (Or.inr (StrictAncestor.parent hpp2)) hyc2))

theorem pickBr_anchor {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G)
    (s : Sample n) (U V : VertexSet n) (hUs : Subset U s.pos) (hVs : Subset V s.neg)
    (v : Fin a) (hbr : VBrOnly D.forest (sampleHomes D s) v) :
    ∃ A : List (Fin n), A.length ≤ 2 ∧ (∀ a ∈ A, s.pos a ∨ s.neg a) ∧
      ((∃ z, (U z ∨ V z) ∧ InSub D.forest v (home D z)) → A.length ≤ 1) ∧
      ∀ m : Sample n, Subsample s m → (∀ x, m.pos x ↔ U x ∨ (x ∈ A ∧ s.pos x)) →
        (∀ y, m.neg y ↔ V y ∨ (y ∈ A ∧ s.neg y)) →
        VBrOnly D.forest (sampleHomes D m) v ∧ (∀ x, m.pos x → ¬ U x → x ∈ M_br D m v) := by
  obtain ⟨A, hlen, hAs, hle1, hAm⟩ := pickBr_ext D s U V hUs hVs v hbr
  refine ⟨A, hlen, fun a ha => (hAs a ha).1, hle1, fun m hsub hmp hmn => ?_⟩
  have hmp' : ∀ x, m.pos x ↔ U x ∨ (x ∈ A ++ [] ∧ s.pos x) := by simpa using hmp
  have hmn' : ∀ y, m.neg y ↔ V y ∨ (y ∈ A ++ [] ∧ s.neg y) := by simpa using hmn
  obtain ⟨h1, h2⟩ := hAm [] m hsub (fun _ h => False.elim (List.not_mem_nil h)) hmp' hmn'
  exact ⟨h1, fun x hx hnu => h2 x hx hnu (((hmp x).mp hx).resolve_left hnu).1⟩

theorem pickEdge_anchor {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G)
    (s : Sample n) (U V : VertexSet n) (hUs : Subset U s.pos) (hVs : Subset V s.neg)
    {pHi pLo : Fin a} (hedge : (pHi, pLo) ∈ vEdges D.forest (sampleHomes D s))
    (hst : StrictAncestor D.forest pHi pLo) :
    ∃ A : List (Fin n), A.length ≤ 3 ∧ (∀ a ∈ A, s.pos a ∨ s.neg a) ∧
      ((sampleHomes D s pLo ∨ ∃ z, (U z ∨ V z) ∧ InSub D.forest pLo (home D z)) → A.length ≤ 2) ∧
      ∀ m : Sample n, Subsample s m → (∀ x, m.pos x ↔ U x ∨ (x ∈ A ∧ s.pos x)) →
        (∀ y, m.neg y ↔ V y ∨ (y ∈ A ∧ s.neg y)) →
        VTree D.forest (sampleHomes D m) pHi ∧ VTree D.forest (sampleHomes D m) pLo ∧
          (∀ x, m.pos x → ¬ U x → x ∈ M_edge D m pHi pLo) := by
  classical
  let Fs := sampleHomes D s; let UV : VertexSet n := fun z => U z ∨ V z
  obtain ⟨hlo_vt, hpar_lo⟩ := mem_vEdges.mp hedge
  have hhi_vt : VTree D.forest Fs pHi := (vPar_eq_some_iff.mp hpar_lo).1
  let qHi := stepToward D.forest pHi pLo; have hqHi := stepToward_spec hst
  have hLo : ∃ ALo : List (Fin n), ALo.length ≤ 2 ∧ (∀ a ∈ ALo, (s.pos a ∨ s.neg a) ∧ InSub D.forest pLo (home D a)) ∧
      ((Fs pLo ∨ ∃ z, UV z ∧ InSub D.forest pLo (home D z)) → ALo.length ≤ 1) ∧
      ∀ (AHi : List (Fin n)) (m : Sample n), Subsample s m → (∀ a ∈ AHi, ¬ InSub D.forest pLo (home D a)) →
        (∀ x, m.pos x ↔ U x ∨ (x ∈ ALo ++ AHi ∧ s.pos x)) →
        (∀ y, m.neg y ↔ V y ∨ (y ∈ ALo ++ AHi ∧ s.neg y)) →
        VTree D.forest (sampleHomes D m) pLo ∧
          (∀ x, m.pos x → ¬ U x → x ∈ ALo → x ∈ if sampleHomes D m pLo then M_at D m pLo else M_br D m pLo) := by
    by_cases hFslo : Fs pLo
    · obtain ⟨ALo, hlen, hAs, hAm⟩ := pickAt_ext D s U V pLo hFslo
      refine ⟨ALo, Nat.le_trans hlen (by decide), fun a ha => ⟨(hAs a ha).1, Or.inl (hAs a ha).2.symm⟩,
        fun _ => hlen, fun AHi m _ hAHi hmp hmn => ?_⟩
      obtain ⟨h1, h2⟩ := hAm AHi m (fun a ha heq => hAHi a ha (Or.inl heq.symm)) hmp hmn
      exact ⟨Or.inl h1, fun x hx hnu hxa => by rw [if_pos h1]; exact h2 x hx hnu hxa⟩
    · obtain ⟨ALo, hlen, hAs, hle1, hAm⟩ := pickBr_ext D s U V hUs hVs pLo ⟨hlo_vt.resolve_left hFslo, hFslo⟩
      refine ⟨ALo, hlen, hAs, fun h => hle1 (h.resolve_left hFslo), fun AHi m hsub hAHi hmp hmn => ?_⟩
      obtain ⟨⟨h1, hnot⟩, h2⟩ := hAm AHi m hsub hAHi hmp hmn
      exact ⟨Or.inr h1, fun x hx hnu hxa => by rw [if_neg hnot]; exact h2 x hx hnu hxa⟩
  have hHi : ∃ AHi : List (Fin n), AHi.length ≤ 1 ∧ (∀ a ∈ AHi, (s.pos a ∨ s.neg a) ∧ ¬ InSub D.forest pLo (home D a)) ∧
      ∀ (ALo : List (Fin n)) (m : Sample n), Subsample s m → (∀ a ∈ ALo, InSub D.forest pLo (home D a)) →
        VTree D.forest (sampleHomes D m) pLo →
        (∀ x, m.pos x ↔ U x ∨ (x ∈ ALo ++ AHi ∧ s.pos x)) →
        (∀ y, m.neg y ↔ V y ∨ (y ∈ ALo ++ AHi ∧ s.neg y)) →
        VTree D.forest (sampleHomes D m) pHi ∧
          (∀ x, m.pos x → ¬ U x → x ∈ AHi → x ∈ if sampleHomes D m pHi then M_at D m pHi else M_other D m pHi qHi) := by
    by_cases hFshi : Fs pHi
    · obtain ⟨AHi, hlen, hAs, hAm⟩ := pickAt_ext D s U V pHi hFshi
      refine ⟨AHi, hlen, fun a ha => ⟨(hAs a ha).1, fun hlo => by
        rw [(hAs a ha).2] at hlo; have := strict_depth hst; have := insub_depth hlo; omega⟩,
        fun ALo m _ hALo _ hmp hmn => ?_⟩
      have hmp' : ∀ x, m.pos x ↔ U x ∨ (x ∈ AHi ++ ALo ∧ s.pos x) := fun x =>
        (hmp x).trans (by simp [Or.comm, List.mem_append])
      have hmn' : ∀ y, m.neg y ↔ V y ∨ (y ∈ AHi ++ ALo ∧ s.neg y) := fun y =>
        (hmn y).trans (by simp [Or.comm, List.mem_append])
      obtain ⟨h1, h2⟩ := hAm ALo m (fun a ha heq => by
        have hlo := hALo a ha; rw [heq] at hlo; have := strict_depth hst; have := insub_depth hlo; omega) hmp' hmn'
      exact ⟨Or.inl h1, fun x hx hnu hxa => by rw [if_pos h1]; exact h2 x hx hnu hxa⟩
    · obtain ⟨q1, q2, hp1, hp2, hne12, ⟨u1, ⟨a1, ha1, ha1u⟩, hq1⟩, ⟨u2, ⟨a2, ha2, ha2u⟩, hq2⟩⟩ := hhi_vt.resolve_left hFshi
      have ⟨qO, hpO, hneO, hexO⟩ : ∃ qO, ParentStep D.forest pHi qO ∧ qO ≠ qHi ∧ ∃ y, (s.pos y ∨ s.neg y) ∧ InSub D.forest qO (home D y) := by
        by_cases h1 : q1 = qHi
        · exact ⟨q2, hp2, fun h2 => hne12 (h1.trans h2.symm), ⟨a2, ha2, ha2u ▸ hq2⟩⟩
        · exact ⟨q1, hp1, h1, ⟨a1, ha1, ha1u ▸ hq1⟩⟩
      let CO : Fin n → Prop := fun z => InSub D.forest qO (home D z)
      let AHi := pickCell s UV CO hexO
      refine ⟨AHi, pickCell_len s UV CO hexO, fun a ha => ⟨(pickCell_mem s UV CO hexO ha).1,
        fun hlo => children_disj hpO hqHi.1 hneO (pickCell_mem s UV CO hexO ha).2.1 (insub_trans hqHi.2 hlo)⟩,
        fun ALo m hsub hALo_in hlo_vt_m hmpos hmneg => ?_⟩
      have hactO : ActiveSub D.forest (sampleHomes D m) qO := by
        obtain ⟨y, hy, hqy⟩ := pickCell_cov s UV CO hexO
        have hym : m.pos y ∨ m.neg y := by
          rcases hy with (hu | hv') | ha
          · exact Or.inl ((hmpos y).mpr (Or.inl hu))
          · exact Or.inr ((hmneg y).mpr (Or.inl hv'))
          · exact (pickCell_mem s UV CO hexO ha).1.elim
              (fun hp => Or.inl ((hmpos y).mpr (Or.inr ⟨List.mem_append_right _ ha, hp⟩)))
              (fun hn' => Or.inr ((hmneg y).mpr (Or.inr ⟨List.mem_append_right _ ha, hn'⟩)))
        exact ⟨home D y, ⟨y, hym, rfl⟩, hqy⟩
      have hactQ : ActiveSub D.forest (sampleHomes D m) qHi := by
        rcases hlo_vt_m with hmlo | ⟨c1, _, hpc1, _, _, ⟨u, hu, hcu⟩, _⟩
        · exact ⟨pLo, hmlo, hqHi.2⟩
        · exact ⟨u, hu, insub_trans hqHi.2 (insub_trans (Or.inr (StrictAncestor.parent hpc1)) hcu)⟩
      have hnotFmhi : ¬ sampleHomes D m pHi := fun h => hFshi (sampleHomes_mono D hsub pHi h)
      refine ⟨Or.inr ⟨qO, qHi, hpO, hqHi.1, hneO, hactO, hactQ⟩, fun x hmx hnu hxhi => ?_⟩
      rw [if_neg hnotFmhi]; unfold M_other
      have ⟨_, hxcO, hnoUV, huniqO⟩ := pickCell_mem s UV CO hexO hxhi
      refine List.mem_filter.mpr ⟨(mem_elems _ _).mpr hmx, decide_eq_true ⟨qO, hneO, hpO, hxcO, fun y hym hycO => ?_⟩⟩
      have hyA : y ∈ ALo ++ AHi := by
        rcases hym with hyp | hyn
        · exact ((hmpos y).mp hyp).elim (fun hu => False.elim (hnoUV y (Or.inl hu) hycO)) And.left
        · exact ((hmneg y).mp hyn).elim (fun hv => False.elim (hnoUV y (Or.inr hv) hycO)) And.left
      exact (List.mem_append.mp hyA).elim
        (fun haylo => False.elim (children_disj hpO hqHi.1 hneO hycO (insub_trans hqHi.2 (hALo_in y haylo))))
        (huniqO y)
  obtain ⟨ALo, hLo_len, hLo_s, hLo_le1, hLo_m⟩ := hLo
  obtain ⟨AHi, hHi_len, hHi_s, hHi_m⟩ := hHi
  refine ⟨ALo ++ AHi, by rw [List.length_append]; omega,
    fun a ha => (List.mem_append.mp ha).elim (fun h => (hLo_s a h).1) (fun h => (hHi_s a h).1),
    fun h => by rw [List.length_append]; have := hLo_le1 h; omega, fun m hsub hmpos hmneg => ?_⟩
  obtain ⟨hlo_m, hlo_M⟩ := hLo_m AHi m hsub (fun a ha => (hHi_s a ha).2) hmpos hmneg
  obtain ⟨hhi_m, hhi_M⟩ := hHi_m ALo m hsub (fun a ha => (hLo_s a ha).2) hlo_m hmpos hmneg
  refine ⟨hhi_m, hlo_m, fun x hmx hnu => ?_⟩
  rcases (hmpos x).mp hmx with hu | ⟨ha, _⟩
  · exact False.elim (hnu hu)
  · refine List.mem_filter.mpr ⟨(mem_elems _ _).mpr hmx, decide_eq_true ?_⟩
    rcases List.mem_append.mp ha with hlo | hhi
    · have h1 := hlo_M x hmx hnu hlo; by_cases hm : sampleHomes D m pLo <;> simp only [hm, ↓reduceIte] at h1 ⊢ <;> exact Or.inl h1
    · have h2 := hhi_M x hmx hnu hhi; by_cases hm : sampleHomes D m pHi <;> simp only [hm, ↓reduceIte] at h2 ⊢ <;> exact Or.inr h2
open Classical in
private noncomputable def mkOutSub {n : Nat} (U : VertexSet n) (P M : List (Fin n)) : List (Fin n) :=
  M.filter fun x => decide (x ∈ P ∧ ¬ U x)

open Classical in
private theorem outSub_bounds {n : Nat} {s m : Sample n} {U : VertexSet n} {A M : List (Fin n)} {W : Nat}
    (hM_nd : M.Nodup) (hU_ne : ∃ u, U u) (hU_le : setCard U ≤ W)
    (hmpos : ∀ x, m.pos x ↔ U x ∨ (x ∈ A ∧ s.pos x))
    (hM_ok : ∀ x, m.pos x → ¬ U x → x ∈ M) :
    let P := elems m.pos
    let outSub := mkOutSub U P M
    let uList := P.filter fun x => decide (x ∉ outSub)
    1 ≤ P.length ∧ (∀ x, x ∈ uList ↔ U x) ∧
      outSub.length ≤ (A.filter fun a => decide (s.pos a)).length ∧
      outSub.length ≤ P.length - 1 ∧ P.length - outSub.length ≤ W := by
  let P := elems m.pos
  let outSub := mkOutSub U P M
  let uList := P.filter fun x => decide (x ∉ outSub)
  obtain ⟨u, hu⟩ := hU_ne
  have hu_mem : u ∈ P := (mem_elems _ _).mpr ((hmpos u).mpr (Or.inl hu))
  have hge1 : 1 ≤ P.length := by cases hL : P with | nil => rw [hL] at hu_mem; simp at hu_mem | cons _ _ => simp
  have hu_iff : ∀ x, x ∈ uList ↔ U x := fun x => by
    simp only [uList, outSub, mkOutSub, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨hxP, hno⟩ => Classical.byContradiction fun hnu =>
        hno ⟨hM_ok x ((mem_elems m.pos x).mp hxP) hnu, hxP, hnu⟩,
      fun hux => ⟨(mem_elems m.pos x).mpr ((hmpos x).mpr (Or.inl hux)), fun ⟨_, _, hnu⟩ => hnu hux⟩⟩
  have hle1 : outSub.length ≤ (A.filter fun a => decide (s.pos a)).length :=
    nodup_sub_len (by unfold outSub mkOutSub; exact nodup_filter _ hM_nd) fun x hx => by
      dsimp only [outSub, mkOutSub] at hx; have ⟨hxp, hnu⟩ : x ∈ P ∧ ¬ U x := of_decide_eq_true (List.mem_filter.mp hx).2
      exact ((hmpos x).mp ((mem_elems m.pos x).mp hxp)).elim (fun h => False.elim (hnu h))
        fun ⟨ha, hsp⟩ => List.mem_filter.mpr ⟨ha, decide_eq_true hsp⟩
  have hlt : ∀ L : List (Fin n), u ∈ L → (L.filter fun z => decide (z ≠ u)).length < L.length := fun L => by
    induction L with
    | nil => intro h; simp at h
    | cons a L ih =>
      intro h; rw [List.filter_cons, List.length_cons]
      by_cases ha : a = u
      · subst ha; rw [decide_eq_false (fun h => h rfl)]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hfl : ∀ M : List (Fin n), (M.filter fun z => decide (z ≠ a)).length ≤ M.length := fun M => by
          induction M with | nil => simp | cons _ M i => rw [List.filter_cons]; split <;> simp only [List.length_cons] <;> omega
        have := hfl L; omega
      · rw [decide_eq_true ha]; simp only [↓reduceIte, List.length_cons]
        have := ih ((List.mem_cons.mp h).resolve_left (fun he => ha he.symm)); omega
  have hle2 : outSub.length ≤ P.length - 1 := by
    have hsubP : ∀ x, x ∈ outSub → x ∈ P.filter fun z => decide (z ≠ u) := fun x hx => by
      dsimp only [outSub, mkOutSub] at hx; have ⟨hxp, hnu⟩ : x ∈ P ∧ ¬ U x := of_decide_eq_true (List.mem_filter.mp hx).2
      exact List.mem_filter.mpr ⟨hxp, decide_eq_true (fun heq => hnu (heq ▸ hu))⟩
    exact Nat.le_sub_one_of_lt (Nat.lt_of_le_of_lt (nodup_sub_len (by unfold outSub mkOutSub; exact nodup_filter _ hM_nd) hsubP) (hlt P hu_mem))
  have hsub_le : P.length - outSub.length ≤ W := by
    have hle_u : uList.length ≤ W :=
      Nat.le_trans (nodup_sub_len (nodup_filter _ (nodup_elems m.pos))
        fun x hx => (mem_elems U x).mpr ((hu_iff x).mp hx)) (by rw [← setCard_eq]; exact hU_le)
    have hP_le := nodup_sub_len (nodup_elems m.pos) (ys := uList ++ outSub) fun x hx =>
      if h : x ∈ outSub then List.mem_append_right _ h
      else List.mem_append_left _ (List.mem_filter.mpr ⟨hx, decide_eq_true h⟩)
    rw [List.length_append] at hP_le; dsimp only [P] at *; omega
  exact ⟨hge1, hu_iff, hle1, hle2, hsub_le⟩

private theorem bag_cand {n t a : Nat} {G : Graph n} (hn : 1 ≤ n) (ht : 1 ≤ t)
    (D : TreeDecomposition n t a G) (s : Sample n) (hne : ∃ x, s.pos x)
    {c : Fin n} {r : Int} (hreal_ball : Realizes (Ball G c r) s)
    (v : Fin a) (hv_vt : VTree D.forest (sampleHomes D s) v) (hc_bag : D.bags v c) :
    ∃ m : Sample n, Subsample s m ∧ sampleSize m ≤ 4 * t + 2 ∧ 1 ≤ (elems m.pos).length ∧
      ∃ cd ∈ buildCands D m, Realizes (evalCand hn m cd) s := by
  classical
  obtain ⟨r0, hr0_all, hr0_min⟩ := nat_least (⟨r.toNat, fun x hx => (hreal_ball.1 x hx).2⟩ : ∃ k, ∀ x, s.pos x → Within G k c x)
  have ⟨x0, hx0_pos, hx0_min⟩ : ∃ x0, s.pos x0 ∧ ∀ k : Nat, Within G k c x0 → r0 ≤ k := by
    cases r0 with
    | zero => obtain ⟨x0, hx0⟩ := hne; exact ⟨x0, hx0, fun _ _ => Nat.zero_le _⟩
    | succ k' =>
      have hnot : ¬ ∀ x, s.pos x → Within G k' c x := fun h => by have := hr0_min k' h; omega
      have ⟨x0, hx0, hnk⟩ : ∃ x0, s.pos x0 ∧ ¬ Within G k' c x0 :=
        Classical.byContradiction fun h => hnot fun x hx => Classical.byContradiction fun hnw => h ⟨x, hx, hnw⟩
      exact ⟨x0, hx0, fun k hk => Classical.byContradiction fun hlt => hnk (within_mono hk (by omega))⟩
  let U0 : VertexSet n := fun x => x = x0; let V0 : VertexSet n := fun _ => False
  have ⟨A0, hAlen0, hAs0, hAvt0⟩ : ∃ A0 : List (Fin n), A0.length ≤ 2 ∧ (∀ a ∈ A0, s.pos a ∨ s.neg a) ∧
      ∀ m : Sample n, (∀ a ∈ A0, m.pos a ∨ m.neg a) → VTree D.forest (sampleHomes D m) v := by
    rcases hv_vt with ⟨a1, ha1, ha1v⟩ | ⟨q1, q2, hp1, hp2, hne12, ⟨u1, ⟨a1, ha1, ha1u⟩, hq1⟩, ⟨u2, ⟨a2, ha2, ha2u⟩, hq2⟩⟩
    · exact ⟨[a1], by simp, fun a ha => by rcases List.mem_singleton.mp ha with rfl; exact ha1,
        fun m hm => Or.inl ⟨a1, hm a1 List.mem_cons_self, ha1v⟩⟩
    · exact ⟨[a1, a2], by simp, fun a ha => by
          rcases List.mem_cons.mp ha with rfl | h; exact ha1; rcases List.mem_singleton.mp h with rfl; exact ha2,
        fun m hm => Or.inr ⟨q1, q2, hp1, hp2, hne12, ⟨u1, ⟨a1, hm a1 List.mem_cons_self, ha1u⟩, hq1⟩,
          ⟨u2, ⟨a2, hm a2 (List.mem_cons_of_mem _ List.mem_cons_self), ha2u⟩, hq2⟩⟩⟩
  obtain ⟨m, hsub, hmpos, hmneg, _, _, htot_le⟩ := sample_from_sets s U0 V0 A0 (fun x hx => hx ▸ hx0_pos) (fun _ => False.elim) hAs0
  have hU0c : setCard U0 = 1 := card_singleton x0
  have hV0c : setCard V0 = 0 := card_empty
  have hF3 : (elems m.pos).length + (elems m.neg).length ≤ 3 := by omega
  have hpos1 : 1 ≤ (elems m.pos).length := by
    have hm0 : x0 ∈ elems m.pos := (mem_elems _ _).mpr ((hmpos x0).mpr (Or.inl rfl))
    cases hL : elems m.pos with | nil => rw [hL] at hm0; simp at hm0 | cons _ _ => simp
  have hvt_m : VTree D.forest (sampleHomes D m) v := hAvt0 m fun a ha =>
    (hAs0 a ha).elim (fun hp => Or.inl ((hmpos a).mpr (Or.inr ⟨ha, hp⟩))) (fun hn' => Or.inr ((hmneg a).mpr (Or.inr ⟨ha, hn'⟩)))
  have hcd : Cand.bag c ∈ buildCands D m := by
    unfold buildCands; dsimp only
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))))
    rw [if_pos hF3]
    exact List.mem_flatMap.mpr ⟨v, (mem_elems _ _).mpr hvt_m, List.mem_map.mpr ⟨c, (mem_elems _ _).mpr hc_bag, rfl⟩⟩
  have hreal_ev : Realizes (evalCand hn m (Cand.bag (G := G) c)) s := by
    have hexm : ∃ k : Nat, ∀ x, m.pos x → Within G k c x := ⟨r0, fun x hx => hr0_all x (hsub.1 x hx)⟩
    dsimp only [evalCand]; rw [dif_pos hexm]
    have hsp := (nat_least hexm).choose_spec
    have heq_r : (nat_least hexm).choose = r0 :=
      Nat.le_antisymm (hsp.2 r0 fun x hx => hr0_all x (hsub.1 x hx)) (hx0_min _ (hsp.1 x0 ((hmpos x0).mpr (Or.inl rfl))))
    rw [heq_r]; refine ⟨fun x hx => ⟨Int.natCast_nonneg r0, by simpa using hr0_all x hx⟩, fun y hy hby => ?_⟩
    obtain ⟨x0', hx0'⟩ := hne
    exact hreal_ball.2 y hy ⟨(hreal_ball.1 x0' hx0').1,
      within_mono (by simpa using hby.2) (hr0_min r.toNat fun x hx => (hreal_ball.1 x hx).2)⟩
  exact ⟨m, hsub, by rw [sampleSize_eq]; omega, hpos1, Cand.bag c, hcd, hreal_ev⟩

private theorem one_cut_cand {n t a : Nat} {G : Graph n} (hn : 1 ≤ n)
    (D : TreeDecomposition n t a G) (s : Sample n) (hne : ∃ x, s.pos x)
    {c : Fin n} {r : Int} (hreal_ball : Realizes (Ball G c r) s)
    {W k_anc : Nat} (S : Cut G) (M_fn : Sample n → List (Fin n))
    (hW : setCard S.wall ≤ W) (hcl : S.left c) (hright : ∀ z, (s.pos z ∨ s.neg z) → S.right z)
    (hM_nodup : ∀ m, (M_fn m).Nodup)
    (hAnc : ∀ U V : VertexSet n, Subset U s.pos → setCard U ≤ W → Subset V s.neg → setCard V ≤ W →
      ∃ A : List (Fin n), A.length ≤ k_anc ∧ (∀ x ∈ A, s.pos x ∨ s.neg x) ∧
        setCard U + setCard V + A.length ≤ 4 * t + 2 ∧
        (∀ m : Sample n, Subsample s m → (∀ x, m.pos x ↔ U x ∨ (x ∈ A ∧ s.pos x)) →
          (∀ y, m.neg y ↔ V y ∨ (y ∈ A ∧ s.neg y)) →
          (∀ x, m.pos x → ¬ U x → x ∈ M_fn m) ∧
          (∀ cd, (elems m.pos).length ≤ W + k_anc → (elems m.neg).length ≤ W + k_anc →
            cd ∈ cutCands W (min (k_anc - ((elems m.neg).length - W)) ((elems m.pos).length - 1))
              (elems m.pos) (M_fn m) S → cd ∈ buildCands D m))) :
    ∃ m : Sample n, Subsample s m ∧ sampleSize m ≤ 4 * t + 2 ∧ 1 ≤ (elems m.pos).length ∧
      ∃ cd ∈ buildCands D m, Realizes (evalCand hn m cd) s := by
  classical
  obtain ⟨O, U, O_list, _, hUsub, hpos_core, hcore_ball, hUcard, hOiff, hOmem⟩ :=
    positive_fibers (S := S) (s := s) hreal_ball hcl (fun x hx => hright x (Or.inl hx))
  obtain ⟨V, hVsub, hVcard, hneg_near⟩ := nearest_neg S s
  have hU_le : setCard U ≤ W := Nat.le_trans hUcard hW
  have hV_le : setCard V ≤ W := Nat.le_trans hVcard hW
  obtain ⟨A, hA_len, hA_in_s, hsize_ok, hM_in⟩ := hAnc U V hUsub hU_le hVsub hV_le
  obtain ⟨m, hsub, hmpos, hmneg, hmp_le, hmn_le, htot_le⟩ := sample_from_sets s U V A hUsub hVsub hA_in_s
  obtain ⟨hM_ok, hIn⟩ := hM_in m hsub hmpos hmneg
  have hU_ne : ∃ u, U u := by
    obtain ⟨x0, hx0⟩ := hne; obtain ⟨w, _, hw⟩ := hpos_core x0 hx0
    have hrc : Reach S U w := Classical.byContradiction fun hnr => by
      have h0 : minLvl S U w = 0 := by unfold minLvl; rw [dif_neg hnr]
      have := hw.2.1; omega
    obtain ⟨_, u, hu, _⟩ := hrc; exact ⟨u, hu⟩
  obtain ⟨hmpos_ge1, hu_iff, hle1, hle2, hsub_le⟩ := outSub_bounds (hM_nodup m) hU_ne hU_le hmpos hM_ok
  have hA_sum := Nat.le_trans (filter_pos_neg_sum s A) hA_len
  let P := elems m.pos; let M := M_fn m
  let outSub := mkOutSub U P M
  let uList := P.filter fun x => decide (x ∉ outSub)
  have hout_len : outSub.length ≤ min (k_anc - ((elems m.neg).length - W)) (P.length - 1) := by
    dsimp only [P, M, outSub] at *; omega
  have hout_sf : outSub ∈ sublistsFilt W P.length (min (k_anc - ((elems m.neg).length - W)) (P.length - 1)) M :=
    List.mem_filter.mpr ⟨by unfold outSub mkOutSub; exact mem_allSublists_filter _ M, decide_eq_true ⟨hout_len, hsub_le⟩⟩
  have hfu : (fun x => x ∈ uList) = U := funext fun x => propext (hu_iff x)
  have hfo : (fun w => w ∈ O_list) = O := funext fun w => propext (hOiff w).symm
  have hmem_cc : Cand.cut S uList O_list ∈ cutCands W (min (k_anc - ((elems m.neg).length - W)) (P.length - 1)) P M S :=
    List.mem_flatMap.mpr ⟨outSub, hout_sf, List.mem_map.mpr ⟨O_list, by rw [hfu]; exact hOmem, rfl⟩⟩
  have hcd_mem : Cand.cut S uList O_list ∈ buildCands D m := hIn _ (by omega) (by omega) hmem_cc
  have hreal_ev : Realizes (evalCand hn m (Cand.cut S uList O_list)) s := by
    have hex : ∃ cr : Fin n × Int, S.left cr.1 ∧
        Subset (core S (fun w => w ∈ O_list) (fun x => x ∈ uList)) (Ball G cr.1 cr.2) ∧
        ∀ y, m.neg y → ¬ Ball G cr.1 cr.2 y :=
      ⟨(c, r), hcl, by rw [hfu, hfo]; exact hcore_ball, fun y hy => hreal_ball.2 y (hsub.2 y hy)⟩
    dsimp only [evalCand]; rw [dif_pos hex]
    have hsp2 : Subset (core S O U) (Ball G hex.choose.1 hex.choose.2) := by rw [← hfu, ← hfo]; exact hex.choose_spec.2.1
    exact core_reconstruct hpos_core hneg_near (fun z hz => hright z (Or.inr hz)) hex.choose_spec.1 hsp2
      fun y hy => hex.choose_spec.2.2 y ((hmneg y).mpr (Or.inl hy))
  exact ⟨m, hsub, by rw [sampleSize_eq]; omega, hmpos_ge1, Cand.cut S uList O_list, hcd_mem, hreal_ev⟩

private theorem reduce_center_t1 {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (s : Sample n) (hne : ∃ x, s.pos x)
    {d : Nat} {c : Fin n} {b_c : Fin a} {r : Int}
    (ht1 : t = 1) (hbc_mem : D.bags b_c c) (hbc_dep : D.forest.depth b_c = d)
    (hbc_min : ∀ b, D.bags b c → d ≤ D.forest.depth b) (hreal_ball : Realizes (Ball G c r) s)
    {pHi pLo : Fin a} (hst : StrictAncestor D.forest pHi pLo)
    (hno_mid : ∀ u, sampleHomes D s u → ¬ (InSub D.forest (stepToward D.forest pHi pLo) u ∧ ¬ InSub D.forest pLo u))
    (hcl : (cutCopyBelow D pHi pLo hst).left c) (hbag_hi : setCard (D.bags pHi) = 2)
    (hc_hi : ¬ D.bags pHi c) (hc_lo : ¬ D.bags pLo c) :
    ∃ (dw : Nat) (w0 : Fin n) (bw : Fin a) (d0 : Nat),
      dw < d ∧ D.bags bw w0 ∧ D.forest.depth bw = dw ∧ (∀ b, D.bags b w0 → dw ≤ D.forest.depth b) ∧
      Realizes (Ball G w0 (r - (d0 : Int))) s := by
  classical
  have hqHi := stepToward_spec hst
  have hcl' := hcl; unfold cutCopyBelow at hcl'
  have hcross_sub : ∀ (p q u v : Fin a), ParentStep D.forest p q →
      D.bags u c → D.bags v c → InSub D.forest q u → ¬ InSub D.forest q v → D.bags p c := by
    intro p q u v hpq huc hvc hqu hqv
    obtain ⟨k, hk⟩ := D.occurrences_connected c u v huc hvc
    obtain ⟨x, y, hadj, hqx, hqy⟩ := path_crosses hk hqu hqv
    rcases hadj.1 with hxy | hyx
    · exact False.elim (hqy (insub_trans hqx (Or.inr (StrictAncestor.parent hxy))))
    · rcases hqx with rfl | hs
      · have h1 : D.forest.parent q = some y := hyx
        have h2 : D.forest.parent q = some p := hpq
        rw [h1] at h2; exact (Option.some.inj h2) ▸ hadj.2.2
      · exact False.elim (hqy (strict_parent_le hs hyx))
  have hbc_q : InSub D.forest (stepToward D.forest pHi pLo) b_c := by
    have ⟨i, hiq, hic⟩ : ∃ i, InSub D.forest (stepToward D.forest pHi pLo) i ∧ D.bags i c := by
      split at hcl' <;> exact hcl'.elim (fun h => False.elim (hc_hi h)) (fun ⟨i, hi, hic⟩ => ⟨i, hi.1, hic⟩)
    exact Classical.byContradiction fun hn => hc_hi (hcross_sub pHi _ i b_c hqHi.1 hic hbc_mem hiq hn)
  have hbc_not_lo : ¬ InSub D.forest pLo b_c := by
    have ⟨i, hnlo, hic⟩ : ∃ i, ¬ InSub D.forest pLo i ∧ D.bags i c := by
      split at hcl'
      · rename_i hne'
        have hq2 := stepToward_spec (botSameBag_spec D hst hne').2.1
        exact hcl'.elim (fun h => False.elim (hc_hi h)) (fun ⟨i, hi, hic⟩ => ⟨i, fun hlo => hi.2 (insub_trans hq2.2 hlo), hic⟩)
      · exact hcl'.elim (fun h => False.elim (hc_hi h)) (fun ⟨i, hi, hic⟩ => ⟨i, hi.2, hic⟩)
    intro hlo
    obtain ⟨k, hk⟩ := D.occurrences_connected c b_c i hbc_mem hic
    obtain ⟨x, y, hadj, hlx, hly⟩ := path_crosses hk hlo hnlo
    rcases hadj.1 with hxy | hyx
    · exact hly (insub_trans hlx (Or.inr (StrictAncestor.parent hxy)))
    · rcases hlx with rfl | hs; exact hc_lo hadj.2.1; exact hly (strict_parent_le hs hyx)
  have hbc_not_anc_lo : ¬ InSub D.forest b_c pLo := by
    intro hanc
    have hsame_path : ∀ pHi', InSub D.forest b_c pHi' → D.bags pHi = D.bags pHi' → False := fun pHi' hbp' heq_b => by
      have hsub_hi : Subset (D.bags pHi) (D.bags b_c) := fun w hw => by
        obtain ⟨k, hk⟩ := D.occurrences_connected w pHi' pHi (by change D.bags pHi' w; rw [← heq_b]; exact hw) hw
        have hnot_hi : ¬ InSub D.forest b_c pHi := fun h => by
          have := strict_depth (StrictAncestor.parent hqHi.1); have := insub_depth hbc_q; have := insub_depth h; omega
        obtain ⟨x, y, hadj, hbx, hby⟩ := path_crosses hk hbp' hnot_hi
        rcases hadj.1 with hxy | hyx
        · exact False.elim (hby (insub_trans hbx (Or.inr (StrictAncestor.parent hxy))))
        · rcases hbx with rfl | hs; exact hadj.2.1; exact False.elim (hby (strict_parent_le hs hyx))
      have := card_lt hsub_hi hbc_mem hc_hi; have := D.width_bound b_c; omega
    split at hcl'
    · rename_i hne'
      have hb := botSameBag_spec D hst hne'; have hq2 := stepToward_spec hb.2.1
      have hc_pHi' : ¬ D.bags (botSameBag D pHi pLo) c := fun h => hc_hi (hb.2.2.1 ▸ h)
      have hbc_not_q2 : ¬ InSub D.forest (stepToward D.forest (botSameBag D pHi pLo) pLo) b_c :=
        hcl'.elim (fun h => False.elim (hc_hi h)) fun ⟨i, hi, hic⟩ hq2b =>
          hc_pHi' (hcross_sub (botSameBag D pHi pLo) _ b_c i hq2.1 hbc_mem hic hq2b hi.2)
      have hbp' : InSub D.forest b_c (botSameBag D pHi pLo) := by
        rcases anc_total hanc (Or.inr hb.2.1) with h1 | h2
        · exact h1
        · rcases h2 with rfl | hst'; exact Or.inl rfl
          have hst2 := stepToward_spec hst'
          have heq_q := stepToward_uniq hb.2.1 hst2.1 (insub_trans hst2.2 hanc)
          exact False.elim (hbc_not_q2 (heq_q ▸ hst2.2))
      exact hsame_path (botSameBag D pHi pLo) hbp' hb.2.2.1.symm
    · rename_i heq_b; exact hsame_path pLo hanc (Classical.byContradiction heq_b)
  have hbc_disj : ∀ u, sampleHomes D s u → ¬ InSub D.forest b_c u := fun u hu hbu =>
    have hlo_u : InSub D.forest pLo u := Classical.byContradiction fun hnlo => hno_mid u hu ⟨insub_trans hbc_q hbu, hnlo⟩
    (anc_total hbu hlo_u).elim hbc_not_anc_lo hbc_not_lo
  have hst_pHi_bc : StrictAncestor D.forest pHi b_c := match insub_trans (Or.inr (StrictAncestor.parent hqHi.1)) hbc_q with
    | Or.inl e => by have := D.forest.parent_depth _ _ hqHi.1; have := insub_depth hbc_q; subst e; omega
    | Or.inr s => s
  obtain ⟨par, hpar, _⟩ := strict_ex_parent hst_pHi_bc
  have hpar_dep : D.forest.depth par < d := by have := D.forest.parent_depth _ _ hpar; omega
  have hnot_par_c : ¬ D.bags par c := fun h => by have := hbc_min par h; omega
  let S' : Cut G := regionCut D (InSub D.forest b_c) (fun x => D.bags par x ∧ D.bags b_c x) fun u v hadj hRu hRv x hux hvx => by
    rcases hadj with hp | hp
    · exact False.elim (hRv (insub_trans hRu (Or.inr (StrictAncestor.parent hp))))
    · rcases hRu with rfl | hs
      · have h1 : D.forest.parent b_c = some v := hp
        have h2 : D.forest.parent b_c = some par := hpar
        rw [h1] at h2; exact ⟨(Option.some.inj h2) ▸ hvx, hux⟩
      · exact False.elim (hRv (strict_parent_le hs hp))
  have hS'w : setCard S'.wall ≤ 1 := by
    have h := card_inter_lt (D.width_bound par) (D.width_bound b_c) (fun heq => hnot_par_c (heq ▸ hbc_mem))
    change setCard (fun x => D.bags par x ∧ D.bags b_c x) ≤ 1; omega
  have hS'l : S'.left c := Or.inr ⟨b_c, Or.inl rfl, hbc_mem⟩
  have hS'r : ∀ z, (s.pos z ∨ s.neg z) → S'.right z := fun z hz => Or.inr ⟨home D z, hbc_disj (home D z) ⟨z, hz, rfl⟩, home_mem D z⟩
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨w0, l0, _, hw0, hl0, _, _⟩ := S'.split hS'l (hS'r x0 (Or.inl hx0)) (hreal_ball.1 x0 hx0).2
  have hw0_uniq : ∀ w, S'.wall w → w = w0 := fun w hw => Classical.byContradiction fun hne_w => by
    have h2 : 2 ≤ setCard S'.wall := by
      rw [setCard_eq]
      have hnd : ([w, w0] : List (Fin n)).Nodup := by simp [hne_w]
      have hsub : ∀ x ∈ ([w, w0] : List (Fin n)), x ∈ elems S'.wall := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'; exact (mem_elems _ _).mpr hw
        rcases List.mem_singleton.mp hx' with rfl; exact (mem_elems _ _).mpr hw0
      have := nodup_sub_len hnd hsub; simpa using this
    omega
  obtain ⟨d0, hd0, hd0_min⟩ := nat_least (⟨l0, hl0⟩ : ∃ k, Within G k c w0)
  have hr_nn : 0 ≤ r := (hreal_ball.1 x0 hx0).1
  have hrt : (r.toNat : Int) = r := Int.toNat_of_nonneg hr_nn
  have hreal_w0 : Realizes (Ball G w0 (r - (d0 : Int))) s := by
    refine ⟨fun x hx => ?_, fun y hy hby => ?_⟩
    · obtain ⟨w, l, mv, hw, hl, hm, hlm⟩ := S'.split hS'l (hS'r x (Or.inl hx)) (hreal_ball.1 x hx).2
      have heqw := hw0_uniq w hw; subst heqw
      have hd0_le : d0 ≤ l := hd0_min l hl
      have hr2 : 0 ≤ r - (d0 : Int) := by omega
      have hrt2 : ((r - (d0 : Int)).toNat : Int) = r - (d0 : Int) := Int.toNat_of_nonneg hr2
      exact ⟨hr2, within_mono hm (by omega)⟩
    · have hrt2 : ((r - (d0 : Int)).toNat : Int) = r - (d0 : Int) := Int.toNat_of_nonneg hby.1
      exact hreal_ball.2 y hy ⟨hr_nn, within_mono (within_trans hd0 hby.2) (by omega)⟩
  obtain ⟨dw, ⟨bw, hbw, hbw_dep⟩, hdw_min⟩ := nat_least (⟨D.forest.depth par, par, hw0.1, rfl⟩ : ∃ dw, ∃ b, D.bags b w0 ∧ D.forest.depth b = dw)
  exact ⟨dw, w0, bw, d0, Nat.lt_of_le_of_lt (hdw_min _ ⟨par, hw0.1, rfl⟩) hpar_dep,
    hbw, hbw_dep, fun b hb => hdw_min _ ⟨b, hb, rfl⟩, hreal_w0⟩

private theorem bridge_cand {n t a : Nat} {G : Graph n} (hn : 1 ≤ n) (ht : 1 ≤ t)
    (D : TreeDecomposition n t a G) (s : Sample n) (hne : ∃ x, s.pos x)
    {c : Fin n} {b_c : Fin a} {r : Int} (hbc_mem : D.bags b_c c) (hreal_ball : Realizes (Ball G c r) s)
    {pHi pLo : Fin a} (hedge : (pHi, pLo) ∈ vEdges D.forest (sampleHomes D s))
    (hst : StrictAncestor D.forest pHi pLo)
    (hno_mid : ∀ u, sampleHomes D s u → ¬ (InSub D.forest (stepToward D.forest pHi pLo) u ∧ ¬ InSub D.forest pLo u))
    (hne_bag : D.bags pHi ≠ D.bags pLo)
    (hq_c : InSub D.forest (stepToward D.forest (botSameBag D pHi pLo) pLo) b_c)
    (hnot_lo : ¬ InSub D.forest (topSameBag D pLo) b_c) :
    ∃ m : Sample n, Subsample s m ∧ sampleSize m ≤ 4 * t + 2 ∧ 1 ≤ (elems m.pos).length ∧
      ∃ cd ∈ buildCands D m, Realizes (evalCand hn m cd) s := by
  classical
  let STop := cutBridgeTop D pHi pLo hst hne_bag
  let SBot := cutBridgeBot D pHi pLo hst hne_bag
  let SAll := cutBridge D pHi pLo hst hne_bag
  have hWT : setCard STop.wall ≤ t := cutBridgeTop_wall_le D hst hne_bag
  have hWB : setCard SBot.wall ≤ t := cutBridgeBot_wall_le D hst hne_bag
  have hcl_T : STop.left c := Or.inr ⟨b_c, hq_c, hbc_mem⟩
  have hcl_B : SBot.left c := Or.inr ⟨b_c, hnot_lo, hbc_mem⟩
  have hcl_A : SAll.left c := Or.inr ⟨b_c, ⟨hq_c, hnot_lo⟩, hbc_mem⟩
  have hright_T : ∀ z, (s.pos z ∨ s.neg z) → ¬ InSub D.forest pLo (home D z) → STop.right z := fun z hz hnlo => by
    have hno := hno_mid (home D z) ⟨z, hz, rfl⟩
    have hb := botSameBag_spec D hst hne_bag; have hq2 := stepToward_spec hb.2.1
    have hq2_in : InSub D.forest (stepToward D.forest pHi pLo) (stepToward D.forest (botSameBag D pHi pLo) pLo) := by
      rcases hb.1 with heq | hst1; { rw [← heq]; exact Or.inl rfl }
      have heq := stepToward_uniq hst (stepToward_spec hst1).1 (insub_trans (stepToward_spec hst1).2 (Or.inr hb.2.1))
      rw [← heq]; exact insub_trans (stepToward_spec hst1).2 (Or.inr (StrictAncestor.parent hq2.1))
    exact Or.inr ⟨home D z, fun hq => hno ⟨insub_trans hq2_in hq, hnlo⟩, home_mem D z⟩
  have hright_B : ∀ z, (s.pos z ∨ s.neg z) → InSub D.forest pLo (home D z) → SBot.right z := fun z _ hlo =>
    Or.inr ⟨home D z, fun hn => hn (insub_trans (topSameBag_spec D pLo).1 hlo), home_mem D z⟩
  let sTop : Sample n := ⟨fun x => s.pos x ∧ ¬ InSub D.forest pLo (home D x), s.neg, fun v ⟨hp, hn'⟩ => s.disjoint v ⟨hp.1, hn'⟩⟩
  let sBot : Sample n := ⟨fun x => s.pos x ∧ InSub D.forest pLo (home D x), s.neg, fun v ⟨hp, hn'⟩ => s.disjoint v ⟨hp.1, hn'⟩⟩
  let sNegT : Sample n := ⟨s.pos, fun y => s.neg y ∧ ¬ InSub D.forest pLo (home D y), fun v ⟨hp, hn'⟩ => s.disjoint v ⟨hp, hn'.1⟩⟩
  let sNegB : Sample n := ⟨s.pos, fun y => s.neg y ∧ InSub D.forest pLo (home D y), fun v ⟨hp, hn'⟩ => s.disjoint v ⟨hp, hn'.1⟩⟩
  obtain ⟨O1, U1, O1_list, _, hU1sub, hpos_c1, hcore_b1, hU1card, hO1iff, hO1mem⟩ :=
    positive_fibers (S := STop) (s := sTop) ⟨fun x hx => hreal_ball.1 x hx.1, hreal_ball.2⟩ hcl_T (fun x hx => hright_T x (Or.inl hx.1) hx.2)
  obtain ⟨O2, U2, O2_list, _, hU2sub, hpos_c2, hcore_b2, hU2card, hO2iff, hO2mem⟩ :=
    positive_fibers (S := SBot) (s := sBot) ⟨fun x hx => hreal_ball.1 x hx.1, hreal_ball.2⟩ hcl_B (fun x hx => hright_B x (Or.inl hx.1) hx.2)
  obtain ⟨V1, hV1sub, hV1card, hneg1⟩ := nearest_neg STop sNegT
  obtain ⟨V2, hV2sub, hV2card, hneg2⟩ := nearest_neg SBot sNegB
  let U : VertexSet n := fun x => U1 x ∨ U2 x; let V : VertexSet n := fun y => V1 y ∨ V2 y
  have hUsub : Subset U s.pos := fun x hx => hx.elim (fun h => (hU1sub x h).1) (fun h => (hU2sub x h).1)
  have hVsub : Subset V s.neg := fun y hy => hy.elim (fun h => (hV1sub y h).1) (fun h => (hV2sub y h).1)
  have hU1_le : setCard U1 ≤ t := Nat.le_trans hU1card hWT
  have hU2_le : setCard U2 ≤ t := Nat.le_trans hU2card hWB
  have hV1_le : setCard V1 ≤ t := Nat.le_trans hV1card hWT
  have hV2_le : setCard V2 ≤ t := Nat.le_trans hV2card hWB
  have hU_le : setCard U ≤ setCard U1 + setCard U2 := card_union_le U1 U2
  have hV_le : setCard V ≤ setCard V1 + setCard V2 := card_union_le V1 V2
  obtain ⟨A, hAlen3, hAs, hAle2, hAm⟩ := pickEdge_anchor D s U V hUsub hVsub hedge hst
  obtain ⟨m, hsub, hmpos, hmneg, hmp_le, hmn_le, htot_le⟩ := sample_from_sets s U V A hUsub hVsub hAs
  have hApn := filter_pos_neg_sum s A
  have hsizes : (elems m.pos).length ≤ 2 * t + 2 ∧ (elems m.neg).length ≤ 2 * t + 2 ∧
      (elems m.pos).length + (elems m.neg).length ≤ 4 * t + 2 := by
    by_cases hhit : ∃ z, U2 z ∨ V2 z
    · obtain ⟨z, hz⟩ := hhit
      have hA2 : A.length ≤ 2 := hAle2 (Or.inr ⟨z, hz.elim (fun h => Or.inl (Or.inr h)) (fun h => Or.inr (Or.inr h)),
        hz.elim (fun h => (hU2sub z h).2) (fun h => (hV2sub z h).2)⟩)
      omega
    · have hU20 : setCard U2 = 0 := by rw [show U2 = fun _ => False from funext fun z => propext ⟨fun h => hhit ⟨z, Or.inl h⟩, False.elim⟩]; exact card_empty
      have hV20 : setCard V2 = 0 := by rw [show V2 = fun _ => False from funext fun z => propext ⟨fun h => hhit ⟨z, Or.inr h⟩, False.elim⟩]; exact card_empty
      rw [hU20, Nat.add_zero] at hU_le; rw [hV20, Nat.add_zero] at hV_le
      omega
  have hU_ne : ∃ u, U u := by
    obtain ⟨x0, hx0⟩ := hne
    by_cases hlo : InSub D.forest pLo (home D x0)
    · obtain ⟨w, _, hw⟩ := hpos_c2 x0 ⟨hx0, hlo⟩
      have ⟨_, u, hu, _⟩ : Reach SBot U2 w := Classical.byContradiction fun hnr => by
        have h0 : minLvl SBot U2 w = 0 := by unfold minLvl; rw [dif_neg hnr]
        have := hw.2.1; omega
      exact ⟨u, Or.inr hu⟩
    · obtain ⟨w, _, hw⟩ := hpos_c1 x0 ⟨hx0, hlo⟩
      have ⟨_, u, hu, _⟩ : Reach STop U1 w := Classical.byContradiction fun hnr => by
        have h0 : minLvl STop U1 w = 0 := by unfold minLvl; rw [dif_neg hnr]
        have := hw.2.1; omega
      exact ⟨u, Or.inl hu⟩
  obtain ⟨hmpos_ge1, hu_iff, hle1, hle2, hsub_le⟩ := outSub_bounds (M_edge_nodup D m pHi pLo) hU_ne
    (show setCard U ≤ 2 * t by omega) hmpos (hAm m hsub hmpos hmneg).2.2
  let P := elems m.pos; let M := M_edge D m pHi pLo
  let outSub := mkOutSub U P M
  let uList := P.filter fun x => decide (x ∉ outSub)
  let uTop := uList.filter fun x => decide (¬ InSub D.forest pLo (home D x))
  let uBot := uList.filter fun x => decide (InSub D.forest pLo (home D x))
  have hu_iff' : ∀ x, x ∈ uList ↔ U x := hu_iff
  have hle1' : outSub.length ≤ (A.filter fun a => decide (s.pos a)).length := hle1
  have hle2' : outSub.length ≤ P.length - 1 := hle2
  have huTop_iff : ∀ x, x ∈ uTop ↔ U1 x := fun x => by
    simp only [uTop, List.mem_filter, decide_eq_true_eq]; rw [hu_iff']
    exact ⟨fun ⟨h, hnlo⟩ => h.elim id (fun h2 => False.elim (hnlo (hU2sub x h2).2)), fun h1 => ⟨Or.inl h1, (hU1sub x h1).2⟩⟩
  have huBot_iff : ∀ x, x ∈ uBot ↔ U2 x := fun x => by
    simp only [uBot, List.mem_filter, decide_eq_true_eq]; rw [hu_iff']
    exact ⟨fun ⟨h, hlo⟩ => h.elim (fun h1 => False.elim ((hU1sub x h1).2 hlo)) id, fun h2 => ⟨Or.inr h2, (hU2sub x h2).2⟩⟩
  have hout_len : outSub.length ≤ jmBrg t P.length (elems m.neg).length := by
    have hmn_v : (elems m.neg).length ≤ setCard V1 + setCard V2 + (A.filter fun a => decide (s.neg a)).length :=
      Nat.le_trans hmn_le (Nat.add_le_add_right hV_le _)
    have hmp_u : P.length ≤ setCard U1 + setCard U2 + (A.filter fun a => decide (s.pos a)).length :=
      Nat.le_trans hmp_le (Nat.add_le_add_right hU_le _)
    by_cases hhit : ∃ z, U2 z ∨ V2 z
    · obtain ⟨z, hz⟩ := hhit
      have hA2 : A.length ≤ 2 := hAle2 (Or.inr ⟨z, hz.elim (fun h => Or.inl (Or.inr h)) (fun h => Or.inr (Or.inr h)),
        hz.elim (fun h => (hU2sub z h).2) (fun h => (hV2sub z h).2)⟩)
      have hn2 : (elems m.neg).length ≤ 2 * t + (A.filter fun a => decide (s.neg a)).length := by
        rw [Nat.two_mul]; exact Nat.le_trans hmn_v (Nat.add_le_add_right (Nat.add_le_add hV1_le hV2_le) _)
      exact jmBrg_ge2 hn2 (Nat.le_trans (Nat.add_le_add_right hle1' _) (Nat.le_trans hApn hA2)) hle2'
    · have hU20 : setCard U2 = 0 := by rw [show U2 = fun _ => False from funext fun z => propext ⟨fun h => hhit ⟨z, Or.inl h⟩, False.elim⟩]; exact card_empty
      have hV20 : setCard V2 = 0 := by rw [show V2 = fun _ => False from funext fun z => propext ⟨fun h => hhit ⟨z, Or.inr h⟩, False.elim⟩]; exact card_empty
      rw [hU20, Nat.add_zero] at hmp_u; rw [hV20, Nat.add_zero] at hmn_v
      exact jmBrg_ge3 (Nat.le_trans hmp_u (Nat.add_le_add hU1_le (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hApn hAlen3))))
        (Nat.le_trans hmn_v (Nat.add_le_add_right hV1_le _))
        (Nat.le_trans (Nat.add_le_add_right hle1' _) (Nat.le_trans hApn hAlen3)) hle2'
  have hout_sf : outSub ∈ sublistsFilt (2 * t) P.length (jmBrg t P.length (elems m.neg).length) M :=
    List.mem_filter.mpr ⟨by unfold outSub mkOutSub; exact mem_allSublists_filter _ M, decide_eq_true ⟨hout_len, hsub_le⟩⟩
  have hfu1 : (fun x => x ∈ uTop) = U1 := funext fun x => propext (huTop_iff x)
  have hfu2 : (fun x => x ∈ uBot) = U2 := funext fun x => propext (huBot_iff x)
  have hfo1 : (fun w => w ∈ O1_list) = O1 := funext fun w => propext (hO1iff w).symm
  have hfo2 : (fun w => w ∈ O2_list) = O2 := funext fun w => propext (hO2iff w).symm
  have hedg_m : (pHi, pLo) ∈ vEdges D.forest (sampleHomes D m) :=
    mem_vEdges_of_sub D.forest (sampleHomes_mono D hsub) hst hno_mid (hAm m hsub hmpos hmneg).1 (hAm m hsub hmpos hmneg).2.1
  have hcd_mem : Cand.bridge STop SBot SAll uTop uBot O1_list O2_list ∈ buildCands D m := by
    unfold buildCands; dsimp only; refine List.mem_append_right _ ?_
    rw [if_pos ⟨hsizes.1, hsizes.2.1⟩]; refine List.mem_flatMap.mpr ⟨(pHi, pLo), hedg_m, ?_⟩
    rw [dif_pos hst, dif_pos hne_bag]; refine List.mem_flatMap.mpr ⟨outSub, hout_sf, ?_⟩
    exact List.mem_flatMap.mpr ⟨O1_list, by rw [hfu1]; exact hO1mem, List.mem_map.mpr ⟨O2_list, by rw [hfu2]; exact hO2mem, rfl⟩⟩
  have hreal_ev : Realizes (evalCand hn m (Cand.bridge STop SBot SAll uTop uBot O1_list O2_list)) s := by
    have hex : ∃ cr : Fin n × Int, SAll.left cr.1 ∧
        Subset (core STop (fun w => w ∈ O1_list) (fun x => x ∈ uTop)) (Ball G cr.1 cr.2) ∧
        Subset (core SBot (fun w => w ∈ O2_list) (fun x => x ∈ uBot)) (Ball G cr.1 cr.2) ∧
        ∀ y, m.neg y → ¬ Ball G cr.1 cr.2 y :=
      ⟨(c, r), hcl_A, by rw [hfu1, hfo1]; exact hcore_b1, by rw [hfu2, hfo2]; exact hcore_b2,
        fun y hy => hreal_ball.2 y (hsub.2 y hy)⟩
    dsimp only [evalCand]; rw [dif_pos hex]
    have hsp1 := hex.choose_spec.1
    have hsp2 : Subset (core STop O1 U1) (Ball G hex.choose.1 hex.choose.2) := by rw [← hfu1, ← hfo1]; exact hex.choose_spec.2.1
    have hsp3 : Subset (core SBot O2 U2) (Ball G hex.choose.1 hex.choose.2) := by rw [← hfu2, ← hfo2]; exact hex.choose_spec.2.2.1
    have hsp4 := hex.choose_spec.2.2.2
    have hq2_top : InSub D.forest (stepToward D.forest (botSameBag D pHi pLo) pLo) (topSameBag D pLo) :=
      (anc_total (stepToward_spec (botSameBag_spec D hst hne_bag).2.1).2 (topSameBag_spec D pLo).1).elim id
        fun h2 => False.elim (hnot_lo (insub_trans h2 hq_c))
    have hleft_T : STop.left hex.choose.1 :=
      hsp1.elim (fun hw => hw.elim Or.inl fun hwB => Or.inr ⟨topSameBag D pLo, hq2_top, hwB.2⟩)
        fun ⟨u, hu, hux⟩ => Or.inr ⟨u, hu.1, hux⟩
    have hnot_q2 : ¬InSub D.forest (topSameBag D pLo) (botSameBag D pHi pLo) := by
      intro h
      have hq2 := stepToward_spec (botSameBag_spec D hst hne_bag).2.1
      have := D.forest.parent_depth _ _ hq2.1; have := insub_depth hq2_top; have := insub_depth h; omega
    have hleft_B : SBot.left hex.choose.1 := hsp1.elim (fun hw => hw.elim (fun hwT => Or.inr ⟨botSameBag D pHi pLo, hnot_q2, hwT.1⟩) Or.inl) fun ⟨u, hu, hux⟩ => Or.inr ⟨u, hu.2, hux⟩
    refine ⟨fun x hx => if hlo : InSub D.forest pLo (home D x) then hsp3 x (hpos_c2 x ⟨hx, hlo⟩) else hsp2 x (hpos_c1 x ⟨hx, hlo⟩),
      fun z hz hbz => ?_⟩
    by_cases hlo : InSub D.forest pLo (home D z)
    · obtain ⟨w, l, mv, hw, hl, hm, hlm⟩ := SBot.split hleft_B (hright_B z (Or.inr hz) hlo) hbz.2
      obtain ⟨y, hyv, hwy⟩ := hneg2 z ⟨hz, hlo⟩ (hright_B z (Or.inr hz) hlo) w mv hw hm
      exact hsp4 y ((hmneg y).mpr (Or.inl (Or.inr hyv))) ⟨hbz.1, within_mono (within_trans hl hwy) hlm⟩
    · obtain ⟨w, l, mv, hw, hl, hm, hlm⟩ := STop.split hleft_T (hright_T z (Or.inr hz) hlo) hbz.2
      obtain ⟨y, hyv, hwy⟩ := hneg1 z ⟨hz, hlo⟩ (hright_T z (Or.inr hz) hlo) w mv hw hm
      exact hsp4 y ((hmneg y).mpr (Or.inl (Or.inl hyv))) ⟨hbz.1, within_mono (within_trans hl hwy) hlm⟩
  exact ⟨m, hsub, by rw [sampleSize_eq]; exact hsizes.2.2, hmpos_ge1,
    Cand.bridge STop SBot SAll uTop uBot O1_list O2_list, hcd_mem, hreal_ev⟩

theorem exists_good_cand {n t a : Nat} {G : Graph n} (hn : 1 ≤ n) (ht : 1 ≤ t)
    (D : TreeDecomposition n t a G) (hbin : IsBinary D.forest)
    (s : Sample n) (hreal : Realizable G s) (hne : ∃ x, s.pos x) :
    ∃ m : Sample n, Subsample s m ∧ sampleSize m ≤ 4 * t + 2 ∧ 1 ≤ (elems m.pos).length ∧
      ∃ cd ∈ buildCands D m, Realizes (evalCand hn m cd) s := by
  classical
  suffices ∀ (d : Nat) (c : Fin n) (b_c : Fin a) (r : Int),
      D.bags b_c c → D.forest.depth b_c = d → (∀ b, D.bags b c → d ≤ D.forest.depth b) →
      Realizes (Ball G c r) s →
      ∃ m : Sample n, Subsample s m ∧ sampleSize m ≤ 4 * t + 2 ∧ 1 ≤ (elems m.pos).length ∧
        ∃ cd ∈ buildCands D m, Realizes (evalCand hn m cd) s by
    obtain ⟨B, ⟨c, r, hB⟩, hrealB⟩ := hreal
    obtain ⟨d, ⟨b_c, hbc, hbd⟩, hdmin⟩ := nat_least (⟨D.forest.depth (home D c), home D c, home_mem D c, rfl⟩ : ∃ d, ∃ b, D.bags b c ∧ D.forest.depth b = d)
    exact this d c b_c r hbc hbd (fun b hb => hdmin _ ⟨b, hb, rfl⟩)
      ⟨fun x hx => (hB x).mp (hrealB.1 x hx), fun y hy hb => hrealB.2 y hy ((hB y).mpr hb)⟩
  intro d; refine Nat.strongRecOn d fun d ih c b_c r hbc_mem hbc_dep hbc_min hreal_ball => ?_
  let Fs := sampleHomes D s
  have hFs_ne : ∃ u, Fs u := by obtain ⟨x0, hx0⟩ := hne; exact ⟨home D x0, x0, Or.inl hx0, rfl⟩
  rcases locate_cut D hbin hFs_ne b_c with
    ⟨v, hv_vt, hvc⟩ | ⟨r0, hr_vt, hr_par, hrc, hr_all⟩ | ⟨v, q, hv_s, hp_vq, hqc, hq_no⟩ |
    ⟨v, hv_vt, htop_c, hnot_vc, hno_top⟩ | ⟨pHi, pLo, hedge, hst, hno_mid, hcb | ⟨hne_bag, hq_c, hnot_lo⟩⟩
  · exact bag_cand hn ht D s hne hreal_ball v hv_vt (hvc ▸ hbc_mem)
  · let S := cutAboveRoot D r0
    have hroot_in : ∀ (m : Sample n) (cd : Cand G), Subsample s m → VTree D.forest (sampleHomes D m) r0 →
        (elems m.pos).length ≤ t + 3 → (elems m.neg).length ≤ t + 3 →
        cd ∈ cutCands (t + 1) (min (2 - ((elems m.neg).length - (t + 1))) ((elems m.pos).length - 1))
          (elems m.pos) (if sampleHomes D m r0 then M_at D m r0 else M_br D m r0) S →
        cd ∈ buildCands D m := fun m cd hsub hvt_m hmp hmn hcc => by
      unfold buildCands; dsimp only
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
      have hr_all_m : ∀ u, sampleHomes D m u → InSub D.forest r0 u := fun u hu => hr_all u (sampleHomes_mono D hsub u hu)
      have hr_par_m : vPar D.forest (sampleHomes D m) r0 = none :=
        vPar_eq_none_iff.mpr fun w hw hst' => vPar_eq_none_iff.mp hr_par w (vTree_mono D.forest (sampleHomes_mono D hsub) w hw) hst'
      have hex_r : ∃ r, VTree D.forest (sampleHomes D m) r ∧ vPar D.forest (sampleHomes D m) r = none := ⟨r0, hvt_m, hr_par_m⟩
      rw [if_pos ⟨hmp, hmn⟩, dif_pos hex_r, vRoot_unique D.forest hvt_m hr_all_m hex_r.choose_spec.1 hex_r.choose_spec.2]; exact hcc
    refine one_cut_cand hn D s hne hreal_ball (W := t + 1) (k_anc := 2) S
      (fun m => if sampleHomes D m r0 then M_at D m r0 else M_br D m r0) (D.width_bound r0) (Or.inr ⟨b_c, hrc, hbc_mem⟩)
      (fun z hz => Or.inr ⟨home D z, fun hn' => hn' (hr_all (home D z) ⟨z, hz, rfl⟩), home_mem D z⟩)
      (fun m => if h : sampleHomes D m r0 then by simp [h, M_at_nodup] else by simp [h, M_br_nodup])
      fun U V hUsub hU_le hVsub hV_le => ?_
    by_cases hFsr : Fs r0
    · obtain ⟨A, hAlen, hAs, hAm⟩ := pickAt_anchor D s U V r0 hFsr
      exact ⟨A, by omega, hAs, by omega, fun m hsub hmp hmn =>
        ⟨fun x hx hnu => by dsimp only; rw [if_pos (hAm m hmp hmn).1]; exact (hAm m hmp hmn).2 x hx hnu,
         fun cd hp' hn' hcc => hroot_in m cd hsub (Or.inl (hAm m hmp hmn).1) hp' hn' hcc⟩⟩
    · obtain ⟨A, hAlen, hAs, _, hAm⟩ := pickBr_anchor D s U V hUsub hVsub r0 ⟨hr_vt.resolve_left hFsr, hFsr⟩
      exact ⟨A, hAlen, hAs, by omega, fun m hsub hmp hmn =>
        ⟨fun x hx hnu => by dsimp only; rw [if_neg (hAm m hsub hmp hmn).1.2]; exact (hAm m hsub hmp hmn).2 x hx hnu,
         fun cd hp' hn' hcc => hroot_in m cd hsub (Or.inr (hAm m hsub hmp hmn).1.1) hp' hn' hcc⟩⟩
  · refine one_cut_cand hn D s hne hreal_ball (W := t + 1) (k_anc := 1) (cutChild D v q hp_vq) (fun m => M_at D m v)
      (D.width_bound v) (Or.inr ⟨b_c, hqc, hbc_mem⟩)
      (fun z hz => Or.inr ⟨home D z, hq_no (home D z) ⟨z, hz, rfl⟩, home_mem D z⟩) (fun m => M_at_nodup D m v)
      fun U V _ hU_le _ hV_le => ?_
    obtain ⟨A, hAlen, hAs, hAm⟩ := pickAt_anchor D s U V v hv_s
    refine ⟨A, hAlen, hAs, by omega, fun m _ hmp hmn => ⟨(hAm m hmp hmn).2, fun cd hp' hn' hcc => ?_⟩⟩
    unfold buildCands; dsimp only
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))))
    rw [if_pos ⟨hp', hn'⟩]
    refine List.mem_flatMap.mpr ⟨v, (mem_elems _ _).mpr (hAm m hmp hmn).1, List.mem_append_right _ ?_⟩
    refine List.mem_flatMap.mpr ⟨q, List.mem_filter.mpr ⟨List.mem_finRange q, by simpa [ParentStep] using hp_vq⟩, ?_⟩
    rw [dif_pos hp_vq]; exact hcc
  · let S := cutCopyAbove D v
    by_cases hFsv : Fs v
    · refine one_cut_cand hn D s hne hreal_ball (W := t + 1) (k_anc := 1) S (fun m => M_at D m v)
        (D.width_bound v) (Or.inr ⟨b_c, ⟨htop_c, hnot_vc⟩, hbc_mem⟩)
        (fun z hz => Or.inr ⟨home D z, hno_top (home D z) ⟨z, hz, rfl⟩, home_mem D z⟩) (fun m => M_at_nodup D m v)
        fun U V _ hU_le _ hV_le => ?_
      obtain ⟨A, hAlen, hAs, hAm⟩ := pickAt_anchor D s U V v hFsv
      refine ⟨A, hAlen, hAs, by omega, fun m _ hmp hmn => ⟨(hAm m hmp hmn).2, fun cd hp' hn' hcc => ?_⟩⟩
      unfold buildCands; dsimp only
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))))
      rw [if_pos ⟨hp', hn'⟩]
      exact List.mem_flatMap.mpr ⟨v, (mem_elems _ _).mpr (hAm m hmp hmn).1, List.mem_append_left _ hcc⟩
    · refine one_cut_cand hn D s hne hreal_ball (W := t + 1) (k_anc := 2) S (fun m => M_br D m v)
        (D.width_bound v) (Or.inr ⟨b_c, ⟨htop_c, hnot_vc⟩, hbc_mem⟩)
        (fun z hz => Or.inr ⟨home D z, hno_top (home D z) ⟨z, hz, rfl⟩, home_mem D z⟩) (fun m => M_br_nodup D m v)
        fun U V hUsub hU_le hVsub hV_le => ?_
      obtain ⟨A, hAlen, hAs, _, hAm⟩ := pickBr_anchor D s U V hUsub hVsub v ⟨hv_vt.resolve_left hFsv, hFsv⟩
      refine ⟨A, hAlen, hAs, by omega, fun m hsub hmp hmn => ⟨(hAm m hsub hmp hmn).2, fun cd hp' hn' hcc => ?_⟩⟩
      unfold buildCands; dsimp only
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
      rw [if_pos ⟨hp', hn'⟩]
      exact List.mem_flatMap.mpr ⟨v, (mem_elems _ _).mpr (hAm m hsub hmp hmn).1, hcc⟩
  · let S := cutCopyBelow D pHi pLo hst
    let Wcb := if t = 1 then 1 else t + 1
    by_cases hsz5a : setCard (D.bags pHi) ≤ Wcb
    · have hW_cb : setCard S.wall ≤ Wcb := by unfold S cutCopyBelow; split <;> exact hsz5a
      have hright' : ∀ z, (s.pos z ∨ s.neg z) → S.right z := fun z hz => by
        have hno := hno_mid (home D z) ⟨z, hz, rfl⟩; unfold S cutCopyBelow; split
        · rename_i hne'
          have hq2 := stepToward_spec (botSameBag_spec D hst hne').2.1
          exact Or.inr ⟨home D z, fun h1 => hno ⟨h1.1, fun hlo => h1.2 (insub_trans hq2.2 hlo)⟩, home_mem D z⟩
        · exact Or.inr ⟨home D z, hno, home_mem D z⟩
      refine one_cut_cand hn D s hne hreal_ball (W := Wcb) (k_anc := 3) S (fun m => M_edge D m pHi pLo)
        hW_cb (hcb c hbc_mem) hright' (fun m => M_edge_nodup D m pHi pLo)
        fun U V hUsub hU_cb hVsub hV_cb => ?_
      obtain ⟨A, hAlen, hAs, _, hAm⟩ := pickEdge_anchor D s U V hUsub hVsub hedge hst
      refine ⟨A, hAlen, hAs, wcb_sz_ok ht hU_cb hV_cb hAlen, fun m hsub hmp hmn =>
        ⟨(hAm m hsub hmp hmn).2.2, fun cd hp' hn' hcc => ?_⟩⟩
      have hF_cb : t ≠ 1 ∨ (elems m.pos).length + (elems m.neg).length ≤ 5 := by
        by_cases ht1 : t = 1
        · right
          have h2 : (elems m.pos).length ≤ setCard U + (A.filter fun a => decide (s.pos a)).length := by
            have hl := nodup_sub_len (nodup_elems m.pos) (ys := elems U ++ A.filter fun a => decide (s.pos a)) fun x hx =>
              ((hmp x).mp ((mem_elems _ x).mp hx)).elim (fun h => List.mem_append_left _ ((mem_elems _ x).mpr h))
                fun ⟨ha, hp⟩ => List.mem_append_right _ (List.mem_filter.mpr ⟨ha, decide_eq_true hp⟩)
            rw [List.length_append, ← setCard_eq] at hl; exact hl
          have h3 : (elems m.neg).length ≤ setCard V + (A.filter fun a => decide (s.neg a)).length := by
            have hl := nodup_sub_len (nodup_elems m.neg) (ys := elems V ++ A.filter fun a => decide (s.neg a)) fun y hy =>
              ((hmn y).mp ((mem_elems _ y).mp hy)).elim (fun h => List.mem_append_left _ ((mem_elems _ y).mpr h))
                fun ⟨ha, hn''⟩ => List.mem_append_right _ (List.mem_filter.mpr ⟨ha, decide_eq_true hn''⟩)
            rw [List.length_append, ← setCard_eq] at hl; exact hl
          dsimp [Wcb] at hU_cb hV_cb; rw [if_pos ht1] at hU_cb hV_cb
          exact wcb_f_ok h2 h3 (filter_pos_neg_sum s A) hAlen hU_cb hV_cb
        · exact Or.inl ht1
      unfold buildCands; dsimp only; refine List.mem_append_left _ (List.mem_append_right _ ?_)
      change cd ∈ (if (elems m.pos).length ≤ Wcb + 3 ∧ (elems m.neg).length ≤ Wcb + 3 ∧ (t ≠ 1 ∨ (elems m.pos).length + (elems m.neg).length ≤ 5) then _ else [])
      rw [if_pos ⟨hp', hn', hF_cb⟩]
      refine List.mem_flatMap.mpr ⟨(pHi, pLo), mem_vEdges_of_sub D.forest (sampleHomes_mono D hsub) hst hno_mid (hAm m hsub hmp hmn).1 (hAm m hsub hmp hmn).2.1, ?_⟩
      rw [dif_pos ⟨hst, hsz5a⟩]; exact hcc
    · have ht1 : t = 1 := Classical.byContradiction fun h1 => by dsimp [Wcb] at hsz5a; rw [if_neg h1] at hsz5a; exact hsz5a (D.width_bound pHi)
      have hbag_hi : setCard (D.bags pHi) = 2 := by
        dsimp [Wcb] at hsz5a; rw [if_pos ht1] at hsz5a
        have := D.width_bound pHi; omega
      by_cases hc_hi : D.bags pHi c
      · exact bag_cand hn ht D s hne hreal_ball pHi (vPar_eq_some_iff.mp (mem_vEdges.mp hedge).2).1 hc_hi
      · by_cases hc_lo : D.bags pLo c
        · exact bag_cand hn ht D s hne hreal_ball pLo (mem_vEdges.mp hedge).1 hc_lo
        · obtain ⟨dw, w0, bw, d0, hdw_lt, hbw, hbw_dep, hbw_min, hreal_w0⟩ :=
            reduce_center_t1 D s hne ht1 hbc_mem hbc_dep hbc_min hreal_ball hst hno_mid (hcb c hbc_mem) hbag_hi hc_hi hc_lo
          exact ih dw hdw_lt w0 bw (r - (d0 : Int)) hbw hbw_dep hbw_min hreal_w0
  · exact bridge_cand hn ht D s hne hbc_mem hreal_ball hedge hst hno_mid hne_bag hq_c hnot_lo
theorem compress_t0 {n : Nat} (hn : 1 ≤ n) (G : Graph n) (htw : TreewidthAtMost G 0) : HasProperCompression G 1 := by { classical obtain ⟨a, ⟨D⟩⟩ := htw; have hno_adj : ∀ u v : Fin n, ¬ G.adj u v := fun u v hadj => by { have hne : u ≠ v := fun heq => G.loopless u (heq ▸ hadj); obtain ⟨b, hbu, hbv⟩ := D.edge_covered u v hadj; have h2 : 2 ≤ setCard (D.bags b) := by { rw [setCard_eq]; have hnd : ([u, v] : List (Fin n)).Nodup := by { simp [hne] }; have hsub : ∀ x, x ∈ ([u, v] : List (Fin n)) → x ∈ elems (D.bags b) := fun x hx => by { rcases List.mem_cons.mp hx with rfl | hx'; { exact (mem_elems _ _).mpr hbu }; { rcases List.mem_singleton.mp hx' with rfl; exact (mem_elems _ _).mpr hbv } }; have := nodup_sub_len hnd hsub; simpa using this }; have := D.width_bound b; omega }; have hwithin_eq : ∀ k (u v : Fin n), Within G k u v → u = v := fun k => by { induction k with | zero => { intro u v h; exact h } | succ k ih => { intro u v h; rcases h with h | ⟨w, hw, hadj⟩; { exact ih u v h }; { exact False.elim (hno_adj u w hw) } } }; let emptyS : Sample n := { pos := fun _ => False, neg := fun _ => False, disjoint := fun _ ⟨h, _⟩ => h }; let singS (x : Fin n) : Sample n := { pos := fun v => v = x, neg := fun _ => False, disjoint := fun _ ⟨_, h⟩ => h }; let comp : Sample n → Sample n × List Bool := fun s => if h : ∃ x, s.pos x then (singS h.choose, []) else (emptyS, []); let recon : Sample n × List Bool → VertexSet n := fun p => if h : ∃ x, p.1.pos x then Ball G h.choose 0 else Ball G ⟨0, hn⟩ (-1); refine ⟨1, 0, by omega, ⟨{ compress := comp, reconstruct := recon, retained := fun s _ => by { dsimp only [comp]; split; { rename_i h; exact ⟨fun v hv => hv ▸ h.choose_spec, fun _ hf => False.elim hf⟩ }; { exact ⟨fun _ hf => False.elim hf, fun _ hf => False.elim hf⟩ } }, points_bound := fun s _ => by { dsimp only [comp]; split; { rename_i h; unfold sampleSize; have heq : (fun v => (singS h.choose).pos v ∨ (singS h.choose).neg v) = fun v => v = h.choose := by { funext v; simp [singS] }; rw [heq, card_singleton]; exact Nat.le_refl 1 }; { unfold sampleSize; have heq : (fun v => emptyS.pos v ∨ emptyS.neg v) = fun _ => False := by { funext v; simp [emptyS] }; rw [heq, card_empty]; omega } }, bits_bound := fun s _ => by dsimp only [comp]; split <;> simp, correct := fun s hreal => by { obtain ⟨B, ⟨c, r, hB⟩, hrealB⟩ := hreal; dsimp only [comp, recon]; split; { rename_i h; have hex : ∃ x, (singS h.choose).pos x := ⟨h.choose, rfl⟩; rw [dif_pos hex]; have hce : hex.choose = h.choose := hex.choose_spec; rw [hce]; have hch_eq : c = h.choose := hwithin_eq r.toNat c h.choose ((hB h.choose).mp (hrealB.1 h.choose h.choose_spec)).2; refine ⟨fun x hx => ?_, fun y hy hby => ?_⟩; { have hx_eq : c = x := hwithin_eq r.toNat c x ((hB x).mp (hrealB.1 x hx)).2; rw [← hch_eq, hx_eq]; exact ⟨Int.le_refl 0, rfl⟩ }; { have hy_eq : h.choose = y := hwithin_eq 0 h.choose y (by simpa using hby.2); exact s.disjoint y ⟨hy_eq ▸ h.choose_spec, hy⟩ } }; { rename_i hno; have hne : ¬ ∃ x, emptyS.pos x := fun ⟨_, hf⟩ => hf; rw [dif_neg hne]; exact ⟨fun x hx => False.elim (hno ⟨x, hx⟩), fun _ _ hb => by have := hb.1; omega⟩ } }, proper := fun p => by { dsimp only [recon]; split; { exact ⟨_, 0, fun _ => Iff.rfl⟩ }; { exact ⟨⟨0, hn⟩, -1, fun _ => Iff.rfl⟩ } } }⟩⟩ }
open Classical in
private noncomputable def schemeFindIdx {n : Nat} {G : Graph n} (hn : 1 ≤ n)
    (L : List (Cand G)) (m s : Sample n) : Nat :=
  match L.findIdx? (fun cd => decide (Realizes (evalCand hn m cd) s)) with
  | some i => i
  | none => 0

open Classical in
private noncomputable def schemeComp {n t a : Nat} {G : Graph n} (hn : 1 ≤ n) (ht : 1 ≤ t)
    (D : TreeDecomposition n t a G) (hbin : IsBinary D.forest) (s : Sample n) : Sample n × List Bool :=
  if h : Realizable G s ∧ ∃ x, s.pos x then
    let m := (exists_good_cand hn ht D hbin s h.1 h.2).choose
    (m, varWord (schemeFindIdx hn (buildCands D m) m s))
  else ({ pos := fun _ => False, neg := fun _ => False, disjoint := fun _ ⟨h, _⟩ => h }, [])

open Classical in
private noncomputable def schemeRecon {n t a : Nat} {G : Graph n} (hn : 1 ≤ n)
    (D : TreeDecomposition n t a G) (p : Sample n × List Bool) : VertexSet n :=
  if _ : ∃ x, p.1.pos x then
    let L := buildCands D p.1
    if hi : ∃ i, i < L.length ∧ varWord i = p.2 then
      evalCand hn p.1 (L.get ⟨hi.choose, hi.choose_spec.1⟩)
    else Ball G ⟨0, hn⟩ (-1)
  else Ball G ⟨0, hn⟩ (-1)

theorem scheme_pos {n t : Nat} (hn : 1 ≤ n) (ht : 1 ≤ t) (G : Graph n) (htw : TreewidthAtMost G t) :
    ∃ (comp : Sample n → Sample n × List Bool) (recon : Sample n × List Bool → VertexSet n),
      (∀ s, Realizable G s → Subsample s (comp s).1) ∧
      (∀ s, Realizable G s → sampleSize (comp s).1 ≤ 4 * t + 2 ∧
        ((comp s).2 = [] ∨
          (1 ≤ (elems (comp s).1.pos).length ∧
            sampleSize (comp s).1 = (elems (comp s).1.pos).length + (elems (comp s).1.neg).length ∧
            ∃ idx < boundFormulaComb t (elems (comp s).1.pos).length (elems (comp s).1.neg).length,
              (comp s).2 = varWord idx))) ∧
      (∀ s, Realizable G s → Realizes (recon (comp s)) s) ∧
      (∀ z, IsBall G (recon z)) := by
  classical
  obtain ⟨a, ⟨D0⟩⟩ := htw
  obtain ⟨a', D, hbin⟩ := binTD D0
  refine ⟨schemeComp hn ht D hbin, schemeRecon hn D, ?_, ?_, ?_, ?_⟩
  · intro s _; unfold schemeComp; split
    · rename_i h; exact (exists_good_cand hn ht D hbin s h.1 h.2).choose_spec.1
    · exact ⟨fun _ => False.elim, fun _ => False.elim⟩
  · intro s _; unfold schemeComp; split
    · rename_i h
      have hsp := (exists_good_cand hn ht D hbin s h.1 h.2).choose_spec
      let m := (exists_good_cand hn ht D hbin s h.1 h.2).choose
      obtain ⟨cd, hcd_mem, hcd_real⟩ := hsp.2.2.2
      have hlt : schemeFindIdx hn (buildCands D m) m s < (buildCands D m).length := by
        unfold schemeFindIdx
        cases hf : (buildCands D m).findIdx? (fun cd => decide (Realizes (evalCand hn m cd) s)) with
        | none =>
          have hfalse := List.findIdx?_eq_none_iff.mp hf cd hcd_mem
          rw [decide_eq_true hcd_real] at hfalse; exact Bool.noConfusion hfalse
        | some i => exact (List.findIdx?_eq_some_iff_findIdx_eq.mp hf).1
      exact ⟨hsp.2.1, Or.inr ⟨hsp.2.2.1, sampleSize_eq m, schemeFindIdx hn (buildCands D m) m s,
        Nat.lt_of_lt_of_le hlt (buildCands_len_le_comb D hbin m hsp.2.2.1), rfl⟩⟩
    · refine ⟨?_, Or.inl rfl⟩
      unfold sampleSize
      rw [show (fun _ : Fin n => False ∨ False) = fun _ => False from funext fun _ => propext ⟨fun h => h.elim id id, False.elim⟩, card_empty]
      omega
  · intro s hreal; unfold schemeComp schemeRecon
    by_cases hne : ∃ x, s.pos x
    · have hcond : Realizable G s ∧ ∃ x, s.pos x := ⟨hreal, hne⟩
      rw [dif_pos hcond]; dsimp only
      have hsp := (exists_good_cand hn ht D hbin s hreal hne).choose_spec
      let m := (exists_good_cand hn ht D hbin s hreal hne).choose
      have hm_ne : ∃ x, m.pos x := by
        cases hL : elems m.pos with
        | nil => have h1 := hsp.2.2.1; rw [hL] at h1; simp at h1
        | cons x _ => exact ⟨x, (mem_elems m.pos x).mp (by rw [hL]; exact List.mem_cons_self)⟩
      rw [dif_pos hm_ne]
      obtain ⟨cd, hcd_mem, hcd_real⟩ := hsp.2.2.2
      let L := buildCands D m
      cases hf : L.findIdx? (fun cd => decide (Realizes (evalCand hn m cd) s)) with
      | none =>
        have hfalse := List.findIdx?_eq_none_iff.mp hf cd hcd_mem
        rw [decide_eq_true hcd_real] at hfalse; exact Bool.noConfusion hfalse
      | some i =>
        have hidx_eq : schemeFindIdx hn L m s = i := by simp [schemeFindIdx, hf]
        have hi_lt : i < L.length := (List.findIdx?_eq_some_iff_findIdx_eq.mp hf).1
        have hi_ok : decide (Realizes (evalCand hn m (L.get ⟨i, hi_lt⟩)) s) = true :=
          (List.findIdx?_eq_some_iff_getElem.mp hf).2.1
        have hex_i : ∃ j, j < L.length ∧ varWord j = varWord (schemeFindIdx hn L m s) := ⟨i, hi_lt, by rw [hidx_eq]⟩
        rw [dif_pos hex_i]
        have huniq : hex_i.choose = i := varWord_inj (hex_i.choose_spec.2.trans (by rw [hidx_eq]))
        have hget_eq : L.get ⟨hex_i.choose, hex_i.choose_spec.1⟩ = L.get ⟨i, hi_lt⟩ := congrArg L.get (Fin.ext huniq)
        rw [hget_eq]; exact of_decide_eq_true hi_ok
    · have hcond : ¬ (Realizable G s ∧ ∃ x, s.pos x) := fun h => hne h.2
      rw [dif_neg hcond]; dsimp only
      have hne_e : ¬ ∃ x : Fin n, False := fun ⟨_, hf⟩ => hf
      rw [dif_neg hne_e]
      exact ⟨fun x hx => False.elim (hne ⟨x, hx⟩), fun _ _ hb => by have := hb.1; omega⟩
  · intro p; unfold schemeRecon; split
    · dsimp only; split; exact evalCand_isBall hn p.1 _; exact ⟨⟨0, hn⟩, -1, fun _ => Iff.rfl⟩
    · exact ⟨⟨0, hn⟩, -1, fun _ => Iff.rfl⟩
theorem proper_compression_asymptotic {n t : Nat} (hn : 1 ≤ n) (ht : 1 ≤ t) (G : Graph n) (htw : TreewidthAtMost G t) :
    HasProperCompression G (4 * t + 2 + Nat.log2 (maxStates t)) := by
  obtain ⟨comp, recon, hret, hsz, hcor, hprop⟩ := scheme_pos hn ht G htw
  refine ⟨4 * t + 2, Nat.log2 (maxStates t), Nat.le_refl _, ⟨{
    compress := comp, reconstruct := recon, retained := hret
    points_bound := fun s hr => (hsz s hr).1
    bits_bound := fun s hr => by
      rcases (hsz s hr).2 with hw | ⟨_, _, idx, hlt, hw⟩
      · rw [hw]; simp
      · rw [hw]
        have h1 : idx < maxStates t := Nat.lt_of_lt_of_le hlt boundFormulaComb_le_maxStates
        have h2 : maxStates t ≤ 2 ^ (Nat.log2 (maxStates t) + 1) - 1 := by
          have := @Nat.lt_log2_self (maxStates t); omega
        exact varWord_len (Nat.lt_of_lt_of_le h1 h2)
    correct := hcor, proper := hprop }⟩⟩

/-- Sharper uniform `6t + 5` separate-budget proper compression for ALL `t ≥ 0` (saving 1 bit over `6(t + 1)`). -/
theorem proper_compression_6t_plus_5 {n t : Nat} (hn : 1 ≤ n) (G : Graph n) (htw : TreewidthAtMost G t) :
    HasProperCompression G (6 * t + 5) := by
  cases t with
  | zero => obtain ⟨k, b, h, c⟩ := compress_t0 hn G htw; exact ⟨k, b, by omega, c⟩
  | succ t' =>
    have ht : 1 ≤ t' + 1 := Nat.succ_pos t'
    obtain ⟨comp, recon, hret, hsz, hcor, hprop⟩ := scheme_pos hn ht G htw
    refine ⟨4 * (t' + 1) + 2, 2 * (t' + 1) + 3, by omega, ⟨{
      compress := comp, reconstruct := recon, retained := hret
      points_bound := fun s hr => (hsz s hr).1
      bits_bound := fun s hr => by
        obtain ⟨h1, h2⟩ := hsz s hr
        rcases h2 with hw | ⟨hp1, hfeq, idx, hlt, hw⟩
        · rw [hw]; simp
        · rw [hw]; exact varWord_len (Nat.lt_of_lt_of_le hlt (boundFormulaComb_le_cap_sharp ht hp1 (hfeq ▸ h1)))
      correct := hcor, proper := hprop }⟩⟩

theorem proper_compression_6 {n t : Nat} (hn : 1 ≤ n) (G : Graph n) (htw : TreewidthAtMost G t) :
    HasProperCompression G (6 * (t + 1)) := by
  obtain ⟨k, b, h, c⟩ := proper_compression_6t_plus_5 hn G htw; exact ⟨k, b, by omega, c⟩

theorem graph_ball_compression_6 : Research.Question :=
  ⟨6, by decide, fun _ _ hn G htw => proper_compression_6 hn G htw⟩

structure CombinedProperCompression (n : Nat) (G : Graph n) (m : Nat) where
  compress : Sample n → Sample n × List Bool
  reconstruct : Sample n × List Bool → VertexSet n
  retained : ∀ s, Realizable G s → Subsample s (compress s).1
  total_bound : ∀ s, Realizable G s → sampleSize (compress s).1 + (compress s).2.length ≤ m
  correct : ∀ s, Realizable G s → Realizes (reconstruct (compress s)) s
  proper : ∀ z, IsBall G (reconstruct z)

def HasCombinedProperCompression {n : Nat} (G : Graph n) (m : Nat) : Prop :=
  Nonempty (CombinedProperCompression n G m)

/-- Sharper `4t + 2 + ⌊log₂(15t + 16)⌋` combined-budget proper compression for all `t ≥ 1`. -/
theorem combined_proper_compression_asymptotic_4t_sharp {n t : Nat} (hn : 1 ≤ n) (ht : 1 ≤ t)
    (G : Graph n) (htw : TreewidthAtMost G t) :
    HasCombinedProperCompression G (4 * t + 2 + Nat.log2 (15 * t + 16)) := by
  obtain ⟨comp, recon, hret, hsz, hcor, hprop⟩ := scheme_pos hn ht G htw
  refine ⟨{
    compress := comp, reconstruct := recon, retained := hret, correct := hcor, proper := hprop
    total_bound := fun s hr => by
      obtain ⟨h1, h2⟩ := hsz s hr
      rcases h2 with hw | ⟨hp1, hfeq, idx, hlt, hw⟩
      · rw [hw]; simp; omega
      · rw [hw, hfeq]
        have hF : (elems (comp s).1.pos).length + (elems (comp s).1.neg).length ≤ 4 * t + 2 := hfeq ▸ h1
        let p := (elems (comp s).1.pos).length; let neg := (elems (comp s).1.neg).length
        let F := p + neg; let L := Nat.log2 (15 * t + 16)
        change p + neg + (varWord idx).length ≤ 4 * t + 2 + L at *
        change idx < boundFormulaComb t p neg at hlt
        change F ≤ 4 * t + 2 at hF
        have h2F : 2 ^ F ≤ 2 ^ (4 * t + 2) := Nat.pow_le_pow_right (by omega) hF
        have hM : 15 * t + 16 < 2 ^ (L + 1) := Nat.lt_log2_self
        have hpm : 2 ^ F * boundFormulaComb t p neg ≤ (15 * t + 16) * 2 ^ (4 * t + 2) :=
          pow_mul_boundFormulaComb_sharp ht hp1 hF
        have ha : 2 ^ F * (idx + 2) ≤ 2 ^ F * boundFormulaComb t p neg + 2 ^ F := by
          simpa only [Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_left (2 ^ F) (show idx + 2 ≤ boundFormulaComb t p neg + 1 by omega)
        have hb : (15 * t + 16) * 2 ^ (4 * t + 2) + 2 ^ (4 * t + 2) ≤ 2 ^ (L + 1) * 2 ^ (4 * t + 2) := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hM
        have hc : 2 ^ (L + 1) * 2 ^ (4 * t + 2) = 2 ^ F * 2 ^ (4 * t + 2 + L - F + 1) := by
          rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        have hmul : 2 ^ F * (idx + 2) ≤ 2 ^ F * 2 ^ (4 * t + 2 + L - F + 1) := by
          rw [← hc]; exact Nat.le_trans ha (Nat.le_trans (Nat.add_le_add hpm h2F) hb)
        have hidx : idx + 2 ≤ 2 ^ ((4 * t + 2 + L - F) + 1) := Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos F)
        have hvw : (varWord idx).length ≤ 4 * t + 2 + L - F := varWord_len (by omega)
        change F + (varWord idx).length ≤ 4 * t + 2 + L; omega }⟩

theorem combined_proper_compression_asymptotic_4t {n t : Nat} (hn : 1 ≤ n) (ht : 1 ≤ t)
    (G : Graph n) (htw : TreewidthAtMost G t) :
    HasCombinedProperCompression G (4 * t + 2 + Nat.log2 (30 * t + 30)) := by
  obtain ⟨C⟩ := combined_proper_compression_asymptotic_4t_sharp hn ht G htw
  have hpow : 2 ^ Nat.log2 (15 * t + 16) ≤ 15 * t + 16 :=
    Nat.not_lt.mp fun h => Nat.lt_irrefl _ ((Nat.log2_lt (by omega)).mpr h)
  have hlog : Nat.log2 (15 * t + 16) ≤ Nat.log2 (30 * t + 30) :=
    (Nat.le_log2 (by omega)).mpr (Nat.le_trans hpow (by omega))
  exact ⟨{ compress := C.compress, reconstruct := C.reconstruct, retained := C.retained, total_bound := fun s hr => Nat.le_trans (C.total_bound s hr) (by omega), correct := C.correct, proper := C.proper }⟩

theorem combined_proper_compression_5_all {n t : Nat} (hn : 1 ≤ n)
    (G : Graph n) (htw : TreewidthAtMost G t) :
    HasCombinedProperCompression G (5 * (t + 1)) := by
  cases t with
  | zero =>
    obtain ⟨k, b, _, ⟨C⟩⟩ := compress_t0 hn G htw
    exact ⟨{ compress := C.compress, reconstruct := C.reconstruct, retained := C.retained, total_bound := fun s hr => by { have := C.points_bound s hr; have := C.bits_bound s hr; omega }, correct := C.correct, proper := C.proper }⟩
  | succ t' =>
    obtain ⟨C⟩ := combined_proper_compression_asymptotic_4t_sharp hn (Nat.succ_pos t') G htw
    have hlt_pow : ∀ k, 1 ≤ k → 15 * k + 16 < 2 ^ (k + 4) := fun k hk => by
      induction hk with
      | refl => decide
      | @step m hm ih =>
        rw [show m + 1 + 4 = (m + 4) + 1 by omega, Nat.pow_succ]; omega
    have hlog : Nat.log2 (15 * t'.succ + 16) < t'.succ + 4 :=
      (Nat.log2_lt (by omega)).mpr (hlt_pow t'.succ (Nat.succ_pos t'))
    exact ⟨{ compress := C.compress, reconstruct := C.reconstruct, retained := C.retained, total_bound := fun s hr => Nat.le_trans (C.total_bound s hr) (by omega), correct := C.correct, proper := C.proper }⟩

/-- Exact tightness at `t = 0`: no nonempty graph has combined-budget `0` proper ball compression. -/
theorem no_combined_proper_compression_zero :
    ∃ (n : Nat) (G : Graph n), 1 ≤ n ∧ TreewidthAtMost G 0 ∧ ¬ HasCombinedProperCompression G 0 := by
  let G1 : Graph 1 := ⟨fun _ _ => False, fun _ _ h => h, fun _ h => h⟩
  have htw : TreewidthAtMost G1 0 := ⟨1, ⟨{
    forest := ⟨fun _ => none, fun _ => 0, fun _ => Nat.zero_lt_one, fun _ _ => rfl, fun _ _ h => by cases h⟩
    root := ⟨0, by decide⟩
    root_unique := fun v => ⟨fun _ => Fin.ext (by omega), fun _ => rfl⟩
    bags := fun _ _ => True
    vertex_covered := fun _ => ⟨⟨0, by decide⟩, trivial⟩
    edge_covered := fun _ _ h => False.elim h
    width_bound := fun _ => by
      have : (fun _ : Fin 1 => True) = fun v => v = ⟨0, by decide⟩ := funext fun v => propext ⟨fun _ => Fin.ext (by omega), fun _ => trivial⟩
      rw [this, card_singleton]; decide
    occurrences_connected := fun _ u v _ _ => ⟨0, Fin.ext (by omega)⟩ }⟩⟩
  refine ⟨1, G1, Nat.le_refl 1, htw, fun ⟨C⟩ => ?_⟩
  let v0 : Fin 1 := ⟨0, by decide⟩
  let sPos : Sample 1 := ⟨fun v => v = v0, fun _ => False, fun _ ⟨_, h⟩ => h⟩
  let sNeg : Sample 1 := ⟨fun _ => False, fun v => v = v0, fun _ ⟨h, _⟩ => h⟩
  have hrP : Realizable G1 sPos := ⟨Ball G1 v0 0, ⟨v0, 0, fun _ => Iff.rfl⟩,
    ⟨fun v hv => hv ▸ ⟨Int.le_refl 0, rfl⟩, fun _ => False.elim⟩⟩
  have hrN : Realizable G1 sNeg := ⟨Ball G1 v0 (-1), ⟨v0, -1, fun _ => Iff.rfl⟩,
    ⟨fun _ => False.elim, fun _ _ hb => by have := hb.1; omega⟩⟩
  have hempty : ∀ s, Realizable G1 s → C.compress s = (⟨fun _ => False, fun _ => False, fun _ ⟨h, _⟩ => h⟩, []) :=
    fun s hr => by
      have hb := C.total_bound s hr
      rw [sampleSize_eq] at hb
      have hpos0 : (elems (C.compress s).1.pos).length = 0 := by omega
      have hneg0 : (elems (C.compress s).1.neg).length = 0 := by omega
      have hbit0 : (C.compress s).2 = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hpF : (C.compress s).1.pos = fun _ => False := funext fun x => propext
        ⟨(fun hx => by
          have hm := (mem_elems _ x).mpr hx
          cases hL : elems (C.compress s).1.pos with
          | nil => rw [hL] at hm; cases hm
          | cons _ _ => rw [hL] at hpos0; cases hpos0), False.elim⟩
      have hnF : (C.compress s).1.neg = fun _ => False := funext fun x => propext
        ⟨(fun hx => by
          have hm := (mem_elems _ x).mpr hx
          cases hL : elems (C.compress s).1.neg with
          | nil => rw [hL] at hm; cases hm
          | cons _ _ => rw [hL] at hneg0; cases hneg0), False.elim⟩
      cases hc : C.compress s with
      | mk sm bs =>
        rw [hc] at hpF hnF hbit0; dsimp only at hpF hnF hbit0
        cases sm; subst hpF hnF hbit0; rfl
  have hcP := C.correct sPos hrP; have hcN := C.correct sNeg hrN
  rw [hempty sPos hrP] at hcP; rw [hempty sNeg hrN] at hcN
  exact hcN.2 v0 rfl (hcP.1 v0 rfl)

theorem no_proper_compression_zero :
    ∃ (n : Nat) (G : Graph n), 1 ≤ n ∧ TreewidthAtMost G 0 ∧ ¬ HasProperCompression G 0 := by
  obtain ⟨n, G, hn, htw, hno⟩ := no_combined_proper_compression_zero
  exact ⟨n, G, hn, htw, fun ⟨k, b, hkb, ⟨C⟩⟩ => hno ⟨{
    compress := C.compress, reconstruct := C.reconstruct, retained := C.retained
    total_bound := fun s hr => by have := C.points_bound s hr; have := C.bits_bound s hr; omega
    correct := C.correct, proper := C.proper }⟩⟩

private def tdAncList {n t : Nat} (F : ForestWitness n t) : Nat → Fin n → List (Fin n)
  | 0, i => [i]
  | d + 1, i => match F.parent i with | none => [i] | some p => i :: tdAncList F d p

/-- Structural embedding `tw(G) ≤ td(G) - 1` from `TreedepthAtMost` to `TreewidthAtMost`. -/
theorem treedepth_to_treewidth {n t : Nat} (_hn : 1 ≤ n) (ht : 1 ≤ t) {G : Graph n}
    (htd : TreedepthAtMost G t) : TreewidthAtMost G (t - 1) := by
  classical
  obtain ⟨F, hcov⟩ := htd
  have hsd : ∀ {u v}, StrictAncestor F u v → F.depth u < F.depth v := fun h => by
    induction h with | parent hp => have := F.parent_depth _ _ hp; omega | trans _ _ h1 h2 => omega
  have hsp : ∀ {u v p}, StrictAncestor F u v → F.parent v = some p → u = p ∨ StrictAncestor F u p := by
    intro u v p h; induction h generalizing p with
    | @parent x y hxy =>
      intro hp; dsimp [ParentStep] at hxy; rw [hp] at hxy; exact Or.inl (Option.some.inj hxy.symm)
    | @trans x y z hxy hyz _ ih2 =>
      intro hp; exact (ih2 hp).elim (fun e => Or.inr (e ▸ hxy)) (fun hzp => Or.inr (StrictAncestor.trans hxy hzp))
  let ancBag (i : Fin n) : VertexSet n := fun u => u = i ∨ StrictAncestor F u i
  have hanc_spec : ∀ d (i : Fin n), F.depth i = d →
      (tdAncList F d i).length = d + 1 ∧ (tdAncList F d i).Nodup ∧ ∀ u, u ∈ tdAncList F d i ↔ ancBag i u := by
    intro d; induction d with
    | zero =>
      intro i _; refine ⟨rfl, by simp [tdAncList], fun u => ?_⟩
      simp only [tdAncList, List.mem_singleton, ancBag]
      exact ⟨Or.inl, fun h => h.elim id fun hs => False.elim (by have := hsd hs; omega)⟩
    | succ d ih =>
      intro i hi
      cases hp : F.parent i with
      | none => have := F.root_depth i hp; omega
      | some p =>
        have hpd : F.depth p = d := by have := F.parent_depth p i hp; omega
        obtain ⟨hlen, hnd, hmem⟩ := ih p hpd
        have hni : i ∉ tdAncList F d p := fun hm => by
          rcases (hmem i).mp hm with rfl | hs; omega; have := hsd hs; omega
        simp only [tdAncList, hp]
        refine ⟨by simp [hlen], List.nodup_cons.mpr ⟨hni, hnd⟩, fun u => ?_⟩
        simp only [List.mem_cons, hmem, ancBag]
        exact ⟨fun h => h.elim Or.inl fun hp' => Or.inr (hp'.elim
            (fun e => e ▸ StrictAncestor.parent hp) (fun hs => StrictAncestor.trans hs (StrictAncestor.parent hp))),
          fun h => h.elim Or.inl fun hs => Or.inr (hsp hs hp)⟩
  have hbag_card : ∀ i : Fin n, setCard (ancBag i) = F.depth i + 1 := fun i => by
    obtain ⟨hlen, hnd, hmem⟩ := hanc_spec (F.depth i) i rfl
    rw [setCard_eq]
    exact Nat.le_antisymm
      (Nat.le_trans (nodup_sub_len (nodup_elems _) fun u hu => (hmem u).mpr ((mem_elems _ u).mp hu)) (by rw [hlen]; exact Nat.le_refl _))
      (by rw [← hlen]; exact nodup_sub_len hnd fun u hu => (mem_elems _ u).mpr ((hmem u).mp hu))
  have hdep_lt_n : ∀ i : Fin n, F.depth i < n := fun i => by
    obtain ⟨hlen, hnd, _⟩ := hanc_spec (F.depth i) i rfl
    have hle := nodup_sub_len hnd (ys := List.finRange n) (fun u _ => List.mem_finRange u)
    rw [hlen, List.length_finRange] at hle; omega
  let root : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  let emb (i : Fin n) : Fin (n + 1) := ⟨i.1, Nat.lt_succ_of_lt i.2⟩
  let parFn (v : Fin (n + 1)) : Option (Fin (n + 1)) :=
    if h : v.1 < n then match F.parent ⟨v.1, h⟩ with | none => some root | some p => some (emb p) else none
  let depFn (v : Fin (n + 1)) : Nat := if h : v.1 < n then F.depth ⟨v.1, h⟩ + 1 else 0
  let FW : ForestWitness (n + 1) (n + 1) := {
    parent := parFn, depth := depFn
    depth_lt := fun v => by dsimp only [depFn]; split; { rename_i h; have := hdep_lt_n ⟨v.1, h⟩; omega }; omega
    root_depth := fun v hv => by
      dsimp only [parFn] at hv; dsimp only [depFn]; split at hv
      · split at hv <;> simp at hv
      · rename_i hn; rw [dif_neg hn]
    parent_depth := fun u v huv => by
      dsimp only [parFn] at huv; dsimp only [depFn]; split at huv
      · rename_i hv; rw [dif_pos hv]
        cases hp : F.parent ⟨v.1, hv⟩ with
        | none =>
          rw [hp] at huv; cases Option.some.inj huv.symm
          rw [dif_neg (Nat.lt_irrefl n)]; have := F.root_depth ⟨v.1, hv⟩ hp; omega
        | some p =>
          rw [hp] at huv; cases Option.some.inj huv.symm
          have hp_lt : (emb p).1 < n := p.2
          rw [dif_pos hp_lt]
          have heq_p : (⟨(emb p).1, hp_lt⟩ : Fin n) = p := Fin.ext rfl
          rw [heq_p]; have := F.parent_depth p ⟨v.1, hv⟩ hp; omega
      · simp at huv }
  let bagsFn (v : Fin (n + 1)) : VertexSet n := if h : v.1 < n then ancBag ⟨v.1, h⟩ else fun _ => False
  refine ⟨n + 1, ⟨{
    forest := FW, root := root
    root_unique := fun v => by
      dsimp only [FW, parFn]; constructor
      · intro hv; split at hv; { split at hv <;> simp at hv }; { rename_i hn; exact Fin.ext (by have := v.2; dsimp [root]; omega) }
      · intro hv; subst hv; rw [dif_neg (Nat.lt_irrefl n)]
    bags := bagsFn
    vertex_covered := fun x => ⟨emb x, by dsimp only [bagsFn, emb]; rw [dif_pos x.2]; exact Or.inl rfl⟩
    edge_covered := fun x y hxy => (hcov x y hxy).elim
      (fun hs => ⟨emb y, by dsimp only [bagsFn, emb]; rw [dif_pos y.2]; exact ⟨Or.inr hs, Or.inl rfl⟩⟩)
      (fun hs => ⟨emb x, by dsimp only [bagsFn, emb]; rw [dif_pos x.2]; exact ⟨Or.inl rfl, Or.inr hs⟩⟩)
    width_bound := fun v => by
      dsimp only [bagsFn]; split
      · rename_i hv; have := hbag_card ⟨v.1, hv⟩; have := F.depth_lt ⟨v.1, hv⟩; omega
      · rw [card_empty]; omega
    occurrences_connected := fun x u v hu hv => by
      let Gx : Graph (n + 1) := Graph.mk
        (fun x' y' => (ParentStep FW x' y' ∨ ParentStep FW y' x') ∧ bagsFn x' x ∧ bagsFn y' x)
        (fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩)
        (fun i h => by rcases h.1 with hp | hp <;> { have := FW.parent_depth i i hp; omega })
      have hto_x : ∀ d (i : Fin n), F.depth i = d → ancBag i x → ∃ r, Within Gx r (emb i) (emb x) := by
        intro d; induction d with
        | zero => intro i hi hxi; exact hxi.elim (fun e => ⟨0, e ▸ rfl⟩) fun hs => False.elim (by have := hsd hs; omega)
        | succ d ih =>
          intro i hi hxi; rcases hxi with rfl | hs; exact ⟨0, rfl⟩
          cases hp : F.parent i with
          | none => have := F.root_depth i hp; omega
          | some p =>
            have hxp : ancBag p x := hsp hs hp
            obtain ⟨r, hr⟩ := ih p (by have := F.parent_depth p i hp; omega) hxp
            have hstep : ParentStep FW (emb p) (emb i) := by dsimp only [ParentStep, FW, parFn, emb]; rw [dif_pos i.2, hp]
            exact ⟨r + 1, Or.inr ⟨emb p, ⟨Or.inr hstep,
              by dsimp only [bagsFn, emb]; rw [dif_pos i.2]; exact Or.inr hs,
              by dsimp only [bagsFn, emb]; rw [dif_pos p.2]; exact hxp⟩, hr⟩⟩
      have hu_lt : u.1 < n := Classical.byContradiction fun hn' => by dsimp only [bagsFn] at hu; rw [dif_neg hn'] at hu; exact hu
      have hv_lt : v.1 < n := Classical.byContradiction fun hn' => by dsimp only [bagsFn] at hv; rw [dif_neg hn'] at hv; exact hv
      obtain ⟨r1, hr1⟩ := hto_x _ ⟨u.1, hu_lt⟩ rfl (by dsimp only [bagsFn] at hu; rwa [dif_pos hu_lt] at hu)
      obtain ⟨r2, hr2⟩ := hto_x _ ⟨v.1, hv_lt⟩ rfl (by dsimp only [bagsFn] at hv; rwa [dif_pos hv_lt] at hv)
      rw [show emb ⟨u.1, hu_lt⟩ = u from Fin.ext rfl] at hr1
      rw [show emb ⟨v.1, hv_lt⟩ = v from Fin.ext rfl] at hr2
      exact ⟨r1 + r2, within_trans hr1 (within_symm hr2)⟩ }⟩⟩

/-- Sharper `6t - 1` separate-budget proper compression on treedepth-`t` graphs (`t ≥ 1`). -/
theorem treedepth_proper_compression_6t_minus_1 {n t : Nat} (hn : 1 ≤ n) (ht : 1 ≤ t)
    (G : Graph n) (htd : TreedepthAtMost G t) : HasProperCompression G (6 * t - 1) := by
  obtain ⟨k, b, hkb, hc⟩ := proper_compression_6t_plus_5 hn G (treedepth_to_treewidth hn ht htd)
  exact ⟨k, b, by omega, hc⟩

/-- Sharper `5t` combined-budget proper compression on treedepth-`t` graphs (`t ≥ 1`). -/
theorem treedepth_combined_proper_compression_5t {n t : Nat} (hn : 1 ≤ n) (ht : 1 ≤ t)
    (G : Graph n) (htd : TreedepthAtMost G t) : HasCombinedProperCompression G (5 * t) := by
  obtain ⟨C⟩ := combined_proper_compression_5_all hn G (treedepth_to_treewidth hn ht htd)
  exact ⟨{ compress := C.compress, reconstruct := C.reconstruct, retained := C.retained, total_bound := fun s hr => Nat.le_trans (C.total_bound s hr) (by omega), correct := C.correct, proper := C.proper }⟩

/-- Resolution of `Research.LinearTreedepthCompressionConjecture` from `Definitions.lean`. -/
theorem linear_treedepth_compression_6 : Research.LinearTreedepthCompressionConjecture :=
  ⟨6, by decide, fun _ t hn G htd => by
    cases t with
    | zero => obtain ⟨F, _⟩ := htd; exact False.elim (Nat.not_lt_zero _ (F.depth_lt ⟨0, hn⟩))
    | succ t' =>
      obtain ⟨k, b, hkb, hc⟩ := treedepth_proper_compression_6t_minus_1 hn (Nat.succ_pos t') G htd
      exact ⟨k, b, by omega, hc⟩⟩

end Research.Compact.Sharp6
