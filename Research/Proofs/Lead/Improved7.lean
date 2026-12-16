import Research.Proofs.Lead.PathAdhesion
import Research.Proofs.Lead.Improved8
import Research.Proofs.Lead.LowerBound

namespace Research.Compact.Improved7
open Lead A0031 A0031.Sweep Nested UniqueHit Tree2t Forest1 PathAdhesion Improved8 LowerBound

/-!
# Round-2 Ball Sample Compression Improvements (`K = 7`, `4t + 2` Points, and `< 3.06 t` Improper Separation)

Building on the 3-tier Tree-Path Adhesion Decomposition (`PathAdhesion.lean`), this module
establishes three families of results:

1. **Tight-Radius Active Witness Reduction & Uniform `K = 7` (`Research.Question`)**:
   Shrinking the true radius to `r₀ = max_{z ∈ O} (dist G c z + minLvl S U z - 1) ≤ r`
   eliminates the negative witness on the critical active wall vertex `z* ∈ O` via the
   decoder-checkable predicate `TightAt`, lowering the proper point budget to **`4t + 2`**
   for every `t ≥ 1` (5 points strictly below Bourneuf et al.'s `4t + 7` ordered *array*
   bound) and dropping the uniform constant in `Research.Question` from **`K = 8` to `K = 7`**
   across all `t ≥ 0` (`graph_ball_compression_7 : Research.Question`).

2. **Earlier `6(t + 1)` Proper Regime (`t ≥ 11`, down from `t ≥ 19`)**:
   Using the parameter-free bridge tier (`mBridgePath = {0, 2, 1}`), the `6(t + 1)` proper
   compression threshold drops from `t ≥ 19` down to `t ≥ 11` (`proper_compression_6_ge_11`),
   and the asymptotic proper bound tightens from `(4 + (2/3)log₂ 3)(t + 1) + O(log t)` to
   `(4 + (2/3)log₂ 3)t + O(log t)` (`proper_compression_asymptotic_2t`).

3. **Breaking the `4`-Barrier via Improper vs. Proper Separation (`SampleCompression`)**:
   Applying `locate_path_2t` to `s.pos` *alone* (`m.neg = ∅`, zero negative witnesses) and
   reconstructing `core(Γ, O, U)` directly yields an ordinary labeled sample compression
   scheme (`SampleCompression n G (2 * t + 3) b`) of total size
   `(2 + (2/3)log₂ 3)t + O(log t) ≈ 3.0566 t + O(log t)` (`≤ 6(t + 1)` for all `t ≥ 0`,
   `≤ 5(t + 1)` for `t ≥ 3`, and `≤ 4(t + 1)` for `t ≥ 10`), isolating *properness*
   (`IsBall G`) as the sole structural source of negative witnesses.
-/

section HelpersAndCanonicalOrder

/-- Strict-argument balanced product (`match` forces WHNF reduction of `cap - cap / (o + 1)`
    at every step, avoiding `2^o` call-by-name thunk duplication in `leanchecker`). -/
def fastBalProd : Nat → Nat → Nat
  | _, 0 => 1
  | cap, o + 1 =>
    match cap - cap / (o + 1) with
    | 0 => (cap / (o + 1)) * fastBalProd 0 o
    | r + 1 => (cap / (o + 1)) * fastBalProd (r + 1) o

theorem balProd_eq_fastBalProd : ∀ (cap o : Nat), balProd cap o = fastBalProd cap o
  | _, 0 => rfl
  | cap, o + 1 => by
    dsimp [balProd, fastBalProd]
    cases cap - cap / (o + 1) <;> simp [balProd_eq_fastBalProd _ o]

private theorem mul_pair_rearrange (a b c d : Nat) : (a * b) * (c * d) = (a * c) * (b * d) := by
  calc
    (a * b) * (c * d) = a * (b * (c * d)) := Nat.mul_assoc a b (c * d)
    _ = a * ((b * c) * d) := by rw [← Nat.mul_assoc b c d]
    _ = a * ((c * b) * d) := by rw [Nat.mul_comm b c]
    _ = a * (c * (b * d)) := by rw [Nat.mul_assoc c b d]
    _ = (a * c) * (b * d) := (Nat.mul_assoc a c (b * d)).symm

private inductive IncListFin {n : Nat} : List (Fin n) → Prop where
  | nil : IncListFin []
  | cons {a : Fin n} {as : List (Fin n)} :
      (∀ x ∈ as, a.val < x.val) → IncListFin as → IncListFin (a :: as)

private theorem incListFin_nodup {n : Nat} :
    ∀ {xs : List (Fin n)}, IncListFin xs → xs.Nodup
  | [], .nil => List.nodup_nil
  | _ :: _, .cons hlt htail =>
    List.nodup_cons.mpr ⟨fun hm => Nat.lt_irrefl _ (hlt _ hm), incListFin_nodup htail⟩

private theorem incListFin_filter {n : Nat} (pred : Fin n → Bool) :
    ∀ {xs : List (Fin n)}, IncListFin xs → IncListFin (xs.filter pred)
  | [], .nil => .nil
  | a :: as, .cons hlt htail => by
    by_cases hp : pred a
    · simp only [List.filter_cons, hp, ↓reduceIte]
      exact .cons (fun x hx => hlt x (List.mem_filter.mp hx).1) (incListFin_filter pred htail)
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
      exact incListFin_filter pred htail

private theorem incListFin_map_succ {m : Nat} :
    ∀ {xs : List (Fin m)}, IncListFin xs → IncListFin (xs.map Fin.succ)
  | [], .nil => .nil
  | _ :: _, .cons hlt htail => by
    rw [List.map_cons]
    refine .cons ?_ (incListFin_map_succ htail)
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := hlt y hy
    simp; omega

private theorem incListFin_finRange : ∀ (n : Nat), IncListFin (List.finRange n)
  | 0 => .nil
  | m + 1 => by
    rw [List.finRange_succ]
    refine .cons ?_ (incListFin_map_succ (incListFin_finRange m))
    intro x hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    simp

private theorem incListFin_eq_of_mem_iff {n : Nat} :
    ∀ {xs ys : List (Fin n)}, IncListFin xs → IncListFin ys →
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
        · have l1 := hb a ha_bs; have l2 := ha b hb_as; omega
    subst hab
    congr 1
    apply incListFin_eq_of_mem_iff hta htb
    intro v
    constructor
    · intro hv
      have hne : v ≠ a := by have := ha v hv; intro e; subst e; omega
      exact (List.mem_cons.mp ((hiff v).mp (List.mem_cons_of_mem a hv))).resolve_left hne
    · intro hv
      have hne : v ≠ a := by have := hb v hv; intro e; subst e; omega
      exact (List.mem_cons.mp ((hiff v).mpr (List.mem_cons_of_mem a hv))).resolve_left hne

private theorem incListFin_pathSpec {n t : Nat} {sp : PathCutSpec n t} (hord : sp.Ordered) :
    IncListFin sp.verts := by
  have one (x : Fin n) : IncListFin [x] := .cons (by simp) .nil
  have two {x y : Fin n} (h : x.val < y.val) : IncListFin [x, y] :=
    .cons (by intro v hv; simp at hv; subst hv; exact h) (.cons (by simp) .nil)
  have three {x y z : Fin n} (h : x.val < y.val ∧ y.val < z.val) : IncListFin [x, y, z] := by
    refine .cons ?_ (.cons ?_ (.cons (by simp) .nil))
    · intro v hv; simp at hv; rcases hv with rfl | rfl
      · exact h.1
      · exact Nat.lt_trans h.1 h.2
    · intro v hv; simp at hv; subst hv; exact h.2
  cases sp with
  | oneFullTrim x _ | oneBag x => exact one x
  | twoTopTrim _ _ _ | twoLo0OnlyLo _ _ _ | twoLo0OnlyHi _ _ _
  | twoLo1OnlyLo _ _ _ | twoLo1OnlyHi _ _ _ | twoTopBagLo _ _
  | twoLo0BagHi _ _ | twoLo1BagHi _ _ | twoLo0Bridge _ _ | twoLo1Bridge _ _ =>
    exact two hord
  | threeOnlyLo _ _ _ _ | threeOnlyHi _ _ _ _ | threeBagLo _ _ _
  | threeBagHi _ _ _ | threeBridge _ _ _ =>
    exact three hord

theorem nodup_path_verts {n t : Nat} {sp : PathCutSpec n t} (hord : sp.Ordered) :
    sp.verts.Nodup :=
  incListFin_nodup (incListFin_pathSpec hord)

theorem canonSet_path_verts {n t : Nat} {sp : PathCutSpec n t} (hord : sp.Ordered)
    {P N : List (Fin n)} (hsub : ∀ v ∈ sp.verts, v ∈ P ∨ v ∈ N) :
    canonSet (P.filter (fun v => decide (v ∈ sp.verts)))
             (N.filter (fun v => decide (v ∈ sp.verts))) = sp.verts := by
  dsimp [canonSet]
  apply incListFin_eq_of_mem_iff (incListFin_filter _ (incListFin_finRange n))
    (incListFin_pathSpec hord)
  intro v
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro (⟨_, hv⟩ | ⟨_, hv⟩) <;> exact hv
  · intro hv
    rcases hsub v hv with hp | hn
    · exact Or.inl ⟨hp, hv⟩
    · exact Or.inr ⟨hn, hv⟩

theorem mem_choices_length {α : Type} :
    ∀ {Ls : List (List α)} {xs : List α}, xs ∈ choices Ls → xs.length = Ls.length
  | [], xs, h => by simp [choices] at h; subst h; rfl
  | L :: Ls, xs, h => by
    simp only [choices, List.mem_flatMap, List.mem_map] at h
    obtain ⟨_, _, ys, hys, rfl⟩ := h
    simp [mem_choices_length hys]

def argmaxList {α : Type} (ρ : α → Nat) : α → List α → α
  | best, [] => best
  | best, x :: xs => if ρ best < ρ x then argmaxList ρ x xs else argmaxList ρ best xs

theorem argmaxList_spec {α : Type} (ρ : α → Nat) :
    ∀ (best : α) (xs : List α),
      (argmaxList ρ best xs = best ∨ argmaxList ρ best xs ∈ xs) ∧
      ρ best ≤ ρ (argmaxList ρ best xs) ∧
      ∀ y ∈ xs, ρ y ≤ ρ (argmaxList ρ best xs)
  | best, [] => ⟨Or.inl rfl, Nat.le_refl _, fun _ h => nomatch h⟩
  | best, x :: xs => by
    dsimp [argmaxList]
    by_cases hlt : ρ best < ρ x
    · rw [if_pos hlt]
      obtain ⟨hmem, hle_x, hall⟩ := argmaxList_spec ρ x xs
      refine ⟨?_, by omega, ?_⟩
      · rcases hmem with heq | hm
        · rw [heq]; exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem x hm)
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hys
        · exact hle_x
        · exact hall y hys
    · rw [if_neg hlt]
      obtain ⟨hmem, hle_b, hall⟩ := argmaxList_spec ρ best xs
      refine ⟨?_, hle_b, ?_⟩
      · rcases hmem with heq | hm
        · exact Or.inl heq
        · exact Or.inr (List.mem_cons_of_mem x hm)
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hys
        · omega
        · exact hall y hys

private def blankSample (n : Nat) : Sample n :=
  ⟨fun _ => False, fun _ => False, fun _ h => h.1⟩

/-- Fiber decoder theorem for general (not necessarily proper) `SampleCompression`. -/
theorem of_fibers_improper {n : Nat} {G : Graph n} {I : Type}
    (msg : I → Msg n) (out : I → VertexSet n) {k b : Nat}
    (supply : ∀ s, Realizable G s → (∃ x, s.pos x) → ∃ i,
      (∃ x, supp (msg i).1 x) ∧ Subsample s (msg i).1 ∧ sampleSize (msg i).1 ≤ k ∧
      (msg i).2.length ≤ b ∧ ∀ j, msg j = msg i → Realizes (out j) s) :
    Nonempty (SampleCompression n G k b) := by
  classical
  let D (m : Msg n) : VertexSet n :=
    if e : (∃ x, supp m.1 x) ∧ ∃ i, msg i = m then out e.2.choose else fun _ => False
  have get (s : Sample n) (hs : Realizable G s) : ∃ m : Msg n,
      Subsample s m.1 ∧ sampleSize m.1 ≤ k ∧ m.2.length ≤ b ∧ Realizes (D m) s := by
    by_cases hp : ∃ x, s.pos x
    · obtain ⟨i, ne, ret, pt, bi, all⟩ := supply s hs hp
      refine ⟨msg i, ret, pt, bi, ?_⟩
      have e : (∃ x, supp (msg i).1 x) ∧ ∃ j, msg j = msg i := ⟨ne, i, rfl⟩
      simpa only [D, dif_pos e] using all e.2.choose e.2.choose_spec
    · refine ⟨(blankSample n, []), ⟨fun _ h => h.elim, fun _ h => h.elim⟩, ?_, Nat.zero_le _, ?_⟩
      · exact Nat.le_trans (card_cover _ [] (fun _ h => h.elim False.elim False.elim)) (Nat.zero_le k)
      · have no : ¬ ∃ x, supp (blankSample n) x := by simp [supp, blankSample]
        simp only [D, no, false_and, dif_neg, not_false_eq_true]
        exact ⟨fun x hx => (hp ⟨x, hx⟩).elim, fun _ _ h => h⟩
  let C (s : Sample n) := if h : Realizable G s then (get s h).choose else (blankSample n, [])
  have ok (s : Sample n) (h : Realizable G s) :
      Subsample s (C s).1 ∧ sampleSize (C s).1 ≤ k ∧ (C s).2.length ≤ b ∧ Realizes (D (C s)) s := by
    simpa only [C, dif_pos h] using (get s h).choose_spec
  exact ⟨⟨C, D, fun s h => (ok s h).1, fun s h => (ok s h).2.1,
                fun s h => (ok s h).2.2.1, fun s h => (ok s h).2.2.2⟩⟩

end HelpersAndCanonicalOrder

section TightActiveWitnessGeometry

/-- Enhanced `positive_fibers` exporting reachability and tight per-gate radius slack
    `dist G c z + (minLvl S U z - 1) ≤ r.toNat` for every active gate `z ∈ O`. -/
theorem positive_fibers_tight {n : Nat} {G : Graph n} {S : Cut G} {s : Sample n}
    {c : Fin n} {r : Int}
    (hb : Realizes (Ball G c r) s) (hl : S.left c) (hr : Subset s.pos S.right) :
    ∃ (O : VertexSet n) (f : Fin n → Fin n) (O_list : List (Fin n)),
      let U : VertexSet n := fun x => ∃ w, O w ∧ f w = x
      Subset O S.wall ∧
      (∀ w, O w → s.pos (f w)) ∧
      Subset s.pos (core S O U) ∧
      Subset (core S O U) (Ball G c r) ∧
      (elems U).length ≤ setCard S.wall ∧
      (O = fun z => z ∈ O_list) ∧
      O_list ∈ choices (hitFibers S U) ∧
      (∀ w, O w →
        0 < minLvl S U w ∧
        level S w (minLvl S U w) (f w) ∧
        (∃ i, Within G i c w) ∧
        dist G c w + (minLvl S U w - 1) ≤ r.toNat) := by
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
  have minLvl_eq (w : Fin n) (h : O w) : minLvl S U w = v w := by
    have hreach : Reach S U w := ⟨v w, f w, ⟨w, h, rfl⟩, own w h⟩
    let ml := (nat_least hreach).choose
    have hchoose : (∃ y, U y ∧ level S w ml y) ∧ ∀ k, (∃ y, U y ∧ level S w k y) → ml ≤ k :=
      (nat_least hreach).choose_spec
    have hml : minLvl S U w = ml := by simp [minLvl, hreach, ml]
    rw [hml]
    apply Nat.le_antisymm
    · exact hchoose.2 (v w) ⟨f w, ⟨w, h, rfl⟩, own w h⟩
    · obtain ⟨y, ⟨w', hw', rfl⟩, hy⟩ := hchoose.1
      have m := (spec w' hw').2 w ml hy
      by_cases e : w = w'
      · subst e; simp at m; exact m
      · simp [e] at m; omega
  have uhit (w : Fin n) (h : O w) : UniqueHit S U (f w) w := by
    have hreach : Reach S U w := ⟨v w, f w, ⟨w, h, rfl⟩, own w h⟩
    have hmin_eq := minLvl_eq w h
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
  refine ⟨O, f, O_list, fun w h => (own w h).1, fun w h => (spec w h).1, ?_, ?_,
          hU_card, hO_eq, hO_mem, ?_⟩
  · intro x hx
    obtain ⟨j, hit⟩ := cov _ hx
    refine ⟨j, hit.2.1, ?_⟩
    rintro k _ ⟨w, act, rfl⟩ seen
    have m := (spec w act).2 j k seen
    have hle : v j ≤ k := by split at m <;> omega
    exact ⟨hit.1, Nat.lt_of_lt_of_le hit.2.1 hle, within_mono hit.2.2 (Nat.sub_le_sub_right hle 1)⟩
  · rintro x ⟨w, act, all⟩
    have ⟨_, _, path⟩ := all _ _ ⟨w, act, rfl⟩ (own w act)
    have e : v w ≤ if Within G r.toNat c w then r.toNat - dist G c w + 1 else 0 := le w
    split at e
    next z =>
      have ds := dist_spec ⟨_, z⟩
      have := ds.2 _ z
      exact ⟨(hb.1 _ (spec w act).1).1, within_mono (within_join ds.1 path) (by omega)⟩
    next => omega
  · intro w hw
    have hm : minLvl S U w = v w := minLvl_eq w hw
    have hw_pos : 0 < v w := hw
    have e : v w ≤ if Within G r.toNat c w then r.toNat - dist G c w + 1 else 0 := le w
    split at e
    next hreach_c =>
      have hds := (dist_spec ⟨r.toNat, hreach_c⟩).2 r.toNat hreach_c
      rw [hm]
      exact ⟨hw_pos, own w hw, ⟨r.toNat, hreach_c⟩, by omega⟩
    next => omega

/-- Decoder-checkable radius tightness at the critical active gate `zStar`. -/
def TightAt {n : Nat} (G : Graph n) (S : Cut G) (U : VertexSet n)
    (zStar c' : Fin n) (r' : Int) : Prop :=
  ∀ i : Nat, Within G i c' zStar → r'.toNat ≤ i + (minLvl S U zStar - 1)

theorem minLvl_le_of_hit {n : Nat} {G : Graph n} {S : Cut G} {U : VertexSet n}
    {z y : Fin n} {k : Nat} (hy : U y) (hlev : level S z k y) :
    minLvl S U z ≤ k := by
  classical
  have hr : Reach S U z := ⟨k, y, hy, hlev⟩
  simp only [minLvl, dif_pos hr]
  exact (nat_least hr).choose_spec.2 k ⟨y, hy, hlev⟩

/-- Negative exclusion with zero negative sample witness at `zStar ∈ O`. -/
theorem excludes_with_tight_active {n : Nat} {G : Graph n} {S : Cut G} {s : Sample n}
    {O U kept : VertexSet n} {zStar c c' : Fin n} {r r' : Int}
    (hb : Realizes (Ball G c r) s)
    (hupper : Subset (core S O U) (Ball G c r))
    (hz_O : O zStar) (hz_wall : S.wall zStar) (hz_pos : 0 < minLvl S U zStar)
    (hl' : S.left c') (hr_neg : Subset s.neg S.right)
    (htight' : TightAt G S U zStar c' r')
    (near_other : ∀ w k y, w ≠ zStar → s.neg y → level S w k y → ∃ z, kept z ∧ level S w k z)
    (avoid' : ∀ z, kept z → ¬ Ball G c' r' z) :
    ∀ x, s.neg x → ¬ Ball G c' r' x := by
  intro x hx hit
  obtain ⟨w, i, j, hw, hi, hj, hle⟩ := S.split hl' (hr_neg x hx) hit.2
  by_cases hwz : w = zStar
  · subst hwz
    have ht := htight' i hi
    have hj_le : j + 1 ≤ minLvl S U w := by omega
    have hx_core : core S O U x := by
      refine ⟨w, hz_O, ?_⟩
      intro k y hy hlev
      have hm_le : minLvl S U w ≤ k := minLvl_le_of_hit hy hlev
      exact ⟨hz_wall, by omega, within_mono hj (by omega)⟩
    exact hb.2 x hx (hupper x hx_core)
  · obtain ⟨z, hz, _, _, path⟩ := near_other w (j + 1) x hwz hx ⟨hw, by omega, hj⟩
    exact avoid' z hz ⟨hit.1, within_mono (within_join hi path) (by omega)⟩

end TightActiveWitnessGeometry

section ProperTightScheme4tPlus2

def fastInnerJ (cap p rPos : Nat) : Nat :=
  sumUpTo (rPos + 1) fun jOut =>
    if p - jOut ≤ cap then fastBinom rPos jOut * fastBalProd cap (p - jOut) else 0

theorem innerJBound_eq_fastInnerJ (cap p rPos : Nat) :
    innerJBound cap p rPos = fastInnerJ cap p rPos := by
  dsimp [innerJBound, fastInnerJ]
  have h : ∀ n (f g : Nat → Nat), (∀ i < n, f i = g i) → sumUpTo n f = sumUpTo n g := by
    intro n f g hfg
    induction n with
    | zero => rfl
    | succ k ih => simp [sumUpTo, ih (fun i hi => hfg i (by omega)), hfg k (by omega)]
  apply h
  intro jOut _
  simp [balProd_eq_fastBalProd]

def innerJTight (cap p rPos : Nat) : Nat :=
  sumUpTo (rPos + 1) fun jOut =>
    if 1 ≤ p - jOut ∧ p - jOut ≤ cap then
      fastBinom rPos jOut * ((p - jOut) * fastBalProd cap (p - jOut))
    else 0

def bucketBoundTight (cap : Nat) (mult : Nat → Nat) (r rPos p neg : Nat) : Nat :=
  if neg - (r - rPos) + 1 ≤ cap then mult r * innerJTight cap p rPos else 0

def stateBoundRTight (t r p neg : Nat) : Nat :=
  sumUpTo (r + 1) fun rPos =>
    fastBinom p rPos * (fastBinom neg (r - rPos) *
      (bucketBoundTight t (mTrimPath t) r rPos p neg +
       bucketBoundTight (t + 1) mBagPath r rPos p neg +
       bucketBoundTight (2 * t) mBridgePath r rPos p neg))

def stateBound3CapTight (t p neg : Nat) : Nat :=
  stateBoundRTight t 1 p neg +
  stateBoundRTight t 2 p neg +
  stateBoundRTight t 3 p neg

def maxStates3CapTight (t : Nat) : Nat :=
  let k := 4 * t + 2
  maxUpTo (2 * t + 4) (fun p =>
    maxUpTo (2 * t + 3) (fun neg =>
      if p + neg ≤ k then stateBound3CapTight t p neg else 0) 1) 1

def checkStatesTight2D (t B : Nat) : Bool :=
  let k := 4 * t + 2
  allUpTo (2 * t + 4) fun p =>
    allUpTo (2 * t + 3) fun neg =>
      if p + neg ≤ k then decide (stateBound3CapTight t p neg ≤ B) else true

theorem maxStates3CapTight_le_of_check2D {t B : Nat}
    (hB : 1 ≤ B) (hc : checkStatesTight2D t B = true) :
    maxStates3CapTight t ≤ B := by
  dsimp [maxStates3CapTight]
  apply maxUpTo_le (2 * t + 4) _ B 1 hB
  intro p hp
  apply maxUpTo_le (2 * t + 3) _ B 1 hB
  intro neg hneg
  have h1 := of_allUpTo hc p hp
  have h2 := of_allUpTo h1 neg hneg
  by_cases hsum : p + neg ≤ 4 * t + 2
  · simp only [hsum, ↓reduceIte, decide_eq_true_eq] at h2 ⊢; exact h2
  · simp only [hsum, ↓reduceIte]; exact Nat.zero_le B

def termTight1D (cap : Nat) (mult : Nat → Nat) (r rPos p negMax : Nat) : Nat :=
  if 1 ≤ cap then
    let d := r - rPos
    let nEff := if negMax ≤ (cap - 1) + d then negMax else (cap - 1) + d
    fastBinom nEff d * (mult r * innerJTight cap p rPos)
  else 0

def stateBoundTight1DR (t r p negMax : Nat) : Nat :=
  sumUpTo (r + 1) fun rPos =>
    fastBinom p rPos *
      (termTight1D t (mTrimPath t) r rPos p negMax +
       termTight1D (t + 1) mBagPath r rPos p negMax +
       termTight1D (2 * t) mBridgePath r rPos p negMax)

def checkStatesTight1D (t B : Nat) : Bool :=
  let k := 4 * t + 2
  allUpTo (2 * t + 4) fun p =>
    let negMax := if 2 * t + 2 ≤ k - p then 2 * t + 2 else k - p
    decide (stateBoundTight1DR t 1 p negMax +
            stateBoundTight1DR t 2 p negMax +
            stateBoundTight1DR t 3 p negMax ≤ B)

theorem maxStates3CapTight_le_of_check1D {t B : Nat}
    (hB : 1 ≤ B) (hc : checkStatesTight1D t B = true) :
    maxStates3CapTight t ≤ B := by
  dsimp [maxStates3CapTight]
  apply maxUpTo_le (2 * t + 4) _ B 1 hB
  intro p hp
  apply maxUpTo_le (2 * t + 3) _ B 1 hB
  intro neg hneg
  have h1 := of_allUpTo hc p hp
  by_cases hsum : p + neg ≤ 4 * t + 2
  · simp only [hsum, ↓reduceIte]
    simp only [decide_eq_true_eq] at h1
    let negMax := if 2 * t + 2 ≤ (4 * t + 2) - p then 2 * t + 2 else (4 * t + 2) - p
    have hneg_le : neg ≤ negMax := by dsimp [negMax]; split <;> omega
    have boundR : ∀ r : Nat,
        stateBoundRTight t r p neg ≤ stateBoundTight1DR t r p negMax := by
      intro r
      dsimp [stateBoundRTight, stateBoundTight1DR]
      apply sumUpTo_le_sumUpTo
      intro rPos _
      rw [Nat.mul_add (fastBinom neg (r - rPos)),
          Nat.mul_add (fastBinom neg (r - rPos))]
      apply Nat.mul_le_mul_left
      have bkt_le : ∀ (cap : Nat) (mult : Nat → Nat),
          fastBinom neg (r - rPos) * bucketBoundTight cap mult r rPos p neg ≤
            termTight1D cap mult r rPos p negMax := by
        intro cap mult
        unfold bucketBoundTight termTight1D
        by_cases hcap : neg - (r - rPos) + 1 ≤ cap
        · have hc1 : 1 ≤ cap := by omega
          rw [if_pos hcap, if_pos hc1]
          dsimp only
          have hneff : neg ≤ (if negMax ≤ (cap - 1) + (r - rPos) then negMax else (cap - 1) + (r - rPos)) := by
            split <;> omega
          exact Nat.mul_le_mul_right _ (fastBinom_mono hneff (r - rPos))
        · rw [if_neg hcap, Nat.mul_zero]
          exact Nat.zero_le _
      exact Nat.add_le_add (Nat.add_le_add (bkt_le t (mTrimPath t)) (bkt_le (t + 1) mBagPath))
        (bkt_le (2 * t) mBridgePath)
    have b1 := boundR 1; have b2 := boundR 2; have b3 := boundR 3
    unfold stateBound3CapTight
    dsimp only [negMax] at b1 b2 b3
    omega
  · simp only [hsum, ↓reduceIte]; exact Nat.zero_le B

theorem stateBound3CapTight_le_maxStates (t : Nat) {p neg : Nat}
    (hp : p ≤ 2 * t + 3) (hneg : neg ≤ 2 * t + 2) (hsum : p + neg ≤ 4 * t + 2) :
    stateBound3CapTight t p neg ≤ maxStates3CapTight t := by
  dsimp [maxStates3CapTight]
  have outer := (le_maxUpTo (2 * t + 4) (fun p' =>
    maxUpTo (2 * t + 3) (fun neg' =>
      if p' + neg' ≤ 4 * t + 2 then stateBound3CapTight t p' neg' else 0) 1) 1).2
    p (by omega)
  have inner := (le_maxUpTo (2 * t + 3) (fun neg' =>
    if p + neg' ≤ 4 * t + 2 then stateBound3CapTight t p neg' else 0) 1).2
    neg (by omega)
  simp only [hsum, ↓reduceIte] at inner
  exact Nat.le_trans inner outer

noncomputable def buildBucketTight {n : Nat} {G : Graph n} {Spec : Type}
    (cap r rPos : Nat) (P N posSub : List (Fin n))
    (specs : List Spec) (evalCut : Spec → Cut G) :
    List (Spec × List (Fin n) × List (Fin n) × Fin n) :=
  if N.length - (r - rPos) + 1 ≤ cap then
    specs.flatMap fun sp =>
      (List.range (rPos + 1)).flatMap fun jOut =>
        if 1 ≤ P.length - jOut ∧ P.length - jOut ≤ cap then
          (sublistsLen jOut posSub).flatMap fun outSub =>
            let uList := P.filter (fun v => decide (v ∉ outSub))
            let U : VertexSet n := fun v => v ∈ uList
            (choices (hitFibers (evalCut sp) U)).flatMap fun oList =>
              oList.map fun zStar => (sp, uList, oList, zStar)
        else []
  else []

noncomputable def buildCands3CapTight {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (m : Sample n) :
    List (PathCutSpec n t × List (Fin n) × List (Fin n) × Fin n) :=
  let P := elems m.pos
  let N := elems m.neg
  ([1, 2, 3] : List Nat).flatMap fun r =>
    (List.range (r + 1)).flatMap fun rPos =>
      (sublistsLen rPos P).flatMap fun posSub =>
        (sublistsLen (r - rPos) N).flatMap fun negSub =>
          let cs := canonSet posSub negSub
          buildBucketTight t r rPos P N posSub (specsTrim t r cs) (evalPathCut D) ++
          buildBucketTight (t + 1) r rPos P N posSub (specsBag t r cs) (evalPathCut D) ++
          buildBucketTight (2 * t) r rPos P N posSub (specsBridge t r cs) (evalPathCut D)

private theorem buildBucketTight_length_le {n : Nat} {G : Graph n} {Spec : Type}
    (cap r rPos : Nat) (P N posSub : List (Fin n))
    (specs : List Spec) (evalCut : Spec → Cut G) (mult : Nat → Nat)
    (hP_in : IncListFin P) (hP_nd : P.Nodup) (hpos_len : posSub.length = rPos)
    (hpos_sub : posSub ⊆ P) (hpos_nd : posSub.Nodup)
    (hmult : specs.length ≤ mult r)
    (hwall : ∀ sp ∈ specs, setCard (evalCut sp).wall ≤ cap) :
    (buildBucketTight cap r rPos P N posSub specs evalCut).length ≤
      bucketBoundTight cap mult r rPos P.length N.length := by
  classical
  unfold buildBucketTight bucketBoundTight
  by_cases hneg_cap : N.length - (r - rPos) + 1 ≤ cap
  · rw [if_pos hneg_cap, if_pos hneg_cap]
    have hmul_comm : specs.length * innerJTight cap P.length rPos ≤
        mult r * innerJTight cap P.length rPos := Nat.mul_le_mul_right _ hmult
    refine Nat.le_trans (flatMap_length_le specs _ (innerJTight cap P.length rPos) ?_) hmul_comm
    intro sp hsp
    rw [flatMap_length_eq_sum, list_range_map_sum]
    dsimp [innerJTight]
    apply sumUpTo_le_sumUpTo
    intro jOut _
    by_cases hcap : 1 ≤ P.length - jOut ∧ P.length - jOut ≤ cap
    · rw [if_pos hcap, if_pos hcap]
      have hsub_len : (sublistsLen jOut posSub).length = fastBinom rPos jOut := by
        rw [sublistsLen_length, hpos_len, binom_eq_fastBinom]
      rw [← hsub_len]
      apply flatMap_length_le (sublistsLen jOut posSub) _
        ((P.length - jOut) * fastBalProd cap (P.length - jOut))
      intro outSub houtSub
      have hout_len : outSub.length = jOut := mem_sublistsLen_length houtSub
      have hout_nd : outSub.Nodup := mem_sublistsLen_nodup hpos_nd houtSub
      have hout_subP : outSub ⊆ P := fun z hz => hpos_sub (mem_sublistsLen_sub houtSub hz)
      let uList := P.filter (fun v => decide (v ∉ outSub))
      let U : VertexSet n := fun v => v ∈ uList
      have hu_eq : elems U = uList := by
        unfold elems
        apply incListFin_eq_of_mem_iff
          (incListFin_filter _ (incListFin_finRange n))
          (incListFin_filter _ hP_in)
        intro v; simp [U, uList]
      have hu_len : (elems U).length = P.length - jOut := by
        rw [hu_eq, filter_compl_length hP_nd hout_nd hout_subP, hout_len]
      have hflat : ((choices (hitFibers (evalCut sp) U)).flatMap fun oList =>
          oList.map fun zStar => (sp, uList, oList, zStar)).length ≤
          (choices (hitFibers (evalCut sp) U)).length * (P.length - jOut) := by
        apply flatMap_length_le _ _ (P.length - jOut)
        intro oList ho
        simp only [List.length_map]
        have hlen_o := mem_choices_length ho
        have hhf : (hitFibers (evalCut sp) U).length = (elems U).length := by simp [hitFibers]
        omega
      refine Nat.le_trans hflat ?_
      rw [Nat.mul_comm _ (P.length - jOut)]
      apply Nat.mul_le_mul_left
      rw [choices_length, ← hu_len]
      have hlen_cs : ((hitFibers (evalCut sp) U).map List.length).length = (elems U).length := by
        simp [hitFibers]
      rw [← hlen_cs]
      rw [← balProd_eq_fastBalProd]
      exact prod_le_balProd _ cap
        (Nat.le_trans (hitFibers_sum_le (evalCut sp) U) (hwall sp hsp))
    · rw [if_neg hcap, if_neg hcap]; simp
  · rw [if_neg hneg_cap, if_neg hneg_cap]; simp

theorem buildCands3CapTight_length_le {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (m : Sample n) :
    (buildCands3CapTight D m).length ≤
      stateBound3CapTight t (elems m.pos).length (elems m.neg).length := by
  classical
  let P := elems m.pos
  let N := elems m.neg
  have hP_in : IncListFin P := incListFin_filter _ (incListFin_finRange n)
  have hP_nd : P.Nodup := nodup_elems m.pos
  have bound_r : ∀ r : Nat,
      ((List.range (r + 1)).flatMap fun rPos =>
        (sublistsLen rPos P).flatMap fun posSub =>
          (sublistsLen (r - rPos) N).flatMap fun negSub =>
            let cs := canonSet posSub negSub
            buildBucketTight t r rPos P N posSub (specsTrim t r cs) (evalPathCut D) ++
            buildBucketTight (t + 1) r rPos P N posSub (specsBag t r cs) (evalPathCut D) ++
            buildBucketTight (2 * t) r rPos P N posSub (specsBridge t r cs) (evalPathCut D)).length ≤
      stateBoundRTight t r P.length N.length := by
    intro r
    rw [flatMap_length_eq_sum, list_range_map_sum]
    dsimp [stateBoundRTight]
    apply sumUpTo_le_sumUpTo
    intro rPos _
    have hplen : (sublistsLen rPos P).length = fastBinom P.length rPos := by
      rw [sublistsLen_length, binom_eq_fastBinom]
    rw [← hplen]
    apply flatMap_length_le (sublistsLen rPos P) _
      (fastBinom N.length (r - rPos) *
        (bucketBoundTight t (mTrimPath t) r rPos P.length N.length +
         bucketBoundTight (t + 1) mBagPath r rPos P.length N.length +
         bucketBoundTight (2 * t) mBridgePath r rPos P.length N.length))
    intro posSub hposSub
    have hpos_len : posSub.length = rPos := mem_sublistsLen_length hposSub
    have hpos_sub : posSub ⊆ P := mem_sublistsLen_sub hposSub
    have hpos_nd : posSub.Nodup := mem_sublistsLen_nodup hP_nd hposSub
    have hnlen : (sublistsLen (r - rPos) N).length = fastBinom N.length (r - rPos) := by
      rw [sublistsLen_length, binom_eq_fastBinom]
    rw [← hnlen]
    apply flatMap_length_le (sublistsLen (r - rPos) N) _
      (bucketBoundTight t (mTrimPath t) r rPos P.length N.length +
       bucketBoundTight (t + 1) mBagPath r rPos P.length N.length +
       bucketBoundTight (2 * t) mBridgePath r rPos P.length N.length)
    intro negSub _
    rw [List.length_append, List.length_append]
    exact Nat.add_le_add
      (Nat.add_le_add
        (buildBucketTight_length_le t r rPos P N posSub _ (evalPathCut D) (mTrimPath t)
          hP_in hP_nd hpos_len hpos_sub hpos_nd (specsTrim_length_le t r _) (specsTrim_wall_bound D r _))
        (buildBucketTight_length_le (t + 1) r rPos P N posSub _ (evalPathCut D) mBagPath
          hP_in hP_nd hpos_len hpos_sub hpos_nd (specsBag_length_le t r _) (specsBag_wall_bound D r _)))
      (buildBucketTight_length_le (2 * t) r rPos P N posSub _ (evalPathCut D) mBridgePath
        hP_in hP_nd hpos_len hpos_sub hpos_nd (specsBridge_length_le t r _) (specsBridge_wall_bound D r _))
  unfold buildCands3CapTight stateBound3CapTight
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
  have b1 := bound_r 1; have b2 := bound_r 2; have b3 := bound_r 3
  dsimp only [P, N] at b1 b2 b3
  omega

private structure Origin3CapTight {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) where
  small : Sample n
  cfg : PathCutSpec n t × List (Fin n) × List (Fin n) × Fin n
  mem_cands : cfg ∈ buildCands3CapTight D small
  sz_pos : (elems small.pos).length ≤ 2 * t + 3
  sz_neg : (elems small.neg).length ≤ 2 * t + 2
  sz_tot : (elems small.pos).length + (elems small.neg).length ≤ 4 * t + 2
  c : Fin n
  r : Int
  left : (evalPathCut D cfg.1).left c
  inner : Subset (core (evalPathCut D cfg.1) (fun z => z ∈ cfg.2.2.1) (fun y => y ∈ cfg.2.1))
            (Ball G c r)
  avoid : ∀ y, small.neg y → ¬ Ball G c r y
  tight : TightAt G (evalPathCut D cfg.1) (fun y => y ∈ cfg.2.1) cfg.2.2.2 c r

/-- Proper sample compression with point budget `4t + 2` for every `t ≥ 1` — 5 points
    strictly below Bourneuf, Hodor, Micek, and Rambaud's `4t + 7` proper *array* bound. -/
theorem proper_point_budget_4t_plus_2 {n t : Nat} (ht : 1 ≤ t) (base : Fin n)
    (G : Graph n) (tw : TreewidthAtMost G t) :
    Nonempty (ProperCompression n G (4 * t + 2) (ceilLog2 (maxStates3CapTight t))) := by
  classical
  obtain ⟨a₀, ⟨D₀⟩⟩ := tw
  obtain ⟨a, D, hne_bags⟩ := reduce_td D₀
  let b := ceilLog2 (maxStates3CapTight t)
  let msgFn (p : Origin3CapTight D) : Msg n :=
    (p.small, encodeIdx b (buildCands3CapTight D p.small) p.cfg)
  apply of_fibers base msgFn (fun p => Ball G p.c p.r) (fun _ => ⟨_, _, fun _ => Iff.rfl⟩)
  intro s ⟨B, ⟨c, r, hB⟩, hb⟩ ⟨x₀, hx₀⟩
  have hB_eq : B = Ball G c r := funext fun y => propext (hB y)
  subst hB_eq
  have hr_nonneg : 0 ≤ r := (hb.1 x₀ hx₀).1
  obtain ⟨sp, hord, hr_mem, hsp_in, hsp_S, hleft, hright⟩ :=
    locate_path_2t D hne_bags ht (supp s) c ⟨x₀, Or.inl hx₀⟩
  let al := sp.verts
  have hal_nd : al.Nodup := nodup_path_verts hord
  let S_cut := evalPathCut D sp
  obtain ⟨O, f, oList, hO_wall, hfp, hlower, hupper, hU_card, hO_eq, hO_mem, htight_all⟩ :=
    positive_fibers_tight (S := S_cut) hb hleft (fun y hp => hright y (Or.inl hp))
  obtain ⟨g, hgn, hclose⟩ := negatives S_cut s c
  let U : VertexSet n := fun x => ∃ z, O z ∧ f z = x
  obtain ⟨z₀, hz₀_O, _⟩ := hlower x₀ hx₀
  have hz₀_mem : z₀ ∈ oList := by rw [hO_eq] at hz₀_O; exact hz₀_O
  let ρ (z : Fin n) : Nat := dist G c z + (minLvl S_cut U z - 1)
  let zStar : Fin n := argmaxList ρ (oList.headD z₀) oList.tail
  have hzStar_props : zStar ∈ oList ∧ ∀ z ∈ oList, ρ z ≤ ρ zStar := by
    cases ho : oList with
    | nil => rw [ho] at hz₀_mem; nomatch hz₀_mem
    | cons zHead zTail =>
      have hzs : zStar = argmaxList ρ zHead zTail := by simp [zStar, ho]
      rw [hzs]
      obtain ⟨hmem, hle_head, hall_tail⟩ := argmaxList_spec ρ zHead zTail
      refine ⟨?_, ?_⟩
      · rcases hmem with h1 | h2
        · rw [h1]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem zHead h2
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hzt
        · exact hle_head
        · exact hall_tail z hzt
  obtain ⟨hzStar_in_oList, hzStar_max⟩ := hzStar_props
  have hzStar_O : O zStar := by rw [hO_eq]; exact hzStar_in_oList
  have hzStar_wall : S_cut.wall zStar := hO_wall zStar hzStar_O
  let r₀ : Nat := ρ zStar
  have hr₀_le : r₀ ≤ r.toNat := (htight_all zStar hzStar_O).2.2.2
  let V' : VertexSet n := fun x => ∃ z, Needs S_cut s z ∧ z ≠ zStar ∧ g z = x
  have up : Subset U s.pos := by rintro _ ⟨z, hz, rfl⟩; exact hfp z hz
  have vn : Subset V' s.neg := by rintro _ ⟨z, hz, _, rfl⟩; exact hgn z hz
  let m : Sample n :=
    ⟨fun y => U y ∨ y ∈ al ∧ s.pos y,
     fun y => V' y ∨ y ∈ al ∧ s.neg y,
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
  have hzStar_ws : zStar ∈ ws := (mem_elems _ _).mpr hzStar_wall
  have hws_pos : 1 ≤ ws.length := by
    cases hws : ws with
    | nil => rw [hws] at hzStar_ws; nomatch hzStar_ws
    | cons _ _ => simp
  have hwall_2t : setCard S_cut.wall ≤ 2 * t := by
    rcases hsp_in with h1 | h2 | h3
    · exact Nat.le_trans (specsTrim_wall_bound D _ _ sp h1) (by omega)
    · exact Nat.le_trans (specsBag_wall_bound D _ _ sp h2) (by omega)
    · exact specsBridge_wall_bound D _ _ sp h3
  have hws_len : ws.length ≤ 2 * t := hwall_2t
  have herase_len : (ws.erase zStar).length = ws.length - 1 :=
    List.length_erase_of_mem hzStar_ws
  let P := elems m.pos
  let N := elems m.neg
  have hsz_pos : P.length ≤ 2 * t + 3 := by
    have hc := cover (nodup_elems m.pos) (ys := al ++ ws.map f) fun y hy => by
      rcases (mem_elems m.pos y).mp hy with ⟨z, hz, rfl⟩ | ⟨hmem, _⟩
      · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
          ⟨z, (mem_elems _ _).mpr (hO_wall z hz), rfl⟩))
      · exact List.mem_append.mpr (Or.inl hmem)
    simp only [List.length_append, List.length_map] at hc
    dsimp [P]; omega
  have hsz_neg : N.length ≤ 2 * t + 2 := by
    have hc := cover (nodup_elems m.neg) (ys := al ++ (ws.erase zStar).map g) fun y hy => by
      rcases (mem_elems m.neg y).mp hy with ⟨z, ⟨k, p', _, hit⟩, hne_z, rfl⟩ | ⟨hmem, _⟩
      · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
          ⟨z, (List.mem_erase_of_ne hne_z).mpr ((mem_elems _ _).mpr hit.1), rfl⟩))
      · exact List.mem_append.mpr (Or.inl hmem)
    simp only [List.length_append, List.length_map, herase_len] at hc
    dsimp [N]; omega
  have hsz_supp : sampleSize m ≤ 4 * t + 2 := by
    have hc := card_cover (supp m) (al ++ ws.map f ++ (ws.erase zStar).map g) fun y hy => by
      rcases hy with (⟨z, hz, rfl⟩ | ⟨hmem, _⟩) | (⟨z, ⟨k, p', _, hit⟩, hne_z, rfl⟩ | ⟨hmem, _⟩)
      · simp only [List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨z, (mem_elems _ _).mpr (hO_wall z hz), rfl⟩)
      · simp only [List.mem_append]; exact Or.inl (Or.inl hmem)
      · simp only [List.mem_append, List.mem_map]
        exact Or.inr ⟨z, (List.mem_erase_of_ne hne_z).mpr ((mem_elems _ _).mpr hit.1), rfl⟩
      · simp only [List.mem_append]; exact Or.inl (Or.inl hmem)
    simp only [List.length_append, List.length_map, herase_len] at hc
    change setCard (supp m) ≤ 4 * t + 2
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
  have hsz_tot : P.length + N.length ≤ 4 * t + 2 := by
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
    change (elems (supp m)).length ≤ 4 * t + 2 at hsz_supp
    omega
  let posSub := P.filter (fun v => decide (v ∈ al))
  let negSub := N.filter (fun v => decide (v ∈ al))
  have hal_PN : ∀ v ∈ al, v ∈ P ∨ v ∈ N := by
    intro v hv
    rcases hsp_S v hv with hp | hn
    · exact Or.inl ((mem_elems m.pos v).mpr (Or.inr ⟨hv, hp⟩))
    · exact Or.inr ((mem_elems m.neg v).mpr (Or.inr ⟨hv, hn⟩))
  have hcanon_eq : canonSet posSub negSub = al := canonSet_path_verts hord hal_PN
  have hpart_al : posSub.length + negSub.length = al.length := by
    have hnd_pn : (posSub ++ negSub).Nodup :=
      hnd_append_disj ((nodup_elems m.pos).filter _) ((nodup_elems m.neg).filter _) fun v hp hn =>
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
    have l1 := cover hnd_pn h1
    have l2 := cover hal_nd h2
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
      exact ⟨Or.inl hU, fun ⟨_, hnU⟩ => hnU hU⟩
  have hU_fun_eq : (fun v => v ∈ uList) = U := funext fun v => propext (huList_iff v)
  have hout_nd : outSub.Nodup := ((nodup_elems m.pos).filter _).filter _
  have hout_subP : outSub ⊆ P := fun v hv =>
    (List.mem_filter.mp (List.mem_filter.mp hv).1).1
  have huList_len : uList.length = P.length - outSub.length :=
    filter_compl_length (nodup_elems m.pos) hout_nd hout_subP
  have helemsU_eq : elems U = uList := by
    have hP_in : IncListFin P := incListFin_filter _ (incListFin_finRange n)
    apply incListFin_eq_of_mem_iff
      (incListFin_filter _ (incListFin_finRange n))
      (incListFin_filter _ hP_in)
    intro v
    change v ∈ elems U ↔ v ∈ uList
    rw [mem_elems, huList_iff]
  have hU_pos : 1 ≤ (elems U).length := by
    have hfz : f zStar ∈ elems U := (mem_elems U _).mpr ⟨zStar, hzStar_O, rfl⟩
    cases heu : elems U with
    | nil => rw [heu] at hfz; nomatch hfz
    | cons _ _ => simp
  have hneg_tight : ∀ cap : Nat, setCard S_cut.wall ≤ cap →
      N.length - (al.length - posSub.length) + 1 ≤ cap := by
    intro cap hcap
    have hneg_len_eq : al.length - posSub.length = negSub.length := by omega
    rw [hneg_len_eq]
    have hcovN := cover (nodup_elems m.neg) (ys := negSub ++ (ws.erase zStar).map g) fun y hy => by
      by_cases hy_al : y ∈ al
      · exact List.mem_append.mpr (Or.inl (by simp [negSub, N, hy, hy_al]))
      · rcases (mem_elems m.neg y).mp hy with ⟨z, ⟨k, p', _, hit⟩, hne_z, rfl⟩ | ⟨hmem, _⟩
        · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
            ⟨z, (List.mem_erase_of_ne hne_z).mpr ((mem_elems _ _).mpr hit.1), rfl⟩))
        · exact False.elim (hy_al hmem)
    simp only [List.length_append, List.length_map, herase_len] at hcovN
    have hws_cap : ws.length ≤ cap := hcap
    dsimp [N]; omega
  have hmem_bucket : ∀ (cap : Nat) (specs : List (PathCutSpec n t)),
      setCard S_cut.wall ≤ cap → sp ∈ specs →
      (sp, uList, oList, zStar) ∈
        buildBucketTight cap al.length posSub.length P N posSub specs (evalPathCut D) := by
    intro cap specs hcap hsp_mem
    unfold buildBucketTight
    rw [if_pos (hneg_tight cap hcap), List.mem_flatMap]
    refine ⟨sp, hsp_mem, ?_⟩
    rw [List.mem_flatMap]
    have hout_le : outSub.length ≤ posSub.length :=
      cover hout_nd (ys := posSub) (fun v hv => (List.mem_filter.mp hv).1)
    refine ⟨outSub.length, List.mem_range.mpr (by omega), ?_⟩
    have hP_cond : 1 ≤ P.length - outSub.length ∧ P.length - outSub.length ≤ cap := by
      rw [← huList_len, ← helemsU_eq]
      exact ⟨hU_pos, Nat.le_trans hU_card hcap⟩
    rw [if_pos hP_cond, List.mem_flatMap]
    refine ⟨outSub, filter_mem_sublistsLen _ posSub, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨oList, ?_, List.mem_map.mpr ⟨zStar, hzStar_in_oList, rfl⟩⟩
    change oList ∈ choices (hitFibers S_cut (fun v => v ∈ uList))
    rw [hU_fun_eq]; exact hO_mem
  have hcfg_mem : (sp, uList, oList, zStar) ∈ buildCands3CapTight D m := by
    unfold buildCands3CapTight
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
    rw [hcanon_eq, List.mem_append, List.mem_append]
    rcases hsp_in with h1 | h2 | h3
    · exact Or.inl (Or.inl (hmem_bucket t _ (specsTrim_wall_bound D _ _ sp h1) h1))
    · exact Or.inl (Or.inr (hmem_bucket (t + 1) _ (specsBag_wall_bound D _ _ sp h2) h2))
    · exact Or.inr (hmem_bucket (2 * t) _ (specsBridge_wall_bound D _ _ sp h3) h3)
  have hO_fun_eq : (fun z => z ∈ oList) = O := hO_eq.symm
  have hinner_r₀ : Subset (core S_cut O U) (Ball G c (Int.ofNat r₀)) := by
    rintro x ⟨w, act, all⟩
    obtain ⟨_, hown_w, hreach_cw, _⟩ := htight_all w act
    have ⟨_, _, path⟩ := all _ _ ⟨w, act, rfl⟩ hown_w
    have hds := (dist_spec hreach_cw).1
    have hw_in : w ∈ oList := by rw [← hO_fun_eq] at act; exact act
    have hρ_le : ρ w ≤ r₀ := hzStar_max w hw_in
    refine ⟨Int.natCast_nonneg r₀, ?_⟩
    change Within G r₀ c x
    exact within_mono (within_join hds path) hρ_le
  have havoid_r₀ : ∀ y, m.neg y → ¬ Ball G c (Int.ofNat r₀) y := by
    intro y hmn hball₀
    have hball_r : Ball G c r y :=
      ⟨hr_nonneg, within_mono hball₀.2 hr₀_le⟩
    exact hb.2 y (hret.2 y hmn) hball_r
  have htight_r₀ : TightAt G S_cut U zStar c (Int.ofNat r₀) := by
    intro i hi
    have hds := (dist_spec ⟨i, hi⟩).2 i hi
    change r₀ ≤ i + (minLvl S_cut U zStar - 1)
    dsimp [r₀, ρ]
    omega
  let orig : Origin3CapTight D :=
    ⟨m, (sp, uList, oList, zStar), hcfg_mem, hsz_pos, hsz_neg, hsz_tot,
     c, Int.ofNat r₀, hleft,
     by simpa only [hO_fun_eq, hU_fun_eq] using hinner_r₀,
     havoid_r₀,
     by simpa only [hU_fun_eq] using htight_r₀⟩
  refine ⟨orig, ⟨v_anc, hv_supp_m⟩, hret, hsz_supp, Nat.le_of_eq (encodeIdx_length _ _ _), ?_⟩
  intro orig' heq_msg
  obtain ⟨heq_m, heq_bits⟩ := Prod.mk.inj heq_msg
  change orig'.small = m at heq_m
  cases orig' with
  | mk small' cfg' mem' szp' szn' szt' c' r' left' inner' avoid' tight' =>
    dsimp [msgFn, orig] at heq_m heq_bits
    subst heq_m
    have hlen_cands : (buildCands3CapTight D m).length ≤ 2 ^ b := by
      have l1 := buildCands3CapTight_length_le D m
      have l2 := stateBound3CapTight_le_maxStates t hsz_pos hsz_neg hsz_tot
      exact Nat.le_trans (Nat.le_trans l1 l2) (le_two_pow_ceilLog2 _)
    have hcfg_eq : cfg' = (sp, uList, oList, zStar) :=
      encodeIdx_inj hlen_cands mem' hcfg_mem heq_bits
    subst hcfg_eq
    dsimp at left' inner' avoid' tight' ⊢
    rw [hO_fun_eq, hU_fun_eq] at inner'
    rw [hU_fun_eq] at tight'
    refine ⟨fun y hy => inner' y (hlower y hy),
            excludes_with_tight_active hb hupper hzStar_O hzStar_wall
              (htight_all zStar hzStar_O).1 left' (fun y hz => hright y (Or.inr hz))
              tight' ?_ avoid'⟩
    intro w k y hw_ne hy hit
    exact ⟨g w, Or.inl ⟨w, ⟨k, y, hy, hit⟩, hw_ne, rfl⟩, hclose w k y hy hit⟩

private theorem chkTight_2 : checkStatesTight2D 2 (2 ^ 11) = true := by decide
private theorem chkTight_3 : checkStatesTight2D 3 (2 ^ 14) = true := by decide
private theorem chkTight_4 : checkStatesTight1D 4 (2 ^ 17) = true := by decide
private theorem chkTight_5 : checkStatesTight1D 5 (2 ^ 20) = true := by decide
private theorem chkTight_6 : checkStatesTight1D 6 (2 ^ 23) = true := by decide

/-- Uniform proper compression of total size at most `7(t + 1)` for every treewidth `t ≥ 0`
    (dropping the constant `K` in `Research.Question` from `15` → `8` → `7`). -/
theorem proper_compression_7 (n t : Nat) (hn : 1 ≤ n) (G : Graph n)
    (tw : TreewidthAtMost G t) : HasProperCompression G (7 * (t + 1)) := by
  let base : Fin n := ⟨0, hn⟩
  match t with
  | 0 => exact ⟨1, 0, by decide, width_zero base tw⟩
  | 1 => exact ⟨2, 1, by decide, width_one base tw⟩
  | 2 =>
    have hb : ceilLog2 (maxStates3CapTight 2) ≤ 11 :=
      ceilLog2_le (maxStates3CapTight_le_of_check2D (by decide) chkTight_2)
    exact ⟨10, ceilLog2 (maxStates3CapTight 2), by omega,
           proper_point_budget_4t_plus_2 (by decide) base G tw⟩
  | 3 =>
    have hb : ceilLog2 (maxStates3CapTight 3) ≤ 14 :=
      ceilLog2_le (maxStates3CapTight_le_of_check2D (by decide) chkTight_3)
    exact ⟨14, ceilLog2 (maxStates3CapTight 3), by omega,
           proper_point_budget_4t_plus_2 (by decide) base G tw⟩
  | 4 =>
    have hb : ceilLog2 (maxStates3CapTight 4) ≤ 17 :=
      ceilLog2_le (maxStates3CapTight_le_of_check1D (by decide) chkTight_4)
    exact ⟨18, ceilLog2 (maxStates3CapTight 4), by omega,
           proper_point_budget_4t_plus_2 (by decide) base G tw⟩
  | 5 =>
    have hb : ceilLog2 (maxStates3CapTight 5) ≤ 20 :=
      ceilLog2_le (maxStates3CapTight_le_of_check1D (by decide) chkTight_5)
    exact ⟨22, ceilLog2 (maxStates3CapTight 5), by omega,
           proper_point_budget_4t_plus_2 (by decide) base G tw⟩
  | 6 =>
    have hb : ceilLog2 (maxStates3CapTight 6) ≤ 23 :=
      ceilLog2_le (maxStates3CapTight_le_of_check1D (by decide) chkTight_6)
    exact ⟨26, ceilLog2 (maxStates3CapTight 6), by omega,
           proper_point_budget_4t_plus_2 (by decide) base G tw⟩
  | d + 7 =>
    exact proper_compression_7_ge_7 n (d + 7) hn (by omega) G tw

/-- Main target theorem: `Research.Question` witnessed with explicit constant `K = 7`. -/
theorem graph_ball_compression_7 : Question :=
  ⟨7, by decide, proper_compression_7⟩

def tightPoly (t : Nat) : Nat :=
  let k := 4 * t + 2
  k * ((2 * t + 4) * k + (10 * t + 20) * k * k + (4 * t + 10) * k * k * k)

def tightCap (t : Nat) : Nat := tightPoly t * maxProd (2 * t)

private theorem innerJTight_le_pow_maxProd (cap p : Nat) :
    ∀ rPos ∈ ([0, 1, 2, 3] : List Nat),
      innerJTight cap p rPos ≤ (2 ^ rPos) * (p * maxProd cap) := by
  intro rPos hr
  have hterm : ∀ jOut < rPos + 1,
      (if 1 ≤ p - jOut ∧ p - jOut ≤ cap then
        fastBinom rPos jOut * ((p - jOut) * fastBalProd cap (p - jOut)) else 0) ≤
      fastBinom rPos jOut * (p * maxProd cap) := by
    intro jOut _
    split
    · apply Nat.mul_le_mul_left
      rw [← balProd_eq_fastBalProd]
      exact Nat.mul_le_mul (Nat.sub_le p jOut) (balProd_le_maxProd _ cap)
    · exact Nat.zero_le _
  have hsum := sumUpTo_le_sumUpTo (rPos + 1) _
    (fun jOut => fastBinom rPos jOut * (p * maxProd cap)) hterm
  dsimp [innerJTight]
  refine Nat.le_trans hsum ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    (simp only [sumUpTo, fastBinom]; omega)

private theorem factor_term {a b c K M : Nat} (h : c ≤ K * M) :
    a * (b * c) ≤ (K * a * b) * M := by
  calc
    a * (b * c) = (a * b) * c := (Nat.mul_assoc a b c).symm
    _ ≤ (a * b) * (K * M) := Nat.mul_le_mul_left _ h
    _ = ((a * b) * K) * M := (Nat.mul_assoc _ K M).symm
    _ = (K * (a * b)) * M := by rw [Nat.mul_comm (a * b) K]
    _ = (K * a * b) * M := by rw [← Nat.mul_assoc K a b]

theorem maxStates3CapTight_le_tightCap (t : Nat) (ht : 1 ≤ t) :
    maxStates3CapTight t ≤ tightCap t := by
  dsimp [maxStates3CapTight]
  have hcap_pos : 1 ≤ tightCap t := by
    dsimp [tightCap, tightPoly]
    have hk_pos : 0 < 4 * t + 2 := by omega
    have hp1_pos : 0 < (2 * t + 4) * (4 * t + 2) := Nat.mul_pos (by omega) hk_pos
    exact Nat.mul_pos (Nat.mul_pos hk_pos (by omega)) (maxProd_pos (2 * t))
  apply maxUpTo_le (2 * t + 4) _ (tightCap t) 1 hcap_pos
  intro p _
  apply maxUpTo_le (2 * t + 3) _ (tightCap t) 1 hcap_pos
  intro neg _
  generalize hk_eq : 4 * t + 2 = k
  by_cases hsum : p + neg ≤ k
  · simp only [hsum, ↓reduceIte]
    have hp_le_k : p ≤ k := by omega
    let M := k * maxProd (2 * t)
    have hM_eq : ∀ X : Nat, X * M = (k * X) * maxProd (2 * t) := fun X => by
      dsimp [M]; rw [← Nat.mul_assoc, Nat.mul_comm X k]
    have b_any : ∀ (cap : Nat) (mult : Nat → Nat) (r rPos : Nat),
        cap ≤ 2 * t → rPos ∈ ([0, 1, 2, 3] : List Nat) →
        bucketBoundTight cap mult r rPos p neg ≤ (mult r * (2 ^ rPos)) * M := by
      intro cap mult r rPos hcle hrp
      unfold bucketBoundTight
      split
      · have h1 := innerJTight_le_pow_maxProd cap p rPos hrp
        have h2 : p * maxProd cap ≤ M := Nat.mul_le_mul hp_le_k (maxProd_mono hcle)
        have h3 : innerJTight cap p rPos ≤ (2 ^ rPos) * M :=
          Nat.le_trans h1 (Nat.mul_le_mul_left _ h2)
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left (mult r) h3
      · exact Nat.zero_le _
    have hsum_bkt : ∀ r rPos, rPos ∈ ([0, 1, 2, 3] : List Nat) →
        bucketBoundTight t (mTrimPath t) r rPos p neg +
        bucketBoundTight (t + 1) mBagPath r rPos p neg +
        bucketBoundTight (2 * t) mBridgePath r rPos p neg ≤
        ((mTrimPath t r + mBagPath r + mBridgePath r) * (2 ^ rPos)) * M := by
      intro r rPos hrp
      have l1 := b_any t (mTrimPath t) r rPos (by omega) hrp
      have l2 := b_any (t + 1) mBagPath r rPos (by omega) hrp
      have l3 := b_any (2 * t) mBridgePath r rPos (Nat.le_refl _) hrp
      calc
        bucketBoundTight t (mTrimPath t) r rPos p neg +
        bucketBoundTight (t + 1) mBagPath r rPos p neg +
        bucketBoundTight (2 * t) mBridgePath r rPos p neg
          ≤ (mTrimPath t r * 2 ^ rPos) * M + (mBagPath r * 2 ^ rPos) * M +
            (mBridgePath r * 2 ^ rPos) * M := Nat.add_le_add (Nat.add_le_add l1 l2) l3
        _ = ((mTrimPath t r + mBagPath r + mBridgePath r) * (2 ^ rPos)) * M := by
            rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    unfold stateBound3CapTight
    have r1 : stateBoundRTight t 1 p neg ≤ ((2 * t + 4) * k) * M := by
      have s10 := hsum_bkt 1 0 (by simp)
      have s11 := hsum_bkt 1 1 (by simp)
      dsimp only [mTrimPath, mBagPath, mBridgePath] at s10 s11
      rw [show (t + 1 + 1 + 0) * 2 ^ 0 = t + 2 by omega] at s10
      rw [show (t + 1 + 1 + 0) * 2 ^ 1 = 2 * t + 4 by omega] at s11
      have h10 := factor_term (a := fastBinom p 0) (b := fastBinom neg 1) s10
      have h11 := factor_term (a := fastBinom p 1) (b := fastBinom neg 0) s11
      dsimp [stateBoundRTight, sumUpTo]
      simp only [fastBinom_zero_right, fastBinom_one_right, Nat.mul_one, Nat.one_mul, Nat.zero_add] at h10 h11 ⊢
      have hlin : (t + 2) * neg + (2 * t + 4) * p ≤ (2 * t + 4) * k := by
        have l1 : (t + 2) * neg ≤ (2 * t + 4) * neg := Nat.mul_le_mul_right neg (by omega)
        have l2 : (2 * t + 4) * neg + (2 * t + 4) * p = (2 * t + 4) * (neg + p) :=
          (Nat.mul_add _ _ _).symm
        have l3 : (2 * t + 4) * (neg + p) ≤ (2 * t + 4) * k := Nat.mul_le_mul_left _ (by omega)
        omega
      calc
        _ + _ ≤ ((t + 2) * neg) * M + ((2 * t + 4) * p) * M := Nat.add_le_add h10 h11
        _ = ((t + 2) * neg + (2 * t + 4) * p) * M := (Nat.add_mul _ _ _).symm
        _ ≤ ((2 * t + 4) * k) * M := Nat.mul_le_mul_right M hlin
    have r2 : stateBoundRTight t 2 p neg ≤ ((10 * t + 20) * k * k) * M := by
      have s20 := hsum_bkt 2 0 (by simp)
      have s21 := hsum_bkt 2 1 (by simp)
      have s22 := hsum_bkt 2 2 (by simp)
      dsimp only [mTrimPath, mBagPath, mBridgePath] at s20 s21 s22
      rw [show (5 * (t + 1) + 3 + 2) * 2 ^ 0 = 5 * t + 10 by omega] at s20
      rw [show (5 * (t + 1) + 3 + 2) * 2 ^ 1 = 10 * t + 20 by omega] at s21
      rw [show (5 * (t + 1) + 3 + 2) * 2 ^ 2 = 20 * t + 40 by omega] at s22
      have h20 := factor_term (a := fastBinom p 0) (b := fastBinom neg 2) s20
      have h21 := factor_term (a := fastBinom p 1) (b := fastBinom neg 1) s21
      have h22 := factor_term (a := fastBinom p 2) (b := fastBinom neg 0) s22
      dsimp [stateBoundRTight, sumUpTo]
      simp only [fastBinom_zero_right, fastBinom_one_right, Nat.mul_one, Nat.one_mul, Nat.zero_add] at h20 h21 h22 ⊢
      have cn2 := two_mul_fastBinom_two neg
      have cp2 := two_mul_fastBinom_two p
      have hsq : neg * neg + 2 * (p * neg) + 2 * (p * p) ≤ 2 * (k * k) := by
        have h_exp : (p + neg) * (p + neg) = p * p + 2 * (p * neg) + neg * neg := by
          rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_comm neg p]; omega
        have h_le : (p + neg) * (p + neg) ≤ k * k := Nat.mul_le_mul hsum hsum
        omega
      have hlin : (5 * t + 10) * fastBinom neg 2 + (10 * t + 20) * p * neg +
          (20 * t + 40) * fastBinom p 2 ≤ (10 * t + 20) * k * k := by
        have t1 : (5 * t + 10) * (2 * fastBinom neg 2) ≤ (5 * t + 10) * (neg * neg) :=
          Nat.mul_le_mul_left _ cn2
        have t2 : (5 * t + 10) * (4 * fastBinom p 2) ≤ (5 * t + 10) * (2 * (p * p)) :=
          Nat.mul_le_mul_left _ (by omega)
        have t3 : (5 * t + 10) * (neg * neg + 2 * (p * neg) + 2 * (p * p)) ≤
            (5 * t + 10) * (2 * (k * k)) := Nat.mul_le_mul_left _ hsq
        rw [Nat.mul_add, Nat.mul_add] at t3
        have e1 : (5 * t + 10) * (2 * fastBinom neg 2) = 2 * ((5 * t + 10) * fastBinom neg 2) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (5 * t + 10) 2, Nat.mul_assoc]
        have e2 : (5 * t + 10) * (4 * fastBinom p 2) = (20 * t + 40) * fastBinom p 2 := by
          have : (5 * t + 10) * 4 = 20 * t + 40 := by omega
          rw [← Nat.mul_assoc, this]
        have e3 : (5 * t + 10) * (2 * (p * neg)) = (10 * t + 20) * p * neg := by
          have : (5 * t + 10) * 2 = 10 * t + 20 := by omega
          rw [← Nat.mul_assoc, this, ← Nat.mul_assoc]
        have e4 : (5 * t + 10) * (2 * (k * k)) = (10 * t + 20) * k * k := by
          have : (5 * t + 10) * 2 = 10 * t + 20 := by omega
          rw [← Nat.mul_assoc, this, ← Nat.mul_assoc]
        have m2_lhs : 2 * ((5 * t + 10) * fastBinom neg 2 + (10 * t + 20) * p * neg +
            (20 * t + 40) * fastBinom p 2) ≤ 2 * ((10 * t + 20) * k * k) := by
          rw [Nat.mul_add, Nat.mul_add]
          omega
        omega
      calc
        _ + _ + _ ≤ ((5 * t + 10) * fastBinom neg 2) * M +
            ((10 * t + 20) * p * neg) * M + ((20 * t + 40) * fastBinom p 2) * M :=
          Nat.add_le_add (Nat.add_le_add h20 h21) h22
        _ = ((5 * t + 10) * fastBinom neg 2 + (10 * t + 20) * p * neg +
              (20 * t + 40) * fastBinom p 2) * M := by rw [← Nat.add_mul, ← Nat.add_mul]
        _ ≤ ((10 * t + 20) * k * k) * M := Nat.mul_le_mul_right M hlin
    have r3 : stateBoundRTight t 3 p neg ≤ ((4 * t + 10) * k * k * k) * M := by
      have s30 := hsum_bkt 3 0 (by simp)
      have s31 := hsum_bkt 3 1 (by simp)
      have s32 := hsum_bkt 3 2 (by simp)
      have s33 := hsum_bkt 3 3 (by simp)
      dsimp only [mTrimPath, mBagPath, mBridgePath] at s30 s31 s32 s33
      rw [show (2 * (t + 1) + 2 + 1) * 2 ^ 0 = 2 * t + 5 by omega] at s30
      rw [show (2 * (t + 1) + 2 + 1) * 2 ^ 1 = 4 * t + 10 by omega] at s31
      rw [show (2 * (t + 1) + 2 + 1) * 2 ^ 2 = 8 * t + 20 by omega] at s32
      rw [show (2 * (t + 1) + 2 + 1) * 2 ^ 3 = 16 * t + 40 by omega] at s33
      have h30 := factor_term (a := fastBinom p 0) (b := fastBinom neg 3) s30
      have h31 := factor_term (a := fastBinom p 1) (b := fastBinom neg 2) s31
      have h32 := factor_term (a := fastBinom p 2) (b := fastBinom neg 1) s32
      have h33 := factor_term (a := fastBinom p 3) (b := fastBinom neg 0) s33
      dsimp [stateBoundRTight, sumUpTo]
      simp only [fastBinom_zero_right, fastBinom_one_right, Nat.mul_one, Nat.one_mul, Nat.zero_add] at h30 h31 h32 h33 ⊢
      have cn3 := six_mul_fastBinom_three neg
      have cn2 := two_mul_fastBinom_two neg
      have cp2 := two_mul_fastBinom_two p
      have cp3 := six_mul_fastBinom_three p
      have hlin : (2 * t + 5) * fastBinom neg 3 + (4 * t + 10) * p * fastBinom neg 2 +
          (8 * t + 20) * fastBinom p 2 * neg + (16 * t + 40) * fastBinom p 3 ≤
          (4 * t + 10) * k * k * k := by
        have m1 : 6 * ((2 * t + 5) * fastBinom neg 3) ≤ (2 * t + 5) * (neg * neg * neg) := by
          have : 6 * ((2 * t + 5) * fastBinom neg 3) = (2 * t + 5) * (6 * fastBinom neg 3) := by
            rw [← Nat.mul_assoc, Nat.mul_comm 6 (2 * t + 5), Nat.mul_assoc]
          rw [this]; exact Nat.mul_le_mul_left _ cn3
        have m2 : 6 * ((4 * t + 10) * p * fastBinom neg 2) ≤
            (2 * t + 5) * (6 * (p * (neg * neg))) := by
          have eA : 6 * ((4 * t + 10) * p * fastBinom neg 2) =
              ((2 * t + 5) * 6) * (p * (2 * fastBinom neg 2)) := by
            have hc : 6 * (4 * t + 10) = ((2 * t + 5) * 6) * 2 := by omega
            calc
              6 * ((4 * t + 10) * p * fastBinom neg 2)
                = (6 * (4 * t + 10)) * (p * fastBinom neg 2) := by
                    rw [Nat.mul_assoc (4 * t + 10) p _, ← Nat.mul_assoc 6 _ _]
              _ = (((2 * t + 5) * 6) * 2) * (p * fastBinom neg 2) := by rw [hc]
              _ = ((2 * t + 5) * 6) * (2 * (p * fastBinom neg 2)) := Nat.mul_assoc _ 2 _
              _ = ((2 * t + 5) * 6) * (p * (2 * fastBinom neg 2)) := by
                    rw [← Nat.mul_assoc 2 p _, Nat.mul_comm 2 p, Nat.mul_assoc p 2 _]
          rw [eA, Nat.mul_assoc (2 * t + 5) 6 _]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left p cn2))
        have m3 : 6 * ((8 * t + 20) * fastBinom p 2 * neg) ≤
            (2 * t + 5) * (12 * ((p * p) * neg)) := by
          have eA : 6 * ((8 * t + 20) * fastBinom p 2 * neg) =
              ((2 * t + 5) * 12) * ((2 * fastBinom p 2) * neg) := by
            have hc : 6 * (8 * t + 20) = ((2 * t + 5) * 12) * 2 := by omega
            calc
              6 * ((8 * t + 20) * fastBinom p 2 * neg)
                = (6 * (8 * t + 20)) * (fastBinom p 2 * neg) := by
                    rw [Nat.mul_assoc (8 * t + 20) _ neg, ← Nat.mul_assoc 6 _ _]
              _ = (((2 * t + 5) * 12) * 2) * (fastBinom p 2 * neg) := by rw [hc]
              _ = ((2 * t + 5) * 12) * (2 * (fastBinom p 2 * neg)) := Nat.mul_assoc _ 2 _
              _ = ((2 * t + 5) * 12) * ((2 * fastBinom p 2) * neg) := by
                    rw [← Nat.mul_assoc 2 _ neg]
          rw [eA, Nat.mul_assoc (2 * t + 5) 12 _]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 12 (Nat.mul_le_mul_right neg cp2))
        have m4 : 6 * ((16 * t + 40) * fastBinom p 3) ≤
            (2 * t + 5) * (8 * (p * p * p)) := by
          have : 6 * ((16 * t + 40) * fastBinom p 3) =
              (2 * t + 5) * (8 * (6 * fastBinom p 3)) := by
            have hc : 6 * (16 * t + 40) = (2 * t + 5) * 48 := by omega
            calc
              6 * ((16 * t + 40) * fastBinom p 3)
                = (6 * (16 * t + 40)) * fastBinom p 3 := (Nat.mul_assoc _ _ _).symm
              _ = ((2 * t + 5) * 48) * fastBinom p 3 := by rw [hc]
              _ = (2 * t + 5) * (8 * (6 * fastBinom p 3)) := by
                    rw [Nat.mul_assoc (2 * t + 5) 48 _, ← Nat.mul_assoc 8 6 _]
          rw [this]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 8 cp3)
        have hcube2 : neg * neg * neg + 6 * (p * (neg * neg)) + 12 * ((p * p) * neg) +
            8 * (p * p * p) ≤ 12 * (k * k * k) := by
          have h_exp2 : (p + neg) * (p + neg) = p * p + 2 * (p * neg) + neg * neg := by
            rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_comm neg p]; omega
          have h_exp3 : (p + neg) * ((p + neg) * (p + neg)) =
              p * p * p + 3 * ((p * p) * neg) + 3 * (p * (neg * neg)) + neg * neg * neg := by
            rw [h_exp2, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
            have e1 : p * (2 * (p * neg)) = 2 * ((p * p) * neg) := by
              rw [← Nat.mul_assoc, Nat.mul_comm p 2, Nat.mul_assoc, Nat.mul_assoc]
            have e2 : neg * (p * p) = (p * p) * neg := Nat.mul_comm _ _
            have e3 : neg * (2 * (p * neg)) = 2 * (p * (neg * neg)) := by
              rw [← Nat.mul_assoc, Nat.mul_comm neg 2, Nat.mul_assoc,
                  ← Nat.mul_assoc neg p neg, Nat.mul_comm neg p, Nat.mul_assoc]
            have e4 : neg * (neg * neg) = neg * neg * neg := (Nat.mul_assoc _ _ _).symm
            have e5 : p * (p * p) = p * p * p := (Nat.mul_assoc _ _ _).symm
            omega
          have h_le3 : (p + neg) * ((p + neg) * (p + neg)) ≤ k * k * k := by
            have := Nat.mul_le_mul hsum (Nat.mul_le_mul hsum hsum)
            rw [← Nat.mul_assoc k k k] at this; exact this
          omega
        have m_tot : (2 * t + 5) * (neg * neg * neg + 6 * (p * (neg * neg)) +
            12 * ((p * p) * neg) + 8 * (p * p * p)) ≤
            (2 * t + 5) * (12 * (k * k * k)) := Nat.mul_le_mul_left _ hcube2
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at m_tot
        have mrhs : (2 * t + 5) * (12 * (k * k * k)) = 6 * ((4 * t + 10) * k * k * k) := by
          have hc : (2 * t + 5) * 12 = 6 * (4 * t + 10) := by omega
          calc
            (2 * t + 5) * (12 * (k * k * k))
              = ((2 * t + 5) * 12) * (k * k * k) := (Nat.mul_assoc _ _ _).symm
            _ = (6 * (4 * t + 10)) * (k * k * k) := by rw [hc]
            _ = 6 * ((4 * t + 10) * (k * k * k)) := Nat.mul_assoc _ _ _
            _ = 6 * ((4 * t + 10) * k * k * k) := by
                  rw [← Nat.mul_assoc (4 * t + 10) (k * k) k, ← Nat.mul_assoc (4 * t + 10) k k]
        omega
      calc
        _ + _ + _ + _ ≤ ((2 * t + 5) * fastBinom neg 3) * M +
            ((4 * t + 10) * p * fastBinom neg 2) * M +
            ((8 * t + 20) * fastBinom p 2 * neg) * M +
            ((16 * t + 40) * fastBinom p 3) * M :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h30 h31) h32) h33
        _ = ((2 * t + 5) * fastBinom neg 3 + (4 * t + 10) * p * fastBinom neg 2 +
              (8 * t + 20) * fastBinom p 2 * neg + (16 * t + 40) * fastBinom p 3) * M := by
            rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
        _ ≤ ((4 * t + 10) * k * k * k) * M := Nat.mul_le_mul_right M hlin
    have htot := Nat.add_le_add (Nat.add_le_add r1 r2) r3
    rw [← Nat.add_mul, ← Nat.add_mul, hM_eq] at htot
    dsimp [tightCap, tightPoly]
    rw [hk_eq]
    exact htot
  · simp only [hsum, ↓reduceIte]; exact Nat.zero_le _

/-- Sharpened asymptotic proper compression bound `(4 + (2/3)log₂ 3)t + O(log t)` in `t`
    (rather than `t + 1`), with point budget `4t + 2` for every `t ≥ 1`. -/
theorem proper_compression_asymptotic_2t (n t : Nat) (hn : 1 ≤ n) (ht : 1 ≤ t)
    (G : Graph n) (tw : TreewidthAtMost G t) :
    HasProperCompression G
      ((4 * t + 2) + ceilLog2 (tightPoly t * 3 ^ ((2 * t + 2) / 3))) := by
  let base : Fin n := ⟨0, hn⟩
  have h1 : maxStates3CapTight t ≤ tightCap t := maxStates3CapTight_le_tightCap t ht
  have h2 : tightCap t ≤ tightPoly t * 3 ^ ((2 * t + 2) / 3) :=
    Nat.mul_le_mul_left _ (maxProd_le_three_pow (2 * t))
  have hb : ceilLog2 (maxStates3CapTight t) ≤
      ceilLog2 (tightPoly t * 3 ^ ((2 * t + 2) / 3)) :=
    ceilLog2_le (Nat.le_trans (Nat.le_trans h1 h2) (le_two_pow_ceilLog2 _))
  exact ⟨4 * t + 2, ceilLog2 (maxStates3CapTight t), by omega,
         proper_point_budget_4t_plus_2 ht base G tw⟩

end ProperTightScheme4tPlus2

section ProperPathScheme4tPlus3

def fastBucketBound (cap : Nat) (mult : Nat → Nat) (r rPos p neg : Nat) : Nat :=
  if neg - (r - rPos) ≤ cap then mult r * fastInnerJ cap p rPos else 0

theorem bucketBound_eq_fast (cap : Nat) (mult : Nat → Nat) (r rPos p neg : Nat) :
    bucketBound cap mult r rPos p neg = fastBucketBound cap mult r rPos p neg := by
  dsimp [bucketBound, fastBucketBound]
  rw [innerJBound_eq_fastInnerJ]

def fastTerm1D (cap : Nat) (mult : Nat → Nat) (r rPos p negMax : Nat) : Nat :=
  let d := r - rPos
  let nEff := if negMax ≤ cap + d then negMax else cap + d
  fastBinom nEff d * (mult r * fastInnerJ cap p rPos)

theorem term1D_eq_fast (cap : Nat) (mult : Nat → Nat) (r rPos p negMax : Nat) :
    term1D cap mult r rPos p negMax = fastTerm1D cap mult r rPos p negMax := by
  dsimp [term1D, fastTerm1D]
  rw [innerJBound_eq_fastInnerJ]

def stateBoundRPath (t r p neg : Nat) : Nat :=
  sumUpTo (r + 1) fun rPos =>
    fastBinom p rPos * (fastBinom neg (r - rPos) *
      (bucketBound t (mTrimPath t) r rPos p neg +
       bucketBound (t + 1) mBagPath r rPos p neg +
       bucketBound (2 * t) mBridgePath r rPos p neg))

def stateBound3CapPath (t p neg : Nat) : Nat :=
  stateBoundRPath t 1 p neg +
  stateBoundRPath t 2 p neg +
  stateBoundRPath t 3 p neg

def maxStates3CapPath (t : Nat) : Nat :=
  let k := 4 * t + 3
  maxUpTo (2 * t + 4) (fun p =>
    maxUpTo (2 * t + 4) (fun neg =>
      if p + neg ≤ k then stateBound3CapPath t p neg else 0) 1) 1

def stateBoundPath1DR (t r p negMax : Nat) : Nat :=
  sumUpTo (r + 1) fun rPos =>
    fastBinom p rPos *
      (fastTerm1D t (mTrimPath t) r rPos p negMax +
       fastTerm1D (t + 1) mBagPath r rPos p negMax +
       fastTerm1D (2 * t) mBridgePath r rPos p negMax)

def checkStatesPath1D (t B : Nat) : Bool :=
  let k := 4 * t + 3
  allUpTo (2 * t + 4) fun p =>
    let negMax := if 2 * t + 3 ≤ k - p then 2 * t + 3 else k - p
    decide (stateBoundPath1DR t 1 p negMax +
            stateBoundPath1DR t 2 p negMax +
            stateBoundPath1DR t 3 p negMax ≤ B)

theorem maxStates3CapPath_le_of_check1D {t B : Nat}
    (hB : 1 ≤ B) (hc : checkStatesPath1D t B = true) :
    maxStates3CapPath t ≤ B := by
  dsimp [maxStates3CapPath]
  apply maxUpTo_le (2 * t + 4) _ B 1 hB
  intro p hp
  apply maxUpTo_le (2 * t + 4) _ B 1 hB
  intro neg hneg
  have h1 := of_allUpTo hc p hp
  by_cases hsum : p + neg ≤ 4 * t + 3
  · simp only [hsum, ↓reduceIte]
    simp only [decide_eq_true_eq] at h1
    let negMax := if 2 * t + 3 ≤ (4 * t + 3) - p then 2 * t + 3 else (4 * t + 3) - p
    have hneg_le : neg ≤ negMax := by dsimp [negMax]; split <;> omega
    have boundR : ∀ r : Nat,
        stateBoundRPath t r p neg ≤ stateBoundPath1DR t r p negMax := by
      intro r
      dsimp [stateBoundRPath, stateBoundPath1DR]
      apply sumUpTo_le_sumUpTo
      intro rPos _
      rw [Nat.mul_add (fastBinom neg (r - rPos)),
          Nat.mul_add (fastBinom neg (r - rPos))]
      apply Nat.mul_le_mul_left
      have bkt_le : ∀ (cap : Nat) (mult : Nat → Nat),
          fastBinom neg (r - rPos) * bucketBound cap mult r rPos p neg ≤
            fastTerm1D cap mult r rPos p negMax := by
        intro cap mult
        rw [← term1D_eq_fast]
        unfold bucketBound term1D
        dsimp only
        by_cases hcap : neg - (r - rPos) ≤ cap
        · rw [if_pos hcap]
          have hneff : neg ≤ (if negMax ≤ cap + (r - rPos) then negMax else cap + (r - rPos)) := by
            split <;> omega
          exact Nat.mul_le_mul_right _ (fastBinom_mono hneff (r - rPos))
        · rw [if_neg hcap, Nat.mul_zero]; exact Nat.zero_le _
      exact Nat.add_le_add (Nat.add_le_add (bkt_le t (mTrimPath t)) (bkt_le (t + 1) mBagPath))
        (bkt_le (2 * t) mBridgePath)
    have b1 := boundR 1; have b2 := boundR 2; have b3 := boundR 3
    unfold stateBound3CapPath
    dsimp only [negMax] at b1 b2 b3
    omega
  · simp only [hsum, ↓reduceIte]; exact Nat.zero_le B

/-- Fast 9-point split 1D checker for borderline `t` (e.g. `t = 11`, evaluates in `< 0.1s`). -/
def stateBoundBridgeOnly1DR (t r p negMax : Nat) : Nat :=
  sumUpTo (r + 1) fun rPos =>
    fastBinom p rPos * fastTerm1D (2 * t) mBridgePath r rPos p negMax

def fastStateBoundRPath (t r p neg : Nat) : Nat :=
  sumUpTo (r + 1) fun rPos =>
    fastBinom p rPos * (fastBinom neg (r - rPos) *
      (fastBucketBound t (mTrimPath t) r rPos p neg +
       fastBucketBound (t + 1) mBagPath r rPos p neg +
       fastBucketBound (2 * t) mBridgePath r rPos p neg))

theorem stateBoundRPath_eq_fast (t r p neg : Nat) :
    stateBoundRPath t r p neg = fastStateBoundRPath t r p neg := by
  dsimp [stateBoundRPath, fastStateBoundRPath]
  have h : ∀ n (f g : Nat → Nat), (∀ i < n, f i = g i) → sumUpTo n f = sumUpTo n g := by
    intro n f g hfg
    induction n with
    | zero => rfl
    | succ k ih => simp [sumUpTo, ih (fun i hi => hfg i (by omega)), hfg k (by omega)]
  apply h; intro rPos _
  simp [bucketBound_eq_fast]

def fastStateBound3CapPath (t p neg : Nat) : Nat :=
  fastStateBoundRPath t 1 p neg +
  fastStateBoundRPath t 2 p neg +
  fastStateBoundRPath t 3 p neg

theorem stateBound3CapPath_eq_fast (t p neg : Nat) :
    stateBound3CapPath t p neg = fastStateBound3CapPath t p neg := by
  simp [stateBound3CapPath, fastStateBound3CapPath, stateBoundRPath_eq_fast]

def checkExactNeg (t p neg B : Nat) : Bool :=
  if p + neg ≤ 4 * t + 3 then decide (fastStateBound3CapPath t p neg ≤ B) else true

def checkStatesPathSplit1D (t B : Nat) : Bool :=
  let k := 4 * t + 3
  allUpTo (2 * t + 4) fun p =>
    let nmLo := if t ≤ k - p then t else k - p
    let nmHi := if 2 * t ≤ k - p then 2 * t else k - p
    decide (stateBoundPath1DR t 1 p nmLo +
            stateBoundPath1DR t 2 p nmLo +
            stateBoundPath1DR t 3 p nmLo ≤ B) &&
    decide (stateBoundBridgeOnly1DR t 1 p nmHi +
            stateBoundBridgeOnly1DR t 2 p nmHi +
            stateBoundBridgeOnly1DR t 3 p nmHi ≤ B) &&
    checkExactNeg t p (t + 1) B &&
    checkExactNeg t p (t + 2) B &&
    checkExactNeg t p (t + 3) B &&
    checkExactNeg t p (t + 4) B &&
    checkExactNeg t p (2 * t + 1) B &&
    checkExactNeg t p (2 * t + 2) B &&
    checkExactNeg t p (2 * t + 3) B

theorem maxStates3CapPath_le_of_checkSplit1D {t B : Nat}
    (hB : 1 ≤ B) (hc : checkStatesPathSplit1D t B = true) :
    maxStates3CapPath t ≤ B := by
  dsimp [maxStates3CapPath]
  apply maxUpTo_le (2 * t + 4) _ B 1 hB
  intro p hp
  apply maxUpTo_le (2 * t + 4) _ B 1 hB
  intro neg hneg
  have h1 := of_allUpTo hc p hp
  simp only [Bool.and_eq_true] at h1
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hLo, hHi⟩, he1⟩, he2⟩, he3⟩, he4⟩, he5⟩, he6⟩, he7⟩ := h1
  by_cases hsum : p + neg ≤ 4 * t + 3
  · simp only [hsum, ↓reduceIte]
    have use_exact : ∀ n₀, neg = n₀ → checkExactNeg t p n₀ B = true →
        stateBound3CapPath t p neg ≤ B := by
      intro n₀ hne he
      subst hne
      dsimp [checkExactNeg] at he
      simp only [hsum, ↓reduceIte, decide_eq_true_eq, ← stateBound3CapPath_eq_fast] at he
      exact he
    by_cases h_le_t : neg ≤ t
    · simp only [decide_eq_true_eq] at hLo
      let nmLo := if t ≤ (4 * t + 3) - p then t else (4 * t + 3) - p
      have hneg_le : neg ≤ nmLo := by dsimp [nmLo]; split <;> omega
      have boundR : ∀ r : Nat, stateBoundRPath t r p neg ≤ stateBoundPath1DR t r p nmLo := by
        intro r
        dsimp [stateBoundRPath, stateBoundPath1DR]
        apply sumUpTo_le_sumUpTo
        intro rPos _
        rw [Nat.mul_add (fastBinom neg (r - rPos)),
            Nat.mul_add (fastBinom neg (r - rPos))]
        apply Nat.mul_le_mul_left
        have bkt_le : ∀ (cap : Nat) (mult : Nat → Nat),
            fastBinom neg (r - rPos) * bucketBound cap mult r rPos p neg ≤
              fastTerm1D cap mult r rPos p nmLo := by
          intro cap mult
          rw [← term1D_eq_fast]
          unfold bucketBound term1D
          dsimp only
          by_cases hcap : neg - (r - rPos) ≤ cap
          · rw [if_pos hcap]
            have hneff : neg ≤ (if nmLo ≤ cap + (r - rPos) then nmLo else cap + (r - rPos)) := by
              split <;> omega
            exact Nat.mul_le_mul_right _ (fastBinom_mono hneff (r - rPos))
          · rw [if_neg hcap, Nat.mul_zero]; exact Nat.zero_le _
        exact Nat.add_le_add (Nat.add_le_add (bkt_le t (mTrimPath t)) (bkt_le (t + 1) mBagPath))
          (bkt_le (2 * t) mBridgePath)
      have b1 := boundR 1; have b2 := boundR 2; have b3 := boundR 3
      unfold stateBound3CapPath; dsimp only [nmLo] at b1 b2 b3; omega
    · by_cases heq1 : neg = t + 1
      · exact use_exact (t + 1) heq1 he1
      · by_cases heq2 : neg = t + 2
        · exact use_exact (t + 2) heq2 he2
        · by_cases heq3 : neg = t + 3
          · exact use_exact (t + 3) heq3 he3
          · by_cases heq4 : neg = t + 4
            · exact use_exact (t + 4) heq4 he4
            · by_cases h_le_2t : neg ≤ 2 * t
              · have h_ge_t5 : t + 5 ≤ neg := by omega
                simp only [decide_eq_true_eq] at hHi
                let nmHi := if 2 * t ≤ (4 * t + 3) - p then 2 * t else (4 * t + 3) - p
                have hneg_le : neg ≤ nmHi := by dsimp [nmHi]; split <;> omega
                have boundR : ∀ r : Nat, r ≤ 3 →
                    stateBoundRPath t r p neg ≤ stateBoundBridgeOnly1DR t r p nmHi := by
                  intro r hr_le
                  dsimp [stateBoundRPath, stateBoundBridgeOnly1DR]
                  apply sumUpTo_le_sumUpTo
                  intro rPos hrp
                  apply Nat.mul_le_mul_left
                  have hnot1 : ¬ (neg - (r - rPos) ≤ t) := by omega
                  have hnot2 : ¬ (neg - (r - rPos) ≤ t + 1) := by omega
                  rw [← term1D_eq_fast]
                  unfold bucketBound term1D
                  rw [if_neg hnot1, if_neg hnot2]
                  simp only [Nat.zero_add]
                  by_cases hcap : neg - (r - rPos) ≤ 2 * t
                  · rw [if_pos hcap]
                    have hneff : neg ≤ (if nmHi ≤ 2 * t + (r - rPos) then nmHi else 2 * t + (r - rPos)) := by
                      split <;> omega
                    exact Nat.mul_le_mul_right _ (fastBinom_mono hneff (r - rPos))
                  · rw [if_neg hcap, Nat.mul_zero]; exact Nat.zero_le _
                have b1 := boundR 1 (by omega)
                have b2 := boundR 2 (by omega)
                have b3 := boundR 3 (by omega)
                unfold stateBound3CapPath; dsimp only [nmHi] at b1 b2 b3; omega
              · by_cases heq5 : neg = 2 * t + 1
                · exact use_exact (2 * t + 1) heq5 he5
                · by_cases heq6 : neg = 2 * t + 2
                  · exact use_exact (2 * t + 2) heq6 he6
                  · have heq7 : neg = 2 * t + 3 := by omega
                    exact use_exact (2 * t + 3) heq7 he7
  · simp only [hsum, ↓reduceIte]; exact Nat.zero_le B

theorem stateBound3CapPath_le_maxStates (t : Nat) {p neg : Nat}
    (hp : p ≤ 2 * t + 3) (hneg : neg ≤ 2 * t + 3) (hsum : p + neg ≤ 4 * t + 3) :
    stateBound3CapPath t p neg ≤ maxStates3CapPath t := by
  dsimp [maxStates3CapPath]
  have outer := (le_maxUpTo (2 * t + 4) (fun p' =>
    maxUpTo (2 * t + 4) (fun neg' =>
      if p' + neg' ≤ 4 * t + 3 then stateBound3CapPath t p' neg' else 0) 1) 1).2
    p (by omega)
  have inner := (le_maxUpTo (2 * t + 4) (fun neg' =>
    if p + neg' ≤ 4 * t + 3 then stateBound3CapPath t p neg' else 0) 1).2
    neg (by omega)
  simp only [hsum, ↓reduceIte] at inner
  exact Nat.le_trans inner outer

noncomputable def buildCands3CapPath {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (m : Sample n) :
    List (PathCutSpec n t × List (Fin n) × List (Fin n)) :=
  let P := elems m.pos
  let N := elems m.neg
  ([1, 2, 3] : List Nat).flatMap fun r =>
    (List.range (r + 1)).flatMap fun rPos =>
      (sublistsLen rPos P).flatMap fun posSub =>
        (sublistsLen (r - rPos) N).flatMap fun negSub =>
          let cs := canonSet posSub negSub
          buildBucket t r rPos P N posSub (specsTrim t r cs) (evalPathCut D) ++
          buildBucket (t + 1) r rPos P N posSub (specsBag t r cs) (evalPathCut D) ++
          buildBucket (2 * t) r rPos P N posSub (specsBridge t r cs) (evalPathCut D)

private theorem buildBucketPath_len {n : Nat} {G : Graph n} {Spec : Type}
    (cap r rPos : Nat) (P N posSub : List (Fin n))
    (specs : List Spec) (evalCut : Spec → Cut G) (mult : Nat → Nat)
    (hP_in : IncListFin P) (hP_nd : P.Nodup) (hpos_len : posSub.length = rPos)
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
        apply incListFin_eq_of_mem_iff
          (incListFin_filter _ (incListFin_finRange n))
          (incListFin_filter _ hP_in)
        intro v; simp [U, uList]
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

theorem buildCands3CapPath_length_le {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (m : Sample n) :
    (buildCands3CapPath D m).length ≤
      stateBound3CapPath t (elems m.pos).length (elems m.neg).length := by
  classical
  let P := elems m.pos
  let N := elems m.neg
  have hP_in : IncListFin P := incListFin_filter _ (incListFin_finRange n)
  have hP_nd : P.Nodup := nodup_elems m.pos
  have bound_r : ∀ r : Nat,
      ((List.range (r + 1)).flatMap fun rPos =>
        (sublistsLen rPos P).flatMap fun posSub =>
          (sublistsLen (r - rPos) N).flatMap fun negSub =>
            let cs := canonSet posSub negSub
            buildBucket t r rPos P N posSub (specsTrim t r cs) (evalPathCut D) ++
            buildBucket (t + 1) r rPos P N posSub (specsBag t r cs) (evalPathCut D) ++
            buildBucket (2 * t) r rPos P N posSub (specsBridge t r cs) (evalPathCut D)).length ≤
      stateBoundRPath t r P.length N.length := by
    intro r
    rw [flatMap_length_eq_sum, list_range_map_sum]
    dsimp [stateBoundRPath]
    apply sumUpTo_le_sumUpTo
    intro rPos _
    have hplen : (sublistsLen rPos P).length = fastBinom P.length rPos := by
      rw [sublistsLen_length, binom_eq_fastBinom]
    rw [← hplen]
    apply flatMap_length_le (sublistsLen rPos P) _
      (fastBinom N.length (r - rPos) *
        (bucketBound t (mTrimPath t) r rPos P.length N.length +
         bucketBound (t + 1) mBagPath r rPos P.length N.length +
         bucketBound (2 * t) mBridgePath r rPos P.length N.length))
    intro posSub hposSub
    have hpos_len : posSub.length = rPos := mem_sublistsLen_length hposSub
    have hpos_sub : posSub ⊆ P := mem_sublistsLen_sub hposSub
    have hpos_nd : posSub.Nodup := mem_sublistsLen_nodup hP_nd hposSub
    have hnlen : (sublistsLen (r - rPos) N).length = fastBinom N.length (r - rPos) := by
      rw [sublistsLen_length, binom_eq_fastBinom]
    rw [← hnlen]
    apply flatMap_length_le (sublistsLen (r - rPos) N) _
      (bucketBound t (mTrimPath t) r rPos P.length N.length +
       bucketBound (t + 1) mBagPath r rPos P.length N.length +
       bucketBound (2 * t) mBridgePath r rPos P.length N.length)
    intro negSub _
    rw [List.length_append, List.length_append]
    exact Nat.add_le_add
      (Nat.add_le_add
        (buildBucketPath_len t r rPos P N posSub _ (evalPathCut D) (mTrimPath t)
          hP_in hP_nd hpos_len hpos_sub hpos_nd (specsTrim_length_le t r _) (specsTrim_wall_bound D r _))
        (buildBucketPath_len (t + 1) r rPos P N posSub _ (evalPathCut D) mBagPath
          hP_in hP_nd hpos_len hpos_sub hpos_nd (specsBag_length_le t r _) (specsBag_wall_bound D r _)))
      (buildBucketPath_len (2 * t) r rPos P N posSub _ (evalPathCut D) mBridgePath
        hP_in hP_nd hpos_len hpos_sub hpos_nd (specsBridge_length_le t r _) (specsBridge_wall_bound D r _))
  unfold buildCands3CapPath stateBound3CapPath
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
  have b1 := bound_r 1; have b2 := bound_r 2; have b3 := bound_r 3
  dsimp only [P, N] at b1 b2 b3
  omega

private structure Origin3CapPath {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) where
  small : Sample n
  cfg : PathCutSpec n t × List (Fin n) × List (Fin n)
  mem_cands : cfg ∈ buildCands3CapPath D small
  sz_pos : (elems small.pos).length ≤ 2 * t + 3
  sz_neg : (elems small.neg).length ≤ 2 * t + 3
  sz_tot : (elems small.pos).length + (elems small.neg).length ≤ 4 * t + 3
  c : Fin n
  r : Int
  left : (evalPathCut D cfg.1).left c
  inner : Subset (core (evalPathCut D cfg.1) (fun z => z ∈ cfg.2.2) (fun y => y ∈ cfg.2.1))
            (Ball G c r)
  avoid : ∀ y, small.neg y → ¬ Ball G c r y

theorem scheme_path_4t_plus_3 {n t : Nat} (ht : 1 ≤ t) (base : Fin n)
    (G : Graph n) (tw : TreewidthAtMost G t) :
    Nonempty (ProperCompression n G (4 * t + 3) (ceilLog2 (maxStates3CapPath t))) := by
  classical
  obtain ⟨a₀, ⟨D₀⟩⟩ := tw
  obtain ⟨a, D, hne_bags⟩ := reduce_td D₀
  let b := ceilLog2 (maxStates3CapPath t)
  let msgFn (p : Origin3CapPath D) : Msg n :=
    (p.small, encodeIdx b (buildCands3CapPath D p.small) p.cfg)
  apply of_fibers base msgFn (fun p => Ball G p.c p.r) (fun _ => ⟨_, _, fun _ => Iff.rfl⟩)
  intro s ⟨B, ⟨c, r, hB⟩, hb⟩ ⟨x₀, hx₀⟩
  have hB_eq : B = Ball G c r := funext fun y => propext (hB y)
  subst hB_eq
  obtain ⟨sp, hord, hr_mem, hsp_in, hsp_S, hleft, hright⟩ :=
    locate_path_2t D hne_bags ht (supp s) c ⟨x₀, Or.inl hx₀⟩
  let al := sp.verts
  have hal_nd : al.Nodup := nodup_path_verts hord
  let S_cut := evalPathCut D sp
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
  have hwall_2t : setCard S_cut.wall ≤ 2 * t := by
    rcases hsp_in with h1 | h2 | h3
    · exact Nat.le_trans (specsTrim_wall_bound D _ _ sp h1) (by omega)
    · exact Nat.le_trans (specsBag_wall_bound D _ _ sp h2) (by omega)
    · exact specsBridge_wall_bound D _ _ sp h3
  have hws_len : ws.length ≤ 2 * t := hwall_2t
  let P := elems m.pos
  let N := elems m.neg
  have hsz_pos : P.length ≤ 2 * t + 3 := by
    have hc := cover (nodup_elems m.pos) (ys := al ++ ws.map f) fun y hy => by
      rcases (mem_elems m.pos y).mp hy with ⟨z, hz, rfl⟩ | ⟨hmem, _⟩
      · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
          ⟨z, (mem_elems _ _).mpr (hO_wall z hz), rfl⟩))
      · exact List.mem_append.mpr (Or.inl hmem)
    simp only [List.length_append, List.length_map] at hc
    dsimp [P]; omega
  have hsz_neg : N.length ≤ 2 * t + 3 := by
    have hc := cover (nodup_elems m.neg) (ys := al ++ ws.map g) fun y hy => by
      rcases (mem_elems m.neg y).mp hy with ⟨z, ⟨k, p', _, hit⟩, rfl⟩ | ⟨hmem, _⟩
      · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
          ⟨z, (mem_elems _ _).mpr hit.1, rfl⟩))
      · exact List.mem_append.mpr (Or.inl hmem)
    simp only [List.length_append, List.length_map] at hc
    dsimp [N]; omega
  have hsz_supp : sampleSize m ≤ 4 * t + 3 := by
    have hc := card_cover (supp m) (al ++ ws.map f ++ ws.map g) fun y hy => by
      rcases hy with (⟨z, hz, rfl⟩ | ⟨hmem, _⟩) | (⟨z, ⟨k, p', _, hit⟩, rfl⟩ | ⟨hmem, _⟩)
      · simp only [List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨z, (mem_elems _ _).mpr (hO_wall z hz), rfl⟩)
      · simp only [List.mem_append]; exact Or.inl (Or.inl hmem)
      · simp only [List.mem_append, List.mem_map]
        exact Or.inr ⟨z, (mem_elems _ _).mpr hit.1, rfl⟩
      · simp only [List.mem_append]; exact Or.inl (Or.inl hmem)
    simp only [List.length_append, List.length_map] at hc
    change setCard (supp m) ≤ 4 * t + 3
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
  have hsz_tot : P.length + N.length ≤ 4 * t + 3 := by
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
    change (elems (supp m)).length ≤ 4 * t + 3 at hsz_supp
    omega
  let posSub := P.filter (fun v => decide (v ∈ al))
  let negSub := N.filter (fun v => decide (v ∈ al))
  have hal_PN : ∀ v ∈ al, v ∈ P ∨ v ∈ N := by
    intro v hv
    rcases hsp_S v hv with hp | hn
    · exact Or.inl ((mem_elems m.pos v).mpr (Or.inr ⟨hv, hp⟩))
    · exact Or.inr ((mem_elems m.neg v).mpr (Or.inr ⟨hv, hn⟩))
  have hcanon_eq : canonSet posSub negSub = al := canonSet_path_verts hord hal_PN
  have hpart_al : posSub.length + negSub.length = al.length := by
    have hnd_pn : (posSub ++ negSub).Nodup :=
      hnd_append_disj ((nodup_elems m.pos).filter _) ((nodup_elems m.neg).filter _) fun v hp hn =>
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
    have l1 := cover hnd_pn h1
    have l2 := cover hal_nd h2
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
      exact ⟨Or.inl hU, fun ⟨_, hnU⟩ => hnU hU⟩
  have hU_fun_eq : (fun v => v ∈ uList) = U := funext fun v => propext (huList_iff v)
  have hout_nd : outSub.Nodup := ((nodup_elems m.pos).filter _).filter _
  have hout_subP : outSub ⊆ P := fun v hv =>
    (List.mem_filter.mp (List.mem_filter.mp hv).1).1
  have huList_len : uList.length = P.length - outSub.length :=
    filter_compl_length (nodup_elems m.pos) hout_nd hout_subP
  have helemsU_eq : elems U = uList := by
    have hP_in : IncListFin P := incListFin_filter _ (incListFin_finRange n)
    apply incListFin_eq_of_mem_iff
      (incListFin_filter _ (incListFin_finRange n))
      (incListFin_filter _ hP_in)
    intro v
    change v ∈ elems U ↔ v ∈ uList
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
  have hmem_bucket : ∀ (cap : Nat) (specs : List (PathCutSpec n t)),
      setCard S_cut.wall ≤ cap → sp ∈ specs →
      (sp, uList, oList) ∈
        buildBucket cap al.length posSub.length P N posSub specs (evalPathCut D) := by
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
    rw [hU_fun_eq]; exact hO_mem
  have hcfg_mem : (sp, uList, oList) ∈ buildCands3CapPath D m := by
    unfold buildCands3CapPath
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
    rw [hcanon_eq, List.mem_append, List.mem_append]
    rcases hsp_in with h1 | h2 | h3
    · exact Or.inl (Or.inl (hmem_bucket t _ (specsTrim_wall_bound D _ _ sp h1) h1))
    · exact Or.inl (Or.inr (hmem_bucket (t + 1) _ (specsBag_wall_bound D _ _ sp h2) h2))
    · exact Or.inr (hmem_bucket (2 * t) _ (specsBridge_wall_bound D _ _ sp h3) h3)
  have hO_fun_eq : (fun z => z ∈ oList) = O := hO_eq.symm
  let orig : Origin3CapPath D :=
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
    have hlen_cands : (buildCands3CapPath D m).length ≤ 2 ^ b := by
      have l1 := buildCands3CapPath_length_le D m
      have l2 := stateBound3CapPath_le_maxStates t hsz_pos hsz_neg hsz_tot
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

private theorem chkPath_11 : checkStatesPathSplit1D 11 (2 ^ 25) = true := by decide
private theorem chkPath_12 : checkStatesPath1D 12 (2 ^ 27) = true := by decide
private theorem chkPath_13 : checkStatesPath1D 13 (2 ^ 29) = true := by decide
private theorem chkPath_14 : checkStatesPath1D 14 (2 ^ 31) = true := by decide
private theorem chkPath_15 : checkStatesPath1D 15 (2 ^ 33) = true := by decide
private theorem chkPath_16 : checkStatesPath1D 16 (2 ^ 35) = true := by decide
private theorem chkPath_17 : checkStatesPath1D 17 (2 ^ 37) = true := by decide
private theorem chkPath_18 : checkStatesPath1D 18 (2 ^ 39) = true := by decide

/-- Tighter `6(t + 1)` uniform proper compression bound for every `t ≥ 11` (and `t ∈ {0, 1}`),
    cutting the `K = 6` crossover from `t ≥ 19` down to `t ≥ 11`. -/
theorem proper_compression_6_ge_11 (n t : Nat) (hn : 1 ≤ n) (ht : 11 ≤ t)
    (G : Graph n) (tw : TreewidthAtMost G t) : HasProperCompression G (6 * (t + 1)) := by
  let base : Fin n := ⟨0, hn⟩
  match t with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => omega
  | 11 =>
    have hb : ceilLog2 (maxStates3CapPath 11) ≤ 25 :=
      ceilLog2_le (maxStates3CapPath_le_of_checkSplit1D (by decide) chkPath_11)
    exact ⟨47, ceilLog2 (maxStates3CapPath 11), by omega,
           scheme_path_4t_plus_3 (by decide) base G tw⟩
  | 12 =>
    have hb : ceilLog2 (maxStates3CapPath 12) ≤ 27 :=
      ceilLog2_le (maxStates3CapPath_le_of_check1D (by decide) chkPath_12)
    exact ⟨51, ceilLog2 (maxStates3CapPath 12), by omega,
           scheme_path_4t_plus_3 (by decide) base G tw⟩
  | 13 =>
    have hb : ceilLog2 (maxStates3CapPath 13) ≤ 29 :=
      ceilLog2_le (maxStates3CapPath_le_of_check1D (by decide) chkPath_13)
    exact ⟨55, ceilLog2 (maxStates3CapPath 13), by omega,
           scheme_path_4t_plus_3 (by decide) base G tw⟩
  | 14 =>
    have hb : ceilLog2 (maxStates3CapPath 14) ≤ 31 :=
      ceilLog2_le (maxStates3CapPath_le_of_check1D (by decide) chkPath_14)
    exact ⟨59, ceilLog2 (maxStates3CapPath 14), by omega,
           scheme_path_4t_plus_3 (by decide) base G tw⟩
  | 15 =>
    have hb : ceilLog2 (maxStates3CapPath 15) ≤ 33 :=
      ceilLog2_le (maxStates3CapPath_le_of_check1D (by decide) chkPath_15)
    exact ⟨63, ceilLog2 (maxStates3CapPath 15), by omega,
           scheme_path_4t_plus_3 (by decide) base G tw⟩
  | 16 =>
    have hb : ceilLog2 (maxStates3CapPath 16) ≤ 35 :=
      ceilLog2_le (maxStates3CapPath_le_of_check1D (by decide) chkPath_16)
    exact ⟨67, ceilLog2 (maxStates3CapPath 16), by omega,
           scheme_path_4t_plus_3 (by decide) base G tw⟩
  | 17 =>
    have hb : ceilLog2 (maxStates3CapPath 17) ≤ 37 :=
      ceilLog2_le (maxStates3CapPath_le_of_check1D (by decide) chkPath_17)
    exact ⟨71, ceilLog2 (maxStates3CapPath 17), by omega,
           scheme_path_4t_plus_3 (by decide) base G tw⟩
  | 18 =>
    have hb : ceilLog2 (maxStates3CapPath 18) ≤ 39 :=
      ceilLog2_le (maxStates3CapPath_le_of_check1D (by decide) chkPath_18)
    exact ⟨75, ceilLog2 (maxStates3CapPath 18), by omega,
           scheme_path_4t_plus_3 (by decide) base G tw⟩
  | d + 19 =>
    exact proper_compression_6_ge_19 n (d + 19) hn (by omega) G tw

end ProperPathScheme4tPlus3

section ImproperVsProperSeparation

/-- Existence of a general (not necessarily proper) labeled sample compression scheme
    within total budget `k + b ≤ budget`. -/
def HasSampleCompression {n : Nat} (G : Graph n) (budget : Nat) : Prop :=
  ∃ k b : Nat, k + b ≤ budget ∧ Nonempty (SampleCompression n G k b)

theorem HasProperCompression.toHasSampleCompression {n : Nat} {G : Graph n} {budget : Nat}
    (h : HasProperCompression G budget) : HasSampleCompression G budget := by
  obtain ⟨k, b, hle, ⟨C⟩⟩ := h
  exact ⟨k, b, hle, ⟨LowerBound.ProperCompression.toSampleCompression C⟩⟩

def stateBoundRImproper (t r p : Nat) : Nat :=
  fastBinom p r *
    (mTrimPath t r * innerJBound t p r +
     mBagPath r * innerJBound (t + 1) p r +
     mBridgePath r * innerJBound (2 * t) p r)

def stateBoundImproper (t p : Nat) : Nat :=
  stateBoundRImproper t 1 p +
  stateBoundRImproper t 2 p +
  stateBoundRImproper t 3 p

def maxStatesImproper (t : Nat) : Nat :=
  maxUpTo (2 * t + 4) (fun p => stateBoundImproper t p) 1

def fastStateBoundRImproper (t r p : Nat) : Nat :=
  fastBinom p r *
    (mTrimPath t r * fastInnerJ t p r +
     mBagPath r * fastInnerJ (t + 1) p r +
     mBridgePath r * fastInnerJ (2 * t) p r)

def fastStateBoundImproper (t p : Nat) : Nat :=
  fastStateBoundRImproper t 1 p +
  fastStateBoundRImproper t 2 p +
  fastStateBoundRImproper t 3 p

theorem stateBoundImproper_eq_fast (t p : Nat) :
    stateBoundImproper t p = fastStateBoundImproper t p := by
  simp [stateBoundImproper, fastStateBoundImproper, stateBoundRImproper,
        fastStateBoundRImproper, innerJBound_eq_fastInnerJ]

def checkStatesImproper (t B : Nat) : Bool :=
  allUpTo (2 * t + 4) fun p => decide (fastStateBoundImproper t p ≤ B)

theorem maxStatesImproper_le_of_check {t B : Nat}
    (hB : 1 ≤ B) (hc : checkStatesImproper t B = true) :
    maxStatesImproper t ≤ B := by
  dsimp [maxStatesImproper]
  apply maxUpTo_le (2 * t + 4) _ B 1 hB
  intro p hp
  have h1 := of_allUpTo hc p hp
  simp only [decide_eq_true_eq, ← stateBoundImproper_eq_fast] at h1
  exact h1

theorem stateBoundImproper_le_maxStates (t : Nat) {p : Nat} (hp : p ≤ 2 * t + 3) :
    stateBoundImproper t p ≤ maxStatesImproper t := by
  dsimp [maxStatesImproper]
  exact (le_maxUpTo (2 * t + 4) (fun p' => stateBoundImproper t p') 1).2 p (by omega)

noncomputable def buildBucketImproper {n : Nat} {G : Graph n} {Spec : Type}
    (cap r : Nat) (P posSub : List (Fin n))
    (specs : List Spec) (evalCut : Spec → Cut G) :
    List (Spec × List (Fin n) × List (Fin n)) :=
  specs.flatMap fun sp =>
    (List.range (r + 1)).flatMap fun jOut =>
      if P.length - jOut ≤ cap then
        (sublistsLen jOut posSub).flatMap fun outSub =>
          let uList := P.filter (fun v => decide (v ∉ outSub))
          let U : VertexSet n := fun v => v ∈ uList
          (choices (hitFibers (evalCut sp) U)).map fun oList =>
            (sp, uList, oList)
      else []

noncomputable def buildCandsImproper {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (m : Sample n) :
    List (PathCutSpec n t × List (Fin n) × List (Fin n)) :=
  let P := elems m.pos
  ([1, 2, 3] : List Nat).flatMap fun r =>
    (sublistsLen r P).flatMap fun posSub =>
      let cs := canonSet posSub []
      buildBucketImproper t r P posSub (specsTrim t r cs) (evalPathCut D) ++
      buildBucketImproper (t + 1) r P posSub (specsBag t r cs) (evalPathCut D) ++
      buildBucketImproper (2 * t) r P posSub (specsBridge t r cs) (evalPathCut D)

private theorem buildBucketImproper_length_le {n : Nat} {G : Graph n} {Spec : Type}
    (cap r : Nat) (P posSub : List (Fin n))
    (specs : List Spec) (evalCut : Spec → Cut G) (mult : Nat → Nat)
    (hP_in : IncListFin P) (hP_nd : P.Nodup) (hpos_len : posSub.length = r)
    (hpos_sub : posSub ⊆ P) (hpos_nd : posSub.Nodup)
    (hmult : specs.length ≤ mult r)
    (hwall : ∀ sp ∈ specs, setCard (evalCut sp).wall ≤ cap) :
    (buildBucketImproper cap r P posSub specs evalCut).length ≤
      mult r * innerJBound cap P.length r := by
  classical
  unfold buildBucketImproper
  have hmul_comm : specs.length * innerJBound cap P.length r ≤
      mult r * innerJBound cap P.length r := Nat.mul_le_mul_right _ hmult
  refine Nat.le_trans (flatMap_length_le specs _ (innerJBound cap P.length r) ?_) hmul_comm
  intro sp hsp
  rw [flatMap_length_eq_sum, list_range_map_sum]
  dsimp [innerJBound]
  apply sumUpTo_le_sumUpTo
  intro jOut _
  by_cases hcap : P.length - jOut ≤ cap
  · simp only [hcap, ↓reduceIte]
    have hsub_len : (sublistsLen jOut posSub).length = fastBinom r jOut := by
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
      apply incListFin_eq_of_mem_iff
        (incListFin_filter _ (incListFin_finRange n))
        (incListFin_filter _ hP_in)
      intro v; simp [U, uList]
    have hu_len : (elems U).length = P.length - jOut := by
      rw [hu_eq, filter_compl_length hP_nd hout_nd hout_subP, hout_len]
    rw [choices_length, ← hu_len]
    have hlen_cs : ((hitFibers (evalCut sp) U).map List.length).length = (elems U).length := by
      simp [hitFibers]
    rw [← hlen_cs]
    exact prod_le_balProd _ cap
      (Nat.le_trans (hitFibers_sum_le (evalCut sp) U) (hwall sp hsp))
  · simp [hcap]

theorem buildCandsImproper_length_le {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (m : Sample n) :
    (buildCandsImproper D m).length ≤ stateBoundImproper t (elems m.pos).length := by
  classical
  let P := elems m.pos
  have hP_in : IncListFin P := incListFin_filter _ (incListFin_finRange n)
  have hP_nd : P.Nodup := nodup_elems m.pos
  have bound_r : ∀ r : Nat,
      ((sublistsLen r P).flatMap fun posSub =>
        let cs := canonSet posSub []
        buildBucketImproper t r P posSub (specsTrim t r cs) (evalPathCut D) ++
        buildBucketImproper (t + 1) r P posSub (specsBag t r cs) (evalPathCut D) ++
        buildBucketImproper (2 * t) r P posSub (specsBridge t r cs) (evalPathCut D)).length ≤
      stateBoundRImproper t r P.length := by
    intro r
    dsimp [stateBoundRImproper]
    have hplen : (sublistsLen r P).length = fastBinom P.length r := by
      rw [sublistsLen_length, binom_eq_fastBinom]
    rw [← hplen]
    apply flatMap_length_le (sublistsLen r P) _
      (mTrimPath t r * innerJBound t P.length r +
       mBagPath r * innerJBound (t + 1) P.length r +
       mBridgePath r * innerJBound (2 * t) P.length r)
    intro posSub hposSub
    have hpos_len : posSub.length = r := mem_sublistsLen_length hposSub
    have hpos_sub : posSub ⊆ P := mem_sublistsLen_sub hposSub
    have hpos_nd : posSub.Nodup := mem_sublistsLen_nodup hP_nd hposSub
    rw [List.length_append, List.length_append]
    exact Nat.add_le_add
      (Nat.add_le_add
        (buildBucketImproper_length_le t r P posSub _ (evalPathCut D) (mTrimPath t)
          hP_in hP_nd hpos_len hpos_sub hpos_nd (specsTrim_length_le t r _) (specsTrim_wall_bound D r _))
        (buildBucketImproper_length_le (t + 1) r P posSub _ (evalPathCut D) mBagPath
          hP_in hP_nd hpos_len hpos_sub hpos_nd (specsBag_length_le t r _) (specsBag_wall_bound D r _)))
      (buildBucketImproper_length_le (2 * t) r P posSub _ (evalPathCut D) mBridgePath
        hP_in hP_nd hpos_len hpos_sub hpos_nd (specsBridge_length_le t r _) (specsBridge_wall_bound D r _))
  unfold buildCandsImproper stateBoundImproper
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
  have b1 := bound_r 1; have b2 := bound_r 2; have b3 := bound_r 3
  dsimp only [P] at b1 b2 b3
  omega

private structure OriginImproper {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) where
  small : Sample n
  cfg : PathCutSpec n t × List (Fin n) × List (Fin n)
  mem_cands : cfg ∈ buildCandsImproper D small
  sz_pos : (elems small.pos).length ≤ 2 * t + 3

/-- Positive-only improper ball compression scheme of point budget `2t + 3` (**zero**
    negative points retained) and bit budget `(2/3)(log₂ 3)t + O(log t) ≈ 1.0566 t + O(log t)`. -/
theorem improper_point_budget_2t_plus_3 {n t : Nat} (ht : 1 ≤ t)
    (G : Graph n) (tw : TreewidthAtMost G t) :
    Nonempty (SampleCompression n G (2 * t + 3) (ceilLog2 (maxStatesImproper t))) := by
  classical
  obtain ⟨a₀, ⟨D₀⟩⟩ := tw
  obtain ⟨a, D, hne_bags⟩ := reduce_td D₀
  let b := ceilLog2 (maxStatesImproper t)
  let msgFn (p : OriginImproper D) : Msg n :=
    (p.small, encodeIdx b (buildCandsImproper D p.small) p.cfg)
  let outFn (p : OriginImproper D) : VertexSet n :=
    core (evalPathCut D p.cfg.1) (fun z => z ∈ p.cfg.2.2) (fun y => y ∈ p.cfg.2.1)
  apply of_fibers_improper msgFn outFn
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
  have hal_P : ∀ v ∈ al, v ∈ P ∨ v ∈ ([] : List (Fin n)) := by
    intro v hv
    exact Or.inl ((mem_elems m.pos v).mpr (Or.inr hv))
  have hcanon_eq : canonSet posSub [] = al := by
    have := canonSet_path_verts hord (P := P) (N := []) hal_P
    simpa using this
  have hposSub_eq_al : posSub.length = al.length := by
    have h1 : posSub ⊆ al := fun v hv => (List.mem_filter.mp hv).2 |> decide_eq_true_eq.mp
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
  have hout_subP : outSub ⊆ P := fun v hv =>
    (List.mem_filter.mp (List.mem_filter.mp hv).1).1
  have huList_len : uList.length = P.length - outSub.length :=
    filter_compl_length (nodup_elems m.pos) hout_nd hout_subP
  have helemsU_eq : elems U = uList := by
    have hP_in : IncListFin P := incListFin_filter _ (incListFin_finRange n)
    apply incListFin_eq_of_mem_iff
      (incListFin_filter _ (incListFin_finRange n))
      (incListFin_filter _ hP_in)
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
    refine ⟨outSub, filter_mem_sublistsLen _ posSub, ?_⟩
    rw [List.mem_map]
    refine ⟨oList, ?_, rfl⟩
    change oList ∈ choices (hitFibers S_cut (fun v => v ∈ uList))
    rw [hU_fun_eq]; exact hO_mem
  have hcfg_mem : (sp, uList, oList) ∈ buildCandsImproper D m := by
    unfold buildCandsImproper
    rw [List.mem_flatMap]
    refine ⟨al.length, hr_mem, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨posSub, hposSub_eq_al ▸ filter_mem_sublistsLen _ P, ?_⟩
    dsimp only
    rw [hcanon_eq, List.mem_append, List.mem_append]
    rcases hsp_in with h1 | h2 | h3
    · exact Or.inl (Or.inl (hmem_bucket t _ (specsTrim_wall_bound D _ _ sp h1) h1))
    · exact Or.inl (Or.inr (hmem_bucket (t + 1) _ (specsBag_wall_bound D _ _ sp h2) h2))
    · exact Or.inr (hmem_bucket (2 * t) _ (specsBridge_wall_bound D _ _ sp h3) h3)
  have hO_fun_eq : (fun z => z ∈ oList) = O := hO_eq.symm
  let orig : OriginImproper D := ⟨m, (sp, uList, oList), hcfg_mem, hsz_pos⟩
  refine ⟨orig, ⟨v_anc, hv_supp_m⟩, hret, hsz_supp, Nat.le_of_eq (encodeIdx_length _ _ _), ?_⟩
  intro orig' heq_msg
  obtain ⟨heq_m, heq_bits⟩ := Prod.mk.inj heq_msg
  change orig'.small = m at heq_m
  cases orig' with
  | mk small' cfg' mem' szp' =>
    dsimp [msgFn, orig] at heq_m heq_bits
    subst heq_m
    have hlen_cands : (buildCandsImproper D m).length ≤ 2 ^ b := by
      have l1 := buildCandsImproper_length_le D m
      have l2 := stateBoundImproper_le_maxStates t hsz_pos
      exact Nat.le_trans (Nat.le_trans l1 l2) (le_two_pow_ceilLog2 _)
    have hcfg_eq : cfg' = (sp, uList, oList) :=
      encodeIdx_inj hlen_cands mem' hcfg_mem heq_bits
    subst hcfg_eq
    dsimp [outFn]
    rw [hO_fun_eq, hU_fun_eq]
    exact ⟨hlower, fun y hy hcore => hb.2 y hy (hupper y hcore)⟩

def improperPoly (t : Nat) : Nat :=
  let k := 2 * t + 3
  (2 * t + 4) * k + (10 * t + 20) * k * k + (4 * t + 10) * k * k * k

def improperCap (t : Nat) : Nat := improperPoly t * maxProd (2 * t)

private theorem innerJBound_le_pow_maxProd_local (cap p : Nat) :
    ∀ rPos ∈ ([1, 2, 3] : List Nat),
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
  rcases hr with rfl | rfl | rfl <;>
    (simp only [sumUpTo, fastBinom]; omega)

theorem maxStatesImproper_le_improperCap (t : Nat) (ht : 1 ≤ t) :
    maxStatesImproper t ≤ improperCap t := by
  dsimp [maxStatesImproper]
  have hcap_pos : 1 ≤ improperCap t := by
    dsimp [improperCap, improperPoly]
    have hp1_pos : 0 < (2 * t + 4) * (2 * t + 3) := Nat.mul_pos (by omega) (by omega)
    exact Nat.mul_pos (by omega) (maxProd_pos (2 * t))
  apply maxUpTo_le (2 * t + 4) _ (improperCap t) 1 hcap_pos
  intro p hp
  generalize hk_eq : 2 * t + 3 = k
  have hp_le : p ≤ k := by omega
  let M := maxProd (2 * t)
  have hsum_ij : ∀ r ∈ ([1, 2, 3] : List Nat),
      mTrimPath t r * innerJBound t p r +
      mBagPath r * innerJBound (t + 1) p r +
      mBridgePath r * innerJBound (2 * t) p r ≤
      ((mTrimPath t r + mBagPath r + mBridgePath r) * (2 ^ r)) * M := by
    intro r hr
    have i1 : innerJBound t p r ≤ (2 ^ r) * M :=
      Nat.le_trans (innerJBound_le_pow_maxProd_local t p r hr)
        (Nat.mul_le_mul_left _ (maxProd_mono (by omega : t ≤ 2 * t)))
    have i2 : innerJBound (t + 1) p r ≤ (2 ^ r) * M :=
      Nat.le_trans (innerJBound_le_pow_maxProd_local (t + 1) p r hr)
        (Nat.mul_le_mul_left _ (maxProd_mono (by omega : t + 1 ≤ 2 * t)))
    have i3 : innerJBound (2 * t) p r ≤ (2 ^ r) * M :=
      innerJBound_le_pow_maxProd_local (2 * t) p r hr
    have l1 : mTrimPath t r * innerJBound t p r ≤ (mTrimPath t r * 2 ^ r) * M := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ i1
    have l2 : mBagPath r * innerJBound (t + 1) p r ≤ (mBagPath r * 2 ^ r) * M := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ i2
    have l3 : mBridgePath r * innerJBound (2 * t) p r ≤ (mBridgePath r * 2 ^ r) * M := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ i3
    calc
      _ ≤ (mTrimPath t r * 2 ^ r) * M + (mBagPath r * 2 ^ r) * M +
          (mBridgePath r * 2 ^ r) * M := Nat.add_le_add (Nat.add_le_add l1 l2) l3
      _ = ((mTrimPath t r + mBagPath r + mBridgePath r) * (2 ^ r)) * M := by
          rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
  unfold stateBoundImproper
  have r1 : stateBoundRImproper t 1 p ≤ ((2 * t + 4) * k) * M := by
    have s1 := hsum_ij 1 (by simp)
    dsimp only [mTrimPath, mBagPath, mBridgePath] at s1
    rw [show (t + 1 + 1 + 0) * 2 ^ 1 = 2 * t + 4 by omega] at s1
    dsimp [stateBoundRImproper, mTrimPath, mBagPath, mBridgePath]
    simp only [fastBinom_one_right]
    calc
      p * _ ≤ p * ((2 * t + 4) * M) := Nat.mul_le_mul_left p s1
      _ = ((2 * t + 4) * p) * M := by rw [← Nat.mul_assoc, Nat.mul_comm p (2 * t + 4)]
      _ ≤ ((2 * t + 4) * k) * M := Nat.mul_le_mul_right M (Nat.mul_le_mul_left _ hp_le)
  have r2 : stateBoundRImproper t 2 p ≤ ((10 * t + 20) * k * k) * M := by
    have s2 := hsum_ij 2 (by simp)
    dsimp only [mTrimPath, mBagPath, mBridgePath] at s2
    rw [show (5 * (t + 1) + 3 + 2) * 2 ^ 2 = 20 * t + 40 by omega] at s2
    dsimp [stateBoundRImproper, mTrimPath, mBagPath, mBridgePath]
    have cp2 := two_mul_fastBinom_two p
    have hpk2 : p * p ≤ k * k := Nat.mul_le_mul hp_le hp_le
    have hcoef : fastBinom p 2 * (20 * t + 40) ≤ (10 * t + 20) * k * k := by
      have e1 : fastBinom p 2 * (20 * t + 40) = (10 * t + 20) * (2 * fastBinom p 2) := by
        have : 20 * t + 40 = (10 * t + 20) * 2 := by omega
        rw [this, Nat.mul_comm (fastBinom p 2) _, Nat.mul_assoc]
      rw [e1, Nat.mul_assoc (10 * t + 20) k k]
      exact Nat.mul_le_mul_left (10 * t + 20) (Nat.le_trans cp2 hpk2)
    calc
      fastBinom p 2 * _ ≤ fastBinom p 2 * ((20 * t + 40) * M) :=
        Nat.mul_le_mul_left _ s2
      _ = (fastBinom p 2 * (20 * t + 40)) * M := (Nat.mul_assoc _ _ _).symm
      _ ≤ ((10 * t + 20) * k * k) * M := Nat.mul_le_mul_right M hcoef
  have r3 : stateBoundRImproper t 3 p ≤ ((4 * t + 10) * k * k * k) * M := by
    have s3 := hsum_ij 3 (by simp)
    dsimp only [mTrimPath, mBagPath, mBridgePath] at s3
    rw [show (2 * (t + 1) + 2 + 1) * 2 ^ 3 = 16 * t + 40 by omega] at s3
    dsimp [stateBoundRImproper, mTrimPath, mBagPath, mBridgePath]
    have cp3 := six_mul_fastBinom_three p
    have hpk3 : p * p * p ≤ k * k * k :=
      Nat.mul_le_mul (Nat.mul_le_mul hp_le hp_le) hp_le
    have hcoef : fastBinom p 3 * (16 * t + 40) ≤ (4 * t + 10) * k * k * k := by
      have m6 : 6 * (fastBinom p 3 * (16 * t + 40)) ≤ 6 * ((4 * t + 10) * k * k * k) := by
        have e1 : 6 * (fastBinom p 3 * (16 * t + 40)) =
            (16 * t + 40) * (6 * fastBinom p 3) := by
          rw [Nat.mul_comm (fastBinom p 3) _, ← Nat.mul_assoc,
              Nat.mul_comm 6 (16 * t + 40), Nat.mul_assoc]
        rw [e1]
        have l1 := Nat.mul_le_mul_left (16 * t + 40) (Nat.le_trans cp3 hpk3)
        have l2 : (16 * t + 40) * (k * k * k) ≤ (24 * t + 60) * (k * k * k) :=
          Nat.mul_le_mul_right _ (by omega)
        have e2 : (24 * t + 60) * (k * k * k) = 6 * ((4 * t + 10) * k * k * k) := by
          have hc : 24 * t + 60 = 6 * (4 * t + 10) := by omega
          calc
            (24 * t + 60) * (k * k * k)
              = (6 * (4 * t + 10)) * (k * k * k) := by rw [hc]
            _ = 6 * ((4 * t + 10) * (k * k * k)) := Nat.mul_assoc _ _ _
            _ = 6 * ((4 * t + 10) * k * k * k) := by
                  rw [← Nat.mul_assoc (4 * t + 10) (k * k) k, ← Nat.mul_assoc (4 * t + 10) k k]
        omega
      omega
    calc
      fastBinom p 3 * _ ≤ fastBinom p 3 * ((16 * t + 40) * M) :=
        Nat.mul_le_mul_left _ s3
      _ = (fastBinom p 3 * (16 * t + 40)) * M := (Nat.mul_assoc _ _ _).symm
      _ ≤ ((4 * t + 10) * k * k * k) * M := Nat.mul_le_mul_right M hcoef
  have htot := Nat.add_le_add (Nat.add_le_add r1 r2) r3
  rw [← Nat.add_mul, ← Nat.add_mul] at htot
  dsimp [improperCap, improperPoly, M] at htot ⊢
  rw [hk_eq]
  exact htot

/-- Asymptotic `(2 + (2/3)log₂ 3)t + O(log t) ≈ 3.0566 t + O(log t)` general sample compression
    bound for balls in treewidth-`t` graphs (strictly below `4t`, isolating properness as the
    sole source of the extra `2t` negative-witness points). -/
theorem improper_compression_asymptotic (n t : Nat) (ht : 1 ≤ t)
    (G : Graph n) (tw : TreewidthAtMost G t) :
    HasSampleCompression G
      ((2 * t + 3) + ceilLog2 (improperPoly t * 3 ^ ((2 * t + 2) / 3))) := by
  have h1 : maxStatesImproper t ≤ improperCap t := maxStatesImproper_le_improperCap t ht
  have h2 : improperCap t ≤ improperPoly t * 3 ^ ((2 * t + 2) / 3) :=
    Nat.mul_le_mul_left _ (maxProd_le_three_pow (2 * t))
  have hb : ceilLog2 (maxStatesImproper t) ≤
      ceilLog2 (improperPoly t * 3 ^ ((2 * t + 2) / 3)) :=
    ceilLog2_le (Nat.le_trans (Nat.le_trans h1 h2) (le_two_pow_ceilLog2 _))
  exact ⟨2 * t + 3, ceilLog2 (maxStatesImproper t), by omega,
         improper_point_budget_2t_plus_3 ht G tw⟩

private theorem maxProd_add_two (m : Nat) (hm : 2 ≤ m) :
    maxProd (m + 2) ≤ 3 * maxProd m := by
  match m with
  | 0 | 1 => omega
  | 2 => decide
  | m + 3 =>
    change 3 * maxProd (m + 2) ≤ 3 * maxProd (m + 3)
    exact Nat.mul_le_mul_left 3 (maxProd_mono (by omega))

private theorem maxProd_add_six (m : Nat) (hm : 2 ≤ m) :
    maxProd (m + 6) = 9 * maxProd m := by
  match m with
  | 0 | 1 => omega
  | k + 2 =>
    have h1 : maxProd (k + 8) = 3 * maxProd (k + 5) := rfl
    have h2 : maxProd (k + 5) = 3 * maxProd (k + 2) := rfl
    rw [show k + 2 + 6 = k + 8 by omega, h1, h2, ← Nat.mul_assoc]

private theorem three_improperPoly_le_eight (t : Nat) (ht : 2 ≤ t) :
    3 * improperPoly (t + 1) ≤ 8 * improperPoly t := by
  match t with
  | 0 | 1 => omega
  | 2 | 3 | 4 | 5 | 6 | 7 | 8 => decide
  | d + 9 =>
    let k := 2 * (d + 9) + 3
    let k' := 2 * (d + 10) + 3
    have hk : 4 * k' ≤ 5 * k := by dsimp [k, k']; omega
    have ht1 : 5 * (2 * (d + 10) + 4) ≤ 6 * (2 * (d + 9) + 4) := by omega
    have ht2 : 5 * (10 * (d + 10) + 20) ≤ 6 * (10 * (d + 9) + 20) := by omega
    have ht3 : 5 * (4 * (d + 10) + 10) ≤ 6 * (4 * (d + 9) + 10) := by omega
    have hk2 : 16 * (k' * k') ≤ 25 * (k * k) := by
      have m := Nat.mul_le_mul hk hk
      rw [mul_pair_rearrange 4 k' 4 k', mul_pair_rearrange 5 k 5 k] at m
      exact m
    have hk3 : 64 * (k' * (k' * k')) ≤ 125 * (k * (k * k)) := by
      have m := Nat.mul_le_mul hk hk2
      rw [mul_pair_rearrange 4 k' 16 (k' * k'), mul_pair_rearrange 5 k 25 (k * k)] at m
      exact m
    have term1 : 320 * ((2 * (d + 10) + 4) * k') ≤ 853 * ((2 * (d + 9) + 4) * k) := by
      have m := Nat.mul_le_mul ht1 hk
      rw [mul_pair_rearrange 5 _ 4 k', mul_pair_rearrange 6 _ 5 k] at m
      omega
    have term2 : 320 * ((10 * (d + 10) + 20) * (k' * k')) ≤
        853 * ((10 * (d + 9) + 20) * (k * k)) := by
      have m := Nat.mul_le_mul ht2 hk2
      rw [mul_pair_rearrange 5 _ 16 (k' * k'), mul_pair_rearrange 6 _ 25 (k * k)] at m
      omega
    have term3 : 320 * ((4 * (d + 10) + 10) * (k' * (k' * k'))) ≤
        853 * ((4 * (d + 9) + 10) * (k * (k * k))) := by
      have m := Nat.mul_le_mul ht3 hk3
      rw [mul_pair_rearrange 5 _ 64 (k' * (k' * k')),
          mul_pair_rearrange 6 _ 125 (k * (k * k))] at m
      omega
    change 3 * ((2 * (d + 10) + 4) * k' + (10 * (d + 10) + 20) * k' * k' +
      (4 * (d + 10) + 10) * k' * k' * k') ≤
      8 * ((2 * (d + 9) + 4) * k + (10 * (d + 9) + 20) * k * k +
      (4 * (d + 9) + 10) * k * k * k)
    rw [Nat.mul_assoc (10 * (d + 10) + 20) k' k',
        Nat.mul_assoc (10 * (d + 9) + 20) k k,
        Nat.mul_assoc (4 * (d + 10) + 10) k' k',
        Nat.mul_assoc (4 * (d + 10) + 10) (k' * k') k',
        Nat.mul_assoc k' k' k',
        Nat.mul_assoc (4 * (d + 9) + 10) k k,
        Nat.mul_assoc (4 * (d + 9) + 10) (k * k) k,
        Nat.mul_assoc k k k]
    omega

private theorem nine_improperPoly_le_64 (t : Nat) (ht : 3 ≤ t) :
    9 * improperPoly (t + 3) ≤ 64 * improperPoly t := by
  match t with
  | 0 | 1 | 2 => omega
  | 3 | 4 | 5 | 6 | 7 | 8 => decide
  | d + 9 =>
    let k := 2 * (d + 9) + 3
    let k' := 2 * (d + 12) + 3
    have hk : 3 * k' ≤ 4 * k := by dsimp [k, k']; omega
    have ht1 : 3 * (2 * (d + 12) + 4) ≤ 4 * (2 * (d + 9) + 4) := by omega
    have ht2 : 3 * (10 * (d + 12) + 20) ≤ 4 * (10 * (d + 9) + 20) := by omega
    have ht3 : 3 * (4 * (d + 12) + 10) ≤ 4 * (4 * (d + 9) + 10) := by omega
    have hk2 : 9 * (k' * k') ≤ 16 * (k * k) := by
      have m := Nat.mul_le_mul hk hk
      rw [mul_pair_rearrange 3 k' 3 k', mul_pair_rearrange 4 k 4 k] at m
      exact m
    have hk3 : 27 * (k' * (k' * k')) ≤ 64 * (k * (k * k)) := by
      have m := Nat.mul_le_mul hk hk2
      rw [mul_pair_rearrange 3 k' 9 (k' * k'), mul_pair_rearrange 4 k 16 (k * k)] at m
      exact m
    have term1 : 81 * ((2 * (d + 12) + 4) * k') ≤ 256 * ((2 * (d + 9) + 4) * k) := by
      have m := Nat.mul_le_mul ht1 hk
      rw [mul_pair_rearrange 3 _ 3 k', mul_pair_rearrange 4 _ 4 k] at m
      omega
    have term2 : 81 * ((10 * (d + 12) + 20) * (k' * k')) ≤
        256 * ((10 * (d + 9) + 20) * (k * k)) := by
      have m := Nat.mul_le_mul ht2 hk2
      rw [mul_pair_rearrange 3 _ 9 (k' * k'), mul_pair_rearrange 4 _ 16 (k * k)] at m
      omega
    have term3 : 81 * ((4 * (d + 12) + 10) * (k' * (k' * k'))) ≤
        256 * ((4 * (d + 9) + 10) * (k * (k * k))) := by
      have m := Nat.mul_le_mul ht3 hk3
      rw [mul_pair_rearrange 3 _ 27 (k' * (k' * k')),
          mul_pair_rearrange 4 _ 64 (k * (k * k))] at m
      omega
    change 9 * ((2 * (d + 12) + 4) * k' + (10 * (d + 12) + 20) * k' * k' +
      (4 * (d + 12) + 10) * k' * k' * k') ≤
      64 * ((2 * (d + 9) + 4) * k + (10 * (d + 9) + 20) * k * k +
      (4 * (d + 9) + 10) * k * k * k)
    rw [Nat.mul_assoc (10 * (d + 12) + 20) k' k',
        Nat.mul_assoc (10 * (d + 9) + 20) k k,
        Nat.mul_assoc (4 * (d + 12) + 10) k' k',
        Nat.mul_assoc (4 * (d + 12) + 10) (k' * k') k',
        Nat.mul_assoc k' k' k',
        Nat.mul_assoc (4 * (d + 9) + 10) k k,
        Nat.mul_assoc (4 * (d + 9) + 10) (k * k) k,
        Nat.mul_assoc k k k]
    omega

theorem improperCap_le_5q_budget (d : Nat) :
    improperCap (d + 9) ≤ 2 ^ (3 * (d + 9) + 2) := by
  induction d with
  | zero => decide
  | succ d ih =>
    have hpoly := three_improperPoly_le_eight (d + 9) (by omega)
    have hmp := maxProd_add_two (2 * (d + 9)) (by omega)
    have hstep : improperCap ((d + 9) + 1) ≤ 8 * improperCap (d + 9) := by
      dsimp [improperCap]
      have h2t : 2 * ((d + 9) + 1) = 2 * (d + 9) + 2 := by omega
      rw [h2t]
      calc
        improperPoly ((d + 9) + 1) * maxProd (2 * (d + 9) + 2)
          ≤ improperPoly ((d + 9) + 1) * (3 * maxProd (2 * (d + 9))) :=
            Nat.mul_le_mul_left _ hmp
        _ = (3 * improperPoly ((d + 9) + 1)) * maxProd (2 * (d + 9)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm _ 3]
        _ ≤ (8 * improperPoly (d + 9)) * maxProd (2 * (d + 9)) :=
            Nat.mul_le_mul_right _ hpoly
        _ = 8 * (improperPoly (d + 9) * maxProd (2 * (d + 9))) := Nat.mul_assoc _ _ _
    have hpow : 2 ^ (3 * (d + 1 + 9) + 2) = 8 * 2 ^ (3 * (d + 9) + 2) := by
      have : 3 * (d + 1 + 9) + 2 = (3 * (d + 9) + 2) + 3 := by omega
      rw [this, Nat.pow_add, Nat.mul_comm]
    rw [hpow, show d + 1 + 9 = (d + 9) + 1 by omega]
    exact Nat.le_trans hstep (Nat.mul_le_mul_left 8 ih)

theorem improperCap_le_4q_budget (d : Nat) :
    improperCap (d + 25) ≤ 2 ^ (2 * (d + 25) + 1) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    match d with
    | 0 | 1 | 2 => decide
    | d + 3 =>
      have prev := ih d (by omega)
      have hpoly := nine_improperPoly_le_64 (d + 25) (by omega)
      have hmp := maxProd_add_six (2 * (d + 25)) (by omega)
      have hstep : improperCap ((d + 25) + 3) ≤ 64 * improperCap (d + 25) := by
        dsimp [improperCap]
        have h2t : 2 * ((d + 25) + 3) = 2 * (d + 25) + 6 := by omega
        rw [h2t, hmp]
        calc
          improperPoly ((d + 25) + 3) * (9 * maxProd (2 * (d + 25)))
            = (9 * improperPoly ((d + 25) + 3)) * maxProd (2 * (d + 25)) := by
                rw [← Nat.mul_assoc, Nat.mul_comm _ 9]
          _ ≤ (64 * improperPoly (d + 25)) * maxProd (2 * (d + 25)) :=
                Nat.mul_le_mul_right _ hpoly
          _ = 64 * (improperPoly (d + 25) * maxProd (2 * (d + 25))) := Nat.mul_assoc _ _ _
      have hpow : 2 ^ (2 * (d + 3 + 25) + 1) = 64 * 2 ^ (2 * (d + 25) + 1) := by
        have : 2 * (d + 3 + 25) + 1 = (2 * (d + 25) + 1) + 6 := by omega
        rw [this, Nat.pow_add, Nat.mul_comm]
      rw [hpow, show d + 3 + 25 = (d + 25) + 3 by omega]
      exact Nat.le_trans hstep (Nat.mul_le_mul_left 64 prev)

private theorem chkImp_2 : checkStatesImproper 2 (2 ^ 11) = true := by decide
private theorem chkImp_3 : checkStatesImproper 3 (2 ^ 11) = true := by decide
private theorem chkImp_4 : checkStatesImproper 4 (2 ^ 14) = true := by decide
private theorem chkImp_5 : checkStatesImproper 5 (2 ^ 17) = true := by decide
private theorem chkImp_6 : checkStatesImproper 6 (2 ^ 20) = true := by decide
private theorem chkImp_7 : checkStatesImproper 7 (2 ^ 23) = true := by decide
private theorem chkImp_8 : checkStatesImproper 8 (2 ^ 26) = true := by decide

private theorem chkImp4_10 : checkStatesImproper 10 (2 ^ 21) = true := by decide
private theorem chkImp4_11 : checkStatesImproper 11 (2 ^ 23) = true := by decide
private theorem chkImp4_12 : checkStatesImproper 12 (2 ^ 25) = true := by decide
private theorem chkImp4_13 : checkStatesImproper 13 (2 ^ 27) = true := by decide
private theorem chkImp4_14 : checkStatesImproper 14 (2 ^ 29) = true := by decide
private theorem chkImp4_15 : checkStatesImproper 15 (2 ^ 31) = true := by decide
private theorem chkImp4_16 : checkStatesImproper 16 (2 ^ 33) = true := by decide
private theorem chkImp4_17 : checkStatesImproper 17 (2 ^ 35) = true := by decide
private theorem chkImp4_18 : checkStatesImproper 18 (2 ^ 37) = true := by decide
private theorem chkImp4_19 : checkStatesImproper 19 (2 ^ 39) = true := by decide
private theorem chkImp4_20 : checkStatesImproper 20 (2 ^ 41) = true := by decide
private theorem chkImp4_21 : checkStatesImproper 21 (2 ^ 43) = true := by decide
private theorem chkImp4_22 : checkStatesImproper 22 (2 ^ 45) = true := by decide
private theorem chkImp4_23 : checkStatesImproper 23 (2 ^ 47) = true := by decide
private theorem chkImp4_24 : checkStatesImproper 24 (2 ^ 49) = true := by decide

/-- `5(t + 1)` general ball sample compression for every `t ≥ 3`. -/
theorem improper_compression_5_ge_3 (n t : Nat) (ht : 3 ≤ t)
    (G : Graph n) (tw : TreewidthAtMost G t) : HasSampleCompression G (5 * (t + 1)) := by
  match t with
  | 0 | 1 | 2 => omega
  | 3 =>
    have hb : ceilLog2 (maxStatesImproper 3) ≤ 11 :=
      ceilLog2_le (maxStatesImproper_le_of_check (by decide) chkImp_3)
    exact ⟨9, ceilLog2 (maxStatesImproper 3), by omega, improper_point_budget_2t_plus_3 (by decide) G tw⟩
  | 4 =>
    have hb : ceilLog2 (maxStatesImproper 4) ≤ 14 :=
      ceilLog2_le (maxStatesImproper_le_of_check (by decide) chkImp_4)
    exact ⟨11, ceilLog2 (maxStatesImproper 4), by omega, improper_point_budget_2t_plus_3 (by decide) G tw⟩
  | 5 =>
    have hb : ceilLog2 (maxStatesImproper 5) ≤ 17 :=
      ceilLog2_le (maxStatesImproper_le_of_check (by decide) chkImp_5)
    exact ⟨13, ceilLog2 (maxStatesImproper 5), by omega, improper_point_budget_2t_plus_3 (by decide) G tw⟩
  | 6 =>
    have hb : ceilLog2 (maxStatesImproper 6) ≤ 20 :=
      ceilLog2_le (maxStatesImproper_le_of_check (by decide) chkImp_6)
    exact ⟨15, ceilLog2 (maxStatesImproper 6), by omega, improper_point_budget_2t_plus_3 (by decide) G tw⟩
  | 7 =>
    have hb : ceilLog2 (maxStatesImproper 7) ≤ 23 :=
      ceilLog2_le (maxStatesImproper_le_of_check (by decide) chkImp_7)
    exact ⟨17, ceilLog2 (maxStatesImproper 7), by omega, improper_point_budget_2t_plus_3 (by decide) G tw⟩
  | 8 =>
    have hb : ceilLog2 (maxStatesImproper 8) ≤ 26 :=
      ceilLog2_le (maxStatesImproper_le_of_check (by decide) chkImp_8)
    exact ⟨19, ceilLog2 (maxStatesImproper 8), by omega, improper_point_budget_2t_plus_3 (by decide) G tw⟩
  | d + 9 =>
    have hle : maxStatesImproper (d + 9) ≤ 2 ^ (3 * (d + 9) + 2) :=
      Nat.le_trans (maxStatesImproper_le_improperCap (d + 9) (by omega))
        (improperCap_le_5q_budget d)
    have hb : ceilLog2 (maxStatesImproper (d + 9)) ≤ 3 * (d + 9) + 2 := ceilLog2_le hle
    exact ⟨2 * (d + 9) + 3, ceilLog2 (maxStatesImproper (d + 9)), by omega,
           improper_point_budget_2t_plus_3 (by omega) G tw⟩

/-- Uniform `6(t + 1)` general ball sample compression for all `t ≥ 0`. -/
theorem improper_compression_6 (n t : Nat) (hn : 1 ≤ n)
    (G : Graph n) (tw : TreewidthAtMost G t) : HasSampleCompression G (6 * (t + 1)) := by
  let base : Fin n := ⟨0, hn⟩
  match t with
  | 0 =>
    obtain ⟨C⟩ := width_zero base tw
    exact ⟨1, 0, by decide, ⟨LowerBound.ProperCompression.toSampleCompression C⟩⟩
  | 1 =>
    obtain ⟨C⟩ := width_one base tw
    exact ⟨2, 1, by decide, ⟨LowerBound.ProperCompression.toSampleCompression C⟩⟩
  | 2 =>
    have hb : ceilLog2 (maxStatesImproper 2) ≤ 11 :=
      ceilLog2_le (maxStatesImproper_le_of_check (by decide) chkImp_2)
    exact ⟨7, ceilLog2 (maxStatesImproper 2), by omega, improper_point_budget_2t_plus_3 (by decide) G tw⟩
  | d + 3 =>
    obtain ⟨k, b, hle, hne⟩ := improper_compression_5_ge_3 n (d + 3) (by omega) G tw
    exact ⟨k, b, by omega, hne⟩

/-- `4(t + 1)` general ball sample compression for every `t ≥ 10` (and `t ∈ {0, 1}`). -/
theorem improper_compression_4_ge_10 (n t : Nat) (ht : 10 ≤ t)
    (G : Graph n) (tw : TreewidthAtMost G t) : HasSampleCompression G (4 * (t + 1)) := by
  match t with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => omega
  | 10 =>
    have hb : ceilLog2 (maxStatesImproper 10) ≤ 21 :=
      ceilLog2_le (maxStatesImproper_le_of_check (by decide) chkImp4_10)
    exact ⟨23, ceilLog2 (maxStatesImproper 10), by omega, improper_point_budget_2t_plus_3 (by decide) G tw⟩
  | 11 =>
    have hb : ceilLog2 (maxStatesImproper 11) ≤ 23 :=
      ceilLog2_le (maxStatesImproper_le_of_check (by decide) chkImp4_11)
    exact ⟨25, ceilLog2 (maxStatesImproper 11), by omega, improper_point_budget_2t_plus_3 (by decide) G tw⟩
  | 12 =>
    have hb : ceilLog2 (maxStatesImproper 12) ≤ 25 :=
      ceilLog2_le (maxStatesImproper_le_of_check (by decide) chkImp4_12)
    exact ⟨27, ceilLog2 (maxStatesImproper 12), by omega, improper_point_budget_2t_plus_3 (by decide) G tw⟩
  | 13 =>
    have hb : ceilLog2 (maxStatesImproper 13) ≤ 27 :=
      ceilLog2_le (maxStatesImproper_le_of_check (by decide) chkImp4_13)
    exact ⟨29, ceilLog2 (maxStatesImproper 13), by omega, improper_point_budget_2t_plus_3 (by decide) G tw⟩
  | 14 =>
    have hb : ceilLog2 (maxStatesImproper 14) ≤ 29 :=
      ceilLog2_le (maxStatesImproper_le_of_check (by decide) chkImp4_14)
    exact ⟨31, ceilLog2 (maxStatesImproper 14), by omega, improper_point_budget_2t_plus_3 (by decide) G tw⟩
  | 15 =>
    have hb : ceilLog2 (maxStatesImproper 15) ≤ 31 :=
      ceilLog2_le (maxStatesImproper_le_of_check (by decide) chkImp4_15)
    exact ⟨33, ceilLog2 (maxStatesImproper 15), by omega, improper_point_budget_2t_plus_3 (by decide) G tw⟩
  | 16 =>
    have hb : ceilLog2 (maxStatesImproper 16) ≤ 33 :=
      ceilLog2_le (maxStatesImproper_le_of_check (by decide) chkImp4_16)
    exact ⟨35, ceilLog2 (maxStatesImproper 16), by omega, improper_point_budget_2t_plus_3 (by decide) G tw⟩
  | 17 =>
    have hb : ceilLog2 (maxStatesImproper 17) ≤ 35 :=
      ceilLog2_le (maxStatesImproper_le_of_check (by decide) chkImp4_17)
    exact ⟨37, ceilLog2 (maxStatesImproper 17), by omega, improper_point_budget_2t_plus_3 (by decide) G tw⟩
  | 18 =>
    have hb : ceilLog2 (maxStatesImproper 18) ≤ 37 :=
      ceilLog2_le (maxStatesImproper_le_of_check (by decide) chkImp4_18)
    exact ⟨39, ceilLog2 (maxStatesImproper 18), by omega, improper_point_budget_2t_plus_3 (by decide) G tw⟩
  | 19 =>
    have hb : ceilLog2 (maxStatesImproper 19) ≤ 39 :=
      ceilLog2_le (maxStatesImproper_le_of_check (by decide) chkImp4_19)
    exact ⟨41, ceilLog2 (maxStatesImproper 19), by omega, improper_point_budget_2t_plus_3 (by decide) G tw⟩
  | 20 =>
    have hb : ceilLog2 (maxStatesImproper 20) ≤ 41 :=
      ceilLog2_le (maxStatesImproper_le_of_check (by decide) chkImp4_20)
    exact ⟨43, ceilLog2 (maxStatesImproper 20), by omega, improper_point_budget_2t_plus_3 (by decide) G tw⟩
  | 21 =>
    have hb : ceilLog2 (maxStatesImproper 21) ≤ 43 :=
      ceilLog2_le (maxStatesImproper_le_of_check (by decide) chkImp4_21)
    exact ⟨45, ceilLog2 (maxStatesImproper 21), by omega, improper_point_budget_2t_plus_3 (by decide) G tw⟩
  | 22 =>
    have hb : ceilLog2 (maxStatesImproper 22) ≤ 45 :=
      ceilLog2_le (maxStatesImproper_le_of_check (by decide) chkImp4_22)
    exact ⟨47, ceilLog2 (maxStatesImproper 22), by omega, improper_point_budget_2t_plus_3 (by decide) G tw⟩
  | 23 =>
    have hb : ceilLog2 (maxStatesImproper 23) ≤ 47 :=
      ceilLog2_le (maxStatesImproper_le_of_check (by decide) chkImp4_23)
    exact ⟨49, ceilLog2 (maxStatesImproper 23), by omega, improper_point_budget_2t_plus_3 (by decide) G tw⟩
  | 24 =>
    have hb : ceilLog2 (maxStatesImproper 24) ≤ 49 :=
      ceilLog2_le (maxStatesImproper_le_of_check (by decide) chkImp4_24)
    exact ⟨51, ceilLog2 (maxStatesImproper 24), by omega, improper_point_budget_2t_plus_3 (by decide) G tw⟩
  | d + 25 =>
    have hle : maxStatesImproper (d + 25) ≤ 2 ^ (2 * (d + 25) + 1) :=
      Nat.le_trans (maxStatesImproper_le_improperCap (d + 25) (by omega))
        (improperCap_le_4q_budget d)
    have hb : ceilLog2 (maxStatesImproper (d + 25)) ≤ 2 * (d + 25) + 1 := ceilLog2_le hle
    exact ⟨2 * (d + 25) + 3, ceilLog2 (maxStatesImproper (d + 25)), by omega,
           improper_point_budget_2t_plus_3 (by omega) G tw⟩

end ImproperVsProperSeparation
end Research.Compact.Improved7
