import Research.Proofs.Lead.LowerBound

namespace Research.Compact.ForestExact2
open Lead Forest1 LowerBound

/-!
# Exact Zero-Bit `(k, b) = (2, 0)` Proper Ball Compression for Forests & Exact Integer Tightness

1. **Exact Zero-Bit `(k, b) = (2, 0)` Proper Ball Compression for Forests (`t = 1`)**:
   Eliminates the `1` auxiliary disambiguation bit from `ForestWidthOne.width_one` (`(2, 1)`,
   total size `3`) to establish `Nonempty (ProperCompression n G 2 0)` and
   `HasProperCompression G 2` for every `1 ≤ n` and every `G : Graph n` with
   `TreewidthAtMost G 1`.

   When `s.pos` has odd positive diameter `d = dist(u, v) = 2m + 1` (`u.val < v.val`) along the
   unique shortest path `P = [w_0, ..., w_{2m+1}]` in the tree component:
   - **Subcase A (`Realizes B₀ s`, where `B₀ = Ball G w_m (m + 1)`)**:
     Encode as the 2-positive, 0-negative sample `({u, v}, ∅)` with `[]` bits; the decoder
     on any `({u, v}, ∅)` (`u.val < v.val`) of odd distance `2m + 1` outputs `Ball G w_m (m + 1)`.
   - **Subcase B (`¬ Realizes B₀ s`)**:
     Since `Subset s.pos B₀` always holds, there exists a negative witness `z ∈ s.neg` with
     `B₀ z` (`dist(w_m, z) ≤ m + 1`), while `B₁ = Ball G w_{m+1} (m + 1)` realizes `s` and
     therefore avoids `z` (`dist(w_{m+1}, z) ≥ m + 2`). Across the bridge `w_m -- w_{m+1}`,
     this forces `dist(w_m, z) = m + 1`, `dist(w_{m+1}, z) = m + 2`, and exact even distance
     `L = dist(v, z) = 2m + 2 ≥ 2` with `w_{m+1}` at step `m = L / 2 - 1` along the unique
     geodesic from `v` to `z`. Encode as the mixed 1-positive, 1-negative sample `({v}, {z})`
     with `[]` bits (`sampleSize ≤ 2`, `bits = 0`), which never collides with any pure-positive
     or empty message and uniquely decodes to `B₁ = Ball G w_{m+1} (m + 1)`.

2. **Exact Integer Tightness at `t = 0` and `t = 1`**:
   Combining `(1, 0)` at `t = 0` and `(2, 0)` at `t = 1` with `LowerBound.lean` certifies that:
   - At `t = 0`, the worst-case optimal proper (and improper) point budget and total budget are
     both **exact `1`**.
   - At `t = 1`, the worst-case optimal proper (and improper) point budget and total budget are
     both **exact `2`**.
-/

section GeodesicHelpers

private theorem dist_self_zero {n : Nat} (G : Graph n) (x : Fin n) : dist G x x = 0 :=
  Nat.eq_zero_of_le_zero ((dist_spec ⟨0, rfl⟩).2 0 rfl)

private theorem dist_symm_of_reach {n : Nat} {G : Graph n} {x y : Fin n}
    (h : ∃ k, Within G k x y) : dist G x y = dist G y x := by
  have hyx : ∃ k, Within G k y x := ⟨h.choose, within_reverse h.choose_spec⟩
  apply Nat.le_antisymm
  · exact (dist_spec h).2 _ (within_reverse (dist_spec hyx).1)
  · exact (dist_spec hyx).2 _ (within_reverse (dist_spec h).1)

private theorem within_one_iff {n : Nat} {G : Graph n} {u v : Fin n} :
    Within G 1 u v ↔ u = v ∨ G.adj u v := by
  constructor
  · rintro (h0 | ⟨x, hux, hxv⟩)
    · exact Or.inl h0
    · cases hxv; exact Or.inr hux
  · rintro (rfl | huv)
    · exact Or.inl rfl
    · exact Or.inr ⟨v, huv, rfl⟩

/-- Any vertex `x` satisfying `dist(u, x) = i` and `dist(x, v) = d - i` on a forest geodesic
    `P` of length `d + 1` from `u` to `v` coincides with `P[i]`. -/
private theorem proj_eq_of_on_geodesic {n : Nat} {G : Graph n} {u v : Fin n} {d : Nat}
    {P : List (Fin n)} (hPlen : P.length = d + 1)
    (hPproj : ∀ z : Fin n, (∃ k, Within G k u z) →
      ∃ (j : Nat) (hj : j < P.length),
        (∃ k, Within G k (P[j]'hj) z) ∧
        dist G u z = j + dist G (P[j]'hj) z ∧
        dist G z v = (d - j) + dist G (P[j]'hj) z)
    {x : Fin n} (hx : ∃ k, Within G k u x)
    (i : Nat) (hdux : dist G u x = i) (hdxv : dist G x v = d - i)
    (hi : i < P.length) : P[i]'hi = x := by
  obtain ⟨j, hj, hr_Pjx, eq1, eq2⟩ := hPproj x hx
  have hji : j = i := by omega
  have hd0 : dist G (P[j]'hj) x = 0 := by omega
  have hw0 : Within G 0 (P[j]'hj) x := hd0 ▸ (dist_spec hr_Pjx).1
  subst hji
  exact hw0

private theorem geodesic_vertex_dists {n : Nat} {G : Graph n} {u v : Fin n} {d : Nat}
    (hreach_uv : ∃ k, Within G k u v) (hd_eq : dist G u v = d)
    {P : List (Fin n)} (hPlen : P.length = d + 1)
    (hPseg : ∀ (i j : Nat) (hi : i < P.length) (hj : j < P.length),
      Within G (if i ≤ j then j - i else i - j) (P[i]'hi) (P[j]'hj))
    (hPproj : ∀ z : Fin n, (∃ k, Within G k u z) →
      ∃ (j : Nat) (hj : j < P.length),
        (∃ k, Within G k (P[j]'hj) z) ∧
        dist G u z = j + dist G (P[j]'hj) z ∧
        dist G z v = (d - j) + dist G (P[j]'hj) z)
    (i : Nat) (hi : i < P.length) :
    Within G i u (P[i]'hi) ∧ Within G (d - i) (P[i]'hi) v ∧
      dist G u (P[i]'hi) = i ∧ dist G (P[i]'hi) v = d - i := by
  have hP0 : P[0]'(by omega) = u :=
    proj_eq_of_on_geodesic hPlen hPproj ⟨0, rfl⟩ 0 (dist_self_zero G u)
      (by rw [Nat.sub_zero, hd_eq]) (by omega)
  have hPd : P[d]'(by omega) = v :=
    proj_eq_of_on_geodesic hPlen hPproj hreach_uv d hd_eq
      (by rw [Nat.sub_self, dist_self_zero]) (by omega)
  have hw_ui : Within G i u (P[i]'hi) := by
    have hseg := hPseg 0 i (by omega) hi
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, hP0] at hseg
    exact hseg
  have hw_iv : Within G (d - i) (P[i]'hi) v := by
    have hseg := hPseg i d hi (by omega)
    have hle : i ≤ d := by omega
    simp only [hle, ↓reduceIte, hPd] at hseg
    exact hseg
  have le1 : dist G u (P[i]'hi) ≤ i := (dist_spec ⟨i, hw_ui⟩).2 i hw_ui
  have le2 : dist G (P[i]'hi) v ≤ d - i := (dist_spec ⟨d - i, hw_iv⟩).2 (d - i) hw_iv
  have hj := within_join (dist_spec ⟨i, hw_ui⟩).1 (dist_spec ⟨d - i, hw_iv⟩).1
  have ge : d ≤ dist G u (P[i]'hi) + dist G (P[i]'hi) v :=
    hd_eq ▸ (dist_spec hreach_uv).2 _ hj
  exact ⟨hw_ui, hw_iv, by omega, by omega⟩

private theorem geodesic_step_adj {n : Nat} {G : Graph n} {u v : Fin n} {d : Nat}
    (hreach_uv : ∃ k, Within G k u v) (hd_eq : dist G u v = d)
    {P : List (Fin n)} (hPlen : P.length = d + 1)
    (hPseg : ∀ (i j : Nat) (hi : i < P.length) (hj : j < P.length),
      Within G (if i ≤ j then j - i else i - j) (P[i]'hi) (P[j]'hj))
    (hPproj : ∀ z : Fin n, (∃ k, Within G k u z) →
      ∃ (j : Nat) (hj : j < P.length),
        (∃ k, Within G k (P[j]'hj) z) ∧
        dist G u z = j + dist G (P[j]'hj) z ∧
        dist G z v = (d - j) + dist G (P[j]'hj) z)
    (i : Nat) (hi1 : i + 1 < P.length) :
    G.adj (P[i]'(by omega)) (P[i + 1]'hi1) := by
  have hseg := hPseg i (i + 1) (by omega) hi1
  have hle : i ≤ i + 1 := Nat.le_succ i
  have hsub : i + 1 - i = 1 := by omega
  rw [if_pos hle, hsub] at hseg
  rcases within_one_iff.mp hseg with heq | hadj
  · have d1 := (geodesic_vertex_dists hreach_uv hd_eq hPlen hPseg hPproj i (by omega)).2.2.1
    have d2 := (geodesic_vertex_dists hreach_uv hd_eq hPlen hPseg hPproj (i + 1) hi1).2.2.1
    rw [heq] at d1
    omega
  · exact hadj

/-- Across a bridge `w₀ -- w₁` with `v` on the `w₁`-side at `dist(w₁, v) = ρ`,
    `dist(w₀, v) = ρ + 1`, and `z` satisfying `Within G (ρ + 1) w₀ z` but
    `¬ Within G (ρ + 1) w₁ z`, we have exact distances `dist(v, z) = 2ρ + 2`,
    `dist(v, w₁) = ρ`, and `dist(w₁, z) = ρ + 2`. -/
private theorem odd_bridge_negative_witness {n : Nat} {G : Graph n}
    {w₀ w₁ v z : Fin n} (ρ : Nat)
    (hbr : IsBridge G w₀ w₁)
    (hw_w₀z : Within G (ρ + 1) w₀ z)
    (hnw_w₁z : ¬ Within G (ρ + 1) w₁ z)
    (hw_w₀v : Within G (ρ + 1) w₀ v)
    (hw_w₁v : Within G ρ w₁ v)
    (hdw₀v : dist G w₀ v = ρ + 1)
    (hdw₁v : dist G w₁ v = ρ) :
    (∃ k, Within G k v z) ∧ (∃ k, Within G k v w₁) ∧
      dist G v z = 2 * ρ + 2 ∧
      dist G v w₁ = (dist G v z) / 2 - 1 ∧
      dist G w₁ z = dist G v z - ((dist G v z) / 2 - 1) ∧
      (2 ≤ dist G v z ∧ (dist G v z) % 2 = 0) := by
  have hreach_w₀z : ∃ k, Within G k w₀ z := ⟨ρ + 1, hw_w₀z⟩
  have hdw₀z_le : dist G w₀ z ≤ ρ + 1 := (dist_spec hreach_w₀z).2 (ρ + 1) hw_w₀z
  have hw_w₁w₀ : Within G 1 w₁ w₀ :=
    Or.inr ⟨w₀, G.symmetric w₀ w₁ hbr.1, rfl⟩
  have hreach_w₁z : ∃ k, Within G k w₁ z :=
    ⟨1 + (ρ + 1), within_join hw_w₁w₀ hw_w₀z⟩
  have hdw₁z_le : dist G w₁ z ≤ 1 + dist G w₀ z :=
    (dist_spec hreach_w₁z).2 _ (within_join hw_w₁w₀ (dist_spec hreach_w₀z).1)
  have hdw₁z_ge : ρ + 2 ≤ dist G w₁ z := by
    apply Classical.byContradiction
    intro hlt
    exact hnw_w₁z (within_mono (dist_spec hreach_w₁z).1 (by omega))
  have hdw₀z_eq : dist G w₀ z = ρ + 1 := by omega
  have hdw₁z_eq : dist G w₁ z = ρ + 2 := by omega
  have hreach_vw₁ : ∃ k, Within G k v w₁ := ⟨ρ, within_reverse hw_w₁v⟩
  have hreach_vw₀ : ∃ k, Within G k v w₀ := ⟨ρ + 1, within_reverse hw_w₀v⟩
  have hdvw₁ : dist G v w₁ = ρ := (dist_symm_of_reach hreach_vw₁).trans hdw₁v
  have hdvw₀ : dist G v w₀ = ρ + 1 := (dist_symm_of_reach hreach_vw₀).trans hdw₀v
  have hz_comp : CompA G w₀ w₁ z := by
    apply Classical.byContradiction
    intro hnz_comp
    have hdeq := bridge_dist_eq hbr (compA_self G w₀ w₁) hnz_comp hreach_w₀z
    omega
  have hv_not_comp : ¬ CompA G w₀ w₁ v := by
    intro hv_comp
    have hdeq := bridge_dist_eq hbr hv_comp (not_compA_other hbr) hreach_vw₁
    omega
  have hreach_vz : ∃ k, Within G k v z :=
    ⟨(ρ + 1) + (ρ + 1), within_join (within_reverse hw_w₀v) hw_w₀z⟩
  have hreach_zv : ∃ k, Within G k z v :=
    ⟨hreach_vz.choose, within_reverse hreach_vz.choose_spec⟩
  have hdzw₀ : dist G z w₀ = ρ + 1 :=
    (dist_symm_of_reach ⟨ρ + 1, within_reverse hw_w₀z⟩).trans hdw₀z_eq
  have hdzv : dist G z v = 2 * ρ + 2 := by
    have hdeq := bridge_dist_eq hbr hz_comp hv_not_comp hreach_zv
    omega
  have hdvz : dist G v z = 2 * ρ + 2 := (dist_symm_of_reach hreach_vz).trans hdzv
  refine ⟨hreach_vz, hreach_vw₁, hdvz, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega

private noncomputable def geodesicList {n : Nat} {G : Graph n}
    (hbridge : ∀ a b : Fin n, G.adj a b → IsBridge G a b)
    (u v : Fin n) (hreach : ∃ k, Within G k u v) (hpos : 1 ≤ dist G u v) : List (Fin n) :=
  (forest_geodesic_projection (fun h => hbridge _ _ h) (dist G u v) hreach rfl hpos).choose

private theorem geodesicList_spec {n : Nat} {G : Graph n}
    (hbridge : ∀ a b : Fin n, G.adj a b → IsBridge G a b)
    (u v : Fin n) (hreach : ∃ k, Within G k u v) (hpos : 1 ≤ dist G u v) :
    (geodesicList hbridge u v hreach hpos).length = dist G u v + 1 ∧
    (∀ (i j : Nat)
      (hi : i < (geodesicList hbridge u v hreach hpos).length)
      (hj : j < (geodesicList hbridge u v hreach hpos).length),
      Within G (if i ≤ j then j - i else i - j)
        ((geodesicList hbridge u v hreach hpos)[i]'hi)
        ((geodesicList hbridge u v hreach hpos)[j]'hj)) ∧
    (∀ z : Fin n, (∃ k, Within G k u z) →
      ∃ (j : Nat) (hj : j < (geodesicList hbridge u v hreach hpos).length),
        (∃ k, Within G k ((geodesicList hbridge u v hreach hpos)[j]'hj) z) ∧
        dist G u z = j + dist G ((geodesicList hbridge u v hreach hpos)[j]'hj) z ∧
        dist G z v = (dist G u v - j) + dist G ((geodesicList hbridge u v hreach hpos)[j]'hj) z) :=
  (forest_geodesic_projection (fun h => hbridge _ _ h) (dist G u v) hreach rfl hpos).choose_spec

end GeodesicHelpers

section ForestExactTwoZeroScheme

private def pairSample {n : Nat} (u v : Fin n) : Sample n :=
  ⟨fun x => x = u ∨ x = v, fun _ => False, fun _ h => h.2⟩

private def mixedSample {n : Nat} (p z : Fin n) (hne : p ≠ z) : Sample n :=
  ⟨fun x => x = p, fun x => x = z, fun _ ⟨hp, hz⟩ => hne (hp.symm.trans hz)⟩

private inductive ForestExactOrigin {n : Nat} (G : Graph n) where
  | posPair (u v : Fin n) (ord : u.val ≤ v.val) (reach : ∃ k, Within G k u v)
  | mixedPair (p z : Fin n) (ne : p ≠ z) (reach : ∃ k, Within G k p z)
      (even_ge2 : 2 ≤ dist G p z ∧ (dist G p z) % 2 = 0)

private def ForestExactOrigin.msg {n : Nat} {G : Graph n} : ForestExactOrigin G → Msg n
  | .posPair u v _ _ => (pairSample u v, [])
  | .mixedPair p z hne _ _ => (mixedSample p z hne, [])

private theorem forestExactOrigin_msg_inj {n : Nat} {G : Graph n}
    {q o : ForestExactOrigin G} (hmsg : q.msg = o.msg) : q = o := by
  cases q with
  | posPair qu qv qord qreach =>
    cases o with
    | mixedPair p z hne hreach heven =>
      have hneg : ¬ (mixedSample p z hne).neg z := by
        have h1 : (pairSample qu qv).neg = (mixedSample p z hne).neg :=
          congrArg (fun m : Msg n => m.1.neg) hmsg
        rw [← h1]
        exact id
      exact False.elim (hneg rfl)
    | posPair u v hord hreach =>
      have hpos_eq : (pairSample qu qv).pos = (pairSample u v).pos :=
        congrArg (fun m : Msg n => m.1.pos) hmsg
      have hqu_mem : qu = u ∨ qu = v := by
        have : (pairSample qu qv).pos qu := Or.inl rfl
        rw [hpos_eq] at this; exact this
      have hqv_mem : qv = u ∨ qv = v := by
        have : (pairSample qu qv).pos qv := Or.inr rfl
        rw [hpos_eq] at this; exact this
      have hu_mem : u = qu ∨ u = qv := by
        have : (pairSample u v).pos u := Or.inl rfl
        rw [← hpos_eq] at this; exact this
      have hv_mem : v = qu ∨ v = qv := by
        have : (pairSample u v).pos v := Or.inr rfl
        rw [← hpos_eq] at this; exact this
      by_cases huv : u = v
      · subst huv
        have hqu : qu = u := hqu_mem.elim id id
        have hqv : qv = u := hqv_mem.elim id id
        subst hqu; subst hqv; rfl
      · have hquv_ne : qu ≠ qv := by
          intro heq
          rcases hu_mem with h1 | h1 <;> rcases hv_mem with h2 | h2
          · exact huv (h1.trans h2.symm)
          · exact huv (h1.trans (heq.trans h2.symm))
          · exact huv (h1.trans (heq.symm.trans h2.symm))
          · exact huv (h1.trans h2.symm)
        have hord_uv : u.val < v.val := by have := Fin.val_ne_of_ne huv; omega
        have hord_q : qu.val < qv.val := by have := Fin.val_ne_of_ne hquv_ne; omega
        rcases hqu_mem with h1 | h1 <;> rcases hqv_mem with h2 | h2
        · exact False.elim (hquv_ne (h1.trans h2.symm))
        · subst h1; subst h2; rfl
        · rw [h1, h2] at hord_q; omega
        · exact False.elim (hquv_ne (h1.trans h2.symm))
  | mixedPair qp qz qne qreach qeven =>
    cases o with
    | posPair u v hord hreach =>
      have hneg : ¬ (mixedSample qp qz qne).neg qz := by
        have h1 : (mixedSample qp qz qne).neg = (pairSample u v).neg :=
          congrArg (fun m : Msg n => m.1.neg) hmsg
        rw [h1]
        exact id
      exact False.elim (hneg rfl)
    | mixedPair p z hne hreach heven =>
      have hpos_eq : (mixedSample qp qz qne).pos = (mixedSample p z hne).pos :=
        congrArg (fun m : Msg n => m.1.pos) hmsg
      have hneg_eq : (mixedSample qp qz qne).neg = (mixedSample p z hne).neg :=
        congrArg (fun m : Msg n => m.1.neg) hmsg
      have hqp : qp = p := by
        have : (mixedSample qp qz qne).pos qp := rfl
        rw [hpos_eq] at this; exact this
      have hqz : qz = z := by
        have : (mixedSample qp qz qne).neg qz := rfl
        rw [hneg_eq] at this; exact this
      subst hqp; subst hqz; rfl

private theorem pos_dist_of_ne {n : Nat} {G : Graph n} {u v : Fin n}
    (hreach : ∃ k, Within G k u v) (hne : u ≠ v) : 1 ≤ dist G u v := by
  have hd := (dist_spec hreach).1
  cases hd_eq : dist G u v with
  | zero => rw [hd_eq] at hd; exact False.elim (hne hd)
  | succ _ => omega

private noncomputable def forestExactBall {n : Nat} {G : Graph n}
    (hbridge : ∀ a b : Fin n, G.adj a b → IsBridge G a b) :
    ForestExactOrigin G → VertexSet n
  | .posPair u v _ hreach =>
    if heq : u = v then
      Ball G u 0
    else
      let P := geodesicList hbridge u v hreach (pos_dist_of_ne hreach heq)
      have hPlen : P.length = dist G u v + 1 :=
        (geodesicList_spec hbridge u v hreach (pos_dist_of_ne hreach heq)).1
      if (dist G u v) % 2 = 0 then
        Ball G (P[(dist G u v) / 2]'(by omega)) (Int.ofNat ((dist G u v) / 2))
      else
        Ball G (P[(dist G u v) / 2]'(by omega)) (Int.ofNat ((dist G u v) / 2 + 1))
  | .mixedPair p z _ hreach heven =>
    let Q := geodesicList hbridge p z hreach (by omega)
    have hQlen : Q.length = dist G p z + 1 :=
      (geodesicList_spec hbridge p z hreach (by omega)).1
    Ball G (Q[(dist G p z) / 2 - 1]'(by omega)) (Int.ofNat ((dist G p z) / 2))

private theorem forestExactBall_isBall {n : Nat} {G : Graph n}
    (hbridge : ∀ a b : Fin n, G.adj a b → IsBridge G a b)
    (o : ForestExactOrigin G) : IsBall G (forestExactBall hbridge o) := by
  cases o with
  | posPair u v ord hreach =>
    dsimp only [forestExactBall]
    by_cases heq : u = v
    · rw [dif_pos heq]; exact ⟨u, 0, fun _ => Iff.rfl⟩
    · rw [dif_neg heq]
      split <;> exact ⟨_, _, fun _ => Iff.rfl⟩
  | mixedPair p z hne hreach heven =>
    dsimp only [forestExactBall]
    exact ⟨_, _, fun _ => Iff.rfl⟩

private theorem forestExactBall_posPair_self {n : Nat} {G : Graph n}
    (hbridge : ∀ a b : Fin n, G.adj a b → IsBridge G a b)
    (u : Fin n) (hord : u.val ≤ u.val) (hreach : ∃ k, Within G k u u) :
    forestExactBall hbridge (.posPair u u hord hreach) = Ball G u 0 := by
  dsimp only [forestExactBall]
  rw [dif_pos rfl]

private theorem forestExactBall_posPair_even {n : Nat} {G : Graph n}
    (hbridge : ∀ a b : Fin n, G.adj a b → IsBridge G a b)
    (u v : Fin n) (hord : u.val ≤ v.val) (hreach : ∃ k, Within G k u v)
    (hne : u ≠ v) (heven : (dist G u v) % 2 = 0) (hpos : 1 ≤ dist G u v)
    (hlt : (dist G u v) / 2 < (geodesicList hbridge u v hreach hpos).length) :
    forestExactBall hbridge (.posPair u v hord hreach) =
      Ball G ((geodesicList hbridge u v hreach hpos)[(dist G u v) / 2]'hlt)
        (Int.ofNat ((dist G u v) / 2)) := by
  dsimp only [forestExactBall]
  rw [dif_neg hne, if_pos heven]

private theorem forestExactBall_posPair_odd {n : Nat} {G : Graph n}
    (hbridge : ∀ a b : Fin n, G.adj a b → IsBridge G a b)
    (u v : Fin n) (hord : u.val ≤ v.val) (hreach : ∃ k, Within G k u v)
    (hne : u ≠ v) (hodd : ¬ (dist G u v) % 2 = 0) (hpos : 1 ≤ dist G u v)
    (hlt : (dist G u v) / 2 < (geodesicList hbridge u v hreach hpos).length) :
    forestExactBall hbridge (.posPair u v hord hreach) =
      Ball G ((geodesicList hbridge u v hreach hpos)[(dist G u v) / 2]'hlt)
        (Int.ofNat ((dist G u v) / 2 + 1)) := by
  dsimp only [forestExactBall]
  rw [dif_neg hne, if_neg hodd]

private theorem forestExactBall_mixedPair_eq {n : Nat} {G : Graph n}
    (hbridge : ∀ a b : Fin n, G.adj a b → IsBridge G a b)
    (p z : Fin n) (hne : p ≠ z) (hreach : ∃ k, Within G k p z)
    (heven : 2 ≤ dist G p z ∧ (dist G p z) % 2 = 0)
    (w : Fin n) (hw_reach : ∃ k, Within G k p w)
    (hd_pw : dist G p w = (dist G p z) / 2 - 1)
    (hd_wz : dist G w z = dist G p z - ((dist G p z) / 2 - 1)) :
    forestExactBall hbridge (.mixedPair p z hne hreach heven) =
      Ball G w (Int.ofNat ((dist G p z) / 2)) := by
  have hpos : 1 ≤ dist G p z := by omega
  obtain ⟨hQlen, _, hQproj⟩ := geodesicList_spec hbridge p z hreach hpos
  have hlt : (dist G p z) / 2 - 1 < (geodesicList hbridge p z hreach hpos).length := by omega
  have hcenter : (geodesicList hbridge p z hreach hpos)[(dist G p z) / 2 - 1]'hlt = w :=
    proj_eq_of_on_geodesic hQlen hQproj hw_reach ((dist G p z) / 2 - 1) hd_pw hd_wz hlt
  dsimp only [forestExactBall]
  rw [← hcenter]

private theorem half_two_mul_add_two (ρ : Nat) : (2 * ρ + 2) / 2 = ρ + 1 := by omega

private theorem max_pos_diameter {n : Nat} (G : Graph n) (s : Sample n)
    {x₀ : Fin n} (hx₀ : s.pos x₀) :
    ∃ maxD u v,
      s.pos u ∧ s.pos v ∧ u.val ≤ v.val ∧ dist G u v = maxD ∧
      (∀ x y, s.pos x → s.pos y → (∃ k, Within G k x y) → dist G x y ≤ maxD) := by
  let pairs : List (Fin n × Fin n) :=
    (elems s.pos).flatMap fun x => (elems s.pos).map fun y => (x, y)
  obtain ⟨maxD, hmaxD_def⟩ : ∃ maxD,
      (pairs.map fun xy => dist G xy.1 xy.2).foldl Nat.max 0 = maxD := ⟨_, rfl⟩
  have hmax_att : ∃ u₀ v₀, s.pos u₀ ∧ s.pos v₀ ∧ dist G u₀ v₀ = maxD := by
    have hatt : ∀ (xs : List (Fin n × Fin n)) (init : Nat),
        (∃ a b, s.pos a ∧ s.pos b ∧ dist G a b = init) →
        (∀ p ∈ xs, s.pos p.1 ∧ s.pos p.2) →
        ∃ u v, s.pos u ∧ s.pos v ∧
          dist G u v = xs.foldl (fun acc xy => Nat.max acc (dist G xy.1 xy.2)) init := by
      intro xs
      induction xs with
      | nil => intro init hinit _; exact hinit
      | cons xy xs ih =>
        intro init hinit hall
        have hxy := hall xy List.mem_cons_self
        have hnext : ∃ a b, s.pos a ∧ s.pos b ∧
            dist G a b = Nat.max init (dist G xy.1 xy.2) := by
          by_cases hle : init ≤ dist G xy.1 xy.2
          · exact ⟨xy.1, xy.2, hxy.1, hxy.2, (Nat.max_eq_right hle).symm⟩
          · have hge : dist G xy.1 xy.2 ≤ init := by omega
            obtain ⟨a, b, ha, hb, hab⟩ := hinit
            exact ⟨a, b, ha, hb, hab.trans (Nat.max_eq_left hge).symm⟩
        have := ih (Nat.max init (dist G xy.1 xy.2)) hnext
          (fun p hp => hall p (List.mem_cons_of_mem xy hp))
        simpa only [List.foldl_cons] using this
    have hall : ∀ p ∈ pairs, s.pos p.1 ∧ s.pos p.2 := by
      intro p hp
      simp only [pairs, List.mem_flatMap, List.mem_map] at hp
      obtain ⟨a, ha, b, hb, rfl⟩ := hp
      exact ⟨(mem_elems _ _).mp ha, (mem_elems _ _).mp hb⟩
    have hfold_map : ∀ (xs : List (Fin n × Fin n)) (init : Nat),
        (xs.map fun xy => dist G xy.1 xy.2).foldl Nat.max init =
        xs.foldl (fun acc xy => Nat.max acc (dist G xy.1 xy.2)) init := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons _ _ ih => intro _; simp [ih]
    rw [← hmaxD_def, hfold_map pairs 0]
    exact hatt pairs 0 ⟨x₀, x₀, hx₀, hx₀, dist_self_zero G x₀⟩ hall
  have hmax_ub : ∀ x y, s.pos x → s.pos y → dist G x y ≤ maxD := by
    intro x y hx hy
    rw [← hmaxD_def]
    have hmem : (x, y) ∈ pairs := by
      simp only [pairs, List.mem_flatMap, List.mem_map]
      exact ⟨x, (mem_elems _ _).mpr hx, y, (mem_elems _ _).mpr hy, rfl⟩
    have hmem_d : dist G x y ∈ pairs.map (fun xy => dist G xy.1 xy.2) :=
      List.mem_map.mpr ⟨(x, y), hmem, rfl⟩
    have hle : ∀ (ns : List Nat) (init : Nat),
        init ≤ ns.foldl Nat.max init ∧ ∀ m ∈ ns, m ≤ ns.foldl Nat.max init := by
      intro ns
      induction ns with
      | nil => intro init; exact ⟨Nat.le_refl _, fun _ h => nomatch h⟩
      | cons a ns ih =>
        intro init
        obtain ⟨h1, h2⟩ := ih (Nat.max init a)
        refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, ?_⟩
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact Nat.le_trans (Nat.le_max_right _ _) h1
        · exact h2 m hm'
    exact (hle _ 0).2 _ hmem_d
  obtain ⟨u₀, v₀, hu₀, hv₀, hduv₀⟩ := hmax_att
  by_cases h : u₀.val ≤ v₀.val
  · exact ⟨maxD, u₀, v₀, hu₀, hv₀, h, hduv₀, fun x y hx hy _ => hmax_ub x y hx hy⟩
  · have hvu_le : v₀.val ≤ u₀.val := by omega
    by_cases hreach_vu : ∃ k, Within G k v₀ u₀
    · refine ⟨maxD, v₀, u₀, hv₀, hu₀, hvu_le, ?_, fun x y hx hy _ => hmax_ub x y hx hy⟩
      rw [dist_symm_of_reach hreach_vu, hduv₀]
    · have hreach_uv : ¬ ∃ k, Within G k u₀ v₀ := fun ⟨k, hk⟩ => hreach_vu ⟨k, within_reverse hk⟩
      have hd_uv0 : dist G u₀ v₀ = 0 := by simp [dist, hreach_uv]
      have hd_vu0 : dist G v₀ u₀ = 0 := by simp [dist, hreach_vu]
      refine ⟨maxD, v₀, u₀, hv₀, hu₀, hvu_le, ?_, fun x y hx hy _ => hmax_ub x y hx hy⟩
      rw [hd_vu0, ← hd_uv0, hduv₀]

/-- Exact zero-bit `(k, b) = (2, 0)` proper ball compression for any forest (`TreewidthAtMost G 1`)
    given a base vertex `base : Fin n`. -/
theorem width_one_base_2_0 {n : Nat} {G : Graph n} (base : Fin n) (tw : TreewidthAtMost G 1) :
    Nonempty (ProperCompression n G 2 0) := by
  classical
  have hbridge : ∀ a b : Fin n, G.adj a b → IsBridge G a b :=
    fun _ _ h => tw1_every_edge_bridge tw h
  apply of_fibers base ForestExactOrigin.msg (forestExactBall hbridge)
    (forestExactBall_isBall hbridge)
  intro s ⟨B, ⟨c, r, hB⟩, hreal⟩ ⟨x₀, hx₀⟩
  have hB_eq : B = Ball G c r := funext fun y => propext (hB y)
  subst hB_eq
  have hr_nonneg : 0 ≤ r := (hreal.1 x₀ hx₀).1
  have reach_pos : ∀ x y, s.pos x → s.pos y → ∃ k, Within G k x y := by
    intro x y hx hy
    exact ⟨r.toNat + r.toNat,
      within_join (within_reverse (hreal.1 x hx).2) (hreal.1 y hy).2⟩
  obtain ⟨maxD, u, v, hu, hv, hord, hduv, hmax_ub'⟩ := max_pos_diameter G s hx₀
  have hmax_ub : ∀ x y, s.pos x → s.pos y → dist G x y ≤ maxD :=
    fun x y hx hy => hmax_ub' x y hx hy (reach_pos x y hx hy)
  have hreach_uv : ∃ k, Within G k u v := reach_pos u v hu hv
  by_cases hD0 : maxD = 0
  · have hall_eq : ∀ x, s.pos x → x = u := by
      intro x hx
      have hrx := reach_pos u x hu hx
      have hd0 : dist G u x = 0 := by have := hmax_ub u x hu hx; omega
      have hw0 := (dist_spec hrx).1
      rw [hd0] at hw0; exact hw0.symm
    let o : ForestExactOrigin G := .posPair u u (Nat.le_refl _) ⟨0, rfl⟩
    refine ⟨o, ⟨u, Or.inl (Or.inl rfl)⟩, ?_, ?_, Nat.le_refl 0, ?_⟩
    · refine ⟨?_, fun _ h => h.elim⟩
      intro x hx; dsimp [ForestExactOrigin.msg, pairSample, o] at hx
      rcases hx with rfl | rfl <;> exact hu
    · apply card_cover _ [u, u]
      intro x hx; dsimp [ForestExactOrigin.msg, pairSample, supp, o] at hx
      rcases hx with (rfl | rfl) | hfalse
      · simp
      · simp
      · exact False.elim hfalse
    · intro j hmsg
      rw [forestExactOrigin_msg_inj hmsg,
          forestExactBall_posPair_self hbridge u (Nat.le_refl _) ⟨0, rfl⟩]
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [hall_eq x hx]
        exact (radius_zero G u u).mpr rfl
      · intro y hny hbu
        have hyu : u = y := (radius_zero G u y).mp hbu
        rw [← hyu] at hny
        exact s.disjoint u ⟨hu, hny⟩
  · have huv_ne : u ≠ v := by
      intro e
      have := dist_self_zero G v
      rw [e] at hduv; omega
    have hD_pos' : 1 ≤ dist G u v := by omega
    obtain ⟨P, hP_def⟩ : ∃ P, geodesicList hbridge u v hreach_uv hD_pos' = P := ⟨_, rfl⟩
    obtain ⟨hPlen, hPseg, hPproj⟩ := geodesicList_spec hbridge u v hreach_uv hD_pos'
    rw [hP_def] at hPlen hPseg hPproj
    have hreach_uc : ∃ k, Within G k u c :=
      ⟨r.toNat, within_reverse (hreal.1 u hu).2⟩
    obtain ⟨jc, hjc_lt, hreach_Pjc, hduc, hdcv⟩ := hPproj c hreach_uc
    have hcu_le : dist G u c ≤ r.toNat :=
      (dist_spec hreach_uc).2 _ (within_reverse (hreal.1 u hu).2)
    have hcv_le : dist G c v ≤ r.toNat :=
      (dist_spec ⟨r.toNat, (hreal.1 v hv).2⟩).2 _ (hreal.1 v hv).2
    obtain ⟨ρ, hρ_def⟩ : ∃ ρ, (dist G u v) / 2 = ρ := ⟨_, rfl⟩
    by_cases heven : (dist G u v) % 2 = 0
    · have hD_2ρ : dist G u v = 2 * ρ := by omega
      have hρ_lt : (dist G u v) / 2 < P.length := by omega
      have hρ_lt_raw : (dist G u v) / 2 < (geodesicList hbridge u v hreach_uv hD_pos').length := by
        rwa [hP_def]
      let o : ForestExactOrigin G := .posPair u v hord hreach_uv
      refine ⟨o, ⟨u, Or.inl (Or.inl rfl)⟩, ?_, ?_, Nat.le_refl 0, ?_⟩
      · refine ⟨?_, fun _ h => h.elim⟩
        intro x hx; dsimp [ForestExactOrigin.msg, pairSample, o] at hx
        rcases hx with rfl | rfl <;> assumption
      · apply card_cover _ [u, v]
        intro x hx; dsimp [ForestExactOrigin.msg, pairSample, supp, o] at hx
        rcases hx with (rfl | rfl) | hfalse
        · simp
        · simp
        · exact False.elim hfalse
      · intro j hmsg
        have hball_even :
            forestExactBall hbridge o =
              Ball G (P[(dist G u v) / 2]'hρ_lt) (Int.ofNat ((dist G u v) / 2)) := by
          have heq_raw := forestExactBall_posPair_even hbridge u v hord hreach_uv
            huv_ne heven hD_pos' hρ_lt_raw
          have hget : (geodesicList hbridge u v hreach_uv hD_pos')[(dist G u v) / 2]'hρ_lt_raw =
              P[(dist G u v) / 2]'hρ_lt := by
            subst hP_def; rfl
          rw [heq_raw, hget]
        rw [forestExactOrigin_msg_inj hmsg, hball_even]
        refine ⟨?_, ?_⟩
        · intro x hx
          obtain ⟨jx, hjx_lt, hreach_Pjx, hdux, hdxv⟩ := hPproj x (reach_pos u x hu hx)
          have hux_le : dist G u x ≤ dist G u v := by rw [hduv]; exact hmax_ub u x hu hx
          have hxv_le : dist G x v ≤ dist G u v := by rw [hduv]; exact hmax_ub x v hx hv
          have hw_seg := hPseg ((dist G u v) / 2) jx hρ_lt hjx_lt
          have hw_jx := (dist_spec hreach_Pjx).1
          have hw_tot := within_join hw_seg hw_jx
          have hlen_le : (if (dist G u v) / 2 ≤ jx then jx - (dist G u v) / 2
              else (dist G u v) / 2 - jx) + dist G (P[jx]'hjx_lt) x ≤ (dist G u v) / 2 := by
            by_cases hle : (dist G u v) / 2 ≤ jx <;> simp only [hle, ↓reduceIte] <;> omega
          refine ⟨Int.natCast_nonneg _, ?_⟩
          have hto : (Int.ofNat ((dist G u v) / 2)).toNat = (dist G u v) / 2 := rfl
          rw [hto]
          exact within_mono hw_tot hlen_le
        · intro y hny hby
          have hw_my : Within G ((dist G u v) / 2) (P[(dist G u v) / 2]'hρ_lt) y := hby.2
          have hw_c_jc : Within G (dist G (P[jc]'hjc_lt) c) c (P[jc]'hjc_lt) :=
            within_reverse (dist_spec hreach_Pjc).1
          have hw_jc_m := hPseg jc ((dist G u v) / 2) hjc_lt hρ_lt
          have hw_cy := within_join (within_join hw_c_jc hw_jc_m) hw_my
          have hlen_le : dist G (P[jc]'hjc_lt) c +
              (if jc ≤ (dist G u v) / 2 then (dist G u v) / 2 - jc
               else jc - (dist G u v) / 2) + (dist G u v) / 2 ≤ r.toNat := by
            by_cases hle : jc ≤ (dist G u v) / 2 <;> simp only [hle, ↓reduceIte] <;> omega
          exact hreal.2 y hny ⟨hr_nonneg, within_mono hw_cy hlen_le⟩
    · -- Odd diameter case: dist G u v = 2 * ρ + 1
      have hD_odd : dist G u v = 2 * ρ + 1 := by omega
      have hρ_lt : (dist G u v) / 2 < P.length := by omega
      have hρ1_lt : (dist G u v) / 2 + 1 < P.length := by omega
      obtain ⟨w₀, hw₀_def⟩ : ∃ w₀, P[(dist G u v) / 2]'hρ_lt = w₀ := ⟨_, rfl⟩
      obtain ⟨w₁, hw₁_def⟩ : ∃ w₁, P[(dist G u v) / 2 + 1]'hρ1_lt = w₁ := ⟨_, rfl⟩
      have hpos_B₀ : Subset s.pos (Ball G w₀ (Int.ofNat ((dist G u v) / 2 + 1))) := by
        intro x hx
        obtain ⟨jx, hjx_lt, hreach_Pjx, hdux, hdxv⟩ := hPproj x (reach_pos u x hu hx)
        have hux_le : dist G u x ≤ dist G u v := by rw [hduv]; exact hmax_ub u x hu hx
        have hxv_le : dist G x v ≤ dist G u v := by rw [hduv]; exact hmax_ub x v hx hv
        have hw_seg := hPseg ((dist G u v) / 2) jx hρ_lt hjx_lt
        rw [hw₀_def] at hw_seg
        have hw_jx := (dist_spec hreach_Pjx).1
        have hw_tot := within_join hw_seg hw_jx
        have hlen_le : (if (dist G u v) / 2 ≤ jx then jx - (dist G u v) / 2
            else (dist G u v) / 2 - jx) + dist G (P[jx]'hjx_lt) x ≤
            (dist G u v) / 2 + 1 := by
          by_cases hle : (dist G u v) / 2 ≤ jx <;> simp only [hle, ↓reduceIte] <;> omega
        refine ⟨Int.natCast_nonneg _, ?_⟩
        have hto : (Int.ofNat ((dist G u v) / 2 + 1)).toNat = (dist G u v) / 2 + 1 := rfl
        rw [hto]
        exact within_mono hw_tot hlen_le
      have hpos_B₁ : Subset s.pos (Ball G w₁ (Int.ofNat ((dist G u v) / 2 + 1))) := by
        intro x hx
        obtain ⟨jx, hjx_lt, hreach_Pjx, hdux, hdxv⟩ := hPproj x (reach_pos u x hu hx)
        have hux_le : dist G u x ≤ dist G u v := by rw [hduv]; exact hmax_ub u x hu hx
        have hxv_le : dist G x v ≤ dist G u v := by rw [hduv]; exact hmax_ub x v hx hv
        have hw_seg := hPseg ((dist G u v) / 2 + 1) jx hρ1_lt hjx_lt
        rw [hw₁_def] at hw_seg
        have hw_jx := (dist_spec hreach_Pjx).1
        have hw_tot := within_join hw_seg hw_jx
        have hlen_le : (if (dist G u v) / 2 + 1 ≤ jx then jx - ((dist G u v) / 2 + 1)
            else ((dist G u v) / 2 + 1) - jx) + dist G (P[jx]'hjx_lt) x ≤
            (dist G u v) / 2 + 1 := by
          by_cases hle : (dist G u v) / 2 + 1 ≤ jx <;> simp only [hle, ↓reduceIte] <;> omega
        refine ⟨Int.natCast_nonneg _, ?_⟩
        have hto : (Int.ofNat ((dist G u v) / 2 + 1)).toNat = (dist G u v) / 2 + 1 := rfl
        rw [hto]
        exact within_mono hw_tot hlen_le
      by_cases hB₀ : Realizes (Ball G w₀ (Int.ofNat ((dist G u v) / 2 + 1))) s
      · -- Subcase A: B₀ realizes s -> send ({u, v}, ∅) with []
        have hρ_lt_raw : (dist G u v) / 2 < (geodesicList hbridge u v hreach_uv hD_pos').length := by
          rwa [hP_def]
        let o : ForestExactOrigin G := .posPair u v hord hreach_uv
        refine ⟨o, ⟨u, Or.inl (Or.inl rfl)⟩, ?_, ?_, Nat.le_refl 0, ?_⟩
        · refine ⟨?_, fun _ h => h.elim⟩
          intro x hx; dsimp [ForestExactOrigin.msg, pairSample, o] at hx
          rcases hx with rfl | rfl <;> assumption
        · apply card_cover _ [u, v]
          intro x hx; dsimp [ForestExactOrigin.msg, pairSample, supp, o] at hx
          rcases hx with (rfl | rfl) | hfalse
          · simp
          · simp
          · exact False.elim hfalse
        · intro j hmsg
          have hball_odd :
              forestExactBall hbridge o =
                Ball G w₀ (Int.ofNat ((dist G u v) / 2 + 1)) := by
            have heq_raw := forestExactBall_posPair_odd hbridge u v hord hreach_uv
              huv_ne heven hD_pos' hρ_lt_raw
            have hget : (geodesicList hbridge u v hreach_uv hD_pos')[(dist G u v) / 2]'hρ_lt_raw =
                w₀ := by
              rw [← hw₀_def]; subst hP_def; rfl
            rw [heq_raw, hget]
          rw [forestExactOrigin_msg_inj hmsg, hball_odd]
          exact hB₀
      · -- Subcase B: ¬ Realizes B₀ s -> B₁ realizes s and there exists z ∈ s.neg with B₀ z
        have hjc_ge : (dist G u v) / 2 + 1 ≤ jc := by
          apply Classical.byContradiction
          intro hlt
          have hjc_le : jc ≤ (dist G u v) / 2 := by omega
          apply hB₀
          refine ⟨hpos_B₀, ?_⟩
          intro y hny hby
          have hw_my : Within G ((dist G u v) / 2 + 1) w₀ y := hby.2
          have hw_c_jc : Within G (dist G (P[jc]'hjc_lt) c) c (P[jc]'hjc_lt) :=
            within_reverse (dist_spec hreach_Pjc).1
          have hw_jc_m := hPseg jc ((dist G u v) / 2) hjc_lt hρ_lt
          rw [hw₀_def] at hw_jc_m
          have hw_cy := within_join (within_join hw_c_jc hw_jc_m) hw_my
          have hlen_le : dist G (P[jc]'hjc_lt) c +
              (if jc ≤ (dist G u v) / 2 then (dist G u v) / 2 - jc
               else jc - (dist G u v) / 2) + ((dist G u v) / 2 + 1) ≤ r.toNat := by
            simp only [hjc_le, ↓reduceIte]; omega
          exact hreal.2 y hny ⟨hr_nonneg, within_mono hw_cy hlen_le⟩
        have hB₁ : Realizes (Ball G w₁ (Int.ofNat ((dist G u v) / 2 + 1))) s := by
          refine ⟨hpos_B₁, ?_⟩
          intro y hny hby
          have hw_my : Within G ((dist G u v) / 2 + 1) w₁ y := hby.2
          have hw_c_jc : Within G (dist G (P[jc]'hjc_lt) c) c (P[jc]'hjc_lt) :=
            within_reverse (dist_spec hreach_Pjc).1
          have hw_jc_m := hPseg jc ((dist G u v) / 2 + 1) hjc_lt hρ1_lt
          rw [hw₁_def] at hw_jc_m
          have hw_cy := within_join (within_join hw_c_jc hw_jc_m) hw_my
          have hlen_le : dist G (P[jc]'hjc_lt) c +
              (if jc ≤ (dist G u v) / 2 + 1 then ((dist G u v) / 2 + 1) - jc
               else jc - ((dist G u v) / 2 + 1)) + ((dist G u v) / 2 + 1) ≤ r.toNat := by
            by_cases hle : jc ≤ (dist G u v) / 2 + 1 <;> simp only [hle, ↓reduceIte] <;> omega
          exact hreal.2 y hny ⟨hr_nonneg, within_mono hw_cy hlen_le⟩
        have hex_neg : ∃ z, s.neg z ∧ Ball G w₀ (Int.ofNat ((dist G u v) / 2 + 1)) z := by
          apply Classical.byContradiction
          intro hno
          apply hB₀
          refine ⟨hpos_B₀, ?_⟩
          intro z hnz hbz
          exact hno ⟨z, hnz, hbz⟩
        obtain ⟨z, hnz, hbz₀⟩ := hex_neg
        have hnbz₁ : ¬ Ball G w₁ (Int.ofNat ((dist G u v) / 2 + 1)) z := hB₁.2 z hnz
        have hw₀_props := geodesic_vertex_dists hreach_uv rfl hPlen hPseg hPproj
          ((dist G u v) / 2) hρ_lt
        have hw₁_props := geodesic_vertex_dists hreach_uv rfl hPlen hPseg hPproj
          ((dist G u v) / 2 + 1) hρ1_lt
        have hadj_w₀w₁ : G.adj w₀ w₁ := by
          have hadj := geodesic_step_adj hreach_uv rfl hPlen hPseg hPproj
            ((dist G u v) / 2) hρ1_lt
          change G.adj (P[(dist G u v) / 2]'hρ_lt) (P[(dist G u v) / 2 + 1]'hρ1_lt) at hadj
          rwa [hw₀_def, hw₁_def] at hadj
        have hbr_w₀w₁ : IsBridge G w₀ w₁ := hbridge w₀ w₁ hadj_w₀w₁
        have hw_w₀z : Within G (ρ + 1) w₀ z := by
          have h2 : Within G ((dist G u v) / 2 + 1) w₀ z := hbz₀.2
          rwa [hρ_def] at h2
        have hnw_w₁z : ¬ Within G (ρ + 1) w₁ z := by
          intro hw
          apply hnbz₁
          refine ⟨Int.natCast_nonneg _, ?_⟩
          have hto : (Int.ofNat ((dist G u v) / 2 + 1)).toNat = ρ + 1 := by
            change (dist G u v) / 2 + 1 = ρ + 1
            rw [hρ_def]
          rwa [hto]
        have hsub0 : dist G u v - (dist G u v) / 2 = ρ + 1 := by omega
        have hsub1 : dist G u v - ((dist G u v) / 2 + 1) = ρ := by omega
        have hw_w₀v : Within G (ρ + 1) w₀ v := by
          have h := hw₀_props.2.1
          change Within G _ (P[(dist G u v) / 2]'hρ_lt) v at h
          rw [hw₀_def, hsub0] at h
          exact h
        have hw_w₁v : Within G ρ w₁ v := by
          have h := hw₁_props.2.1
          change Within G _ (P[(dist G u v) / 2 + 1]'hρ1_lt) v at h
          rw [hw₁_def, hsub1] at h
          exact h
        have hdw₀v : dist G w₀ v = ρ + 1 := by
          have h := hw₀_props.2.2.2
          change dist G (P[(dist G u v) / 2]'hρ_lt) v = _ at h
          rw [hw₀_def, hsub0] at h
          exact h
        have hdw₁v : dist G w₁ v = ρ := by
          have h := hw₁_props.2.2.2
          change dist G (P[(dist G u v) / 2 + 1]'hρ1_lt) v = _ at h
          rw [hw₁_def, hsub1] at h
          exact h
        obtain ⟨hreach_vz, hreach_vw₁, hdvz, hd_vw₁', hd_w₁z', heven_vz⟩ :=
          odd_bridge_negative_witness ρ hbr_w₀w₁ hw_w₀z hnw_w₁z hw_w₀v hw_w₁v hdw₀v hdw₁v
        have hvz_ne : v ≠ z := fun e => s.disjoint v ⟨hv, e ▸ hnz⟩
        let o : ForestExactOrigin G := .mixedPair v z hvz_ne hreach_vz heven_vz
        refine ⟨o, ⟨v, Or.inl rfl⟩, ?_, ?_, Nat.le_refl 0, ?_⟩
        · refine ⟨?_, ?_⟩
          · intro x hx; dsimp [ForestExactOrigin.msg, mixedSample, o] at hx
            exact hx ▸ hv
          · intro x hx; dsimp [ForestExactOrigin.msg, mixedSample, o] at hx
            exact hx ▸ hnz
        · apply card_cover _ [v, z]
          intro x hx; dsimp [ForestExactOrigin.msg, mixedSample, supp, o] at hx
          rcases hx with rfl | rfl <;> simp
        · intro j hmsg
          rw [forestExactOrigin_msg_inj hmsg,
              forestExactBall_mixedPair_eq hbridge v z hvz_ne hreach_vz
                heven_vz w₁ hreach_vw₁ hd_vw₁' hd_w₁z',
              hdvz, half_two_mul_add_two ρ, ← hρ_def]
          exact hB₁

/-- **Exact Zero-Bit `(k, b) = (2, 0)` Proper Ball Compression for Forests (`t = 1`)**:
    Every nonempty graph `G : Graph n` (`1 ≤ n`) with `TreewidthAtMost G 1` admits a proper
    ball sample compression scheme using at most `k = 2` labeled sample points and `b = 0`
    auxiliary bits. -/
theorem width_one_exact_2_0 {n : Nat} (hn : 1 ≤ n) (G : Graph n) (tw : TreewidthAtMost G 1) :
    Nonempty (ProperCompression n G 2 0) :=
  width_one_base_2_0 ⟨0, hn⟩ tw

/-- Every nonempty graph `G : Graph n` (`1 ≤ n`) with `TreewidthAtMost G 1` satisfies
    `HasProperCompression G 2` (realized with `(k, b) = (2, 0)`). -/
theorem hasProperCompression_width_one_2 {n : Nat} (hn : 1 ≤ n)
    (G : Graph n) (tw : TreewidthAtMost G 1) :
    HasProperCompression G 2 :=
  ⟨2, 0, by decide, width_one_exact_2_0 hn G tw⟩

end ForestExactTwoZeroScheme

section ExactIntegerTightnessCorollaries

/-- Helper upgrading `point_budget_lower_bound` to an unconditional improper total-budget
    impossibility: for every `t`, there exists a nonempty treewidth-`≤ t` graph admitting no
    `SampleCompression n G k b` with total budget `k + b ≤ t`. -/
theorem improper_total_budget_lower_bound (t : Nat) :
    ∃ (n : Nat) (G : Graph n),
      1 ≤ n ∧ TreewidthAtMost G t ∧
      ∀ k b : Nat, k + b ≤ t → ¬ Nonempty (SampleCompression n G k b) := by
  obtain ⟨n, G, hn, htw, himp⟩ := point_budget_lower_bound t t
  refine ⟨n, G, hn, htw, ?_⟩
  intro k b hkb ⟨C⟩
  have hk : k ≤ t := by omega
  have hb : b ≤ t := by omega
  exact himp k hk ⟨{
    compress := C.compress
    reconstruct := C.reconstruct
    retained := C.retained
    points_bound := C.points_bound
    bits_bound := fun s hs => Nat.le_trans (C.bits_bound s hs) hb
    correct := C.correct
  }⟩

/-- **Exact Integer Tightness at `t = 0` (Optimal Proper and Improper Total & Point Budget = `1`)**:
    1. Every nonempty graph with `TreewidthAtMost G 0` admits a `(1, 0)` proper compression
       scheme (`HasProperCompression G 1`, total budget `1`, and `SampleCompression n G 1 0`).
    2. There exists a nonempty graph with `TreewidthAtMost G 0` admitting no `HasProperCompression G 0`.
    3. There exists a nonempty graph with `TreewidthAtMost G 0` admitting no improper
       `SampleCompression n G k b` of total budget `k + b ≤ 0`.
    4. For every bit budget `b : Nat`, there exists a nonempty graph with `TreewidthAtMost G 0`
       admitting no improper `SampleCompression n G k b` with `k ≤ 0` points. -/
theorem exact_tight_treewidth_zero :
    (∀ (n : Nat), 1 ≤ n → ∀ G : Graph n, TreewidthAtMost G 0 →
      Nonempty (ProperCompression n G 1 0) ∧ HasProperCompression G 1) ∧
    (∃ (n : Nat) (G : Graph n), 1 ≤ n ∧ TreewidthAtMost G 0 ∧ ¬ HasProperCompression G 0) ∧
    (∃ (n : Nat) (G : Graph n), 1 ≤ n ∧ TreewidthAtMost G 0 ∧
      ∀ k b : Nat, k + b ≤ 0 → ¬ Nonempty (SampleCompression n G k b)) ∧
    (∀ b : Nat, ∃ (n : Nat) (G : Graph n), 1 ≤ n ∧ TreewidthAtMost G 0 ∧
      ∀ k ≤ 0, ¬ Nonempty (SampleCompression n G k b)) :=
  ⟨fun _ hn _ tw => ⟨width_zero ⟨0, hn⟩ tw, ⟨1, 0, by decide, width_zero ⟨0, hn⟩ tw⟩⟩,
   total_budget_lower_bound 0,
   improper_total_budget_lower_bound 0,
   point_budget_lower_bound 0⟩

/-- **Exact Proper Total-Budget Tightness at `t = 1` (Exact Budget `2`)**:
    Every nonempty graph `G` with `TreewidthAtMost G 1` satisfies `HasProperCompression G 2`,
    and there exists a nonempty graph `G` with `TreewidthAtMost G 1` and `¬ HasProperCompression G 1`. -/
theorem exact_tight_treewidth_one_proper :
    (∀ (n : Nat), 1 ≤ n → ∀ G : Graph n, TreewidthAtMost G 1 → HasProperCompression G 2) ∧
    (∃ (n : Nat) (G : Graph n), 1 ≤ n ∧ TreewidthAtMost G 1 ∧ ¬ HasProperCompression G 1) :=
  ⟨fun _ hn G tw => hasProperCompression_width_one_2 hn G tw,
   total_budget_lower_bound 1⟩

/-- **Exact Integer Tightness at `t = 1` (Optimal Proper and Improper Point & Total Budget = `2`)**:
    1. Every nonempty graph with `TreewidthAtMost G 1` admits an exact zero-bit `(2, 0)` proper
       compression scheme (`Nonempty (ProperCompression n G 2 0)` and `HasProperCompression G 2`,
       hence also `Nonempty (SampleCompression n G 2 0)` of total budget `2`).
    2. There exists a nonempty graph with `TreewidthAtMost G 1` admitting no `HasProperCompression G 1`.
    3. There exists a nonempty graph with `TreewidthAtMost G 1` admitting no improper
       `SampleCompression n G k b` of total budget `k + b ≤ 1`.
    4. For every bit budget `b : Nat`, there exists a nonempty graph with `TreewidthAtMost G 1`
       admitting no improper `SampleCompression n G k b` with `k ≤ 1` sample point. -/
theorem exact_tight_treewidth_one :
    (∀ (n : Nat), 1 ≤ n → ∀ G : Graph n, TreewidthAtMost G 1 →
      Nonempty (ProperCompression n G 2 0) ∧ HasProperCompression G 2) ∧
    (∃ (n : Nat) (G : Graph n), 1 ≤ n ∧ TreewidthAtMost G 1 ∧ ¬ HasProperCompression G 1) ∧
    (∃ (n : Nat) (G : Graph n), 1 ≤ n ∧ TreewidthAtMost G 1 ∧
      ∀ k b : Nat, k + b ≤ 1 → ¬ Nonempty (SampleCompression n G k b)) ∧
    (∀ b : Nat, ∃ (n : Nat) (G : Graph n), 1 ≤ n ∧ TreewidthAtMost G 1 ∧
      ∀ k ≤ 1, ¬ Nonempty (SampleCompression n G k b)) :=
  ⟨fun _ hn G tw => ⟨width_one_exact_2_0 hn G tw, hasProperCompression_width_one_2 hn G tw⟩,
   total_budget_lower_bound 1,
   improper_total_budget_lower_bound 1,
   point_budget_lower_bound 1⟩

/-- **Unified Exact `(t + 1, 0)` Tightness for `t ≤ 1` (`t ∈ {0, 1}`)**:
    For every `t ≤ 1`, `(k, b) = (t + 1, 0)` proper ball compression (total budget `t + 1`) holds
    universally across all nonempty graphs of treewidth `≤ t`, while neither total budget `≤ t`
    nor point budget `≤ t` (with arbitrary auxiliary bits `b`) is achievable even improperly. -/
theorem exact_tight_treewidth_le_one (t : Nat) (ht : t ≤ 1) :
    (∀ (n : Nat), 1 ≤ n → ∀ G : Graph n, TreewidthAtMost G t →
      Nonempty (ProperCompression n G (t + 1) 0) ∧ HasProperCompression G (t + 1)) ∧
    (∃ (n : Nat) (G : Graph n), 1 ≤ n ∧ TreewidthAtMost G t ∧ ¬ HasProperCompression G t) ∧
    (∃ (n : Nat) (G : Graph n), 1 ≤ n ∧ TreewidthAtMost G t ∧
      ∀ k b : Nat, k + b ≤ t → ¬ Nonempty (SampleCompression n G k b)) ∧
    (∀ b : Nat, ∃ (n : Nat) (G : Graph n), 1 ≤ n ∧ TreewidthAtMost G t ∧
      ∀ k ≤ t, ¬ Nonempty (SampleCompression n G k b)) := by
  refine ⟨?_, total_budget_lower_bound t, improper_total_budget_lower_bound t,
          point_budget_lower_bound t⟩
  intro n hn G tw
  match t with
  | 0 => exact ⟨width_zero ⟨0, hn⟩ tw, ⟨1, 0, by decide, width_zero ⟨0, hn⟩ tw⟩⟩
  | 1 => exact ⟨width_one_exact_2_0 hn G tw, hasProperCompression_width_one_2 hn G tw⟩
  | _ + 2 => omega

#print axioms width_one_base_2_0
#print axioms width_one_exact_2_0
#print axioms hasProperCompression_width_one_2
#print axioms improper_total_budget_lower_bound
#print axioms exact_tight_treewidth_zero
#print axioms exact_tight_treewidth_one_proper
#print axioms exact_tight_treewidth_one
#print axioms exact_tight_treewidth_le_one

end ExactIntegerTightnessCorollaries
end Research.Compact.ForestExact2
