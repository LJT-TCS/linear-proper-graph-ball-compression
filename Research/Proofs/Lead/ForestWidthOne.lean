import Research.Proofs.Lead.CompactFibers
import Research.Proofs.Lead.TreeReduction2t

namespace Research.Compact.Forest1
open Lead UniqueHit Tree2t

section Bridges

def minusEdge {n : Nat} (G : Graph n) (a b : Fin n) : Graph n where
  adj x y := G.adj x y ∧ ¬ (x = a ∧ y = b) ∧ ¬ (x = b ∧ y = a)
  symmetric x y h := ⟨G.symmetric x y h.1, fun ⟨e1, e2⟩ => h.2.2 ⟨e2, e1⟩, fun ⟨e1, e2⟩ => h.2.1 ⟨e2, e1⟩⟩
  loopless x h := G.loopless x h.1

def IsBridge {n : Nat} (G : Graph n) (a b : Fin n) : Prop :=
  G.adj a b ∧ ¬ ∃ r, Within (minusEdge G a b) r a b

def CompA {n : Nat} (G : Graph n) (a b x : Fin n) : Prop :=
  ∃ r, Within (minusEdge G a b) r a x

theorem compA_self {n : Nat} (G : Graph n) (a b : Fin n) : CompA G a b a :=
  ⟨0, rfl⟩

theorem not_compA_other {n : Nat} {G : Graph n} {a b : Fin n} (hb : IsBridge G a b) :
    ¬ CompA G a b b :=
  hb.2

theorem compA_step {n : Nat} {G : Graph n} {a b x y : Fin n}
    (he : (minusEdge G a b).adj x y) : CompA G a b x ↔ CompA G a b y := by
  constructor
  · rintro ⟨r, hw⟩
    exact ⟨r + 1, within_join hw (Or.inr ⟨y, he, rfl⟩)⟩
  · rintro ⟨r, hw⟩
    exact ⟨r + 1, within_join hw (Or.inr ⟨x, (minusEdge G a b).symmetric x y he, rfl⟩)⟩

theorem bridge_walk_split {n : Nat} {G : Graph n} {a b : Fin n} (hb : IsBridge G a b) :
    ∀ {k : Nat} {x y : Fin n},
      CompA G a b x → ¬ CompA G a b y → Within G k x y →
      ∃ l m, l + 1 + m ≤ k ∧ Within G l x a ∧ Within G m b y
  | 0, _, _, hx, hy, hw => False.elim (hy (hw ▸ hx))
  | k + 1, x, y, hx, hy, .inl hw => by
    obtain ⟨l, m, hle, h1, h2⟩ := bridge_walk_split hb hx hy hw
    exact ⟨l, m, by omega, h1, h2⟩
  | k + 1, x, y, hx, hy, .inr ⟨z, hxz, hzy⟩ => by
    by_cases h1 : x = a ∧ z = b
    · rcases h1 with ⟨rfl, rfl⟩
      exact ⟨0, k, by omega, rfl, hzy⟩
    · by_cases h2 : x = b ∧ z = a
      · rcases h2 with ⟨rfl, rfl⟩
        exact False.elim (not_compA_other hb hx)
      · have hm_adj : (minusEdge G a b).adj x z := ⟨hxz, h1, h2⟩
        have hz : CompA G a b z := (compA_step hm_adj).mp hx
        obtain ⟨l, m, hle, hw1, hw2⟩ := bridge_walk_split hb hz hy hzy
        exact ⟨l + 1, m, by omega, Or.inr ⟨z, hxz, hw1⟩, hw2⟩

theorem bridge_dist_eq {n : Nat} {G : Graph n} {a b x y : Fin n}
    (hb : IsBridge G a b) (hx : CompA G a b x) (hy : ¬ CompA G a b y)
    (hreach : ∃ k, Within G k x y) :
    dist G x y = dist G x a + 1 + dist G b y := by
  have hd := (dist_spec hreach).1
  obtain ⟨l, m, hle, hxa, hby⟩ := bridge_walk_split hb hx hy hd
  have dxa := dist_spec ⟨l, hxa⟩
  have dby := dist_spec ⟨m, hby⟩
  have l1 := dxa.2 l hxa
  have l2 := dby.2 m hby
  have hstep_ab : Within G 1 a b := Or.inr ⟨b, hb.1, rfl⟩
  have hjoin := within_join (within_join dxa.1 hstep_ab) dby.1
  have l3 := (dist_spec hreach).2 _ hjoin
  omega

theorem tw1_every_edge_bridge {n : Nat} {G : Graph n} (tw : TreewidthAtMost G 1)
    {u v : Fin n} (huv : G.adj u v) : IsBridge G u v := by
  classical
  refine ⟨huv, ?_⟩
  obtain ⟨a₀, ⟨D₀⟩⟩ := tw
  obtain ⟨a, D, hne_bags⟩ := reduce_td D₀
  obtain ⟨i₀, hi₀u, hi₀v⟩ := D.edge_covered u v huv
  have huv_ne : u ≠ v := fun e => G.loopless u (e ▸ huv)
  have bag_i₀ : ∀ z, D.bags i₀ z → z = u ∨ z = v := by
    intro z hz
    apply Classical.byContradiction
    intro hnor
    have hzu : z ≠ u := fun e => hnor (Or.inl e)
    have hzv : z ≠ v := fun e => hnor (Or.inr e)
    have hnd : ([z, u, v] : List (Fin n)).Nodup := by simp [hzu, hzv, huv_ne]
    have hsub : ([z, u, v] : List (Fin n)) ⊆ elems (D.bags i₀) := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> exact (mem_elems _ _).mpr (by assumption)
    have hcov := cover hnd hsub
    have hwb := D.width_bound i₀
    change (elems (D.bags i₀)).length ≤ 2 at hwb
    simp at hcov; omega
  have nbr_not_both : ∀ q, ParentAdj D.forest q i₀ → ¬ (D.bags q u ∧ D.bags q v) := by
    intro q hadj ⟨hqu, hqv⟩
    obtain ⟨d, hd⟩ := exists_trimBag_omitting D hne_bags hadj (by decide : 1 ≤ 1)
    have htu : trimBag D i₀ d u := hd u hqu hi₀u
    have htv : trimBag D i₀ d v := hd v hqv hi₀v
    have hnd : ([u, v] : List (Fin n)).Nodup := by simp [huv_ne]
    have hsub : ([u, v] : List (Fin n)) ⊆ elems (trimBag D i₀ d) := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> exact (mem_elems _ _).mpr (by assumption)
    have hcov := cover hnd hsub
    have htb := trimBag_wall_bound D i₀ d
    change (elems (trimBag D i₀ d)).length ≤ 1 at htb
    simp at hcov; omega
  let P : Fin a → Prop := fun i => i = i₀
  let T_int := avoidGraph D.forest P
  have reach_exit : ∀ (z : Fin n), D.bags i₀ z →
      ∀ i, i ≠ i₀ → D.bags i z →
      ∃ r q, Within T_int r i q ∧ ParentAdj D.forest q i₀ ∧ D.bags q z := by
    intro z hz₀ i hi_ne hiz
    obtain ⟨m, hwalk⟩ := D.occurrences_connected z i i₀ hiz hz₀
    let G_occ : Graph a := Graph.mk
      (fun b c => (ParentStep D.forest b c ∨ ParentStep D.forest c b) ∧ D.bags b z ∧ D.bags c z)
      (fun b c h => ⟨h.1.symm, h.2.2, h.2.1⟩)
      (fun b h => parentAdj_irrefl b h.1)
    change Within G_occ m i i₀ at hwalk
    have go : ∀ {k : Nat} {b : Fin a}, b ≠ i₀ → Within G_occ k b i₀ →
        ∃ r q, Within T_int r b q ∧ ParentAdj D.forest q i₀ ∧ D.bags q z := by
      intro k
      induction k with
      | zero => intro b hb h; exact False.elim (hb h)
      | succ k ih =>
        intro b hb h
        rcases h with h | ⟨c, hbc, hc₀⟩
        · exact ih hb h
        · by_cases hc_eq : c = i₀
          · subst hc_eq
            exact ⟨0, b, rfl, hbc.1, hbc.2.1⟩
          · obtain ⟨r, q, hw, ha, hqz⟩ := ih hc_eq hc₀
            have hadj_int : T_int.adj b c := ⟨hbc.1, hb, hc_eq⟩
            exact ⟨r + 1, q, Or.inr ⟨c, hadj_int, hw⟩, ha, hqz⟩
    exact go hi_ne hwalk
  -- Re-prove hi_ne explicitly for clean scoping:
  have reach_exit' : ∀ (z : Fin n), D.bags i₀ z →
      ∀ i, i ≠ i₀ → D.bags i z →
      ∃ r q, Within T_int r i q ∧ ParentAdj D.forest q i₀ ∧ D.bags q z := reach_exit
  let VComp (i : Fin a) : Prop :=
    i ≠ i₀ ∧ ∃ r q, Within T_int r i q ∧ ParentAdj D.forest q i₀ ∧ D.bags q v
  have vcomp_of_bag_v : ∀ i, i ≠ i₀ → D.bags i v → VComp i :=
    fun i hne hbv => ⟨hne, reach_exit' v hi₀v i hne hbv⟩
  have not_bag_u_of_vcomp : ∀ i, VComp i → ¬ D.bags i u := by
    intro i ⟨hne, r₁, q₁, hw₁, ha₁, hq₁v⟩ hbu
    obtain ⟨r₂, q₂, hw₂, ha₂, hq₂u⟩ := reach_exit' u hi₀u i hne hbu
    have heq : q₁ = q₂ := unique_exit_neighbor (P := P) rfl hw₁ hw₂ ha₁ ha₂
    subst heq
    exact nbr_not_both q₁ ha₁ ⟨hq₂u, hq₁v⟩
  have vcomp_transport : ∀ (z : Fin n), z ≠ u → z ≠ v →
      ∀ {i k : Fin a}, VComp i → D.bags i z → D.bags k z → VComp k := by
    intro z hzu hzv i k hvi hiz hkz
    have hnot_i₀ : ¬ D.bags i₀ z := fun hz₀ => (bag_i₀ z hz₀).elim hzu hzv
    obtain ⟨m, hwalk⟩ := D.occurrences_connected z k i hkz hiz
    let G_occ : Graph a := Graph.mk
      (fun b c => (ParentStep D.forest b c ∨ ParentStep D.forest c b) ∧ D.bags b z ∧ D.bags c z)
      (fun b c h => ⟨h.1.symm, h.2.2, h.2.1⟩)
      (fun b h => parentAdj_irrefl b h.1)
    change Within G_occ m k i at hwalk
    have lift_walk : ∀ {l : Nat} {b c : Fin a},
        D.bags b z → Within G_occ l b c → Within T_int l b c := by
      intro l
      induction l with
      | zero => intro b c _ h; cases h; rfl
      | succ l ih =>
        intro b c hbz h
        rcases h with h | ⟨w, hbw, hwc⟩
        · exact Or.inl (ih hbz h)
        · have hb_ne : b ≠ i₀ := fun e => hnot_i₀ (e ▸ hbz)
          have hw_ne : w ≠ i₀ := fun e => hnot_i₀ (e ▸ hbw.2.2)
          exact Or.inr ⟨w, ⟨hbw.1, hb_ne, hw_ne⟩, ih hbw.2.2 hwc⟩
    have hk_ne : k ≠ i₀ := fun e => hnot_i₀ (e ▸ hkz)
    have hw_ki : Within T_int m k i := lift_walk hkz hwalk
    obtain ⟨_, r₁, q₁, hw₁, ha₁, hq₁v⟩ := hvi
    exact ⟨hk_ne, m + r₁, q₁, within_join hw_ki hw₁, ha₁, hq₁v⟩
  let SideV (x : Fin n) : Prop := x = v ∨ ∃ i, VComp i ∧ D.bags i x
  have hSideV_v : SideV v := Or.inl rfl
  have hnot_SideV_u : ¬ SideV u := by
    rintro (huv_eq | ⟨i, hvi, hiu⟩)
    · exact huv_ne huv_eq
    · exact not_bag_u_of_vcomp i hvi hiu
  have sideV_step : ∀ {x y : Fin n}, (minusEdge G u v).adj x y → SideV x → SideV y := by
    intro x y ⟨hxy, hnot_uv, hnot_vu⟩ hx
    have hxy_ne : x ≠ y := fun e => G.loopless x (e ▸ hxy)
    obtain ⟨k, hkx, hky⟩ := D.edge_covered x y hxy
    have hk_ne : k ≠ i₀ := by
      intro hk₀; subst hk₀
      rcases bag_i₀ x hkx with rfl | rfl <;> rcases bag_i₀ y hky with rfl | rfl
      · exact hxy_ne rfl
      · exact hnot_uv ⟨rfl, rfl⟩
      · exact hnot_vu ⟨rfl, rfl⟩
      · exact hxy_ne rfl
    rcases hx with rfl | ⟨i, hvi, hix⟩
    · exact Or.inr ⟨k, vcomp_of_bag_v k hk_ne hkx, hky⟩
    · by_cases hxv : x = v
      · subst hxv
        exact Or.inr ⟨k, vcomp_of_bag_v k hk_ne hkx, hky⟩
      · have hxu : x ≠ u := fun e => hnot_SideV_u (e ▸ Or.inr ⟨i, hvi, hix⟩)
        exact Or.inr ⟨k, vcomp_transport x hxu hxv hvi hix hkx, hky⟩
  rintro ⟨r, hwalk⟩
  have walk_side : ∀ {m : Nat} {x y : Fin n},
      Within (minusEdge G u v) m x y → (SideV x ↔ SideV y) := by
    intro m
    induction m with
    | zero => intro x y h; cases h; exact Iff.rfl
    | succ m ih =>
      intro x y h
      rcases h with h | ⟨z, hxz, hzy⟩
      · exact ih h
      · have h1 : SideV x ↔ SideV z :=
          ⟨sideV_step hxz, sideV_step ((minusEdge G u v).symmetric x z hxz)⟩
        exact h1.trans (ih hzy)
  exact hnot_SideV_u ((walk_side hwalk).mpr hSideV_v)

end Bridges

section GeodesicProjection

private theorem exists_geodesic_list {n : Nat} {G : Graph n} :
    ∀ (d : Nat) {u v : Fin n}, Within G d u v → dist G u v = d →
      ∃ P : List (Fin n),
        P.length = d + 1 ∧
        (∀ (i : Nat) (h : i < P.length),
          Within G i u (P[i]'h) ∧ Within G (d - i) (P[i]'h) v ∧
          dist G u (P[i]'h) = i ∧ dist G (P[i]'h) v = d - i) ∧
        (∀ (i : Nat) (h : i + 1 < P.length), G.adj (P[i]'(by omega)) (P[i + 1]'h)) ∧
        (∀ (i j : Nat) (hi : i < P.length) (hj : j < P.length),
          i ≤ j → Within G (j - i) (P[i]'hi) (P[j]'hj))
  | 0, u, v, hw, _ => by
    cases hw
    refine ⟨[u], by simp, ?_, ?_, ?_⟩
    · intro i hi
      have hi0 : i = 0 := by simp at hi; exact hi
      subst hi0
      have hd0 : dist G u u = 0 := Nat.eq_zero_of_le_zero ((dist_spec ⟨0, rfl⟩).2 0 rfl)
      exact ⟨rfl, rfl, hd0, hd0⟩
    · intro i hi; simp at hi
    · intro i j hi hj _
      have hi0 : i = 0 := by simp at hi; exact hi
      have hj0 : j = 0 := by simp at hj; exact hj
      subst hi0; subst hj0
      exact rfl
  | d + 1, u, v, hw, hdist => by
    rcases hw with hw_short | ⟨w, huw, hwv⟩
    · have hle := (dist_spec ⟨d, hw_short⟩).2 d hw_short
      omega
    · have hdw : dist G w v = d := by
        apply Nat.le_antisymm
        · exact (dist_spec ⟨d, hwv⟩).2 d hwv
        · apply Nat.le_of_not_lt
          intro hlt
          have h1 : Within G 1 u w := Or.inr ⟨w, huw, rfl⟩
          have h2 := (dist_spec ⟨d, hwv⟩).1
          have hj := within_join h1 h2
          have hbad := (dist_spec ⟨d + 1, Or.inr ⟨w, huw, hwv⟩⟩).2 _ hj
          omega
      obtain ⟨Q, hQlen, hQdist, hQadj, hQseg⟩ := exists_geodesic_list d hwv hdw
      have hQ0 : Q[0]'(by omega) = w := ((hQdist 0 (by omega)).1).symm
      refine ⟨u :: Q, by simp [hQlen], ?_, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero =>
          have hdu0 : dist G u u = 0 := Nat.eq_zero_of_le_zero ((dist_spec ⟨0, rfl⟩).2 0 rfl)
          have hw_all : Within G (d + 1) u v := Or.inr ⟨w, huw, hwv⟩
          exact ⟨rfl, hw_all, hdu0, hdist⟩
        | succ k =>
          have hk : k < Q.length := by simp at hi; omega
          have hget : (u :: Q)[k + 1]'hi = Q[k]'hk := rfl
          rw [hget]
          obtain ⟨hw_wk, hw_kv, hd_wk, hd_kv⟩ := hQdist k hk
          have hw_uk : Within G (k + 1) u (Q[k]'hk) := Or.inr ⟨w, huw, hw_wk⟩
          have hd_uk : dist G u (Q[k]'hk) = k + 1 := by
            apply Nat.le_antisymm
            · exact (dist_spec ⟨k + 1, hw_uk⟩).2 _ hw_uk
            · apply Nat.le_of_not_lt
              intro hlt
              have h1 := (dist_spec ⟨k + 1, hw_uk⟩).1
              have hj := within_join h1 hw_kv
              have hbad := (dist_spec ⟨d + 1, Or.inr ⟨w, huw, hwv⟩⟩).2 _ hj
              omega
          have hsub : d + 1 - (k + 1) = d - k := by omega
          rw [hsub]
          exact ⟨hw_uk, hw_kv, hd_uk, hd_kv⟩
      · intro i hi
        cases i with
        | zero =>
          change G.adj u (Q[0]'(by omega))
          rw [hQ0]; exact huw
        | succ k =>
          have hk : k + 1 < Q.length := by simp at hi; omega
          exact hQadj k hk
      · intro i j hi hj hij
        cases i with
        | zero =>
          cases j with
          | zero => exact rfl
          | succ m =>
            have hm : m < Q.length := by simp at hj; omega
            change Within G (m + 1) u (Q[m]'hm)
            exact Or.inr ⟨w, huw, (hQdist m hm).1⟩
        | succ k =>
          cases j with
          | zero => omega
          | succ m =>
            have hk : k < Q.length := by simp at hi; omega
            have hm : m < Q.length := by simp at hj; omega
            have hsub : m + 1 - (k + 1) = m - k := by omega
            rw [hsub]
            exact hQseg k m hk hm (by omega)

theorem forest_geodesic_projection {n : Nat} {G : Graph n}
    (hbridge : ∀ {a b : Fin n}, G.adj a b → IsBridge G a b)
    {u v : Fin n} (d : Nat) (hreach_uv : ∃ k, Within G k u v)
    (hd_eq : dist G u v = d) (hpos : 1 ≤ d) :
    ∃ P : List (Fin n),
      P.length = d + 1 ∧
      (∀ (i j : Nat) (hi : i < P.length) (hj : j < P.length),
        Within G (if i ≤ j then j - i else i - j) (P[i]'hi) (P[j]'hj)) ∧
      (∀ z : Fin n, (∃ k, Within G k u z) →
        ∃ (j : Nat) (hj : j < P.length),
          (∃ k, Within G k (P[j]'hj) z) ∧
          dist G u z = j + dist G (P[j]'hj) z ∧
          dist G z v = (d - j) + dist G (P[j]'hj) z) := by
  classical
  have hd_spec : Within G d u v := hd_eq ▸ (dist_spec hreach_uv).1
  obtain ⟨P, hPlen, hPdist, hPadj, hPseg⟩ := exists_geodesic_list d hd_spec hd_eq
  have hP0 : P[0]'(by omega) = u := ((hPdist 0 (by omega)).1).symm
  have hPD : P[d]'(by omega) = v := by
    have h0 := (hPdist d (by omega)).2.1
    rw [Nat.sub_self] at h0
    exact h0
  have sym_seg : ∀ (i j : Nat) (hi : i < P.length) (hj : j < P.length),
      Within G (if i ≤ j then j - i else i - j) (P[i]'hi) (P[j]'hj) := by
    intro i j hi hj
    by_cases hij : i ≤ j
    · simp only [hij, ↓reduceIte]; exact hPseg i j hi hj hij
    · simp only [hij, ↓reduceIte]
      exact within_reverse (hPseg j i hj hi (by omega))
  refine ⟨P, hPlen, sym_seg, ?_⟩
  intro z ⟨kz, hw_uz⟩
  have hreach_zv : ∃ k, Within G k z v :=
    ⟨kz + d, within_join (within_reverse hw_uz) hd_spec⟩
  have reach_Pz : ∀ (j : Nat) (hj : j < P.length), ∃ k, Within G k (P[j]'hj) z := by
    intro j hj
    exact ⟨j + kz, within_join (within_reverse (hPdist j hj).1) hw_uz⟩
  have dist_sym_eq : ∀ x y : Fin n, (∃ k, Within G k x y) → dist G x y = dist G y x := by
    intro x y ⟨k, hxy⟩
    have hyx : ∃ k, Within G k y x := ⟨k, within_reverse hxy⟩
    apply Nat.le_antisymm
    · exact (dist_spec ⟨k, hxy⟩).2 _ (within_reverse (dist_spec hyx).1)
    · exact (dist_spec hyx).2 _ (within_reverse (dist_spec ⟨k, hxy⟩).1)
  have step_bridge : ∀ (i : Nat) (hi : i < d),
      IsBridge G (P[i]'(by rw [hPlen]; omega)) (P[i + 1]'(by rw [hPlen]; omega)) :=
    fun i hi => hbridge (hPadj i (by rw [hPlen]; omega))
  have u_in_comp : ∀ (i : Nat) (hi : i < d),
      CompA G (P[i]'(by rw [hPlen]; omega)) (P[i + 1]'(by rw [hPlen]; omega)) u := by
    intro i hi
    apply Classical.byContradiction
    intro hnu
    have hbr := step_bridge i hi
    have hself := compA_self G (P[i]'(by omega)) (P[i + 1]'(by omega))
    have hr0 : ∃ k, Within G k (P[i]'(by omega)) u :=
      ⟨i, within_reverse (hPdist i (by omega)).1⟩
    have hdeq := bridge_dist_eq hbr hself hnu hr0
    have hs0 : dist G (P[i]'(by omega)) u = i :=
      (dist_sym_eq _ _ hr0).trans (hPdist i (by omega)).2.2.1
    have hr1 : ∃ k, Within G k (P[i + 1]'(by omega)) u :=
      ⟨i + 1, within_reverse (hPdist (i + 1) (by omega)).1⟩
    have hs1 : dist G (P[i + 1]'(by omega)) u = i + 1 :=
      (dist_sym_eq _ _ hr1).trans (hPdist (i + 1) (by omega)).2.2.1
    omega
  have v_out_comp : ∀ (i : Nat) (hi : i < d),
      ¬ CompA G (P[i]'(by rw [hPlen]; omega)) (P[i + 1]'(by rw [hPlen]; omega)) v := by
    intro i hi hcv
    have hbr := step_bridge i hi
    have hout := not_compA_other hbr
    have hr1 : ∃ k, Within G k v (P[i + 1]'(by omega)) :=
      ⟨d - (i + 1), within_reverse (hPdist (i + 1) (by omega)).2.1⟩
    have hdeq := bridge_dist_eq hbr hcv hout hr1
    have hs1 : dist G v (P[i + 1]'(by omega)) = d - (i + 1) :=
      (dist_sym_eq _ _ hr1).trans (hPdist (i + 1) (by omega)).2.2.2
    have hr0 : ∃ k, Within G k v (P[i]'(by omega)) :=
      ⟨d - i, within_reverse (hPdist i (by omega)).2.1⟩
    have hs0 : dist G v (P[i]'(by omega)) = d - i :=
      (dist_sym_eq _ _ hr0).trans (hPdist i (by omega)).2.2.2
    omega
  by_cases hz0 : CompA G (P[0]'(by omega)) (P[1]'(by omega)) z
  · refine ⟨0, by omega, reach_Pz 0 (by omega), ?_, ?_⟩
    · simp [hP0]
    · have hbr := step_bridge 0 hpos
      have hv_out := v_out_comp 0 hpos
      have hdeq := bridge_dist_eq hbr hz0 hv_out hreach_zv
      have h01 : P[0 + 1]'(by rw [hPlen]; omega) = P[1]'(by omega) := rfl
      rw [h01] at hdeq
      have hd_p1_v := (hPdist 1 (by omega)).2.2.2
      have hsym : dist G z (P[0]'(by omega)) = dist G (P[0]'(by omega)) z :=
        dist_sym_eq _ _ ⟨_, within_reverse (reach_Pz 0 (by omega)).choose_spec⟩
      simp only [Nat.sub_zero]
      omega
  · have hsubD : d - 1 + 1 = d := by omega
    have hPd_congr : P[d - 1 + 1]'(by omega) = P[d]'(by omega) := by simp only [hsubD]
    by_cases hzD : ¬ CompA G (P[d - 1]'(by omega)) (P[d - 1 + 1]'(by omega)) z
    · refine ⟨d, by omega, reach_Pz d (by omega), ?_, ?_⟩
      · have hbr := step_bridge (d - 1) (by omega)
        have hu_in := u_in_comp (d - 1) (by omega)
        have hdeq := bridge_dist_eq hbr hu_in hzD ⟨kz, hw_uz⟩
        have hd_u_pm := (hPdist (d - 1) (by omega)).2.2.1
        rw [hPd_congr] at hdeq
        omega
      · have hsym : dist G z v = dist G v z := dist_sym_eq z v hreach_zv
        simp [hPD, hsym]
    · have hzD_in : CompA G (P[d - 1]'(by omega)) (P[d - 1 + 1]'(by omega)) z :=
        Classical.not_not.mp hzD
      obtain ⟨j, ⟨hj_lt, hj_in⟩, hj_min⟩ :=
        nat_least (p := fun i => ∃ _ : i < d, CompA G (P[i]'(by omega)) (P[i + 1]'(by omega)) z)
          ⟨d - 1, by omega, hzD_in⟩
      have hj_pos : 1 ≤ j := by
        cases j with
        | zero => exact False.elim (hz0 hj_in)
        | succ _ => omega
      have hsub_j : j - 1 + 1 = j := by omega
      have hprev_out : ¬ CompA G (P[j - 1]'(by omega)) (P[j - 1 + 1]'(by omega)) z := by
        intro hprev
        have := hj_min (j - 1) ⟨by omega, hprev⟩
        omega
      refine ⟨j, by omega, reach_Pz j (by omega), ?_, ?_⟩
      · have hbr1 := step_bridge (j - 1) (by omega)
        have hu_in := u_in_comp (j - 1) (by omega)
        have hdeq1 := bridge_dist_eq hbr1 hu_in hprev_out ⟨kz, hw_uz⟩
        have hd1 := (hPdist (j - 1) (by omega)).2.2.1
        have hcongr : P[j - 1 + 1]'(by omega) = P[j]'(by omega) := by simp only [hsub_j]
        rw [hcongr] at hdeq1
        omega
      · have hbr2 := step_bridge j hj_lt
        have hv_out := v_out_comp j hj_lt
        have hdeq2 := bridge_dist_eq hbr2 hj_in hv_out hreach_zv
        have hd2 := (hPdist (j + 1) (by omega)).2.2.2
        have hsym : dist G z (P[j]'(by omega)) = dist G (P[j]'(by omega)) z :=
          dist_sym_eq _ _ ⟨_, within_reverse (reach_Pz j (by omega)).choose_spec⟩
        omega

end GeodesicProjection

section ForestScheme

private def pairSample {n : Nat} (u v : Fin n) : Sample n :=
  ⟨fun x => x = u ∨ x = v, fun _ => False, fun _ h => h.2⟩

private structure ForestOrigin {n : Nat} (G : Graph n) where
  u : Fin n
  v : Fin n
  ord : u.val ≤ v.val
  reach : ∃ k, Within G k u v
  sideBit : Bool

private noncomputable def ForestOrigin.msg {n : Nat} {G : Graph n} (p : ForestOrigin G) : Msg n :=
  (pairSample p.u p.v, if p.u = p.v then [] else [p.sideBit])

private noncomputable def forestBall {n : Nat} {G : Graph n}
    (hbridge : ∀ {a b : Fin n}, G.adj a b → IsBridge G a b)
    (p : ForestOrigin G) : VertexSet n := by
  classical
  exact if heq : p.u = p.v then
    Ball G p.u 0
  else
    let hpos : 1 ≤ dist G p.u p.v := by
      have hd := (dist_spec p.reach).1
      cases hd_eq : dist G p.u p.v with
      | zero => rw [hd_eq] at hd; exact False.elim (heq hd)
      | succ _ => omega
    let proj := forest_geodesic_projection hbridge (dist G p.u p.v) p.reach rfl hpos
    let P := proj.choose
    have hPlen : P.length = dist G p.u p.v + 1 := proj.choose_spec.1
    if (dist G p.u p.v) % 2 = 0 then
      Ball G (P[(dist G p.u p.v) / 2]'(by omega)) (Int.ofNat ((dist G p.u p.v) / 2))
    else
      let idx := if p.sideBit then (dist G p.u p.v) / 2 + 1 else (dist G p.u p.v) / 2
      Ball G (P[idx]'(by dsimp [idx]; split <;> omega)) (Int.ofNat ((dist G p.u p.v) / 2 + 1))

theorem width_one {n : Nat} {G : Graph n} (base : Fin n) (tw : TreewidthAtMost G 1) :
    Nonempty (ProperCompression n G 2 1) := by
  classical
  have hbridge : ∀ {a b : Fin n}, G.adj a b → IsBridge G a b :=
    fun h => tw1_every_edge_bridge tw h
  apply of_fibers base (fun p : ForestOrigin G => p.msg) (forestBall hbridge)
  · intro p
    unfold forestBall
    by_cases heq : p.u = p.v
    · rw [dif_pos heq]; exact ⟨p.u, 0, fun _ => Iff.rfl⟩
    · rw [dif_neg heq]
      dsimp only
      split <;> exact ⟨_, _, fun _ => Iff.rfl⟩
  · intro s ⟨B, ⟨c, r, hB⟩, hreal⟩ ⟨x₀, hx₀⟩
    have hB_eq : B = Ball G c r := funext fun y => propext (hB y)
    subst hB_eq
    have hr_nonneg : 0 ≤ r := (hreal.1 x₀ hx₀).1
    have reach_pos : ∀ x y, s.pos x → s.pos y → ∃ k, Within G k x y := by
      intro x y hx hy
      exact ⟨r.toNat + r.toNat,
        within_join (within_reverse (hreal.1 x hx).2) (hreal.1 y hy).2⟩
    let pairs : List (Fin n × Fin n) :=
      (elems s.pos).flatMap fun x => (elems s.pos).map fun y => (x, y)
    obtain ⟨maxD, hmaxD_def⟩ : ∃ maxD,
        (pairs.map fun xy => dist G xy.1 xy.2).foldl Nat.max 0 = maxD := ⟨_, rfl⟩
    have hmax_att : ∃ u v, s.pos u ∧ s.pos v ∧ dist G u v = maxD := by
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
      have hd00 : dist G x₀ x₀ = 0 := Nat.eq_zero_of_le_zero ((dist_spec ⟨0, rfl⟩).2 0 rfl)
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
      exact hatt pairs 0 ⟨x₀, x₀, hx₀, hx₀, hd00⟩ hall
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
    obtain ⟨u, hu_def⟩ : ∃ u, (if u₀.val ≤ v₀.val then u₀ else v₀) = u := ⟨_, rfl⟩
    obtain ⟨v, hv_def⟩ : ∃ v, (if u₀.val ≤ v₀.val then v₀ else u₀) = v := ⟨_, rfl⟩
    have hu : s.pos u := by rw [← hu_def]; split <;> assumption
    have hv : s.pos v := by rw [← hv_def]; split <;> assumption
    have hord : u.val ≤ v.val := by rw [← hu_def, ← hv_def]; split <;> omega
    have hreach_uv : ∃ k, Within G k u v := reach_pos u v hu hv
    have hduv : dist G u v = maxD := by
      rw [← hu_def, ← hv_def]
      by_cases h : u₀.val ≤ v₀.val
      · simp [h, hduv₀]
      · simp only [h, ↓reduceIte]
        have hr0 := reach_pos u₀ v₀ hu₀ hv₀
        have hr1 := reach_pos v₀ u₀ hv₀ hu₀
        have hsym : dist G v₀ u₀ = dist G u₀ v₀ := by
          apply Nat.le_antisymm
          · exact (dist_spec hr1).2 _ (within_reverse (dist_spec hr0).1)
          · exact (dist_spec hr0).2 _ (within_reverse (dist_spec hr1).1)
        rw [hsym, hduv₀]
    by_cases hD0 : maxD = 0
    · have hall_eq : ∀ x, s.pos x → x = u := by
        intro x hx
        have hrx := reach_pos u x hu hx
        have hd0 : dist G u x = 0 := by have := hmax_ub u x hu hx; omega
        have hw0 := (dist_spec hrx).1
        rw [hd0] at hw0; cases hw0; rfl
      let p : ForestOrigin G := ⟨u, u, Nat.le_refl _, ⟨0, rfl⟩, false⟩
      refine ⟨p, ⟨u, Or.inl (Or.inl rfl)⟩, ?_, ?_, ?_, ?_⟩
      · refine ⟨?_, fun _ h => h.elim⟩
        intro x hx; dsimp [ForestOrigin.msg, pairSample, p] at hx
        rcases hx with rfl | rfl <;> exact hu
      · apply card_cover _ [u, u]
        intro x hx; dsimp [ForestOrigin.msg, pairSample, supp, p] at hx
        rcases hx with (rfl | rfl) | hfalse
        · simp
        · simp
        · exact False.elim hfalse
      · dsimp [ForestOrigin.msg, p]; simp
      · intro q hmsg
        have hpos_eq : (pairSample q.u q.v).pos = (pairSample u u).pos :=
          congrArg (fun m : Msg n => m.1.pos) hmsg
        have hqu : q.u = u := by
          have : (pairSample q.u q.v).pos q.u := Or.inl rfl
          rw [hpos_eq] at this; exact this.elim id id
        have hqv : q.v = u := by
          have : (pairSample q.u q.v).pos q.v := Or.inr rfl
          rw [hpos_eq] at this; exact this.elim id id
        have hquv : q.u = q.v := hqu.trans hqv.symm
        unfold forestBall
        rw [dif_pos hquv, hqu]
        refine ⟨?_, ?_⟩
        · intro x hx
          have hxu := hall_eq x hx; rw [hxu]
          exact (radius_zero G u u).mpr rfl
        · intro y hny hbu
          have hyu : u = y := (radius_zero G u y).mp hbu
          rw [← hyu] at hny
          exact s.disjoint u ⟨hu, hny⟩
    · have hD_pos : 1 ≤ maxD := by omega
      have huv_ne : u ≠ v := by
        intro e
        have : dist G v v = 0 := Nat.eq_zero_of_le_zero ((dist_spec ⟨0, rfl⟩).2 0 rfl)
        rw [e] at hduv; omega
      have hD_pos' : 1 ≤ dist G u v := by omega
      let proj := forest_geodesic_projection hbridge (dist G u v) hreach_uv rfl hD_pos'
      let P := proj.choose
      obtain ⟨hPlen, hPseg, hPproj⟩ := proj.choose_spec
      have hPlen_max : P.length = maxD + 1 := by rw [hPlen, hduv]
      have hreach_uc : ∃ k, Within G k u c :=
        ⟨r.toNat, within_reverse (hreal.1 u hu).2⟩
      obtain ⟨jc, hjc_lt, hreach_Pjc, hduc, hdcv⟩ := hPproj c hreach_uc
      have hcu_le : dist G u c ≤ r.toNat :=
        (dist_spec hreach_uc).2 _ (within_reverse (hreal.1 u hu).2)
      have hcv_le : dist G c v ≤ r.toNat :=
        (dist_spec ⟨r.toNat, (hreal.1 v hv).2⟩).2 _ (hreal.1 v hv).2
      let sideBit : Bool := decide ((dist G u v) / 2 + 1 ≤ jc)
      let p : ForestOrigin G := ⟨u, v, hord, hreach_uv, sideBit⟩
      have origin_eq : ∀ q : ForestOrigin G, q.msg = p.msg →
          q.u = u ∧ q.v = v ∧ q.sideBit = sideBit := by
        intro q hmsg
        have hpos_eq : (pairSample q.u q.v).pos = (pairSample u v).pos :=
          congrArg (fun m : Msg n => m.1.pos) hmsg
        have hqu_mem : q.u = u ∨ q.u = v := by
          have : (pairSample q.u q.v).pos q.u := Or.inl rfl
          rw [hpos_eq] at this; exact this
        have hqv_mem : q.v = u ∨ q.v = v := by
          have : (pairSample q.u q.v).pos q.v := Or.inr rfl
          rw [hpos_eq] at this; exact this
        have hu_mem : u = q.u ∨ u = q.v := by
          have : (pairSample u v).pos u := Or.inl rfl
          rw [← hpos_eq] at this; exact this
        have hv_mem : v = q.u ∨ v = q.v := by
          have : (pairSample u v).pos v := Or.inr rfl
          rw [← hpos_eq] at this; exact this
        have hquv_ne : q.u ≠ q.v := by
          intro heq
          rcases hu_mem with h1 | h1 <;> rcases hv_mem with h2 | h2
          · exact huv_ne (h1.trans h2.symm)
          · exact huv_ne (h1.trans (heq.trans h2.symm))
          · exact huv_ne (h1.trans (heq.symm.trans h2.symm))
          · exact huv_ne (h1.trans h2.symm)
        have hpair : q.u = u ∧ q.v = v := by
          have hord_uv : u.val < v.val := by have := Fin.val_ne_of_ne huv_ne; omega
          have hord_q : q.u.val < q.v.val := by
            have := q.ord; have := Fin.val_ne_of_ne hquv_ne; omega
          rcases hqu_mem with h1 | h1 <;> rcases hqv_mem with h2 | h2
          · exact False.elim (hquv_ne (h1.trans h2.symm))
          · exact ⟨h1, h2⟩
          · rw [h1, h2] at hord_q; omega
          · exact False.elim (hquv_ne (h1.trans h2.symm))
        have hbits : (if q.u = q.v then [] else [q.sideBit]) =
            (if u = v then [] else [sideBit]) := congrArg Prod.snd hmsg
        simp only [hquv_ne, huv_ne, ↓reduceIte, List.cons.injEq, and_true] at hbits
        exact ⟨hpair.1, hpair.2, hbits⟩
      refine ⟨p, ⟨u, Or.inl (Or.inl rfl)⟩, ?_, ?_, ?_, ?_⟩
      · refine ⟨?_, fun _ h => h.elim⟩
        intro x hx; dsimp [ForestOrigin.msg, pairSample, p] at hx
        rcases hx with rfl | rfl <;> assumption
      · apply card_cover _ [u, v]
        intro x hx; dsimp [ForestOrigin.msg, pairSample, supp, p] at hx
        rcases hx with (rfl | rfl) | hfalse
        · simp
        · simp
        · exact False.elim hfalse
      · dsimp [ForestOrigin.msg, p]; simp [huv_ne]
      · intro q hmsg
        obtain ⟨hqu, hqv, hqbit⟩ := origin_eq q hmsg
        have hqp : q = p := by
          cases q; dsimp [p] at hqu hqv hqbit; subst hqu; subst hqv; subst hqbit; rfl
        subst hqp
        unfold forestBall
        rw [dif_neg huv_ne]
        dsimp only
        obtain ⟨ρ, hρ_def⟩ : ∃ ρ, (dist G u v) / 2 = ρ := ⟨_, rfl⟩
        by_cases heven : (dist G u v) % 2 = 0
        · rw [if_pos heven]
          have hD_2ρ : dist G u v = 2 * ρ := by omega
          have hρ_lt : (dist G u v) / 2 < P.length := by omega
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
              dsimp only [P] at *; by_cases hle : (dist G u v) / 2 ≤ jx <;> simp only [hle, ↓reduceIte] <;> omega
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
              dsimp only [P] at *; by_cases hle : jc ≤ (dist G u v) / 2 <;> simp only [hle, ↓reduceIte] <;> omega
            exact hreal.2 y hny ⟨hr_nonneg, within_mono hw_cy hlen_le⟩
        · rw [if_neg heven]
          have hD_odd : dist G u v = 2 * ρ + 1 := by omega
          by_cases hsb : (dist G u v) / 2 + 1 ≤ jc
          · have hsb_true : p.sideBit = true := decide_eq_true hsb
            simp only [hsb_true, ↓reduceIte]
            have hρ1_lt : (dist G u v) / 2 + 1 < P.length := by omega
            refine ⟨?_, ?_⟩
            · intro x hx
              obtain ⟨jx, hjx_lt, hreach_Pjx, hdux, hdxv⟩ := hPproj x (reach_pos u x hu hx)
              have hux_le : dist G u x ≤ dist G u v := by rw [hduv]; exact hmax_ub u x hu hx
              have hxv_le : dist G x v ≤ dist G u v := by rw [hduv]; exact hmax_ub x v hx hv
              have hw_seg := hPseg ((dist G u v) / 2 + 1) jx hρ1_lt hjx_lt
              have hw_jx := (dist_spec hreach_Pjx).1
              have hw_tot := within_join hw_seg hw_jx
              have hlen_le : (if (dist G u v) / 2 + 1 ≤ jx then jx - ((dist G u v) / 2 + 1)
                  else ((dist G u v) / 2 + 1) - jx) + dist G (P[jx]'hjx_lt) x ≤
                  (dist G u v) / 2 + 1 := by
                dsimp only [P] at *; by_cases hle : (dist G u v) / 2 + 1 ≤ jx <;> simp only [hle, ↓reduceIte] <;> omega
              refine ⟨Int.natCast_nonneg _, ?_⟩
              have hto : (Int.ofNat ((dist G u v) / 2 + 1)).toNat = (dist G u v) / 2 + 1 := rfl
              rw [hto]
              exact within_mono hw_tot hlen_le
            · intro y hny hby
              have hw_my : Within G ((dist G u v) / 2 + 1) (P[(dist G u v) / 2 + 1]'hρ1_lt) y := hby.2
              have hw_c_jc : Within G (dist G (P[jc]'hjc_lt) c) c (P[jc]'hjc_lt) :=
                within_reverse (dist_spec hreach_Pjc).1
              have hw_jc_m := hPseg jc ((dist G u v) / 2 + 1) hjc_lt hρ1_lt
              have hw_cy := within_join (within_join hw_c_jc hw_jc_m) hw_my
              have hlen_le : dist G (P[jc]'hjc_lt) c +
                  (if jc ≤ (dist G u v) / 2 + 1 then ((dist G u v) / 2 + 1) - jc
                   else jc - ((dist G u v) / 2 + 1)) + ((dist G u v) / 2 + 1) ≤ r.toNat := by
                dsimp only [P] at *; by_cases hle : jc ≤ (dist G u v) / 2 + 1 <;> simp only [hle, ↓reduceIte] <;> omega
              exact hreal.2 y hny ⟨hr_nonneg, within_mono hw_cy hlen_le⟩
          · have hsb_false : p.sideBit = false := decide_eq_false hsb
            simp only [hsb_false, Bool.false_eq_true, ↓reduceIte]
            have hρ_lt : (dist G u v) / 2 < P.length := by omega
            refine ⟨?_, ?_⟩
            · intro x hx
              obtain ⟨jx, hjx_lt, hreach_Pjx, hdux, hdxv⟩ := hPproj x (reach_pos u x hu hx)
              have hux_le : dist G u x ≤ dist G u v := by rw [hduv]; exact hmax_ub u x hu hx
              have hxv_le : dist G x v ≤ dist G u v := by rw [hduv]; exact hmax_ub x v hx hv
              have hw_seg := hPseg ((dist G u v) / 2) jx hρ_lt hjx_lt
              have hw_jx := (dist_spec hreach_Pjx).1
              have hw_tot := within_join hw_seg hw_jx
              have hlen_le : (if (dist G u v) / 2 ≤ jx then jx - (dist G u v) / 2
                  else (dist G u v) / 2 - jx) + dist G (P[jx]'hjx_lt) x ≤
                  (dist G u v) / 2 + 1 := by
                dsimp only [P] at *; by_cases hle : (dist G u v) / 2 ≤ jx <;> simp only [hle, ↓reduceIte] <;> omega
              refine ⟨Int.natCast_nonneg _, ?_⟩
              have hto : (Int.ofNat ((dist G u v) / 2 + 1)).toNat = (dist G u v) / 2 + 1 := rfl
              rw [hto]
              exact within_mono hw_tot hlen_le
            · intro y hny hby
              have hw_my : Within G ((dist G u v) / 2 + 1) (P[(dist G u v) / 2]'hρ_lt) y := hby.2
              have hw_c_jc : Within G (dist G (P[jc]'hjc_lt) c) c (P[jc]'hjc_lt) :=
                within_reverse (dist_spec hreach_Pjc).1
              have hw_jc_m := hPseg jc ((dist G u v) / 2) hjc_lt hρ_lt
              have hw_cy := within_join (within_join hw_c_jc hw_jc_m) hw_my
              have hjc_le : jc ≤ (dist G u v) / 2 := by omega
              have hlen_le : dist G (P[jc]'hjc_lt) c +
                  (if jc ≤ (dist G u v) / 2 then (dist G u v) / 2 - jc
                   else jc - (dist G u v) / 2) + ((dist G u v) / 2 + 1) ≤ r.toNat := by
                dsimp only [P] at *; simp only [hjc_le, ↓reduceIte]; omega
              exact hreal.2 y hny ⟨hr_nonneg, within_mono hw_cy hlen_le⟩

end ForestScheme
end Research.Compact.Forest1
