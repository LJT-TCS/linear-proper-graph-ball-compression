import Research.Proofs.Lead.UniqueHitCode
import Research.Proofs.A0031.Band

namespace Research.Compact.Tree2t
open Lead A0031 A0031.Sweep UniqueHit

section ForestHelpers

def ParentAdj {a h : Nat} (F : ForestWitness a h) (i j : Fin a) : Prop :=
  ParentStep F i j ∨ ParentStep F j i

theorem parentAdj_symm {a h : Nat} {F : ForestWitness a h} {i j : Fin a}
    (h1 : ParentAdj F i j) : ParentAdj F j i :=
  h1.symm

theorem parentAdj_irrefl {a h : Nat} {F : ForestWitness a h} (i : Fin a) :
    ¬ ParentAdj F i i := by
  intro h1
  rcases h1 with h1 | h1 <;> (have := F.parent_depth i i h1; omega)

theorem strictAncestor_iff_parent {a h : Nat} {F : ForestWitness a h} {u v : Fin a} :
    StrictAncestor F u v ↔ ∃ p, ParentStep F p v ∧ (u = p ∨ StrictAncestor F u p) := by
  constructor
  · intro hsa
    induction hsa with
    | @parent x y hxy => exact ⟨x, hxy, Or.inl rfl⟩
    | @trans _ _ _ hxy _ _ ih2 =>
      obtain ⟨p', hpz, hyp⟩ := ih2
      rcases hyp with rfl | hyp
      · exact ⟨_, hpz, Or.inr hxy⟩
      · exact ⟨p', hpz, Or.inr (.trans hxy hyp)⟩
  · rintro ⟨p, hpv, rfl | hup⟩
    · exact .parent hpv
    · exact .trans hup (.parent hpv)

def InSubtree {a h : Nat} (F : ForestWitness a h) (q x : Fin a) : Prop :=
  x = q ∨ StrictAncestor F q x

theorem inSubtree_step {a h : Nat} {F : ForestWitness a h} {p q b c : Fin a}
    (hpq : ParentStep F p q) (hbc : ParentStep F b c) (hb : b ≠ p) :
    InSubtree F q b ↔ InSubtree F q c := by
  constructor
  · intro hqb
    rcases hqb with rfl | hqb
    · exact Or.inr (.parent hbc)
    · exact Or.inr (.trans hqb (.parent hbc))
  · intro hqc
    rcases hqc with rfl | hqc
    · have e1 : F.parent c = some b := hbc
      have e2 : F.parent c = some p := hpq
      have : b = p := Option.some.inj (e1.symm.trans e2)
      exact False.elim (hb this)
    · obtain ⟨p', hp'c, hqp'⟩ := strictAncestor_iff_parent.mp hqc
      have e1 : F.parent c = some b := hbc
      have e2 : F.parent c = some p' := hp'c
      have : p' = b := Option.some.inj (e2.symm.trans e1)
      subst this
      rcases hqp' with rfl | hqp'
      · exact Or.inl rfl
      · exact Or.inr hqp'

theorem inSubtree_adj {a h : Nat} {F : ForestWitness a h} {p q b c : Fin a}
    (hpq : ParentStep F p q) (hadj : ParentAdj F b c) (hb : b ≠ p) (hc : c ≠ p) :
    InSubtree F q b ↔ InSubtree F q c := by
  rcases hadj with h1 | h1
  · exact inSubtree_step hpq h1 hb
  · exact (inSubtree_step hpq h1 hc).symm

def avoidGraph {a h : Nat} (F : ForestWitness a h) (P : Fin a → Prop) : Graph a where
  adj i j := ParentAdj F i j ∧ ¬ P i ∧ ¬ P j
  symmetric _ _ h1 := ⟨h1.1.symm, h1.2.2, h1.2.1⟩
  loopless i h1 := parentAdj_irrefl i h1.1

theorem within_inSubtree {a h : Nat} {F : ForestWitness a h} {P : Fin a → Prop}
    {p q : Fin a} (hp : P p) (hpq : ParentStep F p q) :
    ∀ {r : Nat} {i j : Fin a}, Within (avoidGraph F P) r i j →
      (InSubtree F q i ↔ InSubtree F q j)
  | 0, _, _, rfl => Iff.rfl
  | _ + 1, _, _, .inl hw => within_inSubtree hp hpq hw
  | _ + 1, i, _, .inr ⟨x, hx, hxj⟩ =>
    have hib : i ≠ p := fun e => hx.2.1 (e ▸ hp)
    have hxb : x ≠ p := fun e => hx.2.2 (e ▸ hp)
    (inSubtree_adj hpq hx.1 hib hxb).trans (within_inSubtree hp hpq hxj)

theorem unique_exit_neighbor {a h : Nat} {F : ForestWitness a h} {P : Fin a → Prop}
    {p i q₁ q₂ : Fin a} {r₁ r₂ : Nat}
    (hp : P p)
    (hw₁ : Within (avoidGraph F P) r₁ i q₁)
    (hw₂ : Within (avoidGraph F P) r₂ i q₂)
    (ha₁ : ParentAdj F q₁ p) (ha₂ : ParentAdj F q₂ p) : q₁ = q₂ := by
  have child_eq {c d : Fin a} (hc : ParentStep F p c) (hd : ParentAdj F d p)
      (hsub : InSubtree F c d) : c = d := by
    rcases hd with hdp | hpd
    · have : StrictAncestor F c p := by
        rcases hsub with rfl | hcd
        · exact .parent hdp
        · exact .trans hcd (.parent hdp)
      have hlt := ancestor_depth_lt F this
      have hpc := F.parent_depth p c hc
      omega
    · rcases hsub with rfl | hcd
      · rfl
      · have hlt := ancestor_depth_lt F hcd
        have h1 := F.parent_depth p c hc
        have h2 := F.parent_depth p d hpd
        omega
  rcases ha₁ with hq₁p | hpq₁
  · rcases ha₂ with hq₂p | hpq₂
    · have e1 : F.parent p = some q₁ := hq₁p
      have e2 : F.parent p = some q₂ := hq₂p
      exact Option.some.inj (e1.symm.trans e2)
    · have hsub_i : InSubtree F q₂ i := (within_inSubtree hp hpq₂ hw₂).mpr (Or.inl rfl)
      have hsub_1 : InSubtree F q₂ q₁ := (within_inSubtree hp hpq₂ hw₁).mp hsub_i
      exact (child_eq hpq₂ (.inl hq₁p) hsub_1).symm
  · have hsub_i : InSubtree F q₁ i := (within_inSubtree hp hpq₁ hw₁).mpr (Or.inl rfl)
    have hsub_2 : InSubtree F q₁ q₂ := (within_inSubtree hp hpq₁ hw₂).mp hsub_i
    exact child_eq hpq₁ ha₂ hsub_2

end ForestHelpers

section EqualBagContraction

private def embed {m : Nat} (q₀ : Fin (m + 1)) (i : Fin m) : Fin (m + 1) :=
  if i.val < q₀.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

private theorem embed_ne {m : Nat} (q₀ : Fin (m + 1)) (i : Fin m) : embed q₀ i ≠ q₀ := by
  dsimp [embed]
  by_cases hi : i.val < q₀.val <;> simp only [hi, ↓reduceIte] <;>
    (intro h; have := congrArg Fin.val h; dsimp at this; omega)

private theorem embed_inj {m : Nat} (q₀ : Fin (m + 1)) {i j : Fin m}
    (h : embed q₀ i = embed q₀ j) : i = j := by
  apply Fin.ext
  dsimp [embed] at h
  by_cases hi : i.val < q₀.val <;> by_cases hj : j.val < q₀.val <;>
    simp only [hi, hj, ↓reduceIte] at h <;>
    (have := congrArg Fin.val h; dsimp at this; omega)

private def unembed {m : Nat} (q₀ : Fin (m + 1)) (defVal : Fin m) (x : Fin (m + 1)) : Fin m :=
  if h1 : x.val < q₀.val then ⟨x.val, by omega⟩
  else if h2 : x = q₀ then defVal
  else ⟨x.val - 1, by have := Fin.val_ne_of_ne h2; omega⟩

private theorem unembed_embed {m : Nat} (q₀ : Fin (m + 1)) (defVal : Fin m) (i : Fin m) :
    unembed q₀ defVal (embed q₀ i) = i := by
  apply Fin.ext
  dsimp [unembed, embed]
  by_cases hi : i.val < q₀.val
  · simp [hi]
  · have hnot : ¬ (i.val + 1 < q₀.val) := by omega
    have hne : (⟨i.val + 1, by omega⟩ : Fin (m + 1)) ≠ q₀ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [hi, hnot, hne]

private theorem embed_unembed {m : Nat} (q₀ : Fin (m + 1)) (defVal : Fin m)
    {x : Fin (m + 1)} (hx : x ≠ q₀) : embed q₀ (unembed q₀ defVal x) = x := by
  apply Fin.ext
  dsimp [unembed, embed]
  by_cases h1 : x.val < q₀.val
  · simp [h1]
  · simp only [h1, ↓reduceDIte, hx]
    have hnot : ¬ (x.val - 1 < q₀.val) := by
      have := Fin.val_ne_of_ne hx; omega
    simp only [hnot, ↓reduceIte]
    have := Fin.val_ne_of_ne hx; omega

private def ancNode {m : Nat} (par : Fin m → Option (Fin m)) : Nat → Fin m → Fin m
  | 0, x => x
  | k + 1, x => match par x with
    | none => x
    | some u => ancNode par k u

private theorem nodup_map_of_inj {α β : Type} {xs : List α} (f : α → β)
    (hxs : xs.Nodup) (hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, htail⟩ := List.nodup_cons.mp hxs
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih htail (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
    intro hmem
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
    have eq := hinj b (List.mem_cons_of_mem a hb) a List.mem_cons_self hfb
    exact ha (eq ▸ hb)

private theorem depth_lt_card {m : Nat} (par : Fin m → Option (Fin m)) (dep : Fin m → Nat)
    (hroot : ∀ v, par v = none → dep v = 0)
    (hpar : ∀ u v, par v = some u → dep v = dep u + 1) (v : Fin m) : dep v < m := by
  have anc_dep : ∀ k (x : Fin m), k ≤ dep x → dep (ancNode par k x) = dep x - k := by
    intro k
    induction k with
    | zero => intro x _; rfl
    | succ k ih =>
      intro x hk
      cases hp : par x with
      | none => have := hroot x hp; omega
      | some u =>
        have hdu := hpar u x hp
        simp only [ancNode, hp]
        have := ih u (by omega)
        omega
  let xs : List (Fin m) := (List.range (dep v + 1)).map (fun k => ancNode par k v)
  have hnd : xs.Nodup := by
    apply nodup_map_of_inj _ List.nodup_range
    intro k₁ hk₁ k₂ hk₂ heq
    have l1 : k₁ ≤ dep v := by have := List.mem_range.mp hk₁; omega
    have l2 : k₂ ≤ dep v := by have := List.mem_range.mp hk₂; omega
    have d1 := anc_dep k₁ v l1
    have d2 := anc_dep k₂ v l2
    rw [heq] at d1; omega
  have hcov := cover hnd (ys := List.finRange m) (fun _ _ => List.mem_finRange _)
  have hlen : xs.length = dep v + 1 := by simp [xs]
  have hfr : (List.finRange m).length = m := List.length_finRange
  omega

private theorem contract_one_step {m n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t (m + 1) G) {p₀ q₀ : Fin (m + 1)}
    (hpq : ParentStep D.forest p₀ q₀) (hbag : D.bags p₀ = D.bags q₀) :
    Nonempty (TreeDecomposition n t m G) := by
  classical
  have hp_ne_q : p₀ ≠ q₀ := by
    intro e; subst e; have := D.forest.parent_depth p₀ p₀ hpq; omega
  have hm_pos : 0 < m := by
    cases m with
    | zero =>
      have : p₀ = q₀ := Fin.ext (by omega)
      exact False.elim (hp_ne_q this)
    | succ k => omega
  let dummy : Fin m := ⟨0, hm_pos⟩
  let p₀' : Fin m := unembed q₀ dummy p₀
  have hp₀_emb : embed q₀ p₀' = p₀ := embed_unembed q₀ dummy hp_ne_q
  let φ (x : Fin (m + 1)) : Fin m := unembed q₀ p₀' x
  have φ_q₀ : φ q₀ = p₀' := by simp [φ, unembed]
  have φ_p₀ : φ p₀ = p₀' := by
    have := unembed_embed q₀ p₀' p₀'
    rw [hp₀_emb] at this; exact this
  have φ_emb (i : Fin m) : φ (embed q₀ i) = i := unembed_embed q₀ p₀' i
  have emb_φ {x : Fin (m + 1)} (hx : x ≠ q₀) : embed q₀ (φ x) = x := embed_unembed q₀ p₀' hx
  have hroot_ne_q : D.root ≠ q₀ := by
    intro e
    have hr : D.forest.parent D.root = none := (D.root_unique D.root).mpr rfl
    rw [e] at hr
    have hsome : D.forest.parent q₀ = some p₀ := hpq
    rw [hr] at hsome; cases hsome
  let root' : Fin m := φ D.root
  have hroot_emb : embed q₀ root' = D.root := emb_φ hroot_ne_q
  let par' (i : Fin m) : Option (Fin m) :=
    match D.forest.parent (embed q₀ i) with
    | none => none
    | some y => some (φ y)
  let dep' (i : Fin m) : Nat :=
    if StrictAncestor D.forest q₀ (embed q₀ i) then D.forest.depth (embed q₀ i) - 1
    else D.forest.depth (embed q₀ i)
  have hroot_dep' (i : Fin m) (hnone : par' i = none) : dep' i = 0 := by
    dsimp [par'] at hnone
    cases hp : D.forest.parent (embed q₀ i) with
    | some y => rw [hp] at hnone; cases hnone
    | none =>
      have hd0 := D.forest.root_depth _ hp
      have hno : ¬ StrictAncestor D.forest q₀ (embed q₀ i) := by
        intro hsa; have := ancestor_depth_lt D.forest hsa; omega
      simp [dep', hno, hd0]
  have hpar_dep' (u v : Fin m) (huv : par' v = some u) : dep' v = dep' u + 1 := by
    dsimp [par'] at huv
    cases hp : D.forest.parent (embed q₀ v) with
    | none => rw [hp] at huv; cases huv
    | some y =>
      rw [hp] at huv
      have hu_eq : u = φ y := (Option.some.inj huv).symm
      rw [hu_eq]
      by_cases hyq : y = q₀
      · rw [hyq] at hp ⊢
        rw [φ_q₀]
        have hsa_v : StrictAncestor D.forest q₀ (embed q₀ v) := .parent hp
        have hno_p : ¬ StrictAncestor D.forest q₀ p₀ := by
          intro hsa
          have h1 := ancestor_depth_lt D.forest hsa
          have h2 := D.forest.parent_depth p₀ q₀ hpq
          omega
        have hdv := D.forest.parent_depth q₀ (embed q₀ v) hp
        have hdp := D.forest.parent_depth p₀ q₀ hpq
        simp only [dep', hp₀_emb, hsa_v, hno_p, ↓reduceIte]
        omega
      · have hy_emb : embed q₀ (φ y) = y := emb_φ hyq
        have hiff : StrictAncestor D.forest q₀ (embed q₀ v) ↔ StrictAncestor D.forest q₀ y := by
          constructor
          · intro hsa
            obtain ⟨p', hp'v, hqp'⟩ := strictAncestor_iff_parent.mp hsa
            have e1 : D.forest.parent (embed q₀ v) = some y := hp
            have e2 : D.forest.parent (embed q₀ v) = some p' := hp'v
            have : p' = y := Option.some.inj (e2.symm.trans e1)
            subst this
            exact hqp'.resolve_left (fun e => hyq e.symm)
          · intro hqy
            exact .trans hqy (.parent hp)
        have hdv := D.forest.parent_depth y (embed q₀ v) hp
        by_cases hqy : StrictAncestor D.forest q₀ y
        · have hqv : StrictAncestor D.forest q₀ (embed q₀ v) := hiff.mpr hqy
          have hpos : 1 ≤ D.forest.depth y := by
            have := ancestor_depth_lt D.forest hqy; omega
          simp only [dep', hy_emb, hqv, hqy, ↓reduceIte]
          omega
        · have hnqv : ¬ StrictAncestor D.forest q₀ (embed q₀ v) := fun h => hqy (hiff.mp h)
          simp only [dep', hy_emb, hnqv, hqy, ↓reduceIte, hdv]
  let F' : ForestWitness m m := {
    parent := par'
    depth := dep'
    depth_lt := depth_lt_card par' dep' hroot_dep' hpar_dep'
    root_depth := hroot_dep'
    parent_depth := hpar_dep'
  }
  have hroot_uniq' (i : Fin m) : F'.parent i = none ↔ i = root' := by
    dsimp [F', par']
    cases hp : D.forest.parent (embed q₀ i) with
    | some y =>
      simp only [reduceCtorEq, false_iff]
      intro hi; subst hi
      rw [hroot_emb, (D.root_unique D.root).mpr rfl] at hp; cases hp
    | none =>
      simp only [true_iff]
      have he := (D.root_unique (embed q₀ i)).mp hp
      have := congrArg φ he
      simpa [φ_emb, root'] using this
  let bags' (i : Fin m) : VertexSet n := D.bags (embed q₀ i)
  have bags_φ (x : Fin (m + 1)) : bags' (φ x) = D.bags x := by
    by_cases hx : x = q₀
    · subst hx; dsimp [bags']; rw [φ_q₀, hp₀_emb, hbag]
    · dsimp [bags']; rw [emb_φ hx]
  have step_φ {x y : Fin (m + 1)} (hxy : ParentStep D.forest x y) :
      φ x = φ y ∨ ParentStep F' (φ x) (φ y) := by
    by_cases hy : y = q₀
    · rw [hy] at hxy ⊢
      have e1 : D.forest.parent q₀ = some x := hxy
      have e2 : D.forest.parent q₀ = some p₀ := hpq
      have hx : x = p₀ := Option.some.inj (e1.symm.trans e2)
      rw [hx, φ_p₀, φ_q₀]; exact Or.inl rfl
    · right
      change par' (φ y) = some (φ x)
      dsimp [par']
      rw [emb_φ hy]
      have hsome : D.forest.parent y = some x := hxy
      rw [hsome]
  refine ⟨{
    forest := F'
    root := root'
    root_unique := hroot_uniq'
    bags := bags'
    vertex_covered := fun v => by
      obtain ⟨x, hx⟩ := D.vertex_covered v
      exact ⟨φ x, by rw [bags_φ]; exact hx⟩
    edge_covered := fun u v huv => by
      obtain ⟨x, hu, hv⟩ := D.edge_covered u v huv
      exact ⟨φ x, by rw [bags_φ]; exact hu, by rw [bags_φ]; exact hv⟩
    width_bound := fun i => D.width_bound (embed q₀ i)
    occurrences_connected := fun v => by
      intro i j hi hj
      have hi' : D.bags (embed q₀ i) v := hi
      have hj' : D.bags (embed q₀ j) v := hj
      obtain ⟨r, hw⟩ := D.occurrences_connected v (embed q₀ i) (embed q₀ j) hi' hj'
      let G_old : Graph (m + 1) := Graph.mk
        (fun x y => (ParentStep D.forest x y ∨ ParentStep D.forest y x) ∧ D.bags x v ∧ D.bags y v)
        (fun x y h => ⟨h.1.symm, h.2.2, h.2.1⟩)
        (fun x h => parentAdj_irrefl x h.1)
      let G_new : Graph m := Graph.mk
        (fun x y => (ParentStep F' x y ∨ ParentStep F' y x) ∧ bags' x v ∧ bags' y v)
        (fun x y h => ⟨h.1.symm, h.2.2, h.2.1⟩)
        (fun x h => parentAdj_irrefl x h.1)
      have push : ∀ {k : Nat} {x y : Fin (m + 1)},
          Within G_old k x y → Within G_new k (φ x) (φ y) := by
        intro k
        induction k with
        | zero => intro x y h; cases h; rfl
        | succ k ih =>
          intro x y h
          rcases h with h | ⟨z, hz, hzy⟩
          · exact Or.inl (ih h)
          · have hbx : bags' (φ x) v := by rw [bags_φ]; exact hz.2.1
            have hbz : bags' (φ z) v := by rw [bags_φ]; exact hz.2.2
            rcases hz.1 with hxz | hzx
            · rcases step_φ hxz with heq | hst
              · rw [heq]; exact Or.inl (ih hzy)
              · exact Or.inr ⟨φ z, ⟨Or.inl hst, hbx, hbz⟩, ih hzy⟩
            · rcases step_φ hzx with heq | hst
              · rw [← heq]; exact Or.inl (ih hzy)
              · exact Or.inr ⟨φ z, ⟨Or.inr hst, hbx, hbz⟩, ih hzy⟩
      refine ⟨r, ?_⟩
      have := push hw
      simpa only [φ_emb] using this
  }⟩

theorem reduce_td {a n t : Nat} {G : Graph n} (D : TreeDecomposition n t a G) :
    ∃ a', ∃ D' : TreeDecomposition n t a' G,
      ∀ p q, ParentStep D'.forest p q → D'.bags p ≠ D'.bags q := by
  classical
  induction a with
  | zero => exact False.elim (Fin.elim0 D.root)
  | succ m ih =>
    by_cases hred : ∃ p q, ParentStep D.forest p q ∧ D.bags p = D.bags q
    · obtain ⟨p, q, hpq, hbag⟩ := hred
      obtain ⟨D_next⟩ := contract_one_step D hpq hbag
      exact ih D_next
    · refine ⟨m + 1, D, ?_⟩
      intro p q hpq heq
      exact hred ⟨p, q, hpq, heq⟩

end EqualBagContraction

section SymmetricUnorderedAnchors

inductive AnchorSpec (n : Nat) where
  | oneBag (x : Fin n)
  | oneFull (x : Fin n)
  | twoTop (x y : Fin n)
  | twoLo0 (x y : Fin n)
  | twoLo1 (x y : Fin n)
  | threeSym (x y z : Fin n)
  deriving DecidableEq

def AnchorSpec.verts {n : Nat} : AnchorSpec n → List (Fin n)
  | .oneBag x => [x]
  | .oneFull x => [x]
  | .twoTop x y => [x, y]
  | .twoLo0 x y => [x, y]
  | .twoLo1 x y => [x, y]
  | .threeSym x y z => [x, y, z]

def AnchorSpec.Ordered {n : Nat} : AnchorSpec n → Prop
  | .oneBag _ => True
  | .oneFull _ => True
  | .twoTop x y => x.val < y.val
  | .twoLo0 x y => x.val < y.val
  | .twoLo1 x y => x.val < y.val
  | .threeSym x y z => x.val < y.val ∧ y.val < z.val

def singleBagCut {a n t : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (p : Fin a) : Cut G where
  left := D.bags p
  right := fun _ => True
  edge _ _ _ := Or.inr ⟨trivial, trivial⟩

theorem singleBagCut_wall_bound {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (p : Fin a) :
    setCard (singleBagCut D p).wall ≤ t + 1 := by
  have heq : (singleBagCut D p).wall = D.bags p := by
    funext v; apply propext; simp [Cut.wall, singleBagCut]
  rw [heq]
  exact D.width_bound p

private theorem sweep_swap {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (u v : Fin a) :
    join D u v = join D v u := by
  apply Nat.le_antisymm <;> exact (same D).mp (((same D).mpr (Nat.le_refl _)).symm)

private theorem sweep_self {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (u : Fin a) :
    join D u u = 0 :=
  Nat.eq_zero_of_le_zero ((same D).mp rfl)

private theorem sweep_inBand {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {u : Fin a} {lo hi : Nat} {i : Fin a} :
    band D u lo hi i ↔ join D u i ≤ hi ∧ lo < join D u i := by
  simp only [band, ne_eq, same, sweep_swap D i u, Nat.not_le]

private theorem band_congr_base {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {u v : Fin a} {lo hi : Nat}
    (hlo : rep D lo u = rep D lo v) (hhi : rep D hi u = rep D hi v) :
    band D u lo hi = band D v lo hi := by
  funext i; apply propext; simp [band, hlo, hhi]

private theorem ultrametric_join {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {u v w : Fin a}
    (hlt : join D u v < join D u w) : join D v w = join D u w := by
  apply Nat.le_antisymm
  · apply (same D).mp
    have h1 : rep D (join D u w) v = rep D (join D u w) u :=
      ((same D).mpr (Nat.le_of_lt hlt)).symm
    have h2 : rep D (join D u w) u = rep D (join D u w) w :=
      (same D).mpr (Nat.le_refl _)
    exact h1.trans h2
  · apply Nat.le_of_not_gt
    intro hvw
    let m := Nat.max (join D u v) (join D v w)
    have hm_lt : m < join D u w := Nat.max_lt.mpr ⟨hlt, hvw⟩
    have h1 : rep D m u = rep D m v := (same D).mpr (Nat.le_max_left _ _)
    have h2 : rep D m v = rep D m w := (same D).mpr (Nat.le_max_right _ _)
    have hle : join D u w ≤ m := (same D).mp (h1.trans h2)
    omega

noncomputable def threeParams {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (x y z : Fin n) : Fin a × Nat × Nat :=
  let hx := home D x
  let hy := home D y
  let hz := home D z
  let jxy := join D hx hy
  let jxz := join D hx hz
  let jyz := join D hy hz
  let lo := Nat.min jxy (Nat.min jxz jyz)
  let hi := Nat.max jxy (Nat.max jxz jyz) - 1
  let base := if jxy = lo ∨ jxz = lo then hx else hy
  (base, lo, hi)

noncomputable def specParams {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) : AnchorSpec n → Option (Fin a × Nat × Nat)
  | .oneBag _ => none
  | .oneFull x => some (home D x, 0, top a)
  | .twoTop x y => some (home D x, join D (home D x) (home D y), top a)
  | .twoLo0 x y => some (home D x, 0, join D (home D x) (home D y) - 1)
  | .twoLo1 x y => some (home D y, 0, join D (home D y) (home D x) - 1)
  | .threeSym x y z => some (threeParams D x y z)

noncomputable def evalCut2q {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (spec : AnchorSpec n) : Cut G :=
  match spec with
  | .oneBag x => singleBagCut D (home D x)
  | _ =>
    match specParams D spec with
    | none => singleBagCut D D.root
    | some (base, lo, hi) => Sweep.cut D base lo hi

theorem evalCut2q_wall_bound {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (spec : AnchorSpec n) :
    setCard (evalCut2q D spec).wall ≤
      match spec with | .oneBag _ => t + 1 | _ => 2 * (t + 1) := by
  cases spec <;> simp only [evalCut2q, specParams]
  · exact singleBagCut_wall_bound D _
  all_goals exact Sweep.bound D _ _ _

private def sort2 {n : Nat} (u v : Fin n) : Fin n × Fin n :=
  if u.val < v.val then (u, v) else (v, u)

private def sort3 {n : Nat} (u v w : Fin n) : Fin n × Fin n × Fin n :=
  let (a, b) := sort2 u v
  if w.val < a.val then (w, a, b)
  else if w.val < b.val then (a, w, b)
  else (a, b, w)

private theorem sort3_props {n : Nat} {u v w : Fin n}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    let (x, y, z) := sort3 u v w
    x.val < y.val ∧ y.val < z.val ∧
    ((x = u ∧ y = v ∧ z = w) ∨ (x = u ∧ y = w ∧ z = v) ∨
     (x = v ∧ y = u ∧ z = w) ∨ (x = v ∧ y = w ∧ z = u) ∨
     (x = w ∧ y = u ∧ z = v) ∨ (x = w ∧ y = v ∧ z = u)) := by
  have nuv := Fin.val_ne_of_ne huv
  have nuw := Fin.val_ne_of_ne huw
  have nvw := Fin.val_ne_of_ne hvw
  dsimp [sort3, sort2]
  by_cases h1 : u.val < v.val
  · simp only [h1, ↓reduceIte]
    by_cases h2 : w.val < u.val
    · simp [h2]; omega
    · simp only [h2, ↓reduceIte]
      by_cases h3 : w.val < v.val
      · simp [h3]; omega
      · simp [h3]; omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : w.val < v.val
    · simp [h2]; omega
    · simp only [h2, ↓reduceIte]
      by_cases h3 : w.val < u.val
      · simp [h3]; omega
      · simp [h3]; omega

private theorem threeParams_reps {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {u v w x y z : Fin n}
    (hlt : join D (home D u) (home D v) < join D (home D u) (home D w))
    (hperm : (x = u ∧ y = v ∧ z = w) ∨ (x = u ∧ y = w ∧ z = v) ∨
             (x = v ∧ y = u ∧ z = w) ∨ (x = v ∧ y = w ∧ z = u) ∨
             (x = w ∧ y = u ∧ z = v) ∨ (x = w ∧ y = v ∧ z = u)) :
    (threeParams D x y z).2.1 = join D (home D u) (home D v) ∧
    (threeParams D x y z).2.2 = join D (home D u) (home D w) - 1 ∧
    rep D (threeParams D x y z).2.1 (threeParams D x y z).1 =
      rep D (threeParams D x y z).2.1 (home D u) ∧
    rep D (threeParams D x y z).2.2 (threeParams D x y z).1 =
      rep D (threeParams D x y z).2.2 (home D u) := by
  have h_vu : join D (home D v) (home D u) = join D (home D u) (home D v) := sweep_swap D _ _
  have h_wu : join D (home D w) (home D u) = join D (home D u) (home D w) := sweep_swap D _ _
  have h_vw : join D (home D v) (home D w) = join D (home D u) (home D w) := ultrametric_join D hlt
  have h_wv : join D (home D w) (home D v) = join D (home D u) (home D w) :=
    (sweep_swap D _ _).trans h_vw
  have hrep_lo : rep D (join D (home D u) (home D v)) (home D v) =
      rep D (join D (home D u) (home D v)) (home D u) :=
    ((same D).mpr (Nat.le_refl _)).symm
  have hrep_hi : rep D (join D (home D u) (home D w) - 1) (home D v) =
      rep D (join D (home D u) (home D w) - 1) (home D u) :=
    ((same D).mpr (by omega : join D (home D u) (home D v) ≤ join D (home D u) (home D w) - 1)).symm
  have hmin1 : ∀ a1 a2 : Nat, a1 < a2 →
      Nat.min a1 (Nat.min a2 a2) = a1 ∧ Nat.max a1 (Nat.max a2 a2) - 1 = a2 - 1 ∧
      Nat.min a2 (Nat.min a1 a2) = a1 ∧ Nat.max a2 (Nat.max a1 a2) - 1 = a2 - 1 ∧
      Nat.min a2 (Nat.min a2 a1) = a1 ∧ Nat.max a2 (Nat.max a2 a1) - 1 = a2 - 1 ∧ a2 ≠ a1 := by
    intro a1 a2 h; have h12 : a1 ≤ a2 := Nat.le_of_lt h; refine ⟨by simp [Nat.min_eq_left h12], by simp [Nat.max_eq_right h12], by simp [Nat.min_eq_left h12, Nat.min_eq_right h12], by simp [Nat.max_eq_right h12], by simp [Nat.min_eq_right h12], by simp [Nat.max_eq_left h12], by omega⟩
  obtain ⟨m1, x1, m2, x2, m3, x3, hne⟩ := hmin1 _ _ hlt
  rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · dsimp only [threeParams]; rw [h_vw, m1, x1]; simp
  · dsimp only [threeParams]; rw [h_wv, m2, x2]; simp
  · dsimp only [threeParams]; rw [h_vu, h_vw, m1, x1]; simp [hrep_lo, hrep_hi]
  · dsimp only [threeParams]; rw [h_vw, h_vu, h_wu, m2, x2]; simp [hrep_lo, hrep_hi]
  · dsimp only [threeParams]; rw [h_wu, h_wv, m3, x3]; simp [hne]
  · dsimp only [threeParams]; rw [h_wv, h_wu, h_vu, m3, x3]; simp [hne, hrep_lo, hrep_hi]

theorem locate_unordered_params {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (S : VertexSet n) (c : Fin n) (hne : ∃ x, S x) :
    ∃ spec : AnchorSpec n,
      spec.Ordered ∧
      (∀ v ∈ spec.verts, S v) ∧
      ((∃ u, spec = .oneBag u ∧ D.bags (home D u) c) ∨
       (∃ base lo hi, specParams D spec = some (base, lo, hi) ∧
         band D base lo hi (home D c) ∧ ∀ x, S x → ¬ band D base lo hi (home D x))) := by
  classical
  obtain ⟨j, ⟨u, hu, cu⟩, nearest⟩ :=
    nat_least (p := fun j => ∃ u, S u ∧ join D (home D c) (home D u) = j)
      (by obtain ⟨x, hx⟩ := hne; exact ⟨_, x, hx, rfl⟩)
  by_cases z : j = 0
  · have e : home D c = home D u :=
      (same D (k := 0) (i := home D c) (j := home D u)).mpr (Nat.le_of_eq (cu.trans z))
    refine ⟨.oneBag u, trivial, ?_, Or.inl ⟨u, rfl, ?_⟩⟩
    · intro v hv; simp [AnchorSpec.verts] at hv; subst hv; exact hu
    · rw [← e]; exact (D.vertex_covered c).choose_spec
  · have avoid (x : Fin n) (hx : S x) : join D (home D u) (home D x) ≠ j := by
      intro eq
      cases j with
      | zero => contradiction
      | succ k =>
        have := fork D cu eq
        have := nearest _ ⟨x, hx, rfl⟩
        omega
    have du : join D (home D u) (home D u) = 0 := sweep_self D _
    obtain ⟨_, ⟨v₀, hv₀, low₀, rfl⟩, maximal⟩ :=
      nat_least (p := fun k => ∃ x, S x ∧ join D (home D u) (home D x) < j ∧
        j - join D (home D u) (home D x) = k) ⟨_, u, hu, by omega, rfl⟩
    let v := if join D (home D u) (home D v₀) = 0 then u else v₀
    have hv : S v := by dsimp [v]; split; exact hu; exact hv₀
    have dv_eq : join D (home D u) (home D v) = join D (home D u) (home D v₀) := by
      dsimp [v]; split
      next h0 => rw [du, h0]
      next => rfl
    have low : join D (home D u) (home D v) < j := by rw [dv_eq]; exact low₀
    have small (x : Fin n) (hx : S x) (q : join D (home D u) (home D x) ≤ j) :
        join D (home D u) (home D x) ≤ join D (home D u) (home D v) := by
      have := avoid x hx
      have := maximal _ ⟨x, hx, by omega, rfl⟩
      omega
    have dc : join D (home D u) (home D c) = j := (sweep_swap D _ _).trans cu
    by_cases outside : ∃ w, S w ∧ j < join D (home D u) (home D w)
    · obtain ⟨_, ⟨w, hw, high, rfl⟩, minimal⟩ :=
        nat_least (p := fun k => ∃ w, S w ∧ j < join D (home D u) (home D w) ∧
          join D (home D u) (home D w) = k)
          (by obtain ⟨w, hw, h⟩ := outside; exact ⟨_, w, hw, h, rfl⟩)
      have hband_c : band D (home D u) (join D (home D u) (home D v))
          (join D (home D u) (home D w) - 1) (home D c) :=
        (sweep_inBand D).mpr ⟨by omega, by omega⟩
      have hband_S (x : Fin n) (hx : S x) :
          ¬ band D (home D u) (join D (home D u) (home D v))
              (join D (home D u) (home D w) - 1) (home D x) := by
        intro r
        have ⟨p, q⟩ := (sweep_inBand D).mp r
        have hle_j : join D (home D u) (home D x) ≤ j := by
          apply Nat.le_of_not_gt; intro hgt
          have := minimal _ ⟨x, hx, hgt, rfl⟩; omega
        have := small x hx hle_j
        omega
      have huw : u ≠ w := fun e => by rw [← e] at high; omega
      by_cases hdv0 : join D (home D u) (home D v) = 0
      · by_cases hlt_uw : u.val < w.val
        · refine ⟨.twoLo0 u w, hlt_uw, ?_,
            Or.inr ⟨home D u, 0, join D (home D u) (home D w) - 1, rfl, ?_, ?_⟩⟩
          · intro x hx; simp [AnchorSpec.verts] at hx; rcases hx with rfl | rfl <;> assumption
          · simpa [hdv0] using hband_c
          · intro x hx; simpa [hdv0] using hband_S x hx
        · have hlt_wu : w.val < u.val := by have := Fin.val_ne_of_ne huw; omega
          refine ⟨.twoLo1 w u, hlt_wu, ?_,
            Or.inr ⟨home D u, 0, join D (home D u) (home D w) - 1, rfl, ?_, ?_⟩⟩
          · intro x hx; simp [AnchorSpec.verts] at hx; rcases hx with rfl | rfl <;> assumption
          · simpa [hdv0] using hband_c
          · intro x hx; simpa [hdv0] using hband_S x hx
      · have huv : u ≠ v := fun e => by rw [← e] at hdv0; exact hdv0 du
        have hvw : v ≠ w := fun e => by rw [e] at low; omega
        let x := (sort3 u v w).1
        let y := (sort3 u v w).2.1
        let z := (sort3 u v w).2.2
        have hprops : x.val < y.val ∧ y.val < z.val ∧
            ((x = u ∧ y = v ∧ z = w) ∨ (x = u ∧ y = w ∧ z = v) ∨
             (x = v ∧ y = u ∧ z = w) ∨ (x = v ∧ y = w ∧ z = u) ∨
             (x = w ∧ y = u ∧ z = v) ∨ (x = w ∧ y = v ∧ z = u)) := sort3_props huv huw hvw
        obtain ⟨hxy_lt, hyz_lt, hperm⟩ := hprops
        obtain ⟨hlo_eq, hhi_eq, hrep_lo, hrep_hi⟩ :=
          threeParams_reps D (x := x) (y := y) (z := z) (by omega) hperm
        have hband_eq : band D (threeParams D x y z).1 (threeParams D x y z).2.1
            (threeParams D x y z).2.2 =
            band D (home D u) (join D (home D u) (home D v))
              (join D (home D u) (home D w) - 1) := by
          have := band_congr_base D hrep_lo hrep_hi
          rw [hlo_eq, hhi_eq] at this
          rw [hlo_eq, hhi_eq]
          exact this
        refine ⟨.threeSym x y z, ⟨hxy_lt, hyz_lt⟩, ?_,
          Or.inr ⟨(threeParams D x y z).1, (threeParams D x y z).2.1, (threeParams D x y z).2.2,
            rfl, ?_, ?_⟩⟩
        · intro q hq; simp [AnchorSpec.verts] at hq
          rcases hperm with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ |
                            ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ <;>
            (rcases hq with rfl | rfl | rfl <;> first | (rw [hx]; assumption) | (rw [hy]; assumption) | (rw [hz]; assumption))
        · rw [hband_eq]; exact hband_c
        · intro q hq; rw [hband_eq]; exact hband_S q hq
    · have hj_top : j ≤ top a := cu ▸ bounded D _ _
      have hband_c : band D (home D u) (join D (home D u) (home D v)) (top a) (home D c) :=
        (sweep_inBand D).mpr ⟨by omega, by omega⟩
      have hband_S (x : Fin n) (hx : S x) :
          ¬ band D (home D u) (join D (home D u) (home D v)) (top a) (home D x) := by
        intro r
        have ⟨_, q⟩ := (sweep_inBand D).mp r
        have hle_j : join D (home D u) (home D x) ≤ j :=
          Nat.le_of_not_gt fun hgt => outside ⟨x, hx, hgt⟩
        have := small x hx hle_j
        omega
      by_cases hdv0 : join D (home D u) (home D v) = 0
      · refine ⟨.oneFull u, trivial, ?_, Or.inr ⟨home D u, 0, top a, rfl, ?_, ?_⟩⟩
        · intro q hq; simp [AnchorSpec.verts] at hq; subst hq; exact hu
        · simpa [hdv0] using hband_c
        · intro q hq; simpa [hdv0] using hband_S q hq
      · have huv : u ≠ v := fun e => by rw [← e] at hdv0; exact hdv0 du
        by_cases hlt_uv : u.val < v.val
        · refine ⟨.twoTop u v, hlt_uv, ?_,
            Or.inr ⟨home D u, join D (home D u) (home D v), top a, rfl, hband_c, hband_S⟩⟩
          intro q hq; simp [AnchorSpec.verts] at hq; rcases hq with rfl | rfl <;> assumption
        · have hlt_vu : v.val < u.val := by have := Fin.val_ne_of_ne huv; omega
          have hswap_vu : join D (home D v) (home D u) = join D (home D u) (home D v) :=
            sweep_swap D _ _
          have hrep_lo : rep D (join D (home D u) (home D v)) (home D v) =
              rep D (join D (home D u) (home D v)) (home D u) :=
            ((same D).mpr (Nat.le_refl _)).symm
          have hrep_hi : rep D (top a) (home D v) = rep D (top a) (home D u) :=
            ((same D).mpr (Nat.le_trans (Nat.le_of_lt low) hj_top)).symm
          have hband_eq : band D (home D v) (join D (home D v) (home D u)) (top a) =
              band D (home D u) (join D (home D u) (home D v)) (top a) := by
            rw [hswap_vu]; exact band_congr_base D hrep_lo hrep_hi
          refine ⟨.twoTop v u, hlt_vu, ?_,
            Or.inr ⟨home D v, join D (home D v) (home D u), top a, rfl, ?_, ?_⟩⟩
          · intro q hq; simp [AnchorSpec.verts] at hq; rcases hq with rfl | rfl <;> assumption
          · rw [hband_eq]; exact hband_c
          · intro q hq; rw [hband_eq]; exact hband_S q hq

theorem locate_2q {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (S : VertexSet n) (c : Fin n) (hne : ∃ x, S x) :
    ∃ spec : AnchorSpec n,
      spec.Ordered ∧
      (∀ v ∈ spec.verts, S v) ∧
      (evalCut2q D spec).left c ∧
      Subset S (evalCut2q D spec).right := by
  obtain ⟨spec, hord, hmem, hcase⟩ := locate_unordered_params D S c hne
  refine ⟨spec, hord, hmem, ?_⟩
  rcases hcase with ⟨u, rfl, hbag⟩ | ⟨base, lo, hi, hsp, hbc, hbs⟩
  · exact ⟨hbag, fun _ _ => trivial⟩
  · have hcut : evalCut2q D spec = Sweep.cut D base lo hi := by
      cases spec with
      | oneBag _ => simp [specParams] at hsp
      | _ => unfold evalCut2q; rw [hsp]
    rw [hcut]
    exact ⟨Or.inr hbc, fun x hx => Or.inr (hbs x hx)⟩

end SymmetricUnorderedAnchors

section TrimmedWall2t

inductive TrimMode (t : Nat) where
  | bagLo
  | bagHi
  | both (dLo dHi : Fin (t + 1))
  deriving DecidableEq

inductive AnchorTrimSpec (n t : Nat) where
  | oneBag (x : Fin n)
  | trimmed (spec : AnchorSpec n) (mode : TrimMode t)
  deriving DecidableEq

def AnchorTrimSpec.verts {n t : Nat} : AnchorTrimSpec n t → List (Fin n)
  | .oneBag x => [x]
  | .trimmed spec _ => spec.verts

noncomputable def trimBag {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (p : Fin a) (d : Fin (t + 1)) : VertexSet n :=
  let ws := elems (D.bags p)
  if h : d.val < ws.length ∧ t < ws.length then
    fun v => D.bags p v ∧ v ≠ ws[d.val]'h.1
  else
    D.bags p

theorem trimBag_wall_bound {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (p : Fin a) (d : Fin (t + 1)) :
    setCard (trimBag D p d) ≤ t := by
  classical
  dsimp [trimBag]
  let ws := elems (D.bags p)
  have hws_len : ws.length ≤ t + 1 := D.width_bound p
  by_cases h : d.val < ws.length ∧ t < ws.length
  · rw [dif_pos h]
    let z := ws[d.val]'h.1
    have hz_mem : z ∈ ws := List.getElem_mem h.1
    have hcov : setCard (fun v => D.bags p v ∧ v ≠ z) ≤ (ws.erase z).length := by
      apply card_cover _ (ws.erase z)
      intro v ⟨hv, hne⟩
      have hv_mem : v ∈ ws := (mem_elems _ _).mpr hv
      exact (List.mem_erase_of_ne hne).mpr hv_mem
    have herase : (ws.erase z).length = ws.length - 1 := List.length_erase_of_mem hz_mem
    change setCard (fun v => D.bags p v ∧ v ≠ z) ≤ t
    omega
  · rw [dif_neg h]
    have hle : ws.length ≤ t := by
      by_cases hgt : t < ws.length
      · have hd : d.val < ws.length := by have := d.isLt; omega
        exact False.elim (h ⟨hd, hgt⟩)
      · omega
    exact hle

private theorem getElem_idxOf_mem {α : Type} [DecidableEq α] :
    ∀ {xs : List α} {z : α}, z ∈ xs → (hlt : xs.idxOf z < xs.length) →
      xs[xs.idxOf z]'hlt = z
  | [], _, hz, _ => nomatch hz
  | a :: as, z, hz, hlt => by
    by_cases hza : a = z
    · subst hza; simp
    · have hmem : z ∈ as := (List.mem_cons.mp hz).resolve_left (fun e => hza e.symm)
      have hne_beq : (a == z) = false := beq_false_of_ne hza
      have hidx : (a :: as).idxOf z = as.idxOf z + 1 := by
        simp [List.idxOf_cons, hne_beq]
      have hlt' : as.idxOf z < as.length := List.idxOf_lt_length_iff.mpr hmem
      have hstep : (a :: as)[as.idxOf z + 1]'(by omega) = as[as.idxOf z]'hlt' := rfl
      have hcongr : (a :: as)[(a :: as).idxOf z]'hlt = (a :: as)[as.idxOf z + 1]'(by omega) := by
        simp only [hidx]
      rw [hcongr, hstep]
      exact getElem_idxOf_mem hmem hlt'

theorem exists_trimBag_omitting {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G)
    (hne_bags : ∀ p q, ParentStep D.forest p q → D.bags p ≠ D.bags q)
    {p q : Fin a} (hadj : ParentAdj D.forest q p) (ht : 1 ≤ t) :
    ∃ d : Fin (t + 1), ∀ v, D.bags q v → D.bags p v → trimBag D p d v := by
  classical
  let ws := elems (D.bags p)
  have hws_len : ws.length ≤ t + 1 := D.width_bound p
  by_cases hfull : t < ws.length
  · have hbag_ne : D.bags p ≠ D.bags q := by
      rcases hadj with hqp | hpq
      · exact fun e => hne_bags q p hqp e.symm
      · exact hne_bags p q hpq
    have hex_diff : ∃ z ∈ ws, ¬ D.bags q z := by
      apply Classical.byContradiction
      intro hno
      have hall : ∀ z ∈ ws, D.bags q z := fun z hz =>
        Classical.byContradiction fun hnq => hno ⟨z, hz, hnq⟩
      have hsub_pq : ws ⊆ elems (D.bags q) := fun z hz => (mem_elems _ _).mpr (hall z hz)
      have hlen_le : ws.length ≤ (elems (D.bags q)).length := cover (nodup_elems _) hsub_pq
      have hq_len : (elems (D.bags q)).length ≤ t + 1 := D.width_bound q
      have hall_rev : ∀ y, D.bags q y → D.bags p y := by
        intro y hy
        apply Classical.byContradiction
        intro hnp
        have hy_not_ws : y ∉ ws := fun hm => hnp ((mem_elems _ _).mp hm)
        have hnd_cons : (y :: ws).Nodup := List.nodup_cons.mpr ⟨hy_not_ws, nodup_elems _⟩
        have hsub_cons : (y :: ws) ⊆ elems (D.bags q) := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact (mem_elems _ _).mpr hy
          · exact hsub_pq hx'
        have hbad := cover hnd_cons hsub_cons
        simp only [List.length_cons] at hbad
        omega
      apply hbag_ne
      funext x; apply propext
      exact ⟨fun hp => hall x ((mem_elems _ _).mpr hp), hall_rev x⟩
    obtain ⟨z, hz_ws, hnq_z⟩ := hex_diff
    let idx := ws.idxOf z
    have hidx_lt : idx < ws.length := List.idxOf_lt_length_iff.mpr hz_ws
    let d : Fin (t + 1) := ⟨idx, by omega⟩
    refine ⟨d, ?_⟩
    intro v hqv hpv
    have hcond : d.val < ws.length ∧ t < ws.length := ⟨hidx_lt, hfull⟩
    dsimp [trimBag]
    rw [dif_pos hcond]
    refine ⟨hpv, ?_⟩
    intro hv_eq
    have hget : ws[d.val]'hcond.1 = z := getElem_idxOf_mem hz_ws hidx_lt
    have hv_z : v = z := hv_eq.trans hget
    rw [hv_z] at hqv
    exact hnq_z hqv
  · refine ⟨⟨0, by omega⟩, ?_⟩
    intro v _ hpv
    have hcond : ¬ ((0 : Nat) < ws.length ∧ t < ws.length) := fun h => hfull h.2
    dsimp [trimBag]
    rw [dif_neg hcond]
    exact hpv

private theorem stable_avoid {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {base i j : Fin a} (k : Nat)
    (he : ParentAdj D.forest i j)
    (hi : i ≠ rep D k base) (hj : j ≠ rep D k base) :
    rep D k i = rep D k base ↔ rep D k j = rep D k base := by
  have one {x y : Fin a} (hxy : ParentStep D.forest x y)
      (hx : x ≠ rep D k base) (hy : y ≠ rep D k base) :
      rep D k x = rep D k base ↔ rep D k y = rep D k base := by
    rcases edge D hxy k with h | ⟨px, py⟩
    · rw [h]
    · rw [px, py]
      exact ⟨fun e => False.elim (hx e), fun e => False.elim (hy e)⟩
  rcases he with hij | hji
  · exact one hij hi hj
  · exact (one hji hj hi).symm

noncomputable def trimmedBandCut {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (base : Fin a) (lo hi : Nat)
    (dLo dHi : Fin (t + 1)) : Cut G :=
  let pLo := rep D lo base
  let pHi := rep D hi base
  let gLo := trimBag D pLo dLo
  let gHi := trimBag D pHi dHi
  let gWall : VertexSet n := fun v => gLo v ∨ gHi v
  let P : Fin a → Prop := fun i => i = pLo ∨ i = pHi
  let T_int := avoidGraph D.forest P
  let Bad (q : Fin a) : Prop :=
    (ParentAdj D.forest q pLo ∧ ∃ v, D.bags q v ∧ D.bags pLo v ∧ ¬ gLo v) ∨
    (ParentAdj D.forest q pHi ∧ ∃ v, D.bags q v ∧ D.bags pHi v ∧ ¬ gHi v)
  let Good (i : Fin a) : Prop :=
    band D base lo hi i ∧ ¬ P i ∧ ¬ ∃ r q, Within T_int r i q ∧ Bad q
  { left := fun v => gWall v ∨ Good (home D v)
    right := fun v => gWall v ∨ ¬ Good (home D v)
    edge := by
      intro x y hxy
      obtain ⟨k, hkx, hky⟩ := D.edge_covered x y hxy
      have stays_good : ∀ {v : Fin n} {i j : Fin a},
          ¬ gWall v → D.bags i v → D.bags j v → (Good i ↔ Good j) := by
        intro v i j hnw hbi hbj
        obtain ⟨r, hwalk⟩ := D.occurrences_connected v i j hbi hbj
        have step_good : ∀ {b c : Fin a},
            ParentAdj D.forest b c → D.bags b v → D.bags c v → Good b → Good c := by
          intro b c hbc hbb hbc_v hgb
          obtain ⟨hband_b, hnp_b, hnobad_b⟩ := hgb
          have hnp_c : ¬ P c := by
            rintro (rfl | rfl)
            · have hbad_b : Bad b := Or.inl ⟨hbc, v, hbb, hbc_v, fun h => hnw (Or.inl h)⟩
              exact hnobad_b ⟨0, b, rfl, hbad_b⟩
            · have hbad_b : Bad b := Or.inr ⟨hbc, v, hbb, hbc_v, fun h => hnw (Or.inr h)⟩
              exact hnobad_b ⟨0, b, rfl, hbad_b⟩
          have hband_c : band D base lo hi c := by
            have h1 := (stable_avoid D hi hbc (fun e => hnp_b (Or.inr e)) (fun e => hnp_c (Or.inr e))).mp hband_b.1
            have h2 : rep D lo c ≠ rep D lo base := fun e =>
              hband_b.2 ((stable_avoid D lo hbc (fun e' => hnp_b (Or.inl e')) (fun e' => hnp_c (Or.inl e'))).mpr e)
            exact ⟨h1, h2⟩
          refine ⟨hband_c, hnp_c, ?_⟩
          rintro ⟨r', q, hw_cq, hbad_q⟩
          have hadj_int : T_int.adj c b := ⟨hbc.symm, hnp_c, hnp_b⟩
          have hadj_bc : T_int.adj b c := ⟨hbc, hnp_b, hnp_c⟩
          exact hnobad_b ⟨r' + 1, q, Or.inr ⟨c, hadj_bc, hw_cq⟩, hbad_q⟩
        -- Induct along hwalk:
        let G_occ : Graph a := Graph.mk
          (fun b c => (ParentStep D.forest b c ∨ ParentStep D.forest c b) ∧ D.bags b v ∧ D.bags c v)
          (fun b c h => ⟨h.1.symm, h.2.2, h.2.1⟩)
          (fun b h => parentAdj_irrefl b h.1)
        change Within G_occ r i j at hwalk
        have walk_imp : ∀ {m : Nat} {b c : Fin a}, Within G_occ m b c → (Good b ↔ Good c) := by
          intro m
          induction m with
          | zero => intro b c h; cases h; exact Iff.rfl
          | succ m ih =>
            intro b c h
            rcases h with h | ⟨z, hz, hzc⟩
            · exact ih h
            · have hbz : Good b ↔ Good z :=
                ⟨step_good hz.1 hz.2.1 hz.2.2, step_good hz.1.symm hz.2.2 hz.2.1⟩
              exact hbz.trans (ih hzc)
        exact walk_imp hwalk
      have side (v : Fin n) (hv : D.bags k v) : gWall v ∨ (Good (home D v) ↔ Good k) :=
        Classical.or_iff_not_imp_left.mpr fun hnw =>
          stays_good hnw ((D.vertex_covered v).choose_spec) hv
      by_cases hk_good : Good k
      · exact Or.inl ⟨(side x hkx).imp_right (·.mpr hk_good),
                      (side y hky).imp_right (·.mpr hk_good)⟩
      · exact Or.inr ⟨(side x hkx).imp_right (fun h g => hk_good (h.mp g)),
                      (side y hky).imp_right (fun h g => hk_good (h.mp g))⟩ }

theorem trimmedBandCut_wall_bound {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (base : Fin a) (lo hi : Nat)
    (dLo dHi : Fin (t + 1)) :
    setCard (trimmedBandCut D base lo hi dLo dHi).wall ≤ 2 * t := by
  classical
  let gLo := trimBag D (rep D lo base) dLo
  let gHi := trimBag D (rep D hi base) dHi
  have hsub : ∀ x, (trimmedBandCut D base lo hi dLo dHi).wall x → gLo x ∨ gHi x := by
    intro x ⟨hl, hr⟩
    rcases hl with hg | hgood
    · exact hg
    · rcases hr with hg | hngood
      · exact hg
      · exact False.elim (hngood hgood)
  have hcard : setCard (trimmedBandCut D base lo hi dLo dHi).wall ≤ setCard gLo + setCard gHi := by
    unfold setCard
    generalize List.finRange n = xs
    induction xs with
    | nil => simp
    | cons v xs ih =>
      by_cases hw : (trimmedBandCut D base lo hi dLo dHi).wall v <;>
      by_cases h1 : gLo v <;> by_cases h2 : gHi v <;> simp_all <;>
        first | omega | exact False.elim ((hsub v hw).elim h1 h2)
  have b1 : setCard gLo ≤ t := trimBag_wall_bound D (rep D lo base) dLo
  have b2 : setCard gHi ≤ t := trimBag_wall_bound D (rep D hi base) dHi
  omega

def emptyWallCut {n : Nat} (G : Graph n) : Cut G where
  left := fun _ => False
  right := fun _ => True
  edge _ _ _ := Or.inr ⟨trivial, trivial⟩

theorem emptyWallCut_wall_zero {n : Nat} (G : Graph n) :
    setCard (emptyWallCut G).wall = 0 := by
  classical
  have h : (elems (emptyWallCut G).wall) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    exact ((mem_elems _ _).mp hx).1
  exact congrArg List.length h

noncomputable def evalCut2t {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) : AnchorTrimSpec n t → Cut G
  | .oneBag x => singleBagCut D (home D x)
  | .trimmed spec mode =>
    match specParams D spec with
    | none => emptyWallCut G
    | some (base, lo, hi) =>
      match mode with
      | .bagLo => singleBagCut D (rep D lo base)
      | .bagHi => singleBagCut D (rep D hi base)
      | .both dLo dHi => trimmedBandCut D base lo hi dLo dHi

def AnchorTrimSpec.wallCap {n t : Nat} : AnchorTrimSpec n t → Nat
  | .oneBag _ => t + 1
  | .trimmed _ .bagLo => t + 1
  | .trimmed _ .bagHi => t + 1
  | .trimmed _ (.both _ _) => 2 * t

theorem evalCut2t_wall_bound {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (ats : AnchorTrimSpec n t) :
    setCard (evalCut2t D ats).wall ≤ ats.wallCap := by
  cases ats with
  | oneBag x => exact singleBagCut_wall_bound D _
  | trimmed spec mode =>
    dsimp [evalCut2t, AnchorTrimSpec.wallCap]
    cases hsp : specParams D spec with
    | none =>
      rw [emptyWallCut_wall_zero]
      cases mode <;> exact Nat.zero_le _
    | some params =>
      rcases params with ⟨base, lo, hi⟩
      cases mode with
      | bagLo => exact singleBagCut_wall_bound D _
      | bagHi => exact singleBagCut_wall_bound D _
      | both dLo dHi => exact trimmedBandCut_wall_bound D base lo hi dLo dHi

def AnchorSpec.IsSweep {n : Nat} : AnchorSpec n → Prop
  | .oneBag _ => False
  | _ => True

def AnchorTrimSpec.Ordered {n t : Nat} : AnchorTrimSpec n t → Prop
  | .oneBag _ => True
  | .trimmed spec _ => spec.IsSweep ∧ spec.Ordered

theorem locate_2t {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G)
    (hne_bags : ∀ p q, ParentStep D.forest p q → D.bags p ≠ D.bags q)
    (ht : 1 ≤ t) (S : VertexSet n) (c : Fin n) (hne : ∃ x, S x) :
    ∃ ats : AnchorTrimSpec n t,
      ats.Ordered ∧
      (∀ v ∈ ats.verts, S v) ∧
      (evalCut2t D ats).left c ∧
      Subset S (evalCut2t D ats).right := by
  classical
  obtain ⟨spec, hord, hmem, hcase⟩ := locate_unordered_params D S c hne
  rcases hcase with ⟨u, rfl, hbag⟩ | ⟨base, lo, hi, hsp, hbc, hbs⟩
  · refine ⟨.oneBag u, trivial, hmem, hbag, fun _ _ => trivial⟩
  · have hnot1 : spec.IsSweep := by
      cases spec <;> simp_all [specParams, AnchorSpec.IsSweep]
    let pLo := rep D lo base
    let pHi := rep D hi base
    by_cases h_in_lo : D.bags pLo c
    · refine ⟨.trimmed spec .bagLo, ⟨hnot1, hord⟩, hmem, ?_, ?_⟩
      · simp [evalCut2t, hsp, singleBagCut]; exact h_in_lo
      · intro _ _; simp [evalCut2t, hsp, singleBagCut]
    · by_cases h_in_hi : D.bags pHi c
      · refine ⟨.trimmed spec .bagHi, ⟨hnot1, hord⟩, hmem, ?_, ?_⟩
        · simp [evalCut2t, hsp, singleBagCut]; exact h_in_hi
        · intro _ _; simp [evalCut2t, hsp, singleBagCut]
      · let P : Fin a → Prop := fun i => i = pLo ∨ i = pHi
        let T_int := avoidGraph D.forest P
        have hc_not_P : ¬ P (home D c) := by
          rintro (he | he)
          · exact h_in_lo (he ▸ (D.vertex_covered c).choose_spec)
          · exact h_in_hi (he ▸ (D.vertex_covered c).choose_spec)
        have h_choose_lo : ∃ dLo : Fin (t + 1),
            ∀ r q, Within T_int r (home D c) q → ParentAdj D.forest q pLo →
              ∀ v, D.bags q v → D.bags pLo v → trimBag D pLo dLo v := by
          by_cases hex : ∃ r q, Within T_int r (home D c) q ∧ ParentAdj D.forest q pLo
          · obtain ⟨r₀, q₀, hw₀, ha₀⟩ := hex
            obtain ⟨dLo, hdLo⟩ := exists_trimBag_omitting D hne_bags ha₀ ht
            refine ⟨dLo, ?_⟩
            intro r q hw ha
            have hq_eq : q = q₀ := unique_exit_neighbor (Or.inl rfl) hw hw₀ ha ha₀
            subst hq_eq
            exact hdLo
          · exact ⟨⟨0, by omega⟩, fun r q hw ha => False.elim (hex ⟨r, q, hw, ha⟩)⟩
        have h_choose_hi : ∃ dHi : Fin (t + 1),
            ∀ r q, Within T_int r (home D c) q → ParentAdj D.forest q pHi →
              ∀ v, D.bags q v → D.bags pHi v → trimBag D pHi dHi v := by
          by_cases hex : ∃ r q, Within T_int r (home D c) q ∧ ParentAdj D.forest q pHi
          · obtain ⟨r₀, q₀, hw₀, ha₀⟩ := hex
            obtain ⟨dHi, hdHi⟩ := exists_trimBag_omitting D hne_bags ha₀ ht
            refine ⟨dHi, ?_⟩
            intro r q hw ha
            have hq_eq : q = q₀ := unique_exit_neighbor (Or.inr rfl) hw hw₀ ha ha₀
            subst hq_eq
            exact hdHi
          · exact ⟨⟨0, by omega⟩, fun r q hw ha => False.elim (hex ⟨r, q, hw, ha⟩)⟩
        obtain ⟨dLo, hdLo⟩ := h_choose_lo
        obtain ⟨dHi, hdHi⟩ := h_choose_hi
        refine ⟨.trimmed spec (.both dLo dHi), ⟨hnot1, hord⟩, hmem, ?_, ?_⟩
        · simp only [evalCut2t, hsp, trimmedBandCut]
          right
          refine ⟨hbc, hc_not_P, ?_⟩
          rintro ⟨r, q, hw, (⟨ha, v, hqv, hpv, hng⟩ | ⟨ha, v, hqv, hpv, hng⟩)⟩
          · exact hng (hdLo r q hw ha v hqv hpv)
          · exact hng (hdHi r q hw ha v hqv hpv)
        · intro x hx
          simp only [evalCut2t, hsp, trimmedBandCut]
          right
          intro hgood
          exact hbs x hx hgood.1

end TrimmedWall2t
end Research.Compact.Tree2t
