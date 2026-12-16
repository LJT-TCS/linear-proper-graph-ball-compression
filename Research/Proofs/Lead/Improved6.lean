import Research.Definitions
import Research.Question
import Research.Proofs.Lead.Improved7
import Research.Proofs.Lead.ForestExact2

/-!
# Uniform `K = 6` Proper Graph Ball Sample Compression

Proves the uniform linear proper graph ball sample compression bound
`HasProperCompression G (6 * (t + 1))` for all `t ≥ 0` and all nonempty graphs `G` of
treewidth at most `t`, closing the gap between `K = 7` (`Improved7.lean`) and `K = 6`.

## Architecture
1. **Binarization** (`exists_binary_tree_decomposition`): one-step splitting transforms any
   `TreeDecomposition n t a G` into a binary `TreeDecomposition n t a' G` (`≤ 2` children
   per node) of the same width `t`.
2. **Rooted Virtual Tree** (`VTree`, `VBrOnly`, `vPar`, `vEdges`): for any nonempty node set
   `F`, the rooted virtual tree `VTree F = F ⊔ VBrOnly F` satisfies `|VBrOnly F| ≤ |F| - 1`
   and `|vEdges F| ≤ 2|F| - 2`.
3. **Universal Region Cuts & Master Locator**: every home `b_c` lies in one of six cut
   regions relative to `VTree F_s`: `bag`, `aboveRoot`, `child`, `copyAbove` (all wall
   `≤ t + 1` anchored at a single node of `VTree F_s`), `copyBelow` (wall `≤ t + 1`, anchored
   at an edge), or `bridge` (wall `≤ 2t`, anchored at an edge).
4. **Local Anchor Candidate Slots & Linear Sum Bound**: positive anchor candidates `M_at`,
   `M_br`, `M_edge` satisfy `∑ |M_at| ≤ p`, `∑ |M_br| ≤ p`, and `∑ |M_edge| ≤ 3p`, removing
   the global `C(p+neg, 3)` anchor factor from `PathAdhesion`/`Improved7`.
5. **Conditional `TightAt` (`k = 4t + 2`)**: standard non-tight coding when `|m| ≤ 4t + 2`,
   switching to `TightAt` only on the unique extremal case `|U| = 2t, |V| = 2t, |al \ S₀| = 3`,
   giving `(4t + 2) + b(t) ≤ 6(t + 1)` for all `t ≥ 2`.
6. **Uniform `K = 6` Assembly**: combines `t = 0` (`(1, 0)`), `t = 1` (`ForestExact2`, `(2, 0)`),
   `t = 2..10` (binary virtual tree, `(4t + 2, b(t))`), and `t ≥ 11` (both `Improved7` and
   our stronger `O(t) * 3^((2t+2)/3)` asymptotic bound).
-/

namespace Research.Compact.Improved6

open Research Lead A0031 Nested UniqueHit PathAdhesion Improved8 Improved7

/-! ## Section 1: Forest Subtrees, Ancestors, and Binarization -/

section Binarization

private theorem nodup_finRange (a : Nat) : (List.finRange a).Nodup := by
  induction a with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ, List.nodup_cons]
    exact ⟨by simp [Fin.succ_ne_zero], ih.map Fin.succ (fun _ _ ne e => ne (Fin.succ_inj.mp e))⟩

private theorem length_filter_add_not {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.filter_cons]
    cases p a <;> simp <;> omega

private theorem getElem_ne_of_nodup {α : Type} {l : List α} (hnd : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (hne : i ≠ j) :
    l[i] ≠ l[j] := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a xs ih =>
    obtain ⟨ha, hxs⟩ := List.nodup_cons.mp hnd
    cases i with
    | zero =>
      cases j with
      | zero => exact False.elim (hne rfl)
      | succ j =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        intro heq
        exact ha (heq ▸ List.getElem_mem _)
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        intro heq
        exact ha (heq ▸ List.getElem_mem _)
      | succ j =>
        simp only [List.getElem_cons_succ]
        exact ih hxs (by simpa using hi) (by simpa using hj) (fun h => hne (congrArg Nat.succ h))


private theorem within_symm_local {n : Nat} {G : Graph n} {k : Nat} {u v : Fin n}
    (h : Within G k u v) : Within G k v u := by
  induction k generalizing u v with
  | zero => exact h.symm
  | succ k ih =>
    rcases h with hle | ⟨w, huw, hwv⟩
    · exact Or.inl (ih hle)
    · have h1 : Within G k v w := ih hwv
      have h2 : Within G 1 w u := Or.inr ⟨u, G.symmetric u w huw, rfl⟩
      exact within_mono (within_join h1 h2) (by omega)

private theorem nodup_length_le_of_subset {α : Type} {l1 l2 : List α}
    (hnd : l1.Nodup) (hsub : ∀ x, x ∈ l1 → x ∈ l2) : l1.length ≤ l2.length := by
  classical
  induction l1 generalizing l2 with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, hxs⟩ := List.nodup_cons.mp hnd
    have ha2 : a ∈ l2 := hsub a (List.mem_cons_self ..)
    let l2' := l2.filter (fun y => decide (y ≠ a))
    have hsub' : ∀ x, x ∈ xs → x ∈ l2' := by
      intro x hx
      have hne : x ≠ a := fun h => ha (h ▸ hx)
      simp [l2', hsub x (List.mem_cons_of_mem a hx), hne]
    have hlt : l2'.length < l2.length := by
      have hsplit := length_filter_add_not l2 (fun y => decide (y ≠ a))
      have hpos : 1 ≤ (l2.filter (fun y => !decide (y ≠ a))).length := by
        have : a ∈ l2.filter (fun y => !decide (y ≠ a)) := by simp [ha2]
        cases hf : l2.filter (fun y => !decide (y ≠ a)) with
        | nil => rw [hf] at this; cases this
        | cons _ _ => simp
      change l2'.length + _ = l2.length at hsplit
      omega
    have := ih hxs hsub'
    simp only [List.length_cons]
    omega

private theorem nodup_length_eq_of_mem_iff {α : Type} {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hiff : ∀ x, x ∈ l1 ↔ x ∈ l2) :
    l1.length = l2.length :=
  Nat.le_antisymm
    (nodup_length_le_of_subset h1 (fun x hx => (hiff x).mp hx))
    (nodup_length_le_of_subset h2 (fun x hx => (hiff x).mpr hx))

/-- Reflexive-transitive closure of `ParentStep`: `v` is in the subtree rooted at `u`. -/
def InSubtree {a : Nat} (F : ForestWitness a a) (u v : Fin a) : Prop :=
  u = v ∨ StrictAncestor F u v

theorem inSubtree_refl {a : Nat} (F : ForestWitness a a) (u : Fin a) :
    InSubtree F u u := Or.inl rfl

theorem inSubtree_of_parent {a : Nat} {F : ForestWitness a a} {u v : Fin a}
    (h : ParentStep F u v) : InSubtree F u v :=
  Or.inr (StrictAncestor.parent h)

theorem inSubtree_trans {a : Nat} {F : ForestWitness a a} {u v w : Fin a}
    (h1 : InSubtree F u v) (h2 : InSubtree F v w) : InSubtree F u w := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (StrictAncestor.trans h1 h2)

theorem strictAncestor_depth_lt {a : Nat} {F : ForestWitness a a} {u v : Fin a}
    (h : StrictAncestor F u v) : F.depth u < F.depth v := by
  induction h with
  | parent hp =>
    have := F.parent_depth _ _ hp
    omega
  | trans _ _ ih1 ih2 => omega

theorem inSubtree_depth_le {a : Nat} {F : ForestWitness a a} {u v : Fin a}
    (h : InSubtree F u v) : F.depth u ≤ F.depth v := by
  rcases h with rfl | h
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (strictAncestor_depth_lt h)

theorem strictAncestor_ne {a : Nat} {F : ForestWitness a a} {u v : Fin a}
    (h : StrictAncestor F u v) : u ≠ v := by
  intro heq
  subst heq
  have := strictAncestor_depth_lt h
  omega

theorem inSubtree_antisymm {a : Nat} {F : ForestWitness a a} {u v : Fin a}
    (h1 : InSubtree F u v) (h2 : InSubtree F v u) : u = v := by
  rcases h1 with rfl | h1
  · rfl
  · rcases h2 with rfl | h2
    · rfl
    · have d1 := strictAncestor_depth_lt h1
      have d2 := strictAncestor_depth_lt h2
      omega

theorem strictAncestor_parent_cases {a : Nat} {F : ForestWitness a a} {u v p : Fin a}
    (h : StrictAncestor F u v) (hp : F.parent v = some p) :
    InSubtree F u p := by
  induction h with
  | parent hstep =>
    change F.parent _ = some _ at hstep
    rw [hp] at hstep
    injection hstep with hEq
    exact Or.inl hEq.symm
  | trans h1 h2 _ ih2 =>
    exact inSubtree_trans (Or.inr h1) (ih2 hp)

theorem strictAncestor_exists_parent {a : Nat} {F : ForestWitness a a} {u v : Fin a}
    (h : StrictAncestor F u v) : ∃ p, F.parent v = some p ∧ InSubtree F u p := by
  induction h with
  | parent hstep => exact ⟨_, hstep, Or.inl rfl⟩
  | trans h1 h2 _ ih2 =>
    obtain ⟨p, hp, hvp⟩ := ih2
    exact ⟨p, hp, inSubtree_trans (Or.inr h1) hvp⟩

theorem strictAncestor_exists_child {a : Nat} {F : ForestWitness a a} {u v : Fin a}
    (h : StrictAncestor F u v) : ∃ q, ParentStep F u q ∧ InSubtree F q v := by
  induction h with
  | parent hstep => exact ⟨_, hstep, Or.inl rfl⟩
  | trans h1 h2 ih1 _ =>
    obtain ⟨q, hq, hqv⟩ := ih1
    exact ⟨q, hq, inSubtree_trans hqv (Or.inr h2)⟩

theorem inSubtree_root {a : Nat} (F : ForestWitness a a) (r : Fin a)
    (hru : ∀ v, F.parent v = none ↔ v = r) (v : Fin a) : InSubtree F r v := by
  suffices ∀ d (x : Fin a), F.depth x = d → InSubtree F r x from this (F.depth v) v rfl
  intro d
  induction d with
  | zero =>
    intro x hx
    cases hp : F.parent x with
    | none => exact Or.inl ((hru x).mp hp).symm
    | some p =>
      have := F.parent_depth p x hp
      omega
  | succ d ih =>
    intro x hx
    cases hp : F.parent x with
    | none =>
      have := F.root_depth x hp
      omega
    | some p =>
      have hd := F.parent_depth p x hp
      exact inSubtree_trans (ih p (by omega)) (inSubtree_of_parent hp)

/-- Two ancestors of the same node `v` are comparable. -/
theorem inSubtree_comparable {a : Nat} {F : ForestWitness a a} {u1 u2 v : Fin a}
    (h1 : InSubtree F u1 v) (h2 : InSubtree F u2 v) :
    InSubtree F u1 u2 ∨ InSubtree F u2 u1 := by
  suffices ∀ d (x : Fin a), F.depth x = d → InSubtree F u1 x → InSubtree F u2 x →
      InSubtree F u1 u2 ∨ InSubtree F u2 u1 from this (F.depth v) v rfl h1 h2
  intro d
  induction d with
  | zero =>
    intro x hx hu1 hu2
    rcases hu1 with rfl | hs1
    · rcases hu2 with rfl | hs2
      · exact Or.inl (Or.inl rfl)
      · have := strictAncestor_depth_lt hs2; omega
    · have := strictAncestor_depth_lt hs1; omega
  | succ d ih =>
    intro x hx hu1 hu2
    rcases hu1 with rfl | hs1
    · exact Or.inr hu2
    · rcases hu2 with rfl | hs2
      · exact Or.inl (Or.inr hs1)
      · obtain ⟨p, hp, h1p⟩ := strictAncestor_exists_parent hs1
        have h2p := strictAncestor_parent_cases hs2 hp
        have hd := F.parent_depth p x hp
        exact ih p (by omega) h1p h2p

/-- Subtrees of two distinct children of the same parent are disjoint. -/
theorem children_subtrees_disjoint {a : Nat} {F : ForestWitness a a} {p q1 q2 v : Fin a}
    (hq1 : ParentStep F p q1) (hq2 : ParentStep F p q2) (hne : q1 ≠ q2)
    (h1 : InSubtree F q1 v) (h2 : InSubtree F q2 v) : False := by
  have hd1 : F.depth q1 = F.depth p + 1 := F.parent_depth p q1 hq1
  have hd2 : F.depth q2 = F.depth p + 1 := F.parent_depth p q2 hq2
  rcases inSubtree_comparable h1 h2 with h12 | h21
  · rcases h12 with rfl | hs
    · exact hne rfl
    · have := strictAncestor_depth_lt hs; omega
  · rcases h21 with rfl | hs
    · exact hne rfl
    · have := strictAncestor_depth_lt hs; omega

/-- List of children of node `u` in forest `F`. -/
def childrenList {a : Nat} (F : ForestWitness a a) (u : Fin a) : List (Fin a) :=
  (List.finRange a).filter (fun c => decide (F.parent c = some u))

theorem mem_childrenList {a : Nat} {F : ForestWitness a a} {u c : Fin a} :
    c ∈ childrenList F u ↔ ParentStep F u c := by
  simp [childrenList, ParentStep]

theorem nodup_childrenList {a : Nat} (F : ForestWitness a a) (u : Fin a) :
    (childrenList F u).Nodup :=
  (nodup_finRange a).filter _

/-- A forest is binary if every node has at most 2 children. -/
def IsBinary {a : Nat} (F : ForestWitness a a) : Prop :=
  ∀ u : Fin a, (childrenList F u).length ≤ 2

/-- Excess children count: `∑_u ((childrenList F u).length - 2)`. -/
def excessChildren {a : Nat} (F : ForestWitness a a) : Nat :=
  ((List.finRange a).map fun u => (childrenList F u).length - 2).sum

private theorem sum_map_eq_zero_iff {α : Type} (l : List α) (f : α → Nat) :
    (l.map f).sum = 0 ↔ ∀ x ∈ l, f x = 0 := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff, ih, List.mem_cons,
      forall_eq_or_imp]

theorem isBinary_of_excessChildren_zero {a : Nat} {F : ForestWitness a a}
    (h : excessChildren F = 0) : IsBinary F := by
  intro u
  have hall := (sum_map_eq_zero_iff (List.finRange a) _).mp h u (List.mem_finRange u)
  omega

theorem exists_high_deg_of_excess_pos {a : Nat} {F : ForestWitness a a}
    (h : 0 < excessChildren F) : ∃ u : Fin a, 3 ≤ (childrenList F u).length := by
  refine Classical.byContradiction fun hnone => ?_
  have hzero : excessChildren F = 0 := by
    rw [excessChildren, sum_map_eq_zero_iff]
    intro u _
    have : ¬ 3 ≤ (childrenList F u).length := fun hu => hnone ⟨u, hu⟩
    omega
  omega

/-- Helper: tree graph associated to a forest. -/
private def treeGraph {a : Nat} (F : ForestWitness a a) : Graph a :=
  Graph.mk
    (fun i j => ParentStep F i j ∨ ParentStep F j i)
    (by intro i j h; exact h.symm)
    (by
      intro i h
      cases h with
      | inl h => have := F.parent_depth i i h; omega
      | inr h => have := F.parent_depth i i h; omega)

/-- Helper: induced graph on a subset `S` of a graph `T`. -/
private def inducedGraph {a : Nat} (T : Graph a) (S : VertexSet a) : Graph a :=
  Graph.mk
    (fun x y => T.adj x y ∧ S x ∧ S y)
    (by intro x y h; exact ⟨T.symmetric x y h.1, h.2.2, h.2.1⟩)
    (by intro x h; exact T.loopless x h.1)

/-- One-step binarization: given a node `u` with at least 3 children, split off two distinct
    children `c₁, c₂` under a fresh copy `w = Fin.last a` with `bags'(w) = bags u`. -/
private noncomputable def splitNodeStep {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (u : Fin a)
    (hu : 3 ≤ (childrenList D.forest u).length) :
    Σ' (D' : TreeDecomposition n t (a + 1) G),
      excessChildren D'.forest < excessChildren D.forest := by
  classical
  have hlen : 2 < (childrenList D.forest u).length := by omega
  let c1 : Fin a := (childrenList D.forest u)[0]'(by omega)
  let c2 : Fin a := (childrenList D.forest u)[1]'(by omega)
  have hc1_mem : c1 ∈ childrenList D.forest u := List.getElem_mem _
  have hc2_mem : c2 ∈ childrenList D.forest u := List.getElem_mem _
  have hc1_par : D.forest.parent c1 = some u := mem_childrenList.mp hc1_mem
  have hc2_par : D.forest.parent c2 = some u := mem_childrenList.mp hc2_mem
  have hc12_ne : c1 ≠ c2 :=
    getElem_ne_of_nodup (nodup_childrenList D.forest u) (by omega) (by omega) (by omega)
  let w : Fin (a + 1) := Fin.last a
  let emb : Fin a → Fin (a + 1) := Fin.castSucc
  have hemb_ne_w : ∀ x : Fin a, emb x ≠ w := fun x h => by
    have := congrArg Fin.val h
    simp [emb, w] at this
    omega
  have hemb_inj : ∀ x y : Fin a, emb x = emb y → x = y := fun _ _ h => Fin.castSucc_inj.mp h
  let inC (x : Fin a) : Prop := InSubtree D.forest c1 x ∨ InSubtree D.forest c2 x
  let parent' : Fin (a + 1) → Option (Fin (a + 1)) := fun z =>
    Fin.lastCases (some (emb u)) (fun x =>
      if x = c1 ∨ x = c2 then some w
      else (D.forest.parent x).map emb) z
  let depth' : Fin (a + 1) → Nat := fun z =>
    Fin.lastCases (D.forest.depth u + 1) (fun x =>
      if inC x then D.forest.depth x + 1 else D.forest.depth x) z
  have hpar_w : parent' w = some (emb u) := by
    simp [parent', w]
  have hpar_emb : ∀ x : Fin a, parent' (emb x) =
      if x = c1 ∨ x = c2 then some w else (D.forest.parent x).map emb := by
    intro x; simp [parent', emb]
  have hdep_w : depth' w = D.forest.depth u + 1 := by
    simp [depth', w]
  have hdep_emb : ∀ x : Fin a, depth' (emb x) =
      if inC x then D.forest.depth x + 1 else D.forest.depth x := by
    intro x; simp [depth', emb]
  have hu_not_inC : ¬ inC u := by
    intro h
    have hd1 := D.forest.parent_depth u c1 hc1_par
    have hd2 := D.forest.parent_depth u c2 hc2_par
    rcases h with h1 | h2
    · have := inSubtree_depth_le h1; omega
    · have := inSubtree_depth_le h2; omega
  have hroot_not_inC : ¬ inC D.root := by
    intro h
    have hr0 : D.forest.depth D.root = 0 := D.forest.root_depth D.root ((D.root_unique D.root).mpr rfl)
    have hd1 := D.forest.parent_depth u c1 hc1_par
    have hd2 := D.forest.parent_depth u c2 hc2_par
    rcases h with h1 | h2
    · have := inSubtree_depth_le h1; omega
    · have := inSubtree_depth_le h2; omega
  have hF'_depth_lt : ∀ z : Fin (a + 1), depth' z < a + 1 := by
    intro z
    refine Fin.lastCases ?_ ?_ z
    · change depth' w < a + 1
      rw [hdep_w]
      have := D.forest.depth_lt c1
      have := D.forest.parent_depth u c1 hc1_par
      omega
    · intro x
      change depth' (emb x) < a + 1
      rw [hdep_emb]
      have := D.forest.depth_lt x
      split <;> omega
  have hF'_root_depth : ∀ z : Fin (a + 1), parent' z = none → depth' z = 0 := by
    intro z
    refine Fin.lastCases ?_ ?_ z
    · intro hz; change parent' w = none at hz; rw [hpar_w] at hz; cases hz
    · intro x hz
      change parent' (emb x) = none at hz
      change depth' (emb x) = 0
      rw [hpar_emb] at hz
      split at hz
      · cases hz
      · cases hpx : D.forest.parent x with
        | none =>
          have hxr : x = D.root := (D.root_unique x).mp hpx
          subst hxr
          rw [hdep_emb, if_neg hroot_not_inC]
          exact D.forest.root_depth D.root hpx
        | some p => rw [hpx] at hz; simp at hz
  have hF'_parent_depth : ∀ p z : Fin (a + 1), parent' z = some p → depth' z = depth' p + 1 := by
    intro p z
    refine Fin.lastCases ?_ ?_ z
    · intro hz
      change parent' w = some p at hz
      change depth' w = depth' p + 1
      rw [hpar_w] at hz
      injection hz with hp
      subst hp
      rw [hdep_w, hdep_emb, if_neg hu_not_inC]
    · intro x hz
      change parent' (emb x) = some p at hz
      change depth' (emb x) = depth' p + 1
      rw [hpar_emb] at hz
      by_cases hx12 : x = c1 ∨ x = c2
      · rw [if_pos hx12] at hz
        injection hz with hp
        subst hp
        have hxin : inC x := by
          rcases hx12 with rfl | rfl
          · exact Or.inl (inSubtree_refl _ _)
          · exact Or.inr (inSubtree_refl _ _)
        rw [hdep_emb, if_pos hxin, hdep_w]
        rcases hx12 with rfl | rfl
        · have := D.forest.parent_depth u c1 hc1_par; omega
        · have := D.forest.parent_depth u c2 hc2_par; omega
      · rw [if_neg hx12] at hz
        cases hpx : D.forest.parent x with
        | none => rw [hpx] at hz; simp at hz
        | some q =>
          rw [hpx] at hz
          simp only [Option.map_some, Option.some.injEq] at hz
          subst hz
          have hiff : inC x ↔ inC q := by
            constructor
            · intro h
              rcases h with h1 | h2
              · rcases h1 with rfl | hs1
                · exact False.elim (hx12 (Or.inl rfl))
                · exact Or.inl (strictAncestor_parent_cases hs1 hpx)
              · rcases h2 with rfl | hs2
                · exact False.elim (hx12 (Or.inr rfl))
                · exact Or.inr (strictAncestor_parent_cases hs2 hpx)
            · intro h
              rcases h with h1 | h2
              · exact Or.inl (inSubtree_trans h1 (inSubtree_of_parent hpx))
              · exact Or.inr (inSubtree_trans h2 (inSubtree_of_parent hpx))
          have hd := D.forest.parent_depth q x hpx
          rw [hdep_emb, hdep_emb]
          by_cases hq : inC q
          · rw [if_pos (hiff.mpr hq), if_pos hq]; omega
          · rw [if_neg (fun h => hq (hiff.mp h)), if_neg hq]; omega
  let F' : ForestWitness (a + 1) (a + 1) :=
    ⟨parent', depth', hF'_depth_lt, hF'_root_depth, hF'_parent_depth⟩
  let bags' : Fin (a + 1) → VertexSet n := fun z =>
    Fin.lastCases (D.bags u) D.bags z
  have hbags_w : bags' w = D.bags u := by simp [bags', w]
  have hbags_emb : ∀ x : Fin a, bags' (emb x) = D.bags x := by
    intro x; simp [bags', emb]
  have hroot_unique' : ∀ z : Fin (a + 1), F'.parent z = none ↔ z = emb D.root := by
    intro z
    refine Fin.lastCases ?_ ?_ z
    · constructor
      · intro h; change parent' w = none at h; rw [hpar_w] at h; cases h
      · intro h; exact False.elim (hemb_ne_w D.root h.symm)
    · intro x
      change parent' (emb x) = none ↔ emb x = emb D.root
      rw [hpar_emb]
      constructor
      · intro h
        split at h
        · cases h
        · cases hpx : D.forest.parent x with
          | none => exact congrArg emb ((D.root_unique x).mp hpx)
          | some q => rw [hpx] at h; simp at h
      · intro h
        have hxr : x = D.root := hemb_inj _ _ h
        subst hxr
        have hnot12 : ¬ (D.root = c1 ∨ D.root = c2) := by
          intro h12
          have hrn := (D.root_unique D.root).mpr rfl
          rcases h12 with h1 | h2
          · rw [← h1] at hc1_par; rw [hrn] at hc1_par; cases hc1_par
          · rw [← h2] at hc2_par; rw [hrn] at hc2_par; cases hc2_par
        rw [if_neg hnot12, (D.root_unique D.root).mpr rfl]
        rfl
  have hconn' : ∀ v : Fin n, ConnectedInside (treeGraph F') (fun z => bags' z v) := by
    intro v
    let G0 := inducedGraph (treeGraph D.forest) (fun x => D.bags x v)
    let G1 := inducedGraph (treeGraph F') (fun z => bags' z v)
    have hstep_lift : ∀ x y : Fin a, G0.adj x y → ∃ k, Within G1 k (emb x) (emb y) := by
      intro x y hxy
      obtain ⟨hadj, hvx, hvy⟩ := hxy
      have hdir : ∀ p q : Fin a, ParentStep D.forest p q → D.bags p v → D.bags q v →
          ∃ k, Within G1 k (emb p) (emb q) := by
        intro p q hpq hvp hvq
        have hvp' : bags' (emb p) v := by rw [hbags_emb]; exact hvp
        have hvq' : bags' (emb q) v := by rw [hbags_emb]; exact hvq
        by_cases hq12 : q = c1 ∨ q = c2
        · have hpu : p = u := by
            change D.forest.parent q = some p at hpq
            rcases hq12 with rfl | rfl
            · rw [hc1_par] at hpq; injection hpq with h; exact h.symm
            · rw [hc2_par] at hpq; injection hpq with h; exact h.symm
          have hvu : D.bags u v := hpu ▸ hvp
          have hvu' : bags' (emb u) v := by rw [hbags_emb]; exact hvu
          have hvw' : bags' w v := by rw [hbags_w]; exact hvu
          have h1 : G1.adj (emb u) w := ⟨Or.inl hpar_w, hvu', hvw'⟩
          have h2 : G1.adj w (emb q) := by
            refine ⟨Or.inl ?_, hvw', hvq'⟩
            change parent' (emb q) = some w
            rw [hpar_emb, if_pos hq12]
          rw [hpu]
          exact ⟨2, Or.inr ⟨w, h1, Or.inr ⟨emb q, h2, rfl⟩⟩⟩
        · have hadj1 : G1.adj (emb p) (emb q) := by
            refine ⟨Or.inl ?_, hvp', hvq'⟩
            change parent' (emb q) = some (emb p)
            rw [hpar_emb, if_neg hq12, hpq]
            rfl
          exact ⟨1, Or.inr ⟨emb q, hadj1, rfl⟩⟩
      rcases hadj with hxy' | hyx'
      · exact hdir x y hxy' hvx hvy
      · obtain ⟨k, hk⟩ := hdir y x hyx' hvy hvx
        exact ⟨k, within_symm_local hk⟩
    have hpath_lift : ∀ k (x y : Fin a), Within G0 k x y → ∃ k', Within G1 k' (emb x) (emb y) := by
      intro k
      induction k with
      | zero =>
        intro x y h
        change x = y at h
        subst h
        exact ⟨0, rfl⟩
      | succ k ih =>
        intro x y h
        rcases h with hle | ⟨z, hxz, hzy⟩
        · exact ih x y hle
        · obtain ⟨k1, hk1⟩ := hstep_lift x z hxz
          obtain ⟨k2, hk2⟩ := ih z y hzy
          exact ⟨k1 + k2, within_join hk1 hk2⟩
    intro z1 z2 hz1 hz2
    have hto_emb : ∀ z : Fin (a + 1), bags' z v →
        ∃ x : Fin a, D.bags x v ∧ ∃ k, Within G1 k z (emb x) := by
      intro z
      refine Fin.lastCases ?_ ?_ z
      · intro hz
        change bags' w v at hz
        have hvu : D.bags u v := by rw [hbags_w] at hz; exact hz
        have hvu' : bags' (emb u) v := by rw [hbags_emb]; exact hvu
        have hadj : G1.adj w (emb u) := ⟨Or.inr hpar_w, hz, hvu'⟩
        exact ⟨u, hvu, 1, Or.inr ⟨emb u, hadj, rfl⟩⟩
      · intro x hz
        change bags' (emb x) v at hz
        have hvx : D.bags x v := by rw [hbags_emb] at hz; exact hz
        exact ⟨x, hvx, 0, rfl⟩
    obtain ⟨x1, hx1, k1, hk1⟩ := hto_emb z1 hz1
    obtain ⟨x2, hx2, k2, hk2⟩ := hto_emb z2 hz2
    obtain ⟨km, hkm⟩ := D.occurrences_connected v x1 x2 hx1 hx2
    obtain ⟨km', hkm'⟩ := hpath_lift km x1 x2 hkm
    exact ⟨k1 + km' + k2, within_join (within_join hk1 hkm') (within_symm_local hk2)⟩
  let D' : TreeDecomposition n t (a + 1) G :=
    { forest := F'
      root := emb D.root
      root_unique := hroot_unique'
      bags := bags'
      vertex_covered := fun v =>
        let ⟨i, hi⟩ := D.vertex_covered v
        ⟨emb i, by rw [hbags_emb]; exact hi⟩
      edge_covered := fun x y hxy =>
        let ⟨i, hi1, hi2⟩ := D.edge_covered x y hxy
        ⟨emb i, by rw [hbags_emb]; exact hi1, by rw [hbags_emb]; exact hi2⟩
      width_bound := fun z =>
        Fin.lastCases (by change setCard (bags' w) ≤ t + 1; rw [hbags_w]; exact D.width_bound u)
          (fun x => by change setCard (bags' (emb x)) ≤ t + 1; rw [hbags_emb]; exact D.width_bound x) z
      occurrences_connected := hconn' }
  have hfinRange_succ : List.finRange (a + 1) = (List.finRange a).map emb ++ [w] := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      rw [List.getElem_finRange]
      by_cases hi : i < a
      · rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_finRange]
        rfl
      · have hia : i = a := by simp at hi1; omega
        subst hia
        rw [List.getElem_append_right (by simp)]
        simp [w, Fin.last]
  have hch_w : (childrenList F' w).length = 2 := by
    unfold childrenList
    rw [hfinRange_succ, List.filter_append, List.filter_map]
    have hlast : ([w].filter (fun c => decide (F'.parent c = some w))) = [] := by
      have : F'.parent w ≠ some w := by
        change parent' w ≠ some w
        rw [hpar_w]
        intro h; injection h with h; exact hemb_ne_w u h
      simp [this]
    rw [hlast, List.append_nil, List.length_map]
    have hfilt : (List.finRange a).filter ((fun c => decide (F'.parent c = some w)) ∘ emb) =
        (List.finRange a).filter (fun x => decide (x = c1 ∨ x = c2)) := by
      congr 1; funext x
      simp only [Function.comp_apply]
      change decide (parent' (emb x) = some w) = decide (x = c1 ∨ x = c2)
      rw [hpar_emb]
      by_cases hx : x = c1 ∨ x = c2
      · simp [hx]
      · simp only [if_neg hx, decide_eq_false hx]
        cases D.forest.parent x with
        | none => simp
        | some p => simp [hemb_ne_w p]
    rw [hfilt]
    have hnd1 := (nodup_finRange a).filter (fun x => decide (x = c1 ∨ x = c2))
    have hnd2 : ([c1, c2] : List (Fin a)).Nodup := by simp [hc12_ne]
    have hiff : ∀ x, x ∈ (List.finRange a).filter (fun x => decide (x = c1 ∨ x = c2)) ↔
        x ∈ ([c1, c2] : List (Fin a)) := by
      intro x; simp
    exact nodup_length_eq_of_mem_iff hnd1 hnd2 hiff
  have hch_emb : ∀ x : Fin a, (childrenList F' (emb x)).length =
      if x = u then (childrenList D.forest u).length - 1 else (childrenList D.forest x).length := by
    intro x
    unfold childrenList
    rw [hfinRange_succ, List.filter_append, List.filter_map, List.length_append, List.length_map]
    have hfilt_eq : ∀ y : Fin a,
        decide (F'.parent (emb y) = some (emb x)) =
        (decide (D.forest.parent y = some x) && decide (¬ (y = c1 ∨ y = c2))) := by
      intro y
      change decide (parent' (emb y) = some (emb x)) = _
      rw [hpar_emb]
      by_cases hy : y = c1 ∨ y = c2
      · rw [if_pos hy]
        have hne : w ≠ emb x := fun h => hemb_ne_w x h.symm
        simp [hy, hne]
      · rw [if_neg hy]
        cases hpy : D.forest.parent y with
        | none => simp [hy]
        | some p =>
          simp only [Option.map_some, Option.some.injEq, hy, not_false_eq_true, decide_true,
            Bool.and_true]
          by_cases hpx : p = x
          · subst hpx; simp
          · have : emb p ≠ emb x := fun h => hpx (hemb_inj _ _ h)
            simp [hpx, this]
    have hsub : ((List.finRange a).filter ((fun c => decide (F'.parent c = some (emb x))) ∘ emb)) =
        ((List.finRange a).filter (fun y => decide (D.forest.parent y = some x))).filter
          (fun y => decide (¬ (y = c1 ∨ y = c2))) := by
      rw [List.filter_filter]
      congr 1; funext y
      simp only [Function.comp_apply, Bool.and_comm]
      exact hfilt_eq y
    rw [hsub]
    by_cases hxu : x = u
    · rw [hxu]
      have hlast_u : ([w].filter (fun c => decide (F'.parent c = some (emb u)))).length = 1 := by
        change ([w].filter (fun c => decide (parent' c = some (emb u)))).length = 1
        simp [hpar_w]
      rw [hlast_u, if_pos rfl]
      have hrem : ((childrenList D.forest u).filter (fun y => decide (¬ (y = c1 ∨ y = c2)))).length + 2 =
          (childrenList D.forest u).length := by
        have hsplit := length_filter_add_not (childrenList D.forest u)
          (fun y => decide (¬ (y = c1 ∨ y = c2)))
        have hcomp : ((childrenList D.forest u).filter (fun y => !decide (¬ (y = c1 ∨ y = c2)))).length = 2 := by
          have hnd1 := (nodup_childrenList D.forest u).filter (fun y => !decide (¬ (y = c1 ∨ y = c2)))
          have hnd2 : ([c1, c2] : List (Fin a)).Nodup := by simp [hc12_ne]
          have hiff : ∀ y, y ∈ (childrenList D.forest u).filter (fun y => !decide (¬ (y = c1 ∨ y = c2))) ↔
              y ∈ ([c1, c2] : List (Fin a)) := by
            intro y
            simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
              Classical.not_not, List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · intro h; exact h.2
            · intro h; rcases h with rfl | rfl
              · exact ⟨hc1_mem, Or.inl rfl⟩
              · exact ⟨hc2_mem, Or.inr rfl⟩
          exact nodup_length_eq_of_mem_iff hnd1 hnd2 hiff
        omega
      change ((childrenList D.forest u).filter (fun y => decide (¬ (y = c1 ∨ y = c2)))).length + 1 =
        (childrenList D.forest u).length - 1
      omega
    · have hlast_ne : ([w].filter (fun c => decide (F'.parent c = some (emb x)))).length = 0 := by
        change ([w].filter (fun c => decide (parent' c = some (emb x)))).length = 0
        have : emb u ≠ emb x := fun h => hxu (hemb_inj _ _ h.symm)
        simp [hpar_w, this]
      rw [hlast_ne, Nat.add_zero, if_neg hxu]
      have hall : ∀ y ∈ (List.finRange a).filter (fun y => decide (D.forest.parent y = some x)),
          decide (¬ (y = c1 ∨ y = c2)) = true := by
        intro y hy
        simp only [List.mem_filter, decide_eq_true_eq] at hy
        rw [decide_eq_true_eq]
        rintro (rfl | rfl)
        · rw [hc1_par] at hy; injection hy.2 with h; exact hxu h.symm
        · rw [hc2_par] at hy; injection hy.2 with h; exact hxu h.symm
      rw [List.filter_eq_self.mpr hall]
  have hexcess : excessChildren D'.forest < excessChildren D.forest := by
    change excessChildren F' < excessChildren D.forest
    unfold excessChildren
    rw [hfinRange_succ, List.map_append, List.sum_append, List.map_map]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hch_w, Nat.sub_self,
      Nat.add_zero]
    have hlt_sum : ∀ l : List (Fin a), l.Nodup → u ∈ l →
        (l.map (fun x => (childrenList F' (emb x)).length - 2)).sum <
        (l.map (fun x => (childrenList D.forest x).length - 2)).sum := by
      intro l hnd hul
      induction l with
      | nil => cases hul
      | cons hd tl ih =>
        obtain ⟨hnotmem, hnd_tl⟩ := List.nodup_cons.mp hnd
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hul with rfl | htl
        · have hhd : (childrenList F' (emb u)).length - 2 < (childrenList D.forest u).length - 2 := by
            rw [hch_emb, if_pos rfl]; omega
          have htl_eq : tl.map (fun x => (childrenList F' (emb x)).length - 2) =
              tl.map (fun x => (childrenList D.forest x).length - 2) := by
            apply List.map_congr_left
            intro x hx
            have hne : x ≠ u := fun h => hnotmem (h ▸ hx)
            rw [hch_emb, if_neg hne]
          rw [htl_eq]
          omega
        · have hne : hd ≠ u := fun h => hnotmem (h ▸ htl)
          have hhd : (childrenList F' (emb hd)).length - 2 = (childrenList D.forest hd).length - 2 := by
            rw [hch_emb, if_neg hne]
          have htl_lt := ih hnd_tl htl
          omega
    exact hlt_sum (List.finRange a) (nodup_finRange a) (List.mem_finRange u)
  exact ⟨D', hexcess⟩

/-- Every tree decomposition of width `t` can be binarized without increasing width. -/
theorem exists_binary_tree_decomposition {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) :
    ∃ a', ∃ D' : TreeDecomposition n t a' G, IsBinary D'.forest := by
  suffices ∀ k (a : Nat) (D : TreeDecomposition n t a G), excessChildren D.forest ≤ k →
      ∃ a', ∃ D' : TreeDecomposition n t a' G, IsBinary D'.forest from
    this (excessChildren D.forest) a D (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro a D h0
    exact ⟨a, D, isBinary_of_excessChildren_zero (Nat.eq_zero_of_le_zero h0)⟩
  | succ k ih =>
    intro a D hle
    by_cases h0 : excessChildren D.forest = 0
    · exact ⟨a, D, isBinary_of_excessChildren_zero h0⟩
    · obtain ⟨u, hu⟩ := exists_high_deg_of_excess_pos (Nat.pos_of_ne_zero h0)
      obtain ⟨D', hlt⟩ := splitNodeStep D u hu
      exact ih (a + 1) D' (by omega)

/-- If two sets of size `≤ t + 1` are unequal, their intersection has size `≤ t`. -/
theorem setCard_inter_le_of_ne {n t : Nat} {A B : VertexSet n}
    (hA : setCard A ≤ t + 1) (hB : setCard B ≤ t + 1) (hne : A ≠ B) :
    setCard (fun x => A x ∧ B x) ≤ t := by
  classical
  refine Classical.byContradiction fun hgt => ?_
  have hge : t + 1 ≤ setCard (fun x => A x ∧ B x) := by omega
  have hleA : setCard (fun x => A x ∧ B x) ≤ setCard A :=
    setCard_mono (fun _ h => h.1)
  have hleB : setCard (fun x => A x ∧ B x) ≤ setCard B :=
    setCard_mono (fun _ h => h.2)
  have heqA : setCard (fun x => A x ∧ B x) = setCard A := by omega
  have heqB : setCard (fun x => A x ∧ B x) = setCard B := by omega
  have hsub_eq : ∀ {P Q : VertexSet n}, (∀ x, P x → Q x) → setCard P = setCard Q → P = Q := by
    intro P Q hPQ hcard
    funext x
    apply propext
    constructor
    · exact hPQ x
    · intro hQx
      refine Classical.byContradiction fun hPx => ?_
      have hlt : setCard P < setCard Q := by
        unfold setCard
        have hsub_l : ∀ l : List (Fin n), x ∈ l →
            (l.filter (fun y => decide (P y))).length <
            (l.filter (fun y => decide (Q y))).length := by
          intro l hxl
          induction l with
          | nil => cases hxl
          | cons hd tl ih =>
            simp only [List.filter_cons]
            rcases List.mem_cons.mp hxl with rfl | htl
            · have h1 : decide (P x) = false := decide_eq_false hPx
              have h2 : decide (Q x) = true := decide_eq_true hQx
              simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.length_cons]
              have hle_tl : (tl.filter (fun y => decide (P y))).length ≤
                  (tl.filter (fun y => decide (Q y))).length := by
                clear ih hxl h1 h2
                induction tl with
                | nil => simp
                | cons a xs ih2 =>
                  simp only [List.filter_cons]
                  by_cases hPa : P a
                  · simp [hPa, hPQ a hPa]; omega
                  · simp only [decide_eq_false hPa]
                    by_cases hQa : Q a
                    · simp [hQa]; omega
                    · simp [hQa]; exact ih2
              omega
            · have htl_lt := ih htl
              by_cases hPhd : P hd
              · simp [hPhd, hPQ hd hPhd]; omega
              · simp only [decide_eq_false hPhd]
                by_cases hQhd : Q hd
                · simp [hQhd]; omega
                · simp [hQhd]; exact htl_lt
        exact hsub_l (List.finRange n) (List.mem_finRange x)
      omega
  have h1 : (fun x => A x ∧ B x) = A := hsub_eq (fun _ h => h.1) heqA
  have h2 : (fun x => A x ∧ B x) = B := hsub_eq (fun _ h => h.2) heqB
  exact hne (h1.symm.trans h2)

end Binarization

/-! ## Section 2: Rooted Virtual Tree `VTree`, `VBrOnly`, `vPar`, and `vEdges` -/

section VirtualTree

/-- Node `u` has an active descendant in `S`. -/
def ActiveSub {a : Nat} (F : ForestWitness a a) (S : VertexSet a) (u : Fin a) : Prop :=
  ∃ v, S v ∧ InSubtree F u v

/-- Node `u` has two distinct active children in `S`. -/
def IsBranch {a : Nat} (F : ForestWitness a a) (S : VertexSet a) (u : Fin a) : Prop :=
  ∃ q1 q2, q1 ≠ q2 ∧ ParentStep F u q1 ∧ ParentStep F u q2 ∧
    ActiveSub F S q1 ∧ ActiveSub F S q2

/-- Rooted virtual tree nodes `K(S) = S ∪ IsBranch(S)`. -/
def VTree {a : Nat} (F : ForestWitness a a) (S : VertexSet a) (u : Fin a) : Prop :=
  S u ∨ IsBranch F S u

/-- Branch-only virtual tree nodes `K(S) \ S`. -/
def VBrOnly {a : Nat} (F : ForestWitness a a) (S : VertexSet a) (u : Fin a) : Prop :=
  IsBranch F S u ∧ ¬ S u

theorem vTree_mono {a : Nat} {F : ForestWitness a a} {S1 S2 : VertexSet a}
    (hsub : Subset S1 S2) : Subset (VTree F S1) (VTree F S2) := by
  intro u hu
  rcases hu with h1 | ⟨q1, q2, hne, hp1, hp2, ⟨v1, hv1, hi1⟩, ⟨v2, hv2, hi2⟩⟩
  · exact Or.inl (hsub u h1)
  · exact Or.inr ⟨q1, q2, hne, hp1, hp2, ⟨v1, hsub v1 hv1, hi1⟩, ⟨v2, hsub v2 hv2, hi2⟩⟩

theorem vTree_activeSub {a : Nat} {F : ForestWitness a a} {S : VertexSet a} {u : Fin a}
    (hu : VTree F S u) : ActiveSub F S u := by
  rcases hu with hS | ⟨q1, _, _, hp1, _, ⟨v1, hv1, hi1⟩, _⟩
  · exact ⟨u, hS, inSubtree_refl _ _⟩
  · exact ⟨v1, hv1, inSubtree_trans (inSubtree_of_parent hp1) hi1⟩

/-- Walk up the parent chain for `fuel` steps to find the first strict ancestor in `P`. -/
noncomputable def walkUpTo {a : Nat} (F : ForestWitness a a) (P : VertexSet a) :
    Nat → Fin a → Option (Fin a)
  | 0, _ => none
  | fuel + 1, v =>
    match F.parent v with
    | none => none
    | some p =>
      if Classical.propDecidable (P p) |>.decide then some p
      else walkUpTo F P fuel p

/-- Virtual parent of `v` in `VTree F S`: deepest strict ancestor of `v` in `VTree F S`. -/
noncomputable def vPar {a : Nat} (F : ForestWitness a a) (S : VertexSet a) (v : Fin a) :
    Option (Fin a) :=
  walkUpTo F (VTree F S) a v

theorem walkUpTo_spec {a : Nat} (F : ForestWitness a a) (P : VertexSet a) :
    ∀ (fuel : Nat) (v p : Fin a), walkUpTo F P fuel v = some p →
      StrictAncestor F p v ∧ P p ∧
      ∀ w, StrictAncestor F p w → StrictAncestor F w v → ¬ P w := by
  intro fuel
  induction fuel with
  | zero => intro v p h; simp [walkUpTo] at h
  | succ fuel ih =>
    intro v p h
    simp only [walkUpTo] at h
    cases hpar : F.parent v with
    | none => rw [hpar] at h; simp at h
    | some q =>
      rw [hpar] at h
      by_cases hPq : P q
      · simp [hPq] at h
        subst h
        refine ⟨StrictAncestor.parent hpar, hPq, ?_⟩
        intro w hqw hwv
        have h1 := strictAncestor_depth_lt hqw
        have h2 := strictAncestor_depth_lt hwv
        have h3 := F.parent_depth q v hpar
        omega
      · simp [hPq] at h
        obtain ⟨hsa, hPp, hno⟩ := ih q p h
        refine ⟨StrictAncestor.trans hsa (StrictAncestor.parent hpar), hPp, ?_⟩
        intro w hpw hwv hPw
        have hcmp := strictAncestor_parent_cases hwv hpar
        rcases hcmp with rfl | hlt
        · exact hPq hPw
        · exact hno w hpw hlt hPw

theorem walkUpTo_none_spec {a : Nat} (F : ForestWitness a a) (P : VertexSet a) :
    ∀ (fuel : Nat) (v : Fin a), F.depth v ≤ fuel → walkUpTo F P fuel v = none →
      ∀ p, StrictAncestor F p v → ¬ P p := by
  intro fuel
  induction fuel with
  | zero =>
    intro v hdv _ p hpv
    have := strictAncestor_depth_lt hpv
    omega
  | succ fuel ih =>
    intro v hdv hnone p hpv hPp
    simp only [walkUpTo] at hnone
    cases hpar : F.parent v with
    | none =>
      obtain ⟨q, hq, _⟩ := strictAncestor_exists_parent hpv
      rw [hpar] at hq; cases hq
    | some q =>
      rw [hpar] at hnone
      have hdq := F.parent_depth q v hpar
      by_cases hPq : P q
      · simp [hPq] at hnone
      · simp [hPq] at hnone
        rcases strictAncestor_parent_cases hpv hpar with rfl | hlt
        · exact hPq hPp
        · exact ih q (by omega) hnone p hlt hPp

theorem vPar_some {a : Nat} {F : ForestWitness a a} {S : VertexSet a} {v p : Fin a}
    (h : vPar F S v = some p) :
    StrictAncestor F p v ∧ VTree F S p ∧
    ∀ w, StrictAncestor F p w → StrictAncestor F w v → ¬ VTree F S w :=
  walkUpTo_spec F (VTree F S) a v p h

theorem vPar_none {a : Nat} {F : ForestWitness a a} {S : VertexSet a} {v : Fin a}
    (h : vPar F S v = none) :
    ∀ p, StrictAncestor F p v → ¬ VTree F S p :=
  walkUpTo_none_spec F (VTree F S) a v (Nat.le_of_lt (F.depth_lt v)) h

theorem vPar_eq_some_iff {a : Nat} {F : ForestWitness a a} {S : VertexSet a} {v p : Fin a} :
    vPar F S v = some p ↔
      StrictAncestor F p v ∧ VTree F S p ∧
      ∀ w, StrictAncestor F p w → StrictAncestor F w v → ¬ VTree F S w := by
  constructor
  · exact vPar_some
  · rintro ⟨hpv, hVp, hno⟩
    cases h : vPar F S v with
    | none => exact False.elim (vPar_none h p hpv hVp)
    | some p' =>
      obtain ⟨hp'v, hVp', hno'⟩ := vPar_some h
      rcases inSubtree_comparable (Or.inr hpv) (Or.inr hp'v) with h1 | h2
      · rcases h1 with rfl | hlt
        · rfl
        · exact False.elim (hno p' hlt hp'v hVp')
      · rcases h2 with rfl | hlt
        · rfl
        · exact False.elim (hno' p hlt hpv hVp)

/-- In a rooted tree, for any nonempty `S`, there is a unique node `r ∈ VTree F S` with
    `vPar F S r = none`, and `InSubtree F r u` for all `u ∈ VTree F S`. -/
theorem exists_unique_vRoot {a : Nat} (F : ForestWitness a a) (r0 : Fin a)
    (hru : ∀ v, F.parent v = none ↔ v = r0) {S : VertexSet a} (hne : ∃ u, S u) :
    ∃ r : Fin a, VTree F S r ∧ vPar F S r = none ∧
      (∀ u, VTree F S u → InSubtree F r u) ∧
      (∀ u, VTree F S u → vPar F S u = none → u = r) := by
  classical
  have hex : ∃ u : Fin a, ∀ x, S x → InSubtree F u x :=
    ⟨r0, fun x _ => inSubtree_root F r0 hru x⟩
  have hmax : ∃ r : Fin a, (∀ x, S x → InSubtree F r x) ∧
      ∀ u, (∀ x, S x → InSubtree F u x) → F.depth u ≤ F.depth r := by
    let P : Nat → Prop := fun d => ∃ u : Fin a, F.depth u = a - d ∧ ∀ x, S x → InSubtree F u x
    have hPex : ∃ d, P d := by
      obtain ⟨u, hu⟩ := hex
      exact ⟨a - F.depth u, u, by have := F.depth_lt u; omega, hu⟩
    obtain ⟨d, ⟨r, hdr, hr⟩, hmin⟩ := nat_least hPex
    refine ⟨r, hr, fun u hu => ?_⟩
    have hle := hmin (a - F.depth u) ⟨u, by have := F.depth_lt u; omega, hu⟩
    have := F.depth_lt u
    have := F.depth_lt r
    omega
  obtain ⟨r, hr_anc, hr_max⟩ := hmax
  have hr_vtree : VTree F S r := by
    by_cases hSr : S r
    · exact Or.inl hSr
    · right
      obtain ⟨x0, hx0⟩ := hne
      have hx0_ne : r ≠ x0 := fun heq => hSr (heq ▸ hx0)
      rcases hr_anc x0 hx0 with rfl | hs0
      · exact False.elim (hx0_ne rfl)
      · obtain ⟨q1, hq1, hq1x0⟩ := strictAncestor_exists_child hs0
        have hnotall : ¬ ∀ x, S x → InSubtree F q1 x := by
          intro hall
          have hle := hr_max q1 hall
          have hd := F.parent_depth r q1 hq1
          omega
        have hex2 : ∃ x1, S x1 ∧ ¬ InSubtree F q1 x1 :=
          Classical.byContradiction fun h =>
            hnotall (fun x hx => Classical.byContradiction fun hnx => h ⟨x, hx, hnx⟩)
        obtain ⟨x1, hx1, hnx1⟩ := hex2
        have hx1_ne : r ≠ x1 := fun heq => hSr (heq ▸ hx1)
        rcases hr_anc x1 hx1 with rfl | hs1
        · exact False.elim (hx1_ne rfl)
        · obtain ⟨q2, hq2, hq2x1⟩ := strictAncestor_exists_child hs1
          have hq12 : q1 ≠ q2 := fun heq => hnx1 (heq ▸ hq2x1)
          exact ⟨q1, q2, hq12, hq1, hq2, ⟨x0, hx0, hq1x0⟩, ⟨x1, hx1, hq2x1⟩⟩
  have hr_all : ∀ u, VTree F S u → InSubtree F r u := by
    intro u hu
    obtain ⟨x, hx, hux⟩ := vTree_activeSub hu
    rcases inSubtree_comparable (hr_anc x hx) hux with h1 | h2
    · exact h1
    · rcases h2 with rfl | hlt
      · exact inSubtree_refl _ _
      · rcases hu with hSu | ⟨q1, q2, hq12, hp1, hp2, ⟨x1, hx1, hi1⟩, ⟨x2, hx2, hi2⟩⟩
        · have := inSubtree_depth_le (hr_anc u hSu)
          have := strictAncestor_depth_lt hlt
          omega
        · obtain ⟨qr, hqr, hqrr⟩ := strictAncestor_exists_child hlt
          have hx1_in : InSubtree F qr x1 := inSubtree_trans hqrr (hr_anc x1 hx1)
          have hx2_in : InSubtree F qr x2 := inSubtree_trans hqrr (hr_anc x2 hx2)
          by_cases h1 : q1 = qr
          · subst h1
            exact False.elim (children_subtrees_disjoint hqr hp2 hq12 hx2_in hi2)
          · exact False.elim (children_subtrees_disjoint hqr hp1 (Ne.symm h1) hx1_in hi1)
  have hr_none : vPar F S r = none := by
    cases h : vPar F S r with
    | none => rfl
    | some p =>
      obtain ⟨hpr, hVp, _⟩ := vPar_some h
      have h1 := inSubtree_depth_le (hr_all p hVp)
      have h2 := strictAncestor_depth_lt hpr
      omega
  refine ⟨r, hr_vtree, hr_none, hr_all, ?_⟩
  intro u hu hunone
  rcases hr_all u hu with rfl | hlt
  · rfl
  · exact False.elim (vPar_none hunone r hlt hr_vtree)

open Classical in
/-- Virtual edges `E(S)`: all `(p, v)` with `v ∈ VTree F S` and `vPar F S v = some p`. -/
noncomputable def vEdges {a : Nat} (F : ForestWitness a a) (S : VertexSet a) :
    List (Fin a × Fin a) :=
  ((List.finRange a).filter (fun v => decide (VTree F S v))).filterMap fun v =>
    match vPar F S v with
    | some p => some (p, v)
    | none => none

theorem mem_vEdges {a : Nat} {F : ForestWitness a a} {S : VertexSet a} {p v : Fin a} :
    (p, v) ∈ vEdges F S ↔ VTree F S v ∧ vPar F S v = some p := by
  classical
  unfold vEdges
  simp only [List.mem_filterMap, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨w, hVw, hmatch⟩
    cases hv : vPar F S w with
    | none => rw [hv] at hmatch; cases hmatch
    | some q =>
      rw [hv] at hmatch
      simp only [Option.some.injEq, Prod.mk.injEq] at hmatch
      obtain ⟨rfl, rfl⟩ := hmatch
      exact ⟨hVw, hv⟩
  · rintro ⟨hVv, hv⟩
    exact ⟨v, hVv, by rw [hv]⟩

theorem nodup_vEdges {a : Nat} (F : ForestWitness a a) (S : VertexSet a) :
    (vEdges F S).Nodup := by
  classical
  unfold vEdges
  have hnd : ((List.finRange a).filter (fun v => decide (VTree F S v))).Nodup :=
    (nodup_finRange a).filter _
  generalize ((List.finRange a).filter (fun v => decide (VTree F S v))) = l at hnd ⊢
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    simp only [List.filterMap_cons]
    cases hv : vPar F S x with
    | none => exact ih hxs
    | some p =>
      rw [List.nodup_cons]
      refine ⟨?_, ih hxs⟩
      intro hmem
      simp only [List.mem_filterMap] at hmem
      obtain ⟨y, hy, hm⟩ := hmem
      cases hvy : vPar F S y with
      | none => rw [hvy] at hm; cases hm
      | some q =>
        rw [hvy] at hm
        simp only [Option.some.injEq, Prod.mk.injEq] at hm
        exact hx (hm.2 ▸ hy)

/-- If `q` is an active child of `u ∈ VTree F S`, then `Sub(q)` contains a node `v ∈ VTree F S`
    with `vPar F S v = some u`. -/
theorem active_child_has_vChild {a : Nat} {F : ForestWitness a a} {S : VertexSet a}
    {u q : Fin a} (hu : VTree F S u) (hq : ParentStep F u q) (hact : ActiveSub F S q) :
    ∃ v : Fin a, VTree F S v ∧ InSubtree F q v ∧ vPar F S v = some u := by
  classical
  have hex : ∃ d, ∃ v : Fin a, F.depth v = d ∧ VTree F S v ∧ InSubtree F q v := by
    obtain ⟨x, hx, hqx⟩ := hact
    exact ⟨F.depth x, x, rfl, Or.inl hx, hqx⟩
  obtain ⟨d, ⟨v, hdv, hVv, hqv⟩, hmin⟩ := nat_least hex
  refine ⟨v, hVv, hqv, ?_⟩
  rw [vPar_eq_some_iff]
  have huv : StrictAncestor F u v := by
    rcases hqv with rfl | hs
    · exact StrictAncestor.parent hq
    · exact StrictAncestor.trans (StrictAncestor.parent hq) hs
  refine ⟨huv, hu, ?_⟩
  intro w huw hwv hVw
  obtain ⟨q', hq', hq'w⟩ := strictAncestor_exists_child huw
  have hq'v : InSubtree F q' v := inSubtree_trans hq'w (Or.inr hwv)
  have hqq' : q' = q :=
    Classical.byContradiction fun hne => children_subtrees_disjoint hq' hq hne hq'v hqv
  subst hqq'
  have hle := hmin (F.depth w) ⟨w, rfl, hVw, hq'w⟩
  have hlt := strictAncestor_depth_lt hwv
  omega

/-- Key cardinality bound: `setCard (VBrOnly F S) + 1 ≤ setCard S` for nonempty `S`. -/
theorem card_vBrOnly_add_one_le {a : Nat} (F : ForestWitness a a) (r0 : Fin a)
    (hru : ∀ v, F.parent v = none ↔ v = r0) {S : VertexSet a} (hne : ∃ u, S u) :
    setCard (VBrOnly F S) + 1 ≤ setCard S := by
  classical
  obtain ⟨r, hrV, hrNone, _, hrUniq⟩ := exists_unique_vRoot F r0 hru hne
  have hE_len : (vEdges F S).length + 1 = setCard (VTree F S) := by
    let l := (List.finRange a).filter (fun v => decide (VTree F S v))
    have hl_nd : l.Nodup := (nodup_finRange a).filter _
    have hr_mem : r ∈ l := by simp [l, hrV]
    have hE_eq : (vEdges F S).length = (l.filter (fun v => decide (v ≠ r))).length := by
      unfold vEdges
      change (l.filterMap _).length = _
      have hgen : ∀ xs : List (Fin a), (∀ x ∈ xs, VTree F S x) →
          (xs.filterMap (fun v => match vPar F S v with | some p => some (p, v) | none => none)).length =
          (xs.filter (fun v => decide (v ≠ r))).length := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons x tl ih =>
          simp only [List.filterMap_cons, List.filter_cons]
          have hxV := hxs x (List.mem_cons_self ..)
          have htl := ih (fun y hy => hxs y (List.mem_cons_of_mem x hy))
          cases hv : vPar F S x with
          | none =>
            have hxr : x = r := hrUniq x hxV hv
            simp [hxr, htl]
          | some p =>
            have hne' : x ≠ r := fun hxr => by rw [hxr, hrNone] at hv; cases hv
            simp [hne', htl]
      exact hgen l (fun x hx => by simp [l] at hx; exact hx)
    rw [hE_eq]
    have hsplit := length_filter_add_not l (fun v => decide (v ≠ r))
    have hcomp : (l.filter (fun v => !decide (v ≠ r))).length = 1 := by
      have hnd1 := hl_nd.filter (fun v => !decide (v ≠ r))
      have hnd2 : ([r] : List (Fin a)).Nodup := by simp
      have hiff : ∀ x, x ∈ l.filter (fun v => !decide (v ≠ r)) ↔ x ∈ ([r] : List (Fin a)) := by
        intro x
        simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
          Classical.not_not, List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hr_mem, h⟩⟩
      exact nodup_length_eq_of_mem_iff hnd1 hnd2 hiff
    change _ = setCard (VTree F S) at hsplit
    omega
  have hV_split : setCard (VTree F S) = setCard S + setCard (VBrOnly F S) := by
    unfold setCard
    have hgen : ∀ l : List (Fin a),
        (l.filter (fun v => decide (VTree F S v))).length =
        (l.filter (fun v => decide (S v))).length +
        (l.filter (fun v => decide (VBrOnly F S v))).length := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.filter_cons]
        by_cases hSx : S x
        · have hVx : VTree F S x := Or.inl hSx
          have hBx : ¬ VBrOnly F S x := fun h => h.2 hSx
          simp [hSx, hVx, hBx, ih]; omega
        · by_cases hIx : IsBranch F S x
          · have hVx : VTree F S x := Or.inr hIx
            have hBx : VBrOnly F S x := ⟨hIx, hSx⟩
            simp [hSx, hVx, hBx, ih]; omega
          · have hVx : ¬ VTree F S x := fun h => h.elim hSx hIx
            have hBx : ¬ VBrOnly F S x := fun h => hIx h.1
            simp [hSx, hVx, hBx, ih]
    exact hgen (List.finRange a)
  have h2Br_le : 2 * setCard (VBrOnly F S) ≤ (vEdges F S).length := by
    let brList := (List.finRange a).filter (fun u => decide (VBrOnly F S u))
    have hbr_nd : brList.Nodup := (nodup_finRange a).filter _
    have hge2 : ∀ u ∈ brList, 2 ≤ ((vEdges F S).filter (fun e => decide (e.1 = u))).length := by
      intro u hu
      simp only [brList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hu
      obtain ⟨⟨q1, q2, hq12, hp1, hp2, ha1, ha2⟩, _⟩ := hu
      have huV : VTree F S u := Or.inr ⟨q1, q2, hq12, hp1, hp2, ha1, ha2⟩
      obtain ⟨v1, hV1, hq1v1, hpar1⟩ := active_child_has_vChild huV hp1 ha1
      obtain ⟨v2, hV2, hq2v2, hpar2⟩ := active_child_has_vChild huV hp2 ha2
      have hv12 : v1 ≠ v2 := fun heq =>
        children_subtrees_disjoint hp1 hp2 hq12 hq1v1 (heq ▸ hq2v2)
      have he1 : (u, v1) ∈ (vEdges F S).filter (fun e => decide (e.1 = u)) := by
        simp [mem_vEdges.mpr ⟨hV1, hpar1⟩]
      have he2 : (u, v2) ∈ (vEdges F S).filter (fun e => decide (e.1 = u)) := by
        simp [mem_vEdges.mpr ⟨hV2, hpar2⟩]
      have hne : (u, v1) ≠ (u, v2) := fun h => hv12 (Prod.mk.inj h).2
      generalize ((vEdges F S).filter (fun e => decide (e.1 = u))) = es at he1 he2
      cases es with
      | nil => cases he1
      | cons a1 tl =>
        cases tl with
        | nil =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he1 he2
          exact False.elim (hne (he1.trans he2.symm))
        | cons a2 tl2 => simp
    have hsum_le : ∀ (us : List (Fin a)) (es : List (Fin a × Fin a)), us.Nodup →
        (us.map fun u => (es.filter (fun e => decide (e.1 = u))).length).sum ≤ es.length := by
      intro us es hus
      induction es with
      | nil =>
        have : ∀ l : List (Fin a), (l.map fun _ => 0).sum = 0 := by
          intro l; induction l with | nil => rfl | cons _ _ ih => simp [ih]
        simpa using Nat.le_of_eq (this us)
      | cons e tl ih =>
        have hstep : (us.map fun u => ((e :: tl).filter (fun x => decide (x.1 = u))).length).sum ≤
            (us.map fun u => (tl.filter (fun x => decide (x.1 = u))).length).sum + 1 := by
          clear ih
          induction us with
          | nil => simp
          | cons u rest ihu =>
            obtain ⟨hu_not, hrest⟩ := List.nodup_cons.mp hus
            simp only [List.map_cons, List.sum_cons, List.filter_cons]
            by_cases heu : e.1 = u
            · have h1 : (if decide (e.1 = u) then e :: tl.filter (fun x => decide (x.1 = u))
                  else tl.filter (fun x => decide (x.1 = u))).length =
                  (tl.filter (fun x => decide (x.1 = u))).length + 1 := by
                simp [heu]
              have hrest_eq : rest.map (fun w => (if decide (e.1 = w) then e :: tl.filter (fun x => decide (x.1 = w))
                  else tl.filter (fun x => decide (x.1 = w))).length) =
                  rest.map (fun w => (tl.filter (fun x => decide (x.1 = w))).length) := by
                apply List.map_congr_left
                intro w hw
                have hne : e.1 ≠ w := fun h => hu_not ((heu.symm.trans h) ▸ hw)
                simp [hne]
              rw [h1, hrest_eq]
              omega
            · have h1 : (if decide (e.1 = u) then e :: tl.filter (fun x => decide (x.1 = u))
                  else tl.filter (fun x => decide (x.1 = u))).length =
                  (tl.filter (fun x => decide (x.1 = u))).length := by
                simp [heu]
              rw [h1]
              have := ihu hrest
              have hfilt_eq : rest.map (fun w => ((e :: tl).filter (fun x => decide (x.1 = w))).length) =
                  rest.map (fun w => (if decide (e.1 = w) then e :: tl.filter (fun x => decide (x.1 = w))
                  else tl.filter (fun x => decide (x.1 = w))).length) := by
                apply List.map_congr_left
                intro w _; simp [List.filter_cons]
              rw [← hfilt_eq]
              omega
        exact Nat.le_trans hstep (Nat.add_le_add_right ih 1)
    have h2_mul : 2 * brList.length ≤
        (brList.map fun u => ((vEdges F S).filter (fun e => decide (e.1 = u))).length).sum := by
      have hgen2 : ∀ bs : List (Fin a),
          (∀ u ∈ bs, 2 ≤ ((vEdges F S).filter (fun e => decide (e.1 = u))).length) →
          2 * bs.length ≤ (bs.map fun u => ((vEdges F S).filter (fun e => decide (e.1 = u))).length).sum := by
        intro bs hbs
        induction bs with
        | nil => simp
        | cons u rest ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have hu := hbs u (List.mem_cons_self ..)
          have hr := ih (fun w hw => hbs w (List.mem_cons_of_mem u hw))
          omega
      exact hgen2 brList hge2
    exact Nat.le_trans h2_mul (hsum_le brList (vEdges F S) hbr_nd)
  omega

theorem vEdges_length_le {a : Nat} (F : ForestWitness a a) (r0 : Fin a)
    (hru : ∀ v, F.parent v = none ↔ v = r0) {S : VertexSet a} (hne : ∃ u, S u) :
    (vEdges F S).length ≤ 2 * setCard S - 2 := by
  classical
  have h1 := card_vBrOnly_add_one_le F r0 hru hne
  obtain ⟨r, hrV, hrNone, _, hrUniq⟩ := exists_unique_vRoot F r0 hru hne
  have hE_le : (vEdges F S).length + 1 ≤ setCard (VTree F S) := by
    let l := (List.finRange a).filter (fun v => decide (VTree F S v))
    have hr_mem : r ∈ l := by simp [l, hrV]
    have hE_eq : (vEdges F S).length = (l.filter (fun v => decide (v ≠ r))).length := by
      unfold vEdges
      change (l.filterMap _).length = _
      have hgen : ∀ xs : List (Fin a), (∀ x ∈ xs, VTree F S x) →
          (xs.filterMap (fun v => match vPar F S v with | some p => some (p, v) | none => none)).length =
          (xs.filter (fun v => decide (v ≠ r))).length := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons x tl ih =>
          simp only [List.filterMap_cons, List.filter_cons]
          have hxV := hxs x (List.mem_cons_self ..)
          have htl := ih (fun y hy => hxs y (List.mem_cons_of_mem x hy))
          cases hv : vPar F S x with
          | none => simp [hrUniq x hxV hv, htl]
          | some p =>
            have hne' : x ≠ r := fun hxr => by rw [hxr, hrNone] at hv; cases hv
            simp [hne', htl]
      exact hgen l (fun x hx => by simp [l] at hx; exact hx)
    rw [hE_eq]
    have hsplit := length_filter_add_not l (fun v => decide (v ≠ r))
    have hpos : 1 ≤ (l.filter (fun v => !decide (v ≠ r))).length := by
      have : r ∈ l.filter (fun v => !decide (v ≠ r)) := by simp [hr_mem]
      cases h : l.filter (fun v => !decide (v ≠ r)) with
      | nil => rw [h] at this; cases this
      | cons _ _ => simp
    change _ = setCard (VTree F S) at hsplit
    omega
  have hV_split : setCard (VTree F S) = setCard S + setCard (VBrOnly F S) := by
    unfold setCard
    have hgen : ∀ l : List (Fin a),
        (l.filter (fun v => decide (VTree F S v))).length =
        (l.filter (fun v => decide (S v))).length +
        (l.filter (fun v => decide (VBrOnly F S v))).length := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.filter_cons]
        by_cases hSx : S x
        · have hVx : VTree F S x := Or.inl hSx
          have hBx : ¬ VBrOnly F S x := fun h => h.2 hSx
          simp [hSx, hVx, hBx, ih]; omega
        · by_cases hIx : IsBranch F S x
          · have hVx : VTree F S x := Or.inr hIx
            have hBx : VBrOnly F S x := ⟨hIx, hSx⟩
            simp [hSx, hVx, hBx, ih]; omega
          · have hVx : ¬ VTree F S x := fun h => h.elim hSx hIx
            have hBx : ¬ VBrOnly F S x := fun h => hIx h.1
            simp [hSx, hVx, hBx, ih]
    exact hgen (List.finRange a)
  omega

end VirtualTree

/-! ## Section 3: Universal Region Cuts and Master Locator on Binary Tree Decompositions -/

section RegionCutsAndLocator

/-- Canonical home bag of a vertex `v` in tree decomposition `D`. -/
noncomputable def home {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (v : Fin n) : Fin a :=
  (D.vertex_covered v).choose

theorem home_mem {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (v : Fin n) :
    D.bags (home D v) v :=
  (D.vertex_covered v).choose_spec

/-- Along any path in a graph starting in `R` and ending in `¬ R`, there is an edge crossing
    from `R` to `¬ R`. -/
private theorem path_crosses_boundary {a : Nat} {T : Graph a} {R : Fin a → Prop}
    {k : Nat} {i j : Fin a} (hp : Within T k i j) (hi : R i) (hj : ¬ R j) :
    ∃ u v, T.adj u v ∧ R u ∧ ¬ R v := by
  induction k generalizing i with
  | zero =>
    change i = j at hp
    exact False.elim (hj (hp ▸ hi))
  | succ k ih =>
    rcases hp with hle | ⟨z, hiz, hzj⟩
    · exact ih hle hi
    · by_cases hz : R z
      · exact ih hzj hz
      · exact ⟨i, z, hiz, hi, hz⟩

/-- Universal cut constructor from a tree region `R`. -/
def regionCut {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G)
    (R : Fin a → Prop) : Cut G where
  left := fun x => ∃ i, R i ∧ D.bags i x
  right := fun x => ∃ j, ¬ R j ∧ D.bags j x
  edge := by
    intro x y hxy
    obtain ⟨m, hmx, hmy⟩ := D.edge_covered x y hxy
    by_cases hRm : R m
    · exact Or.inl ⟨⟨m, hRm, hmx⟩, ⟨m, hRm, hmy⟩⟩
    · exact Or.inr ⟨⟨m, hRm, hmx⟩, ⟨m, hRm, hmy⟩⟩

theorem regionCut_wall_sub {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G)
    (R : Fin a → Prop) (W : VertexSet n)
    (hbd : ∀ u v, (ParentStep D.forest u v ∨ ParentStep D.forest v u) →
      R u → ¬ R v → ∀ x, D.bags u x → D.bags v x → W x) :
    Subset (regionCut D R).wall W := by
  rintro x ⟨⟨i, hi, hxi⟩, ⟨j, hj, hxj⟩⟩
  obtain ⟨k, hk⟩ := D.occurrences_connected x i j hxi hxj
  obtain ⟨u, v, hadj, hRu, hRv⟩ := path_crosses_boundary hk hi hj
  exact hbd u v hadj.1 hRu hRv x hadj.2.1 hadj.2.2

/-- Single-bag cut: wall ⊆ `D.bags v`, left = `D.bags v`, right = `True`. -/
def singleBagCutVT {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (v : Fin a) : Cut G where
  left := D.bags v
  right := fun _ => True
  edge := fun _ _ _ => Or.inr ⟨trivial, trivial⟩

/-- Walk up from `v` while the parent has the exact same bag as `v`. -/
noncomputable def topSameBagAux {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (v : Fin a) : Nat → Fin a → Fin a
  | 0, u => u
  | fuel + 1, u =>
    match D.forest.parent u with
    | none => u
    | some p =>
      if Classical.propDecidable (D.bags p = D.bags v) |>.decide then
        topSameBagAux D v fuel p
      else u

noncomputable def topSameBag {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (v : Fin a) : Fin a :=
  topSameBagAux D v a v

theorem topSameBagAux_spec {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (v : Fin a) :
    ∀ (fuel : Nat) (u : Fin a), D.forest.depth u ≤ fuel → D.bags u = D.bags v →
      let r := topSameBagAux D v fuel u
      InSubtree D.forest r u ∧ D.bags r = D.bags v ∧
      ∀ p, D.forest.parent r = some p → D.bags p ≠ D.bags v := by
  intro fuel
  induction fuel with
  | zero =>
    intro u hdu hbu
    refine ⟨inSubtree_refl _ _, hbu, ?_⟩
    intro p hp
    have := D.forest.parent_depth p u hp
    omega
  | succ fuel ih =>
    intro u hdu hbu
    simp only [topSameBagAux]
    cases hp : D.forest.parent u with
    | none =>
      refine ⟨inSubtree_refl _ _, hbu, fun p h => by rw [hp] at h; cases h⟩
    | some p =>
      have hdp := D.forest.parent_depth p u hp
      by_cases hbp : D.bags p = D.bags v
      · simp only [hbp, decide_true, ↓reduceIte]
        obtain ⟨hsub, hbr, hpar⟩ := ih p (by omega) hbp
        exact ⟨inSubtree_trans hsub (inSubtree_of_parent hp), hbr, hpar⟩
      · simp only [hbp, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine ⟨inSubtree_refl _ _, hbu, ?_⟩
        intro q hq
        rw [hp] at hq
        injection hq with hEq
        exact hEq ▸ hbp

theorem topSameBag_spec {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (v : Fin a) :
    let r := topSameBag D v
    InSubtree D.forest r v ∧ D.bags r = D.bags v ∧
    ∀ p, D.forest.parent r = some p → D.bags p ≠ D.bags v :=
  topSameBagAux_spec D v a v (Nat.le_of_lt (D.forest.depth_lt v)) rfl

theorem topSameBag_below_ne {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {u v : Fin a}
    (huv : StrictAncestor D.forest u v) (hne : D.bags u ≠ D.bags v) :
    StrictAncestor D.forest u (topSameBag D v) := by
  suffices ∀ (fuel : Nat) (x : Fin a), D.forest.depth x ≤ fuel →
      StrictAncestor D.forest u x → D.bags x = D.bags v →
      StrictAncestor D.forest u (topSameBagAux D v fuel x) from
    this a v (Nat.le_of_lt (D.forest.depth_lt v)) huv rfl
  intro fuel
  induction fuel with
  | zero =>
    intro x hdx hux _
    have := strictAncestor_depth_lt hux
    omega
  | succ fuel ih =>
    intro x hdx hux hbx
    simp only [topSameBagAux]
    cases hp : D.forest.parent x with
    | none =>
      obtain ⟨q, hq, _⟩ := strictAncestor_exists_parent hux
      rw [hp] at hq; cases hq
    | some p =>
      have hdp := D.forest.parent_depth p x hp
      by_cases hbp : D.bags p = D.bags v
      · simp only [hbp, decide_true, ↓reduceIte]
        rcases strictAncestor_parent_cases hux hp with rfl | hlt
        · exact False.elim (hne hbp)
        · exact ih p (by omega) hlt hbp
      · simp only [hbp, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact hux

open Classical in
/-- Unique child of `u` on the path toward `v` when `StrictAncestor F u v`. -/
noncomputable def stepToward {a : Nat} (F : ForestWitness a a) (u v : Fin a) : Fin a :=
  if h : StrictAncestor F u v then (strictAncestor_exists_child h).choose else v

theorem stepToward_spec {a : Nat} {F : ForestWitness a a} {u v : Fin a}
    (h : StrictAncestor F u v) :
    ParentStep F u (stepToward F u v) ∧ InSubtree F (stepToward F u v) v := by
  classical
  simp only [stepToward, dif_pos h]
  exact (strictAncestor_exists_child h).choose_spec

theorem stepToward_unique {a : Nat} {F : ForestWitness a a} {u v q : Fin a}
    (h : StrictAncestor F u v) (hq : ParentStep F u q) (hqv : InSubtree F q v) :
    q = stepToward F u v := by
  obtain ⟨hp, hi⟩ := stepToward_spec h
  exact Classical.byContradiction fun hne => children_subtrees_disjoint hq hp hne hqv hi

open Classical in
/-- Deepest node `pHi'` on `[pHi, pLo]` with `D.bags pHi' = D.bags pHi`. -/
noncomputable def botSameBag {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (pHi pLo : Fin a) : Fin a :=
  if h : InSubtree D.forest pHi pLo then
    let P : Nat → Prop := fun d =>
      ∃ u : Fin a, D.forest.depth u = a - d ∧ InSubtree D.forest pHi u ∧
        InSubtree D.forest u pLo ∧ D.bags u = D.bags pHi
    have hex : ∃ d, P d := ⟨a - D.forest.depth pHi, pHi,
      by have := D.forest.depth_lt pHi; omega, inSubtree_refl _ _, h, rfl⟩
    (nat_least hex).choose_spec.1.choose
  else pHi

theorem botSameBag_spec {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {pHi pLo : Fin a}
    (h : StrictAncestor D.forest pHi pLo) (hne : D.bags pHi ≠ D.bags pLo) :
    let pHi' := botSameBag D pHi pLo
    InSubtree D.forest pHi pHi' ∧ StrictAncestor D.forest pHi' pLo ∧
    D.bags pHi' = D.bags pHi ∧
    D.bags (stepToward D.forest pHi' pLo) ≠ D.bags pHi' := by
  classical
  have hi : InSubtree D.forest pHi pLo := Or.inr h
  let P : Nat → Prop := fun d =>
    ∃ u : Fin a, D.forest.depth u = a - d ∧ InSubtree D.forest pHi u ∧
      InSubtree D.forest u pLo ∧ D.bags u = D.bags pHi
  have hex : ∃ d, P d := ⟨a - D.forest.depth pHi, pHi,
    by have := D.forest.depth_lt pHi; omega, inSubtree_refl _ _, hi, rfl⟩
  have hdef : botSameBag D pHi pLo = (nat_least hex).choose_spec.1.choose := by
    unfold botSameBag; rw [dif_pos hi]
  let pHi' := botSameBag D pHi pLo
  have hspec := (nat_least hex).choose_spec.1.choose_spec
  have hmin := (nat_least hex).choose_spec.2
  rw [← hdef] at hspec
  obtain ⟨hdep, h1, h2, hbag⟩ := hspec
  have hstrict : StrictAncestor D.forest pHi' pLo := by
    rcases h2 with heq | hs
    · exact False.elim (hne (by rw [← hbag, heq]))
    · exact hs
  refine ⟨h1, hstrict, hbag, ?_⟩
  intro hqeq
  obtain ⟨hpq, hqlo⟩ := stepToward_spec hstrict
  have hqdep := D.forest.parent_depth pHi' (stepToward D.forest pHi' pLo) hpq
  have hlt1 := D.forest.depth_lt (stepToward D.forest pHi' pLo)
  have hlt2 := D.forest.depth_lt pHi'
  have hle := hmin (a - D.forest.depth (stepToward D.forest pHi' pLo))
    ⟨stepToward D.forest pHi' pLo, by omega,
     inSubtree_trans h1 (inSubtree_of_parent hpq), hqlo, hqeq.trans hbag⟩
  have hdep_eq : D.forest.depth pHi' = a - (nat_least hex).choose := hdep
  omega

/-- The 6 cut specifications on a binary tree decomposition. -/
inductive VTCutSpec (a : Nat) where
  | bag (v : Fin a)
  | aboveRoot (r : Fin a)
  | child (v q : Fin a)
  | copyAbove (v : Fin a)
  | copyBelow (pHi pLo : Fin a)
  | bridge (pHi pLo : Fin a)
  deriving DecidableEq

open Classical in
/-- Evaluate a `VTCutSpec` into a `Cut G`. -/
noncomputable def evalVTCut {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) : VTCutSpec a → Cut G
  | .bag v => singleBagCutVT D v
  | .aboveRoot r => regionCut D (fun i => ¬ InSubtree D.forest r i)
  | .child v q =>
    if ParentStep D.forest v q then regionCut D (fun i => InSubtree D.forest q i)
    else singleBagCutVT D v
  | .copyAbove v =>
    regionCut D (fun i => InSubtree D.forest (topSameBag D v) i ∧ ¬ InSubtree D.forest v i)
  | .copyBelow pHi pLo =>
    if StrictAncestor D.forest pHi pLo then
      let qHi := stepToward D.forest pHi pLo
      if D.bags pHi ≠ D.bags pLo then
        let pHi' := botSameBag D pHi pLo
        let qHi' := stepToward D.forest pHi' pLo
        regionCut D (fun i => InSubtree D.forest qHi i ∧ ¬ InSubtree D.forest qHi' i)
      else
        regionCut D (fun i => InSubtree D.forest qHi i ∧ ¬ InSubtree D.forest pLo i)
    else singleBagCutVT D pHi
  | .bridge pHi pLo =>
    if StrictAncestor D.forest pHi pLo then
      if D.bags pHi ≠ D.bags pLo then
        let pHi' := botSameBag D pHi pLo
        let qHi' := stepToward D.forest pHi' pLo
        let pLo' := topSameBag D pLo
        regionCut D (fun i => InSubtree D.forest qHi' i ∧ ¬ InSubtree D.forest pLo' i)
      else singleBagCutVT D pHi
    else singleBagCutVT D pHi

theorem evalVTCut_wall_le_t_plus_1 {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (sp : VTCutSpec a)
    (hnb : ∀ pHi pLo, sp ≠ .bridge pHi pLo) :
    setCard (evalVTCut D sp).wall ≤ t + 1 := by
  classical
  cases sp with
  | bag v =>
    exact Nat.le_trans (setCard_mono (fun _ h => h.1)) (D.width_bound v)
  | aboveRoot r =>
    have hsub := regionCut_wall_sub D (fun i => ¬ InSubtree D.forest r i) (D.bags r) (by
      intro u v hadj hRu hRv x _ hvx
      have hv_in : InSubtree D.forest r v := Classical.byContradiction hRv
      rcases hadj with hp | hp
      · rcases hv_in with rfl | hs
        · exact hvx
        · exact False.elim (hRu (strictAncestor_parent_cases hs hp))
      · exact False.elim (hRu (inSubtree_trans hv_in (inSubtree_of_parent hp))))
    exact Nat.le_trans (setCard_mono hsub) (D.width_bound r)
  | child v q =>
    dsimp [evalVTCut]
    by_cases hq : ParentStep D.forest v q
    · rw [if_pos hq]
      have hsub := regionCut_wall_sub D (fun i => InSubtree D.forest q i) (D.bags v) (by
        intro u w hadj hRu hRw x _ hwx
        rcases hadj with hp | hp
        · exact False.elim (hRw (inSubtree_trans hRu (inSubtree_of_parent hp)))
        · rcases hRu with rfl | hs
          · change D.forest.parent q = some w at hp
            change D.forest.parent q = some v at hq
            rw [hq] at hp; injection hp with heq; subst heq; exact hwx
          · exact False.elim (hRw (strictAncestor_parent_cases hs hp)))
      exact Nat.le_trans (setCard_mono hsub) (D.width_bound v)
    · rw [if_neg hq]
      exact Nat.le_trans (setCard_mono (fun _ h => h.1)) (D.width_bound v)
  | copyAbove v =>
    let v' := topSameBag D v
    have hv' := topSameBag_spec D v
    have hsub := regionCut_wall_sub D
      (fun i => InSubtree D.forest v' i ∧ ¬ InSubtree D.forest v i) (D.bags v) (by
      intro u w hadj hRu hRw x hux hwx
      rcases hadj with hp | hp
      · have hwv' : InSubtree D.forest v' w := inSubtree_trans hRu.1 (inSubtree_of_parent hp)
        have hwv : InSubtree D.forest v w := Classical.byContradiction fun hn => hRw ⟨hwv', hn⟩
        rcases hwv with rfl | hs
        · exact hwx
        · exact False.elim (hRu.2 (strictAncestor_parent_cases hs hp))
      · rcases hRu.1 with rfl | hs
        · rw [hv'.2.1] at hux; exact hux
        · have hwv' : InSubtree D.forest v' w := strictAncestor_parent_cases hs hp
          have hwnv : ¬ InSubtree D.forest v w := fun h => hRu.2 (inSubtree_trans h (inSubtree_of_parent hp))
          exact False.elim (hRw ⟨hwv', hwnv⟩))
    exact Nat.le_trans (setCard_mono hsub) (D.width_bound v)
  | copyBelow pHi pLo =>
    dsimp [evalVTCut]
    by_cases h : StrictAncestor D.forest pHi pLo
    · rw [if_pos h]
      by_cases hne : D.bags pHi ≠ D.bags pLo
      · rw [if_pos hne]
        have hqHi := stepToward_spec h
        have hb := botSameBag_spec D h hne
        have hqHi' := stepToward_spec hb.2.1
        have hsub := regionCut_wall_sub D
          (fun i => InSubtree D.forest (stepToward D.forest pHi pLo) i ∧
            ¬ InSubtree D.forest (stepToward D.forest (botSameBag D pHi pLo) pLo) i)
          (D.bags pHi) (by
          intro u w hadj hRu hRw x hux hwx
          rcases hadj with hp | hp
          · have hw1 := inSubtree_trans hRu.1 (inSubtree_of_parent hp)
            have hw2 := Classical.byContradiction fun hn => hRw ⟨hw1, hn⟩
            rcases hw2 with rfl | hs
            · change D.forest.parent _ = some u at hp
              have hpar' : D.forest.parent _ = some (botSameBag D pHi pLo) := hqHi'.1
              rw [hpar'] at hp; injection hp with heq; subst heq
              rw [hb.2.2.1] at hux; exact hux
            · exact False.elim (hRu.2 (strictAncestor_parent_cases hs hp))
          · rcases hRu.1 with rfl | hs
            · change D.forest.parent _ = some w at hp
              have hpar : D.forest.parent _ = some pHi := hqHi.1
              rw [hpar] at hp; injection hp with heq; subst heq; exact hwx
            · have hw1 := strictAncestor_parent_cases hs hp
              have hw2 : ¬ InSubtree D.forest (stepToward D.forest (botSameBag D pHi pLo) pLo) w :=
                fun h' => hRu.2 (inSubtree_trans h' (inSubtree_of_parent hp))
              exact False.elim (hRw ⟨hw1, hw2⟩))
        exact Nat.le_trans (setCard_mono hsub) (D.width_bound pHi)
      · rw [if_neg hne]
        have heq_bags : D.bags pHi = D.bags pLo := Classical.byContradiction hne
        have hqHi := stepToward_spec h
        have hsub := regionCut_wall_sub D
          (fun i => InSubtree D.forest (stepToward D.forest pHi pLo) i ∧
            ¬ InSubtree D.forest pLo i) (D.bags pHi) (by
          intro u w hadj hRu hRw x _ hwx
          rcases hadj with hp | hp
          · have hw1 := inSubtree_trans hRu.1 (inSubtree_of_parent hp)
            have hw2 := Classical.byContradiction fun hn => hRw ⟨hw1, hn⟩
            rcases hw2 with rfl | hs
            · rw [heq_bags]; exact hwx
            · exact False.elim (hRu.2 (strictAncestor_parent_cases hs hp))
          · rcases hRu.1 with rfl | hs
            · change D.forest.parent _ = some w at hp
              have hpar : D.forest.parent _ = some pHi := hqHi.1
              rw [hpar] at hp; injection hp with heq; subst heq; exact hwx
            · have hw1 := strictAncestor_parent_cases hs hp
              have hw2 : ¬ InSubtree D.forest pLo w :=
                fun h' => hRu.2 (inSubtree_trans h' (inSubtree_of_parent hp))
              exact False.elim (hRw ⟨hw1, hw2⟩))
        exact Nat.le_trans (setCard_mono hsub) (D.width_bound pHi)
    · rw [if_neg h]
      exact Nat.le_trans (setCard_mono (fun _ h => h.1)) (D.width_bound pHi)
  | bridge pHi pLo => exact False.elim (hnb pHi pLo rfl)

theorem evalVTCut_bridge_wall_le_2t {n t a : Nat} {G : Graph n}
    (ht : 1 ≤ t) (D : TreeDecomposition n t a G) (pHi pLo : Fin a) :
    setCard (evalVTCut D (.bridge pHi pLo)).wall ≤ 2 * t := by
  classical
  dsimp [evalVTCut]
  by_cases h : StrictAncestor D.forest pHi pLo
  · rw [if_pos h]
    by_cases hne : D.bags pHi ≠ D.bags pLo
    · rw [if_pos hne]
      have hb := botSameBag_spec D h hne
      have ht_top := topSameBag_spec D pLo
      have hpLo'_strict : StrictAncestor D.forest (botSameBag D pHi pLo) (topSameBag D pLo) :=
        topSameBag_below_ne D hb.2.1 (hb.2.2.1.symm ▸ hne)
      let pHi' := botSameBag D pHi pLo
      let qHi' := stepToward D.forest pHi' pLo
      let pLo' := topSameBag D pLo
      let qLo' := (strictAncestor_exists_parent hpLo'_strict).choose
      have hqHi' := stepToward_spec hb.2.1
      have hqLo'_par : D.forest.parent pLo' = some qLo' :=
        (strictAncestor_exists_parent hpLo'_strict).choose_spec.1
      let W : VertexSet n := fun x =>
        (D.bags pHi' x ∧ D.bags qHi' x) ∨ (D.bags pLo' x ∧ D.bags qLo' x)
      have hsub := regionCut_wall_sub D
        (fun i => InSubtree D.forest qHi' i ∧ ¬ InSubtree D.forest pLo' i) W (by
        intro u w hadj hRu hRw x hux hwx
        rcases hadj with hp | hp
        · have hw1 := inSubtree_trans hRu.1 (inSubtree_of_parent hp)
          have hw2 := Classical.byContradiction fun hn => hRw ⟨hw1, hn⟩
          rcases hw2 with rfl | hs
          · change D.forest.parent pLo' = some u at hp
            rw [hqLo'_par] at hp; injection hp with heq; subst heq
            exact Or.inr ⟨hwx, hux⟩
          · exact False.elim (hRu.2 (strictAncestor_parent_cases hs hp))
        · rcases hRu.1 with rfl | hs
          · change D.forest.parent qHi' = some w at hp
            have hpar' : D.forest.parent qHi' = some pHi' := hqHi'.1
            rw [hpar'] at hp; injection hp with heq; subst heq
            exact Or.inl ⟨hwx, hux⟩
          · have hw1 := strictAncestor_parent_cases hs hp
            have hw2 : ¬ InSubtree D.forest pLo' w :=
              fun h' => hRu.2 (inSubtree_trans h' (inSubtree_of_parent hp))
            exact False.elim (hRw ⟨hw1, hw2⟩))
      have hne1 : D.bags pHi' ≠ D.bags qHi' := Ne.symm hb.2.2.2
      have hne2 : D.bags pLo' ≠ D.bags qLo' := by
        rw [ht_top.2.1]; exact Ne.symm (ht_top.2.2 _ hqLo'_par)
      have hc1 := setCard_inter_le_of_ne (D.width_bound pHi') (D.width_bound qHi') hne1
      have hc2 := setCard_inter_le_of_ne (D.width_bound pLo') (D.width_bound qLo') hne2
      have hunion : setCard (regionCut D (fun i => InSubtree D.forest qHi' i ∧ ¬ InSubtree D.forest pLo' i)).wall ≤
          setCard (fun x => D.bags pHi' x ∧ D.bags qHi' x) +
          setCard (fun x => D.bags pLo' x ∧ D.bags qLo' x) :=
        setCard_union_le hsub
      dsimp only [pHi', qHi', pLo'] at hunion hc1 hc2
      omega
    · rw [if_neg hne]
      have h1 : setCard (singleBagCutVT D pHi).wall ≤ setCard (D.bags pHi) :=
        setCard_mono (fun _ h => h.1)
      have h2 := D.width_bound pHi
      omega
  · rw [if_neg h]
    have h1 : setCard (singleBagCutVT D pHi).wall ≤ setCard (D.bags pHi) :=
      setCard_mono (fun _ h => h.1)
    have h2 := D.width_bound pHi
    omega

/-- Master locator theorem: for any binary tree decomposition `D`, nonempty `S : VertexSet a`,
    and any center bag `b_c : Fin a`, one of 6 localized cut cases holds separating `b_c` from `S`. -/
theorem locate_vt {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (hbin : IsBinary D.forest)
    {S : VertexSet a} (hne : ∃ u, S u) (b_c : Fin a) :
    (VTree D.forest S b_c ∧
      (evalVTCut D (.bag b_c)).left = D.bags b_c ∧
      ∀ y, (evalVTCut D (.bag b_c)).right y) ∨
    (∃ rS, VTree D.forest S rS ∧ vPar D.forest S rS = none ∧
      (∀ x, D.bags b_c x → (evalVTCut D (.aboveRoot rS)).left x) ∧
      (∀ u, S u → ∀ y, D.bags u y → (evalVTCut D (.aboveRoot rS)).right y)) ∨
    (∃ v q, S v ∧ ParentStep D.forest v q ∧ ¬ ActiveSub D.forest S q ∧
      (∀ x, D.bags b_c x → (evalVTCut D (.child v q)).left x) ∧
      (∀ u, S u → ∀ y, D.bags u y → (evalVTCut D (.child v q)).right y)) ∨
    (∃ pLo, VTree D.forest S pLo ∧ vPar D.forest S pLo ≠ none ∧
      (∀ x, D.bags b_c x → (evalVTCut D (.copyAbove pLo)).left x) ∧
      (∀ u, S u → ∀ y, D.bags u y → (evalVTCut D (.copyAbove pLo)).right y)) ∨
    (∃ pHi pLo, (pHi, pLo) ∈ vEdges D.forest S ∧
      (∀ x, D.bags b_c x → (evalVTCut D (.copyBelow pHi pLo)).left x) ∧
      (∀ u, S u → ∀ y, D.bags u y → (evalVTCut D (.copyBelow pHi pLo)).right y)) ∨
    (∃ pHi pLo, (pHi, pLo) ∈ vEdges D.forest S ∧
      (∀ x, D.bags b_c x → (evalVTCut D (.bridge pHi pLo)).left x) ∧
      (∀ u, S u → ∀ y, D.bags u y → (evalVTCut D (.bridge pHi pLo)).right y)) := by
  classical
  obtain ⟨rS, hrS_V, hrS_none, hrS_all, _⟩ := exists_unique_vRoot D.forest D.root D.root_unique hne
  by_cases hbcV : VTree D.forest S b_c
  · exact Or.inl ⟨hbcV, rfl, fun _ => trivial⟩
  by_cases hsubR : InSubtree D.forest rS b_c
  · have hrS_strict : StrictAncestor D.forest rS b_c := by
      rcases hsubR with rfl | hs
      · exact False.elim (hbcV hrS_V)
      · exact hs
    cases hp : vPar D.forest S b_c with
    | none => exact False.elim (vPar_none hp rS hrS_strict hrS_V)
    | some pHi =>
      obtain ⟨hpHi_bc, hpHi_V, hpHi_no⟩ := vPar_some hp
      let qHi := stepToward D.forest pHi b_c
      obtain ⟨hqHi_par, hqHi_bc⟩ := stepToward_spec hpHi_bc
      by_cases hqHi_act : ActiveSub D.forest S qHi
      · obtain ⟨pLo, hpLo_V, hqHi_pLo, hpLo_par⟩ := active_child_has_vChild hpHi_V hqHi_par hqHi_act
        have hedge : (pHi, pLo) ∈ vEdges D.forest S := mem_vEdges.mpr ⟨hpLo_V, hpLo_par⟩
        have hpHi_pLo : StrictAncestor D.forest pHi pLo := (vPar_some hpLo_par).1
        have hstep_eq : stepToward D.forest pHi pLo = qHi :=
          (stepToward_unique hpHi_pLo hqHi_par hqHi_pLo).symm
        have hbc_not_pLo : ¬ InSubtree D.forest pLo b_c := by
          intro h
          rcases h with rfl | hs
          · exact hbcV hpLo_V
          · exact hpHi_no pLo hpHi_pLo hs hpLo_V
        have hCint_disj : ∀ u, S u → ¬ (InSubtree D.forest qHi u ∧ ¬ InSubtree D.forest pLo u) := by
          intro u hSu ⟨hqu, hnpLo⟩
          have hnot_u_pLo : ¬ InSubtree D.forest u pLo := by
            intro hup
            rcases hup with rfl | hs
            · exact hnpLo (inSubtree_refl _ _)
            · have hpHi_u : StrictAncestor D.forest pHi u := by
                rcases hqu with rfl | hsu
                · exact StrictAncestor.parent hqHi_par
                · exact StrictAncestor.trans (StrictAncestor.parent hqHi_par) hsu
              exact (vPar_some hpLo_par).2.2 u hpHi_u hs (Or.inl hSu)
          let P : Nat → Prop := fun d =>
            ∃ l : Fin a, D.forest.depth l = a - d ∧ InSubtree D.forest l u ∧ InSubtree D.forest l pLo
          have hexP : ∃ d, P d := ⟨a - D.forest.depth qHi, qHi,
            by have := D.forest.depth_lt qHi; omega, hqu, hqHi_pLo⟩
          obtain ⟨d, ⟨l, hdl, hlu, hlpLo⟩, hmin⟩ := nat_least hexP
          have hlu_s : StrictAncestor D.forest l u := by
            rcases hlu with rfl | hs
            · exact False.elim (hnot_u_pLo hlpLo)
            · exact hs
          have hlpLo_s : StrictAncestor D.forest l pLo := by
            rcases hlpLo with rfl | hs
            · exact False.elim (hnpLo hlu)
            · exact hs
          obtain ⟨ql1, hql1_par, hql1_u⟩ := strictAncestor_exists_child hlu_s
          obtain ⟨ql2, hql2_par, hql2_pLo⟩ := strictAncestor_exists_child hlpLo_s
          have hql12 : ql1 ≠ ql2 := by
            intro heq
            subst heq
            have hdep_q := D.forest.parent_depth l ql1 hql1_par
            have hlt1 := D.forest.depth_lt ql1
            have hlt2 := D.forest.depth_lt l
            have hle := hmin (a - D.forest.depth ql1) ⟨ql1, by omega, hql1_u, hql2_pLo⟩
            omega
          have hl_br : IsBranch D.forest S l :=
            ⟨ql1, ql2, hql12, hql1_par, hql2_par, ⟨u, hSu, hql1_u⟩,
             let ⟨x2, hx2, hx2p⟩ := vTree_activeSub hpLo_V
             ⟨x2, hx2, inSubtree_trans hql2_pLo hx2p⟩⟩
          have hqHi_l : InSubtree D.forest qHi l := by
            rcases inSubtree_comparable hqu hlu with h1 | h2
            · exact h1
            · rcases h2 with rfl | hs
              · exact inSubtree_refl _ _
              · have hlt1 := D.forest.depth_lt qHi
                have hlt2 := D.forest.depth_lt l
                have hd := strictAncestor_depth_lt hs
                have hle := hmin (a - D.forest.depth qHi) ⟨qHi, by omega, hqu, hqHi_pLo⟩
                omega
          have hpHi_l : StrictAncestor D.forest pHi l := by
            rcases hqHi_l with rfl | hs
            · exact StrictAncestor.parent hqHi_par
            · exact StrictAncestor.trans (StrictAncestor.parent hqHi_par) hs
          exact (vPar_some hpLo_par).2.2 l hpHi_l hlpLo_s (Or.inr hl_br)
        by_cases hbeq : D.bags pHi = D.bags pLo
        · right; right; right; right; left
          refine ⟨pHi, pLo, hedge, ?_, ?_⟩
          · intro x hx
            dsimp [evalVTCut]
            rw [if_pos hpHi_pLo, if_neg (Classical.not_not.mpr hbeq)]
            exact ⟨b_c, ⟨hstep_eq ▸ hqHi_bc, hbc_not_pLo⟩, hx⟩
          · intro u hSu y hy
            dsimp [evalVTCut]
            rw [if_pos hpHi_pLo, if_neg (Classical.not_not.mpr hbeq)]
            exact ⟨u, by rw [hstep_eq]; exact hCint_disj u hSu, hy⟩
        · let pHi' := botSameBag D pHi pLo
          let qHi' := stepToward D.forest pHi' pLo
          let pLo' := topSameBag D pLo
          have hb := botSameBag_spec D hpHi_pLo hbeq
          have hqHi' := stepToward_spec hb.2.1
          have htLo := topSameBag_spec D pLo
          have hpHi'_pLo' : StrictAncestor D.forest pHi' pLo' :=
            topSameBag_below_ne D hb.2.1 (hb.2.2.1.symm ▸ hbeq)
          have hqHi'_pLo' : InSubtree D.forest qHi' pLo' := by
            obtain ⟨q', hq'_par, hq'_pLo'⟩ := strictAncestor_exists_child hpHi'_pLo'
            have hq'_pLo : InSubtree D.forest q' pLo := inSubtree_trans hq'_pLo' htLo.1
            have : q' = qHi' := stepToward_unique hb.2.1 hq'_par hq'_pLo
            exact this ▸ hq'_pLo'
          have hqHi_qHi' : InSubtree D.forest qHi qHi' := by
            have hpHi_qHi' : StrictAncestor D.forest pHi qHi' := by
              rcases hb.1 with heq | hs
              · exact heq ▸ StrictAncestor.parent hqHi'.1
              · exact StrictAncestor.trans hs (StrictAncestor.parent hqHi'.1)
            obtain ⟨q', hq'_par, hq'_qHi'⟩ := strictAncestor_exists_child hpHi_qHi'
            have hq'_pLo : InSubtree D.forest q' pLo := inSubtree_trans hq'_qHi' hqHi'.2
            have : q' = qHi := (stepToward_unique hpHi_pLo hq'_par hq'_pLo).trans hstep_eq
            exact this ▸ hq'_qHi'
          by_cases hbc_qHi' : InSubtree D.forest qHi' b_c
          · by_cases hbc_pLo' : InSubtree D.forest pLo' b_c
            · right; right; right; left
              refine ⟨pLo, hpLo_V, by rw [hpLo_par]; simp, ?_, ?_⟩
              · intro x hx
                dsimp [evalVTCut]
                exact ⟨b_c, ⟨hbc_pLo', hbc_not_pLo⟩, hx⟩
              · intro u hSu y hy
                dsimp [evalVTCut]
                refine ⟨u, ?_, hy⟩
                intro ⟨h1, h2⟩
                exact hCint_disj u hSu ⟨inSubtree_trans hqHi_qHi' (inSubtree_trans hqHi'_pLo' h1), h2⟩
            · right; right; right; right; right
              refine ⟨pHi, pLo, hedge, ?_, ?_⟩
              · intro x hx
                dsimp [evalVTCut]
                rw [if_pos hpHi_pLo, if_pos hbeq]
                exact ⟨b_c, ⟨hbc_qHi', hbc_pLo'⟩, hx⟩
              · intro u hSu y hy
                dsimp [evalVTCut]
                rw [if_pos hpHi_pLo, if_pos hbeq]
                refine ⟨u, ?_, hy⟩
                intro ⟨h1, h2⟩
                exact hCint_disj u hSu
                  ⟨inSubtree_trans hqHi_qHi' h1, fun hp => h2 (inSubtree_trans htLo.1 hp)⟩
          · right; right; right; right; left
            refine ⟨pHi, pLo, hedge, ?_, ?_⟩
            · intro x hx
              dsimp [evalVTCut]
              rw [if_pos hpHi_pLo, if_pos hbeq]
              exact ⟨b_c, ⟨hstep_eq ▸ hqHi_bc, hbc_qHi'⟩, hx⟩
            · intro u hSu y hy
              dsimp [evalVTCut]
              rw [if_pos hpHi_pLo, if_pos hbeq]
              refine ⟨u, ?_, hy⟩
              intro ⟨h1, h2⟩
              exact hCint_disj u hSu
                ⟨hstep_eq ▸ h1, fun hp => h2 (inSubtree_trans hqHi'_pLo' (inSubtree_trans htLo.1 hp))⟩
      · have hpHi_S : S pHi := by
          rcases hpHi_V with hS | ⟨q1, q2, hq12, hp1, hp2, ha1, ha2⟩
          · exact hS
          · have hne1 : qHi ≠ q1 := fun heq => hqHi_act (heq ▸ ha1)
            have hne2 : qHi ≠ q2 := fun heq => hqHi_act (heq ▸ ha2)
            have hlen3 : 3 ≤ (childrenList D.forest pHi).length := by
              have hnd1 : ([qHi, q1, q2] : List (Fin a)).Nodup := by simp [hne1, hne2, hq12]
              have hsub : ∀ z, z ∈ ([qHi, q1, q2] : List (Fin a)) → z ∈ childrenList D.forest pHi := by
                intro z hz
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
                rcases hz with rfl | rfl | rfl
                · exact mem_childrenList.mpr hqHi_par
                · exact mem_childrenList.mpr hp1
                · exact mem_childrenList.mpr hp2
              exact nodup_length_le_of_subset hnd1 hsub
            have hle2 := hbin pHi
            omega
        right; right; left
        refine ⟨pHi, qHi, hpHi_S, hqHi_par, hqHi_act, ?_, ?_⟩
        · intro x hx
          dsimp [evalVTCut]
          rw [if_pos hqHi_par]
          exact ⟨b_c, hqHi_bc, hx⟩
        · intro u hSu y hy
          dsimp [evalVTCut]
          rw [if_pos hqHi_par]
          exact ⟨u, fun h => hqHi_act ⟨u, hSu, h⟩, hy⟩
  · right; left
    refine ⟨rS, hrS_V, hrS_none, ?_, ?_⟩
    · intro x hx
      dsimp [evalVTCut]
      exact ⟨b_c, hsubR, hx⟩
    · intro u hSu y hy
      dsimp [evalVTCut]
      exact ⟨u, Classical.not_not.mpr (hrS_all u (Or.inl hSu)), hy⟩

end RegionCutsAndLocator

/-! ## Section 4: Local Anchor Candidate Slots, Linear Sum Bound, and `buildCandsVT` -/

section LocalAnchorsAndCands

/-- Capped inner-`jOut` bound: sums over `jOut ∈ [0, min rPos jMax]` with `1 ≤ p - jOut ≤ cap`. -/
def innerJCap (cap p rPos jMax : Nat) : Nat :=
  sumUpTo (min rPos jMax + 1) fun jOut =>
    if 1 ≤ p - jOut ∧ p - jOut ≤ cap then
      fastBinom rPos jOut * fastBalProd cap (p - jOut)
    else 0

private theorem fastBinom_mono_left {n1 n2 k : Nat} (h : n1 ≤ n2) :
    fastBinom n1 k ≤ fastBinom n2 k := by
  rw [← binom_eq_fastBinom, ← binom_eq_fastBinom]
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    cases k with
    | zero => simp [binom]
    | succ k' =>
      dsimp [binom]
      omega

private theorem sumUpTo_mono_n {n1 n2 : Nat} (h : n1 ≤ n2) (f : Nat → Nat) :
    sumUpTo n1 f ≤ sumUpTo n2 f := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih => simp [sumUpTo]; omega

private theorem innerJCap_mono {cap p r1 r2 j1 j2 : Nat} (hr : r1 ≤ r2) (hj : j1 ≤ j2) :
    innerJCap cap p r1 j1 ≤ innerJCap cap p r2 j2 := by
  unfold innerJCap
  have hmin : min r1 j1 + 1 ≤ min r2 j2 + 1 := by omega
  refine Nat.le_trans ?_ (sumUpTo_mono_n hmin _)
  apply sumUpTo_le_sumUpTo
  intro jOut _
  split
  · exact Nat.mul_le_mul_right _ (fastBinom_mono_left hr)
  · exact Nat.zero_le _

/-- Ceiling division `⌈a / b⌉` for `b ≥ 1`. -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

private theorem le_mul_ceilDiv (a b : Nat) (hb : 1 ≤ b) : a ≤ b * ceilDiv a b := by
  unfold ceilDiv
  have hdm := Nat.div_add_mod (a + b - 1) b
  have hmod := Nat.mod_lt (a + b - 1) (by omega : 0 < b)
  omega

/-- Maximum secant slope `max_{1 ≤ r ≤ maxR} ⌈(f r - f 0) / r⌉`. -/
def linSlope (f : Nat → Nat) (maxR : Nat) : Nat :=
  maxUpTo (maxR + 1) (fun r => if r = 0 then 0 else ceilDiv (f r - f 0) r) 0

/-- Linear upper bound on `∑_{i=1}^N f(r_i)` given `r_i ≤ maxR` and `∑ r_i ≤ S`. -/
def linBound (N maxR S : Nat) (f : Nat → Nat) : Nat :=
  N * f 0 + min (N * maxR) S * linSlope f maxR

private theorem apply_le_linSlope (f : Nat → Nat) (maxR r : Nat) (hr : r ≤ maxR) :
    f r ≤ f 0 + r * linSlope f maxR := by
  by_cases hr0 : r = 0
  · subst hr0; simp
  · have hpos : 1 ≤ r := by omega
    have hceil : f r - f 0 ≤ r * ceilDiv (f r - f 0) r := le_mul_ceilDiv (f r - f 0) r hpos
    have hle : ceilDiv (f r - f 0) r ≤ linSlope f maxR := by
      have h1 := (le_maxUpTo (maxR + 1)
        (fun k => if k = 0 then 0 else ceilDiv (f k - f 0) k) 0).2 r (by omega)
      simpa [hr0] using h1
    have hmul := Nat.mul_le_mul_left r hle
    omega

/-- Universal linear sum bound: if `l.length ≤ N`, `∀ x ∈ l, r x ≤ maxR`, and `(l.map r).sum ≤ S`,
    then `(l.map (fun x => f (r x))).sum ≤ linBound N maxR S f`. -/
theorem sum_le_linBound {α : Type} (l : List α) (r : α → Nat) (f : Nat → Nat)
    (N maxR S : Nat) (hlen : l.length ≤ N) (hmax : ∀ x ∈ l, r x ≤ maxR)
    (hsum : (l.map r).sum ≤ S) :
    (l.map fun x => f (r x)).sum ≤ linBound N maxR S f := by
  have h1 : (l.map fun x => f (r x)).sum ≤
      l.length * f 0 + (l.map r).sum * linSlope f maxR := by
    induction l with
    | nil => simp
    | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ha := apply_le_linSlope f maxR (r a) (hmax a (List.mem_cons_self ..))
      have hxs := ih (by simp at hlen; omega)
        (fun x hx => hmax x (List.mem_cons_of_mem a hx))
        (by simp at hsum; omega)
      have hmul1 : (xs.length + 1) * f 0 = f 0 + xs.length * f 0 := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      have hmul2 : (r a + (xs.map r).sum) * linSlope f maxR =
          r a * linSlope f maxR + (xs.map r).sum * linSlope f maxR := Nat.add_mul _ _ _
      rw [hmul1, hmul2]
      omega
  have hsum_le_Nmax : (l.map r).sum ≤ l.length * maxR := by
    clear h1 hlen hsum
    induction l with
    | nil => simp
    | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ha := hmax a (List.mem_cons_self ..)
      have hxs := ih (fun x hx => hmax x (List.mem_cons_of_mem a hx))
      have : (xs.length + 1) * maxR = maxR + xs.length * maxR := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      omega
  have hsum_min : (l.map r).sum ≤ min (N * maxR) S :=
    Nat.le_min.mpr ⟨Nat.le_trans hsum_le_Nmax (Nat.mul_le_mul_right maxR hlen), hsum⟩
  unfold linBound
  have h2 := Nat.mul_le_mul_right (f 0) hlen
  have h3 := Nat.mul_le_mul_right (linSlope f maxR) hsum_min
  omega

/-- Exact virtual-tree state count upper bound at `(t, p, neg)`. -/
def vtStateBound (t p neg : Nat) : Nat :=
  let F := p + neg
  let E := 2 * F - 2
  let tBag :=
    if neg ≤ t + 2 then
      4 * linBound F 1 p (fun r => innerJCap (t + 1) p r (1 - (neg - (t + 1))))
    else 0
  let tBr :=
    if neg ≤ t + 3 then
      2 * linBound (F - 1) 2 p (fun r => innerJCap (t + 1) p r (2 - (neg - (t + 1))))
    else 0
  let tRoot :=
    if neg ≤ t + 3 then
      innerJCap (t + 1) p (min 2 p) (2 - (neg - (t + 1)))
    else 0
  let tCB :=
    if neg ≤ t + 4 then
      linBound E 3 (3 * p) (fun r => innerJCap (t + 1) p r (3 - (neg - (t + 1))))
    else 0
  let tBrg :=
    if neg ≤ 2 * t + 3 then
      linBound E 3 (3 * p) (fun r => innerJCap (2 * t) p r (3 - (neg - 2 * t)))
    else 0
  let tTight :=
    if p + neg = 4 * t + 2 ∧ 2 * t ≤ p ∧ p ≤ 2 * t + 3 ∧ 2 * t - 1 ≤ neg ∧ neg ≤ 2 * t + 2 then
      let jOut := p - 2 * t
      2 * t *
        (if jOut = 0 then E
         else if jOut ≤ 2 then min (E * fastBinom 3 jOut) (3 * p)
         else min E p)
    else 0
  tBag + tBr + tRoot + tCB + tBrg + tTight

/-- Maximum state count of the virtual-tree scheme over all valid `(p, neg)` with `1 ≤ p` and `p + neg ≤ 4t + 2`. -/
def maxStatesVT (t : Nat) : Nat :=
  maxUpTo (2 * t + 4) (fun p =>
    if p = 0 then 0
    else maxUpTo (2 * t + 4) (fun neg =>
      if p + neg ≤ 4 * t + 2 then vtStateBound t p neg else 0) 0) 0

def checkStatesVT (t B : Nat) : Bool :=
  decide (maxStatesVT t ≤ B)

theorem vtStateBound_le_maxStatesVT (t : Nat) {p neg : Nat}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2 * t + 3) (hneg : neg ≤ 2 * t + 3)
    (htot : p + neg ≤ 4 * t + 2) :
    vtStateBound t p neg ≤ maxStatesVT t := by
  unfold maxStatesVT
  have h1 := (le_maxUpTo (2 * t + 4) (fun p =>
    if p = 0 then 0
    else maxUpTo (2 * t + 4) (fun neg =>
      if p + neg ≤ 4 * t + 2 then vtStateBound t p neg else 0) 0) 0).2 p (by omega)
  have hp0 : p ≠ 0 := by omega
  simp only [hp0, ↓reduceIte] at h1
  have h2 := (le_maxUpTo (2 * t + 4) (fun neg =>
    if p + neg ≤ 4 * t + 2 then vtStateBound t p neg else 0) 0).2 neg (by omega)
  rw [if_pos htot] at h2
  exact Nat.le_trans h2 h1

theorem maxStatesVT_le_of_check {t B : Nat} (h : checkStatesVT t B = true) :
    maxStatesVT t ≤ B :=
  of_decide_eq_true h

/-- Active home set of a sample `m`. -/
def sampleHomes {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) (m : Sample n) :
    VertexSet a :=
  fun i => ∃ x, (m.pos x ∨ m.neg x) ∧ home D x = i

theorem card_sampleHomes_le {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (m : Sample n) :
    setCard (sampleHomes D m) ≤ (elems m.pos).length + (elems m.neg).length := by
  classical
  let all := elems m.pos ++ elems m.neg
  have hsub : ∀ i, i ∈ (List.finRange a).filter (fun i => decide (sampleHomes D m i)) →
      i ∈ all.map (home D) := by
    intro i hi
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi
    obtain ⟨x, hx, rfl⟩ := hi
    refine List.mem_map.mpr ⟨x, ?_, rfl⟩
    rw [List.mem_append]
    rcases hx with hp | hn
    · exact Or.inl (by simp [elems, hp])
    · exact Or.inr (by simp [elems, hn])
  have hle := nodup_length_le_of_subset ((nodup_finRange a).filter _) hsub
  simp only [all, List.length_map, List.length_append] at hle
  exact hle

open Classical in
/-- Local positive anchor candidates at a node `v ∈ sampleHomes D m`:
    positive elements of `m` that are the UNIQUE element of `m` with `home D x = v`. -/
noncomputable def M_at {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (m : Sample n) (v : Fin a) : List (Fin n) :=
  (elems m.pos).filter fun x =>
    decide (home D x = v ∧ ∀ y, (m.pos y ∨ m.neg y) → home D y = v → y = x)

open Classical in
/-- Local positive anchor candidates at a branch-only node `v ∈ VBrOnly D.forest (sampleHomes D m)`:
    positive elements of `m` that are the UNIQUE element of `m` in `Sub(q)` for some child `q` of `v`. -/
noncomputable def M_br {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (m : Sample n) (v : Fin a) : List (Fin n) :=
  (elems m.pos).filter fun x =>
    decide (∃ q, ParentStep D.forest v q ∧ InSubtree D.forest q (home D x) ∧
      ∀ y, (m.pos y ∨ m.neg y) → InSubtree D.forest q (home D y) → y = x)

open Classical in
/-- Local positive anchor candidates for `pHi ∉ sampleHomes D m` in the OTHER child `q' ≠ qHi`. -/
noncomputable def M_other {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (m : Sample n) (pHi qHi : Fin a) : List (Fin n) :=
  (elems m.pos).filter fun x =>
    decide (∃ q', q' ≠ qHi ∧ ParentStep D.forest pHi q' ∧ InSubtree D.forest q' (home D x) ∧
      ∀ y, (m.pos y ∨ m.neg y) → InSubtree D.forest q' (home D y) → y = x)

open Classical in
/-- Local positive anchor candidates for a virtual edge `(pHi, pLo) ∈ vEdges D.forest (sampleHomes D m)`. -/
noncomputable def M_edge {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (m : Sample n) (pHi pLo : Fin a) : List (Fin n) :=
  let Fm := sampleHomes D m
  (elems m.pos).filter fun x =>
    decide ((if Fm pLo then x ∈ M_at D m pLo else x ∈ M_br D m pLo) ∨
            (if Fm pHi then x ∈ M_at D m pHi else x ∈ M_other D m pHi (stepToward D.forest pHi pLo)))

theorem M_at_length_le_one {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (m : Sample n) (v : Fin a) :
    (M_at D m v).length ≤ 1 := by
  classical
  have hnd : (M_at D m v).Nodup := (nodup_elems m.pos).filter _
  have hall : ∀ x y, x ∈ M_at D m v → y ∈ M_at D m v → x = y := by
    intro x y hx hy
    simp only [M_at, List.mem_filter, decide_eq_true_eq] at hx hy
    have hxp : m.pos x := by simp [elems] at hx; exact hx.1
    exact (hy.2.2 x (Or.inl hxp) hx.2.1)
  cases h : M_at D m v with
  | nil => simp
  | cons a1 tl =>
    cases tl with
    | nil => simp
    | cons a2 tl2 =>
      rw [h] at hnd
      have hne : a1 ≠ a2 := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_cons_self ..)
      have heq := hall a1 a2 (h ▸ List.mem_cons_self ..)
        (h ▸ List.mem_cons_of_mem a1 (List.mem_cons_self ..))
      exact False.elim (hne heq)

theorem M_br_length_le_two {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (hbin : IsBinary D.forest) (m : Sample n) (v : Fin a) :
    (M_br D m v).length ≤ 2 := by
  classical
  -- Each `x ∈ M_br D m v` maps injectively to the child `q ∈ childrenList D.forest v` containing `home D x`!
  have hnd : (M_br D m v).Nodup := (nodup_elems m.pos).filter _
  let f : Fin n → Fin a := fun x =>
    if h : ∃ q, ParentStep D.forest v q ∧ InSubtree D.forest q (home D x) then h.choose else v
  have hsub : ∀ x ∈ M_br D m v, f x ∈ childrenList D.forest v := by
    intro x hx
    simp only [M_br, List.mem_filter, decide_eq_true_eq] at hx
    obtain ⟨q, hq, hqx, _⟩ := hx.2
    have hex : ∃ q, ParentStep D.forest v q ∧ InSubtree D.forest q (home D x) := ⟨q, hq, hqx⟩
    simp only [f, dif_pos hex]
    exact mem_childrenList.mpr hex.choose_spec.1
  have hinj : ∀ x ∈ M_br D m v, ∀ y ∈ M_br D m v, f x = f y → x = y := by
    intro x hx y hy hfxy
    simp only [M_br, List.mem_filter, decide_eq_true_eq] at hx hy
    have hxp : m.pos x := by simp [elems] at hx; exact hx.1
    obtain ⟨qx, hqx_p, hqx_i, _⟩ := hx.2
    obtain ⟨qy, hqy_p, hqy_i, hqy_u⟩ := hy.2
    have hexx : ∃ q, ParentStep D.forest v q ∧ InSubtree D.forest q (home D x) := ⟨qx, hqx_p, hqx_i⟩
    have hexy : ∃ q, ParentStep D.forest v q ∧ InSubtree D.forest q (home D y) := ⟨qy, hqy_p, hqy_i⟩
    simp only [f, dif_pos hexx, dif_pos hexy] at hfxy
    have hq_eq : hexy.choose = qy :=
      Classical.byContradiction fun hne =>
        children_subtrees_disjoint hexy.choose_spec.1 hqy_p hne hexy.choose_spec.2 hqy_i
    have hqx_in_qy : InSubtree D.forest qy (home D x) := by
      rw [← hq_eq, ← hfxy]; exact hexx.choose_spec.2
    exact hqy_u x (Or.inl hxp) hqx_in_qy
  -- `((M_br D m v).map f)` is Nodup and a subset of `childrenList D.forest v`!
  have hmap_nd : ((M_br D m v).map f).Nodup := by
    generalize M_br D m v = l at hnd hinj ⊢
    induction l with
    | nil => simp
    | cons a xs ih =>
      obtain ⟨ha, hxs⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hxs (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
      intro hmem
      obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
      have hay := hinj y (List.mem_cons_of_mem a hy) a (List.mem_cons_self ..) hfy
      exact ha (hay ▸ hy)
  have hle := nodup_length_le_of_subset hmap_nd (fun z hz => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    exact hsub x hx)
  rw [List.length_map] at hle
  exact Nat.le_trans hle (hbin v)

theorem M_other_length_le_one {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (hbin : IsBinary D.forest) (m : Sample n)
    {pHi qHi : Fin a} (hqHi : ParentStep D.forest pHi qHi) :
    (M_other D m pHi qHi).length ≤ 1 := by
  classical
  have hnd : (M_other D m pHi qHi).Nodup := (nodup_elems m.pos).filter _
  -- Any two elements of `M_other` must be equal because `pHi` has at most 1 child `q' ≠ qHi`!
  have hall : ∀ x y, x ∈ M_other D m pHi qHi → y ∈ M_other D m pHi qHi → x = y := by
    intro x y hx hy
    simp only [M_other, List.mem_filter, decide_eq_true_eq] at hx hy
    have hxp : m.pos x := by simp [elems] at hx; exact hx.1
    obtain ⟨qx, hqx_ne, hqx_p, hqx_i, _⟩ := hx.2
    obtain ⟨qy, hqy_ne, hqy_p, hqy_i, hqy_u⟩ := hy.2
    have hq_eq : qx = qy := by
      refine Classical.byContradiction fun hne => ?_
      have hnd3 : ([qHi, qx, qy] : List (Fin a)).Nodup := by
        simp [Ne.symm hqx_ne, Ne.symm hqy_ne, hne]
      have hsub3 : ∀ z ∈ ([qHi, qx, qy] : List (Fin a)), z ∈ childrenList D.forest pHi := by
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact mem_childrenList.mpr hqHi
        · exact mem_childrenList.mpr hqx_p
        · exact mem_childrenList.mpr hqy_p
      have h3 := nodup_length_le_of_subset hnd3 hsub3
      simp only [List.length_cons, List.length_nil] at h3
      have h2 := hbin pHi
      omega
    subst hq_eq
    exact hqy_u x (Or.inl hxp) hqx_i
  cases h : M_other D m pHi qHi with
  | nil => simp
  | cons a1 tl =>
    cases tl with
    | nil => simp
    | cons a2 tl2 =>
      rw [h] at hnd
      have hne : a1 ≠ a2 := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_cons_self ..)
      have heq := hall a1 a2 (h ▸ List.mem_cons_self ..)
        (h ▸ List.mem_cons_of_mem a1 (List.mem_cons_self ..))
      exact False.elim (hne heq)

theorem M_edge_length_le_three {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (hbin : IsBinary D.forest) (m : Sample n)
    {pHi pLo : Fin a} (hstr : StrictAncestor D.forest pHi pLo) :
    (M_edge D m pHi pLo).length ≤ 3 := by
  classical
  let Fm := sampleHomes D m
  let L1 := if Fm pLo then M_at D m pLo else M_br D m pLo
  let L2 := if Fm pHi then M_at D m pHi else M_other D m pHi (stepToward D.forest pHi pLo)
  have hsub : ∀ x ∈ M_edge D m pHi pLo, x ∈ L1 ++ L2 := by
    intro x hx
    simp only [M_edge, List.mem_filter, decide_eq_true_eq] at hx
    rw [List.mem_append]
    rcases hx.2 with hlo | hhi
    · exact Or.inl (by dsimp [L1, Fm]; by_cases h1 : sampleHomes D m pLo <;> simp [h1] at hlo ⊢ <;> exact hlo)
    · exact Or.inr (by dsimp [L2, Fm]; by_cases h2 : sampleHomes D m pHi <;> simp [h2] at hhi ⊢ <;> exact hhi)
  have hle : (M_edge D m pHi pLo).length ≤ (L1 ++ L2).length :=
    nodup_length_le_of_subset ((nodup_elems m.pos).filter _) hsub
  rw [List.length_append] at hle
  have hL1 : L1.length ≤ 2 := by
    dsimp [L1]
    split
    · exact Nat.le_trans (M_at_length_le_one D m pLo) (by omega)
    · exact M_br_length_le_two D hbin m pLo
  have hL2 : L2.length ≤ 1 := by
    dsimp [L2]
    split
    · exact M_at_length_le_one D m pHi
    · exact M_other_length_le_one D hbin m (stepToward_spec hstr).1
  omega

private theorem length_filter_cons_decide {α : Type} (p : α → Prop) [DecidablePred p] (x : α) (xs : List α) :
    ((x :: xs).filter (fun z => decide (p z))).length =
      (if p x then 1 else 0) + (xs.filter (fun z => decide (p z))).length := by
  by_cases h : p x <;> simp [h] <;> omega

/-- Double-counting lemma: if every `x ∈ P` belongs to at most `c` lists among `L i` (`i ∈ idx`),
    and every `L i` is a `Nodup` subset of `P`, then `(idx.map (fun i => (L i).length)).sum ≤ c * P.length`. -/
private theorem sum_length_le_of_fiber_bound {α β : Type} [DecidableEq β]
    (idx : List α) (P : List β) (L : α → List β) (c : Nat)
    (hnd : ∀ i ∈ idx, (L i).Nodup) (hsub : ∀ i ∈ idx, ∀ x ∈ L i, x ∈ P)
    (hfib : ∀ x ∈ P, (idx.filter (fun i => decide (x ∈ L i))).length ≤ c) :
    (idx.map fun i => (L i).length).sum ≤ c * P.length := by
  have h1_le : ∀ (A : List β), A.Nodup → (∀ x ∈ A, x ∈ P) →
      A.length ≤ (P.map fun x => if x ∈ A then 1 else 0).sum := by
    intro A hAnd hAsub
    have hfilt : ∀ (ys : List β), (ys.map fun x => if x ∈ A then 1 else 0).sum =
        (ys.filter (fun x => decide (x ∈ A))).length := by
      intro ys
      induction ys with
      | nil => simp
      | cons y tl ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        by_cases hy : y ∈ A
        · simp [hy, ih]; omega
        · simp [hy, ih]
    rw [hfilt P]
    exact nodup_length_le_of_subset hAnd (fun x hx => by simp [hAsub x hx, hx])
  have hswap : ∀ (is : List α), (∀ i ∈ is, (L i).Nodup) → (∀ i ∈ is, ∀ x ∈ L i, x ∈ P) →
      (is.map fun i => (L i).length).sum ≤
      (P.map fun x => (is.filter (fun i => decide (x ∈ L i))).length).sum := by
    intro is hnd_is hsub_is
    induction is with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hrest := ih (fun i hi => hnd_is i (List.mem_cons_of_mem a hi))
        (fun i hi => hsub_is i (List.mem_cons_of_mem a hi))
      have ha := h1_le (L a) (hnd_is a (List.mem_cons_self ..)) (hsub_is a (List.mem_cons_self ..))
      have hadd : ∀ (ys : List β), (ys.map fun x => if x ∈ L a then 1 else 0).sum +
          (ys.map fun x => (rest.filter (fun i => decide (x ∈ L i))).length).sum =
          (ys.map fun x => ((a :: rest).filter (fun i => decide (x ∈ L i))).length).sum := by
        intro ys
        induction ys with
        | nil => simp
        | cons y tl ihP =>
          simp only [List.map_cons, List.sum_cons]
          rw [length_filter_cons_decide (fun i => y ∈ L i) a rest]
          by_cases hy : y ∈ L a <;> simp only [hy, ↓reduceIte] <;> omega
      have haddP := hadd P
      omega
  have hbound : (P.map fun x => (idx.filter (fun i => decide (x ∈ L i))).length).sum ≤ c * P.length := by
    have hgen : ∀ (ys : List β), (∀ x ∈ ys, (idx.filter (fun i => decide (x ∈ L i))).length ≤ c) →
        (ys.map fun x => (idx.filter (fun i => decide (x ∈ L i))).length).sum ≤ c * ys.length := by
      intro ys hys
      induction ys with
      | nil => simp
      | cons y tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hy := hys y (List.mem_cons_self ..)
        have htl := ih (fun z hz => hys z (List.mem_cons_of_mem y hz))
        rw [Nat.mul_succ]; omega
    exact hgen P hfib
  exact Nat.le_trans (hswap idx hnd hsub) hbound

/-- Sum bound for `M_at`: `∑_{v ∈ F_m} |M_at D m v| ≤ |P|`. -/
theorem M_at_sum_le {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (m : Sample n) :
    ((elems (sampleHomes D m)).map fun v => (M_at D m v).length).sum ≤ (elems m.pos).length := by
  rw [← Nat.one_mul (elems m.pos).length]
  apply sum_length_le_of_fiber_bound (elems (sampleHomes D m)) (elems m.pos) (M_at D m) 1
  · intro v _; exact (nodup_elems m.pos).filter _
  · intro v _ x hx; exact (List.mem_filter.mp hx).1
  · intro x _
    have hnd := (nodup_elems (sampleHomes D m)).filter (fun v => decide (x ∈ M_at D m v))
    have hsub : ∀ v, v ∈ (elems (sampleHomes D m)).filter (fun v => decide (x ∈ M_at D m v)) →
        v ∈ ([home D x] : List (Fin a)) := by
      intro v hv
      simp only [List.mem_filter, decide_eq_true_eq, M_at] at hv
      simp [hv.2.2.1.symm]
    exact nodup_length_le_of_subset hnd hsub

/-- Sum bound for `M_br`: `∑_{v ∈ VBrOnly F_m} |M_br D m v| ≤ |P|`. -/
theorem M_br_sum_le {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (m : Sample n) :
    ((elems (VBrOnly D.forest (sampleHomes D m))).map fun v => (M_br D m v).length).sum ≤
      (elems m.pos).length := by
  let Fm := sampleHomes D m
  rw [← Nat.one_mul (elems m.pos).length]
  apply sum_length_le_of_fiber_bound (elems (VBrOnly D.forest Fm)) (elems m.pos) (M_br D m) 1
  · intro v _; exact (nodup_elems m.pos).filter _
  · intro v _ x hx; exact (List.mem_filter.mp hx).1
  · intro x _
    -- Any two `v1, v2 ∈ VBrOnly D.forest Fm` with `x ∈ M_br D m v1` and `x ∈ M_br D m v2` are equal!
    have huniq : ∀ v1 v2,
        v1 ∈ (elems (VBrOnly D.forest Fm)).filter (fun v => decide (x ∈ M_br D m v)) →
        v2 ∈ (elems (VBrOnly D.forest Fm)).filter (fun v => decide (x ∈ M_br D m v)) →
        v1 = v2 := by
      intro v1 v2 hv1 hv2
      simp only [List.mem_filter, decide_eq_true_eq, M_br] at hv1 hv2
      have hB1 : VBrOnly D.forest Fm v1 := by simp [elems] at hv1; exact hv1.1
      have hB2 : VBrOnly D.forest Fm v2 := by simp [elems] at hv2; exact hv2.1
      obtain ⟨q1, hq1_p, hq1_x, hq1_u⟩ := hv1.2.2
      obtain ⟨q2, hq2_p, hq2_x, hq2_u⟩ := hv2.2.2
      have hv1_x : InSubtree D.forest v1 (home D x) :=
        inSubtree_trans (inSubtree_of_parent hq1_p) hq1_x
      have hv2_x : InSubtree D.forest v2 (home D x) :=
        inSubtree_trans (inSubtree_of_parent hq2_p) hq2_x
      -- Helper: if `v` is a strict ancestor of `u ∈ IsBranch Fm` and `x ∈ M_br v` via `q`, impossible!
      have hno_lt : ∀ {v u q : Fin a}, StrictAncestor D.forest v u → IsBranch D.forest Fm u →
          ParentStep D.forest v q → InSubtree D.forest q (home D x) →
          InSubtree D.forest u (home D x) →
          (∀ y, (m.pos y ∨ m.neg y) → InSubtree D.forest q (home D y) → y = x) → False := by
        intro v u q hvu ⟨c1, c2, hc12, hc1_p, hc2_p, ⟨u1, hu1_F, hu1_i⟩, ⟨u2, hu2_F, hu2_i⟩⟩ hqp hqx hux hqu
        -- `u` must be in `Sub(q)`!
        obtain ⟨q', hq'_p, hq'_u⟩ := strictAncestor_exists_child hvu
        have hq'_x : InSubtree D.forest q' (home D x) := inSubtree_trans hq'_u hux
        have hqq' : q' = q :=
          Classical.byContradiction fun hne => children_subtrees_disjoint hq'_p hqp hne hq'_x hqx
        subst hqq'
        -- Now both `u1 ∈ Sub(c1)` and `u2 ∈ Sub(c2)` are in `Sub(u) ⊆ Sub(q)`!
        obtain ⟨y1, hy1_m, hy1_h⟩ := hu1_F
        obtain ⟨y2, hy2_m, hy2_h⟩ := hu2_F
        have hy1_q : InSubtree D.forest q' (home D y1) :=
          inSubtree_trans hq'_u (inSubtree_trans (inSubtree_of_parent hc1_p) (hy1_h.symm ▸ hu1_i))
        have hy2_q : InSubtree D.forest q' (home D y2) :=
          inSubtree_trans hq'_u (inSubtree_trans (inSubtree_of_parent hc2_p) (hy2_h.symm ▸ hu2_i))
        have e1 : y1 = x := hqu y1 hy1_m hy1_q
        have e2 : y2 = x := hqu y2 hy2_m hy2_q
        have hu12 : u1 = u2 := by rw [← hy1_h, ← hy2_h, e1, e2]
        exact children_subtrees_disjoint hc1_p hc2_p hc12 hu1_i (hu12 ▸ hu2_i)
      rcases inSubtree_comparable hv1_x hv2_x with h12 | h21
      · rcases h12 with rfl | hlt
        · rfl
        · exact False.elim (hno_lt hlt hB2.1 hq1_p hq1_x hv2_x hq1_u)
      · rcases h21 with rfl | hlt
        · rfl
        · exact False.elim (hno_lt hlt hB1.1 hq2_p hq2_x hv1_x hq2_u)
    have hnd := (nodup_elems (VBrOnly D.forest Fm)).filter (fun v => decide (x ∈ M_br D m v))
    cases h : (elems (VBrOnly D.forest Fm)).filter (fun v => decide (x ∈ M_br D m v)) with
    | nil => simp
    | cons a1 tl =>
      cases tl with
      | nil => simp
      | cons a2 tl2 =>
        rw [h] at hnd
        have hne : a1 ≠ a2 := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_cons_self ..)
        have heq := huniq a1 a2 (h ▸ List.mem_cons_self ..)
          (h ▸ List.mem_cons_of_mem a1 (List.mem_cons_self ..))
        exact False.elim (hne heq)

/-- Key structural lemma: if `x ∈ M_br D m u`, then `u = vPar D.forest (sampleHomes D m) (home D x)`
    AND `home D x` has NO outgoing edges in `vEdges D.forest (sampleHomes D m)`! -/
private theorem mem_M_br_props {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (m : Sample n) {u : Fin a} {x : Fin n}
    (hx : x ∈ M_br D m u) (huV : VTree D.forest (sampleHomes D m) u) :
    vPar D.forest (sampleHomes D m) (home D x) = some u ∧
    ∀ v, (home D x, v) ∉ vEdges D.forest (sampleHomes D m) := by
  classical
  let Fm := sampleHomes D m
  simp only [M_br, List.mem_filter, decide_eq_true_eq] at hx
  obtain ⟨q, hqp, hqx, hqu⟩ := hx.2
  have hxp : m.pos x := by simp [elems] at hx; exact hx.1
  have hstr : StrictAncestor D.forest u (home D x) := by
    rcases hqx with rfl | hs
    · exact StrictAncestor.parent hqp
    · exact StrictAncestor.trans (StrictAncestor.parent hqp) hs
  constructor
  · rw [vPar_eq_some_iff]
    refine ⟨hstr, huV, ?_⟩
    intro w huw hwx hwV
    obtain ⟨q', hq'_p, hq'_w⟩ := strictAncestor_exists_child huw
    have hq'_x : InSubtree D.forest q' (home D x) := inSubtree_trans hq'_w (Or.inr hwx)
    have hqq' : q' = q :=
      Classical.byContradiction fun hne => children_subtrees_disjoint hq'_p hqp hne hq'_x hqx
    subst hqq'
    rcases hwV with ⟨y, hym, hyh⟩ | ⟨c1, c2, hc12, hc1_p, hc2_p, ⟨u1, ⟨y1, hy1m, hy1h⟩, hu1i⟩, ⟨u2, ⟨y2, hy2m, hy2h⟩, hu2i⟩⟩
    · have hyq : InSubtree D.forest q' (home D y) := hyh.symm ▸ hq'_w
      have ey : y = x := hqu y hym hyq
      have hwx_eq : w = home D x := by rw [← hyh, ey]
      exact strictAncestor_ne hwx hwx_eq
    · have hy1q : InSubtree D.forest q' (home D y1) :=
        inSubtree_trans hq'_w (inSubtree_trans (inSubtree_of_parent hc1_p) (hy1h.symm ▸ hu1i))
      have hy2q : InSubtree D.forest q' (home D y2) :=
        inSubtree_trans hq'_w (inSubtree_trans (inSubtree_of_parent hc2_p) (hy2h.symm ▸ hu2i))
      have e1 : y1 = x := hqu y1 hy1m hy1q
      have e2 : y2 = x := hqu y2 hy2m hy2q
      have hu12 : u1 = u2 := by rw [← hy1h, ← hy2h, e1, e2]
      exact children_subtrees_disjoint hc1_p hc2_p hc12 hu1i (hu12 ▸ hu2i)
  · intro v hv
    obtain ⟨hvV, hvpar⟩ := mem_vEdges.mp hv
    have hxv : StrictAncestor D.forest (home D x) v := (vPar_some hvpar).1
    obtain ⟨u1, ⟨y1, hy1m, hy1h⟩, hvu1⟩ := vTree_activeSub hvV
    have hy1q : InSubtree D.forest q (home D y1) :=
      inSubtree_trans hqx (inSubtree_trans (Or.inr hxv) (hy1h.symm ▸ hvu1))
    have e1 : y1 = x := hqu y1 hy1m hy1q
    have h1 : D.forest.depth (home D x) < D.forest.depth v := strictAncestor_depth_lt hxv
    have h2 : D.forest.depth v ≤ D.forest.depth u1 := inSubtree_depth_le hvu1
    rw [← hy1h, e1] at h2
    omega

/-- Sum bound for `M_edge`: `∑_{e ∈ vEdges F_m} |M_edge D m e.1 e.2| ≤ 3 * |P|`. -/
theorem M_edge_sum_le {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (hbin : IsBinary D.forest) (m : Sample n) :
    ((vEdges D.forest (sampleHomes D m)).map fun e => (M_edge D m e.1 e.2).length).sum ≤
      3 * (elems m.pos).length := by
  let Fm := sampleHomes D m
  let E := vEdges D.forest Fm
  apply sum_length_le_of_fiber_bound E (elems m.pos) (fun e => M_edge D m e.1 e.2) 3
  · intro e _; exact (nodup_elems m.pos).filter _
  · intro e _ x hx; exact (List.mem_filter.mp hx).1
  · intro x hxP
    have hxp : m.pos x := by simp [elems] at hxP; exact hxP
    let v := home D x
    have hndE : (E.filter (fun e => decide (x ∈ M_edge D m e.1 e.2))).Nodup :=
      (nodup_vEdges D.forest Fm).filter _
    -- Every `e ∈ E` with `x ∈ M_edge D m e.1 e.2` falls into one of 4 roles:
    -- (A) `e.2 = v` (unique edge `(vPar v, v)` -> ≤ 1)
    -- (B) `e.1 = v` (outgoing edge from `v`, mapped injectively to `stepToward v e.2 ∈ childrenList v` -> ≤ 2)
    -- (C) `e.2 = u` where `vPar v = some u` AND `x ∈ M_br D m u` (unique edge `(vPar u, u)` -> ≤ 1)
    -- (D) `e.1 = u` where `vPar v = some u` AND `x ∈ M_other D m u (stepToward u e.2)` (unique other-child edge -> ≤ 1)
    -- Crucially: if (B) is nonempty, then (C) and (D) are BOTH empty (by `mem_M_br_props`)!
    -- So total ≤ max(1 + 2, 1 + 0 + 1 + 1) = 3!
    let fib := E.filter (fun e => decide (x ∈ M_edge D m e.1 e.2))
    let fA := fib.filter (fun e => decide (e.2 = v))
    let fB := fib.filter (fun e => decide (e.1 = v))
    let fCD := fib.filter (fun e => decide (e.2 ≠ v ∧ e.1 ≠ v))
    -- 1. `fib.length ≤ fA.length + fB.length + fCD.length`
    have hsplit : fib.length ≤ fA.length + fB.length + fCD.length := by
      have hgen : ∀ l : List (Fin a × Fin a),
          l.length ≤ (l.filter (fun e => decide (e.2 = v))).length +
                     (l.filter (fun e => decide (e.1 = v))).length +
                     (l.filter (fun e => decide (e.2 ≠ v ∧ e.1 ≠ v))).length := by
        intro l
        induction l with
        | nil => simp
        | cons e tl ih =>
          simp only [List.length_cons]
          rw [length_filter_cons_decide (fun e : Fin a × Fin a => e.2 = v) e tl,
              length_filter_cons_decide (fun e : Fin a × Fin a => e.1 = v) e tl,
              length_filter_cons_decide (fun e : Fin a × Fin a => e.2 ≠ v ∧ e.1 ≠ v) e tl]
          split <;> split <;> split <;> omega
      exact hgen fib
    -- 2. `fA.length ≤ 1` (since `e ∈ E` has unique `e.1 = vPar e.2`)
    have hfA : fA.length ≤ 1 := by
      have hall : ∀ e1 e2, e1 ∈ fA → e2 ∈ fA → e1 = e2 := by
        intro e1 e2 h1 h2
        simp only [fA, fib, List.mem_filter, decide_eq_true_eq] at h1 h2
        have hp1 := (mem_vEdges.mp h1.1.1).2
        have hp2 := (mem_vEdges.mp h2.1.1).2
        rw [h1.2] at hp1; rw [h2.2] at hp2
        rw [hp1] at hp2; injection hp2 with he1
        exact Prod.ext he1 (h1.2.trans h2.2.symm)
      have hndA : fA.Nodup := hndE.filter _
      cases hf : fA with
      | nil => simp
      | cons e1 tl =>
        cases tl with
        | nil => simp
        | cons e2 tl2 =>
          rw [hf] at hndA
          have hne : e1 ≠ e2 := fun heq => (List.nodup_cons.mp hndA).1 (heq ▸ List.mem_cons_self ..)
          exact False.elim (hne (hall e1 e2 (hf ▸ List.mem_cons_self ..)
            (hf ▸ List.mem_cons_of_mem e1 (List.mem_cons_self ..))))
    -- 3. `fB.length ≤ 2` (injective map `e ↦ stepToward D.forest v e.2 ∈ childrenList D.forest v`)
    have hfB : fB.length ≤ 2 := by
      let g : Fin a × Fin a → Fin a := fun e => stepToward D.forest v e.2
      have hndB : fB.Nodup := hndE.filter _
      have hinj : ∀ e1 ∈ fB, ∀ e2 ∈ fB, g e1 = g e2 → e1 = e2 := by
        intro e1 h1 e2 h2 hg
        simp only [fB, fib, List.mem_filter, decide_eq_true_eq] at h1 h2
        have hv1 := mem_vEdges.mp h1.1.1
        have hv2 := mem_vEdges.mp h2.1.1
        have hs1 : StrictAncestor D.forest v e1.2 := h1.2 ▸ (vPar_some hv1.2).1
        have hs2 : StrictAncestor D.forest v e2.2 := h2.2 ▸ (vPar_some hv2.2).1
        -- Both `e1.2` and `e2.2` are in `Sub(g e1)` with `vPar = some v`!
        -- So they must be equal (else their LCA in `Sub(g e1)` would be a branch node strictly between `v` and one of them)!
        have he2_eq : e1.2 = e2.2 := by
          refine Classical.byContradiction fun hne => ?_
          have h1g := (stepToward_spec hs1).2
          have h2g : InSubtree D.forest (g e1) e2.2 := hg ▸ (stepToward_spec hs2).2
          by_cases hc12 : InSubtree D.forest e1.2 e2.2
          · rcases hc12 with heq | hlt
            · exact hne heq
            · exact (vPar_some hv2.2).2.2 e1.2 (h2.2.symm ▸ hs1) hlt hv1.1
          · by_cases hc21 : InSubtree D.forest e2.2 e1.2
            · rcases hc21 with heq | hlt
              · exact hne heq.symm
              · exact (vPar_some hv1.2).2.2 e2.2 (h1.2.symm ▸ hs2) hlt hv2.1
            · let P : Nat → Prop := fun d =>
                ∃ l : Fin a, D.forest.depth l = a - d ∧ InSubtree D.forest l e1.2 ∧ InSubtree D.forest l e2.2
              have hexP : ∃ d, P d := ⟨a - D.forest.depth (g e1), g e1,
                by have := D.forest.depth_lt (g e1); omega, h1g, h2g⟩
              obtain ⟨d, ⟨l, hdl, hl1, hl2⟩, hmin⟩ := nat_least hexP
              have hl1s : StrictAncestor D.forest l e1.2 := by
                rcases hl1 with heq | hs
                · exact False.elim (hc12 (heq ▸ hl2))
                · exact hs
              have hl2s : StrictAncestor D.forest l e2.2 := by
                rcases hl2 with heq | hs
                · exact False.elim (hc21 (heq ▸ hl1))
                · exact hs
              obtain ⟨q1, hq1p, hq1i⟩ := strictAncestor_exists_child hl1s
              obtain ⟨q2, hq2p, hq2i⟩ := strictAncestor_exists_child hl2s
              have hq12 : q1 ≠ q2 := by
                intro heq; subst heq
                have := D.forest.parent_depth l q1 hq1p
                have := D.forest.depth_lt q1; have := D.forest.depth_lt l
                have := hmin (a - D.forest.depth q1) ⟨q1, by omega, hq1i, hq2i⟩
                omega
              have hlBr : IsBranch D.forest Fm l :=
                ⟨q1, q2, hq12, hq1p, hq2p,
                 let ⟨x1, hx1, hi1⟩ := vTree_activeSub hv1.1; ⟨x1, hx1, inSubtree_trans hq1i hi1⟩,
                 let ⟨x2, hx2, hi2⟩ := vTree_activeSub hv2.1; ⟨x2, hx2, inSubtree_trans hq2i hi2⟩⟩
              have hgl : InSubtree D.forest (g e1) l := by
                rcases inSubtree_comparable h1g hl1 with h | h
                · exact h
                · rcases h with rfl | hs
                  · exact inSubtree_refl _ _
                  · have hlt := strictAncestor_depth_lt hs
                    have hd1 := D.forest.depth_lt (g e1)
                    have hd2 := D.forest.depth_lt l
                    have hm := hmin (a - D.forest.depth (g e1)) ⟨g e1, by omega, h1g, h2g⟩
                    dsimp only [g] at hlt hd1 hm
                    omega
              have hvl : StrictAncestor D.forest v l := by
                rcases hgl with rfl | hs
                · exact StrictAncestor.parent (stepToward_spec hs1).1
                · exact StrictAncestor.trans (StrictAncestor.parent (stepToward_spec hs1).1) hs
              exact (vPar_some hv1.2).2.2 l (h1.2.symm ▸ hvl) hl1s (Or.inr hlBr)
        exact Prod.ext (h1.2.trans h2.2.symm) he2_eq
      have hmap_nd : (fB.map g).Nodup := by
        generalize fB = l at hndB hinj ⊢
        induction l with
        | nil => simp
        | cons a1 xs ih =>
          obtain ⟨ha1, hxs⟩ := List.nodup_cons.mp hndB
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hxs (fun y1 hy1 y2 hy2 => hinj y1 (List.mem_cons_of_mem a1 hy1) y2 (List.mem_cons_of_mem a1 hy2))⟩
          intro hmem
          obtain ⟨y, hy, hgy⟩ := List.mem_map.mp hmem
          exact ha1 ((hinj y (List.mem_cons_of_mem a1 hy) a1 (List.mem_cons_self ..) hgy) ▸ hy)
      have hsubB : ∀ z ∈ fB.map g, z ∈ childrenList D.forest v := by
        intro z hz
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz
        simp only [fB, fib, List.mem_filter, decide_eq_true_eq] at he
        have hs : StrictAncestor D.forest v e.2 := he.2 ▸ (vPar_some (mem_vEdges.mp he.1.1).2).1
        exact mem_childrenList.mpr (stepToward_spec hs).1
      have hle := nodup_length_le_of_subset hmap_nd hsubB
      rw [List.length_map] at hle
      exact Nat.le_trans hle (hbin v)
    -- 4. Analyze `fCD`: every `e ∈ fCD` satisfies `e.2 ≠ v ∧ e.1 ≠ v`, so `x ∉ M_at D m e.2` and `x ∉ M_at D m e.1`!
    --    Hence either `x ∈ M_br D m e.2` (forcing `vPar v = some e.2`) OR `x ∈ M_other D m e.1 (stepToward e.1 e.2)` (forcing `vPar v = some e.1`)!
    --    In EITHER case, `fB` MUST BE EMPTY, and `fCD.length ≤ 2`!
    by_cases hfCD0 : fCD.length = 0
    · exact Nat.le_trans hsplit (by omega)
    · -- `fCD` is nonempty: pick `e0 ∈ fCD`, deduce `fB.length = 0` and `fCD.length ≤ 2`!
      have hmem_CD : ∀ e ∈ fCD,
          (vPar D.forest Fm v = some e.2 ∧ ∀ w, (v, w) ∉ E) ∨
          (vPar D.forest Fm v = some e.1 ∧ ∀ w, (v, w) ∉ E) := by
        intro e he
        simp only [fCD, fib, List.mem_filter, decide_eq_true_eq] at he
        have heE := mem_vEdges.mp he.1.1
        have hmed := (List.mem_filter.mp he.1.2).2
        simp only [decide_eq_true_eq] at hmed
        rcases hmed with hlo | hhi
        · by_cases hF : Fm e.2
          · rw [if_pos hF] at hlo
            have := (List.mem_filter.mp hlo).2
            simp only [decide_eq_true_eq] at this
            exact False.elim (he.2.1 this.1.symm)
          · rw [if_neg hF] at hlo
            exact Or.inl (mem_M_br_props D m hlo heE.1)
        · by_cases hF : Fm e.1
          · rw [if_pos hF] at hhi
            have := (List.mem_filter.mp hhi).2
            simp only [decide_eq_true_eq] at this
            exact False.elim (he.2.2 this.1.symm)
          · rw [if_neg hF] at hhi
            -- `x ∈ M_other D m e.1 (stepToward e.1 e.2)` implies `x ∈ M_br D m e.1`!
            have hbr : x ∈ M_br D m e.1 := by
              simp only [M_other, List.mem_filter, decide_eq_true_eq] at hhi
              obtain ⟨q', _, hq'p, hq'i, hq'u⟩ := hhi.2
              simp only [M_br, List.mem_filter, decide_eq_true_eq]
              exact ⟨hhi.1, q', hq'p, hq'i, hq'u⟩
            exact Or.inr (mem_M_br_props D m hbr (vPar_some heE.2).2.1)
      have hfB0 : fB.length = 0 := by
        cases hcd : fCD with
        | nil => rw [hcd] at hfCD0; exact False.elim (hfCD0 rfl)
        | cons e0 _ =>
          have hno : ∀ w, (v, w) ∉ E := by
            rcases hmem_CD e0 (hcd ▸ List.mem_cons_self ..) with h | h <;> exact h.2
          cases hfb : fB with
          | nil => rfl
          | cons eb _ =>
            have heb : eb ∈ fB := hfb ▸ List.mem_cons_self ..
            simp only [fB, fib, List.mem_filter, decide_eq_true_eq] at heb
            exact False.elim (hno eb.2 (heb.2 ▸ heb.1.1))
      -- Bound `fCD.length ≤ 2`: split into `fC = {e ∈ fCD | vPar v = some e.2}` (≤ 1)
      -- and `fD = {e ∈ fCD | vPar v = some e.1}` (≤ 1, because `e.1 = u` has ≤ 2 children and one of them contains `v`, leaving ≤ 1 other child!)
      have hfCD2 : fCD.length ≤ 2 := by
        let fC := fCD.filter (fun e => decide (vPar D.forest Fm v = some e.2))
        let fD := fCD.filter (fun e => decide (vPar D.forest Fm v = some e.1))
        have hCD_le : fCD.length ≤ fC.length + fD.length := by
          have hgen : ∀ l : List (Fin a × Fin a),
              (∀ e ∈ l, vPar D.forest Fm v = some e.2 ∨ vPar D.forest Fm v = some e.1) →
              l.length ≤ (l.filter (fun e => decide (vPar D.forest Fm v = some e.2))).length +
                         (l.filter (fun e => decide (vPar D.forest Fm v = some e.1))).length := by
            intro l hl
            induction l with
            | nil => simp
            | cons e tl ih =>
              simp only [List.length_cons]
              rw [length_filter_cons_decide (fun e : Fin a × Fin a => vPar D.forest Fm v = some e.2) e tl,
                  length_filter_cons_decide (fun e : Fin a × Fin a => vPar D.forest Fm v = some e.1) e tl]
              have htl := ih (fun z hz => hl z (List.mem_cons_of_mem e hz))
              have he := hl e (List.mem_cons_self ..)
              split <;> split <;> (try omega)
              rcases he with h1 | h2 <;> contradiction
          exact hgen fCD (fun e he => (hmem_CD e he).imp And.left And.left)
        have hndCD : fCD.Nodup := hndE.filter _
        have hfC1 : fC.length ≤ 1 := by
          have hall : ∀ e1 e2, e1 ∈ fC → e2 ∈ fC → e1 = e2 := by
            intro e1 e2 h1 h2
            simp only [fC, fCD, fib, List.mem_filter, decide_eq_true_eq] at h1 h2
            rw [h1.2] at h2
            injection h2.2 with he2
            have hp1 := (mem_vEdges.mp h1.1.1.1).2
            have hp2 := (mem_vEdges.mp h2.1.1.1).2
            rw [he2] at hp1
            rw [hp1] at hp2; injection hp2 with he1
            exact Prod.ext he1 he2
          have hndC : fC.Nodup := hndCD.filter _
          cases hfc : fC with
          | nil => simp
          | cons e1 tl =>
            cases tl with
            | nil => simp
            | cons e2 _ =>
              rw [hfc] at hndC
              have hne : e1 ≠ e2 := fun heq => (List.nodup_cons.mp hndC).1 (heq ▸ List.mem_cons_self ..)
              exact False.elim (hne (hall e1 e2 (hfc ▸ List.mem_cons_self ..)
                (hfc ▸ List.mem_cons_of_mem e1 (List.mem_cons_self ..))))
        have hfD1 : fD.length ≤ 1 := by
          have hall : ∀ e1 e2, e1 ∈ fD → e2 ∈ fD → e1 = e2 := by
            intro e1 e2 h1 h2
            simp only [fD, fCD, fib, List.mem_filter, decide_eq_true_eq] at h1 h2
            have he1_eq : e1.1 = e2.1 := by
              have h := h1.2.symm.trans h2.2
              injection h
            -- Both `e1` and `e2` have `e1.1 = e2.1 = u`, and `x ∈ M_other D m u (stepToward u e1.2)` and `x ∈ M_other D m u (stepToward u e2.2)`!
            -- So neither `stepToward u e1.2` nor `stepToward u e2.2` equals `q_v = stepToward u v`!
            -- Since `u` has ≤ 2 children, `stepToward u e1.2 = stepToward u e2.2`!
            -- And as in `fB`, two edges in `E` from `u` into the SAME child of `u` must be equal!
            let u := e1.1
            have huv : StrictAncestor D.forest u v := (vPar_some h1.2).1
            let qv := stepToward D.forest u v
            have hv1 := mem_vEdges.mp h1.1.1.1
            have hv2 := mem_vEdges.mp h2.1.1.1
            have hs1 : StrictAncestor D.forest u e1.2 := (vPar_some hv1.2).1
            have hs2 : StrictAncestor D.forest u e2.2 := by dsimp [u]; rw [he1_eq]; exact (vPar_some hv2.2).1
            have hq1_ne : stepToward D.forest u e1.2 ≠ qv := by
              classical
              intro heq
              -- `e1.2` and `v` are both in `Sub(qv)` with `vPar = some u`, so `e1.2 = v`, contradicting `e1.2 ≠ v`!
              -- Even simpler: `x ∈ M_other D m u (stepToward u e1.2)`! Wait: could `e1` have been in `M_lo`?
              -- If `e1` was in `M_lo`, then `vPar v = some e1.2` -> contradicts `vPar v = some e1.1` since `e1.1 ≠ e1.2`!
              have hmed1 := (List.mem_filter.mp h1.1.1.2).2
              simp only [decide_eq_true_eq] at hmed1
              have hnot_lo : ¬ (if Fm e1.2 then x ∈ M_at D m e1.2 else x ∈ M_br D m e1.2) := by
                intro hlo
                by_cases hF : Fm e1.2
                · rw [if_pos hF] at hlo
                  exact h1.1.2.1 ((List.mem_filter.mp hlo).2 |> of_decide_eq_true |>.1.symm)
                · rw [if_neg hF] at hlo
                  have := (mem_M_br_props D m hlo hv1.1).1
                  rw [h1.2] at this; injection this with hEq
                  exact strictAncestor_ne hs1 hEq
              have hhi1 := hmed1.resolve_left hnot_lo
              have hF1 : ¬ Fm u := by
                intro hFu
                rw [if_pos hFu] at hhi1
                exact h1.1.2.2 ((List.mem_filter.mp hhi1).2 |> of_decide_eq_true |>.1.symm)
              rw [if_neg hF1] at hhi1
              simp only [M_other, List.mem_filter, decide_eq_true_eq] at hhi1
              obtain ⟨q', hq'ne, hq'p, hq'x, _⟩ := hhi1.2
              have hqv_eq : q' = qv := stepToward_unique huv hq'p hq'x
              exact hq'ne (hqv_eq.trans heq.symm)
            have hq2_ne : stepToward D.forest u e2.2 ≠ qv := by
              classical
              intro heq
              have hmed2 := (List.mem_filter.mp h2.1.1.2).2
              simp only [decide_eq_true_eq] at hmed2
              have hnot_lo : ¬ (if Fm e2.2 then x ∈ M_at D m e2.2 else x ∈ M_br D m e2.2) := by
                intro hlo
                by_cases hF : Fm e2.2
                · rw [if_pos hF] at hlo
                  exact h2.1.2.1 ((List.mem_filter.mp hlo).2 |> of_decide_eq_true |>.1.symm)
                · rw [if_neg hF] at hlo
                  have := (mem_M_br_props D m hlo hv2.1).1
                  rw [h2.2] at this; injection this with hEq
                  exact strictAncestor_ne (vPar_some hv2.2).1 hEq
              have hhi2 := hmed2.resolve_left hnot_lo
              have hF2 : ¬ Fm e2.1 := by
                intro hFu
                rw [if_pos hFu] at hhi2
                exact h2.1.2.2 ((List.mem_filter.mp hhi2).2 |> of_decide_eq_true |>.1.symm)
              rw [if_neg hF2] at hhi2
              simp only [M_other, List.mem_filter, decide_eq_true_eq] at hhi2
              obtain ⟨q', hq'ne, hq'p, hq'x, _⟩ := hhi2.2
              have hqv_eq : q' = qv := stepToward_unique huv (by dsimp [u]; rw [he1_eq]; exact hq'p) hq'x
              have hstep_eq : stepToward D.forest e2.1 e2.2 = stepToward D.forest u e2.2 := by
                dsimp [u]; rw [he1_eq]
              exact hq'ne (hqv_eq.trans (heq.symm.trans hstep_eq.symm))
            have hq12_eq : stepToward D.forest u e1.2 = stepToward D.forest u e2.2 := by
              refine Classical.byContradiction fun hne => ?_
              have hnd3 : ([qv, stepToward D.forest u e1.2, stepToward D.forest u e2.2] : List (Fin a)).Nodup := by
                simp [Ne.symm hq1_ne, Ne.symm hq2_ne, hne]
              have hsub3 : ∀ z ∈ ([qv, stepToward D.forest u e1.2, stepToward D.forest u e2.2] : List (Fin a)),
                  z ∈ childrenList D.forest u := by
                intro z hz
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
                rcases hz with rfl | rfl | rfl
                · exact mem_childrenList.mpr (stepToward_spec huv).1
                · exact mem_childrenList.mpr (stepToward_spec hs1).1
                · exact mem_childrenList.mpr (stepToward_spec hs2).1
              have h3 := nodup_length_le_of_subset hnd3 hsub3
              simp only [List.length_cons, List.length_nil] at h3
              have h2b := hbin u
              omega
            -- Both `e1.2` and `e2.2` are in `Sub(stepToward u e1.2)` with `vPar = some u` -> `e1.2 = e2.2`!
            have he2_eq : e1.2 = e2.2 := by
              refine Classical.byContradiction fun hne => ?_
              have h1g := (stepToward_spec hs1).2
              have h2g : InSubtree D.forest (stepToward D.forest u e1.2) e2.2 :=
                hq12_eq ▸ (stepToward_spec hs2).2
              by_cases hc12 : InSubtree D.forest e1.2 e2.2
              · rcases hc12 with heq | hlt
                · exact hne heq
                · exact (vPar_some hv2.2).2.2 e1.2 (he1_eq ▸ hs1) hlt hv1.1
              · by_cases hc21 : InSubtree D.forest e2.2 e1.2
                · rcases hc21 with heq | hlt
                  · exact hne heq.symm
                  · exact (vPar_some hv1.2).2.2 e2.2 hs2 hlt hv2.1
                · let P : Nat → Prop := fun d =>
                    ∃ l : Fin a, D.forest.depth l = a - d ∧ InSubtree D.forest l e1.2 ∧ InSubtree D.forest l e2.2
                  have hexP : ∃ d, P d := ⟨a - D.forest.depth (stepToward D.forest u e1.2),
                    stepToward D.forest u e1.2,
                    by have := D.forest.depth_lt (stepToward D.forest u e1.2); omega, h1g, h2g⟩
                  obtain ⟨d, ⟨l, hdl, hl1, hl2⟩, hmin⟩ := nat_least hexP
                  have hl1s : StrictAncestor D.forest l e1.2 := by
                    rcases hl1 with heq | hs
                    · exact False.elim (hc12 (heq ▸ hl2))
                    · exact hs
                  have hl2s : StrictAncestor D.forest l e2.2 := by
                    rcases hl2 with heq | hs
                    · exact False.elim (hc21 (heq ▸ hl1))
                    · exact hs
                  obtain ⟨q1, hq1p, hq1i⟩ := strictAncestor_exists_child hl1s
                  obtain ⟨q2, hq2p, hq2i⟩ := strictAncestor_exists_child hl2s
                  have hq12 : q1 ≠ q2 := by
                    intro heq; subst heq
                    have := D.forest.parent_depth l q1 hq1p
                    have := D.forest.depth_lt q1; have := D.forest.depth_lt l
                    have := hmin (a - D.forest.depth q1) ⟨q1, by omega, hq1i, hq2i⟩
                    omega
                  have hlBr : IsBranch D.forest Fm l :=
                    ⟨q1, q2, hq12, hq1p, hq2p,
                     let ⟨x1, hx1, hi1⟩ := vTree_activeSub hv1.1; ⟨x1, hx1, inSubtree_trans hq1i hi1⟩,
                     let ⟨x2, hx2, hi2⟩ := vTree_activeSub hv2.1; ⟨x2, hx2, inSubtree_trans hq2i hi2⟩⟩
                  have hgl : InSubtree D.forest (stepToward D.forest u e1.2) l := by
                    rcases inSubtree_comparable h1g hl1 with h | h
                    · exact h
                    · rcases h with rfl | hs
                      · exact inSubtree_refl _ _
                      · have := strictAncestor_depth_lt hs
                        have := D.forest.depth_lt (stepToward D.forest u e1.2)
                        have := D.forest.depth_lt l
                        have := hmin (a - D.forest.depth (stepToward D.forest u e1.2))
                          ⟨stepToward D.forest u e1.2, by omega, h1g, h2g⟩
                        omega
                  have hul : StrictAncestor D.forest u l := by
                    rcases hgl with rfl | hs
                    · exact StrictAncestor.parent (stepToward_spec hs1).1
                    · exact StrictAncestor.trans (StrictAncestor.parent (stepToward_spec hs1).1) hs
                  exact (vPar_some hv1.2).2.2 l hul hl1s (Or.inr hlBr)
            exact Prod.ext he1_eq he2_eq
          have hndD : fD.Nodup := hndCD.filter _
          cases hfd : fD with
          | nil => simp
          | cons e1 tl =>
            cases tl with
            | nil => simp
            | cons e2 _ =>
              rw [hfd] at hndD
              have hne : e1 ≠ e2 := fun heq => (List.nodup_cons.mp hndD).1 (heq ▸ List.mem_cons_self ..)
              exact False.elim (hne (hall e1 e2 (hfd ▸ List.mem_cons_self ..)
                (hfd ▸ List.mem_cons_of_mem e1 (List.mem_cons_self ..))))
        omega
      exact Nat.le_trans hsplit (by omega)

/-- Candidate configuration emitted by the virtual-tree decoder. -/
inductive CandVT (a n : Nat) where
  | normal (sp : VTCutSpec a) (uList oList : List (Fin n))
  | tight (pHi pLo : Fin a) (uList oList : List (Fin n)) (zStar : Fin n)
  deriving DecidableEq

/-- Build normal candidates for a list of specs sharing the same positive anchor candidates. -/
noncomputable def buildBucketVT {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (cap jMax : Nat)
    (P posCands : List (Fin n)) (specs : List (VTCutSpec a)) :
    List (CandVT a n) :=
  specs.flatMap fun sp =>
    (List.range (min posCands.length jMax + 1)).flatMap fun jOut =>
      if 1 ≤ P.length - jOut ∧ P.length - jOut ≤ cap then
        (sublistsLen jOut posCands).flatMap fun outSub =>
          let uList := P.filter (fun v => decide (v ∉ outSub))
          let U : VertexSet n := fun v => v ∈ uList
          (choices (hitFibers (evalVTCut D sp) U)).map fun oList =>
            CandVT.normal sp uList oList
      else []

private theorem buildBucketVT_length_le {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (cap jMax : Nat)
    (P posCands : List (Fin n)) (specs : List (VTCutSpec a))
    (hP_nd : P.Nodup)
    (hpos_sub : posCands ⊆ P) (hpos_nd : posCands.Nodup)
    (hwall : ∀ sp ∈ specs, setCard (evalVTCut D sp).wall ≤ cap) :
    (buildBucketVT D cap jMax P posCands specs).length ≤
      specs.length * innerJCap cap P.length posCands.length jMax := by
  classical
  unfold buildBucketVT
  refine flatMap_length_le specs _ (innerJCap cap P.length posCands.length jMax) ?_
  intro sp hsp
  rw [flatMap_length_eq_sum, list_range_map_sum]
  dsimp [innerJCap]
  apply sumUpTo_le_sumUpTo
  intro jOut _
  by_cases hcap : 1 ≤ P.length - jOut ∧ P.length - jOut ≤ cap
  · simp only [hcap, and_self, ↓reduceIte]
    have hsub_len : (sublistsLen jOut posCands).length = fastBinom posCands.length jOut := by
      rw [sublistsLen_length, binom_eq_fastBinom]
    rw [← hsub_len, ← balProd_eq_fastBalProd]
    apply flatMap_length_le (sublistsLen jOut posCands) _ (balProd cap (P.length - jOut))
    intro outSub houtSub
    simp only [List.length_map]
    have hout_len : outSub.length = jOut := mem_sublistsLen_length houtSub
    have hout_nd : outSub.Nodup := mem_sublistsLen_nodup hpos_nd houtSub
    have hout_subP : outSub ⊆ P := fun z hz => hpos_sub (mem_sublistsLen_sub houtSub hz)
    let uList := P.filter (fun v => decide (v ∉ outSub))
    let U : VertexSet n := fun v => v ∈ uList
    have hu_len_eq : (elems U).length = uList.length := by
      have h1 := nodup_length_le_of_subset (nodup_elems U) (fun v hv => by
        simp only [elems, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hv; exact hv)
      have h2 : uList.length ≤ (elems U).length :=
        nodup_length_le_of_subset (hP_nd.filter _) (fun v hv => by simp [elems, U, hv])
      omega
    have hu_len : (elems U).length = P.length - jOut := by
      rw [hu_len_eq, filter_compl_length hP_nd hout_nd hout_subP, hout_len]
    rw [choices_length, ← hu_len]
    have hlen_cs : ((hitFibers (evalVTCut D sp) U).map List.length).length = (elems U).length := by
      simp [hitFibers]
    rw [← hlen_cs]
    exact prod_le_balProd _ cap (Nat.le_trans (hitFibers_sum_le (evalVTCut D sp) U) (hwall sp hsp))
  · simp only [hcap, ↓reduceIte, List.length_nil, Nat.zero_le]

open Classical in
/-- Full candidate list for the binary virtual-tree compression scheme. -/
noncomputable def buildCandsVT {n t a : Nat} {G : Graph n}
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
  let cTight :=
    if P.length + N.length = 4 * t + 2 ∧ 2 * t ≤ P.length ∧ P.length ≤ 2 * t + 3 ∧
       2 * t - 1 ≤ N.length ∧ N.length ≤ 2 * t + 2 then
      let jOut := P.length - 2 * t
      E.flatMap fun e =>
        (sublistsLen jOut (M_edge D m e.1 e.2)).flatMap fun outSub =>
          let uList := P.filter (fun v => decide (v ∉ outSub))
          let U : VertexSet n := fun v => v ∈ uList
          (choices (hitFibers (evalVTCut D (.bridge e.1 e.2)) U)).flatMap fun oList =>
            oList.map fun zStar => CandVT.tight e.1 e.2 uList oList zStar
    else []
  cBag ++ cBr ++ cRoot ++ cCB ++ cBrg ++ cTight

theorem buildCandsVT_length_le {n t a : Nat} {G : Graph n}
    (ht : 1 ≤ t) (D : TreeDecomposition n t a G) (hbin : IsBinary D.forest)
    (m : Sample n) (hpos : 1 ≤ (elems m.pos).length) :
    (buildCandsVT D m).length ≤ vtStateBound t (elems m.pos).length (elems m.neg).length := by
  classical
  let P := elems m.pos
  let N := elems m.neg
  let Fm := sampleHomes D m
  have hP_nd : P.Nodup := nodup_elems m.pos
  have hFm_ne : ∃ u, Fm u := by
    cases hP : P with
    | nil => change 1 ≤ P.length at hpos; rw [hP] at hpos; simp at hpos
    | cons x _ =>
      have hxm : m.pos x := by
        have : x ∈ P := hP ▸ List.mem_cons_self ..
        simp [P, elems] at this; exact this
      exact ⟨home D x, x, Or.inl hxm, rfl⟩
  have hFm_len : (elems Fm).length ≤ P.length + N.length := card_sampleHomes_le D m
  have hBr_len : (elems (VBrOnly D.forest Fm)).length ≤ P.length + N.length - 1 := by
    have h1 := card_vBrOnly_add_one_le D.forest D.root D.root_unique hFm_ne
    have h2 : setCard Fm ≤ P.length + N.length := hFm_len
    change setCard (VBrOnly D.forest Fm) ≤ P.length + N.length - 1
    omega
  have hE_len : (vEdges D.forest Fm).length ≤ 2 * (P.length + N.length) - 2 := by
    have h1 := vEdges_length_le D.forest D.root D.root_unique hFm_ne
    have h2 : setCard Fm ≤ P.length + N.length := hFm_len
    omega
  unfold buildCandsVT vtStateBound
  simp only [List.length_append]
  -- Bound each of the 5 terms!
  have hT1 : (if N.length ≤ t + 2 then
      (elems Fm).flatMap (fun v =>
        buildBucketVT D (t + 1) (1 - (N.length - (t + 1))) P (M_at D m v)
          ([VTCutSpec.bag v, if vPar D.forest Fm v = none then VTCutSpec.aboveRoot v else VTCutSpec.copyAbove v] ++
           ((childrenList D.forest v).filter (fun q => decide (¬ ActiveSub D.forest Fm q))).map (fun q => VTCutSpec.child v q)))
      else []).length ≤
      if N.length ≤ t + 2 then
        4 * linBound (P.length + N.length) 1 P.length (fun r => innerJCap (t + 1) P.length r (1 - (N.length - (t + 1))))
      else 0 := by
    split
    · rw [flatMap_length_eq_sum]
      have hterm : ∀ v ∈ elems Fm,
          (buildBucketVT D (t + 1) (1 - (N.length - (t + 1))) P (M_at D m v)
            ([VTCutSpec.bag v, if vPar D.forest Fm v = none then VTCutSpec.aboveRoot v else VTCutSpec.copyAbove v] ++
             ((childrenList D.forest v).filter (fun q => decide (¬ ActiveSub D.forest Fm q))).map (fun q => VTCutSpec.child v q))).length ≤
          4 * innerJCap (t + 1) P.length (M_at D m v).length (1 - (N.length - (t + 1))) := by
        intro v _
        have hlen4 : ([VTCutSpec.bag v, if vPar D.forest Fm v = none then VTCutSpec.aboveRoot v else VTCutSpec.copyAbove v] ++
            ((childrenList D.forest v).filter (fun q => decide (¬ ActiveSub D.forest Fm q))).map (fun q => VTCutSpec.child v q)).length ≤ 4 := by
          simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
          have h1 := List.length_filter_le (fun q => decide (¬ ActiveSub D.forest Fm q)) (childrenList D.forest v)
          have h2 := hbin v
          omega
        have hwall : ∀ sp ∈ ([VTCutSpec.bag v, if vPar D.forest Fm v = none then VTCutSpec.aboveRoot v else VTCutSpec.copyAbove v] ++
            ((childrenList D.forest v).filter (fun q => decide (¬ ActiveSub D.forest Fm q))).map (fun q => VTCutSpec.child v q)),
            setCard (evalVTCut D sp).wall ≤ t + 1 := by
          intro sp hsp
          apply evalVTCut_wall_le_t_plus_1
          intro pHi pLo heq
          rw [heq] at hsp
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hsp
          rcases hsp with (h1 | h2) | ⟨q, _, h3⟩
          · cases h1
          · split at h2 <;> cases h2
          · cases h3
        have hb := buildBucketVT_length_le D (t + 1) (1 - (N.length - (t + 1))) P (M_at D m v) _
          hP_nd (fun x hx => (List.mem_filter.mp hx).1) ((nodup_elems m.pos).filter _) hwall
        exact Nat.le_trans hb (Nat.mul_le_mul_right _ hlen4)
      have hsum1 : ((elems Fm).map fun v =>
          (buildBucketVT D (t + 1) (1 - (N.length - (t + 1))) P (M_at D m v)
            ([VTCutSpec.bag v, if vPar D.forest Fm v = none then VTCutSpec.aboveRoot v else VTCutSpec.copyAbove v] ++
             ((childrenList D.forest v).filter (fun q => decide (¬ ActiveSub D.forest Fm q))).map (fun q => VTCutSpec.child v q))).length).sum ≤
          4 * ((elems Fm).map fun v => innerJCap (t + 1) P.length (M_at D m v).length (1 - (N.length - (t + 1)))).sum := by
        generalize elems Fm = l at hterm ⊢
        induction l with
        | nil => simp
        | cons v tl ih =>
          simp only [List.map_cons, List.sum_cons]
          have hv := hterm v (List.mem_cons_self ..)
          have htl := ih (fun w hw => hterm w (List.mem_cons_of_mem v hw))
          rw [Nat.mul_add]; omega
      exact Nat.le_trans hsum1 (Nat.mul_le_mul_left 4
        (sum_le_linBound (elems Fm) (fun v => (M_at D m v).length)
          (fun r => innerJCap (t + 1) P.length r (1 - (N.length - (t + 1))))
          (P.length + N.length) 1 P.length hFm_len (fun v _ => M_at_length_le_one D m v) (M_at_sum_le D m)))
    · simp
  have hT2 : (if N.length ≤ t + 3 then
      (elems (VBrOnly D.forest Fm)).flatMap (fun v =>
        buildBucketVT D (t + 1) (2 - (N.length - (t + 1))) P (M_br D m v)
          [VTCutSpec.bag v, if vPar D.forest Fm v = none then VTCutSpec.aboveRoot v else VTCutSpec.copyAbove v])
      else []).length ≤
      if N.length ≤ t + 3 then
        2 * linBound (P.length + N.length - 1) 2 P.length (fun r => innerJCap (t + 1) P.length r (2 - (N.length - (t + 1))))
      else 0 := by
    split
    · rw [flatMap_length_eq_sum]
      have hterm : ∀ v ∈ elems (VBrOnly D.forest Fm),
          (buildBucketVT D (t + 1) (2 - (N.length - (t + 1))) P (M_br D m v)
            [VTCutSpec.bag v, if vPar D.forest Fm v = none then VTCutSpec.aboveRoot v else VTCutSpec.copyAbove v]).length ≤
          2 * innerJCap (t + 1) P.length (M_br D m v).length (2 - (N.length - (t + 1))) := by
        intro v _
        have hwall : ∀ sp ∈ ([VTCutSpec.bag v, if vPar D.forest Fm v = none then VTCutSpec.aboveRoot v else VTCutSpec.copyAbove v] : List (VTCutSpec a)),
            setCard (evalVTCut D sp).wall ≤ t + 1 := by
          intro sp hsp
          apply evalVTCut_wall_le_t_plus_1
          intro pHi pLo heq
          rw [heq] at hsp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsp
          rcases hsp with h1 | h2
          · cases h1
          · split at h2 <;> cases h2
        exact buildBucketVT_length_le D (t + 1) (2 - (N.length - (t + 1))) P (M_br D m v) _
          hP_nd (fun x hx => (List.mem_filter.mp hx).1) ((nodup_elems m.pos).filter _) hwall
      have hsum2 : ((elems (VBrOnly D.forest Fm)).map fun v =>
          (buildBucketVT D (t + 1) (2 - (N.length - (t + 1))) P (M_br D m v)
            [VTCutSpec.bag v, if vPar D.forest Fm v = none then VTCutSpec.aboveRoot v else VTCutSpec.copyAbove v]).length).sum ≤
          2 * ((elems (VBrOnly D.forest Fm)).map fun v => innerJCap (t + 1) P.length (M_br D m v).length (2 - (N.length - (t + 1)))).sum := by
        generalize elems (VBrOnly D.forest Fm) = l at hterm ⊢
        induction l with
        | nil => simp
        | cons v tl ih =>
          simp only [List.map_cons, List.sum_cons]
          have hv := hterm v (List.mem_cons_self ..)
          have htl := ih (fun w hw => hterm w (List.mem_cons_of_mem v hw))
          rw [Nat.mul_add]; omega
      exact Nat.le_trans hsum2 (Nat.mul_le_mul_left 2
        (sum_le_linBound (elems (VBrOnly D.forest Fm)) (fun v => (M_br D m v).length)
          (fun r => innerJCap (t + 1) P.length r (2 - (N.length - (t + 1))))
          (P.length + N.length - 1) 2 P.length hBr_len (fun v _ => M_br_length_le_two D hbin m v) (M_br_sum_le D m)))
    · simp
  have hTRoot : (if N.length ≤ t + 3 then
      ((elems Fm).filter (fun v => decide (vPar D.forest Fm v = none))).flatMap (fun v =>
        buildBucketVT D (t + 1) (1 - (N.length - (t + 1))) P (M_at D m v) [VTCutSpec.copyAbove v]) ++
      ((elems (VBrOnly D.forest Fm)).filter (fun v => decide (vPar D.forest Fm v = none))).flatMap (fun v =>
        buildBucketVT D (t + 1) (2 - (N.length - (t + 1))) P (M_br D m v) [VTCutSpec.copyAbove v])
      else []).length ≤
      if N.length ≤ t + 3 then
        innerJCap (t + 1) P.length (min 2 P.length) (2 - (N.length - (t + 1)))
      else 0 := by
    split
    · rw [List.length_append]
      obtain ⟨rM, hrM_V, hrM_none, _, hrM_uniq⟩ :=
        exists_unique_vRoot D.forest D.root D.root_unique hFm_ne
      let l1 := (elems Fm).filter (fun v => decide (vPar D.forest Fm v = none))
      let l2 := (elems (VBrOnly D.forest Fm)).filter (fun v => decide (vPar D.forest Fm v = none))
      have hl1_sub : ∀ v ∈ l1, v = rM := by
        intro v hv
        simp only [l1, List.mem_filter, mem_elems, decide_eq_true_eq] at hv
        exact hrM_uniq v (Or.inl hv.1) hv.2
      have hl2_sub : ∀ v ∈ l2, v = rM := by
        intro v hv
        simp only [l2, List.mem_filter, mem_elems, decide_eq_true_eq] at hv
        exact hrM_uniq v (Or.inr hv.1.1) hv.2
      have hl1_le : l1.length ≤ 1 := by
        have h : l1.length ≤ ([rM] : List (Fin a)).length :=
          nodup_length_le_of_subset ((nodup_elems Fm).filter _) (fun v hv => by simp [hl1_sub v hv])
        simpa using h
      have hl2_le : l2.length ≤ 1 := by
        have h : l2.length ≤ ([rM] : List (Fin a)).length :=
          nodup_length_le_of_subset ((nodup_elems (VBrOnly D.forest Fm)).filter _) (fun v hv => by simp [hl2_sub v hv])
        simpa using h
      have hdisj : l1.length = 0 ∨ l2.length = 0 := by
        cases h1 : l1 with
        | nil => exact Or.inl rfl
        | cons v1 _ =>
          cases h2 : l2 with
          | nil => exact Or.inr rfl
          | cons v2 _ =>
            have hv1 : v1 ∈ l1 := h1 ▸ List.mem_cons_self ..
            have hv2 : v2 ∈ l2 := h2 ▸ List.mem_cons_self ..
            have heq : v1 = v2 := (hl1_sub v1 hv1).trans (hl2_sub v2 hv2).symm
            subst heq
            simp only [l1, l2, List.mem_filter, mem_elems, decide_eq_true_eq] at hv1 hv2
            exact False.elim (hv2.1.2 hv1.1)
      have hb1 : ∀ v ∈ l1,
          (buildBucketVT D (t + 1) (1 - (N.length - (t + 1))) P (M_at D m v) [VTCutSpec.copyAbove v]).length ≤
          innerJCap (t + 1) P.length (min 2 P.length) (2 - (N.length - (t + 1))) := by
        intro v _
        have hwall : ∀ sp ∈ ([VTCutSpec.copyAbove v] : List (VTCutSpec a)),
            setCard (evalVTCut D sp).wall ≤ t + 1 := by
          intro sp hsp; simp at hsp; subst hsp
          exact evalVTCut_wall_le_t_plus_1 D _ (fun _ _ h => by cases h)
        have hb := buildBucketVT_length_le D (t + 1) (1 - (N.length - (t + 1))) P (M_at D m v) _
          hP_nd (fun x hx => (List.mem_filter.mp hx).1) ((nodup_elems m.pos).filter _) hwall
        have hlen1 : (M_at D m v).length ≤ min 2 P.length :=
          Nat.le_min.mpr ⟨Nat.le_trans (M_at_length_le_one D m v) (by omega),
            List.length_filter_le _ _⟩
        have hm := innerJCap_mono (cap := t + 1) (p := P.length) hlen1 (by omega : 1 - (N.length - (t + 1)) ≤ 2 - (N.length - (t + 1)))
        simpa using Nat.le_trans (by simpa using hb) hm
      have hb2 : ∀ v ∈ l2,
          (buildBucketVT D (t + 1) (2 - (N.length - (t + 1))) P (M_br D m v) [VTCutSpec.copyAbove v]).length ≤
          innerJCap (t + 1) P.length (min 2 P.length) (2 - (N.length - (t + 1))) := by
        intro v _
        have hwall : ∀ sp ∈ ([VTCutSpec.copyAbove v] : List (VTCutSpec a)),
            setCard (evalVTCut D sp).wall ≤ t + 1 := by
          intro sp hsp; simp at hsp; subst hsp
          exact evalVTCut_wall_le_t_plus_1 D _ (fun _ _ h => by cases h)
        have hb := buildBucketVT_length_le D (t + 1) (2 - (N.length - (t + 1))) P (M_br D m v) _
          hP_nd (fun x hx => (List.mem_filter.mp hx).1) ((nodup_elems m.pos).filter _) hwall
        have hlen2 : (M_br D m v).length ≤ min 2 P.length :=
          Nat.le_min.mpr ⟨M_br_length_le_two D hbin m v, List.length_filter_le _ _⟩
        have hm := innerJCap_mono (cap := t + 1) (p := P.length) (j1 := 2 - (N.length - (t + 1))) hlen2 (Nat.le_refl _)
        simpa using Nat.le_trans (by simpa using hb) hm
      have hf1 := flatMap_length_le l1 _ _ hb1
      have hf2 := flatMap_length_le l2 _ _ hb2
      have hL1 : (l1.flatMap (fun v =>
          buildBucketVT D (t + 1) (1 - (N.length - (t + 1))) P (M_at D m v) [VTCutSpec.copyAbove v])).length ≤
          l1.length * innerJCap (t + 1) P.length (min 2 P.length) (2 - (N.length - (t + 1))) := hf1
      have hL2 : (l2.flatMap (fun v =>
          buildBucketVT D (t + 1) (2 - (N.length - (t + 1))) P (M_br D m v) [VTCutSpec.copyAbove v])).length ≤
          l2.length * innerJCap (t + 1) P.length (min 2 P.length) (2 - (N.length - (t + 1))) := hf2
      rcases hdisj with h0 | h0
      · rw [h0, Nat.zero_mul] at hL1
        have hM2 := Nat.mul_le_mul_right (innerJCap (t + 1) P.length (min 2 P.length) (2 - (N.length - (t + 1)))) hl2_le
        simp only [Nat.one_mul] at hM2
        exact Nat.le_trans (Nat.add_le_add hL1 hL2) (by omega)
      · rw [h0, Nat.zero_mul] at hL2
        have hM1 := Nat.mul_le_mul_right (innerJCap (t + 1) P.length (min 2 P.length) (2 - (N.length - (t + 1)))) hl1_le
        simp only [Nat.one_mul] at hM1
        exact Nat.le_trans (Nat.add_le_add hL1 hL2) (by omega)
    · simp
  have hT3 : (if N.length ≤ t + 4 then
      (vEdges D.forest Fm).flatMap (fun e =>
        buildBucketVT D (t + 1) (3 - (N.length - (t + 1))) P (M_edge D m e.1 e.2) [VTCutSpec.copyBelow e.1 e.2])
      else []).length ≤
      if N.length ≤ t + 4 then
        linBound (2 * (P.length + N.length) - 2) 3 (3 * P.length) (fun r => innerJCap (t + 1) P.length r (3 - (N.length - (t + 1))))
      else 0 := by
    split
    · rw [flatMap_length_eq_sum]
      have hterm : ∀ e ∈ vEdges D.forest Fm,
          (buildBucketVT D (t + 1) (3 - (N.length - (t + 1))) P (M_edge D m e.1 e.2) [VTCutSpec.copyBelow e.1 e.2]).length ≤
          innerJCap (t + 1) P.length (M_edge D m e.1 e.2).length (3 - (N.length - (t + 1))) := by
        intro e _
        have hwall : ∀ sp ∈ ([VTCutSpec.copyBelow e.1 e.2] : List (VTCutSpec a)),
            setCard (evalVTCut D sp).wall ≤ t + 1 := by
          intro sp hsp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsp
          subst hsp
          exact evalVTCut_wall_le_t_plus_1 D _ (fun _ _ h => by cases h)
        have hb := buildBucketVT_length_le D (t + 1) (3 - (N.length - (t + 1))) P (M_edge D m e.1 e.2) _
          hP_nd (fun x hx => (List.mem_filter.mp hx).1) ((nodup_elems m.pos).filter _) hwall
        simpa using hb
      have hsum3 : ((vEdges D.forest Fm).map fun e =>
          (buildBucketVT D (t + 1) (3 - (N.length - (t + 1))) P (M_edge D m e.1 e.2) [VTCutSpec.copyBelow e.1 e.2]).length).sum ≤
          ((vEdges D.forest Fm).map fun e => innerJCap (t + 1) P.length (M_edge D m e.1 e.2).length (3 - (N.length - (t + 1)))).sum := by
        generalize vEdges D.forest Fm = l at hterm ⊢
        induction l with
        | nil => simp
        | cons e tl ih =>
          simp only [List.map_cons, List.sum_cons]
          have := hterm e (List.mem_cons_self ..)
          have := ih (fun w hw => hterm w (List.mem_cons_of_mem e hw))
          omega
      exact Nat.le_trans hsum3
        (sum_le_linBound (vEdges D.forest Fm) (fun e => (M_edge D m e.1 e.2).length)
          (fun r => innerJCap (t + 1) P.length r (3 - (N.length - (t + 1))))
          (2 * (P.length + N.length) - 2) 3 (3 * P.length) hE_len
          (fun e he => M_edge_length_le_three D hbin m (vPar_some (mem_vEdges.mp he).2).1)
          (M_edge_sum_le D hbin m))
    · simp
  have hT4 : (if N.length ≤ 2 * t + 3 then
      (vEdges D.forest Fm).flatMap (fun e =>
        buildBucketVT D (2 * t) (3 - (N.length - 2 * t)) P (M_edge D m e.1 e.2) [VTCutSpec.bridge e.1 e.2])
      else []).length ≤
      if N.length ≤ 2 * t + 3 then
        linBound (2 * (P.length + N.length) - 2) 3 (3 * P.length) (fun r => innerJCap (2 * t) P.length r (3 - (N.length - 2 * t)))
      else 0 := by
    split
    · rw [flatMap_length_eq_sum]
      have hterm : ∀ e ∈ vEdges D.forest Fm,
          (buildBucketVT D (2 * t) (3 - (N.length - 2 * t)) P (M_edge D m e.1 e.2) [VTCutSpec.bridge e.1 e.2]).length ≤
          innerJCap (2 * t) P.length (M_edge D m e.1 e.2).length (3 - (N.length - 2 * t)) := by
        intro e _
        have hwall : ∀ sp ∈ ([VTCutSpec.bridge e.1 e.2] : List (VTCutSpec a)),
            setCard (evalVTCut D sp).wall ≤ 2 * t := by
          intro sp hsp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsp
          subst hsp
          exact evalVTCut_bridge_wall_le_2t ht D e.1 e.2
        have hb := buildBucketVT_length_le D (2 * t) (3 - (N.length - 2 * t)) P (M_edge D m e.1 e.2) _
          hP_nd (fun x hx => (List.mem_filter.mp hx).1) ((nodup_elems m.pos).filter _) hwall
        simpa using hb
      have hsum4 : ((vEdges D.forest Fm).map fun e =>
          (buildBucketVT D (2 * t) (3 - (N.length - 2 * t)) P (M_edge D m e.1 e.2) [VTCutSpec.bridge e.1 e.2]).length).sum ≤
          ((vEdges D.forest Fm).map fun e => innerJCap (2 * t) P.length (M_edge D m e.1 e.2).length (3 - (N.length - 2 * t))).sum := by
        generalize vEdges D.forest Fm = l at hterm ⊢
        induction l with
        | nil => simp
        | cons e tl ih =>
          simp only [List.map_cons, List.sum_cons]
          have := hterm e (List.mem_cons_self ..)
          have := ih (fun w hw => hterm w (List.mem_cons_of_mem e hw))
          omega
      exact Nat.le_trans hsum4
        (sum_le_linBound (vEdges D.forest Fm) (fun e => (M_edge D m e.1 e.2).length)
          (fun r => innerJCap (2 * t) P.length r (3 - (N.length - 2 * t)))
          (2 * (P.length + N.length) - 2) 3 (3 * P.length) hE_len
          (fun e he => M_edge_length_le_three D hbin m (vPar_some (mem_vEdges.mp he).2).1)
          (M_edge_sum_le D hbin m))
    · simp
  have hT5 : (if P.length + N.length = 4 * t + 2 ∧ 2 * t ≤ P.length ∧ P.length ≤ 2 * t + 3 ∧
       2 * t - 1 ≤ N.length ∧ N.length ≤ 2 * t + 2 then
      let jOut := P.length - 2 * t
      (vEdges D.forest Fm).flatMap (fun e =>
        (sublistsLen jOut (M_edge D m e.1 e.2)).flatMap fun outSub =>
          let uList := P.filter (fun v => decide (v ∉ outSub))
          let U : VertexSet n := fun v => v ∈ uList
          (choices (hitFibers (evalVTCut D (.bridge e.1 e.2)) U)).flatMap fun oList =>
            oList.map fun zStar => CandVT.tight e.1 e.2 uList oList zStar)
      else []).length ≤
      if P.length + N.length = 4 * t + 2 ∧ 2 * t ≤ P.length ∧ P.length ≤ 2 * t + 3 ∧
         2 * t - 1 ≤ N.length ∧ N.length ≤ 2 * t + 2 then
        let jOut := P.length - 2 * t
        2 * t *
          (if jOut = 0 then 2 * (P.length + N.length) - 2
           else if jOut ≤ 2 then min ((2 * (P.length + N.length) - 2) * fastBinom 3 jOut) (3 * P.length)
           else min (2 * (P.length + N.length) - 2) P.length)
      else 0 := by
    split
    · rename_i hcond
      obtain ⟨_, hP_lo, hP_hi, _, _⟩ := hcond
      let jOut := P.length - 2 * t
      have hjOut_le3 : jOut ≤ 3 := by omega
      rw [flatMap_length_eq_sum]
      -- Each edge `e` contributes `≤ 2 * t * fastBinom (M_edge D m e.1 e.2).length jOut`!
      have hedge_le : ∀ e ∈ vEdges D.forest Fm,
          ((sublistsLen jOut (M_edge D m e.1 e.2)).flatMap fun outSub =>
            let uList := P.filter (fun v => decide (v ∉ outSub))
            let U : VertexSet n := fun v => v ∈ uList
            (choices (hitFibers (evalVTCut D (.bridge e.1 e.2)) U)).flatMap fun oList =>
              oList.map fun zStar => CandVT.tight e.1 e.2 uList oList zStar).length ≤
          2 * t * fastBinom (M_edge D m e.1 e.2).length jOut := by
        intro e _
        have hsub_len : (sublistsLen jOut (M_edge D m e.1 e.2)).length =
            fastBinom (M_edge D m e.1 e.2).length jOut := by
          rw [sublistsLen_length, binom_eq_fastBinom]
        rw [Nat.mul_comm, ← hsub_len]
        apply flatMap_length_le (sublistsLen jOut (M_edge D m e.1 e.2)) _ (2 * t)
        intro outSub houtSub
        have hout_len : outSub.length = jOut := mem_sublistsLen_length houtSub
        have hout_nd : outSub.Nodup := mem_sublistsLen_nodup ((nodup_elems m.pos).filter _) houtSub
        have hout_subP : outSub ⊆ P := fun z hz => (List.mem_filter.mp (mem_sublistsLen_sub houtSub hz)).1
        let uList := P.filter (fun v => decide (v ∉ outSub))
        let U : VertexSet n := fun v => v ∈ uList
        have hu_len_eq : (elems U).length = uList.length := by
          have h1 := nodup_length_le_of_subset (nodup_elems U) (fun v hv => by
            simp only [elems, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hv; exact hv)
          have h2 : uList.length ≤ (elems U).length :=
            nodup_length_le_of_subset (hP_nd.filter _) (fun v hv => by simp [elems, U, hv])
          omega
        have hu_len : (elems U).length = 2 * t := by
          rw [hu_len_eq, filter_compl_length hP_nd hout_nd hout_subP, hout_len]
          omega
        -- Each `oList ∈ choices (hitFibers ...)` has length `(hitFibers ...).length = (elems U).length = 2 * t`!
        have hch_len : (choices (hitFibers (evalVTCut D (.bridge e.1 e.2)) U)).length ≤ 1 := by
          rw [choices_length]
          have hlen_cs : ((hitFibers (evalVTCut D (.bridge e.1 e.2)) U).map List.length).length = 2 * t := by
            simp [hitFibers, hu_len]
          have hbp := prod_le_balProd ((hitFibers (evalVTCut D (.bridge e.1 e.2)) U).map List.length) (2 * t)
            (Nat.le_trans (hitFibers_sum_le (evalVTCut D (.bridge e.1 e.2)) U)
              (evalVTCut_bridge_wall_le_2t ht D e.1 e.2))
          rw [hlen_cs] at hbp
          have hbp1 : balProd (2 * t) (2 * t) = 1 := by
            have hgen : ∀ k, balProd k k = 1 := by
              intro k
              induction k with
              | zero => rfl
              | succ k ih =>
                dsimp [balProd]
                have hdiv : (k + 1) / (k + 1) = 1 := Nat.div_self (by omega)
                rw [hdiv, Nat.one_mul, Nat.add_sub_cancel]
                exact ih
            exact hgen (2 * t)
          omega
        have hflat := flatMap_length_le (choices (hitFibers (evalVTCut D (.bridge e.1 e.2)) U))
          (fun oList => oList.map fun zStar => CandVT.tight e.1 e.2 uList oList zStar) (2 * t) (by
            intro oList hoList
            rw [List.length_map, mem_choices_length hoList]
            simp [hitFibers, hu_len])
        exact Nat.le_trans hflat (by have := Nat.mul_le_mul_right (2 * t) hch_len; omega)
      have hsum5 : ((vEdges D.forest Fm).map fun e =>
          ((sublistsLen jOut (M_edge D m e.1 e.2)).flatMap fun outSub =>
            let uList := P.filter (fun v => decide (v ∉ outSub))
            let U : VertexSet n := fun v => v ∈ uList
            (choices (hitFibers (evalVTCut D (.bridge e.1 e.2)) U)).flatMap fun oList =>
              oList.map fun zStar => CandVT.tight e.1 e.2 uList oList zStar).length).sum ≤
          2 * t * ((vEdges D.forest Fm).map fun e => fastBinom (M_edge D m e.1 e.2).length jOut).sum := by
        generalize vEdges D.forest Fm = l at hedge_le ⊢
        induction l with
        | nil => simp
        | cons e tl ih =>
          simp only [List.map_cons, List.sum_cons]
          have h1 := hedge_le e (List.mem_cons_self ..)
          have h2 := ih (fun w hw => hedge_le w (List.mem_cons_of_mem e hw))
          rw [Nat.mul_add]
          exact Nat.add_le_add h1 h2
      refine Nat.le_trans hsum5 (Nat.mul_le_mul_left (2 * t) ?_)
      have hrmax : ∀ e ∈ vEdges D.forest Fm, (M_edge D m e.1 e.2).length ≤ 3 :=
        fun e he => M_edge_length_le_three D hbin m (vPar_some (mem_vEdges.mp he).2).1
      have hrsum : ((vEdges D.forest Fm).map fun e => (M_edge D m e.1 e.2).length).sum ≤ 3 * P.length :=
        M_edge_sum_le D hbin m
      by_cases hj0 : jOut = 0
      · rw [if_pos hj0]
        have h1 : ((vEdges D.forest Fm).map fun e => fastBinom (M_edge D m e.1 e.2).length 0).sum =
            (vEdges D.forest Fm).length := by
          generalize vEdges D.forest Fm = l
          induction l with
          | nil => rfl
          | cons e tl ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
            have : fastBinom (M_edge D m e.1 e.2).length 0 = 1 := by
              rw [← binom_eq_fastBinom]; cases (M_edge D m e.1 e.2).length <;> rfl
            omega
        rw [hj0, h1]; exact hE_len
      · rw [if_neg hj0]
        by_cases hj2 : jOut ≤ 2
        · rw [if_pos hj2]
          apply Nat.le_min.mpr
          constructor
          · -- `∑ fastBinom r_e jOut ≤ E * fastBinom 3 jOut`
            have hmono : ∀ r ≤ 3, fastBinom r jOut ≤ fastBinom 3 jOut := by
              intro r hr
              have : jOut = 1 ∨ jOut = 2 := by omega
              rcases this with h1 | h2
              · rw [h1]; rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl <;> decide
              · rw [h2]; rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl <;> decide
            have hle_e : ((vEdges D.forest Fm).map fun e => fastBinom (M_edge D m e.1 e.2).length jOut).sum ≤
                (vEdges D.forest Fm).length * fastBinom 3 jOut := by
              generalize vEdges D.forest Fm = l at hrmax ⊢
              induction l with
              | nil => simp
              | cons e tl ih =>
                simp only [List.map_cons, List.sum_cons, List.length_cons]
                have := hmono _ (hrmax e (List.mem_cons_self ..))
                have := ih (fun w hw => hrmax w (List.mem_cons_of_mem e hw))
                rw [Nat.add_mul, Nat.one_mul]; omega
            exact Nat.le_trans hle_e (Nat.mul_le_mul_right _ hE_len)
          · -- `∑ fastBinom r_e jOut ≤ ∑ r_e ≤ 3 * P.length`
            have hle_r : ∀ r ≤ 3, fastBinom r jOut ≤ r := by
              intro r hr
              have : jOut = 1 ∨ jOut = 2 := by omega
              rcases this with h1 | h2
              · rw [h1]; rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl <;> decide
              · rw [h2]; rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl <;> decide
            have hle_s : ((vEdges D.forest Fm).map fun e => fastBinom (M_edge D m e.1 e.2).length jOut).sum ≤
                ((vEdges D.forest Fm).map fun e => (M_edge D m e.1 e.2).length).sum := by
              generalize vEdges D.forest Fm = l at hrmax ⊢
              induction l with
              | nil => simp
              | cons e tl ih =>
                simp only [List.map_cons, List.sum_cons]
                have := hle_r _ (hrmax e (List.mem_cons_self ..))
                have := ih (fun w hw => hrmax w (List.mem_cons_of_mem e hw))
                omega
            exact Nat.le_trans hle_s hrsum
        · rw [if_neg hj2]
          have hj3 : jOut = 3 := by omega
          rw [hj3]
          apply Nat.le_min.mpr
          constructor
          · have hle1 : ∀ r ≤ 3, fastBinom r 3 ≤ 1 := by
              intro r hr; rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl <;> decide
            have hle_e : ((vEdges D.forest Fm).map fun e => fastBinom (M_edge D m e.1 e.2).length 3).sum ≤
                (vEdges D.forest Fm).length := by
              generalize vEdges D.forest Fm = l at hrmax ⊢
              induction l with
              | nil => simp
              | cons e tl ih =>
                simp only [List.map_cons, List.sum_cons, List.length_cons]
                have := hle1 _ (hrmax e (List.mem_cons_self ..))
                have := ih (fun w hw => hrmax w (List.mem_cons_of_mem e hw))
                omega
            exact Nat.le_trans hle_e hE_len
          · have hle3 : ∀ r ≤ 3, 3 * fastBinom r 3 ≤ r := by
              intro r hr; rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl <;> decide
            have hle_s : 3 * ((vEdges D.forest Fm).map fun e => fastBinom (M_edge D m e.1 e.2).length 3).sum ≤
                ((vEdges D.forest Fm).map fun e => (M_edge D m e.1 e.2).length).sum := by
              generalize vEdges D.forest Fm = l at hrmax ⊢
              induction l with
              | nil => simp
              | cons e tl ih =>
                simp only [List.map_cons, List.sum_cons]
                have := hle3 _ (hrmax e (List.mem_cons_self ..))
                have := ih (fun w hw => hrmax w (List.mem_cons_of_mem e hw))
                rw [Nat.mul_add]; omega
            omega
    · simp
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hT1 hT2) hTRoot) hT3) hT4) hT5

end LocalAnchorsAndCands



/-! ## Section 5: Anchor Addition, Binary Virtual-Tree Compression Scheme, and Uniform `K = 6` -/

section VirtualTreeScheme

/-- Augment a subsample `S₀ ⊆ s` with additional vertices `al` from `s`. -/
def addVerts {n : Nat} (s S₀ : Sample n) (hsub : Subsample s S₀) (al : List (Fin n)) : Sample n :=
  ⟨fun y => S₀.pos y ∨ (y ∈ al ∧ s.pos y),
   fun y => S₀.neg y ∨ (y ∈ al ∧ s.neg y),
   fun y ⟨hp, hn⟩ => s.disjoint y ⟨hp.elim (hsub.1 y) And.right, hn.elim (hsub.2 y) And.right⟩⟩

private theorem subsample_addVerts {n : Nat} (s S₀ : Sample n) (hsub : Subsample s S₀)
    (al : List (Fin n)) : Subsample s (addVerts s S₀ hsub al) :=
  ⟨fun y h => h.elim (hsub.1 y) And.right, fun y h => h.elim (hsub.2 y) And.right⟩

private theorem subsample_trans {n : Nat} {s1 s2 s3 : Sample n}
    (h12 : Subsample s1 s2) (h23 : Subsample s2 s3) : Subsample s1 s3 :=
  ⟨fun y h => h12.1 y (h23.1 y h), fun y h => h12.2 y (h23.2 y h)⟩

private theorem sampleHomes_mono {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {s m : Sample n} (hsub : Subsample s m) :
    ∀ u, sampleHomes D m u → sampleHomes D s u := by
  intro u ⟨x, hx, hxu⟩
  exact ⟨x, hx.elim (fun hp => Or.inl (hsub.1 x hp)) (fun hn => Or.inr (hsub.2 x hn)), hxu⟩

private theorem activeSub_mono {a : Nat} (F : ForestWitness a a) {S1 S2 : VertexSet a}
    (hsub : ∀ u, S1 u → S2 u) {v : Fin a} (h : ActiveSub F S1 v) : ActiveSub F S2 v :=
  let ⟨u, hu, huv⟩ := h; ⟨u, hsub u hu, huv⟩

private theorem isBranch_mono {a : Nat} (F : ForestWitness a a) {S1 S2 : VertexSet a}
    (hsub : ∀ u, S1 u → S2 u) {v : Fin a} (h : IsBranch F S1 v) : IsBranch F S2 v :=
  let ⟨c1, c2, hne, hp1, hp2, ha1, ha2⟩ := h
  ⟨c1, c2, hne, hp1, hp2, activeSub_mono F hsub ha1, activeSub_mono F hsub ha2⟩

private theorem vPar_none_of_sub {a : Nat} (F : ForestWitness a a) {S1 S2 : VertexSet a}
    (hsub : ∀ u, S1 u → S2 u) {v : Fin a} (h : vPar F S2 v = none) :
    vPar F S1 v = none := by
  cases hp : vPar F S1 v with
  | none => rfl
  | some w =>
    have hw := vPar_some hp
    exact False.elim (vPar_none h w hw.1 (vTree_mono hsub _ hw.2.1))

private theorem vEdge_of_sub {a : Nat} (F : ForestWitness a a) {S1 S2 : VertexSet a}
    (hsub : ∀ u, S1 u → S2 u) {pHi pLo : Fin a}
    (he : (pHi, pLo) ∈ vEdges F S2) (hHi : VTree F S1 pHi) (hLo : VTree F S1 pLo) :
    (pHi, pLo) ∈ vEdges F S1 := by
  have hv := mem_vEdges.mp he
  have hvp := vPar_some hv.2
  rw [mem_vEdges]
  refine ⟨hLo, ?_⟩
  rw [vPar_eq_some_iff]
  refine ⟨hvp.1, hHi, fun w h1 h2 hw1 => hvp.2.2 w h1 h2 (vTree_mono hsub _ hw1)⟩

/-- Anchor a single node `v ∈ sampleHomes D s` with `≤ 1` extra vertex. -/
private theorem anchor_node {n t a : Nat} {G : Graph n}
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

/-- Anchor a branch-only node `v ∈ VBrOnly D.forest (sampleHomes D s)` with `≤ 2` extra vertices. -/
private theorem anchor_branch {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {s S₀ : Sample n} (hsub : Subsample s S₀)
    {v : Fin a} (hv : VBrOnly D.forest (sampleHomes D s) v) :
    ∃ al : List (Fin n), al.Nodup ∧ al.length ≤ 2 ∧
      (∀ x ∈ al, (s.pos x ∨ s.neg x) ∧ ¬ (S₀.pos x ∨ S₀.neg x) ∧ StrictAncestor D.forest v (home D x)) ∧
      VBrOnly D.forest (sampleHomes D (addVerts s S₀ hsub al)) v ∧
      (∀ x ∈ al, (addVerts s S₀ hsub al).pos x → x ∈ M_br D (addVerts s S₀ hsub al) v) ∧
      (∀ x ∈ al, ∃ q, ParentStep D.forest v q ∧ InSubtree D.forest q (home D x) ∧
        (∀ y, (S₀.pos y ∨ S₀.neg y) → ¬ InSubtree D.forest q (home D y)) ∧
        (∀ y ∈ al, InSubtree D.forest q (home D y) → y = x)) ∧
      (al.length = 2 → ∀ (S₀' : Sample n) (hsub' : Subsample S₀ S₀'),
        VBrOnly D.forest (sampleHomes D (addVerts s S₀' (subsample_trans hsub hsub') al)) v) := by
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
  have hmem_m : ∀ (S₀' : Sample n) (hsub1 : Subsample s S₀') {x : Fin n},
      x ∈ al → s.pos x ∨ s.neg x →
      (addVerts s S₀' hsub1 al).pos x ∨ (addVerts s S₀' hsub1 al).neg x := by
    intro S₀' hsub1 x hx hsx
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
      fun h => hnotF (sampleHomes_mono D (subsample_addVerts s S₀ hsub al) v h)⟩
    · by_cases h1 : ActiveSub D.forest (sampleHomes D S₀) c1
      · obtain ⟨w, ⟨y, hy, hyw⟩, hcw⟩ := h1
        exact ⟨w, ⟨y, hy.elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h)), hyw⟩, hcw⟩
      · have ha1_mem : a1 ∈ al := List.mem_append.mpr (Or.inl (by dsimp [al1]; rw [if_neg h1]; exact List.mem_cons_self ..))
        exact ⟨home D a1, ⟨a1, hmem_m S₀ hsub ha1_mem ha1_s, rfl⟩, ha1_in⟩
    · by_cases h2 : ActiveSub D.forest (sampleHomes D S₀) c2
      · obtain ⟨w, ⟨y, hy, hyw⟩, hcw⟩ := h2
        exact ⟨w, ⟨y, hy.elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h)), hyw⟩, hcw⟩
      · have ha2_mem : a2 ∈ al := List.mem_append.mpr (Or.inr (by dsimp [al2]; rw [if_neg h2]; exact List.mem_cons_self ..))
        exact ⟨home D a2, ⟨a2, hmem_m S₀ hsub ha2_mem ha2_s, rfl⟩, ha2_in⟩
  refine ⟨al, hal_nd, hal_len, hal_in_s, hbr_m, hMbr, hq_prop, ?_⟩
  intro hlen2 S₀' hsub'
  have hnot1 : ¬ ActiveSub D.forest (sampleHomes D S₀) c1 := by
    intro h1; dsimp [al, al1, al2] at hlen2; rw [if_pos h1] at hlen2; split at hlen2 <;> simp at hlen2
  have hnot2 : ¬ ActiveSub D.forest (sampleHomes D S₀) c2 := by
    intro h2; dsimp [al, al1, al2] at hlen2; rw [if_pos h2] at hlen2; split at hlen2 <;> simp at hlen2
  have ha1_mem : a1 ∈ al := List.mem_append.mpr (Or.inl (by dsimp [al1]; rw [if_neg hnot1]; exact List.mem_cons_self ..))
  have ha2_mem : a2 ∈ al := List.mem_append.mpr (Or.inr (by dsimp [al2]; rw [if_neg hnot2]; exact List.mem_cons_self ..))
  exact ⟨⟨c1, c2, hc12, hp1, hp2,
    ⟨home D a1, ⟨a1, hmem_m S₀' (subsample_trans hsub hsub') ha1_mem ha1_s, rfl⟩, ha1_in⟩,
    ⟨home D a2, ⟨a2, hmem_m S₀' (subsample_trans hsub hsub') ha2_mem ha2_s, rfl⟩, ha2_in⟩⟩,
    fun h => hnotF (sampleHomes_mono D (subsample_addVerts s S₀' (subsample_trans hsub hsub') al) v h)⟩

/-- Anchor a virtual edge `(pHi, pLo) ∈ vEdges D.forest (sampleHomes D s)` with `≤ 3` extra vertices,
    with full tightness-preservation when `al.length = 3`. -/
private theorem anchor_edge {n t a : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {s S₀ : Sample n} (hsub : Subsample s S₀)
    {pHi pLo : Fin a} (he : (pHi, pLo) ∈ vEdges D.forest (sampleHomes D s)) :
    ∃ al : List (Fin n), al.Nodup ∧ al.length ≤ 3 ∧
      (∀ x ∈ al, (s.pos x ∨ s.neg x) ∧ ¬ (S₀.pos x ∨ S₀.neg x)) ∧
      (pHi, pLo) ∈ vEdges D.forest (sampleHomes D (addVerts s S₀ hsub al)) ∧
      (∀ x ∈ al, (addVerts s S₀ hsub al).pos x → x ∈ M_edge D (addVerts s S₀ hsub al) pHi pLo) ∧
      (al.length = 3 → ∀ (S₀' : Sample n) (hsub' : Subsample S₀ S₀'),
        let hsub1 := subsample_trans hsub hsub'
        (pHi, pLo) ∈ vEdges D.forest (sampleHomes D (addVerts s S₀' hsub1 al)) ∧
        ∀ x ∈ al, (addVerts s S₀' hsub1 al).pos x → x ∈ M_edge D (addVerts s S₀' hsub1 al) pHi pLo) := by
  classical
  let Fs := sampleHomes D s
  obtain ⟨hpLo_V, hpLo_par⟩ := mem_vEdges.mp he
  obtain ⟨hstr, hpHi_V, _⟩ := vPar_some hpLo_par
  let qHi := stepToward D.forest pHi pLo
  obtain ⟨hqHi_p, hqHi_lo⟩ := stepToward_spec hstr
  have hstep1 : ∃ alLo : List (Fin n), alLo.Nodup ∧ alLo.length ≤ 2 ∧
      (∀ x ∈ alLo, (s.pos x ∨ s.neg x) ∧ ¬ (S₀.pos x ∨ S₀.neg x) ∧ InSubtree D.forest pLo (home D x)) ∧
      VTree D.forest (sampleHomes D (addVerts s S₀ hsub alLo)) pLo ∧
      (∀ (alHi : List (Fin n)) (S₀' : Sample n) (hsub' : Subsample S₀ S₀'),
        (∀ z ∈ alHi, ¬ InSubtree D.forest pLo (home D z)) →
        let m := addVerts s S₀' (subsample_trans hsub hsub') (alLo ++ alHi)
        (∀ x ∈ alLo, m.pos x → x ∈ M_edge D m pHi pLo) ∧
        (alLo.length = 2 → VTree D.forest (sampleHomes D m) pLo)) := by
    by_cases hFlo : Fs pLo
    · obtain ⟨alLo, hnd, hlen, hins, hnoS0, hFm, _⟩ := anchor_node D hsub hFlo
      refine ⟨alLo, hnd, by omega,
        fun x hx => ⟨(hins x hx).1, (hins x hx).2.1, (hins x hx).2.2 ▸ inSubtree_refl _ _⟩,
        Or.inl hFm, ?_⟩
      intro alHi S₀' hsub' hhi_out m
      refine ⟨?_, fun h => by omega⟩
      intro x hx hxp
      have hxh : home D x = pLo := (hins x hx).2.2
      have hFm_lo : sampleHomes D m pLo := ⟨x, Or.inl hxp, hxh⟩
      simp only [M_edge, List.mem_filter, mem_elems, decide_eq_true_eq]
      refine ⟨hxp, Or.inl ?_⟩
      rw [if_pos hFm_lo]
      simp only [M_at, List.mem_filter, mem_elems, decide_eq_true_eq]
      refine ⟨hxp, hxh, ?_⟩
      intro y hy hyv
      rcases hy with (hS0' | ⟨hyal, _⟩) | (hS0' | ⟨hyal, _⟩)
      · exact False.elim (hnoS0 x hx y (Or.inl (hsub'.1 y hS0')) hyv)
      · rcases List.mem_append.mp hyal with h1 | h2
        · cases hall : alLo with
          | nil => rw [hall] at hx; nomatch hx
          | cons a0 tl =>
            cases tl with
            | nil => rw [hall] at hx h1; simp at hx h1; rw [hx, h1]
            | cons _ _ => rw [hall] at hlen; simp at hlen
        · exact False.elim (hhi_out y h2 (hyv ▸ inSubtree_refl _ _))
      · exact False.elim (hnoS0 x hx y (Or.inr (hsub'.2 y hS0')) hyv)
      · rcases List.mem_append.mp hyal with h1 | h2
        · cases hall : alLo with
          | nil => rw [hall] at hx; nomatch hx
          | cons a0 tl =>
            cases tl with
            | nil => rw [hall] at hx h1; simp at hx h1; rw [hx, h1]
            | cons _ _ => rw [hall] at hlen; simp at hlen
        · exact False.elim (hhi_out y h2 (hyv ▸ inSubtree_refl _ _))
    · have hBrLo : VBrOnly D.forest Fs pLo := ⟨hpLo_V.resolve_left hFlo, hFlo⟩
      obtain ⟨alLo, hnd, hlen, hins, hFm, _, hq_prop, hlen2_br⟩ := anchor_branch D hsub hBrLo
      refine ⟨alLo, hnd, hlen,
        fun x hx => ⟨(hins x hx).1, (hins x hx).2.1, Or.inr (hins x hx).2.2⟩,
        Or.inr hFm.1, ?_⟩
      intro alHi S₀' hsub' hhi_out m
      have hnotFm_lo : ¬ sampleHomes D m pLo := fun h =>
        hFlo (sampleHomes_mono D (subsample_addVerts s S₀' (subsample_trans hsub hsub') (alLo ++ alHi)) pLo h)
      refine ⟨?_, ?_⟩
      · intro x hx hxp
        obtain ⟨q, hqp, hqx, hqS0, hqal⟩ := hq_prop x hx
        simp only [M_edge, List.mem_filter, mem_elems, decide_eq_true_eq]
        refine ⟨hxp, Or.inl ?_⟩
        rw [if_neg hnotFm_lo]
        simp only [M_br, List.mem_filter, mem_elems, decide_eq_true_eq]
        refine ⟨hxp, q, hqp, hqx, ?_⟩
        intro y hy hyq
        have hy_lo : InSubtree D.forest pLo (home D y) := inSubtree_trans (inSubtree_of_parent hqp) hyq
        rcases hy with (hS0' | ⟨hyal, _⟩) | (hS0' | ⟨hyal, _⟩)
        · exact False.elim (hqS0 y (Or.inl (hsub'.1 y hS0')) hyq)
        · rcases List.mem_append.mp hyal with h1 | h2
          · exact hqal y h1 hyq
          · exact False.elim (hhi_out y h2 hy_lo)
        · exact False.elim (hqS0 y (Or.inr (hsub'.2 y hS0')) hyq)
        · rcases List.mem_append.mp hyal with h1 | h2
          · exact hqal y h1 hyq
          · exact False.elim (hhi_out y h2 hy_lo)
      · intro h2
        have hbr' := hlen2_br h2 S₀' hsub'
        have hsub_m : ∀ u, sampleHomes D (addVerts s S₀' (subsample_trans hsub hsub') alLo) u →
            sampleHomes D m u := by
          intro u ⟨y, hy, hyu⟩
          refine ⟨y, ?_, hyu⟩
          rcases hy with (h1 | ⟨h1, h2⟩) | (h1 | ⟨h1, h2⟩)
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr ⟨List.mem_append.mpr (Or.inl h1), h2⟩)
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr ⟨List.mem_append.mpr (Or.inl h1), h2⟩)
        exact Or.inr (isBranch_mono D.forest hsub_m hbr'.1)
  obtain ⟨alLo, hndLo, hlenLo, hinsLo, hVLo, hlo_props⟩ := hstep1
  have hstep2 : ∃ alHi : List (Fin n), alHi.Nodup ∧ alHi.length ≤ 1 ∧
      (∀ z ∈ alHi, (s.pos z ∨ s.neg z) ∧ ¬ (S₀.pos z ∨ S₀.neg z) ∧ ¬ InSubtree D.forest qHi (home D z)) ∧
      VTree D.forest (sampleHomes D (addVerts s S₀ hsub (alLo ++ alHi))) pHi ∧
      (∀ (S₀' : Sample n) (hsub' : Subsample S₀ S₀'),
        let m := addVerts s S₀' (subsample_trans hsub hsub') (alLo ++ alHi)
        (∀ z ∈ alHi, m.pos z → z ∈ M_edge D m pHi pLo) ∧
        (alHi.length = 1 → VTree D.forest (sampleHomes D m) pLo →
          VTree D.forest (sampleHomes D m) pHi)) := by
    by_cases hFhi : Fs pHi
    · by_cases h0 : sampleHomes D S₀ pHi
      · refine ⟨[], List.nodup_nil, by simp, (fun _ h => nomatch h), ?_, ?_⟩
        · obtain ⟨y, hy, hyh⟩ := h0
          exact Or.inl ⟨y, hy.elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h)), hyh⟩
        · intro _ _ _; exact ⟨(fun _ h => nomatch h), fun h => by simp at h⟩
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
        · intro S₀' hsub' m
          have hmem : aHi ∈ alLo ++ [aHi] := List.mem_append.mpr (Or.inr (List.mem_cons_self ..))
          have hFm_hi : sampleHomes D m pHi := by
            refine ⟨aHi, ?_, haHi_h⟩
            rcases haHi_s with hp | hn
            · exact Or.inl (Or.inr ⟨hmem, hp⟩)
            · exact Or.inr (Or.inr ⟨hmem, hn⟩)
          refine ⟨?_, fun _ _ => Or.inl hFm_hi⟩
          intro z hz hzp
          simp at hz; subst hz
          simp only [M_edge, List.mem_filter, mem_elems, decide_eq_true_eq]
          refine ⟨hzp, Or.inr ?_⟩
          rw [if_pos hFm_hi]
          simp only [M_at, List.mem_filter, mem_elems, decide_eq_true_eq]
          refine ⟨hzp, haHi_h, ?_⟩
          intro y hy hyh
          rcases hy with (hS0' | ⟨hyal, _⟩) | (hS0' | ⟨hyal, _⟩)
          · exact False.elim (h0 ⟨y, Or.inl (hsub'.1 y hS0'), hyh⟩)
          · rcases List.mem_append.mp hyal with h1 | h2
            · have hyl := (hinsLo y h1).2.2
              have h1d := strictAncestor_depth_lt hstr
              have h2d := inSubtree_depth_le hyl
              rw [hyh] at h2d; omega
            · simp at h2; exact h2
          · exact False.elim (h0 ⟨y, Or.inr (hsub'.2 y hS0'), hyh⟩)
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
      · refine ⟨[], List.nodup_nil, by simp, (fun _ h => nomatch h), ?_, ?_⟩
        · obtain ⟨w, ⟨y, hy, hyw⟩, hqw⟩ := h0
          have ha_q' : ActiveSub D.forest (sampleHomes D (addVerts s S₀ hsub (alLo ++ []))) q' :=
            ⟨w, ⟨y, hy.elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h)), hyw⟩, hqw⟩
          exact Or.inr ⟨qHi, q', Ne.symm hq'ne, hqHi_p, hq'p, hact_qHi _ (hVLo_sub []), ha_q'⟩
        · intro _ _ _; exact ⟨(fun _ h => nomatch h), fun h => by simp at h⟩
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
        · intro S₀' hsub' m
          have hnotFm_hi : ¬ sampleHomes D m pHi := fun h =>
            hFhi (sampleHomes_mono D (subsample_addVerts s S₀' (subsample_trans hsub hsub') (alLo ++ [aHi])) pHi h)
          have hmem : aHi ∈ alLo ++ [aHi] := List.mem_append.mpr (Or.inr (List.mem_cons_self ..))
          refine ⟨?_, ?_⟩
          · intro z hz hzp
            simp at hz; subst hz
            simp only [M_edge, List.mem_filter, mem_elems, decide_eq_true_eq]
            refine ⟨hzp, Or.inr ?_⟩
            rw [if_neg hnotFm_hi]
            simp only [M_other, List.mem_filter, mem_elems, decide_eq_true_eq]
            refine ⟨hzp, q', hq'ne, hq'p, haHi_in, ?_⟩
            intro y hy hyq'
            rcases hy with (hS0' | ⟨hyal, _⟩) | (hS0' | ⟨hyal, _⟩)
            · exact False.elim (h0 ⟨home D y, ⟨y, Or.inl (hsub'.1 y hS0'), rfl⟩, hyq'⟩)
            · rcases List.mem_append.mp hyal with h1 | h2
              · have hyqHi : InSubtree D.forest qHi (home D y) := inSubtree_trans hqHi_lo (hinsLo y h1).2.2
                exact False.elim (children_subtrees_disjoint hq'p hqHi_p hq'ne hyq' hyqHi)
              · simp at h2; exact h2
            · exact False.elim (h0 ⟨home D y, ⟨y, Or.inr (hsub'.2 y hS0'), rfl⟩, hyq'⟩)
            · rcases List.mem_append.mp hyal with h1 | h2
              · have hyqHi : InSubtree D.forest qHi (home D y) := inSubtree_trans hqHi_lo (hinsLo y h1).2.2
                exact False.elim (children_subtrees_disjoint hq'p hqHi_p hq'ne hyq' hyqHi)
              · simp at h2; exact h2
          · intro _ hVLo'
            have ha_q' : ActiveSub D.forest (sampleHomes D m) q' := by
              refine ⟨home D aHi, ⟨aHi, ?_, rfl⟩, haHi_in⟩
              rcases haHi_s with hp | hn
              · exact Or.inl (Or.inr ⟨hmem, hp⟩)
              · exact Or.inr (Or.inr ⟨hmem, hn⟩)
            exact Or.inr ⟨qHi, q', Ne.symm hq'ne, hqHi_p, hq'p, hact_qHi m hVLo', ha_q'⟩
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
    vEdge_of_sub D.forest (sampleHomes_mono D (subsample_addVerts s S₀ hsub al)) he hVHi hVLo_al
  have hMedge_sub : ∀ (S₀' : Sample n) (hsub' : Subsample S₀ S₀'),
      let m := addVerts s S₀' (subsample_trans hsub hsub') al
      ∀ x ∈ al, m.pos x → x ∈ M_edge D m pHi pLo := by
    intro S₀' hsub' m x hx hxp
    rcases List.mem_append.mp hx with h1 | h2
    · exact (hlo_props alHi S₀' hsub' hhi_not_lo).1 x h1 hxp
    · exact (hhi_props S₀' hsub').1 x h2 hxp
  refine ⟨al, hal_nd, hal_len, hal_in_s, hedge_m,
    hMedge_sub S₀ ⟨fun _ h => h, fun _ h => h⟩, ?_⟩
  intro hlen3 S₀' hsub' hsub1
  have hlenLo2 : alLo.length = 2 := by dsimp [al] at hlen3; rw [List.length_append] at hlen3; omega
  have hlenHi1 : alHi.length = 1 := by dsimp [al] at hlen3; rw [List.length_append] at hlen3; omega
  have hVLo' := (hlo_props alHi S₀' hsub' hhi_not_lo).2 hlenLo2
  have hVHi' := (hhi_props S₀' hsub').2 hlenHi1 hVLo'
  exact ⟨vEdge_of_sub D.forest (sampleHomes_mono D (subsample_addVerts s S₀' hsub1 al)) he hVHi' hVLo',
    hMedge_sub S₀' hsub'⟩

/-- Origin record for the binary virtual-tree compression scheme. -/
structure OriginVT {n t a : Nat} {G : Graph n} (D : TreeDecomposition n t a G) where
  small : Sample n
  cfg : CandVT a n
  hmem : cfg ∈ buildCandsVT D small
  hpos1 : 1 ≤ (elems small.pos).length
  hpos2 : (elems small.pos).length ≤ 2 * t + 3
  hneg : (elems small.neg).length ≤ 2 * t + 3
  htot : (elems small.pos).length + (elems small.neg).length ≤ 4 * t + 2
  c : Fin n
  r : Int
  hleft : match cfg with
    | .normal sp _ _ => (evalVTCut D sp).left c
    | .tight pHi pLo _ _ _ => (evalVTCut D (.bridge pHi pLo)).left c
  hinner : match cfg with
    | .normal sp uList oList =>
      Subset (core (evalVTCut D sp) (fun z => z ∈ oList) (fun v => v ∈ uList)) (Ball G c r)
    | .tight pHi pLo uList oList _ =>
      Subset (core (evalVTCut D (.bridge pHi pLo)) (fun z => z ∈ oList) (fun v => v ∈ uList)) (Ball G c r)
  havoid : ∀ y, small.neg y → ¬ Ball G c r y
  htight : match cfg with
    | .normal _ _ _ => True
    | .tight pHi pLo uList _ zStar =>
      TightAt G (evalVTCut D (.bridge pHi pLo)) (fun v => v ∈ uList) zStar c r

open Classical in
/-- Exact cardinality partition of `addVerts s S₀ hsub al` when `al` is disjoint from `S₀`. -/
private theorem addVerts_pos_neg_bounds {n : Nat} {s S₀ : Sample n} (hsub : Subsample s S₀)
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
        rw [length_filter_cons_decide s.pos a xs, length_filter_cons_decide s.neg a xs, List.length_cons]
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
      nodup_length_le_of_subset (nodup_elems m.pos) (fun x hx => by
        rw [List.mem_append]
        rcases (mem_elems m.pos x).mp hx with hS0 | ⟨hxal, hxp⟩
        · exact Or.inl ((mem_elems S₀.pos x).mpr hS0)
        · exact Or.inr (by simp [posAl, hxal, hxp]))
    have h2 : (elems S₀.pos ++ posAl).length ≤ (elems m.pos).length :=
      nodup_length_le_of_subset hnd (fun x hx => by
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
      nodup_length_le_of_subset (nodup_elems m.neg) (fun x hx => by
        rw [List.mem_append]
        rcases (mem_elems m.neg x).mp hx with hS0 | ⟨hxal, hxn⟩
        · exact Or.inl ((mem_elems S₀.neg x).mpr hS0)
        · exact Or.inr (by simp [negAl, hxal, hxn]))
    have h2 : (elems S₀.neg ++ negAl).length ≤ (elems m.neg).length :=
      nodup_length_le_of_subset hnd (fun x hx => by
        rw [mem_elems]
        rcases List.mem_append.mp hx with h1 | h2
        · exact Or.inl ((mem_elems S₀.neg x).mp h1)
        · simp only [negAl, List.mem_filter, decide_eq_true_eq] at h2
          exact Or.inr h2)
    rw [List.length_append] at h1 h2; omega
  have hsz : sampleSize m = (elems m.pos).length + (elems m.neg).length := by
    have hnd := hnd_append (nodup_elems m.pos) (nodup_elems m.neg) (fun x h1 h2 =>
      m.disjoint x ⟨(mem_elems m.pos x).mp h1, (mem_elems m.neg x).mp h2⟩)
    have h1 : (elems (supp m)).length ≤ (elems m.pos ++ elems m.neg).length :=
      nodup_length_le_of_subset (nodup_elems (supp m)) (fun x hx => by
        rw [List.mem_append]
        rcases (mem_elems (supp m) x).mp hx with hp | hn
        · exact Or.inl ((mem_elems m.pos x).mpr hp)
        · exact Or.inr ((mem_elems m.neg x).mpr hn))
    have h2 : (elems m.pos ++ elems m.neg).length ≤ (elems (supp m)).length :=
      nodup_length_le_of_subset hnd (fun x hx => by
        rw [mem_elems]
        rcases List.mem_append.mp hx with h1 | h2
        · exact Or.inl ((mem_elems m.pos x).mp h1)
        · exact Or.inr ((mem_elems m.neg x).mp h2))
    rw [List.length_append] at h1 h2
    change (elems (supp m)).length = (elems m.pos).length + (elems m.neg).length
    omega
  exact ⟨hpart, hpos_eq, hneg_eq, hsz⟩

/-- Main binary virtual-tree proper compression scheme with `k = 4t + 2` points and
    `b = ceilLog2 (maxStatesVT t)` bits, for every `t ≥ 2`. -/
theorem scheme_vt_4t_plus_2 {n t : Nat} (ht : 2 ≤ t) (base : Fin n)
    (G : Graph n) (tw : TreewidthAtMost G t) :
    Nonempty (ProperCompression n G (4 * t + 2) (ceilLog2 (maxStatesVT t))) := by
  classical
  obtain ⟨a₀, ⟨D₀⟩⟩ := tw
  obtain ⟨a, D, hbin⟩ := exists_binary_tree_decomposition D₀
  let b := ceilLog2 (maxStatesVT t)
  let msgFn (p : OriginVT D) : Msg n :=
    (p.small, encodeIdx b (buildCandsVT D p.small) p.cfg)
  apply of_fibers base msgFn (fun p => Ball G p.c p.r) (fun _ => ⟨_, _, fun _ => Iff.rfl⟩)
  intro s ⟨B, ⟨c, r, hB⟩, hb⟩ ⟨x₀, hx₀⟩
  have hB_eq : B = Ball G c r := funext fun y => propext (hB y)
  subst hB_eq
  have hr_nonneg : 0 ≤ r := (hb.1 x₀ hx₀).1
  let Fs := sampleHomes D s
  have hFs_ne : ∃ u, Fs u := ⟨home D x₀, x₀, Or.inl hx₀, rfl⟩
  -- Helper: assemble a normal `OriginVT` once `sp`, `al` are chosen with `sampleSize m ≤ 4t + 2`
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
          (elems m.pos).length ≤ 2 * t + 3 ∧ (elems m.neg).length ≤ 2 * t + 3 ∧
          (elems m.pos).length + (elems m.neg).length ≤ 4 * t + 2 ∧
          ∀ (oList : List (Fin n)),
            oList ∈ choices (hitFibers (evalVTCut D sp) U) →
            let uList := (elems m.pos).filter (fun v => decide (v ∉ (al.filter fun x => decide (s.pos x))))
            CandVT.normal sp uList oList ∈ buildCandsVT D m),
      ∃ p : OriginVT D, (∃ x, supp (msgFn p).1 x) ∧ Subsample s (msgFn p).1 ∧
        sampleSize (msgFn p).1 ≤ 4 * t + 2 ∧ (msgFn p).2.length ≤ b ∧
        ∀ q, msgFn q = msgFn p → Realizes (Ball G q.c q.r) s := by
    intro sp cap maxAl hcap_le hleft hright hbuild
    let S_cut := evalVTCut D sp
    obtain ⟨O, f, oList, hO_wall, hfp, hlower, hupper, hU_card, hO_eq, hO_mem⟩ :=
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
        nodup_length_le_of_subset (nodup_elems V) (fun y hy => by
          obtain ⟨z, ⟨k, p', _, hit⟩, rfl⟩ := (mem_elems V y).mp hy
          exact List.mem_map.mpr ⟨z, (mem_elems _ _).mpr hit.1, rfl⟩)
      rw [List.length_map] at hc
      exact Nat.le_trans hc hcap_le
    let S₀ : Sample n := ⟨U, V, fun y ⟨hp, hn⟩ => s.disjoint y ⟨hU y hp, hV y hn⟩⟩
    let hsub0 : Subsample s S₀ := ⟨hU, hV⟩
    obtain ⟨al, hal_nd, _, hal_in, hszP, hszN, hszT, hcfg_mem⟩ :=
      hbuild U V hU hV hU_pos hU_cap hV_cap
    let m := addVerts s S₀ hsub0 al
    have ⟨hpart, hpos_eq, hneg_eq, hsz_eq⟩ := addVerts_pos_neg_bounds hsub0 hal_nd hal_in
    dsimp only [S₀] at hpos_eq hneg_eq
    change (elems m.pos).length = (elems U).length + (al.filter (fun x => decide (s.pos x))).length at hpos_eq
    change (elems m.neg).length = (elems V).length + (al.filter (fun x => decide (s.neg x))).length at hneg_eq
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
    have hsz_supp : sampleSize m ≤ 4 * t + 2 := by rw [hsz_eq]; exact hszT
    have hm_ne : ∃ x, supp m x := by
      cases hp : elems m.pos with
      | nil => rw [hp] at hpos1; simp at hpos1
      | cons x _ => exact ⟨x, Or.inl ((mem_elems m.pos x).mp (hp ▸ List.mem_cons_self ..))⟩
    let orig : OriginVT D :=
      ⟨m, CandVT.normal sp uList oList, hcfg_mem oList hO_mem,
       hpos1, hszP, hszN, hszT, c, r, hleft,
       by simpa only [hO_fun_eq, hU_fun_eq] using hupper,
       fun y hz => hb.2 y ((subsample_addVerts s S₀ hsub0 al).2 y hz), trivial⟩
    refine ⟨orig, hm_ne, subsample_addVerts s S₀ hsub0 al, hsz_supp,
      Nat.le_of_eq (encodeIdx_length _ _ _), ?_⟩
    intro orig' heq_msg
    obtain ⟨heq_m, heq_bits⟩ := Prod.mk.inj heq_msg
    change orig'.small = m at heq_m
    cases orig' with
    | mk small' cfg' mem' pos1' pos2' neg' tot' c' r' left' inner' avoid' tight' =>
      dsimp [msgFn, orig] at heq_m heq_bits
      subst heq_m
      have hlen_cands : (buildCandsVT D m).length ≤ 2 ^ b :=
        Nat.le_trans (Nat.le_trans (buildCandsVT_length_le (by omega) D hbin m hpos1)
          (vtStateBound_le_maxStatesVT t hpos1 hszP hszN hszT)) (le_two_pow_ceilLog2 _)
      have hcfg_eq : cfg' = CandVT.normal sp uList oList :=
        encodeIdx_inj hlen_cands mem' (hcfg_mem oList hO_mem) heq_bits
      subst hcfg_eq
      dsimp at left' inner' avoid' ⊢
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
        nodup_length_le_of_subset hout_nd (fun v hv => (hout_iff v).mp hv)
      omega
    have hu_len_eq : ((elems m.pos).filter (fun v => decide (v ∉ outSub))).length = (elems U).length := by
      have h1 : ((elems m.pos).filter (fun v => decide (v ∉ outSub))).length ≤ (elems U).length :=
        nodup_length_le_of_subset ((nodup_elems m.pos).filter _) (fun v hv => by
          rw [mem_elems, ← hU_fun_eq]; exact hv)
      have h2 : (elems U).length ≤ ((elems m.pos).filter (fun v => decide (v ∉ outSub))).length :=
        nodup_length_le_of_subset (nodup_elems U) (fun v hv => by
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
  rcases locate_vt D hbin hFs_ne (home D c) with
    ⟨hbcV, hbcL, hbcR⟩ |
    ⟨rS, hrS_V, hrS_none, hL, hR⟩ |
    ⟨v, q, hvF, hqp, hqin, hL, hR⟩ |
    ⟨pLo, hpLo_V, hpLo_par, hL, hR⟩ |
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
      obtain ⟨al, hal_nd, hal_len, hal_in, _, hvFm, hMat⟩ := anchor_node D hsub0 hvF
      have ⟨hpart, hpos_eq, hneg_eq, hsz_eq⟩ := addVerts_pos_neg_bounds hsub0 hal_nd (fun x hx => ⟨(hal_in x hx).1, (hal_in x hx).2.1⟩)
      change (elems (addVerts s S₀ hsub0 al).pos).length = (elems U).length + _ at hpos_eq
      change (elems (addVerts s S₀ hsub0 al).neg).length = (elems V).length + _ at hneg_eq
      refine ⟨al, hal_nd, hal_len, fun x hx => ⟨(hal_in x hx).1, (hal_in x hx).2.1⟩,
        by omega, by omega, by omega, ?_⟩
      intro oList hoList
      let m := addVerts s S₀ hsub0 al
      change (elems m.pos).length = _ at hpos_eq; change (elems m.neg).length = _ at hneg_eq
      unfold buildCandsVT
      rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append, List.mem_append]
      left; left; left; left; left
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
      obtain ⟨al, hal_nd, hal_len, hal_in, hvFm, hMbr, _, _⟩ := anchor_branch D hsub0 hvBr
      have ⟨hpart, hpos_eq, hneg_eq, hsz_eq⟩ := addVerts_pos_neg_bounds hsub0 hal_nd (fun x hx => ⟨(hal_in x hx).1, (hal_in x hx).2.1⟩)
      change (elems (addVerts s S₀ hsub0 al).pos).length = (elems U).length + _ at hpos_eq
      change (elems (addVerts s S₀ hsub0 al).neg).length = (elems V).length + _ at hneg_eq
      refine ⟨al, hal_nd, hal_len, fun x hx => ⟨(hal_in x hx).1, (hal_in x hx).2.1⟩,
        by omega, by omega, by omega, ?_⟩
      intro oList hoList
      let m := addVerts s S₀ hsub0 al
      change (elems m.pos).length = _ at hpos_eq; change (elems m.neg).length = _ at hneg_eq
      unfold buildCandsVT
      rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append, List.mem_append]
      left; left; left; left; right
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
      obtain ⟨al, hal_nd, hal_len, hal_in, _, hrFm, hMat⟩ := anchor_node D hsub0 hrF
      have ⟨hpart, hpos_eq, hneg_eq, hsz_eq⟩ := addVerts_pos_neg_bounds hsub0 hal_nd (fun x hx => ⟨(hal_in x hx).1, (hal_in x hx).2.1⟩)
      change (elems (addVerts s S₀ hsub0 al).pos).length = (elems U).length + _ at hpos_eq
      change (elems (addVerts s S₀ hsub0 al).neg).length = (elems V).length + _ at hneg_eq
      refine ⟨al, hal_nd, hal_len, fun x hx => ⟨(hal_in x hx).1, (hal_in x hx).2.1⟩,
        by omega, by omega, by omega, ?_⟩
      intro oList hoList
      let m := addVerts s S₀ hsub0 al
      change (elems m.pos).length = _ at hpos_eq; change (elems m.neg).length = _ at hneg_eq
      have hrNone : vPar D.forest (sampleHomes D m) rS = none :=
        vPar_none_of_sub D.forest (sampleHomes_mono D (subsample_addVerts s S₀ hsub0 al)) hrS_none
      unfold buildCandsVT
      rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append, List.mem_append]
      left; left; left; left; left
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
      obtain ⟨al, hal_nd, hal_len, hal_in, hrFm, hMbr, _, _⟩ := anchor_branch D hsub0 hrBr
      have ⟨hpart, hpos_eq, hneg_eq, hsz_eq⟩ := addVerts_pos_neg_bounds hsub0 hal_nd (fun x hx => ⟨(hal_in x hx).1, (hal_in x hx).2.1⟩)
      change (elems (addVerts s S₀ hsub0 al).pos).length = (elems U).length + _ at hpos_eq
      change (elems (addVerts s S₀ hsub0 al).neg).length = (elems V).length + _ at hneg_eq
      refine ⟨al, hal_nd, hal_len, fun x hx => ⟨(hal_in x hx).1, (hal_in x hx).2.1⟩,
        by omega, by omega, by omega, ?_⟩
      intro oList hoList
      let m := addVerts s S₀ hsub0 al
      change (elems m.pos).length = _ at hpos_eq; change (elems m.neg).length = _ at hneg_eq
      have hrNone : vPar D.forest (sampleHomes D m) rS = none :=
        vPar_none_of_sub D.forest (sampleHomes_mono D (subsample_addVerts s S₀ hsub0 al)) hrS_none
      unfold buildCandsVT
      rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append, List.mem_append]
      left; left; left; left; right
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
    obtain ⟨al, hal_nd, hal_len, hal_in, _, hvFm, hMat⟩ := anchor_node D hsub0 hvF
    have ⟨hpart, hpos_eq, hneg_eq, hsz_eq⟩ := addVerts_pos_neg_bounds hsub0 hal_nd (fun x hx => ⟨(hal_in x hx).1, (hal_in x hx).2.1⟩)
    change (elems (addVerts s S₀ hsub0 al).pos).length = (elems U).length + _ at hpos_eq
    change (elems (addVerts s S₀ hsub0 al).neg).length = (elems V).length + _ at hneg_eq
    refine ⟨al, hal_nd, hal_len, fun x hx => ⟨(hal_in x hx).1, (hal_in x hx).2.1⟩,
      by omega, by omega, by omega, ?_⟩
    intro oList hoList
    let m := addVerts s S₀ hsub0 al
    change (elems m.pos).length = _ at hpos_eq; change (elems m.neg).length = _ at hneg_eq
    have hqin_m : ¬ ActiveSub D.forest (sampleHomes D m) q := fun h =>
      hqin (activeSub_mono D.forest (sampleHomes_mono D (subsample_addVerts s S₀ hsub0 al)) h)
    unfold buildCandsVT
    rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append, List.mem_append]
    left; left; left; left; left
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
      obtain ⟨al, hal_nd, hal_len, hal_in, _, hvFm, hMat⟩ := anchor_node D hsub0 hFlo
      have ⟨hpart, hpos_eq, hneg_eq, hsz_eq⟩ := addVerts_pos_neg_bounds hsub0 hal_nd (fun x hx => ⟨(hal_in x hx).1, (hal_in x hx).2.1⟩)
      change (elems (addVerts s S₀ hsub0 al).pos).length = (elems U).length + _ at hpos_eq
      change (elems (addVerts s S₀ hsub0 al).neg).length = (elems V).length + _ at hneg_eq
      refine ⟨al, hal_nd, hal_len, fun x hx => ⟨(hal_in x hx).1, (hal_in x hx).2.1⟩,
        by omega, by omega, by omega, ?_⟩
      intro oList hoList
      let m := addVerts s S₀ hsub0 al
      change (elems m.pos).length = _ at hpos_eq; change (elems m.neg).length = _ at hneg_eq
      unfold buildCandsVT
      rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append, List.mem_append]
      by_cases hpar_m : vPar D.forest (sampleHomes D m) pLo = none
      · left; left; left; right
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
      · left; left; left; left; left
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
      obtain ⟨al, hal_nd, hal_len, hal_in, hvFm, hMbr, _, _⟩ := anchor_branch D hsub0 hBrLo
      have ⟨hpart, hpos_eq, hneg_eq, hsz_eq⟩ := addVerts_pos_neg_bounds hsub0 hal_nd (fun x hx => ⟨(hal_in x hx).1, (hal_in x hx).2.1⟩)
      change (elems (addVerts s S₀ hsub0 al).pos).length = (elems U).length + _ at hpos_eq
      change (elems (addVerts s S₀ hsub0 al).neg).length = (elems V).length + _ at hneg_eq
      refine ⟨al, hal_nd, hal_len, fun x hx => ⟨(hal_in x hx).1, (hal_in x hx).2.1⟩,
        by omega, by omega, by omega, ?_⟩
      intro oList hoList
      let m := addVerts s S₀ hsub0 al
      change (elems m.pos).length = _ at hpos_eq; change (elems m.neg).length = _ at hneg_eq
      unfold buildCandsVT
      rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append, List.mem_append]
      by_cases hpar_m : vPar D.forest (sampleHomes D m) pLo = none
      · left; left; left; right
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
      · left; left; left; left; right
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
    obtain ⟨al, hal_nd, hal_len, hal_in, hedge_m, hMedge, _⟩ := anchor_edge D hsub0 he
    have ⟨hpart, hpos_eq, hneg_eq, hsz_eq⟩ := addVerts_pos_neg_bounds hsub0 hal_nd hal_in
    change (elems (addVerts s S₀ hsub0 al).pos).length = (elems U).length + _ at hpos_eq
    change (elems (addVerts s S₀ hsub0 al).neg).length = (elems V).length + _ at hneg_eq
    refine ⟨al, hal_nd, hal_len, hal_in, by omega, by omega, by omega, ?_⟩
    intro oList hoList
    let m := addVerts s S₀ hsub0 al
    change (elems m.pos).length = _ at hpos_eq; change (elems m.neg).length = _ at hneg_eq
    unfold buildCandsVT
    rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append, List.mem_append]
    left; left; right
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
  · -- Case 6: `.bridge pHi pLo` (normal if `|m| ≤ 4t + 2`, conditional `TightAt` if `|m| = 4t + 3`)
    let S_cut := evalVTCut D (.bridge pHi pLo)
    have hwall : setCard S_cut.wall ≤ 2 * t := evalVTCut_bridge_wall_le_2t (by omega) D pHi pLo
    have hleft : S_cut.left c := hL c (hhome_bag c)
    have hright : ∀ y, (s.pos y ∨ s.neg y) → S_cut.right y :=
      fun y hy => hR (home D y) ⟨y, hy, rfl⟩ y (hhome_bag y)
    obtain ⟨O, f, oList, hO_wall, hfp, hlower, hupper, hU_card, hO_eq, hO_mem, htight_all⟩ :=
      positive_fibers_tight (S := S_cut) hb hleft (fun y hp => hright y (Or.inl hp))
    obtain ⟨g, hgn, hclose⟩ := negatives S_cut s c
    let U : VertexSet n := fun x => ∃ z, O z ∧ f z = x
    let V : VertexSet n := fun x => ∃ z, Needs S_cut s z ∧ g z = x
    have hU : Subset U s.pos := by rintro _ ⟨z, hz, rfl⟩; exact hfp z hz
    have hV : Subset V s.neg := by rintro _ ⟨z, hz, rfl⟩; exact hgn z hz
    obtain ⟨z₀, hz₀_O, _⟩ := hlower x₀ hx₀
    have hU_pos : 1 ≤ (elems U).length := by
      have hmem : f z₀ ∈ elems U := (mem_elems U _).mpr ⟨z₀, hz₀_O, rfl⟩
      cases heu : elems U with
      | nil => rw [heu] at hmem; nomatch hmem
      | cons _ _ => simp
    have hU_cap : (elems U).length ≤ 2 * t := Nat.le_trans hU_card hwall
    have hV_cap : (elems V).length ≤ 2 * t := by
      have hc : (elems V).length ≤ ((elems S_cut.wall).map g).length :=
        nodup_length_le_of_subset (nodup_elems V) (fun y hy => by
          obtain ⟨z, ⟨k, p', _, hit⟩, rfl⟩ := (mem_elems V y).mp hy
          exact List.mem_map.mpr ⟨z, (mem_elems _ _).mpr hit.1, rfl⟩)
      rw [List.length_map] at hc
      exact Nat.le_trans hc hwall
    let S₀ : Sample n := ⟨U, V, fun y ⟨hp, hn⟩ => s.disjoint y ⟨hU y hp, hV y hn⟩⟩
    let hsub0 : Subsample s S₀ := ⟨hU, hV⟩
    obtain ⟨al, hal_nd, hal_len, hal_in, hedge_m, hMedge, htight_pres⟩ := anchor_edge D hsub0 he
    let m := addVerts s S₀ hsub0 al
    have ⟨hpart, hpos_eq, hneg_eq, hsz_eq⟩ := addVerts_pos_neg_bounds hsub0 hal_nd hal_in
    change (elems m.pos).length = (elems U).length + (al.filter (fun x => decide (s.pos x))).length at hpos_eq
    change (elems m.neg).length = (elems V).length + (al.filter (fun x => decide (s.neg x))).length at hneg_eq
    change sampleSize m = (elems m.pos).length + (elems m.neg).length at hsz_eq
    by_cases hfit : (elems m.pos).length + (elems m.neg).length ≤ 4 * t + 2
    · -- Subcase 6a: `|m| ≤ 4t + 2` — standard non-tight bridge candidate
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
      have hszP : (elems m.pos).length ≤ 2 * t + 3 := by omega
      have hszN : (elems m.neg).length ≤ 2 * t + 3 := by omega
      have hsz_supp : sampleSize m ≤ 4 * t + 2 := by rw [hsz_eq]; exact hfit
      have hm_ne : ∃ x, supp m x := by
        cases hp : elems m.pos with
        | nil => rw [hp] at hpos1; simp at hpos1
        | cons x _ => exact ⟨x, Or.inl ((mem_elems m.pos x).mp (hp ▸ List.mem_cons_self ..))⟩
      have hcfg_mem : CandVT.normal (.bridge pHi pLo) uList oList ∈ buildCandsVT D m := by
        unfold buildCandsVT
        rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append, List.mem_append]
        left; right
        rw [if_pos hszN, List.mem_flatMap]
        refine ⟨(pHi, pLo), hedge_m, ?_⟩
        apply hmem_bucket (2 * t) (3 - ((elems m.neg).length - 2 * t)) m U al (M_edge D m pHi pLo) _ (.bridge pHi pLo) oList
        · simp
        · intro x hx; exact ⟨(hal_in x hx).1, fun h => (hal_in x hx).2 (Or.inl h)⟩
        · intro y; exact mem_elems m.pos y
        · omega
        · exact hU_pos
        · exact hU_cap
        · intro x hx; simp only [List.mem_filter, decide_eq_true_eq] at hx
          exact hMedge x hx.1 (Or.inr hx)
        · intro x hx; exact (List.mem_filter.mp hx).1
        · exact (nodup_elems m.pos).filter _
        · exact hO_mem
      let orig : OriginVT D :=
        ⟨m, CandVT.normal (.bridge pHi pLo) uList oList, hcfg_mem,
         hpos1, hszP, hszN, hfit, c, r, hleft,
         by simpa only [hO_fun_eq, hU_fun_eq] using hupper,
         fun y hz => hb.2 y ((subsample_addVerts s S₀ hsub0 al).2 y hz), trivial⟩
      refine ⟨orig, hm_ne, subsample_addVerts s S₀ hsub0 al, hsz_supp,
        Nat.le_of_eq (encodeIdx_length _ _ _), ?_⟩
      intro orig' heq_msg
      obtain ⟨heq_m, heq_bits⟩ := Prod.mk.inj heq_msg
      change orig'.small = m at heq_m
      cases orig' with
      | mk small' cfg' mem' pos1' pos2' neg' tot' c' r' left' inner' avoid' tight' =>
        dsimp [msgFn, orig] at heq_m heq_bits
        subst heq_m
        have hlen_cands : (buildCandsVT D m).length ≤ 2 ^ b :=
          Nat.le_trans (Nat.le_trans (buildCandsVT_length_le (by omega) D hbin m hpos1)
            (vtStateBound_le_maxStatesVT t hpos1 hszP hszN hfit)) (le_two_pow_ceilLog2 _)
        have hcfg_eq : cfg' = CandVT.normal (.bridge pHi pLo) uList oList :=
          encodeIdx_inj hlen_cands mem' hcfg_mem heq_bits
        subst hcfg_eq
        dsimp at left' inner' avoid' ⊢
        rw [hO_fun_eq, hU_fun_eq] at inner'
        refine ⟨fun y hy => inner' y (hlower y hy),
                excludes left' (fun y hz => hright y (Or.inr hz)) ?_ avoid'⟩
        intro z k y hy hit
        exact ⟨g z, Or.inl ⟨z, ⟨k, y, hy, hit⟩, rfl⟩, hclose z k y hy hit⟩
    · -- Subcase 6b: `|m| = 4t + 3` -> forces `|U| = 2t`, `|V| = 2t`, `|al| = 3`! Switch to conditional `TightAt`!
      have hU_eq_2t : (elems U).length = 2 * t := by omega
      have hV_eq_2t : (elems V).length = 2 * t := by omega
      have hal_eq_3 : al.length = 3 := by omega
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
      have hV'_sub : Subset V' V := by rintro x ⟨z, hz, _, rfl⟩; exact ⟨z, hz, rfl⟩
      have hV'_len : (elems V').length = 2 * t - 1 := by
        let ws := elems S_cut.wall
        have hzStar_ws : zStar ∈ ws := (mem_elems _ _).mpr hzStar_wall
        have herase_len : (ws.erase zStar).length = ws.length - 1 :=
          List.length_erase_of_mem hzStar_ws
        have hle : (elems V').length ≤ 2 * t - 1 := by
          have hc : (elems V').length ≤ ((ws.erase zStar).map g).length :=
            nodup_length_le_of_subset (nodup_elems V') (fun y hy => by
              obtain ⟨z, ⟨k, p', _, hit⟩, hne, rfl⟩ := (mem_elems V' y).mp hy
              exact List.mem_map.mpr ⟨z, (List.mem_erase_of_ne hne).mpr ((mem_elems _ _).mpr hit.1), rfl⟩)
          rw [List.length_map, herase_len] at hc
          have hws_le : ws.length ≤ 2 * t := hwall
          omega
        have hge : (elems V).length ≤ (elems V').length + 1 := by
          have hc : (elems V).length ≤ (g zStar :: elems V').length :=
            nodup_length_le_of_subset (nodup_elems V) (fun y hy => by
              obtain ⟨z, hz, rfl⟩ := (mem_elems V y).mp hy
              by_cases hzz : z = zStar
              · subst hzz; exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ ((mem_elems V' _).mpr ⟨z, hz, hzz, rfl⟩))
          simp only [List.length_cons] at hc; omega
        omega
      let S₀' : Sample n := ⟨U, V', fun y ⟨hp, hn⟩ => s.disjoint y ⟨hU y hp, hV y (hV'_sub y hn)⟩⟩
      have hsub_0' : Subsample S₀ S₀' := ⟨fun _ h => h, hV'_sub⟩
      let hsub0' : Subsample s S₀' := subsample_trans hsub0 hsub_0'
      let m' := addVerts s S₀' hsub0' al
      have hal_in' : ∀ x ∈ al, (s.pos x ∨ s.neg x) ∧ ¬ (S₀'.pos x ∨ S₀'.neg x) := fun x hx =>
        ⟨(hal_in x hx).1, fun h => (hal_in x hx).2 (h.elim Or.inl (fun hn => Or.inr (hV'_sub x hn)))⟩
      have ⟨hpart', hpos_eq', hneg_eq', hsz_eq'⟩ := addVerts_pos_neg_bounds hsub0' hal_nd hal_in'
      dsimp only [S₀'] at hpos_eq' hneg_eq'
      change (elems m'.pos).length = (elems U).length + (al.filter (fun x => decide (s.pos x))).length at hpos_eq'
      change (elems m'.neg).length = (elems V').length + (al.filter (fun x => decide (s.neg x))).length at hneg_eq'
      change sampleSize m' = (elems m'.pos).length + (elems m'.neg).length at hsz_eq'
      obtain ⟨hedge_m', hMedge'⟩ := htight_pres hal_eq_3 S₀' hsub_0'
      let posAl := al.filter (fun x => decide (s.pos x))
      let uList := (elems m'.pos).filter (fun v => decide (v ∉ posAl))
      have huList_iff : ∀ v, v ∈ uList ↔ U v := by
        intro v
        simp only [uList, posAl, m', addVerts, S₀', List.mem_filter, mem_elems, decide_eq_true_eq]
        constructor
        · rintro ⟨hU' | ⟨hval, hsp⟩, hnot⟩
          · exact hU'
          · exact False.elim (hnot ⟨hval, hsp⟩)
        · intro hUv
          exact ⟨Or.inl hUv, fun ⟨hval, _⟩ => (hal_in' v hval).2 (Or.inl hUv)⟩
      have hU_fun_eq : (fun v => v ∈ uList) = U := funext fun v => propext (huList_iff v)
      have hO_fun_eq : (fun z => z ∈ oList) = O := hO_eq.symm
      have hpos1' : 1 ≤ (elems m'.pos).length := by omega
      have hszP' : (elems m'.pos).length ≤ 2 * t + 3 := by omega
      have hszN' : (elems m'.neg).length ≤ 2 * t + 2 := by omega
      have hszT' : (elems m'.pos).length + (elems m'.neg).length = 4 * t + 2 := by omega
      have hsz_supp' : sampleSize m' ≤ 4 * t + 2 := by rw [hsz_eq']; omega
      have hm'_ne : ∃ x, supp m' x := by
        cases hp : elems m'.pos with
        | nil => rw [hp] at hpos1'; simp at hpos1'
        | cons x _ => exact ⟨x, Or.inl ((mem_elems m'.pos x).mp (hp ▸ List.mem_cons_self ..))⟩
      have hcfg_mem' : CandVT.tight pHi pLo uList oList zStar ∈ buildCandsVT D m' := by
        unfold buildCandsVT
        rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append, List.mem_append]
        right
        have hcond : (elems m'.pos).length + (elems m'.neg).length = 4 * t + 2 ∧
            2 * t ≤ (elems m'.pos).length ∧ (elems m'.pos).length ≤ 2 * t + 3 ∧
            2 * t - 1 ≤ (elems m'.neg).length ∧ (elems m'.neg).length ≤ 2 * t + 2 := by omega
        rw [if_pos hcond, List.mem_flatMap]
        refine ⟨(pHi, pLo), hedge_m', ?_⟩
        let outSub := (M_edge D m' pHi pLo).filter (fun v => decide (v ∈ posAl))
        have hout_iff : ∀ v, v ∈ outSub ↔ v ∈ posAl := by
          intro v; simp only [outSub, List.mem_filter, decide_eq_true_eq]
          refine ⟨And.right, fun h => ⟨?_, h⟩⟩
          simp only [posAl, List.mem_filter, decide_eq_true_eq] at h
          exact hMedge' v h.1 (Or.inr h)
        have hout_len : outSub.length = (elems m'.pos).length - 2 * t := by
          have h1 : outSub.length ≤ posAl.length :=
            nodup_length_le_of_subset (((nodup_elems m'.pos).filter _).filter _) (fun v hv => (hout_iff v).mp hv)
          have h2 : posAl.length ≤ outSub.length :=
            nodup_length_le_of_subset (hal_nd.filter _) (fun v hv => (hout_iff v).mpr hv)
          dsimp only [posAl] at h1 h2; omega
        have huList_eq' : (elems m'.pos).filter (fun v => decide (v ∉ outSub)) = uList := by
          congr 1; funext v; simp [hout_iff v]
        rw [List.mem_flatMap]
        refine ⟨outSub, hout_len ▸ filter_mem_sublistsLen _ (M_edge D m' pHi pLo), ?_⟩
        rw [List.mem_flatMap]
        refine ⟨oList, ?_, List.mem_map.mpr ⟨zStar, hzStar_in_oList, by rw [huList_eq']⟩⟩
        change oList ∈ choices (hitFibers S_cut (fun v => v ∈ (elems m'.pos).filter (fun v => decide (v ∉ outSub))))
        rw [huList_eq', hU_fun_eq]; exact hO_mem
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
      have havoid_r₀ : ∀ y, m'.neg y → ¬ Ball G c (Int.ofNat r₀) y := by
        intro y hmn hball₀
        have hball_r : Ball G c r y := ⟨hr_nonneg, within_mono hball₀.2 hr₀_le⟩
        exact hb.2 y ((subsample_addVerts s S₀' hsub0' al).2 y hmn) hball_r
      have htight_r₀ : TightAt G S_cut U zStar c (Int.ofNat r₀) := by
        intro i hi
        have hds := (dist_spec ⟨i, hi⟩).2 i hi
        change r₀ ≤ i + (minLvl S_cut U zStar - 1)
        dsimp [r₀, ρ]; omega
      let orig : OriginVT D :=
        ⟨m', CandVT.tight pHi pLo uList oList zStar, hcfg_mem',
         hpos1', hszP', by omega, by omega, c, Int.ofNat r₀, hleft,
         by simpa only [hO_fun_eq, hU_fun_eq] using hinner_r₀,
         havoid_r₀,
         by simpa only [hU_fun_eq] using htight_r₀⟩
      refine ⟨orig, hm'_ne, subsample_addVerts s S₀' hsub0' al, hsz_supp',
        Nat.le_of_eq (encodeIdx_length _ _ _), ?_⟩
      intro orig' heq_msg
      obtain ⟨heq_m, heq_bits⟩ := Prod.mk.inj heq_msg
      change orig'.small = m' at heq_m
      cases orig' with
      | mk small' cfg' mem' pos1' pos2' neg' tot' c' r' left' inner' avoid' tight' =>
        dsimp [msgFn, orig] at heq_m heq_bits
        subst heq_m
        have hlen_cands : (buildCandsVT D m').length ≤ 2 ^ b :=
          Nat.le_trans (Nat.le_trans (buildCandsVT_length_le (by omega) D hbin m' hpos1')
            (vtStateBound_le_maxStatesVT t hpos1' hszP' (by omega) (by omega))) (le_two_pow_ceilLog2 _)
        have hcfg_eq : cfg' = CandVT.tight pHi pLo uList oList zStar :=
          encodeIdx_inj hlen_cands mem' hcfg_mem' heq_bits
        subst hcfg_eq
        dsimp at left' inner' avoid' tight' ⊢
        rw [hO_fun_eq, hU_fun_eq] at inner'
        rw [hU_fun_eq] at tight'
        have hzStar_pos : 0 < minLvl S_cut U zStar := (htight_all zStar hzStar_O).1
        refine ⟨fun y hy => inner' y (hlower y hy),
                excludes_with_tight_active hb hupper hzStar_O hzStar_wall hzStar_pos
                  left' (fun y hz => hright y (Or.inr hz)) tight' ?_ avoid'⟩
        intro w k y hne hy hit
        exact ⟨g w, Or.inl ⟨w, ⟨k, y, hy, hit⟩, hne, rfl⟩, hclose w k y hy hit⟩

/-- Proper compression budget `(4t + 2) + ceilLog2 (maxStatesVT t)` for every `t ≥ 2`. -/
theorem proper_compression_vt_4t_plus_2 {n t : Nat} (hn : 1 ≤ n) (ht : 2 ≤ t)
    (G : Graph n) (tw : TreewidthAtMost G t) :
    HasProperCompression G ((4 * t + 2) + ceilLog2 (maxStatesVT t)) :=
  ⟨4 * t + 2, ceilLog2 (maxStatesVT t), Nat.le_refl _,
   scheme_vt_4t_plus_2 ht ⟨0, hn⟩ G tw⟩

/-! ### Exact Finite Certificates for `t = 2..15` -/

private theorem chkVT_2  : checkStatesVT 2  (2 ^ 8)  = true := by decide
private theorem chkVT_3  : checkStatesVT 3  (2 ^ 10) = true := by decide
private theorem chkVT_4  : checkStatesVT 4  (2 ^ 11) = true := by decide
private theorem chkVT_5  : checkStatesVT 5  (2 ^ 12) = true := by decide
set_option maxRecDepth 200000 in
private theorem chkVT_6  : checkStatesVT 6  (2 ^ 13) = true := by decide
set_option maxRecDepth 200000 in
private theorem chkVT_7  : checkStatesVT 7  (2 ^ 14) = true := by decide
set_option maxRecDepth 200000 in
private theorem chkVT_8  : checkStatesVT 8  (2 ^ 15) = true := by decide
set_option maxRecDepth 200000 in
private theorem chkVT_9  : checkStatesVT 9  (2 ^ 17) = true := by decide
set_option maxRecDepth 200000 in
private theorem chkVT_10 : checkStatesVT 10 (2 ^ 18) = true := by decide
set_option maxRecDepth 500000 in
private theorem chkVT_11 : checkStatesVT 11 (2 ^ 19) = true := by decide
set_option maxRecDepth 500000 in
private theorem chkVT_12 : checkStatesVT 12 (2 ^ 20) = true := by decide
set_option maxRecDepth 500000 in
private theorem chkVT_13 : checkStatesVT 13 (2 ^ 21) = true := by decide
set_option maxRecDepth 500000 in
private theorem chkVT_14 : checkStatesVT 14 (2 ^ 22) = true := by decide
set_option maxRecDepth 500000 in
private theorem chkVT_15 : checkStatesVT 15 (2 ^ 24) = true := by decide

theorem vt_bits_2  : ceilLog2 (maxStatesVT 2)  ≤ 8  := ceilLog2_le (maxStatesVT_le_of_check chkVT_2)
theorem vt_bits_3  : ceilLog2 (maxStatesVT 3)  ≤ 10 := ceilLog2_le (maxStatesVT_le_of_check chkVT_3)
theorem vt_bits_4  : ceilLog2 (maxStatesVT 4)  ≤ 11 := ceilLog2_le (maxStatesVT_le_of_check chkVT_4)
theorem vt_bits_5  : ceilLog2 (maxStatesVT 5)  ≤ 12 := ceilLog2_le (maxStatesVT_le_of_check chkVT_5)
theorem vt_bits_6  : ceilLog2 (maxStatesVT 6)  ≤ 13 := ceilLog2_le (maxStatesVT_le_of_check chkVT_6)
theorem vt_bits_7  : ceilLog2 (maxStatesVT 7)  ≤ 14 := ceilLog2_le (maxStatesVT_le_of_check chkVT_7)
theorem vt_bits_8  : ceilLog2 (maxStatesVT 8)  ≤ 15 := ceilLog2_le (maxStatesVT_le_of_check chkVT_8)
theorem vt_bits_9  : ceilLog2 (maxStatesVT 9)  ≤ 17 := ceilLog2_le (maxStatesVT_le_of_check chkVT_9)
theorem vt_bits_10 : ceilLog2 (maxStatesVT 10) ≤ 18 := ceilLog2_le (maxStatesVT_le_of_check chkVT_10)
theorem vt_bits_11 : ceilLog2 (maxStatesVT 11) ≤ 19 := ceilLog2_le (maxStatesVT_le_of_check chkVT_11)
theorem vt_bits_12 : ceilLog2 (maxStatesVT 12) ≤ 20 := ceilLog2_le (maxStatesVT_le_of_check chkVT_12)
theorem vt_bits_13 : ceilLog2 (maxStatesVT 13) ≤ 21 := ceilLog2_le (maxStatesVT_le_of_check chkVT_13)
theorem vt_bits_14 : ceilLog2 (maxStatesVT 14) ≤ 22 := ceilLog2_le (maxStatesVT_le_of_check chkVT_14)
theorem vt_bits_15 : ceilLog2 (maxStatesVT 15) ≤ 24 := ceilLog2_le (maxStatesVT_le_of_check chkVT_15)

/-! ### Uniform `K = 6` Proper Graph Ball Compression Theorem -/

/-- **Uniform `K = 6` Proper Compression Theorem**: every graph `G` on `n ≥ 1` vertices
    of treewidth at most `t` admits a proper ball sample compression scheme of total size
    at most `6 * (t + 1)`. -/
theorem proper_compression_6 (n t : Nat) (hn : 1 ≤ n)
    (G : Graph n) (tw : TreewidthAtMost G t) :
    HasProperCompression G (6 * (t + 1)) := by
  let base : Fin n := ⟨0, hn⟩
  match t with
  | 0 =>
    exact ⟨1, 0, by omega, width_zero base tw⟩
  | 1 =>
    have h1 := Research.Compact.ForestExact2.hasProperCompression_width_one_2 hn G tw
    rcases h1 with ⟨k, b, hkb, hcomp⟩
    exact ⟨k, b, by omega, hcomp⟩
  | 2 =>
    have hb := vt_bits_2
    exact ⟨10, ceilLog2 (maxStatesVT 2), by omega, scheme_vt_4t_plus_2 (by decide) base G tw⟩
  | 3 =>
    have hb := vt_bits_3
    exact ⟨14, ceilLog2 (maxStatesVT 3), by omega, scheme_vt_4t_plus_2 (by decide) base G tw⟩
  | 4 =>
    have hb := vt_bits_4
    exact ⟨18, ceilLog2 (maxStatesVT 4), by omega, scheme_vt_4t_plus_2 (by decide) base G tw⟩
  | 5 =>
    have hb := vt_bits_5
    exact ⟨22, ceilLog2 (maxStatesVT 5), by omega, scheme_vt_4t_plus_2 (by decide) base G tw⟩
  | 6 =>
    have hb := vt_bits_6
    exact ⟨26, ceilLog2 (maxStatesVT 6), by omega, scheme_vt_4t_plus_2 (by decide) base G tw⟩
  | 7 =>
    have hb := vt_bits_7
    exact ⟨30, ceilLog2 (maxStatesVT 7), by omega, scheme_vt_4t_plus_2 (by decide) base G tw⟩
  | 8 =>
    have hb := vt_bits_8
    exact ⟨34, ceilLog2 (maxStatesVT 8), by omega, scheme_vt_4t_plus_2 (by decide) base G tw⟩
  | 9 =>
    have hb := vt_bits_9
    exact ⟨38, ceilLog2 (maxStatesVT 9), by omega, scheme_vt_4t_plus_2 (by decide) base G tw⟩
  | 10 =>
    have hb := vt_bits_10
    exact ⟨42, ceilLog2 (maxStatesVT 10), by omega, scheme_vt_4t_plus_2 (by decide) base G tw⟩
  | t + 11 =>
    exact Improved7.proper_compression_6_ge_11 n (t + 11) hn (by omega) G tw

/-- Direct witness to `Research.Question` with uniform constant **`K = 6`**. -/
theorem graph_ball_compression_6 : Research.Question :=
  ⟨6, by decide, proper_compression_6⟩

end VirtualTreeScheme

#print axioms scheme_vt_4t_plus_2
#print axioms proper_compression_vt_4t_plus_2
#print axioms proper_compression_6
#print axioms graph_ball_compression_6

end Research.Compact.Improved6
