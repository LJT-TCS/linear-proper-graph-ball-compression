import Research.Proofs.Lead.Improved7

namespace Research.Compact.Sub4tProper
open Lead A0031 A0031.Sweep Nested UniqueHit Tree2t Forest1 PathAdhesion Improved8 LowerBound Improved7

/-!
# Sub-`4t` Proper Graph Ball Sample Compression (`4t - 1` Points, `K = 6` from `t ≥ 8`)

This module breaks the `4t` proper retained-point barrier for graph balls on graphs of
treewidth at most `t`, dropping the worst-case proper point budget from `4t + 2`
(`Improved7.lean`) strictly below `4t` to **`4t - 1`** for every `t ≥ 1`:

1. **Last-Exit Fiber Geometry & 0-Bit Minimum-Excess Gate Elimination**:
   Replacing global neighborhood levels by `S.right \ S.left` exit levels (`exitLevel`)
   via last-left walk splitting (`split_last`) and ordering candidate balls by the
   1-dimensional excess reach `excess1 G w* c' r'` on a canonically chosen wall vertex `w*`
   eliminates an extra negative witness on *every* separator cut at zero bit cost.

2. **Geodesic Surrogate Ball Shifting & Symmetric `0/1`-Slack Pair Elimination**:
   Walking the shrunk realizing ball `(c, r₀)` one step at a time inside `S.left` while
   preserving `B(c', r' - 1) ⊆ B(c', r') ⊆ B(c, r)` terminates either inside an endpoint bag
   `D.bags pLo ∪ D.bags pHi` (switching cleanly to a `≤ 2`-anchor `singleBagCut` of wall
   size `≤ t + 1`) or at an interior center `(c₁, r₁)` pinned against *two* active gates
   `z₁ ≠ z₂` with slacks `0` and `δ₂ ∈ {0, 1}`. Together with `excess1` on a third
   canonical wall gate `w*`, this drops negative witnesses on `2t`-wall bridges to `≤ 2t - 3`.

3. **Endpoint-Only Pure Bridge Cuts, Pruned Bag Specs, and Ultrametric Anchor Absorption**:
   Defining `pureBridgeCut D pLo pHi` purely from `(pLo, pHi)` (independent of `(base, lo, hi)`),
   pruning 3-anchor `singleBagCut` specs into 2-anchor `specsBagSub`, and absorbing one of
   the two lower anchors of `.threeBridge` into `U` via `exitGraph` subtree confinement and
   `ultrametric_join` whenever `|S.wall| = |O| = 2t` caps the retained sample at `4t - 1`
   points across all `t ≥ 1` and lowers the `6(t + 1)` proper compression threshold from
   `t ≥ 11` down to **`t ≥ 8`**.
-/

section ExitLevelAndMinExcessGeometry

@[simp] theorem ball_ofNat_iff {n : Nat} (G : Graph n) (c : Fin n) (r : Nat) (x : Fin n) :
    Ball G c (r : Int) x ↔ Within G r c x := by
  dsimp [Ball]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨Int.natCast_nonneg r, h⟩

/-- Subgraph of `G` permitting walks starting at `w` whose subsequent vertices stay outside `S.left`
    (except possibly revisiting `w`). -/
def exitGraph {n : Nat} (G : Graph n) (S : Cut G) (w : Fin n) : Graph n where
  adj x y := G.adj x y ∧ (x = w ∨ ¬ S.left x) ∧ (y = w ∨ ¬ S.left y)
  symmetric x y h := ⟨G.symmetric x y h.1, h.2.2, h.2.1⟩
  loopless x h := G.loopless x h.1

theorem within_exit_to_G {n : Nat} {G : Graph n} {S : Cut G} {w : Fin n} :
    ∀ {m : Nat} {x y : Fin n}, Within (exitGraph G S w) m x y → Within G m x y
  | 0, _, _, h => h
  | _ + 1, _, _, Or.inl h => Or.inl (within_exit_to_G h)
  | _ + 1, _, _, Or.inr ⟨z, hz, hzy⟩ => Or.inr ⟨z, hz.1, within_exit_to_G hzy⟩

theorem within_exit_end {n : Nat} {G : Graph n} {S : Cut G} {w : Fin n} :
    ∀ {m : Nat} {z y : Fin n}, (z = w ∨ ¬ S.left z) →
      Within (exitGraph G S w) m z y → (y = w ∨ ¬ S.left y)
  | 0, _, _, hz, h => h ▸ hz
  | _ + 1, _, _, hz, Or.inl h => within_exit_end hz h
  | _ + 1, _, _, _, Or.inr ⟨_, hzx, hxy⟩ => within_exit_end hzx.2.2 hxy

/-- Last-left walk splitting: decomposes any walk from `u ∈ S.left` to `v ∈ S.right` at its
    *last* vertex `w` in `S.left` (which necessarily lies in `S.wall`), so the suffix walk
    from `w` to `v` lives in `exitGraph G S w`. -/
theorem split_last {n : Nat} {G : Graph n} (S : Cut G) {u v : Fin n} {i : Nat}
    (ha : S.left u) (hb : S.right v) (h : Within G i u v) :
    ∃ w l m, S.wall w ∧ Within G l u w ∧ Within (exitGraph G S w) m w v ∧ l + m ≤ i := by
  have hrev : Within G i v u := within_reverse h
  have aux : ∀ {k : Nat} {y : Fin n}, S.right y → Within G k y u →
      ∃ w l m, S.wall w ∧ Within G l u w ∧ Within (exitGraph G S w) m w y ∧ l + m ≤ k := by
    intro k
    induction k with
    | zero =>
      intro y hy hyu
      cases hyu
      exact ⟨u, 0, 0, ⟨ha, hy⟩, rfl, rfl, Nat.le_refl 0⟩
    | succ k ih =>
      intro y hy hyu
      by_cases hly : S.left y
      · exact ⟨y, k + 1, 0, ⟨hly, hy⟩, within_reverse hyu, rfl, by omega⟩
      · rcases hyu with h0 | ⟨x, hyx, hxu⟩
        · obtain ⟨w, l, m, hw, hlu, hwy, hle⟩ := ih hy h0
          exact ⟨w, l, m, hw, hlu, hwy, by omega⟩
        · have hrx : S.right x := by
            rcases S.edge y x hyx with ⟨hl, _⟩ | ⟨_, hr⟩
            · exact False.elim (hly hl)
            · exact hr
          obtain ⟨w, l, m, hw, hlu, hwx, hle⟩ := ih hrx hxu
          have hx_ok : x = w ∨ ¬ S.left x := within_exit_end (Or.inl rfl) hwx
          have hadj : (exitGraph G S w).adj x y :=
            ⟨G.symmetric y x hyx, hx_ok, Or.inr hly⟩
          have hstep : Within (exitGraph G S w) 1 x y := Or.inr ⟨y, hadj, rfl⟩
          exact ⟨w, l, m + 1, hw, hlu, within_join hwx hstep, by omega⟩
  exact aux hb hrev

/-- Exit-restricted neighborhood levels from `w ∈ S.wall` into `S.right \ S.left`. -/
def exitLevel {n : Nat} {G : Graph n} (S : Cut G) (w : Fin n) (k : Nat) (x : Fin n) : Prop :=
  S.wall w ∧ 0 < k ∧ Within (exitGraph G S w) (k - 1) w x

theorem exitLevel_mono {n : Nat} {G : Graph n} (S : Cut G) (w : Fin n) (k l : Nat) (h : k ≤ l) :
    Subset (exitLevel S w k) (exitLevel S w l) := by
  rintro x ⟨hw, hk, p⟩
  exact ⟨hw, by omega, within_mono p (by omega)⟩

def exitCore {n : Nat} {G : Graph n} (S : Cut G) (O U : VertexSet n) : VertexSet n :=
  fun x => ∃ w, O w ∧ ∀ k y, U y → exitLevel S w k y → exitLevel S w k x

def ExitReach {n : Nat} {G : Graph n} (S : Cut G) (U : VertexSet n) (w : Fin n) : Prop :=
  ∃ k y, U y ∧ exitLevel S w k y

noncomputable def exitMinLvl {n : Nat} {G : Graph n} (S : Cut G) (U : VertexSet n) (w : Fin n) : Nat := by
  classical
  exact if h : ExitReach S U w then (nat_least h).choose else 0

theorem exitMinLvl_le_of_hit {n : Nat} {G : Graph n} {S : Cut G} {U : VertexSet n}
    {z y : Fin n} {k : Nat} (hy : U y) (hlev : exitLevel S z k y) :
    exitMinLvl S U z ≤ k := by
  classical
  have hr : ExitReach S U z := ⟨k, y, hy, hlev⟩
  simp only [exitMinLvl, dif_pos hr]
  exact (nat_least hr).choose_spec.2 k ⟨y, hy, hlev⟩

def ExitUniqueHit {n : Nat} {G : Graph n} (S : Cut G) (U : VertexSet n) (y w : Fin n) : Prop :=
  ExitReach S U w ∧ U y ∧ exitLevel S w (exitMinLvl S U w) y ∧
    ∀ z, U z → exitLevel S w (exitMinLvl S U w) z → z = y

theorem exitUniqueHit_disjoint {n : Nat} {G : Graph n} {S : Cut G} {U : VertexSet n}
    {y₁ y₂ w : Fin n} (h₁ : ExitUniqueHit S U y₁ w) (h₂ : ExitUniqueHit S U y₂ w) : y₁ = y₂ :=
  h₂.2.2.2 y₁ h₁.2.1 h₁.2.2.1

theorem exitUniqueHit_wall {n : Nat} {G : Graph n} {S : Cut G} {U : VertexSet n}
    {y w : Fin n} (h : ExitUniqueHit S U y w) : S.wall w :=
  h.2.2.1.1

noncomputable def exitHitFibers {n : Nat} {G : Graph n} (S : Cut G) (U : VertexSet n) :
    List (List (Fin n)) :=
  (elems U).map fun y => elems (ExitUniqueHit S U y)

private theorem nodup_append_disj_local {α : Type} {l₁ l₂ : List α}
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

private theorem nodup_flatMap_disj_local {α β : Type} {xs : List α} (f : α → List β)
    (hxs : xs.Nodup) (hf : ∀ x ∈ xs, (f x).Nodup)
    (hdisj : ∀ x ∈ xs, ∀ y ∈ xs, ∀ z, z ∈ f x → z ∈ f y → x = y) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, htail⟩ := List.nodup_cons.mp hxs
    rw [List.flatMap_cons]
    refine nodup_append_disj_local (hf a List.mem_cons_self)
      (ih htail (fun x hx => hf x (List.mem_cons_of_mem a hx))
        (fun x hx y hy z zx zy =>
          hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) z zx zy))
      ?_
    intro z hza hzrest
    obtain ⟨b, hb, hzb⟩ := List.mem_flatMap.mp hzrest
    have eq := hdisj a List.mem_cons_self b (List.mem_cons_of_mem a hb) z hza hzb
    exact ha (eq ▸ hb)

theorem exitHitFibers_sum_le {n : Nat} {G : Graph n} (S : Cut G) (U : VertexSet n) :
    ((exitHitFibers S U).map List.length).sum ≤ setCard S.wall := by
  have hlen : ((exitHitFibers S U).map List.length).sum =
      ((elems U).flatMap (fun y => elems (ExitUniqueHit S U y))).length := by
    rw [flatMap_length_eq_sum]
    simp [exitHitFibers, List.map_map, Function.comp_def]
  rw [hlen]
  have hnd : ((elems U).flatMap (fun y => elems (ExitUniqueHit S U y))).Nodup := by
    apply nodup_flatMap_disj_local _ (nodup_elems U) (fun _ _ => nodup_elems _)
    intro y₁ _ y₂ _ w hw₁ hw₂
    exact exitUniqueHit_disjoint ((mem_elems _ _).mp hw₁) ((mem_elems _ _).mp hw₂)
  exact cover hnd (ys := elems S.wall) fun w hw => by
    obtain ⟨y, _, hwy⟩ := List.mem_flatMap.mp hw
    exact (mem_elems _ _).mpr (exitUniqueHit_wall ((mem_elems _ _).mp hwy))

/-- `positive_fibers_tight` specialized to exit-restricted levels `exitLevel S`. -/
theorem exit_positive_fibers_tight {n : Nat} {G : Graph n} {S : Cut G} {s : Sample n}
    {c : Fin n} {r : Int}
    (hb : Realizes (Ball G c r) s) (hl : S.left c) (hr : Subset s.pos S.right) :
    ∃ (O : VertexSet n) (f : Fin n → Fin n) (O_list : List (Fin n)),
      let U : VertexSet n := fun x => ∃ w, O w ∧ f w = x
      Subset O S.wall ∧
      (∀ w, O w → s.pos (f w)) ∧
      Subset s.pos (exitCore S O U) ∧
      Subset (exitCore S O U) (Ball G c r) ∧
      (elems U).length ≤ setCard S.wall ∧
      (O = fun z => z ∈ O_list) ∧
      O_list ∈ choices (exitHitFibers S U) ∧
      (∀ w, O w →
        0 < exitMinLvl S U w ∧
        exitLevel S w (exitMinLvl S U w) (f w) ∧
        Within G r.toNat c w ∧
        dist G c w + (exitMinLvl S U w - 1) ≤ r.toNat) := by
  classical
  let cap w := if Within G r.toNat c w then r.toNat - dist G c w + 1 else 0
  have start : Covers (exitLevel S) s.pos cap := by
    intro x hx
    have bx := (hb.1 x hx).2
    obtain ⟨w, i, j, hw, hi, hj, _⟩ := split_last S hl (hr x hx) bx
    have reach := within_mono hi (by omega : i ≤ r.toNat)
    have := (dist_spec ⟨_, hi⟩).2 _ hi
    exact ⟨w, hw, by simp [cap, reach], within_mono hj (by simp [cap, reach]; omega)⟩
  obtain ⟨v, le, cov, priv⟩ := privatize (F := exitLevel S) (exitLevel_mono S) start
  let O : VertexSet n := fun w => 0 < v w
  let f (w : Fin n) : Fin n := if h : 0 < v w then (priv w h).choose else c
  let U : VertexSet n := fun x => ∃ w, O w ∧ f w = x
  have spec (w : Fin n) (h : O w) :
      s.pos (f w) ∧ ∀ j k, exitLevel S j k (f w) → (if j = w then v j ≤ k else v j < k) := by
    simpa [O, f, h] using (priv w h).choose_spec
  have own (w : Fin n) (h : O w) : exitLevel S w (v w) (f w) := by
    obtain ⟨j, hit⟩ := cov _ (spec w h).1
    have m := (spec w h).2 j _ hit
    by_cases e : j = w
    · exact e ▸ hit
    · simp [e] at m
  have f_inj {w₁ w₂ : Fin n} (h₁ : O w₁) (h₂ : O w₂) (heq : f w₁ = f w₂) : w₁ = w₂ := by
    have hit : exitLevel S w₂ (v w₂) (f w₁) := heq ▸ own w₂ h₂
    have m := (spec w₁ h₁).2 w₂ (v w₂) hit
    by_cases e : w₂ = w₁
    · exact e.symm
    · simp [e] at m
  have minLvl_eq (w : Fin n) (h : O w) : exitMinLvl S U w = v w := by
    have hreach : ExitReach S U w := ⟨v w, f w, ⟨w, h, rfl⟩, own w h⟩
    let ml := (nat_least hreach).choose
    have hchoose : (∃ y, U y ∧ exitLevel S w ml y) ∧ ∀ k, (∃ y, U y ∧ exitLevel S w k y) → ml ≤ k :=
      (nat_least hreach).choose_spec
    have hml : exitMinLvl S U w = ml := by simp [exitMinLvl, hreach, ml]
    rw [hml]
    apply Nat.le_antisymm
    · exact hchoose.2 (v w) ⟨f w, ⟨w, h, rfl⟩, own w h⟩
    · obtain ⟨y, ⟨w', hw', rfl⟩, hy⟩ := hchoose.1
      have m := (spec w' hw').2 w ml hy
      by_cases e : w = w'
      · subst e; simp at m; exact m
      · simp [e] at m; omega
  have uhit (w : Fin n) (h : O w) : ExitUniqueHit S U (f w) w := by
    have hreach : ExitReach S U w := ⟨v w, f w, ⟨w, h, rfl⟩, own w h⟩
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
  have hO_mem : O_list ∈ choices (exitHitFibers S U) := by
    apply mem_choices (by dsimp [O_list, exitHitFibers]; simp)
    intro i
    have hi_lt : i.val < (elems U).length := by
      have := i.isLt; dsimp [O_list] at this; simp at this; exact this
    have hy : U ((elems U)[i.val]'hi_lt) := (mem_elems U _).mp (List.getElem_mem hi_lt)
    obtain ⟨hOi, hfi⟩ := inv_spec hy
    have hm : inv ((elems U)[i.val]'hi_lt) ∈ elems (ExitUniqueHit S U ((elems U)[i.val]'hi_lt)) := by
      apply (mem_elems _ _).mpr
      simpa [hfi] using uhit (inv _) hOi
    dsimp [O_list, exitHitFibers]
    simpa using hm
  refine ⟨O, f, O_list, fun w h => (own w h).1, fun w h => (spec w h).1, ?_, ?_,
          hU_card, hO_eq, hO_mem, ?_⟩
  · intro x hx
    obtain ⟨j, hit⟩ := cov _ hx
    refine ⟨j, hit.2.1, ?_⟩
    rintro k _ ⟨w, act, rfl⟩ seen
    have m := (spec w act).2 j k seen
    have hle : v j ≤ k := by split at m <;> omega
    exact exitLevel_mono S j (v j) k hle x hit
  · rintro x ⟨w, act, all⟩
    have ⟨_, _, path⟩ := all _ _ ⟨w, act, rfl⟩ (own w act)
    have pathG := within_exit_to_G path
    have e : v w ≤ if Within G r.toNat c w then r.toNat - dist G c w + 1 else 0 := le w
    split at e
    next z =>
      have ds := dist_spec ⟨_, z⟩
      have := ds.2 _ z
      exact ⟨(hb.1 _ (spec w act).1).1, within_mono (within_join ds.1 pathG) (by omega)⟩
    next => omega
  · intro w hw
    have hm : exitMinLvl S U w = v w := minLvl_eq w hw
    have hw_pos : 0 < v w := hw
    have e : v w ≤ if Within G r.toNat c w then r.toNat - dist G c w + 1 else 0 := le w
    split at e
    next hreach_c =>
      have hds := (dist_spec ⟨r.toNat, hreach_c⟩).2 r.toNat hreach_c
      rw [hm]
      exact ⟨hw_pos, own w hw, hreach_c, by omega⟩
    next => omega

def ExitNeeds {n : Nat} {G : Graph n} (S : Cut G) (s : Sample n) (w : Fin n) : Prop :=
  ∃ k y, s.neg y ∧ exitLevel S w k y

theorem exit_negatives {n : Nat} {G : Graph n} (S : Cut G) (s : Sample n) (base : Fin n) :
    ∃ g : Fin n → Fin n,
      (∀ w, ExitNeeds S s w → s.neg (g w)) ∧
      ∀ w k y, s.neg y → exitLevel S w k y → exitLevel S w k (g w) := by
  classical
  have pick (w : Fin n) (h : ExitNeeds S s w) :
      ∃ z, s.neg z ∧ ∀ k y, s.neg y → exitLevel S w k y → exitLevel S w k z := by
    obtain ⟨i, ⟨z, hz, hit⟩, min⟩ := nat_least h
    exact ⟨z, hz, fun k y hy hk => exitLevel_mono S w i k (min _ ⟨y, hy, hk⟩) z hit⟩
  let g w := if h : ExitNeeds S s w then (pick w h).choose else base
  have ok (w : Fin n) (h : ExitNeeds S s w) :
      s.neg (g w) ∧ ∀ k y, s.neg y → exitLevel S w k y → exitLevel S w k (g w) := by
    simpa [g, h] using (pick w h).choose_spec
  exact ⟨g, fun w h => (ok w h).1, fun w k y hy hit => (ok w ⟨k, y, hy, hit⟩).2 _ _ hy hit⟩

/-- Nonnegative shifted excess reach past `wStar`: `0` if `wStar` is unreachable within `r'`,
    and `(r' - dist G c' wStar) + 1` otherwise. -/
noncomputable def excess1 {n : Nat} (G : Graph n) (wStar c' : Fin n) (r' : Nat) : Nat := by
  classical
  exact if Within G r' c' wStar then (r' - dist G c' wStar) + 1 else 0

/-- Decoder-checkable slack bound `r' ≤ dist(c', z) + (exitMinLvl S U z - 1) + δ`. -/
def ExitTightSlack {n : Nat} {G : Graph n} (S : Cut G) (U : VertexSet n)
    (z : Fin n) (δ : Nat) (c' : Fin n) (r' : Nat) : Prop :=
  ∀ i : Nat, Within G i c' z → r' ≤ i + (exitMinLvl S U z - 1) + δ

/-- Mode A negative exclusion: minimizing `excess1 G wStar` eliminates the negative witness on
    `wStar` with zero extra bits on *any* graph cut `S`. -/
theorem excludes_exit_min_excess {n : Nat} {G : Graph n} {S : Cut G} {s : Sample n}
    {kept : VertexSet n} {wStar c₁ c' : Fin n} {r₁ r' : Nat}
    (havoid₁ : ∀ x, s.neg x → ¬ Ball G c₁ (r₁ : Int) x)
    (hl' : S.left c') (hr_neg : Subset s.neg S.right)
    (hexc : excess1 G wStar c' r' ≤ excess1 G wStar c₁ r₁)
    (near_other : ∀ w k y, w ≠ wStar → s.neg y → exitLevel S w k y → ∃ z, kept z ∧ exitLevel S w k z)
    (avoid' : ∀ z, kept z → ¬ Ball G c' (r' : Int) z) :
    ∀ x, s.neg x → ¬ Ball G c' (r' : Int) x := by
  classical
  intro x hx hit
  have hw_x : Within G r' c' x := (ball_ofNat_iff G c' r' x).mp hit
  obtain ⟨w, i, j, hw, hi, hj, hle⟩ := split_last S hl' (hr_neg x hx) hw_x
  by_cases hww : w = wStar
  · subst hww
    have hreach' : Within G r' c' w := within_mono hi (by omega)
    have hdist' : dist G c' w ≤ i := (dist_spec ⟨i, hi⟩).2 i hi
    have he' : excess1 G w c' r' = (r' - dist G c' w) + 1 := by simp [excess1, hreach']
    rw [he'] at hexc
    have hreach₁ : Within G r₁ c₁ w := by
      by_cases hr1 : Within G r₁ c₁ w
      · exact hr1
      · simp [excess1, hr1] at hexc
    simp only [excess1, if_pos hreach₁] at hexc
    have hj_G : Within G j w x := within_exit_to_G hj
    have hd₁ : Within G (dist G c₁ w) c₁ w := (dist_spec ⟨r₁, hreach₁⟩).1
    have hsum_le : dist G c₁ w + j ≤ r₁ := by
      have := (dist_spec ⟨r₁, hreach₁⟩).2 r₁ hreach₁
      omega
    have hhit₁ : Within G r₁ c₁ x := within_mono (within_join hd₁ hj_G) hsum_le
    exact havoid₁ x hx ((ball_ofNat_iff G c₁ r₁ x).mpr hhit₁)
  · obtain ⟨z, hz, _, _, path⟩ := near_other w (j + 1) x hww hx ⟨hw, by omega, hj⟩
    have pathG := within_exit_to_G path
    exact avoid' z hz ((ball_ofNat_iff G c' r' z).mpr (within_mono (within_join hi pathG) (by omega)))

/-- Mode B negative exclusion: `ExitTightSlack` at `z₁` (`δ = 0`) and `z₂` (`δ = δ₂`) plus
    minimizing `excess1 G wStar` eliminates **three** wall gates `{z₁, z₂, wStar}` simultaneously. -/
theorem excludes_exit_two_slack_and_min_excess {n : Nat} {G : Graph n} {S : Cut G} {s : Sample n}
    {U kept : VertexSet n} {z₁ z₂ wStar c₁ c' : Fin n} {δ₂ r₁ r' : Nat}
    (havoid₁ : ∀ x, s.neg x → ¬ Ball G c₁ (r₁ : Int) x)
    (hz₁_reach : Within G r₁ c₁ z₁)
    (hz₁_eq : r₁ = dist G c₁ z₁ + (exitMinLvl S U z₁ - 1))
    (hz₂_reach : Within G r₁ c₁ z₂)
    (hz₂_eq : r₁ = dist G c₁ z₂ + (exitMinLvl S U z₂ - 1) + δ₂)
    (hl' : S.left c') (hr_neg : Subset s.neg S.right)
    (htight₁ : ExitTightSlack S U z₁ 0 c' r')
    (htight₂ : ExitTightSlack S U z₂ δ₂ c' r')
    (hexc : excess1 G wStar c' r' ≤ excess1 G wStar c₁ r₁)
    (near_other : ∀ w k y, w ≠ z₁ → w ≠ z₂ → w ≠ wStar →
      s.neg y → exitLevel S w k y → ∃ z, kept z ∧ exitLevel S w k z)
    (avoid' : ∀ z, kept z → ¬ Ball G c' (r' : Int) z) :
    ∀ x, s.neg x → ¬ Ball G c' (r' : Int) x := by
  classical
  intro x hx hit
  have hw_x : Within G r' c' x := (ball_ofNat_iff G c' r' x).mp hit
  obtain ⟨w, i, j, hw, hi, hj, hle⟩ := split_last S hl' (hr_neg x hx) hw_x
  have hj_G : Within G j w x := within_exit_to_G hj
  by_cases hw₁ : w = z₁
  · subst hw₁
    have ht := htight₁ i hi
    have hd₁ : Within G (dist G c₁ w) c₁ w := (dist_spec ⟨r₁, hz₁_reach⟩).1
    have hhit₁ : Within G r₁ c₁ x := within_mono (within_join hd₁ hj_G) (by omega)
    exact havoid₁ x hx ((ball_ofNat_iff G c₁ r₁ x).mpr hhit₁)
  · by_cases hw₂ : w = z₂
    · subst hw₂
      have ht := htight₂ i hi
      have hd₂ : Within G (dist G c₁ w) c₁ w := (dist_spec ⟨r₁, hz₂_reach⟩).1
      have hhit₁ : Within G r₁ c₁ x := within_mono (within_join hd₂ hj_G) (by omega)
      exact havoid₁ x hx ((ball_ofNat_iff G c₁ r₁ x).mpr hhit₁)
    · by_cases hww : w = wStar
      · subst hww
        have hreach' : Within G r' c' w := within_mono hi (by omega)
        have hdist' : dist G c' w ≤ i := (dist_spec ⟨i, hi⟩).2 i hi
        have he' : excess1 G w c' r' = (r' - dist G c' w) + 1 := by simp [excess1, hreach']
        rw [he'] at hexc
        have hreach₁ : Within G r₁ c₁ w := by
          by_cases hr1 : Within G r₁ c₁ w
          · exact hr1
          · simp [excess1, hr1] at hexc
        simp only [excess1, if_pos hreach₁] at hexc
        have hd₁ : Within G (dist G c₁ w) c₁ w := (dist_spec ⟨r₁, hreach₁⟩).1
        have hsum_le : dist G c₁ w + j ≤ r₁ := by
          have := (dist_spec ⟨r₁, hreach₁⟩).2 r₁ hreach₁
          omega
        have hhit₁ : Within G r₁ c₁ x := within_mono (within_join hd₁ hj_G) hsum_le
        exact havoid₁ x hx ((ball_ofNat_iff G c₁ r₁ x).mpr hhit₁)
      · obtain ⟨z, hz, _, _, path⟩ := near_other w (j + 1) x hw₁ hw₂ hww hx ⟨hw, by omega, hj⟩
        have pathG := within_exit_to_G path
        exact avoid' z hz ((ball_ofNat_iff G c' r' z).mpr (within_mono (within_join hi pathG) (by omega)))

end ExitLevelAndMinExcessGeometry

section SurrogateShiftLemma

/-- Geodesic surrogate ball shifting inside `S.left`: starting from `(c₀, r₀)` covering
    `exitCore S O U`, walks to a locally radius-minimal `(c₁, r₁)` with
    `Ball G c₁ r₁ ⊆ Ball G c₀ r₀`, achieving tightness (`δ = 0`) at some active gate `z₁ ∈ oList`
    and — whenever `¬ S.wall c₁` — a second active gate `z₂ ≠ z₁` of slack `δ₂ ∈ {0, 1}`. -/
theorem surrogate_shift {n : Nat} {G : Graph n} (S : Cut G)
    (O U : VertexSet n) (oList : List (Fin n))
    (hO_eq : O = fun z => z ∈ oList)
    (hO_wall : Subset O S.wall)
    (hO_min : ∀ w, O w → 0 < exitMinLvl S U w ∧
      ∃ y, U y ∧ exitLevel S w (exitMinLvl S U w) y)
    (hne_o : ∃ z, z ∈ oList)
    (c₀ : Fin n) (r₀ : Nat)
    (hl₀ : S.left c₀)
    (hcov₀ : ∀ w ∈ oList, Within G r₀ c₀ w ∧ dist G c₀ w + (exitMinLvl S U w - 1) ≤ r₀) :
    ∃ (c₁ : Fin n) (r₁ : Nat) (z₁ : Fin n),
      S.left c₁ ∧
      Subset (Ball G c₁ (r₁ : Int)) (Ball G c₀ (r₀ : Int)) ∧
      Subset (exitCore S O U) (Ball G c₁ (r₁ : Int)) ∧
      (∀ w ∈ oList, Within G r₁ c₁ w ∧ dist G c₁ w + (exitMinLvl S U w - 1) ≤ r₁) ∧
      z₁ ∈ oList ∧
      r₁ = dist G c₁ z₁ + (exitMinLvl S U z₁ - 1) ∧
      (¬ S.wall c₁ →
        ∃ (z₂ : Fin n) (δ₂ : Nat),
          z₂ ∈ oList ∧ z₂ ≠ z₁ ∧ δ₂ ≤ 1 ∧
          r₁ = dist G c₁ z₂ + (exitMinLvl S U z₂ - 1) + δ₂) := by
  classical
  induction r₀ using Nat.strongRecOn generalizing c₀ with
  | ind r₀ ih =>
    obtain ⟨z₀, hz₀_in⟩ := hne_o
    let ρ (c' : Fin n) (z : Fin n) : Nat := dist G c' z + (exitMinLvl S U z - 1)
    let z₁ : Fin n := argmaxList (ρ c₀) (oList.headD z₀) oList.tail
    have hz₁_props : z₁ ∈ oList ∧ ∀ z ∈ oList, ρ c₀ z ≤ ρ c₀ z₁ := by
      cases ho : oList with
      | nil => rw [ho] at hz₀_in; nomatch hz₀_in
      | cons zH zT =>
        have hzs : z₁ = argmaxList (ρ c₀) zH zT := by simp [z₁, ho]
        rw [hzs]
        obtain ⟨hmem, hle_h, hall_t⟩ := argmaxList_spec (ρ c₀) zH zT
        refine ⟨?_, ?_⟩
        · rcases hmem with h1 | h2
          · rw [h1]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem zH h2
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hzt
          · exact hle_h
          · exact hall_t z hzt
    obtain ⟨hz₁_mem, hz₁_max⟩ := hz₁_props
    have hr_le : ρ c₀ z₁ ≤ r₀ := (hcov₀ z₁ hz₁_mem).2
    by_cases hshrink : ρ c₀ z₁ < r₀
    · have hcov_s : ∀ w ∈ oList, Within G (ρ c₀ z₁) c₀ w ∧ ρ c₀ w ≤ ρ c₀ z₁ := by
        intro w hw
        have hw_le := hz₁_max w hw
        have hd_w : Within G (dist G c₀ w) c₀ w := (dist_spec ⟨r₀, (hcov₀ w hw).1⟩).1
        have hd_le_ρ : dist G c₀ w ≤ ρ c₀ z₁ := by
          have : dist G c₀ w ≤ ρ c₀ w := by dsimp [ρ]; omega
          exact Nat.le_trans this hw_le
        exact ⟨within_mono hd_w hd_le_ρ, hw_le⟩
      obtain ⟨c₁, r₁, z₁', hl₁, hsub₁, hcore₁, hcov₁, hz₁', heq₁, hwall₁⟩ :=
        ih (ρ c₀ z₁) hshrink c₀ hl₀ hcov_s
      refine ⟨c₁, r₁, z₁', hl₁, ?_, hcore₁, hcov₁, hz₁', heq₁, hwall₁⟩
      intro x hx
      have hx' := (ball_ofNat_iff G c₀ (ρ c₀ z₁) x).mp (hsub₁ x hx)
      exact (ball_ofNat_iff G c₀ r₀ x).mpr (within_mono hx' (by omega))
    · have hr₀_eq : r₀ = ρ c₀ z₁ := by omega
      by_cases hstep : 1 ≤ r₀ ∧ ∃ nb : Fin n, G.adj c₀ nb ∧ S.left nb ∧
          ∀ w ∈ oList, Within G (r₀ - 1) nb w ∧ ρ nb w ≤ r₀ - 1
      · obtain ⟨hr_pos, nb, hadj, hlnb, hcov_nb⟩ := hstep
        obtain ⟨c₁, r₁, z₁', hl₁, hsub₁, hcore₁, hcov₁, hz₁', heq₁, hwall₁⟩ :=
          ih (r₀ - 1) (by omega) nb hlnb hcov_nb
        refine ⟨c₁, r₁, z₁', hl₁, ?_, hcore₁, hcov₁, hz₁', heq₁, hwall₁⟩
        intro x hx
        have hx' := (ball_ofNat_iff G nb (r₀ - 1) x).mp (hsub₁ x hx)
        have hx0 : Within G ((r₀ - 1) + 1) c₀ x := Or.inr ⟨nb, hadj, hx'⟩
        have hrew : (r₀ - 1) + 1 = r₀ := by omega
        rw [hrew] at hx0
        exact (ball_ofNat_iff G c₀ r₀ x).mpr hx0
      · have hcore₀ : Subset (exitCore S O U) (Ball G c₀ (r₀ : Int)) := by
          rintro x ⟨w, hwO, hall⟩
          have hw_mem : w ∈ oList := by rw [hO_eq] at hwO; exact hwO
          obtain ⟨_, y, hyU, hlev_y⟩ := hO_min w hwO
          have ⟨_, _, path⟩ := hall (exitMinLvl S U w) y hyU hlev_y
          have pathG := within_exit_to_G path
          have hd_w : Within G (dist G c₀ w) c₀ w := (dist_spec ⟨r₀, (hcov₀ w hw_mem).1⟩).1
          have hle_w := (hcov₀ w hw_mem).2
          exact (ball_ofNat_iff G c₀ r₀ x).mpr (within_mono (within_join hd_w pathG) (by omega))
        refine ⟨c₀, r₀, z₁, hl₀, fun _ h => h, hcore₀, hcov₀, hz₁_mem, hr₀_eq, ?_⟩
        intro hnwall
        have hz₁_O : O z₁ := by rw [hO_eq]; exact hz₁_mem
        have hz₁_wall : S.wall z₁ := hO_wall z₁ hz₁_O
        have hne_cz : c₀ ≠ z₁ := fun e => hnwall (e ▸ hz₁_wall)
        have hd_z₁ : Within G (dist G c₀ z₁) c₀ z₁ := (dist_spec ⟨r₀, (hcov₀ z₁ hz₁_mem).1⟩).1
        have hd_pos : 1 ≤ dist G c₀ z₁ := by
          cases hd : dist G c₀ z₁ with
          | zero => rw [hd] at hd_z₁; exact False.elim (hne_cz hd_z₁)
          | succ d => omega
        have hr_pos : 1 ≤ r₀ := by dsimp [ρ] at hr₀_eq; omega
        obtain ⟨d, hd_eq⟩ : ∃ d, dist G c₀ z₁ = d + 1 := ⟨dist G c₀ z₁ - 1, by omega⟩
        rw [hd_eq] at hd_z₁
        rcases hd_z₁ with hshort | ⟨nb, hadj, hnb_z₁⟩
        · have hbad := (dist_spec ⟨r₀, (hcov₀ z₁ hz₁_mem).1⟩).2 d hshort
          omega
        · have hlnb : S.left nb := by
            rcases S.edge c₀ nb hadj with ⟨_, hln⟩ | ⟨hrc, _⟩
            · exact hln
            · exact False.elim (hnwall ⟨hl₀, hrc⟩)
          have hnot_all : ¬ ∀ w ∈ oList, Within G (r₀ - 1) nb w ∧ ρ nb w ≤ r₀ - 1 :=
            fun hall => hstep ⟨hr_pos, nb, hadj, hlnb, hall⟩
          have hex_bad : ∃ z₂ ∈ oList, ¬ (Within G (r₀ - 1) nb z₂ ∧ ρ nb z₂ ≤ r₀ - 1) := by
            apply Classical.byContradiction
            intro hno
            apply hnot_all
            intro w hw
            exact Classical.byContradiction fun hnw => hno ⟨w, hw, hnw⟩
          obtain ⟨z₂, hz₂_mem, hbad_z₂⟩ := hex_bad
          have hd_nb_z₁ : dist G nb z₁ ≤ d := (dist_spec ⟨d, hnb_z₁⟩).2 d hnb_z₁
          have hz₁_ok : Within G (r₀ - 1) nb z₁ ∧ ρ nb z₁ ≤ r₀ - 1 := by
            have h1 : ρ c₀ z₁ = d + 1 + (exitMinLvl S U z₁ - 1) := by dsimp [ρ]; rw [hd_eq]
            have hle1 : ρ nb z₁ ≤ r₀ - 1 := by dsimp [ρ]; omega
            refine ⟨within_mono hnb_z₁ (by omega), hle1⟩
          have hz₂_ne : z₂ ≠ z₁ := fun e => hbad_z₂ (e ▸ hz₁_ok)
          have hw_c₀_z₂ : Within G (dist G c₀ z₂) c₀ z₂ := (dist_spec ⟨r₀, (hcov₀ z₂ hz₂_mem).1⟩).1
          have hw_nb_z₂ : Within G (dist G c₀ z₂ + 1) nb z₂ :=
            Or.inr ⟨c₀, G.symmetric c₀ nb hadj, hw_c₀_z₂⟩
          have hd_nb_z₂ : dist G nb z₂ ≤ dist G c₀ z₂ + 1 :=
            (dist_spec ⟨_, hw_nb_z₂⟩).2 _ hw_nb_z₂
          have hρ_le : ρ c₀ z₂ ≤ r₀ := (hcov₀ z₂ hz₂_mem).2
          have hρ_ge : r₀ - 1 ≤ ρ c₀ z₂ := by
            apply Classical.byContradiction
            intro hlt
            have hρc : ρ c₀ z₂ = dist G c₀ z₂ + (exitMinLvl S U z₂ - 1) := rfl
            have h1 : ρ nb z₂ ≤ r₀ - 1 := by dsimp [ρ]; omega
            have h2 : Within G (r₀ - 1) nb z₂ :=
              within_mono hw_nb_z₂ (by omega)
            exact hbad_z₂ ⟨h2, h1⟩
          refine ⟨z₂, r₀ - ρ c₀ z₂, hz₂_mem, hz₂_ne, by omega, by dsimp [ρ] at hρ_le ⊢; omega⟩

end SurrogateShiftLemma

section PureBridgeAndAnchorAbsorption

/-- Endpoint-only bridge cut depending solely on `(pLo, pHi)` (no `base`, `lo`, or `hi`). -/
noncomputable def pureBridgeCut {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (pLo pHi : Fin a) : Cut G :=
  let qLo := stepToward D pLo pHi
  let qHi := stepToward D pHi pLo
  let gLo := safeAdhesion D pLo qLo
  let gHi := safeAdhesion D pHi qHi
  let gWall : VertexSet n := fun v => gLo v ∨ gHi v
  let P : Fin a → Prop := fun i => i = pLo ∨ i = pHi
  let T_int := avoidGraph D.forest P
  let Bad (q : Fin a) : Prop :=
    (ParentAdj D.forest q pLo ∧ ∃ v, D.bags q v ∧ D.bags pLo v ∧ ¬ gLo v) ∨
    (ParentAdj D.forest q pHi ∧ ∃ v, D.bags q v ∧ D.bags pHi v ∧ ¬ gHi v)
  let Good (i : Fin a) : Prop :=
    pLo ≠ pHi ∧ ¬ P i ∧ (∃ r, Within T_int r qLo i) ∧ ¬ ∃ r q, Within T_int r i q ∧ Bad q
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
          intro b c hbc hbb hbc_v ⟨hne_p, hnp_b, ⟨rw, hw_qb⟩, hnobad_b⟩
          have hnp_c : ¬ P c := by
            rintro (rfl | rfl)
            · exact hnobad_b ⟨0, b, rfl, Or.inl ⟨hbc, v, hbb, hbc_v, fun h => hnw (Or.inl h)⟩⟩
            · exact hnobad_b ⟨0, b, rfl, Or.inr ⟨hbc, v, hbb, hbc_v, fun h => hnw (Or.inr h)⟩⟩
          have hadj_bc : T_int.adj b c := ⟨hbc, hnp_b, hnp_c⟩
          have hw_qc : Within T_int (rw + 1) qLo c :=
            within_join hw_qb (Or.inr ⟨c, hadj_bc, rfl⟩)
          refine ⟨hne_p, hnp_c, ⟨rw + 1, hw_qc⟩, ?_⟩
          rintro ⟨r', q, hw_cq, hbad_q⟩
          exact hnobad_b ⟨r' + 1, q, Or.inr ⟨c, hadj_bc, hw_cq⟩, hbad_q⟩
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

theorem pureBridgeCut_wall_sub {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (pLo pHi : Fin a) :
    ∀ x, (pureBridgeCut D pLo pHi).wall x →
      safeAdhesion D pLo (stepToward D pLo pHi) x ∨
      safeAdhesion D pHi (stepToward D pHi pLo) x := by
  intro x ⟨hl, hr⟩
  rcases hl with hg | hgood
  · exact hg
  · rcases hr with hg | hngood
    · exact hg
    · exact False.elim (hngood hgood)

theorem pureBridgeCut_wall_bound {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (pLo pHi : Fin a) :
    setCard (pureBridgeCut D pLo pHi).wall ≤ 2 * t := by
  have hcard := setCard_union_le (pureBridgeCut_wall_sub D pLo pHi)
  have b1 := safeAdhesion_wall_bound D pLo (stepToward D pLo pHi)
  have b2 := safeAdhesion_wall_bound D pHi (stepToward D pHi pLo)
  omega

/-- Pruned `≤ 2`-anchor single-bag descriptors (eliminating `.threeBagLo` and `.threeBagHi`). -/
def specsBagSub (t : Nat) {n : Nat} : Nat → List (Fin n) → List (PathCutSpec n t)
  | 1, [x] => [.oneBag x]
  | 2, [x, y] => [.twoTopBagLo x y, .twoLo0BagHi x y, .twoLo1BagHi x y]
  | _, _ => []

def mBagSub : Nat → Nat
  | 1 => 1
  | 2 => 3
  | _ => 0

theorem specsBagSub_length_le {n : Nat} (t r : Nat) (xs : List (Fin n)) :
    (specsBagSub t r xs).length ≤ mBagSub r := by
  match r, xs with
  | 1, [_] | 2, [_, _] => simp [specsBagSub, mBagSub]
  | 1, [] | 1, _ :: _ :: _ => simp [specsBagSub, mBagSub]
  | 2, [] | 2, [_] | 2, _ :: _ :: _ :: _ => simp [specsBagSub, mBagSub]
  | 0, _ | 3, _ | _ + 4, _ => simp [specsBagSub, mBagSub]

private theorem specsBagSub_r_le_two {n t r : Nat} {xs : List (Fin n)} {sp : PathCutSpec n t}
    (h : sp ∈ specsBagSub t r xs) : r ≤ 2 := by
  match r, xs with
  | 1, [_] | 2, [_, _] => omega
  | 1, [] | 1, _ :: _ :: _ | 2, [] | 2, [_] | 2, _ :: _ :: _ :: _
  | 0, _ | 3, _ | _ + 4, _ => simp [specsBagSub] at h

noncomputable def evalPathCutPure {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) : PathCutSpec n t → Cut G
  | .twoLo0Bridge x y =>
    pureBridgeCut D (home D x) (rep D (join D (home D x) (home D y) - 1) (home D x))
  | .twoLo1Bridge x y =>
    pureBridgeCut D (home D y) (rep D (join D (home D y) (home D x) - 1) (home D y))
  | .threeBridge x y z =>
    let p := threeParams D x y z
    pureBridgeCut D (rep D p.2.1 p.1) (rep D p.2.2 p.1)
  | sp => evalPathCut D sp

theorem specsTrim_pure_wall_bound {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (r : Nat) (xs : List (Fin n)) :
    ∀ sp ∈ specsTrim t r xs, setCard (evalPathCutPure D sp).wall ≤ t := by
  intro sp hsp
  have h1 := specsTrim_wall_bound D r xs sp hsp
  match r, xs with
  | 1, [x] =>
    simp [specsTrim] at hsp; obtain ⟨d, rfl⟩ := hsp; simpa [evalPathCutPure] using h1
  | 2, [x, y] =>
    simp only [specsTrim, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hsp
    rcases hsp with (((⟨d, rfl⟩ | ⟨d, rfl⟩) | ⟨d, rfl⟩) | ⟨d, rfl⟩) | ⟨d, rfl⟩ <;>
      simpa [evalPathCutPure] using h1
  | 3, [x, y, z] =>
    simp only [specsTrim, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hsp
    rcases hsp with ⟨d, rfl⟩ | ⟨d, rfl⟩ <;> simpa [evalPathCutPure] using h1
  | 1, [] | 1, _ :: _ :: _ | 2, [] | 2, [_] | 2, _ :: _ :: _ :: _
  | 3, [] | 3, [_] | 3, [_, _] | 3, _ :: _ :: _ :: _ :: _
  | 0, _ | _ + 4, _ => simp [specsTrim] at hsp

theorem specsBagSub_pure_wall_bound {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (r : Nat) (xs : List (Fin n)) :
    ∀ sp ∈ specsBagSub t r xs, setCard (evalPathCutPure D sp).wall ≤ t + 1 := by
  intro sp hsp
  match r, xs with
  | 1, [x] =>
    simp [specsBagSub] at hsp; subst hsp
    simpa [evalPathCutPure, evalPathCut] using singleBagCut_wall_bound D (home D x)
  | 2, [x, y] =>
    simp [specsBagSub] at hsp
    rcases hsp with rfl | rfl | rfl <;>
      simpa [evalPathCutPure, evalPathCut] using singleBagCut_wall_bound D _
  | 1, [] | 1, _ :: _ :: _ | 2, [] | 2, [_] | 2, _ :: _ :: _ :: _
  | 0, _ | 3, _ | _ + 4, _ => simp [specsBagSub] at hsp

theorem specsBridge_pure_wall_bound {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (r : Nat) (xs : List (Fin n)) :
    ∀ sp ∈ specsBridge t r xs, setCard (evalPathCutPure D sp).wall ≤ 2 * t := by
  intro sp hsp
  match r, xs with
  | 2, [x, y] =>
    simp [specsBridge] at hsp
    rcases hsp with rfl | rfl <;> exact pureBridgeCut_wall_bound D _ _
  | 3, [x, y, z] =>
    simp [specsBridge] at hsp; subst hsp; exact pureBridgeCut_wall_bound D _ _
  | 2, [] | 2, [_] | 2, _ :: _ :: _ :: _
  | 3, [] | 3, [_] | 3, [_, _] | 3, _ :: _ :: _ :: _ :: _
  | 0, _ | 1, _ | _ + 4, _ => simp [specsBridge] at hsp

private theorem strictAncestor_depth_lt_local {a h : Nat} (F : ForestWitness a h) {u v : Fin a}
    (hsa : StrictAncestor F u v) : F.depth u < F.depth v := by
  induction hsa with
  | @parent x y hxy => have := F.parent_depth x y hxy; omega
  | @trans _ _ _ _ _ ih1 ih2 => omega

private theorem inSubtree_depth_le_local {a h : Nat} (F : ForestWitness a h) {u v : Fin a}
    (hsub : InSubtree F u v) : F.depth u ≤ F.depth v := by
  rcases hsub with rfl | hsa
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (strictAncestor_depth_lt_local F hsa)

private theorem key_lt_local {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {i j : Fin a} (h : ParentStep D.forest i j) :
    key D j < key D i := by
  have e := D.forest.parent_depth i j h
  have := D.forest.depth_lt j
  have h' : a - D.forest.depth i = (a - D.forest.depth j) + 1 := by omega
  simp only [key, h', Nat.add_mul, Nat.one_mul]; omega

private theorem rep_root_local {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) : ∀ m : Nat, rep D m D.root = D.root
  | 0 => rfl
  | m + 1 => by
    have ih := rep_root_local D m
    have hnone : D.forest.parent D.root = none := (D.root_unique D.root).mpr rfl
    change (if key D (rep D m D.root) = m then
      (D.forest.parent (rep D m D.root)).getD (rep D m D.root) else rep D m D.root) = D.root
    rw [ih, hnone]; simp

private theorem rep_unchanged_local {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {k : Nat} {i : Fin a} (h : k ≤ key D i) :
    rep D k i = i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : rep D k i = i := ih (by omega)
    change (if key D (rep D k i) = k then
      (D.forest.parent (rep D k i)).getD (rep D k i) else rep D k i) = i
    rw [hk, if_neg (by omega)]

private theorem rep_persists_local {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {k l : Nat} {i j : Fin a}
    (e : rep D k i = rep D k j) (h : k ≤ l) : rep D l i = rep D l j := by
  induction h with
  | refl => exact e
  | step _ ih =>
    change (if _ then _ else _) = (if _ then _ else _)
    rw [ih]

private theorem rep_key_ge_or_root {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) :
    ∀ (k : Nat) (i : Fin a), k ≤ key D (rep D k i) ∨ rep D k i = D.root
  | 0, _ => Or.inl (Nat.zero_le _)
  | k + 1, i => by
    change k + 1 ≤ key D (if key D (rep D k i) = k then
      (D.forest.parent (rep D k i)).getD (rep D k i) else rep D k i) ∨
      (if key D (rep D k i) = k then
      (D.forest.parent (rep D k i)).getD (rep D k i) else rep D k i) = D.root
    rcases rep_key_ge_or_root D k i with hge | hroot
    · by_cases heq : key D (rep D k i) = k
      · rw [if_pos heq]
        cases hp : D.forest.parent (rep D k i) with
        | none => exact Or.inr ((D.root_unique _).mp hp)
        | some p =>
          have hlt : key D (rep D k i) < key D p := key_lt_local D hp
          simp only [Option.getD_some]
          exact Or.inl (by omega)
      · rw [if_neg heq]
        exact Or.inl (by omega)
    · have hnone : D.forest.parent D.root = none := (D.root_unique D.root).mpr rfl
      rw [hroot, hnone]; simp

private theorem rep_inSubtree {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) :
    ∀ (k : Nat) (i : Fin a), InSubtree D.forest (rep D k i) i
  | 0, _ => Or.inl rfl
  | k + 1, i => by
    have ih := rep_inSubtree D k i
    let r := rep D k i
    change InSubtree D.forest (if key D r = k then (D.forest.parent r).getD r else r) i
    by_cases hk : key D r = k
    · rw [if_pos hk]
      cases hp : D.forest.parent r with
      | none => simp; exact ih
      | some p =>
        simp only [Option.getD_some]
        rcases ih with heq | hsa
        · exact Or.inr (heq ▸ .parent hp)
        · exact Or.inr (.trans (.parent hp) hsa)
    · rw [if_neg hk]; exact ih

private theorem strictAncestor_key_lt {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {p x : Fin a}
    (hsa : StrictAncestor D.forest p x) : key D x < key D p := by
  induction hsa with
  | @parent u v huv => exact key_lt_local D huv
  | @trans _ _ _ _ _ ih1 ih2 => omega

private theorem inSubtree_rep_at_key {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {q x : Fin a}
    (hsub : InSubtree D.forest q x) : rep D (key D q) x = q := by
  rcases hsub with rfl | hsa
  · exact rep_unchanged_local D (Nat.le_refl _)
  · have aux : ∀ {u v : Fin a}, StrictAncestor D.forest u v →
        rep D (key D u) v = rep D (key D u) u := by
      intro u v hst
      induction hst with
      | @parent p c hpc =>
        have hlt := key_lt_local D hpc
        rcases Sweep.edge D hpc (key D p) with hsame | _
        · exact hsame.symm
        · have hc0 : rep D (key D c) c = c := rep_unchanged_local D (Nat.le_refl _)
          have hc1 : rep D (key D c + 1) c = p := by
            change (if key D (rep D (key D c) c) = key D c then
              (D.forest.parent (rep D (key D c) c)).getD (rep D (key D c) c) else rep D (key D c) c) = p
            rw [hc0]
            have hsome : D.forest.parent c = some p := hpc
            simp [hsome]
          have hp1 : rep D (key D c + 1) p = p := rep_unchanged_local D (by omega)
          exact rep_persists_local D (hc1.trans hp1.symm) (by omega)
      | @trans a1 a2 a3 h12 _ ih12 ih23 =>
        have hlt12 := strictAncestor_key_lt D h12
        have h23_at_1 : rep D (key D a1) a3 = rep D (key D a1) a2 :=
          rep_persists_local D ih23 (by omega)
        exact h23_at_1.trans ih12
    exact (aux hsa).trans (rep_unchanged_local D (Nat.le_refl _))

private theorem stable_avoid_rep_local {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {base i j : Fin a} (k : Nat)
    (he : ParentAdj D.forest i j)
    (hi : i ≠ rep D k base) (hj : j ≠ rep D k base) :
    rep D k i = rep D k base ↔ rep D k j = rep D k base := by
  have step_lem : ∀ {p q : Fin a}, ParentStep D.forest p q →
      p ≠ rep D k base → q ≠ rep D k base →
      (rep D k p = rep D k base ↔ rep D k q = rep D k base) := by
    intro p q hpq hp hq
    rcases Sweep.edge D hpq k with hsame | ⟨hpp, hqq⟩
    · simp [hsame]
    · constructor
      · intro e; exact False.elim (hp (hpp.symm.trans e))
      · intro e; exact False.elim (hq (hqq.symm.trans e))
  rcases he with hij | hji
  · exact step_lem hij hi hj
  · exact (step_lem hji hj hi).symm

private theorem walk_band_invariant {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (base : Fin a) (lo hi : Nat) :
    let pLo := rep D lo base
    let pHi := rep D hi base
    let T_int := avoidGraph D.forest (fun i => i = pLo ∨ i = pHi)
    ∀ {m : Nat} {i j : Fin a}, ¬ (i = pLo ∨ i = pHi) →
      Within T_int m i j → (band D base lo hi i ↔ band D base lo hi j) := by
  intro pLo pHi T_int m
  induction m with
  | zero => intro i j _ h; cases h; exact Iff.rfl
  | succ m ih =>
    intro i j hni hw
    rcases hw with h0 | ⟨y, hy, hyj⟩
    · exact ih hni h0
    · have hhi := stable_avoid_rep_local D hi hy.1
        (fun e => hy.2.1 (Or.inr e)) (fun e => hy.2.2 (Or.inr e))
      have hlo := stable_avoid_rep_local D lo hy.1
        (fun e => hy.2.1 (Or.inl e)) (fun e => hy.2.2 (Or.inl e))
      have hiy : band D base lo hi i ↔ band D base lo hi y := by
        dsimp [band]
        exact ⟨fun ⟨h1, h2⟩ => ⟨hhi.mp h1, fun e => h2 (hlo.mpr e)⟩,
               fun ⟨h1, h2⟩ => ⟨hhi.mpr h1, fun e => h2 (hlo.mp e)⟩⟩
      exact hiy.trans (ih hy.2.2 hyj)

private theorem sweep_swap_local {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (u v : Fin a) :
    join D u v = join D v u := by
  apply Nat.le_antisymm <;> exact (same D).mp (((same D).mpr (Nat.le_refl _)).symm)

private theorem ultrametric_join_local {a n t : Nat} {G : Graph n}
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

private theorem sort2_bag_lo {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {X : VertexSet n} {u v c₁ : Fin n}
    (hu : X u) (hv : X v) (hne : u ≠ v)
    (hc₁ : D.bags (rep D (join D (home D u) (home D v)) (home D u)) c₁) :
    ∃ sp : PathCutSpec n t,
      sp.Ordered ∧
      sp.verts.length ∈ ([1, 2] : List Nat) ∧
      sp ∈ specsBagSub t sp.verts.length sp.verts ∧
      (∀ z ∈ sp.verts, X z) ∧
      (evalPathCutPure D sp).left c₁ ∧
      Subset X (evalPathCutPure D sp).right := by
  have hval_ne := Fin.val_ne_of_ne hne
  by_cases hlt : u.val < v.val
  · refine ⟨.twoTopBagLo u v, hlt, by simp [PathCutSpec.verts],
      by simp [PathCutSpec.verts, specsBagSub], ?_, hc₁, fun _ _ => trivial⟩
    intro z hz; simp [PathCutSpec.verts] at hz; rcases hz with rfl | rfl <;> assumption
  · have hvu : v.val < u.val := by omega
    have hswap : join D (home D v) (home D u) = join D (home D u) (home D v) :=
      sweep_swap_local D _ _
    have hrep : rep D (join D (home D v) (home D u)) (home D v) =
        rep D (join D (home D u) (home D v)) (home D u) := by
      rw [hswap]
      exact ((same D).mpr (Nat.le_refl _)).symm
    refine ⟨.twoTopBagLo v u, hvu, by simp [PathCutSpec.verts],
      by simp [PathCutSpec.verts, specsBagSub], ?_, ?_, fun _ _ => trivial⟩
    · intro z hz; simp [PathCutSpec.verts] at hz; rcases hz with rfl | rfl <;> assumption
    · dsimp [evalPathCutPure, evalPathCut, singleBagCut]; rw [hrep]; exact hc₁

private theorem sort2_bag_hi {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {X : VertexSet n} {u w c₁ : Fin n}
    (hu : X u) (hw : X w) (hne : u ≠ w)
    (hc₁ : D.bags (rep D (join D (home D u) (home D w) - 1) (home D u)) c₁) :
    ∃ sp : PathCutSpec n t,
      sp.Ordered ∧
      sp.verts.length ∈ ([1, 2] : List Nat) ∧
      sp ∈ specsBagSub t sp.verts.length sp.verts ∧
      (∀ z ∈ sp.verts, X z) ∧
      (evalPathCutPure D sp).left c₁ ∧
      Subset X (evalPathCutPure D sp).right := by
  have hval_ne := Fin.val_ne_of_ne hne
  by_cases hlt : u.val < w.val
  · refine ⟨.twoLo0BagHi u w, hlt, by simp [PathCutSpec.verts],
      by simp [PathCutSpec.verts, specsBagSub], ?_, hc₁, fun _ _ => trivial⟩
    intro z hz; simp [PathCutSpec.verts] at hz; rcases hz with rfl | rfl <;> assumption
  · have hwu : w.val < u.val := by omega
    refine ⟨.twoLo1BagHi w u, hwu, by simp [PathCutSpec.verts],
      by simp [PathCutSpec.verts, specsBagSub], ?_, hc₁, fun _ _ => trivial⟩
    intro z hz; simp [PathCutSpec.verts] at hz; rcases hz with rfl | rfl <;> assumption

private def sort2_local {n : Nat} (u v : Fin n) : Fin n × Fin n :=
  if u.val < v.val then (u, v) else (v, u)

private def sort3_local {n : Nat} (u v w : Fin n) : Fin n × Fin n × Fin n :=
  let (a, b) := sort2_local u v
  if w.val < a.val then (w, a, b)
  else if w.val < b.val then (a, w, b)
  else (a, b, w)

private theorem sort3_props_local {n : Nat} {u v w : Fin n}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    let (x, y, z) := sort3_local u v w
    x.val < y.val ∧ y.val < z.val ∧
    ((x = u ∧ y = v ∧ z = w) ∨ (x = u ∧ y = w ∧ z = v) ∨
     (x = v ∧ y = u ∧ z = w) ∨ (x = v ∧ y = w ∧ z = u) ∨
     (x = w ∧ y = u ∧ z = v) ∨ (x = w ∧ y = v ∧ z = u)) := by
  have nuv := Fin.val_ne_of_ne huv
  have nuw := Fin.val_ne_of_ne huw
  have nvw := Fin.val_ne_of_ne hvw
  dsimp [sort3_local, sort2_local]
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

private theorem threeParams_reps_local {a n t : Nat} {G : Graph n}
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
  have h_vu : join D (home D v) (home D u) = join D (home D u) (home D v) := sweep_swap_local D _ _
  have h_wu : join D (home D w) (home D u) = join D (home D u) (home D w) := sweep_swap_local D _ _
  have h_vw : join D (home D v) (home D w) = join D (home D u) (home D w) := ultrametric_join_local D hlt
  have h_wv : join D (home D w) (home D v) = join D (home D u) (home D w) :=
    (sweep_swap_local D _ _).trans h_vw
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
    intro a1 a2 h; have h12 : a1 ≤ a2 := Nat.le_of_lt h
    refine ⟨by simp [Nat.min_eq_left h12], by simp [Nat.max_eq_right h12],
            by simp [Nat.min_eq_left h12, Nat.min_eq_right h12], by simp [Nat.max_eq_right h12],
            by simp [Nat.min_eq_right h12], by simp [Nat.max_eq_left h12], by omega⟩
  obtain ⟨m1, x1, m2, x2, m3, x3, hne⟩ := hmin1 _ _ hlt
  rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · dsimp only [threeParams]; rw [h_vw, m1, x1]; simp
  · dsimp only [threeParams]; rw [h_wv, m2, x2]; simp
  · dsimp only [threeParams]; rw [h_vu, h_vw, m1, x1]; simp [hrep_lo, hrep_hi]
  · dsimp only [threeParams]; rw [h_vw, h_vu, h_wu, m2, x2]; simp [hrep_lo, hrep_hi]
  · dsimp only [threeParams]; rw [h_wu, h_wv, m3, x3]; simp [hne]
  · dsimp only [threeParams]; rw [h_wv, h_wu, h_vu, m3, x3]; simp [hne, hrep_lo, hrep_hi]

/-- Extracts canonical `(u, v, w)` permutation of `(x, y, z)` whenever `threeParams D x y z`
    forms a nonempty band `band D p.1 p.2.1 p.2.2 i`. -/
private theorem threeParams_extract_triple {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) {x y z : Fin n} {i : Fin a}
    (hord : x.val < y.val ∧ y.val < z.val)
    (hband : band D (threeParams D x y z).1 (threeParams D x y z).2.1 (threeParams D x y z).2.2 i) :
    ∃ u v w : Fin n,
      u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      ((x = u ∧ y = v ∧ z = w) ∨ (x = u ∧ y = w ∧ z = v) ∨
       (x = v ∧ y = u ∧ z = w) ∨ (x = v ∧ y = w ∧ z = u) ∨
       (x = w ∧ y = u ∧ z = v) ∨ (x = w ∧ y = v ∧ z = u)) ∧
      join D (home D u) (home D v) < join D (home D u) (home D w) := by
  have hxy : x ≠ y := fun e => by rw [e] at hord; omega
  have hxz : x ≠ z := fun e => by rw [e] at hord; omega
  have hyz : y ≠ z := fun e => by rw [e] at hord; omega
  have h1_band : join D (threeParams D x y z).1 i ≤ (threeParams D x y z).2.2 :=
    (same D).mp hband.1.symm
  have h2_band : ¬ join D (threeParams D x y z).1 i ≤ (threeParams D x y z).2.1 := fun hle =>
    hband.2 ((same D).mpr hle).symm
  have hband_lt : (threeParams D x y z).2.1 < (threeParams D x y z).2.2 := by omega
  dsimp only [threeParams] at hband_lt
  generalize hjxy : join D (home D x) (home D y) = jxy at hband_lt
  generalize hjxz : join D (home D x) (home D z) = jxz at hband_lt
  generalize hjyz : join D (home D y) (home D z) = jyz at hband_lt
  simp only [Nat.min_def, Nat.max_def] at hband_lt
  by_cases h1 : jxy ≤ jxz ∧ jxy ≤ jyz
  · by_cases hlt1 : jxy < jxz
    · exact ⟨x, y, z, hxy, hxz, hyz, Or.inl ⟨rfl, rfl, rfl⟩, by rw [hjxy, hjxz]; exact hlt1⟩
    · have hlt2 : jxy < jyz := by by_cases h_ab : jxy ≤ jxz <;> by_cases h_ac : jxy ≤ jyz <;> by_cases h_bc : jxz ≤ jyz <;> simp only [h_ab, h_ac, h_bc, ↓reduceIte] at hband_lt <;> omega
      refine ⟨y, x, z, hxy.symm, hyz, hxz, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)), ?_⟩
      rw [sweep_swap_local D (home D y) (home D x), hjxy, hjyz]; exact hlt2
  · by_cases h2 : jxz ≤ jxy ∧ jxz ≤ jyz
    · by_cases hlt1 : jxz < jxy
      · exact ⟨x, z, y, hxz, hxy, hyz.symm, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩),
          by rw [hjxz, hjxy]; exact hlt1⟩
      · have hlt2 : jxz < jyz := by by_cases h_ab : jxy ≤ jxz <;> by_cases h_ac : jxy ≤ jyz <;> by_cases h_bc : jxz ≤ jyz <;> simp only [h_ab, h_ac, h_bc, ↓reduceIte] at hband_lt <;> omega
        refine ⟨z, x, y, hxz.symm, hyz.symm, hxy,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))), ?_⟩
        rw [sweep_swap_local D (home D z) (home D x), sweep_swap_local D (home D z) (home D y),
            hjxz, hjyz]
        exact hlt2
    · have h3 : jyz ≤ jxy ∧ jyz ≤ jxz := ⟨by omega, by omega⟩
      by_cases hlt1 : jyz < jxy
      · refine ⟨y, z, x, hyz, hxy.symm, hxz.symm,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))), ?_⟩
        rw [sweep_swap_local D (home D y) (home D x), hjyz, hjxy]; exact hlt1
      · have hlt2 : jyz < jxz := by by_cases h_ab : jxy ≤ jxz <;> by_cases h_ac : jxy ≤ jyz <;> by_cases h_bc : jxz ≤ jyz <;> simp only [h_ab, h_ac, h_bc, ↓reduceIte] at hband_lt <;> omega
        refine ⟨z, y, x, hyz.symm, hxz.symm, hxy.symm,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))), ?_⟩
        rw [sweep_swap_local D (home D z) (home D y), sweep_swap_local D (home D z) (home D x),
            hjyz, hjxz]
        exact hlt2

/-- Bridge metadata carried by `locate_path_pure` when a cut lies in `specsBridge`. -/
structure BridgeMeta {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (X : VertexSet n) (sp : PathCutSpec n t) : Prop where
  exists_endpoints :
    ∃ pLo pHi : Fin a,
      evalPathCutPure D sp = pureBridgeCut D pLo pHi ∧
      pLo ≠ pHi ∧
      StrictAncestor D.forest pHi pLo ∧
      ParentStep D.forest (stepToward D pLo pHi) pLo ∧
      ParentStep D.forest pHi (stepToward D pHi pLo) ∧
      InSubtree D.forest (stepToward D pHi pLo) pLo ∧
      (∀ c₁ : Fin n, (D.bags pLo c₁ ∨ D.bags pHi c₁) →
        ∃ sp_bag : PathCutSpec n t,
          sp_bag.Ordered ∧
          sp_bag.verts.length ∈ ([1, 2] : List Nat) ∧
          sp_bag ∈ specsBagSub t sp_bag.verts.length sp_bag.verts ∧
          (∀ v ∈ sp_bag.verts, X v) ∧
          (evalPathCutPure D sp_bag).left c₁ ∧
          Subset X (evalPathCutPure D sp_bag).right) ∧
      (sp.verts.length = 3 →
        ∃ u v w : Fin n,
          X u ∧ X v ∧ X w ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
          join D (home D u) (home D v) < join D (home D u) (home D w) ∧
          pLo = rep D (join D (home D u) (home D v)) (home D u) ∧
          pHi = rep D (join D (home D u) (home D w) - 1) (home D u) ∧
          (∀ z, X z → ¬ band D (home D u) (join D (home D u) (home D v))
            (join D (home D u) (home D w) - 1) (home D z)))

private theorem choose_bounded_band_pure {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G)
    (hne_bags : ∀ p q, ParentStep D.forest p q → D.bags p ≠ D.bags q)
    (ht : 1 ≤ t) {X : VertexSet n} {c : Fin n} (base : Fin a) (lo hi : Nat)
    (hlo_le_hi : lo ≤ hi)
    (hband_c : band D base lo hi (home D c))
    (hband_X : ∀ x, X x → ¬ band D base lo hi (home D x))
    (hnot_lo : ¬ D.bags (rep D lo base) c)
    (hnot_hi : ¬ D.bags (rep D hi base) c) :
    (∃ dLo : Fin (t + 1),
      (onlyLoCut D base lo hi dLo).left c ∧ Subset X (onlyLoCut D base lo hi dLo).right) ∨
    (∃ dHi : Fin (t + 1),
      (onlyHiCut D base lo hi dHi).left c ∧ Subset X (onlyHiCut D base lo hi dHi).right) ∨
    (let pLo := rep D lo base
     let pHi := rep D hi base
     pLo ≠ pHi ∧
     StrictAncestor D.forest pHi pLo ∧
     ParentStep D.forest (stepToward D pLo pHi) pLo ∧
     ParentStep D.forest pHi (stepToward D pHi pLo) ∧
     InSubtree D.forest (stepToward D pHi pLo) pLo ∧
     (pureBridgeCut D pLo pHi).left c ∧
     Subset X (pureBridgeCut D pLo pHi).right) := by
  classical
  let pLo := rep D lo base
  let pHi := rep D hi base
  let P : Fin a → Prop := fun i => i = pLo ∨ i = pHi
  let T_int := avoidGraph D.forest P
  have hc_not_P : ¬ P (home D c) := by
    rintro (he | he)
    · change home D c = rep D lo base at he
      have hcov : D.bags (home D c) c := (D.vertex_covered c).choose_spec
      rw [he] at hcov; exact hnot_lo hcov
    · change home D c = rep D hi base at he
      have hcov : D.bags (home D c) c := (D.vertex_covered c).choose_spec
      rw [he] at hcov; exact hnot_hi hcov
  by_cases h_only_lo : pLo = pHi ∨ ¬ ∃ r q, Within T_int r (home D c) q ∧ ParentAdj D.forest q pHi
  · have h_choose : ∃ dLo : Fin (t + 1),
        ∀ r q, Within T_int r (home D c) q → ParentAdj D.forest q pLo →
          ∀ v, D.bags q v → D.bags pLo v → trimBag D pLo dLo v := by
      by_cases hex : ∃ r q, Within T_int r (home D c) q ∧ ParentAdj D.forest q pLo
      · obtain ⟨r₀, q₀, hw₀, ha₀⟩ := hex
        obtain ⟨dLo, hdLo⟩ := exists_trimBag_omitting D hne_bags ha₀ ht
        refine ⟨dLo, fun r q hw ha => ?_⟩
        have hq_eq : q = q₀ := unique_exit_neighbor (P := P) (Or.inl rfl) hw hw₀ ha ha₀
        subst hq_eq; exact hdLo
      · exact ⟨⟨0, by omega⟩, fun r q hw ha => False.elim (hex ⟨r, q, hw, ha⟩)⟩
    obtain ⟨dLo, hdLo⟩ := h_choose
    left
    refine ⟨dLo, ?_, ?_⟩
    · right
      refine ⟨hband_c, hc_not_P, ?_⟩
      rintro ⟨r, q, hw, (⟨hne, haHi⟩ | ⟨haLo, v, hqv, hpv, hng⟩)⟩
      · rcases h_only_lo with heq | hnoHi
        · exact hne heq
        · exact hnoHi ⟨r, q, hw, haHi⟩
      · exact hng (hdLo r q hw haLo v hqv hpv)
    · intro x hx; right; intro hgood; exact hband_X x hx hgood.1
  · have hp_ne : pLo ≠ pHi := fun e => h_only_lo (Or.inl e)
    have hex_hi : ∃ r q, Within T_int r (home D c) q ∧ ParentAdj D.forest q pHi :=
      Classical.byContradiction fun hno => h_only_lo (Or.inr hno)
    by_cases hex_lo : ∃ r q, Within T_int r (home D c) q ∧ ParentAdj D.forest q pLo
    · right; right
      obtain ⟨r₁, q₁, hw₁, ha₁⟩ := hex_lo
      obtain ⟨r₂, q₂, hw₂, ha₂⟩ := hex_hi
      have end_not_P : ∀ {m : Nat} {u w : Fin a}, ¬ P u → Within T_int m u w → ¬ P w := by
        intro m
        induction m with
        | zero => intro u w hu h; cases h; exact hu
        | succ m ih =>
          intro u w hu h
          rcases h with h | ⟨y, hy, hyw⟩
          · exact ih hu h
          · exact ih hy.2.2 hyw
      have hq₁_not_P : ¬ P q₁ := end_not_P hc_not_P hw₁
      have hq₂_not_P : ¬ P q₂ := end_not_P hc_not_P hw₂
      have hw_12 : Within T_int (r₁ + r₂) q₁ q₂ := within_join (within_reverse hw₁) hw₂
      have hw_21 : Within T_int (r₂ + r₁) q₂ q₁ := within_join (within_reverse hw₂) hw₁
      have hq₁_star : q₁ = stepToward D pLo pHi :=
        bridge_exit_eq_stepToward D hp_ne hw_12 ha₁ ha₂ (fun e => hq₂_not_P (Or.inl e))
      have hq₂_star : q₂ = stepToward D pHi pLo :=
        bridge_exit_eq_stepToward D hp_ne.symm
          (by
            have hcongr : avoidGraph D.forest (fun i => i = pHi ∨ i = pLo) = T_int := by
              dsimp [T_int, P, avoidGraph]
              congr 1; funext i; funext j; apply propext
              simp [or_comm]
            rw [hcongr]; exact hw_21)
          ha₂ ha₁ (fun e => hq₁_not_P (Or.inr e))
      have hne_bag_adj : ∀ {x y : Fin a}, ParentAdj D.forest x y → D.bags y ≠ D.bags x := by
        intro x y hxy
        rcases hxy with h1 | h2
        · exact fun e => hne_bags x y h1 e.symm
        · exact hne_bags y x h2
      have hpLo_not_root : pLo ≠ D.root := by
        intro hroot
        have h1 : rep D lo base = rep D lo D.root := hroot.trans (rep_root_local D lo).symm
        have h2 : rep D hi base = D.root :=
          (rep_persists_local D h1 hlo_le_hi).trans (rep_root_local D hi)
        exact hp_ne (hroot.trans h2.symm)
      have hlo_le_key : lo ≤ key D pLo :=
        (rep_key_ge_or_root D lo base).resolve_right hpLo_not_root
      have hpHi_eq : pHi = rep D hi pLo := by
        have h1 : rep D lo base = rep D lo pLo :=
          (rep_unchanged_local D hlo_le_key).symm
        exact (rep_persists_local D h1 hlo_le_hi)
      have hsa_hi_lo : StrictAncestor D.forest pHi pLo := by
        have hsub : InSubtree D.forest pHi pLo := hpHi_eq ▸ rep_inSubtree D hi pLo
        rcases hsub with heq | hsa
        · exact False.elim (hp_ne heq)
        · exact hsa
      have hstep_hi : ParentStep D.forest pHi (stepToward D pHi pLo) ∧
          InSubtree D.forest (stepToward D pHi pLo) pLo := by
        rcases stepToward_spec D hp_ne.symm with ⟨_, h1, h2⟩ | ⟨hnot, _⟩
        · exact ⟨h1, h2⟩
        · exact False.elim (hnot hsa_hi_lo)
      have hstep_lo : ParentStep D.forest (stepToward D pLo pHi) pLo := by
        rcases stepToward_spec D hp_ne with ⟨hsa_bad, _, _⟩ | ⟨_, h1⟩
        · have d1 := strictAncestor_depth_lt_local D.forest hsa_hi_lo
          have d2 := strictAncestor_depth_lt_local D.forest hsa_bad
          omega
        · exact h1
      refine ⟨hp_ne, hsa_hi_lo, hstep_lo, hstep_hi.1, hstep_hi.2, ?_, ?_⟩
      · right
        refine ⟨hp_ne, hc_not_P, ⟨r₁, hq₁_star ▸ within_reverse hw₁⟩, ?_⟩
        rintro ⟨r, q, hw, (⟨ha, v, hqv, hpv, hng⟩ | ⟨ha, v, hqv, hpv, hng⟩)⟩
        · have hq_eq : q = q₁ := unique_exit_neighbor (P := P) (Or.inl rfl) hw hw₁ ha ha₁
          subst hq_eq
          apply hng
          have hnb : D.bags pLo ≠ D.bags q := hne_bag_adj ha
          rw [hq₁_star] at ha hnb hqv
          dsimp [safeAdhesion]; rw [if_pos ⟨ha, hnb, ht⟩]; exact ⟨hpv, hqv⟩
        · have hq_eq : q = q₂ := unique_exit_neighbor (P := P) (Or.inr rfl) hw hw₂ ha ha₂
          subst hq_eq
          apply hng
          have hnb : D.bags pHi ≠ D.bags q := hne_bag_adj ha
          rw [hq₂_star] at ha hnb hqv
          dsimp [safeAdhesion]; rw [if_pos ⟨ha, hnb, ht⟩]; exact ⟨hpv, hqv⟩
      · intro x hx
        right
        rintro ⟨_, _, ⟨rx, hw_qx⟩, _⟩
        have hw_cx : Within T_int (r₁ + rx) (home D c) (home D x) :=
          within_join hw₁ (hq₁_star.symm ▸ hw_qx)
        have hbx : band D base lo hi (home D x) :=
          (walk_band_invariant D base lo hi hc_not_P hw_cx).mp hband_c
        exact hband_X x hx hbx
    · obtain ⟨r₀, q₀, hw₀, ha₀⟩ := hex_hi
      obtain ⟨dHi, hdHi⟩ := exists_trimBag_omitting D hne_bags ha₀ ht
      right; left
      refine ⟨dHi, ?_, ?_⟩
      · right
        refine ⟨hband_c, hc_not_P, ?_⟩
        rintro ⟨r, q, hw, (haLo | ⟨haHi, v, hqv, hpv, hng⟩)⟩
        · exact hex_lo ⟨r, q, hw, haLo⟩
        · have hq_eq : q = q₀ := unique_exit_neighbor (P := P) (Or.inr rfl) hw hw₀ haHi ha₀
          subst hq_eq
          exact hng (hdHi v hqv hpv)
      · intro x hx; right; intro hgood; exact hband_X x hx hgood.1

/-- Pruned 3-tier pure locator: eliminates 3-anchor bag cuts (`specsBagSub` uses `≤ 2` anchors)
    and equips every `specsBridge` output with `BridgeMeta`. -/
theorem locate_path_pure {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G)
    (hne_bags : ∀ p q, ParentStep D.forest p q → D.bags p ≠ D.bags q)
    (ht : 1 ≤ t) (X : VertexSet n) (c : Fin n) (hne : ∃ x, X x) :
    ∃ sp : PathCutSpec n t,
      sp.Ordered ∧
      sp.verts.length ∈ ([1, 2, 3] : List Nat) ∧
      (sp ∈ specsTrim t sp.verts.length sp.verts ∨
       sp ∈ specsBagSub t sp.verts.length sp.verts ∨
       (sp ∈ specsBridge t sp.verts.length sp.verts ∧ BridgeMeta D X sp)) ∧
      (∀ v ∈ sp.verts, X v) ∧
      (evalPathCutPure D sp).left c ∧
      Subset X (evalPathCutPure D sp).right := by
  classical
  obtain ⟨spec, hord, hmem, hcase⟩ := locate_unordered_params D X c hne
  have choose_above : ∀ (base : Fin a) (lo : Nat),
      band D base lo (top a) (home D c) →
      (∀ x, X x → ¬ band D base lo (top a) (home D x)) →
      ¬ D.bags (rep D lo base) c →
      ∃ dLo : Fin (t + 1),
        (aboveLoCut D base lo dLo).left c ∧ Subset X (aboveLoCut D base lo dLo).right := by
    intro base lo hbc hbs hnot_lo
    let pLo := rep D lo base
    let P : Fin a → Prop := fun i => i = pLo
    let T_int := avoidGraph D.forest P
    have hc_not_P : ¬ P (home D c) := by
      intro e; change home D c = rep D lo base at e
      have hcov : D.bags (home D c) c := (D.vertex_covered c).choose_spec
      rw [e] at hcov; exact hnot_lo hcov
    have h_choose : ∃ dLo : Fin (t + 1),
        ∀ r q, Within T_int r (home D c) q → ParentAdj D.forest q pLo →
          ∀ v, D.bags q v → D.bags pLo v → trimBag D pLo dLo v := by
      by_cases hex : ∃ r q, Within T_int r (home D c) q ∧ ParentAdj D.forest q pLo
      · obtain ⟨r₀, q₀, hw₀, ha₀⟩ := hex
        obtain ⟨dLo, hdLo⟩ := exists_trimBag_omitting D hne_bags ha₀ ht
        refine ⟨dLo, fun r q hw ha => ?_⟩
        have hq_eq : q = q₀ := unique_exit_neighbor (P := P) rfl hw hw₀ ha ha₀
        subst hq_eq; exact hdLo
      · exact ⟨⟨0, by omega⟩, fun r q hw ha => False.elim (hex ⟨r, q, hw, ha⟩)⟩
    obtain ⟨dLo, hdLo⟩ := h_choose
    refine ⟨dLo, ?_, ?_⟩
    · right
      refine ⟨hbc.2, hc_not_P, ?_⟩
      rintro ⟨r, q, hw, ha, v, hqv, hpv, hng⟩
      exact hng (hdLo r q hw ha v hqv hpv)
    · intro x hx; right; intro hgood
      have htop : rep D (top a) (home D x) = rep D (top a) base :=
        (same D).mpr (bounded D (home D x) base)
      exact hbs x hx ⟨htop, hgood.1⟩
  rcases hcase with ⟨u, rfl, hbag⟩ | ⟨base, lo, hi, hsp, hbc, hbs⟩
  · refine ⟨.oneBag u, trivial, by simp [PathCutSpec.verts],
      Or.inr (Or.inl (by simp [PathCutSpec.verts, specsBagSub])),
      hmem, hbag, fun _ _ => trivial⟩
  · cases spec with
    | oneBag _ => simp [specParams] at hsp
    | oneFull u =>
      simp only [specParams, Option.some.injEq, Prod.mk.injEq] at hsp
      obtain ⟨rfl, rfl, rfl⟩ := hsp
      have hu : X u := hmem u (by simp [AnchorSpec.verts])
      by_cases h_in_lo : D.bags (home D u) c
      · refine ⟨.oneBag u, trivial, by simp [PathCutSpec.verts],
          Or.inr (Or.inl (by simp [PathCutSpec.verts, specsBagSub])),
          by intro v hv; simp [PathCutSpec.verts] at hv; subst hv; exact hu,
          h_in_lo, fun _ _ => trivial⟩
      · obtain ⟨dLo, hl, hr⟩ := choose_above (home D u) 0 hbc hbs h_in_lo
        refine ⟨.oneFullTrim u dLo, trivial, by simp [PathCutSpec.verts],
          Or.inl (by simp [PathCutSpec.verts, specsTrim]), hmem, hl, hr⟩
    | twoTop x y =>
      simp only [specParams, Option.some.injEq, Prod.mk.injEq] at hsp
      obtain ⟨rfl, rfl, rfl⟩ := hsp
      change x.val < y.val at hord
      by_cases h_in_lo : D.bags (rep D (join D (home D x) (home D y)) (home D x)) c
      · refine ⟨.twoTopBagLo x y, hord, by simp [PathCutSpec.verts],
          Or.inr (Or.inl (by simp [PathCutSpec.verts, specsBagSub])),
          hmem, h_in_lo, fun _ _ => trivial⟩
      · obtain ⟨dLo, hl, hr⟩ := choose_above (home D x)
          (join D (home D x) (home D y)) hbc hbs h_in_lo
        refine ⟨.twoTopTrim x y dLo, hord, by simp [PathCutSpec.verts],
          Or.inl (by simp [PathCutSpec.verts, specsTrim]), hmem, hl, hr⟩
    | twoLo0 x y =>
      simp only [specParams, Option.some.injEq, Prod.mk.injEq] at hsp
      obtain ⟨rfl, rfl, rfl⟩ := hsp
      change x.val < y.val at hord
      have hx : X x := hmem x (by simp [AnchorSpec.verts])
      have hy : X y := hmem y (by simp [AnchorSpec.verts])
      by_cases h_in_lo : D.bags (home D x) c
      · refine ⟨.oneBag x, trivial, by simp [PathCutSpec.verts],
          Or.inr (Or.inl (by simp [PathCutSpec.verts, specsBagSub])),
          by intro v hv; simp [PathCutSpec.verts] at hv; subst hv; exact hx,
          h_in_lo, fun _ _ => trivial⟩
      · by_cases h_in_hi : D.bags (rep D (join D (home D x) (home D y) - 1) (home D x)) c
        · refine ⟨.twoLo0BagHi x y, hord, by simp [PathCutSpec.verts],
            Or.inr (Or.inl (by simp [PathCutSpec.verts, specsBagSub])),
            hmem, h_in_hi, fun _ _ => trivial⟩
        · rcases choose_bounded_band_pure D hne_bags ht (home D x) 0
            (join D (home D x) (home D y) - 1) (Nat.zero_le _) hbc hbs h_in_lo h_in_hi with
            ⟨dLo, hl, hr⟩ | ⟨dHi, hl, hr⟩ | ⟨hp_ne, hsa, hst_lo, hst_hi, hsub_hi, hl, hr⟩
          · refine ⟨.twoLo0OnlyLo x y dLo, hord, by simp [PathCutSpec.verts],
              Or.inl (by simp [PathCutSpec.verts, specsTrim]), hmem, hl, hr⟩
          · refine ⟨.twoLo0OnlyHi x y dHi, hord, by simp [PathCutSpec.verts],
              Or.inl (by simp [PathCutSpec.verts, specsTrim]), hmem, hl, hr⟩
          · refine ⟨.twoLo0Bridge x y, hord, by simp [PathCutSpec.verts],
              Or.inr (Or.inr ⟨by simp [PathCutSpec.verts, specsBridge], ⟨⟨_, _, rfl, hp_ne, hsa,
                hst_lo, hst_hi, hsub_hi, ?_, fun hlen => by simp [PathCutSpec.verts] at hlen⟩⟩⟩),
              hmem, hl, hr⟩
            intro c₁ hc₁
            rcases hc₁ with h1 | h2
            · refine ⟨.oneBag x, trivial, by simp [PathCutSpec.verts],
                by simp [PathCutSpec.verts, specsBagSub],
                by intro z hz; simp [PathCutSpec.verts] at hz; subst hz; exact hx,
                h1, fun _ _ => trivial⟩
            · refine ⟨.twoLo0BagHi x y, hord, by simp [PathCutSpec.verts],
                by simp [PathCutSpec.verts, specsBagSub], hmem, h2, fun _ _ => trivial⟩
    | twoLo1 x y =>
      simp only [specParams, Option.some.injEq, Prod.mk.injEq] at hsp
      obtain ⟨rfl, rfl, rfl⟩ := hsp
      change x.val < y.val at hord
      have hx : X x := hmem x (by simp [AnchorSpec.verts])
      have hy : X y := hmem y (by simp [AnchorSpec.verts])
      by_cases h_in_lo : D.bags (home D y) c
      · refine ⟨.oneBag y, trivial, by simp [PathCutSpec.verts],
          Or.inr (Or.inl (by simp [PathCutSpec.verts, specsBagSub])),
          by intro v hv; simp [PathCutSpec.verts] at hv; subst hv; exact hy,
          h_in_lo, fun _ _ => trivial⟩
      · by_cases h_in_hi : D.bags (rep D (join D (home D y) (home D x) - 1) (home D y)) c
        · refine ⟨.twoLo1BagHi x y, hord, by simp [PathCutSpec.verts],
            Or.inr (Or.inl (by simp [PathCutSpec.verts, specsBagSub])),
            hmem, h_in_hi, fun _ _ => trivial⟩
        · rcases choose_bounded_band_pure D hne_bags ht (home D y) 0
            (join D (home D y) (home D x) - 1) (Nat.zero_le _) hbc hbs h_in_lo h_in_hi with
            ⟨dLo, hl, hr⟩ | ⟨dHi, hl, hr⟩ | ⟨hp_ne, hsa, hst_lo, hst_hi, hsub_hi, hl, hr⟩
          · refine ⟨.twoLo1OnlyLo x y dLo, hord, by simp [PathCutSpec.verts],
              Or.inl (by simp [PathCutSpec.verts, specsTrim]), hmem, hl, hr⟩
          · refine ⟨.twoLo1OnlyHi x y dHi, hord, by simp [PathCutSpec.verts],
              Or.inl (by simp [PathCutSpec.verts, specsTrim]), hmem, hl, hr⟩
          · refine ⟨.twoLo1Bridge x y, hord, by simp [PathCutSpec.verts],
              Or.inr (Or.inr ⟨by simp [PathCutSpec.verts, specsBridge], ⟨⟨_, _, rfl, hp_ne, hsa,
                hst_lo, hst_hi, hsub_hi, ?_, fun hlen => by simp [PathCutSpec.verts] at hlen⟩⟩⟩),
              hmem, hl, hr⟩
            intro c₁ hc₁
            rcases hc₁ with h1 | h2
            · refine ⟨.oneBag y, trivial, by simp [PathCutSpec.verts],
                by simp [PathCutSpec.verts, specsBagSub],
                by intro z hz; simp [PathCutSpec.verts] at hz; subst hz; exact hy,
                h1, fun _ _ => trivial⟩
            · refine ⟨.twoLo1BagHi x y, hord, by simp [PathCutSpec.verts],
                by simp [PathCutSpec.verts, specsBagSub], hmem, h2, fun _ _ => trivial⟩
    | threeSym x y z =>
      simp only [specParams, Option.some.injEq] at hsp
      have hbase : (threeParams D x y z).1 = base := congrArg Prod.fst hsp
      have hlo : (threeParams D x y z).2.1 = lo := congrArg (fun p => p.2.1) hsp
      have hhi : (threeParams D x y z).2.2 = hi := congrArg (fun p => p.2.2) hsp
      subst hbase; subst hlo; subst hhi
      change x.val < y.val ∧ y.val < z.val at hord
      obtain ⟨u, v, w, huv, huw, hvw, hperm, hlt_uvw⟩ :=
        threeParams_extract_triple D hord hbc
      obtain ⟨hlo_eq, hhi_eq, hrep_lo, hrep_hi⟩ :=
        threeParams_reps_local D (x := x) (y := y) (z := z) hlt_uvw hperm
      have huvw_X : X u ∧ X v ∧ X w := by
        have hx : X x := hmem x (by simp [AnchorSpec.verts])
        have hy : X y := hmem y (by simp [AnchorSpec.verts])
        have hz : X z := hmem z (by simp [AnchorSpec.verts])
        rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          exact ⟨by assumption, by assumption, by assumption⟩
      obtain ⟨hu, hv, hw⟩ := huvw_X
      by_cases h_in_lo : D.bags (rep D (threeParams D x y z).2.1 (threeParams D x y z).1) c
      · have hc_lo : D.bags (rep D (join D (home D u) (home D v)) (home D u)) c := by
          rw [← hlo_eq, ← hrep_lo]; exact h_in_lo
        obtain ⟨sp_b, ho_b, hl_b, hm_b, hX_b, hleft_b, hright_b⟩ :=
          sort2_bag_lo (t := t) D hu hv huv hc_lo
        refine ⟨sp_b, ho_b, ?_, Or.inr (Or.inl hm_b), hX_b, hleft_b, hright_b⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl_b ⊢
        rcases hl_b with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      · by_cases h_in_hi : D.bags (rep D (threeParams D x y z).2.2 (threeParams D x y z).1) c
        · have hc_hi : D.bags (rep D (join D (home D u) (home D w) - 1) (home D u)) c := by
            rw [← hhi_eq, ← hrep_hi]; exact h_in_hi
          obtain ⟨sp_b, ho_b, hl_b, hm_b, hX_b, hleft_b, hright_b⟩ :=
            sort2_bag_hi (t := t) D hu hw huw hc_hi
          refine ⟨sp_b, ho_b, ?_, Or.inr (Or.inl hm_b), hX_b, hleft_b, hright_b⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl_b ⊢
          rcases hl_b with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
        · have hlo_le_hi : (threeParams D x y z).2.1 ≤ (threeParams D x y z).2.2 := by
            rw [hlo_eq, hhi_eq]; omega
          rcases choose_bounded_band_pure D hne_bags ht (threeParams D x y z).1
            (threeParams D x y z).2.1 (threeParams D x y z).2.2 hlo_le_hi hbc hbs h_in_lo h_in_hi with
            ⟨dLo, hl, hr⟩ | ⟨dHi, hl, hr⟩ | ⟨hp_ne, hsa, hst_lo, hst_hi, hsub_hi, hl, hr⟩
          · refine ⟨.threeOnlyLo x y z dLo, hord, by simp [PathCutSpec.verts],
              Or.inl (by simp [PathCutSpec.verts, specsTrim]), hmem, hl, hr⟩
          · refine ⟨.threeOnlyHi x y z dHi, hord, by simp [PathCutSpec.verts],
              Or.inl (by simp [PathCutSpec.verts, specsTrim]), hmem, hl, hr⟩
          · refine ⟨.threeBridge x y z, hord, by simp [PathCutSpec.verts],
              Or.inr (Or.inr ⟨by simp [PathCutSpec.verts, specsBridge], ⟨⟨_, _, rfl, hp_ne, hsa,
                hst_lo, hst_hi, hsub_hi, ?_, ?_⟩⟩⟩),
              hmem, hl, hr⟩
            · intro c₁ hc₁
              rcases hc₁ with h1 | h2
              · have hc_lo : D.bags (rep D (join D (home D u) (home D v)) (home D u)) c₁ := by
                  rw [← hlo_eq, ← hrep_lo]; exact h1
                exact sort2_bag_lo D hu hv huv hc_lo
              · have hc_hi : D.bags (rep D (join D (home D u) (home D w) - 1) (home D u)) c₁ := by
                  rw [← hhi_eq, ← hrep_hi]; exact h2
                exact sort2_bag_hi D hu hw huw hc_hi
            · intro _
              refine ⟨u, v, w, hu, hv, hw, huv, huw, hvw, hlt_uvw, ?_, ?_, ?_⟩
              · rw [hrep_lo, hlo_eq]
              · rw [hrep_hi, hhi_eq]
              · intro z' hz' hband_z'
                apply hbs z' hz'
                dsimp [band] at hband_z' ⊢
                rw [hrep_hi, hhi_eq, hrep_lo, hlo_eq]
                exact hband_z'

private theorem full_two_t_wall_split {n t : Nat} (ht : 1 ≤ t)
    {W A B : VertexSet n}
    (hsub : ∀ x, W x → A x ∨ B x)
    (hW : setCard W = 2 * t)
    (hA : setCard A ≤ t)
    (hB : setCard B ≤ t)
    (hA_W : Subset A W) :
    (∀ z, ¬ (A z ∧ B z)) ∧ (∃ x₀, A x₀ ∧ W x₀) := by
  classical
  have hdisj : ∀ z, ¬ (A z ∧ B z) := by
    intro z ⟨haz, hbz⟩
    have hzA : z ∈ elems A := (mem_elems A z).mpr haz
    have hcov : setCard W ≤ (elems A).length + ((elems B).erase z).length := by
      have hc := card_cover W (elems A ++ (elems B).erase z) fun x hx => by
        by_cases hxz : x = z
        · subst hxz; exact List.mem_append.mpr (Or.inl hzA)
        · rcases hsub x hx with ha | hb
          · exact List.mem_append.mpr (Or.inl ((mem_elems A x).mpr ha))
          · exact List.mem_append.mpr (Or.inr ((List.mem_erase_of_ne hxz).mpr ((mem_elems B x).mpr hb)))
      rw [List.length_append] at hc; exact hc
    have hzB : z ∈ elems B := (mem_elems B z).mpr hbz
    have her : ((elems B).erase z).length = (elems B).length - 1 := List.length_erase_of_mem hzB
    have hlB : 1 ≤ (elems B).length := by
      cases heb : elems B with
      | nil => rw [heb] at hzB; nomatch hzB
      | cons _ _ => simp
    change (elems A).length ≤ t at hA
    change (elems B).length ≤ t at hB
    omega
  have hex : ∃ x₀, A x₀ ∧ W x₀ := by
    have hcard_u := setCard_union_le hsub
    have hA_pos : 1 ≤ (elems A).length := by
      change (elems A).length ≤ t at hA
      change (elems B).length ≤ t at hB
      change setCard W ≤ (elems A).length + (elems B).length at hcard_u
      omega
    cases hea : elems A with
    | nil => rw [hea] at hA_pos; simp at hA_pos
    | cons x₀ _ =>
      have hxA : A x₀ := (mem_elems A x₀).mp (hea ▸ List.mem_cons_self)
      exact ⟨x₀, hxA, hA_W x₀ hxA⟩
  exact ⟨hdisj, hex⟩

private theorem occ_stays_in_qHi {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G)
    {pHi qHi : Fin a} (hpq : ParentStep D.forest pHi qHi)
    {v : Fin n} (hnot_adh : ¬ (D.bags pHi v ∧ D.bags qHi v))
    {b₁ b₂ : Fin a} (hsub₁ : InSubtree D.forest qHi b₁)
    (hb₁ : D.bags b₁ v) (hb₂ : D.bags b₂ v) :
    InSubtree D.forest qHi b₂ := by
  obtain ⟨r, hwalk⟩ := D.occurrences_connected v b₁ b₂ hb₁ hb₂
  let G_occ : Graph a := Graph.mk
    (fun b c => (ParentStep D.forest b c ∨ ParentStep D.forest c b) ∧ D.bags b v ∧ D.bags c v)
    (fun b c h => ⟨h.1.symm, h.2.2, h.2.1⟩)
    (fun b h => parentAdj_irrefl b h.1)
  change Within G_occ r b₁ b₂ at hwalk
  have step_sub : ∀ {b c : Fin a},
      ParentAdj D.forest b c → D.bags b v → D.bags c v →
        InSubtree D.forest qHi b → InSubtree D.forest qHi c := by
    intro b c hadj hbv hcv hsb
    have hdep_pq := D.forest.parent_depth pHi qHi hpq
    have hdep_qb := inSubtree_depth_le_local D.forest hsb
    have hb_ne : b ≠ pHi := fun e => by subst e; omega
    have hc_ne : c ≠ pHi := by
      intro hc_eq
      subst hc_eq
      rcases hadj with hbp | hpb
      · have := D.forest.parent_depth b c hbp; omega
      · rcases hsb with rfl | hstrict
        · exact hnot_adh ⟨hcv, hbv⟩
        · have h1 := D.forest.parent_depth c b hpb
          have h2 := strictAncestor_depth_lt_local D.forest hstrict
          omega
    exact (inSubtree_adj hpq hadj hb_ne hc_ne).mp hsb
  have walk_sub : ∀ {m : Nat} {b c : Fin a},
      Within G_occ m b c → InSubtree D.forest qHi b → InSubtree D.forest qHi c := by
    intro m
    induction m with
    | zero => intro b c h hsb; cases h; exact hsb
    | succ m ih =>
      intro b c h hsb
      rcases h with h0 | ⟨z, hz, hzc⟩
      · exact ih h0 hsb
      · exact ih hzc (step_sub hz.1 hz.2.1 hz.2.2 hsb)
  exact walk_sub hwalk hsub₁

/-- 1-Anchor Ultrametric Absorption on `.threeBridge`: whenever `t ≥ 2`, `sp.verts.length = 3`,
    `setCard S_cut.wall = 2 * t`, and `(elems U).length = 2 * t`, we can replace `sp` by an
    ordered `sp' ∈ specsBridge` evaluating to the **identical** `pureBridgeCut` such that at
    least one anchor of `sp'.verts` belongs to `U` (leaving `≤ 2` anchors outside `U`). -/
theorem threeBridge_absorb_one_anchor {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G)
    (hne_bags : ∀ p q, ParentStep D.forest p q → D.bags p ≠ D.bags q)
    (ht : 2 ≤ t) {X O U : VertexSet n} {f : Fin n → Fin n}
    {sp : PathCutSpec n t}
    (hord : sp.Ordered)
    (hsp_br : sp ∈ specsBridge t sp.verts.length sp.verts)
    (hmeta : BridgeMeta D X sp)
    (hsp_X : ∀ v ∈ sp.verts, X v)
    (hlen3 : sp.verts.length = 3)
    (hwall_full : setCard (evalPathCutPure D sp).wall = 2 * t)
    (hO_wall : Subset O (evalPathCutPure D sp).wall)
    (hU_def : U = fun y => ∃ w, O w ∧ f w = y)
    (hf_X : ∀ w, O w → X (f w))
    (hf_own : ∀ w, O w → ∃ k, exitLevel (evalPathCutPure D sp) w k (f w))
    (hU_full : (elems U).length = 2 * t) :
    ∃ sp' : PathCutSpec n t,
      sp'.Ordered ∧
      sp'.verts.length = 3 ∧
      sp' ∈ specsBridge t sp'.verts.length sp'.verts ∧
      (∀ v ∈ sp'.verts, X v) ∧
      evalPathCutPure D sp' = evalPathCutPure D sp ∧
      ∃ z₀ ∈ sp'.verts, U z₀ := by
  classical
  have ht1 : 1 ≤ t := by omega
  obtain ⟨pLo, pHi, heval_eq, hp_ne, _, hst_lo, hst_hi, hsub_hi_lo, _, hthree⟩ :=
    hmeta.exists_endpoints
  obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw, hlt_uvw, hpLo_eq, hpHi_eq, hno_band⟩ :=
    hthree hlen3
  let qLo := stepToward D pLo pHi
  let qHi := stepToward D pHi pLo
  let gLo := safeAdhesion D pLo qLo
  let gHi := safeAdhesion D pHi qHi
  let S_cut := pureBridgeCut D pLo pHi
  have hS_eq : evalPathCutPure D sp = S_cut := heval_eq
  rw [hS_eq] at hwall_full hO_wall hf_own
  have hgLo_W : Subset gLo S_cut.wall := fun x hx => ⟨Or.inl (Or.inl hx), Or.inl (Or.inl hx)⟩
  obtain ⟨hdisj_g, ⟨x₀, hx₀_gLo, hx₀_W⟩⟩ :=
    full_two_t_wall_split ht1 (pureBridgeCut_wall_sub D pLo pHi) hwall_full
      (safeAdhesion_wall_bound D pLo qLo) (safeAdhesion_wall_bound D pHi qHi) hgLo_W
  have hx₀_O : O x₀ := by
    apply Classical.byContradiction
    intro hnot_O
    have hx₀_ws : x₀ ∈ elems S_cut.wall := (mem_elems _ _).mpr hx₀_W
    have hcov_U : (elems U).length ≤ (((elems S_cut.wall).erase x₀).map f).length := by
      apply cover (nodup_elems U)
      intro y hy
      have hyU : U y := (mem_elems U y).mp hy
      rw [hU_def] at hyU
      obtain ⟨z, hzO, rfl⟩ := hyU
      have hne_z : z ≠ x₀ := fun e => hnot_O (e ▸ hzO)
      exact List.mem_map.mpr ⟨z, (List.mem_erase_of_ne hne_z).mpr ((mem_elems _ _).mpr (hO_wall z hzO)), rfl⟩
    have her : ((elems S_cut.wall).erase x₀).length = (elems S_cut.wall).length - 1 :=
      List.length_erase_of_mem hx₀_ws
    rw [List.length_map, her] at hcov_U
    change (elems S_cut.wall).length = 2 * t at hwall_full
    omega
  let z₀ := f x₀
  have hz₀_U : U z₀ := by rw [hU_def]; exact ⟨x₀, hx₀_O, rfl⟩
  have hz₀_X : X z₀ := hf_X x₀ hx₀_O
  have hgHi_iff : ∀ y, gHi y ↔ D.bags pHi y ∧ D.bags qHi y := by
    intro y
    have hadj_hi : ParentAdj D.forest qHi pHi := Or.inr hst_hi
    have hnb_hi : D.bags pHi ≠ D.bags qHi := hne_bags pHi qHi hst_hi
    dsimp [gHi, safeAdhesion]
    rw [if_pos ⟨hadj_hi, hnb_hi, ht1⟩]
  have hgLo_pLo : D.bags pLo x₀ := by
    have hadj_lo : ParentAdj D.forest qLo pLo := Or.inl hst_lo
    have hnb_lo : D.bags pLo ≠ D.bags qLo := fun e => hne_bags qLo pLo hst_lo e.symm
    dsimp [gLo, safeAdhesion] at hx₀_gLo
    rw [if_pos ⟨hadj_lo, hnb_lo, ht1⟩] at hx₀_gLo
    exact hx₀_gLo.1
  obtain ⟨k₀, _, _, hwalk_exit⟩ := hf_own x₀ hx₀_O
  have walk_gen : ∀ {m : Nat} {y₁ y₂ : Fin n},
      ¬ gHi y₁ → (∃ b, InSubtree D.forest qHi b ∧ D.bags b y₁) →
      Within (exitGraph G S_cut x₀) m y₁ y₂ →
        ¬ gHi y₂ ∧ ∃ b, InSubtree D.forest qHi b ∧ D.bags b y₂ := by
    intro m
    induction m with
    | zero => intro y₁ y₂ hn₁ hb₁ h; cases h; exact ⟨hn₁, hb₁⟩
    | succ m ih =>
      intro y₁ y₂ hn₁ ⟨b₁, hsb₁, hbb₁⟩ hw
      rcases hw with h0 | ⟨y', hadj_e, hy'₂⟩
      · exact ih hn₁ ⟨b₁, hsb₁, hbb₁⟩ h0
      · have hn_y' : ¬ gHi y' := by
          rcases hadj_e.2.2 with heq_x | hnot_left
          · rw [heq_x]; exact fun hh => hdisj_g x₀ ⟨hx₀_gLo, hh⟩
          · exact fun hh => hnot_left (Or.inl (Or.inr hh))
        obtain ⟨k_edge, hky₁, hky'⟩ := D.edge_covered y₁ y' hadj_e.1
        have hnot_adh₁ : ¬ (D.bags pHi y₁ ∧ D.bags qHi y₁) := fun h => hn₁ ((hgHi_iff y₁).mpr h)
        have hsk : InSubtree D.forest qHi k_edge :=
          occ_stays_in_qHi D hst_hi hnot_adh₁ hsb₁ hbb₁ hky₁
        exact ih hn_y' ⟨k_edge, hsk, hky'⟩ hy'₂
  obtain ⟨hn_z₀, b_z₀, hsb_z₀, hbb_z₀⟩ :=
    walk_gen (fun hh => hdisj_g x₀ ⟨hx₀_gLo, hh⟩) ⟨pLo, hsub_hi_lo, hgLo_pLo⟩ hwalk_exit
  have hhome_qHi : InSubtree D.forest qHi (home D z₀) :=
    occ_stays_in_qHi D hst_hi (fun h => hn_z₀ ((hgHi_iff z₀).mpr h))
      hsb_z₀ hbb_z₀ ((D.vertex_covered z₀).choose_spec)
  let lo := join D (home D u) (home D v)
  let hi := join D (home D u) (home D w) - 1
  have hlo_le_hi : lo ≤ hi := by dsimp [lo, hi]; omega
  have hpLo_not_root : pLo ≠ D.root := by
    intro hroot
    have h1 : rep D lo (home D u) = rep D lo D.root :=
      (hpLo_eq.symm.trans hroot).trans (rep_root_local D lo).symm
    have h2 : rep D hi (home D u) = D.root :=
      (rep_persists_local D h1 hlo_le_hi).trans (rep_root_local D hi)
    exact hp_ne (hroot.trans (hpHi_eq.trans h2).symm)
  have hlo_le_key_pLo : lo ≤ key D pLo :=
    hpLo_eq ▸ (rep_key_ge_or_root D lo (home D u)).resolve_right (hpLo_eq ▸ hpLo_not_root)
  have hkey_pLo_lt_hi1 : key D pLo < hi + 1 := by
    apply Classical.byContradiction
    intro hge
    have hhi_le : hi ≤ key D pLo := by omega
    have h1 : rep D lo (home D u) = rep D lo pLo :=
      hpLo_eq.symm.trans (rep_unchanged_local D hlo_le_key_pLo).symm
    have h2 : rep D hi (home D u) = pLo :=
      (rep_persists_local D h1 hlo_le_hi).trans (rep_unchanged_local D hhi_le)
    exact hp_ne (hpHi_eq.trans h2).symm
  have hrep_hi_qHi : ∀ k : Fin a, InSubtree D.forest qHi k → rep D hi k = pHi := by
    intro k hsk
    have hqHi_ne_pHi : qHi ≠ pHi := by
      have := D.forest.parent_depth pHi qHi hst_hi; intro e; rw [e] at this; omega
    have hrep_hi_pLo : rep D hi pLo = pHi := by
      have h1 : rep D lo (home D u) = rep D lo pLo :=
        hpLo_eq.symm.trans (rep_unchanged_local D hlo_le_key_pLo).symm
      exact (rep_persists_local D h1.symm hlo_le_hi).trans hpHi_eq.symm
    have hkey_qHi_lt_hi : key D qHi < hi := by
      apply Classical.byContradiction
      intro hge
      have hhi_le_q : hi ≤ key D qHi := by omega
      have h1 : rep D (key D qHi) pLo = qHi := inSubtree_rep_at_key D hsub_hi_lo
      have hlt_qp : key D qHi < key D pHi := key_lt_local D hst_hi
      have h2 : rep D hi pLo = rep D hi pHi :=
        hrep_hi_pLo.trans (rep_unchanged_local D (by omega : hi ≤ key D pHi)).symm
      have h3 : rep D (key D qHi) pLo = rep D (key D qHi) pHi :=
        rep_persists_local D h2 hhi_le_q
      rw [h1, rep_unchanged_local D (Nat.le_of_lt hlt_qp)] at h3
      exact hqHi_ne_pHi h3
    have hk_at_q : rep D (key D qHi) k = qHi := inSubtree_rep_at_key D hsk
    have hpLo_at_q : rep D (key D qHi) pLo = qHi := inSubtree_rep_at_key D hsub_hi_lo
    have hsame_q : rep D (key D qHi) k = rep D (key D qHi) pLo := hk_at_q.trans hpLo_at_q.symm
    exact (rep_persists_local D hsame_q (Nat.le_of_lt hkey_qHi_lt_hi)).trans hrep_hi_pLo
  have hhome_pLo : InSubtree D.forest pLo (home D z₀) := by
    apply Classical.byContradiction
    intro hnot_pLo
    have hb1 : rep D hi (home D z₀) = rep D hi (home D u) :=
      (hrep_hi_qHi (home D z₀) hhome_qHi).trans hpHi_eq
    have hb2 : rep D lo (home D z₀) ≠ rep D lo (home D u) := by
      rw [← hpLo_eq]
      intro heq
      exact hnot_pLo (heq ▸ rep_inSubtree D lo (home D z₀))
    exact hno_band z₀ hz₀_X ⟨hb1, hb2⟩
  by_cases hz₀_in : z₀ ∈ sp.verts
  · exact ⟨sp, hord, hlen3, hsp_br, hsp_X, rfl, z₀, hz₀_in, hz₀_U⟩
  · have hz₀_rep_key : rep D (key D pLo) (home D z₀) = pLo := inSubtree_rep_at_key D hhome_pLo
    have hu_rep_key : rep D (key D pLo) (home D u) = pLo := by
      have h1 : rep D lo (home D u) = rep D lo pLo :=
        hpLo_eq.symm.trans (rep_unchanged_local D hlo_le_key_pLo).symm
      exact (rep_persists_local D h1 hlo_le_key_pLo).trans (rep_unchanged_local D (Nat.le_refl _))
    have hv_rep_key : rep D (key D pLo) (home D v) = pLo := by
      have h0 : rep D lo (home D v) = rep D lo (home D u) :=
        ((same D).mpr (Nat.le_refl lo)).symm
      exact (rep_persists_local D h0 hlo_le_key_pLo).trans hu_rep_key
    have hjoin_uz : join D (home D u) (home D z₀) ≤ key D pLo :=
      (same D).mp (hu_rep_key.trans hz₀_rep_key.symm)
    have hjoin_vz : join D (home D v) (home D z₀) ≤ key D pLo :=
      (same D).mp (hv_rep_key.trans hz₀_rep_key.symm)
    have hor_lo : lo ≤ join D (home D u) (home D z₀) ∨ lo ≤ join D (home D v) (home D z₀) := by
      apply Classical.byContradiction
      intro hno
      let m := Nat.max (join D (home D u) (home D z₀)) (join D (home D v) (home D z₀))
      have hm_lt : m < lo := Nat.max_lt.mpr ⟨by omega, by omega⟩
      have r1 : rep D m (home D u) = rep D m (home D z₀) := (same D).mpr (Nat.le_max_left _ _)
      have r2 : rep D m (home D v) = rep D m (home D z₀) := (same D).mpr (Nat.le_max_right _ _)
      have hle : lo ≤ m := (same D).mp (r1.trans r2.symm)
      omega
    have finish_triple : ∀ uStar : Fin n,
        X uStar → uStar ≠ z₀ → uStar ≠ w → z₀ ≠ w →
        rep D (join D (home D uStar) (home D z₀)) (home D uStar) = pLo →
        rep D (join D (home D uStar) (home D w) - 1) (home D uStar) = pHi →
        join D (home D uStar) (home D z₀) < join D (home D uStar) (home D w) →
        ∃ sp' : PathCutSpec n t,
          sp'.Ordered ∧
          sp'.verts.length = 3 ∧
          sp' ∈ specsBridge t sp'.verts.length sp'.verts ∧
          (∀ a' ∈ sp'.verts, X a') ∧
          evalPathCutPure D sp' = evalPathCutPure D sp ∧
          ∃ z' ∈ sp'.verts, U z' := by
      intro uStar huS hne1 hne2 hne3 hplo_new hphi_new hlt_new
      let x' := (sort3_local uStar z₀ w).1
      let y' := (sort3_local uStar z₀ w).2.1
      let z' := (sort3_local uStar z₀ w).2.2
      have hprops : x'.val < y'.val ∧ y'.val < z'.val ∧
          ((x' = uStar ∧ y' = z₀ ∧ z' = w) ∨ (x' = uStar ∧ y' = w ∧ z' = z₀) ∨
           (x' = z₀ ∧ y' = uStar ∧ z' = w) ∨ (x' = z₀ ∧ y' = w ∧ z' = uStar) ∨
           (x' = w ∧ y' = uStar ∧ z' = z₀) ∨ (x' = w ∧ y' = z₀ ∧ z' = uStar)) :=
        sort3_props_local hne1 hne2 hne3
      obtain ⟨hx'y', hy'z', hperm'⟩ := hprops
      obtain ⟨hlo'_eq, hhi'_eq, hrep'_lo, hrep'_hi⟩ :=
        threeParams_reps_local D (x := x') (y := y') (z := z') hlt_new hperm'
      refine ⟨.threeBridge x' y' z', ⟨hx'y', hy'z'⟩, by simp [PathCutSpec.verts],
        by simp [PathCutSpec.verts, specsBridge], ?_, ?_, z₀, ?_, hz₀_U⟩
      · intro q hq; simp [PathCutSpec.verts] at hq
        rcases hperm' with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ |
                           ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ <;>
          (rcases hq with rfl | rfl | rfl <;>
            first | (rw [hx]; assumption) | (rw [hy]; assumption) | (rw [hz]; assumption))
      · rw [hS_eq]
        dsimp [evalPathCutPure, S_cut]
        rw [hrep'_lo, hlo'_eq, hplo_new, hrep'_hi, hhi'_eq, hphi_new]
      · simp only [PathCutSpec.verts, List.mem_cons, List.not_mem_nil, or_false]
        rcases hperm' with ⟨_, hy, _⟩ | ⟨_, _, hz⟩ | ⟨hx, _, _⟩ |
                           ⟨hx, _, _⟩ | ⟨_, _, hz⟩ | ⟨_, hy, _⟩
        · exact Or.inr (Or.inl hy.symm)
        · exact Or.inr (Or.inr hz.symm)
        · exact Or.inl hx.symm
        · exact Or.inl hx.symm
        · exact Or.inr (Or.inr hz.symm)
        · exact Or.inr (Or.inl hy.symm)
    have hhi1_eq : hi + 1 = join D (home D u) (home D w) := by dsimp [hi, lo] at hlt_uvw ⊢; omega
    have h_vw_eq : join D (home D v) (home D w) = join D (home D u) (home D w) :=
      ultrametric_join_local D hlt_uvw
    have hrep_lo_v : rep D lo (home D v) = pLo :=
      (((same D).mpr (Nat.le_refl lo)).symm).trans hpLo_eq.symm
    have hrep_hi_v : rep D hi (home D v) = pHi :=
      (((same D).mpr hlo_le_hi).symm).trans hpHi_eq.symm
    have hz₀_ne_w : z₀ ≠ w := by
      intro heq; rw [heq, ← hhi1_eq] at hjoin_uz; omega
    by_cases hzu : z₀ = u
    · have hswap_vu : join D (home D v) (home D z₀) = lo := by
        rw [hzu]; exact sweep_swap_local D _ _
      exact finish_triple v hv (by intro e; exact huv (hzu.symm.trans e.symm)) hvw
        (by rw [hzu]; exact huw)
        (hswap_vu.symm ▸ hrep_lo_v) (h_vw_eq.symm ▸ hrep_hi_v)
        (by rw [hswap_vu, h_vw_eq]; exact hlt_uvw)
    · by_cases hzv : z₀ = v
      · have hjoin_uz_eq : join D (home D u) (home D z₀) = lo := by rw [hzv]
        exact finish_triple u hu (Ne.symm hzu) huw (by rw [hzv]; exact hvw)
          (hjoin_uz_eq.symm ▸ hpLo_eq.symm) hpHi_eq.symm (by rw [hjoin_uz_eq]; exact hlt_uvw)
      · rcases hor_lo with hlo_u | hlo_v
        · have hrep_new : rep D (join D (home D u) (home D z₀)) (home D u) = pLo := by
            have h1 : rep D lo (home D u) = rep D lo pLo :=
              hpLo_eq.symm.trans (rep_unchanged_local D hlo_le_key_pLo).symm
            exact (rep_persists_local D h1 hlo_u).trans (rep_unchanged_local D hjoin_uz)
          exact finish_triple u hu (Ne.symm hzu) huw hz₀_ne_w hrep_new hpHi_eq.symm
            (by rw [← hhi1_eq]; omega)
        · have hrep_new : rep D (join D (home D v) (home D z₀)) (home D v) = pLo := by
            have h1 : rep D lo (home D v) = rep D lo pLo :=
              hrep_lo_v.trans (rep_unchanged_local D hlo_le_key_pLo).symm
            exact (rep_persists_local D h1 hlo_v).trans (rep_unchanged_local D hjoin_vz)
          exact finish_triple v hv (Ne.symm hzv) hvw hz₀_ne_w hrep_new
            (h_vw_eq.symm ▸ hrep_hi_v) (by rw [h_vw_eq, ← hhi1_eq]; omega)

end PureBridgeAndAnchorAbsorption

section Sub4tCountingAndProperScheme

/-- Symmetric `0/1`-slack active gate pairs: unordered `{z₁, z₂}` for `δ₂ = 0` (`u(u-1)/2`)
    plus ordered `(z₁, z₂)` for `δ₂ = 1` (`u(u-1)`), totaling `3u(u-1)/2` configurations. -/
def buildSlackPairs {n : Nat} : List (Fin n) → List (Fin n × Fin n × Nat)
  | [] => []
  | x :: xs =>
    (xs.map fun y => if x.val < y.val then (x, y, 0) else (y, x, 0)) ++
    (xs.map fun y => (x, y, 1)) ++
    (xs.map fun y => (y, x, 1)) ++
    buildSlackPairs xs

def slackPairsCount : Nat → Nat
  | 0 => 0
  | k + 1 => 3 * k + slackPairsCount k

theorem buildSlackPairs_length {n : Nat} :
    ∀ (xs : List (Fin n)), (buildSlackPairs xs).length = slackPairsCount xs.length
  | [] => rfl
  | _ :: xs => by
    simp only [buildSlackPairs, List.length_append, List.length_map, List.length_cons,
               slackPairsCount, buildSlackPairs_length xs]
    omega

theorem mem_buildSlackPairs_zero {n : Nat} :
    ∀ {xs : List (Fin n)} {z₁ z₂ : Fin n},
      z₁ ∈ xs → z₂ ∈ xs → z₁ ≠ z₂ →
      (if z₁.val < z₂.val then (z₁, z₂, 0) else (z₂, z₁, 0)) ∈ buildSlackPairs xs
  | [], _, _, h1, _, _ => nomatch h1
  | x :: xs, z₁, z₂, h1, h2, hne => by
    simp only [buildSlackPairs, List.mem_append, List.mem_map]
    rcases List.mem_cons.mp h1 with rfl | hz₁_xs
    · rcases List.mem_cons.mp h2 with rfl | hz₂_xs
      · exact False.elim (hne rfl)
      · exact Or.inl (Or.inl (Or.inl ⟨z₂, hz₂_xs, rfl⟩))
    · rcases List.mem_cons.mp h2 with rfl | hz₂_xs
      · refine Or.inl (Or.inl (Or.inl ⟨z₁, hz₁_xs, ?_⟩))
        have hvn := Fin.val_ne_of_ne hne
        by_cases hlt : z₁.val < z₂.val
        · have hnot : ¬ z₂.val < z₁.val := by omega
          simp [hlt, hnot]
        · have hgt : z₂.val < z₁.val := by omega
          simp [hlt, hgt]
      · exact Or.inr (mem_buildSlackPairs_zero hz₁_xs hz₂_xs hne)

theorem mem_buildSlackPairs_one {n : Nat} :
    ∀ {xs : List (Fin n)} {z₁ z₂ : Fin n},
      z₁ ∈ xs → z₂ ∈ xs → z₁ ≠ z₂ →
      (z₁, z₂, 1) ∈ buildSlackPairs xs
  | [], _, _, h1, _, _ => nomatch h1
  | x :: xs, z₁, z₂, h1, h2, hne => by
    simp only [buildSlackPairs, List.mem_append, List.mem_map]
    rcases List.mem_cons.mp h1 with rfl | hz₁_xs
    · rcases List.mem_cons.mp h2 with rfl | hz₂_xs
      · exact False.elim (hne rfl)
      · exact Or.inl (Or.inl (Or.inr ⟨z₂, hz₂_xs, rfl⟩))
    · rcases List.mem_cons.mp h2 with rfl | hz₂_xs
      · exact Or.inl (Or.inr ⟨z₁, hz₁_xs, rfl⟩)
      · exact Or.inr (mem_buildSlackPairs_one hz₁_xs hz₂_xs hne)

private inductive IncListFinLocal {n : Nat} : List (Fin n) → Prop where
  | nil : IncListFinLocal []
  | cons {a : Fin n} {as : List (Fin n)} :
      (∀ x ∈ as, a.val < x.val) → IncListFinLocal as → IncListFinLocal (a :: as)

private theorem incListFinLocal_filter {n : Nat} (pred : Fin n → Bool) :
    ∀ {xs : List (Fin n)}, IncListFinLocal xs → IncListFinLocal (xs.filter pred)
  | [], .nil => .nil
  | a :: as, .cons hlt htail => by
    by_cases hp : pred a
    · simp only [List.filter_cons, hp, ↓reduceIte]
      exact .cons (fun x hx => hlt x (List.mem_filter.mp hx).1) (incListFinLocal_filter pred htail)
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
      exact incListFinLocal_filter pred htail

private theorem incListFinLocal_map_succ {m : Nat} :
    ∀ {xs : List (Fin m)}, IncListFinLocal xs → IncListFinLocal (xs.map Fin.succ)
  | [], .nil => .nil
  | _ :: _, .cons hlt htail => by
    rw [List.map_cons]
    refine .cons ?_ (incListFinLocal_map_succ htail)
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := hlt y hy
    simp; omega

private theorem incListFinLocal_finRange : ∀ (n : Nat), IncListFinLocal (List.finRange n)
  | 0 => .nil
  | m + 1 => by
    rw [List.finRange_succ]
    refine .cons ?_ (incListFinLocal_map_succ (incListFinLocal_finRange m))
    intro x hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    simp

private theorem incListFinLocal_eq_of_mem_iff {n : Nat} :
    ∀ {xs ys : List (Fin n)}, IncListFinLocal xs → IncListFinLocal ys →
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
    apply incListFinLocal_eq_of_mem_iff hta htb
    intro v
    constructor
    · intro hv
      have hne : v ≠ a := by have := ha v hv; intro e; subst e; omega
      exact (List.mem_cons.mp ((hiff v).mp (List.mem_cons_of_mem a hv))).resolve_left hne
    · intro hv
      have hne : v ≠ a := by have := hb v hv; intro e; subst e; omega
      exact (List.mem_cons.mp ((hiff v).mpr (List.mem_cons_of_mem a hv))).resolve_left hne

inductive CfgSub4t (n t : Nat) where
  | modeA (sp : PathCutSpec n t) (uList oList : List (Fin n))
  | modeB (sp : PathCutSpec n t) (uList oList : List (Fin n)) (z₁ z₂ : Fin n) (δ₂ : Nat)
  deriving DecidableEq

def bucketBoundModeA (cap : Nat) (mult : Nat → Nat) (r rPos p neg : Nat) : Nat :=
  if neg - (r - rPos) + 1 ≤ cap then mult r * fastInnerJ cap p rPos else 0

def innerJModeB (t p rPos : Nat) : Nat :=
  sumUpTo (rPos + 1) fun jOut =>
    let u := p - jOut
    if 2 ≤ u ∧ 2 * t - 2 ≤ u ∧ u ≤ 2 * t then
      fastBinom rPos jOut * (slackPairsCount u * fastBalProd (2 * t) u)
    else 0

def bucketBoundModeB (t r rPos p neg : Nat) : Nat :=
  if 4 * t - 2 ≤ p + neg ∧ neg - (r - rPos) + 3 ≤ 2 * t then
    mBridgePath r * innerJModeB t p rPos
  else 0

def stateBoundRSub4t (t r p neg : Nat) : Nat :=
  sumUpTo (r + 1) fun rPos =>
    fastBinom p rPos * (fastBinom neg (r - rPos) *
      (bucketBoundModeA t (mTrimPath t) r rPos p neg +
       bucketBoundModeA (t + 1) mBagSub r rPos p neg +
       bucketBoundModeA (2 * t) mBridgePath r rPos p neg +
       bucketBoundModeB t r rPos p neg))

def stateBoundSub4t (t p neg : Nat) : Nat :=
  stateBoundRSub4t t 1 p neg +
  stateBoundRSub4t t 2 p neg +
  stateBoundRSub4t t 3 p neg

def maxStatesSub4t (t : Nat) : Nat :=
  let k := 4 * t - 1
  maxUpTo (2 * t + 4) (fun p =>
    maxUpTo (2 * t + 3) (fun neg =>
      if p + neg ≤ k then stateBoundSub4t t p neg else 0) 1) 1

def checkStatesSub4t2D (t B : Nat) : Bool :=
  let k := 4 * t - 1
  allUpTo (2 * t + 4) fun p =>
    allUpTo (2 * t + 3) fun neg =>
      if p + neg ≤ k then decide (stateBoundSub4t t p neg ≤ B) else true

theorem maxStatesSub4t_le_of_check2D {t B : Nat}
    (hB : 1 ≤ B) (hc : checkStatesSub4t2D t B = true) :
    maxStatesSub4t t ≤ B := by
  dsimp [maxStatesSub4t]
  apply maxUpTo_le (2 * t + 4) _ B 1 hB
  intro p hp
  apply maxUpTo_le (2 * t + 3) _ B 1 hB
  intro neg hneg
  have h1 := of_allUpTo hc p hp
  have h2 := of_allUpTo h1 neg hneg
  by_cases hsum : p + neg ≤ 4 * t - 1
  · simp only [hsum, ↓reduceIte, decide_eq_true_eq] at h2 ⊢; exact h2
  · simp only [hsum, ↓reduceIte]; exact Nat.zero_le B

theorem stateBoundSub4t_le_maxStates (t : Nat) {p neg : Nat}
    (hp : p ≤ 2 * t + 3) (hneg : neg ≤ 2 * t + 2) (hsum : p + neg ≤ 4 * t - 1) :
    stateBoundSub4t t p neg ≤ maxStatesSub4t t := by
  dsimp [maxStatesSub4t]
  have outer := (le_maxUpTo (2 * t + 4) (fun p' =>
    maxUpTo (2 * t + 3) (fun neg' =>
      if p' + neg' ≤ 4 * t - 1 then stateBoundSub4t t p' neg' else 0) 1) 1).2
    p (by omega)
  have inner := (le_maxUpTo (2 * t + 3) (fun neg' =>
    if p + neg' ≤ 4 * t - 1 then stateBoundSub4t t p neg' else 0) 1).2
    neg (by omega)
  simp only [hsum, ↓reduceIte] at inner
  exact Nat.le_trans inner outer

noncomputable def buildBucketModeA {n t : Nat} {G : Graph n}
    (cap r rPos : Nat) (P N posSub : List (Fin n))
    (specs : List (PathCutSpec n t)) (evalCut : PathCutSpec n t → Cut G) :
    List (CfgSub4t n t) :=
  if N.length - (r - rPos) + 1 ≤ cap then
    specs.flatMap fun sp =>
      (List.range (rPos + 1)).flatMap fun jOut =>
        if P.length - jOut ≤ cap then
          (sublistsLen jOut posSub).flatMap fun outSub =>
            let uList := P.filter (fun v => decide (v ∉ outSub))
            let U : VertexSet n := fun v => v ∈ uList
            (choices (exitHitFibers (evalCut sp) U)).map fun oList =>
              CfgSub4t.modeA sp uList oList
        else []
  else []

noncomputable def buildBucketModeB {n t : Nat} {G : Graph n}
    (r rPos : Nat) (P N posSub : List (Fin n))
    (specs : List (PathCutSpec n t)) (evalCut : PathCutSpec n t → Cut G) :
    List (CfgSub4t n t) :=
  if 4 * t - 2 ≤ P.length + N.length ∧ N.length - (r - rPos) + 3 ≤ 2 * t then
    specs.flatMap fun sp =>
      (List.range (rPos + 1)).flatMap fun jOut =>
        let u := P.length - jOut
        if 2 ≤ u ∧ 2 * t - 2 ≤ u ∧ u ≤ 2 * t then
          (sublistsLen jOut posSub).flatMap fun outSub =>
            let uList := P.filter (fun v => decide (v ∉ outSub))
            let U : VertexSet n := fun v => v ∈ uList
            (choices (exitHitFibers (evalCut sp) U)).flatMap fun oList =>
              (buildSlackPairs oList).map fun ⟨z₁, z₂, δ₂⟩ =>
                CfgSub4t.modeB sp uList oList z₁ z₂ δ₂
        else []
  else []

noncomputable def buildCandsSub4t {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (m : Sample n) : List (CfgSub4t n t) :=
  let P := elems m.pos
  let N := elems m.neg
  ([1, 2, 3] : List Nat).flatMap fun r =>
    (List.range (r + 1)).flatMap fun rPos =>
      (sublistsLen rPos P).flatMap fun posSub =>
        (sublistsLen (r - rPos) N).flatMap fun negSub =>
          let cs := canonSet posSub negSub
          buildBucketModeA t r rPos P N posSub (specsTrim t r cs) (evalPathCutPure D) ++
          buildBucketModeA (t + 1) r rPos P N posSub (specsBagSub t r cs) (evalPathCutPure D) ++
          buildBucketModeA (2 * t) r rPos P N posSub (specsBridge t r cs) (evalPathCutPure D) ++
          buildBucketModeB (t := t) r rPos P N posSub (specsBridge t r cs) (evalPathCutPure D)

private theorem buildBucketModeA_length_le {n t : Nat} {G : Graph n}
    (cap r rPos : Nat) (P N posSub : List (Fin n))
    (specs : List (PathCutSpec n t)) (evalCut : PathCutSpec n t → Cut G) (mult : Nat → Nat)
    (hP_in : IncListFinLocal P) (hP_nd : P.Nodup) (hpos_len : posSub.length = rPos)
    (hpos_sub : posSub ⊆ P) (hpos_nd : posSub.Nodup)
    (hmult : specs.length ≤ mult r)
    (hwall : ∀ sp ∈ specs, setCard (evalCut sp).wall ≤ cap) :
    (buildBucketModeA cap r rPos P N posSub specs evalCut).length ≤
      bucketBoundModeA cap mult r rPos P.length N.length := by
  classical
  unfold buildBucketModeA bucketBoundModeA
  by_cases hneg_cap : N.length - (r - rPos) + 1 ≤ cap
  · rw [if_pos hneg_cap, if_pos hneg_cap]
    have hmul_comm : specs.length * fastInnerJ cap P.length rPos ≤
        mult r * fastInnerJ cap P.length rPos := Nat.mul_le_mul_right _ hmult
    refine Nat.le_trans (flatMap_length_le specs _ (fastInnerJ cap P.length rPos) ?_) hmul_comm
    intro sp hsp
    rw [flatMap_length_eq_sum, list_range_map_sum]
    dsimp [fastInnerJ]
    apply sumUpTo_le_sumUpTo
    intro jOut _
    by_cases hcap : P.length - jOut ≤ cap
    · rw [if_pos hcap, if_pos hcap]
      have hsub_len : (sublistsLen jOut posSub).length = fastBinom rPos jOut := by
        rw [sublistsLen_length, hpos_len, binom_eq_fastBinom]
      rw [← hsub_len]
      apply flatMap_length_le (sublistsLen jOut posSub) _ (fastBalProd cap (P.length - jOut))
      intro outSub houtSub
      simp only [List.length_map]
      have hout_len : outSub.length = jOut := mem_sublistsLen_length houtSub
      have hout_nd : outSub.Nodup := mem_sublistsLen_nodup hpos_nd houtSub
      have hout_subP : outSub ⊆ P := fun z hz => hpos_sub (mem_sublistsLen_sub houtSub hz)
      let uList := P.filter (fun v => decide (v ∉ outSub))
      let U : VertexSet n := fun v => v ∈ uList
      have hu_eq : elems U = uList := by
        unfold elems
        apply incListFinLocal_eq_of_mem_iff
          (incListFinLocal_filter _ (incListFinLocal_finRange n))
          (incListFinLocal_filter _ hP_in)
        intro v; simp [U, uList]
      have hu_len : (elems U).length = P.length - jOut := by
        rw [hu_eq, filter_compl_length hP_nd hout_nd hout_subP, hout_len]
      rw [choices_length, ← hu_len]
      have hlen_cs : ((exitHitFibers (evalCut sp) U).map List.length).length = (elems U).length := by
        simp [exitHitFibers]
      rw [← hlen_cs, ← balProd_eq_fastBalProd]
      exact prod_le_balProd _ cap
        (Nat.le_trans (exitHitFibers_sum_le (evalCut sp) U) (hwall sp hsp))
    · rw [if_neg hcap, if_neg hcap]; simp
  · rw [if_neg hneg_cap, if_neg hneg_cap]; simp

private theorem buildBucketModeB_length_le {n t : Nat} {G : Graph n}
    (r rPos : Nat) (P N posSub : List (Fin n))
    (specs : List (PathCutSpec n t)) (evalCut : PathCutSpec n t → Cut G)
    (hP_in : IncListFinLocal P) (hP_nd : P.Nodup) (hpos_len : posSub.length = rPos)
    (hpos_sub : posSub ⊆ P) (hpos_nd : posSub.Nodup)
    (hmult : specs.length ≤ mBridgePath r)
    (hwall : ∀ sp ∈ specs, setCard (evalCut sp).wall ≤ 2 * t) :
    (buildBucketModeB (t := t) r rPos P N posSub specs evalCut).length ≤
      bucketBoundModeB t r rPos P.length N.length := by
  classical
  unfold buildBucketModeB bucketBoundModeB
  by_cases hgate : 4 * t - 2 ≤ P.length + N.length ∧ N.length - (r - rPos) + 3 ≤ 2 * t
  · rw [if_pos hgate, if_pos hgate]
    have hmul_comm : specs.length * innerJModeB t P.length rPos ≤
        mBridgePath r * innerJModeB t P.length rPos := Nat.mul_le_mul_right _ hmult
    refine Nat.le_trans (flatMap_length_le specs _ (innerJModeB t P.length rPos) ?_) hmul_comm
    intro sp hsp
    rw [flatMap_length_eq_sum, list_range_map_sum]
    dsimp [innerJModeB]
    apply sumUpTo_le_sumUpTo
    intro jOut _
    by_cases hcap : 2 ≤ P.length - jOut ∧ 2 * t - 2 ≤ P.length - jOut ∧ P.length - jOut ≤ 2 * t
    · rw [if_pos hcap, if_pos hcap]
      have hsub_len : (sublistsLen jOut posSub).length = fastBinom rPos jOut := by
        rw [sublistsLen_length, hpos_len, binom_eq_fastBinom]
      rw [← hsub_len]
      apply flatMap_length_le (sublistsLen jOut posSub) _
        (slackPairsCount (P.length - jOut) * fastBalProd (2 * t) (P.length - jOut))
      intro outSub houtSub
      have hout_len : outSub.length = jOut := mem_sublistsLen_length houtSub
      have hout_nd : outSub.Nodup := mem_sublistsLen_nodup hpos_nd houtSub
      have hout_subP : outSub ⊆ P := fun z hz => hpos_sub (mem_sublistsLen_sub houtSub hz)
      let uList := P.filter (fun v => decide (v ∉ outSub))
      let U : VertexSet n := fun v => v ∈ uList
      have hu_eq : elems U = uList := by
        unfold elems
        apply incListFinLocal_eq_of_mem_iff
          (incListFinLocal_filter _ (incListFinLocal_finRange n))
          (incListFinLocal_filter _ hP_in)
        intro v; simp [U, uList]
      have hu_len : (elems U).length = P.length - jOut := by
        rw [hu_eq, filter_compl_length hP_nd hout_nd hout_subP, hout_len]
      have hflat : ((choices (exitHitFibers (evalCut sp) U)).flatMap fun oList =>
          (buildSlackPairs oList).map fun ⟨z₁, z₂, δ₂⟩ =>
            CfgSub4t.modeB sp uList oList z₁ z₂ δ₂).length ≤
          (choices (exitHitFibers (evalCut sp) U)).length * slackPairsCount (P.length - jOut) := by
        apply flatMap_length_le _ _ (slackPairsCount (P.length - jOut))
        intro oList ho
        simp only [List.length_map, buildSlackPairs_length]
        have hlen_o := mem_choices_length ho
        have hhf : (exitHitFibers (evalCut sp) U).length = (elems U).length := by
          simp [exitHitFibers]
        rw [hlen_o, hhf, hu_len]
        exact Nat.le_refl _
      refine Nat.le_trans hflat ?_
      rw [Nat.mul_comm _ (slackPairsCount (P.length - jOut))]
      apply Nat.mul_le_mul_left
      rw [choices_length, ← hu_len]
      have hlen_cs : ((exitHitFibers (evalCut sp) U).map List.length).length = (elems U).length := by
        simp [exitHitFibers]
      rw [← hlen_cs, ← balProd_eq_fastBalProd]
      exact prod_le_balProd _ (2 * t)
        (Nat.le_trans (exitHitFibers_sum_le (evalCut sp) U) (hwall sp hsp))
    · rw [if_neg hcap, if_neg hcap]; simp
  · rw [if_neg hgate, if_neg hgate]; simp

theorem buildCandsSub4t_length_le {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (m : Sample n) :
    (buildCandsSub4t D m).length ≤
      stateBoundSub4t t (elems m.pos).length (elems m.neg).length := by
  classical
  let P := elems m.pos
  let N := elems m.neg
  have hP_in : IncListFinLocal P := incListFinLocal_filter _ (incListFinLocal_finRange n)
  have hP_nd : P.Nodup := nodup_elems m.pos
  have bound_r : ∀ r : Nat,
      ((List.range (r + 1)).flatMap fun rPos =>
        (sublistsLen rPos P).flatMap fun posSub =>
          (sublistsLen (r - rPos) N).flatMap fun negSub =>
            let cs := canonSet posSub negSub
            buildBucketModeA t r rPos P N posSub (specsTrim t r cs) (evalPathCutPure D) ++
            buildBucketModeA (t + 1) r rPos P N posSub (specsBagSub t r cs) (evalPathCutPure D) ++
            buildBucketModeA (2 * t) r rPos P N posSub (specsBridge t r cs) (evalPathCutPure D) ++
            buildBucketModeB (t := t) r rPos P N posSub (specsBridge t r cs) (evalPathCutPure D)).length ≤
      stateBoundRSub4t t r P.length N.length := by
    intro r
    rw [flatMap_length_eq_sum, list_range_map_sum]
    dsimp [stateBoundRSub4t]
    apply sumUpTo_le_sumUpTo
    intro rPos _
    have hplen : (sublistsLen rPos P).length = fastBinom P.length rPos := by
      rw [sublistsLen_length, binom_eq_fastBinom]
    rw [← hplen]
    let Bsum :=
      bucketBoundModeA t (mTrimPath t) r rPos P.length N.length +
      bucketBoundModeA (t + 1) mBagSub r rPos P.length N.length +
      bucketBoundModeA (2 * t) mBridgePath r rPos P.length N.length +
      bucketBoundModeB t r rPos P.length N.length
    apply flatMap_length_le (sublistsLen rPos P) _ (fastBinom N.length (r - rPos) * Bsum)
    intro posSub hposSub
    have hpos_len : posSub.length = rPos := mem_sublistsLen_length hposSub
    have hpos_sub : posSub ⊆ P := mem_sublistsLen_sub hposSub
    have hpos_nd : posSub.Nodup := mem_sublistsLen_nodup hP_nd hposSub
    have hnlen : (sublistsLen (r - rPos) N).length = fastBinom N.length (r - rPos) := by
      rw [sublistsLen_length, binom_eq_fastBinom]
    rw [← hnlen]
    apply flatMap_length_le (sublistsLen (r - rPos) N) _ Bsum
    intro negSub _
    rw [List.length_append, List.length_append, List.length_append]
    exact Nat.add_le_add
      (Nat.add_le_add
        (Nat.add_le_add
          (buildBucketModeA_length_le t r rPos P N posSub _ (evalPathCutPure D) (mTrimPath t)
            hP_in hP_nd hpos_len hpos_sub hpos_nd (specsTrim_length_le t r _) (specsTrim_pure_wall_bound D r _))
          (buildBucketModeA_length_le (t + 1) r rPos P N posSub _ (evalPathCutPure D) mBagSub
            hP_in hP_nd hpos_len hpos_sub hpos_nd (specsBagSub_length_le t r _) (specsBagSub_pure_wall_bound D r _)))
        (buildBucketModeA_length_le (2 * t) r rPos P N posSub _ (evalPathCutPure D) mBridgePath
          hP_in hP_nd hpos_len hpos_sub hpos_nd (specsBridge_length_le t r _) (specsBridge_pure_wall_bound D r _)))
      (buildBucketModeB_length_le r rPos P N posSub _ (evalPathCutPure D)
        hP_in hP_nd hpos_len hpos_sub hpos_nd (specsBridge_length_le t r _) (specsBridge_pure_wall_bound D r _))
  unfold buildCandsSub4t stateBoundSub4t
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
  have b1 := bound_r 1; have b2 := bound_r 2; have b3 := bound_r 3
  dsimp only [P, N] at b1 b2 b3
  omega

noncomputable def cfgWStar {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (base : Fin n) : CfgSub4t n t → Fin n
  | .modeA sp _ _ => (elems (evalPathCutPure D sp).wall).headD base
  | .modeB sp _ _ z₁ z₂ _ =>
    ((elems (evalPathCutPure D sp).wall).filter
      (fun w => decide (w ≠ z₁ ∧ w ≠ z₂))).headD base

def ValidCfgBall {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (m : Sample n) :
    CfgSub4t n t → Fin n → Nat → Prop
  | .modeA sp uList oList, c', r' =>
    let S := evalPathCutPure D sp
    S.left c' ∧
    Subset (exitCore S (fun z => z ∈ oList) (fun y => y ∈ uList)) (Ball G c' (r' : Int)) ∧
    (∀ y, m.neg y → ¬ Ball G c' (r' : Int) y)
  | .modeB sp uList oList z₁ z₂ δ₂, c', r' =>
    let S := evalPathCutPure D sp
    let U : VertexSet n := fun y => y ∈ uList
    S.left c' ∧
    Subset (exitCore S (fun z => z ∈ oList) U) (Ball G c' (r' : Int)) ∧
    (∀ y, m.neg y → ¬ Ball G c' (r' : Int) y) ∧
    ExitTightSlack S U z₁ 0 c' r' ∧
    ExitTightSlack S U z₂ δ₂ c' r'

private structure OriginSub4t {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (base : Fin n) where
  small : Sample n
  cfg : CfgSub4t n t
  mem_cands : cfg ∈ buildCandsSub4t D small
  sz_pos : (elems small.pos).length ≤ 2 * t + 3
  sz_neg : (elems small.neg).length ≤ 2 * t + 2
  sz_tot : (elems small.pos).length + (elems small.neg).length ≤ 4 * t - 1
  c : Fin n
  r : Nat
  valid : ValidCfgBall D small cfg c r
  min_exc : ∀ c'' r'', ValidCfgBall D small cfg c'' r'' →
    excess1 G (cfgWStar D base cfg) c r ≤ excess1 G (cfgWStar D base cfg) c'' r''

private theorem supply_mode_A {a n t : Nat} {G : Graph n}
    (D : TreeDecomposition n t a G) (ht : 2 ≤ t) (base : Fin n)
    {s : Sample n} {c₁ : Fin n} {r₁ : Nat}
    (hb₁ : Realizes (Ball G c₁ (r₁ : Int)) s)
    {sp : PathCutSpec n t} (hord : sp.Ordered)
    (hr_mem : sp.verts.length ∈ ([1, 2, 3] : List Nat))
    (hsp_tier :
      (sp ∈ specsTrim t sp.verts.length sp.verts ∧ setCard (evalPathCutPure D sp).wall ≤ t) ∨
      (sp ∈ specsBagSub t sp.verts.length sp.verts ∧ setCard (evalPathCutPure D sp).wall ≤ t + 1) ∨
      (sp ∈ specsBridge t sp.verts.length sp.verts ∧ setCard (evalPathCutPure D sp).wall ≤ 2 * t))
    (hsp_S : ∀ v ∈ sp.verts, supp s v)
    (hleft₁ : (evalPathCutPure D sp).left c₁)
    (hright : Subset (supp s) (evalPathCutPure D sp).right)
    {O : VertexSet n} {f : Fin n → Fin n} {oList : List (Fin n)}
    (hO_wall : Subset O (evalPathCutPure D sp).wall)
    (hfp : ∀ w, O w → s.pos (f w))
    (hlower : Subset s.pos (exitCore (evalPathCutPure D sp) O (fun x => ∃ z, O z ∧ f z = x)))
    (hupper₁ : Subset (exitCore (evalPathCutPure D sp) O (fun x => ∃ z, O z ∧ f z = x))
                      (Ball G c₁ (r₁ : Int)))
    (hU_card : (elems (fun x => ∃ z, O z ∧ f z = x)).length ≤ setCard (evalPathCutPure D sp).wall)
    (hO_eq : O = fun z => z ∈ oList)
    (hO_mem : oList ∈ choices (exitHitFibers (evalPathCutPure D sp) (fun x => ∃ z, O z ∧ f z = x)))
    (hz₀_O : ∃ z₀, O z₀)
    {g : Fin n → Fin n}
    (hgn : ∀ w, ExitNeeds (evalPathCutPure D sp) s w → s.neg (g w))
    (hclose : ∀ w k y, s.neg y → exitLevel (evalPathCutPure D sp) w k y →
      exitLevel (evalPathCutPure D sp) w k (g w))
    (hsz_A_ok :
      let S_cut := evalPathCutPure D sp
      let w₀ := (elems S_cut.wall).headD base
      let U : VertexSet n := fun x => ∃ z, O z ∧ f z = x
      let V' : VertexSet n := fun x => ∃ z, ExitNeeds S_cut s z ∧ z ≠ w₀ ∧ g z = x
      let m : Sample n :=
        ⟨fun y => U y ∨ y ∈ sp.verts ∧ s.pos y,
         fun y => V' y ∨ y ∈ sp.verts ∧ s.neg y,
         fun y ⟨hp, hn⟩ => s.disjoint y
           ⟨hp.elim (by rintro ⟨z, hz, rfl⟩; exact hfp z hz) And.right,
            hn.elim (by rintro ⟨z, hz, _, rfl⟩; exact hgn z hz) And.right⟩⟩
      sampleSize m ≤ 4 * t - 1) :
    let b := ceilLog2 (maxStatesSub4t t)
    let msgFn (p : OriginSub4t D base) : Msg n :=
      (p.small, encodeIdx b (buildCandsSub4t D p.small) p.cfg)
    ∃ orig : OriginSub4t D base,
      (∃ x, supp (msgFn orig).1 x) ∧
      Subsample s (msgFn orig).1 ∧
      sampleSize (msgFn orig).1 ≤ 4 * t - 1 ∧
      (msgFn orig).2.length ≤ b ∧
      ∀ orig', msgFn orig' = msgFn orig → Realizes (Ball G orig'.c (orig'.r : Int)) s := by
  classical
  intro b msgFn
  let S_cut := evalPathCutPure D sp
  let al := sp.verts
  have hal_nd : al.Nodup := nodup_path_verts hord
  let ws := elems S_cut.wall
  let w₀ := ws.headD base
  obtain ⟨z₀, hz₀⟩ := hz₀_O
  have hz₀_ws : z₀ ∈ ws := (mem_elems _ _).mpr (hO_wall z₀ hz₀)
  have hw₀_mem : w₀ ∈ ws := by
    cases hws : ws with
    | nil => rw [hws] at hz₀_ws; nomatch hz₀_ws
    | cons wh wt =>
      have : w₀ = wh := by simp [w₀, hws]
      rw [this]; exact List.mem_cons_self
  have hws_pos : 1 ≤ ws.length := by
    cases hws : ws with
    | nil => rw [hws] at hz₀_ws; nomatch hz₀_ws
    | cons _ _ => simp
  have herase_w₀ : (ws.erase w₀).length = ws.length - 1 := List.length_erase_of_mem hw₀_mem
  let U : VertexSet n := fun x => ∃ z, O z ∧ f z = x
  let V' : VertexSet n := fun x => ∃ z, ExitNeeds S_cut s z ∧ z ≠ w₀ ∧ g z = x
  have up : Subset U s.pos := by rintro _ ⟨z, hz, rfl⟩; exact hfp z hz
  have vn : Subset V' s.neg := by rintro _ ⟨z, hz, _, rfl⟩; exact hgn z hz
  let m : Sample n :=
    ⟨fun y => U y ∨ y ∈ al ∧ s.pos y,
     fun y => V' y ∨ y ∈ al ∧ s.neg y,
     fun y ⟨hp, hn⟩ => s.disjoint y ⟨hp.elim (up y) And.right, hn.elim (vn y) And.right⟩⟩
  have hret : Subsample s m :=
    ⟨fun y z => z.elim (up y) And.right, fun y z => z.elim (vn y) And.right⟩
  have hsz_supp : sampleSize m ≤ 4 * t - 1 := hsz_A_ok
  have hal_len : al.length ≤ 3 := by
    change al.length ∈ [1, 2, 3] at hr_mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_mem
    rcases hr_mem with h1 | h2 | h3 <;> omega
  have hal_ne : ∃ v, v ∈ al := by
    cases h_al : al with
    | nil => have : al.length ∈ [1, 2, 3] := hr_mem; rw [h_al] at this; simp at this
    | cons v _ => exact ⟨v, List.mem_cons_self⟩
  obtain ⟨v_anc, hv_anc⟩ := hal_ne
  have hv_supp_m : supp m v_anc := by
    rcases hsp_S v_anc hv_anc with hp | hn
    · exact Or.inl (Or.inr ⟨hv_anc, hp⟩)
    · exact Or.inr (Or.inr ⟨hv_anc, hn⟩)
  have hwall_2t : ws.length ≤ 2 * t := by
    change setCard (evalPathCutPure D sp).wall ≤ 2 * t
    rcases hsp_tier with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩
    · exact Nat.le_trans h1 (by omega)
    · exact Nat.le_trans h2 (by omega)
    · exact h3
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
    have hc := cover (nodup_elems m.neg) (ys := al ++ (ws.erase w₀).map g) fun y hy => by
      rcases (mem_elems m.neg y).mp hy with ⟨z, ⟨k, p', _, hit⟩, hne_z, rfl⟩ | ⟨hmem, _⟩
      · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
          ⟨z, (List.mem_erase_of_ne hne_z).mpr ((mem_elems _ _).mpr hit.1), rfl⟩))
      · exact List.mem_append.mpr (Or.inl hmem)
    simp only [List.length_append, List.length_map, herase_w₀] at hc
    dsimp [N]; omega
  have hsz_tot : P.length + N.length ≤ 4 * t - 1 := by
    have hnd_pn : (P ++ N).Nodup :=
      nodup_append_disj_local (nodup_elems m.pos) (nodup_elems m.neg) fun v hp hn =>
        m.disjoint v ⟨(mem_elems m.pos v).mp hp, (mem_elems m.neg v).mp hn⟩
    have hsub_pn : P ++ N ⊆ elems (supp m) := by
      intro v hv
      rcases List.mem_append.mp hv with hp | hn
      · exact (mem_elems _ _).mpr (Or.inl ((mem_elems _ _).mp hp))
      · exact (mem_elems _ _).mpr (Or.inr ((mem_elems _ _).mp hn))
    have hcov := cover hnd_pn hsub_pn
    rw [List.length_append] at hcov
    change (elems (supp m)).length ≤ 4 * t - 1 at hsz_supp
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
      nodup_append_disj_local ((nodup_elems m.pos).filter _) ((nodup_elems m.neg).filter _) fun v hp hn =>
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
    have hP_in : IncListFinLocal P := incListFinLocal_filter _ (incListFinLocal_finRange n)
    apply incListFinLocal_eq_of_mem_iff
      (incListFinLocal_filter _ (incListFinLocal_finRange n))
      (incListFinLocal_filter _ hP_in)
    intro v; change v ∈ elems U ↔ v ∈ uList; rw [mem_elems, huList_iff]
  have hneg_tight : ∀ cap : Nat, setCard S_cut.wall ≤ cap →
      N.length - (al.length - posSub.length) + 1 ≤ cap := by
    intro cap hcap
    have hneg_len_eq : al.length - posSub.length = negSub.length := by omega
    rw [hneg_len_eq]
    have hcovN := cover (nodup_elems m.neg) (ys := negSub ++ (ws.erase w₀).map g) fun y hy => by
      by_cases hy_al : y ∈ al
      · exact List.mem_append.mpr (Or.inl (by simp [negSub, N, hy, hy_al]))
      · rcases (mem_elems m.neg y).mp hy with ⟨z, ⟨k, p', _, hit⟩, hne_z, rfl⟩ | ⟨hmem, _⟩
        · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
            ⟨z, (List.mem_erase_of_ne hne_z).mpr ((mem_elems _ _).mpr hit.1), rfl⟩))
        · exact False.elim (hy_al hmem)
    simp only [List.length_append, List.length_map, herase_w₀] at hcovN
    have hws_cap : ws.length ≤ cap := hcap
    dsimp [N]; omega
  let cfg : CfgSub4t n t := CfgSub4t.modeA sp uList oList
  have hmem_bucketA : ∀ (cap : Nat) (specs : List (PathCutSpec n t)),
      setCard S_cut.wall ≤ cap → sp ∈ specs →
      cfg ∈ buildBucketModeA cap al.length posSub.length P N posSub specs (evalPathCutPure D) := by
    intro cap specs hcap hsp_mem
    unfold buildBucketModeA
    rw [if_pos (hneg_tight cap hcap), List.mem_flatMap]
    refine ⟨sp, hsp_mem, ?_⟩
    rw [List.mem_flatMap]
    have hout_le : outSub.length ≤ posSub.length :=
      cover hout_nd (ys := posSub) (fun v hv => (List.mem_filter.mp hv).1)
    refine ⟨outSub.length, List.mem_range.mpr (by omega), ?_⟩
    have hP_minus : P.length - outSub.length ≤ cap := by
      rw [← huList_len, ← helemsU_eq]; exact Nat.le_trans hU_card hcap
    rw [if_pos hP_minus, List.mem_flatMap]
    refine ⟨outSub, filter_mem_sublistsLen _ posSub, ?_⟩
    rw [List.mem_map]
    refine ⟨oList, ?_, rfl⟩
    change oList ∈ choices (exitHitFibers S_cut (fun v => v ∈ uList))
    rw [hU_fun_eq]; exact hO_mem
  have hcfg_mem : cfg ∈ buildCandsSub4t D m := by
    unfold buildCandsSub4t
    rw [List.mem_flatMap]; refine ⟨al.length, hr_mem, ?_⟩
    rw [List.mem_flatMap]; refine ⟨posSub.length, List.mem_range.mpr (by omega), ?_⟩
    rw [List.mem_flatMap]; refine ⟨posSub, filter_mem_sublistsLen _ P, ?_⟩
    rw [List.mem_flatMap]
    have hneg_eq : al.length - posSub.length = negSub.length := by omega
    refine ⟨negSub, hneg_eq ▸ filter_mem_sublistsLen _ N, ?_⟩
    dsimp only
    rw [hcanon_eq, List.mem_append, List.mem_append, List.mem_append]
    rcases hsp_tier with ⟨h1, hc1⟩ | ⟨h2, hc2⟩ | ⟨h3, hc3⟩
    · exact Or.inl (Or.inl (Or.inl (hmem_bucketA t _ hc1 h1)))
    · exact Or.inl (Or.inl (Or.inr (hmem_bucketA (t + 1) _ hc2 h2)))
    · exact Or.inl (Or.inr (hmem_bucketA (2 * t) _ hc3 h3))
  have hO_fun_eq : (fun z => z ∈ oList) = O := hO_eq.symm
  have hval₁ : ValidCfgBall D m cfg c₁ r₁ :=
    ⟨hleft₁, by simpa only [hO_fun_eq, hU_fun_eq] using hupper₁,
     fun y hz => hb₁.2 y (hret.2 y hz)⟩
  obtain ⟨sc_min, ⟨c_min, r_min, hval_min, hsc_eq⟩, hmin_all⟩ :=
    nat_least (p := fun sc => ∃ c'' r'', ValidCfgBall D m cfg c'' r'' ∧
      excess1 G (cfgWStar D base cfg) c'' r'' = sc) ⟨_, c₁, r₁, hval₁, rfl⟩
  let orig : OriginSub4t D base :=
    ⟨m, cfg, hcfg_mem, hsz_pos, hsz_neg, hsz_tot, c_min, r_min, hval_min,
     fun c'' r'' hv => hsc_eq ▸ hmin_all _ ⟨c'', r'', hv, rfl⟩⟩
  refine ⟨orig, ⟨v_anc, hv_supp_m⟩, hret, hsz_supp,
          by dsimp only [msgFn]; exact Nat.le_of_eq (encodeIdx_length _ _ _), ?_⟩
  intro orig' heq_msg
  obtain ⟨heq_m, heq_bits⟩ := Prod.mk.inj heq_msg
  change orig'.small = m at heq_m
  cases orig' with
  | mk small' cfg' mem' szp' szn' szt' c' r' val' min' =>
    dsimp [msgFn, orig] at heq_m heq_bits
    subst heq_m
    have hlen_cands : (buildCandsSub4t D m).length ≤ 2 ^ b := by
      have l1 := buildCandsSub4t_length_le D m
      have l2 := stateBoundSub4t_le_maxStates t hsz_pos hsz_neg hsz_tot
      exact Nat.le_trans (Nat.le_trans l1 l2) (le_two_pow_ceilLog2 _)
    have hcfg_eq : cfg' = cfg := encodeIdx_inj hlen_cands mem' hcfg_mem heq_bits
    subst hcfg_eq
    dsimp only
    have hexc_le : excess1 G w₀ c' r' ≤ excess1 G w₀ c₁ r₁ := min' c₁ r₁ hval₁
    obtain ⟨hl', hinner', havoid'⟩ := val'
    rw [hO_fun_eq, hU_fun_eq] at hinner'
    refine ⟨fun y hy => hinner' y (hlower y hy),
            excludes_exit_min_excess hb₁.2 hl' (fun y hz => hright y (Or.inr hz)) hexc_le ?_ havoid'⟩
    intro w k y hne_w hy hit
    exact ⟨g w, Or.inl ⟨w, ⟨k, y, hy, hit⟩, hne_w, rfl⟩, hclose w k y hy hit⟩

/-- Proper sample compression with strict sub-`4t` point budget `4t - 1` for every `t ≥ 2`. -/
theorem proper_point_budget_4t_minus_1_ge_2 {n t : Nat} (ht : 2 ≤ t) (base : Fin n)
    (G : Graph n) (tw : TreewidthAtMost G t) :
    Nonempty (ProperCompression n G (4 * t - 1) (ceilLog2 (maxStatesSub4t t))) := by
  classical
  have ht1 : 1 ≤ t := by omega
  obtain ⟨a₀, ⟨D₀⟩⟩ := tw
  obtain ⟨a, D, hne_bags⟩ := reduce_td D₀
  let b := ceilLog2 (maxStatesSub4t t)
  let msgFn (p : OriginSub4t D base) : Msg n :=
    (p.small, encodeIdx b (buildCandsSub4t D p.small) p.cfg)
  apply of_fibers base msgFn (fun p => Ball G p.c (p.r : Int)) (fun _ => ⟨_, _, fun _ => Iff.rfl⟩)
  intro s ⟨B, ⟨c, r, hB⟩, hb⟩ ⟨x₀, hx₀⟩
  have hB_eq : B = Ball G c r := funext fun y => propext (hB y)
  subst hB_eq
  have hr_nonneg : 0 ≤ r := (hb.1 x₀ hx₀).1
  have hr_cast : ((r.toNat : Nat) : Int) = r := Int.toNat_of_nonneg hr_nonneg
  have hb_nat : Realizes (Ball G c (r.toNat : Int)) s := hr_cast.symm ▸ hb
  obtain ⟨sp₀, hord₀, hr_mem₀, htier₀, hsp_S₀, hleft₀, hright₀⟩ :=
    locate_path_pure D hne_bags ht1 (supp s) c ⟨x₀, Or.inl hx₀⟩
  rcases htier₀ with htrim | hbag | ⟨hbridge₀, hmeta₀⟩
  · -- Tier 1: `specsTrim` (wall `≤ t`, `≤ 3 + t + (t - 1) = 2t + 2 ≤ 4t - 1`)
    let S₀ := evalPathCutPure D sp₀
    have hwall₀ : setCard S₀.wall ≤ t := specsTrim_pure_wall_bound D _ _ sp₀ htrim
    obtain ⟨O, f, oList, hO_wall, hfp, hlower, hupper, hU_card, hO_eq, hO_mem, _⟩ :=
      exit_positive_fibers_tight (S := S₀) hb_nat hleft₀ (fun y hp => hright₀ y (Or.inl hp))
    obtain ⟨g, hgn, hclose⟩ := exit_negatives S₀ s base
    obtain ⟨z₀, hz₀_O, _⟩ := hlower x₀ hx₀
    apply supply_mode_A D ht base hb_nat hord₀ hr_mem₀ (Or.inl ⟨htrim, hwall₀⟩) hsp_S₀
      hleft₀ hright₀ hO_wall hfp hlower hupper hU_card hO_eq hO_mem ⟨z₀, hz₀_O⟩ hgn hclose
    let ws := elems S₀.wall
    let w₀ := ws.headD base
    have hz₀_ws : z₀ ∈ ws := (mem_elems _ _).mpr (hO_wall z₀ hz₀_O)
    have hw₀_mem : w₀ ∈ ws := by
      cases hws : ws with
      | nil => rw [hws] at hz₀_ws; nomatch hz₀_ws
      | cons wh _ => simp [w₀, hws]
    have her : (ws.erase w₀).length = ws.length - 1 := List.length_erase_of_mem hw₀_mem
    have hws_pos : 1 ≤ ws.length := by
      cases hws : ws with
      | nil => rw [hws] at hz₀_ws; nomatch hz₀_ws
      | cons _ _ => simp
    have hal_len : sp₀.verts.length ≤ 3 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_mem₀
      rcases hr_mem₀ with h1 | h2 | h3 <;> omega
    refine Nat.le_trans (card_cover _ (sp₀.verts ++ ws.map f ++ (ws.erase w₀).map g) fun y hy => ?_) ?_
    · rcases hy with (⟨z, hz, rfl⟩ | ⟨hmem, _⟩) | (⟨z, ⟨k, p', _, hit⟩, hne_z, rfl⟩ | ⟨hmem, _⟩)
      · simp only [List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨z, (mem_elems _ _).mpr (hO_wall z hz), rfl⟩)
      · simp only [List.mem_append]; exact Or.inl (Or.inl hmem)
      · simp only [List.mem_append, List.mem_map]
        exact Or.inr ⟨z, (List.mem_erase_of_ne hne_z).mpr ((mem_elems _ _).mpr hit.1), rfl⟩
      · simp only [List.mem_append]; exact Or.inl (Or.inl hmem)
    · simp only [List.length_append, List.length_map, her]
      change ws.length ≤ t at hwall₀
      omega
  · -- Tier 2: `specsBagSub` (`≤ 2` anchors, wall `≤ t + 1`, `≤ 2 + (t + 1) + t = 2t + 3 ≤ 4t - 1`)
    let S₀ := evalPathCutPure D sp₀
    have hwall₀ : setCard S₀.wall ≤ t + 1 := specsBagSub_pure_wall_bound D _ _ sp₀ hbag
    have hal_le2 : sp₀.verts.length ≤ 2 := specsBagSub_r_le_two hbag
    obtain ⟨O, f, oList, hO_wall, hfp, hlower, hupper, hU_card, hO_eq, hO_mem, _⟩ :=
      exit_positive_fibers_tight (S := S₀) hb_nat hleft₀ (fun y hp => hright₀ y (Or.inl hp))
    obtain ⟨g, hgn, hclose⟩ := exit_negatives S₀ s base
    obtain ⟨z₀, hz₀_O, _⟩ := hlower x₀ hx₀
    apply supply_mode_A D ht base hb_nat hord₀ hr_mem₀ (Or.inr (Or.inl ⟨hbag, hwall₀⟩)) hsp_S₀
      hleft₀ hright₀ hO_wall hfp hlower hupper hU_card hO_eq hO_mem ⟨z₀, hz₀_O⟩ hgn hclose
    let ws := elems S₀.wall
    let w₀ := ws.headD base
    have hz₀_ws : z₀ ∈ ws := (mem_elems _ _).mpr (hO_wall z₀ hz₀_O)
    have hw₀_mem : w₀ ∈ ws := by
      cases hws : ws with
      | nil => rw [hws] at hz₀_ws; nomatch hz₀_ws
      | cons wh _ => simp [w₀, hws]
    have her : (ws.erase w₀).length = ws.length - 1 := List.length_erase_of_mem hw₀_mem
    refine Nat.le_trans (card_cover _ (sp₀.verts ++ ws.map f ++ (ws.erase w₀).map g) fun y hy => ?_) ?_
    · rcases hy with (⟨z, hz, rfl⟩ | ⟨hmem, _⟩) | (⟨z, ⟨k, p', _, hit⟩, hne_z, rfl⟩ | ⟨hmem, _⟩)
      · simp only [List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨z, (mem_elems _ _).mpr (hO_wall z hz), rfl⟩)
      · simp only [List.mem_append]; exact Or.inl (Or.inl hmem)
      · simp only [List.mem_append, List.mem_map]
        exact Or.inr ⟨z, (List.mem_erase_of_ne hne_z).mpr ((mem_elems _ _).mpr hit.1), rfl⟩
      · simp only [List.mem_append]; exact Or.inl (Or.inl hmem)
    · simp only [List.length_append, List.length_map, her]
      change ws.length ≤ t + 1 at hwall₀
      omega
  · -- Tier 3: `specsBridge` (wall `≤ 2t`)
    let S₀ := evalPathCutPure D sp₀
    have hwall₀ : setCard S₀.wall ≤ 2 * t := specsBridge_pure_wall_bound D _ _ sp₀ hbridge₀
    obtain ⟨O₀, f₀, oList₀, hO_wall₀, hfp₀, hlower₀, _, hU_card₀, hO_eq₀, hO_mem₀, htight₀⟩ :=
      exit_positive_fibers_tight (S := S₀) hb_nat hleft₀ (fun y hp => hright₀ y (Or.inl hp))
    let U₀ : VertexSet n := fun x => ∃ z, O₀ z ∧ f₀ z = x
    obtain ⟨z_init, hz_init_O, _⟩ := hlower₀ x₀ hx₀
    have hz_init_mem : z_init ∈ oList₀ := by rw [hO_eq₀] at hz_init_O; exact hz_init_O
    have hO_min₀ : ∀ w, O₀ w → 0 < exitMinLvl S₀ U₀ w ∧
        ∃ y, U₀ y ∧ exitLevel S₀ w (exitMinLvl S₀ U₀ w) y := by
      intro w hw
      obtain ⟨hpos, hlev, _, _⟩ := htight₀ w hw
      exact ⟨hpos, f₀ w, ⟨w, hw, rfl⟩, hlev⟩
    have hcov₀ : ∀ w ∈ oList₀, Within G r.toNat c w ∧ dist G c w + (exitMinLvl S₀ U₀ w - 1) ≤ r.toNat := by
      intro w hw
      have hwO : O₀ w := by rw [hO_eq₀]; exact hw
      have := htight₀ w hwO
      simp only [Int.toNat_natCast] at this
      exact ⟨this.2.2.1, this.2.2.2⟩
    obtain ⟨c₁, r₁, z₁, hl₁, hsub₁, hupper₁, hcov₁, hz₁_mem, hz₁_eq, hnot_wall₁⟩ :=
      surrogate_shift S₀ O₀ U₀ oList₀ hO_eq₀ hO_wall₀ hO_min₀ ⟨z_init, hz_init_mem⟩
        c r.toNat hleft₀ hcov₀
    have hb₁ : Realizes (Ball G c₁ (r₁ : Int)) s :=
      ⟨fun y hy => hupper₁ y (hlower₀ y hy), fun y hy hhit => hb_nat.2 y hy (hsub₁ y hhit)⟩
    obtain ⟨pLo, pHi, heval_p, _, _, _, _, _, hend_switch, _⟩ := hmeta₀.exists_endpoints
    by_cases hend : D.bags pLo c₁ ∨ D.bags pHi c₁
    · obtain ⟨sp_b, hord_b, hl_b, hm_b, hS_b, hleft_b, hright_b⟩ := hend_switch c₁ hend
      let Sb := evalPathCutPure D sp_b
      have hwall_b : setCard Sb.wall ≤ t + 1 := specsBagSub_pure_wall_bound D _ _ sp_b hm_b
      have hal_le2 : sp_b.verts.length ≤ 2 := specsBagSub_r_le_two hm_b
      have hr_mem_b : sp_b.verts.length ∈ ([1, 2, 3] : List Nat) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl_b ⊢
        rcases hl_b with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      obtain ⟨Ob, fb, oList_b, hO_wall_b, hfp_b, hlower_b, hupper_b, hU_card_b, hO_eq_b, hO_mem_b, _⟩ :=
        exit_positive_fibers_tight (S := Sb) hb₁ hleft_b (fun y hp => hright_b y (Or.inl hp))
      obtain ⟨gb, hgn_b, hclose_b⟩ := exit_negatives Sb s base
      obtain ⟨zb, hzb_O, _⟩ := hlower_b x₀ hx₀
      apply supply_mode_A D ht base hb₁ hord_b hr_mem_b (Or.inr (Or.inl ⟨hm_b, hwall_b⟩)) hS_b
        hleft_b hright_b hO_wall_b hfp_b hlower_b hupper_b hU_card_b hO_eq_b hO_mem_b ⟨zb, hzb_O⟩
        hgn_b hclose_b
      let ws := elems Sb.wall
      let w₀ := ws.headD base
      have hzb_ws : zb ∈ ws := (mem_elems _ _).mpr (hO_wall_b zb hzb_O)
      have hw₀_mem : w₀ ∈ ws := by
        cases hws : ws with
        | nil => rw [hws] at hzb_ws; nomatch hzb_ws
        | cons wh _ => simp [w₀, hws]
      have her : (ws.erase w₀).length = ws.length - 1 := List.length_erase_of_mem hw₀_mem
      refine Nat.le_trans (card_cover _ (sp_b.verts ++ ws.map fb ++ (ws.erase w₀).map gb) fun y hy => ?_) ?_
      · rcases hy with (⟨z, hz, rfl⟩ | ⟨hmem, _⟩) | (⟨z, ⟨k, p', _, hit⟩, hne_z, rfl⟩ | ⟨hmem, _⟩)
        · simp only [List.mem_append, List.mem_map]
          exact Or.inl (Or.inr ⟨z, (mem_elems _ _).mpr (hO_wall_b z hz), rfl⟩)
        · simp only [List.mem_append]; exact Or.inl (Or.inl hmem)
        · simp only [List.mem_append, List.mem_map]
          exact Or.inr ⟨z, (List.mem_erase_of_ne hne_z).mpr ((mem_elems _ _).mpr hit.1), rfl⟩
        · simp only [List.mem_append]; exact Or.inl (Or.inl hmem)
      · simp only [List.length_append, List.length_map, her]
        change ws.length ≤ t + 1 at hwall_b
        omega
    · have hnwall₁ : ¬ S₀.wall c₁ := by
        intro hwc
        have hsub_w := pureBridgeCut_wall_sub D pLo pHi c₁ (heval_p ▸ hwc)
        rcases hsub_w with hlo_w | hhi_w
        · dsimp [safeAdhesion] at hlo_w
          split at hlo_w
          · exact hend (Or.inl hlo_w.1)
          · exact hlo_w
        · dsimp [safeAdhesion] at hhi_w
          split at hhi_w
          · exact hend (Or.inr hhi_w.1)
          · exact hhi_w
      obtain ⟨z₂, δ₂, hz₂_mem, hz₂_ne, hδ₂_le, hz₂_eq⟩ := hnot_wall₁ hnwall₁
      have habsorb : ∃ sp : PathCutSpec n t,
          sp.Ordered ∧
          sp.verts.length ∈ ([1, 2, 3] : List Nat) ∧
          sp ∈ specsBridge t sp.verts.length sp.verts ∧
          (∀ v ∈ sp.verts, supp s v) ∧
          evalPathCutPure D sp = S₀ ∧
          (sp.verts.length = 3 ∧ setCard S₀.wall = 2 * t ∧ (elems U₀).length = 2 * t →
            ∃ z_in ∈ sp.verts, U₀ z_in) := by
        by_cases hfull3 : sp₀.verts.length = 3 ∧ setCard S₀.wall = 2 * t ∧ (elems U₀).length = 2 * t
        · obtain ⟨hl3, hwf, huf⟩ := hfull3
          obtain ⟨sp', ho', hl3', hm', hS', heq', ⟨z_in, hzin_v, hzin_U⟩⟩ :=
            threeBridge_absorb_one_anchor D hne_bags ht hord₀ hbridge₀ hmeta₀ hsp_S₀ hl3 hwf
              hO_wall₀ rfl (fun w hw => Or.inl (hfp₀ w hw))
              (fun w hw => ⟨exitMinLvl S₀ U₀ w, (htight₀ w hw).2.1⟩) huf
          exact ⟨sp', ho', by rw [hl3']; simp, hm', hS', heq', fun _ => ⟨z_in, hzin_v, hzin_U⟩⟩
        · refine ⟨sp₀, hord₀, hr_mem₀, hbridge₀, hsp_S₀, rfl, fun hf => False.elim (hfull3 hf)⟩
      obtain ⟨sp, hord, hr_mem, hsp_br, hsp_S, hsp_eval, habs_prop⟩ := habsorb
      obtain ⟨g, hgn, hclose⟩ := exit_negatives (evalPathCutPure D sp) s base
      let ws := elems (evalPathCutPure D sp).wall
      let w₀ := ws.headD base
      let V'_A : VertexSet n := fun x => ∃ z, ExitNeeds (evalPathCutPure D sp) s z ∧ z ≠ w₀ ∧ g z = x
      have up : Subset U₀ s.pos := by rintro _ ⟨z, hz, rfl⟩; exact hfp₀ z hz
      have vn_A : Subset V'_A s.neg := by rintro _ ⟨z, hz, _, rfl⟩; exact hgn z hz
      let m_A : Sample n :=
        ⟨fun y => U₀ y ∨ y ∈ sp.verts ∧ s.pos y,
         fun y => V'_A y ∨ y ∈ sp.verts ∧ s.neg y,
         fun y ⟨hp, hn⟩ => s.disjoint y ⟨hp.elim (up y) And.right, hn.elim (vn_A y) And.right⟩⟩
      have hwall_sp : setCard (evalPathCutPure D sp).wall ≤ 2 * t := by rw [hsp_eval]; exact hwall₀
      have hleft_sp : (evalPathCutPure D sp).left c₁ := by rw [hsp_eval]; exact hl₁
      have hright_sp : Subset (supp s) (evalPathCutPure D sp).right := by rw [hsp_eval]; exact hright₀
      have hO_wall_sp : Subset O₀ (evalPathCutPure D sp).wall := by rw [hsp_eval]; exact hO_wall₀
      have hlower_sp : Subset s.pos (exitCore (evalPathCutPure D sp) O₀ U₀) := by rw [hsp_eval]; exact hlower₀
      have hupper_sp : Subset (exitCore (evalPathCutPure D sp) O₀ U₀) (Ball G c₁ (r₁ : Int)) := by
        rw [hsp_eval]; exact hupper₁
      have hU_card_sp : (elems U₀).length ≤ setCard (evalPathCutPure D sp).wall := by
        rw [hsp_eval]; exact hU_card₀
      have hO_mem_sp : oList₀ ∈ choices (exitHitFibers (evalPathCutPure D sp) U₀) := by
        rw [hsp_eval]; exact hO_mem₀
      by_cases hA_ok : sampleSize m_A ≤ 4 * t - 1
      · exact supply_mode_A D ht base hb₁ hord hr_mem
          (Or.inr (Or.inr ⟨hsp_br, hwall_sp⟩)) hsp_S
          hleft_sp hright_sp hO_wall_sp hfp₀ hlower_sp hupper_sp hU_card_sp hO_eq₀ hO_mem_sp
          ⟨z_init, hz_init_O⟩ hgn hclose hA_ok
      · have hA_ge : 4 * t ≤ sampleSize m_A := by omega
        let al := sp.verts
        have hal_nd : al.Nodup := nodup_path_verts hord
        have hal_len : al.length ≤ 3 := by
          change al.length ∈ [1, 2, 3] at hr_mem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_mem
          rcases hr_mem with h1 | h2 | h3 <;> omega
        let z₁' : Fin n := if δ₂ = 0 then (if z₁.val < z₂.val then z₁ else z₂) else z₁
        let z₂' : Fin n := if δ₂ = 0 then (if z₁.val < z₂.val then z₂ else z₁) else z₂
        have hz₁'_mem : z₁' ∈ oList₀ := by
          dsimp [z₁']
          by_cases hd0 : δ₂ = 0 <;> by_cases hlt : z₁.val < z₂.val <;>
            simp [hd0, hlt, hz₁_mem, hz₂_mem]
        have hz₂'_mem : z₂' ∈ oList₀ := by
          dsimp [z₂']
          by_cases hd0 : δ₂ = 0 <;> by_cases hlt : z₁.val < z₂.val <;>
            simp [hd0, hlt, hz₁_mem, hz₂_mem]
        have hz₁₂'_ne : z₁' ≠ z₂' := by
          dsimp [z₁', z₂']
          by_cases hd0 : δ₂ = 0
          · rw [if_pos hd0, if_pos hd0]
            by_cases hlt : z₁.val < z₂.val
            · rw [if_pos hlt, if_pos hlt]; exact hz₂_ne.symm
            · rw [if_neg hlt, if_neg hlt]; exact hz₂_ne
          · rw [if_neg hd0, if_neg hd0]; exact hz₂_ne.symm
        have hz₁'_eq : r₁ = dist G c₁ z₁' + (exitMinLvl (evalPathCutPure D sp) U₀ z₁' - 1) := by
          rw [hsp_eval]
          dsimp [z₁']
          by_cases hd0 : δ₂ = 0
          · rw [if_pos hd0]; subst hd0
            by_cases hlt : z₁.val < z₂.val
            · rw [if_pos hlt]; exact hz₁_eq
            · rw [if_neg hlt]; omega
          · rw [if_neg hd0]; exact hz₁_eq
        have hz₂'_eq : r₁ = dist G c₁ z₂' + (exitMinLvl (evalPathCutPure D sp) U₀ z₂' - 1) + δ₂ := by
          rw [hsp_eval]
          dsimp [z₂']
          by_cases hd0 : δ₂ = 0
          · rw [if_pos hd0]; subst hd0
            by_cases hlt : z₁.val < z₂.val
            · rw [if_pos hlt]; omega
            · rw [if_neg hlt]; omega
          · rw [if_neg hd0]; exact hz₂_eq
        have hz₁'_reach : Within G r₁ c₁ z₁' := (hcov₁ z₁' hz₁'_mem).1
        have hz₂'_reach : Within G r₁ c₁ z₂' := (hcov₁ z₂' hz₂'_mem).1
        have hpair_mem : (z₁', z₂', δ₂) ∈ buildSlackPairs oList₀ := by
          by_cases hd0 : δ₂ = 0
          · have heq_p : (z₁', z₂', δ₂) =
                (if z₁.val < z₂.val then (z₁, z₂, 0) else (z₂, z₁, 0)) := by
              dsimp [z₁', z₂']; rw [if_pos hd0, if_pos hd0, hd0]
              by_cases hlt : z₁.val < z₂.val <;> simp [hlt]
            rw [heq_p]
            exact mem_buildSlackPairs_zero hz₁_mem hz₂_mem hz₂_ne.symm
          · have hd1 : δ₂ = 1 := by omega
            have heq_p : (z₁', z₂', δ₂) = (z₁, z₂, 1) := by
              dsimp [z₁', z₂']; rw [if_neg hd0, if_neg hd0, hd1]
            rw [heq_p]
            exact mem_buildSlackPairs_one hz₁_mem hz₂_mem hz₂_ne.symm
        have hz_init_ws : z_init ∈ ws :=
          (mem_elems _ _).mpr (hO_wall_sp z_init hz_init_O)
        have hw₀_mem : w₀ ∈ ws := by
          cases hws : ws with
          | nil => rw [hws] at hz_init_ws; nomatch hz_init_ws
          | cons wh _ => simp [w₀, hws]
        have her_w₀ : (ws.erase w₀).length = ws.length - 1 := List.length_erase_of_mem hw₀_mem
        have hA_upper : sampleSize m_A ≤ al.length + (elems U₀).length + (ws.length - 1) := by
          have hc := card_cover (supp m_A) (al ++ elems U₀ ++ (ws.erase w₀).map g) fun y hy => by
            rcases hy with (hU | ⟨hmem, _⟩) | (⟨z, ⟨k, p', _, hit⟩, hne_z, rfl⟩ | ⟨hmem, _⟩)
            · simp only [List.mem_append]; exact Or.inl (Or.inr ((mem_elems U₀ y).mpr hU))
            · simp only [List.mem_append]; exact Or.inl (Or.inl hmem)
            · simp only [List.mem_append, List.mem_map]
              exact Or.inr ⟨z, (List.mem_erase_of_ne hne_z).mpr ((mem_elems _ _).mpr hit.1), rfl⟩
            · simp only [List.mem_append]; exact Or.inl (Or.inl hmem)
          simp only [List.length_append, List.length_map, her_w₀] at hc
          exact hc
        have hws_le_2t : ws.length ≤ 2 * t := hwall_sp
        have hU_le_ws : (elems U₀).length ≤ ws.length := hU_card_sp
        have hws_ge3 : 3 ≤ ws.length := by omega
        have hU_ge : 2 * t - 2 ≤ (elems U₀).length := by omega
        let wsRem := ws.filter (fun w => decide (w ≠ z₁' ∧ w ≠ z₂'))
        let wStar := wsRem.headD base
        have hwsRem_ne : ∃ w, w ∈ wsRem := by
          apply Classical.byContradiction
          intro hno
          have hsub2 : ws ⊆ [z₁', z₂'] := by
            intro w hw
            by_cases h1 : w = z₁'
            · simp [h1]
            · by_cases h2 : w = z₂'
              · simp [h2]
              · exfalso; exact hno ⟨w, List.mem_filter.mpr ⟨hw, decide_eq_true ⟨h1, h2⟩⟩⟩
          have hle2 := cover (nodup_elems (evalPathCutPure D sp).wall) hsub2
          change ws.length ≤ [z₁', z₂'].length at hle2
          simp only [List.length_cons, List.length_nil] at hle2
          omega
        obtain ⟨w_ex, hw_ex⟩ := hwsRem_ne
        have hwStar_in_rem : wStar ∈ wsRem := by
          cases hr : wsRem with
          | nil => rw [hr] at hw_ex; nomatch hw_ex
          | cons wh _ =>
            have : wStar = wh := by simp [wStar, hr]
            rw [this]; exact List.mem_cons_self
        have hwStar_props : wStar ∈ ws ∧ wStar ≠ z₁' ∧ wStar ≠ z₂' := by
          obtain ⟨h1, h2⟩ := List.mem_filter.mp hwStar_in_rem
          exact ⟨h1, decide_eq_true_eq.mp h2⟩
        have hw₀_in_triple : w₀ = z₁' ∨ w₀ = z₂' ∨ w₀ = wStar := by
          by_cases h1 : w₀ = z₁'
          · exact Or.inl h1
          · by_cases h2 : w₀ = z₂'
            · exact Or.inr (Or.inl h2)
            · right; right
              cases hws : ws with
              | nil => rw [hws] at hz_init_ws; nomatch hz_init_ws
              | cons wh wt =>
                have hw0_eq : w₀ = wh := by simp [w₀, hws]
                have hwh1 : wh ≠ z₁' := hw0_eq ▸ h1
                have hwh2 : wh ≠ z₂' := hw0_eq ▸ h2
                have hrem_eq : wsRem = wh :: wt.filter (fun w => decide (w ≠ z₁' ∧ w ≠ z₂')) := by
                  dsimp [wsRem]; rw [hws, List.filter_cons, if_pos (decide_eq_true ⟨hwh1, hwh2⟩)]
                dsimp [wStar]; rw [hrem_eq, hw0_eq]; rfl
        let wsKeep := ((ws.erase z₁').erase z₂').erase wStar
        have hz₁'_ws : z₁' ∈ ws :=
          (mem_elems _ _).mpr (hO_wall_sp z₁' (by rw [hO_eq₀]; exact hz₁'_mem))
        have hz₂'_ws : z₂' ∈ ws :=
          (mem_elems _ _).mpr (hO_wall_sp z₂' (by rw [hO_eq₀]; exact hz₂'_mem))
        have hz₂'_er1 : z₂' ∈ ws.erase z₁' :=
          (List.mem_erase_of_ne hz₁₂'_ne.symm).mpr hz₂'_ws
        have hwStar_er2 : wStar ∈ (ws.erase z₁').erase z₂' :=
          (List.mem_erase_of_ne hwStar_props.2.2).mpr
            ((List.mem_erase_of_ne hwStar_props.2.1).mpr hwStar_props.1)
        have hwsKeep_len : wsKeep.length = ws.length - 3 := by
          dsimp [wsKeep]
          rw [List.length_erase_of_mem hwStar_er2, List.length_erase_of_mem hz₂'_er1,
              List.length_erase_of_mem hz₁'_ws]
          omega
        let V'_B : VertexSet n :=
          fun x => ∃ z, ExitNeeds (evalPathCutPure D sp) s z ∧
            z ≠ z₁' ∧ z ≠ z₂' ∧ z ≠ wStar ∧ g z = x
        have vn_B : Subset V'_B s.neg := by rintro _ ⟨z, hz, _, _, _, rfl⟩; exact hgn z hz
        let m : Sample n :=
          ⟨fun y => U₀ y ∨ y ∈ al ∧ s.pos y,
           fun y => V'_B y ∨ y ∈ al ∧ s.neg y,
           fun y ⟨hp, hn⟩ => s.disjoint y ⟨hp.elim (up y) And.right, hn.elim (vn_B y) And.right⟩⟩
        have hret : Subsample s m :=
          ⟨fun y z => z.elim (up y) And.right, fun y z => z.elim (vn_B y) And.right⟩
        have hal_ne : ∃ v, v ∈ al := by
          cases h_al : al with
          | nil => have : al.length ∈ [1, 2, 3] := hr_mem; rw [h_al] at this; simp at this
          | cons v _ => exact ⟨v, List.mem_cons_self⟩
        obtain ⟨v_anc, hv_anc⟩ := hal_ne
        have hv_supp_m : supp m v_anc := by
          rcases hsp_S v_anc hv_anc with hp | hn
          · exact Or.inl (Or.inr ⟨hv_anc, hp⟩)
          · exact Or.inr (Or.inr ⟨hv_anc, hn⟩)
        have hmem_wsKeep : ∀ z, (evalPathCutPure D sp).wall z →
            z ≠ z₁' → z ≠ z₂' → z ≠ wStar → z ∈ wsKeep := by
          intro z hzw h1 h2 h3
          exact (List.mem_erase_of_ne h3).mpr ((List.mem_erase_of_ne h2).mpr
            ((List.mem_erase_of_ne h1).mpr ((mem_elems _ _).mpr hzw)))
        have hsz_supp : sampleSize m ≤ 4 * t - 1 := by
          by_cases hfull3 : al.length = 3 ∧ ws.length = 2 * t ∧ (elems U₀).length = 2 * t
          · obtain ⟨hl3, hwf, huf⟩ := hfull3
            have hwf0 : setCard S₀.wall = 2 * t := by
              rw [← hsp_eval]; exact hwf
            obtain ⟨z_in, hzin_al, hzin_U⟩ := habs_prop ⟨hl3, hwf0, huf⟩
            have her_al : (al.erase z_in).length = al.length - 1 := List.length_erase_of_mem hzin_al
            have hc := card_cover (supp m) ((al.erase z_in) ++ elems U₀ ++ wsKeep.map g) fun y hy => by
              rcases hy with (hU | ⟨hmem, _⟩) | (⟨z, ⟨k, p', _, hit⟩, h1, h2, h3, rfl⟩ | ⟨hmem, hneg_y⟩)
              · simp only [List.mem_append]; exact Or.inl (Or.inr ((mem_elems U₀ y).mpr hU))
              · by_cases hyz : y = z_in
                · subst hyz; simp only [List.mem_append]; exact Or.inl (Or.inr ((mem_elems U₀ y).mpr hzin_U))
                · simp only [List.mem_append]; exact Or.inl (Or.inl ((List.mem_erase_of_ne hyz).mpr hmem))
              · simp only [List.mem_append, List.mem_map]
                exact Or.inr ⟨z, hmem_wsKeep z hit.1 h1 h2 h3, rfl⟩
              · have hy_ne : y ≠ z_in := fun e =>
                  s.disjoint y ⟨e ▸ up z_in hzin_U, hneg_y⟩
                simp only [List.mem_append]; exact Or.inl (Or.inl ((List.mem_erase_of_ne hy_ne).mpr hmem))
            simp only [List.length_append, List.length_map, her_al, hwsKeep_len] at hc
            change setCard (supp m) ≤ 4 * t - 1; omega
          · have hc := card_cover (supp m) (al ++ elems U₀ ++ wsKeep.map g) fun y hy => by
              rcases hy with (hU | ⟨hmem, _⟩) | (⟨z, ⟨k, p', _, hit⟩, h1, h2, h3, rfl⟩ | ⟨hmem, _⟩)
              · simp only [List.mem_append]; exact Or.inl (Or.inr ((mem_elems U₀ y).mpr hU))
              · simp only [List.mem_append]; exact Or.inl (Or.inl hmem)
              · simp only [List.mem_append, List.mem_map]
                exact Or.inr ⟨z, hmem_wsKeep z hit.1 h1 h2 h3, rfl⟩
              · simp only [List.mem_append]; exact Or.inl (Or.inl hmem)
            simp only [List.length_append, List.length_map, hwsKeep_len] at hc
            change setCard (supp m) ≤ 4 * t - 1; omega
        let P := elems m.pos
        let N := elems m.neg
        have hsz_pos : P.length ≤ 2 * t + 3 := by
          have hc := cover (nodup_elems m.pos) (ys := al ++ elems U₀) fun y hy => by
            rcases (mem_elems m.pos y).mp hy with hU | ⟨hmem, _⟩
            · exact List.mem_append.mpr (Or.inr ((mem_elems U₀ y).mpr hU))
            · exact List.mem_append.mpr (Or.inl hmem)
          simp only [List.length_append] at hc
          dsimp [P]; omega
        have hsz_neg : N.length ≤ 2 * t + 2 := by
          have hc := cover (nodup_elems m.neg) (ys := al ++ wsKeep.map g) fun y hy => by
            rcases (mem_elems m.neg y).mp hy with ⟨z, ⟨k, p', _, hit⟩, h1, h2, h3, rfl⟩ | ⟨hmem, _⟩
            · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
                ⟨z, hmem_wsKeep z hit.1 h1 h2 h3, rfl⟩))
            · exact List.mem_append.mpr (Or.inl hmem)
          simp only [List.length_append, List.length_map, hwsKeep_len] at hc
          dsimp [N]; omega
        have hsz_tot : P.length + N.length ≤ 4 * t - 1 := by
          have hnd_pn : (P ++ N).Nodup :=
            nodup_append_disj_local (nodup_elems m.pos) (nodup_elems m.neg) fun v hp hn =>
              m.disjoint v ⟨(mem_elems m.pos v).mp hp, (mem_elems m.neg v).mp hn⟩
          have hsub_pn : P ++ N ⊆ elems (supp m) := by
            intro v hv
            rcases List.mem_append.mp hv with hp | hn
            · exact (mem_elems _ _).mpr (Or.inl ((mem_elems _ _).mp hp))
            · exact (mem_elems _ _).mpr (Or.inr ((mem_elems _ _).mp hn))
          have hcov := cover hnd_pn hsub_pn
          rw [List.length_append] at hcov
          change (elems (supp m)).length ≤ 4 * t - 1 at hsz_supp
          omega
        have htot_ge : 4 * t - 2 ≤ P.length + N.length := by
          let extra2 : List (Fin n) :=
            if w₀ = z₁' then [g z₂', g wStar]
            else if w₀ = z₂' then [g z₁', g wStar]
            else [g z₁', g z₂']
          have hextra_len : extra2.length = 2 := by
            dsimp [extra2]
            by_cases h1 : w₀ = z₁'
            · rw [if_pos h1]; rfl
            · rw [if_neg h1]
              by_cases h2 : w₀ = z₂'
              · rw [if_pos h2]; rfl
              · rw [if_neg h2]; rfl
          have hcA := card_cover (supp m_A) (P ++ N ++ extra2) fun y hy => by
            rcases hy with hp | (⟨z, hzN, hzne0, rfl⟩ | ⟨hmem, hny⟩)
            · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl ((mem_elems m.pos y).mpr hp))))
            · by_cases h1 : z = z₁'
              · have hw0_ne : w₀ ≠ z₁' := fun e => hzne0 (h1.trans e.symm)
                rw [h1]
                exact List.mem_append.mpr (Or.inr (by
                  dsimp [extra2]; rw [if_neg hw0_ne]
                  by_cases h2' : w₀ = z₂' <;> simp [h2']))
              · by_cases h2 : z = z₂'
                · have hw0_ne : w₀ ≠ z₂' := fun e => hzne0 (h2.trans e.symm)
                  rw [h2]
                  exact List.mem_append.mpr (Or.inr (by
                    dsimp [extra2]
                    by_cases he1 : w₀ = z₁'
                    · rw [if_pos he1]; simp
                    · rw [if_neg he1, if_neg hw0_ne]; simp))
                · by_cases h3 : z = wStar
                  · rw [h3]
                    rcases hw₀_in_triple with he1 | he2 | he3
                    · exact List.mem_append.mpr (Or.inr (by dsimp [extra2]; rw [if_pos he1]; simp))
                    · exact List.mem_append.mpr (Or.inr (by
                        dsimp [extra2]
                        have hne1 : w₀ ≠ z₁' := he2 ▸ hz₁₂'_ne.symm
                        rw [if_neg hne1, if_pos he2]; simp))
                    · exact False.elim (hzne0 (h3.trans he3.symm))
                  · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
                      ((mem_elems m.neg (g z)).mpr (Or.inl ⟨z, hzN, h1, h2, h3, rfl⟩)))))
            · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
                ((mem_elems m.neg y).mpr (Or.inr ⟨hmem, hny⟩)))))
          simp only [List.length_append, hextra_len] at hcA
          change 4 * t ≤ setCard (supp m_A) at hA_ge
          dsimp [P, N] at hcA ⊢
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
            nodup_append_disj_local ((nodup_elems m.pos).filter _) ((nodup_elems m.neg).filter _) fun v hp hn =>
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
        let outSub := posSub.filter (fun v => decide (¬ U₀ v))
        let uList := P.filter (fun v => decide (v ∉ outSub))
        have huList_iff : ∀ v, v ∈ uList ↔ U₀ v := by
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
        have hU_fun_eq : (fun v => v ∈ uList) = U₀ := funext fun v => propext (huList_iff v)
        have hout_nd : outSub.Nodup := ((nodup_elems m.pos).filter _).filter _
        have hout_subP : outSub ⊆ P := fun v hv =>
          (List.mem_filter.mp (List.mem_filter.mp hv).1).1
        have huList_len : uList.length = P.length - outSub.length :=
          filter_compl_length (nodup_elems m.pos) hout_nd hout_subP
        have helemsU_eq : elems U₀ = uList := by
          have hP_in : IncListFinLocal P := incListFinLocal_filter _ (incListFinLocal_finRange n)
          apply incListFinLocal_eq_of_mem_iff
            (incListFinLocal_filter _ (incListFinLocal_finRange n))
            (incListFinLocal_filter _ hP_in)
          intro v; change v ∈ elems U₀ ↔ v ∈ uList; rw [mem_elems, huList_iff]
        have hneg_B : N.length - (al.length - posSub.length) + 3 ≤ 2 * t := by
          have hneg_len_eq : al.length - posSub.length = negSub.length := by omega
          rw [hneg_len_eq]
          have hcovN := cover (nodup_elems m.neg) (ys := negSub ++ wsKeep.map g) fun y hy => by
            by_cases hy_al : y ∈ al
            · exact List.mem_append.mpr (Or.inl (by simp [negSub, N, hy, hy_al]))
            · rcases (mem_elems m.neg y).mp hy with ⟨z, ⟨k, p', _, hit⟩, h1, h2, h3, rfl⟩ | ⟨hmem, _⟩
              · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
                  ⟨z, hmem_wsKeep z hit.1 h1 h2 h3, rfl⟩))
              · exact False.elim (hy_al hmem)
          simp only [List.length_append, List.length_map, hwsKeep_len] at hcovN
          dsimp [N]; omega
        let cfg : CfgSub4t n t := CfgSub4t.modeB sp uList oList₀ z₁' z₂' δ₂
        have hmem_bucketB :
            cfg ∈ buildBucketModeB (t := t) al.length posSub.length P N posSub
              (specsBridge t al.length al) (evalPathCutPure D) := by
          unfold buildBucketModeB
          rw [if_pos ⟨htot_ge, hneg_B⟩, List.mem_flatMap]
          refine ⟨sp, hsp_br, ?_⟩
          rw [List.mem_flatMap]
          have hout_le : outSub.length ≤ posSub.length :=
            cover hout_nd (ys := posSub) (fun v hv => (List.mem_filter.mp hv).1)
          refine ⟨outSub.length, List.mem_range.mpr (by omega), ?_⟩
          have hu_bounds : 2 ≤ P.length - outSub.length ∧
              2 * t - 2 ≤ P.length - outSub.length ∧ P.length - outSub.length ≤ 2 * t := by
            rw [← huList_len, ← helemsU_eq]
            exact ⟨by omega, hU_ge, Nat.le_trans hU_le_ws hws_le_2t⟩
          rw [if_pos hu_bounds, List.mem_flatMap]
          refine ⟨outSub, filter_mem_sublistsLen _ posSub, ?_⟩
          rw [List.mem_flatMap]
          refine ⟨oList₀, ?_, ?_⟩
          · change oList₀ ∈ choices (exitHitFibers (evalPathCutPure D sp) (fun v => v ∈ uList))
            rw [hU_fun_eq]; exact hO_mem_sp
          · rw [List.mem_map]
            exact ⟨(z₁', z₂', δ₂), hpair_mem, rfl⟩
        have hcfg_mem : cfg ∈ buildCandsSub4t D m := by
          unfold buildCandsSub4t
          rw [List.mem_flatMap]; refine ⟨al.length, hr_mem, ?_⟩
          rw [List.mem_flatMap]; refine ⟨posSub.length, List.mem_range.mpr (by omega), ?_⟩
          rw [List.mem_flatMap]; refine ⟨posSub, filter_mem_sublistsLen _ P, ?_⟩
          rw [List.mem_flatMap]
          have hneg_eq : al.length - posSub.length = negSub.length := by omega
          refine ⟨negSub, hneg_eq ▸ filter_mem_sublistsLen _ N, ?_⟩
          dsimp only
          rw [hcanon_eq, List.mem_append]
          exact Or.inr hmem_bucketB
        have hO_fun_eq : (fun z => z ∈ oList₀) = O₀ := hO_eq₀.symm
        have htight₁_c₁ : ExitTightSlack (evalPathCutPure D sp) (fun y => y ∈ uList) z₁' 0 c₁ r₁ := by
          rw [hU_fun_eq]
          intro i hi
          have hd := (dist_spec ⟨i, hi⟩).2 i hi
          omega
        have htight₂_c₁ : ExitTightSlack (evalPathCutPure D sp) (fun y => y ∈ uList) z₂' δ₂ c₁ r₁ := by
          rw [hU_fun_eq]
          intro i hi
          have hd := (dist_spec ⟨i, hi⟩).2 i hi
          omega
        have hval₁ : ValidCfgBall D m cfg c₁ r₁ :=
          ⟨hleft_sp,
           by simpa only [hO_fun_eq, hU_fun_eq] using hupper_sp,
           fun y hz => hb₁.2 y (hret.2 y hz),
           htight₁_c₁, htight₂_c₁⟩
        obtain ⟨sc_min, ⟨c_min, r_min, hval_min, hsc_eq⟩, hmin_all⟩ :=
          nat_least (p := fun sc => ∃ c'' r'', ValidCfgBall D m cfg c'' r'' ∧
            excess1 G (cfgWStar D base cfg) c'' r'' = sc) ⟨_, c₁, r₁, hval₁, rfl⟩
        let orig : OriginSub4t D base :=
          ⟨m, cfg, hcfg_mem, hsz_pos, hsz_neg, hsz_tot, c_min, r_min, hval_min,
           fun c'' r'' hv => hsc_eq ▸ hmin_all _ ⟨c'', r'', hv, rfl⟩⟩
        refine ⟨orig, ⟨v_anc, hv_supp_m⟩, hret, hsz_supp,
                by dsimp only [msgFn]; exact Nat.le_of_eq (encodeIdx_length _ _ _), ?_⟩
        intro orig' heq_msg
        obtain ⟨heq_m, heq_bits⟩ := Prod.mk.inj heq_msg
        change orig'.small = m at heq_m
        cases orig' with
        | mk small' cfg' mem' szp' szn' szt' c' r' val' min' =>
          dsimp [msgFn, orig] at heq_m heq_bits
          subst heq_m
          have hlen_cands : (buildCandsSub4t D m).length ≤ 2 ^ b := by
            have l1 := buildCandsSub4t_length_le D m
            have l2 := stateBoundSub4t_le_maxStates t hsz_pos hsz_neg hsz_tot
            exact Nat.le_trans (Nat.le_trans l1 l2) (le_two_pow_ceilLog2 _)
          have hcfg_eq : cfg' = cfg := encodeIdx_inj hlen_cands mem' hcfg_mem heq_bits
          subst hcfg_eq
          dsimp only
          have hexc_le : excess1 G wStar c' r' ≤ excess1 G wStar c₁ r₁ := min' c₁ r₁ hval₁
          obtain ⟨hl', hinner', havoid', ht₁', ht₂'⟩ := val'
          rw [hO_fun_eq, hU_fun_eq] at hinner'
          rw [hU_fun_eq] at ht₁' ht₂'
          refine ⟨fun y hy => hinner' y (hlower_sp y hy),
                  excludes_exit_two_slack_and_min_excess hb₁.2 hz₁'_reach hz₁'_eq hz₂'_reach hz₂'_eq
                    hl' (fun y hz => hright_sp y (Or.inr hz))
                    ht₁' ht₂' hexc_le ?_ havoid'⟩
          intro w k y hw1 hw2 hw3 hy hit
          exact ⟨g w, Or.inl ⟨w, ⟨k, y, hy, hit⟩, hw1, hw2, hw3, rfl⟩, hclose w k y hy hit⟩

/-- Bit budget across all `t ≥ 1` (`1` bit for `t = 1` via `Forest1.width_one`, and
    `ceilLog2 (maxStatesSub4t t)` for `t ≥ 2`). -/
noncomputable def bitBudgetSub4t (t : Nat) : Nat :=
  if t ≤ 1 then 1 else ceilLog2 (maxStatesSub4t t)

private def properCompression_mono {n k₁ b₁ k₂ b₂ : Nat} {G : Graph n}
    (hk : k₁ ≤ k₂) (hb : b₁ ≤ b₂) (C : ProperCompression n G k₁ b₁) :
    ProperCompression n G k₂ b₂ :=
  match C with
  | ⟨comp, recn, hret, hpts, hbits, hcor, hprop⟩ =>
    ⟨comp, recn, hret,
     fun s h => Nat.le_trans (hpts s h) hk,
     fun s h => Nat.le_trans (hbits s h) hb,
     hcor, hprop⟩

/-- Unconditional strict sub-`4t` proper point-budget theorem for **every `t ≥ 1`**:
    retains at most `4t - 1 < 4t` sample points on any graph of treewidth at most `t`. -/
theorem proper_point_budget_sub_4t {n t : Nat} (ht : 1 ≤ t) (base : Fin n)
    (G : Graph n) (tw : TreewidthAtMost G t) :
    Nonempty (ProperCompression n G (4 * t - 1) (bitBudgetSub4t t)) := by
  by_cases ht1 : t = 1
  · subst ht1
    obtain ⟨C⟩ := width_one base tw
    exact ⟨properCompression_mono (by decide : 2 ≤ 4 * 1 - 1) (by simp [bitBudgetSub4t]) C⟩
  · have ht2 : 2 ≤ t := by omega
    obtain ⟨C⟩ := proper_point_budget_4t_minus_1_ge_2 ht2 base G tw
    have hb_eq : bitBudgetSub4t t = ceilLog2 (maxStatesSub4t t) := by
      dsimp [bitBudgetSub4t]; rw [if_neg (by omega)]
    rw [hb_eq]
    exact ⟨C⟩

end Sub4tCountingAndProperScheme

section ThresholdsAndAsymptoticBounds

private theorem chkSub4t_2 : checkStatesSub4t2D 2 (2 ^ 12) = true := by decide
private theorem chkSub4t_3 : checkStatesSub4t2D 3 (2 ^ 16) = true := by decide
private theorem chkSub4t_4 : checkStatesSub4t2D 4 (2 ^ 18) = true := by decide
private theorem chkSub4t_5 : checkStatesSub4t2D 5 (2 ^ 20) = true := by decide
private theorem chkSub4t_6 : checkStatesSub4t2D 6 (2 ^ 21) = true := by decide
private theorem chkSub4t_7 : checkStatesSub4t2D 7 (2 ^ 22) = true := by decide
private theorem chkSub4t_8 : checkStatesSub4t2D 8 (2 ^ 23) = true := by decide
private theorem chkSub4t_9 : checkStatesSub4t2D 9 (2 ^ 24) = true := by decide
private theorem chkSub4t_10 : checkStatesSub4t2D 10 (2 ^ 25) = true := by decide

/-- `6(t + 1)` proper graph ball sample compression for every `t ≥ 8` (and `t ∈ {0, 1}`),
    lowering the `K = 6` proper crossover from Round 2's `t ≥ 11` down to **`t ≥ 8`**. -/
theorem proper_compression_6_ge_8 (n t : Nat) (hn : 1 ≤ n) (ht : 8 ≤ t)
    (G : Graph n) (tw : TreewidthAtMost G t) : HasProperCompression G (6 * (t + 1)) := by
  let base : Fin n := ⟨0, hn⟩
  match t with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => omega
  | 8 =>
    have hb : ceilLog2 (maxStatesSub4t 8) ≤ 23 :=
      ceilLog2_le (maxStatesSub4t_le_of_check2D (by decide) chkSub4t_8)
    exact ⟨31, ceilLog2 (maxStatesSub4t 8), by omega,
           proper_point_budget_4t_minus_1_ge_2 (by decide) base G tw⟩
  | 9 =>
    have hb : ceilLog2 (maxStatesSub4t 9) ≤ 24 :=
      ceilLog2_le (maxStatesSub4t_le_of_check2D (by decide) chkSub4t_9)
    exact ⟨35, ceilLog2 (maxStatesSub4t 9), by omega,
           proper_point_budget_4t_minus_1_ge_2 (by decide) base G tw⟩
  | 10 =>
    have hb : ceilLog2 (maxStatesSub4t 10) ≤ 25 :=
      ceilLog2_le (maxStatesSub4t_le_of_check2D (by decide) chkSub4t_10)
    exact ⟨39, ceilLog2 (maxStatesSub4t 10), by omega,
           proper_point_budget_4t_minus_1_ge_2 (by decide) base G tw⟩
  | d + 11 =>
    exact proper_compression_6_ge_11 n (d + 11) hn (by omega) G tw

/-- Uniform `6t + 9` (`= 6(t + 1) + 3`) proper graph ball sample compression across **all `t ≥ 0`**,
    strictly improving upon `7(t + 1)` for every `t ≥ 3`. -/
theorem proper_compression_6t_plus_9 (n t : Nat) (hn : 1 ≤ n)
    (G : Graph n) (tw : TreewidthAtMost G t) : HasProperCompression G (6 * t + 9) := by
  let base : Fin n := ⟨0, hn⟩
  match t with
  | 0 =>
    obtain ⟨C⟩ := width_zero base tw
    exact ⟨1, 0, by decide, ⟨C⟩⟩
  | 1 =>
    obtain ⟨C⟩ := width_one base tw
    exact ⟨2, 1, by decide, ⟨C⟩⟩
  | 2 =>
    have hb : ceilLog2 (maxStatesSub4t 2) ≤ 12 :=
      ceilLog2_le (maxStatesSub4t_le_of_check2D (by decide) chkSub4t_2)
    exact ⟨7, ceilLog2 (maxStatesSub4t 2), by omega,
           proper_point_budget_4t_minus_1_ge_2 (by decide) base G tw⟩
  | 3 =>
    have hb : ceilLog2 (maxStatesSub4t 3) ≤ 16 :=
      ceilLog2_le (maxStatesSub4t_le_of_check2D (by decide) chkSub4t_3)
    exact ⟨11, ceilLog2 (maxStatesSub4t 3), by omega,
           proper_point_budget_4t_minus_1_ge_2 (by decide) base G tw⟩
  | 4 =>
    have hb : ceilLog2 (maxStatesSub4t 4) ≤ 18 :=
      ceilLog2_le (maxStatesSub4t_le_of_check2D (by decide) chkSub4t_4)
    exact ⟨15, ceilLog2 (maxStatesSub4t 4), by omega,
           proper_point_budget_4t_minus_1_ge_2 (by decide) base G tw⟩
  | 5 =>
    have hb : ceilLog2 (maxStatesSub4t 5) ≤ 20 :=
      ceilLog2_le (maxStatesSub4t_le_of_check2D (by decide) chkSub4t_5)
    exact ⟨19, ceilLog2 (maxStatesSub4t 5), by omega,
           proper_point_budget_4t_minus_1_ge_2 (by decide) base G tw⟩
  | 6 =>
    have hb : ceilLog2 (maxStatesSub4t 6) ≤ 21 :=
      ceilLog2_le (maxStatesSub4t_le_of_check2D (by decide) chkSub4t_6)
    exact ⟨23, ceilLog2 (maxStatesSub4t 6), by omega,
           proper_point_budget_4t_minus_1_ge_2 (by decide) base G tw⟩
  | 7 =>
    have hb : ceilLog2 (maxStatesSub4t 7) ≤ 22 :=
      ceilLog2_le (maxStatesSub4t_le_of_check2D (by decide) chkSub4t_7)
    exact ⟨27, ceilLog2 (maxStatesSub4t 7), by omega,
           proper_point_budget_4t_minus_1_ge_2 (by decide) base G tw⟩
  | d + 8 =>
    obtain ⟨k, b, hle, hne⟩ := proper_compression_6_ge_8 n (d + 8) hn (by omega) G tw
    exact ⟨k, b, by omega, hne⟩

private theorem slackPairsCount_le_two_sq : ∀ u : Nat, slackPairsCount u ≤ 2 * (u * u)
  | 0 => by decide
  | k + 1 => by
    have ih := slackPairsCount_le_two_sq k
    dsimp [slackPairsCount]
    have hsq : 2 * ((k + 1) * (k + 1)) = 2 * (k * k) + 4 * k + 2 := by
      simp [Nat.mul_add, Nat.add_mul]; omega
    omega

def sub4tPoly (t : Nat) : Nat :=
  let m := 2 * t + 4
  12 * ((m * m * m) * ((40 * t + 80) + 64 * (t * t)))

def sub4tCap (t : Nat) : Nat := sub4tPoly t * maxProd (2 * t)

private theorem fastInnerJ_le_8_maxProd (cap p rPos : Nat) (hr : rPos ≤ 3) :
    fastInnerJ cap p rPos ≤ 8 * maxProd cap := by
  have hterm : ∀ jOut < rPos + 1,
      (if p - jOut ≤ cap then fastBinom rPos jOut * fastBalProd cap (p - jOut) else 0) ≤
      fastBinom rPos jOut * maxProd cap := by
    intro jOut _
    split
    · rw [← balProd_eq_fastBalProd]
      exact Nat.mul_le_mul_left _ (balProd_le_maxProd _ cap)
    · exact Nat.zero_le _
  have hsum := sumUpTo_le_sumUpTo (rPos + 1) _
    (fun jOut => fastBinom rPos jOut * maxProd cap) hterm
  dsimp [fastInnerJ]
  refine Nat.le_trans hsum ?_
  match rPos with
  | 0 =>
    have e0 : fastBinom 0 0 = 1 := rfl
    simp only [sumUpTo, e0]; omega
  | 1 =>
    have e0 : fastBinom 1 0 = 1 := rfl
    have e1 : fastBinom 1 1 = 1 := rfl
    simp only [sumUpTo, e0, e1]; omega
  | 2 =>
    have e0 : fastBinom 2 0 = 1 := rfl
    have e1 : fastBinom 2 1 = 2 := rfl
    have e2 : fastBinom 2 2 = 1 := rfl
    simp only [sumUpTo, e0, e1, e2]; omega
  | 3 =>
    have e0 : fastBinom 3 0 = 1 := rfl
    have e1 : fastBinom 3 1 = 3 := rfl
    have e2 : fastBinom 3 2 = 3 := rfl
    have e3 : fastBinom 3 3 = 1 := rfl
    simp only [sumUpTo, e0, e1, e2, e3]; omega
  | _ + 4 => omega

private theorem two_sq_le_eight_tt {u t : Nat} (hu : u ≤ 2 * t) :
    2 * (u * u) ≤ 8 * (t * t) := by
  have h1 : u * u ≤ (2 * t) * (2 * t) := Nat.mul_le_mul hu hu
  have h2 : 2 * ((2 * t) * (2 * t)) = 8 * (t * t) := by
    calc
      2 * ((2 * t) * (2 * t)) = (2 * (2 * t)) * (2 * t) := (Nat.mul_assoc 2 (2 * t) (2 * t)).symm
      _ = ((2 * 2) * t) * (2 * t) := by rw [← Nat.mul_assoc 2 2 t]
      _ = (4 * t) * (2 * t) := rfl
      _ = ((4 * t) * 2) * t := (Nat.mul_assoc (4 * t) 2 t).symm
      _ = ((4 * 2) * t) * t := by rw [Nat.mul_assoc 4 t 2, Nat.mul_comm t 2, ← Nat.mul_assoc 4 2 t]
      _ = 8 * (t * t) := Nat.mul_assoc 8 t t
  rw [← h2]
  exact Nat.mul_le_mul_left 2 h1

private theorem innerJModeB_le_coeff (t p rPos : Nat) :
    (rPos ≤ 2 → innerJModeB t p rPos ≤ (32 * (t * t)) * maxProd (2 * t)) ∧
    (rPos ≤ 3 → innerJModeB t p rPos ≤ (64 * (t * t)) * maxProd (2 * t)) := by
  let M := maxProd (2 * t)
  have hterm : ∀ jOut < rPos + 1,
      (let u := p - jOut
       if 2 ≤ u ∧ 2 * t - 2 ≤ u ∧ u ≤ 2 * t then
         fastBinom rPos jOut * (slackPairsCount u * fastBalProd (2 * t) u)
       else 0) ≤
      fastBinom rPos jOut * ((8 * (t * t)) * M) := by
    intro jOut _
    dsimp only; split
    next h =>
      rw [← balProd_eq_fastBalProd]
      apply Nat.mul_le_mul_left
      have hs1 := slackPairsCount_le_two_sq (p - jOut)
      have hs2 := two_sq_le_eight_tt h.2.2
      exact Nat.mul_le_mul (Nat.le_trans hs1 hs2) (balProd_le_maxProd _ (2 * t))
    next => exact Nat.zero_le _
  have hsum := sumUpTo_le_sumUpTo (rPos + 1) _
    (fun jOut => fastBinom rPos jOut * ((8 * (t * t)) * M)) hterm
  have h8 : ∀ c : Nat, c * ((8 * (t * t)) * M) = (c * (8 * (t * t))) * M :=
    fun c => (Nat.mul_assoc _ _ _).symm
  constructor
  · intro hr2
    dsimp [innerJModeB]
    refine Nat.le_trans hsum ?_
    match rPos with
    | 0 =>
      have e0 : fastBinom 0 0 = 1 := rfl
      simp only [sumUpTo, e0, Nat.zero_add, Nat.one_mul]
      exact Nat.mul_le_mul_right M (by omega)
    | 1 =>
      have e0 : fastBinom 1 0 = 1 := rfl
      have e1 : fastBinom 1 1 = 1 := rfl
      simp only [sumUpTo, e0, e1, Nat.zero_add, Nat.one_mul]
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right M (by omega)
    | 2 =>
      have e0 : fastBinom 2 0 = 1 := rfl
      have e1 : fastBinom 2 1 = 2 := rfl
      have e2 : fastBinom 2 2 = 1 := rfl
      simp only [sumUpTo, e0, e1, e2, Nat.zero_add, Nat.one_mul, h8]
      rw [← Nat.add_mul, ← Nat.add_mul]
      exact Nat.mul_le_mul_right M (by omega)
    | _ + 3 => omega
  · intro hr3
    dsimp [innerJModeB]
    refine Nat.le_trans hsum ?_
    match rPos with
    | 0 =>
      have e0 : fastBinom 0 0 = 1 := rfl
      simp only [sumUpTo, e0, Nat.zero_add, Nat.one_mul]
      exact Nat.mul_le_mul_right M (by omega)
    | 1 =>
      have e0 : fastBinom 1 0 = 1 := rfl
      have e1 : fastBinom 1 1 = 1 := rfl
      simp only [sumUpTo, e0, e1, Nat.zero_add, Nat.one_mul]
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right M (by omega)
    | 2 =>
      have e0 : fastBinom 2 0 = 1 := rfl
      have e1 : fastBinom 2 1 = 2 := rfl
      have e2 : fastBinom 2 2 = 1 := rfl
      simp only [sumUpTo, e0, e1, e2, Nat.zero_add, Nat.one_mul, h8]
      rw [← Nat.add_mul, ← Nat.add_mul]
      exact Nat.mul_le_mul_right M (by omega)
    | 3 =>
      have e0 : fastBinom 3 0 = 1 := rfl
      have e1 : fastBinom 3 1 = 3 := rfl
      have e2 : fastBinom 3 2 = 3 := rfl
      have e3 : fastBinom 3 3 = 1 := rfl
      simp only [sumUpTo, e0, e1, e2, e3, Nat.zero_add, Nat.one_mul, h8]
      rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
      exact Nat.mul_le_mul_right M (by omega)
    | _ + 4 => omega

theorem maxStatesSub4t_le_sub4tCap (t : Nat) (ht : 1 ≤ t) :
    maxStatesSub4t t ≤ sub4tCap t := by
  let M := maxProd (2 * t)
  let m := 2 * t + 4
  let C := m * m * m
  let K := C * ((40 * t + 80) + 64 * (t * t))
  have hcap_pos : 1 ≤ sub4tCap t := by
    dsimp [sub4tCap, sub4tPoly]
    have hc_pos : 0 < (2 * t + 4) * (2 * t + 4) * (2 * t + 4) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hlin_pos : 0 < 12 * (((2 * t + 4) * (2 * t + 4) * (2 * t + 4)) * ((40 * t + 80) + 64 * (t * t))) :=
      Nat.mul_pos (by decide) (Nat.mul_pos hc_pos (by omega))
    exact Nat.mul_pos hlin_pos (maxProd_pos (2 * t))
  dsimp [maxStatesSub4t]
  apply maxUpTo_le (2 * t + 4) _ (sub4tCap t) 1 hcap_pos
  intro p hp
  apply maxUpTo_le (2 * t + 3) _ (sub4tCap t) 1 hcap_pos
  intro neg hneg
  by_cases hsum : p + neg ≤ 4 * t - 1
  · simp only [hsum, ↓reduceIte]
    have bound_r : ∀ r : Nat, 1 ≤ r → r ≤ 3 →
        stateBoundRSub4t t r p neg ≤ (4 * K) * M := by
      intro r hr1 hr3
      dsimp [stateBoundRSub4t]
      have hterm : ∀ rPos < r + 1,
          fastBinom p rPos * (fastBinom neg (r - rPos) *
            (bucketBoundModeA t (mTrimPath t) r rPos p neg +
             bucketBoundModeA (t + 1) mBagSub r rPos p neg +
             bucketBoundModeA (2 * t) mBridgePath r rPos p neg +
             bucketBoundModeB t r rPos p neg)) ≤ K * M := by
        intro rPos hrp
        have hrPos_le3 : rPos ≤ 3 := by omega
        have hrNeg_le3 : r - rPos ≤ 3 := by omega
        have hways : fastBinom p rPos * fastBinom neg (r - rPos) ≤ C := by
          have hp_m : p ≤ 2 * t + 3 := by omega
          have hn_m : neg ≤ 2 * t + 3 := by omega
          have b_le : ∀ x s, x ≤ 2 * t + 3 → s ≤ 3 →
              (s = 0 → fastBinom x s ≤ 1) ∧
              (s = 1 → fastBinom x s ≤ m) ∧
              (s = 2 → fastBinom x s ≤ m * m) ∧
              (s = 3 → fastBinom x s ≤ m * m * m) := by
            intro x s hx _
            refine ⟨fun hs => by subst hs; simp [fastBinom_zero_right],
                    fun hs => by subst hs; simp [fastBinom_one_right]; dsimp [m]; omega,
                    fun hs => by
                      subst hs
                      have c2 := two_mul_fastBinom_two x
                      have hx2 : x * x ≤ m * m := Nat.mul_le_mul (by dsimp [m]; omega) (by dsimp [m]; omega)
                      omega,
                    fun hs => by
                      subst hs
                      have c3 := six_mul_fastBinom_three x
                      have hx3 : x * x * x ≤ m * m * m :=
                        Nat.mul_le_mul (Nat.mul_le_mul (by dsimp [m]; omega) (by dsimp [m]; omega))
                          (by dsimp [m]; omega)
                      omega⟩
          have bp := b_le p rPos hp_m hrPos_le3
          have bn := b_le neg (r - rPos) hn_m hrNeg_le3
          have hm1 : 1 ≤ m := by dsimp [m]; omega
          match r, rPos with
          | 1, 0 =>
            have l1 := bp.1 rfl; have l2 := bn.2.1 rfl
            calc fastBinom p 0 * fastBinom neg 1 ≤ 1 * m := Nat.mul_le_mul l1 l2
              _ = m * 1 * 1 := by simp
              _ ≤ C := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl _) hm1) hm1
          | 1, 1 =>
            have l1 := bp.2.1 rfl; have l2 := bn.1 rfl
            calc fastBinom p 1 * fastBinom neg 0 ≤ m * 1 := Nat.mul_le_mul l1 l2
              _ = m * 1 * 1 := by simp
              _ ≤ C := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl _) hm1) hm1
          | 2, 0 =>
            have l1 := bp.1 rfl; have l2 := bn.2.2.1 rfl
            calc fastBinom p 0 * fastBinom neg 2 ≤ 1 * (m * m) := Nat.mul_le_mul l1 l2
              _ = m * m * 1 := by simp
              _ ≤ C := Nat.mul_le_mul (Nat.le_refl _) hm1
          | 2, 1 =>
            have l1 := bp.2.1 rfl; have l2 := bn.2.1 rfl
            calc fastBinom p 1 * fastBinom neg 1 ≤ m * m := Nat.mul_le_mul l1 l2
              _ = m * m * 1 := by simp
              _ ≤ C := Nat.mul_le_mul (Nat.le_refl _) hm1
          | 2, 2 =>
            have l1 := bp.2.2.1 rfl; have l2 := bn.1 rfl
            exact Nat.mul_le_mul l1 (Nat.le_trans l2 hm1)
          | 3, 0 =>
            have l1 := bp.1 rfl; have l2 := bn.2.2.2 rfl
            calc fastBinom p 0 * fastBinom neg 3 ≤ 1 * C := Nat.mul_le_mul l1 l2
              _ = C := Nat.one_mul C
          | 3, 1 =>
            have l1 := bp.2.1 rfl; have l2 := bn.2.2.1 rfl
            calc fastBinom p 1 * fastBinom neg 2 ≤ m * (m * m) := Nat.mul_le_mul l1 l2
              _ = C := (Nat.mul_assoc m m m).symm
          | 3, 2 =>
            have l1 := bp.2.2.1 rfl; have l2 := bn.2.1 rfl
            exact Nat.mul_le_mul l1 l2
          | 3, 3 =>
            have l1 := bp.2.2.2 rfl; have l2 := bn.1 rfl
            calc fastBinom p 3 * fastBinom neg 0 ≤ C * 1 := Nat.mul_le_mul l1 l2
              _ = C := Nat.mul_one C
          | 0, _ | _ + 4, _ | 1, _ + 2 | 2, _ + 3 | 3, _ + 4 => omega
        have hbA : ∀ (cap : Nat) (mult : Nat → Nat), cap ≤ 2 * t →
            bucketBoundModeA cap mult r rPos p neg ≤ (mult r * 8) * M := by
          intro cap mult hcap_le
          dsimp [bucketBoundModeA]
          split
          · have i1 := fastInnerJ_le_8_maxProd cap p rPos hrPos_le3
            have i2 : 8 * maxProd cap ≤ 8 * M :=
              Nat.mul_le_mul_left 8 (maxProd_mono hcap_le)
            rw [Nat.mul_assoc]
            exact Nat.mul_le_mul_left _ (Nat.le_trans i1 i2)
          · exact Nat.zero_le _
        have hmult_sum : mTrimPath t r * 8 + mBagSub r * 8 + mBridgePath r * 8 ≤ 40 * t + 80 := by
          match r with
          | 1 | 2 | 3 => dsimp [mTrimPath, mBagSub, mBridgePath]; omega
          | 0 | _ + 4 => omega
        have hB_bound : bucketBoundModeB t r rPos p neg ≤ (64 * (t * t)) * M := by
          dsimp [bucketBoundModeB]
          split
          · have hr123 : r = 1 ∨ r = 2 ∨ r = 3 := by omega
            rcases hr123 with rfl | rfl | rfl
            · dsimp [mBridgePath]; simp
            · dsimp [mBridgePath]
              have h32 := (innerJModeB_le_coeff t p rPos).1 (Nat.lt_succ_iff.mp hrp)
              calc 2 * innerJModeB t p rPos ≤ 2 * ((32 * (t * t)) * M) := Nat.mul_le_mul_left 2 h32
                _ = (2 * (32 * (t * t))) * M := (Nat.mul_assoc _ _ _).symm
                _ = (64 * (t * t)) * M := by rw [← Nat.mul_assoc]
            · dsimp [mBridgePath]
              simpa using (innerJModeB_le_coeff t p rPos).2 hrPos_le3
          · exact Nat.zero_le _
        have hbuckets :
            bucketBoundModeA t (mTrimPath t) r rPos p neg +
            bucketBoundModeA (t + 1) mBagSub r rPos p neg +
            bucketBoundModeA (2 * t) mBridgePath r rPos p neg +
            bucketBoundModeB t r rPos p neg ≤
            ((40 * t + 80) + 64 * (t * t)) * M := by
          have a1 := hbA t (mTrimPath t) (by omega)
          have a2 := hbA (t + 1) mBagSub (by omega)
          have a3 := hbA (2 * t) mBridgePath (Nat.le_refl _)
          calc
            _ ≤ (mTrimPath t r * 8) * M + (mBagSub r * 8) * M +
                (mBridgePath r * 8) * M + (64 * (t * t)) * M :=
              Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a1 a2) a3) hB_bound
            _ = ((mTrimPath t r * 8 + mBagSub r * 8 + mBridgePath r * 8) + 64 * (t * t)) * M := by
              rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
            _ ≤ ((40 * t + 80) + 64 * (t * t)) * M :=
              Nat.mul_le_mul_right M (Nat.add_le_add_right hmult_sum _)
        rw [← Nat.mul_assoc (fastBinom p rPos) (fastBinom neg (r - rPos))]
        calc
          (fastBinom p rPos * fastBinom neg (r - rPos)) * _
            ≤ C * (((40 * t + 80) + 64 * (t * t)) * M) := Nat.mul_le_mul hways hbuckets
          _ = K * M := (Nat.mul_assoc C _ M).symm
      have hsum_r := sumUpTo_le_sumUpTo (r + 1) _ (fun _ => K * M) hterm
      refine Nat.le_trans hsum_r ?_
      match r with
      | 1 =>
        simp only [sumUpTo, Nat.zero_add]; rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right M (by omega)
      | 2 =>
        simp only [sumUpTo, Nat.zero_add]; rw [← Nat.add_mul, ← Nat.add_mul]
        exact Nat.mul_le_mul_right M (by omega)
      | 3 =>
        simp only [sumUpTo, Nat.zero_add]; rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
        exact Nat.mul_le_mul_right M (by omega)
      | 0 | _ + 4 => omega
    have b1 := bound_r 1 (by decide) (by decide)
    have b2 := bound_r 2 (by decide) (by decide)
    have b3 := bound_r 3 (by decide) (by decide)
    unfold stateBoundSub4t
    have hsum3 : stateBoundRSub4t t 1 p neg + stateBoundRSub4t t 2 p neg +
        stateBoundRSub4t t 3 p neg ≤ (12 * K) * M := by
      calc
        _ ≤ (4 * K) * M + (4 * K) * M + (4 * K) * M := Nat.add_le_add (Nat.add_le_add b1 b2) b3
        _ = (4 * K + 4 * K + 4 * K) * M := by rw [← Nat.add_mul, ← Nat.add_mul]
        _ = (12 * K) * M := by congr 1; omega
    have hpoly_eq : 12 * K = sub4tPoly t := rfl
    rw [hpoly_eq] at hsum3
    exact hsum3
  · simp only [hsum, ↓reduceIte]; exact Nat.zero_le _

private theorem maxProd_le_three_pow_local : ∀ m : Nat, maxProd m ≤ 3 ^ ((m + 2) / 3) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 | 1 | 2 | 3 | 4 => decide
    | m + 5 =>
      have h1 := ih (m + 2) (by omega)
      have hdiv : (m + 5 + 2) / 3 = (m + 2 + 2) / 3 + 1 := by omega
      simp only [maxProd]
      rw [hdiv, Nat.pow_succ, Nat.mul_comm _ 3]
      exact Nat.mul_le_mul_left 3 h1

/-- Asymptotic sub-`4t` proper compression bound `(4 + (2/3)log₂ 3)t + O(log t)` with
    strict sub-`4t` point budget `4t - 1` across **every `t ≥ 1`**. -/
theorem proper_compression_asymptotic_sub_4t (n t : Nat) (hn : 1 ≤ n) (ht : 1 ≤ t)
    (G : Graph n) (tw : TreewidthAtMost G t) :
    HasProperCompression G
      ((4 * t - 1) + ceilLog2 (sub4tPoly t * 3 ^ ((2 * t + 2) / 3))) := by
  let base : Fin n := ⟨0, hn⟩
  by_cases ht1 : t = 1
  · subst ht1
    obtain ⟨C⟩ := width_one base tw
    have h2 : 2 ≤ sub4tPoly 1 * 3 ^ ((2 * 1 + 2) / 3) := by decide
    have hb_ge1 : 1 ≤ ceilLog2 (sub4tPoly 1 * 3 ^ ((2 * 1 + 2) / 3)) := by
      have := Nat.le_trans h2 (le_two_pow_ceilLog2 (sub4tPoly 1 * 3 ^ ((2 * 1 + 2) / 3)))
      cases hc : ceilLog2 (sub4tPoly 1 * 3 ^ ((2 * 1 + 2) / 3)) with
      | zero => rw [hc] at this; simp at this
      | succ _ => omega
    exact ⟨2, 1, by omega, ⟨C⟩⟩
  · have ht2 : 2 ≤ t := by omega
    have h1 : maxStatesSub4t t ≤ sub4tCap t := maxStatesSub4t_le_sub4tCap t ht
    have h2 : sub4tCap t ≤ sub4tPoly t * 3 ^ ((2 * t + 2) / 3) :=
      Nat.mul_le_mul_left _ (maxProd_le_three_pow_local (2 * t))
    have hb : ceilLog2 (maxStatesSub4t t) ≤
        ceilLog2 (sub4tPoly t * 3 ^ ((2 * t + 2) / 3)) :=
      ceilLog2_le (Nat.le_trans (Nat.le_trans h1 h2) (le_two_pow_ceilLog2 _))
    exact ⟨4 * t - 1, ceilLog2 (maxStatesSub4t t), by omega,
           proper_point_budget_4t_minus_1_ge_2 ht2 base G tw⟩

#print axioms proper_point_budget_4t_minus_1_ge_2
#print axioms proper_point_budget_sub_4t
#print axioms proper_compression_6_ge_8
#print axioms proper_compression_6t_plus_9
#print axioms proper_compression_asymptotic_sub_4t

end ThresholdsAndAsymptoticBounds

end Research.Compact.Sub4tProper
