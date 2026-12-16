import Research.Proofs.Lead.Sharp6

namespace Research.Compact.Multipartite
open Sharp6
variable {n : Nat} {G : Graph n} {part : Fin n → Nat}

/-- The vertices with a common label form a part. -/
def CompleteParts (G : Graph n) (part : Fin n → Nat) :=
  ∃ a b, part a ≠ part b ∧ ∀ x y, G.adj x y ↔ part x ≠ part y

private theorem least (P : VertexSet n) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → x.val ≤ y.val := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨_, ⟨z,hz,rfl⟩, H⟩ := nat_least (P := fun k => ∃ y, P y ∧ k = y.val)
    ⟨_,x,hx,rfl⟩
  exact ⟨z,hz,fun y hy => H _ ⟨y,hy,rfl⟩⟩

private theorem greatest (P : VertexSet n) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → y.val ≤ x.val := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨_, ⟨z,hz,rfl⟩, H⟩ := nat_least (P := fun k => ∃ y, P y ∧ k = n - y.val)
    ⟨_,x,hx,rfl⟩
  exact ⟨z,hz,fun y hy => by have := H _ ⟨y,hy,rfl⟩; omega⟩

/-- Cyclically ordering each part gives an edge leaving every nonempty
    proper subset of that part. -/
private theorem cycle_exit (p : Fin n → Nat) :
    ∃ f : Fin n → Fin n, ∀ (S : VertexSet n) (c : Fin n),
      (∃ y, S y) → (∀ y, S y → p y = p c) → ¬ S c →
      ∃ y, S y ∧ p (f y) = p c ∧ ¬ S (f y) := by
  classical
  let step := fun (x z : Fin n) => p z = p x ∧
    ((x.val < z.val ∧ ∀ y, p y = p x → x.val < y.val → z.val ≤ y.val) ∨
     ((∀ y, p y = p x → y.val ≤ x.val) ∧ ∀ y, p y = p x → z.val ≤ y.val))
  have ex : ∀ x, ∃ z, step x z := by
    intro x
    by_cases h : ∃ y, p y = p x ∧ x.val < y.val
    · obtain ⟨z,⟨e,l⟩,H⟩ := least _ h
      exact ⟨z,e,.inl ⟨l,fun y a b => H y ⟨a,b⟩⟩⟩
    obtain ⟨z,hz,H⟩ := least (fun y => p y = p x) ⟨x,rfl⟩
    exact ⟨z,hz,.inr ⟨fun y e => Nat.le_of_not_gt fun l => h ⟨y,e,l⟩,H⟩⟩
  refine ⟨fun x => (ex x).choose, ?_⟩
  intro S c ne same miss
  by_cases h : ∃ y, S y ∧ y.val < c.val
  · obtain ⟨x,⟨hx,l⟩,H⟩ := greatest _ h
    obtain ⟨a,hf⟩ := (ex x).choose_spec
    refine ⟨x,hx,a.trans (same x hx),fun hz => ?_⟩
    have neq : (ex x).choose ≠ c := fun e => miss (e ▸ hz)
    rcases hf with ⟨gt,le⟩|⟨le,_⟩
    · have := le c (same x hx).symm l
      have := H (ex x).choose ⟨hz,by omega⟩
      omega
    · have := le c (same x hx).symm
      omega
  obtain ⟨x,hx,H⟩ := greatest _ ne
  obtain ⟨a,hf⟩ := (ex x).choose_spec
  refine ⟨x,hx,a.trans (same x hx),fun hz => ?_⟩
  rcases hf with ⟨gt,_⟩|⟨_,le⟩
  · exact Nat.not_le_of_gt gt (H _ hz)
  have neq : (ex x).choose ≠ c := fun e => miss (e ▸ hz)
  have := le c (same x hx).symm
  exact h ⟨(ex x).choose,hz,by omega⟩

private def noneS (n : Nat) : Sample n := ⟨fun _ => False, fun _ => False, by simp⟩
private def plus (x : Fin n) : Sample n := ⟨(· = x), fun _ => False, by simp⟩
private def minus (x : Fin n) : Sample n := ⟨fun _ => False, (· = x), by simp⟩
private def both (x y : Fin n) : Sample n :=
  ⟨fun v => v = x ∨ v = y, fun _ => False, by simp⟩
private def mixed (x y : Fin n) (h : x ≠ y) : Sample n :=
  ⟨(· = x), (· = y), by simp [h]⟩

private theorem diameter (H : CompleteParts G part) (x y : Fin n) : Within G 2 x y := by
  obtain ⟨a,b,d,h⟩ := H
  by_cases e : part x = part y
  · obtain ⟨z,hz⟩ : ∃ z, part x ≠ part z := by
      by_cases ha : part x = part a
      · exact ⟨b,ha ▸ d⟩
      exact ⟨a,ha⟩
    exact .inr ⟨z,(h x z).mpr hz,.inr ⟨y,(h z y).mpr (e ▸ Ne.symm hz),rfl⟩⟩
  exact .inl (.inr ⟨y,(h x y).mpr e,rfl⟩)

private theorem one (H : CompleteParts G part) (x y : Fin n) :
    Ball G x 1 y ↔ x = y ∨ part x ≠ part y := by
  obtain ⟨_,_,_,h⟩ := H
  change (0 : Int) ≤ 1 ∧ Within G 1 x y ↔ _
  simp [Within,h]

private noncomputable def decode (G : Graph n) (a : Fin n) (f : Fin n → Fin n) (s : Sample n) : VertexSet n :=
  by
    classical
    exact if u : ∃ x, s.pos x then
      if ∃ y, s.neg y then Ball G u.choose 1
      else if ∃ y, s.pos y ∧ y ≠ u.choose then Ball G a 2
      else Ball G u.choose 0
    else if v : ∃ y, s.neg y then Ball G (f v.choose) 1 else Ball G a (-1)

theorem two_points (H : CompleteParts G part) : Nonempty (ProperCompression n G 2 0) := by
  classical
  obtain ⟨f,exit⟩ := cycle_exit part
  let a := Exists.choose H
  have good : ∀ s, ∃ m, Realizable G s →
      Subsample s m ∧ sampleSize m ≤ 2 ∧ Realizes (decode G a f m) s := by
    intro s
    by_cases hr : Realizable G s
    case neg => exact ⟨noneS n,fun h => False.elim (hr h)⟩
    by_cases hp : ∃ x, s.pos x
    case neg =>
      refine ⟨noneS n,fun _ => ?_⟩
      simp [Subsample,Subset,noneS,sampleSize,card_empty,decode,Realizes,Ball] at *
      exact hp
    obtain ⟨x,hx⟩ := hp
    by_cases hp2 : ∃ y, s.pos y ∧ y ≠ x
    case neg =>
      refine ⟨plus x,fun _ => ?_⟩
      have eq : decode G a f (plus x) = Ball G x 0 := by
        unfold decode
        split
        · rename_i h
          have e : h.choose = x := h.choose_spec
          rw [if_neg (by simp [plus]), if_neg (by rw [e]; simp [plus]), e]
        · simp [plus] at *
      rw [eq]
      refine ⟨⟨fun v e => (show v = x from e).symm ▸ hx,fun _ h => h.elim⟩,?_,?_,?_⟩
      · simp [sampleSize,plus,card_singleton]
      · exact fun v hv => ⟨by decide,(show v = x from Classical.byContradiction
          fun ne => hp2 ⟨v,hv,ne⟩).symm⟩
      · intro v hv h
        have e : x = v := h.2
        exact s.disjoint v ⟨e ▸ hx,hv⟩
    obtain ⟨y,hy,ne⟩ := hp2
    by_cases hn : ∃ z, s.neg z
    case neg =>
      refine ⟨both x y,fun _ => ?_⟩
      have eq : decode G a f (both x y) = Ball G a 2 := by
        unfold decode
        split
        · rename_i h
          have e : ∃ z, (both x y).pos z ∧ z ≠ h.choose := by
            by_cases he : x = h.choose
            · exact ⟨y,.inr rfl,he ▸ ne⟩
            exact ⟨x,.inl rfl,he⟩
          rw [if_neg (by simp [both]),if_pos e]
        · simp [both] at *
      rw [eq]
      refine ⟨⟨?_,fun _ h => h.elim⟩,?_,fun v _ => ⟨by decide,diameter H a v⟩,
        fun v hv => False.elim (hn ⟨v,hv⟩)⟩
      · intro v h
        rcases h with rfl|rfl <;> assumption
      · simp only [sampleSize,both,or_false]
        exact Nat.le_trans (card_union_le _ _) (by rw [card_singleton,card_singleton]; decide)

    obtain ⟨B,⟨c,r,hB⟩,pos,neg⟩ := hr
    obtain ⟨z,hz⟩ := hn
    have nn := ((hB x).mp (pos x hx)).1
    have e : r = 1 := by
      have h0 : r ≠ 0 := by
        intro h
        subst r
        have ex : c = x := ((hB x).mp (pos x hx)).2
        have ey : c = y := ((hB y).mp (pos y hy)).2
        exact ne (ey.symm.trans ex)
      have h2 : r < 2 := by
        apply Int.lt_of_not_ge
        intro hh
        exact neg z hz ((hB z).mpr ⟨nn,within_mono (diameter H c z) (by omega)⟩)
      omega
    subst r
    have out : ∀ v, s.neg v → ¬ Ball G c 1 v :=
      fun v hv h => neg v hv ((hB v).mpr h)
    by_cases hc : s.pos c
    · have d : c ≠ z := fun eq => s.disjoint z ⟨eq ▸ hc,hz⟩
      refine ⟨mixed c z d,fun _ => ?_⟩
      have eq : decode G a f (mixed c z d) = Ball G c 1 := by
        unfold decode
        split
        · rename_i h
          have he : h.choose = c := h.choose_spec
          rw [if_pos ⟨z,rfl⟩, he]
        · simp [mixed] at *
      rw [eq]
      refine ⟨⟨fun v h => (show v = c from h).symm ▸ hc,
        fun v h => (show v = z from h).symm ▸ hz⟩,?_,
        fun v h => (hB v).mp (pos v h),out⟩
      exact Nat.le_trans (card_union_le _ _) (by simp [mixed,card_singleton])
    have same : ∀ v, s.neg v → part v = part c := fun v h =>
      Classical.byContradiction fun ne' => out v h ((one H c v).mpr (.inr (Ne.symm ne')))
    obtain ⟨u,hu,hu',miss⟩ := exit s.neg c ⟨z,hz⟩ same
      (fun h => out c h ((one H c c).mpr (.inl rfl)))
    refine ⟨minus u,fun _ => ?_⟩
    have eq : decode G a f (minus u) = Ball G (f u) 1 := by
      unfold decode
      rw [dif_neg (by simp [minus])]
      split
      · rename_i h
        have he : h.choose = u := h.choose_spec
        rw [he]
      · simp [minus] at *
    rw [eq]
    refine ⟨⟨fun _ h => h.elim,fun v h => (show v = u from h).symm ▸ hu⟩,?_,?_,?_⟩
    · simp [sampleSize,minus,card_singleton]
    · intro v hv
      apply (one H _ _).mpr
      rcases (one H _ _).mp ((hB v).mp (pos v hv)) with rfl|d
      · exact False.elim (hc hv)
      exact .inr (hu' ▸ d)
    · intro v hv h
      rcases (one H _ _).mp h with he|d
      · exact miss (he.symm ▸ hv)
      exact d (hu'.trans (same v hv).symm)
  refine ⟨⟨fun s => ((good s).choose,[]), fun z => decode G a f z.1,
    fun s h => ((good s).choose_spec h).1,fun s h => ((good s).choose_spec h).2.1,
    fun _ _ => Nat.le_refl _,fun s h => ((good s).choose_spec h).2.2,?_⟩⟩
  intro z
  dsimp only [decode]
  repeat' first | split | exact ⟨_,_,fun _ => Iff.rfl⟩

private theorem short (s : Sample n) (h : sampleSize s ≤ 1) :
    s = noneS n ∨ (∃ x, s.pos x ∧ s = plus x) ∨ (∃ x, s.neg x ∧ s = minus x) := by
  classical
  have extS : ∀ t : Sample n, (∀ v, s.pos v ↔ t.pos v) → (∀ v, s.neg v ↔ t.neg v) → s = t := by
    intro t a b
    have u := funext fun v => propext (a v)
    have w := funext fun v => propext (b v)
    cases s; cases t; congr
  have uniq : ∀ x y, (s.pos x ∨ s.neg x) → (s.pos y ∨ s.neg y) → y = x := by
    intro x y hx hy
    apply Classical.byContradiction
    intro ne
    have lt := card_lt (P := fun v => v = x) (Q := fun v => s.pos v ∨ s.neg v)
      (fun _ e => e.symm ▸ hx) hy ne
    rw [card_singleton] at lt
    exact Nat.not_lt_of_le h lt
  by_cases hp : ∃ x, s.pos x
  · obtain ⟨x,hx⟩ := hp
    refine .inr (.inl ⟨x,hx,extS _ (fun v => ⟨uniq x v (.inl hx) ∘ Or.inl,
      fun e => (show v = x from e).symm ▸ hx⟩) ?_⟩)
    intro v
    exact ⟨fun h' => s.disjoint v ⟨(uniq x v (.inl hx) (.inr h')).symm ▸ hx,h'⟩,fun h' => h'.elim⟩
  have empty : ∀ v, s.pos v ↔ False := fun v => ⟨fun hv => hp ⟨v,hv⟩,False.elim⟩
  by_cases hn : ∃ x, s.neg x
  · obtain ⟨x,hx⟩ := hn
    exact .inr (.inr ⟨x,hx,extS _ empty fun v => ⟨uniq x v (.inr hx) ∘ Or.inr,
      fun e => (show v = x from e).symm ▸ hx⟩⟩)
  exact .inl (extS _ empty fun v => ⟨fun hv => hn ⟨v,hv⟩,False.elim⟩)

private theorem small_list {k b : Nat} (C : ProperCompression n G k b) (cost : k+b ≤ 1)
    (x y z : Fin n) : ∃ L : List (Sample n × List Bool), L.length ≤ 7 ∧
    ∀ B, IsBall G B → ∃ m ∈ L, ∀ v, (v = x ∨ v = y ∨ v = z) → (C.reconstruct m v ↔ B v) := by
  classical
  let L : List (Sample n × List Bool) := if k = 0 then
    [(noneS n,[]),(noneS n,[true]),(noneS n,[false])] else
    [(noneS n,[]),(plus x,[]),(plus y,[]),(plus z,[]),(minus x,[]),(minus y,[]),(minus z,[])]
  refine ⟨L,by unfold L; split <;> simp,?_⟩
  intro B hB
  let A := fun v => v = x ∨ v = y ∨ v = z
  let s : Sample n := ⟨fun v => A v ∧ B v,fun v => A v ∧ ¬ B v,fun _ h => h.2.2 h.1.2⟩
  have r : Realizable G s := ⟨B,hB,fun _ h => h.2,fun _ h => h.2⟩
  refine ⟨C.compress s,?_,fun v hv => ⟨fun h => Classical.byContradiction
    fun hb => (C.correct s r).2 v ⟨hv,hb⟩ h,fun hb => (C.correct s r).1 v ⟨hv,hb⟩⟩⟩
  have sub := C.retained s r
  have pt := C.points_bound s r
  have bt := C.bits_bound s r
  generalize C.compress s = m at sub pt bt ⊢
  obtain ⟨t,w⟩ := m
  dsimp at pt bt sub
  by_cases hk : k = 0
  · have emp : t = noneS n := by
      have no : ∀ u, (t.pos u ∨ t.neg u) → False := by
        intro u h
        have l := card_le (P := (· = u)) (Q := fun v => t.pos v ∨ t.neg v)
          (fun v e => e.symm ▸ h)
        rw [card_singleton] at l
        exact Nat.not_le_of_lt (show k < 1 by omega) (Nat.le_trans l pt)
      rcases short t (by omega) with e|⟨u,hu,_⟩|⟨u,hu,_⟩
      · exact e
      · exact (no u (.inl hu)).elim
      · exact (no u (.inr hu)).elim
    subst t
    cases w with
    | nil => simp [L,hk]
    | cons v w =>
      have : w = [] := List.eq_nil_of_length_eq_zero (by simp at bt; omega)
      subst w
      cases v <;> simp [L,hk]
  have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst w
  rcases short t (by omega) with e|⟨u,hu,e⟩|⟨u,hu,e⟩
  · simp [L,hk,e]
  · rcases (sub.1 u hu).1 with rfl|rfl|rfl <;> simp [L,hk,e]
  · rcases (sub.2 u hu).1 with rfl|rfl|rfl <;> simp [L,hk,e]

/-- Two nonsingleton parts force total budget exactly two, even allowing bits. -/
theorem exact_two (H : CompleteParts G part) (x y z w : Fin n)
    (xy : x ≠ y) (zw : z ≠ w) (a : part x = part y) (b : part z = part w)
    (d : part x ≠ part z) :
    Nonempty (ProperCompression n G 2 0) ∧ ¬ HasProperCompression G 1 := by
  classical
  refine ⟨two_points H,?_⟩
  rintro ⟨k,bits,cost,⟨C⟩⟩
  obtain ⟨L,len,covers⟩ := small_list C cost x y z
  let tr := fun B : VertexSet n => (decide (B x),decide (B y),decide (B z))
  let R := L.map fun m => tr (C.reconstruct m)
  have mem (u : Fin n) (r : Int) : tr (Ball G u r) ∈ R := by
    obtain ⟨m,hm,h⟩ := covers (Ball G u r) ⟨u,r,fun _ => Iff.rfl⟩
    apply List.mem_map.mpr
    exact ⟨m,hm,by simp [tr,h x (.inl rfl),h y (.inr (.inl rfl)),h z (.inr (.inr rfl))]⟩
  have xz : x ≠ z := fun e => d (congrArg part e)
  have yz : y ≠ z := fun e => d (a.trans (congrArg part e))
  have yw : part y ≠ part w := a ▸ b ▸ d
  have xw : part x ≠ part w := b ▸ d
  have dy : part y ≠ part z := a ▸ d
  let T : List (Bool × Bool × Bool) :=
    [(false,false,false),(true,false,false),(false,true,false),(false,false,true),
     (true,true,false),(true,false,true),(false,true,true),(true,true,true)]
  have sub : ∀ v, v ∈ T → v ∈ R := by
    intro v hv
    simp only [T,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simpa [tr,Ball] using mem x (-1)
    · simpa [tr,Ball,Within,xy,xz] using mem x 0
    · simpa [tr,Ball,Within,xy.symm,yz] using mem y 0
    · simpa [tr,Ball,Within,xz.symm,yz.symm] using mem z 0
    · simpa [tr,one H,Ne.symm xw,Ne.symm yw,zw.symm,b] using mem w 1
    · simpa [tr,one H,xy,a,dy] using mem x 1
    · simpa [tr,one H,xy.symm,a,dy] using mem y 1
    · have full : ∀ v, Ball G x 2 v := fun v => ⟨by decide,diameter H x v⟩
      simpa [tr,full] using mem x 2
  have le := nodup_sub_len (show T.Nodup by decide) sub
  change 8 ≤ (L.map _).length at le
  rw [List.length_map] at le
  omega

end Research.Compact.Multipartite
