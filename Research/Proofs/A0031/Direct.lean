import Research.Proofs.A0031.Band
namespace Research.A0031
open Lead Sweep
variable {a n t : Nat} {G : Graph n} (D : TreeDecomposition n t a G)
private theorem selfJoin (u) : join D u u = 0 := Nat.eq_zero_of_le_zero ((same D).mp rfl)
private theorem swap (u v) : join D u v = join D v u := by
  apply Nat.le_antisymm <;> exact (same D).mp (((same D).mpr (Nat.le_refl _)).symm)
private theorem inBand {u lo hi i} : band D u lo hi i ↔ join D u i ≤ hi ∧ lo < join D u i := by
  simp only [band,ne_eq,same,swap D i u,Nat.not_le]
private noncomputable def layout (u v w : Fin a) : Cut G :=
  if w=u then cut D u (join D u v) (top a) else if w=v then cut D u 0 0 else cut D u (join D u v) (join D u w - 1)
private theorem cap (u v w) : setCard (layout D u v w).wall ≤ 2*(t+1) := by
  unfold layout; split <;> first | apply bound | (split <;> apply bound)
private theorem locate (S : VertexSet n) (c : Fin n) (ne : ∃ x,S x) :
    ∃ u v w, S u ∧ S v ∧ S w ∧ (layout D (home D u) (home D v) (home D w)).left c ∧
      Subset S (layout D (home D u) (home D v) (home D w)).right := by
  let H := home D
  change ∃ u v w, S u ∧ S v ∧ S w ∧ (layout D (H u) (H v) (H w)).left c ∧ Subset S (layout D (H u) (H v) (H w)).right
  obtain ⟨j,⟨u,hu,cu⟩,nearest⟩ := nat_least (p := fun j => ∃ u, S u ∧ join D (H c) (H u) = j)
    (by obtain ⟨x,hx⟩ := ne; exact ⟨_,x,hx,rfl⟩)
  by_cases z : j=0
  · have e : H c = H u := (same D (k:=0) (i:=H c) (j:=H u)).mpr (Nat.le_of_eq (cu.trans z))
    by_cases other : ∃ w, S w ∧ H w ≠ H u
    · obtain ⟨w,hw,hn⟩ := other
      refine ⟨u,w,w,hu,hw,hw,?_,?_⟩ <;> simp only [layout,hn,if_false,if_true]
      · rw [←e]; exact inside_home D c
      · exact fun x _ => Or.inr fun ⟨p,q⟩ => q p
    · refine ⟨u,u,u,hu,hu,hu,?_,?_⟩ <;> simp only [layout,if_true,selfJoin]
      · exact Or.inl (Or.inr (show D.bags (H u) c from e ▸ (D.vertex_covered c).choose_spec))
      · intro x hx; have he : H x = H u := Classical.byContradiction fun h => other ⟨x,hx,h⟩
        exact Or.inr fun r => r.2 he
  have avoid (x) (hx : S x) : join D (H u) (H x) ≠ j := by
    intro eq; cases j with
    | zero => contradiction
    | succ k => have := fork D cu eq; have := nearest _ ⟨x,hx,rfl⟩; omega
  let d := fun x => join D (H u) (H x)
  have du : d u = 0 := selfJoin D _
  obtain ⟨_,⟨v,hv,low,rfl⟩,maximal⟩ := nat_least (p := fun k => ∃ x, S x ∧ d x < j ∧ j-d x=k)
    ⟨_,u,hu,by omega,rfl⟩
  have small (x) (hx : S x) (q : d x ≤ j) : d x ≤ d v := by
    have := avoid x hx; change d x ≠ j at this
    have := maximal _ ⟨x,hx,by omega,rfl⟩; omega
  have dc : d c = j := (swap D _ _).trans cu
  have doneBand (w) (hi) (E : layout D (H u) (H v) (H w) = cut D (H u) (d v) hi)
      (inc : j ≤ hi) (gap : ∀ x, S x → d x ≤ hi → d x ≤ d v) :
      (layout D (H u) (H v) (H w)).left c ∧ Subset S (layout D (H u) (H v) (H w)).right := by
    rw [E]; constructor
    · exact Or.inr ((inBand D).mpr (show d c ≤ hi ∧ d v < d c by omega))
    · intro x hx; refine Or.inr fun r => ?_
      have ⟨p,q⟩ := (inBand D).mp r; exact (Nat.not_lt_of_ge (gap _ hx p)) q
  by_cases outside : ∃ w,S w ∧ j < d w
  · obtain ⟨_,⟨w,hw,high,rfl⟩,minimal⟩ := nat_least (p := fun k => ∃ w, S w ∧ j < d w ∧ d w=k)
      (by obtain ⟨w,hw,h⟩ := outside; exact ⟨_,w,hw,h,rfl⟩)
    have wu : H w ≠ H u := fun h => by have e : d w = d u := congrArg (join D (H u)) h; omega
    have wv : H w ≠ H v := fun h => by have e : d w = d v := congrArg (join D (H u)) h; omega
    refine ⟨u,v,w,hu,hv,hw,doneBand w (d w-1) (by simp [layout,wu,wv,d]) (by omega) ?_⟩
    intro x hx le; apply small x hx; apply Nat.le_of_not_gt; intro h
    have := minimal _ ⟨x,hx,h,rfl⟩; omega
  · refine ⟨u,v,u,hu,hv,hu,doneBand u (top a) (by simp [layout,d]) (cu ▸ bounded D _ _) ?_⟩
    intro x hx _; apply small x hx; exact Nat.le_of_not_gt fun h => outside ⟨x,hx,h⟩

/-- Three ordered sample vertices suffice, without any header. -/
theorem three_anchor_locator (G : Graph n) (tw : TreewidthAtMost G t) :
    ∃ L : (Fin 3 → Fin n) → Cut G, ∀ (S : VertexSet n) (c : Fin n), (∃ x,S x) →
      ∃ f, (∀ i, S (f i)) ∧ (L f).left c ∧ Subset S (L f).right ∧ setCard (L f).wall ≤ 2*(t+1) := by
  obtain ⟨_,⟨D⟩⟩ := tw
  refine ⟨fun f => layout D (home D (f 0)) (home D (f 1)) (home D (f 2)),?_⟩
  intro S c ne; obtain ⟨u,v,w,hu,hv,hw,hl,hr⟩ := locate D S c ne
  let f (i : Fin 3) := match i.val with | 0 => u | 1 => v | _ => w
  exact ⟨f,by intro i; dsimp [f]; split <;> assumption,hl,hr,cap D _ _ _⟩

theorem direct_separator_locator (G : Graph n) (tw : TreewidthAtMost G t) :
    ∃ L : Fin 8 → (Fin 4 → Fin n) → Cut G, ∀ (s : Sample n) (c : Fin n), (∃ x,s.pos x) →
      ∃ h f, (∀ i, s.pos (f i) ∨ s.neg (f i)) ∧ (L h f).left c ∧
        Subset (fun x => s.pos x ∨ s.neg x) (L h f).right ∧ setCard (L h f).wall ≤ 2*(t+1) := by
  obtain ⟨L,hL⟩ := three_anchor_locator G tw
  refine ⟨fun _ f => L (fun i => f i.castSucc),?_⟩
  intro s c ⟨x,h⟩; obtain ⟨f,hf,hs⟩ := hL (fun x => s.pos x ∨ s.neg x) c ⟨x,Or.inl h⟩
  let g (i : Fin 4) := if b : i.val < 3 then f ⟨i.val,b⟩ else f 0
  have e : (fun i : Fin 3 => g i.castSucc) = f := funext fun i => by simp [g,i.isLt]
  refine ⟨0,g,?_,?_⟩
  · intro i; dsimp only [g]; split <;> apply hf
  · simpa only [e] using hs
end Research.A0031