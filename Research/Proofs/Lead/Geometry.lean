import Research.Sanity
namespace Research.Lead
variable {n : Nat} {G : Graph n} {u v w : Fin n} {i j : Nat}
theorem within_mono (h : Within G i u v) (hij : i ≤ j) : Within G j u v := by
  induction hij with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem within_join (h : Within G i u v) (k : Within G j v w) : Within G (i+j) u w := by
  induction i generalizing u with
  | zero => cases h; simpa using k
  | succ i ih =>
    rw [Nat.succ_add]
    cases h with
    | inl h => exact Or.inl (ih h)
    | inr h => obtain ⟨x,hx,xt⟩ := h; exact Or.inr ⟨x,hx,ih xt⟩

theorem within_reverse (h : Within G i u v) : Within G i v u := by
  induction i generalizing u with
  | zero => exact Eq.symm h
  | succ i ih =>
    cases h with
    | inl h => exact Or.inl (ih h)
    | inr h =>
      obtain ⟨x,hx,xt⟩ := h
      exact within_join (ih xt) (show Within G 1 x u from Or.inr ⟨u,G.symmetric _ _ hx,rfl⟩)
structure Cut (G : Graph n) where
  left : VertexSet n
  right : VertexSet n
  edge : ∀ x y, G.adj x y → (left x ∧ left y) ∨ (right x ∧ right y)
def Cut.wall (S : Cut G) : VertexSet n := fun x => S.left x ∧ S.right x

theorem Cut.split (S : Cut G) (ha : S.left u) (hb : S.right v) (h : Within G i u v) :
    ∃ w l m, S.wall w ∧ Within G l u w ∧ Within G m w v ∧ l+m ≤ i := by
  induction i generalizing u with
  | zero => cases h; exact ⟨v,0,0,⟨ha,hb⟩,rfl,rfl,Nat.le_refl _⟩
  | succ i ih =>
    by_cases hu : S.right u
    · exact ⟨u,0,_,⟨ha,hu⟩,rfl,h,by omega⟩
    cases h with
    | inl h =>
      obtain ⟨w,l,m,hw,hl,hm,hle⟩ := ih ha h
      exact ⟨w,l,m,hw,hl,hm,by omega⟩
    | inr h =>
      obtain ⟨x,hx,xt⟩ := h
      rcases S.edge u x hx with hh|hh
      · obtain ⟨w,l,m,hw,hl,hm,hle⟩ := ih hh.2 xt
        exact ⟨w,l+1,m,hw,Or.inr ⟨x,hx,hl⟩,hm,by omega⟩
      · exact False.elim (hu hh.1)

theorem nat_least {p : Nat → Prop} (h : ∃ i, p i) : ∃ i, p i ∧ ∀ j, p j → i ≤ j := by
  obtain ⟨i,hi⟩ := h
  induction i using Nat.strongRecOn
  rename_i i ih
  by_cases hx : ∃ j, j < i ∧ p j
  · obtain ⟨j,hj,hp⟩ := hx; exact ih j hj hp
  · exact ⟨i,hi,fun j hp => Nat.le_of_not_gt (fun hlt => hx ⟨j,hlt,hp⟩)⟩
noncomputable def dist (G : Graph n) (x y : Fin n) : Nat := by
  classical
  exact if h : ∃ i, Within G i x y then Classical.choose (nat_least h) else 0

theorem dist_spec (h : ∃ i, Within G i u v) : Within G (dist G u v) u v ∧ ∀ i, Within G i u v → dist G u v ≤ i := by
  classical
  simp only [dist, dif_pos h]
  exact Classical.choose_spec (nat_least h)

theorem Cut.distance_split (S : Cut G) (ha : S.left u) (hb : S.right v) (h : ∃ i, Within G i u v) :
    ∃ w, S.wall w ∧ (∃ l, Within G l u w) ∧ (∃ m, Within G m w v) ∧ dist G u w + dist G w v = dist G u v := by
  obtain ⟨w,l,m,hw,hl,hm,e⟩ := S.split ha hb (dist_spec h).1
  have a := dist_spec (Exists.intro l hl)
  have b := dist_spec (Exists.intro m hm)
  have f := (dist_spec h).2 _ (within_join a.1 b.1)
  have := a.2 _ hl
  have := b.2 _ hm
  exact ⟨w,hw,⟨_,hl⟩,⟨_,hm⟩,by omega⟩
end Research.Lead