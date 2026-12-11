import Research.Proofs.A0031.Sweep
namespace Research.A0031.Sweep
open Lead
variable {a n t : Nat} {G : Graph n} (D : TreeDecomposition n t a G)
noncomputable def home (v : Fin n) := (D.vertex_covered v).choose
private theorem atHome (v : Fin n) : D.bags (home D v) v := (D.vertex_covered v).choose_spec

def band (u : Fin a) (lo hi : Nat) (i : Fin a) := rep D hi i = rep D hi u ∧ rep D lo i ≠ rep D lo u
def gates (u : Fin a) (lo hi : Nat) (v : Fin n) := D.bags (rep D hi u) v ∨ D.bags (rep D lo u) v
private theorem transport {m} {T : Graph m} (P : Fin m → Prop) (h : ∀ i j, T.adj i j → (P i ↔ P j))
    {k i j} (p : Within T k i j) : P i ↔ P j := by
  induction k generalizing i with
  | zero => cases p; rfl
  | succ _ ih => rcases p with p|⟨x,e,p⟩; exact ih p; exact (h _ _ e).trans (ih p)
private theorem stable {u i j v} (k) (e : ParentStep D.forest i j) (x : D.bags i v) (y : D.bags j v)
    (m : ¬D.bags (rep D k u) v) : rep D k i = rep D k u ↔ rep D k j = rep D k u := by
  rcases edge D e k with h|⟨p,q⟩
  · rw [h]
  · rw [p,q]; constructor <;> intro h <;> subst_vars <;> contradiction
private theorem stays {u lo hi i j v} (x : D.bags i v) (y : D.bags j v) (m : ¬gates D u lo hi v) :
    band D u lo hi i ↔ band D u lo hi j := by
  obtain ⟨_,walk⟩ := D.occurrences_connected v i j x y
  apply transport _ _ walk
  intro b c h
  have one {b c} (e : ParentStep D.forest b c) (hb : D.bags b v) (hc : D.bags c v) : band D u lo hi b ↔ band D u lo hi c :=
    and_congr (stable D hi e hb hc (fun g => m (.inl g))) (not_congr (stable D lo e hb hc (fun g => m (.inr g))))
  exact h.1.elim (fun e => one e h.2.1 h.2.2) (fun e => (one e h.2.2 h.2.1).symm)
noncomputable def cut (u : Fin a) (lo hi : Nat) : Cut G where
  left v := gates D u lo hi v ∨ band D u lo hi (home D v)
  right v := gates D u lo hi v ∨ ¬band D u lo hi (home D v)
  edge x y e := by
    obtain ⟨i,hx,hy⟩ := D.edge_covered x y e
    have side (v) (hv : D.bags i v) : gates D u lo hi v ∨ (band D u lo hi (home D v) ↔ band D u lo hi i) :=
      Classical.or_iff_not_imp_left.mpr (stays D (atHome D v) hv)
    by_cases r : band D u lo hi i
    · exact Or.inl ⟨(side _ hx).imp_right (·.mpr r),(side _ hy).imp_right (·.mpr r)⟩
    · exact Or.inr ⟨(side _ hx).imp_right (fun h b => r (h.mp b)),(side _ hy).imp_right (fun h b => r (h.mp b))⟩
private theorem card_le {X Y Z : VertexSet n} (h : ∀ x, X x → Y x ∨ Z x) : setCard X ≤ setCard Y + setCard Z := by
  classical
  unfold setCard; generalize List.finRange n = xs
  induction xs with
  | nil => simp
  | cons a xs ih => by_cases hx : X a <;> by_cases hy : Y a <;> by_cases hz : Z a <;> simp_all <;> first | omega | exact False.elim ((h a hx).elim hy hz)
theorem bound (u lo hi) : setCard (cut D u lo hi).wall ≤ 2*(t+1) := by
  have h := card_le (X := (cut D u lo hi).wall) (Y := D.bags (rep D hi u)) (Z := D.bags (rep D lo u)) (by
    intro x ⟨hg,hg'⟩; rcases hg with h|h; exact h; rcases hg' with g|g; exact g; contradiction)
  have := D.width_bound (rep D hi u); have := D.width_bound (rep D lo u); omega

theorem inside_home (v : Fin n) : (cut D (home D v) 0 0).left v := Or.inl (Or.inl (atHome D v))
end Research.A0031.Sweep