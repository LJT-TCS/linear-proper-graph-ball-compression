import Research.Proofs.Lead.CompactFibers
namespace Research.Compact.Triple
abbrev Triple n := Fin 3 → Fin n
variable {s : Sample n} {W : Triple n → VertexSet n} {a b : Triple n} {U V O T : VertexSet n}
structure Good (s : Sample n) (W : Triple n → VertexSet n) (a : Triple n) (U O : VertexSet n) : Prop where
  anchors : ∀ i, supp s (a i)
  pos : Subset U s.pos
  outside : ∀ x, s.pos x → (∀ i,a i ≠ x) → U x
  occ : Subset O (W a)
private def word : Nat → Nat → List Bool
  | 0,_ => []
  | d+1,x => decide (x%2=1) :: word d (x/2)
@[simp] private theorem width (d x : Nat) : (word d x).length = d := by
  induction d generalizing x <;> simp [word, *]
private theorem word_eq {d x y : Nat} (hx : x<2^d) (hy : y<2^d) (e : word d x=word d y) : x=y := by
  induction d generalizing x y with
  | zero => simp at *; omega
  | succ d ih =>
    simp only [word,List.cons.injEq,decide_eq_decide] at e
    simp only [Nat.pow_succ] at hx hy
    have := ih (by omega : x/2<2^d) (by omega : y/2<2^d) e.2
    rcases e with ⟨p,_⟩; omega
private theorem rank_eq {α : Type} [DecidableEq α] {l : List α} {x y : α} (hx : x ∈ l) (hy : y ∈ l) (h : l.idxOf x=l.idxOf y) : x=y := by
  induction l with
  | nil => simp at hx
  | cons z l ih => by_cases x=z <;> by_cases y=z <;> simp_all [List.idxOf_cons,Bool.cond_eq_ite,eq_comm (a := z)]
private noncomputable def slot (q : Nat) (s : Sample n) (U : VertexSet n) (x : Fin n) :=
  @decide (U x) (Classical.propDecidable _) :: word (q+2) ((elems (supp s)).idxOf x)
noncomputable def wire (q) (s : Sample n) (W : Triple n → VertexSet n) (a : Triple n) (U O : VertexSet n) :=
  slot q s U (a 0) ++ (slot q s U (a 1) ++ (slot q s U (a 2) ++ (elems (W a)).map (fun x => @decide (O x) (Classical.propDecidable _))))
theorem wire_length (q) : (wire q s W a U O).length = 3*(q+3)+setCard (W a) := by
  change _ = _+(elems _).length; simp [wire,slot]; omega

theorem wire_eq {q} (sz : sampleSize s ≤ 4*q+3) (g : Good s W a U O) (k : Good s W b V T)
    (eq : wire q s W a U O=wire q s W b V T) : a=b ∧ U=V ∧ O=T := by
  unfold wire at eq
  obtain ⟨e₀,eq⟩ := List.append_inj eq (by simp [slot])
  obtain ⟨e₁,eq⟩ := List.append_inj eq (by simp [slot])
  obtain ⟨e₂,eq⟩ := List.append_inj eq (by simp [slot])
  have E (i : Fin 3) : slot q s U (a i) = slot q s V (b i) := by
    match i with | ⟨0,_⟩ => exact e₀ | ⟨1,_⟩ => exact e₁ | ⟨2,_⟩ => exact e₂
  let l := elems (supp s)
  have bound (x) (mem : x ∈ l) : l.idxOf x < 2^(q+2) := by
    have := List.idxOf_lt_length_iff.mpr mem
    change l.length ≤ 4*q+3 at sz
    have := Nat.lt_two_pow_self (n := q)
    simp [Nat.pow_succ]; omega
  have ab : a=b := by
    funext i
    have ha := (mem_elems _ _).mpr (g.anchors i); have hb := (mem_elems _ _).mpr (k.anchors i)
    exact rank_eq ha hb (word_eq (bound _ ha) (bound _ hb) (List.cons.inj (E i)).2)
  subst b
  refine ⟨rfl,funext fun x => propext ?_,funext fun x => propext ?_⟩
  · by_cases ex : ∃ i,a i=x
    · obtain ⟨i,rfl⟩ := ex; simpa using (List.cons.inj (E i)).1
    · have no := not_exists.mp ex; exact ⟨fun hx => k.outside x (g.pos x hx) no,fun hx => g.outside x (k.pos x hx) no⟩
  · by_cases hx : W a x
    · simpa using List.map_inj_left.mp eq _ ((mem_elems _ _).mpr hx)
    · exact ⟨fun z => (hx (g.occ x z)).elim,fun z => (hx (k.occ x z)).elim⟩
end Research.Compact.Triple