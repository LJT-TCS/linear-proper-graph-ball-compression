import Research.Proofs.Lead.CompactCard
namespace Research.Compact
abbrev Msg n := Sample n × List Bool
def supp (s : Sample n) (x : Fin n) := s.pos x ∨ s.neg x
private def blank : Sample n := ⟨fun _ => False, fun _ => False, fun _ h => h.1⟩
/-- To decode, choose any origin of the same message. Origins need not be unique. -/
theorem of_fibers {G : Graph n} (base : Fin n) {I : Type} (msg : I → Msg n) (out : I → VertexSet n)
    (proper : ∀ i, IsBall G (out i)) {k b : Nat}
    (supply : ∀ s, Realizable G s → (∃ x,s.pos x) → ∃ i,
      (∃ x, supp (msg i).1 x) ∧ Subsample s (msg i).1 ∧ sampleSize (msg i).1 ≤ k ∧
      (msg i).2.length ≤ b ∧ ∀ j, msg j = msg i → Realizes (out j) s) :
    Nonempty (ProperCompression n G k b) := by
  classical
  let D (m : Msg n) : VertexSet n := if e : (∃ x,supp m.1 x) ∧ ∃ i,msg i=m then out e.2.choose else fun _ => False
  have get (s : Sample n) (hs : Realizable G s) : ∃ m : Msg n,
      Subsample s m.1 ∧ sampleSize m.1 ≤ k ∧ m.2.length ≤ b ∧ Realizes (D m) s := by
    by_cases hp : ∃ x,s.pos x
    · obtain ⟨i,ne,ret,pt,bi,all⟩ := supply s hs hp
      refine ⟨msg i,ret,pt,bi,?_⟩
      have e : (∃ x,supp (msg i).1 x) ∧ ∃ j,msg j=msg i := ⟨ne,i,rfl⟩
      simpa only [D,dif_pos e] using all e.2.choose e.2.choose_spec
    · refine ⟨(blank,[]),⟨fun _ h => h.elim,fun _ h => h.elim⟩,?_,Nat.zero_le _,?_⟩
      · exact Nat.le_trans (card_cover _ [] (fun _ h => h.elim False.elim False.elim)) (Nat.zero_le k)
      · have no : ¬ ∃ x,supp (blank : Sample n) x := by simp [supp,blank]
        simp only [D,no,false_and,dif_neg,not_false_eq_true]
        exact ⟨fun x hx => (hp ⟨x,hx⟩).elim,fun _ _ h => h⟩
  let C (s : Sample n) := if h : Realizable G s then (get s h).choose else (blank,[])
  have ok (s : Sample n) (h : Realizable G s) : Subsample s (C s).1 ∧ sampleSize (C s).1 ≤ k ∧ (C s).2.length ≤ b ∧ Realizes (D (C s)) s := by
    simpa only [C,dif_pos h] using (get s h).choose_spec
  refine ⟨⟨C,D,fun s h => (ok s h).1,fun s h => (ok s h).2.1,fun s h => (ok s h).2.2.1,fun s h => (ok s h).2.2.2,?_⟩⟩
  intro m; unfold D; split
  · exact proper _
  · exact empty_ball G base
end Research.Compact