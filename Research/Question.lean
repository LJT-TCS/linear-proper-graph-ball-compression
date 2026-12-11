import Research.Definitions

namespace Research

/-- Project target: the ordinary proper treewidth question in Bourneuf et al., Section 9. -/
def Question : Prop :=
  ∃ K : Nat, 0 < K ∧ ∀ (n t : Nat), 1 ≤ n → ∀ G : Graph n,
    TreewidthAtMost G t → HasProperCompression G (K * (t + 1))

theorem question_iff_source_statement :
    Question ↔ LinearTreewidthCompressionConjecture := Iff.rfl

#check Question
#print axioms question_iff_source_statement

end Research
