import Std

namespace Research

abbrev VertexSet (n : Nat) := Fin n → Prop

noncomputable def setCard {n : Nat} (S : VertexSet n) : Nat := by
  classical
  exact ((List.finRange n).filter fun v => decide (S v)).length

def Subset {n : Nat} (S T : VertexSet n) : Prop := ∀ v, S v → T v

structure Graph (n : Nat) where
  adj : Fin n → Fin n → Prop
  symmetric : ∀ u v, adj u v → adj v u
  loopless : ∀ v, ¬ adj v v

/-- Existence of a walk of length AT MOST r; unreachable vertices are never added. -/
def Within {n : Nat} (G : Graph n) : Nat → Fin n → Fin n → Prop
  | 0, u, v => u = v
  | r + 1, u, v => Within G r u v ∨ ∃ x, G.adj u x ∧ Within G r x v

/-- Integer radii match the source: negative radii give the empty ball. -/
def Ball {n : Nat} (G : Graph n) (c : Fin n) (r : Int) : VertexSet n :=
  fun v => 0 ≤ r ∧ Within G r.toNat c v

def IsBall {n : Nat} (G : Graph n) (B : VertexSet n) : Prop :=
  ∃ c : Fin n, ∃ r : Int, ∀ v, B v ↔ Ball G c r v

structure Sample (n : Nat) where
  pos : VertexSet n
  neg : VertexSet n
  disjoint : ∀ v, ¬ (pos v ∧ neg v)

def Realizes {n : Nat} (B : VertexSet n) (s : Sample n) : Prop :=
  Subset s.pos B ∧ ∀ v, s.neg v → ¬ B v

def Realizable {n : Nat} (G : Graph n) (s : Sample n) : Prop :=
  ∃ B, IsBall G B ∧ Realizes B s

def Subsample {n : Nat} (s small : Sample n) : Prop :=
  Subset small.pos s.pos ∧ Subset small.neg s.neg

noncomputable def sampleSize {n : Nat} (s : Sample n) : Nat :=
  setCard (fun v => s.pos v ∨ s.neg v)

/-- Fixed functions for the WHOLE class of balls of G, not one decoder per sample.
The retained positive/negative sets are UNORDERED. Every auxiliary bit is counted.
The functions are total extensions outside realizable samples, a harmless convention
for nonempty graphs since an empty ball is always available. -/
structure ProperCompression (n : Nat) (G : Graph n) (k b : Nat) where
  compress : Sample n → Sample n × List Bool
  reconstruct : Sample n × List Bool → VertexSet n
  retained : ∀ s, Realizable G s → Subsample s (compress s).1
  points_bound : ∀ s, Realizable G s → sampleSize (compress s).1 ≤ k
  bits_bound : ∀ s, Realizable G s → (compress s).2.length ≤ b
  correct : ∀ s, Realizable G s → Realizes (reconstruct (compress s)) s
  proper : ∀ z, IsBall G (reconstruct z)

def HasProperCompression {n : Nat} (G : Graph n) (budget : Nat) : Prop :=
  ∃ k b : Nat, k + b ≤ budget ∧ Nonempty (ProperCompression n G k b)

/-- A rooted forest encoded by optional parents and strictly increasing depths.
Roots have depth 0; children have parent depth + 1; depths are < t.
Thus t counts VERTICES on a root-to-leaf path, the standard treedepth convention. -/
structure ForestWitness (n t : Nat) where
  parent : Fin n → Option (Fin n)
  depth : Fin n → Nat
  depth_lt : ∀ v, depth v < t
  root_depth : ∀ v, parent v = none → depth v = 0
  parent_depth : ∀ u v, parent v = some u → depth v = depth u + 1

def ParentStep {n t : Nat} (F : ForestWitness n t) (u v : Fin n) : Prop :=
  F.parent v = some u

inductive StrictAncestor {n t : Nat} (F : ForestWitness n t) : Fin n → Fin n → Prop
  | parent {u v} : ParentStep F u v → StrictAncestor F u v
  | trans {u v w} : StrictAncestor F u v → StrictAncestor F v w → StrictAncestor F u w

def ForestCovers {n t : Nat} (F : ForestWitness n t) (G : Graph n) : Prop :=
  ∀ u v, G.adj u v → StrictAncestor F u v ∨ StrictAncestor F v u

def TreedepthAtMost {n : Nat} (G : Graph n) (t : Nat) : Prop :=
  ∃ F : ForestWitness n t, ForestCovers F G

/-- The former intermediate target, suggested by Section 9 of Bourneuf et al.
Its exact open status was not independently established; retained as background.
One absolute K must work for every n, t, and G. n>=1 avoids the empty concept class. -/
def LinearTreedepthCompressionConjecture : Prop :=
  ∃ K : Nat, 0 < K ∧ ∀ (n t : Nat), 1 ≤ n → ∀ G : Graph n,
    TreedepthAtMost G t → HasProperCompression G (K * (t + 1))

/-- Tree decompositions are encoded by a nonempty finite index set and a tree.
For connectivity of each occurrence set, paths must stay inside that set. -/
def ConnectedInside {a : Nat} (T : Graph a) (S : VertexSet a) : Prop :=
  ∀ u v, S u → S v →
    ∃ r, Within (Graph.mk
      (fun x y => T.adj x y ∧ S x ∧ S y)
      (by intro x y h; exact ⟨T.symmetric x y h.1, h.2.2, h.2.1⟩)
      (by intro x h; exact T.loopless x h.1)) r u v

/-- Tree via unique simple paths is unnecessary here: a parent forest with one
root supplies a finite connected acyclic index graph explicitly. -/
structure TreeDecomposition (n t a : Nat) (G : Graph n) where
  forest : ForestWitness a a
  root : Fin a
  root_unique : ∀ v, forest.parent v = none ↔ v = root
  bags : Fin a → VertexSet n
  vertex_covered : ∀ v, ∃ i, bags i v
  edge_covered : ∀ u v, G.adj u v → ∃ i, bags i u ∧ bags i v
  width_bound : ∀ i, setCard (bags i) ≤ t + 1
  occurrences_connected : ∀ v, ConnectedInside
    (Graph.mk
      (fun i j => ParentStep forest i j ∨ ParentStep forest j i)
      (by intro i j h; exact h.symm)
      (by
        intro i h
        cases h with
        | inl h => have := forest.parent_depth i i h; omega
        | inr h => have := forest.parent_depth i i h; omega))
    (fun i => bags i v)

def TreewidthAtMost {n : Nat} (G : Graph n) (t : Nat) : Prop :=
  ∃ a : Nat, Nonempty (TreeDecomposition n t a G)

/-- The selected treewidth question explicitly posed in the source, Section 9. -/
def LinearTreewidthCompressionConjecture : Prop :=
  ∃ K : Nat, 0 < K ∧ ∀ (n t : Nat), 1 ≤ n → ∀ G : Graph n,
    TreewidthAtMost G t → HasProperCompression G (K * (t + 1))

end Research
