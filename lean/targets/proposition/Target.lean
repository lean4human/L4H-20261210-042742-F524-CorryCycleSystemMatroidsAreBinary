import Mathlib

universe u

/-- A circuit is an inclusion-minimal dependent subset of the ground set. -/
def CorryConjecture62.IsCircuit {α : Type u} (M : Matroid α) (C : Set α) : Prop :=
  C ⊆ M.E ∧ ¬ M.Indep C ∧ (∀ D : Set α, D ⊂ C → M.Indep D)

/-- A cycle is a union of circuits. -/
def CorryConjecture62.IsCycle {α : Type u} (M : Matroid α) (C : Set α) : Prop :=
  ∀ e ∈ C, ∃ D, CorryConjecture62.IsCircuit M D ∧ e ∈ D ∧ D ⊆ C

/-- The elements that occur in exactly one member of the family. -/
def CorryConjecture62.uniqueUnion {α : Type u} (F : Set (Set α)) : Set α :=
  {e | ∃! C, C ∈ F ∧ e ∈ C}

/-- A family of cycles of size equal to the corank with dependent nonempty subfamily unions
    taken using the unique union operation. -/
def CorryConjecture62.IsCycleSystem {α : Type u} (M : Matroid α)
    (F : Set (Set α)) : Prop :=
  F.Finite ∧
    (∃ B : Set α, M.IsBase B ∧ F.ncard = M.E.ncard - B.ncard) ∧
    (∀ C ∈ F, CorryConjecture62.IsCycle M C) ∧
    (∀ S ⊆ F, S.Nonempty → ¬ M.Indep (CorryConjecture62.uniqueUnion S))

/-- Independent ground subsets are exactly the linearly independent families of columns. -/
def CorryConjecture62.IsBinary {α : Type u} (M : Matroid α) : Prop :=
  ∃ d : ℕ, ∃ v : α → (Fin d → ZMod 2),
    ∀ I : Set α, I ⊆ M.E →
      (M.Indep I ↔ LinearIndependent (ZMod 2) (fun e : I => v (e : α)))

/-- Corry et al., Conjecture 6.2 in arXiv:2509.11460v1. -/
def wishpool_target_prop : Prop :=
  ∀ (α : Type u) (M : Matroid α), M.E.Finite →
    (∃ F : Set (Set α), CorryConjecture62.IsCycleSystem M F) →
    CorryConjecture62.IsBinary M
