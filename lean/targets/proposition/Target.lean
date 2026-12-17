import Mathlib.GroupTheory.FinitelyPresentedGroup
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.PresentedGroup

def orientableRelator (g : ℕ) : FreeGroup (Fin g × Bool) :=
  ((List.finRange g).map fun i =>
    let a : FreeGroup (Fin g × Bool) := FreeGroup.of (i, false)
    let b : FreeGroup (Fin g × Bool) := FreeGroup.of (i, true)
    a * b * a⁻¹ * b⁻¹).prod

def nonorientableRelator (k : ℕ) : FreeGroup (Fin k) :=
  ((List.finRange k).map fun i => FreeGroup.of i ^ 2).prod

def surfaceGroup (G : Type) [Group G] : Prop :=
  (∃ g : ℕ, 1 ≤ g ∧ Nonempty (G ≃* PresentedGroup {orientableRelator g})) ∨
  (∃ k : ℕ, 2 ≤ k ∧ Nonempty (G ≃* PresentedGroup {nonorientableRelator k}))

def wishpool_target_prop : Prop :=
  ∀ (G : Type) [Group G], Infinite G → Group.IsFinitelyPresented G →
    (∀ H : Subgroup G, H.index = 0 → IsFreeGroup H) →
    IsFreeGroup G ∨ surfaceGroup G