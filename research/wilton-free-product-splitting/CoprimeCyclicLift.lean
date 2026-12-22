import Mathlib

namespace Wilton

open scoped BigOperators

def cyclicRelationMap (m a : ℤ) : (ℤ × ℤ) →+ ℤ where
  toFun x := a * x.1 + m * x.2
  map_zero' := by simp
  map_add' x y := by change a * (x.1 + y.1) + m * (x.2 + y.2) = _; ring

theorem cyclicRelationMap_surjective {m a : ℤ} (primitive : IsCoprime a m) :
    Function.Surjective (cyclicRelationMap m a) := by
  obtain ⟨u, v, bezout⟩ := primitive
  intro n
  refine ⟨(n*u,n*v), ?_⟩
  change a * (n*u) + m * (n*v) = n
  linear_combination n * bezout

theorem cyclicRelationMap_ker {m a : ℤ} (primitive : IsCoprime a m) :
    (cyclicRelationMap m a).ker = AddSubgroup.zmultiples (m, -a) := by
  obtain ⟨u, v, bezout⟩ := primitive
  ext x
  rw [AddMonoidHom.mem_ker, AddSubgroup.mem_zmultiples_iff]
  change a*x.1 + m*x.2 = 0 ↔ ∃ k : ℤ, k • (m, -a) = x
  constructor
  · intro h
    refine ⟨v*x.1-u*x.2, Prod.ext ?_ ?_⟩
    · change (v*x.1-u*x.2) * m = x.1
      linear_combination x.1 * bezout - u * h
    · change (v*x.1-u*x.2) * (-a) = x.2
      linear_combination x.2 * bezout - v * h
  · rintro ⟨k, rfl⟩
    change a*(k*m) + m*(k*(-a)) = 0
    ring

/-- The abelian presentation with one primitive relation is infinite cyclic. -/
noncomputable def coprime_cyclic_lift {m a : ℤ} (primitive : IsCoprime a m) :
    ((ℤ × ℤ) ⧸ AddSubgroup.zmultiples (m, -a)) ≃+ ℤ := by
  rw [← cyclicRelationMap_ker primitive]
  exact QuotientAddGroup.quotientKerEquivOfSurjective (cyclicRelationMap m a)
    (cyclicRelationMap_surjective primitive)

/-- Repeated multiplication of a normalized section accumulates the cocycle
values along the powers of the quotient element. -/
theorem section_power {Q E : Type*} [Group Q] [Group E]
    (central : Multiplicative ℤ →* E) (sectionLift : Q → E) (cocycle : Q → Q → ℤ)
    (normalized : sectionLift 1 = 1)
    (multiply : ∀ x y, sectionLift x * sectionLift y =
      central (Multiplicative.ofAdd (cocycle x y)) * sectionLift (x*y))
    (x : Q) (n : ℕ) :
    sectionLift x ^ n =
      central (Multiplicative.ofAdd (∑ i ∈ Finset.range n, cocycle (x^i) x)) *
        sectionLift (x^n) := by
  induction n with
  | zero => simp [normalized]
  | succ n ih =>
    rw [pow_succ (sectionLift x), ih, mul_assoc, multiply (x^n) x,
      ← mul_assoc, ← map_mul, Finset.sum_range_succ, pow_succ x]
    rfl

theorem lift_power_of_cyclic_relation {Q E : Type*} [Group Q] [Group E]
    (central : Multiplicative ℤ →* E) (sectionLift : Q → E) (cocycle : Q → Q → ℤ)
    (normalized : sectionLift 1 = 1)
    (multiply : ∀ x y, sectionLift x * sectionLift y =
      central (Multiplicative.ofAdd (cocycle x y)) * sectionLift (x*y))
    {x : Q} {m : ℕ} (horder : x^m = 1) :
    sectionLift x ^ m =
      central (Multiplicative.ofAdd (∑ i ∈ Finset.range m, cocycle (x^i) x)) := by
  rw [section_power central sectionLift cocycle normalized multiply x m, horder, normalized, mul_one]

end Wilton
