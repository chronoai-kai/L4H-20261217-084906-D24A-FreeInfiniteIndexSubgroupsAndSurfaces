import Target
import Mathlib.Tactic

namespace WiltonCentralQuotient

private abbrev Z := Multiplicative ℤ

/-- An orientable surface presentation of positive genus maps onto the infinite cyclic group. -/
theorem orientable_surjects_integer (g : ℕ) (genus : 1 ≤ g) :
    ∃ f : PresentedGroup {orientableRelator g} →* Z, Function.Surjective f := by
  let i : Fin g := ⟨0, genus⟩
  let weight (_ : Fin g × Bool) : Z := Multiplicative.ofAdd 1
  have kills : ∀ r ∈ ({orientableRelator g} : Set (FreeGroup (Fin g × Bool))),
      FreeGroup.lift weight r = 1 := by
    intro r member
    rw [Set.mem_singleton_iff] at member
    subst r
    rw [orientableRelator, map_list_prod, List.map_map]
    apply List.prod_eq_one
    intro a ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
    simp [weight]
  let f := PresentedGroup.toGroup kills
  have image : f (PresentedGroup.of (i, false)) = Multiplicative.ofAdd 1 :=
    PresentedGroup.toGroup.of kills
  refine ⟨f, fun z => ⟨PresentedGroup.of (i, false) ^ z.toAdd, ?_⟩⟩
  rw [map_zpow, image]
  change Multiplicative.ofAdd (z.toAdd * 1) = z
  simp

/-- Opposite values on the first two generators give the integer character for the exact
nonorientable surface presentation, including genus two. -/
theorem nonorientable_surjects_integer (k : ℕ) (genus : 2 ≤ k) :
    ∃ f : PresentedGroup {nonorientableRelator k} →* Z, Function.Surjective f := by
  have form : k = (k - 2) + 2 := by omega
  generalize sub : k - 2 = d at form
  subst k
  let weight : Fin (d + 2) → Z :=
    Fin.cases (Multiplicative.ofAdd 1)
      (Fin.cases (Multiplicative.ofAdd (-1)) (fun _ => 1))
  have kills : ∀ r ∈ ({nonorientableRelator (d + 2)} : Set (FreeGroup (Fin (d + 2)))),
      FreeGroup.lift weight r = 1 := by
    intro r member
    rw [Set.mem_singleton_iff] at member
    subst r
    rw [nonorientableRelator, map_list_prod, List.map_map]
    have lifts : (fun i : Fin (d + 2) =>
        FreeGroup.lift weight (FreeGroup.of i ^ 2)) = fun i => weight i ^ 2 := by
      funext i
      rw [map_pow, FreeGroup.lift_apply_of]
    change ((List.finRange (d + 2)).map
      (fun i => FreeGroup.lift weight (FreeGroup.of i ^ 2))).prod = 1
    rw [lifts]
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
    have rest : ((List.finRange d).map
        ((fun i : Fin (d + 2) => weight i ^ 2) ∘ Fin.succ ∘ Fin.succ)).prod = 1 := by
      apply List.prod_eq_one
      intro z hz
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hz
      simp [weight]
    rw [Function.comp_assoc, rest, mul_one]
    change Multiplicative.ofAdd ((1 : ℤ) * 2 + (-1 : ℤ) * 2) = Multiplicative.ofAdd 0
    norm_num
  let f := PresentedGroup.toGroup kills
  have image : f (PresentedGroup.of (0 : Fin (d + 2))) = Multiplicative.ofAdd 1 :=
    PresentedGroup.toGroup.of kills
  refine ⟨f, fun z => ⟨PresentedGroup.of (0 : Fin (d + 2)) ^ z.toAdd, ?_⟩⟩
  rw [map_zpow, image]
  change Multiplicative.ofAdd (z.toAdd * 1) = z
  simp

theorem surface_surjects_integer {G : Type} [Group G] (surface : surfaceGroup G) :
    ∃ f : G →* Z, Function.Surjective f := by
  obtain ⟨g, small, ⟨e⟩⟩ | ⟨g, small, ⟨e⟩⟩ := surface
  · obtain ⟨f, onto⟩ := orientable_surjects_integer g small
    exact ⟨f.comp e.toMonoidHom, onto.comp e.surjective⟩
  · obtain ⟨f, onto⟩ := nonorientable_surjects_integer g small
    exact ⟨f.comp e.toMonoidHom, onto.comp e.surjective⟩

end WiltonCentralQuotient

#print axioms WiltonCentralQuotient.surface_surjects_integer
