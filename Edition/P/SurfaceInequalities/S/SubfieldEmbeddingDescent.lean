/- Reading edition
Given an inclusion of images of two fields in the algebraic closure, constructs the
induced ring homomorphism and checks compatibility. Uses this to derive the below
statement from sum formulas.
-/

import P.SurfaceInequalities.N.NumberFieldPlacePrerequisites

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module NumberField Coordinates4
open scoped Classical

def descendElement {F E : Type} [Field F] [Field E] [Algebra F Qbar] [Algebra E Qbar]
    (h : IsInBaseField F ≤ IsInBaseField E) (a : F) : E :=
  Classical.choose (h (up a) ⟨a, rfl⟩)

theorem algebraMap_descendElement {F E : Type} [Field F] [Field E] [Algebra F Qbar] [Algebra E Qbar]
    (h : IsInBaseField F ≤ IsInBaseField E) (a : F) : algebraMap E Qbar (descendElement h a) = algebraMap F Qbar a :=
  Classical.choose_spec (h (up a) ⟨a, rfl⟩)

def descendRingHom {F E : Type} [Field F] [Field E] [Algebra F Qbar] [Algebra E Qbar]
    (h : IsInBaseField F ≤ IsInBaseField E) : F →+* E where
  toFun := descendElement h
  map_one' := (algebraMap E Qbar).injective (by rw [algebraMap_descendElement, map_one, map_one])
  map_mul' a b := (algebraMap E Qbar).injective (by
    rw [algebraMap_descendElement, map_mul, map_mul, algebraMap_descendElement, algebraMap_descendElement])
  map_zero' := (algebraMap E Qbar).injective (by rw [algebraMap_descendElement, map_zero, map_zero])
  map_add' a b := (algebraMap E Qbar).injective (by
    rw [algebraMap_descendElement, map_add, map_add, algebraMap_descendElement, algebraMap_descendElement])

theorem below_from_sum_formulas_holds : BelowFromSumFormulas := by
  intro hInitial hAux F _ _ _ E _ _ _ T h
  let : Algebra F E := (descendRingHom h).toAlgebra
  have : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  have hAlgMapTower : ∀ a : F, algebraMap E Qbar (algebraMap F E a) = algebraMap F Qbar a :=
    algebraMap_descendElement h
  have hrank : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    rw [← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
  obtain ⟨f, t, ht, hft, hS⟩ := hAux F E
  choose S hS hSumAux5 using hS
  refine ⟨fun v => v.comap (algebraMap F E), f, fun v => (t v : ℝ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    exact_mod_cast ht v
  · intro v a
    show T.inf v (algebraMap F Qbar a) = _
    rw [← hAlgMapTower, T.inf_eq]
    rfl
  · intro v a
    show T.fin v (algebraMap F Qbar a) = _
    rw [← hAlgMapTower, T.finPow, hft, Real.rpow_natCast]
  · intro l
    exact (S l).finite_toSet.subset (fun v hWitness => (hS l v).2 hWitness)
  · intro φ
    rw [hInitial F E φ, hrank]
    ring
  · intro φ hφ
    have hsupp :
        Function.support (fun v => (t v : ℝ) * φ (f v)) ⊆ ↑(hφ.toFinset.biUnion S) := by
      intro v hWitness
      have hNonzero : φ (f v) ≠ 0 := right_ne_zero_of_mul hWitness
      simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Set.Finite.mem_toFinset,
        Function.mem_support]
      exact ⟨f v, hNonzero, (hS _ v).2 rfl⟩
    rw [finsum_eq_sum_of_support_subset _ hsupp,
      finsum_eq_sum_of_support_subset φ (hφ.coe_toFinset.symm.subset), Finset.sum_biUnion]
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hl : ∀ v ∈ S l, (t v : ℝ) * φ (f v) = t v * φ l := fun v hWitness => by
        rw [(hS l v).1 hWitness]
      rw [Finset.sum_congr rfl hl, ← Finset.sum_mul, ← Nat.cast_sum, hSumAux5 l, hrank]
      ring
    · intro l _ l' _ hNonzero
      rw [Function.onFun, Finset.disjoint_left]
      intro v h1 h2
      exact hNonzero (((hS l v).1 h1).symm.trans ((hS l' v).1 h2))

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
