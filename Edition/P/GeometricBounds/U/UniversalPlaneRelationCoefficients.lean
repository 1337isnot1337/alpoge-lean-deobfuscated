/- Reading edition
Shows the coefficients of the plane relation between monic-pole elements are given by
universal expressions in the base ring, so every specialization through a ring map yields
exactly those coefficients.
-/

import P.GeometricBounds.D.DistinctPoleResiduesAndCoefficients

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

theorem exists_universal_relation_coeffs {R : Type} [CommRing R] {k : ℕ} {φ f : R⸨X⸩} (hφ : IsMonicPole k φ) (hf : IsMonicPole (k + 1) f) :
    ∃ e : BelowDiagonalPairs k → R, ∀ (ρ : R →+* ℂ) (A : Subalgebra ℂ ℂ⸨X⸩) (φ' f' : A) (c : BelowDiagonalPairs k → ℂ), φ'.1 = φ.map ρ →
      f'.1 = f.map ρ → residualTerm c φ' f' = 0 → c = ρ ∘ e := by
  obtain ⟨e, he⟩ := exists_coeffs_cancel (s := Finset.univ) lossWeight_injective.injOn
    (fun p _ => isMonicPole_monomial hφ hf p) (f ^ k - φ ^ (k + 1))
  refine ⟨e, fun ρ A φ' f' c h₁ h₂ h₃ => funext fun p => (sub_eq_zero.1 ?_).symm⟩
  have h₄ := (coe_curveRelation c φ' f').symm.trans (congrArg Subtype.val h₃)
  rw [h₁, h₂] at h₄
  refine coeff_zero_of_sum_coeff_zero (s := Finset.univ) (m := -1) (c := fun p => (ρ ∘ e) p - c p) lossWeight_injective.injOn
    (fun p _ => isMonicPole_monomial (hφ.map ρ) (hf.map ρ) p) (fun q hq _ => ?_) p (Finset.mem_univ p) (by omega)
  have h₅ : ∑ j : BelowDiagonalPairs k, ((ρ ∘ e) j - c j) • (φ.map ρ ^ (j.1.1 : ℕ) * f.map ρ ^ (j.1.2 : ℕ)) =
      laurentMap4 ρ (f ^ k - φ ^ (k + 1) + ∑ j : BelowDiagonalPairs k, e j • (φ ^ (j.1.1 : ℕ) * f ^ (j.1.2 : ℕ))) := by
    simp only [map_add, map_sub, map_sum, mapLattice_smul, map_mul, map_pow, sub_smul, Finset.sum_sub_distrib,
      Function.comp_apply]
    simp only [laurentMap_apply]
    rw [eq_neg_of_add_eq_zero_left h₄]
    abel
  rw [h₅, laurentMap_apply, HahnSeries.map_coeff, he q hq, map_zero]

end ArithmeticCore.MilnorWood2.LaurentBasics
