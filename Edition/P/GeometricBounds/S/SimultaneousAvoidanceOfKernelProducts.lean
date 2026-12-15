/- Reading edition
Uses transcendence avoidance to choose a single basis perturbation that avoids every
scalar class modulo products of kernel powers satisfying the rank and spanning conditions.
-/

import P.GeometricBounds.C.CountableFieldsForPointEvaluations

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

theorem exists_coeffs_not_mem_ker_pow (basisCriterion : TranscendenceAvoidance) {ι A : Type} [CommRing A] [Algebra ℂ A] [Countable ι] (e : Module.Basis ι ℂ A)
    (ψ : A) (hψ : ∀ y : A, ∃ p : ℂ[X][X], p.Monic ∧ p.eval₂ (aeval ψ : ℂ[X] →ₐ[ℂ] A).toRingHom y = 0)
    (s : Finset ι) (i₀ : ι) : ∃ a : s → ℂ, ∀ (x x' : A →ₐ[ℂ] ℂ) (m n δ : ℕ),
      Module.rank ℂ (A ⧸ RingHom.ker x ^ m * RingHom.ker x' ^ n) = (δ + 1 : ℕ) → ({x, x'} : Set _).ncard < δ →
      Subalgebra.toSubmodule (preimageScalars (RingHom.ker x ^ m * RingHom.ker x' ^ n)) ⊔ Submodule.span ℂ (e '' s) = ⊤ →
      ∀ β : ℂ, e i₀ + ∑ i : s, a i • e i - algebraMap ℂ A β ∉ RingHom.ker x ^ m * RingHom.ker x' ^ n := by
  obtain ⟨K₀, hK, h₁, hm, hS⟩ := exists_countable_field_eval_trdeg_le e ψ hψ
  obtain ⟨a, ha⟩ := exists_algebraicIndependent2 K₀ hK s
  refine ⟨a, fun x x' m n δ hr hδ hsup β hβ => ?_⟩
  obtain ⟨K₁, hFieldSpec, hx⟩ := hS {x, x'} (toFinite _)
  have hle : ∀ y, HasCoordsIn e K₀ y → HasCoordsIn e K₁.toSubfield y := fun y hy i => K₁.algebraMap_mem ⟨_, hy i⟩
  have hFieldAux := span_scalar_mod_ideal_eq (hle _ h₁) (ker_pow_mul_ker_pow_spanned (hle _ h₁) (fun i j => hle _ (hm i j))
    x x' (hx x (by simp)) (hx x' (by simp)) m n)
  refine basisCriterion ι A e K₀ K₁ {w | w ∈ preimageScalars (RingHom.ker x ^ m * RingHom.ker x' ^ n) ∧ HasCoordsIn e K₁.toSubfield w}
    s i₀ a δ ha (fun w hw => hw.2) (hFieldSpec.trans_lt (by exact_mod_cast hδ))
    (by rw [hFieldAux, rank_quotient_scalar_mod_ideal hr]) (by rw [hFieldAux, hsup]) ?_
  rw [hFieldAux]
  exact mem_scalar_mod_ideal_iff.2 ⟨β, hβ⟩

end ArithmeticCore.MilnorWood2.LaurentBasics
