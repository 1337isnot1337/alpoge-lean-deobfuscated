/- Reading edition
Uses that a nonzero algebraic integer has Galois norm at least one to bound the total
decay exponents of its conjugates by d·|G|·log C.
-/

import Mathlib
import P.AdditionalResults.T.ThetaTranscendenceProofStatements
set_option autoImplicit false

namespace ThetaMatrixArithmetic

open Finset

private lemma one_le_prod_norm_galois_conj (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    [IsGalois ℚ K] (D : K) (hD : D ≠ 0) (hint : IsIntegral ℤ D) :
    1 ≤ ∏ σ : K ≃ₐ[ℚ] K, ‖(σ D : ℂ)‖ := by
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_norm ℚ hint)
  have hZNeZero : z ≠ 0 := by
    rintro rfl
    exact (Algebra.norm_ne_zero_iff.2 hD) (by rw [← hz]; simp)
  have key : ((z : ℚ) : ℂ) = ∏ σ : K ≃ₐ[ℚ] K, (σ D : ℂ) := by
    have h := Algebra.norm_eq_prod_automorphisms ℚ D
    rw [← hz] at h
    have h' := congrArg (fun x : K => (x : ℂ)) h
    simpa using h'
  rw [← norm_prod, ← key]
  have : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hZNeZero
  simpa using this

private lemma card_fiber_le_card_ker2 {G H : Type} [Group G] [Fintype G] [Group H] [DecidableEq H]
    (s : G →* H) (σ : H) :
    ((univ : Finset G).filter fun γ => s γ = σ).card ≤ Nat.card s.ker := by
  classical
  rcases ((univ : Finset G).filter fun γ => s γ = σ).eq_empty_or_nonempty with h | ⟨γ₀, hGammaZero5⟩
  · simp [h]
  · have hk : Nat.card s.ker = ((univ : Finset G).filter fun γ => s γ = 1).card := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun γ => MonoidHom.mem_ker)
    rw [hk]
    refine card_le_card_of_injOn (fun γ => γ₀⁻¹ * γ) ?_ ?_
    · intro γ hγ
      simp only [mem_coe, mem_univ, true_and, mem_filter] at hGammaZero5 hγ ⊢
      rw [map_mul, map_inv, hGammaZero5, hγ, inv_mul_cancel]
    · intro a _ b _ hab
      exact mul_left_cancel hab

theorem substitutionDerivativeSystem_holds : SubstitutionDerivativeSystem := by
  intro K _ _ G _ _ s d D C g hg2 hD hint hC hconj hγ
  classical
  have hCPos : 0 < C := by linarith
  have hpos : ∀ σ : K ≃ₐ[ℚ] K, 0 < ‖(σ D : ℂ)‖ := by
    intro σ
    rw [norm_pos_iff]
    intro h
    have h' : σ D = 0 := by exact_mod_cast h
    exact hD (by simpa using h')
  set F : (K ≃ₐ[ℚ] K) → ℝ := fun σ => Real.log C - Real.log ‖(σ D : ℂ)‖ with hF
  have hF0 : ∀ σ, 0 ≤ F σ := fun σ => sub_nonneg.2 (Real.log_le_log (hpos σ) (hconj σ))
  have hSumFBound : ∑ σ, F σ ≤ Module.finrank ℚ K * Real.log C := by
    have hSumLogNonneg : 0 ≤ ∑ σ : K ≃ₐ[ℚ] K, Real.log ‖(σ D : ℂ)‖ := by
      rw [← Real.log_prod (fun σ _ => (hpos σ).ne')]
      exact Real.log_nonneg (one_le_prod_norm_galois_conj K D hD hint)
    have hcard : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ) = Module.finrank ℚ K := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
    simp only [hF, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hcard]
    linarith
  have hg : ∀ γ, g γ ≤ F (s γ) := by
    intro γ
    have h := Real.log_le_log (hpos (s γ)) (hγ γ)
    rw [Real.log_mul hCPos.ne' (Real.exp_pos _).ne', Real.log_exp] at h
    simp only [hF]
    linarith
  have hSumKerBound : ∑ γ, F (s γ) ≤ Nat.card s.ker * ∑ σ, F σ := by
    rw [← sum_fiberwise (univ : Finset G) s (fun γ => F (s γ)), mul_sum]
    refine sum_le_sum fun σ _ => ?_
    have : ∑ γ ∈ (univ : Finset G) with s γ = σ, F (s γ) =
        ((univ : Finset G).filter fun γ => s γ = σ).card * F σ := by
      rw [sum_congr rfl fun γ hγ => by rw [(mem_filter.1 hγ).2], sum_const, nsmul_eq_mul]
    rw [this]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_fiber_le_card_ker2 s σ) (hF0 σ)
  have hGcard : Nat.card G = Nat.card s.ker * Nat.card s.range := by
    rw [← Subgroup.index_ker, Subgroup.card_mul_index]
  have hCardBound : ((Nat.card s.ker : ℝ) * Module.finrank ℚ K) ≤ d * Nat.card G := by
    have : Nat.card s.ker * Module.finrank ℚ K ≤ d * Nat.card G := by
      rw [hGcard]
      calc Nat.card s.ker * Module.finrank ℚ K ≤ Nat.card s.ker * (d * Nat.card s.range) :=
            Nat.mul_le_mul_left _ hg2
        _ = d * (Nat.card s.ker * Nat.card s.range) := by ring
    exact_mod_cast this
  have hLogCNonneg : 0 ≤ Real.log C := Real.log_nonneg hC
  calc ∑ γ, g γ ≤ ∑ γ, F (s γ) := sum_le_sum fun γ _ => hg γ
    _ ≤ Nat.card s.ker * ∑ σ, F σ := hSumKerBound
    _ ≤ Nat.card s.ker * (Module.finrank ℚ K * Real.log C) :=
        mul_le_mul_of_nonneg_left hSumFBound (Nat.cast_nonneg _)
    _ = (Nat.card s.ker * Module.finrank ℚ K) * Real.log C := by ring
    _ ≤ d * Nat.card G * Real.log C := mul_le_mul_of_nonneg_right hCardBound hLogCNonneg

end ThetaMatrixArithmetic
