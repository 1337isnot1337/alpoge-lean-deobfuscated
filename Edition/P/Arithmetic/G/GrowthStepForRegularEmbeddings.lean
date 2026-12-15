/- Reading edition
Combines monic relation vanishing transfer with a bound at the third growth iterate to
obtain a regular embedding estimate at the fourth iterate.
-/

import P.Arithmetic.S.SpanningSpecializationAlternative
import P.Arithmetic.S.SpanningBySpecializedJacobianMinors

noncomputable section
namespace ArithmeticCore.ExtendedVars.PointBounds2.PointBoundReduction
open MvPolynomial NumberField StatementData ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.FourPointHypotheses.RationalTangentConditions
open ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.SpanningSpecialization
open Fintype (card)

theorem embedding_bound_of_third_iterate : SpanningAlternativeOfSpecialization := by
  intro hgEq a G hG hnorm F γ σ _ _ _ _ _ s r g 𝒮 ρ c t ϑ H K _ _ T Θ hcard hsize hH hc hreg hT hRoot5 hMin2 E _ _ z
    t₀ hRatePos h hz hRegular10 hSpanEq7
  set d : Fin (card σ) × γ → F := fun p => z p.1 p.2
  set cF : γ ⊕ (Fin (card σ) × γ) → F := Sum.elim c d with hcF
  have hMapEq12 : ∀ (S : Type) [CommRing S] [Algebra F S], algebraMap F S ∘ cF =
      Sum.elim (algebraMap F S ∘ c) fun p : Fin (card σ) × γ => algebraMap F S (z p.1 p.2) := by
    intro S _ _
    rw [hcF, Sum.comp_elim]
    rfl
  obtain ⟨J, hIndexJ⟩ := (spanning_iff_exists_nonzero_minor 𝒮 hRegular10 _).1 hSpanEq7
  have hE : evalCoeffPoly (algebraMap F E ∘ cF) t₀ hRatePos (logDerivMinorPolynomial 𝒮 J) ≠ 0 := by
    rw [hMapEq12 E]
    exact (eval_minor_poly_eq_det 𝒮 _ (fun b k => algebraMap F E (z b k)) t₀ hRatePos J).trans_ne hIndexJ
  set W' := 𝒮.W.map (rename (Sum.map Sum.inl id : γ ⊕ Fin s → (γ ⊕ (Fin (card σ) × γ)) ⊕ Fin s)).toRingHom
  have hEvalBound4 : evalCoeffPoly (algebraMap F K ∘ cF) T Θ W' = 0 := by
    rw [hMapEq12 K, eval_coeff_poly_rename_extra_params]
    exact hRoot5
  have hMapTheta2 : FrameSpecialization.IsMinimalForEvaluation (algebraMap F K ∘ cF) T Θ W' := hMin2 _ d
  have hWBound : evalCoeffPoly (algebraMap F E ∘ cF) t₀ hRatePos W' = 0 := by
    rw [hMapEq12 E, eval_coeff_poly_rename_extra_params]
    exact hRegular10.1
  have hK : evalCoeffPoly (algebraMap F K ∘ cF) T Θ (logDerivMinorPolynomial 𝒮 J) ≠ 0 := fun h0 =>
    hE (hgEq F _ (Fin s) K E cF T Θ W' (logDerivMinorPolynomial 𝒮 J) hT (𝒮.monic.map _) hMapTheta2 hEvalBound4 h0 t₀ hRatePos hWBound)
  have hCardBound := minor_degree_bound_le_base_growth (g := g) (show card σ ≤ a by omega)
  have hGg := hG.2 g
  have hγ := hsize.1
  have hCardLe : card (γ ⊕ (Fin (card σ) × γ)) ≤ G g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have := Nat.mul_le_mul_left (card σ) hγ
    omega
  have hWBound2 : UnivariateCoefficientBound (G g) W' := univariate_coefficient_bound_mono (by nlinarith) (univariate_coefficient_bound_map_rename _ hsize.2.1)
  have hfb : UnivariateCoefficientBound (G g) (logDerivMinorPolynomial 𝒮 J) := univariate_coefficient_bound_mono (by omega) (univariate_bound_minor_poly 𝒮 hsize J)
  have hHReal : 1 ≤ H + |h| := by linarith [abs_nonneg h]
  have hc' : ∀ k, ht (cF k) ≤ H + |h| := by
    rintro (k | p)
    · exact (hc k).trans (by linarith [abs_nonneg h])
    · exact (hz p.1 p.2).trans (by linarith [le_abs_self h])
  have hW3 : evalCoeffPoly cF t ϑ W' = 0 := by
    rw [hcF, eval_coeff_poly_rename_extra_params]
    exact hreg.1
  rcases hnorm F _ s (G g) W' (logDerivMinorPolynomial 𝒮 J) cF (H + |h|) K T Θ t ϑ hCardLe (𝒮.monic.map _) hWBound2 hfb hHReal hc' hT hEvalBound4
    hMapTheta2 hK hW3 with hrel | hNonzero
  · left
    rwa [← Function.iterate_succ_apply G 3 g] at hrel
  · right
    exact (spanning_iff_exists_nonzero_minor 𝒮 hreg _).2 ⟨J, (eval_minor_poly_eq_det 𝒮 c z t ϑ J).symm.trans_ne hNonzero⟩

end ArithmeticCore.ExtendedVars.PointBounds2.PointBoundReduction
