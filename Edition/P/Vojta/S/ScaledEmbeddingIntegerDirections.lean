/- Reading edition
Proves `GenericSpanningTransfer` by transferring a nonzero minor from an auxiliary
field to the original field. Regularity and minimality for the combined rational
coefficients identify the two evaluations. The name `hLe` is the defining equation
for `combinedCoeffs`, not an inequality.
-/

import P.Vojta.S.ScaledTangentGeneratorsAndPlaceBounds
import P.Arithmetic.S.SpanningBySpecializedJacobianMinors

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.SpanningSpecialization
open Fintype (card)

theorem integer_directions_of_scaled_witnesses : GenericSpanningTransfer := by
  intro K γ σ _ _ _ _ _ s r 𝒮 c t ϑ ξ z ⟨hT, hMin, hreg, _⟩ ⟨E, _, _, t₀, theta, hRegular, hSpanEq⟩
  set combinedCoeffs : γ ⊕ (Fin (card σ) × γ) → ℚ := Sum.elim c fun p => (z p.1 p.2 : ℚ) with hLe
  have hMapComp : ∀ (F : Type) [Field F] [CharZero F], algebraMap ℚ F ∘ combinedCoeffs =
      Sum.elim (algebraMap ℚ F ∘ c) fun p : Fin (card σ) × γ => (z p.1 p.2 : F) := by
    intro F _ _
    rw [hLe, Sum.comp_elim]
    congr 1
    funext p
    simp
  obtain ⟨J, hJ⟩ := (spanning_iff_exists_nonzero_minor 𝒮 hRegular _).1 hSpanEq
  have hE : evalCoeffPoly (algebraMap ℚ E ∘ combinedCoeffs) t₀ theta (logDerivMinorPolynomial 𝒮 J) ≠ 0 := by
    rw [hMapComp E]
    exact (eval_minor_poly_eq_det 𝒮 _ (fun b k => (z b k : E)) t₀ theta J).trans_ne hJ
  set W' := 𝒮.W.map (rename (Sum.map Sum.inl id : γ ⊕ Fin s → (γ ⊕ (Fin (card σ) × γ)) ⊕ Fin s)).toRingHom
  have hEvalZero : evalCoeffPoly (algebraMap ℚ K ∘ combinedCoeffs) t ϑ W' = 0 := by
    rw [hMapComp K, eval_coeff_poly_rename_extra_params]
    exact hreg.1
  have hMinimal : Derivations2.IsMinimalForEvaluation (algebraMap ℚ K ∘ combinedCoeffs) t ϑ W' := by
    rw [hMapComp K]
    exact minimal_at_root_add_int_params z 𝒮.monic hMin
  have hEvalZeroE : evalCoeffPoly (algebraMap ℚ E ∘ combinedCoeffs) t₀ theta W' = 0 := by
    rw [hMapComp E, eval_coeff_poly_rename_extra_params]
    exact hRegular.1
  have hK := generic_ne_zero_of_specialized_ne_zero combinedCoeffs (logDerivMinorPolynomial 𝒮 J) (𝒮.monic.map _) hT hEvalZero hMinimal hEvalZeroE hE
  rw [hMapComp K] at hK
  exact (spanning_iff_exists_nonzero_minor 𝒮 hreg _).2 ⟨J, (eval_minor_poly_eq_det 𝒮 _ (fun b k => (z b k : K)) t ϑ J).symm.trans_ne hK⟩

end ArithmeticCore.V.AtlasAssembly
