/- Reading edition
Combines the Witt determinant vanishing criterion, constant-coefficient nonvanishing and
polynomial naturality to derive the norm divisibility statement with an explicit constant.
-/

module
public import P.Arithmetic.W.WittAuxiliaryNormDivisibility

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PeriodBounds.AuxiliaryParameterEstimates
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module StatementData ArithmeticCore.UniformSelection.WittPolynomialInputs ArithmeticCore.V.QuotientClosure
open ArithmeticCore.V (evaluationHom2)

theorem norm_divisibility_from_witt_criterion_holds : NormDivisibilityFromWittCriterion := by
  intro hSA hCZ hSqrtBound2 hES d N n k a a' κ E hn
  obtain ⟨c₀, hc₀⟩ := hSA d N n k a a' κ E hn
  refine ⟨c₀, fun G => ?_⟩
  obtain ⟨k₀, hk₀⟩ := hc₀ G
  refine ⟨k₀, fun k' hk' γ α β σ μ _ _ _ _ den num e u mon τ γ' t s gammaPrime F _ _ c x p _ ϕ hProdBound hdeg hMon hrange hτ hs
    hVanish2 h0 hj hMeasureZero => ?_⟩
  have hFun : (fun q : (β ⊕ Bool ⊕ μ × μ) × Fin d => eval₂ ((WittVector.map C).comp (ϕ q.2))
      (fun l => wittVariables p (fun _ : AuxiliaryRelationVar α β μ × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p) (l, q.2))
      (clearedSubstitution (specialize c den) (fun l => specialize c (num l)) e u a E mon q.1)) =
      fun q => eval₂ (WittVector.map C)
        (fun l => wittVariables p (fun _ : AuxiliaryRelationVar α β μ × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p) (l, q.2))
        (clearedSubstitution (specialize (ϕ q.2 ∘ c) den) (fun l => specialize (ϕ q.2 ∘ c) (num l)) e u a E mon q.1) := by
    funext q
    rw [← MvPolynomial.eval₂_map, hSqrtBound2.1, hSqrtBound2.2, funext fun l => hSqrtBound2.2 _ _ _ _ (ϕ q.2) c (num l)]
  rw [hFun] at hMeasureZero
  obtain ⟨i, hi⟩ := hk₀ k' hk' p (PrimeCoordinates.PrimeFieldClosure p) α β σ μ (fun i => specialize (ϕ i ∘ c) den)
    (fun i l => specialize (ϕ i ∘ c) (num l)) e u mon τ γ' t s gammaPrime hdeg hMon hrange hτ hs hVanish2 h0 hj
    (fun q => ϕ q.2 (x q.1)) hMeasureZero
  by_contra hNotDvd2
  refine hCZ F d p ϕ _ hProdBound hNotDvd2 i ?_
  rw [map_mul, map_mul, map_mul, RingHom.map_det, ← hES]
  exact hi

end ArithmeticCore.ExtendedVars.PeriodBounds.AuxiliaryParameterEstimates
