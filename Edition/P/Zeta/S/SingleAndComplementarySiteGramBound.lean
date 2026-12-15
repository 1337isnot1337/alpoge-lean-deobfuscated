/- Reading edition
Proves an inverse-power upper bound on the transferred Gram pairing between the gathered
single-site profile and the gathered complementary-site profile of a separated family
under band approximants and modulus admissibility.
-/

module

public import P.Zeta.S.SeparatedFamilySiteSplitting
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.B.BandApproximationProfileEstimates
public import P.Zeta.S.SchemeFamilySumAndSizeBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.SiteSplitting
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem gram_single_compl_site_le (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → DepthProfile L) (n m F : ℕ) (Λ : ℝ) (q : ℕ) [NeZero q]
      (X : SampleDomain → ResidueVector E.w.D q) (a : ι) (τ : L ≃ₐ[ℚ] L) (i : ℕ), E.IsSeparatedFamily f n m F Λ → f a τ i ≠ 0 →
      IsAdmissibleExtension E.w E.sc m q → E.IsAdmissibleModulus3 m (2 * F) q → Uniform2 X →
      pairing2 (E.S.reduce2 (E.ℛ.evalOrZero (E.weight3 (E.singleSiteProfile (E.chainProfile (sumDepths f) (E.frobeniusNormalize (τ, i))) F
               (E.frobeniusNormalize (τ, i)))) q X))
        (E.S.reduce2 (E.ℛ.evalOrZero (E.weight3 (complSiteProfile E (E.chainProfile (sumDepths f)) F (E.frobeniusNormalize (τ, i)))) q X)) ≤
        (E.Z ^ k)⁻¹ := by
  classical
  intro k
  obtain ⟨c₁, h₁⟩ := ZetaTheory.ZeroDensityData2.gram_le_of_matrix_agreement hH 0 k
  refine ⟨c₁, fun E hE ι _ _ f n m F Λ q _ X a τ i hI hInput hAdm hAux hX => ?_⟩
  obtain ⟨-, hPartition, hFBound, -, -, hWeightLeLevel, hWeightAux, hDVal, hdR, hap, hDegree, hLevelBound, hAuxLevelBound⟩ := separated_family_site_split E hI hInput hAdm
  have hS : E.AdmissibleModulus m F q := E.height_approx_of_strong_double hAux
  have hm1 : 1 ≤ m := hI.one_le_n.trans hI.n_le_m
  have hConstX : E.jointlyNondegenerate (fun _ : Option Empty => X) := by
    unfold ZeroDensityData2.jointlyNondegenerate
    exact AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hX (Equiv.funUnique (Option Empty) _).symm
  have hpr : ∀ j : Option Empty, prob (fun ω => E.upper_companion F ((fun _ : Option Empty => X) j) ω ≠
      E.matrixCombine 1 F (fun _ : Option Empty => X) j ω) ≤ E.sc.τ / 16 := by
    intro j
    have e : ∀ ω, E.matrixCombine 1 F (fun _ : Option Empty => X) j ω = E.upper_companion F X ω := by
      intro ω
      have hj : j = default := Subsingleton.elim j default
      subst hj
      simp only [ZeroDensityData2.matrixCombine]
      rw [Fintype.sum_unique, Matrix.one_apply_eq, one_smul]
    simp only [e, ne_eq, not_true_eq_false]
    have h0 : prob (fun _ : SampleDomain => False) = 0 := by simp [prob]
    rw [h0]
    have := E.sc.tauPos
    positivity
  have h := h₁ E hE (μ := Empty) m F (singleDepth (E.frobeniusNormalize (τ, i)).1 (E.frobeniusNormalize (τ, i)).2 F)
    (complSiteDepth E F (E.frobeniusNormalize (τ, i)))
    (fun _ => E.weight3 (E.singleSiteProfile (E.chainProfile (sumDepths f) (E.frobeniusNormalize (τ, i))) F (E.frobeniusNormalize (τ, i))))
    (fun _ => E.weight3 (complSiteProfile E (E.chainProfile (sumDepths f)) F (E.frobeniusNormalize (τ, i)))) 1 (fun _ => q) (fun _ => q)
    (fun _ => X) (fun _ => X) (Or.inl rfl) (by simp) hm1 hI.m_le_Z hI.mLeN hDVal hdR hap hDegree hLevelBound hAuxLevelBound
    (fun _ => hPartition) (fun _ => hFBound) (fun _ => hWeightLeLevel) (fun _ => hWeightAux) (fun _ => hS) (fun _ => hS) hConstX hConstX hpr
  simpa [ZeroDensityData2.combinedOutput, Finset.univ_unique, finsetBoxSum_singleton] using h

end ZetaTheory.ZeroDensityData2.SiteSplitting

end
