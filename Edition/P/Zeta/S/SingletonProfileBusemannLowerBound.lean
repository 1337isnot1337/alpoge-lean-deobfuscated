/- Reading edition
Uses band approximation to bound a singleton profile’s Busemann value below by a scaled
adjusted profile sum with norm and inverse power error terms.
-/

module

public import P.Zeta.C.ChainDecompositionOfDepthFunctions
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.S.SingleSiteEnergyLowerBound
public import P.Zeta.F.FiberProfileGeometry
public import P.Zeta.C.ChainProfileBusemannLowerBound
public import P.Zeta.S.SingleSiteToFixedSiteBusemann

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem three_mul_scaled_inv_pow_add_two_le (E : ZeroDensityData2 L) (k : ℕ) : 3 * (E.g.β * (E.Z ^ (k + 2))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hZPowPos : 0 < E.Z ^ k := pow_pos (by linarith) k
  have h3 : 3 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_add, mul_inv, ← mul_assoc, mul_comm (3 : ℝ), mul_assoc]
    refine mul_le_of_le_one_right (inv_nonneg.2 hZPowPos.le) ?_
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith
  have hβ : 0 ≤ E.g.β := E.g.betaPos.le
  nlinarith [mul_le_mul_of_nonneg_left h3 hβ]

theorem singleton_busemann_lower_bound (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → DepthProfile L) (n m F : ℕ) (Λ : ℝ) (q : ℕ) [NeZero q]
      (X : SampleDomain → ResidueVector E.w.D q) (a : ι) (τ : L ≃ₐ[ℚ] L) (i : ℕ), E.IsSeparatedFamily f n m F Λ → f a τ i ≠ 0 →
      IsAdmissibleExtension E.w E.sc m q → E.IsAdmissibleModulus3 m (2 * F) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → Uniform2 X →
      E.bandWidth * ∑ j ∈ Finset.range (f a τ i), E.chainProfileStep (sumDepths f) (E.frobeniusNormalize (τ, i)) (E.shiftCount i) j -
          (Real.sqrt E.N₁)⁻¹ * norm2 (E.ℛ.evalOrZero (E.weightLevelSet (singleDepth τ i (f a τ i))) q X) *
            norm2 (E.piSuffixProd (E.chainProfile (sumDepths f) (E.frobeniusNormalize (τ, i))) F X) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.evalOrZero (E.weightLevelSet (singleDepth τ i (f a τ i))) q X)
          (E.S.nu2 (E.A • E.ℛ.evalOrZero (E.weight3 (E.fixedSiteProfile (E.chainProfile (sumDepths f)) F)) q X)) := by
  classical
  intro k
  obtain ⟨c₁, h₁⟩ := ChainBusemannBounds.chainProfile_step_sum_le_busemann hH (k + 2)
  obtain ⟨c₂, h₂⟩ := single_depth_pairing_lower_bound hH (k + 2)
  obtain ⟨c₃, h₃⟩ := ChainBusemannBounds.busemann_singleSite_le_fixedSite hH (k + 2)
  refine ⟨max (max c₁ c₂) (max c₃ 1), fun E hE ι _ _ f n m F Λ q _ X a τ i hI hIndexCondition hAdm hAuxCondition hXCondition hX => ?_⟩
  have hBoundsFirst : E.withinBounds c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have hBoundsSecond : E.withinBounds c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have hBoundsThird : E.withinBounds c₃ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hc1 : 1 ≤ max (max c₁ c₂) (max c₃ 1) := le_trans (le_max_right _ _) (le_max_right _ _)
  have hIndexAddLtLimit : i + E.m₁ < E.index7 := hI.hSupportIndexBound a τ i hIndexCondition
  have hIndexLtLimit : i < E.index7 := by omega
  have hmem : (τ, i) ∈ (Finset.univ ×ˢ Finset.range E.index7 : Finset ((L ≃ₐ[ℚ] L) × ℕ)) :=
    Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 hIndexLtLimit⟩
  have hV : E.frobeniusNormalize (τ, i) ∈ E.siteImage := by
    unfold siteImage
    exact Finset.mem_image.2 ⟨(τ, i), hmem, rfl⟩
  have hf : ∀ τ' j, sumDepths f τ' j ≠ 0 → j + E.m₁ < E.index7 := by
    intro τ' j h
    unfold sumDepths at h
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact hI.hSupportIndexBound b τ' j hb
  have hPLeT : (E.P : ℝ) ≤ E.sc.T := by
    have hD : Nonempty E.w.D := E.w.ω.index_nonempty
    have hP1 : (1 : ℝ) ≤ E.P := by exact_mod_cast E.p.1.P.prop.one_lt.le
    have h1 : (E.P : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := le_self_pow₀ hP1 Fintype.card_ne_zero
    have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
    have h2 : E.Z ≤ E.Z ^ max (max c₁ c₂) (max c₃ 1) := le_self_pow₀ hOneLeZ (by omega)
    exact h1.trans (E.pow_le.trans (h2.trans hE.2.1))
  have hFValueLeF : f a τ i ≤ F := by
    calc f a τ i ≤ sumDepths f τ i := Finset.single_le_sum (fun b _ => Nat.zero_le (f b τ i)) (Finset.mem_univ a)
      _ ≤ E.classMass (sumDepths f) (E.frobeniusNormalize (τ, i)) := by
          unfold classMass
          have hPairMemFilter : (τ, i) ∈ (Finset.univ ×ˢ Finset.range E.index7).filter
              (fun x : (L ≃ₐ[ℚ] L) × ℕ => E.frobeniusNormalize x = E.frobeniusNormalize (τ, i)) := Finset.mem_filter.2 ⟨hmem, rfl⟩
          exact Finset.single_le_sum (f := fun x : (L ≃ₐ[ℚ] L) × ℕ => sumDepths f x.1 x.2)
            (fun _ _ => Nat.zero_le _) hPairMemFilter
      _ ≤ F := hI.aggregate_sum_flat_le _
  have hm1 : 1 ≤ m := hI.one_le_n.trans hI.n_le_m
  have e₁ := h₁ E hBoundsFirst f n m F Λ q X a τ i hI hIndexCondition hAdm hAuxCondition hXCondition hX
  have e₂ := h₂ E hBoundsSecond m F q (E.chainProfile (sumDepths f) (E.frobeniusNormalize (τ, i))) τ i (f a τ i) X hm1 hI.hFLeM
    hI.m_le_Z hI.mLeN (E.fiber_profile_antitone_nonneg (sumDepths f) hV).1
    (fun j => (E.family_fiber_profile_le hI hV j).trans hI.hFLambdaDivPLeA)
    (fun j hj => E.fiber_profile_zero_of_size_le (sumDepths f) hV ((hI.aggregate_sum_flat_le _).trans hj))
    (fun j _ => (E.fiber_profile_drop_bounds (sumDepths f) hf hPLeT hV j).1)
    (fun j => (E.fiber_profile_drop_bounds (sumDepths f) hf hPLeT hV j).2) hIndexAddLtLimit hFValueLeF hAdm hAuxCondition hXCondition hX
  have e₃ := h₃ E hBoundsThird f n m F Λ q X a τ i hI hIndexCondition hAdm hAuxCondition hXCondition hX
  have e₄ := three_mul_scaled_inv_pow_add_two_le E k
  linarith

end ZetaTheory.ZeroDensityData2

end
