/- Reading edition
Bounds the norm from zero of the projected gathered box sum of a copy frame by Z to the
power κ + 3 for bounded profiles.
-/

module
public import P.Zeta.C.ConfigurationDepthProfileBounds
public import P.Zeta.C.CoverWeightsAndGramErrorBounds
public import P.Zeta.G.GatherNormAndProfileWeightBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.CopyFrameBounds2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem norm : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ (a₀ a₁ : GaloisWeightFamily L), GaloisWeightFamily.On2 E.g F.m a₀ → GaloisWeightFamily.On2 E.g F.m a₁ →
      (∀ τ j μ, a₀ τ j μ ≤ F.s τ j μ) → (∀ τ j μ, a₁ τ j μ ≤ F.s τ j μ) →
      norm2 (E.S.reduce2 (E.ℛ.evalOrZero a₀ F.q F.X ⊞₂ coneSum Finset.univ fun k => E.ℛ.evalOrZero a₁ F.q₁ (F.coords3 k))) ≤
        E.Z ^ (κ + 3) := by
  intro κ
  obtain ⟨c₁, h₁⟩ := ExistenceBounds.norm_rows_sq_le_self_pairing_add (L := L)
  obtain ⟨c₂, h₂⟩ := ExistenceBounds.profile_self_pairing_le_cube (L := L)
  obtain ⟨c₃, h₃⟩ := exists_const_size_conditions (L := L)
  refine ⟨c₁ + c₂ + c₃, fun E hE F hM a₀ a₁ ha₀ ha₁ _ _ => ?_⟩
  have hZGeHundred : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hT : (E.sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [E.sc.hundred_le_T])
  have hi : ∀ (a : GaloisWeightFamily L) (q : ℕ) [NeZero q] (X : SampleDomain → ResidueVector E.w.D q), E.SizeParams F.m a q → Uniform2 X →
      norm2 (E.ℛ.evalOrZero a q X) ≤ 2 * E.Z ^ 2 := by
    intro a q _ X ha hX
    rw [← ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict E.S]
    have hsq := h₁ E (hE.mono (by omega)) F.m q a X ha hX
    have hg := h₂ E (hE.mono (by omega)) F.m a ha.2.2.2.1 ha.2.2.1
    have h0 := normOf_nonneg (E.restrictedGather a q X)
    have hZCubeAddOneLe : E.Z ^ 3 + 1 ≤ (2 * E.Z ^ 2) ^ 2 := by nlinarith
    nlinarith
  have hSpecAtF := (h₃ E (hE.mono (by omega)) F).1 F.y (by simp) F.q₁ (by simp)
  have hU := nondegenerate_digit_families F
  have hx := hi a₀ F.q F.X ⟨F.hOneLeM6, F.m_le_n, F.m_le_Z, ha₀, F.adm⟩ hU.1
  have hk : ∀ k, norm2 (E.ℛ.evalOrZero a₁ F.q₁ (F.coords3 k)) ≤ 2 * E.Z ^ 2 := fun k =>
    hi a₁ F.q₁ (F.coords3 k) ⟨F.hOneLeM6, F.m_le_n, F.m_le_Z, ha₁, hSpecAtF.2.2.2.2⟩
      (NormWeightBounds.nondegenerate_component5 E hU.2.1 k)
  rw [ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict E.S]
  have h1 := ZeroEstimates.PrimeDivisors.normFromZero_boxAdd_le (E.ℛ.evalOrZero a₀ F.q F.X) (coneSum Finset.univ fun k => E.ℛ.evalOrZero a₁ F.q₁ (F.coords3 k))
  have h2 := (CoverEstimates.norm_from_zero_finset_box_sum_le2 Finset.univ fun k => E.ℛ.evalOrZero a₁ F.q₁ (F.coords3 k)).trans
    (Finset.sum_le_card_nsmul _ _ _ fun k _ => hk k)
  rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at h2
  have hOneLeZPow : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
  have hQ : (0 : ℝ) ≤ E.Z ^ 2 := by positivity
  have e1 : (F.M : ℝ) * (2 * E.Z ^ 2) ≤ E.Z ^ κ * (2 * E.Z ^ 2) :=
    mul_le_mul_of_nonneg_right hM (by positivity)
  have e2 : 2 * E.Z ^ 2 ≤ E.Z ^ κ * (2 * E.Z ^ 2) := le_mul_of_one_le_left (by positivity) hOneLeZPow
  have hMulLe : E.Z ^ κ * (4 * E.Z ^ 2) ≤ E.Z ^ κ * E.Z ^ 2 * E.Z := by
    have : 0 ≤ E.Z ^ κ * E.Z ^ 2 := by positivity
    nlinarith
  have hPowEq : E.Z ^ (κ + 3) = E.Z ^ κ * E.Z ^ 2 * E.Z := by ring
  rw [hPowEq]
  linarith

end ZetaTheory.ZeroDensityData2.CopyFrameBounds2

end
