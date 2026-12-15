/- Reading edition
For an antitone weight sequence with controlled gaps and an admissible modulus, bounds a
product of norm and pairing from below by the pairing against a rescaled single-site
gathered profile.
-/

module

public import P.Zeta.M.ModulusAdmissibilityAndProfiles
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.G.GatherStepLowerBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem single_depth_pairing_lower_bound (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (τ : L ≃ₐ[ℚ] L) (i f : ℕ) (X : SampleDomain → ResidueVector E.w.D q),
      1 ≤ m → r ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) →
      (∀ j < r, σ j - σ (j + 1) = 0 ∨ E.g.β / E.sc.T ≤ σ j - σ (j + 1)) → (∀ j, σ j - σ (j + 1) ≤ E.bandScale (E.index7 - E.m₁)) → i + E.m₁ < E.index7 → f ≤ r →
      IsAdmissibleExtension E.w E.sc m q → E.IsAdmissibleModulus3 m (2 * r) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → Uniform2 X →
      E.S.b (E.ℛ.evalOrZero (E.weightLevelSet (singleDepth τ i f)) q X) (E.S.nu2 (E.piSuffixProd σ r X)) -
          (Real.sqrt E.N₁)⁻¹ * norm2 (E.ℛ.evalOrZero (E.weightLevelSet (singleDepth τ i f)) q X) * norm2 (E.piSuffixProd σ r X) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.evalOrZero (E.weightLevelSet (singleDepth τ i f)) q X)
          (E.S.nu2 (E.A • E.ℛ.evalOrZero (E.weight3 (E.singleSiteProfile σ r (E.frobeniusNormalize (τ, i)))) q X)) := by
  intro k
  obtain ⟨c, hc⟩ := gather_ge_pairing_sub_norms hH k
  refine ⟨c, ?_⟩
  intro E hE m r q _ σ τ i f X h1 hr hMoment hmn hσ hSigmaAux hSigma hst hBoundary4 hi hf hadm hValid hq hX
  have hUpsilonPos : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne _)
  have hUpsLe : E.Υ ≤ q :=
    calc E.Υ ≤ E.Υ ^ 4 := Nat.le_self_pow (by norm_num) _
      _ ≤ E.P ^ (2 * r) * E.Υ ^ 4 := Nat.le_mul_of_pos_left _ (pow_pos E.p.1.P.prop.pos _)
      _ ≤ q := hValid.2.1
  haveI : NeZero (q / E.Υ) := ⟨(Nat.div_pos hUpsLe hUpsilonPos).ne'⟩
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  set x : ℝ := E.Z ^ (2 * k + 20) with hx
  have hx1 : 1 ≤ x := one_le_pow₀ (by linarith)
  obtain ⟨scaledX, hXs⟩ := exists_auxiliary_copies (q₁ := q / E.Υ) X hX ⌈x⌉₊
  have hM1 : 1 ≤ ⌈x⌉₊ := Nat.lt_ceil.mpr (by push_cast; linarith)
  have hCeilXLeZPow : (⌈x⌉₊ : ℝ) ≤ E.Z ^ (2 * k + 21) := by
    have hCeilLt := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x)
    have h2 : E.Z ^ (2 * k + 21) = x * E.Z := by rw [hx, pow_succ]
    rw [h2]
    nlinarith
  let F : E.CopyFrame :=
    { m := m, r := r, q := q, q₁ := q / E.Υ, M := ⌈x⌉₊, σ := σ, τ := τ, i := i, f := f, X := X, coords3 := scaledX,
      q₁_eq := rfl, hOneLeM7 := hM1, hOneLeM6 := h1, r_le := hr, m_le_Z := hMoment, m_le_n := hmn,
      hAnti2 := hσ, sigma_le := hSigmaAux, shift_zero6 := hSigma, gap_cases := hst, gap_le := hBoundary4, hIndexLt4 := hi, stage_identity := hf,
      adm := hadm, side := hValid, q_le_integrated_column_dimension := hq, exists_uniform_multiplier_of_lifts := hXs }
  exact hc E hE F (Nat.le_ceil x) hCeilXLeZPow

end ZetaTheory.ZeroDensityData2

end
