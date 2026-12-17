/- Reading edition
A numeric tower error bound, then a projection statement. For `100 ≤ T`, `T ^ 35 ≤ β`,
and `0 < z ≤ T`, the logarithmic error term is at most `β / z`. Above a threshold
constant, projecting a path approximation onto the stabilizer of a uniform family `Z`
keeps a path approximation, with radius increased by `1 / (2 * sc.T)`, distance
increased by `M * g.β / z`, and error increased by `1 / sc.T`, under the stated bounds
on the original radius and distance.
Warning: `ScaleConditions2` is an assumed hypothesis package. The namespace
`StabilizerProjection2` is this projection statement, not a second projection.
-/

module
public import P.Zeta.P.ProfileFramesAndLiftedInputs
public import P.Zeta.B.BalancedScalePathApproximations
import P.ZeroEstimates.P.PathApproximationBoxSumsAndReductions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ResidueAssembly.StabilizerProjection2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory

theorem tower_error_le {T β z : ℝ} (hT : 100 ≤ T) (hβ : T ^ 35 ≤ β) (hz : 0 < z) (hZLeT : z ≤ T) :
    2 * 10 ^ 8 * (4 * T ^ 2) ^ 5 * Real.log ((β * T) ^ 2) ≤ β / z := by
  have hOneLeT : (1 : ℝ) ≤ T := by linarith
  have hTPos : (0 : ℝ) < T := by linarith
  have hTLePow35 : T ≤ T ^ 35 := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 35 := pow_le_pow_right₀ hOneLeT (by norm_num)
  have hTLeBeta : T ≤ β := hTLePow35.trans hβ
  have hBetaPos : 0 < β := by linarith
  set s := Real.sqrt β with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hBetaPos
  have hss : s ^ 2 = β := Real.sq_sqrt hBetaPos.le
  have hLogBeta : Real.log β = 2 * Real.log s := by
    rw [← hss, Real.log_pow]; push_cast; ring
  have hLogSLe : Real.log s ≤ s := by
    have := Real.log_le_sub_one_of_pos hs0
    linarith
  have hLogBetaT : Real.log (β * T) ≤ 2 * Real.log β := by
    have h1 : Real.log (β * T) ≤ Real.log (β * β) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hTLeBeta hBetaPos.le)
    rw [Real.log_mul hBetaPos.ne' hBetaPos.ne'] at h1
    linarith
  have hLogSqLe : Real.log ((β * T) ^ 2) ≤ 8 * s := by
    rw [Real.log_pow]
    push_cast
    linarith
  have hTenPowLe : (10 : ℝ) ^ 26 ≤ T ^ 13 := by
    calc (10 : ℝ) ^ 26 = 100 ^ 13 := by norm_num
      _ ≤ T ^ 13 := pow_le_pow_left₀ (by norm_num) hT 13
  have hK : 16384 * 10 ^ 8 * T ^ 11 ≤ s := by
    have h2 : (16384 * 10 ^ 8 * T ^ 11) ^ 2 ≤ β := by
      have e : (16384 * 10 ^ 8 * T ^ 11 : ℝ) ^ 2 = 16384 ^ 2 * 10 ^ 16 * T ^ 22 := by ring
      have e2 : T ^ 35 = T ^ 13 * T ^ 22 := by ring
      have hTPowNonneg : 0 ≤ T ^ 22 := by positivity
      rw [e]
      nlinarith
    have h3 := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq (by positivity)] at h3
  rw [le_div_iff₀ hz]
  have hPowExpand : (4 * T ^ 2) ^ 5 = 1024 * T ^ 10 := by ring
  rw [hPowExpand]
  have hTTenNonneg : 0 ≤ T ^ 10 := by positivity
  calc 2 * 10 ^ 8 * (1024 * T ^ 10) * Real.log ((β * T) ^ 2) * z
      ≤ 2 * 10 ^ 8 * (1024 * T ^ 10) * (8 * s) * T := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hLogSqLe (by positivity)) hZLeT hz.le (by positivity)
    _ = (16384 * 10 ^ 8 * T ^ 11) * s := by ring
    _ ≤ s * s := mul_le_mul_of_nonneg_right hK hs0.le
    _ = β := by rw [← hss]; ring

theorem projection_preserves_path_approx : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (S z : ℝ),
    TowerSandwichBounds c sc g S z → ∀ (M : ℝ), 1 ≤ M → ∀ {Γ : Type} [Fintype Γ] (Z : SampleDomain → Γ), Uniform2 Z →
    ∀ (x : w.A.M.F) (R D o : ℝ), w.PathApproximation x R D o → R ≤ 4 * sc.T ^ 2 → D ≤ 2 * g.β * sc.T →
      w.PathApproximation (stabilizerProj Z x) (R + 1 / (2 * sc.T)) (D + M * g.β / z) (o + 1 / sc.T) := by
  refine ⟨280, fun c hc w sc g S z hm M hM Γ _ Z hZ x R D o hx hR hD => ?_⟩
  obtain ⟨⟨-, -⟩, -, -, hTLeBeta, -, hΛ, -⟩ := hm.width_params_exist
  have hT := sc.hundred_le_T
  have hz := hm.logBound2
  have hValLeOne := hm.valLeOne
  have hSc := hm.hSPowLeT3
  have hBetaPos := g.betaPos
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hTenPowLeT : (10 : ℝ) ^ 10 ≤ sc.T := by
    calc (10 : ℝ) ^ 10 = 100 ^ 5 := by norm_num
      _ ≤ 100 ^ c := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ S ^ c := pow_le_pow_left₀ (by norm_num) (by linarith) c
      _ ≤ sc.T := hSc
  have hT35LeBeta : sc.T ^ 35 ≤ g.β := le_trans (pow_le_pow_right₀ hOneLeT (by omega)) hTLeBeta
  have hTPowLeBeta : sc.T ^ 15 ≤ g.β := le_trans (pow_le_pow_right₀ hOneLeT (by omega)) hTLeBeta
  have hOneLeBeta : 1 ≤ g.β := le_trans (one_le_pow₀ hOneLeT) hTPowLeBeta
  have hTwoLe : 2 ≤ g.β * sc.T := by nlinarith
  have hr : ZetaTheory.TransferCertificate.ModulusTransfer.ScaleConditions2 ((g.β * sc.T) ^ 2) (4 * sc.T ^ 2) 1 := by
    refine ⟨by nlinarith, ?_, ?_, le_refl _, ⟨sc.ω, ?_⟩⟩
    · have hTPowNonneg2 : 0 ≤ sc.T ^ 14 := by positivity
      have hb : 65536 * sc.T ^ 14 ≤ g.β   := by
        calc 65536 * sc.T ^ 14 ≤ sc.T     * sc.T ^ 14 := by
              apply mul_le_mul_of_nonneg_right _ hTPowNonneg2; linarith
          _ = sc.T ^ 15 := by ring
          _ ≤ g.β := hTPowLeBeta
      have e1 : (4 * sc.T ^ 2) ^ 8 = (65536 * sc.T ^ 14) * sc.T ^ 2 := by ring
      have e2 : (g.β * sc.T) ^ 2 = (g.β   * g.β) * sc.T ^ 2 := by ring
      rw [e1, e2]
      apply mul_le_mul_of_nonneg_right    _ (by positivity)
      nlinarith
    · rw [div_le_one (by positivity)]
      nlinarith
    · rw [← pow_mul]
      exact le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hΛ
  have hη : 1 / (8 * (4 * sc.T ^ 2)) ≤ 1 / (2 * sc.T) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hInvLeOne : 1 / (2 * sc.T) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hP := ZetaTheory.TransferCertificate.ModulusTransfer.approx_stabilizer_proj hr hx hR (by nlinarith) hZ.1 hη hInvLeOne
  have hST : S ≤ sc.T := le_trans (le_self_pow₀ (by linarith) (by omega)) hSc
  have hBound := tower_error_le hT hT35LeBeta (by linarith) (by linarith : z ≤ sc.T)
  have hDivLe : g.β / z ≤ M * g.β / z := by
    apply div_le_div_of_nonneg_right _ (by linarith)
    nlinarith
  have hTwiceInv : 2 * (1 / (2 * sc.T)) = 1 / sc.T := by
    field_simp
  refine Setup2.PathApproximation.mono _ hP le_rfl (by linarith) (by linarith)

end ZetaTheory.ResidueAssembly.StabilizerProjection2
