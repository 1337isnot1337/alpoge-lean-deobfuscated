/- Reading edition
Shows a defined infimum is nonnegative and bounds squared distances of projections at ring
elements congruent modulo a prime ideal using endomorphism orders.
-/

module
public import P.ZeroEstimates.S.ShearMatrixAndLocalFiberInfimum
public import P.ZeroEstimates.R.ReducedSaturatedFiltrationInvariants
public import P.AuxiliaryBounds.F.FrobeniusDefectShiftAveraging
public import P.AuxiliaryBounds.I.IdealCongruentFiberDistance
public import P.AuxiliaryBounds.U.UnitMassFiltrationBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
open MeasureTheory
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone LocalModels

namespace IntegralModelData
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : IntegralModelData 𝔽 O M P 𝔓)

theorem infimum_value_nonneg (𝔟 : SaturatedFamily M) (s : O) (E : ℝ) : 0 ≤ B.frobeniusEvaluationDefect 𝔟 s E :=
  Real.iInf_nonneg fun _ => ENNReal.toReal_nonneg

theorem dist_nu_sq_le_of_congruent {ι : O →+* algClosureZMod P} {upperThreshold : FiniteRankModel.{0} (algClosureZMod P)} (Z : ReductionData6 B ι upperThreshold) {k : ℕ} (D : Data2 M k)
    (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) {q : ℕ} (hq : 1 ≤ q) {u u' : O} (hDiffMem9 : u - u' ∈ 𝔓)
    (hu : D.IsAdapted (algebraMap O 𝔽 u, 1)) (hu' : D.IsAdapted (algebraMap O 𝔽 u', 1)) :
    dist (B.stageFactor.nu2 ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 (algebraMap O 𝔽 u, 1)).center2))
        (B.stageFactor.nu2 ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 (algebraMap O 𝔽 u', 1)).center2)) ^ 2 ≤
      4 * (8 * q * R₀ + 4 * (R₀ + 1) * Z.filtrationDefect D.supportFiltration ((ι u : algClosureZMod P) : OnePoint (algClosureZMod P)) q / (q * k) +
        20 * (R₀ + 1)) := by
  obtain ⟨i, hi⟩ := B.exists_shift_integral_defect_le Z D u hq (R₀ + 1)
  set s : O := u + ((P : ℕ) : O) * ((i : ℕ) : O) with hs
  set supportValue : ℝ := Z.filtrationDefect D.supportFiltration ((ι u : algClosureZMod P) : OnePoint (algClosureZMod P)) q with hOAux4
  set I : ℝ := ∫ a, B.frobeniusEvaluationDefect (D.supportFiltration.step a) s (2 * ((R₀ + 1 : ℕ) : ℝ)) with hI
  set errorBound : ℝ := (4 * q ^ 2 * D.degree2 + 2 * ((R₀ + 1 : ℕ) : ℝ) * supportValue) / q with hIntermediate8
  set S : ℝ := 4 * R₀ + 2 * errorBound / k with hS
  have hI0 : 0 ≤ I := integral_nonneg fun a => B.infimum_value_nonneg _ _ _
  have hKPos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hqPos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hS0 : 0 ≤ S := by
    have : 0 ≤ errorBound := le_trans hI0 hi
    positivity
  have hCastPMem : ((P : ℕ) : O) ∈ 𝔓 := by
    rw [← Z.ker, RingHom.mem_ker, map_natCast]
    exact CharP.cast_eq_zero _ _
  have side : ∀ t : O, s - t ∈ 𝔓 → D.IsAdapted (algebraMap O 𝔽 t, 1) →
      dist (B.stageFactor.nu2 ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 (algebraMap O 𝔽 t, 1)).center2))
        (B.stageFactor.nu2 ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 (algebraMap O 𝔽 s, 1)).center2)) ^ 2 ≤ S := by
    intro t hP ht
    by_cases hst : s = t
    · rw [hst, dist_self]
      simpa using hS0
    · refine le_trans (B.dist_sq_centered_fibers_le D hk hR hst hP ht) ?_
      rw [hS]
      gcongr
  have h1 := side u (by rw [hs]; simpa using Ideal.mul_mem_right _ _ hCastPMem) hu
  have h2 := side u' (by
    have : s - u' = (u - u') + ((P : ℕ) : O) * ((i : ℕ) : O) := by rw [hs]; ring
    rw [this]; exact Ideal.add_mem _ hDiffMem9 (Ideal.mul_mem_right _ _ hCastPMem)) hu'
  set nuFiberU := B.stageFactor.nu2 ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 (algebraMap O 𝔽 u, 1)).center2)
  set nuFiberOther := B.stageFactor.nu2 ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 (algebraMap O 𝔽 u', 1)).center2)
  set xs := B.stageFactor.nu2 ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 (algebraMap O 𝔽 s, 1)).center2)
  have hDistViaXs : dist nuFiberU nuFiberOther ≤ dist nuFiberU xs + dist nuFiberOther xs := by
    simpa [dist_comm xs nuFiberOther] using dist_triangle nuFiberU xs nuFiberOther
  have hsq : dist nuFiberU nuFiberOther ^ 2 ≤ 4 * S := by
    have ha := dist_nonneg (x := nuFiberU) (y := xs)
    have hb := dist_nonneg (x := nuFiberOther) (y := xs)
    have h0 := dist_nonneg (x := nuFiberU) (y := nuFiberOther)
    nlinarith [sq_nonneg (dist nuFiberU xs - dist nuFiberOther xs)]
  refine le_trans hsq ?_
  have hDParamLeKR : (D.degree2 : ℝ) ≤ k * R₀ := by exact_mod_cast totalRadius_le_mul D hR
  have hsplit : 2 * errorBound / k = 8 * q * D.degree2 / k + 4 * (R₀ + 1) * supportValue / (q * k) := by
    rw [hIntermediate8]; push_cast; field_simp; ring
  have hEightQMulDivKLe : 8 * q * (D.degree2 : ℝ) / k ≤ 8 * q * R₀ := by
    rw [div_le_iff₀ hKPos]; nlinarith
  have hRZeroNonneg : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
  rw [hS, hsplit]
  linarith

end IntegralModelData
end ZeroEstimates.Field
