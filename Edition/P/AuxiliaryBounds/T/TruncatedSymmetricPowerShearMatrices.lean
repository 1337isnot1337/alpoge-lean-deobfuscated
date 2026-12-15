/- Reading edition
Proves a modular dimension formula for intersections with pullbacks and identifies
truncated inverse symmetric powers of shear matrices with integer matrices cast into
fields, including algebraic closures of prime fields.
-/

module

public import P.AuxiliaryBounds.J.JetDefectsUnderChartMatrices
public import P.Auxiliary.L.LocalPairingsOfGeneratedFiltrations
public import P.Auxiliary.S.SaturatedFiltrationLocalPairing
public import P.Auxiliary.S.SaturatedFiltrationIntegrals
public import P.Auxiliary.S.SymmetricPowerMatricesAndFrobeniusShifts
public import P.Auxiliary.G.GeneratedSubobjectsAndReduction
public import P.Auxiliary.M.MaximalFiltrationForDegreeFunctions
public import P.Auxiliary.R.RelativeSizeCalculusDimension

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone LocalModels

theorem dim_inf_comap_eq {R : Type} [CommRing R] {M : FiniteRankModel.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ) :
    FiniteRankModel.size2 (A ⊓ B.comap2 t) = FiniteRankModel.size2 A - FiniteRankModel.size2 (A.map t) + FiniteRankModel.size2 (A.map t ⊓ B) := by
  have h1 := FiniteRankModel.dim_eq_map_add_ker t (A ⊓ B.comap2 t)
  have h2 := FiniteRankModel.dim_eq_map_add_ker t A
  rw [SubmoduleModel.Sub.map_inf_comap] at h1
  have h3 : A ⊓ B.comap2 t ⊓ SubmoduleModel.Sub.comap2 t ⊥ = A ⊓ SubmoduleModel.Sub.comap2 t ⊥ := by
    rw [inf_assoc, inf_eq_right.2 (SubmoduleModel.Sub.comap_mono2 t bot_le)]
  rw [h3] at h1
  linarith

theorem saturatedIndicator_genericFiber {K : Type} [Field K] {M : FiniteRankModel.{0} K} (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) (p : K × K) :
    (PairingRestriction.unitIntervalFiltration 𝔟 h).eval2 p = Filtration2.indicator2 (𝔟.eval2 p) := by
  apply Filtration2.ext
  funext a
  simp only [SaturatedFiltration.eval2, IsFiltration.toFiltration_step, Filtration2.step_indicator, PairingRestriction.unitIntervalFiltration]
  split_ifs <;> simp [SaturatedFamily.eval_const2]

theorem truncatedLocalPairing_le_gram {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree)
    {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : IsIntegerStep z R) :
    𝔟.truncatedLocalPairing g z R ≤ pairing2 (Filtration2.indicator2 (𝔟.eval2 (-g 0 1, g 0 0))) z := by
  have hb := (truncated_local_pairing_bounds hg (PairingRestriction.unitIntervalFiltration 𝔟 h) z R hz).2
  rw [saturatedIndicator_genericFiber, inner_comm] at hb
  have hc : (PairingRestriction.unitIntervalFiltration 𝔟 h).truncatedLocalPairing g z R = 𝔟.truncatedLocalPairing g z R := by
    unfold SaturatedFiltration.truncatedLocalPairing
    have hae : (fun a : ℝ => ((PairingRestriction.unitIntervalFiltration 𝔟 h).step a).truncatedLocalPairing g z R - if a < 0 then z.mean2 else 0)
        =ᵐ[MeasureTheory.volume] (Set.Ioc (0 : ℝ) 1).indicator fun _ => 𝔟.truncatedLocalPairing g z R := by
      have h0 : ∀ᵐ a : ℝ ∂MeasureTheory.volume, a ≠ 0 :=
        MeasureTheory.compl_mem_ae_iff.2 (MeasureTheory.measure_singleton 0)
      filter_upwards [h0] with a ha
      simp only [PairingRestriction.unitIntervalFiltration, Set.indicator, Set.mem_Ioc]
      rcases lt_or_gt_of_ne ha with ha | ha
      · simp only [ha.le, ha, if_true, not_lt.2 ha.le, false_and, if_false]
        rw [DataLemmas.truncated_local_pairing_const hg hz, Filtration2.inner_indicator_top]; ring
      · by_cases h1 : a ≤ 1
        · simp [not_le.2 ha, not_lt.2 ha.le, h1, ha]
        · simp only [not_le.2 ha, not_lt.2 ha.le, h1, if_false, and_false, sub_zero]
          rw [DataLemmas.truncated_local_pairing_const hg hz, FiltrationCost.gram_indicator_bot]
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_indicator_const _ measurableSet_Ioc]
    simp
  linarith [hc ▸ hb]

def intShiftTruncMatrix (u : ℤ) (q e : ℕ) : Matrix (Fin q) (Fin e) ℤ := trunc ℤ q e * symPowMatrix !![(1 : ℤ), u; 0, 1] e

theorem truncInvSymPow_shear {K : Type} [Field K] (c : K) (q e : ℕ) :
    truncInvSymPow !![1, -c; 0, 1] q e = trunc K q e * symPowMatrix !![1, c; 0, 1] e := by
  unfold truncInvSymPow
  congr 1
  apply Matrix.inv_eq_right_inv
  rw [← symPowMatrix_mul]
  have : (!![1, c; 0, 1] * !![1, -c; 0, 1] : Matrix (Fin 2) (Fin 2) K) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [this, symPowMatrix_one]

theorem intMatrixCast_shiftTrunc {K : Type} [Field K] (u : ℤ) (q e : ℕ) :
    intMatrixCast K (intShiftTruncMatrix u q e) = trunc K q e * symPowMatrix !![1, (u : K); 0, 1] e := by
  unfold intShiftTruncMatrix intMatrixCast
  rw [show (Int.cast : ℤ → K) = ⇑(Int.castRingHom K) from rfl, Matrix.map_mul, map_symPowMatrix]
  congr 1
  · ext i j; simp [trunc]
  · congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem truncInvSymPow_shiftSplit_eq_cast (u : ℤ) (q e : ℕ) : truncInvSymPow (shear6 u) q e = intMatrixCast ℚ (intShiftTruncMatrix u q e) := by
  rw [intMatrixCast_shiftTrunc, shear6, truncInvSymPow_shear]

theorem truncInvSymPow_chart_eq_cast (P : Nat.Primes) (u : ℤ) (q e : ℕ) :
    truncInvSymPow (chartMatrix (selectedOnePoint P (u : ZMod P))) q e = intMatrixCast (algClosureZMod P) (intShiftTruncMatrix u q e) := by
  have hk : zmodToAlgClosure P (u : ZMod P) = (u : algClosureZMod P) := by
    unfold zmodToAlgClosure
    rw [ZMod.natCast_val, ZMod.cast_intCast (dvd_refl _)]
  rw [intMatrixCast_shiftTrunc, ← hk, selectedOnePoint, chartMatrix, OnePoint.elim_some, truncInvSymPow_shear]

theorem kernelVector_chartMatrix (P : Nat.Primes) (v : ZMod P) : kernelVector (chartMatrix (selectedOnePoint P v)) = (zmodToAlgClosure P v, 1) := by
  simp [kernelVector, selectedOnePoint, chartMatrix]

theorem map_truncInvSymPow_le_jets {K : Type} [Field K] {M : FiniteRankModel.{0} K} (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K}
    (hg : g.det ≠ 0) (q e : ℕ) : (𝔟.b e).map (truncInvSymPow g q e) ≤ 𝔟.jets g q := by
  have hF : IsUnit (symPowMatrix g e).det := isUnit_iff_ne_zero.2 (det_symPowMatrix_ne_zero hg e)
  have h1 : (symPowMatrix g e)⁻¹ * symPowMatrix g e = 1 := Matrix.nonsing_inv_mul _ hF
  have h2 : symPowMatrix g e * (symPowMatrix g e)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hF
  unfold truncInvSymPow
  rw [← SubmoduleModel.Sub.map_map2, SubmoduleModel.Sub.map_eq_comap_of_inverse h1 h2]
  exact le_iSup (fun e => ((𝔟.b e).comap2 (symPowMatrix g e)).map (trunc K q e)) e

end ZeroEstimates
