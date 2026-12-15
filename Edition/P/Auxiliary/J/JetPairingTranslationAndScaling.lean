/- Reading edition
Develops properties of the jet pairing for saturated families, including translation
shifts, constant families, monotonicity, coordinate independence, Frobenius pullback
scaling and a bound by the total rank.
-/

module
public import P.Auxiliary.S.SaturatedFamilyJetPairingLimits
public import P.Auxiliary.J.JetIntersectionDimensionInvariance

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

private theorem dim_inf_sub_le_of_le2 {ι : Type} [Fintype ι] {J J' X X' : M.Sub ι} (hIndexJ : J' ≤ J) (hX : X ≤ X') :
    FiniteRankModel.size2 (J' ⊓ X') - FiniteRankModel.size2 (J' ⊓ X) ≤ FiniteRankModel.size2 (J ⊓ X') - FiniteRankModel.size2 (J ⊓ X) := by
  have hm := FiniteRankModel.dim_sup_add_dim_inf (J ⊓ X) (J' ⊓ X')
  rw [inf_inf_inf_comm, inf_eq_right.2 hIndexJ, inf_eq_left.2 hX] at hm
  linarith [FiniteRankModel.dim_strictMono.monotone (sup_le (inf_le_inf_left J hX) (inf_le_inf_right X' hIndexJ))]

theorem coordinateFiltration_interpolate {J : Type} [Fintype J] (x y : J → M.F) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    interp (coordinateFiltration x) (coordinateFiltration y) t = coordinateFiltration fun j => interp (x j) (y j) t := by
  have hD (u v : J → M.F) : dist (coordinateFiltration u) (coordinateFiltration v) = √(∑ j, dist (u j) (v j) ^ 2) := by
    rw [← dist_coordinateFiltration_sq, Real.sqrt_sq dist_nonneg]
  refine (eq_geodesic_of_dist_le ht (le_of_eq ?_) (le_of_eq ?_)).symm <;>
    simp only [hD, dist_left_geodesic _ _ ht, dist_geodesic_right _ _ ht, mul_pow, ← Finset.mul_sum,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht.1, Real.sqrt_sq (sub_nonneg.2 ht.2)]

theorem shiftedJet_translate (z : M.F) (a : ℝ) (q : ℕ) : shiftedJetFiltration (z.translate2 a) q = (shiftedJetFiltration z q).translate2 a :=
  Filtration2.ext (funext fun b => by simp only [Filtration2.step_translate, shiftedJetFiltration_step, sub_right_comm])

namespace SaturatedFamily
variable (𝔟 otherFamily4 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K}

theorem jetEnergy_translate (hg : g.det ≠ 0) (z : M.F) (a : ℝ) (q : ℕ) :
    𝔟.jetPairing g (z.translate2 a) q = 𝔟.jetPairing g z q + a * 𝔟.growthRate * q := by
  simp only [jetPairing, shiftedJet_translate, Filtration2.inner_translate_left, Filtration2.degree_indicator, FiniteRankModel.val_eq_dim, 𝔟.val_jet hg]
  ring

theorem jetEnergy_const (hg : g.det ≠ 0) (S : M.Sub Unit) (z : M.F) (q : ℕ) :
    (const S).jetPairing g z q = pairing2 (Filtration2.indicator2 S) z * q := by
  simp [jetPairing, SaturatedFamily.jet_const S hg, boolIndicator_sigmaTensor, shiftedJetFiltration, inner_coordinateFiltration, ← Finset.sum_sub_distrib, Filtration2.inner_translate_left,
    inner_comm z]
  ring

theorem jetProfile_mono (q : ℕ) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (a : ℝ) :
    𝔟.jetProfile g q z a ≤ 𝔟.jetProfile g q z' a :=
  FiniteRankModel.dim_strictMono.monotone (inf_le_inf_left _ (sigmaTensor_mono fun _ => h _))

theorem jetEnergy_mono {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (q : ℕ) : 𝔟.jetPairing g z q ≤ 𝔟.jetPairing g z' q := by
  rw [← sub_nonneg, jetPairing_sub_eq_integral]
  exact integral_nonneg fun a => sub_nonneg.2 (𝔟.jetProfile_mono q h a)

theorem jetEnergy_sub_le_of_le (hFamily14 : otherFamily4 ≤ 𝔟) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (q : ℕ) :
    otherFamily4.jetPairing g z' q - otherFamily4.jetPairing g z q ≤ 𝔟.jetPairing g z' q - 𝔟.jetPairing g z q := by
  rw [jetPairing_sub_eq_integral, jetPairing_sub_eq_integral]
  exact integral_mono (integrable_jetProfile_sub ..) (integrable_jetProfile_sub ..) fun a =>
    dim_inf_sub_le_of_le2 (SaturatedFamily.jets_mono hFamily14 g q) (sigmaTensor_mono fun _ => h _)

theorem jetEnergy_eq_of_first_row_proportional {g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) {a : K}
    (h : g' 0 = a • g 0) (z : M.F) (q : ℕ) : 𝔟.jetPairing g' z q = 𝔟.jetPairing g z q := by
  have hX (w : M.F) (b : ℝ) : Monotone fun i : ℕ => w.step (b - i) := fun i j hij =>
    w.anti (by gcongr)
  simp only [jetPairing_eq_integral, jetProfile, 𝔟.chartValue_eq_of_row_smul hg hg' h q (hX _ _)]

theorem jetEnergy_map_of_dim_preserving {N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A) (z : M.F) (q : ℕ) :
    (𝔟.hom φ).jetPairing g (FiniteRankModel.mapFiltration φ hφ z) q = 𝔟.jetPairing g z q := by
  rw [← sub_zero ((𝔟.hom φ).jetPairing g _ q), ← (𝔟.hom φ).jetPairing_zero g q, ← FiniteRankModel.isoTransfer_zero φ hφ,
    jetPairing_sub_eq_integral, jetPairing_eq_integral]
  congr 1 with b
  exact congrArg₂ _ (𝔟.chartValue_map_of_preservesDim φ hφ g q _) (𝔟.chartValue_map_of_preservesDim φ hφ g q _)

theorem jetProfile_pull_frobenius (Λ : FrobeniusData K) (s : OnePoint K) (m : ℕ) (z : M.F) (a : ℝ) :
    (𝔟.pull Λ).jetProfile (chartMatrix s) (Λ.q * m) ((Λ.q : ℝ≥0) • z) a =
      ∑ r : Fin Λ.q, 𝔟.jetProfile (chartMatrix (Λ.up 1 s)) m z ((a - (r : ℕ)) / Λ.q) := by
  have hq : (Λ.q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Λ.q_pos.ne'
  simp only [jetProfile, 𝔟.chartValue_pull_eq_sum Λ s m, Filtration2.smul_step_of_ne_zero (mod_cast hq : (Λ.q : ℝ≥0) ≠ 0)]
  congr! 4 with r j
  push_cast
  field_simp
  ring

theorem jetEnergy_pull_frobenius (Λ : FrobeniusData K) (s : OnePoint K) (m : ℕ) (z : M.F) :
    (𝔟.pull Λ).jetPairing (chartMatrix s) ((Λ.q : ℝ≥0) • z) (Λ.q * m) =
      Λ.q * (Λ.q * 𝔟.jetPairing (chartMatrix (Λ.up 1 s)) z m) := by
  set g' := chartMatrix (Λ.up 1 s)
  set F : ℝ → ℝ := fun b => 𝔟.jetProfile g' m z b - 𝔟.jetProfile g' m 0 b
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  have hF : Integrable F := 𝔟.integrable_jetProfile_sub g' m z 0
  have key : ∀ a, (𝔟.pull Λ).jetProfile (chartMatrix s) (Λ.q * m) ((Λ.q : ℝ≥0) • z) a -
      (𝔟.pull Λ).jetProfile (chartMatrix s) (Λ.q * m) 0 a = ∑ r : Fin Λ.q, F ((a - (r : ℕ)) / Λ.q) := fun a => by
    simpa [F, MetricCone.smul_zero2] using congrArg₂ (· - ·) (𝔟.jetProfile_pull_frobenius Λ s m z a) (𝔟.jetProfile_pull_frobenius Λ s m 0 a)
  have hr : ∀ r : ℝ, ∫ a, F ((a - r) / Λ.q) = Λ.q * ∫ b, F b := fun r => by
    rw [integral_sub_right_eq_self (fun a => F (a / Λ.q)) r, Measure.integral_comp_div F, abs_of_pos hq,
      smul_eq_mul]
  rw [jetPairing_eq_integral, jetPairing_eq_integral]
  simp_rw [key]
  rw [integral_finsetSum _ fun r _ => (hF.comp_div hq.ne').comp_sub_right _]
  simp [hr, F]

theorem localPairing_eq_add_of_jetEnergy {N : FiniteRankModel.{0} K} {𝔠 : SaturatedFamily N} {g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hg' : g'.det ≠ 0) {z : M.F} {z' : N.F} {m : ℝ} (h : ∀ q, 𝔠.jetPairing g' z' q = 𝔟.jetPairing g z q + m * q) :
    𝔠.localPairing g' z' = 𝔟.localPairing g z + m := by
  refine tendsto_nhds_unique (𝔠.tendsto_jetPairing_div hg' z') (((𝔟.tendsto_jetPairing_div hg z).add_const m).congr' ?_)
  filter_upwards [eventually_ne_atTop 0] with q hq
  rw [h q, add_div, mul_div_cancel_right₀ _ (mod_cast hq)]

theorem growthRate_le_mass : 𝔟.growthRate ≤ M.mass2 := by
  simpa [FiniteRankModel.dim_top, 𝔟.val_jet (g := (1 : Matrix (Fin 2) (Fin 2) K)) (by simp)] using
    FiniteRankModel.dim_strictMono.monotone (le_top : 𝔟.jets 1 1 ≤ ⊤)

end SaturatedFamily
end LocalModels
end AuxiliaryTheory
