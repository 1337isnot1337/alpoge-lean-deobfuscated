/- Reading edition
Bounds endomorphism orders of a support filtration at a residue by a combination of
pairing data, threshold ratios and perturbation sizes, using reductions modulo a prime
summing to zero.
-/

module

public import P.AuxiliaryBounds.R.ReducedFiltrationPairingBounds
public import P.AuxiliaryBounds.R.ReducedFiltrationGramBounds
import P.Auxiliary.J.JointMeasureTranslationAndIndicators

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone LocalModels

variable {A : ArithmeticModel} (P : Nat.Primes)

theorem endomorphismOrders_le_of_reductions {k : ℕ} (D : LocalModels.Data2 A.M k) {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) {θ : ℝ} (hθ : 0 < θ)
    (hThetaLeOne : θ ≤ 1) (hRatioLe10 : (hi / lo : ℝ) ≤ ((P : ℕ) : ℝ) * (1 - θ)) {T₀ gramArg F₁ : A.M.F} (F₂ : ZMod P → A.M.F)
    (u : ZMod P → ℤ) (hu : ∀ v, ((u v : ℤ) : ZMod P) = v) (hT : A.restrictValue P T₀ ⊞₂ A.restrictValue P gramArg = 0)
    (hF : ∀ v, A.restrictValue P F₁ ⊞₂ A.restrictValue P (F₂ v) = A.restrictValue P T₀) {R q : ℕ} (hq : 2 * R ≤ q) {y : A.M.F}
    (x : ZMod P → A.M.F) (hy : IsIntegerStep y R) (hx : ∀ v, IsIntegerStep (x v) R) {δ : ℝ} (hyDist : dist y (hi • F₁) ≤ δ)
    (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r : ℝ}
    (h₁ : α₁ ≤ D.supportFiltration.truncatedLocalPairing (chartMatrix OnePoint.infty) y R - D.supportFiltration.degree4)
    (h₂ : ∀ v, α₂ ≤ D.supportFiltration.truncatedLocalPairing (shear6 (u v)) (x v) R) (hb : -b ≤ ∑ w, pairing2 (D.z w) gramArg)
    (hr : norm2 (D.supportFiltration.eval2 (0, 1)) ≤ r) (v : ZMod P) :
    filtrationDefect P D.supportFiltration v q ≤
      (1 + 1 / θ) * max ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0 := by
  classical
  set κ : ℝ := (hi / lo : ℝ) with hKappaDef
  have hLoPos : (0 : ℝ) < lo := by exact_mod_cast hlo
  have hKappaNonneg : 0 ≤ κ := div_nonneg (NNReal.coe_nonneg hi) hLoPos.le
  have hKappaMulLo : κ * lo = hi := by rw [hKappaDef]; field_simp
  have hδ : 0 ≤ δ := le_trans dist_nonneg hyDist
  have hr0 : 0 ≤ r := le_trans (MetricCone.normOf_nonneg _) hr
  set o' : ℝ := (hi : ℝ) * b - α₁ - κ * α₂ + (1 + κ) * δ * r with ho'
  have key : ∀ v' : ZMod P, ∑ w, filtrationDefect P D.supportFiltration w q ≤ κ * filtrationDefect P D.supportFiltration v' q + o' := by
    intro v'
    set p : algClosureZMod P × algClosureZMod P := (zmodToAlgClosure P v', 1) with hPEq9
    have hp : p ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    set H := filtrationFiber P D.supportFiltration p with hH
    have hp' : ((0 : ℚ), (1 : ℚ)) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    have hNormLeR : norm2 H ≤ r := by
      have hNormBound := reducedFiltration_groupLaw_eq P D.supportFiltration hp hp'
      have h1 : norm2 H ^ 2 = norm2 (D.supportFiltration.eval2 (0, 1)) ^ 2 := by
        rw [Filtration2.norm_sq_eq_integral_sq, Filtration2.norm_sq_eq_integral_sq, hH, hNormBound]
      have ha := MetricCone.normOf_nonneg H
      have hb' := MetricCone.normOf_nonneg (D.supportFiltration.eval2 (0, 1))
      nlinarith
    have hI := truncPairing_infty_le_gram P D.supportFiltration hy q hp
    have hOrderAtU := truncPairing_shift_le_gram P D.supportFiltration (u v') (hx v') hq
    rw [hu v'] at hOrderAtU
    have hpos := sum_gram_le_reduced P D hp gramArg
    have hTriangle := MetricCone.inner_box_left_of_compatible H (A.restrictValue P T₀) (A.restrictValue P gramArg)
    rw [hT, MetricCone.inner_zero_right2] at hTriangle
    have hTriangleF := MetricCone.inner_box_left_of_compatible H (A.restrictValue P F₁) (A.restrictValue P (F₂ v'))
    rw [hF v'] at hTriangleF
    have hy1 : |pairing2 H (A.restrictValue P y) - pairing2 H (A.restrictValue P (hi • F₁))| ≤ norm2 H * dist (A.restrictValue P y) (A.restrictValue P (hi • F₁)) :=
      MetricCone.abs_inner_sub_le_norm_mul_dist _ _ _
    have hx1 : |pairing2 H (A.restrictValue P (x v')) - pairing2 H (A.restrictValue P (lo • F₂ v'))| ≤
        norm2 H * dist (A.restrictValue P (x v')) (A.restrictValue P (lo • F₂ v')) := MetricCone.abs_inner_sub_le_norm_mul_dist _ _ _
    have hdy : dist (A.restrictValue P y) (A.restrictValue P (hi • F₁)) ≤ δ := le_trans (AuxiliaryTheory.PrimeCoordinates.lipschitz_reduce P _ _) hyDist
    have hdx : dist (A.restrictValue P (x v')) (A.restrictValue P (lo • F₂ v')) ≤ δ := le_trans (AuxiliaryTheory.PrimeCoordinates.lipschitz_reduce P _ _) (hxd v')
    rw [ArithmeticModel.reduce_smul, MetricCone.inner_smul_right2] at hy1
    rw [ArithmeticModel.reduce_smul] at hdy
    rw [ArithmeticModel.reduce_smul, MetricCone.inner_smul_right2] at hx1
    rw [ArithmeticModel.reduce_smul] at hdx
    have hny : norm2 H * dist (A.restrictValue P y) (hi • A.restrictValue P F₁) ≤ r * δ :=
      mul_le_mul hNormLeR hdy dist_nonneg hr0
    have hnx : norm2 H * dist (A.restrictValue P (x v')) (lo • A.restrictValue P (F₂ v')) ≤ r * δ :=
      mul_le_mul hNormLeR hdx dist_nonneg hr0
    have hy2 := (abs_le.1 hy1).2
    have hx2 := (abs_le.1 hx1).2
    have hc : (lo : ℝ) * pairing2 H (A.restrictValue P (F₂ v')) ≥ α₂ - filtrationDefect P D.supportFiltration v' q - r * δ := by
      have := h₂ v'; linarith
    have hc' : (hi : ℝ) * pairing2 H (A.restrictValue P (F₂ v')) ≥ κ * (α₂ - filtrationDefect P D.supportFiltration v' q - r * δ) := by
      have := mul_le_mul_of_nonneg_left hc hKappaNonneg
      rw [← hKappaMulLo]; nlinarith [this]
    have hbt : pairing2 H (A.restrictValue P T₀) ≤ b := by linarith
    have ha : (hi : ℝ) * pairing2 H (A.restrictValue P F₁) ≤ (hi : ℝ) * (b - pairing2 H (A.restrictValue P (F₂ v'))) :=
      mul_le_mul_of_nonneg_left (by linarith) (NNReal.coe_nonneg hi)
    rw [ho']
    nlinarith [h₁, hI, hOrderAtU, hy2, hny, hc', ha]
  obtain ⟨minimizer, -, hOrderMinimal⟩ := Finset.exists_min_image Finset.univ (fun w => filtrationDefect P D.supportFiltration w q) Finset.univ_nonempty
  set m := filtrationDefect P D.supportFiltration minimizer q with hm
  have hm0 : 0 ≤ m := integratedDefect_nonneg P D.supportFiltration minimizer q
  have hsum : ((P : ℕ) : ℝ) * m ≤ ∑ w, filtrationDefect P D.supportFiltration w q := by
    have := Finset.sum_le_sum fun w (hw : w ∈ Finset.univ) => hOrderMinimal w hw
    rwa [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at this
  have hOrderLeSum : filtrationDefect P D.supportFiltration v q ≤ ∑ w, filtrationDefect P D.supportFiltration w q :=
    Finset.single_le_sum (fun w _ => integratedDefect_nonneg P D.supportFiltration w q) (Finset.mem_univ v)
  have hk := key minimizer
  have hKappaMulMLe : κ * m ≤ ((P : ℕ) : ℝ) * (1 - θ) * m := mul_le_mul_of_nonneg_right hRatioLe10 hm0
  set M := max o' 0 with hM
  have hOPrimeLeM : o' ≤ M := le_max_left _ _
  have hMNonneg : 0 ≤ M := le_max_right _ _
  have hPMThetaLeM : ((P : ℕ) : ℝ) * m * θ ≤ M := by nlinarith
  have hPMLeMDivTheta : ((P : ℕ) : ℝ) * m ≤ M / θ := by rw [le_div_iff₀ hθ]; linarith
  have hP0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
  have hPComplementMulMLe : ((P : ℕ) : ℝ) * (1 - θ) * m ≤ ((P : ℕ) : ℝ) * m := by
    nlinarith [mul_nonneg (mul_nonneg hP0 hθ.le) hm0]
  have : (1 + 1 / θ) * M = M / θ + M := by field_simp; ring
  rw [this]
  linarith

end ZeroEstimates
