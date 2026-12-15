/- Reading edition
Bounds a cross norm term by a Gram pairing plus a norm ratio, then shows path
approximations combine under scaling to give a path approximation of the sum with explicit
radius and defect.
-/

module
public import P.Zeta.P.ProfileFramesAndLiftedInputs
import P.ZeroEstimates.R.RationalApproximationOfFiniteBoxSums

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace PolarCombination

theorem norm_cross_term_le_gram {A : ArithmeticModel} (y x : A.M.F) {ρ : ℝ≥0} (hρ : 0 < (ρ : ℝ)) :
    norm2 (y ⊞₂ ρ • x) * norm2 x - ρ * norm2 x ^ 2 ≤ pairing2 y x + norm2 y ^ 2 / (2 * ρ) := by
  have hN2 : norm2 (y ⊞₂ ρ • x) ^ 2 = norm2 y ^ 2 + (ρ : ℝ) ^ 2 * norm2 x ^ 2 + 2 * ρ * pairing2 y x := by
    rw [normOf_box_sq, normOf_smul, inner_smul_right2]; ring
  have hq : norm2 (y ⊞₂ ρ • x) * norm2 x - ρ * norm2 x ^ 2 - pairing2 y x ≤ norm2 y ^ 2 / (2 * ρ) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (norm2 (y ⊞₂ ρ • x) - ρ * norm2 x)]
  linarith

end PolarCombination

open PolarCombination

theorem pathApproximation_of_scaled_sum : ∃ C : ℝ, 0 < C ∧ ∀ (w : Setup2) (y x : w.A.M.F) (R D o Hx Rx heightY2 T : ℝ) (ρ t : ℝ≥0)
    (Qs : Finset Nat.Primes) (γ : Nat.Primes → ℝ), y.mean2 = 0 → w.PathApproximation y R D o → InAdaptedPathRange w.A x →
    norm2 x ^ 2 ≤ Hx → w.PathApproximation (ρ • x) Rx heightY2 (1 / (4 * T)) → 1 ≤ R → 1 ≤ Hx → 1 ≤ Rx → 0 ≤ heightY2 →
    100 ≤ T → 0 ≤ o → o ≤ 1 → 1 ≤ ρ →
    (∀ P ∈ Qs, γ P ≤ w.localPairing2 P y (t • x)) →
      w.PathApproximation (y ⊞₂ ρ • x) (2 * (R + Rx + 4))
        (D - ∑ P ∈ Qs, Real.log P * γ P +
          t * (∑ P ∈ Qs, Real.log P) * (pairing2 y x + norm2 y ^ 2 / (2 * ρ)) +
          C * t * (∑ P ∈ Qs, Real.log P) * (o + 1 / T) * Real.sqrt Hx + heightY2 +
          2000 * (R + Rx + 4) * Real.log (32 * (R + Rx + 4) * T))
        (o + 1 / T) := by
  refine ⟨100, by norm_num, ?_⟩
  intro w y x R D o Hx Rx heightY2 T ρ t Qs γ hy0 hyA hx hxH hPAux hR hH hRescale hBEstimate hT hONonneg hOLeOne hρ hγ
  obtain ⟨x₀, hx₀, hxe⟩ := hx
  have hTPos : 0 < T := by linarith
  have hOneLeRho : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hRhoPos : (0 : ℝ) < ρ := by linarith
  have hTNonneg : (0 : ℝ) ≤ t := t.coe_nonneg
  have hx0 : x.mean2 = 0 := by rw [← hxe]; exact (w.A.toEquivariantModel.degree_norm_embed hx₀).1
  have hnx : norm2 x ≤ Real.sqrt Hx := (le_abs_self _).trans (Real.abs_le_sqrt hxH)
  have hp0 : (ρ • x).mean2 = 0 := by rw [Filtration2.degree_smul, hx0, mul_zero]
  obtain ⟨w₁, h₁, hd₁⟩ := hyA
  have hDValueLeD : w.d.D w₁ ≤ D := h₁.ht
  let ν : ArithmeticModel.LocalPointData w.A :=
    ⟨Qs, fun P => (w.A.pl P).nu2 (t • x), fun P => ((w.A.pl P).center_properties (t • x) (t • x)).2.1⟩
  have hδ : (0 : ℝ) < 1 / (16 * T) := by positivity
  have hδ1 : 1 / (16 * T) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  obtain ⟨v, hV, hVBound, hν⟩ := exists_rat_approx_box_add w h₁ hp0 hPAux hδ hδ1 hR hRescale rfl rfl
  have hNuEstimate := hν ν
  simp only [adjustedD_eq_height_sub_support_sum] at hNuEstimate
  have hRadiusDivEq : 2 * (R + Rx + 4) / (1 / (16 * T)) = 32 * (R + Rx + 4) * T := by field_simp; ring
  rw [hRadiusDivEq] at hNuEstimate
  have hE : 1 / (4 * T) + 8 * (1 / (16 * T)) ≤ 1 / T := by
    have : 1 / (4 * T) + 8 * (1 / (16 * T)) = 3 / 4 * (1 / T) := by field_simp; ring
    rw [this]
    have : 0 < 1 / T := by positivity
    linarith
  have hCenteredOfMomentZero : ∀ z : w.A.M.F, z.mean2 = 0 → z.center2 = z := fun z hz => by
    rw [Filtration2.center2, hz, neg_zero, Filtration2.translate_zero]
  have hSmulFirstMomentZero : (t • x).mean2 = 0 := by rw [Filtration2.degree_smul, hx0, mul_zero]
  have hSumMomentZero : (y ⊞₂ ρ • x).mean2 = 0 := by rw [Filtration2.degree_box, hy0, hp0, add_zero]
  set L := ∑ P ∈ Qs, Real.log (P : ℕ) with hL
  have hLNonneg : 0 ≤ L := Finset.sum_nonneg fun P _ => Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have hNuWeightEq : supportWeight ν = L * (t * norm2 x) := by
    show ∑ P ∈ Qs, Real.log (P : ℕ) * dist ((w.A.pl P).nu2 (t • x)) ImportedChain.o = L * (t * norm2 x)
    rw [hL, Finset.sum_mul]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [(w.A.pl P).dist_center_origin, hCenteredOfMomentZero _ hSmulFirstMomentZero, normOf_smul]
  have hts' : supportWeight ν ≤ L * t * Real.sqrt Hx := by
    rw [hNuWeightEq, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hnx (mul_nonneg hLNonneg hTNonneg)
  have hNuWeightNonneg : 0 ≤ supportWeight ν := supportWeight_nonneg ν
  have hby : ∑ P ∈ Qs, Real.log (P : ℕ) * γ P ≤ weightedSum7 ν y := by
    show _ ≤ ∑ P ∈ Qs, Real.log (P : ℕ) * (w.A.pl P).b y ((w.A.pl P).nu2 (t • x))
    exact Finset.sum_le_sum fun P hP =>
      mul_le_mul_of_nonneg_left (hγ P hP) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
  have hSupportDiffLe : weightedSum7 ν (y ⊞₂ ρ • x) - weightedSum7 ν (ρ • x) ≤
      t * L * (pairing2 y x + norm2 y ^ 2 / (2 * ρ)) := by
    show ∑ P ∈ Qs, Real.log (P : ℕ) * (w.A.pl P).b (y ⊞₂ ρ • x) ((w.A.pl P).nu2 (t • x)) -
        ∑ P ∈ Qs, Real.log (P : ℕ) * (w.A.pl P).b (ρ • x) ((w.A.pl P).nu2 (t • x)) ≤ _
    rw [← Finset.sum_sub_distrib, hL, mul_comm (t : ℝ), mul_assoc, Finset.sum_mul]
    refine Finset.sum_le_sum fun P _ => ?_
    have hLogPNonneg : 0 ≤ Real.log (P : ℕ) := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ hLogPNonneg
    have hLocalTermLe := (le_abs_self _).trans ((w.A.pl P).abs_busemann_le (y ⊞₂ ρ • x) ((w.A.pl P).nu2 (t • x)))
    rw [(w.A.pl P).dist_center_origin, hCenteredOfMomentZero _ hSumMomentZero, hCenteredOfMomentZero _ hSmulFirstMomentZero, normOf_smul] at hLocalTermLe
    have hlo := ((w.A.pl P).inner_le_busemann (ρ • x) (t • x)).1
    rw [hCenteredOfMomentZero _ hp0, hCenteredOfMomentZero _ hSmulFirstMomentZero, inner_smul_smul, inner_self] at hlo
    have hk' := mul_le_mul_of_nonneg_left (norm_cross_term_le_gram y x hRhoPos) hTNonneg
    have e1 : (t : ℝ) * (norm2 (y ⊞₂ ρ • x) * norm2 x - ρ * norm2 x ^ 2) =
        norm2 (y ⊞₂ ρ • x) * (t * norm2 x) - ρ * t * norm2 x ^ 2 := by ring
    linarith
  have hw₁ := (abs_le.mp (weightedSupportSum_lipschitz ν w₁ y)).1
  have hDistMulWeightLe : dist w₁ y * supportWeight ν ≤ o * supportWeight ν := mul_le_mul_of_nonneg_right hd₁ hNuWeightNonneg
  have hdist : dist v (y ⊞₂ ρ • x) ≤ o + 1 / T := by
    have h1 := dist_triangle v (w₁ ⊞₂ ρ • x) (y ⊞₂ ρ • x)
    have h2 := dist_box_eq_of_compatible w₁ (ρ • x) y (ρ • x)
    rw [dist_self] at h2
    linarith
  have hSupportErrorLe := (abs_le.mp (weightedSupportSum_lipschitz ν v (y ⊞₂ ρ • x))).2
  have hvv' : dist v (y ⊞₂ ρ • x) * supportWeight ν ≤ (o + 1 / T) * supportWeight ν :=
    mul_le_mul_of_nonneg_right hdist hNuWeightNonneg
  have hEMulLe := mul_le_mul_of_nonneg_right hE hNuWeightNonneg
  have hWeightedErrorLe : (2 * o + 2 * (1 / T)) * supportWeight ν ≤ 100 * t * L * (o + 1 / T) * Real.sqrt Hx := by
    have h1 : (2 * o + 2 * (1 / T)) * supportWeight ν ≤ (2 * (o + 1 / T)) * (L * t * Real.sqrt Hx) :=
      mul_le_mul (by linarith) hts' hNuWeightNonneg (by positivity)
    have h2 : 0 ≤ (o + 1 / T) * (L * t * Real.sqrt Hx) := by positivity
    have hErrorMulReorder : 100 * (t : ℝ) * L * (o + 1 / T) * Real.sqrt Hx = 100 * ((o + 1 / T) * (L * t * Real.sqrt Hx)) := by
      ring
    have hErrorMulAssoc : 2 * (o + 1 / T) * (L * t * Real.sqrt Hx) = 2 * ((o + 1 / T) * (L * t * Real.sqrt Hx)) := by ring
    linarith
  have e2 : (2 * o + 2 * (1 / T)) * supportWeight ν =
      o * supportWeight ν + (o + 1 / T) * supportWeight ν + 1 / T * supportWeight ν := by ring
  refine ⟨v, ⟨hV.fin, hV.mean, hV.range, ?_⟩, hdist⟩
  linarith only [hNuEstimate, hDValueLeD, hw₁, hDistMulWeightLe, hSupportErrorLe, hvv', hEMulLe, hby, hSupportDiffLe, hWeightedErrorLe, e2]

end ZetaTheory
