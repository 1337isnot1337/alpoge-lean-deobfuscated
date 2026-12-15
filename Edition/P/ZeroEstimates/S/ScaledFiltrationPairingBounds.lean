/- Reading edition
Establishes upper and lower bounds for the local pairing of centered filtrations with a
nonnegative scalar multiple of a reference filtration in terms of Gram pairings and
squared norms.
-/

module
public import P.Auxiliary.P.PlaceLubMapAndBusemannFunctions
public import P.Auxiliary.A.AdjustedDegreeDefectEstimates
import P.Auxiliary.B.BoundedStepProfilesAndIntegrals

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.admissibleDefect
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone ZeroEstimates.Field

variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏)

theorem pairing_add_smul_le {x F : Filtration2 𝔏} (hx : x.mean2 = 0) (hF : F.mean2 = 0) {ρ : ℝ≥0} (hρ : 0 < ρ) (a : ℝ≥0) :
    v.b (x ⊞₂ ρ • F) (v.nu2 (a • F)) ≤
      a * (ρ * norm2 F ^ 2 + pairing2 x F + norm2 x ^ 2 / (2 * ρ)) := by
  have hm := v.mass_eq_one
  have hRhoPos : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hFirstMomentZero : (x ⊞₂ ρ • F).mean2 = 0 := by
    rw [Filtration2.degree_box, Filtration2.degree_smul, hx, hF]; simp
  have haM : (a • F).mean2 = 0 := by rw [Filtration2.degree_smul, hF]; simp
  have hb := (le_abs_self _).trans (v.abs_busemann_le (x ⊞₂ ρ • F) (v.nu2 (a • F)))
  rw [v.dist_center_origin] at hb
  set Y := norm2 (x ⊞₂ ρ • F).center2 with hYDef
  set N := norm2 (a • F).center2 with hNSpec
  have hYNonneg : 0 ≤ Y := normOf_nonneg _
  have hNNonneg : 0 ≤ N := normOf_nonneg _
  have hF0 : 0 ≤ norm2 F := normOf_nonneg _
  have hYSqEq : Y ^ 2 = norm2 x ^ 2 + (ρ : ℝ) ^ 2 * norm2 F ^ 2 + 2 * ρ * pairing2 x F := by
    rw [hYDef, Filtration2.normOf_truncation_sq hm, hFirstMomentZero, normOf_box_sq, normOf_smul, inner_smul_right2]; ring
  have hN2 : N ^ 2 = ((a : ℝ) * norm2 F) ^ 2 := by
    rw [hNSpec, Filtration2.normOf_truncation_sq hm, haM, normOf_smul]; ring
  have haF : 0 ≤ (a : ℝ) * norm2 F := mul_nonneg a.2 hF0
  have hN : N = a * norm2 F := by
    nlinarith [sq_nonneg (N - a * norm2 F), sq_nonneg (N + a * norm2 F)]
  have key : Y * norm2 F ≤ Y ^ 2 / (2 * ρ) + ρ * norm2 F ^ 2 / 2 := by
    rw [div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (Y - ρ * norm2 F), hRhoPos]
  have heq : Y ^ 2 / (2 * ρ) + ρ * norm2 F ^ 2 / 2 = ρ * norm2 F ^ 2 + pairing2 x F + norm2 x ^ 2 / (2 * ρ) := by
    rw [hYSqEq]; field_simp; ring
  calc v.b (x ⊞₂ ρ • F) (v.nu2 (a • F)) ≤ Y * N := hb
    _ = a * (Y * norm2 F) := by rw [hN]; ring
    _ ≤ a * (Y ^ 2 / (2 * ρ) + ρ * norm2 F ^ 2 / 2) := mul_le_mul_of_nonneg_left key a.2
    _ = _ := by rw [heq]

theorem norm_sq_le_pairing_smul {F : Filtration2 𝔏} (hF : F.mean2 = 0) (ρ a : ℝ≥0) :
    a * ρ * norm2 F ^ 2 ≤ v.b (ρ • F) (v.nu2 (a • F)) := by
  have hm := v.mass_eq_one
  have h := (v.inner_le_busemann (ρ • F) (a • F)).1
  rw [Filtration2.inner_truncation hm, inner_smul_smul, inner_self, Filtration2.degree_smul, Filtration2.degree_smul, hF] at h
  nlinarith [h]

end ZeroEstimates.Field.Quantitative2.admissibleDefect
