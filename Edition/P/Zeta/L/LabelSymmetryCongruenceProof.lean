/- Reading edition
Shows Witt vector matrix congruence modulo pⁿ preserves constant coefficients,
determinants, and frame multiplication, proving that label symmetry is invariant under
prime-power matrix congruences.
-/

module

public import P.Zeta.L.LabelSymmetryStatementDefinitions
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.T.TransportedFamilyWeightsAndGramIdentities

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ZetaTheory.WittFrameConstruction
open AuxiliaryTheory.CoordinateModels (MatchedGenerated ControlledApprox mapFilt)

namespace LabelSymmetryModPowCongruence

variable {p : ℕ} [Fact p.Prime]

theorem constant_coeff_eq_of_pow_dvd_sub {n : ℕ} (hn : 0 < n) {x y : WittRing2 p} (hxy : (p : WittRing2 p) ^ n ∣ x - y) :
    WittVector.constantCoeff x = WittVector.constantCoeff y := by
  obtain ⟨c, hc⟩ := hxy
  have hp : WittVector.constantCoeff (p : WittRing2 p) = 0 := by
    rw [map_natCast]; exact CharP.cast_eq_zero _ p
  have h := congrArg (WittVector.constantCoeff (p := p) (R := PrimeCoordinates.PrimeFieldClosure p)) hc
  rw [map_sub, map_mul, map_pow, hp, zero_pow hn.ne', zero_mul] at h
  exact sub_eq_zero.mp h

theorem map_constant_coeff_eq_of_pow_dvd_sub {B : Type} {n : ℕ} (hn : 0 < n) {g h : Matrix B B (WittRing2 p)}
    (hgh : ∀ a b, (p : WittRing2 p) ^ n ∣ g a b - h a b) :
    g.map WittVector.constantCoeff = h.map WittVector.constantCoeff :=
  Matrix.ext fun a b => constant_coeff_eq_of_pow_dvd_sub hn (hgh a b)

theorem constant_coeff_det2 {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (WittRing2 p)) :
    WittVector.constantCoeff g.det = (g.map WittVector.constantCoeff).det := by
  rw [RingHom.map_det]; rfl

theorem is_frame_mul_of_is_unit_det {B σ : Type} [Fintype B] [DecidableEq B] {L : Matrix σ B (WittRing2 p)} {g : Matrix B B (WittRing2 p)}
    (hL : HasIndependentResidueRows L) (hg : IsUnit g.det) : HasIndependentResidueRows (L * g) := by
  set g' := g.map (WittVector.constantCoeff (p := p) (R := PrimeCoordinates.PrimeFieldClosure p))
  have hg' : IsUnit g' := by
    rw [Matrix.isUnit_iff_isUnit_det, ← constant_coeff_det2]; exact hg.map _
  have hrows : (fun α l => ((L * g) α l).coeff 0) =
      fun α => Matrix.vecMulLinear g' (fun l => (L α l).coeff 0) := by
    funext α l
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.mul_apply, g', Matrix.map_apply,
      ← WittVector.constantCoeff_apply, map_sum, map_mul]
  unfold HasIndependentResidueRows
  rw [hrows]
  refine LinearIndependent.map' hL _ (LinearMap.ker_eq_bot.mpr ?_)
  exact Matrix.vecMul_injective_iff_isUnit.mpr hg'

theorem pow_dvd_mul_sub_mul_entry {B σ : Type} [Fintype B] {n : ℕ} (L : Matrix σ B (WittRing2 p)) {g h : Matrix B B (WittRing2 p)}
    (hgh : ∀ a b, (p : WittRing2 p) ^ n ∣ g a b - h a b) (α : σ) (l : B) :
    (p : WittRing2 p) ^ n ∣ (L * g) α l - (L * h) α l := by
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun k _ => by rw [← mul_sub]; exact dvd_mul_of_dvd_right (hgh k l) _

end LabelSymmetryModPowCongruence

open LabelSymmetryModPowCongruence in
theorem label_symmetry_mod_pow_congruence : LabelSymmetryModPowCongruence := by
  intro p _ _ W n ζ ξ κ hn _ _ hξ B _ _ g h hgh hg
  obtain ⟨hGCoeff, hGApprox⟩ := hg
  refine ⟨?_, fun Z I τ _ _ L a hACond hL => ?_⟩
  · refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, constant_coeff_det2, ← map_constant_coeff_eq_of_pow_dvd_sub hn hgh, ← constant_coeff_det2]
    exact (hGCoeff.map WittVector.constantCoeff).ne_zero
  · obtain ⟨E, hE, hEApprox⟩ := hGApprox Z L a hACond hL
    refine ⟨E, hE, fun ε hε => ?_⟩
    obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, hApproxError⟩ := hEApprox ε hε
    refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun i => ?_⟩
    have hc := hξ.congr Z (L i * g) (L i * h) (a i) hACond (is_frame_mul_of_is_unit_det (hL i) hGCoeff) (pow_dvd_mul_sub_mul_entry (L i) hgh)
    have hi : ControlledApprox (mapFilt hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε := hApproxError i
    rw [hc] at hi
    exact hi

end ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors
