/- Reading edition
Builds a SharpDegreeWitness below c • L and bounds X.S ^ 2 for extremal pairs, and
under M.mass2 = 1 bounds crossPairing and splits G.star 1 via orthogonal sums.
-/

module

public import P.PrimeCoordinates.P.PrimeSelectionFiltrationConstruction
public import P.PrimeCoordinates.F.FiltrationOrderAndCrossPairing

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.AbcCriteria
open MetricCone CompleteCATZeroSpace LocalModels EquivariantFiltrationPair
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {X G L P R T T' W : EquivariantFiltrationPair a} {η : FrobeniusProjectiveFiltration p M}

structure SharpDegreeWitness (L G : EquivariantFiltrationPair a) (η : FrobeniusProjectiveFiltration p M) : Prop where
  fin : η.HasFiniteDegree2
  norm_sq_eq_half_pairing : norm2 η ^ 2 = pairing4 G G / 2
  fib : ∀ s, η.eval2 (embed2 p s) = G.projectiveHalfBoxSum s
  deg : ∀ Z, Compatible3 Z L → indexWeight Z η = (p - 1) * pairing4 L G / 2 - (p + 1) * crossPairing Z L G

theorem PrescribedPairingFiltration.to_sharp_degree_witness (h : PrescribedPairingFiltration L G η) : SharpDegreeWitness L G η := ⟨h.fin, h.norm_sq_eq_half_pairing, h.eval2, fun _ => h.indexWeight_eq_sum_sub_degree⟩

theorem SharpDegreeWitness.smul (h : SharpDegreeWitness L G η) (t : ℝ≥0) : SharpDegreeWitness L (t • G) (t • η) where
  fin := h.fin.smul t
  norm_sq_eq_half_pairing := by rw [normOf_smul, mul_pow, h.norm_sq_eq_half_pairing, pairing_smul_smul2]; ring
  fib s := by rw [ProjectiveFiltration.eval_smul, h.fib, smul_projective_coordinate]
  deg Z hDataZ := by
    have h₁ : AbcCriteria.indexWeight Z (t • η) = t * AbcCriteria.indexWeight Z η := ProjectiveFiltration.filtrationScore_smul _ _ _ _
    rw [h₁, h.deg Z hDataZ, pairing_smul_right, cross_pairing_smul_right]
    ring

theorem exists_sharpDegreeWitness_of_le_smul (hL : L.IsExtremal) {c : ℝ≥0} (hG : Le G (c • L)) : ∃ η : FrobeniusProjectiveFiltration p M, SharpDegreeWitness L G η := by
  have hc : c + 1 ≠ 0 := by positivity
  have h₁ : Le G ((c + 1) • L) :=
    hG.trans (smul_le_smul_of_le L le_self_add) (compatible_smul_right (compatible_of_le_smul hG) _)
  have h₂ := h₁.smul (c + 1)⁻¹
  rw [inv_smul_smul2 hc] at h₂
  obtain ⟨B, hB⟩ := h₂
  obtain ⟨w, hw, -⟩ := exists_self_pairing_filtration hL
  exact ⟨_, by simpa only [smul_inv_smul2 hc] using (prescribed_pairing_box_constantLift hw hB OnePoint.infty).to_sharp_degree_witness.smul (c + 1)⟩

variable [IsAlgClosed K] (hM : M.mass2 = 1)
include hM

theorem pairing_le_scaled_cross_pairing (hR : R.IsExtremal) (hP : P.IsExtremal) (hPR : Compatible3 P R) {c : ℝ≥0} (hG : Le G (c • R)) :
    (p - 1) * pairing4 R G / 2 ≤ crossPairing ((2 : ℝ≥0) • P) (((p : ℝ≥0) + 1) • R) G := by
  obtain ⟨η, hη⟩ := exists_sharpDegreeWitness_of_le_smul hR hG
  have hk : (p : ℝ≥0) + 1 ≠ 0 := by positivity
  have h₁ := filtrationScore_le_genericInner ((2 / ((p : ℝ≥0) + 1)) • P) hη.fin
  rw [normOf_eq_zero.1 ((norm_projectiveLimitModel _).trans (hP.S_rescaled_eq_zero hM)), inner_zero_right2, hη.deg _ (compatible_smul_left hPR _)] at h₁
  have h₂ := cross_pairing_smul_both ((p : ℝ≥0) + 1) ((2 / ((p : ℝ≥0) + 1)) • P) R G
  rw [EquivariantFiltrationPair.smul_smul2, mul_div_cancel₀ _ hk] at h₂
  rw [h₂]
  push_cast
  linarith

omit [IsAlgClosed K] hM in
theorem norm_sq_le_of_extremal (hR : R.IsExtremal) (h : Compatible3 X R) : X.S ^ 2 ≤ R.S ^ 2 - 2 * (p + 1) * (p - 1) * crossPairing X R R +
    2 * ((p + 1) * dist (X.projectiveHalfBoxSum OnePoint.infty) (R.projectiveHalfBoxSum OnePoint.infty)) ^ 2 := by
  obtain ⟨w, hw, hw'⟩ := exists_self_pairing_filtration hR
  have hp : (1 : ℝ≥0) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hIndexWeightEq : ∀ Z : EquivariantFiltrationPair a, indexWeight Z (projectiveLimitModel R) = (p - 1) * indexWeight Z w := fun Z => by
    have h₁ : indexWeight Z (((p : ℝ≥0) - 1) • w) = ((p : ℝ≥0) - 1 : ℝ≥0) * indexWeight Z w := ProjectiveFiltration.filtrationScore_smul _ _ _ _
    rw [← hw', h₁, NNReal.coe_sub hp]
    simp
  have h₁ := norm_sq_variation_bounds h
  rw [hIndexWeightEq, hIndexWeightEq, hw.indexWeight_eq_sum_sub_degree h, hw.indexWeight_eq_sum_sub_degree R.compatible_refl, cross_pairing_eq_of_le (Le.refl2 R) R.compatible_refl R.compatible_refl] at h₁
  linarith

section ScaledLevelEstimates
variable (hc : Compatible3 T T') (hW : IsCompatibleDecomposition (((p : ℝ≥0) + 1) • G) T' W) (hW' : IsCompatibleDecomposition ((2 : ℝ≥0) • L) T W)
include hc hW hW'
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] hM

theorem compatible_with_both_summands : Compatible3 G T ∧ Compatible3 G T' := by
  have hk : (p : ℝ≥0) + 1 ≠ 0 := by positivity
  exact ⟨compatible_of_smul_left hk (hW.symm.compatible_right_of_sum hc.symm (sum_compatible_right hW')), compatible_of_smul_left hk hW.1⟩

omit hc in
theorem pairing_balance_of_sum_certificates {Z : EquivariantFiltrationPair a} (hG : Compatible3 G Z) (hL : Compatible3 L Z) (hT : Compatible3 T Z) (hT' : Compatible3 T' Z) :
    (p + 1) * pairing4 G Z + pairing4 T' Z = 2 * pairing4 L Z + pairing4 T Z := by
  have h₁ := hW.pairing4 (compatible_smul_left hG _) hT'
  have h₂ := hW'.pairing4 (compatible_smul_left hL _) hT
  rw [pairing_smul_left] at h₁ h₂
  push_cast at h₁ h₂
  linarith
end ScaledLevelEstimates

theorem star_eq_add_of_orthogonal_certificates (hL : L.IsExtremal) (h₁ : Le G L) (h₂ : Le L ((p : ℝ≥0) • G)) {c : ℝ≥0} (hT : Le T (c • L))
    (hT' : Le T' (c • L)) (hc : Compatible3 T T') (h0 : pairing4 T T' = 0) (hW : IsCompatibleDecomposition (((p : ℝ≥0) + 1) • G) T' W)
    (hW' : IsCompatibleDecomposition ((2 : ℝ≥0) • L) T W) (s) : G.star 1 (embed2 p s) = T.projectiveHalfBoxSum s ⊞₂ T'.projectiveHalfBoxSum s := by
  have hp : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  obtain ⟨hG2, hRight⟩ := compatible_with_both_summands hc hW hW'
  have hRealizationsCompatible := h₁.realizations_compatible
  have hTSymm2 := (compatible_of_le_smul hT).symm
  have hTSymm := (compatible_of_le_smul hT').symm
  have hGComparison := pairing_balance_of_sum_certificates hW hW' G.compatible_refl hRealizationsCompatible.symm hG2.symm hRight.symm
  have eL := pairing_balance_of_sum_certificates hW hW' hRealizationsCompatible L.compatible_refl hTSymm2.symm hTSymm.symm
  have eT := pairing_balance_of_sum_certificates hW hW' hG2 hTSymm2 T.compatible_refl hc.symm
  have hTPrimeComparison := pairing_balance_of_sum_certificates hW hW' hRight hTSymm hc T'.compatible_refl
  rw [pairing_comm2 T' T, h0] at eT
  rw [h0] at hTPrimeComparison
  obtain ⟨ξ, hξ⟩ := exists_sharpDegreeWitness_of_le_smul hL hT
  have hXiWeightEq : indexWeight G ξ = pairing4 T T / 2 := by
    rw [hξ.deg G hRealizationsCompatible, crossPairing_comm, cross_pairing_eq_of_le h₁ hG2 hTSymm2]
    linarith
  have hL' : ((p : ℝ≥0)⁻¹ • L).IsExtremal := by simpa only [zpow_neg_one] using hL.smul_zpow_p hM (-1)
  have h₂' : Le ((p : ℝ≥0)⁻¹ • L) G := by simpa only [inv_smul_smul2 hp] using h₂.smul (p : ℝ≥0)⁻¹
  obtain ⟨witnessTPrime, hWitnessTPrime⟩ := exists_sharpDegreeWitness_of_le_smul (G := T') (c := c * p) hL' (by rwa [← EquivariantFiltrationPair.smul_smul2, smul_inv_smul2 hp])
  have hWitnessTPrimeWeightEq : indexWeight G witnessTPrime = pairing4 T' T' / 2 := by
    rw [hWitnessTPrime.deg G h₂'.realizations_compatible.symm, cross_pairing_eq_of_le h₂' (compatible_smul_left hTSymm _) hRight, pairing_smul_left]
    have : pairing4 T' T' = 2 * pairing4 L T' - (p + 1) * pairing4 G T' := by linarith
    rw [this]
    push_cast
    field_simp
    ring
  have hIndexWeightLe : indexWeight G ξ + indexWeight G witnessTPrime ≤ indexWeight G (ξ ⊞₂ witnessTPrime) := ProjectiveFiltration.filtrationScore_add_le_box _ _ hξ.fin hWitnessTPrime.fin
  have hip : pairing2 ξ witnessTPrime ≤ 0 := by
    simpa only [hξ.fib, hWitnessTPrime.fib, gram_same_coordinate hc, h0, zero_div] using ProjectiveFiltration.gram_le_gram_eval ξ witnessTPrime (embed2 p s)
  have hNormBoxSq := normOf_box_sq ξ witnessTPrime
  rw [hξ.norm_sq_eq_half_pairing, hWitnessTPrime.norm_sq_eq_half_pairing] at hNormBoxSq
  have hS : G.S ^ 2 ≤ pairing4 T T / 2 + pairing4 T' T' / 2 := by
    have h₃ : G.S ^ 2 ≤ scaledCoordinateDist G L ^ 2 := pow_le_pow_left₀ (normOf_nonneg _) (S_le_scaled_coordinate_dist hM G hL) 2
    rw [scaled_coordinate_dist_sq hRealizationsCompatible, ← pairing_self, ← pairing_self] at h₃
    rw [pairing_comm2 T' G, pairing_comm2 L G, pairing_comm2 T G] at hGComparison
    rw [pairing_comm2 T' L, pairing_comm2 T L] at eL
    nlinarith
  have hh : ξ ⊞₂ witnessTPrime = projectiveLimitModel G := (model_satisfies_limit_condition G).eq_of_norm_sq_le (hξ.fin.box hWitnessTPrime.fin) (by
    change _ ≤ 2 * indexWeight G (ξ ⊞₂ witnessTPrime) - _
    rw [norm_projectiveLimitModel]
    linarith)
  have hPairNonneg : 0 ≤ pairing2 ξ witnessTPrime := by
    rw [hh, index_weight_model_eq_sq] at hIndexWeightLe
    rw [hh, norm_projectiveLimitModel] at hNormBoxSq
    linarith
  rw [← model_generic_fiber_eq_star, ← hh, ProjectiveFiltration.eval_box_of_gram_le, hξ.fib, hWitnessTPrime.fib]
  rwa [hξ.fib, hWitnessTPrime.fib, gram_same_coordinate hc, h0, zero_div]

end AuxiliaryTheory.PrimeCoordinates.AbcCriteria
