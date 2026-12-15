/- Reading edition
Tracks shifted vertex products and signatures through dimension preserving maps, then
combines norm and Gram identities to pin down the transported products and their generator
orthogonality.
-/

module

public import P.PrimeCoordinates.C.CompatiblePairCancellationAndOrthogonality
public import P.PrimeCoordinates.S.StepFiberGramIdentities
public import P.PrimeCoordinates.P.ProfileRealizationClosedConeInvariance
import P.PrimeCoordinates.F.FixedVectorGramComparisons
import P.PrimeCoordinates.H.HatVectorExtremalEstimates

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProfileRealizations
open MetricCone CompleteCATZeroSpace EquivariantFiltrationPair WeightedCopies
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N} {d : EquivariantDimensionMap a b}
  {X Y : EquivariantFiltrationPair a} {X' : EquivariantFiltrationPair b} (Φ : EquivariantFamilyData Y 0) {B : ProfileRealization X'} {γ : GaloisWeightFamily (p := p)}
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem to_filtration_box_smul_of_cancels {x x' z : M.F} (h : Filtration2.IsOpposite (d.toFiltration3 x) (d.toFiltration3 x'))
    (hz : Filtration2.CancelsOnSteps x x' z) (t : ℝ≥0) : d.toFiltration3 (z ⊞₂ t • x) = d.toFiltration3 z ⊞₂ t • d.toFiltration3 x := by
  have k := (map_cancellation_and_gram d.toDimensionPreservingMap h hz).2.1
  simp only [EquivariantDimensionMap.toFiltration3] at k ⊢
  rw [toFiltration_box_of_gram_le _ (le_of_eq (by rw [toFiltration_smul, inner_smul_right2, inner_smul_right2, k])), toFiltration_smul]
theorem map_shifted_vertex_eq_box_half_h {Y' : EquivariantFiltrationPair b} (hY : d.AffineCompatible Y Y') :
    d.toFiltration3 Φ.shiftedVertexProduct = d.toFiltration3 Φ.b ⊞₂ (((p : ℝ≥0) + 1) / 2) • Y'.h 0 := by
  rw [EquivariantFamilyData.shiftedVertexProduct, to_filtration_box_smul_of_cancels hY.eval_pairing_cancels.symm
    (cancelsAt_zero_base Φ (cancelsAt_of_defect_nonpos (Φ.admissibleMultiplicityFamilies 0 (by norm_num)))).symm, hY.2]
theorem map_sig_eq_box_half_V {Y' : EquivariantFiltrationPair b} (hY : d.AffineCompatible Y Y') :
    d.toFiltration3 Φ.sig = d.toFiltration3 Φ.H₀ ⊞₂ (((p : ℝ≥0) + 1) / 2) • Y'.V' := by
  have hV := filtration_eq_of_rel hY
  rw [EquivariantFamilyData.sig, to_filtration_box_smul_of_cancels (hV.1 ▸ hV.2 ▸ Y'.opposite_V.symm) Φ.cancels_on_steps_and_gram_properties.1.symm, hV.2]
variable [IsAlgClosed K] (hM : M.mass2 = 1) (hN : N.mass2 = 1)
include hN in
theorem map_b_ortho_generators_succ (hX : d.AffineCompatible X X') (hK : Φ.HasDefectBound X 0) (B : ProfileRealization X') (i : ℕ) :
    IsOrthogonalWithZeroGram B (i + 1) (d.toFiltration3 Φ.b) := by
  intro δ
  have step := fun t => (B.upper_companion hN succEmbedding).eval_pairing_cancels hN ((d.toFiltration3 Φ.b).step t) (fun v φ hφ hvMem => by
    have hv' : embedVector succEmbedding v ≠ 0 := fun h => hvMem (by rw [← embedForm_embedVector succEmbedding, h, map_zero])
    have hLift := X'.filtration_compatible (hφ.embedForm succEmbedding) (d := embedVector succEmbedding v) (by rwa [embedForm_embedVector])
    change Filtration2.IsCellSplit (X'.F (embedVector succEmbedding v)) (X'.H (embedForm succEmbedding φ)) _
    rw [hX.F hv', hX.H (hφ.embedForm succEmbedding)] at hLift ⊢
    exact (map_cancellation_and_gram d.toDimensionPreservingMap hLift ((hK.hasDefectBound_b_cancels Φ).2 v φ hφ hvMem).1).1 t) δ (e p i) (coordForm2 p i)
    (admissible_coordForm i) (by simp)
  have hf := PrimeWeights.gram_eq_zero_of_steps_and_first_moment (fun t => (step t).1) (degree_norm_embed _ (e_ne_zero2 i))
  have hh := PrimeWeights.gram_eq_zero_of_steps_and_first_moment (fun t => (step t).2) (firstMoment_H_eq_zero _ (admissible_coordForm i))
  rw [B.reindex_realize, ← EquivariantFiltrationPair.f, reindex_f] at hf
  rw [B.reindex_realize, ← EquivariantFiltrationPair.h, reindex_h] at hh
  exact ⟨(isOpposite_f_h _ (succEmbedding i)).cancels_of_le_either (by rw [hf, hh, add_zero]), hf⟩
include hM in
theorem shifted_norm_and_split_of_ortho {P : N.F} (h0 : pairing2 (d.toFiltration3 Φ.b) P = 0) (h₁ : norm2 P ^ 2 ≤ pairing2 (d.toFiltration3 Φ.H₀) P)
    (h₂ : norm2 P ^ 2 = (p + 1) ^ 2 * norm2 (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g) :
    norm2 Φ.shiftedVertexProduct ^ 2 = Y.S ^ 2 / 2 ∧ d.toFiltration3 Φ.H₀ = d.toFiltration3 Φ.b ⊞₂ P ∧
      pairing2 (d.toFiltration3 Φ.H₀) (d.toFiltration3 Φ.b) = pairing2 Φ.H₀ Φ.b := by
  have hNormFilt : ∀ z, norm2 (d.toFiltration3 z) = norm2 z := norm_toFiltration _
  have hQ : norm2 (d.toFiltration3 Φ.b ⊞₂ P) ^ 2 = norm2 Φ.b ^ 2 + norm2 P ^ 2 := by rw [normOf_box_sq, h0, hNormFilt]; ring
  have hx : norm2 (d.toFiltration3 Φ.H₀) ^ 2 = Y.doubleLowerThreshold := by rw [hNormFilt, Φ.norm_H0_sq_eq_doubleLowerThreshold]
  have lb : _ ≤ pairing2 (d.toFiltration3 Φ.H₀) (d.toFiltration3 Φ.b) := gram_le_gram_toFiltration _ _ _; have := gram_H_base_eq_norm_sq Φ (e_ne_zero2 0)
  have := vectorStarNorm_sq_eq hM Y; have := Φ.norm_b_sq_expansion; have := Φ.half_S_sq_le_norm_shifted_sq hM
  have eq := eq_add_of_norm_le (w := d.toFiltration3 Φ.H₀) ((pow_le_pow_iff_left₀ (normOf_nonneg _) (normOf_nonneg _)
    two_ne_zero).1 (by linarith)) (by linarith)
  have up := inner_box_left_of_compatible (d.toFiltration3 Φ.H₀) (d.toFiltration3 Φ.b) P
  have n := congrArg (fun z => norm2 z ^ 2) eq
  rw [← eq, inner_self] at up
  exact ⟨by linarith, eq, by linarith⟩
omit [IsAlgClosed K] in
theorem splitPowerCoordinates {u : N.F} (h₁ : IsOrthogonalWithZeroGram B 1 u) :
    u ⊞₂ (B.weight3 γ.roundedProfile).f 1 ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.weight3 γ).V' =
      u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.weight3 γ).h 0 ⊞₂ B.level2 γ.extendedProfile3 γ.roundingDeficit 1 := by
  rw [← f_box_h_scale_eq_principal B γ 1, V', smul_box]
  generalize ((p : ℝ≥0) + 1) / 2 = t
  have o := isOpposite_f_h (B.weight3 γ) 1
  have o' := o.symm.smul t
  have k := fun {x} (hx : (B.weight3 γ).cancelsAt 1 x) => o.symm.compatible_smul_pair hx.symm t
  have c := cancelsAt_f_of_compatible2 (B.realizations_compatible γ.roundedProfile γ) 1 1
  have l := o.compatible_smul (cancelsAt_h_of_compatible2 (B.realizations_compatible γ γ) 1 0) t
  rw [← o'.box_add_assoc (k (o.compatible_box (h₁ γ).1 c)) (k l),
    ← o'.box_add_assoc (k (o.compatible_box (h₁ γ).1 l)) (k c)]
  congr 1
  rw [box_comm, ← (isOpposite_f_h _ 1).box_add_assoc
    ((isOpposite_f_h _ 1).compatible_smul (cancelsAt_h_of_compatible2 (B.realizations_compatible γ γ.roundedProfile) 1 0) t) (h₁ γ.roundedProfile).1, box_comm _ u]
include hM hN in
theorem constant_weight_fiber_decomposition (hX : d.AffineCompatible X X') (hK : Φ.HasDefectBound X 0) (hγ : d.AffineCompatible Y (B.weight3 γ))
    (h₁ : norm2 ((B.weight3 γ.roundedProfile).f 1) ^ 2 ≤ pairing2 (d.toFiltration3 Φ.H₀) ((B.weight3 γ.roundedProfile).f 1))
    (h₂ : norm2 ((B.weight3 γ.roundedProfile).f 1) ^ 2 =
      (p + 1) ^ 2 * norm2 (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g) :
    norm2 Φ.shiftedVertexProduct ^ 2 = Y.S ^ 2 / 2 ∧ d.toFiltration3 Φ.H₀ = d.toFiltration3 Φ.b ⊞₂ (B.weight3 γ.roundedProfile).f 1 ∧
      pairing2 (d.toFiltration3 Φ.H₀) (d.toFiltration3 Φ.b) = pairing2 Φ.H₀ Φ.b ∧
      d.toFiltration3 Φ.sig = d.toFiltration3 Φ.shiftedVertexProduct ⊞₂ B.level2 γ.extendedProfile3 γ.roundingDeficit 1 ∧
      ∀ δ i, 1 ≤ i → (B.weight3 δ).cancelsAt i (d.toFiltration3 Φ.shiftedVertexProduct) ∧ pairing2 (d.toFiltration3 Φ.shiftedVertexProduct) ((B.weight3 δ).f i) = 0 := by
  have hb := map_b_ortho_generators_succ Φ hN hX hK B
  obtain ⟨e₁, e₂, e₃⟩ := shifted_norm_and_split_of_ortho Φ hM ((hb 0 γ.roundedProfile).2) h₁ h₂
  refine ⟨e₁, e₂, e₃, by rw [map_sig_eq_box_half_V Φ hγ, e₂, splitPowerCoordinates (hb 0), ← map_shifted_vertex_eq_box_half_h Φ hγ], fun δ i hi => ?_⟩
  rcases i with _ | j; · omega
  rw [map_shifted_vertex_eq_box_half_h Φ hγ]
  exact ((hb j).box ((isolatedAt_h_of_ne B γ (Nat.succ_ne_zero j).symm).smul _)) δ
end AuxiliaryTheory.PrimeCoordinates.ProfileRealizations
