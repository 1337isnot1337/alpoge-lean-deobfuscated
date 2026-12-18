/- Reading edition
Using ultrapowers and Gram bounds, proves Y.S^2 = roundingErrorIntegral and at
regular levels builds rounding step fibers and proves HasDefectBound for dominated G.
-/

module

public import P.PrimeCoordinates.A.AffineCompatibleWeightedSystems
public import P.PrimeCoordinates.S.StepFiberGramComparison
public import P.PrimeCoordinates.U.UltralimitsOfApproximateStepFibers
import P.PrimeCoordinates.S.StepFiberCancellationAndDefect
import P.PrimeCoordinates.M.MixedProfileUniformBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open EquivariantFiltrationPair ProfileRealizations ResidualDecomposition
theorem exists_extension_step_fiber_gram_le (S : AdmissibleDimensionMap K (finitaryGL p)) {X : EquivariantFiltrationPair S.src.a} {X' : EquivariantFiltrationPair S.tgt.a} (hX : S.d.MapsBasePair X X')
    (z : S.tgt.M.F) (hz : Filtration2.CancelsOnSteps X'.V X'.V' z) :
    ∃ (T : AdmissibleDimensionMap K (finitaryGL p)) (E : Ext S T) (Φ : EquivariantFamilyData (X.transfer3 E.i) 0) (Ψ : EquivariantFamilyData (X.transfer3 E.i).dual 0), Φ.Good E.i ∧
      pairing2 (T.d.toFiltration3 (T.src.a.toFiltration3 (swapCoords p 0 1) Ψ.sig)) (E.i'.toFiltration3 z) ≤ pairing2 (T.d.toFiltration3 Φ.sig) (E.i'.toFiltration3 z) := by
  have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) (Ultrafilter.of atTop : Ultrafilter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  choose Φ Ψ pos var _ _ le using fun n : ℕ =>
    exists_step_fibers_map_gram_bound S.src.one S.d hX z hz (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨T, ⟨E⟩⟩ := exists_ultrapower_extension (Ultrafilter.of atTop : Ultrafilter ℕ) S
  obtain ⟨Φ', -, ⟨hPhiLimitLeft, hPhiLimitRight⟩, -, pos', var'⟩ := EquivariantFamilyData.exists_zero_error_ultralimit E hε Φ
  obtain ⟨Ψ₁, -, ⟨hPsiLimitLeft, hPsiLimitRight⟩, -⟩ := EquivariantFamilyData.exists_zero_error_ultralimit (E.restrictAction (tau2 p)) (X := X.dual) hε Ψ
  obtain ⟨psiDual, hSigma3, -⟩ := stepFiber_transport_of_eq (transfer_dual E.i X) Ψ₁
  refine ⟨T, E.toExt, Φ', psiDual, ⟨fun Z => pos' Z fun n => pos n Z, fun Y => var' Y fun n => var n Y⟩, ?_⟩
  have hUltra : UniformlyTruncatableAlong (Ultrafilter.of atTop) fun n => S.src.a.toFiltration3 (swapCoords p 0 1) (Ψ n).sig :=
    hPsiLimitLeft.of_eventually_measure_eq fun n => by rw [GroupAction2.toFiltration3, FiniteRankModel.mapFiltration, Filtration2.distribution_map]
  have lim : ∀ {x : ℕ → S.src.M.F}, UniformlyTruncatableAlong (Ultrafilter.of atTop) x → Tendsto (fun n => pairing2 (S.d.toFiltration3 (x n)) z)
      (Ultrafilter.of atTop : Ultrafilter ℕ) (𝓝 (pairing2 (T.d.toFiltration3 (E.U.lim x)) (E.i'.toFiltration3 z))) := fun hx => by
    rw [E.dimension_map_lim hx, E.target_embedding_eq_lim_const]
    exact E.U'.tendsto_scaled_inner (fun _ => S.tgt.one) (hx.of_eventually_measure_eq fun n => law_toFiltration _ _) (UniformlyTruncatableAlong.const z)
  have h := le_of_tendsto_of_tendsto' ((lim hUltra).sub hε) (lim hPhiLimitLeft) le
  rwa [sub_zero, ← E.action_ultralimitFiltration _ hPsiLimitLeft, ← hPhiLimitRight, ← show psiDual.sig = E.U.lim _ from hSigma3.trans hPsiLimitRight] at h
namespace AffineWeightedSystem
variable (σ : AffineWeightedSystem K p)
theorem sq_eq_rounding_error_integral {Y γ} (h : σ.HasProfile Y γ) : Y.S ^ 2 = γ.roundingErrorIntegral σ.B.m := by
  obtain ⟨T, E, Φ, -, good, -⟩ := exists_extension_step_fiber_gram_le σ.S h.affineCompat 0
    (((σ.B.realize γ).opposite_V.compatible_iff_inner_add_eq_zero _).2 (by rw [inner_zero_left2, inner_zero_left2, add_zero]))
  have h₁ := (σ.push E).S_sq_eq_roundingErrorIntegral_of_defect_nonpos (h.push E) Φ
    (defect_nonpos_of_cancels_at (cancels_at_two_H0_of_compatible (h.push E).compat (good.1 (σ.X.f 2)) (good.1 (σ.X.h 2))))
  rwa [transfer_S σ.S.src.one, ProfileRealization.map_measure] at h₁
private theorem mapped_shift_eq_rounding_of_gram_le {l : ℝ≥0} (hl : IsRegularRoundingLevel p σ.B.m l) (Φ : EquivariantFamilyData (l • σ.X) 0) (Ψ : EquivariantFamilyData (l • σ.dual.X) 0)
    (h : pairing2 (σ.S.d.toFiltration3 (σ.S.src.a.toFiltration3 (swapCoords p 0 1) Ψ.sig)) (σ.B.profileDiff (BoundedProfile.const l).roundingDeficit (BoundedProfile.const l).roundingExcess 0) ≤
      pairing2 (σ.S.d.toFiltration3 Φ.sig) (σ.B.profileDiff (BoundedProfile.const l).roundingDeficit (BoundedProfile.const l).roundingExcess 0)) :
    σ.S.d.toFiltration3 Φ.shiftedVertexProduct = σ.B.profileDiff (BoundedProfile.const l).roundingDeficit (BoundedProfile.const l).roundingExcess 0 := by
  set γ : BoundedProfile (p := p) := .const l
  obtain ⟨n₁, -, -, e₁, k₁⟩ := σ.shifted_vertex_filtration_splitting hl Φ
  obtain ⟨-, -, -, e₂, k₂⟩ := σ.dual.shifted_vertex_filtration_splitting (by rwa [ProfileRealization.dual_measure]) Ψ
  have flip : ∀ δ δ', σ.dual.B.profileDiff δ δ' 1 = σ.B.profileDiff δ' δ 1 := fun δ δ' => by
    rw [ProfileRealization.profileDiff, ProfileRealization.dual_realize, ProfileRealization.dual_realize, dual_f, dual_h, box_comm, ProfileRealization.profileDiff]
  have h₁ : pairing2 (σ.S.d.toFiltration3 Ψ.shiftedVertexProduct) (σ.B.profileDiff γ.roundingDeficit γ.roundingExcess 1) = 0 :=
    flip _ _ ▸ (isOrthoToGenerators.profileDiff (fun δ => k₂ δ 1 le_rfl) γ.roundingExcess γ.roundingDeficit).2
  have h₂ : norm2 (σ.B.profileDiff γ.roundingDeficit γ.roundingExcess 0) ^ 2 ≤
      pairing2 (σ.S.d.toFiltration3 (σ.S.src.a.toFiltration3 (swapCoords p 0 1) Ψ.sig)) (σ.B.profileDiff γ.roundingDeficit γ.roundingExcess 0) := by
    rw [σ.S.d.toFiltration_equivariant, ← transfer_profileDiff_one_zero, gram_action2, normFromZero_action, show σ.S.d.toFiltration3 Ψ.sig = _ from e₂, flip, inner_comm, ← inner_self]
    exact (zero_add _).ge.trans ((add_le_add_left ((inner_comm _ _).trans h₁).ge _).trans (inner_add_le_inner_box _ _ _))
  obtain ⟨k₃, h₃⟩ := (isOrthoToGenerators_level2_of_ne σ.B γ.roundingDeficit γ.roundingExcess zero_ne_one).profileDiff γ.roundingExcess γ.roundingDeficit
  rw [e₁, inner_comm (_ ⊞₂ _), (σ.B.profile_difference_opposite_swap _ _ 1).inner_box_right_of_cancelsOnSteps (isOrthoToGenerators.profileDiff (fun δ => k₁ δ 1 le_rfl) _ _).1 k₃, h₃, add_zero,
    inner_comm _ (σ.S.d.toFiltration3 Φ.shiftedVertexProduct)] at h
  refine eq_of_norm_le_and_sq_le_gram (le_of_eq ?_) (h₂.trans h)
  rw [EquivariantDimensionMap.toFiltration3, norm_toFiltration, n₁, σ.sq_eq_rounding_error_integral (σ.has_const_smul l), ← (σ.B.profile_difference_opposite_swap _ _ 0).norm_eq2,
    σ.B.rounding_difference_norm_sq σ.S.tgt.one]
theorem exists_regular_rounding_step_fiber {l : ℝ≥0} (hl : IsRegularRoundingLevel p σ.B.m l) :
    ∃ (T : AdmissibleDimensionMap K (finitaryGL p)) (E : Ext σ.S T) (Φ : EquivariantFamilyData ((l • σ.X).transfer3 E.i) 0), Φ.Good E.i ∧
      T.d.toFiltration3 Φ.shiftedVertexProduct = (σ.push E).B.profileDiff (BoundedProfile.const l).roundingDeficit (BoundedProfile.const l).roundingExcess 0 := by
  set γ : BoundedProfile (p := p) := .const l
  have keep := fun δ => (σ.B.realizations_compatible δ γ).cancels_plane_projective_values
  have hz : Filtration2.CancelsOnSteps (σ.B.realize γ).V (σ.B.realize γ).V' (σ.B.profileDiff γ.roundingDeficit γ.roundingExcess 0) := (σ.B.realize γ).opposite_V.compatible_box
    (by simpa only [ExtremalProfileBounds.standard_line_zero] using (keep γ.roundingDeficit (0 : ZMod p)).2.1) (keep γ.roundingExcess OnePoint.infty).2.2
  obtain ⟨T, E, Φ, Ψ, good, le⟩ := exists_extension_step_fiber_gram_le σ.S (σ.has_const_smul l).affineCompat _ hz
  obtain ⟨Φ', hPhiTransport, hPhiTransportSpec⟩ := stepFiber_transport_of_eq (transfer_smul3 E.i l σ.X) Φ
  obtain ⟨psiDual, hPsiTransport, -⟩ := stepFiber_transport_of_eq ((congrArg EquivariantFiltrationPair.dual (transfer_smul3 E.i l σ.X)).trans (dual_smul l _)) Ψ
  have level2 : (σ.push E).B.profileDiff γ.roundingDeficit γ.roundingExcess 0 = E.i'.toFiltration3 (σ.B.profileDiff γ.roundingDeficit γ.roundingExcess 0) := by
    rw [ProfileRealization.profileDiff, ProfileRealization.map_realize, ProfileRealization.map_realize]
    exact (isoTransfer_add _ _ _ _).symm
  refine ⟨T, E, Φ, good, hPhiTransportSpec ▸ (σ.push E).mapped_shift_eq_rounding_of_gram_le (by rwa [ProfileRealization.map_measure]) Φ' psiDual ?_⟩
  rwa [level2, hPhiTransport, hPsiTransport]
private theorem eventually_exists_sum_and_diff_certificates {l : ℝ≥0} (hl : 0 < l) {G γ} (h : σ.HasProfile G γ) {C : ℝ≥0} (hG : Le G (C • σ.X)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), ∃ Y₁ Y₂, IsCompatibleDecomposition (l • σ.X) (ε • G) Y₁ ∧ IsCompatibleDecomposition (ε • G) Y₂ (l • σ.X) ∧
      σ.HasProfile Y₁ ((BoundedProfile.const l).add (γ.smul ε)) ∧ σ.HasProfile Y₂ ((BoundedProfile.const l).tsub (γ.smul ε)) := by
  obtain ⟨R, hR⟩ := ExtremalProfileBounds.finite_bddAbove γ
  have small : ∀ c : ℝ≥0, ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), ε * c ≤ l := fun c =>
    (((continuous_mul_const c).tendsto' 0 0 (zero_mul c)).eventually_le_const hl).filter_mono nhdsWithin_le_nhds
  filter_upwards [small C, small R] with ε h₁ h₂
  have cG : Compatible3 (ε • G) σ.X := by simpa only [EquivariantFiltrationPair.one_smul3] using h.compat.symm.smul ε 1
  have hCompatSymm := (σ.has_const_smul l).compat.symm
  have c := h.compat.smul l ε
  have hSmul2 : σ.S.d.MapsBasePair (ε • G) (σ.B.realize (γ.smul ε)) := (h.affineCompat.smul ε).congr ⟨rfl, rfl⟩
    ⟨(σ.B.smul ε γ _ fun _ => rfl).1.symm, (σ.B.smul ε γ _ fun _ => rfl).2.symm⟩
  have le := hG.smul ε
  rw [EquivariantFiltrationPair.smul_smul2] at le
  obtain ⟨Y₂, s₂⟩ := le.trans (smul_le_smul_of_le σ.X h₁) c.symm
  exact ⟨_, Y₂, is_sum_box c, s₂, ⟨((is_sum_box c).realizations_compatible hCompatSymm cG).symm,
      (σ.has_const_smul l).affineCompat.sum2 hSmul2 (is_sum_box c) (σ.B.add _ _ _ fun _ => rfl)⟩, (s₂.compatible_right_of_sum cG hCompatSymm).symm,
    hSmul2.cancel_left2 (σ.has_const_smul l).affineCompat s₂ (ExtremalProfileBounds.sum_certificate_of_pointwise_add σ.B fun μ hμ =>
      (add_tsub_cancel_of_le ((mul_le_mul_right (hR μ hμ) ε).trans h₂)).symm)⟩
theorem has_defect_bound_of_regular_rounding {l : ℝ≥0} (hl : IsRegularRoundingLevel p σ.B.m l) {G γ} (h : σ.HasProfile G γ) {C : ℝ≥0} (hG : Le G (C • σ.X))
    {N : FiniteRankModel.{0} K} {a' : GroupAction2 (finitaryGL p) N} (i : EquivariantEmbedding σ.S.src.a a') (Φ : EquivariantFamilyData ((l • σ.X).transfer3 i) 0) (hΦ : Φ.Good i) :
    Φ.HasDefectBound (G.transfer3 i) 0 := by
  have := σ.B.fin
  have hN : N.mass2 = 1 := (mass_eq_of_dimensionMap i.pushforward2.toDimensionPreservingMap).trans σ.S.src.one
  have c : Compatible3 (G.transfer3 i) ((l • σ.X).transfer3 i) :=
    (transfer_compatible_iff i).2 (by simpa only [EquivariantFiltrationPair.one_smul3] using h.compat.symm.smul 1 l)
  have h₀ : sectionMassDefect ((G.transfer3 i).f 0) ((G.transfer3 i).h 0) Φ.H₀ ≤ 0 := by
    refine nonpos_of_mul_nonpos_right (nonpos_of_small_linear_bound (D := 4 * ((p + 1) * norm2 ((G.transfer3 i).f 0)) ^ 2)
      (profile_estimate_at_regular_level σ.B.m σ.B.supp hl γ) ?_) (show (0 : ℝ) < 2 * (p + 1) by positivity)
    filter_upwards [σ.eventually_exists_sum_and_diff_certificates hl.1 h hG] with ε ⟨Y₁, Y₂, s₁, s₂, h₁, h₂⟩
    have le := sum_certificate_energy_bound hN (sumCertificate_transfer s₁ i) (sumCertificate_transfer s₂ i) (hΦ.2 Y₁) (hΦ.2 Y₂)
    rw [transfer_S σ.S.src.one, transfer_S σ.S.src.one, transfer_S σ.S.src.one, σ.sq_eq_rounding_error_integral h₁, σ.sq_eq_rounding_error_integral h₂, σ.sq_eq_rounding_error_integral (σ.has_const_smul l),
      transfer_smul3 i ε, sectionMassDefect, f, EquivariantFiltrationPair.h, smul_F, smul_H, inner_smul_right2, inner_smul_right2, normOf_smul] at le
    rw [sectionMassDefect]
    linarith
  have hV : Filtration2.CancelsOnSteps (G.transfer3 i).V (G.transfer3 i).V' Φ.H₀ :=
    cancels_on_steps_V_H0_of_compatible c ((transfer_filtrations G i).1 ▸ hΦ.1 _) ((transfer_filtrations G i).2 ▸ hΦ.1 _)
  intro j hj
  interval_cases j
  · exact h₀
  · exact defect_nonpos_of_cancels_at (cancels_at_one_of_zero_and_V ((isOpposite_f_h _ 0).cancelsOnSteps_of_nonneg_pairing_add (neg_nonpos.1 h₀)) hV)
  · exact defect_nonpos_of_cancels_at (cancels_at_two_H0_of_compatible c (hΦ.1 (G.f 2)) (hΦ.1 (G.h 2)))
end AffineWeightedSystem

end AuxiliaryTheory.PrimeCoordinates
