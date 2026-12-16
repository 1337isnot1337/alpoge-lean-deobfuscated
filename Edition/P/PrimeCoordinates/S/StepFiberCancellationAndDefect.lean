/- Reading edition
Shows HasPairingLowerBound 0 forces H0 to cancel on opposite pairs, cancellation gives
nonpositive sectionMassDefect, compatible decompositions with M.mass2 = 1 yield an S² energy
bound from HasThresholdUpperBound 0, and u(ε)/ε → 0 with u(ε) ≤ -cε + Dε² forces c ≤ 0.
-/

module

public import P.PrimeCoordinates.O.OrthogonalityInProfileRealizations
public import P.PrimeCoordinates.E.EquivariantStepFiberTransport

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProfileRealizations
open MetricCone CompleteCATZeroSpace EquivariantFiltrationPair ResidualDecomposition

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {Y G W Y₁ Y₂ : EquivariantFiltrationPair a} {Φ : EquivariantFamilyData Y 0}

theorem stepFiber_transport_of_eq {ε : ℝ} (h : Y₁ = Y₂) (Φ : EquivariantFamilyData Y₁ ε) : ∃ Ψ : EquivariantFamilyData Y₂ ε, Ψ.sig = Φ.sig ∧ Ψ.shiftedVertexProduct = Φ.shiftedVertexProduct := by
  subst h
  exact ⟨Φ, rfl, rfl⟩
theorem cancels_on_steps_H0_of_opposite {n n' : M.F} (h : Filtration2.IsOpposite n n') (hn : Y.cancelsAt 0 n) (hn' : Y.cancelsAt 0 n')
    (hs : ∀ s, Filtration2.CancelsOnSteps n n' (Y.F (projectiveVector s))) (h₁ : Φ.HasPairingLowerBound 0 n) (h₂ : Φ.HasPairingLowerBound 0 n') : Filtration2.CancelsOnSteps n n' Φ.H₀ := by
  have sum : ∑ s, pairing2 (Y.F (projectiveVector s)) n + ∑ s, pairing2 (Y.F (projectiveVector s)) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun s _ => h.pairingSumZero_of_cancelsOnSteps (hs s)
  exact h.cancelsOnSteps_of_nonneg_pairing_add (by linarith [h₁ hn, h₂ hn'])
theorem cancels_at_two_H0_of_compatible (hc : Compatible3 G Y) (h₁ : Φ.HasPairingLowerBound 0 (G.f 2)) (h₂ : Φ.HasPairingLowerBound 0 (G.h 2)) : G.cancelsAt 2 Φ.H₀ :=
  cancels_on_steps_H0_of_opposite (isOpposite_f_h G 2) (cancelsAt_f_of_compatible2 hc 0 2) (cancelsAt_h_of_compatible2 hc 0 2)
    (fun s => hc.symm.cancelsOnSteps_F (admissible_coordForm 2) (by simp) (projectiveVector_ne_zero s) (.inl (by
      induction s using OnePoint.rec <;> simp [projectiveVector]))) h₁ h₂
theorem cancels_on_steps_V_H0_of_compatible (hc : Compatible3 G Y) (h₁ : Φ.HasPairingLowerBound 0 G.V) (h₂ : Φ.HasPairingLowerBound 0 G.V') : Filtration2.CancelsOnSteps G.V G.V' Φ.H₀ :=
  cancels_on_steps_H0_of_opposite G.opposite_V ((isOpposite_f_h Y 0).compatible_box (cancelsAt_f_of_compatible2 hc 0 0) (cancelsAt_f_of_compatible2 hc 0 1))
    ((isOpposite_f_h Y 0).compatible_box (cancelsAt_h_of_compatible2 hc 0 0) (cancelsAt_h_of_compatible2 hc 0 1)) (fun s => (hc.symm.cancels_plane_projective_values s).2.1) h₁ h₂
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem cancels_at_one_of_zero_and_V {z : M.F} (h₀ : G.cancelsAt 0 z) (hV : Filtration2.CancelsOnSteps G.V G.V' z) : G.cancelsAt 1 z := by
  have o := isOpposite_f_h G 0
  have h₁ := o.inner_box_right_of_cancelsOnSteps (cancelsAt_f_of_compatible2 G.compatible_refl 0 1) h₀
  have h₂ := o.symm.inner_box_right_of_cancelsOnSteps (cancelsAt_h_of_compatible2 G.compatible_refl 0 1).symm h₀.symm
  have h₃ : pairing2 z G.V + pairing2 z G.V' = 0 := G.opposite_V.pairingSumZero_of_cancelsOnSteps hV
  rw [V, V', box_comm, box_comm (G.h 0), h₁, h₂] at h₃
  exact (isOpposite_f_h G 1).cancelsOnSteps_of_nonneg_pairing_add (by linarith [o.inner_opposite_eq_neg h₀])
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem defect_nonpos_of_cancels_at {i : ℕ} {z : M.F} (h : G.cancelsAt i z) : sectionMassDefect (G.f i) (G.h i) z ≤ 0 :=
  (neg_eq_zero.2 ((isOpposite_f_h G i).pairingSumZero_of_cancelsOnSteps h)).le

theorem sum_certificate_energy_bound [IsAlgClosed K] (hM : M.mass2 = 1) (h₁ : IsCompatibleDecomposition Y W Y₁) (h₂ : IsCompatibleDecomposition W Y₂ Y)
    (v₁ : Φ.HasThresholdUpperBound 0 Y₁) (v₂ : Φ.HasThresholdUpperBound 0 Y₂) : Y₁.S ^ 2 + Y₂.S ^ 2 - 2 * Y.S ^ 2 ≤
      -(2 * (p + 1)) * sectionMassDefect (W.f 0) (W.h 0) Φ.H₀ + 4 * ((p + 1) * norm2 (W.f 0)) ^ 2 := by
  have o := isOpposite_f_h Y 0
  have hCompatWY := h₁.1.symm
  have e₂ : Y₂.f 0 ⊞₂ Y.h 0 = W.h 0 := by rw [h₂.cancel_left2.1, box_comm (Y.f 0), o.box_opposite_cancel (cancelsAt_h_of_compatible2 hCompatWY 0 0)]
  have w₁ := v₁ (cancelsAt_f_of_compatible2 (h₁.realizations_compatible Y.compatible_refl hCompatWY) 0 0)
  have w₂ := v₂ (cancelsAt_f_of_compatible2 (h₂.compatible_right_of_sum hCompatWY Y.compatible_refl) 0 0)
  have n₁ : norm2 (Y₁.f 0) ^ 2 = _ := h₁.2.1 ▸ normOf_box_sq (Y.f 0) (W.f 0)
  have n₂ : norm2 (Y₂.f 0) ^ 2 = _ := h₂.cancel_left2.1 ▸ normOf_box_sq (Y.f 0) (W.h 0)
  rw [(isOpposite_f_h W 0).inner_opposite_eq_neg (cancelsAt_f_of_compatible2 h₁.1 0 0), (isOpposite_f_h W 0).norm_eq2] at n₂
  rw [← h₁.cancel_left2.1, vectorStarNorm_sq_eq hM, vectorStarNorm_sq_eq hM, n₁] at w₁
  rw [e₂, vectorStarNorm_sq_eq hM, vectorStarNorm_sq_eq hM, n₂, (isOpposite_f_h W 0).norm_eq2] at w₂
  rw [sectionMassDefect]
  nlinarith [sq_nonneg (((p : ℝ) + 1) * norm2 (W.f 0))]

theorem nonpos_of_small_linear_bound {u : ℝ≥0 → ℝ} {c D : ℝ} (hu : Tendsto (fun ε => u ε / ε) (𝓝[>] 0) (𝓝 0))
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), u ε ≤ -(ε * c) + ε ^ 2 * D) : c ≤ 0 := by
  have lim : Tendsto (fun ε : ℝ≥0 => -c + ε * D) (𝓝[>] 0) (𝓝 (-c + (0 : ℝ≥0) * D)) :=
    Tendsto.mono_left (Continuous.tendsto (by fun_prop) _) nhdsWithin_le_nhds
  have le := le_of_tendsto_of_tendsto hu lim (by
    filter_upwards [h, self_mem_nhdsWithin] with ε h₁ h₂
    have h₃ : (0 : ℝ) < ε := h₂
    rw [div_le_iff₀ h₃]
    linarith)
  simpa using le

end AuxiliaryTheory.PrimeCoordinates.ProfileRealizations
