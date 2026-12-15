/- Reading edition
Collects cancellation and transport facts for step fibers, bounds section mass defects by
quadratic expressions, and proves that a linear term dominated by ε² corrections must be
nonpositive.
-/

module

public import P.PrimeCoordinates.C.CompatiblePairCancellationAndOrthogonality
public import P.PrimeCoordinates.S.StepFiberDefectData

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProfileRealizations
open MetricCone CompleteCATZeroSpace EquivariantFiltrationPair WeightedCopies

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {Y G W Y₁ Y₂ : EquivariantFiltrationPair a} {Φ : EquivariantFamilyData Y 0}
theorem stepFiber_transport_of_eq {ε : ℝ} (h : Y₁ = Y₂) (Φ : EquivariantFamilyData Y₁ ε) :
    ∃ Ψ : EquivariantFamilyData Y₂ ε, Ψ.sig = Φ.sig ∧ Ψ.shiftedVertexProduct = Φ.shiftedVertexProduct := by
  subst h
  exact ⟨Φ, rfl, rfl⟩
theorem cancels_on_steps_H0_of_opposite {n n' : M.F} (h : Filtration2.IsOpposite n n') (hn : Y.cancelsAt 0 n) (hn' : Y.cancelsAt 0 n')
    (hs : ∀ s, Filtration2.CancelsOnSteps n n' (Y.F (projectiveVector s))) (h₁ : Φ.SlotIndex 0 n) (h₂ : Φ.SlotIndex 0 n') :
    Filtration2.CancelsOnSteps n n' Φ.H₀ := by
  have e := Finset.sum_eq_zero (s := .univ) fun s _ => (h.compatible_iff_inner_add_eq_zero _).1 (hs s)
  rw [Finset.sum_add_distrib] at e
  exact h.cancels_of_le_either (by linarith [h₁ hn, h₂ hn'])
theorem cancels_at_two_H0_of_compatible (hc : Compatible3 G Y) (h₁ : Φ.SlotIndex 0 (G.f 2)) (h₂ : Φ.SlotIndex 0 (G.h 2)) :
    G.cancelsAt 2 Φ.H₀ :=
  cancels_on_steps_H0_of_opposite (isOpposite_f_h G 2) (cancelsAt_f_of_compatible2 hc 0 2) (cancelsAt_h_of_compatible2 hc 0 2)
    (fun s => hc.symm.cancelsOnSteps_F (admissible_coordForm 2) (by simp) (projective_vector_ne_zero s)
      (.inl (by cases s <;> simp [projectiveVector]))) h₁ h₂
theorem cancels_on_steps_H_zero (hc : Compatible3 G Y) (h₁ : Φ.SlotIndex 0 G.V) (h₂ : Φ.SlotIndex 0 G.V') :
    Filtration2.CancelsOnSteps G.V G.V' Φ.H₀ :=
  cancels_on_steps_H0_of_opposite G.opposite_V ((isOpposite_f_h Y 0).compatible_box (cancelsAt_f_of_compatible2 hc 0 0) (cancelsAt_f_of_compatible2 hc 0 1))
    ((isOpposite_f_h Y 0).compatible_box (cancelsAt_h_of_compatible2 hc 0 0) (cancelsAt_h_of_compatible2 hc 0 1))
    (fun s => (hc.symm.cancels_plane_projective_values s).2.1) h₁ h₂
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem cancels_at_one_of_zero_and_steps {z : M.F} (h₀ : G.cancelsAt 0 z) (hV : Filtration2.CancelsOnSteps G.V G.V' z) :
    G.cancelsAt 1 z := by
  have o := isOpposite_f_h G 0
  have k := G.compatible_refl
  have := (G.opposite_V.compatible_iff_inner_add_eq_zero z).1 hV
  rw [V, V', box_comm (G.f 0), box_comm (G.h 0), o.inner_box_left_of_compatible k.2.2.1 h₀,
    o.symm.inner_box_left_of_compatible k.2.2.2.symm h₀.symm] at this
  exact ((isOpposite_f_h G 1).compatible_iff_inner_add_eq_zero z).2 (by linarith [(o.compatible_iff_inner_add_eq_zero z).1 h₀])
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem defect_nonpos_of_cancels_at {i : ℕ} {z : M.F} (h : G.cancelsAt i z) :
    sectionMassDefect (G.f i) (G.h i) z ≤ 0 := by
  rw [sectionMassDefect, ((isOpposite_f_h G i).compatible_iff_inner_add_eq_zero z).1 h, neg_zero]
theorem sum_certificate_energy_bound [IsAlgClosed K] (hM : M.mass2 = 1) (h₁ : IsCompatibleSum Y W Y₁)
    (h₂ : IsCompatibleSum W Y₂ Y) (v₁ : Φ.CoordIndex 0 Y₁) (v₂ : Φ.CoordIndex 0 Y₂) : Y₁.S ^ 2 + Y₂.S ^ 2 - 2 * Y.S ^ 2 ≤
      -(2 * (p + 1)) * sectionMassDefect (W.f 0) (W.h 0) Φ.H₀ + 4 * ((p + 1) * norm2 (W.f 0)) ^ 2 := by
  have o := isOpposite_f_h Y 0
  have kf := cancelsAt_f_of_compatible2 h₁.1.symm 0 0
  have hZeroPair := cancelsAt_h_of_compatible2 h₁.1.symm 0 0
  have a₁ := v₁ (by rw [h₁.2.1]; exact o.compatible_box o.compatible_left kf)
  have a₂ := v₂ (by rw [h₂.cancel_left2.1]; exact o.compatible_box o.compatible_left hZeroPair)
  rw [h₁.2.1, box_comm (Y.f 0), o.box_opposite_cancel kf] at a₁
  rw [h₂.cancel_left2.1, box_comm (Y.f 0), o.box_opposite_cancel hZeroPair, (isOpposite_f_h W 0).norm_eq2] at a₂
  have n₁ := h₁.2.1 ▸ normOf_box_sq (Y.f 0) (W.f 0)
  have n₂ := h₂.cancel_left2.1 ▸ normOf_box_sq (Y.f 0) (W.h 0)
  rw [(isOpposite_f_h W 0).inner_opposite_eq_neg (cancelsAt_f_of_compatible2 h₁.1 0 0), (isOpposite_f_h W 0).norm_eq2] at n₂
  simp only [vectorStarNorm_sq_eq hM, zero_mul, add_zero] at a₁ a₂
  rw [sectionMassDefect, inner_comm Φ.H₀, inner_comm Φ.H₀] at *
  nlinarith [sq_nonneg ((p + 1 : ℝ) * norm2 (W.f 0))]
theorem nonpos_of_small_linear_bound {u : ℝ≥0 → ℝ} {c D : ℝ}
    (hu : Tendsto (fun ε => u ε / ε) (𝓝[>] 0) (𝓝 0))
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), u ε ≤ -(ε * c) + ε ^ 2 * D) : c ≤ 0 := by
  by_contra hc
  have hD : Tendsto (fun ε : ℝ≥0 => (ε : ℝ) * D) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((NNReal.continuous_coe.tendsto 0).mul_const D).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, h₁, h₂, h₃, h₄⟩ :=
    ((hu.eventually (lt_mem_nhds (by linarith : -(c / 2) < 0))).and
    ((hD.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < c / 2))).and
    (eventually_mem_nhdsWithin.and h))).exists
  have hε : (0 : ℝ) < ε := NNReal.coe_pos.2 h₃
  rw [lt_div_iff₀ hε] at h₁
  nlinarith [mul_lt_mul_of_pos_left h₂ hε]

end AuxiliaryTheory.PrimeCoordinates.ProfileRealizations
