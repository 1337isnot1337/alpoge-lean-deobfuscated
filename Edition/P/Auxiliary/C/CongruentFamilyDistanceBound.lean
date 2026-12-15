/- Reading edition
Finds a common family congruent to two given families modulo prescribed moduli preserving
the joint box law, and shows congruent families have projections whose distance grows
sublinearly in r.
-/

module

public import P.Auxiliary.L.LevelPointShearDistances
public import P.Auxiliary.C.ChainStepDistanceEstimates
import P.Auxiliary.R.ResidueReplacementHybrids
import P.Auxiliary.H.HybridTelescopingDistanceBounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

namespace GrowthScale
variable {R : GrowthScale} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem exists_common_compatible_family {Z Z₂ : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z) (h₂ : R.JointBoxLaw Z₂ z) (Q : σ → ℕ → ℕ)
    (hQ : ∀ α, ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q α i ∧ R.J i * Q α i ≤ Real.exp (z α i))
    (hc : ∀ α, R.CompatibleOrder (Q α) (Z α) (Z₂ α)) :
    ∃ Z₃ : σ → IntegerProcess, (∀ α, R.CompatibleOrder (Q α) (Z α) (Z₃ α) ∧ R.CompatibleOrder (Q α) (Z₂ α) (Z₃ α)) ∧
      ∀ s : Finset σ, R.JointBoxLaw (s.piecewise Z₃ Z) z ∧ R.JointBoxLaw (s.piecewise Z₃ Z₂) z := by
  obtain ⟨C, -, hC, h1, h2⟩ := compat14.exists_compatible_family_on_finset h h₂ Q hQ hc Finset.univ
  exact ⟨C, fun α => ⟨hC α, compat14.trans3 (compat14.symm5 (hc α)) (hC α)⟩,
    fun s => ⟨h1 s s.subset_univ, h2 s s.subset_univ⟩⟩

end GrowthScale

namespace HeightModel
variable {R : GrowthScale} (W : HeightModel R)

theorem eventually_block_dist_le_epsilon_mul {σ : Type} [Fintype σ] (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop,
    ∀ (o : σ → Fin R.n) (k : σ → ℕ) {𝔖} {P : ℕ → ℕ} {z : σ → ℕ → ℝ} {Z Z₂ : σ → IntegerProcess},
      (∀ α, (k α : ℝ) ≤ r * T) →
      (∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.joinShiftedUnit i) → W.Good 𝔖 P → (∀ α, TowerConstants2 R 𝔖 (z α)) →
      R.JointBoxLaw Z z → R.JointBoxLaw Z₂ z → (∀ α, R.CompatibleOrder (fun i => P i ^ k α) (Z α) (Z₂ α)) →
      dist (W.ν (.fin P) (W.K Z (blockLevelWeights o fun α => k α)))
        (W.ν (.fin P) (W.K Z₂ (blockLevelWeights o fun α => k α))) ≤ ε * r := by
  classical
  set N : ℝ := (Fintype.card σ : ℝ)
  have hη : 0 < ε / (2 * N + 1) := by positivity
  filter_upwards [compat14.eventually_exists_delta_sq_bounds (32 * R.n * T * W.topGram) (64 * R.n ^ 2 * W.topGram)
    (M := √(N * (T ^ 2 * W.topGram))) (by positivity) hη] with r ⟨δ, hDeltaNonneg, hδ, he⟩
  intro o k 𝔖 P z Z Z₂ hk hP hg hz h h₂ hc
  have hIndexJ := (R.hIndexJ.eventually (eventually_ge_atTop 0)).filter_mono R.hU
  obtain ⟨Z₃, hc₃, hZ3Spec⟩ := GrowthScale.exists_common_compatible_family h h₂ (fun α i => P i ^ k α) (fun α => by
    filter_upwards [Density2.eventually_prime_pow_exp_bounds hP (h.2.1 α) ⌊r * T⌋₊, hP, hIndexJ] with i hi hPi _
    have hp := (Finset.mem_filter.1 hPi).2.pos
    have := Nat.pow_le_pow_right hp (Nat.le_floor (hk α))
    exact ⟨Nat.one_le_pow _ _ hp, le_trans (by gcongr) hi.2⟩) hc
  have hs : √(N * ((r * T) ^ 2 * W.topGram)) = √(N * (T ^ 2 * W.topGram)) * r := by
    rw [show N * ((r * T) ^ 2 * W.topGram) = N * (T ^ 2 * W.topGram) * r ^ 2 by ring,
      Real.sqrt_mul' _ (by positivity), Real.sqrt_sq (by positivity)]
  have hN : 2 * N * (ε / (2 * N + 1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  have := add_le_add (compat14.dist_block_le_card_mul_error W hP hg hz o k (fun s => (hZ3Spec s).1)
    (fun α => (hc₃ α).1) hk hDeltaNonneg (by linarith) (by positivity) (hs ▸ he))
    (compat14.dist_block_le_card_mul_error W hP hg hz o k (fun s => (hZ3Spec s).2) (fun α => (hc₃ α).2) hk hDeltaNonneg
    (by linarith) (by positivity) (hs ▸ he))
  exact (dist_triangle_right _ _ _).trans
    (this.trans (by nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]))

end HeightModel
end AuxiliaryTheory.EffectiveMixedShimuraModelForm
