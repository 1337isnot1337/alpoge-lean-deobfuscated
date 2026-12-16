/- Reading edition
For finite-range filtrations, f − g ≤ k carries over to integrated degrees if equality
holds at ⊤ and all three vanish at ⊥. For level extensions, density lifts Gram bounds
on local pairing differences to approximable families and projective filtrations.
-/

module

public import P.Auxiliary.P.ProjectiveEvaluationCompatibility
public import P.Auxiliary.P.ProjectiveFiltrationPairingTransformations
public import P.Auxiliary.I.IntegratedDegreeSumsAndTailBounds

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace SubmoduleModel SubmoduleModel.Sub
namespace LocalModels.LevelMap

section CompleteValuedLattices
variable {L : Type*} [CompleteValuedLattice L]

theorem integratedDegree_sub_le {f g k : L → ℝ} (hfBot : f ⊥ = 0) (hgBot : g ⊥ = 0) (hkBot : k ⊥ = 0) (top : f ⊤ - g ⊤ = k ⊤)
    (le : ∀ S, f S - g S ≤ k S) {x : Filtration2 L} (hx : (Set.range x.step).Finite) :
    Filtration2.integratedDegree f x - Filtration2.integratedDegree g x ≤ Filtration2.integratedDegree k x := by
  have hf := FiltrationCost.integrable_centered_step_of_finite hfBot hx
  have hg := FiltrationCost.integrable_centered_step_of_finite hgBot hx
  have hk := FiltrationCost.integrable_centered_step_of_finite hkBot hx
  rw [FiltrationCost.integratedDegree_eq_integral_of_int hf, FiltrationCost.integratedDegree_eq_integral_of_int hg, FiltrationCost.integratedDegree_eq_integral_of_int hk, ← integral_sub hf hg]
  refine integral_mono (hf.sub hg) hk fun a => ?_
  dsimp only
  split_ifs <;> linarith [le (x.step a)]
end CompleteValuedLattices

variable {K : Type} [Field K] [Infinite K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

namespace IsLevelExtension
variable {j : ℕ} {s : OnePoint K} {c : CellDecomposition M} {F : ApproximableFamily Λ M →o M.Sub Unit} (hF : IsLevelExtension j s c F)
include hF

private theorem localPairing_sub_le_gram_gen (y : M.F) (i : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) :
    ApproximableFamily.localPairing s y (ApproximableFamily.gen Λ (j + i) 𝔟 h) - ApproximableFamily.localPairing s ((Λ.Q j)⁻¹ • c.z) (ApproximableFamily.gen Λ (j + i) 𝔟 h) ≤
      pairing2 (Filtration2.indicator2 (F (ApproximableFamily.gen Λ (j + i) 𝔟 h))) (c.pushforward2.toFiltration3 y ⊞₂ (Λ.Q j)⁻¹ • c.z') := by
  have scale : ∀ w : M.F, ((Λ.q ^ i : ℕ) : ℝ≥0) • w = Λ.Q (j + i) • (Λ.Q j)⁻¹ • w := fun w => by
    have := (Λ.qpow_pos j).ne'
    rw [← mul_smul]
    congr 1
    simp only [FrobeniusData.Q, pow_add, Nat.cast_mul] at this ⊢
    rw [mul_right_comm, mul_inv_cancel₀ this, one_mul]
  have pushforward2 : ∀ w, (c.smul (Λ.q ^ i)).pushforward2.toFiltration3 w = c.pushforward2.toFiltration3 w := fun w =>
    Filtration2.ext (funext fun a => hF.cellSplit_smul_pow i _)
  have count := 𝔟.localPairing_sub_le_inner_gradedJet (det_ne_zero2 (Λ.down (j + i) s)) (c.smul (Λ.q ^ i)) (Λ.Q (j + i) • y)
  rw [pushforward2, smul_fst_filtration, smul_snd_filtration, scale, scale, FiniteRankModel.DimensionPreservingMap.toFiltration3, Filtration2.map_smul2, ← smul_box, inner_smul_right2] at count
  rw [ApproximableFamily.extension_gen, ApproximableFamily.extension_gen, hF.gen, SaturatedFamily.normalizedEvalAt, SaturatedFamily.normalizedEvalAt, ← sub_div, div_le_iff₀' (NNReal.coe_pos.2 (Λ.qpow_pos _))]
  exact count

theorem localPairing_sub_le_gram (y : M.F) (x : ApproximableFamily Λ M) : ApproximableFamily.localPairing s y x - ApproximableFamily.localPairing s ((Λ.Q j)⁻¹ • c.z) x ≤
    pairing2 (Filtration2.indicator2 (F x)) (c.pushforward2.toFiltration3 y ⊞₂ (Λ.Q j)⁻¹ • c.z') := by
  set z := (Λ.Q j)⁻¹ • c.z
  set w := c.pushforward2.toFiltration3 y ⊞₂ (Λ.Q j)⁻¹ • c.z'
  refine sub_nonpos.1 (ValuedLattice.le_of_dense (mem_closure_tail j)
    (f := fun x => ApproximableFamily.localPairing s y x - ApproximableFamily.localPairing s z x - pairing2 (Filtration2.indicator2 (F x)) w) (fun x ε hε => ?_) ?_ x)
  · have pos : 0 < norm2 y + norm2 z + norm2 w + 1 := by linarith [normOf_nonneg y, normOf_nonneg z, normOf_nonneg w]
    refine ⟨(ε / (norm2 y + norm2 z + norm2 w + 1)) ^ 2, by positivity, fun x' hXPrimeBound => ?_⟩
    have root : √(ValuedLattice.dist2 x x') ≤ ε / (norm2 y + norm2 z + norm2 w + 1) := Real.sqrt_le_iff.2 ⟨by positivity, hXPrimeBound.le⟩
    have h₁ := ApproximableFamily.extension_sub_le s y x x'
    have h₂ := ApproximableFamily.extension_sub_le s z x' x
    have h₃ := (abs_le.1 (Filtration2.abs_inner_indicator_sub_le (F x)                 (F x') w)).1
    have h₄ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt     (hF.dist_map_le x x')) (normOf_nonneg w)
    rw [ValuedLattice.valDist_comm] at h₂
    rw [le_div_iff₀ pos] at root
    nlinarith [Real.sqrt_nonneg (ValuedLattice.dist2 x x')]
  · rintro _ ⟨i, 𝔟, h, rfl⟩
    exact sub_nonpos.2 (hF.localPairing_sub_le_gram_gen y i 𝔟 h)

theorem extension_sub_le (y : M.F) (ξ : ProjectiveFiltration Λ M) : ProjectiveFiltration.localPairing s y ξ - ProjectiveFiltration.localPairing s ((Λ.Q j)⁻¹ • c.z) ξ ≤
    pairing2 (c.pushforward2.toFiltration3 y ⊞₂ (Λ.Q j)⁻¹ • c.z') (Filtration2.map2 F hF.val hF.top ξ) := by
  set z := (Λ.Q j)⁻¹ • c.z with hz
  set w := c.pushforward2.toFiltration3 y ⊞₂ (Λ.Q j)⁻¹ • c.z' with hw
  have cont : ∀ u : M.F, Continuous (ProjectiveFiltration.localPairing s u : ProjectiveFiltration Λ M → ℝ) := fun u =>
    (LipschitzWith.of_le_add_mul ⟨norm2 u, normOf_nonneg u⟩ fun ξ η =>
      sub_le_iff_le_add'.1 (ProjectiveFiltration.local_pairing_sub_le_norm_mul_dist ξ η s u)).continuous
  refine Filtration2.dense_finite_step_range.induction (P := fun ξ => ProjectiveFiltration.localPairing s y ξ - ProjectiveFiltration.localPairing s z ξ ≤
    pairing2 w (Filtration2.map2 F hF.val hF.top ξ)) (fun ξ hξ => ?_) (isClosed_le ((cont y).sub (cont z))
      (continuous_inner2.comp (continuous_const.prodMk (Filtration2.lipschitz_map F hF.val hF.top).continuous))) ξ
  have top : ∀ u : M.F, ApproximableFamily.localPairing s u (⊤ : ApproximableFamily Λ M) = u.firstMoment := fun u => by rw [← ApproximableFamily.const_top, ApproximableFamily.extension_basic, Filtration2.inner_indicator_top]
  have bot : ∀ u : M.F, ApproximableFamily.localPairing s u (⊥ : ApproximableFamily Λ M) = 0 := fun u => by
    rw [← ApproximableFamily.const_bot, ApproximableFamily.extension_basic, Filtration2.indicator_bot, inner_zero_left2]
  have hFirstMomentAdd : y.firstMoment = z.firstMoment + w.firstMoment := by
    have law : (c.pushforward2.toFiltration3 y).firstMoment = y.firstMoment := by rw [Filtration2.firstMoment, FiniteRankModel.DimensionPreservingMap.transfer_preserves_distribution, Filtration2.firstMoment]
    rw [hw, Filtration2.firstMoment_box, (c.isOpposite.smul _).firstMoment, law]
    ring
  have le := integratedDegree_sub_le (k := fun x => pairing2 (Filtration2.indicator2 (F x)) w) (bot y) (bot z)
    (by rw [hF.map_bot, Filtration2.indicator_bot, inner_zero_left2]) (by rw [top, top, hF.top, Filtration2.inner_indicator_top, hFirstMomentAdd, add_sub_cancel_left])
    (hF.localPairing_sub_le_gram y) hξ
  rw [inner_comm, Filtration2.inner_eq_indicator_extension]
  simpa only [ProjectiveFiltration.localPairing, Filtration2.integratedDegree, Filtration2.step_map, hF.top] using le
end IsLevelExtension

end LocalModels.LevelMap
end AuxiliaryTheory
