/- Reading edition
Extends continuous inequalities from generated projective filtrations and proves
continuity of local pairings and generic fibers using distance bounds.
-/

module
public import P.Auxiliary.L.LocalPairingContinuityAndIntegration

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace ValuedLattice
namespace LocalModels
variable {K : Type} [Field K] [Infinite K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

namespace PairingRestriction

theorem le_of_le_on_generated_pairs {F G : ProjectiveFiltration Λ M → ProjectiveFiltration Λ M → ℝ} (hF : Continuous fun p : ProjectiveFiltration Λ M × ProjectiveFiltration Λ M => F p.1 p.2)
    (hG : Continuous fun p : ProjectiveFiltration Λ M × ProjectiveFiltration Λ M => G p.1 p.2)
    (h : ∀ f (c c' : SaturatedFiltration M), F (c.generatedFiltration Λ f) (c'.generatedFiltration Λ f) ≤ G (c.generatedFiltration Λ f) (c'.generatedFiltration Λ f)) (ξ η : ProjectiveFiltration Λ M) :
    F ξ η ≤ G ξ η := by
  refine (isClosed_le hF hG).closure_subset (a := (ξ, η)) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨f, -, c, c', hc, hc'⟩ := ProjectiveFiltration.exists_analytic_tangent_curve ξ η (half_pos hε) 0
  exact ⟨(c.generatedFiltration Λ f, c'.generatedFiltration Λ f), h f c c',
    (Prod.dist_eq ..).trans_lt (max_lt (by linarith) (by linarith))⟩

theorem le_of_le_on_generated {F G : ProjectiveFiltration Λ M → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ f (c : SaturatedFiltration M), F (c.generatedFiltration Λ f) ≤ G (c.generatedFiltration Λ f)) (ξ : ProjectiveFiltration Λ M) : F ξ ≤ G ξ :=
  le_of_le_on_generated_pairs (F := fun ξ _ => F ξ) (G := fun ξ _ => G ξ) (hF.comp continuous_fst) (hG.comp continuous_fst)
    (fun f c _ => h f c) ξ ξ

variable (ξ η : ProjectiveFiltration Λ M) (s : OnePoint K) (z z' : M.F)

theorem local_pairing_zero_left : ProjectiveFiltration.localPairing s (0 : M.F) ξ = 0 := by
  have hc : ProjectiveFiltration.constantLift Λ (0 : M.F) = 0 := normOf_eq_zero.1 (by rw [← ProjectiveFiltration.normFromZero_genericFiber _ s, ProjectiveFiltration.genericFiber_constantLift, normOf_zero])
  have h0 (x : ApproximableFamily Λ M) : ApproximableFamily.localPairing s (0 : M.F) x = 0 := le_antisymm
    (by simpa [inner_zero_right2] using localPairing_le_gram_fiber s 0 x)
    (by simpa [hc, inner_zero_right2] using gram_const_le_localPairing s 0 x)
  simp [ProjectiveFiltration.localPairing, Filtration2.integratedDegree, h0]

theorem local_pairing_sub_le_norm_mul_dist : ProjectiveFiltration.localPairing s z ξ - ProjectiveFiltration.localPairing s z η ≤ norm2 z * dist ξ η := by
  have clip (A : ℝ≥0) : ProjectiveFiltration.localPairing s (z.truncate2 A) ξ - ProjectiveFiltration.localPairing s (z.truncate2 A) η ≤ norm2 (z.truncate2 A) * dist ξ η := by
    refine le_of_le_on_generated_pairs (F := fun ξ η => ProjectiveFiltration.localPairing s (z.truncate2 A) ξ - ProjectiveFiltration.localPairing s (z.truncate2 A) η)
      (G := fun ξ η => norm2 (z.truncate2 A) * dist ξ η) ?_ (continuous_const.mul continuous_dist)
      (fun f c c' => ?_) ξ η
    · exact ((continuous_localPairing_truncate s z A).comp continuous_fst).sub
        ((continuous_localPairing_truncate s z A).comp continuous_snd)
    · have q := local_pairing_mixed_sub_le (Λ := Λ) c c' f s (z.truncate2 A) 0
      rwa [local_pairing_zero_left, local_pairing_zero_left, sub_zero, sub_zero] at q
  exact le_of_tendsto_of_tendsto' ((tendsto_localPairing_truncate ξ s z).sub (tendsto_localPairing_truncate η s z))
    (((Filtration2.tendsto_truncate z).dist tendsto_const_nhds).mul_const _) clip

@[fun_prop] theorem continuous_local_pairing : Continuous (ProjectiveFiltration.localPairing s z : ProjectiveFiltration Λ M → ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := (norm2 z).toNNReal) fun ξ η => ?_).continuous
  rw [Real.dist_eq, abs_sub_le_iff, Real.coe_toNNReal _ (normOf_nonneg z)]
  exact ⟨local_pairing_sub_le_norm_mul_dist ξ η s z, dist_comm ξ η ▸ local_pairing_sub_le_norm_mul_dist η ξ s z⟩

theorem continuous_genericFiber : Continuous fun ξ : ProjectiveFiltration Λ M => ξ.eval2 s :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun ξ η => by simpa using ProjectiveFiltration.dist_genericFiber_le ξ η s).continuous

end PairingRestriction
end LocalModels
end AuxiliaryTheory
