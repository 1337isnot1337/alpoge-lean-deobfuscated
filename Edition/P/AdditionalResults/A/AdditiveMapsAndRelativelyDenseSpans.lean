/- Reading edition
Shows that additive maps agreeing near zero agree everywhere and that relatively dense
sets span finite-dimensional real normed spaces.
-/

import P.AdditionalResults.A.AbelianVarietiesAndGeometricPoints
import P.AdditionalResults.L.LocalAnalyticGroupLogarithm

namespace AbelianVarietyArithmetic.AnalyticLinearization

open Filter Topology Metric
variable {V : Type} [NormedAddCommGroup V]

theorem ext4 [NormedSpace ℝ V] {A : Type} [AddCommGroup A] {F F' : V →+ A}
    (h : ∀ᶠ v in 𝓝 0, F v = F' v) (v : V) : F v = F' v := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 h
  obtain ⟨N, h1, h2⟩ := exists_nat_inv_smul_norm_lt (V := V) hδ ‖v‖
  rw [← nsmul_inv_natCast_smul h1 v, map_nsmul, map_nsmul, h (by simpa using h2 v le_rfl)]

theorem span_eq_top_of_relatively_dense [NormedSpace ℝ V] [FiniteDimensional ℝ V] {S : Set V} {R : ℝ}
    (h : ∀ v, ∃ k ∈ S, ‖v - k‖ ≤ R) : Submodule.span ℝ S = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  rw [← SetLike.mem_coe, ← (Submodule.span ℝ S).closed_of_finiteDimensional.closure_eq,
    Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, h1, h2⟩ := exists_nat_inv_smul_norm_lt (V := V) hε R
  obtain ⟨k, h3, h4⟩ := h ((N : ℝ) • v)
  refine ⟨(N : ℝ)⁻¹ • k, Submodule.smul_mem _ _ (Submodule.subset_span h3), ?_⟩
  have := h2 _ h4
  rwa [smul_sub, inv_smul_smul₀ (by exact_mod_cast h1), ← dist_eq_norm] at this

end AbelianVarietyArithmetic.AnalyticLinearization
