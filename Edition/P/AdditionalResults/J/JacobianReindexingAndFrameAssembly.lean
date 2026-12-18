/- Reading edition
Shows that the Jacobian determinant of derivations is unchanged when both the derivation
index and the evaluated family are reindexed by an equivalence, then assembles cone and
valuation inputs into a main implication.
-/

import P.AdditionalResults.S.SubfieldDescentAndFinitenessPipeline
import P.AdditionalResults.H.HeightBoundsAndBoundedSubmodules
import P.AdditionalResults.R.RestrictedValuationsAndAlgebraicity
import P.AdditionalResults.T.TranscendenceCoordinatesAndHeights
set_option autoImplicit false
noncomputable section
namespace UniformBounds2.TranscendenceCoordinates
open GT BoundContext DerivationHeights.Frame2.J Set

theorem jacobian_det_reindex_equiv {k K σ τ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (ε : τ ≃ σ) (D : σ → Derivation k K K) (w : τ → K) :
    map_log_jacobian_det D (w ∘ ε.symm) = map_log_jacobian_det (D ∘ ε) w := by
  unfold map_log_jacobian_det
  rw [← Matrix.det_submatrix_equiv_self ε]
  congr 1
  ext a b
  simp

theorem main_of_frame_inputs : UniformBounds2.GeneralTypeSubfieldBoundStep := by
  intro hBase fn hAux k K _ _ _ _ ac fg
  obtain ⟨N, ξ, hξ⟩ := exists_finite_generators4 fg
  obtain ⟨n, y, hy⟩ := exists_finite_transcendenceBasis fg
  obtain ⟨D, hD, -⟩ := (hBase k K fg (Fin n) y hy).1
  choose m₀ hm using hAux
  obtain ⟨m, le⟩ : ∃ m, ∀ d ≤ n, m₀ d ≤ m := ⟨(Finset.range (n + 1)).sup m₀, fun d h => Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le h))⟩
  obtain ⟨δ, δ0, c₀, r, μ, hμ⟩ := fn k K fg (Fin n) y D hD (Fin N) ξ
  refine ⟨Submodule.span k {(δ ^ (m + 2 * n * m + 1))⁻¹} * (Submodule.span k (insert 1 (range y)) ^ (c₀ * (m + 2 * n * m + 1)) * toFamily2 k μ),
    (Submodule.fg_span_singleton _).mul (((Submodule.fg_span ((finite_range y).insert 1)).pow _).mul (span_range_fg μ)), fun W gt => ?_⟩
  obtain ⟨bound, d, z, D₀, -, -, hz, du, -⟩ := id gt
  obtain ⟨l, s, sub, hs⟩ := exists_transcendenceBasis_subset ξ hξ W
  have hRel := isTranscendenceBasis_sum_elim hz hs
  have e := transcendenceBasis_card_add hy hRel
  obtain ⟨ε⟩ : Nonempty (Fin d ⊕ Fin l ≃ Fin n) := ⟨finSumFinEquiv.trans (finCongr e)⟩
  have hDiag : TranscendenceBasisWithDualDerivations z D₀ := ⟨bound, hz, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  have f1 : TranscendenceBasisWithDualDerivations (y ∘ ε) (D ∘ ε) := ⟨fg, hy.comp_equiv ε, fun a b => (hD.dual (ε a) (ε b)).trans (by simp)⟩
  obtain ⟨⟨D', f2, -⟩, charZero_of_field⟩ := hBase k K fg _ _ hRel
  obtain ⟨J, hJNeZero, ch⟩ : ∃ J : K, J ≠ 0 ∧ ∀ u, map_log_jacobian_det (D ∘ ε) u = J * map_log_jacobian_det D' u := ⟨_, (charZero_of_field _ _ f1).1, (charZero_of_field _ _ f1).2 D' f2⟩
  refine ⟨_, Submodule.span_le.2 ?_, embed2 W (Regular2 D₀ m) (hm d m (le d (by omega)) k W z D₀ mem_bot_of_isAlgebraic3 gt hz du) (pow_ne_zero m hJNeZero)⟩
  rintro _ ⟨g, hg, rfl⟩
  have G : TaggedIndex D m (fun O => ht ξ O ^ (2 * n * m)) ((g : K) * J ^ m) := fun O o => by
    obtain ⟨a, ha, u, hu, eg⟩ : ∃ a : W, algebraMap W K a ∈ O ∧ ∃ u : Fin d → W, (∀ i, algebraMap W K (u i) ∈ O) ∧ g = a * map_log_jacobian_det D₀ u ^ m := by
      rcases TowerTransitivityReduction.integral_or_comap_isDVR O o.1 (algebraMap W K) with h | h
      · exact ⟨g, h g, z, fun i => h _, by rw [map_log_jacobian_det, du, Matrix.det_one, one_pow, mul_one]⟩
      · obtain ⟨a, u, e⟩ := hg _ h fun c => o.2 c
        exact ⟨a, a.2, fun i => u i, fun i => (u i).2, e⟩
    have hb : ∀ j, O.valuation (s j) ≤ ht ξ O := fun j => (valuation_le_inv_height s O j).trans (ht_mono_of_range_subset sub)
    choose v hWitness c hc hd using fun j => TranscendenceCoordinates.exists_integral_derivation_multiple (k := k) O (s j) (one_le_height7 ξ O) (hb j)
    have b : map_log_jacobian_det D' (Sum.elim (algebraMap W K ∘ u) v) = algebraMap W K (map_log_jacobian_det D₀ u) * ∏ j, c j :=
      det_blockTriangular_diagonal (algebraMap W K) _ _ c (fun i j => (hDiag.base_proof f2 (u j)).1 i) (fun i j => (hDiag.base_proof f2 (u j)).2 i) fun i j =>
        (hd j (D' (.inr i))).trans (congrArg (c j * ·) ((f2.dual (.inr i) (.inr j)).trans (by simp)))
    have m1 : ∀ o, Sum.elim (algebraMap W K ∘ u) v o ∈ O := Sum.forall.2 ⟨hu, hWitness⟩
    have e1 : (g : K) = algebraMap W K a * algebraMap W K (map_log_jacobian_det D₀ u) ^ m := by
      rw [← map_pow, ← map_mul, ← eg]
      rfl
    refine ⟨Sum.elim (algebraMap W K ∘ u) v ∘ ε.symm, fun i => m1 _, ?_⟩
    rw [jacobian_det_reindex_equiv, ch, b, e1]
    exact valuation_mul_pow_le2 O c (one_le_height7 ξ O) hc (by omega) ha _ J
  have := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (R := k) (δ ^ (m + 2 * n * m + 1))⁻¹) (hμ m _ _ G)
  rwa [inv_mul_cancel_left₀ (pow_ne_zero _ δ0)] at this
end UniformBounds2.TranscendenceCoordinates
