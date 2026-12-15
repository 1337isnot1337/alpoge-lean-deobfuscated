/- Reading edition
Uses a duality hypothesis together with positivity and spanning assumptions to derive the
required conclusion for scaled embedding data.
-/

import P.Arithmetic.T.TraceCoordinateDescentBoundsPart2
import P.Vojta.S.ScaledEmbeddingDifferentialLinearAlgebraPart2

noncomputable section
namespace ArithmeticCore.ExtendedVars.PointBounds2.LinearPeriodBounds
open ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.FourPointHypotheses.ScaledEmbeddingDifferentials
open Fintype (card)

theorem embedding_span_result_of_duality : TraceSelectionOfTraceDual := by
  intro hDual F γ σ E _ _ _ _ _ _ _ _ _ s r 𝒮 c y z t₀ theta Ω hz hOmegaPos hSpanCondition hSpan
  classical
  obtain ⟨β, hβ⟩ := hDual F E γ (Algebra.adjoin F (y : Set E)) Ω hOmegaPos hSpanCondition
  set c' : γ → E := algebraMap F E ∘ c
  let traceFamily : Ω × Fin (card σ) → γ → E := fun p k => algebraMap F E (Algebra.trace F E ((p.1 : E) * z p.2 k))
  let f : Ω × Fin (card σ) → σ → E := fun p i => 𝒮.logDeriv4 c' t₀ theta (Sum.elim (traceFamily p) 0) (.inl i)
  have hLeftFamilyMem : ∀ b, (fun i => 𝒮.logDeriv4 c' t₀ theta (Sum.elim (z b) 0) (.inl i)) ∈
      Submodule.span E (Set.range f) := by
    intro b
    have hzb : z b = ∑ ω : Ω, β ω • traceFamily (ω, b) := by
      rw [hβ (z b) fun k => Algebra.subset_adjoin (hz b k)]
      exact (Finset.sum_coe_sort Ω fun ω => β ω • fun k => algebraMap F E (Algebra.trace F E (ω * z b k))).symm
    have hsum : (fun i => 𝒮.logDeriv4 c' t₀ theta (Sum.elim (z b) 0) (.inl i)) = ∑ ω : Ω, β ω • f (ω, b) := by
      funext i
      rw [hzb, log_deriv_sum_smul_eq_add_sums]
      simp [f, Finset.sum_apply]
    rw [hsum]
    exact Submodule.sum_mem _ fun ω _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(ω, b), rfl⟩)
  obtain ⟨selectedIndices, hSelectedSpan⟩ := exists_padded_spanning_subfamily (S := E) (m := card σ) (by simp) f
  refine ⟨fun b => (selectedIndices b).map fun p => ((p.1 : E), p.2), ?_, ?_⟩
  · intro b p hp
    obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact q.1.2
  · rw [tangent_directions_span_iff_mem_sup] at hSpan ⊢
    intro v
    refine SetLike.le_def.1 (sup_le_sup_left ?_ _) (hSpan v)
    refine (Submodule.span_le.2 ?_).trans (hSelectedSpan.symm.trans ?_).le
    · rintro _ ⟨b, rfl⟩
      exact hLeftFamilyMem b
    · congr 2
      funext b i
      dsimp only
      cases selectedIndices b with
      | none =>
        simp only [Option.map_none, Option.elim_none, map_zero, Pi.zero_apply]
        exact (log_deriv_sum_elim_zero 𝒮 c' t₀ theta _).symm
      | some p => rfl

end ArithmeticCore.ExtendedVars.PointBounds2.LinearPeriodBounds
