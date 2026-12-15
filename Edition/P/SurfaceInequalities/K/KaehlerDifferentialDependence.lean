/- Reading edition
Shows that the Kähler differential of any element of k(t, x) lies in the span of dt and
dx, then derives the differential dependence statement in characteristic zero.
-/

import P.SurfaceInequalities.L.LocalDropStatementGraph
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.DifferentialsSpanOfAlgebraicExtension

open IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem differential_mem_span_of_mem_adjoin_pair (t x : K) {f : K} (hf : f ∈ k⟮t, x⟯) :
    KaehlerDifferential.D k K f ∈
      Submodule.span K {KaehlerDifferential.D k K t, KaehlerDifferential.D k K x} := by
  induction hf using IntermediateField.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl | rfl
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
  | algebraMap r => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | inv a _ ha => rw [Derivation.leibniz_inv]; exact Submodule.smul_mem _ _ ha
  | mul a b _ _ ha hb =>
    rw [Derivation.leibniz]
    exact add_mem (Submodule.smul_mem _ _ hb) (Submodule.smul_mem _ _ ha)

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.DifferentialsSpanOfAlgebraicExtension

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open IntermediateField

theorem differential_dependence_proof : DifferentialSpanningStatement := by
  intro k K _ _ _ _ t x _
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : Algebra.FormallyUnramified k⟮t, x⟯ K := Algebra.FormallyUnramified.of_isSeparable _ _
  refine eq_top_iff.mpr fun ω _ => ?_
  clear ‹ω ∈ ⊤›
  have hω : ω ∈ LinearMap.range (KaehlerDifferential.mapBaseChange k k⟮t, x⟯ K) := by
    rw [KaehlerDifferential.range_mapBaseChange]
    exact Subsingleton.elim _ _
  obtain ⟨z, rfl⟩ := hω
  induction z with
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | tmul a y =>
    rw [KaehlerDifferential.mapBaseChange_tmul]
    refine Submodule.smul_mem _ _ ?_
    have hy : y ∈ Submodule.span k⟮t, x⟯ (Set.range (KaehlerDifferential.D k k⟮t, x⟯)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hy using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨f, rfl⟩ := h
      rw [KaehlerDifferential.map_D]
      exact DifferentialsSpanOfAlgebraicExtension.differential_mem_span_of_mem_adjoin_pair t x f.2
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    | smul c _ _ h => rw [map_smul]; exact Submodule.smul_of_tower_mem _ c h

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
