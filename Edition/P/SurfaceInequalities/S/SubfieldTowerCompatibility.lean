/- Reading edition
Shows that intermediate function subfields containing a transcendental element exist, are
finite over the generated rational field, and can be jointly enlarged, establishing the
uniformity step via embeddings into a common subfield.
-/

import P.SurfaceInequalities.P.PaddedRefinementLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Inter

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

namespace DirectedFunctionFieldSubmodels

variable {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K] {x : K}

theorem trans (hx : FunctionFieldBase Ω x) (C : Sub Ω x) : Transcendental Ω C.y :=
  (transcendental_algebraMap_iff (algebraMap C.F K).injective).1 (by rw [C.hy]; exact hx.trans)

theorem fin (k : GaloisBasis) (hx : FunctionFieldBase Ω x) (C : Sub Ω x) : FiniteDimensional Ω⟮C.y⟯ C.F :=
  (k.saturated_of_lift_base.poleDegree Ω C.F C.y fun c hc => trans hx C (hc ▸ isAlgebraic_algebraMap c)).1

theorem exists_curve_function_field_containing (k : GaloisBasis) (hx : FunctionFieldBase Ω x) (T : Finset K) : ∃ N : FiniteIntermediateField Ω x, IsCurveFunctionField Ω N.1 ∧ ∀ a ∈ T, a ∈ N.1 := by
  obtain ⟨N, -, h, -⟩ := (k.hMoment3 hx).level FiniteIntermediateField.baseField9 T
  exact ⟨N, ((k.hMoment3 hx).slot_optional_label_card_le N).1, h⟩

theorem coneGenerators (k : GaloisBasis) (hx : FunctionFieldBase Ω x) (C : Sub Ω x) : ∃ T : Finset K, ∀ N : FiniteIntermediateField Ω x, (∀ a ∈ T, a ∈ N.1) →
    ∀ a, algebraMap C.F K a ∈ N.1 := by
  obtain ⟨T, hT⟩ := (fin k hx C).fg_top
  refine ⟨T.image (algebraMap C.F K), fun N h a => ?_⟩
  have ha : a ∈ Submodule.span Ω⟮C.y⟯ (T : Set C.F) := hT ▸ trivial
  induction ha using Submodule.span_induction with
  | mem a ha => exact h _ (Finset.mem_image_of_mem _ ha)
  | zero => simp
  | add a a' _ _ h1 h2 => exact map_add (algebraMap C.F K) a a' ▸ add_mem h1 h2
  | smul c a _ h1 =>
    have h2 : algebraMap C.F K c ∈ Ω⟮x⟯ := by
      have := IntermediateField.adjoin_map Ω {C.y} (IsScalarTower.toAlgHom Ω C.F K)
      rw [Set.image_singleton, IsScalarTower.coe_toAlgHom', C.hy] at this
      exact this.le ⟨c, c.2, rfl⟩
    rw [Algebra.smul_def, map_mul]
    exact mul_mem (N.1.algebraMap_mem ⟨_, h2⟩) h1

def sub2 (N : FiniteIntermediateField Ω x) (h : IsCurveFunctionField Ω N.1) : Sub Ω x :=
  @Sub.mk Ω K _ _ _ x N.1 _ _ _ (.of_algebraMap_eq fun _ => rfl) h ⟨x, N.1.algebraMap_mem (AdjoinSimple.gen Ω x)⟩ rfl

def submodelEmbedding (N : FiniteIntermediateField Ω x) (h : IsCurveFunctionField Ω N.1) (C : Sub Ω x) (hC : ∀ a, algebraMap C.F K a ∈ N.1) :
    C.F →ₐ[Ω] (sub2 N h).F :=
  { (algebraMap C.F K).codRestrict N.1 hC with
    commutes' := fun c => Subtype.ext (IsScalarTower.algebraMap_apply Ω C.F K c).symm }

end DirectedFunctionFieldSubmodels

theorem serre_uniformity_step_holds : SerreUniformityStep := by
  intro k Ω K _ _ _ x hx
  refine ⟨?_, fun C => ⟨DirectedFunctionFieldSubmodels.trans hx C, ?_⟩, fun C₁ C₂ T => ?_⟩
  · obtain ⟨N, h, -⟩ := DirectedFunctionFieldSubmodels.exists_curve_function_field_containing k hx ∅
    exact ⟨DirectedFunctionFieldSubmodels.sub2 N h⟩
  · have := DirectedFunctionFieldSubmodels.fin k hx C
    exact finrank_pos
  obtain ⟨T₁, h₁⟩ := DirectedFunctionFieldSubmodels.coneGenerators k hx C₁
  obtain ⟨T₂, h₂⟩ := DirectedFunctionFieldSubmodels.coneGenerators k hx C₂
  obtain ⟨N, h, hN⟩ := DirectedFunctionFieldSubmodels.exists_curve_function_field_containing k hx (T ∪ (T₁ ∪ T₂))
  exact ⟨DirectedFunctionFieldSubmodels.sub2 N h, DirectedFunctionFieldSubmodels.submodelEmbedding N h C₁ (h₁ N fun a ha => hN a (by simp [ha])),
    DirectedFunctionFieldSubmodels.submodelEmbedding N h C₂ (h₂ N fun a ha => hN a (by simp [ha])), fun a ha => ⟨⟨a, hN a (by simp [ha])⟩, rfl⟩,
    fun _ => rfl, fun _ => rfl⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.Inter
