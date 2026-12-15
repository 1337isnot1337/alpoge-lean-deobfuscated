/- Reading edition
Builds an absolute value on the algebraic closure of ℚ from a complex embedding, and shows
that every infinite or finite place of a number field extends to it, the finite ones
nonarchimedeanly.
-/

import P.SurfaceInequalities.N.NumberFieldPlacePrerequisites

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open NumberField IsDedekindDomain Coordinates4

namespace ExtensionFact

def absValueOfEmbedding (σ : Qbar →+* ℂ) : AbsoluteValue Qbar ℝ where
  toFun x := ‖σ x‖
  map_mul' x y := by simp
  nonneg' x := norm_nonneg _
  eq_zero' x := by simp
  add_le' x y := by simpa using norm_add_le (σ x) (σ y)

lemma exists_embedding_extending_infinite_place {E : Type} [Field E] [NumberField E] [Algebra E Qbar] (w : InfinitePlace E) :
    ∃ σ : Qbar →+* ℂ, ∀ a : E, σ (up a) = w.embedding a := by
  let _ : Algebra E ℂ := w.embedding.toAlgebra
  have : Algebra.IsAlgebraic E Qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) (L := E) (A := Qbar)
  refine ⟨(IsAlgClosed.lift : Qbar →ₐ[E] ℂ).toRingHom, fun a => ?_⟩
  exact (IsAlgClosed.lift : Qbar →ₐ[E] ℂ).commutes a

lemma exists_nonarch_abs_extending_finite_place {E : Type} [Field E] [NumberField E] [Algebra E Qbar] (w : FinitePlace E) :
    ∃ f : AbsoluteValue Qbar ℝ, (∀ a : E, f (up a) = w a) ∧ IsNonarchimedean f := by
  classical
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.maximalIdeal.ne_bot
  let _ : NontriviallyNormedField (w.maximalIdeal.adicCompletion E) :=
    NontriviallyNormedField.ofNormNeOne ⟨FinitePlace.embedding w.maximalIdeal (algebraMap _ E x), by
      simpa using hx0, ((FinitePlace.norm_lt_one_iff_mem E (v := w.maximalIdeal) x).2 hx).ne⟩
  let L := AlgebraicClosure (w.maximalIdeal.adicCompletion E)
  let _ : Algebra E L := ((algebraMap (w.maximalIdeal.adicCompletion E) L).comp
    (FinitePlace.embedding w.maximalIdeal)).toAlgebra
  have : Algebra.IsAlgebraic E Qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) (L := E) (A := Qbar)
  let ψ : Qbar →ₐ[E] L := IsAlgClosed.lift
  let N := spectralMulAlgNorm (w.maximalIdeal.adicCompletion E) L
  let f : AbsoluteValue Qbar ℝ :=
    { toFun := fun y => N (ψ y)
      map_mul' := fun y z => by simp [map_mul]
      nonneg' := fun y => apply_nonneg N _
      eq_zero' := fun y => by simp
      add_le' := fun y z => by simpa [map_add] using map_add_le_add N (ψ y) (ψ z) }
  refine ⟨f, fun a => ?_, fun y z => ?_⟩
  · change N (ψ (algebraMap E Qbar a)) = w a
    rw [ψ.commutes a, RingHom.algebraMap_toAlgebra, RingHom.comp_apply, spectralMulAlgNorm_def,
      spectralNorm_extends, FinitePlace.norm_embedding_eq]
  · change N (ψ (y + z)) ≤ max (N (ψ y)) (N (ψ z))
    rw [map_add]
    exact isNonarchimedean_spectralNorm (ψ y) (ψ z)

end ExtensionFact

open ExtensionFact in
theorem place_extension_fact_holds : ExtensionFact := by
  intro E _ _ _
  choose σ hσ using fun w : InfinitePlace E => exists_embedding_extending_infinite_place w
  choose f hf hn using fun w : FinitePlace E => exists_nonarch_abs_extending_finite_place w
  refine ⟨⟨fun w => absValueOfEmbedding (σ w), f, fun w a => ?_, hf⟩, ⟨fun w => ⟨σ w, fun a => rfl⟩, hn⟩⟩
  change ‖σ w (up a)‖ = w a
  rw [hσ, InfinitePlace.norm_embedding_eq]

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
