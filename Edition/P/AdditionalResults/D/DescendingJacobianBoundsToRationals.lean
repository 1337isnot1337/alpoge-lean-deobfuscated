/- Reading edition
Transfers derivation frames from rational scalars to a larger base field, recognises
regular finitely generated extensions, and deduces the rational Jacobian bound from its
version over all number fields.
-/

import P.AdditionalResults.M.ModPReductionHypothesisStatements
import P.AdditionalResults.B.BaseFieldChangeForValuations
set_option autoImplicit false

namespace DerivationHeights.ModPReduction
open IntermediateField BoundContext Submodule
section
variable (k : Type) {K σ : Type} [Field k] [Field K] [CharZero k] [CharZero K] [Algebra k K] [Algebra.IsAlgebraic ℚ k] [Fintype σ]
  [DecidableEq σ] {z : σ → K}
theorem exists_derivation_restrict_scalars {D : σ → Derivation ℚ K K} (f : Frame2.Frame2 z D) : ∃ D' : σ → Derivation k K K, Frame2.Frame2 z D' ∧ ∀ h, Frame2.base_scale_input D' h = Frame2.base_scale_input D h := by
  choose D' e using fun b => Q.exists_derivation_extend_scalars k (D b)
  have := f.fin
  have := Q.finiteDimensional_adjoin_of_base (k₀ := ℚ) k (Set.range z)
  exact ⟨D', ⟨fun a b => (e _ _).trans (f.dual a b), f.ind.extendScalars k, this, inferInstance⟩,
    fun _ => congrArg Matrix.det (Matrix.ext fun _ _ => e _ _)⟩
theorem regularExtension_of_frame_and_algebraic {D : σ → Derivation k K K} (f : Frame2.Frame2 z D) (h : ∀ a : K, IsAlgebraic ℚ a → ∃ c, algebraMap k K c = a) : boundedStrip k K :=
  have := f.fin
  { fg := Q.fg_top_of_finite_adjoin k (Set.finite_range z), reg := fun a m => IntermediateField.mem_bot.2 (h a (m.restrictScalars ℚ)) }
end
theorem RationalAlgebraicInBase.ex {Ω K : Type} [Field Ω] [Field K] [CharZero Ω] [CharZero K] [Algebra Ω K] (h : RationalAlgebraicInBase Ω K) (a : K) (m : IsAlgebraic ℚ a) :
    ∃ c : algebraicClosure ℚ Ω, algebraMap _ K c = a := by
  obtain ⟨b, rfl⟩ := IntermediateField.mem_bot.1 (h a m)
  exact ⟨⟨b, mem_algebraicClosure_iff.2 ((isAlgebraic_algebraMap_iff (algebraMap Ω K).injective).1 m)⟩, rfl⟩
theorem jacobian_bound_descends_to_rationals : JacobianBoundDescendsToRationals := fun H ν a n e Ω Y R _ _ _ _ _ _ _ _ _ S hFixedCone hSqTermNonneg h f L _ _ _ m ι l X s c l' b c1_2 ⟨D₃, hCombined3⟩ s0 h1 h2 h3 => by
  let k := algebraicClosure ℚ Ω
  have : Algebra.IsAlgebraic ℚ k := algebraicClosure.isAlgebraic ℚ Ω
  obtain ⟨⟨D₁, f1⟩, ⟨D₀, hAtZero3⟩, D, f2, hInvJNonneg, hFirstCond⟩ := h.fr
  obtain ⟨_, f1, -⟩ := exists_derivation_restrict_scalars k f1
  obtain ⟨_, hAtZero3, -⟩ := exists_derivation_restrict_scalars k hAtZero3
  obtain ⟨_, f2, e2⟩ := exists_derivation_restrict_scalars k f2
  obtain ⟨_, hCombined3, -⟩ := exists_derivation_restrict_scalars k hCombined3
  have := regularExtension_of_frame_and_algebraic k f1 fun a m => ⟨⟨a, mem_algebraicClosure_iff.2 m⟩, rfl⟩
  have := regularExtension_of_frame_and_algebraic k hAtZero3 hFixedCone.ex
  have := regularExtension_of_frame_and_algebraic k f2 hSqTermNonneg.ex
  have := regularExtension_of_frame_and_algebraic k hCombined3 c1_2.ex
  have t := h.tow.1
  rw [← e2] at hInvJNonneg hFirstCond
  obtain ⟨M, p, q⟩ := H k ν a n e Ω Y R S ⟨⟨t, .of_algebraMap_eq fun _ => rfl, .of_algebraMap_eq fun x =>
    IsScalarTower.algebraMap_apply Ω Y R x.1⟩, h.two, ⟨⟨_, f1⟩, ⟨_, hAtZero3⟩, _, f2, hInvJNonneg, hFirstCond⟩, h.lin.trans (span_le_restrictScalars ℚ k _),
    h.top, h.bas, h.int, h.right_base_of_compatible_forms⟩ f L m ι l X s c l' b ⟨_, hCombined3⟩ s0 h1 h2 fun O o => h3 O fun c =>
      (IsScalarTower.algebraMap_apply ℚ k R c).symm ▸ o _
  refine ⟨M, p, fun g m O u i D f d => ?_⟩
  obtain ⟨D', f, e⟩ := exists_derivation_restrict_scalars k f
  have o := Q.algebraMap_mem_of_base_mem k d.1
  rw [← e]
  exact q g m O u i D' f ⟨o, d.2.1, Q.valuation_aeval_eq_one_of_base k (fun c => (O.valuation_le_one_iff _).2 (o c)) d.2.2⟩
end DerivationHeights.ModPReduction
