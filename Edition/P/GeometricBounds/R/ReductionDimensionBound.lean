/- Reading edition
Combines the integral-closure and regularity packages with the finite-dimensional subspace
residue lift to prove the dimension reduction step.
-/

import P.GeometricBounds.S.SubspaceResidueLift
import P.GeometricBounds.F.FinitePlaceValuationRing

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Field

theorem reduction_dimension_of_scaled_periods : ReductionDimensionOfScaledPeriods := by
  intro _ hR F K _ _ _ _ g D W hW
  obtain ⟨-, hρ, hDProp, -⟩ := hR F K g D
  obtain ⟨ι, _, u, hu, huSpan⟩ := D.exists_residue_linearIndependent_span W
  obtain ⟨τ, hτ, hc⟩ := D.exists_surjective_constant_reduction
  have := isDiscreteValuationRing_of_place fun a => (D.mem a).1
  have hO (a : D.O) : algebraMap F K a ∈ D.V := (D.algebra_map_mem_iff2 a).2 a.2
  let M : Submodule D.O K :=
    { carrier := {f | f ∈ W ∧ f ∈ D.V}
      add_mem' := fun h h' => ⟨add_mem h.1 h'.1, add_mem h.2 h'.2⟩
      zero_mem' := ⟨zero_mem _, zero_mem _⟩
      smul_mem' := fun a f h => ⟨W.smul_mem a.1 h.1, by
        rw [Subring.smul_def, Algebra.smul_def]; exact mul_mem (hO a) h.2⟩ }
  have hM : M ≤ Submodule.span D.O (Set.range fun i => (u i).1) := fun f h =>
    mem_subring_span_of_mem_valuationRing hρ D.reduce_mem_range_of_mem_range hu (fun a => (D.algebra_map_mem_iff2 a).1) (huSpan h.1) h.2
  have := Module.Finite.span_of_finite D.O (Set.finite_range fun i => (u i).1)
  have : Module.Finite D.O M := .of_injective _ (Submodule.inclusion_injective hM)
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := D.O) (M := M)
  let e (f : M) : D.V := ⟨f.1, f.2.2⟩
  have hb (f : M) : f.1 = ∑ i, (b.repr f i).1 • (b i).1 :=
    (congrArg M.subtype (b.sum_repr f)).symm.trans (map_sum M.subtype _ _)
  have hsum (f : M) : D.ρ (e f) = ∑ i, τ (b.repr f i) • D.ρ (e (b i)) := by
    have : e f = ∑ i, ⟨_, hO (b.repr f i)⟩ * e (b i) := Subtype.ext <| by
      simpa [e, Algebra.smul_def] using hb f
    simp only [this, map_sum, map_mul, hc _ ⟨_, hO _⟩ rfl, Algebra.smul_def]
  have hsum' (d : Fin n → D.O) : D.ρ (e (b.equivFun.symm d)) = ∑ i, τ (d i) • D.ρ (e (b i)) := by
    simp only [hsum (b.equivFun.symm d), ← b.equivFun_apply, LinearEquiv.apply_symm_apply]
  have hScaleDecomp : ∀ f ∈ W, ∃ a : F, ∃ f' : M, f = a • f'.1 ∧
      D.V.valuation f = D.V.valuation (algebraMap F K a) := fun f hf => by
    obtain ⟨a, ha⟩ := hDProp f
    refine ⟨a, ⟨a⁻¹ • f, W.smul_mem _ hf, (D.V.valuation_le_one_iff _).1 ?_⟩, ?_, ha⟩
    · rw [Algebra.smul_def, map_mul, map_inv₀, map_inv₀, ha]
      exact inv_mul_le_one_of_le₀ le_rfl zero_le
    · obtain rfl | h := eq_or_ne a 0
      · simpa using ha
      · exact (smul_inv_smul₀ h f).symm
  have hind : LinearIndependent D.κ fun i => D.ρ (e (b i)) := Fintype.linearIndependent_iff.2 fun c h i => by
    choose d hd using fun i => hτ (c i)
    have hf : D.ρ (e (b.equivFun.symm d)) = 0 := by simpa only [hsum', hd] using h
    obtain ⟨a, f, hEvalScaled, ha⟩ := hScaleDecomp _ (b.equivFun.symm d).2.1
    have hlt := ha ▸ (hρ _).1 hf
    let a' : D.O := ⟨a, (D.algebra_map_mem_iff2 a).1 ((D.V.valuation_le_one_iff _).1 hlt.le)⟩
    have h0 : τ a' = 0 := by simpa [hc a' ⟨_, hO a'⟩ rfl] using (hρ ⟨_, hO a'⟩).2 hlt
    have : d = b.equivFun (a' • f) := b.equivFun.symm_apply_eq.1 (Subtype.ext hEvalScaled)
    simp [← hd, this, h0]
  refine ⟨Submodule.span D.κ (Set.range fun i => D.ρ (e (b i))), ?_, ?_⟩
  · ext y
    rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun ⟨c, h⟩ => ?_, fun ⟨f, hf, h⟩ => ⟨_, (hsum ⟨f.1, hf, f.2⟩).symm.trans h⟩⟩
    choose d hd using fun i => hτ (c i)
    exact ⟨e (b.equivFun.symm d), (b.equivFun.symm d).2.1, by simpa only [hsum', hd] using h⟩
  · have hs : Submodule.span F (Set.range fun i => (e (b i)).1) = W := by
      refine le_antisymm (Submodule.span_le.2 <| Set.range_subset_iff.2 fun i => (b i).2.1) fun f hf => ?_
      obtain ⟨a, f, rfl, -⟩ := hScaleDecomp f hf
      exact Submodule.smul_mem _ _ ((Submodule.mem_span_range_iff_exists_fun F).2 ⟨_, (hb f).symm⟩)
    rw [← hs, finrank_span_eq_card hind, finrank_span_eq_card (linearIndependent_of_reduction hρ D.reduce_mem_range_of_mem_range hind)]

end ArithmeticCore.MilnorWood2.Field
