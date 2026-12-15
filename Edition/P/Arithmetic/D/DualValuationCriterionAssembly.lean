/- Reading edition
Combines constant transfer of algebraicity, subtype size invariance, and embedding
extension into algebraic closures to derive the dual criterion producing nonzero functions
with controlled valuations.
-/

import P.Arithmetic.D.DependencyChainOfStatements
import P.Arithmetic.B.BoundedFunctionSpacesAndDimensionLemmas

namespace ArithmeticCore.CurveModuli.ResidueCriterionForApproximation

open ValuedFunctionFields IntermediateField Module
open scoped NNReal

namespace DualAssembly2

theorem isAlgebraic_of_constants_range {R S Ω : Type} [Field R] [Field S] [Field Ω] [Algebra R Ω] [Algebra S Ω]
    (h : ∀ c, algebraMap R Ω c ∈ Set.range (algebraMap S Ω)) {a : Ω} (ha : IsAlgebraic R a) : IsAlgebraic S a := by
  obtain ⟨p, p0, hp⟩ := ha
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap S Ω)
    (p.map (algebraMap R Ω))).2 fun n => by rw [Polynomial.coeff_map]; exact h _)
  refine ⟨q, fun c => Polynomial.map_ne_zero (f := algebraMap R Ω) p0 (by rw [← hq, c, Polynomial.map_zero]), ?_⟩
  rw [← Polynomial.eval_map_algebraMap, hq, Polynomial.eval_map_algebraMap, hp]

theorem size_subtype_eq {Ω : Type} (p : Ω → Prop) [DecidablePred p] (u : Ω → ℝ≥0) {A : Finset Ω} (h : ∀ a ∈ A, p a) :
    size (fun a : Subtype p => u a.1) (A.subtype p) = size u A :=
  le_antisymm (size_le_iff.2 ⟨one_le_size _ _, fun _ ha => le_size_of_mem u (Finset.mem_subtype.1 ha)⟩)
    (size_le_iff.2 ⟨one_le_size _ _, fun a ha =>
      le_size_of_mem (fun a : Subtype p => u a.1) (i := ⟨a, h a ha⟩) (Finset.mem_subtype.2 ha)⟩)

theorem exists_ring_hom_extension_of_is_algebraic {M Ω Ω' : Type} [Field M] [Field Ω] [Field Ω'] [Algebra M Ω] [Algebra.IsAlgebraic M Ω] [IsAlgClosed Ω']
    (i : M →+* Ω') : ∃ j : Ω →+* Ω', ∀ a, j (algebraMap M Ω a) = i a :=
  let _ := i.toAlgebra
  ⟨(IsAlgClosed.lift : Ω →ₐ[M] Ω').toRingHom, (IsAlgClosed.lift : Ω →ₐ[M] Ω').commutes⟩

end DualAssembly2

open DualAssembly2 in
theorem dual_reduction_to_algebraic_closure : DualStep := by
  classical
  intro hA hI k Ω _ _ _ _ _ P N H Z ε hε hH h
  let F := algebraicClosure k Ω
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  let M := adjoin F ((P ∪ N ∪ H ∪ Z : Finset Ω) : Set Ω)
  have hPSub : ∀ a ∈ P, a ∈ M := fun a ha => subset_adjoin _ _ (by simp [ha])
  have hNSub : ∀ a ∈ N, a ∈ M := fun a ha => subset_adjoin _ _ (by simp [ha])
  have hHSub : ∀ a ∈ H, a ∈ M := fun a ha => subset_adjoin _ _ (by simp [ha])
  have mZ : ∀ a ∈ Z, a ∈ M := fun a ha => subset_adjoin _ _ (by simp [ha])
  have alg : ∀ a : Ω, IsAlgebraic (adjoin F ((H.subtype (· ∈ M) : Finset M) : Set M)) a := fun a =>
    isAlgebraic_of_constants_range (R := adjoin k (H : Set Ω)) (fun c => adjoin_le_subfield (K := RingHom.fieldRange _) k _
      (by rintro _ ⟨c, rfl⟩; exact ⟨algebraMap F _ (algebraMap k F c), rfl⟩)
      (fun a ha => ⟨⟨⟨a, hHSub a ha⟩, subset_adjoin _ _ (Finset.mem_subtype.2 ha)⟩, rfl⟩) c.2) (hH.1 a)
  have : Algebra.IsAlgebraic M Ω := ⟨fun a => isAlgebraic_of_constants_range (fun c => ⟨c.1, rfl⟩) (alg a)⟩
  have fg : (⊤ : IntermediateField F M).FG := by
    refine ⟨(P ∪ N ∪ H ∪ Z).subtype (· ∈ M), map_injective M.val ?_⟩
    rw [adjoin_map, ← AlgHom.fieldRange_eq_map, fieldRange_val]
    refine congrArg _ (Set.ext fun a => ⟨?_, fun ha => ⟨⟨a, subset_adjoin _ _ ha⟩, Finset.mem_subtype.2 ha, rfl⟩⟩)
    rintro ⟨b, hb, rfl⟩
    exact Finset.mem_subtype.1 hb
  obtain ⟨n, f, hfSpec, hf⟩ := hI F M fg (P.subtype _) (N.subtype _) (H.subtype _) (Z.subtype _) ε hε
    ⟨fun a => (isAlgebraic_algebraMap_iff (algebraMap M Ω).injective).1 (alg a.1)⟩ (by
      rintro _ ⟨L, Ω', _, _, _, t, i, hb, hi, rfl⟩
      have := hb.closed
      obtain ⟨j, hj⟩ := exists_ring_hom_extension_of_is_algebraic (Ω := Ω) i
      have e : ∀ A : Finset Ω, (∀ a ∈ A, a ∈ M) → ht L t i (A.subtype (· ∈ M)) = ht L t j A := fun A hA =>
        congrArg mean2 (funext fun b => by
          rw [← size_subtype_eq (· ∈ M) _ hA]
          exact congrArg (fun u => Real.log (size u _)) (funext fun a => congrArg b.1 (hj a).symm))
      rw [e _ hHSub, e _ hPSub, e _ hNSub]
      exact h L Ω' t hb _ fun c => (hi (algebraMap k F c)).imp fun l e => (hj _).trans e)
  refine ⟨n, f.1, fun c => hfSpec (Subtype.ext c), fun v hvMem => ?_⟩
  have := hf (v.comap (algebraMap M Ω)) fun c hc =>
    (hA k Ω v hvMem).2 c.1 (fun e => hc (Subtype.ext e)) (mem_algebraicClosure_iff.1 c.2)
  have e : ∀ A : Finset Ω, (∀ a ∈ A, a ∈ M) →
      Real.exp (logSize id (A.subtype (· ∈ M)) (v.comap (algebraMap M Ω))) = size v A := fun A hA =>
    (exp_logSize_eq_size _ _ _).trans (congrArg _ (size_subtype_eq (· ∈ M) v hA))
  rw [Pi.sub_apply, Pi.smul_apply, Pi.sub_apply, Real.exp_sub, Real.exp_nsmul, Real.exp_sub, e _ hPSub, e _ hNSub, e _ mZ,
    div_pow, le_div_iff₀ (coe_size_pos _ _), le_div_iff₀ (pow_pos (coe_size_pos _ _) _), mul_right_comm] at this
  exact_mod_cast this

end ArithmeticCore.CurveModuli.ResidueCriterionForApproximation
