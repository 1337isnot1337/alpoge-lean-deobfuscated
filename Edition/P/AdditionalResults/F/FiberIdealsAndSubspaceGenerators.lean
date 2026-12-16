/- Reading edition
Combines coefficient lifting and equivalence extension to bound minimal primes and
generators of fiber vanishing ideals and obtain bounded spanning vectors for invariant
subspaces.
-/

import P.AdditionalResults.I.ImportedNamespaceScaffolding
import P.AdditionalResults.B.BoundedPolynomialMonotonicity
import P.SpecialPoints.F.FieldDefinabilityAndMinimalPrimes
set_option autoImplicit false
set_option linter.unusedVariables false
open MvPolynomial hiding funext
open BoundContext ArithmeticBackground BoundConditions
open Fintype (card)
open scoped Classical
noncomputable section
namespace ImportedFramework.K

namespace AdditionalContext
variable {K ι : Type} [Field K] [Algebra Qbar K] {g : ℕ}
theorem lift {f : MvPolynomial ι K} (d : f.totalDegree ≤ g) (h : ∀ m, ∃ c, IsExceptionalNumber g c ∧ algebraMap Qbar K c = f.coeff m) :
    ∃ P, productCoeff g P ∧ map (algebraMap Qbar K) P = f := by
  choose c c1 c2 using h
  obtain ⟨P, rfl⟩ : ∃ P, map (algebraMap Qbar K) P = f := ⟨∑ m ∈ f.support, monomial m (c m), by
    simp only [map_sum, map_monomial, c2]
    exact f.as_sum.symm⟩
  refine ⟨P, ⟨le_of_eq_of_le ?_ d, fun m => ?_⟩, rfl⟩
  · rw [totalDegree, totalDegree, support_map_of_injective _ (algebraMap Qbar K).injective]
  · rw [← (algebraMap Qbar K).injective ((c2 m).trans (coeff_map _ _ _))]
    exact c1 m
theorem exists_root_of_pow_eq (hConseq2 : AdditionalConsequences) (right_base_of_compatible_forms : polynomialClosureProperties) (hK : IsAlgClosed K) {x : K} (h : PureShimuraBounds2.K.SupportingConsequences.AdditionalContext.IsRootOfBoundedPoly g x) : ∃ c, IsExceptionalNumber (U (1 + 1) g) c ∧ algebraMap Qbar K c = x := by
  obtain ⟨P, p, z, t, n⟩ := h
  have b := add_le_U_succ 0 g
  obtain ⟨P, q, rfl⟩ := lift (ι := Empty ⊕ Unit) (g := U 1 g) (f := P) (p.1.trans (le_U 1 g)) fun m =>
    ((hConseq2 K Empty Empty g (Nat.zero_le g) hK).2.2.2.1 _ (p.2 m)).imp fun _ u => ⟨u.1.mono (le_trans (by omega) b), u.2⟩
  have e : ∀ y : K, PureShimuraBounds2.ev ((), y) (map (algebraMap Qbar K) P) = aeval (fun _ : Unit => y) (rename (fun _ => ()) P) := fun y =>
    ((eval_map _ _ _).trans (congrArg (aeval · P) (funext (Sum.rec (fun e => e.elim) fun _ => rfl)))).trans (aeval_rename _ _ _).symm
  rw [e] at z n
  have o : rename (fun _ => ()) P ≠ 0 := fun u => n (by rw [u, map_zero])
  have a : IsAlgebraic Qbar x := by_contra fun u => o (algebraicIndependent_iff.1
    ((algebraicIndependent_unique_type_iff (x := fun _ : Unit => x)).2 u) _ z)
  obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one Qbar x (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible a.isIntegral))
  rw [← U_add 1 1 g]
  refine ⟨c, (right_base_of_compatible_forms Qbar Unit Empty (U 1 g) (le_trans (show 1 + 0 ≤ _ by omega) b)).2.2.2.2.2.1 (fun _ => c)
    ⟨_, o, q.reindex2 (le_trans (by omega) b) ?_, ?_⟩, rfl⟩
  · rintro (e | _) (e' | _) -
    exacts [e.elim, e.elim, e'.elim, rfl]
  · exact (map_eq_zero (algebraMap Qbar K)).1 ((aeval_algebraMap_apply K (fun _ : Unit => c) _).symm.trans z)
end AdditionalContext
open AdditionalContext
theorem fiber_ideal_and_subspace_bounds2 (hConseq2 : AdditionalConsequences) (adjugateTracePairing : equivalenceExtension) (right_base_of_compatible_forms : polynomialClosureProperties) : fiberIdealAndSubspaceBounds := fun K σ κ _ _ _ _ g hc hK => by
  have b := add_le_U_succ 0 g
  refine ⟨fun S a un sectionDefect_of_kernelConsequences => ?_, fun V sectionDefect_of_kernelConsequences => le_antisymm ((PureShimuraBounds2.K.SupportingConsequences.le_span_unique_normalized V).trans (Submodule.span_le.2 ?_)) (Submodule.span_le.2 fun _ => And.left)⟩
  swap
  · rintro c ⟨i, Z, e, u⟩
    obtain ⟨c', n, hCoeffSpec⟩ := (adjugateTracePairing Qbar σ Empty (U 1 g) (le_trans (show card σ + 0 ≤ _ by omega) b) inferInstance).2.1 c
    have m : c' ∈ V := sectionDefect_of_kernelConsequences c c' (hCoeffSpec.lower_left_trace_eq_zero (le_U 1 g)) e.1
    have z : ∀ j, c j = 0 ↔ c' j = 0 := fun j => by simpa only [aeval_X] using hCoeffSpec (X j) (poly_bound_X (le_trans (by omega) b) j)
    rw [← u ((c' i)⁻¹ • c') ⟨V.smul_mem _ m, inv_mul_cancel₀ fun y => one_ne_zero (e.2.1.symm.trans ((z i).2 y)),
      fun j y => mul_eq_zero_of_right _ ((z j).1 (e.2.2 j y))⟩]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, fun j => (n j).mono (uniform_comp_le le_rfl)⟩)
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap Qbar K).injective
  have hc' : card (κ ⊕ σ) + card Empty ≤ g := show card (κ ⊕ σ) + 0 ≤ g by rw [Fintype.card_sum]; omega
  have n := (right_base_of_compatible_forms K (κ ⊕ σ) Empty g hc').2.2.2.1
  have hFinite := Set.finite_of_encard_le_coe n
  rw [hFinite.encard_eq_coe_toFinset_card, Nat.cast_le] at n
  obtain ⟨x1, -, hX1Spec, -, -, hX1Prop⟩ := hConseq2 K (κ ⊕ σ) Empty g hc' hK
  obtain ⟨φ, hDegreeLe, hPhiSpec⟩ : ∃ φ : MvPolynomial (κ ⊕ σ) Qbar → MvPolynomial σ K, (∀ P, (φ P).totalDegree ≤ P.totalDegree) ∧
      ∀ (x : σ → K) P, aeval x (φ P) = aeval (Sum.elim a x) P :=
    ⟨fun P => aeval (Sum.elim (fun i => C (a i)) X) (map (algebraMap Qbar K) P), fun P => (PureShimuraBounds2.K.SupportingConsequences.totalDegree_aeval_linear_le4 (Sum.rec
      (fun _ => (totalDegree_C _).trans_le zero_le_one) fun _ => (totalDegree_X _).le) _).trans (Finset.sup_mono (support_map_subset _ _)),
      fun x P => (comp_aeval_apply _ (aeval x) _).trans ((aeval_map_algebraMap K _ P).trans
        (congrArg (aeval · P) (funext (Sum.rec (fun _ => aeval_C _ _) fun _ => aeval_X _ _))))⟩
  have l : g ≤ U 2 g := le_U 2 g
  have hUTwoGe : 65536 ≤ U 2 g := le_add_self.trans (add_le_U_succ 1 g)
  obtain ⟨c1, c2⟩ := PureShimuraBounds2.K.SupportingConsequences.AdditionalContext.vanishingIdeal_minimalPrimes_ncard_and_generators (R := U 2 g) (S := {x | Sum.elim a x ∈ S}) (𝓕 := hFinite.toFinset.image φ) hUTwoGe ((le_self_add.trans hc).trans l)
    (fun x u x' v => sectionDefect_of_kernelConsequences _ _ (fun P p => by simpa only [hPhiSpec] using v _ (Finset.mem_image_of_mem _ (hFinite.mem_toFinset.2 p))) u)
    (Finset.forall_mem_image.2 fun P p => (hDegreeLe P).trans ((hFinite.mem_toFinset.1 p).1.trans l)) (Finset.card_image_le.trans (n.trans uniform_mono))
  have hAckLe : PureShimuraBounds2.A 4 (U 2 g) ≤ U 9 g := (coreA_le_U (k := 4) (c := 2) le_rfl).trans uniform_mono
  have t8 : PureShimuraBounds2.A 8 (U 2 g) ≤ U 10 g := coreA_le_U (k := 8) (c := 2) le_rfl
  refine ⟨c1.trans hAckLe, fun q u => ⟨degreeGenerated.mono (c2 q u).1 hAckLe, fun em => le_antisymm (((c2 q u).2 x1 (hX1Spec un) ?_).trans
    (Ideal.span_mono fun f m => ⟨m.1, lift (m.2.1.trans (t8.trans uniform_mono)) fun i => (m.2.2 i).elim
      (fun z => ⟨0, boundedNum_zero (le_trans (by omega) (add_le_U_succ 14 g)), (map_zero _).trans z.symm⟩) fun z =>
        (exists_root_of_pow_eq hConseq2 right_base_of_compatible_forms hK z).imp fun _ y => ⟨y.1.mono (uniform_comp_le t8), y.2⟩⟩)) (Ideal.span_le.2 fun _ => And.left)⟩⟩
  refine PureShimuraBounds2.K.SupportingConsequences.AdditionalContext.definable_comp_coord_inj (S := fun z : κ ⊕ σ → K => z ∈ S) (by omega) ((hX1Prop S).1 sectionDefect_of_kernelConsequences) (fun t : Unit × (σ → K) => Sum.elim a t.2)
    (j := fun p : (κ ⊕ σ) × Unit => (p.1.elim em.elim' fun i => .inr (i, ()) : Empty ⊕ σ × Unit)) ?_ fun _ => funext ?_
  · rintro ⟨i | i, _⟩ ⟨j | j, _⟩ e
    exacts [em.elim i, em.elim i, em.elim j, congrArg (fun y => (Sum.inr y, ())) (Prod.mk.inj (Sum.inr.inj e)).1]
  · rintro ⟨i | i, _⟩
    exacts [em.elim i, rfl]
end ImportedFramework.K
