/- Reading edition
Proves that base change of a relatively algebraically closed extension by a finite number
field extension preserves algebraic independence, finiteness and the degree bound, using
linear disjointness.
-/

module
public import P.AbelianHeights.D.DerivationChartComponentStatements
public import P.AbelianHeights.C.CompositumPreservesTranscendenceBasis
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Polynomial.GaussLemma

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2.derivationChartImpliesScaled
open Polynomial

section ScalarTower
variable {L K Ω : Type} [Field L] [Field K] [Algebra L K] [Field Ω] [Algebra K Ω] [Algebra L Ω]
  [IsScalarTower L K Ω]

private theorem natDegree_minpoly_le_of_algebraically_closed2 (hK : ∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K))
    {α : Ω} (hα : IsIntegral L α) : (minpoly L α).natDegree ≤ (minpoly K α).natDegree := by
  have hIsIntegral : IsIntegral K α := hα.tower_top
  have hl := integralClosure.mem_lifts_of_monic_of_dvd_map K (minpoly.monic hα)
    (minpoly.monic hIsIntegral) (minpoly.dvd_map_of_isScalarTower L K α)
  have hl' : minpoly K α ∈ lifts (algebraMap L K) := by
    rw [lifts_iff_coeff_lifts] at hl ⊢
    intro n
    obtain ⟨c, hc⟩ := hl n
    refine hK _ ?_
    rw [← hc]
    exact c.2.isAlgebraic
  obtain ⟨q, hq⟩ := (mem_lifts _).1 hl'
  have hQNeZero : q ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hq
    exact minpoly.ne_zero hIsIntegral hq.symm
  have hAevalZero : aeval α q = 0 := by
    rw [← aeval_map_algebraMap K, hq, minpoly.aeval]
  calc (minpoly L α).natDegree ≤ q.natDegree := natDegree_le_of_dvd (minpoly.dvd L α hAevalZero) hQNeZero
    _ = (minpoly K α).natDegree := by
      rw [← hq, natDegree_map_eq_of_injective (algebraMap L K).injective]

private theorem linearDisjoint_of_relatively_algebraically_closed [CharZero L]
    (hK : ∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)) (E : IntermediateField L Ω)
    [FiniteDimensional L E] : E.LinearDisjoint K := by
  let pb := Field.powerBasisOfFiniteOfSeparable L E
  refine IntermediateField.LinearDisjoint.of_basis_left pb.basis ?_
  have hint : IsIntegral L ((pb.gen : E) : Ω) := (IsIntegral.of_finite L pb.gen).map E.val
  have hle : pb.dim ≤ (minpoly K ((pb.gen : E) : Ω)).natDegree := by
    rw [← pb.natDegree_minpoly, IntermediateField.minpoly_eq]
    exact natDegree_minpoly_le_of_algebraically_closed2 hK hint
  convert (linearIndependent_pow (K := K) ((pb.gen : E) : Ω)).comp (Fin.castLE hle)
    (Fin.castLE_injective hle) using 1
  funext i
  simp [pb.basis_eq_pow]

private theorem exists_sum_mul_of_mem_adjoin (E : IntermediateField L Ω) [FiniteDimensional L E] {x : Ω}
    (hx : x ∈ IntermediateField.adjoin E (Set.range (algebraMap K Ω))) :
    ∃ (n : ℕ) (e : Fin n → E) (y : Fin n → K), x = ∑ i, (e i : Ω) * algebraMap K Ω (y i) := by
  have halg : ∀ z ∈ (E : Set Ω), IsAlgebraic K z := fun z hz =>
    (((IsIntegral.of_finite L (⟨z, hz⟩ : E)).map E.val).tower_top (A := K)).isAlgebraic
  have hT := IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg
  have hMemAdjoin : x ∈ IntermediateField.adjoin K (E : Set Ω) := by
    induction hx using IntermediateField.adjoin_induction with
    | mem z hz =>
      obtain ⟨y, rfl⟩ := hz
      exact IntermediateField.algebraMap_mem _ y
    | algebraMap e => exact IntermediateField.subset_adjoin K _ e.2
    | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
    | inv _ _ h => exact inv_mem h
    | mul _ _ _ _ h₁ h₂ => exact mul_mem h₁ h₂
  have hxA : x ∈ Subalgebra.toSubmodule (Algebra.adjoin K (E : Set Ω)) := by
    rw [← hT]
    exact hMemAdjoin
  have hsub : (Submonoid.closure (E : Set Ω) : Set Ω) ⊆ E := fun z hz => by
    induction hz using Submonoid.closure_induction with
    | mem z h => exact h
    | one => exact one_mem E
    | mul _ _ _ _ h₁ h₂ => exact mul_mem h₁ h₂
  rw [Algebra.adjoin_eq_span] at hxA
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.1 (Submodule.span_mono hsub hxA)
  refine ⟨n, fun i => ⟨g i, (g i).2⟩, f, ?_⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, mul_comm]

end ScalarTower

public theorem finite_base_change_preserves_holds : finiteBaseChangePreserves := by
  intro L K Ω _ _ _ _ _ _ _ _ E _ g δ u hK hu hfin hδ hLast φ
  have hsum : ∀ x : hLast, ∃ (n : ℕ) (e : Fin n → E) (y : Fin n → K),
      x = ∑ i, algebraMap E hLast (e i) * φ (y i) := by
    intro x
    obtain ⟨n, e, y, h⟩ := exists_sum_mul_of_mem_adjoin E x.2
    refine ⟨n, e, y, Subtype.ext ?_⟩
    rw [h]
    push_cast
    rfl
  have hcomp : IsCompositum2 (algebraMap L E) (algebraMap L K) (algebraMap E hLast) φ := by
    refine ⟨?_, ?_, ?_⟩
    · ext l
      show algebraMap K Ω (algebraMap L K l) = ((algebraMap L E l : E) : Ω)
      rw [← IsScalarTower.algebraMap_apply]
      rfl
    · rw [toAlgebra_algebraMap, toAlgebra_algebraMap]
      intro n x hx
      exact LinearIndependent.of_comp hLast.val.toLinearMap
        ((linearDisjoint_of_relatively_algebraically_closed hK E).linearIndependent_right' hx)
    · rw [eq_top_iff]
      intro x _
      obtain ⟨n, e, y, rfl⟩ := hsum x
      exact sum_mem fun i _ => mul_mem (Subfield.subset_closure (Or.inl ⟨_, rfl⟩))
        (Subfield.subset_closure (Or.inr ⟨_, rfl⟩))
  letI : Algebra K hLast := φ.toAlgebra
  obtain ⟨h₁, h₂, h₃⟩ := SmoothFrameFromGaussValuation.compositum_preserves_transcendence_degree L K E hLast g δ u hcomp hu hfin hδ
  exact ⟨hcomp, hsum, h₁, h₂, h₃⟩

end ArithmeticCore.AbelianHeights2.Neron2.derivationChartImpliesScaled
