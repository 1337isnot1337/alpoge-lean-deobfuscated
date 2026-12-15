/- Reading edition
Shows effective divisors have nonnegative degree and contain subdivisors of every smaller
degree, then proves that a large subspace of quadratic differentials admits a base divisor
with controlled degree.
-/

import P.Arithmetic.P.PairArgumentStepStatements
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Pair

open Module

namespace SubspaceDivisor

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

omit [IsCurveFunctionField k F] in
theorem degree_nonneg4 {D : Divisor2 k F} (h : 0 ≤ D) : 0 ≤ D.indexWeight := by
  unfold Divisor2.indexWeight Finsupp.sum
  exact Finset.sum_nonneg fun P _ => Finsupp.le_def.mp h P

omit [IsCurveFunctionField k F] in
theorem degree_single_one4 (P : Place5 k F) : Divisor2.indexWeight (Finsupp.single P (1 : ℤ) : Divisor2 k F) = 1 := by
  unfold Divisor2.indexWeight
  exact Finsupp.sum_single_index rfl

theorem exists_effective_subdivisor_degree_eq {D : Divisor2 k F} (hD : 0 ≤ D) :
    ∀ n : ℕ, (n : ℤ) ≤ D.indexWeight → ∃ D' : Divisor2 k F, 0 ≤ D' ∧ D' ≤ D ∧ D'.indexWeight = n := by
  classical
  intro n
  induction n with
  | zero => exact fun _ => ⟨0, le_rfl, hD, by simp [Divisor2.indexWeight]⟩
  | succ n ih =>
    intro hn
    push_cast at hn
    obtain ⟨D', h0, hle, hSumLt4⟩ := ih (by omega)
    obtain ⟨P, hP⟩ : ∃ P, D' P < D P := by
      by_contra hc
      simp only [not_exists, not_lt] at hc
      have hDEq : D' = D := le_antisymm hle (Finsupp.le_def.mpr hc)
      rw [hDEq] at hSumLt4
      omega
    refine ⟨D' + Finsupp.single P 1, ?_, ?_, ?_⟩
    · rw [Finsupp.le_def]
      intro Q
      have h1 := Finsupp.le_def.mp h0 Q
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h1 ⊢
      rw [Finsupp.single_apply]
      split_ifs <;> omega
    · rw [Finsupp.le_def]
      intro Q
      have h1 := Finsupp.le_def.mp hle Q
      simp only [Finsupp.coe_add, Pi.add_apply]
      rw [Finsupp.single_apply]
      split_ifs with h
      · subst h
        omega
      · omega
    · rw [Divisor2.degree_add3, hSumLt4, degree_single_one4]
      push_cast
      ring

end SubspaceDivisor

open SubspaceDivisor in
theorem divisor_from_subspace_holds : DivisorFromSubspaceReduction := by
  intro hL k F _ _ _ _ X U c hU hdim hc
  have : FiniteDimensional k (X.R 2 0) := hL.finiteDim k F _
  have : FiniteDimensional k U := Submodule.finiteDimensional_of_le hU
  have hpos : 0 < finrank k U := by omega
  let b : Fin (finrank k U) → F := fun i => (Module.finBasis k U i : F)
  have hBasisNeZero : ∀ i, b i ≠ 0 := fun i h =>
    (Module.finBasis k U).ne_zero i (Subtype.ext (by simpa [b] using h))
  have hBasisMem : ∀ i, b i ∈ U := fun i => (Module.finBasis k U i).2
  have hUnivNonempty : (Finset.univ : Finset (Fin (finrank k U))).Nonempty := ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  let φ : Place5 k F → ℤ := fun P => Finset.univ.sup' hUnivNonempty fun i => -P.order3 (b i)
  have hφ : (Function.support φ).Finite := by
    refine (Set.finite_iUnion fun i => hL.finiteSupport2 k F (b i) (hBasisNeZero i)).subset ?_
    intro P hP
    simp only [Set.mem_iUnion]
    by_contra imported_bound_spec
    have hJointZero : ∀ i, P.order3 (b i) = 0 := fun i => by
      by_contra h
      exact imported_bound_spec ⟨i, h⟩
    apply hP
    simp only [φ, hJointZero, neg_zero, Finset.sup'_const]
  let E : Divisor2 k F := Divisor2.ofFunctionOrZero φ
  have hE : ∀ P, E P = φ P := Divisor2.assemble_apply φ hφ
  have hNegJointLe : ∀ P i, -P.order3 (b i) ≤ E P := fun P i => by
    rw [hE]
    exact Finset.le_sup' (fun i => -P.order3 (b i)) (Finset.mem_univ i)
  have hExistsAttain : ∀ P, ∃ i, E P = -P.order3 (b i) := fun P => by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' hUnivNonempty fun i => -P.order3 (b i)
    exact ⟨i, (hE P).trans hi⟩
  have hBasisInStage : ∀ i, b i ∈ riemannRochSpace2 k E := fun i => by
    rw [hL.spaceMono]
    intro P
    exact Or.inr (by have := hNegJointLe P i; omega)
  have hULe3 : U ≤ riemannRochSpace2 k E := by
    intro u hu
    have h' := congrArg Subtype.val ((Module.finBasis k U).sum_repr ⟨u, hu⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h'
    rw [← h']
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hBasisInStage i)
  have hELe5 : E ≤ (2 : ℤ) • X.K := by
    rw [Finsupp.le_def]
    intro P
    obtain ⟨i, hi⟩ := hExistsAttain P
    have hm : b i ∈ riemannRochSpace2 k ((2 : ℤ) • X.K + 0) := hU (hBasisMem i)
    have h1 := (((hL.spaceMono k F _ _).mp hm) P).resolve_left (hBasisNeZero i)
    simp only [add_zero] at h1
    omega
  have hDegTwoK : ((2 : ℤ) • X.K).indexWeight = 4 * (genus2 k F : ℤ) - 4 := by
    rw [Divisor2.degree_zsmul, hL.degreeAdd k F X]
    ring
  have hD0 : 0 ≤ (2 : ℤ) • X.K - E := by
    rw [Finsupp.le_def]
    intro P
    have := Finsupp.le_def.mp hELe5 P
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply]
    omega
  have hDegLe : E.indexWeight ≤ 4 * (genus2 k F : ℤ) - 4 := by
    have := degree_nonneg4 hD0
    rw [Divisor2.degree_sub, hDegTwoK] at this
    omega
  refine ⟨E, ⟨hULe3, fun P => ?_⟩, ?_, hDegLe⟩
  · obtain ⟨i, hi⟩ := hExistsAttain P
    exact ⟨b i, hBasisMem i, hBasisNeZero i, by omega⟩
  by_contra hlt
  obtain ⟨D, h0, hle, hSumLt4⟩ := exists_effective_subdivisor_degree_eq hD0 (c + 1) (by
    rw [Divisor2.degree_sub, hDegTwoK]
    push_cast
    omega)
  have hELe : E ≤ (2 : ℤ) • X.K - D := by
    rw [Finsupp.le_def]
    intro P
    have := Finsupp.le_def.mp hle P
    simp only [Finsupp.coe_sub, Pi.sub_apply] at this ⊢
    omega
  have hULe : U ≤ riemannRochSpace2 k ((2 : ℤ) • X.K - D) := hULe3.trans (riemann_roch_space_mono hL.spaceMono hELe)
  have hDegDiff : ((2 : ℤ) • X.K - D).indexWeight = 4 * (genus2 k F : ℤ) - 4 - (c + 1) := by
    rw [Divisor2.degree_sub, hDegTwoK, hSumLt4]
    push_cast
    ring
  have hLApplied := hL.weightData k F ((2 : ℤ) • X.K - D) (by rw [hDegDiff]; omega)
  have : FiniteDimensional k (riemannRochSpace2 k ((2 : ℤ) • X.K - D)) := hL.finiteDim k F _
  have hmono := Submodule.finrank_mono hULe
  rw [hDegDiff] at hLApplied
  have : (finrank k U : ℤ) ≤ finrank k (riemannRochSpace2 k ((2 : ℤ) • X.K - D)) := by exact_mod_cast hmono
  omega

end ArithmeticCore.ValuedFunctionFields.Pair
