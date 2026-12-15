/- Reading edition
Proves the jet approximation reduction. It uses the facts that adding a higher-order term
preserves valuation order, and that an eigenvalue of a pullback at a fixed place is an
explicit power of a multiplier.
-/

import P.Arithmetic.D.DependencyStatementsForAutomorphismBounds
import P.Arithmetic.R.ReductionMapsAndBranchLocalOrders
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace JetApproximation

variable {L K : Type} [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K]

theorem ord_add_eq_of_higher_order (hC : FunctionFieldInputs) (P : Place5 L K) {a b : K} (ha : a ≠ 0) (hb : P.OrderAtLeast3 (P.order3 a + 1) b) :
    P.order3 (a + b) = P.order3 a := by
  rcases hb with hb | hb
  · rw [hb, add_zero]
  · by_cases hcNe9 : b = 0
    · rw [hcNe9, add_zero]
    · exact P.order_add_eq_left_of_lt2 hC ha (by omega)

theorem eigenvalue_eq_multiplier_pow (hC : FunctionFieldInputs) (hFrameFacts2 : PullbackActionLaws) (X : Frame L K) (φ : K ≃ₐ[L] K) (P : Place5 L K)
    (h : act2 φ P = P) (c : L) (v : K) (hWitness : v ≠ 0) (hT : pull X φ v = c • v) :
    c = localMultiplier φ P ^ (P.order3 v + 2 * X.K P + 2) := by
  obtain ⟨-, -, hA⟩ := hFrameFacts2 L K X
  have := ((hA φ φ).2.2.2.2.2.2 P h).2.1 v hWitness
  rw [hT, Algebra.smul_def, mul_div_assoc, div_self hWitness, mul_one,
    P.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul] at this
  exact this.2

end JetApproximation

theorem jet_approximation_reduction_holds : InterpolationImplication := by
  classical
  intro hC hE hFrameFacts2 hInput4 hInput5 L K _ _ _ _ X E φ e ζ d s hP P k O hfix hFixedPt hO
  have hR := (hInput5 L K X E φ e ζ d s hP).1
  obtain ⟨-, hsup, hind⟩ := hE L K e ζ (pull X φ) (X.R 2 E) hR
  have hOrderWitness : ∀ j ∈ O, ∃ v ∈ X.R 2 E, v ≠ 0 ∧ P.order3 v + 2 * X.K P + 2 = j ∧
      pull X φ v = ζ ^ (j * k) • v := by
    intro j hj
    obtain ⟨q, hq, hQNeZero, hQOrder⟩ := hO j hj
    rw [← hsup] at hq
    obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ q).1 hq
    have hMuMem : ∀ i, (μ i : K) ∈ X.R 2 E := fun i => (Submodule.mem_inf.1 (μ i).2).1
    have hMuEigen : ∀ i, pull X φ (μ i) = ζ ^ i • (μ i : K) := fun i =>
      Module.End.mem_eigenspace_iff.1 (Submodule.mem_inf.1 (μ i).2).2
    have hdist : ∀ i ∈ range e, ∀ i' ∈ range e, (μ i : K) ≠ 0 → (μ i' : K) ≠ 0 →
        P.order3 (μ i : K) = P.order3 (μ i' : K) → i = i' := by
      intro i hi i' hi' h0 hIdx ho
      have e1 := JetApproximation.eigenvalue_eq_multiplier_pow hC hFrameFacts2 X φ P hfix _ _ h0 (hMuEigen i)
      have e2 := JetApproximation.eigenvalue_eq_multiplier_pow hC hFrameFacts2 X φ P hfix _ _ hIdx (hMuEigen i')
      rw [ho, ← e2] at e1
      exact hP.prim.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hi') e1
    have h1 : ∑ i ∈ (range e).filter (fun i => (μ i : K) ≠ 0), (μ i : K) = q :=
      (Finset.sum_filter_of_ne fun x _ hx => hx).trans hμ
    have hNonzeroNonempty : ((range e).filter (fun i => (μ i : K) ≠ 0)).Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      rw [hem, Finset.sum_empty] at h1
      exact hQNeZero h1.symm
    obtain ⟨i0, hI0Mem, hI0Min⟩ :=
      ((range e).filter (fun i => (μ i : K) ≠ 0)).exists_min_image (fun i => P.order3 (μ i : K)) hNonzeroNonempty
    have hm0 := Finset.mem_filter.1 hI0Mem
    have hRestHigher : P.OrderAtLeast3 (P.order3 (μ i0 : K) + 1)
        (∑ i ∈ ((range e).filter (fun i => (μ i : K) ≠ 0)).erase i0, (μ i : K)) := by
      apply P.bounded_sum27 hC.dualSpan
      intro i hi
      obtain ⟨hii, his⟩ := Finset.mem_erase.1 hi
      have hm := Finset.mem_filter.1 his
      right
      have h2 := hI0Min i his
      have h3 : P.order3 (μ i : K) ≠ P.order3 (μ i0 : K) := fun h => hii (hdist i hm.1 i0 hm0.1 hm.2 hm0.2 h)
      omega
    have hOrderEq : P.order3 q = P.order3 (μ i0 : K) := by
      rw [← h1, ← Finset.add_sum_erase _ _ hI0Mem]
      exact JetApproximation.ord_add_eq_of_higher_order hC P hm0.2 hRestHigher
    refine ⟨μ i0, hMuMem i0, hm0.2, by rw [← hOrderEq]; exact hQOrder, ?_⟩
    rw [hMuEigen i0]
    congr 1
    have e1 := JetApproximation.eigenvalue_eq_multiplier_pow hC hFrameFacts2 X φ P hfix _ _ hm0.2 (hMuEigen i0)
    rw [← hOrderEq, hQOrder, hFixedPt, zpow_natCast] at e1
    rw [e1, ← pow_mul, mul_comm]
  choose! v hvMem17 hNz2 hvo hvBound7 using hOrderWitness
  have hli : LinearIndependent L (fun j : ↥O => v j) := by
    apply (hInput4 L K P).1
    · intro j
      exact hNz2 j j.2
    · intro a b h
      change P.order3 (v a) = P.order3 (v b) at h
      have ha := hvo a a.2
      have hb := hvo b b.2
      apply Subtype.ext
      have : ((a : ℕ) : ℤ) = (b : ℕ) := by rw [← ha, ← hb, h]
      exact_mod_cast this
  have := (hind ↥O (fun j : ↥O => v j) (fun j => j * k) hli (fun j => hvMem17 j j.2) (fun j => hvBound7 j j.2)).1
  exact (Finset.sum_coe_sort O (fun j => ((j * k % e : ℕ) : ℝ) / e)).symm.trans_le this

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms
