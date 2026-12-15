/- Reading edition
Proves determinants of order-triangular matrices are diagonal products and integral
matrices have integral determinants. Computes a triangular frame's determinant valuation
as a total budget, giving order independence.
-/

import P.SurfaceInequalities.U.UnitNormsAndMonomialOrderFacts
import P.SurfaceInequalities.I.InputStatementsForUniformityProof

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem det_eq_prod_diag_of_triangular {K σ : Type} [Field K] [Fintype σ] [DecidableEq σ] (o : MonomialOrd σ)
    (A : Matrix σ σ K) (h : ∀ i j, varPrecedes o i j → A i j = 0) : A.det = ∏ i, A i i := by
  let _ : LinearOrder σ := LinearOrder.lift' (fun i => o.toSyn (Finsupp.single i 1))
    fun i j hij => Finsupp.single_left_injective one_ne_zero (o.toSyn.injective hij)
  convert Matrix.det_of_isLowerTriangular A (fun i j hij => h i j hij)

theorem valuation_det_le_one_of_integral {K σ : Type} [Field K] [Fintype σ] [DecidableEq σ] (V : ValuationSubring K)
    (C : Matrix σ σ K) (h : ∀ i j, C i j ∈ V) : V.valuation C.det ≤ 1 := by
  have hC : C = V.subtype.mapMatrix (Matrix.of fun i j => (⟨C i j, h i j⟩ : V)) := by
    ext i j; rfl
  rw [hC, ← RingHom.map_det]
  exact V.valuation_le_one _

theorem valuation_det_le_of_integral_change {K W σ : Type} [Field K] [AddCommGroup W] [Module K W] [Fintype σ]
    [DecidableEq σ] (V : ValuationSubring K) (e : Basis σ K W) (u u' : σ → W)
    (h : ∀ i, ∃ c : σ → K, (∀ j, c j ∈ V) ∧ u' i = ∑ j, c j • u j) :
    V.valuation (Matrix.of fun i j => e.repr (u' i) j).det ≤
      V.valuation (Matrix.of fun i j => e.repr (u i) j).det := by
  choose c hc hu using h
  have hm : (Matrix.of fun i j => e.repr (u' i) j) =
      Matrix.of c * Matrix.of fun i j => e.repr (u i) j := by
    ext i k
    simp [Matrix.mul_apply, hu i, map_sum, Finsupp.finsetSum_apply]
  rw [hm, Matrix.det_mul, map_mul]
  exact mul_le_of_le_one_left' (valuation_det_le_one_of_integral V _ fun i j => hc i j)

theorem valuation_det_triangular_eq_budget {K W σ : Type} [Field K] [IsAlgClosed K] [AddCommGroup W] [Module K W]
    [Fintype σ] [DecidableEq σ] (V : ValuationSubring K) (e : Basis σ K W) (o : MonomialOrd σ)
    (M : σ → RationalDivisor K)
    (u : σ → W) (h1 : ∀ i j, varPrecedes o i j → e.repr (u i) j = 0)
    (h2 : ∀ i, V.valuation (e.repr (u i) i) = divisorValue (M i) V) :
    V.valuation (Matrix.of fun i j => e.repr (u i) j).det = divisorValue (∑ i, M i) V := by
  rw [det_eq_prod_diag_of_triangular o _ (fun i j hij => by simpa using h1 i j hij), map_prod, divisorValue_sum]
  simp [h2]

theorem det_budget_order_independent : DeterminismFromFrames := by
  intro hF L Ω K _ _ _ _ _ t x hL hx W σ _ _ _ o G e M hC o' M' hC' V hV
  have := hx.closed
  obtain ⟨w, hw, hg⟩ := hF L Ω K t x hL hx W σ o G e M hC V hV
  obtain ⟨w', hw', hg'⟩ := hF L Ω K t x hL hx W σ o' G e M' hC' V hV
  rw [← valuation_det_triangular_eq_budget V e o M w (fun i j => (hw i).2.1 j) (fun i => (hw i).2.2),
    ← valuation_det_triangular_eq_budget V e o' M' w' (fun i j => (hw' i).2.1 j) (fun i => (hw' i).2.2)]
  exact le_antisymm (valuation_det_le_of_integral_change V e w' w fun i => hg' (w i) (hw i).1)
    (valuation_det_le_of_integral_change V e w w' fun i => hg (w' i) (hw' i).1)

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
