/- Reading edition
Combines norm axioms, submultiplicative weight norms, telescoping and further estimates to
prove the global model reduction for the specified coefficients and degrees.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

theorem global_model_reduction_holds : WeightedJetBoundOfInputs := by
  intro c hA hB hI hT hCompat hS hL L Ω F _ _ _ _ _ _ t ht hg C p hp hPair a a' n α α' ha' ha hF hN hN'
  have ad : ∀ m : ℤ, 2 ≤ m → HasGaloisOrthonormalBasis (C.ν m) (C.X.R m 0) := fun m hm => (hB L Ω F t ht hg C m hm).1
  have h1 := ad a (by omega)
  have h2 := ad a' (by omega)
  have hτ := hCompat Ω F F L t ht _ _ _ _ h1 h2
  have e0 : jetTensorSpace C.X a a' 0 = box (C.X.R a 0) (C.X.R a' 0) := by rw [jetTensorSpace, jet_filtration_zero, inf_top_eq]
  have hTensorDeg := (hA.degree L Ω t ht F F (F ⊗[Ω] F)).tensor _ _ _ (TensorProduct.mk Ω F F) _ _ α α' h1 h2 hτ
    (fun b v hvMem v' hv' => (hT Ω F F b.1 _ _ _ _ (h1.1 b) (h2.1 b)).2.2 v hvMem v' hv') hN hN'
  have := hS Ω (F ⊗[Ω] F) F L t ht _ (fun i => C.ν (a + a' + i)) (jetTensorSpace C.X a a') (jetMap C.X.D) p
    (fun i => ((i * (i - a) : ℕ) : ℝ) / 2) (α + α') n (e0 ▸ hτ) (fun i => by rw [jetTensorSpace, vanishing_set_succ, jetTensorSpace, inf_assoc])
    (e0 ▸ hTensorDeg) hp fun i hi => by
      rw [hF i hi]
      exact ⟨ad _ (by omega), fun b => hL L Ω F t ht C.X b hg _ (hPair b) a a' i ha' ha (hF i hi)⟩
  refine this.trans (add_le_add (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))
    (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)))
  · rw [hF i (Finset.mem_range.1 hi)]
  · have rk : ∀ m : ℕ, 2 ≤ m → (finrank Ω (C.X.R m 0) : ℝ) ≤ 2 * genus2 Ω F * m := by
      intro m hm
      have hd : ((m : ℤ) • C.X.K + 0).indexWeight = m * (2 * genus2 Ω F - 2) := by rw [add_zero, degree_zsmul2, c.degreeAdd]
      have hg' : (2 : ℤ) ≤ genus2 Ω F := by exact_mod_cast hg
      have hm' : (2 : ℤ) ≤ m := by exact_mod_cast hm
      have := c.weightData Ω F _ (by rw [hd]; nlinarith)
      rw [hd] at this
      have h' : (finrank Ω (C.X.R m 0) : ℤ) ≤ 2 * genus2 Ω F * m := by
        unfold Frame.R
        nlinarith
      exact_mod_cast h'
    rw [e0, ((hI Ω F F _).2 _).1]
    push_cast
    refine (mul_le_mul (rk a (by omega)) (rk a' (by omega)) (by positivity) (by positivity)).trans (le_of_eq ?_)
    ring

end ArithmeticCore.ValuedFunctionFields.riemannRoch
