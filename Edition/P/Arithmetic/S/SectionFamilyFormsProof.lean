/- Reading edition
Proves the section family forms step from ground and local ring inputs with gathering and
scaling chains. Along the way it shows that rational phases have finite order for smooth
hypersurface primality.
-/

import P.Arithmetic.G.GluingAndOrthonormalityStatements
import P.Arithmetic.G.GaussPointAndNodeFiberLemmas
import P.Arithmetic.R.ResidueReductionCalculus
import P.Arithmetic.G.GluedConsequenceStepProof

namespace ArithmeticCore.ValuedFunctionFields.Statements3

open Module Conjugation
open scoped Classical NNReal

theorem reduction_of_ground_and_scale_chain : PrimalityReduction := by
  intro hGround K gatherAt cn hCompat rr
  have cl := hGround.saturated_of_lift_base
  have hClaim : Approximation3 := by
    intro L Ω F _ _ _ _ _ _ t ht hg X b S M hM
    have g := K.coneGenerators L Ω F t ht X b S M hM.pre
    refine ⟨K.rank4 L Ω F t ht X b S M hM.pre, fun β => (g β).1, fun β => (g β).2,
      fun n hn q hq => (cn L Ω F t ht X b S M hM.pre n (by omega) q hq).2,
      fun n E hE => ⟨hCompat L Ω F t ht X b S M hM.pre n E hE, fun h y hy => ?_⟩⟩
    obtain ⟨q, hq, h⟩ := (gatherAt L Ω F t ht X b S M hM.pre (fun i => (X.D (M.z i) ^ n)⁻¹) (X.R n E) _
      (fun h => inv_ne_zero (zpow_ne_zero n (K.vertex L Ω F t ht X b S M hM.pre S.pos.some).2.2) (congrFun h _))
      (cl.finiteDim _ _ _) (DivisorFamily.fin cl S n _) fun q hq hqProp => by
        simp only [← div_eq_mul_inv] at hqProp ⊢
        exact hCompat L Ω F t ht X b S M hM.pre n E hE q hq hqProp).2 h y hy
    simp only [← div_eq_mul_inv] at h
    exact ⟨q, hq, fun i => (h i).1, funext fun i => (h i).2⟩
  refine ⟨hClaim, ?_⟩
  intro L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB n hn y hy
  have p0 : M.push 0 = 0 := funext M.push_zero
  have d0 : ∀ i, ((0 : ∀ i, Divisor2 L (S.K i)) i).indexWeight = 0 := fun i => by simp [Divisor2.indexWeight]
  have e1 := (rr L S n 0 {i | S.d i = 0} (by simp) (fun i hi => ⟨hi, (hB.1 i).2 hi, (d0 i).ge⟩)
    (fun β hβ h => ((hB.2 β hβ).1 h).ne') fun i hi => by
      rw [d0, add_zero]
      exact mul_pos (by omega) ((hB.1 i).1.lt_of_ne' hi)).2
  simp only [d0, mul_zero, add_zero, ← Finset.mul_sum, K.degree L Ω F t ht X b S M hM.pre] at e1
  have g2 : (2 : ℤ) ≤ genus2 Ω F := by exact_mod_cast hg
  have e2 : (n • X.K + 0).indexWeight = n * (2 * genus2 Ω F - 2) := by rw [add_zero, Divisor2.degree_zsmul, cl.degreeAdd]
  have hBound := cl.weightData Ω F (n • X.K + 0) (by nlinarith)
  obtain ⟨q, hq, h1, h2⟩ := ((hClaim L Ω F t ht hg X b S M hM).2.2.2.2 n 0 (by simp)).2 (by
    rw [p0, Frame.R]
    zify
    linarith) y (p0 ▸ hy)
  exact ⟨q, hq, (norm_le_iff_component_norms_le hM hClaim ht hg (by omega) hq 1).2 h1, h2⟩

end ArithmeticCore.ValuedFunctionFields.Statements3
