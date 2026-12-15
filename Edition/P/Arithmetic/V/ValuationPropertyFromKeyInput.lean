/- Reading edition
Assembles derivation, membership and key inputs into a valuation statement for a model,
first establishing an auxiliary property quantified over all places of the auxiliary
field.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

theorem valuation_property_of_key : BoundedRepresentationStep2 := by
  intro hC hD hInput hK hAux k F _ _ _ _ X hg Q Δ hΔ
  have hOrthog : ∀ P' : Place5 Q.Φ Q.G, ∀ a a' A, Q.CompatibleDerivations a a' A →
      A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x)) =
        Q.j (a X.x) - algebraMap Q.Φ Q.G (a' (P'.val (Q.j X.x))) := by
    intro P' a a' A hB
    rw [map_sub, hB.1, Q.frame.1, hB.2.2]
  have keep : ∀ P' : Place5 Q.Φ Q.G, Q.IsRegularOnSecondFactor P' → ∀ a a' A, Q.CompatibleDerivations a a' A →
      P'.OrderAtLeast3 1 (A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x))) → ∀ n g, P'.OrderAtLeast3 n g → P'.OrderAtLeast3 n (A g) := by
    intro P' hm a a' A hB h1 n g hg'
    have hz := ((hK k F X hg Q).2 P' hm).2.1
    have := ((hD Q.Φ Q.G Q.Y P' _ hz).1 a' A hB.1).1 1 le_rfl h1 n g hg'
    simpa using this
  refine ⟨fun a a' A hB n f hf => keep Δ hΔ.1 a a' A hB ?_ n f hf, ?_⟩
  · rw [hOrthog Δ a a' A hB, hΔ.2, hB.2.1, ← hΔ.2]
    exact Δ.sub_val_upperTail hC.valMul (hΔ.1 _)
  · intro P' hm hNotMem
    obtain ⟨-, hz, -, θ, hθ⟩ := (hK k F X hg Q).2 P' hm
    have hINe : Q.i ≠ θ := by
      intro h
      apply hNotMem
      have hP : Q.IsDiagonalPlace P' := ⟨hm, fun f => by rw [← hθ f, ← h]⟩
      exact (hAux k F X hg Q).unique hP hΔ
    obtain ⟨y, hy⟩ := hInput k F X Q.Φ Q.i θ Q.algebraic3 hINe
    refine ⟨y, fun d a a' A hS hB f hf => ?_⟩
    have hn1 : ¬ P'.OrderAtLeast3 1 (A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x))) := by
      intro h1
      apply hy d a a' hS hB.2.1
      intro f
      have hk := keep P' hm a a' A hB h1 1 _ (P'.sub_val_upperTail hC.valMul (hm f))
      rw [map_sub, hB.1, hB.2.2] at hk
      have h2 := P'.sub_val_upperTail hC.valMul (hm (a f))
      have h3 := P'.bounded_sub8 hC.existence3 hC.dualSpan h2 hk
      have e : Q.j (a f) - algebraMap Q.Φ Q.G (P'.val (Q.j (a f))) -
          (Q.j (a f) - algebraMap Q.Φ Q.G (a' (P'.val (Q.j f)))) =
          algebraMap Q.Φ Q.G (a' (P'.val (Q.j f)) - P'.val (Q.j (a f))) := by
        rw [map_sub]; ring
      rw [e] at h3
      have := P'.eq_zero_of_const_upperTail_one hC.valZero h3
      rw [hθ, hθ]
      exact sub_eq_zero.1 this
    have hTailVal : P'.OrderAtLeast3 0 (A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x))) := by
      rw [hOrthog P' a a' A hB]
      simpa using P'.bounded_sub8 hC.existence3 hC.dualSpan (hm _) (P'.ordGe_zero_algebraMap hC.valZero _)
    have hANe : A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x)) ≠ 0 := fun h => hn1 (Or.inl h)
    have hResZero : P'.order3 (A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x))) = 0 := by
      have h0 := (P'.upperTail_iff_of_ne_zero hANe).1 hTailVal
      have h1 : ¬ 1 ≤ P'.order3 (A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x))) := fun h => hn1 (Or.inr h)
      omega
    exact ((hD Q.Φ Q.G Q.Y P' _ hz).1 a' A hB.1).2.2 hANe hResZero f hf

end ArithmeticCore.ValuedFunctionFields.riemannRoch
