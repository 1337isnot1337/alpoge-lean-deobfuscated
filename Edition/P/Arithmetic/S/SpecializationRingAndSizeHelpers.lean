/- Reading edition
Provides three helper lemmas for the specialized tangent-frame reduction showing
specialization commutes with finite sums of products, ring homomorphisms preserve
algebraic size bounds, and the constant polynomial one is bounded.
-/

import P.Arithmetic.T.TangentBoundsPipelineStatements
import P.Vojta.L.LargeTangentScoreExceptionality

noncomputable section

namespace ArithmeticCore.TangentBounds
namespace SpecializedTangentFrame

open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Field.ForwardStep

theorem val_sum_mul3 {K F σ : Type} [Field K] [Field F] [Fintype σ] (z : RationalPoint2 K F) (a d : σ → K)
    (ha : ∀ i, a i ∈ z.A) (hd : ∀ i, d i ∈ z.A) : z.val (∑ i, a i * d i) = ∑ i, z.val (a i) * z.val (d i) := by
  have h := TangentSpecialization.aeval_mem_and_val_eq2 z (Sum.elim a d) (Sum.elim (fun i => z.val (a i)) fun i => z.val (d i))
    (fun i => by rcases i with i | i <;> exact ⟨by simp [ha, hd], by simp⟩)
    (∑ i, X (Sum.inl i) * X (Sum.inr i) : MvPolynomial (σ ⊕ σ) ℤ)
  simpa using h.2

theorem alg_of_size_map5 {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {g : ℕ} {y : τ → A} {x : A}
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g (φ ∘ y) (φ x) := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  refine ⟨H, hH, hb, ?_⟩
  calc aeval (fun o : Option τ => o.elim (φ x) (φ ∘ y)) H = aeval (φ ∘ fun o : Option τ => o.elim x y) H :=
        congrArg (fun s => aeval s H) (funext fun o => by cases o <;> rfl)
    _ = 0 := by rw [← TangentSpecialization.map_aeval_int, hz, map_zero]

theorem bounded_one {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by simp, ?_⟩
  simp [Nat.one_le_two_pow]

end SpecializedTangentFrame
end ArithmeticCore.TangentBounds
