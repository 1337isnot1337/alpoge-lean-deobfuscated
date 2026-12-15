/- Reading edition
Expresses twice the twisted action of f·D as a combination of commutators involving x·f, 1
and x, and uses a uniformizer change to prove the target statement.
-/

import P.Arithmetic.C.CoefficientFunctionalsAtPlaces

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open scoped Classical NNReal

theorem LinearApproximation.split (la : DerivationLiftAxioms) {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    (X : Frame k F) (n : ℤ) (f q : F) : weightedLieDerivative X n (scaledDerivation2 X f) q + weightedLieDerivative X n (scaledDerivation2 X f) q =
      weightedLieDerivative X n (scaledDerivation2 X 1) (weightedLieDerivative X n (scaledDerivation2 X (X.x * f)) q) - weightedLieDerivative X n (scaledDerivation2 X (X.x * f)) (weightedLieDerivative X n (scaledDerivation2 X 1) q) +
        (weightedLieDerivative X n (scaledDerivation2 X f) (weightedLieDerivative X n (scaledDerivation2 X X.x) q) - weightedLieDerivative X n (scaledDerivation2 X X.x) (weightedLieDerivative X n (scaledDerivation2 X f) q)) := by
  rw [(la k F X).2.2.1, (la k F X).2.2.1]
  simp [weightedLieDerivative, X.hD]
  ring

theorem uniformizer_change_reduction : TraceProportionalStep := by
  intro cl co la lin cs k F _ _ _ hc X f D z N ⟨Q, hQ⟩ hp
  have := hc.charZero3
  obtain ⟨z', hz', hD, hD'⟩ : ∃ z' : Place5 k F → F, (∀ P : Place5 k F, P.order3 (z' P) = 1) ∧ (∀ P ∈ D, z' P = z P) ∧
      ∀ P ∉ D, z' P = P.uniformizer5 := by
    refine ⟨fun P => if P ∈ D then z P else P.uniformizer5, fun P => ?_, fun P h => if_pos h, fun P h => if_neg h⟩
    by_cases h : P ∈ D
    · simpa [h] using (hp.1 P h).1
    · simpa [h] using P.order_uniformizer cl.valNeZero
  let α : F → Place5 k F → ℤ → k := fun g P i => P.laurentCoeff (z' P) i (g * X.D (z' P))
  refine ⟨(cubicAlternatingPairing (α 1) (α (X.x * f)) + cubicAlternatingPairing (α f) (α X.x)) / 12, fun n hn r q τ hq ⟨e, he, m, hm, hτ⟩ => ?_⟩
  obtain ⟨Y, hY, hG, ap, hT⟩ := cs k F X n z' hz'
  choose T hT liftElem2 using hT
  have := lin k F _ _ Y n ∅ ⊤ id D e r q _ _ _ _ _ _ _ _ N τ ⟨hn, fun _ _ _ _ h => h, by simp, by simp, by simp, hq.1,
    fun g => by simp [hq.2, mem_graded_piece_iff_order_bounds cl, hG], fun x hx j => ⟨trivial, fun P _ i => ?_⟩, fun v => ?_⟩
    (liftElem2 f) (liftElem2 1) (liftElem2 X.x) (liftElem2 (X.x * f)) (LinearMap.ext fun g => by simpa [hT] using LinearApproximation.split la X n f g)
    (fun P i hi => ((co k F X P _ (hz' P)).2.2.2.2.1 _ _).1 ?_ i hi) ⟨m, fun i => ?_, ?_⟩
  · simp only [Finset.sum_empty, mul_zero, add_zero] at this
    linear_combination this / 12
  · by_cases h : P = x
    · simp [h, hY, hD x hx, (he x hx j).2]
    · rw [if_neg fun c => h c.1]
      exact (hG P 0 _).2 (by simpa [Finsupp.single_eq_of_ne h] using (mem_graded_piece_iff_order_bounds cl).1 (he x hx j).1 P) _
        (by rw [negativeSucc]; omega)
  · obtain ⟨g, hg⟩ := ap Q v
    exact ⟨g, fun y hy => hg y fun h => hy (by simp [h, hQ])⟩
  · by_cases h : P ∈ D
    · simpa [h, hD P h] using (hp.1 P h).2
    · simpa [h, hD' P h] using hp.2 P h
  · rw [hT]
    refine (hm i).trans (congrArg _ (Finset.sum_congr rfl fun x hx => ?_))
    simp [hY, hD x hx]
  · refine hτ.trans (congrArg _ (Finset.sum_congr rfl fun x hx => ?_))
    simp [hY, hD x hx, hT]

end ArithmeticCore.ValuedFunctionFields.Conjugation
