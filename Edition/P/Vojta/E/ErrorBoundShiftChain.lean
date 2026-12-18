/- Reading edition
Combines splitting data and smallness estimates with a shift chain growth condition for
the first error bound to deduce the target error estimate statement.
-/

import P.SurfaceInequalities.B.BmyEffectiveInputStatements
import P.SurfaceInequalities.R.RectangleRepresentationTransfer

noncomputable section

namespace ArithmeticCore.Vojta

open BogomolovMiyaokaYauTheory BogomolovMiyaokaYauTheory.TangentFrame Module NumberField Coordinates4 MvPolynomial

open SplitRectangleBound in
theorem error_bound_statement_holds : GaloisFrameReduction := by
  rintro hClosure ⟨c₁, t1, hSplit⟩ ⟨c₀, hThreeBall, hE⟩
  have hShiftChain : ShiftChainCondition fun p : ℕ × ℕ × ℕ × RealWithInverse => ofReal2 (p.2.2.2.val / (p.2.1 * c₁ (p.1, p.2.1) + 1)) :=
    ShiftChainCondition.bounded_mk_div (by fun_prop) (by fun_prop) fun p => le_add_of_nonneg_left (by positivity)
  refine ⟨fun p => c₀ (c₁ (p.1, p.2.1), p.2.1, p.2.2.1, ofReal2 (p.2.2.2.val / (p.2.1 * c₁ (p.1, p.2.1) + 1))),
    hThreeBall.comp (ShiftChainCondition.pair2 (by fun_prop) (ShiftChainCondition.pair2 (by fun_prop) (ShiftChainCondition.pair2 (by fun_prop) hShiftChain))),
    fun d s A ε hε a₀ hA => ?_⟩
  obtain ⟨D, hDProp, hD⟩ := hSplit d s
  have hε' : 0 < ε / (s * D + 1) := by positivity
  obtain ⟨Z, hZProp, hZc, hInterp⟩ := hE D s A (ε / (s * D + 1)) hε' a₀ hA
  refine ⟨Z, hZProp, by subst hDProp; exact hZc, fun F _ _ _ hF b hb => ?_⟩
  obtain ⟨E, _, _, _, hConditions, hFE, hUpPreimage, hγ⟩ := hD F hF b hb
  choose b' hb' using hUpPreimage
  obtain rfl : b = fun i => up (b' i) := funext fun i => (hb' i).symm
  have hinj : Function.Injective b' := fun i j h => hb.inj (by simp [h])
  have hbNeZero : ∀ i, b' i ≠ 0 := fun i h => hb.ne i (by simp [h])
  obtain ⟨r, u, ⟨hDerivSumZero, hExistsOrIndep⟩, hExpandEq, hQuadLower, hCardBounds⟩ := hInterp E b' hConditions hinj hbNeZero
  have hHeightNonneg : 0 ≤ ht (fun i => up (b' i)) :=
    (hClosure.part.1 (Fin s) (Fin s) _ _ fun j => Or.inr (Or.inr ⟨j, rfl⟩)).1
  have hsum : (∑ i, Height.logHeight₁ (b' i)) ≤ s * (D * ht (fun i => up (b' i))) := by
    calc (∑ i, Height.logHeight₁ (b' i)) ≤ ∑ _i : Fin s, (D * ht (fun i => up (b' i))) := by
          refine Finset.sum_le_sum fun i _ => (hClosure.part.2 E (Fin s) b' i).trans ?_
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hConditions) hHeightNonneg
      _ = s * (D * ht (fun i => up (b' i))) := by simp
  have hη : ε / (s * D + 1) * (∑ i, Height.logHeight₁ (b' i) + 1) ≤ ε * (ht (fun i => up (b' i)) + 1) := by
    have hs : (0 : ℝ) ≤ s * D := by positivity
    have key : (∑ i, Height.logHeight₁ (b' i)) + 1 ≤ (s * D + 1) * (ht (fun i => up (b' i)) + 1) := by
      nlinarith
    calc ε / (s * D + 1) * (∑ i, Height.logHeight₁ (b' i) + 1)
        ≤ ε / (s * D + 1) * ((s * D + 1) * (ht (fun i => up (b' i)) + 1)) := by gcongr
      _ = ε * (ht (fun i => up (b' i)) + 1) := by field_simp
  refine ⟨r, fun a i => up (u a i), ⟨fun a p hp h0 => ?_, fun n hn T => ?_⟩,
    ⟨fun γ i j hij a => ?_, fun σ => ?_, fun v hv p hp hvp => ?_⟩⟩
  · have hAevalZero : aeval b' p = 0 := (algebraMap E Qbar).injective (by rw [map_zero, ← h0]; exact (aeval_up b' p).symm)
    have := hDerivSumZero a p hp hAevalZero
    have hg : ∀ i, evalPartialDeriv2 (fun i => up (b' i)) p i = up (evalPartialDeriv2 b' p i) := fun i => aeval_up b' (pderiv i p)
    calc ∑ i, up (u a i) * evalPartialDeriv2 (fun i => up (b' i)) p i = ∑ i, up (u a i * evalPartialDeriv2 b' p i) := by
          simp only [hg, map_mul]
      _ = up (∑ i, u a i * evalPartialDeriv2 b' p i) := (map_sum _ _ _).symm
      _ = 0 := by rw [this]; exact map_zero (algebraMap E Qbar)
  · rcases hExistsOrIndep n hn T with ⟨q, hq, h⟩ | h
    · refine Or.inl ⟨q, hq, ?_⟩
      have := aeval_up (b' ∘ T) q
      rw [h] at this
      exact this.trans (map_zero (algebraMap E Qbar))
    · right
      simpa [Function.comp_def] using (linearIndependent_algebraMap_comp_iff (S := Qbar)).2 h
  · obtain ⟨φ, hφ⟩ := hγ γ
    have hij' : φ (b' i) = b' j := (algebraMap E Qbar).injective ((hφ (b' i)).trans hij)
    show γ (up (u a i)) = up (u a j)
    rw [← hExpandEq φ i j hij' a]
    exact (hφ (u a i)).symm
  · intro a
    have hw := hQuadLower (InfinitePlace.mk (σ.comp (algebraMap E Qbar))) a
    refine ⟨fun i => ?_, fun π => ?_⟩
    · have h1 := hw.1 i
      rw [InfinitePlace.apply] at h1
      calc ‖σ (up (u a i) / up (b' i))‖ = ‖(σ.comp (algebraMap E Qbar)) (u a i / b' i)‖ := by simp
        _ ≤ _ := h1
        _ ≤ _ := Real.exp_le_exp.2 hη
    · have h1 := hw.2 π
      rw [InfinitePlace.apply] at h1
      calc ‖σ (dividedDifference4 (fun i => up (b' i)) (fun i => up (u a i)) π)‖
          = ‖(σ.comp (algebraMap E Qbar)) (dividedDifference4 b' (u a) π)‖ := by rw [affineLineGrading_up]; rfl
        _ ≤ _ := h1
        _ ≤ _ := Real.exp_le_exp.2 hη
  · obtain ⟨l, -, t, ht, htv⟩ := hClosure.restrict E v hv ⟨p, hp.ne_zero, hvp⟩
    have hNormLt : l (p : E) < 1 := by
      have := (apply_up_le_and_lt_iff ht htv (p : E) 1).2
      simp only [map_natCast, map_one] at this
      exact this.1 hvp
    exact rectangleRepresentation_up ht htv b' u p (hCardBounds l p hp hNormLt)

end ArithmeticCore.Vojta
