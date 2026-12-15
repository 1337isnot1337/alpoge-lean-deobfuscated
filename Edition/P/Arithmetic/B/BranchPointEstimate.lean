/- Reading edition
Proves an estimate at points outside the branch locus by using the branch membership
characterization together with curve and coefficient hypotheses.
-/

import P.Arithmetic.R.ResidueReductionCalculus

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open scoped Classical NNReal

theorem branch_point_estimate : LocalExpansionReductionStep := by
  intro cl hShiftMixed hPhaseFinite co hProgression L Ω F _ _ _ _ _ _ t ht hg X b S M hM x hx
  have op := S.not_mem_branches_iff.1 hx
  have hOverIff : ∀ y, M.Over y (M.sp x) ↔ M.sp y = M.sp x := fun y => by simp [GaussianRayAgreement.Over, op]
  obtain ⟨c1, c2, hCoordSpec, -⟩ := hShiftMixed.coord L Ω F t ht X b S M hM.pre (M.sp x)
  obtain ⟨mid, hJointEqOne⟩ := c1 x (M.over_sp x)
  change x.order3 (centeredParameter2 M x) = 1 at hJointEqOne
  have small : M.v (M.sp x).1 (algebraMap Ω F (x.val (M.par (M.sp x)))) < 1 := by rw [hM.ext]; exact mid.1
  have hValOne : M.v (M.sp x).1 (centeredParameter2 M x) = 1 := by rw [centeredParameter2, Valuation.map_sub_eq_of_lt_left _ (hCoordSpec ▸ small), hCoordSpec]
  have hRedEq : M.red (M.sp x).1 (centeredParameter2 M x) = reducedParameter M (M.sp x) := by
    rw [centeredParameter2, hM.toIsReductionModel.red_sub hCoordSpec.le small.le, (hM.regularMem _ _ small.le).2 small, sub_zero, reducedParameter]
  have hDerivEq : X.D (centeredParameter2 M x) = X.D (M.par (M.sp x)) := by simp [centeredParameter2]
  have z0 : centeredParameter2 M x ≠ 0 := fun h => by simp [h] at hValOne
  have hOtherZero : ∀ y ≠ x, M.sp y = M.sp x → y.order3 (centeredParameter2 M x) = 0 := fun y hy e => by
    have r := (hM.par (M.sp x)).1.1 y ((hOverIff y).2 e)
    have rc := y.ordGe_zero_algebraMap cl.valZero (x.val (M.par (M.sp x)))
    refine (y.val_ne_zero_iff2 cl z0 (y.bounded_sub8 cl.existence3 cl.dualSpan r rc)).1 ?_
    rw [centeredParameter2, y.val_sub18 cl r rc, y.valuation_algebraMap_eq_one3 cl.existence3 cl.dualSpan cl.valZero cl.valMul, sub_ne_zero]
    exact fun h => hy ((c2 _ mid).unique ⟨(hOverIff y).2 e, h⟩ ⟨M.over_sp x, rfl⟩)
  have mem : ∀ (j : ℤ) h, M.v (M.sp x).1 h ≤ 1 → x.OrderAtLeast3 (-j) h → (∀ y ≠ x, M.sp y = M.sp x → y.OrderAtLeast3 0 h) →
      centeredParameter2 M x ^ j * h ∈ M.CoordPolynomial (M.sp x) := fun j h h1 h2 h3 => by
    have : M.v (M.sp x).1 (centeredParameter2 M x ^ j * h) ≤ 1 := by simpa [hValOne] using h1
    refine ⟨fun y hy => ?_, this, by rwa [op]⟩
    by_cases e : y = x
    · subst e
      simpa using y.bounded_mul67 cl.existence3 (n := j) (Or.inr (by rw [y.order_zpow2 cl.existence3 z0, hJointEqOne, mul_one])) h2
    · simpa using y.bounded_mul67 cl.existence3 (n := 0) (a := centeredParameter2 M x ^ j)
        (Or.inr (by rw [y.order_zpow2 cl.existence3 z0, hOtherZero y e ((hOverIff y).1 hy), mul_zero])) (h3 y e ((hOverIff y).1 hy))
  have hRedPowMul : ∀ (j : ℤ) h, M.v (M.sp x).1 h ≤ 1 →
      M.red (M.sp x).1 (centeredParameter2 M x ^ j * h) = reducedParameter M (M.sp x) ^ j * M.red (M.sp x).1 h := fun j h h1 => by
    rw [hM.addLe _ _ _ (by simp [hValOne]) h1, hM.toIsReductionModel.red_zpow hValOne, hRedEq]
  obtain ⟨a1, -, a3, hTraceLower, hTraceUpper, -, a7, -⟩ := co Ω F X x _ hJointEqOne
  obtain ⟨hScaledLe, -, hIndexCardLe, hCostLeSize, hSizeLePow, -, hSecondBound, -⟩ := co L _ (S.X _) (M.sp x).2 (reducedParameter M (M.sp x)) (hM.par _).2.1
  have nat : ∀ m : ℕ, ∀ h ∈ M.CoordPolynomial (M.sp x),
      LocalCondition2 b.1 (x.laurentCoeff (centeredParameter2 M x) m h) ((M.sp x).2.laurentCoeff (reducedParameter M (M.sp x)) m (M.red (M.sp x).1 h)) := by
    intro m
    induction m with
    | zero =>
      intro h hh
      rw [Nat.cast_zero, ← a7 h (hh.1 x (M.over_sp x)), ← hSecondBound _ (hM.value _ h hh).1]
      exact (hM.value _ h hh).2 x (M.over_sp x)
    | succ m ih =>
      intro h hh
      have hNegMatch : LocalCondition2 b.1 (-x.val h) (-(M.sp x).2.val (M.red (M.sp x).1 h)) := by
        simpa using (reduces_to_intCast 0).sub2 ((hM.value _ h hh).2 x (M.over_sp x))
      have hValLeOne : M.v (M.sp x).1 (algebraMap Ω F (-x.val h)) ≤ 1 := by rw [hM.ext]; exact hNegMatch.le
      have v1 := (M.v (M.sp x).1).map_add_le hh.2.1 hValLeOne
      have := ih _ (mem (-1) _ v1 (by simpa [sub_eq_add_neg] using x.sub_val_upperTail_one cl (hh.1 x (M.over_sp x)))
        fun y _ e => cl.dualSpan Ω F y _ _ _ (hh.1 y ((hOverIff y).2 e)) (y.ordGe_zero_algebraMap cl.valZero _))
      rw [hRedPowMul _ _ v1, hM.mulLe _ _ _ hh.2.1 hValLeOne, hM.toIsReductionModel.reduce_algebraMap_of_close (b.valuation_algebra_map_le_one12 _) hNegMatch, a3, hIndexCardLe, a1, hScaledLe,
        hTraceLower, hCostLeSize, if_neg (by omega), if_neg (by omega), add_zero, add_zero] at this
      simpa using this
  have all : ∀ h, M.v (M.sp x).1 h ≤ 1 → (∀ y ≠ x, M.sp y = M.sp x → y.OrderAtLeast3 0 h) → ∀ i,
      LocalCondition2 b.1 (x.laurentCoeff (centeredParameter2 M x) i h) ((M.sp x).2.laurentCoeff (reducedParameter M (M.sp x)) i (M.red (M.sp x).1 h)) := by
    intro h h1 h2 i
    have := nat (i.natAbs + (x.order3 h).natAbs) _ (mem (i.natAbs + (x.order3 h).natAbs - i) h h1 (Or.inr (by omega)) h2)
    rw [hRedPowMul _ _ h1, a3, hIndexCardLe] at this
    simpa using this
  refine ⟨hJointEqOne, hDerivEq, hValOne, hRedEq, all, fun n q hq hr i => ?_⟩
  obtain ⟨e1, e2⟩ := (hProgression L Ω F t ht hg X b S M hM).2.2.2.2.2.2.1 (M.sp x) n q
  rw [reducedPolarCoeff, differentialCoeff, differentialCoeff, hDerivEq, ← e2 hq]
  refine all _ (e1 ▸ hq) (fun y hy e => ?_) i
  have := ((co Ω F X y _ (c1 y ((hOverIff y).2 e)).2).2.2.2.2.2.2.2.2.1 n 0 q).1 (by simpa using hr y hy e)
  simpa using this

end ArithmeticCore.ValuedFunctionFields.Conjugation
