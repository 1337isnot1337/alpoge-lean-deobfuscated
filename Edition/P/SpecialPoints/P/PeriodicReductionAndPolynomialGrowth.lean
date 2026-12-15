/- Reading edition
Defines a subalgebra of functions bounded by powers of a weight and reduces periodic
arguments to bounded real parts while preserving imaginary parts.
-/

import P.SpecialPoints.P.PeriodPointMatricesAndAnalyticDescent
import P.SpecialPoints.A.AnalyticDiscNormComparisons

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.HeightSizeComparisons.AnalyticDiscComparisons
open PureShimura2 PureShimura2.FinitenessEstimates.encodedChartWitness Matrix Complex Metric Function
open PureShimura2.N (isAutomorphismMatrix movesTo)
open PureShimura2.N.ComplexStructureProjections (BoundedEntries HasPolynomialCoordinates analyticAtSubalgebra left_auxiliary_condition_proof)

def FiniteGrowthAlgebra {X : Type} (S : Set X) (b : X → ℝ) (h : ∀ z ∈ S, 2 ≤ b z) : Subalgebra ℂ (X → ℂ) where
  carrier := {f | ∃ k : ℕ, ∀ z ∈ S, ‖f z‖ ≤ b z ^ k}
  mul_mem' := fun ⟨k, a⟩ ⟨l, c⟩ => ⟨k + l, fun z u => (norm_mul _ _).trans_le
    ((mul_le_mul (a z u) (c z u) (norm_nonneg _) ((norm_nonneg _).trans (a z u))).trans_eq (pow_add _ _ _).symm)⟩
  add_mem' := fun ⟨k, a⟩ ⟨l, c⟩ => ⟨k + l + 1, fun z u =>
    have p := one_le_two.trans (h z u)
    (norm_add_le _ _).trans ((add_le_add ((a z u).trans (pow_le_pow_right₀ p le_self_add)) ((c z u).trans
      (pow_le_pow_right₀ p le_add_self))).trans ((mul_two _).ge.trans ((mul_le_mul_of_nonneg_left (h z u)
        (pow_nonneg (zero_le_one.trans p) _)).trans_eq (pow_succ _ _).symm)))⟩
  algebraMap_mem' t := (pow_unbounded_of_one_lt ‖t‖ one_lt_two).imp fun k a z u => a.le.trans (pow_le_pow_left₀ zero_le_two (h z u) k)
theorem reduce2 {a : ℕ} {Y : Type} [Zero Y] {m : V a → Y} (p : ∀ z ∈ shiftedUpperHalfSpace (3 / 4) a, ∀ j, m (z + Pi.single j 1) = m z) {z} (u : z ∈ shiftedUpperHalfSpace (3 / 4) a) :
    ∃ z' : V a, (∀ j, (z' j).im = (z j).im ∧ |(z' j).re| ≤ 1) ∧ m z' = m z := by
  have hPeriodic : ∀ j, Periodic ((shiftedUpperHalfSpace (3 / 4) a).indicator m) (Pi.single j 1) := fun j z => by
    have e : z + Pi.single j 1 ∈ shiftedUpperHalfSpace (3 / 4) a ↔ z ∈ shiftedUpperHalfSpace (3 / 4) a := forall_congr' fun l => by
      rw [Pi.add_apply, Pi.single_apply]; split_ifs <;> simp
    by_cases h : z ∈ shiftedUpperHalfSpace (3 / 4) a
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (e.2 h), p z h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt e.1 h)]
  have hSumPeriodic := Finset.sum_induction (s := Finset.univ) (fun j => (-round (z j).re) • (Pi.single j 1 : V a)) (Periodic _)
    (fun _ _ => Periodic.add_period) (periodic_with_period_zero _) (fun j _ => (hPeriodic j).zsmul _) z
  rw [show z + _ = fun j => z j - round (z j).re from funext fun j => by simp [Finset.sum_apply, Pi.single_apply, sub_eq_add_neg],
    Set.indicator_of_mem u, Set.indicator_of_mem (show _ ∈ shiftedUpperHalfSpace (3 / 4) a from fun j => by simpa using u j)] at hSumPeriodic
  exact ⟨_, fun j => ⟨by simp, by simpa using (abs_sub_round (z j).re).trans (by norm_num : (1 / 2 : ℝ) ≤ 1)⟩, hSumPeriodic⟩

theorem growth_consequence_of_point_hypotheses (H : PointCountHypotheses) : PositiveMonodromyDecomposition := by
  intro D M R R' a q y T N G G' S₀ S₁ mainCondition remaining_condition b nil eT hSpecCond fl
  have c0 : ∀ j, ad D.L ℂ (permutationTags (countable_algebraicClosure_rat (N j))) = (Rat.castHom ℂ).mapMatrix (ad D.L ℚ (N j)) := fun j =>
    (congrArg (ad D.L ℂ) (funext fun _ => ofReal_ratCast _)).trans (negStep.ad_map_ringHom D.L (Rat.castHom ℂ) (N j)).symm
  have hTripleAdZero : ∀ u v w, ad D.L ℂ (coordVal N u) * ad D.L ℂ (coordVal N v) * ad D.L ℂ (coordVal N w) = 0 := fun u v w => by
    simp only [coordVal, L.ad_sum, L.ad_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, c0, ← map_mul, (nil.2.2 _ _ _).2, map_zero,
      smul_zero, Finset.sum_const_zero]
  have hSingleEq : ∀ j ζ, coordVal N (Pi.single j ζ) = ζ • permutationTags (countable_algebraicClosure_rat (N j)) := fun j ζ => by simp [coordVal, Pi.single_apply]
  have hAdCubeZero : ∀ Z u, permutationTags Z = coordVal N u → ad D.L ℝ Z ^ 3 = 0 := fun Z u e => Matrix.map_injective ofReal_injective
    (show ofRealHom.mapMatrix _ = ofRealHom.mapMatrix _ by
      rw [map_zero, map_pow, pow_three', show ofRealHom.mapMatrix _ = _ from (L.ad_complexify Z).symm, e, hTripleAdZero])
  obtain ⟨g, eg⟩ : ∃ g : V a → SquareMatrix D.n ℂ, ∀ u, D.e2 (coordVal N u) = g u := ⟨_, fun _ => rfl⟩
  have ga : ∀ u v X, g u * (g v * X) = g (u + v) * X := fun u v X => by
    rw [← eg, ← eg, ← eg, ← mul_assoc, ← e2_add_of_commute_mixed_cubic_zero ?_ (hTripleAdZero _ _ _) (hTripleAdZero _ _ _)]
    · simp only [coordVal, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    simp only [coordVal, L.ad_sum, L.ad_smul, c0]
    exact Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ((Commute.map (sub_eq_zero.1 ((L.ad_bracket_eq_commutator _ _).symm.trans
      ((congrArg _ (nil.2.2 i j i).1).trans L.ad_zero))) _).smul_left _).smul_right _
  have hgZero : g 0 = 1 := by rw [← eg, ← e2_zero (D := D)]; simp [coordVal]
  have idealUnit : ∀ u, isAutomorphismMatrix D (g u) := fun u => eg u ▸ (H.idealUnit D).1 _ ((pow_three' _).trans (hTripleAdZero _ _ _))
  have hAlgClosure : ∀ 𝓡 : Subalgebra ℂ (V a → ℂ), (∀ j, (· j) ∈ 𝓡) → (∀ i k, (G · i k) ∈ 𝓡) → ∀ u, BoundedEntries 𝓡 fun z => g u * (g (-z) * (G z * S₁)) :=
    fun 𝓡 h h' u => (BoundedEntries.const _).mul (BoundedEntries.mul (by simp only [← eg]; exact (HasPolynomialCoordinates.padded_tensor_map_iff (HasPolynomialCoordinates.neg2 h) _).e2)
      fun i k => left_auxiliary_condition_proof (h' i) fun l => 𝓡.algebraMap_mem (S₁ l k))
  obtain ⟨m, m1, hmSpec, hmBound⟩ : ∃ m : V a → SquareMatrix D.n ℂ, (∀ z ∈ shiftedUpperHalfSpace (3 / 4) a, ∀ j, m (z + Pi.single j 1) = m z) ∧ (∀ z ∈ shiftedUpperHalfSpace (3 / 4) a,
      (∀ u, BoundedEntries (analyticAtSubalgebra z) fun z => g u * m z) ∧ m z * D.bracket2 D.y₀ = m z ∧ SubFamily (g z * m z) (y z)) ∧ ∀ u, ∃ k : ℕ, ∀ z ∈ shiftedUpperHalfSpace (3 / 4) a,
        (∀ j, |(z j).re| ≤ 1) → ∀ i j, ‖(g u * m z) i j‖ ≤ Real.exp (1 + ∑ j, ((z j).im + 1)) ^ k := by
    refine ⟨fun z => g (-z) * (G z * S₁), fun z u j => ?_, fun z u => ⟨hAlgClosure _ (fun j => analyticAt_pi_iff.1 analyticAt_id j) fun i k =>
      (hSpecCond.hAnalytic2 i k).1 z u, by rw [mul_assoc, Matrix.mul_assoc, (fl z u).1], ?_⟩, fun u => ?_⟩
    · beta_reduce
      rw [((hSpecCond.remaining_condition z u).2 j).1, eT, ← one_smul ℂ (permutationTags _), ← hSingleEq, eg, Matrix.mul_assoc, ga, neg_add, neg_add_cancel_right]
    · have hy := remaining_condition.2.1 (show z ∈ shiftedUpperHalfSpace 1 a from fun j => lt_trans (by norm_num) (u j))
      choose c hc using fun j => ((fl z u).2.1 (D.bracket2 (y z) *ᵥ Pi.single j 1)).1 (by rw [mulVec_mulVec, EntrywiseAnalyticAt.P.digitCombo_idempotent hy])
      rw [ga, add_neg_cancel, hgZero, one_mul]
      exact ⟨hy, ext_iff_mulVec.2 fun v => (mulVec_mulVec _ _ _).symm.trans (((fl z u).2.1 _).2 ⟨v, rfl⟩), of fun i j => c j i,
        Matrix.ext fun i j => (congrFun (hc j) i).trans (by simp)⟩
    have s0 : ∀ z ∈ shiftedUpperHalfSpace (3 / 4) a, ∀ j ∈ Finset.univ, 0 ≤ (z j).im + 1 := fun z u j _ => by linarith [u j]
    have s1 : ∀ z ∈ {z ∈ shiftedUpperHalfSpace (3 / 4) a | ∀ j, |(z j).re| ≤ 1}, 2 ≤ Real.exp (1 + ∑ j, ((z j).im + 1)) := fun z u =>
      le_trans (by linarith [Finset.sum_nonneg (s0 z u.1)]) (Real.add_one_le_exp _)
    choose k hk using hAlgClosure (FiniteGrowthAlgebra _ _ s1) (fun j => ⟨1, fun z u => (norm_le_abs_re_add_abs_im _).trans (le_trans (by
      have := Finset.single_le_sum (s0 z u.1) (Finset.mem_univ j)
      linarith [u.2 j, show |(z j).im| ≤ 1 + ∑ j, ((z j).im + 1) from abs_le.2 ⟨by linarith [u.1 j], by linarith⟩])
        ((Real.add_one_le_exp _).trans_eq (pow_one _).symm))⟩) (fun i l => ⟨R' + R', fun z u => (hSpecCond.inducedMap z u.1 u.2 i l).1.trans (by
      rw [pow_add, Real.exp_nat_mul]
      exact mul_le_mul (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two (s1 z u) _))
        (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (le_add_of_nonneg_left zero_le_one)) _) (by positivity) (by positivity))⟩) u
    exact ⟨Finset.univ.sup (uncurry k), fun z v w i j => (hk i j z ⟨v, w⟩).trans (pow_le_pow_right₀ (one_le_two.trans (s1 z ⟨v, w⟩))
      (Finset.le_sup (f := uncurry k) (Finset.mem_univ (i, j))))⟩
  clear hAlgClosure fl hSpecCond eT G G' S₀ S₁
  have up : ∀ z ∈ shiftedUpperHalfSpace (3 / 4) a, ∀ j, ∀ ζ ∈ shiftedUpperHalfPlane2, update z j ζ ∈ shiftedUpperHalfSpace (3 / 4) a := fun z u j ζ v =>
    (forall_update_iff z fun _ w => -(3 / 4) < w.im).2 ⟨v, fun l _ => u l⟩
  have st : ∀ (S : Finset (Fin a)) j, j ∉ S → (∀ z ∈ shiftedUpperHalfSpace (3 / 4) a, ∃ x, SubFamily (g (S.piecewise 0 z) * m z) x) → ∀ z ∈ shiftedUpperHalfSpace (3 / 4) a,
      SlotIndex (countable_algebraicClosure_rat (N j)) ∧ ∃ β : ℂ → Vec2 D.n ℝ, Set.MapsTo β qParamDisc D.X ∧ AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) qParamDisc ∧
        ∀ ζ ∈ shiftedUpperHalfPlane2, SubFamily (g ((insert j S).piecewise 0 z) * m (update z j ζ)) (β (Periodic.qParam 1 ζ)) := fun S j n h z u => by
    obtain ⟨k, hk⟩ := hmBound ((insert j S).piecewise 0 z)
    refine analytic_descent_of_periodic_matrix H (hAdCubeZero _ _ ((one_smul ℂ _).symm.trans (hSingleEq j 1).symm)) (k := k)
      (C := Real.exp (2 + ∑ l ∈ Finset.univ \ {j}, ((z l).im + 1)) ^ k) (fun ζ v => ⟨fun i l => ?_, ?_,
        by rw [mul_assoc, (hmSpec _ (up z u j ζ v)).2.1], ?_⟩) fun ζ v i l => ?_
    · exact (AnalyticAt.differentiableAt ((hmSpec _ (up z u j ζ v)).1 _ i l)).comp ζ (hasDerivAt_update z j ζ).differentiableAt
    · rw [← m1 _ (up z u j ζ v) j, show update z j (ζ + 1) = update z j ζ + Pi.single j 1 from funext fun l => by
        by_cases c : l = j <;> simp [c]]
    · rw [← hSingleEq, eg, ga, show Pi.single j ζ + _ = S.piecewise 0 (update z j ζ) from funext fun l => by
        by_cases c : l = j <;> by_cases d : l ∈ S <;> simp [c, d, n]]
      exact h _ (up z u j ζ v)
    · have w := up z u j ζ (lt_trans (by norm_num) v)
      obtain ⟨z', e1, e2⟩ := reduce2 m1 w
      rw [← e2, Real.exp_nat_mul, ← mul_pow, ← Real.exp_add]
      refine (hk z' (fun l => (w l).trans_eq (e1 l).1.symm) (fun l => (e1 l).2) i l).trans_eq (congrArg (Real.exp · ^ k) ?_)
      simp only [(e1 _).1, apply_update (fun _ (w : ℂ) => w.im + 1), Finset.sum_update_of_mem (Finset.mem_univ j)]
      ring
  have cs : ∀ S : Finset (Fin a), ∀ z ∈ shiftedUpperHalfSpace (3 / 4) a, ∃ x, SubFamily (g (S.piecewise 0 z) * m z) x := fun S => S.induction_on
    (fun z u => ⟨y z, by rw [Finset.piecewise_empty]; exact (hmSpec z u).2.2⟩) fun j S n h z u => (st S j n h z u).2.elim fun β w =>
      ⟨_, by simpa only [update_eq_self] using w.2.2 _ (u j)⟩
  have al := fun j => st _ j (Finset.notMem_erase j Finset.univ) (cs _)
  have c1 := cs Finset.univ
  have hPiecewiseZero : ∀ (j : Fin a) (z : V a), (insert j (Finset.univ.erase j)).piecewise (0 : V a) z = (0 : V a) := fun j z => funext fun l =>
    Finset.piecewise_eq_of_mem _ _ _ (Finset.subset_insert_iff.2 subset_rfl (Finset.mem_univ l))
  simp only [hPiecewiseZero, Finset.piecewise_univ, hgZero, one_mul] at al c1
  choose! x hx using c1
  have h0 : ∀ z : V a, (∀ j, 0 ≤ (z j).im) → z ∈ shiftedUpperHalfSpace (3 / 4) a := fun z u j => lt_of_lt_of_le (by norm_num) (u j)
  refine ⟨fun j => (al j 0 (h0 0 fun _ => le_rfl)).1, fun z u => ?_⟩
  let s : V a := fun j => (z j).re
  have ch : ∀ S : Finset (Fin a), PureShimura2.H.Eqv D ((2 ^ R * 2 ^ R) ^ S.card) (x s) (x (S.piecewise z s)) := fun S => S.induction_on
    (by rw [Finset.piecewise_empty, Finset.card_empty, pow_zero]; exact eqv_refl3) fun j S n h => by
      have p : ∀ l, 0 ≤ (S.piecewise z s l).im := fun l => S.piecewise_cases (p := fun w : ℂ => 0 ≤ w.im) z s (u l).2 le_rfl
      obtain ⟨β, hScaledLe, hTagCapacity, hFirstCardLe⟩ := (al j _ (h0 _ p)).2
      have l : ball (0 : ℂ) 2 ⊆ qParamDisc := ball_subset_ball (le_trans (by linarith [Real.two_le_pi]) (Real.add_one_le_exp _))
      have k : ∀ ζ : ℂ, 0 ≤ ζ.im → x (update (S.piecewise z s) j ζ) = β (Periodic.qParam 1 ζ) ∧ ‖Periodic.qParam 1 ζ - 0‖ ≤ 2 / 2 := fun ζ v =>
        have w : ζ ∈ shiftedUpperHalfPlane2 := lt_of_lt_of_le (by norm_num) v
        ⟨(hFirstCardLe ζ w).eq H (hx _ (up _ (h0 _ p) j ζ w)), by simpa [Periodic.qParam] using (norm_q_param_le_iff_im_le (w := 0)).2 v⟩
      rw [Finset.card_insert_of_notMem n, pow_succ, Finset.piecewise_insert, (k _ (u j).2).1]
      refine eqv_trans2 (by positivity) (by positivity) h ?_
      rw [← update_eq_self j (S.piecewise z s), (k _ (p j)).1]
      exact eq_zero_of_zsmul_eq_zero mainCondition two_pos (hScaledLe.mono_left l) (hTagCapacity.mono l) (k _ (p j)).2 (k _ (u j).2).2
  have c2 := ch Finset.univ
  rw [Finset.piecewise_univ, Finset.card_univ, Fintype.card_fin] at c2
  have eZ : permutationTags (∑ j, (z j).re • countable_algebraicClosure_rat (N j)) = coordVal N s := funext fun i => by simp [coordVal, permutationTags, s, Finset.sum_apply]
  have t := fun w v => (hx w v).translateWitt (idealUnit s) (eg s ▸ eZ ▸ real_ceiling_bound H (hAdCubeZero _ _ eZ) (hx w v).1)
  have hNilpotent := eqv_automorphism_mulVec (L.exp_ad_preserves_domain D (∑ j, (z j).re • countable_algebraicClosure_rat (N j))).1 c2
  have us := h0 s fun _ => le_rfl
  have hEvalH := h0 z fun j => (u j).2
  rw [(hmSpec s us).2.2.eq H (t s us)] at hNilpotent
  have ln : Set.MapsTo (fun ζ : ℂ => ζ • s) (ball (1 / 2) 1) (shiftedUpperHalfSpace 1 a) := fun ζ v j => by
    have : |ζ.im| < 1 := by simpa using (abs_im_le_norm _).trans_lt (mem_ball_iff_norm.1 v)
    simpa [s] using neg_lt_of_abs_lt ((abs_mul ζ.im (z j).re).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _) this (u j).1))
  have hODE := eq_zero_of_zsmul_eq_zero mainCondition (β := fun ζ => y (ζ • s)) (t := 0) (t' := 1) one_pos (remaining_condition.2.1.comp ln) (fun ζ v =>
    (remaining_condition.2.2.1 _ (ln v)).comp (f := fun ζ : ℂ => ζ • s) (analyticAt_id.smul analyticAt_const)) (by norm_num) (by norm_num)
  rw [zero_smul, one_smul] at hODE
  have r : 4 ≤ R := le_trans (by norm_num) mainCondition.scaleChain.1
  have o : (1 : ℝ) ≤ 2 ^ R * 2 ^ R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ one_le_two)
  refine ⟨_, (t z hEvalH).1, (norm2 mainCondition.scaleChain.2 (by omega) (hmSpec 0 (h0 0 fun _ => le_rfl)).2.2.1 (t z hEvalH).1 b (one_le_mul_of_one_le_of_one_le o
    (one_le_pow₀ o)) (eqv_trans2 (by positivity) (by positivity) hODE hNilpotent)).trans (le_trans (mul_le_mul_of_nonneg_right ((pow_succ' _ _).ge.trans
      (pow_le_pow_right₀ o (Nat.succ_le_succ nil.1))) (by positivity)) (by exact_mod_cast discriminant_estimates_le_bound r)), (t z hEvalH).to (eg _ ▸ idealUnit _) ?_⟩
  rw [eg, ga, show _ + s = z from funext fun j => (add_comm _ _).trans ((congrArg _ (mul_comm _ _)).trans (re_add_im (z j)))]
  exact (hmSpec z hEvalH).2.2
end PureShimuraBounds2.HeightSizeComparisons.AnalyticDiscComparisons
