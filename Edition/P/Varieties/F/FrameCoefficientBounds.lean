/- Reading edition
Derives the coefficient bound statement from directional inclusion, frame data, adjoined
height control and local derivation estimates.
-/

import P.Varieties.A.AnalyticInputPackage
import P.Varieties.H.HeightBoundsFromLocalEstimates

noncomputable section

open NumberField Height Real Module SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta.LocalHeightEstimates2 ArithmeticCore ProjectiveVarieties2.B

namespace ProjectiveVarieties2.D

open PlaceHeightEstimates in
theorem bounded_coefficients_of_frames : DirectionsIncluded → ImportedLogarithmicSpecialAck.Frames2 → AdjoinHeightControl → JacobianDeterminantCriterion → GenericHeightBoundHolds := by
  intro o hAux _ hFactAck E ι _ _ _ s p m x ψ τ f top ind hIsomId fr r₀
  classical
  obtain ⟨K, _, _, j, t, rfl, hj⟩ := sub2 τ
  obtain ⟨witness, d, δ, du, hd⟩ := base_proof o.latticeInput j t ind fun y => (hj _).2 ⟨y, rfl⟩
  obtain ⟨c, M₀, u, J, T, T₁, hCorrSelf, hIgnore, hBound, hBasic, hb⟩ := hFactAck E ι s p m x ψ _ f top ind hIsomId fr δ du
  choose u₀ hu using fun a i => (hj _).1 ((hBound a).2.2 i)
  have u1 : ∀ a i, u a i ≠ 0 := fun a => mapVector (fun b => δ b) (u a) ((hBound a).1.symm.trans_ne (hBound a).2.1)
  have on : ∀ a, j (one2 t a) = one2 (j ∘ t) a := Fin.cases (map_one j) fun _ => rfl
  have hOneNe : ∀ a, one2 (j ∘ t) a ≠ 0 := Fin.cases one_ne_zero ind.ne_zero
  let P : StatementData.Pair :=
    { K := K, M := p, x := one2 t, x_zero := rfl, x_ne := fun a e => hOneNe a (by rw [← on, e, map_zero]), coordinatesGenerateField := witness
      n := p, basisOfQDerivations := d, r := 1, g := fun _ => 1, deg := fun _ => 0
      homogeneous := fun _ => MvPolynomial.isHomogeneous_one _ _, proper := ⟨0, by simp⟩ }
  have hJEq : ∀ a, j (P.logJacobian2 (u₀ a)) = J a := fun a =>
    (base_scale_input j (fun b => d b) (fun b => δ b) hd (u₀ a)).trans (by simp only [hu]; exact (hBound a).1.symm)
  obtain ⟨G, hG⟩ := hAux P (Fin c) u₀ (fun a i e => u1 a i ((hu a i).symm.trans ((congrArg j e).trans (map_zero j))))
    (fun a e => (hBound a).2.1 ((hJEq a).symm.trans ((congrArg j e).trans (map_zero j)))) (1 / (2 * (m + 1))) (by positivity)
  choose C hC using fun n => hG n (Set.mem_univ n)
  have lo : ∀ y, IsAlgebraicOverAdjoin (j ∘ t) (j y) := fun y =>
    isAlgebraic_algebraMap (⟨j y, (hj _).2 ⟨y, rfl⟩⟩ : IntermediateField.adjoin ℚ (Set.range (j ∘ t)))
  obtain ⟨T₀, hRelMass, hIntLift, s1, s2, hThreeIter, hVanish, hAckScale, hDominates⟩ := exists_inv_closed_finset_superset (IsAlgebraicOverAdjoin (j ∘ t)) (fun _ h => IsAlgebraic.inv h) (a := one2 (j ∘ t)) (b := J)
    (c := u) (G := Finset.image (fun y : K => j y) G) hIgnore (fun a => on a ▸ lo _) (fun a => hJEq a ▸ lo _) (fun a i => hu a i ▸ lo _) hBasic
    fun y h => by
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 h
      exact lo z
  refine ⟨T₀, T₁, 2 * (m * ∑ n ∈ Finset.range (r₀ + 1), |C n| + r₀ * (m + 2) * (1 + log M₀)), hRelMass,
    fun F _ _ M B ev hr M0 hT0 ⟨φ, h⟩ good a₀ => ?_⟩
  have n0 : ∀ y ∈ T₀, y ≠ 0 → ev y ≠ 0 := fun y k => nz h (hT0 k) (hT0 (hIntLift y k))
  have hTSubset : (T : Set E) ⊆ B := fun y k => hT0 (s1 k)
  obtain ⟨a, b, tt, S, ht, hS, k⟩ := model_integral_pos (m := m) (τ := fun a => ev (one2 (j ∘ t) a)) (u := fun a i => ev (u a i))
    (J := fun a => ev (J a)) M0 hCorrSelf (n0 f hThreeIter hIsomId) (fun a => n0 _ (hVanish a) (hOneNe a)) (fun a => n0 _ (hAckScale a) (hBound a).2.1)
    (fun a i => n0 _ (hDominates a i) (u1 a i)) (fun w => (hb B F ev w.1 hTSubset ⟨φ, h⟩).1
      fun q => (w.map_ratCast q).trans (by rw [← Rat.norm_cast_real, Real.norm_eq_abs]))
    (fun w => ((hb B F ev w.1 hTSubset ⟨φ, h⟩).2 w.add_le).1) fun w hWidthBound hw2 => by
      obtain ⟨B', hEvalPair, h', hCoeffDeriv, hAlgCoord, hOneLeY, y2⟩ := good w hWidthBound
      have q := ((hb B' F hEvalPair w.1 (fun y k => (hAlgCoord y (s1 k)).1) h').2 w.add_le).2 hCoeffDeriv hw2 hOneLeY y2
      simp only [(hAlgCoord _ hThreeIter).2, fun a => (hAlgCoord _ (hVanish a)).2, fun a => (hAlgCoord _ (hAckScale a)).2, fun a i => (hAlgCoord _ (hDominates a i)).2] at q
      exact q
  obtain ⟨A, χ, hA, hq, hχ⟩ := exists_subring_hom_extending_eval h j
  let z : V.RationalPoint2 K F := ⟨A, χ⟩
  have hValEv : ∀ (y : K) {y' : E}, j y = y' → y' ∈ T₀ → z.val y = ev y' := fun y y' e k => by
    subst e
    exact (dif_pos (hA y (hT0 k))).trans (hχ ⟨y, hA y (hT0 k)⟩)
  have main : V.placeLogSum (fun β => z.val (P.logJacobian2 (u₀ β))) (fun β i => z.val (u₀ β i)) a b ≤
      1 / (2 * (m + 1)) * logHeight (fun i => z.val (one2 t i)) + C (finrank ℚ F) * (1 + log |(discr F : ℝ)|) :=
    hC _ F rfl z (fun g k => hA g (hT0 (s2 (Finset.mem_image_of_mem _ k)))) hq a b
  rw [funext fun β => hValEv _ (hJEq β) (hAckScale β), funext₂ fun β i => hValEv _ (hu β i) (hDominates β i), funext fun i => hValEv _ (on i) (hVanish i)] at main
  have fs : ∑ w : InfinitePlace F, w.mult * log (w (ev (J (a w)))) + ∑ w ∈ S, (log (w (ev (J (b w)))) - tt w) ≤
      V.placeLogSum (fun β => ev (J β)) (fun β i => ev (u β i)) a b := by
    rw [V.placeLogSum, finsum_eq_sum_of_support_subset (s := S) _ fun w q => by
      by_contra r
      refine q ?_
      have r2 : w (ev (J (b w))) = 1 := (hS w r (b w)).1
      have hEvU : ∀ i, w (ev (u (b w) i)) = 1 := (hS w r (b w)).2
      simp only [r2, hEvU, log_one, ne_eq, not_true, exists_false, if_false, sub_zero]]
    refine add_le_add le_rfl (Finset.sum_le_sum fun w _ => sub_le_sub_left ?_ _)
    split_ifs with q
    · obtain e | ⟨-, e⟩ := ht w
      · exact e.ge
      · exact q.elim fun i n => (n (e i)).elim
    · obtain e | ⟨e, -⟩ := ht w
      · exact e ▸ log_prime_norm_nonneg w
      · exact e.ge
  exact (coord2 (τ := fun a => ev (one2 (j ∘ t) a)) ((h 1).trans (map_one φ)) a₀.succ).trans
    (PlaceHeightEstimates.discriminant_estimates_le_bound k (fs.trans main) (Finset.single_le_sum (f := fun n => |C n|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hr))) (logHeight_nonneg _) (Nat.cast_le.2 hr) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (log_abs_discr_nonneg55 F) (log_natCast_nonneg _) (log_natCast_nonneg _))

end ProjectiveVarieties2.D
