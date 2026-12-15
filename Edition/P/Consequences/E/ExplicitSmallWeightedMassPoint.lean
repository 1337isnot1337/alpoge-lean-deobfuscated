/- Reading edition
Combines local elliptic estimates, explicit height bounds and a fibre estimate to find a
point of small weighted mass in a sufficiently large set.
-/

module
public import P.Consequences.E.EllipticPointAvoidance
public import P.Consequences.E.EllipticDataHeightSum
public import P.Consequences.W.WeightedMassUpperBoundFromLocalData

@[expose] public section

noncomputable section
namespace ArithmeticResults.Integral
open NumberField Height Module Polynomial StatementData ArithmeticCore.V.Vojta ArithmeticResults.RelativeHeightBounds ArithmeticResults.Curves2

private theorem weighted_mass_le_of_linear_ineq {W H M K : ℝ} (hH : 0 ≤ H) (hM : 0 ≤ M) (hK : 1 ≤ K)
    (h : W - 1 ≤ (405 * H + 400 * W + 450) / (10 ^ 4 * K + 1) + M) : W ≤ H / K + 2 * M + 10 := by
  have hK0 : 0 < K := by linarith
  have hD : 0 < 10 ^ 4 * K + 1 := by positivity
  rw [div_add' _ _ _ hD.ne', le_div_iff₀ hD] at h
  set U := H / K with hU
  have hHEq : H = U * K := by rw [hU, div_mul_cancel₀ _ hK0.ne']
  have hUNonneg : 0 ≤ U := div_nonneg hH hK0.le
  rw [hHEq] at h
  have hpos : 0 < 10 ^ 4 * K - 399 := by linarith
  refine le_of_mul_le_mul_right ?_ hpos
  nlinarith [mul_nonneg hUNonneg (sub_nonneg.2 hK), mul_nonneg hM (sub_nonneg.2 hK)]

theorem explicit_small_mass_of_local_bounds : LocalBoundsImplyExplicitSmallMass := by
  intro hloc _ hHyp N Q err hFiberSum k F _ _ a b c T hQ hc hΔ hT hcard
  classical
  obtain ⟨g, hg⟩ : ∃ g : ℕ, g = 10 ^ 4 * (k + 1) := ⟨_, rfl⟩
  rw [← hg] at hQ hcard
  set T' : Set ((Unit ⊕ Fin 4 → F) × (Unit → Unit ⊕ Fin 4 → F)) :=
    (fun p : F × F => (curvePointValues a p.1 p.2, curveDerivationValues a p.1 p.2)) ''
      {p ∈ T | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 3 * p.1 ^ 2 + a ≠ 0 ∧ p.1 + 1 ≠ 0 ∧ p.2 + 1 ≠ 0} with hT'
  have hTPrimeAux : ∀ q ∈ T', IsRegularPointWithTangentBasis curveAuxPolynomials (curveParamValues a b c) q.1 q.2 := by
    rintro _ ⟨p, ⟨hpT, -, hy, -⟩, rfl⟩
    exact curve_aux_system_holds c (hT p hpT).1 hy
  have hTPrimeProp : HasDenseRange (N g) T' := by
    intro H hH hHAux
    obtain ⟨P, hP0, hPdeg, hPEval⟩ := exists_univariate_eval_eq H hH
    have hle : ((2 * P.natDegree + 20 : ℕ) : ℕ∞) ≤ ((2 * N g + 20 : ℕ) : ℕ∞) := by
      exact_mod_cast (by omega : 2 * P.natDegree + 20 ≤ 2 * N g + 20)
    obtain ⟨p, hpT, hPp, hx, hy, hdy, hx1, hy1⟩ :=
      exists_elliptic_point_avoiding_roots hP0 (fun p hp => (hT p hp).1) (hle.trans_lt hcard)
    refine ⟨_, ⟨p, ⟨hpT, hx, hy, hdy, hx1, hy1⟩, rfl⟩, ?_⟩
    have hcomp : curvePointValues a p.1 p.2 ∘ Sum.inl = fun _ => p.1 := rfl
    rw [hcomp, ← hPEval]
    exact hPp
  have hCardLe : Fintype.card (Fin 5 ⊕ Unit ⊕ Fin 4) ≤ g := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, hg]
    omega
  obtain ⟨q, hqMem, hUpper⟩ := hFiberSum g (Fin 5) Unit (Fin 4) curveAuxPolynomials hCardLe
    (curveAuxPolynomials_bounded (by omega)) F hQ (curveParamValues a b c) T' hTPrimeAux hTPrimeProp
  obtain ⟨p, ⟨hpT, hx, hy, hdy, hx1, hy1⟩, rfl⟩ := hqMem
  refine ⟨p, hpT, ?_⟩
  have hTpFst := (hT p hpT).1
  have hMassBound := weightedMass_sub_one_le_of_bound hloc hc hΔ hTpFst hx hy hdy hx1 hy1
    (fun w hArchBounds hWeightLeFour ha hb hD => (hT p hpT).2 w hArchBounds hWeightLeFour ha hb hD) hUpper
  have hFinrankGeOne : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.mpr Module.finrank_pos
  have hFinrankPos : (0 : ℝ) < finrank ℚ F := by linarith
  have hl : ∀ z : F, logHeight₁ z = finrank ℚ F * ht z := fun z => by
    rw [ht, mul_div_cancel₀ _ hFinrankPos.ne']
  have hnn : ∀ z : F, 0 ≤ ht z := fun z => div_nonneg (zero_le_logHeight₁ z) hFinrankPos.le
  have hsum := elliptic_data_height_sum_le a b c p.1 p.2
  have hxy := (hHyp F a b p.1 p.2 hTpFst hΔ).1
  simp only [hl, ← Finset.mul_sum] at hMassBound
  set S := ∑ j, ht (curveParamValues a b c j) + ∑ l, ht (curvePointValues a p.1 p.2 l) with hS
  set e := err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) with he
  set M := max 0 e with hM
  have hMNonneg : 0 ≤ M := le_max_left _ _
  have hed : e / finrank ℚ F ≤ M := (div_le_div_of_nonneg_right (le_max_right 0 e) hFinrankPos.le).trans
    (div_le_self hMNonneg hFinrankGeOne)
  have hE : (1 / ((g : ℝ) + 1) * (finrank ℚ F * ∑ j, ht (curveParamValues a b c j) +
      finrank ℚ F * ∑ l, ht (curvePointValues a p.1 p.2 l)) + e) / finrank ℚ F = S / ((g : ℝ) + 1) + e / finrank ℚ F := by
    rw [hS]
    field_simp
  rw [hE] at hMassBound
  have hGSuccEq : (g : ℝ) + 1 = 10 ^ 4 * ((k : ℝ) + 1) + 1 := by
    rw [hg]
    push_cast
    ring
  have hSBound : S ≤ 405 * (ht a + ht b + ht c) + 400 * weightedPointHeight2 a b p.1 + 450 := by
    nlinarith [hnn a, hnn b, hnn c, hnn p.1, hnn p.2]
  have hGSuccPos : 0 < (g : ℝ) + 1 := by positivity
  have hMassSubOne : weightedPointHeight2 a b p.1 - 1 ≤
      (405 * (ht a + ht b + ht c) + 400 * weightedPointHeight2 a b p.1 + 450) / (10 ^ 4 * ((k : ℝ) + 1) + 1) + M := by
    rw [← hGSuccEq]
    calc weightedPointHeight2 a b p.1 - 1 ≤ S / ((g : ℝ) + 1) + e / finrank ℚ F := hMassBound
      _ ≤ _ := add_le_add (div_le_div_of_nonneg_right hSBound hGSuccPos.le) hed
  have hfin := weighted_mass_le_of_linear_ineq (add_nonneg (add_nonneg (hnn a) (hnn b)) (hnn c)) hMNonneg
    (by have := k.cast_nonneg (α := ℝ); linarith) hMassSubOne
  rwa [hM, he, hg] at hfin

end ArithmeticResults.Integral
