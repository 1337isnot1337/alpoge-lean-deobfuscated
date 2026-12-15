/- Reading edition
Combines rounded vector size estimates, coordinate error lower bounds and integer relation
estimates with auxiliary hypotheses to derive a simultaneous approximation bound.
-/

module
public import P.Roth.S.SimultaneousApproximationStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

theorem approximation_bound_of_rounding {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : IntegerSubspaceGapWith A) (hF : ApproximationFormProductStatement)
    (hRoundedSup : RoundedVectorSupNormBound) (hRoundingLower : RoundingDistanceLowerBound) (hR : OrthogonalRelationLogBound) (hB : FormHeightAndSupNormLowerBounds) : SimultaneousProductBounds (simultaneousApproximationConstant A) := by
  intro n d t F _ _ hd σ α hind q hq
  obtain ⟨hα0, hHeightBound⟩ := hB.1 F n α
  have hOneLeHeight : 1 ≤ formHeightWithDiscriminant α := by linarith
  have hAbsOneLe : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
  have hqAbsPos : (0 : ℝ) < |(q : ℝ)| := by linarith
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have he1 : 1 / ((t : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ t := Nat.cast_nonneg t; linarith
  have hDistNonneg : ∀ i, 0 ≤ distanceToNearestInteger ((q : ℝ) * σ (α i)) := fun i => abs_nonneg _
  have hDistProdNonneg : 0 ≤ ∏ i, distanceToNearestInteger ((q : ℝ) * σ (α i)) := Finset.prod_nonneg fun i _ => hDistNonneg i
  have hOneLeQPow : 1 ≤ |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) := Real.one_le_rpow hAbsOneLe (by positivity)
  have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hANonneg : (0 : ℝ) ≤ A (n + 1) (n + 1) d (2 * t + 1) := Nat.cast_nonneg _
  have hcast : (simultaneousApproximationConstant A n d t : ℝ) = (1 + d) + n * d * (3 + d + (((n : ℝ) + 1) +
      A (n + 1) (n + 1) d (2 * t + 1) + d * (n + 2 + A (n + 1) (n + 1) d (2 * t + 1)))) := by
    simp only [simultaneousApproximationConstant]; push_cast; ring
  rw [hcast]
  set aConst : ℝ := (A (n + 1) (n + 1) d (2 * t + 1) : ℝ) with hQReal
  set bConst : ℝ := ((n : ℝ) + 1) + aConst + d * (n + 2 + aConst) with hBc
  have hBNonneg : 0 ≤ bConst := by positivity
  set c : ℝ := (d : ℝ) * (3 + d + bConst) with hc
  have hc0 : 0 ≤ c := by positivity
  by_cases hP : Real.exp (-((1 + (d : ℝ)) * formHeightWithDiscriminant α)) ≤
      |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, distanceToNearestInteger ((q : ℝ) * σ (α i))
  · refine le_trans (Real.exp_le_exp.mpr ?_) hP
    have : 0 ≤ (n : ℝ) * c * formHeightWithDiscriminant α := by positivity
    linarith
  push_neg at hP
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hP
    have : Real.exp (-((1 + (d : ℝ)) * formHeightWithDiscriminant α)) ≤ 1 := by
      have : 0 ≤ (1 + (d : ℝ)) * formHeightWithDiscriminant α := by positivity
      exact Real.exp_le_one_iff.mpr (by linarith)
    linarith
  obtain ⟨hFBound, hFSpec13, hFRest⟩ := hF F n α σ q
  have hMain := hRoundedSup F n α σ q hq
  rw [hd] at hMain
  set x := roundedApproximationVector σ α q with hxDef
  have hx0 : x 0 = q := by simp [hxDef, roundedApproximationVector]
  have hxNe : x ≠ 0 := fun h => hq (by rw [← hx0, h]; rfl)
  have hOneLeNorm : 1 ≤ intSupNorm x := hB.2 _ x hxNe
  have hqLeNorm : |(q : ℝ)| ≤ intSupNorm x := by
    have := le_ciSup (Set.finite_range fun i => |((x i : ℤ) : ℝ)|).bddAbove 0
    simpa [intSupNorm, hx0] using this
  set E : ℝ := 2 * Real.exp ((d : ℝ) * formHeight2 α) with hE
  have hOneLeE : 1 ≤ E := by
    have : 1 ≤ Real.exp ((d : ℝ) * formHeight2 α) := Real.one_le_exp (by positivity)
    linarith
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hLogELe : Real.log E ≤ (1 + d) * formHeightWithDiscriminant α := by
    rw [hE, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have : (d : ℝ) * formHeight2 α ≤ d * formHeightWithDiscriminant α := mul_le_mul_of_nonneg_left (by linarith) hdNonneg
    linarith
  have hLogENonneg : 0 ≤ Real.log E := Real.log_nonneg hOneLeE
  set e2 : ℝ := 1 / (((2 * t + 1 : ℕ) : ℝ) + 1) with heDef3
  have he2Eq : e2 = (1 / ((t : ℝ) + 1)) / 2 := by rw [heDef3]; push_cast; field_simp; ring
  have he2Nonneg : 0 ≤ e2 := by positivity
  have hProdLeEPow : |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, distanceToNearestInteger ((q : ℝ) * σ (α i)) ≤ E ^ (-e2) := by
    refine hP.le.trans ?_
    rw [Real.rpow_def_of_pos (by linarith)]
    apply Real.exp_le_exp.mpr
    have : Real.log E * e2 ≤ Real.log E := by
      have : e2 ≤ 1 := by rw [he2Eq]; linarith
      exact mul_le_of_le_one_right hLogENonneg this
    have h3 : Real.log E * (-e2) = -(Real.log E * e2) := by ring
    rw [h3]; linarith
  have hFormProd : ∏ i : Fin (n + 1), ‖∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (approximationForms α (id i) j) *
      (x j : ℂ)‖ ≤ intSupNorm x ^ (-e2) := by
    rw [hFRest]
    have hsplit : |(q : ℝ)| * ∏ i, distanceToNearestInteger ((q : ℝ) * σ (α i)) =
        |(q : ℝ)| ^ (-(1 / ((t : ℝ) + 1))) *
          (|(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, distanceToNearestInteger ((q : ℝ) * σ (α i))) := by
      rw [← mul_assoc, ← Real.rpow_add hqAbsPos]; simp
    rw [hsplit]
    have hRpowMul : (E * |(q : ℝ)|) ^ (-e2) = E ^ (-e2) * |(q : ℝ)| ^ (-e2) :=
      Real.mul_rpow (by linarith) (by linarith)
    calc |(q : ℝ)| ^ (-(1 / ((t : ℝ) + 1))) *
          (|(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, distanceToNearestInteger ((q : ℝ) * σ (α i)))
        ≤ |(q : ℝ)| ^ (-e2) * E ^ (-e2) := by
          apply mul_le_mul _ hProdLeEPow (by positivity) (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le hAbsOneLe (by rw [he2Eq]; linarith)
      _ = (E * |(q : ℝ)|) ^ (-e2) := by rw [hRpowMul]; ring
      _ ≤ intSupNorm x ^ (-e2) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hMain (by linarith)
  have hLogQLe : Real.log |(q : ℝ)| ≤ bConst * formHeightWithDiscriminant α := by
    have hLogLe31 : Real.log |(q : ℝ)| ≤ Real.log (intSupNorm x) := Real.log_le_log hqAbsPos hqLeNorm
    have hScaleHeightLe : aConst * formsComplexity (approximationForms α) ≤ aConst * formHeightWithDiscriminant α := mul_le_mul_of_nonneg_left hFSpec13 hANonneg
    by_cases hLogLarge3 : aConst * formsComplexity (approximationForms α) < Real.log (intSupNorm x)
    · obtain ⟨y, hy0, hyx, hyBound⟩ :=
        hQ (n + 1) (n + 1) d (2 * t + 1) (by omega) F hd (Complex.ofRealHom.comp σ) (approximationForms α) id
          hFBound x hxNe hFormProd hLogLarge3
      have hrel := hR F n α σ hind q hq y hy0 hyx
      rw [hd] at hrel
      have hy1 : 1 ≤ intSupNorm y := hB.2 _ y hy0
      have hln : Real.log ((n : ℝ) + 1) ≤ (n : ℝ) + 1 :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have hLogMul2 : Real.log (((n : ℝ) + 1) * intSupNorm y) = Real.log ((n : ℝ) + 1) + Real.log (intSupNorm y) :=
        Real.log_mul (by positivity) (by linarith)
      rw [hLogMul2] at hrel
      have hNLe18 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) * formHeightWithDiscriminant α := le_mul_of_one_le_right (by positivity) hOneLeHeight
      have hyh : Real.log (intSupNorm y) ≤ aConst * formHeightWithDiscriminant α := hyBound.trans hScaleHeightLe
      have hinner : formHeight2 α + (Real.log ((n : ℝ) + 1) + Real.log (intSupNorm y)) ≤
          (n + 2 + aConst) * formHeightWithDiscriminant α := by linarith
      have := mul_le_mul_of_nonneg_left hinner hdNonneg
      rw [hBc]; linarith
    · push_neg at hLogLarge3
      have hDTermNonneg : 0 ≤ (d : ℝ) * (n + 2 + aConst) := by positivity
      have hScaleLeB : aConst ≤ bConst := by rw [hBc]; linarith
      have : aConst * formHeightWithDiscriminant α ≤ bConst * formHeightWithDiscriminant α := mul_le_mul_of_nonneg_right hScaleLeB (by linarith)
      linarith
  have hfac : ∀ i, Real.exp (-(c * formHeightWithDiscriminant α)) ≤ distanceToNearestInteger ((q : ℝ) * σ (α i)) := by
    intro i
    have hl := hRoundingLower F n α σ hind q hq i
    rw [hd] at hl
    refine le_trans (Real.exp_le_exp.mpr ?_) hl
    have hLogNormLe : Real.log (2 * intSupNorm x) ≤ Real.log 2 + Real.log E + Real.log |(q : ℝ)| := by
      rw [← Real.log_mul (by norm_num) (by linarith), ← Real.log_mul (by positivity) (by linarith)]
      exact Real.log_le_log (by positivity) (by linarith)
    have hSumLe : formHeight2 α + Real.log (2 * intSupNorm x) ≤ (3 + d + bConst) * formHeightWithDiscriminant α := by linarith
    have := mul_le_mul_of_nonneg_left hSumLe hdNonneg
    rw [hc]; linarith
  have hExpLeProd : Real.exp (-((n : ℝ) * c * formHeightWithDiscriminant α)) ≤ ∏ i, distanceToNearestInteger ((q : ℝ) * σ (α i)) := by
    calc Real.exp (-((n : ℝ) * c * formHeightWithDiscriminant α)) = ∏ _i : Fin n, Real.exp (-(c * formHeightWithDiscriminant α)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul, Real.exp_eq_exp]
          ring
      _ ≤ ∏ i, distanceToNearestInteger ((q : ℝ) * σ (α i)) := by
          gcongr with i
          exact hfac i
  have hExpMono : Real.exp (-(((1 + (d : ℝ)) + n * c) * formHeightWithDiscriminant α)) ≤ Real.exp (-((n : ℝ) * c * formHeightWithDiscriminant α)) := by
    apply Real.exp_le_exp.mpr
    have : 0 ≤ (1 + (d : ℝ)) * formHeightWithDiscriminant α := by positivity
    linarith
  calc Real.exp (-(((1 + (d : ℝ)) + n * d * (3 + d + bConst)) * formHeightWithDiscriminant α))
      = Real.exp (-(((1 + (d : ℝ)) + n * c) * formHeightWithDiscriminant α)) := by rw [hc, Real.exp_eq_exp]; ring
    _ ≤ ∏ i, distanceToNearestInteger ((q : ℝ) * σ (α i)) := hExpMono.trans hExpLeProd
    _ ≤ |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, distanceToNearestInteger ((q : ℝ) * σ (α i)) :=
        le_mul_of_one_le_left hDistProdNonneg hOneLeQPow

end ArithmeticCore.Roth2.Subspace2
