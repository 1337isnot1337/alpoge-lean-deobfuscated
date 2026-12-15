/- Reading edition
Constructs coefficients reducing s² + T + π²s modulo Q, T² and constants, with a common
bound on the squared residual and two coefficient expressions.
-/

import P.Arithmetic.N.NormalFormSquareDecomposition

noncomputable section
namespace ArithmeticCore.GaussNorm.SecondOrderData
open ArithmeticCore.ValuationComplexes

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [HasAttainedConstantBound K t]
local notation "T" => encoding_of_combined_input K t
variable {C : CurveData K t} {μ π a δ s w b c r n Q : nuUnitBall K t} (N : SecondOrderData C μ π a δ s w b c r n Q)
include N

theorem exists_quadratic_approx_with_error_bounds {j₀ : nuUnitBall K t} (c₀ : IsConstant j₀) (h₀ : o153732 (C.p - j₀ * C.x * C.z) ≤ o153732 (μ ^ 2)) : ∃ e k l g L : nuUnitBall K t,
    IsConstant e ∧ IsConstant k ∧ IsConstant l ∧
    s ^ 2 + T + π ^ 2 * s - (e * Q + k * T ^ 2 + l * 1) = g ∧ o153732 L ≤ max (o153732 (μ ^ 2)) (o153732 ((π ^ 2) ^ 2 * μ)) ∧
    o153732 (g ^ 2) ≤ o153732 L ∧ o153732 (e ^ 2 + μ) ≤ o153732 L ∧ o153732 (μ * π ^ 2 + e ^ 3) ≤ o153732 L := by
  have := N.equalityExponent; have := N.inducedMap; have := N.hProduct13; have := N.netParams; have := N.cc; have := N.finalCost; have := N.hMuAux; have degree_bound_two_Q := N.degree_bound_two_Q
  have := N.ga; have := N.hMem40; have := C.chainAction; have := C.mappedLift; have := C.gp
  have hμ := N.hμ
  have hE : o153732 (s ^ 2 + T + π ^ 2 * s) < 1 := (congrArg o153732 (by ring)).trans_lt (size_add_lt (size_add_lt N.hs
    ((size_mul_le_left 2 T).trans_lt (by rw [C.nu_two2]; norm_num))) ((size_mul_le_left π (π * s)).trans_lt N.hπ))
  obtain ⟨e, k, l, ce, replaceActivityBit, cl, ne, hExistsDirection, coordGrading, ho⟩ := C.exists_triple_reduction_coeffs (k := 2) (f' := T ^ 2) (f'' := 1) (g := s ^ 2 + T + π ^ 2 * s) degree_bound_two_Q
    (by gg) (by gg) (fun R v x hx y hy z hz h => by
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at h
      obtain ⟨h1, h2, h3⟩ := CharTwoValuedField.coeffs_zero_of_cubic_quartic_relation (R.reduced_theta_diff_mem_constants v) (N.residue3 R v) (pow_mem hx 2) (pow_mem hy 2) (pow_mem hz 2) (by
        c2 (R.G v).two, (x * R.ρ v Q + y * R.T v ^ 2 + z) * h + x ^ 2 * N.reduction_Q_sq_eq R v)
      exact ⟨pow_eq_zero_iff two_ne_zero |>.1 h1, pow_eq_zero_iff two_ne_zero |>.1 h2,
        pow_eq_zero_iff two_ne_zero |>.1 h3⟩) (by gg)
  replace ne := ne.trans_lt hE
  replace hExistsDirection := hExistsDirection.trans_lt hE
  replace coordGrading := coordGrading.trans_lt hE
  obtain ⟨g, hg⟩ : ∃ g, s ^ 2 + T + π ^ 2 * s - (e * Q + k * T ^ 2 + l * 1) = g := ⟨_, rfl⟩
  have normSqSum : HasLevel 2 g := by rw [← hg]; gg
  have hFailure : o153732 g < 1 := hg ▸ size_sub_lt hE (size_add_lt (size_add_lt ((size_mul_le_left _ _).trans_lt ne) ((size_mul_le_left _ _).trans_lt hExistsDirection))
    ((size_mul_le_left _ _).trans_lt coordGrading))
  have sp : ∀ {x : nuUnitBall K t} (m : ℕ), o153732 x < 1 → o153732 (x ^ (m + 1)) < 1 := fun m h =>
    (congrArg o153732 (pow_succ _ m)).trans_lt ((size_mul_le_right _ _).trans_lt h)
  obtain ⟨L1, -, e1⟩ := exists_constant_max_size (g ^ 2) (e ^ 2 + μ)
  obtain ⟨L2, -, e2⟩ := exists_constant_max_size (k ^ 2 + l ^ 2 + (w + c) ^ 4 + μ * (k + l)) (μ * π ^ 2 + e ^ 3)
  obtain ⟨L, c1_2, eL⟩ := exists_constant_max_size L1 L2
  rw [e1, e2] at eL
  have b1 := ((le_max_left _ _).trans (le_max_left _ _)).trans eL.ge
  have b2 := ((le_max_right _ _).trans (le_max_left _ _)).trans eL.ge
  have first_index_card_le_two_pow_T := ((le_max_left _ _).trans (le_max_right _ _)).trans eL.ge
  have first_construction_cost_le_size := ((le_max_right _ _).trans (le_max_right _ _)).trans eL.ge
  refine ⟨e, k, l, g, L, ce, replaceActivityBit, cl, hg, le_of_not_gt fun hL => ?_, b1, b2, first_construction_cost_le_size⟩
  have hCouplingError : o153732 L < 1 := eL.trans_lt (max_lt (max_lt (sp 1 hFailure) (size_add_lt (sp 1 ne) hμ)) (max_lt
    (size_add_lt (size_add_lt (size_add_lt (sp 1 hExistsDirection) (sp 1 coordGrading)) (sp 3 N.small)) ((size_mul_le_left _ _).trans_lt hμ))
    (size_add_lt ((size_mul_le_left _ _).trans_lt hμ) (sp 2 ne))))
  obtain ⟨y, constantFamily2, rfl⟩ := c1_2.root4 two_pos
  have hn := N.hn.trans_lt hL
  obtain ⟨m1, rho_inv_mul_rho⟩ := max_lt_iff.1 hL
  have p0 := (val_nonneg2 _).trans_lt m1
  have hyPos := ne_zero_of_size_pos p0
  have ny : o153732 y < 1 := (lt_of_sq_lt (g := 1) (by rwa [one_pow, size_one4])).trans_eq size_one4
  obtain ⟨G, rfl, -, hFamily21⟩ := constantFamily2.exists_factor_of_le (size_le_of_pow_le two_ne_zero b1)
  replace normSqSum := hFamily21 2 normSqSum
  obtain ⟨i, h4, ci, -⟩ := c1_2.exists_factor_of_le b2
  obtain ⟨j, h5, powAct, -⟩ := c1_2.exists_factor_of_le first_index_card_le_two_pow_T
  obtain ⟨x, hx, hcLe2, -⟩ := c1_2.exists_factor_of_le first_construction_cost_le_size
  replace ci := ci (by cn)
  replace powAct := powAct (by cn)
  replace hcLe2 := hcLe2 (by cn)
  obtain ⟨S, hS⟩ : ∃ S, S = i * T ^ 4 * (1 + T) ^ 2 + j * T ^ 5 + x * s * T ^ 3 * (1 + T) ^ 3 + (1 + T) ^ 4 * G ^ 2 * T :=
    ⟨_, rfl⟩
  obtain ⟨y₀, y₁, g₀, g₁, hW, he⟩ : ∃ y₀ y₁, HasLevel 3 y₀ ∧ HasLevel 3 y₁ ∧
      o153732 (Q ^ 4 * C.p - y ^ 2 * (j₀ * S) - T ^ 7 * y₀ - y₁) < o153732 (y ^ 2) ∧ o153732 (e ^ 4) < o153732 (y ^ 2) := by
    obtain ⟨B, _, ψ, hψ⟩ := exists_quotient_ker_lt (K := K) (t := t) p0
    have f := fun {z : nuUnitBall K t} (h : o153732 z < 1) => (hψ _).2 (c1_2.val_mul_lt_of_lt_one hyPos h)
    have g1 := f N.hπ
    have g2 := f ne
    have hComp10 := f hExistsDirection
    have hComp11 := f coordGrading
    have hSizeBound9 := f N.small
    have hGLe4 := f ny
    have hDoubleG := (hψ _).2 (size_mul_lt_sq_of_lt_of_le (lt_of_sq_lt m1) le_rfl)
    have hDoubleBound := (hψ _).2 m1
    have dyadic_theta_dependence2 := (hψ _).2 (size_mul_lt_sq_of_lt_of_le (lt_of_sq_lt m1) (lt_of_sq_lt hn).le)
    have hPsi1 := (hψ _).2 hn
    have ad_mem_grade_two2 := (hψ _).2 rho_inv_mul_rho
    have hPsi2_2 := (hψ _).2 (h₀.trans_lt m1)
    have a0 := congrArg ψ N.two
    have a1 := congrArg ψ N.hQ
    have a2 := congrArg ψ hg
    have a3 := congrArg ψ N.hr
    have hMulLeftLe := congrArg ψ h4
    have hMulRightLe := congrArg ψ h5
    have hGrowth10 := congrArg ψ hx
    have a7 := congrArg ψ N.ha
    have hNext2 := congrArg ψ N.hd
    have ground_dominates_nine_ack_iterates := congrArg ψ (congrArg₂ (· * ·) N.hx N.hz)
    refine ⟨j₀ * (1 + π ^ 4 * (s ^ 2 + π ^ 2 * r ^ 2 + (w + c) ^ 2) + k ^ 2 * T * (C.x * C.z) +
      e ^ 2 * ((w + c) ^ 2 + s ^ 2) + μ * π ^ 2 * Q + μ * k + μ * a + μ + μ * π ^ 2 * b),
      j₀ * (T ^ 3 + π ^ 4 * T * s ^ 2 + l ^ 2 * (C.x * C.z) + e ^ 2 * ((w + c) ^ 2 * T ^ 3 + T * s ^ 2) + μ * l * T ^ 3 +
      T ^ 2 * μ * (a + π ^ 2 * δ) + μ * (1 + π ^ 2 * w) * T ^ 3), by gg, by gg, ?_⟩
    rw [← hψ, ← hψ, hS]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 hComp10 hComp11 hSizeBound9 hGLe4 hDoubleG hDoubleBound dyadic_theta_dependence2 hPsi1 ad_mem_grade_two2 hPsi2_2 a0 a1 a2 a3 hMulLeftLe hMulRightLe hGrowth10 a7 hNext2 ground_dominates_nine_ack_iterates ⊢
    have two : (2 : B) = 0 := by linear_combination a0 + ψ μ ^ 2 * ψ π ^ 16 * hDoubleBound
    refine ⟨?_, by linear_combination (ψ e ^ 2 - ψ μ) * hMulLeftLe + ψ e * ψ i * g2 - ψ y * ψ i * hDoubleG + hDoubleBound⟩
    linear_combination ψ j₀ * char_two_perturbed_product_expansion two a1 a2 a3 hMulLeftLe hMulRightLe hGrowth10 a7 hNext2 rfl ground_dominates_nine_ack_iterates g1 hComp10 hComp11 hSizeBound9 hGLe4 hDoubleG hDoubleBound dyadic_theta_dependence2 hPsi1 ad_mem_grade_two2 + ψ Q ^ 4 * hPsi2_2
  obtain ⟨u, u', hEq10, huPrime3, e2⟩ := N.exists_cubic_split_of_small_remainder (S := G ^ 4 * C.p) (y := k ^ 4 * T * C.p + e ^ 4 * y₀)
    (y' := l ^ 4 * C.p + e ^ 4 * y₁) c1_2 m1 rho_inv_mul_rho (by gg) (by gg) (by
      obtain ⟨B, _, ψ, hψ⟩ := exists_quotient_ker_lt (K := K) (t := t) (size_pos_of_ne_zero (pow_ne_zero 2 hyPos))
      have g1 := (hψ _).2 (size_mul_lt_sq_of_lt_of_le he (val_add_le2 hW.le (size_mul_le_left (y ^ 2) (j₀ * S))))
      have g2 := (hψ _).2 (size_mul_lt_sq_of_lt_of_le m1 m1.le)
      have a0 := congrArg ψ N.two
      rw [← hψ, show s ^ 2 + T + π ^ 2 * s = e * Q + k * T ^ 2 + l + y * G by linear_combination hg]
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 a0 ⊢
      have two : (2 : B) = 0 := by linear_combination a0 + ψ π ^ 16 * g2
      c2 two, g1)
  obtain ⟨R, ⟨o, hSmul3, hs, hG, hu, hu'⟩, z, z', hz, hz', e1⟩ := N.hWeightAux4 [(1, s), (2, G), (3, u), (3, u')]
    ⟨N.equalityExponent, normSqSum, hEq10, huPrime3⟩ c1_2 m1 g₀ g₁ hW
  choose d hd e3 hEstimate12 hRelBound using fun v => CharTwoValuedField.square_form_of_coupled_relations (R.reduced_theta_diff_mem_constants v) (N.residue3 R v) (ReductionSystem.constant_mem ci v) (ReductionSystem.constant_mem powAct v) (ReductionSystem.constant_mem hcLe2 v) (hs.1 v)
    (hG.1 v) (hz.1 v) (hz'.1 v) (hu.1 v) (hu'.1 v) (by
      have a1 := R.z (h₀.trans_lt (sp 1 hμ)) v
      have a2 := e1 v
      rw [hS] at a2
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2
      rw [N.rho_p_eq_t, N.residue_x_eq_T, N.residue_z_eq_one] at a1
      rwa [mul_right_cancel₀ (CharTwoValuedField.t_ne_zero (R.reduced_theta_diff_mem_constants v)) (show R.ρ v j₀ * R.T v = 1 * R.T v by linear_combination -a1),
        one_mul] at a2) (by
      have := e2 R v
      rwa [map_mul, map_pow, N.rho_p_eq_t] at this)
  have hG' : R.Good 2 fun v => R.ρ v G := hG
  have hu1 : R.Good 3 fun v => R.ρ v u := hu
  have hGrowthT2 : R.Good 1 fun v => R.T v := hSmul3
  have o' : R.Good 0 fun _ => 1 := (ReductionSystem.Good.of_constant IsConstant.one2).congr fun v => (map_one _).symm
  obtain ⟨d', cd, hd'⟩ := ReductionSystem.exists_const_of_shifted_square_growth (j := 3) (k := 4) (y := fun v => R.T v ^ 2) o hSmul3 hd 1 0 (by prove_complexity_bound o)
    (fun v d b => CharTwoValuedField.valuation_t_sq_eq_one d b)
    (ReductionSystem.Good.congr (y := fun v => R.ρ v u + R.ρ v i ^ 2) (by prove_complexity_bound o) fun v => by c2 (R.G v).two, hRelBound v)
    (ReductionSystem.Good.congr (y := fun v => R.ρ v G ^ 2 + R.ρ v i * (R.T v * (1 + R.T v) ^ 2) + R.ρ v j) (by prove_complexity_bound o)
      fun v => by c2 (R.G v).two, hEstimate12 v)
  obtain ⟨d1, c1, f1⟩ := ci.root4 two_pos
  obtain ⟨d2, hDeltaPow, f2⟩ := cd.root4 two_pos
  obtain ⟨d3, finiteness_branch_of_auxiliary_results, hCombined3⟩ := (cd.add powAct).root4 two_pos
  have hGBound := ho y G d1 d2 d3 constantFamily2 (left_ne_zero_of_mul (pow_two y ▸ hyPos)) hg c1 hDeltaPow finiteness_branch_of_auxiliary_results ((R.ker _).2 fun v => by
    have a1 := congrArg (R.ρ v) f1
    have a2 := congrArg (R.ρ v) f2
    have a3 := congrArg (R.ρ v) hCombined3
    have hMulLeftLe := hEstimate12 v
    rw [hd' v] at hMulLeftLe
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2 a3 hMulLeftLe ⊢
    exact sub_eq_zero.2 ((R.G v).eq_of_sq_eq (by
      c2 (R.G v).two, hMulLeftLe + R.ρ v Q ^ 2 * a1 + R.T v ^ 4 * a2 + a3 + R.ρ v i * N.reduction_Q_sq_eq R v)))
  have hMulLeftLe : R.ρ R.root G ^ 2 = _ := hEstimate12 R.root
  rw [R.z hGBound, zero_pow two_ne_zero] at hMulLeftLe
  obtain ⟨hOneLeZ2, topGram, three_term_ratio_bound⟩ := CharTwoValuedField.coeffs_zero_of_cubic_quartic_relation (R.reduced_theta_diff_mem_constants _) (N.residue3 R _) (ReductionSystem.constant_mem ci _) (hd _) (add_mem (hd _) (ReductionSystem.constant_mem powAct _)) hMulLeftLe.symm
  rw [topGram, zero_add] at three_term_ratio_bound
  refine (max_lt (max_lt ?_ ?_) (max_lt ?_ ?_)).ne eL.symm
  · rw [mul_pow]; exact c1_2.val_mul_lt_of_lt_one hyPos (sp 1 hGBound)
  · rw [h4]; exact c1_2.val_mul_lt_of_lt_one hyPos (R.size_lt_one _ ci _ hOneLeZ2)
  · rw [h5]; exact c1_2.val_mul_lt_of_lt_one hyPos (R.size_lt_one _ powAct _ three_term_ratio_bound)
  · rw [hx]; exact c1_2.val_mul_lt_of_lt_one hyPos (R.size_lt_one _ hcLe2 _ (e3 R.root))

end ArithmeticCore.GaussNorm.SecondOrderData
