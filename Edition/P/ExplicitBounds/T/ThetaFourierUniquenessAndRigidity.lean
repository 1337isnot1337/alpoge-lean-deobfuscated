/- Reading edition
Uses twisted Fourier coefficients to bound independent level k theta functions, establish
uniqueness up to scaling at level one and detect vanishing period matrix derivatives.
-/

import P.ExplicitBounds.P.PeriodicFourierIntegralsAndGaussianSums
import P.ExplicitBounds.T.ThetaLatticeTranslationsAndAnalyticity

open ArithBounds.HolomorphicDivision
namespace ArithBounds.CoordinateBoundParameters

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ}

section
open MeasureTheory Filter Topology

variable {k : ℝ} {F : RealCoordinatePair n → ℂ}

noncomputable def twistedFourierCoeff (k : ℝ) (F : RealCoordinatePair n → ℂ) (a : n → ℝ) (l : n → ℤ) : ℂ :=
  ∫ x in unitBox 0,
    expPiI (-(k * (complexifyVector a ⬝ᵥ complexifyVector x) + 2 * (intVectorComplex l ⬝ᵥ complexifyVector x))) *
    F (a, x)

structure ThetaPeriodLaws (k : ℝ) (F : RealCoordinatePair n → ℂ) : Prop where
  p₁ : ∀ a x m, F (a, x + intVectorReal m) = expPiI (k * (complexifyVector a ⬝ᵥ intVectorComplex m)) * F (a, x)
  p₂ : ∀ x m, F (intVectorReal m, x) = expPiI (-(k * (intVectorComplex m ⬝ᵥ complexifyVector x))) * F (0, x)

omit [DecidableEq n] in
theorem complex_cast_real_dot_product (a b : n → ℝ) :
    ((a ⬝ᵥ b : ℝ) : ℂ) = complexifyVector a ⬝ᵥ complexifyVector b := by simp [dotProduct, complexifyVector]

omit [DecidableEq n] in
theorem period_laws_of_translation_sign {e : (n → ℤ) × (n → ℤ) → ℤ} (he : ∀ l, l.1 ⬝ᵥ l.2 = 0 →
    e l = 0)
    (h : ∀ l, twisted_translate k (integerToRealPair l) F = (-1 : ℂ) ^ e l • F) : ThetaPeriodLaws k F := by
  have l1 (m : n → ℤ) : integerToRealPair (0, m) = (0, intVectorReal m) := by
    ext i <;> simp [integerToRealPair, intVectorReal]
  have routing_lower_bound (m : n → ℤ) : integerToRealPair (m, 0) = (intVectorReal m, 0) := by
    ext i <;> simp [integerToRealPair, intVectorReal]
  refine ⟨fun a x m => ?_, fun x m => ?_⟩
  · have := congrFun (h (0, m)) (a, x)
    rw [he _ (by simp), zpow_zero, one_smul, twisted_translate, l1, symplecticPairing3] at this
    simp only [zero_dotProduct, zero_sub, ofReal_neg, complex_cast_real_dot_product, real_vector_cast_int,
      Prod.mk_add_mk, add_zero] at this
    rw [← this, ← mul_assoc, ← exp_pi_i_add, dotProduct_comm]
    simp [exp_pi_i_zero]
  · have := congrFun (h (m, 0)) (0, x)
    rw [he _ (by simp), zpow_zero, one_smul, twisted_translate, routing_lower_bound, symplecticPairing3] at this
    simp only [zero_dotProduct, sub_zero, complex_cast_real_dot_product, real_vector_cast_int,
      Prod.mk_add_mk, add_zero, zero_add] at this
    rw [← this, ← mul_assoc, ← exp_pi_i_add]
    simp [exp_pi_i_zero]

theorem twisted_fourier_coeff_shift (h : IsPeriodMatrix Ω) (hF : IsThetaForm Ω k F)
    (hi : ThetaPeriodLaws k F) (a : n → ℝ) (l : n → ℤ) :
    twistedFourierCoeff k F a l = expPiI (k * (complexifyVector a ⬝ᵥ Ω *ᵥ complexifyVector a) + 2 *
      (intVectorComplex l ⬝ᵥ Ω *ᵥ complexifyVector a)) * twistedFourierCoeff k F 0 l := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨P, hP⟩ := h.exists_period_map_equiv
  have p (z : n → ℂ) (m : n → ℤ) : f (z + intVectorComplex m) = f z := by
    obtain ⟨⟨a, x⟩, rfl⟩ := P.surjective z
    have := hi.p₁ a x m
    simp only [e, periodMap, real_vector_cast_add, real_vector_cast_int, ← add_assoc] at this
    rw [dotProduct_add _ _ (intVectorComplex m), mul_add, exp_pi_i_add, mul_comm (expPiI _),
      mul_assoc] at this
    simpa only [hP, periodMap] using mul_left_cancel₀ (exp_pi_i_ne_zero2 _)
      (mul_left_cancel₀ (exp_pi_i_ne_zero2 _) this)
  have c := integral_entire_periodic_translate (h := fun z =>
    expPiI (-(2 * (intVectorComplex l ⬝ᵥ z))) * f z)
    (analytic_on_nhd_of_differentiable_on isOpen_univ (Differentiable.differentiableOn (by
      refine (differentiable_exp_pi_i.comp ?_).mul hf
      unfold dotProduct
      fun_prop))) (fun z m => by
      rw [p, dotProduct_add, mul_add, neg_add, exp_pi_i_add, ← mul_neg _ (_ ⬝ᵥ intVectorComplex m),
        ← dotProduct_neg, show -intVectorComplex m = intVectorComplex (-m) from funext fun i => by
          simp [intVectorComplex], exp_two_pi_i_int_dot, mul_one])
    (Ω *ᵥ complexifyVector a)
  simp only [twistedFourierCoeff, e, periodMap, real_vector_cast_zero, mulVec_zero, zero_dotProduct,
    mul_zero, zero_add, exp_pi_i_zero, one_mul]
  rw [← c, ← integral_const_mul]
  congr 1
  funext x
  rw [← mul_assoc, ← mul_assoc, ← exp_pi_i_add, ← exp_pi_i_add]
  simp only [dotProduct_add]
  ring_nf

theorem eq_zero_of_residue_coeffs_zero {k : ℕ} (hk : k ≠ 0) (h : IsPeriodMatrix Ω)
    (hF : IsThetaForm Ω k F) (hi : ThetaPeriodLaws k F)
    (h0 : ∀ r : n → Fin k, twistedFourierCoeff k F 0 (fun i => r i) = 0) : F = 0 := by
  have hK6 : (0 : ℤ) < k := by omega
  have h1 (l : n → ℤ) : twistedFourierCoeff k F 0 l = 0 := by
    let r : n → Fin k := fun i => ⟨(l i % k).toNat, by
      have := Int.emod_lt_of_pos (l i) hK6
      have := Int.emod_nonneg (l i) hK6.ne'
      omega⟩
    have e : intVectorComplex l = intVectorComplex (fun i => r i) + (k : ℂ) • intVectorComplex fun i =>
      l i / k := funext fun i => by
      have h2 : l i = (r i : ℕ) + k * (l i / k) := by
        simp only [r, Int.toNat_of_nonneg (Int.emod_nonneg (l i) hK6.ne'), Int.emod_add_mul_ediv]
      simp only [intVectorComplex, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact_mod_cast h2
    have := twisted_fourier_coeff_shift h hF hi (intVectorReal fun i => l i / k) fun i => r i
    rw [h0, mul_zero] at this
    rw [← this, twistedFourierCoeff, twistedFourierCoeff]
    congr 1
    funext x
    rw [hi.p₂, ← mul_assoc, ← exp_pi_i_add, e, real_vector_cast_int, real_vector_cast_zero]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct, ofReal_natCast]
    ring_nf
  funext ⟨a, x⟩
  have c := hF.continuous2
  have := eq_zero_of_fourier_integrals_zero (g := fun x =>
    expPiI (-(k * (complexifyVector a ⬝ᵥ complexifyVector x))) * F (a, x)) (fun x m => by
    simp only [hi.p₁, real_vector_cast_add, real_vector_cast_int, dotProduct_add, ← mul_assoc,
      ← exp_pi_i_add, ofReal_natCast]
    ring_nf) (by fun_prop) fun l => by
      have := twisted_fourier_coeff_shift h hF hi a l
      rw [h1, mul_zero] at this
      simpa only [twistedFourierCoeff, ← mul_assoc, ← exp_pi_i_add, neg_add, add_comm,
        ofReal_natCast] using this
  exact (mul_eq_zero.1 (congrFun this x)).resolve_left (exp_pi_i_ne_zero2 _)

omit [DecidableEq n] in
theorem twisted_fourier_coeff_sum_smul {α : Type} [Fintype α] {F : α → RealCoordinatePair n → ℂ} (c : ∀ i,
    Continuous (F i)) (g : α → ℂ)
    (a : n → ℝ) (l : n → ℤ) :
      twistedFourierCoeff k (∑ i, g i • F i) a l = ∑ i, g i * twistedFourierCoeff k (F i) a l := by
  simp only [twistedFourierCoeff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← integral_const_mul, mul_left_comm _ (g _)]
  exact integral_finsetSum _ fun i _ => integrableOn_unit_cube (by have := c i; fun_prop)

omit [DecidableEq n] in
theorem ThetaPeriodLaws.sum_smul3 {α : Type} [Fintype α] {F : α → RealCoordinatePair n → ℂ} (h : ∀ i,
    ThetaPeriodLaws k (F i)) (g : α → ℂ) :
    ThetaPeriodLaws k (∑ i, g i • F i) :=
  ⟨fun a x m => by simp [(h _).p₁, Finset.mul_sum, mul_left_comm],
    fun x m => by simp [(h _).p₂, Finset.mul_sum, mul_left_comm]⟩

theorem theta_form_sum_smul {α : Type} [Fintype α] {F : α → RealCoordinatePair n → ℂ} (h : ∀ i,
    IsThetaForm Ω k (F i)) (g : α → ℂ) :
    IsThetaForm Ω k (∑ i, g i • F i) :=
  Finset.sum_induction _ (IsThetaForm Ω k) (fun _ _ => IsThetaForm.add) ⟨0,
    differentiable_const _, by simp⟩
    fun i _ => (h i).smul _

theorem theta_period_laws (h : IsPeriodMatrix Ω) : ThetaPeriodLaws 1 (theta7 Ω) :=
  period_laws_of_translation_sign (fun _ => id) h.theta_lattice_translation

theorem theta_zero_fourier_coeff (h : IsPeriodMatrix Ω) (a : n → ℝ) :
    twistedFourierCoeff 1 (theta7 Ω) a 0 = expPiI (complexifyVector a ⬝ᵥ Ω *ᵥ complexifyVector a) := by
  have z : intVectorComplex (0 : n → ℤ) = 0 := funext fun i => by simp [intVectorComplex]
  have e (l : n → ℤ) (x : n → ℝ) :
    expPiI (intVectorComplex l ⬝ᵥ (Ω *ᵥ intVectorComplex l + 2 • complexifyVector x)) =
      expPiI (intVectorComplex l ⬝ᵥ Ω *ᵥ intVectorComplex l) * expPiI
        (2 * (intVectorComplex l ⬝ᵥ complexifyVector x)) := by
    rw [dotProduct_add, exp_pi_i_add, dotProduct_smul, nsmul_eq_mul, Nat.cast_ofNat]
  have n1 (l : n → ℤ) (x : n → ℝ) : ‖expPiI (2 * (intVectorComplex l ⬝ᵥ complexifyVector x))‖ = 1 := by
    rw [← real_vector_cast_int, ← complex_cast_real_dot_product, expPiI, norm_exp]
    simp
  have hFirstBound4 (l : n → ℤ) : ‖expPiI (intVectorComplex l ⬝ᵥ Ω *ᵥ intVectorComplex l)‖ =
      Real.exp (-(Real.pi * (intVectorReal l ⬝ᵥ Ω.map im *ᵥ intVectorReal l))) := by
    rw [expPiI, norm_exp]
    simp [intVectorComplex, intVectorReal, dotProduct, mulVec]
  have h1 : twistedFourierCoeff 1 (theta7 Ω) 0 0 = 1 := by
    simp only [twistedFourierCoeff, theta7, thetaSeries3, periodMap, real_vector_cast_zero, z,
      zero_dotProduct, mulVec_zero, mul_zero, zero_add,
      neg_zero, exp_pi_i_zero, one_mul]
    change ∫ x in unitBox 0, ∑' l :
      n → ℤ, expPiI (intVectorComplex l ⬝ᵥ (Ω *ᵥ intVectorComplex l + 2 • complexifyVector x)) = 1
    simp only [e]
    rw [← integral_tsum_of_summable_integral_norm (fun l => integrableOn_unit_cube (by fun_prop)) (by
      simpa [n1, hFirstBound4, measureReal_def, volume_unit_box_zero] using summable_lattice_gaussian2 h.2)]
    simp only [integral_const_mul, integral_unit_cube_character]
    rw [tsum_eq_single 0 fun l hl => by simp [hl]]
    simp [z, exp_pi_i_zero]
  rw [twisted_fourier_coeff_shift h h.theta_is_theta_form (theta_period_laws h),
    h1]
  simp [z]

theorem has_deriv_at_exp_pi_i_comp {q : ℂ → ℂ} {q' τ : ℂ} (h : HasDerivAt q q' τ) :
    HasDerivAt (fun u => expPiI (q u)) (Real.pi * I * q' * expPiI (q τ)) τ := by
  rw [mul_comm]
  exact (h.const_mul _).cexp

end

theorem IsPeriodMatrix.theta_ne_zero (h : IsPeriodMatrix Ω) : theta7 Ω ≠ 0 := by
  intro e
  have := theta_zero_fourier_coeff h 0
  rw [e] at this
  exact exp_pi_i_ne_zero2 _ (this.symm.trans (by simp [twistedFourierCoeff]))

theorem IsPeriodMatrix.card_independent_theta_le (h : IsPeriodMatrix Ω) {k : ℕ} (hk : k ≠ 0)
    {α : Type} [Fintype α] {F : α → RealCoordinatePair n → ℂ}
    (hF : ∀ i, IsThetaForm Ω k (F i))
    (hl : ∀ i l, twisted_translate k (integerToRealPair l) (F i) = (-1 : ℂ) ^ (k * (l.1 ⬝ᵥ l.2)) • F i)
    (hi : LinearIndependent ℂ F) : Fintype.card α ≤ k ^ Fintype.card n := by
  have one_le_I_two := fun i => period_laws_of_translation_sign (k := k) (e := fun l =>
    k * (l.1 ⬝ᵥ l.2)) (fun l e => by simp [e]) (hl i)
  have : LinearIndependent ℂ fun i (r : n → Fin k) => twistedFourierCoeff k (F i) 0 fun j => r j :=
    Fintype.linearIndependent_iff.2 fun g hg => Fintype.linearIndependent_iff.1 hi g
      (eq_zero_of_residue_coeffs_zero hk h (theta_form_sum_smul hF g)
        (ThetaPeriodLaws.sum_smul3 one_le_I_two g) fun r => by
        rw [twisted_fourier_coeff_sum_smul fun i => (hF i).continuous2]
        simpa using congrFun hg r)
  simpa using this.fintype_card_le_finrank

theorem IsPeriodMatrix.exists_smul_theta_of_level_one (h : IsPeriodMatrix Ω) {F : RealCoordinatePair n →
    ℂ} (hF : IsThetaForm Ω 1 F)
    (hl : ∀ l, twisted_translate 1 (integerToRealPair l) F = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • F) :
      ∃ c : ℂ, F = c • theta7 Ω := by
  have h1 : ∀ i : Fin 2, IsThetaForm Ω 1 (![F, theta7 Ω] i) :=
    Fin.forall_fin_two.2 ⟨hF, h.theta_is_theta_form⟩
  have h2 : ∀ i : Fin 2, ThetaPeriodLaws 1 (![F, theta7 Ω] i) :=
    Fin.forall_fin_two.2 ⟨period_laws_of_translation_sign (fun _ => id) hl,
      theta_period_laws h⟩
  have := eq_zero_of_residue_coeffs_zero (k := 1) one_ne_zero h (F := ∑ i,
    ![1, -twistedFourierCoeff 1 F 0 0] i • ![F, theta7 Ω] i)
    (by rw [Nat.cast_one]; exact theta_form_sum_smul h1 _) (by
      rw [Nat.cast_one]; exact ThetaPeriodLaws.sum_smul3 h2 _) fun r => by
      rw [Nat.cast_one, twisted_fourier_coeff_sum_smul fun i => (h1 i).continuous2,
        show (fun i => ((r i : ℕ) : ℤ)) = 0 from funext fun i => by simp]
      simp [theta_zero_fourier_coeff h, real_vector_cast_zero, exp_pi_i_zero]
  exact ⟨twistedFourierCoeff 1 F 0 0, by simpa [add_neg_eq_zero] using this⟩

theorem period_deriv_zero_of_theta_scaling {U : Set ℂ} (hU : IsOpen U) {W : ℂ → Matrix n n ℂ}
    (hW : ∀ i j, DifferentiableOn ℂ (fun u => W u i j) U) (h : ∀ u ∈ U,
      IsPeriodMatrix (W u)) {τ c : ℂ}
    (hτ : τ ∈ U) (k : ∀ a, isTorsionPair a → deriv (fun u => theta7 (W u) a) τ = c * theta7
      (W τ) a) (i j : n) :
    deriv (fun u => W u i j) τ = 0 := by
  let Φ : ℂ × (n → ℂ) × (n → ℂ) → ℂ := fun z =>
    expPiI (z.2.1 ⬝ᵥ (W z.1 *ᵥ z.2.1 + z.2.2)) * thetaSeries3 (W z.1) (W z.1 *ᵥ z.2.1 + z.2.2)
  have o : IsOpen (U ×ˢ (Set.univ : Set ((n → ℂ) × (n → ℂ)))) := hU.prod isOpen_univ
  have w (i j) : DifferentiableOn ℂ (fun z : ℂ × (n → ℂ) × (n → ℂ) => W z.1 i j) (U ×ˢ Set.univ) :=
    (hW i j).comp differentiableOn_fst fun _ hz => hz.1
  have hDiff : DifferentiableOn ℂ (fun z : ℂ × (n → ℂ) × (n → ℂ) => W z.1 *ᵥ z.2.1 + z.2.2)
      (U ×ˢ Set.univ) := differentiableOn_pi.2 fun i => by
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact (DifferentiableOn.fun_sum fun j _ => (w i j).fun_mul (by fun_prop)).fun_add (by fun_prop)
  have hAnalytic2 : AnalyticOnNhd ℂ Φ (U ×ˢ Set.univ) :=
    (analytic_on_nhd_of_differentiable_on o (differentiable_exp_pi_i.comp_differentiableOn
      (DifferentiableOn.fun_sum fun j _ => DifferentiableOn.fun_mul (by fun_prop)
        (differentiableOn_pi.1 hDiff j)))).mul (analytic_theta_series o w hDiff fun z hz => h _ hz.1)
  have e1 : (fun a : RealCoordinatePair n => fderiv ℂ Φ (τ, complexifyVector a.1, complexifyVector a.2) (1,
    0)) = fun a => c * theta7 (W τ) a :=
    Continuous.ext_on dense_torsion_pairs ((continuousOn_first_partial hAnalytic2).comp_continuous
      (f := fun a : RealCoordinatePair n => (τ, complexifyVector a.1, complexifyVector a.2)) (by
        fun_prop) fun _ => ⟨hτ, trivial⟩)
      (continuous_const.mul (h τ hτ).theta_is_theta_form.continuous2)
      fun a ha => (hasDerivAt_first_variable2 hAnalytic2 hτ (complexifyVector a.1,
        complexifyVector a.2)).deriv.symm.trans (k a ha)
  let D : Matrix n n ℂ := of fun i j => deriv (fun u => W u i j) τ
  have e2 (a : n → ℝ) : Real.pi * I * (complexifyVector a ⬝ᵥ D *ᵥ complexifyVector a) = c := by
    have d1 := hasDerivAt_weighted_cube_integral2 hU hAnalytic2 (p := fun x => (complexifyVector a, complexifyVector x))
      (by fun_prop)
      (w := fun x =>
        expPiI (-((1 : ℝ) * (complexifyVector a ⬝ᵥ complexifyVector x) + 2 *
          (intVectorComplex 0 ⬝ᵥ complexifyVector x)))) (by fun_prop) hτ
    have d2 : HasDerivAt (fun u => complexifyVector a ⬝ᵥ W u *ᵥ complexifyVector a)
      (complexifyVector a ⬝ᵥ D *ᵥ complexifyVector a) τ :=
      HasDerivAt.fun_sum fun i _ => (HasDerivAt.fun_sum fun j _ =>
        ((hW i j).hasDerivAt (hU.mem_nhds hτ)).mul_const _).const_mul _
    have d3 := d1.unique ((has_deriv_at_exp_pi_i_comp d2).congr_of_eventuallyEq
      (Filter.mem_of_superset (hU.mem_nhds hτ) fun u hu => theta_zero_fourier_coeff (h u hu) a))
    simp only [fun x => congrFun e1 (a, x), mul_left_comm _ c,
      MeasureTheory.integral_const_mul] at d3
    change c * twistedFourierCoeff 1 (theta7 (W τ)) a 0 = _ at d3
    rw [theta_zero_fourier_coeff (h τ hτ)] at d3
    exact (mul_right_cancel₀ (exp_pi_i_ne_zero2 _) d3).symm
  have c0 : c = 0 := by simpa [real_vector_cast_zero] using (e2 0).symm
  have s : D.IsSymm := IsSymm.ext fun i j => Filter.EventuallyEq.deriv_eq
    (Filter.mem_of_superset (hU.mem_nhds hτ) fun u hu => (h u hu).1.apply i j)
  exact congrFun (congrFun (symmetric_eq_zero_of_real_quad_zero s fun a => by simpa [c0] using e2 a) i) j

end ArithBounds.CoordinateBoundParameters
