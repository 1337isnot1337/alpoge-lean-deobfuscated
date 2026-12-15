/- Reading edition
Shows polynomial evaluation is holomorphic and that functions realizing values of r along
a chart are differentiable with partial derivatives realizing values of the derivations of
r.
-/

import P.Arithmetic.R.ReductionStepInterfaces

noncomputable section

namespace ArithmeticCore.imports

open ArithmeticCore.PluriformRegularity

namespace chart_evaluation_derivative

open MvPolynomial ArithmeticCore.V.SchemeSetting2

theorem has_value_at_unique3 (hEmbedding10 : PointEvaluationViaLocalRing) {L K : Type} [Field L] [Field K] [Algebra L K]
    {X : ImportedModel L K} {y : Fin (X.M + 1) → L} {b : Fin (X.M + 1)} (hy : IsProjectivePoint X y) (hb : y b ≠ 0)
    {r : K} {v v' : L} (h : HasValueAt2 X r y v) (h' : HasValueAt2 X r y v') : v = v' := by
  obtain ⟨q, ev, -, hiff⟩ := hEmbedding10 L K X y b hy hb
  obtain ⟨h1, rfl⟩ := (hiff r v).1 h
  obtain ⟨h2, rfl⟩ := (hiff r v').1 h'
  rfl

theorem aeval_mul_of_is_homogeneous11 {R S : Type} [CommSemiring R] [CommSemiring S] [Algebra R S] {m : ℕ}
    {φ : MvPolynomial (Fin m) R} {e : ℕ} (hφ : φ.IsHomogeneous e) (c : S) (v : Fin m → S) :
    aeval (fun l => c * v l) φ = c ^ e * aeval v φ := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hDegreeSum : ∑ i, d i = e := by
    rw [hφ.degree_eq_sum_deg_support hd]
    exact (Finset.sum_subset (Finset.subset_univ _) (by intro i _ hi; simpa using hi)).symm
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hDegreeSum]
  ring

theorem derivation_aeval_eq_sum_pderiv35 {K : Type} [Field K] [Algebra ℂ K] {m : ℕ} (D : Derivation ℂ K K)
    (u : Fin m → K) (P : MvPolynomial (Fin m) ℂ) :
    D (aeval u P) = ∑ l, aeval u (pderiv l P) * D (u l) := by
  induction P using MvPolynomial.induction_on
  next a => simp
  next p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  next p n hp =>
    have hIte : ∀ x, aeval u (if n = x then p else 0) = if n = x then aeval u p else 0 :=
      fun x => by split_ifs <;> simp
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, pderiv_X,
      Pi.single_apply]
    simp [hIte, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    ring_nf

theorem exists_has_fderiv_at_aeval_eq_sum {m : ℕ} (P : MvPolynomial (Fin m) ℂ) (y : Fin m → ℂ) :
    ∃ P' : (Fin m → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun y => aeval y P) P' y ∧
      ∀ v, P' v = ∑ l, aeval y (pderiv l P) * v l := by
  induction P using MvPolynomial.induction_on
  next a => exact ⟨0, (hasFDerivAt_const a y).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w => by simp), by simp⟩
  next p q hp hq =>
    obtain ⟨p', h1, h2⟩ := hp
    obtain ⟨q', h3, h4⟩ := hq
    exact ⟨p' + q', (h1.add h3).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => by simp),
      fun v => by simp [h2, h4, add_mul, Finset.sum_add_distrib]⟩
  next p n hp =>
    obtain ⟨p', h1, h2⟩ := hp
    refine ⟨aeval y p • ContinuousLinearMap.proj n + y n • p', ?_, fun v => ?_⟩
    · exact (h1.fun_mul (hasFDerivAt_apply n y)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w => by simp)
    · have hIte : ∀ x, eval y (if n = x then p else 0) = if n = x then eval y p else 0 :=
        fun x => by split_ifs <;> simp
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, h2, pderiv_mul, pderiv_X, Pi.single_apply]
      simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      simp [hIte, ite_mul]
      ring_nf

theorem contDiff_aeval2 {m : ℕ} (P : MvPolynomial (Fin m) ℂ) {k : WithTop ℕ∞} :
    ContDiff ℂ k (fun y : Fin m → ℂ => aeval y P) := by
  induction P using MvPolynomial.induction_on
  next a => simpa using contDiff_const (c := a)
  next p q hp hq => simpa using hp.add hq
  next p n hp => simpa using hp.mul (contDiff_apply ℂ ℂ n)


theorem chart_value_derivative_at (hEmbedding10 : PointEvaluationViaLocalRing) {K : Type} [Field K] [Algebra ℂ K] {X : ImportedModel ℂ K} {n : ℕ}
    {b : Fin (X.M + 1)} {D : Fin n → Derivation ℂ K K} {z : Fin n → K} {U : Set (Fin n → ℂ)}
    {W : Set (Fin (X.M + 1) → ℂ)} {ψ : (Fin n → ℂ) → Fin (X.M + 1) → ℂ} {S : Set (Fin n → ℂ)}
    {r : K} {g : (Fin n → ℂ) → ℂ} (hc : IsComplexCoordinateChart X b D z U W ψ) (hS : IsOpen S) (hSU : S ⊆ U)
    (hWitness : ∀ w ∈ S, HasValueAt2 X r (ψ w) (g w)) {basePoint39 : Fin n → ℂ} (hw0 : basePoint39 ∈ S) :
    ContDiffAt ℂ 1 g basePoint39 ∧ ∀ i, HasValueAt2 X (D i r) (ψ basePoint39) (fderiv ℂ g basePoint39 (Pi.single i 1)) := by
  obtain ⟨hBasePoint, hBaseSpec, -⟩ := hc.point basePoint39 (hSU hw0)
  obtain ⟨G, H, e, hG, hH, hFactor, hr, -⟩ := hWitness basePoint39 hw0
  obtain ⟨F, hF⟩ : ∃ F : (Fin n → ℂ) → ℂ, F = fun w => aeval (ψ w) G * (aeval (ψ w) H)⁻¹ :=
    ⟨_, rfl⟩
  have hOpenSet : IsOpen (S ∩ ψ ⁻¹' {y | aeval y H ≠ 0}) :=
    (hc.smooth.continuousOn.mono hSU).isOpen_inter_preimage hS
      (isOpen_ne_fun (contDiff_aeval2 H (k := 0)).continuous continuous_const)
  have hloc : g =ᶠ[nhds basePoint39] F := by
    filter_upwards [hOpenSet.mem_nhds ⟨hw0, hFactor⟩] with w hw
    obtain ⟨hPoint, hb, -⟩ := hc.point w (hSU hw.1)
    rw [hF]
    exact has_value_at_unique3 hEmbedding10 hPoint (by rw [hb]; exact one_ne_zero) (hWitness w hw.1)
      ⟨G, H, e, hG, hH, hw.2, hr, div_eq_mul_inv _ _⟩
  have hContDiff : ContDiffAt ℂ 1 ψ basePoint39 := hc.smooth.contDiffAt (hc.isOpen.1.mem_nhds (hSU hw0))
  have hFDeriv : HasFDerivAt ψ (fderiv ℂ ψ basePoint39) basePoint39 := (hContDiff.differentiableAt one_ne_zero).hasFDerivAt
  have hFc : ContDiffAt ℂ 1 F basePoint39 := by
    rw [hF]
    exact ((contDiff_aeval2 G).comp_contDiffAt basePoint39 hContDiff).mul
      (((contDiff_aeval2 H).comp_contDiffAt basePoint39 hContDiff).inv hFactor)
  refine ⟨hFc.congr_of_eventuallyEq hloc, fun i => ?_⟩
  obtain ⟨G', hGDeriv, hGDerivEq⟩ := exists_has_fderiv_at_aeval_eq_sum G (ψ basePoint39)
  obtain ⟨H', hHDeriv, hHDerivEq⟩ := exists_has_fderiv_at_aeval_eq_sum H (ψ basePoint39)
  have hGComp := hGDeriv.comp basePoint39 hFDeriv
  have hHCompDeriv := hHDeriv.comp basePoint39 hFDeriv
  have hinv := (hasFDerivAt_inv hFactor).comp basePoint39 hHCompDeriv
  have hMulDeriv := hGComp.fun_mul hinv
  set dPsi : Fin (X.M + 1) → ℂ := fderiv ℂ ψ basePoint39 (Pi.single i 1) with hdψ
  have hFDerivEq : fderiv ℂ g basePoint39 (Pi.single i 1) =
      (∑ l, aeval (ψ basePoint39) (pderiv l G) * dPsi l) * (aeval (ψ basePoint39) H)⁻¹ + aeval (ψ basePoint39) G *
        (-((aeval (ψ basePoint39) H)⁻¹ ^ 2) * ∑ l, aeval (ψ basePoint39) (pderiv l H) * dPsi l) := by
    have hCongr := hMulDeriv.congr_of_eventuallyEq (f₁ := F) (Filter.Eventually.of_forall fun w => by
      rw [hF]; rfl)
    rw [hloc.fderiv_eq, hCongr.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      Function.comp_apply, hGDerivEq, hHDerivEq, hdψ]
    ring
  obtain ⟨q, ev, -, hiff⟩ := hEmbedding10 ℂ K X (ψ basePoint39) b hBasePoint (by rw [hBaseSpec]; exact one_ne_zero)
  have hxb := X.x_ne b
  obtain ⟨u, hu⟩ : ∃ u : Fin (X.M + 1) → K, u = fun l => X.x l / X.x b := ⟨_, rfl⟩
  have hxu : (fun l => X.x b * u l) = X.x := by
    funext l; rw [hu]; field_simp
  have hA : aeval X.x G = X.x b ^ e * aeval u G := by
    rw [← aeval_mul_of_is_homogeneous11 hG, hxu]
  have hB : aeval X.x H = X.x b ^ e * aeval u H := by
    rw [← aeval_mul_of_is_homogeneous11 hH, hxu]
  have hr' : r = aeval u G * (aeval u H)⁻¹ := by
    rw [hr, hA, hB, mul_div_mul_left _ _ (pow_ne_zero _ hxb), div_eq_mul_inv]
  have hvu : ∀ l, HasValueAt2 X (u l) (ψ basePoint39) (ψ basePoint39 l) := fun l =>
    ⟨MvPolynomial.X l, MvPolynomial.X b, 1, isHomogeneous_X _ _, isHomogeneous_X _ _, by simp [hBaseSpec],
      by simp [hu], by simp [hBaseSpec]⟩
  have hDerivRel : ∀ l, HasValueAt2 X (D i (u l)) (ψ basePoint39) (dPsi l) := fun l => by
    rw [hu]; exact hc.deriv basePoint39 (hSU hw0) i l
  have hvb : HasValueAt2 X (aeval u H)⁻¹ (ψ basePoint39) (aeval (ψ basePoint39) H)⁻¹ := by
    refine ⟨MvPolynomial.X b ^ e, H, e, by simpa using (isHomogeneous_X ℂ b).pow e, hH, hFactor, ?_, ?_⟩
    · rw [map_pow, aeval_X, hB, div_mul_cancel_left₀ (pow_ne_zero _ hxb)]
    · simp [hBaseSpec]
  choose hUMem14 hEvGenerators using fun l => (hiff _ _).1 (hvu l)
  choose hDerivMem26 hEvalD2 using fun l => (hiff _ _).1 (hDerivRel l)
  obtain ⟨hmb, hDivisible⟩ := (hiff _ _).1 hvb
  let periodVals : Fin (X.M + 1) → compare_of_coordinate_dependence q := fun l => ⟨u l, hUMem14 l⟩
  let dq : Fin (X.M + 1) → compare_of_coordinate_dependence q := fun l => ⟨D i (u l), hDerivMem26 l⟩
  let invElem : compare_of_coordinate_dependence q := ⟨_, hmb⟩
  let E : compare_of_coordinate_dependence q := (∑ l, aeval periodVals (pderiv l G) * dq l) * invElem +
    aeval periodVals G * (-(invElem ^ 2) * ∑ l, aeval periodVals (pderiv l H) * dq l)
  have hcoe : ∀ P : MvPolynomial (Fin (X.M + 1)) ℂ, ((aeval periodVals P : compare_of_coordinate_dependence q) : K) = aeval u P :=
    fun P => comp_aeval_apply periodVals (compare_of_coordinate_dependence q).val P
  have hEvalEq : ∀ P : MvPolynomial (Fin (X.M + 1)) ℂ, ev (aeval periodVals P) = aeval (ψ basePoint39) P := by
    intro P; rw [comp_aeval_apply, show (fun l => ev (periodVals l)) = ψ basePoint39 from funext hEvGenerators]
  have hE : D i r = (E : K) := by
    rw [hr', Derivation.leibniz, Derivation.leibniz_inv, derivation_aeval_eq_sum_pderiv35, derivation_aeval_eq_sum_pderiv35]
    simp only [E, smul_eq_mul]
    push_cast [hcoe]
    ring
  refine (hiff _ _).2 ⟨hE ▸ E.2, ?_⟩
  have hsub : (⟨D i r, hE ▸ E.2⟩ : compare_of_coordinate_dependence q) = E := Subtype.ext hE
  rw [hsub, hFDerivEq]
  simp only [E, map_add, map_mul, map_neg, map_pow, map_sum, hEvalEq]
  rw [hDivisible]
  simp only [dq, hEvalD2]

end chart_evaluation_derivative

theorem chart_evaluation_derivative : chartDerivativeStep := by
  intro hEmbedding10 K _ _ X n b D z U W ψ S r g hc hS hSU hWitness
  exact ⟨fun w hw => (chart_evaluation_derivative.chart_value_derivative_at hEmbedding10 hc hS hSU hWitness hw).1.contDiffWithinAt,
    fun w hw i => (chart_evaluation_derivative.chart_value_derivative_at hEmbedding10 hc hS hSU hWitness hw).2 i⟩

end ArithmeticCore.imports
