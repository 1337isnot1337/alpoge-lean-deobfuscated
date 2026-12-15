/- Reading edition
Combines polynomial differentiation, projective evaluation identities and implicit
parametrization to construct complex charts whose coordinate derivatives agree with the
prescribed derivations.
-/

import P.Arithmetic.R.ReductionStepInterfaces

noncomputable section

namespace ArithmeticCore.imports

open ArithmeticCore.PluriformRegularity

namespace chart_exists_of_implicit_coordinates

open MvPolynomial ArithmeticCore.V.SchemeSetting2

section Analysis

variable {N : ℕ}

def evalDifferential (P : MvPolynomial (Fin N) ℂ) (y : Fin N → ℂ) : (Fin N → ℂ) →L[ℂ] ℂ :=
  ∑ l, eval y (pderiv l P) • ContinuousLinearMap.proj l

theorem polynomial_derivative_apply (P : MvPolynomial (Fin N) ℂ) (y v : Fin N → ℂ) :
    evalDifferential P y v = ∑ l, eval y (pderiv l P) * v l := by
  simp [evalDifferential]

theorem has_fderiv_at_eval (P : MvPolynomial (Fin N) ℂ) (y : Fin N → ℂ) :
    HasFDerivAt (fun y => eval y P) (evalDifferential P y) y := by
  induction P using MvPolynomial.induction_on
  next a =>
    have : evalDifferential (C a) y = 0 := ContinuousLinearMap.ext fun v => by simp [polynomial_derivative_apply]
    simpa [this] using hasFDerivAt_const a y
  next p q hp hq =>
    have : evalDifferential (p + q) y = evalDifferential p y + evalDifferential q y := ContinuousLinearMap.ext fun v => by
      simp [polynomial_derivative_apply, Finset.sum_add_distrib, add_mul]
    rw [this]
    exact (hp.add hq).congr_of_eventuallyEq (.of_forall fun x => by simp)
  next p k hp =>
    have : evalDifferential (p * X k) y = eval y p • ContinuousLinearMap.proj k + y k • evalDifferential p y :=
      ContinuousLinearMap.ext fun v => by
        have e : ∀ l, eval y (pderiv l (p * X k)) =
            (if k = l then eval y p else 0) + y k * eval y (pderiv l p) := by
          intro l
          rw [Derivation.leibniz, pderiv_X, Pi.single_apply]
          split_ifs <;> simp
        simp only [polynomial_derivative_apply, e, add_apply, smul_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, ite_mul,
          zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum, mul_assoc]
    rw [this]
    exact (hp.mul (hasFDerivAt_apply k y)).congr_of_eventuallyEq (.of_forall fun x => by simp)

theorem cont_diff_eval (P : MvPolynomial (Fin N) ℂ) :
    ContDiff ℂ 1 fun y : Fin N → ℂ => eval y P := by
  induction P using MvPolynomial.induction_on
  next a => simpa using contDiff_const
  next p q hp hq => simpa using hp.add hq
  next p k hp => simpa using hp.mul (contDiff_apply ℂ ℂ k)

theorem fderiv_apply_component {m : ℕ} {Φ : (Fin N → ℂ) → Fin m → ℂ} {x : Fin N → ℂ}
    (h : DifferentiableAt ℂ Φ x) (v : Fin N → ℂ) (k : Fin m) :
    fderiv ℂ Φ x v k = fderiv ℂ (fun x => Φ x k) x v := by
  have := ((hasFDerivAt_apply k (Φ x)).comp x h.hasFDerivAt).fderiv
  change _ = fderiv ℂ ((fun f : Fin m → ℂ => f k) ∘ Φ) x v
  rw [this]
  rfl

theorem surjective_of_independent_rows {m : ℕ} (f : (Fin N → ℂ) →L[ℂ] (Fin m → ℂ))
    (h : LinearIndependent ℂ fun k l => f (Pi.single l 1) k) : Function.Surjective f := by
  let A := LinearMap.toMatrix' (f : (Fin N → ℂ) →ₗ[ℂ] (Fin m → ℂ))
  have hA : A.rank = m := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card, Fintype.card_fin]
    convert h using 1
    ext k l
    simp [A, LinearMap.toMatrix'_apply]
  have : LinearMap.range (f : (Fin N → ℂ) →ₗ[ℂ] (Fin m → ℂ)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have e : (LinearMap.toMatrix' (f : (Fin N → ℂ) →ₗ[ℂ] (Fin m → ℂ))).mulVecLin =
        (f : (Fin N → ℂ) →ₗ[ℂ] (Fin m → ℂ)) := by
      rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
    have hA' := hA
    simp only [A, Matrix.rank] at hA'
    rw [e] at hA'
    rw [Module.finrank_fin_fun]
    exact hA'
  exact LinearMap.range_eq_top.1 this

end Analysis

section Values

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def chartCoordinate3 (X : ImportedModel L K) (b : Fin (X.M + 1)) (l : Fin (X.M + 1)) : K := X.x l / X.x b

theorem aeval_mul_of_is_homogeneous10 {m e : ℕ} {P : MvPolynomial (Fin m) L} (hP : P.IsHomogeneous e)
    (c : K) (f : Fin m → K) : aeval (fun l => c * f l) P = c ^ e * aeval f P := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have he := hP.degree_eq_sum_deg_support hd
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← he]
  ring

theorem derivation_aeval_eq_sum_pderiv34 {m : ℕ} (D : Derivation L K K) (f : Fin m → K) (P : MvPolynomial (Fin m) L) :
    D (aeval f P) = ∑ l, aeval f (pderiv l P) * D (f l) := by
  induction P using MvPolynomial.induction_on
  next a => simp [Derivation.map_algebraMap]
  next p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  next p k hp =>
    have e : ∀ l, aeval f (pderiv l (p * X k)) =
        (if k = l then aeval f p else 0) + f k * aeval f (pderiv l p) := by
      intro l
      rw [Derivation.leibniz, pderiv_X, Pi.single_apply]
      split_ifs <;> simp
    rw [map_mul, aeval_X, Derivation.leibniz, hp]
    simp only [e, smul_eq_mul, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum, mul_assoc]

variable {X : ImportedModel L K} {b : Fin (X.M + 1)} {y : Fin (X.M + 1) → L} {q : PrimeSpectrum (X.chart2 b)}
  {ev : compare_of_coordinate_dependence q →ₐ[L] L}

theorem has_value_constant (c : L) : HasValueAt2 X (algebraMap L K c) y c :=
  ⟨C c, 1, 0, isHomogeneous_C _ _, isHomogeneous_one _ _, by simp, by simp, by simp⟩

theorem has_value_coordinate_ratio (hb : y b = 1) (l : Fin (X.M + 1)) : HasValueAt2 X (chartCoordinate3 X b l) y (y l) :=
  ⟨MvPolynomial.X l, MvPolynomial.X b, 1, isHomogeneous_X _ _, isHomogeneous_X _ _, by simp [hb],
    by simp [chartCoordinate3], by simp [hb]⟩

section ResidueFields

variable (hEvalChar : ∀ r v, HasValueAt2 X r y v ↔ ∃ h : r ∈ compare_of_coordinate_dependence q, ev ⟨r, h⟩ = v)
include hEvalChar

theorem has_value_unique {r : K} {v v' : L} (h1 : HasValueAt2 X r y v) (h2 : HasValueAt2 X r y v') : v = v' := by
  obtain ⟨_, e1⟩ := (hEvalChar r v).1 h1
  obtain ⟨_, e2⟩ := (hEvalChar r v').1 h2
  exact e1.symm.trans e2

theorem has_value_add {r s : K} {a c : L} (h1 : HasValueAt2 X r y a) (h2 : HasValueAt2 X s y c) :
    HasValueAt2 X (r + s) y (a + c) := by
  obtain ⟨m1, e1⟩ := (hEvalChar r a).1 h1
  obtain ⟨hMem183, e2⟩ := (hEvalChar s c).1 h2
  exact (hEvalChar _ _).2 ⟨add_mem m1 hMem183, by rw [← e1, ← e2, ← map_add]; rfl⟩

theorem has_value_at_mul3 {r s : K} {a c : L} (h1 : HasValueAt2 X r y a) (h2 : HasValueAt2 X s y c) :
    HasValueAt2 X (r * s) y (a * c) := by
  obtain ⟨m1, e1⟩ := (hEvalChar r a).1 h1
  obtain ⟨hMem183, e2⟩ := (hEvalChar s c).1 h2
  exact (hEvalChar _ _).2 ⟨mul_mem m1 hMem183, by rw [← e1, ← e2, ← map_mul]; rfl⟩

theorem has_value_sum {ι : Type} (s : Finset ι) (f : ι → K) (g : ι → L)
    (h : ∀ i ∈ s, HasValueAt2 X (f i) y (g i)) : HasValueAt2 X (∑ i ∈ s, f i) y (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using has_value_constant (X := X) (y := y) (0 : L)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact has_value_add hEvalChar (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem has_value_aeval_coordinate_ratios (hb : y b = 1) (P : MvPolynomial (Fin (X.M + 1)) L) :
    HasValueAt2 X (aeval (chartCoordinate3 X b) P) y (eval y P) := by
  induction P using MvPolynomial.induction_on
  next a => simpa using has_value_constant (X := X) (y := y) a
  next p q hp hq => simpa using has_value_add hEvalChar hp hq
  next p k hp => simpa using has_value_at_mul3 hEvalChar hp (has_value_coordinate_ratio hb k)

end ResidueFields

end Values

end chart_exists_of_implicit_coordinates

theorem chart_exists_of_implicit_coordinates : ComplexCoordinateChartReduction := by
  intro equations implicit dual_joint_package hDualCore K _ _ X n b y D z T hTraceHeight hXAux hy hyb hDual hz hCoeff hT
  obtain ⟨s, r, G, hdim, hhom, hEqns, hloc⟩ := equations K X n hTraceHeight hXAux
  obtain ⟨μ, hind, h, hh, hLocal⟩ := hloc y hy
  simp only [HasValueAt2] at hz hCoeff hT
  choose chartData9 basePolys2 eqns2 hSplit5 hGZero2 hEstimate11 hDomainAux4 hzeq hzAux2 using hz
  choose dataFamily2 BoundedRelationPrimeExtension HD hDEq2 hGEstimate2 hComp22 hDomainCond hDExpand hValEq3 using hCoeff
  choose pointT GT uniformHeightOrSubspace eT hG4 hHT hPointwise19 hTEq hVZero using hT
  let goodSet : Set (Fin (X.M + 1) → ℂ) := {y' | MvPolynomial.eval y' h ≠ 0 ∧
    (∀ i, MvPolynomial.eval y' (eqns2 i) ≠ 0) ∧ (∀ i l, MvPolynomial.eval y' (HD i l) ≠ 0) ∧
    ∀ t : T, MvPolynomial.eval y' (uniformHeightOrSubspace t.1 t.2) ≠ 0}
  have hOpen : IsOpen goodSet := by
    have c := fun P : MvPolynomial (Fin (X.M + 1)) ℂ => MvPolynomial.continuous_eval P
    simp only [goodSet, Set.ofPred_and, Set.ofPred_forall]
    exact (isOpen_ne_fun (c h) continuous_const).inter
      ((isOpen_iInter_of_finite fun i => isOpen_ne_fun (c _) continuous_const).inter
      ((isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun l =>
        isOpen_ne_fun (c _) continuous_const).inter
      (isOpen_iInter_of_finite fun t => isOpen_ne_fun (c _) continuous_const)))
  have hMemInterpretation : y ∈ goodSet := ⟨hh, hDomainAux4, hDomainCond, fun t => hPointwise19 t.1 t.2⟩
  let Φ : Fin (r + 1) → (Fin (X.M + 1) → ℂ) → ℂ :=
    Fin.cons (fun y' => y' b - 1) fun a y' => MvPolynomial.eval y' (G (μ a))
  let F : (Fin (X.M + 1) → ℂ) → Fin (r + 1) → ℂ := fun y' k => Φ k y'
  let ζ : (Fin (X.M + 1) → ℂ) → Fin n → ℂ :=
    fun y' j => MvPolynomial.eval y' (basePolys2 j) / MvPolynomial.eval y' (eqns2 j)
  have hΦ : ∀ k y', HasFDerivAt (Φ k) ((Fin.cons (ContinuousLinearMap.proj b)
      (fun a => chart_exists_of_implicit_coordinates.evalDifferential (G (μ a)) y') :
        Fin (r + 1) → ((Fin (X.M + 1) → ℂ) →L[ℂ] ℂ)) k) y' := by
    intro k y'
    refine Fin.cases ?_ (fun a => ?_) k
    · simpa [Φ] using (hasFDerivAt_apply b y').sub_const 1
    · simpa [Φ] using chart_exists_of_implicit_coordinates.has_fderiv_at_eval (G (μ a)) y'
  have hFContDiff : ContDiff ℂ 1 F := by
    refine contDiff_pi.2 fun k => ?_
    refine Fin.cases ?_ (fun a => ?_) k
    · simpa [F, Φ] using (contDiff_apply ℂ ℂ b).sub contDiff_const
    · simpa [F, Φ] using chart_exists_of_implicit_coordinates.cont_diff_eval (G (μ a))
  have hZetaContDiffOn : ContDiffOn ℂ 1 ζ goodSet := contDiffOn_pi.2 fun j =>
    (chart_exists_of_implicit_coordinates.cont_diff_eval (basePolys2 j)).contDiffOn.div
      (chart_exists_of_implicit_coordinates.cont_diff_eval (eqns2 j)).contDiffOn fun y' hy' => hy'.2.1 j
  have hF0 : ∀ y', F y' = 0 ↔ y' b = 1 ∧ ∀ a, MvPolynomial.eval y' (G (μ a)) = 0 := by
    intro y'
    simp [F, Φ, funext_iff, Fin.forall_fin_succ, sub_eq_zero]
  have hZeroLocus : ∀ y' ∈ goodSet, F y' = 0 → IsProjectivePoint X y' := by
    intro y' hy' hF
    obtain ⟨hb', hG⟩ := (hF0 y').1 hF
    refine (hEqns y').2 ⟨fun h0 => by simp [h0] at hb', fun j => ?_⟩
    have hle : Ideal.span (Set.range fun a => G (μ a)) ≤ RingHom.ker (MvPolynomial.eval y') :=
      Ideal.span_le.2 (by rintro _ ⟨a, rfl⟩; exact hG a)
    have := (RingHom.mem_ker).1 (hle (hLocal j))
    rw [MvPolynomial.eval_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hy'.1
  have key : ∀ y' ∈ goodSet, IsProjectivePoint X y' → y' b = 1 → ∀ i, ∃ v : Fin (X.M + 1) → ℂ,
      fderiv ℂ F y' v = 0 ∧ fderiv ℂ ζ y' v = Pi.single i 1 ∧
        ∀ l, HasValueAt2 X (D i (X.x l / X.x b)) y' (v l) := by
    intro y' hy' hyPrime3 hb' i
    obtain ⟨q, ev, -, hEvalChar⟩ := dual_joint_package ℂ K X y' b hyPrime3 (by rw [hb']; exact one_ne_zero)
    have hx : X.x = fun l => X.x b * chart_exists_of_implicit_coordinates.chartCoordinate3 X b l :=
      funext fun l => (mul_div_cancel₀ _ (X.x_ne b)).symm
    have hHomogEval : ∀ (P : MvPolynomial (Fin (X.M + 1)) ℂ) e, P.IsHomogeneous e →
        MvPolynomial.aeval X.x P =
          X.x b ^ e * MvPolynomial.aeval (chart_exists_of_implicit_coordinates.chartCoordinate3 X b) P := by
      intro P e hP
      conv_lhs => rw [hx]
      exact chart_exists_of_implicit_coordinates.aeval_mul_of_is_homogeneous10 hP _ _
    let v : Fin (X.M + 1) → ℂ := fun l =>
      MvPolynomial.eval y' (BoundedRelationPrimeExtension i l) / MvPolynomial.eval y' (HD i l)
    have hWitness : ∀ l, HasValueAt2 X (D i (chart_exists_of_implicit_coordinates.chartCoordinate3 X b l)) y' (v l) := fun l =>
      ⟨BoundedRelationPrimeExtension i l, HD i l, hDEq2 i l, hGEstimate2 i l, hComp22 i l, by simpa using hy'.2.2.1 i l, hDExpand i l,
        by simp [v]⟩
    have hChart := chart_exists_of_implicit_coordinates.has_value_aeval_coordinate_ratios hEvalChar hb'
    have hchain : ∀ P, HasValueAt2 X (D i (MvPolynomial.aeval (chart_exists_of_implicit_coordinates.chartCoordinate3 X b) P)) y'
        (∑ l, MvPolynomial.eval y' (MvPolynomial.pderiv l P) * v l) := fun P => by
      rw [chart_exists_of_implicit_coordinates.derivation_aeval_eq_sum_pderiv34]
      exact chart_exists_of_implicit_coordinates.has_value_sum hEvalChar _ _ _ fun l _ =>
        chart_exists_of_implicit_coordinates.has_value_at_mul3 hEvalChar (hChart _) (hWitness l)
    have hZeroValue : HasValueAt2 X (0 : K) y' 0 := by
      simpa using chart_exists_of_implicit_coordinates.has_value_constant (X := X) (y := y') (0 : ℂ)
    have ha : ∀ a, ∑ l, MvPolynomial.eval y' (MvPolynomial.pderiv l (G (μ a))) * v l = 0 := by
      intro a
      obtain ⟨e, he⟩ := hhom (μ a)
      have h0 : MvPolynomial.aeval X.x (G (μ a)) = 0 :=
        (hDualCore K X).1 _ e he fun y'' hMem => by
        simpa using ((hEqns y'').1 hMem).2 (μ a)
      have h1 : MvPolynomial.aeval (chart_exists_of_implicit_coordinates.chartCoordinate3 X b) (G (μ a)) = 0 := by
        rw [hHomogEval _ e he] at h0
        exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (X.x_ne b))
      have := hchain (G (μ a))
      rw [h1, map_zero] at this
      exact chart_exists_of_implicit_coordinates.has_value_unique hEvalChar this hZeroValue
    have hvb : v b = 0 := by
      have : chart_exists_of_implicit_coordinates.chartCoordinate3 X b b = 1 := div_self (X.x_ne b)
      have h2 := hWitness b
      rw [this, Derivation.map_one_eq_zero] at h2
      exact chart_exists_of_implicit_coordinates.has_value_unique hEvalChar h2 hZeroValue
    have hc : ∀ j, (if i = j then 1 else 0) * MvPolynomial.eval y' (eqns2 j) +
        ζ y' j * ∑ l, MvPolynomial.eval y' (MvPolynomial.pderiv l (eqns2 j)) * v l =
          ∑ l, MvPolynomial.eval y' (MvPolynomial.pderiv l (basePolys2 j)) * v l := by
      intro j
      have hValueAt : HasValueAt2 X (z j) y' (ζ y' j) :=
        ⟨basePolys2 j, eqns2 j, hSplit5 j, hGZero2 j, hEstimate11 j, by simpa using hy'.2.1 j, hzeq j, by simp [ζ]⟩
      have hAevalNeZero : MvPolynomial.aeval (chart_exists_of_implicit_coordinates.chartCoordinate3 X b) (eqns2 j) ≠ 0 := fun h0 =>
        hy'.2.1 j (chart_exists_of_implicit_coordinates.has_value_unique hEvalChar (hChart (eqns2 j)) (h0 ▸ hZeroValue))
      have heq : z j * MvPolynomial.aeval (chart_exists_of_implicit_coordinates.chartCoordinate3 X b) (eqns2 j) =
          MvPolynomial.aeval (chart_exists_of_implicit_coordinates.chartCoordinate3 X b) (basePolys2 j) := by
        rw [hzeq j, hHomogEval _ _ (hGZero2 j), hHomogEval _ _ (hEstimate11 j),
          mul_div_mul_left _ _ (pow_ne_zero _ (X.x_ne b)), div_mul_cancel₀ _ hAevalNeZero]
      have hδ : HasValueAt2 X (D i (z j)) y' (if i = j then 1 else 0) := by
        rw [hDual.1 i j]
        split_ifs
        · simpa using chart_exists_of_implicit_coordinates.has_value_constant (X := X) (y := y') (1 : ℂ)
        · exact hZeroValue
      have hL := chart_exists_of_implicit_coordinates.has_value_add hEvalChar (chart_exists_of_implicit_coordinates.has_value_at_mul3 hEvalChar hValueAt (hchain (eqns2 j)))
        (chart_exists_of_implicit_coordinates.has_value_at_mul3 hEvalChar (hChart (eqns2 j)) hδ)
      have hD := congrArg (D i) heq
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hD
      rw [hD] at hL
      have := chart_exists_of_implicit_coordinates.has_value_unique hEvalChar hL (hchain (basePolys2 j))
      linear_combination this
    refine ⟨v, ?_, ?_, hWitness⟩
    · have hFDiff : DifferentiableAt ℂ F y' := hFContDiff.differentiable one_ne_zero y'
      funext k
      rw [chart_exists_of_implicit_coordinates.fderiv_apply_component hFDiff]
      refine Fin.cases ?_ (fun a => ?_) k
      · show fderiv ℂ (Φ 0) y' v = 0
        rw [(hΦ 0 y').fderiv]
        simpa using hvb
      · show fderiv ℂ (Φ a.succ) y' v = 0
        rw [(hΦ _ y').fderiv]
        simpa [chart_exists_of_implicit_coordinates.polynomial_derivative_apply] using ha a
    · have hZetaDiff : DifferentiableAt ℂ ζ y' :=
        (hZetaContDiffOn.differentiableOn one_ne_zero).differentiableAt (hOpen.mem_nhds hy')
      funext j
      rw [chart_exists_of_implicit_coordinates.fderiv_apply_component hZetaDiff]
      have hd : HasFDerivAt (fun x => ζ x j) (fderiv ℂ (fun x => ζ x j) y') y' :=
        (differentiableAt_pi.1 hZetaDiff j).hasFDerivAt
      have h1 := hd.mul (chart_exists_of_implicit_coordinates.has_fderiv_at_eval (eqns2 j) y')
      have h2 : HasFDerivAt (fun x => MvPolynomial.eval x (basePolys2 j))
          (ζ y' j • chart_exists_of_implicit_coordinates.evalDifferential (eqns2 j) y' +
            MvPolynomial.eval y' (eqns2 j) • fderiv ℂ (fun x => ζ x j) y') y' := by
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [hOpen.mem_nhds hy'] with x hx
        exact (div_mul_cancel₀ _ (hx.2.1 j)).symm
      have h3 := congrArg (· v) (h2.unique (chart_exists_of_implicit_coordinates.has_fderiv_at_eval (basePolys2 j) y'))
      simp only [add_apply, smul_apply, smul_eq_mul,
        chart_exists_of_implicit_coordinates.polynomial_derivative_apply] at h3
      have h4 := hc j
      have hH := hy'.2.1 j
      have h5 : MvPolynomial.eval y' (eqns2 j) *
          (fderiv ℂ (fun x => ζ x j) y' v - if i = j then 1 else 0) = 0 := by
        linear_combination h3 - h4
      rcases mul_eq_zero.1 h5 with h0 | h0
      · exact absurd h0 hH
      rw [sub_eq_zero] at h0
      rw [h0, Pi.single_apply]
      simp [eq_comm]
  have hsurj : Function.Surjective (fderiv ℂ F y) := by
    apply chart_exists_of_implicit_coordinates.surjective_of_independent_rows
    have hrows : (fun k l => fderiv ℂ F y (Pi.single l 1) k) =
        Fin.cons (fun l => (Pi.single l (1 : ℂ) : Fin (X.M + 1) → ℂ) b)
          (fun a l => MvPolynomial.eval y (MvPolynomial.pderiv l (G (μ a)))) := by
      funext k l
      rw [chart_exists_of_implicit_coordinates.fderiv_apply_component (hFContDiff.differentiable one_ne_zero y)]
      refine Fin.cases ?_ (fun a => ?_) k
      · show fderiv ℂ (Φ 0) y _ = _
        rw [(hΦ 0 y).fderiv]
        simp
      · show fderiv ℂ (Φ a.succ) y _ = _
        rw [(hΦ _ y).fderiv]
        simp [chart_exists_of_implicit_coordinates.polynomial_derivative_apply, Pi.single_apply]
    rw [hrows, linearIndependent_finCons]
    refine ⟨hind, fun hmem => ?_⟩
    have hE : ∀ u ∈ Submodule.span ℂ
        (Set.range fun a l => MvPolynomial.eval y (MvPolynomial.pderiv l (G (μ a)))),
        ∑ l, u l * y l = 0 := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨a, rfl⟩ := hu
        obtain ⟨e, he⟩ := hhom (μ a)
        have := congrArg (MvPolynomial.eval y) he.sum_X_mul_pderiv
        simpa [map_sum, mul_comm, ((hEqns y).1 hy).2 (μ a)] using this
      | zero => simp
      | add u w _ _ hu hw => simp [add_mul, Finset.sum_add_distrib, hu, hw]
      | smul c u _ hu => simp [mul_assoc, ← Finset.mul_sum, hu]
    have := hE _ hmem
    simp [Pi.single_apply, hyb] at this
  obtain ⟨U, W, ψ, hU, hW, hPsiOpen, hPsiInput, hψ, hSmallDist, hProp⟩ :=
    implicit (X.M + 1) (r + 1) n F ζ y goodSet (by omega) hOpen hMemInterpretation hFContDiff.contDiffOn hZetaContDiffOn hsurj
      (fun i => let ⟨v, h1, h2, _⟩ := key y hMemInterpretation hy hyb i; ⟨v, h1, h2⟩)
  have point : ∀ w ∈ U, IsProjectivePoint X (ψ w) ∧ ψ w b = 1 ∧ ψ w ∈ W := fun w hw =>
    ⟨hZeroLocus _ (hPsiInput (hProp w hw).1) (hProp w hw).2.1, ((hF0 _).1 (hProp w hw).2.1).1, (hProp w hw).1⟩
  refine ⟨U, W, ψ, ⟨hDual, ⟨hU, hW⟩, hψ, point, ?_, ?_, ?_, ?_⟩, hPsiOpen, ?_⟩
  · intro y' hyMem8 hyPrime3 hb'
    exact hSmallDist y' hyMem8 ((hF0 y').2 ⟨hb', fun a => ((hEqns y').1 hyPrime3).2 _⟩)
  · intro C hCOpen hC
    have hPreimageEq : {w ∈ U | ψ w ∈ C} = ζ '' (C ∩ {y' | F y' = 0}) := by
      ext w
      constructor
      · rintro ⟨hUnitAt, hPsiMem⟩
        exact ⟨ψ w, ⟨hPsiMem, (hProp w hUnitAt).2.1⟩, (hProp w hUnitAt).2.2.1⟩
      · rintro ⟨y', ⟨hYMem, hF⟩, rfl⟩
        obtain ⟨w, hw, rfl⟩ := hSmallDist y' (hCOpen hYMem) hF
        rw [(hProp w hw).2.2.1]
        exact ⟨hw, hYMem⟩
    rw [hPreimageEq]
    exact (hC.inter_right (isClosed_eq hFContDiff.continuous continuous_const)).image_of_continuousOn
      (hZetaContDiffOn.continuousOn.mono fun y' hy' => hPsiInput (hCOpen hy'.1))
  · intro w hw i
    have h1 := congrFun (hProp w hw).2.2.1 i
    exact ⟨basePolys2 i, eqns2 i, hSplit5 i, hGZero2 i, hEstimate11 i, by simpa using (hPsiInput (hProp w hw).1).2.1 i, hzeq i,
      by rw [← h1]; simp [ζ]⟩
  · intro w hw i l
    obtain ⟨v, hVSpec, hVBound, hWitness⟩ := key (ψ w) (hPsiInput (hProp w hw).1) (point w hw).1 (point w hw).2.1 i
    rw [(hProp w hw).2.2.2 (Pi.single i 1) v hVSpec hVBound]
    exact hWitness l
  · intro t ht w hw
    exact ⟨_, GT t ht, uniformHeightOrSubspace t ht, eT t ht, hG4 t ht, hHT t ht,
      by simpa using (hPsiInput (hProp w hw).1).2.2.2 ⟨t, ht⟩, hTEq t ht, rfl⟩

end ArithmeticCore.imports
