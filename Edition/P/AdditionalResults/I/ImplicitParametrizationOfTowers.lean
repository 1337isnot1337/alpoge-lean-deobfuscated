/- Reading edition
Computes derivatives through the exponential parameter map, shows triangular Jacobian
minors are diagonal products, and combines these with bordered determinant identities to
prove local implicit parametrization and modelling of bordered Jacobians.
-/

import P.AdditionalResults.T.TowerArgumentStatementInterfaces

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.F

namespace ThetaDeterminant

noncomputable section

open Filter Topology
open scoped ContDiff

theorem analyticAt_arg {N ℓ : ℕ} (π : PointFamilyParameters ℓ) (m : ℕ) (y : X N ℓ) :
    AnalyticAt ℂ (fun y' : X N ℓ => π.arg m y') y := by
  unfold PointFamilyParameters.arg PointFamilyParameters.nu2 hIdem4
  have hCoordAnalytic : ∀ i : Fin ℓ, AnalyticAt ℂ (fun y' : X N ℓ => y'.2 i) y := fun i =>
    ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℂ (Fin N → ℂ) (Fin ℓ → ℂ))).analyticAt y
  refine analyticAt_const.prod ((AnalyticAt.pi fun j => ?_).prod analyticAt_fst)
  refine analyticAt_const.mul (AnalyticAt.cexp' (analyticAt_const.mul ?_))
  exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (hCoordAnalytic i)

theorem differentiableAt_arg {N ℓ : ℕ} (π : PointFamilyParameters ℓ) (m : ℕ) (y : X N ℓ) :
    DifferentiableAt ℂ (fun y' : X N ℓ => π.arg m y') y :=
  (analyticAt_arg π m y).differentiableAt

def twistedDirectionalDeriv {N ℓ : ℕ} (π : PointFamilyParameters ℓ) (Q : π.W N → ℂ) (v : X N ℓ) (w : π.W N) : ℂ :=
  fderiv ℂ Q w ((0 : Fin π.r → ℂ),
    (fun j => w.2.1 j * (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)), v.1)

theorem hasDerivAt_arg_line {N ℓ : ℕ} (π : PointFamilyParameters ℓ) (m : ℕ) (y v : X N ℓ) :
    HasDerivAt (fun u : ℂ => π.arg m (y + u • v))
      (((0 : Fin π.r → ℂ), (fun j => π.nu2 m y.2 j *
        (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)), v.1) : π.W N) 0 := by
  show HasDerivAt (fun u : ℂ => (π.lam m, π.nu2 m (y + u • v).2, (y + u • v).1)) _ 0
  refine (hasDerivAt_const (0 : ℂ) (π.lam m)).prodMk (HasDerivAt.prodMk ?_ ?_)
  · rw [hasDerivAt_pi]
    intro j
    have hExpForm : ∀ u : ℂ, π.nu2 m (y + u • v).2 j =
        π.c m j * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (∑ l, ((π.κ j l : ℚ) : ℂ) * y.2 l)
          + u * (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)) := by
      intro u
      simp only [PointFamilyParameters.nu2, hIdem4, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      congr 2
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    have h := ((((hasDerivAt_id (0 : ℂ)).mul_const
      (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)).const_add
      (2 * (Real.pi : ℂ) * Complex.I * (∑ l, ((π.κ j l : ℚ) : ℂ) * y.2 l))).cexp).const_mul
      (π.c m j)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall hExpForm)
    simp [PointFamilyParameters.nu2, hIdem4]
    ring
  · simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v.1).const_add y.1

theorem fderiv_comp_arg {N ℓ : ℕ} (π : PointFamilyParameters ℓ) (m : ℕ) (Q : π.W N → ℂ) (y v : X N ℓ)
    (hQ : DifferentiableAt ℂ Q (π.arg m y)) :
    fderiv ℂ (fun y' => Q (π.arg m y')) y v = twistedDirectionalDeriv π Q v (π.arg m y) := by
  have hd : DifferentiableAt ℂ (fun y' => Q (π.arg m y')) y :=
    hQ.comp y (differentiableAt_arg π m y)
  have hDeriv22 : HasDerivAt (fun u : ℂ => y + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y
  have h1 := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hDeriv22 (by simp)
  have h2 := hQ.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_arg_line π m y v) (by simp)
  exact h1.unique h2

theorem chainDeriv_fst_only {N ℓ : ℕ} (π : PointFamilyParameters ℓ) (Q : π.W N → ℂ) (v1 : Fin N → ℂ) (w : π.W N) :
    twistedDirectionalDeriv π Q (v1, 0) w = fderiv ℂ Q w (0, 0, v1) := by
  unfold twistedDirectionalDeriv
  congr 1
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  rfl

theorem analyticAt_chainDeriv {N ℓ : ℕ} (π : PointFamilyParameters ℓ) (Q : π.W N → ℂ) (v : X N ℓ) (hQ : AnalyticAt ℂ Q 0) :
    AnalyticAt ℂ (twistedDirectionalDeriv π Q v) 0 := by
  have h1 : AnalyticAt ℂ (fderiv ℂ Q) 0 := hQ.fderiv
  have h2 : AnalyticAt ℂ (fun w : π.W N => ((0 : Fin π.r → ℂ),
      (fun j => w.2.1 j * (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)),
        v.1)) 0 := by
    refine analyticAt_const.prod ((AnalyticAt.pi fun j => ?_).prod analyticAt_const)
    exact (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin π.p => ℂ) j).comp
      ((ContinuousLinearMap.fst ℂ (Fin π.p → ℂ) (Fin N → ℂ)).comp
      (ContinuousLinearMap.snd ℂ (Fin π.r → ℂ) ((Fin π.p → ℂ) × (Fin N → ℂ))))).analyticAt _).mul
        analyticAt_const
  have h3 := (ContinuousLinearMap.id ℂ (π.W N →L[ℂ] ℂ)).analyticAt_bilinear
    (fderiv ℂ Q 0, ((0 : Fin π.r → ℂ),
      (fun j => (0 : π.W N).2.1 j * (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)),
        v.1))
  exact AnalyticAt.comp (f := fun w : π.W N => (fderiv ℂ Q w, ((0 : Fin π.r → ℂ),
      (fun j => w.2.1 j * (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)),
        v.1))) h3 (h1.prod h2)

theorem eventually_arg_mem_nhds {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T PointCountHypotheses atTop) (S : SetSequence N ℓ) (π : PointFamilyParameters ℓ)
    (hB : Base T S) (hA : IsAdmissibleExtension T π S) {U : Set (π.W N)} (hU : U ∈ 𝓝 (0 : π.W N)) :
    On2 S (fun m x => π.arg m x ∈ U) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨η, hη, hBound⟩ := hB
  have hTendsto : Tendsto (fun m => T m ^ (-η)) PointCountHypotheses (𝓝 0) := (tendsto_rpow_neg_atTop hη).comp hT
  have hTendstoInv : Tendsto (fun m => T m ^ (-(1 : ℝ))) PointCountHypotheses (𝓝 0) :=
    (tendsto_rpow_neg_atTop one_pos).comp hT
  filter_upwards [hBound, hA 1, π.tendsto2 (Metric.ball_mem_nhds 0 hε), hTendsto (Iio_mem_nhds hε),
    hTendstoInv (Iio_mem_nhds hε)] with m hm1 hSmall31 hLamLt2 hTLt3 hTInvLt x hx
  have h3 : ‖π.lam m‖ < ε := by simpa using hLamLt2
  have h4 : T m ^ (-η) < ε := hTLt3
  have h5 : T m ^ (-(1 : ℝ)) < ε := hTInvLt
  apply hball
  rw [mem_ball_zero_iff]
  simp only [PointFamilyParameters.arg, Prod.norm_def]
  exact max_lt h3 (max_lt ((hSmall31 x hx).trans_lt h5) ((hm1 x hx).trans_lt h4))

theorem fderiv_earlier_direction_eq_zero {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (j k : ℕ) (hkj : k < j)
    (Q : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ)
    (w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ))
    (hPeriodic12 : ∀ᶠ w' in 𝓝 w, Q w' = Q (w'.1, w'.2.1, A.symm (bounded_specialization_none j (A w'.2.2))))
    (hQ : DifferentiableAt ℂ Q w) :
    fderiv ℂ Q w (0, 0, A.symm (basisVec2 N k)) = 0 := by
  set v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) := (0, 0, A.symm (basisVec2 N k)) with hWitness
  have hDeriv22 : HasDerivAt (fun u : ℂ => w + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add w
  have h1 := hQ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hDeriv22 (by simp)
  have hInvariant : ∀ u : ℂ, bounded_specialization_none j (A (w + u • v).2.2) = bounded_specialization_none j (A w.2.2) := by
    intro u
    funext i
    simp only [bounded_specialization_none, hWitness, Prod.snd_add, Prod.smul_snd, map_add, map_smul,
      LinearEquiv.apply_symm_apply, Pi.add_apply, Pi.smul_apply, basisVec2, smul_eq_mul]
    split_ifs with h1 h2 <;> first | rfl | omega | simp
  have hc : Tendsto (fun u : ℂ => w + u • v) (𝓝 0) (𝓝 w) := by
    simpa using hDeriv22.continuousAt.tendsto
  have hConstNear : (fun u : ℂ => Q (w + u • v)) =ᶠ[𝓝 0] fun _ => Q w := by
    filter_upwards [hc.eventually hPeriodic12] with u hu
    rw [hu, hInvariant u, hPeriodic12.self_of_nhds]
    simp [hWitness]
  have h2 : HasDerivAt (fun u : ℂ => Q (w + u • v)) 0 0 :=
    (hasDerivAt_const (0 : ℂ) (Q w)).congr_of_eventuallyEq hConstNear
  exact h1.unique h2

theorem jacobianMinor_eq_prod_diag {N ℓ s : ℕ} (π : PointFamilyParameters ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (m : ℕ) (x : X N ℓ)
    (hd : ∀ j, DifferentiableAt ℂ (P j) (π.arg m x))
    (hPeriodic12 : ∀ j : Fin s, ∀ᶠ w' in 𝓝 (π.arg m x),
      P j w' = P j (w'.1, w'.2.1, A.symm (bounded_specialization_none (j : ℕ) (A w'.2.2)))) :
    jacobianDet π A P m x = ∏ j, fderiv ℂ (P j) (π.arg m x) (0, 0, A.symm (basisVec2 N j)) := by
  have hDerivFormula : ∀ j k : Fin s, fderiv ℂ (pulledComponent π P m j) x (eliminatedDirection A k) =
      fderiv ℂ (P j) (π.arg m x) (0, 0, A.symm (basisVec2 N k)) := by
    intro j k
    rw [show pulledComponent π P m j = fun y => P j (π.arg m y) from rfl, fderiv_comp_arg π m (P j) x _ (hd j)]
    exact chainDeriv_fst_only π (P j) _ _
  unfold jacobianDet
  rw [Matrix.det_of_isUpperTriangular]
  · simp only [Matrix.of_apply, hDerivFormula]
  · intro j k hkj
    simp only [Matrix.of_apply, hDerivFormula]
    exact fderiv_earlier_direction_eq_zero A j k (by simpa using hkj) (P j) _ (hPeriodic12 j) (hd j)

def freeCoordsLinear {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) :
    X N ℓ →ₗ[ℂ] (SplitIndex N s ℓ → ℂ) where
  toFun := freeCoords A s
  map_add' z z' := by funext i; cases i <;> simp [freeCoords]
  map_smul' c z := by funext i; cases i <;> simp [freeCoords]

theorem freeCoordsLinear_apply {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) (z : X N ℓ) :
    freeCoordsLinear A s z = freeCoords A s z := rfl

theorem freeCoords_sub {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) (z z' : X N ℓ) :
    freeCoords A s (z - z') = freeCoords A s z - freeCoords A s z' :=
  map_sub (freeCoordsLinear A s) z z'

theorem freeCoords_freeDirection {N ℓ s : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (i : SplitIndex N s ℓ) :
    freeCoords A s (freeDirection2 A s i) = Pi.single i 1 := by
  funext i'
  cases i with
  | inl k =>
    cases i' with
    | inl k' =>
      simp only [freeCoords, freeDirection2, Sum.elim_inl, LinearEquiv.apply_symm_apply, basisVec2, Pi.single_apply,
        Sum.inl.injEq]
      by_cases hk : k' = k
      · subst hk; simp
      · rw [if_neg hk, if_neg]
        intro h
        apply hk
        ext
        omega
    | inr l => simp [freeCoords, freeDirection2]
  | inr l =>
    cases i' with
    | inl k' => simp [freeCoords, freeDirection2]
    | inr l' => simp [freeCoords, freeDirection2, basisVec2, Pi.single_apply, Fin.ext_iff]

theorem eq_sum_smul_of_proj_eq_zero {N ℓ s : ℕ} (hs : s ≤ N) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (d : X N ℓ)
    (hd : freeCoords A s d = 0) : ∃ c : Fin s → ℂ, d = ∑ k : Fin s, c k • eliminatedDirection (ℓ := ℓ) A k := by
  have h2 : d.2 = 0 := by funext l; exact congrFun hd (Sum.inr l)
  have h1 : ∀ i : Fin N, s ≤ (i : ℕ) → A d.1 i = 0 := by
    intro i hi
    have := congrFun hd (Sum.inl ⟨i - s, by omega⟩)
    simp only [freeCoords, Sum.elim_inl, Pi.zero_apply] at this
    convert this using 2
    ext
    simp only
    omega
  refine ⟨fun k => A d.1 ⟨k, by omega⟩, ?_⟩
  ext1
  · apply A.injective
    simp only [Prod.fst_sum, Prod.smul_fst, eliminatedDirection, map_sum, map_smul, LinearEquiv.apply_symm_apply]
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, basisVec2, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hi : (i : ℕ) < s
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp
      · intro k _ hk
        rw [if_neg]
        intro h
        exact hk (Fin.ext h.symm)
      · simp
    · rw [h1 i (by omega), Finset.sum_eq_zero]
      intro k _
      rw [if_neg]
      have := k.isLt
      omega
  · simp [h2, eliminatedDirection, Prod.snd_sum]

theorem bordered_det_eq_mul_det {V : Type} [AddCommGroup V] [Module ℂ V] {s : ℕ} (h : V →ₗ[ℂ] ℂ)
    (L : Fin s → V →ₗ[ℂ] ℂ) (u : Fin s → V) (v0 w : V) (c : Fin s → ℂ)
    (hWitness : v0 = w - ∑ k, c k • u k) (hw : ∀ j, L j w = 0) :
    (Matrix.of fun a b : Option (Fin s) =>
      a.elim (h (b.elim v0 u)) fun j => L j (b.elim v0 u)).det =
      h w * (Matrix.of fun j k : Fin s => L j (u k)).det := by
  classical
  let M₀ : Matrix (Option (Fin s)) (Option (Fin s)) ℂ :=
    Matrix.of fun a b => a.elim (h (b.elim w u)) fun j => L j (b.elim w u)
  let B : Matrix (Option (Fin s)) (Option (Fin s)) ℂ :=
    Matrix.of fun b' b => b.elim (b'.elim 1 fun k => -c k) fun k => if b' = some k then 1 else 0
  have hM : (Matrix.of fun a b : Option (Fin s) =>
      a.elim (h (b.elim v0 u)) fun j => L j (b.elim v0 u)) = M₀ * B := by
    ext a b
    simp only [Matrix.mul_apply, M₀, B, Matrix.of_apply, Fintype.sum_option]
    cases a <;> cases b <;>
      simp [hWitness, map_sum, map_smul, Finset.sum_neg_distrib, mul_comm, sub_eq_add_neg]
  have hB : B.det = 1 := by
    rw [← Matrix.det_submatrix_equiv_self (finSuccEquiv s) B, Matrix.det_succ_row_zero,
      Fin.sum_univ_succ]
    have hsub : ((B.submatrix (finSuccEquiv s) (finSuccEquiv s)).submatrix Fin.succ
        (Fin.succAbove 0)) = 1 := by
      ext i j
      simp [B, Matrix.one_apply]
    rw [hsub]
    simp [B]
  have hDetFactor : M₀.det = h w * (Matrix.of fun j k : Fin s => L j (u k)).det := by
    rw [← Matrix.det_submatrix_equiv_self (finSuccEquiv s) M₀, Matrix.det_succ_column_zero,
      Fin.sum_univ_succ]
    have hsub : ((M₀.submatrix (finSuccEquiv s) (finSuccEquiv s)).submatrix (Fin.succAbove 0)
        Fin.succ) = Matrix.of fun j k : Fin s => L j (u k) := by
      ext i j
      simp [M₀]
    rw [hsub]
    simp [M₀, hw]
  rw [hM, Matrix.det_mul, hB, mul_one, hDetFactor]

theorem exists_implicit_parametrization {N ℓ s : ℕ} (π : PointFamilyParameters ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (hs : s ≤ N) (m : ℕ) (x : X N ℓ)
    (hP : ∀ j, AnalyticAt ℂ (P j) (π.arg m x)) (hDataZ : ∀ j, P j (π.arg m x) = 0)
    (hIndexJ : jacobianDet π A P m x ≠ 0) :
    ∃ Ψ : (SplitIndex N s ℓ → ℂ) → X N ℓ, AnalyticAt ℂ Ψ 0 ∧ Ψ 0 = x ∧
        Function.Injective (fderiv ℂ Ψ 0) ∧
        (∀ᶠ y in 𝓝 0, Ψ y ∈ scaledOrbitSet π P m ∧ freeCoords A s (Ψ y) = freeCoords A s x + y) ∧
        ∀ (h : X N ℓ →ₗ[ℂ] ℂ) (i : SplitIndex N s ℓ), ∀ᶠ y in 𝓝 0,
          fderiv ℂ (fun y' => h (Ψ y')) y (Pi.single i 1) * jacobianDet π A P m (Ψ y) =
            borderedJacobian π A P h m i (Ψ y) := by
  classical
  have hAnalytic2 : ∀ j, AnalyticAt ℂ (pulledComponent π P m j) x := fun j => (hP j).comp (analyticAt_arg π m x)
  let linProj : X N ℓ →L[ℂ] (SplitIndex N s ℓ → ℂ) := LinearMap.toContinuousLinearMap (freeCoordsLinear A s)
  have hLinApply : ∀ z, linProj z = freeCoords A s z := fun z => rfl
  let F : X N ℓ → (Fin s → ℂ) × (SplitIndex N s ℓ → ℂ) := fun z => (fun j => pulledComponent π P m j z, linProj z)
  have hFApply : ∀ z, F z = (fun j => pulledComponent π P m j z, freeCoords A s z) := fun z => rfl
  have hFa : AnalyticAt ℂ F x := (AnalyticAt.pi hAnalytic2).prod (linProj.analyticAt x)
  let F' : X N ℓ →L[ℂ] (Fin s → ℂ) × (SplitIndex N s ℓ → ℂ) :=
    (ContinuousLinearMap.pi fun j => fderiv ℂ (pulledComponent π P m j) x).prod linProj
  have hF' : HasFDerivAt F F' x :=
    (hasFDerivAt_pi.2 fun j => (hAnalytic2 j).differentiableAt.hasFDerivAt).prodMk linProj.hasFDerivAt
  have hInjDeriv : ∀ v : X N ℓ, freeCoords A s v = 0 → (∀ j, fderiv ℂ (pulledComponent π P m j) x v = 0) → v = 0 := by
    intro v hb hj
    obtain ⟨c, hd⟩ := eq_sum_smul_of_proj_eq_zero hs A v hb
    have hMulVecZero : Matrix.mulVec (Matrix.of fun j k : Fin s => fderiv ℂ (pulledComponent π P m j) x (eliminatedDirection A k)) c = 0 := by
      funext j
      have := hj j
      rw [hd] at this
      simp only [map_sum, map_smul, smul_eq_mul] at this
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hc0 := Matrix.eq_zero_of_mulVec_eq_zero hIndexJ hMulVecZero
    rw [hd, hc0]
    simp
  have hinj : Function.Injective (F' : X N ℓ →ₗ[ℂ] (Fin s → ℂ) × (SplitIndex N s ℓ → ℂ)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hWitness
    simp only [ContinuousLinearMap.coe_coe, F', ContinuousLinearMap.prod_apply,
      Prod.mk_eq_zero] at hWitness
    exact hInjDeriv v hWitness.2 fun j => congrFun hWitness.1 j
  have hdim : Module.finrank ℂ (X N ℓ) =
      Module.finrank ℂ ((Fin s → ℂ) × (SplitIndex N s ℓ → ℂ)) := by
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      Fintype.card_sum]
    omega
  let e : X N ℓ ≃L[ℂ] (Fin s → ℂ) × (SplitIndex N s ℓ → ℂ) :=
    (LinearMap.linearEquivOfInjective _ hinj hdim).toContinuousLinearEquiv
  have he : (e : X N ℓ →L[ℂ] (Fin s → ℂ) × (SplitIndex N s ℓ → ℂ)) = F' := by
    exact ContinuousLinearMap.ext fun v => rfl
  have hFDeriv : HasFDerivAt F (e : X N ℓ →L[ℂ] (Fin s → ℂ) × (SplitIndex N s ℓ → ℂ)) x := he ▸ hF'
  have hFc : ContDiffAt ℂ ω F x := hFa.contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let G := hFc.localInverse hFDeriv hn
  have hGAnalytic : AnalyticAt ℂ G (F x) := (hFc.to_localInverse hFDeriv hn).analyticAt
  have hGLeftInv : G (F x) = x := hFc.localInverse_apply_image hFDeriv hn
  have hRightInv : ∀ᶠ q in 𝓝 (F x), F (G q) = q :=
    (hFc.hasStrictFDerivAt' hFDeriv hn).eventually_right_inverse
  let Ψ : (SplitIndex N s ℓ → ℂ) → X N ℓ := fun y => G (F x + ((0 : Fin s → ℂ), y))
  have hFx : F x = ((0 : Fin s → ℂ), freeCoords A s x) := by
    rw [hFApply]
    congr 1
    funext j
    exact hDataZ j
  have hTendstoShift : Tendsto (fun y : SplitIndex N s ℓ → ℂ => F x + ((0 : Fin s → ℂ), y)) (𝓝 0) (𝓝 (F x)) := by
    have : Continuous (fun y : SplitIndex N s ℓ → ℂ => F x + ((0 : Fin s → ℂ), y)) := by fun_prop
    have h := this.tendsto 0
    rwa [Prod.mk_zero_zero, add_zero] at h
  have hPsiAnalytic : AnalyticAt ℂ Ψ 0 := by
    have hc : AnalyticAt ℂ (fun y : SplitIndex N s ℓ → ℂ => F x + ((0 : Fin s → ℂ), y)) 0 :=
      analyticAt_const.add (analyticAt_const.prod analyticAt_id)
    exact AnalyticAt.comp_of_eq hGAnalytic hc (by simp)
  have hPsiZero : Ψ 0 = x := by
    show G (F x + ((0 : Fin s → ℂ), (0 : SplitIndex N s ℓ → ℂ))) = x
    rw [Prod.mk_zero_zero, add_zero]
    exact hGLeftInv
  have hFPsi : ∀ᶠ y in 𝓝 (0 : SplitIndex N s ℓ → ℂ), F (Ψ y) = ((0 : Fin s → ℂ), freeCoords A s x + y) := by
    filter_upwards [hTendstoShift.eventually hRightInv] with y hy
    show F (G (F x + ((0 : Fin s → ℂ), y))) = _
    rw [hy, hFx]
    simp
  have hAnalyticNear : ∀ᶠ z in 𝓝 x, ∀ j, AnalyticAt ℂ (pulledComponent π P m j) z :=
    eventually_all.2 fun j => (hAnalytic2 j).eventually_analyticAt
  have hPsiTendsto : Tendsto Ψ (𝓝 0) (𝓝 x) := by
    have := hPsiAnalytic.continuousAt.tendsto
    rwa [hPsiZero] at this
  have hDerivPsi : ∀ᶠ y in 𝓝 (0 : SplitIndex N s ℓ → ℂ), ∀ v, freeCoords A s (fderiv ℂ Ψ y v) = v ∧
      ∀ j, fderiv ℂ (pulledComponent π P m j) (Ψ y) (fderiv ℂ Ψ y v) = 0 := by
    filter_upwards [hFPsi.eventually_nhds, hPsiAnalytic.eventually_analyticAt, hPsiTendsto.eventually hAnalyticNear]
      with y hy hya hAnalytic42 v
    have hDiff := hya.differentiableAt
    constructor
    · have h1 : (fun y' => linProj (Ψ y')) =ᶠ[𝓝 y] fun y' => freeCoords A s x + y' := by
        filter_upwards [hy] with y' hy'
        rw [hFApply] at hy'
        exact congrArg Prod.snd hy'
      have h2 := h1.fderiv_eq (𝕜 := ℂ)
      have h3 : HasFDerivAt (fun y' => linProj (Ψ y')) (linProj.comp (fderiv ℂ Ψ y)) y :=
        linProj.hasFDerivAt.comp y hDiff.hasFDerivAt
      rw [h3.fderiv, fderiv_const_add, fderiv_fun_id] at h2
      simpa [hLinApply] using congrArg (fun L => L v) h2
    · intro j
      have h1 : (fun y' => pulledComponent π P m j (Ψ y')) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hy] with y' hy'
        rw [hFApply] at hy'
        exact congrFun (congrArg Prod.fst hy') j
      have h2 := h1.fderiv_eq (𝕜 := ℂ)
      have h3 : HasFDerivAt (fun y' => pulledComponent π P m j (Ψ y'))
          ((fderiv ℂ (pulledComponent π P m j) (Ψ y)).comp (fderiv ℂ Ψ y)) y :=
        (hAnalytic42 j).differentiableAt.hasFDerivAt.comp y hDiff.hasFDerivAt
      rw [h3.fderiv, fderiv_const_apply] at h2
      simpa using congrArg (fun L => L v) h2
  refine ⟨Ψ, hPsiAnalytic, hPsiZero, ?_, ?_, ?_⟩
  · intro v v' hvEq
    have h1 := (hDerivPsi.self_of_nhds v).1
    have h2 := (hDerivPsi.self_of_nhds v').1
    rw [← h1, ← h2, hvEq]
  · filter_upwards [hFPsi] with y hy
    rw [hFApply] at hy
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hy
    exact ⟨fun j => congrFun h1 j, h2⟩
  · intro h i
    filter_upwards [hDerivPsi, hPsiAnalytic.eventually_analyticAt] with y hy hya
    have hb := (hy (Pi.single i 1)).1
    have hP0 := (hy (Pi.single i 1)).2
    have hL : fderiv ℂ (fun y' => h (Ψ y')) y (Pi.single i 1) = h (fderiv ℂ Ψ y (Pi.single i 1)) := by
      have h3 : HasFDerivAt (fun y' => h (Ψ y'))
          ((LinearMap.toContinuousLinearMap h).comp (fderiv ℂ Ψ y)) y :=
        (LinearMap.toContinuousLinearMap h).hasFDerivAt.comp y hya.differentiableAt.hasFDerivAt
      rw [h3.fderiv]
      rfl
    obtain ⟨c, hc⟩ := eq_sum_smul_of_proj_eq_zero hs A (fderiv ℂ Ψ y (Pi.single i 1) - freeDirection2 A s i)
      (by rw [freeCoords_sub, hb, freeCoords_freeDirection, sub_self])
    rw [hL]
    exact (bordered_det_eq_mul_det h (fun j => (fderiv ℂ (pulledComponent π P m j) (Ψ y) : X N ℓ →ₗ[ℂ] ℂ))
      (fun k => eliminatedDirection A k) (freeDirection2 A s i) (fderiv ℂ Ψ y (Pi.single i 1)) c
      (by rw [← hc, sub_sub_cancel]) hP0).symm

end

end ThetaDeterminant

open Filter Topology

theorem implicit_parametrization : implicitParametrization := by
  intro N ℓ s T hT S π A P hB hData16
  obtain ⟨hs, hNotMem39, hP⟩ := hData16
  have hU : {w : π.W N | ∀ j, AnalyticAt ℂ (P j) w ∧ ∀ᶠ w' in 𝓝 w,
      P j w' = P j (w'.1, w'.2.1, A.symm (bounded_specialization_none (j : ℕ) (A w'.2.2)))} ∈ 𝓝 (0 : π.W N) :=
    eventually_all.2 fun j =>
      ((hP j).1.eventually_analyticAt).and (Filter.Eventually.eventually_nhds (hP j).2.1)
  have hCover := ThetaDeterminant.eventually_arg_mem_nhds T hT S π hB hNotMem39 hU
  have hEventual : On2 S (fun m x => ∀ j, P j (π.arg m x) = 0 ∧
      fderiv ℂ (P j) (π.arg m x) (0, 0, A.symm (basisVec2 N j)) ≠ 0) := by
    filter_upwards [eventually_all.2 fun j => (hP j).2.2.2] with m hm x hx j using hm j x hx
  filter_upwards [hCover, hEventual] with m hm1 hSmall31 x hx
  have hmx := hm1 x hx
  have hIndexJ : jacobianDet π A P m x ≠ 0 := by
    rw [ThetaDeterminant.jacobianMinor_eq_prod_diag π A P m x (fun j => (hmx j).1.differentiableAt) (fun j => (hmx j).2)]
    exact Finset.prod_ne_zero_iff.2 fun j _ => (hSmall31 x hx j).2
  exact ⟨hIndexJ, ThetaDeterminant.exists_implicit_parametrization π A P hs m x (fun j => (hmx j).1) (fun j => (hSmall31 x hx j).1) hIndexJ⟩

namespace ThetaDeterminant

noncomputable section

def appendLambdas {ℓ : ℕ} (π : PointFamilyParameters ℓ) (n : ℕ) (μ : ℕ → Fin n → ℂ) (hμ : Tendsto μ PointCountHypotheses (𝓝 0)) :
    PointFamilyParameters ℓ where
  r := π.r + n
  p := π.p
  lam m := Fin.append (π.lam m) (μ m)
  c := π.c
  κ := π.κ
  neZero3 := π.neZero3
  tendsto2 := by
    refine tendsto_pi_nhds.2 fun q => ?_
    induction q using Fin.addCases with
    | left q => simpa using tendsto_pi_nhds.1 π.tendsto2 q
    | right q => simpa using tendsto_pi_nhds.1 hμ q

def borderColumn {N ℓ s : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (i : SplitIndex N s ℓ) (b : Option (Fin s)) :
    X N ℓ :=
  b.elim (freeDirection2 A s i) fun k => eliminatedDirection A k

def borderedDetModel {N ℓ s : ℕ} (π : PointFamilyParameters ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (i : SplitIndex N s ℓ) (limitPoint : Option (Fin s) → ℂ)
    (w : (Fin (π.r + (s + 1)) → ℂ) × (Fin π.p → ℂ) × (Fin N → ℂ)) : ℂ :=
  (Matrix.of fun a b : Option (Fin s) =>
    a.elim (w.1 (Fin.natAdd π.r ((finSuccEquiv s).symm b)) + limitPoint b) fun j =>
      twistedDirectionalDeriv π (P j) (borderColumn A i b) ((fun q => w.1 (Fin.castAdd (s + 1) q)), w.2.1, w.2.2)).det

theorem analyticAt_det {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : Type}
    [Fintype n] [DecidableEq n] (M : E → Matrix n n ℂ) (w0 : E)
    (hM : ∀ a b, AnalyticAt ℂ (fun w => M w a b) w0) :
    AnalyticAt ℂ (fun w => (M w).det) w0 := by
  simp only [Matrix.det_apply]
  refine Finset.analyticAt_fun_sum _ fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun a _ => hM _ _)

theorem analyticAt_borderedDetModel {N ℓ s : ℕ} (π : PointFamilyParameters ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (i : SplitIndex N s ℓ) (limitPoint : Option (Fin s) → ℂ)
    (hP : ∀ j, AnalyticAt ℂ (P j) 0) : AnalyticAt ℂ (borderedDetModel π A P i limitPoint) 0 := by
  classical
  have hAnalytic : AnalyticAt ℂ (fun w : (Fin (π.r + (s + 1)) → ℂ) × (Fin π.p → ℂ) × (Fin N → ℂ) =>
      (((fun q => w.1 (Fin.castAdd (s + 1) q)), w.2.1, w.2.2) : π.W N)) 0 := by
    refine (AnalyticAt.pi fun q => ?_).prod (AnalyticAt.prod ?_ ?_)
    · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (π.r + (s + 1)) => ℂ)
        (Fin.castAdd (s + 1) q)).comp (ContinuousLinearMap.fst ℂ (Fin (π.r + (s + 1)) → ℂ)
          ((Fin π.p → ℂ) × (Fin N → ℂ)))).analyticAt 0
    · exact ((ContinuousLinearMap.fst ℂ (Fin π.p → ℂ) (Fin N → ℂ)).comp
        (ContinuousLinearMap.snd ℂ (Fin (π.r + (s + 1)) → ℂ)
          ((Fin π.p → ℂ) × (Fin N → ℂ)))).analyticAt 0
    · exact ((ContinuousLinearMap.snd ℂ (Fin π.p → ℂ) (Fin N → ℂ)).comp
        (ContinuousLinearMap.snd ℂ (Fin (π.r + (s + 1)) → ℂ)
          ((Fin π.p → ℂ) × (Fin N → ℂ)))).analyticAt 0
  unfold borderedDetModel
  refine analyticAt_det _ 0 fun a b => ?_
  cases a with
  | none =>
    simp only [Matrix.of_apply, Option.elim_none]
    exact (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (π.r + (s + 1)) => ℂ)
      (Fin.natAdd π.r ((finSuccEquiv s).symm b))).comp
        (ContinuousLinearMap.fst ℂ (Fin (π.r + (s + 1)) → ℂ)
          ((Fin π.p → ℂ) × (Fin N → ℂ)))).analyticAt 0).add analyticAt_const
  | some j =>
    simp only [Matrix.of_apply, Option.elim_some]
    exact AnalyticAt.comp_of_eq (analyticAt_chainDeriv π (P j) (borderColumn A i b) (hP j)) hAnalytic rfl

theorem exists_tendsto_of_norm_le_one {ι : Type} [Fintype ι] (ρ : ℕ → ι → ℂ) (hρ : ∀ m, ‖ρ m‖ ≤ 1) :
    ∃ limitPoint, Tendsto ρ PointCountHypotheses (𝓝 limitPoint) := by
  obtain ⟨limitPoint, -, h⟩ := (isCompact_closedBall (0 : ι → ℂ) 1).ultrafilter_le_nhds
    (Ultrafilter.map ρ (Filter.hyperfilter ℕ)) (by
      rw [Ultrafilter.coe_map, Filter.le_principal_iff]
      exact Filter.mem_map.2 (Filter.univ_mem' fun m => by simpa using hρ m))
  refine ⟨limitPoint, ?_⟩
  rw [Ultrafilter.coe_map] at h
  exact h

end

end ThetaDeterminant

theorem bordered_jacobian_modelled : borderedJacobianModelled := by
  intro N ℓ s T hT S π A P hB hData16 h i
  classical
  obtain ⟨hs, hNotMem39, hP⟩ := hData16
  obtain ⟨γ, hGammaNe, ρ, hρ, hRhoSpec⟩ : ∃ γ : ℕ → ℂ, (∀ m, γ m ≠ 0) ∧ ∃ ρ : ℕ → Option (Fin s) → ℂ,
      (∀ m b, h m (ThetaDeterminant.borderColumn A i b) = γ m * ρ m b) ∧ ∀ m, ‖ρ m‖ ≤ 1 := by
    let a : ℕ → Option (Fin s) → ℂ := fun m b => h m (ThetaDeterminant.borderColumn A i b)
    have hNormNe : ∀ m, (if a m = 0 then 1 else ((‖a m‖ : ℝ) : ℂ)) ≠ 0 := by
      intro m
      split_ifs with hz
      · exact one_ne_zero
      · exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
    refine ⟨fun m => if a m = 0 then 1 else ((‖a m‖ : ℝ) : ℂ), hNormNe,
      fun m => (if a m = 0 then 1 else ((‖a m‖ : ℝ) : ℂ))⁻¹ • a m, fun m b => ?_, fun m => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_inv_cancel_left₀ (hNormNe m)]
    · by_cases hz : a m = 0
      · simp [hz]
      · show ‖(if a m = 0 then (1 : ℂ) else ((‖a m‖ : ℝ) : ℂ))⁻¹ • a m‖ ≤ 1
        rw [if_neg hz, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  obtain ⟨limitPoint, hForget⟩ := ThetaDeterminant.exists_tendsto_of_norm_le_one ρ hRhoSpec
  let μ : ℕ → Fin (s + 1) → ℂ := fun m q => ρ m (finSuccEquiv s q) - limitPoint (finSuccEquiv s q)
  have hμ : Tendsto μ PointCountHypotheses (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun q => ?_
    have := (tendsto_pi_nhds.1 hForget (finSuccEquiv s q)).sub_const (limitPoint (finSuccEquiv s q))
    simpa using this
  let builtFamily := ThetaDeterminant.appendLambdas π (s + 1) μ hμ
  refine ⟨builtFamily, ThetaDeterminant.borderedDetModel π A P i limitPoint, hNotMem39,
    ThetaDeterminant.analyticAt_borderedDetModel π A P i limitPoint (fun j => (hP j).1), γ, hGammaNe, ?_⟩
  have hU : {w : π.W N | ∀ j, AnalyticAt ℂ (P j) w} ∈ 𝓝 (0 : π.W N) :=
    eventually_all.2 fun j => (hP j).1.eventually_analyticAt
  filter_upwards [ThetaDeterminant.eventually_arg_mem_nhds T hT S π hB hNotMem39 hU] with m hm x hx
  have hy : ∀ᶠ y in 𝓝 x, ∀ j, AnalyticAt ℂ (P j) (π.arg m y) :=
    (ThetaDeterminant.analyticAt_arg π m x).continuousAt.tendsto.eventually
      (eventually_all.2 fun j => (hm x hx j).eventually_analyticAt)
  filter_upwards [hy] with y hy'
  let augmentedMatrix2 : Matrix (Option (Fin s)) (Option (Fin s)) ℂ := Matrix.of fun a b =>
    a.elim (ρ m b) fun j => ThetaDeterminant.twistedDirectionalDeriv π (P j) (ThetaDeterminant.borderColumn A i b) (π.arg m y)
  have hΦ : ThetaDeterminant.borderedDetModel π A P i limitPoint (builtFamily.arg m y) = augmentedMatrix2.det := by
    rw [show builtFamily.arg m y = (Fin.append (π.lam m) (μ m), π.nu2 m y.2, y.1) from rfl]
    unfold ThetaDeterminant.borderedDetModel
    congr 1
    ext a b
    cases a with
    | none => simp [augmentedMatrix2, μ]
    | some j => simp [augmentedMatrix2, PointFamilyParameters.arg]
  have hD : borderedJacobian π A P (h m) m i y = (augmentedMatrix2.updateRow none (γ m • augmentedMatrix2 none)).det := by
    unfold borderedJacobian
    congr 1
    ext a b
    cases a with
    | none =>
      simp only [Matrix.of_apply, Option.elim_none, Matrix.updateRow_self, Pi.smul_apply,
        smul_eq_mul, augmentedMatrix2]
      exact hρ m b
    | some j =>
      rw [Matrix.updateRow_ne (by simp)]
      simp only [Matrix.of_apply, Option.elim_some, augmentedMatrix2]
      exact ThetaDeterminant.fderiv_comp_arg π m (P j) y (ThetaDeterminant.borderColumn A i b) (hy' j).differentiableAt
  rw [hD, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, hΦ]

end ModularFiniteness.F
