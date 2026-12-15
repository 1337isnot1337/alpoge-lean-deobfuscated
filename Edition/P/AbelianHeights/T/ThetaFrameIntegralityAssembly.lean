/- Reading edition
Establishes holomorphy of polynomials in theta and frame functions, finds monic relations
for frame values over theta constants, descends coefficients to ℚ, and homogenizes them to
assemble integrality.
-/

module
public import P.AbelianHeights.S.SiegelThetaCoordinateRingFramework

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex MvPolynomial Filter Topology ThetaCoordinateModel

private theorem siegel_mem_symmetric_domain {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) :
    τ ∈ positiveImaginarySymmetricPart g := by
  have h : (τ + τᵀ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    rw [hτ.1.eq]
    exact Matrix.map_add _ Complex.add_im _ _
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [h]
  exact hτ.2.add hτ.2

private theorem poly_theta_frame_regular (hThetaFrame : thetaAndFrameLineRegularity) (hLineRegular : polynomialLineRegularity)
    {g M : ℕ} (G : MvPolynomial (ThetaCharacteristic g M ⊕ Frame g M) ℂ) :
    complexLineDifferentiable (fun τ => aeval (thetaFrameCoordinates M τ) G) ∧
      ContinuousOn (fun τ => aeval (thetaFrameCoordinates M τ) G) (positiveImaginarySymmetricPart g) :=
  hLineRegular g _ (fun s τ => thetaFrameCoordinates M τ s) (by
    rintro (c | f)
    · exact (hThetaFrame g M).1 c
    · exact (hThetaFrame g M).2 f) G

private theorem theta_frame_eval_zero_of_mul_eq_zero (hSI : siegelIdentityPrinciple) (hThetaFrame : thetaAndFrameLineRegularity)
    (hLineRegular : polynomialLineRegularity) {g M : ℕ}
    (P Q : MvPolynomial (ThetaCharacteristic g M ⊕ Frame g M) ℂ)
    (hP : ∃ τ, sourceSiegel τ ∧ aeval (thetaFrameCoordinates M τ) P ≠ 0)
    (hPQ : ∀ τ, sourceSiegel τ →
      aeval (thetaFrameCoordinates M τ) P * aeval (thetaFrameCoordinates M τ) Q = 0) :
    ∀ τ, sourceSiegel τ → aeval (thetaFrameCoordinates M τ) Q = 0 := by
  obtain ⟨τ₀, hTau0, hP₀⟩ := hP
  have hcont : ContinuousWithinAt (fun τ => aeval (thetaFrameCoordinates M τ) P) {τ | sourceSiegel τ} τ₀ :=
    ((poly_theta_frame_regular hThetaFrame hLineRegular P).2.mono fun τ hτ => siegel_mem_symmetric_domain hτ) τ₀ hTau0
  have hEventuallyNe : ∀ᶠ τ in 𝓝[{τ | sourceSiegel τ}] τ₀, aeval (thetaFrameCoordinates M τ) P ≠ 0 :=
    Filter.Tendsto.eventually_ne hcont hP₀
  refine hSI g _ (poly_theta_frame_regular hThetaFrame hLineRegular Q).1 τ₀ hTau0 ?_
  filter_upwards [hEventuallyNe, self_mem_nhdsWithin] with τ h1 h2
  exact (mul_eq_zero.1 (hPQ τ h2)).resolve_left h1

private theorem exists_monic_frame_relation (hJB : frameThetaConstantBound) (hJBAux : GenericPointsAreThetaValues)
    (hBI : polyBoundImpliesIntegral) (hSI : siegelIdentityPrinciple) (hThetaFrame : thetaAndFrameLineRegularity)
    (hLineRegular : polynomialLineRegularity) (g : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ f : Frame g M,
      ∃ Q : Polynomial (MvPolynomial (ThetaCharacteristic g M) ℂ), Q.Monic ∧
        ∀ τ, sourceSiegel τ →
          (Q.map (aeval (R := ℂ) (thetaConstant M τ)).toRingHom).eval (thetaFrameDeterminant M τ f) =
            0 := by
  obtain ⟨M₁, hM₁, hB⟩ := hJB g
  obtain ⟨M₂, hM₂, hI⟩ := hJBAux g
  refine ⟨Nat.lcm M₁ M₂, Nat.lcm_pos hM₁ hM₂, fun M hM hdvd f => ?_⟩
  obtain ⟨K, hK⟩ := hB M hM ((Nat.dvd_lcm_left _ _).trans hdvd)
  obtain ⟨h, ⟨τ₁, hτ₁, hh⟩, hISpec⟩ := hI M hM ((Nat.dvd_lcm_right _ _).trans hdvd)
  let F : ThetaCharacteristic g M ⊕ Frame g M → {τ : Matrix (Fin g) (Fin g) ℂ // sourceSiegel τ} → ℂ :=
    fun s τ => thetaFrameCoordinates M τ.1 s
  let ev := aeval (R := ℂ) F
  have hEvEq : ∀ G τ, ev G τ = aeval (thetaFrameCoordinates M τ.1) G := by
    intro G τ
    show Pi.evalAlgHom ℂ (fun _ => ℂ) τ (aeval F G) = _
    rw [← AlgHom.comp_apply, comp_aeval]
    rfl
  have : Nonempty {τ : Matrix (Fin g) (Fin g) ℂ // sourceSiegel τ} := ⟨⟨τ₁, hτ₁⟩⟩
  have : NoZeroDivisors ev.range := by
    refine ⟨fun {a b} hab => ?_⟩
    obtain ⟨P, hP⟩ := (AlgHom.mem_range ev).1 a.2
    obtain ⟨Q, hQ⟩ := (AlgHom.mem_range ev).1 b.2
    by_cases ha : a = 0
    · exact Or.inl ha
    right
    have hab' : ∀ τ : {τ // sourceSiegel τ}, a.1 τ * b.1 τ = 0 := fun τ =>
      congrArg (fun x : ev.range => x.1 τ) hab
    have hP0 : ∃ τ, sourceSiegel τ ∧ aeval (thetaFrameCoordinates M τ) P ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_and, not_not] at hc
      apply ha
      apply Subtype.ext
      funext τ
      show a.1 τ = 0
      rw [← hP, hEvEq]
      exact hc τ.1 τ.2
    have hApply := theta_frame_eval_zero_of_mul_eq_zero hSI hThetaFrame hLineRegular P Q hP0 fun τ hτ => by
      rw [← hEvEq P ⟨τ, hτ⟩, ← hEvEq Q ⟨τ, hτ⟩, hP, hQ]
      exact hab' ⟨τ, hτ⟩
    apply Subtype.ext
    funext τ
    show b.1 τ = 0
    rw [← hQ, hEvEq]
    exact hApply τ.1 τ.2
  have : IsDomain ev.range := NoZeroDivisors.to_isDomain _
  have : Algebra.FiniteType ℂ ev.range :=
    Algebra.FiniteType.of_surjective ev.rangeRestrict ev.rangeRestrict_surjective
  let ρ := ev.rangeRestrict
  let e := Fintype.equivFin (ThetaCharacteristic g M)
  let s : Fin (Fintype.card (ThetaCharacteristic g M)) → ev.range :=
    fun j => ρ (X (Sum.inl (e.symm j)))
  have hρ : ∀ G τ, (ρ G).1 τ = aeval (thetaFrameCoordinates M τ.1) G := fun G τ => hEvEq G τ
  have hRhoNe : ρ h ≠ 0 := by
    intro h0
    apply hh
    have := congrArg (fun x : ev.range => x.1 ⟨τ₁, hτ₁⟩) h0
    simp only [hρ] at this
    rw [← coe_aeval_eq_eval]
    exact this
  have hbound : ∀ φ : ev.range →ₐ[ℂ] ℂ, φ (ρ h) ≠ 0 →
      ‖φ (ρ (X (Sum.inr f)))‖ ≤ |K| * (1 + ∑ j, ‖φ (s j)‖) ^ thetaFrameExponent g := by
    intro φ hPhi
    let x : ThetaCharacteristic g M ⊕ Frame g M → ℂ := fun i => φ (ρ (X i))
    have hφ : ∀ G, φ (ρ G) = eval x G := by
      intro G
      have hc : φ.comp ρ = aeval x := MvPolynomial.algHom_ext fun i => by
        simp only [AlgHom.comp_apply, aeval_X, x]
      rw [← coe_aeval_eq_eval, ← hc]
      rfl
    have hrel : ∀ G : MvPolynomial (ThetaCharacteristic g M ⊕ Frame g M) ℂ,
        (∀ τ, sourceSiegel τ → eval (thetaFrameCoordinates M τ) G = 0) → eval x G = 0 := by
      intro G hG
      have : ρ G = 0 := by
        apply Subtype.ext
        funext τ
        show (ρ G).1 τ = 0
        rw [hρ]
        exact hG τ.1 τ.2
      rw [← hφ, this, map_zero]
    obtain ⟨τ, hτ, t, hx⟩ := hISpec x hrel (by rwa [← hφ])
    obtain ⟨c, hc⟩ := hK τ hτ f
    have hr : φ (ρ (X (Sum.inr f))) = t ^ thetaFrameExponent g * thetaFrameDeterminant M τ f := by
      rw [hφ, eval_X, hx]
      rfl
    have hPhiS : φ (s (e c)) = t * thetaConstant M τ c := by
      show φ (ρ (X (Sum.inl (e.symm (e c))))) = _
      rw [hφ, eval_X, hx, Equiv.symm_apply_apply]
      rfl
    have hle : ‖φ (s (e c))‖ ≤ 1 + ∑ j, ‖φ (s j)‖ := by
      have := Finset.single_le_sum (f := fun j => ‖φ (s j)‖) (fun j _ => norm_nonneg _)
        (Finset.mem_univ (e c))
      linarith
    have hNormBound : ‖thetaFrameDeterminant M τ f‖ ≤ |K| * ‖thetaConstant M τ c‖ ^ thetaFrameExponent g :=
      hc.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
    calc ‖φ (ρ (X (Sum.inr f)))‖ = ‖t‖ ^ thetaFrameExponent g * ‖thetaFrameDeterminant M τ f‖ := by
          rw [hr, norm_mul, norm_pow]
      _ ≤ ‖t‖ ^ thetaFrameExponent g * (|K| * ‖thetaConstant M τ c‖ ^ thetaFrameExponent g) :=
          mul_le_mul_of_nonneg_left hNormBound (by positivity)
      _ = |K| * ‖φ (s (e c))‖ ^ thetaFrameExponent g := by
          rw [hPhiS, norm_mul, mul_pow]
          ring
      _ ≤ |K| * (1 + ∑ j, ‖φ (s j)‖) ^ thetaFrameExponent g :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle _) (abs_nonneg K)
  have hint := hBI ev.range _ (thetaFrameExponent g) s (ρ (X (Sum.inr f))) (ρ h) |K| hRhoNe hbound
  rw [Algebra.adjoin_range_eq_range_aeval] at hint
  obtain ⟨p, hMonic38, hp⟩ := hint
  have hlift : p ∈ Polynomial.lifts (aeval s).rangeRestrict.toRingHom :=
    (Polynomial.lifts_iff_coeff_lifts p).2 fun n => (aeval s).rangeRestrict_surjective (p.coeff n)
  obtain ⟨q, hMapEq36, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hMonic38
  have hEval2Zero : q.eval₂ (aeval s : _ →ₐ[ℂ] ev.range).toRingHom (ρ (X (Sum.inr f))) = 0 := by
    rw [← hMapEq36, Polynomial.eval₂_map] at hp
    exact hp
  refine ⟨q.map (rename e.symm).toRingHom, hqm.map _, fun τ hτ => ?_⟩
  let evalAtTau : ev.range →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ => ℂ) ⟨τ, hτ⟩).comp ev.range.val
  have hcomp : (aeval (R := ℂ) (thetaConstant M τ)).comp (rename e.symm) = evalAtTau.comp (aeval s) :=
    MvPolynomial.algHom_ext fun j => by
      simp only [AlgHom.comp_apply, rename_X, aeval_X]
      exact ((hρ (X (Sum.inl (e.symm j))) ⟨τ, hτ⟩).trans (aeval_X _ _)).symm
  calc ((q.map (rename e.symm).toRingHom).map (aeval (R := ℂ) (thetaConstant M τ)).toRingHom).eval
        (thetaFrameDeterminant M τ f)
      = q.eval₂ (((aeval (R := ℂ) (thetaConstant M τ)).comp (rename e.symm)).toRingHom)
          (thetaFrameDeterminant M τ f) := by
        rw [Polynomial.map_map, Polynomial.eval_map]
        rfl
    _ = q.eval₂ (evalAtTau.toRingHom.comp (aeval s : _ →ₐ[ℂ] ev.range).toRingHom)
          (evalAtTau (ρ (X (Sum.inr f)))) := by
        rw [hcomp]
        congr 1
        exact ((hρ (X (Sum.inr f)) ⟨τ, hτ⟩).trans (aeval_X _ _)).symm
    _ = evalAtTau.toRingHom (q.eval₂ (aeval s : _ →ₐ[ℂ] ev.range).toRingHom (ρ (X (Sum.inr f)))) :=
        (Polynomial.hom_eval₂ _ _ _ _).symm
    _ = 0 := by rw [hEval2Zero, map_zero]


private def mapCoeffsAdditive {ι : Type} (ℓ : ℂ →+ ℂ) (G : MvPolynomial ι ℂ) : MvPolynomial ι ℂ :=
  ∑ d ∈ G.support, monomial d (ℓ (G.coeff d))

private theorem coeff_map_coeffs_additive {ι : Type} (ℓ : ℂ →+ ℂ) (G : MvPolynomial ι ℂ) (d : ι →₀ ℕ) :
    (mapCoeffsAdditive ℓ G).coeff d = ℓ (G.coeff d) := by
  classical
  rw [mapCoeffsAdditive, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

private def coeffAddHom {ι : Type} (ℓ : ℂ →+ ℂ) : MvPolynomial ι ℂ →+ MvPolynomial ι ℂ where
  toFun := mapCoeffsAdditive ℓ
  map_zero' := by ext d; simp [coeff_map_coeffs_additive]
  map_add' G H := by ext d; simp [coeff_map_coeffs_additive]

private theorem coeff_add_hom_monomial {ι : Type} (ℓ : ℂ →+ ℂ) (u : ι →₀ ℕ) (a : ℂ) :
    coeffAddHom ℓ (monomial u a) = monomial u (ℓ a) := by
  classical
  ext d
  simp only [coeffAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coeff_map_coeffs_additive]
  rw [coeff_monomial, coeff_monomial]
  split_ifs <;> simp

private theorem coeff_add_hom_rename_mul_pow {ι κ : Type} (ℓ : ℂ →+ ℂ) (p : MvPolynomial ι ℂ)
    (b : κ) (i : ℕ) :
    coeffAddHom ℓ (rename (Sum.inl : ι → ι ⊕ κ) p * X (Sum.inr b) ^ i) =
      rename Sum.inl (coeffAddHom ℓ p) * X (Sum.inr b) ^ i := by
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    simp only [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one,
      coeff_add_hom_monomial]
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]

private theorem linear_map_mul_algebraic (φ : ℂ →ₗ[algebraicClosure ℚ ℂ] algebraicClosure ℚ ℂ)
    (c r : ℂ) (hr : r ∈ algebraicClosure ℚ ℂ) :
    ((φ (c * r) : algebraicClosure ℚ ℂ) : ℂ) = r * (φ c : ℂ) := by
  have h : c * r = (⟨r, hr⟩ : algebraicClosure ℚ ℂ) • c := by
    rw [Algebra.smul_def, mul_comm]
    rfl
  rw [h, map_smul, smul_eq_mul]
  rfl

private theorem aeval_frame_polynomial_substitution {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M)
    (Q : Polynomial (MvPolynomial (ThetaCharacteristic g M) ℂ)) :
    aeval (thetaFrameCoordinates M τ) (Q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr f))) =
      (Q.map (aeval (R := ℂ) (thetaConstant M τ)).toRingHom).eval (thetaFrameDeterminant M τ f) := by
  rw [Polynomial.eval_map]
  change (aeval (thetaFrameCoordinates M τ)).toRingHom _ = _
  rw [Polynomial.hom_eval₂]
  congr 1
  · ext p
    · simp [thetaFrameCoordinates]
    · simp [thetaFrameCoordinates]
  · simp [thetaFrameCoordinates]

private theorem frame_integral_of_monic_relation (hRA : RelationsSpannedByAlgebraic) {g M : ℕ} (hM : 0 < M)
    (f : Frame g M) (Q : Polynomial (MvPolynomial (ThetaCharacteristic g M) ℂ)) (hQ : Q.Monic)
    (hWitness : ∀ τ, sourceSiegel τ →
      (Q.map (aeval (R := ℂ) (thetaConstant M τ)).toRingHom).eval (thetaFrameDeterminant M τ f) = 0) :
    ∃ Q' : Polynomial (MvPolynomial (ThetaCharacteristic g M) ℂ), Q'.Monic ∧
      (∀ i d, IsAlgebraic ℚ ((Q'.coeff i).coeff d)) ∧
      ∀ τ, sourceSiegel τ →
        (Q'.map (aeval (R := ℂ) (thetaConstant M τ)).toRingHom).eval (thetaFrameDeterminant M τ f) = 0 := by
  classical
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective
    (Algebra.linearMap (algebraicClosure ℚ ℂ) ℂ)
    (LinearMap.ker_eq_bot.mpr (algebraMap (algebraicClosure ℚ ℂ) ℂ).injective)
  have hφ1 : φ 1 = 1 := by
    have := LinearMap.congr_fun hφ 1
    simpa using this
  let ℓ : ℂ →+ ℂ :=
    { toFun := fun z => ((φ z : algebraicClosure ℚ ℂ) : ℂ)
      map_zero' := by simp
      map_add' := fun a b => by simp }
  have hℓ : ∀ z, ℓ z = ((φ z : algebraicClosure ℚ ℂ) : ℂ) := fun _ => rfl
  have hEllOne : ℓ 1 = 1 := by rw [hℓ, hφ1]; rfl
  set G : MvPolynomial (ThetaCharacteristic g M ⊕ Frame g M) ℂ :=
    Q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr f)) with hGEq2
  have hG : ∀ τ, sourceSiegel τ → aeval (thetaFrameCoordinates M τ) G = 0 := fun τ hτ => by
    rw [hGEq2, aeval_frame_polynomial_substitution]; exact hWitness τ hτ
  have key : ∀ x ∈ Submodule.span ℂ {G' : MvPolynomial (ThetaCharacteristic g M ⊕ Frame g M) ℂ |
      (∀ τ, sourceSiegel τ → aeval (thetaFrameCoordinates M τ) G' = 0) ∧
        ∀ m, IsAlgebraic ℚ (G'.coeff m)}, ∀ c : ℂ, ∀ τ, sourceSiegel τ →
      aeval (thetaFrameCoordinates M τ) (coeffAddHom ℓ (c • x)) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      intro c τ hτ
      have hx' : coeffAddHom ℓ (c • x) = ℓ c • x := by
        ext d
        simp only [coeffAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coeff_map_coeffs_additive,
          coeff_smul, smul_eq_mul, hℓ]
        rw [linear_map_mul_algebraic φ c _ (mem_algebraicClosure_iff.mpr (hx.2 d)), mul_comm]
      rw [hx', map_smul, hx.1 τ hτ, smul_zero]
    | zero => intro c τ hτ; simp
    | add x y _ _ hx hy =>
      intro c τ hτ
      rw [smul_add, map_add, map_add, hx c τ hτ, hy c τ hτ, add_zero]
    | smul a x _ hx =>
      intro c τ hτ
      rw [smul_smul]
      exact hx _ τ hτ
  set n := Q.natDegree
  let Q' : Polynomial (MvPolynomial (ThetaCharacteristic g M) ℂ) :=
    ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (coeffAddHom ℓ (Q.coeff i))
  have hcoeff : ∀ j, Q'.coeff j = coeffAddHom ℓ (Q.coeff j) := by
    intro j
    simp only [Q', Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at h; omega), map_zero]
  have hDegLe41 : Q'.natDegree ≤ n := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [hcoeff, Polynomial.coeff_eq_zero_of_natDegree_lt hN, map_zero]
  have hMapOne : coeffAddHom ℓ (1 : MvPolynomial (ThetaCharacteristic g M) ℂ) = 1 := by
    rw [← C_1, ← monomial_zero', coeff_add_hom_monomial, hEllOne]
  have hmonic : Q'.Monic :=
    Polynomial.monic_of_natDegree_le_of_coeff_eq_one n hDegLe41
      (by rw [hcoeff, hQ.coeff_natDegree, hMapOne])
  refine ⟨Q', hmonic, fun i d => ?_, fun τ hτ => ?_⟩
  · rw [hcoeff]
    simp only [coeffAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coeff_map_coeffs_additive, hℓ]
    exact mem_algebraicClosure_iff.mp (SetLike.coe_mem _)
  · rw [← aeval_frame_polynomial_substitution]
    have hsum : Q'.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr f)) = coeffAddHom ℓ G := by
      rw [hGEq2, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hDegLe41),
        Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self n), map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [coeff_add_hom_rename_mul_pow, hcoeff]
    rw [hsum]
    simpa using key G (hRA g M hM G hG) 1 τ hτ


private theorem is_integral_aeval_algebraic {Y ι : Type} (θ : ι → Y → ℂ)
    (p : MvPolynomial ι ℂ) (halg : ∀ d, IsAlgebraic ℚ (p.coeff d)) :
    IsIntegral (aeval (R := ℚ) θ).range (aeval (R := ℂ) θ p) := by
  have hθ : ∀ i, IsIntegral (aeval (R := ℚ) θ).range (θ i) := fun i =>
    (isIntegral_algebraMap (R := (aeval (R := ℚ) θ).range)
      (x := (⟨θ i, ⟨X i, aeval_X _ _⟩⟩ : (aeval (R := ℚ) θ).range)))
  have hc : ∀ c : ℂ, IsAlgebraic ℚ c →
      IsIntegral (aeval (R := ℚ) θ).range (algebraMap ℂ (Y → ℂ) c) := by
    intro c hc
    have h1 : IsIntegral ℚ (algebraMap ℂ (Y → ℂ) c) :=
      (hc.isIntegral).map ((Algebra.ofId ℂ (Y → ℂ)).restrictScalars ℚ)
    exact h1.tower_top
  rw [p.as_sum, map_sum]
  refine IsIntegral.sum _ fun d _ => ?_
  rw [aeval_monomial]
  refine (hc _ (halg d)).mul ?_
  rw [Finsupp.prod]
  exact IsIntegral.prod _ fun i _ => (hθ i).pow _

private theorem integral_of_monic_algebraic_coeffs {Y ι : Type} (θ : ι → Y → ℂ) (w : Y → ℂ)
    (Q : Polynomial (MvPolynomial ι ℂ)) (hQ : Q.Monic)
    (halg : ∀ i d, IsAlgebraic ℚ ((Q.coeff i).coeff d))
    (hw : (Q.map (aeval (R := ℂ) θ).toRingHom).eval w = 0) :
    IsIntegral (aeval (R := ℚ) θ).range w := by
  set R₀ := (aeval (R := ℚ) θ).range
  set I := integralClosure R₀ (Y → ℂ)
  have hlift : Q.map (aeval (R := ℂ) θ).toRingHom ∈ Polynomial.lifts (algebraMap I (Y → ℂ)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, is_integral_aeval_algebraic θ _ (halg n)⟩, rfl⟩
  obtain ⟨p, hpLifts, -, hMonic38⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift (hQ.map _)
  have hI : IsIntegral I w := ⟨p, hMonic38, by rw [← Polynomial.eval_map, hpLifts, hw]⟩
  exact isIntegral_trans w hI

private theorem exists_rational_monic_relation {Y ι : Type} (θ : ι → Y → ℂ) (w : Y → ℂ)
    (hw : IsIntegral (aeval (R := ℚ) θ).range w) :
    ∃ q : Polynomial (MvPolynomial ι ℚ), q.Monic ∧
      q.eval₂ (aeval (R := ℚ) θ).toRingHom w = 0 := by
  obtain ⟨p, hMonic38, hpSpec⟩ := hw
  have hsurj : Function.Surjective (aeval (R := ℚ) θ).rangeRestrict.toRingHom :=
    AlgHom.rangeRestrict_surjective _
  have hlift : p ∈ Polynomial.lifts (aeval (R := ℚ) θ).rangeRestrict.toRingHom := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    exact fun n => hsurj _
  obtain ⟨q, hMapEq36, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hMonic38
  refine ⟨q, hqm, ?_⟩
  rw [← hMapEq36, Polynomial.eval₂_map] at hpSpec
  exact hpSpec

private theorem exists_rational_frame_relation {g M : ℕ} (f : Frame g M)
    (Q : Polynomial (MvPolynomial (ThetaCharacteristic g M) ℂ)) (hQ : Q.Monic)
    (halg : ∀ i d, IsAlgebraic ℚ ((Q.coeff i).coeff d))
    (hWitness : ∀ τ, sourceSiegel τ →
      (Q.map (aeval (R := ℂ) (thetaConstant M τ)).toRingHom).eval (thetaFrameDeterminant M τ f) = 0) :
    ∃ q : Polynomial (MvPolynomial (ThetaCharacteristic g M) ℚ), q.Monic ∧
      ∀ τ, sourceSiegel τ →
        (q.map (aeval (R := ℚ) (thetaConstant M τ)).toRingHom).eval (thetaFrameDeterminant M τ f) = 0 := by
  set θ : ThetaCharacteristic g M → {τ : Matrix (Fin g) (Fin g) ℂ // sourceSiegel τ} → ℂ :=
    fun c τ => thetaConstant M τ.1 c
  set w : {τ : Matrix (Fin g) (Fin g) ℂ // sourceSiegel τ} → ℂ := fun τ => thetaFrameDeterminant M τ.1 f
  have hw : (Q.map (aeval (R := ℂ) θ).toRingHom).eval w = 0 := by
    funext τ
    have h := hWitness τ.1 τ.2
    rw [Polynomial.eval_map] at h ⊢
    rw [Pi.zero_apply, ← h]
    have := Polynomial.hom_eval₂ Q (aeval (R := ℂ) θ).toRingHom
      (Pi.evalRingHom (fun _ : {τ : Matrix (Fin g) (Fin g) ℂ // sourceSiegel τ} => ℂ) τ) w
    refine this.trans ?_
    congr 1
    have hc := MvPolynomial.comp_aeval (R := ℂ) θ (Pi.evalAlgHom ℂ
      (fun _ : {τ : Matrix (Fin g) (Fin g) ℂ // sourceSiegel τ} => ℂ) τ)
    exact congrArg AlgHom.toRingHom hc
  obtain ⟨q, hqm, hq⟩ := exists_rational_monic_relation θ w
    (integral_of_monic_algebraic_coeffs θ w Q hQ halg hw)
  refine ⟨q, hqm, fun τ hτ => ?_⟩
  have h := congrFun hq ⟨τ, hτ⟩
  rw [Polynomial.eval_map]
  have := Polynomial.hom_eval₂ q (aeval (R := ℚ) θ).toRingHom
    (Pi.evalRingHom (fun _ : {τ : Matrix (Fin g) (Fin g) ℂ // sourceSiegel τ} => ℂ) ⟨τ, hτ⟩) w
  rw [Pi.zero_apply] at h
  rw [← h]
  refine (this.trans ?_).symm
  congr 1
  have hc := MvPolynomial.comp_aeval (R := ℚ) θ (Pi.evalAlgHom ℚ
    (fun _ : {τ : Matrix (Fin g) (Fin g) ℂ // sourceSiegel τ} => ℂ) ⟨τ, hτ⟩)
  exact congrArg AlgHom.toRingHom hc


private lemma weight_frame_monomial {g M : ℕ} (f : Frame g M)
    (a : ThetaCharacteristic g M →₀ ℕ) (i : ℕ) :
    Finsupp.weight (thetaFrameWeight g M)
        (Finsupp.mapDomain Sum.inl a + Finsupp.single (Sum.inr f) i) =
      a.degree + thetaFrameExponent g * i := by
  rw [map_add, Finsupp.weight_single, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (fun _ _ _ => add_smul _ _ _)]
  simp [thetaFrameWeight, Finsupp.sum, Finsupp.degree_apply, smul_eq_mul, mul_comm]

private lemma weighted_component_frame_monomial {g M : ℕ} (f : Frame g M)
    (p : MvPolynomial (ThetaCharacteristic g M) ℚ) {i m : ℕ} (hi : thetaFrameExponent g * i ≤ m) :
    weightedHomogeneousComponent (thetaFrameWeight g M) m
        (rename Sum.inl p * X (Sum.inr f) ^ i) =
      rename Sum.inl (homogeneousComponent (m - thetaFrameExponent g * i) p) * X (Sum.inr f) ^ i := by
  induction p using MvPolynomial.induction_on' with
  | monomial a c =>
    have hw := weight_frame_monomial f a i
    have hL : IsWeightedHomogeneous (thetaFrameWeight g M)
        (monomial (Finsupp.mapDomain Sum.inl a + Finsupp.single (Sum.inr f) i) c)
        (a.degree + thetaFrameExponent g * i) := isWeightedHomogeneous_monomial _ _ _ hw
    have hR : IsHomogeneous (monomial a c) a.degree :=
      isWeightedHomogeneous_monomial _ _ _ (by rw [Finsupp.degree_eq_weight_one]; rfl)
    rw [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
    by_cases h : a.degree = m - thetaFrameExponent g * i
    · have hm : a.degree + thetaFrameExponent g * i = m := by omega
      rw [← h, homogeneousComponent_eq_self hR, rename_monomial, monomial_mul_monomial, mul_one]
      conv_lhs => rw [← hm]
      rw [hL.weightedHomogeneousComponent_same]
    · rw [hL.weightedHomogeneousComponent_ne _ (by omega), homogeneousComponent_of_mem hR]
      simp [Ne.symm h]
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]

private lemma map_weighted_homogeneous_component {σ R S : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (w : σ → ℕ) (m : ℕ) (p : MvPolynomial σ R) :
    map φ (weightedHomogeneousComponent w m p) = weightedHomogeneousComponent w m (map φ p) := by
  classical
  ext d
  simp only [coeff_map, coeff_weightedHomogeneousComponent]
  split_ifs <;> simp

private lemma aeval_frame_relation_eval {g M : ℕ} (f : Frame g M)
    (q : Polynomial (MvPolynomial (ThetaCharacteristic g M) ℚ)) (τ : Matrix (Fin g) (Fin g) ℂ) :
    aeval (R := ℚ) (thetaFrameCoordinates M τ)
        (q.eval₂ (rename (R := ℚ)
          (Sum.inl : ThetaCharacteristic g M → ThetaCharacteristic g M ⊕ Frame g M)).toRingHom
          (X (Sum.inr f))) =
      (q.map (aeval (R := ℚ) (thetaConstant M τ)).toRingHom).eval (thetaFrameDeterminant M τ f) := by
  rw [Polynomial.eval_map]
  change (aeval (R := ℚ) (thetaFrameCoordinates M τ)).toRingHom (q.eval₂ _ _) = _
  rw [Polynomial.hom_eval₂]
  congr 1
  · ext p
    · simp
    · simp [thetaFrameCoordinates]
  · simp [thetaFrameCoordinates]

private theorem homogeneous_frame_relation (hRegular40 : weightedComponentsVanish) {g M : ℕ} (hg : 1 ≤ g) (h2 : 2 ∣ M)
    (hM : 0 < M) (f : Frame g M) (q : Polynomial (MvPolynomial (ThetaCharacteristic g M) ℚ))
    (hq : q.Monic)
    (hWitness : ∀ τ, sourceSiegel τ →
      (q.map (aeval (R := ℚ) (thetaConstant M τ)).toRingHom).eval (thetaFrameDeterminant M τ f) = 0) :
    ∃ q' : Polynomial (MvPolynomial (ThetaCharacteristic g M) ℚ), q'.Monic ∧
      (∀ i, (q'.coeff i).IsHomogeneous (thetaFrameExponent g * (q'.natDegree - i))) ∧
      ∀ τ, sourceSiegel τ →
        (q'.map (aeval (R := ℚ) (thetaConstant M τ)).toRingHom).eval (thetaFrameDeterminant M τ f) = 0 := by
  set n := q.natDegree with hn
  set k := thetaFrameExponent g
  set q' : Polynomial (MvPolynomial (ThetaCharacteristic g M) ℚ) :=
    ∑ i ∈ Finset.range (n + 1),
      Polynomial.monomial i (homogeneousComponent (k * (n - i)) (q.coeff i))
  have hcoeff : ∀ i, q'.coeff i = homogeneousComponent (k * (n - i)) (q.coeff i) := by
    intro i
    simp only [q', Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
      Finset.mem_range]
    split_ifs with h
    · rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  have hn1 : q'.coeff n = 1 := by
    rw [hcoeff, Nat.sub_self, mul_zero, homogeneousComponent_zero, hn, hq.coeff_natDegree]
    simp
  have hDegLe41 : q'.natDegree ≤ n := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
    rw [hcoeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hi), map_zero]
  have hqMonic : q'.Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one n hDegLe41 hn1
  have hqDeg : q'.natDegree = n :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hDegLe41 (by rw [hn1]; exact one_ne_zero)
  refine ⟨q', hqMonic, fun i => ?_, fun τ hτ => ?_⟩
  · rw [hcoeff, hqDeg]
    exact homogeneousComponent_isHomogeneous _ _
  set ι := (rename (R := ℚ)
    (Sum.inl : ThetaCharacteristic g M → ThetaCharacteristic g M ⊕ Frame g M)).toRingHom
  have hcomp : weightedHomogeneousComponent (thetaFrameWeight g M) (k * n)
      (q.eval₂ ι (X (Sum.inr f))) = q'.eval₂ ι (X (Sum.inr f)) := by
    rw [Polynomial.eval₂_eq_sum_range,
      Polynomial.eval₂_eq_sum_range' ι (n := n + 1) (by omega), map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiLe : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    simp only [ι, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [weighted_component_frame_monomial f _ (Nat.mul_le_mul_left k hiLe), hcoeff,
      mul_tsub]
  rw [← aeval_frame_relation_eval, ← hcomp, ← aeval_map_algebraMap (A := ℂ),
    map_weighted_homogeneous_component]
  refine hRegular40 g M hg h2 hM _ (fun τ' hτ' => ?_) _ τ hτ
  rw [aeval_map_algebraMap, aeval_frame_relation_eval]
  exact hWitness τ' hτ'

theorem frame_integrality_assembly : FrameIntegralityAssembly := by
  intro hJB hJBAux hBI hRegular40 hRA hSI hThetaFrame hLineRegular g hg
  obtain ⟨M₁, hM₁, h⟩ := exists_monic_frame_relation hJB hJBAux hBI hSI hThetaFrame hLineRegular g
  refine ⟨Nat.lcm M₁ 2, Nat.lcm_pos hM₁ two_pos, fun M hM hdvd f => ?_⟩
  obtain ⟨Q, hQ, hWitness⟩ := h M hM ((Nat.dvd_lcm_left _ _).trans hdvd) f
  obtain ⟨Q', hQ', halg, hv'⟩ := frame_integral_of_monic_relation hRA hM f Q hQ hWitness
  obtain ⟨q, hq, hqSpec⟩ := exists_rational_frame_relation f Q' hQ' halg hv'
  exact homogeneous_frame_relation hRegular40 (by omega) ((Nat.dvd_lcm_right _ _).trans hdvd) hM f q hq hqSpec

end ArithmeticCore.AbelianHeights2
