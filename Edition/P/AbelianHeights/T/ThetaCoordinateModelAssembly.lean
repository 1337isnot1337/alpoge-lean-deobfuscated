/- Reading edition
Combines the Siegel identity principle, polynomial regularity, weighted vanishing and
continuous extension hypotheses to assemble a theta coordinate model.
-/

module
public import P.AbelianHeights.S.SiegelThetaCoordinateRingFramework

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex MvPolynomial Filter Topology ThetaCoordinateModel

private theorem siegel_subset_positive_imaginary_part {g : ℕ} :
    {τ : Matrix (Fin g) (Fin g) ℂ | sourceSiegel τ} ⊆ positiveImaginarySymmetricPart g := by
  intro τ hτ
  have hT : τᵀ = τ := hτ.1
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [hT, Matrix.map_add _ Complex.add_im]
  exact hτ.2.add hτ.2

private theorem siegel_diagonal_I (g : ℕ) :
    sourceSiegel (Matrix.diagonal fun _ : Fin g => Complex.I) := by
  refine ⟨Matrix.isSymm_diagonal _, ?_⟩
  rw [Matrix.diagonal_map (by simp)]
  convert (Matrix.PosDef.one : (1 : Matrix (Fin g) (Fin g) ℝ).PosDef) using 1
  simp [Matrix.diagonal_one]

variable {g : ℕ} {σ : Type}

private theorem aeval_restricted_coords_apply (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ)
    (P : MvPolynomial σ ℚ) (τ : {τ : Matrix (Fin g) (Fin g) ℂ // sourceSiegel τ}) :
    aeval (R := ℚ) (fun s (τ' : {τ : Matrix (Fin g) (Fin g) ℂ // sourceSiegel τ}) => F s τ'.1) P τ =
      aeval (fun s => F s τ.1) P := by
  change (Pi.evalAlgHom ℚ (fun _ => ℂ) τ) (aeval _ P) = _
  rw [← AlgHom.comp_apply, comp_aeval]
  rfl

private theorem mem_rational_relation_ideal_iff (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ)
    (P : MvPolynomial σ ℚ) :
    P ∈ rationalRelationIdeal F ↔ ∀ τ, sourceSiegel τ → aeval (fun s => F s τ) P = 0 := by
  unfold rationalRelationIdeal
  rw [RingHom.mem_ker]
  constructor
  · intro h τ hτ
    have := congrFun h ⟨τ, hτ⟩
    rwa [aeval_restricted_coords_apply] at this
  · intro h
    funext τ
    rw [aeval_restricted_coords_apply]
    exact h τ.1 τ.2

private theorem rational_polynomial_line_regularity (hLineReg : polynomialLineRegularity)
    {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, complexLineDifferentiable (F s) ∧ ContinuousOn (F s) (positiveImaginarySymmetricPart g))
    (P : MvPolynomial σ ℚ) :
    complexLineDifferentiable (fun τ => aeval (fun s => F s τ) P) ∧
      ContinuousOn (fun τ => aeval (fun s => F s τ) P) (positiveImaginarySymmetricPart g) := by
  simpa only [aeval_map_algebraMap] using hLineReg g σ F hF (MvPolynomial.map (algebraMap ℚ ℂ) P)

private theorem mem_relation_ideal_of_local_vanishing (hLineReg : polynomialLineRegularity)
    (hSI : siegelIdentityPrinciple) {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, complexLineDifferentiable (F s) ∧ ContinuousOn (F s) (positiveImaginarySymmetricPart g))
    (P : MvPolynomial σ ℚ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (hSymm10 : sourceSiegel τ₀)
    (h : ∀ᶠ τ in 𝓝[{τ | sourceSiegel τ}] τ₀, aeval (fun s => F s τ) P = 0) :
    P ∈ rationalRelationIdeal F :=
  (mem_rational_relation_ideal_iff F P).2 (hSI g _ (rational_polynomial_line_regularity hLineReg hF P).1 τ₀ hSymm10 h)

private theorem exists_ne_zero_of_not_mem_relation (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ)
    {P : MvPolynomial σ ℚ} (hP : P ∉ rationalRelationIdeal F) :
    ∃ τ, sourceSiegel τ ∧ aeval (fun s => F s τ) P ≠ 0 := by
  by_contra h
  push Not at h
  exact hP ((mem_rational_relation_ideal_iff F P).2 h)

private theorem eventually_ne_zero3 (hLineReg : polynomialLineRegularity)
    {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, complexLineDifferentiable (F s) ∧ ContinuousOn (F s) (positiveImaginarySymmetricPart g))
    (P : MvPolynomial σ ℚ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (hSymm10 : sourceSiegel τ₀)
    (h : aeval (fun s => F s τ₀) P ≠ 0) :
    ∀ᶠ τ in 𝓝[{τ | sourceSiegel τ}] τ₀, aeval (fun s => F s τ) P ≠ 0 :=
  Filter.Tendsto.eventually_ne
    (((rational_polynomial_line_regularity hLineReg hF P).2.mono siegel_subset_positive_imaginary_part) τ₀ hSymm10) h

private theorem rational_relation_ideal_is_prime (hLineReg : polynomialLineRegularity)
    (hSI : siegelIdentityPrinciple) {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, complexLineDifferentiable (F s) ∧ ContinuousOn (F s) (positiveImaginarySymmetricPart g)) :
    (rationalRelationIdeal F).IsPrime := by
  refine ⟨?_, fun {P Q} hPQ => ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial σ ℚ) ∈ rationalRelationIdeal F := htop ▸ Submodule.mem_top
    have := (mem_rational_relation_ideal_iff F 1).1 h1 _ (siegel_diagonal_I g)
    simp at this
  · by_contra hcon
    push Not at hcon
    obtain ⟨hP, hQ⟩ := hcon
    obtain ⟨τ₀, hSymm10, hNotVanish3⟩ := exists_ne_zero_of_not_mem_relation F hQ
    refine hP (mem_relation_ideal_of_local_vanishing hLineReg hSI hF P hSymm10 ?_)
    filter_upwards [eventually_ne_zero3 hLineReg hF Q hSymm10 hNotVanish3, self_mem_nhdsWithin] with τ hτ hScaledLe2
    have := (mem_rational_relation_ideal_iff F (P * Q)).1 hPQ τ hScaledLe2
    rw [map_mul] at this
    exact (mul_eq_zero.1 this).resolve_right hτ

private theorem siegel_mem_closure_nonvanishing (hLineReg : polynomialLineRegularity)
    (hSI : siegelIdentityPrinciple) {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, complexLineDifferentiable (F s) ∧ ContinuousOn (F s) (positiveImaginarySymmetricPart g))
    (Q : MvPolynomial σ ℚ) (hQ : Q ∉ rationalRelationIdeal F) (τ : Matrix (Fin g) (Fin g) ℂ)
    (hτ : sourceSiegel τ) :
    τ ∈ closure {τ' | sourceSiegel τ' ∧ aeval (fun s => F s τ') Q ≠ 0} := by
  by_contra hClosed4
  rw [mem_closure_iff_nhds] at hClosed4
  push Not at hClosed4
  obtain ⟨t, ht, hempty⟩ := hClosed4
  refine hQ (mem_relation_ideal_of_local_vanishing hLineReg hSI hF Q hτ ?_)
  filter_upwards [mem_nhdsWithin_of_mem_nhds ht, self_mem_nhdsWithin] with τ' h1 h2
  by_contra h3
  have : τ' ∈ t ∩ {τ' | sourceSiegel τ' ∧ aeval (fun s => F s τ') Q ≠ 0} := ⟨h1, h2, h3⟩
  rw [hempty] at this
  exact this

private theorem exists_continuous_integral_quotient [Finite σ] (hFiniteInput : integralQuotientContinuousExtension)
    {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, complexLineDifferentiable (F s) ∧ ContinuousOn (F s) (positiveImaginarySymmetricPart g))
    (hprime : (rationalRelationIdeal F).IsPrime) (P Q : MvPolynomial σ ℚ)
    (hQ : Q ∉ rationalRelationIdeal F)
    (hint : IsIntegral (MvPolynomial σ ℚ ⧸ rationalRelationIdeal F)
      (algebraMap (MvPolynomial σ ℚ ⧸ rationalRelationIdeal F)
          (FractionRing (MvPolynomial σ ℚ ⧸ rationalRelationIdeal F))
          (Ideal.Quotient.mk _ P) /
        algebraMap (MvPolynomial σ ℚ ⧸ rationalRelationIdeal F)
          (FractionRing (MvPolynomial σ ℚ ⧸ rationalRelationIdeal F))
          (Ideal.Quotient.mk _ Q))) :
    ∃ v : Matrix (Fin g) (Fin g) ℂ → ℂ, ContinuousOn v {τ | sourceSiegel τ} ∧ ∀ τ, sourceSiegel τ →
      aeval (fun s => F s τ) Q * v τ = aeval (fun s => F s τ) P := by
  have := hprime
  set I := rationalRelationIdeal F
  set K := FractionRing (MvPolynomial σ ℚ ⧸ I)
  set φ : MvPolynomial σ ℚ →+* K :=
    (algebraMap (MvPolynomial σ ℚ ⧸ I) K).comp (Ideal.Quotient.mk I) with hφ
  obtain ⟨p, hpMem, hp⟩ := hint
  obtain ⟨p₀, hp₀⟩ := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective p
  obtain ⟨liftedPoly, hMapEq, -, hMonic⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic (Polynomial.mem_lifts p |>.2 ⟨p₀, hp₀⟩) hpMem
  have hpL : liftedPoly.eval₂ φ (φ P / φ Q) = 0 := by
    rw [← hMapEq, Polynomial.eval₂_map] at hp
    exact hp
  have hKerSubset : ∀ R, φ R = 0 → R ∈ I := fun R hR => by
    rw [hφ, RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff] at hR
    exact Ideal.Quotient.eq_zero_iff_mem.1 hR
  have hPhiQNeZero : φ Q ≠ 0 := fun h => hQ (hKerSubset Q h)
  have hrel : (liftedPoly.scaleRoots Q).eval P ∈ I := by
    apply hKerSubset
    rw [← Polynomial.eval₂_at_apply, ← mul_div_cancel₀ (φ P) hPhiQNeZero, Polynomial.scaleRoots_eval₂_mul,
      hpL, mul_zero]
  have hNonvanishing : ∀ τ, sourceSiegel τ → aeval (fun s => F s τ) Q ≠ 0 →
      liftedPoly.eval₂ (aeval (fun s => F s τ)).toRingHom
        (aeval (fun s => F s τ) P / aeval (fun s => F s τ) Q) = 0 := by
    intro τ hτ hEvalNe21
    set ψ : MvPolynomial σ ℚ →+* ℂ := (aeval (fun s => F s τ)).toRingHom with hψ
    have h0 : ψ ((liftedPoly.scaleRoots Q).eval P) = 0 := (mem_rational_relation_ideal_iff F _).1 hrel τ hτ
    have hPsiQNeZero : ψ Q ≠ 0 := hEvalNe21
    rw [← Polynomial.eval₂_at_apply, ← mul_div_cancel₀ (ψ P) hPsiQNeZero,
      Polynomial.scaleRoots_eval₂_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hPsiQNeZero)
  obtain ⟨τ₀, hSymm10, hNotVanish3⟩ := exists_ne_zero_of_not_mem_relation F hQ
  obtain ⟨v, hvMem, hvSpec⟩ := hFiniteInput g σ F hF (MvPolynomial.map (algebraMap ℚ ℂ) P)
    (MvPolynomial.map (algebraMap ℚ ℂ) Q) (liftedPoly.map (MvPolynomial.map (algebraMap ℚ ℂ)))
    (hMonic.map _) ⟨τ₀, hSymm10, by rwa [aeval_map_algebraMap]⟩ (fun τ hτ hEvalNe21 => by
      rw [aeval_map_algebraMap] at hEvalNe21
      rw [Polynomial.map_map, Polynomial.eval_map, aeval_map_algebraMap, aeval_map_algebraMap]
      convert hNonvanishing τ hτ hEvalNe21 using 2
      ext <;> simp)
  refine ⟨v, hvMem, fun τ hτ => ?_⟩
  simpa only [aeval_map_algebraMap] using hvSpec τ hτ

private theorem weighted_component_monomial2 {α R : Type} [CommSemiring R]
    (w : α → ℕ) (m : ℕ) (d : α →₀ ℕ) (c : R) :
    weightedHomogeneousComponent w m (monomial d c) =
      if Finsupp.weight w d = m then monomial d c else 0 := by
  classical
  ext d'
  rw [coeff_weightedHomogeneousComponent, apply_ite (fun p : MvPolynomial α R => p.coeff d')]
  by_cases hd : d = d' <;> split_ifs <;> simp_all [coeff_monomial]

private theorem weight_map_domain7 {α β : Type} (ρ : α → β) (w : β → ℕ) (d : α →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain ρ d) = Finsupp.weight (w ∘ ρ) d := by
  simp only [Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index] <;> simp [add_mul]

private theorem rename_map_weighted_component {α β : Type} (ρ : α → β) (w : α → ℕ)
    (w' : β → ℕ) (hw : ∀ a, w' (ρ a) = w a) (m : ℕ) (P : MvPolynomial α ℚ) :
    rename ρ (MvPolynomial.map (algebraMap ℚ ℂ) (weightedHomogeneousComponent w m P)) =
      weightedHomogeneousComponent w' m (rename ρ (MvPolynomial.map (algebraMap ℚ ℂ) P)) := by
  have hw' : w' ∘ ρ = w := funext hw
  refine MvPolynomial.induction_on' P (fun d c => ?_) (fun p q hp hq => ?_)
  · by_cases h : Finsupp.weight w d = m
    · simp [weighted_component_monomial2, h, weight_map_domain7, hw', rename_monomial,
        map_monomial]
    · simp [weighted_component_monomial2, h, weight_map_domain7, hw', rename_monomial,
        map_monomial]
  · simp only [map_add, hp, hq]

variable {M : ℕ}

private theorem theta_frame_coords_eq_extended_empty (τ : Matrix (Fin g) (Fin g) ℂ)
    (s : ThetaCharacteristic g M ⊕ (Frame g M ⊕ Empty)) :
    thetaFrameCoordinates M τ (Sum.elim Sum.inl (Sum.elim Sum.inr Empty.elim) s) =
      extendedThetaCoords M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s τ := by
  rcases s with c | f | e
  · rfl
  · rfl
  · exact e.elim

private theorem theta_frame_weight_eq_extended_empty (s : ThetaCharacteristic g M ⊕ (Frame g M ⊕ Empty)) :
    thetaFrameWeight g M (Sum.elim Sum.inl (Sum.elim Sum.inr Empty.elim) s) =
      extendedWeights2 g M (Empty.elim : Empty → ℕ) s := by
  rcases s with c | f | e
  · rfl
  · rfl
  · exact e.elim

private theorem weighted_component_mem_theta_relation (hFrameData3 : weightedComponentsVanish) (hg : 1 ≤ g)
    (h2 : 2 ∣ M) (hM : 0 < M) (P : MvPolynomial (ThetaCharacteristic g M ⊕ (Frame g M ⊕ Empty)) ℚ)
    (hP : P ∈ ThetaCoordinateModel.thetaRelationIdeal M
      (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ)) (m : ℕ) :
    weightedHomogeneousComponent (extendedWeights2 g M (Empty.elim : Empty → ℕ)) m P ∈
      ThetaCoordinateModel.thetaRelationIdeal M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) := by
  have hEvalPoly : ∀ τ (G : MvPolynomial (ThetaCharacteristic g M ⊕ (Frame g M ⊕ Empty)) ℚ),
      aeval (thetaFrameCoordinates M τ) (rename (Sum.elim Sum.inl (Sum.elim Sum.inr Empty.elim))
          (MvPolynomial.map (algebraMap ℚ ℂ) G)) =
        aeval (fun s => extendedThetaCoords M
          (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s τ) G := by
    intro τ G
    rw [aeval_rename, aeval_map_algebraMap,
      show thetaFrameCoordinates M τ ∘ Sum.elim Sum.inl (Sum.elim Sum.inr Empty.elim) = _ from
        funext (theta_frame_coords_eq_extended_empty τ)]
  have hP' := (mem_rational_relation_ideal_iff _ P).1 hP
  refine (mem_rational_relation_ideal_iff _ _).2 fun τ hτ => ?_
  rw [← hEvalPoly, rename_map_weighted_component _ _ _ theta_frame_weight_eq_extended_empty]
  exact hFrameData3 g M hg h2 hM _ (fun τ' hτ' => by rw [hEvalPoly]; exact hP' τ' hτ') m τ hτ

private theorem extended_empty_coords_regularity (hFrameInput6 : thetaAndFrameLineRegularity)
    (s : ThetaCharacteristic g M ⊕ (Frame g M ⊕ Empty)) :
    complexLineDifferentiable (extendedThetaCoords M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s) ∧
      ContinuousOn (extendedThetaCoords M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s)
        (positiveImaginarySymmetricPart g) := by
  rcases s with c | f | e
  · exact (hFrameInput6 g M).1 c
  · exact (hFrameInput6 g M).2 f
  · exact e.elim

private theorem frame_polynomial_relation_on_siegel {f : Frame g M}
    {q : Polynomial (MvPolynomial (ThetaCharacteristic g M) ℚ)}
    (hq : ∀ τ, sourceSiegel τ →
      (q.map (aeval (R := ℚ) (thetaConstant M τ)).toRingHom).eval (thetaFrameDeterminant M τ f) = 0) :
    q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr (Sum.inl f))) ∈
      ThetaCoordinateModel.thetaRelationIdeal M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) := by
  refine (mem_rational_relation_ideal_iff _ _).2 fun τ hτ => ?_
  have h := hq τ hτ
  rw [Polynomial.eval_map] at h
  change (aeval (fun s => extendedThetaCoords M
    (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s τ)).toRingHom _ = 0
  rw [Polynomial.hom_eval₂]
  convert h using 2
  · ext <;> simp [extendedThetaCoords]
  · simp [extendedThetaCoords]

public theorem theta_model_assembly : ThetaModelAssembly2 := by
  intro hExistsLevel hFrameData3 hSI hFrameInput6 hLineReg hFiniteInput g hg
  obtain ⟨M₀, hMZeroPos, hMZeroSpec2⟩ := hExistsLevel g hg
  refine ⟨M₀ * 2, by positivity, fun M hM hdvd => ?_⟩
  have hMZeroDvd : M₀ ∣ M := dvd_of_mul_right_dvd hdvd
  have hTwoDvd : 2 ∣ M := dvd_of_mul_left_dvd hdvd
  have hF := extended_empty_coords_regularity (g := g) (M := M) hFrameInput6
  have hprime := rational_relation_ideal_is_prime hLineReg hSI hF
  refine ⟨hprime, fun P hP m => weighted_component_mem_theta_relation hFrameData3 (by omega) hTwoDvd hM P hP m,
    ?_, fun s => (hF s).2.mono siegel_subset_positive_imaginary_part,
    fun Q hQ τ hτ => siegel_mem_closure_nonvanishing hLineReg hSI hF Q hQ τ hτ,
    fun P Q hQ hint => exists_continuous_integral_quotient hFiniteInput hF hprime P Q hQ hint⟩
  rintro (f | e)
  · obtain ⟨q, hqm, -, hq⟩ := hMZeroSpec2 M hM hMZeroDvd f
    exact ⟨q, hqm, frame_polynomial_relation_on_siegel hq⟩
  · exact e.elim

end ArithmeticCore.AbelianHeights2
