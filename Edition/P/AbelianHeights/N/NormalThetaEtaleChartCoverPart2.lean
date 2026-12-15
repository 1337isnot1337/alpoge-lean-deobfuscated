/- Reading edition
Combines determinant closure and frame injectivity with hypotheses on a normal theta
presentation to obtain a finite affine cover with étale coordinate maps.
-/

module
public import P.AbelianHeights.T.ThetaPresentationTranscendenceBoundPart2
public import P.AbelianHeights.T.ThetaFrameEtaleIntegralClosurePart2
public import P.AdditionalResults.W.WeightedEtaleCoordinateCharts

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g M : ℕ}

namespace NormalThetaPresentation

variable (P : NormalThetaPresentation g M)

abbrev differenceQuotient : Type := MvPolynomial P.PresentationVariable2 ℤ ⧸ P.relationIdeal2

theorem mem_relation_ideal_iff (G : MvPolynomial P.PresentationVariable2 ℤ) : G ∈ P.relationIdeal2 ↔ aeval P.generator4 G = 0 :=
  RingHom.mem_ker

private theorem aeval_mem_adjoin_of_range_subset (G : MvPolynomial P.PresentationVariable2 ℤ) {S : Set (FunctionField3 g)}
    (hS : Set.range P.generator4 ⊆ S) : aeval P.generator4 G ∈ Algebra.adjoin ℚ S := by
  induction G using MvPolynomial.induction_on with
  | C n =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact intCast_mem _ n
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p v hp => rw [map_mul, aeval_X]; exact mul_mem hp (Algebra.subset_adjoin (hS ⟨v, rfl⟩))

private theorem algebra_map_mem_adjoin_of_range_subset {F : SiegelChartAlgebra g} (hF : F ∈ thetaJacobianAlgebra g M) {S : Set (FunctionField3 g)}
    (hS : Set.range P.generator4 ⊆ S) : algebraMap (SiegelChartAlgebra g) (FunctionField3 g) F ∈ Algebra.adjoin ℚ S := by
  obtain ⟨n, G, hn, hG⟩ := P.exists_pos_nat_mul_eq_aeval2 hF
  have h := P.aeval_mem_adjoin_of_range_subset G hS
  rw [hG] at h
  have hn' : (n : ℚ)⁻¹ • ((n : FunctionField3 g) * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) F) =
      algebraMap (SiegelChartAlgebra g) (FunctionField3 g) F := by
    rw [Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ (FunctionField3 g)) n, ← map_mul,
      inv_mul_cancel₀ (by exact_mod_cast hn.ne'), map_one, one_mul]
  rw [← hn']
  exact Subalgebra.smul_mem _ h _

private theorem updated_frame_det_mem_adjoin (f : Frame g M) (i : ExtendedSymmetricIndex g) {F : SiegelChartAlgebra g}
    (hF : F ∈ thetaJacobianAlgebra g M) {S : Set (FunctionField3 g)} (hS : Set.range P.generator4 ⊆ S) :
    ((Matrix.of fun a j : ExtendedSymmetricIndex g => normalizedChartDerivation a (P.generator4 (Sum.inl (f j)))).updateCol i
      fun a => normalizedChartDerivation a (algebraMap (SiegelChartAlgebra g) (FunctionField3 g) F)).det ∈ Algebra.adjoin ℚ S := by
  have heq : (Matrix.of fun a j : ExtendedSymmetricIndex g => normalizedChartDerivation a (P.generator4 (Sum.inl (f j)))).updateCol i
      (fun a => normalizedChartDerivation a (algebraMap (SiegelChartAlgebra g) (FunctionField3 g) F)) =
      Matrix.of fun a j => normalizedChartDerivation a (algebraMap (SiegelChartAlgebra g) (FunctionField3 g)
        (Function.update (fun s => thetaGenerator M (f s)) i F j)) := by
    ext a j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, generator4]
  rw [heq, det_chart_derivations_eq_jacobian]
  exact P.algebra_map_mem_adjoin_of_range_subset (normalized_jacobian_mem_algebra hF f i) hS

private theorem frame_injective_of_not_mem_ideal {c : ℕ} (W : Frame g M → MvPolynomial P.PresentationVariable2 ℤ)
    (hW : ∀ f, aeval P.generator4 (W f) = c * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (frameJacobianForm M f))
    {f : Frame g M} (hf : W f ∉ P.relationIdeal2) : Function.Injective f := by
  intro i j hij
  by_contra hNonzero
  apply hf
  rw [mem_relation_ideal_iff, hW]
  have h := det_chart_derivations_eq_jacobian (fun s => thetaGenerator M (f s))
  rw [Matrix.det_zero_of_column_eq hNonzero (fun a => by simp only [Matrix.of_apply, hij])] at h
  change (c : FunctionField3 g) * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (normalizedJacobian fun s => thetaGenerator M (f s)) = 0
  rw [← h, mul_zero]

private theorem etale_of_subsingleton_target {R S : Type*} [CommRing R] [CommRing S] [Subsingleton S]
    (f : R →+* S) : f.Etale := by
  let := f.toAlgebra
  exact RingHom.etale_algebraMap.2 inferInstance

private theorem transport_equations_preserve_det {V : Type*} [DecidableEq V] [Fintype V] {s s' : Finset V} (h : s = s')
    (e : (sᶜ : Finset V) → MvPolynomial V ℤ) :
    ∃ e' : (s'ᶜ : Finset V) → MvPolynomial V ℤ, Set.range e' = Set.range e ∧
      (Matrix.of fun i j : (s'ᶜ : Finset V) => pderiv (j : V) (e' i)).det =
        (Matrix.of fun i j : (sᶜ : Finset V) => pderiv (j : V) (e i)).det := by
  subst h
  exact ⟨e, rfl, rfl⟩

theorem exists_etale_localized_chart (hfin : thetaJacobianModuleFinite g M) (hTraceEq12 : thetaJacobianTrdegBound g M)
    (hAdmissible49 : ThetaProductRadicalMembership g M) {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.PresentationVariable2 ℤ)
    (hDerivativeSpec : ∀ f, (W f).IsWeightedHomogeneous P.lossWeight (thetaFrameExponent g))
    (hW : ∀ f, aeval P.generator4 (W f) = c * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (frameJacobianForm M f))
    (D : (Fin g → ThetaCharacteristic g M) → MvPolynomial P.PresentationVariable2 ℤ)
    (hDHomog : ∀ E, (D E).IsWeightedHomogeneous P.lossWeight (g + 2))
    (hD : ∀ E, aeval P.generator4 (D E) = c * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (scaledGradientDet M E))
    {r : ℕ} (ch : Fin r → MvPolynomial P.PresentationVariable2 ℤ)
    (hCLe3 : ∀ k, (ch k).IsWeightedHomogeneous P.lossWeight (4 ^ g))
    (hch : ∀ k, ∃ n : (ThetaCharacteristic g 2 → ThetaCharacteristic g M) → ℤ,
      (∀ σ, n σ ≠ 0 → IsParityLift σ) ∧
        aeval P.generator4 (ch k) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (thetaProductLinearCombination M n)) :
    ∃ (a : ℤ) (m : ℕ) (chart2 : Fin m → Fin r × Frame g M × (Fin g → ThetaCharacteristic g M))
      (eqn : ∀ α, ((Finset.univ.image fun i => (Sum.inl ((chart2 α).2.1 i) : P.PresentationVariable2))ᶜ : Finset P.PresentationVariable2) →
        MvPolynomial P.PresentationVariable2 ℤ)
      (Δ : Fin m → MvPolynomial P.PresentationVariable2 ℤ), a ≠ 0 ∧
      (∀ α i, eqn α i ∈ P.relationIdeal2) ∧ (∀ α, ∃ e, (Δ α).IsWeightedHomogeneous P.lossWeight e) ∧
      (∀ α, (Matrix.of fun i j :
        ((Finset.univ.image fun i => (Sum.inl ((chart2 α).2.1 i) : P.PresentationVariable2))ᶜ : Finset P.PresentationVariable2) =>
          pderiv (j : P.PresentationVariable2) (eqn α i)).det ∣ Δ α) ∧
      (∀ α, ∀ G ∈ P.relationIdeal2, Δ α * G ∈ Ideal.span (Set.range (eqn α))) ∧
      (∀ α, W (chart2 α).2.1 ∉ P.relationIdeal2 ∧ D (chart2 α).2.2 ∉ P.relationIdeal2 ∧
        C a * (ch (chart2 α).1 * D (chart2 α).2.2 * W (chart2 α).2.1) ∣ Δ α) ∧
      (∀ k f E, C a * (ch k * D E * W f) ∈ (P.relationIdeal2 ⊔ Ideal.span (Set.range Δ)).radical) ∧
      ∀ k f E, (aeval fun i : ExtendedSymmetricIndex g => algebraMap P.differenceQuotient
          (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 (C a * (ch k * D E * W f))))
          (Ideal.Quotient.mk P.relationIdeal2 (X (Sum.inl (f i)))) :
        MvPolynomial (ExtendedSymmetricIndex g) ℤ →ₐ[ℤ]
          Localization.Away (Ideal.Quotient.mk P.relationIdeal2 (C a * (ch k * D E * W f)))).toRingHom.Etale := by
  classical
  let t : Fin r × Frame g M × (Fin g → ThetaCharacteristic g M) → MvPolynomial P.PresentationVariable2 ℤ :=
    fun x => ch x.1 * D x.2.2 * W x.2.1
  let Φ := {x : Fin r × Frame g M × (Fin g → ThetaCharacteristic g M) // t x ∉ P.relationIdeal2}
  have hWNotMem : ∀ l : Φ, W l.1.2.1 ∉ P.relationIdeal2 := fun l h => l.2 (P.relationIdeal2.mul_mem_left _ h)
  have hDNotMem : ∀ l : Φ, D l.1.2.2 ∉ P.relationIdeal2 := fun l h =>
    l.2 (P.relationIdeal2.mul_mem_right (W l.1.2.1) (P.relationIdeal2.mul_mem_left (ch l.1.1) h))
  let fr : Φ → ExtendedSymmetricIndex g ↪ P.PresentationVariable2 := fun l =>
    ⟨fun i => Sum.inl (l.1.2.1 i), Sum.inl_injective.comp (P.frame_injective_of_not_mem_ideal W hW (hWNotMem l))⟩
  have hEvalNe : ∀ l : Φ, aeval P.generator4 (t l.1) ≠ 0 := fun l h => l.2 ((P.mem_relation_ideal_iff _).2 h)
  let t' : Φ → FunctionField3 g := fun l => (aeval P.generator4 (t l.1))⁻¹
  have ht' : ∀ l, aeval P.generator4 (t l.1) * t' l = 1 := fun l => mul_inv_cancel₀ (hEvalNe l)
  let S : Φ → Set (FunctionField3 g) := fun l => insert (t' l) (Set.range P.generator4)
  have hsub : ∀ l, Set.range P.generator4 ⊆ S l := fun l => Set.subset_insert _ _
  let w : Φ → FunctionField3 g := fun l =>
    (c : FunctionField3 g) * aeval P.generator4 (ch l.1.1) * aeval P.generator4 (D l.1.2.2) * t' l
  have hw : ∀ l, w l ∈ Algebra.adjoin ℚ (S l) := fun l =>
    mul_mem (mul_mem (mul_mem (natCast_mem _ c) (P.aeval_mem_adjoin_of_range_subset _ (hsub l)))
      (P.aeval_mem_adjoin_of_range_subset _ (hsub l))) (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hMatrixEq : ∀ l : Φ, (Matrix.of fun a j => normalizedChartDerivation a (P.generator4 (fr l j))) =
      Matrix.of fun a j : ExtendedSymmetricIndex g => normalizedChartDerivation a (P.generator4 (Sum.inl (l.1.2.1 j))) :=
    fun l => rfl
  have hDetInv : ∀ l, w l * (Matrix.of fun a j => normalizedChartDerivation a (P.generator4 (fr l j))).det = 1 := by
    intro l
    have hm : (Matrix.of fun a j : ExtendedSymmetricIndex g => normalizedChartDerivation a (P.generator4 (Sum.inl (l.1.2.1 j)))) =
        Matrix.of fun a j => normalizedChartDerivation a
          (algebraMap (SiegelChartAlgebra g) (FunctionField3 g) ((fun s => thetaGenerator M (l.1.2.1 s)) j)) := by
      ext a j; simp [generator4]
    rw [hMatrixEq, hm, det_chart_derivations_eq_jacobian]
    have hf : algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (normalizedJacobian fun s => thetaGenerator M (l.1.2.1 s)) =
        algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (frameJacobianForm M l.1.2.1) := rfl
    have h1 := ht' l
    simp only [t, map_mul, hW] at h1
    rw [hf]
    simp only [w]
    linear_combination h1
  have hinv : ∀ l : Φ, (aeval P.generator4 (ch l.1.1))⁻¹ ∈ Algebra.adjoin ℚ (S l) := by
    intro l
    have h1 := ht' l
    simp only [t, map_mul] at h1
    have h2 : (aeval P.generator4 (D l.1.2.2) * aeval P.generator4 (W l.1.2.1) * t' l) *
        aeval P.generator4 (ch l.1.1) = 1 := by linear_combination h1
    rw [← eq_inv_of_mul_eq_one_left h2]
    exact mul_mem (mul_mem (P.aeval_mem_adjoin_of_range_subset _ (hsub l)) (P.aeval_mem_adjoin_of_range_subset _ (hsub l)))
      (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hs : ∀ l v i, ((Matrix.of fun a j => normalizedChartDerivation a (P.generator4 (fr l j))).updateCol i
      fun a => normalizedChartDerivation a (P.generator4 v)).det ∈ Algebra.adjoin ℚ (S l) := by
    intro l v i
    rw [hMatrixEq]
    rcases v with b | y
    · exact P.updated_frame_det_mem_adjoin l.1.2.1 i (theta_constant_mem_jacobian_algebra M b) (hsub l)
    · obtain ⟨nn, hnn, hNilSpec⟩ := hch l.1.1
      obtain ⟨hIntegral, hint⟩ := P.aeval_mem_field_and_isIntegral (X (Sum.inr y))
      rw [aeval_X] at hIntegral hint
      obtain ⟨m, hm⟩ := integral_mul_product_pow_mem hfin hTraceEq12 hAdmissible49 hnn hIntegral hint
      obtain ⟨F, hF, hFEq⟩ := Subalgebra.mem_map.1 hm
      set χ := algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (thetaProductLinearCombination M nn) with hChiDef
      have hF' : algebraMap (SiegelChartAlgebra g) (FunctionField3 g) F = P.generator4 (Sum.inr y) * χ ^ m := by
        rw [← hFEq]; rfl
      have hχ : χ ≠ 0 := by
        intro h0
        apply hEvalNe l
        simp only [t, map_mul, hNilSpec, h0, zero_mul]
      have hChiMemAdjoin : χ ∈ Algebra.adjoin ℚ (S l) := hNilSpec ▸ P.aeval_mem_adjoin_of_range_subset _ (hsub l)
      have hInvMem : χ⁻¹ ∈ Algebra.adjoin ℚ (S l) := hNilSpec ▸ hinv l
      have hPowCancel : χ⁻¹ ^ m * χ ^ m = 1 := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hχ)]
      have hcol : (fun a => normalizedChartDerivation a (P.generator4 (Sum.inr y))) =
          (χ⁻¹ ^ m) • (fun a => normalizedChartDerivation a (algebraMap (SiegelChartAlgebra g) (FunctionField3 g) F)) +
          (-(χ⁻¹ ^ m * ((m : FunctionField3 g) * P.generator4 (Sum.inr y) * χ ^ (m - 1)))) •
            (fun a => normalizedChartDerivation a χ) := by
        funext a
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hF', Derivation.leibniz, Derivation.leibniz_pow,
          nsmul_eq_mul]
        linear_combination (-(normalizedChartDerivation a (P.generator4 (Sum.inr y)))) * hPowCancel
      rw [hcol, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, Matrix.det_updateCol_smul]
      refine add_mem (mul_mem (pow_mem hInvMem m) (P.updated_frame_det_mem_adjoin _ i hF (hsub l)))
        (mul_mem (neg_mem (mul_mem (pow_mem hInvMem m) (mul_mem (mul_mem (natCast_mem _ m)
          (Algebra.subset_adjoin (hsub l ⟨_, rfl⟩))) (pow_mem hChiMemAdjoin _))))
          (P.updated_frame_det_mem_adjoin _ i (theta_product_sum_mem_algebra M nn) (hsub l)))
  obtain ⟨a, n, frame, eqn, Δ, ha, hVPrimeSq, hhom, hEqnData, hSpan, hdvd, hRadLe, het⟩ :=
    CotangentLifting.exists_scalar_etale_coordinate_charts (K := ℚ) (H := FunctionField3 g) (ι := ExtendedSymmetricIndex g) P.lossWeight P.generator4
      P.relationIdeal2 P.mem_relation_ideal_iff (fun G hG m => P.weighted_component_mem_kernel hG m) fr
      (fun l => t l.1) (fun l => ⟨_, ((hCLe3 l.1.1).mul (hDHomog l.1.2.2)).mul (hDerivativeSpec l.1.2.1)⟩) t' ht'
      (fun _ a => normalizedChartDerivation a) w hw hDetInv hs (P.trdeg_quotient_le hTraceEq12)
  have hFrameExt : ∀ α, ∃ e' : ((Finset.univ.image fun i => (Sum.inl ((frame α).1.2.1 i) : P.PresentationVariable2))ᶜ :
      Finset P.PresentationVariable2) → MvPolynomial P.PresentationVariable2 ℤ, Set.range e' = Set.range (eqn α) ∧
      (Matrix.of fun i j : ((Finset.univ.image fun i => (Sum.inl ((frame α).1.2.1 i) : P.PresentationVariable2))ᶜ :
        Finset P.PresentationVariable2) => pderiv (j : P.PresentationVariable2) (e' i)).det =
      (Matrix.of fun i j : ((Finset.univ.map (fr (frame α)))ᶜ : Finset P.PresentationVariable2) =>
        pderiv (j : P.PresentationVariable2) (eqn α i)).det :=
    fun α => transport_equations_preserve_det (by rw [Finset.map_eq_image]; rfl) (eqn α)
  choose eqnValue hrange hdet' using hFrameExt
  refine ⟨a, n, fun α => (frame α).1, eqnValue, Δ, ha, ?_, hhom, ?_, ?_, ?_, ?_, ?_⟩
  · intro α i
    obtain ⟨j, hj⟩ : eqnValue α i ∈ Set.range (eqn α) := hrange α ▸ ⟨i, rfl⟩
    rw [← hj]
    exact hVPrimeSq α j
  · intro α
    rw [hdet' α]
    exact hEqnData α
  · intro α G hG
    rw [hrange α]
    exact hSpan α G hG
  · intro α
    exact ⟨hWNotMem _, hDNotMem _, hdvd α⟩
  · intro k f E
    by_cases hx : t (k, f, E) ∈ P.relationIdeal2
    · exact Ideal.le_radical (Ideal.mem_sup_left (P.relationIdeal2.mul_mem_left _ hx))
    · exact hRadLe ⟨(k, f, E), hx⟩
  · intro k f E
    by_cases hx : t (k, f, E) ∈ P.relationIdeal2
    · have h0 : Ideal.Quotient.mk P.relationIdeal2 (C a * (ch k * D E * W f)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (P.relationIdeal2.mul_mem_left _ hx)
      have : Subsingleton (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 (C a * (ch k * D E * W f)))) :=
        IsLocalization.subsingleton (M := Submonoid.powers (Ideal.Quotient.mk P.relationIdeal2 (C a * (ch k * D E * W f))))
          (by rw [h0]; exact Submonoid.mem_powers 0)
      exact etale_of_subsingleton_target _
    · exact het ⟨(k, f, E), hx⟩

end NormalThetaPresentation

end ArithmeticCore.AbelianHeights2
