/- Reading edition
Combines several analytic and algebraic inputs, including a theta-ratio representation of
rational functions, to establish the final conclusion of this stage.
-/

module
public import P.AbelianHeights.T.ThetaFractionLocalRepresentation

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

theorem theta_representation_assembly : ThetaModelAssembly := by
  intro hSAux hprime hMeasureZero hSetEq hLogHeight hgen _ M hM hAuxBound K _ A σ Ω hOmegaPos hOmegaAux5 L _ _ _ j i y hCompEq hy
    hTorsion2
  obtain ⟨U, t, u, N, hExp, hDetSize, hExtra⟩ := hOmegaAux5
  haveI : (thetaRelationIdeal L i Ω M).IsPrime := hprime A.dim M L i Ω hOmegaPos
  obtain ⟨hFirst, -, hindep⟩ := hSetEq K A σ U t u N M hM hExp hDetSize
  have hAvoid4 : X (zeroCharacteristic hM) ∉ thetaRelationIdeal L i Ω M := hMeasureZero A.dim M hM L i Ω hOmegaPos
  have hThetaNe2 : thetaPolynomialMap M L i Ω (X (zeroCharacteristic hM)) ≠ 0 := fun h0 =>
    hAvoid4 (by rw [← ker_theta_polynomial_map]; exact RingHom.mem_ker.2 h0)
  have hrep : ∀ c, isSpanRepresentable M A i Ω (A.scaledMatrixUniformization u N M)
      (thetaPolynomialMap M L i Ω (X c) / thetaPolynomialMap M L i Ω (X (zeroCharacteristic hM))) := fun c =>
    is_span_representable_theta_ratio hSAux hOmegaPos hM hAvoid4
      (hLogHeight M hM hAuxBound K A σ Ω U t u N hOmegaPos ⟨hExp, hDetSize, hExtra⟩ L j i y hCompEq hy hTorsion2 c)
  have hPolyAux4 : ∀ P : MvPolynomial (ThetaCharacteristic A.dim M) L,
      aeval (fun c => thetaPolynomialMap M L i Ω (X c) /
        thetaPolynomialMap M L i Ω (X (zeroCharacteristic hM))) P ∈
        thetaFunctionField hM (thetaPolynomialMap M L i Ω) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simpa using IntermediateField.algebraMap_mem _ a
    | add p q hp hq => simpa using add_mem hp hq
    | mul_X p c hp =>
      rw [map_mul, aeval_X]
      exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩)
  have hex : ∀ f : A.functionField2, ∃ x ∈ thetaFunctionField hM (thetaPolynomialMap M L i Ω),
      matchesThetaFraction M A i Ω (A.scaledMatrixUniformization u N M) f x := by
    intro f
    haveI : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
    obtain ⟨hPoint15, -, hFrame29, hInterpretationSpec, hPointSpec4⟩ := exists_open_nonvanishing_theta_eval (A := A) hSAux hOmegaPos hAvoid4
      isOpen_univ Set.univ_nonempty
    obtain ⟨P, Q, e, h, V, hP, hQ, hPointMem4, hV, hNonzero, hf, hPQ⟩ :=
      hgen M hM hAuxBound K A σ Ω U t u N hOmegaPos ⟨hExp, hDetSize, hExtra⟩ f hPoint15 hFrame29 hInterpretationSpec
    obtain ⟨m, w, gradP, gradQ, hw, hjAux, hjAuxTwo, hPEq, hQSpec8⟩ := exists_complex_linear_decomp_homog i P Q hP hQ
    let ρ := thetaPolynomialMap M L i Ω
    let zc := zeroCharacteristic (g := A.dim) hM
    let D : (Fin A.dim → ℂ) → ℂ := thetaPolynomialEval i Ω M (X zc ^ e)
    have hD : ∀ z, thetaPolynomialEval i Ω M (X zc) z ≠ 0 → D z ≠ 0 := fun z hz => by
      have : D z = thetaPolynomialEval i Ω M (X zc) z ^ e := by simp [D, thetaPolynomialEval]
      rw [this]
      exact pow_ne_zero _ hz
    have hPolyLocal : ∀ (R : MvPolynomial (ThetaCharacteristic A.dim M) L) (V' : Set (Fin A.dim → ℂ)),
        (∀ z ∈ V', thetaPolynomialEval i Ω M (X zc) z ≠ 0) → isThetaFractionEval M i Ω (ρ R / ρ (X zc) ^ e)
          (fun z => thetaPolynomialEval i Ω M R z / D z) V' :=
      fun R V' hV' => ⟨R, X zc ^ e, by rw [map_pow], fun z hz => ⟨hD z (hV' z hz), rfl⟩⟩
    let conicParam : Fin (m + m) → thetaFractionField M L i Ω :=
      Fin.append (fun j => ρ (gradP j) / ρ (X zc) ^ e) (fun j => ρ (gradQ j) / ρ (X zc) ^ e)
    have hConic : ∀ q, isSpanRepresentable M A i Ω (A.scaledMatrixUniformization u N M) (conicParam q) := by
      intro q
      induction q using Fin.addCases with
      | left j =>
        simp only [conicParam, Fin.append_left]
        rw [homog_div_pow_eq_aeval_ratios ρ hThetaNe2 (hjAux j)]
        exact is_span_representable_aeval hrep _
      | right j =>
        simp only [conicParam, Fin.append_right]
        rw [homog_div_pow_eq_aeval_ratios ρ hThetaNe2 (hjAuxTwo j)]
        exact is_span_representable_aeval hrep _
    obtain ⟨n, a, hRep, hrv⟩ := is_joint_span_representable_of_forall _ conicParam hConic
    have hConicLeft : ∀ j, conicParam (Fin.castAdd m j) = ρ (gradP j) / ρ (X zc) ^ e := fun j =>
      Fin.append_left _ _ j
    have hConicRight : ∀ j, conicParam (Fin.natAdd m j) = ρ (gradQ j) / ρ (X zc) ^ e := fun j =>
      Fin.append_right _ _ j
    let finBasis2 := Module.finBasis K L
    let d := Module.finrank K L
    let coordFun : Fin m → Fin d → A.functionField2 := fun j l =>
      ∑ k, algebraMap K A.functionField2 (finBasis2.repr (a (Fin.natAdd m j) k) l) * (f * hRep k) +
        ∑ k, algebraMap K A.functionField2 (finBasis2.repr (-a (Fin.castAdd m j) k) l) * hRep k
    let G : ((Fin A.dim → ℂ) → ℂ) → (Fin n → (Fin A.dim → ℂ) → ℂ) → Fin m → Fin d →
        (Fin A.dim → ℂ) → ℂ := fun hf' hh j l z =>
      ∑ k, σ (finBasis2.repr (a (Fin.natAdd m j) k) l) * (hf' z * hh k z) +
        ∑ k, σ (finBasis2.repr (-a (Fin.castAdd m j) k) l) * hh k z
    have hTransfer : ∀ (V' : Set (Fin A.dim → ℂ)) (hf' : (Fin A.dim → ℂ) → ℂ)
        (hh : Fin n → (Fin A.dim → ℂ) → ℂ), A.representsLocallyOn (A.scaledMatrixUniformization u N M) f hf' V' →
        (∀ k, A.representsLocallyOn (A.scaledMatrixUniformization u N M) (hRep k) (hh k) V') →
        ∀ j l, A.representsLocallyOn (A.scaledMatrixUniformization u N M) (coordFun j l) (G hf' hh j l) V' := by
      intro V' hf' hh hfv hRank8 j l
      exact ((A.function_field_eval_linear_combination (A.scaledMatrixUniformization u N M) _ (fun k => f * hRep k)
        (fun k z => hf' z * hh k z) fun k => hfv.mul A _ (hRank8 k)).add A _
        (A.function_field_eval_linear_combination (A.scaledMatrixUniformization u N M) _ hRep hh hRank8)).congr A _ fun z _ => rfl
    have hEvalComp : ∀ (hf' : (Fin A.dim → ℂ) → ℂ) (hh : Fin n → (Fin A.dim → ℂ) → ℂ) j z,
        ∑ l, i (finBasis2 l) * G hf' hh j l z =
          hf' z * (∑ k, i (a (Fin.natAdd m j) k) * hh k z) -
            ∑ k, i (a (Fin.castAdd m j) k) * hh k z := by
      intro hf' hh j z
      simp only [G, mul_add, Finset.sum_add_distrib]
      rw [sum_basis_repr_mul_eq_sum finBasis2 σ i hCompEq, sum_basis_repr_mul_eq_sum finBasis2 σ i hCompEq (fun k => -a (Fin.castAdd m j) k)]
      simp only [map_neg, neg_mul, Finset.sum_neg_distrib, Finset.mul_sum, ← sub_eq_add_neg]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hQuadZero : ∀ j l, coordFun j l = 0 := by
      obtain ⟨setV2, hVSubset2, hV1, hne1, hh, hRank8, hCoord12⟩ := hrv V hV hNonzero
      let e' : Fin d × Fin m ≃ Fin (d * m) := finProdFinEquiv
      have hLinIndep19 : (letI := σ.toAlgebra; LinearIndependent K
          fun q : Fin (d * m) => i (finBasis2 (e'.symm q).1) * w (e'.symm q).2) := by
        letI : Algebra L ℂ := i.toAlgebra
        letI : Algebra K ℂ := σ.toAlgebra
        haveI : IsScalarTower K L ℂ := IsScalarTower.of_algebraMap_eq fun k => by
          simp only [RingHom.algebraMap_toAlgebra, ← hCompEq, RingHom.comp_apply]
        have := (linearIndependent_smul finBasis2.linearIndependent hw).comp e'.symm e'.symm.injective
        convert this using 1
        funext q
        simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
      have hY : ∀ j, ∀ z ∈ setV2, (∑ k, i (a (Fin.castAdd m j) k) * hh k z) =
          thetaPolynomialEval i Ω M (gradP j) z / D z ∧
          (∑ k, i (a (Fin.natAdd m j) k) * hh k z) = thetaPolynomialEval i Ω M (gradQ j) z / D z := by
        intro j z hz
        have h1 := hCoord12 (Fin.castAdd m j)
        have h2 := hCoord12 (Fin.natAdd m j)
        rw [hConicLeft] at h1
        rw [hConicRight] at h2
        exact ⟨h1.eq_on (hPolyLocal _ _ fun z hz => hPointSpec4 z (hPointMem4 (hVSubset2 hz))) z hz,
          h2.eq_on (hPolyLocal _ _ fun z hz => hPointSpec4 z (hPointMem4 (hVSubset2 hz))) z hz⟩
      have hIndep78 := hindep _ (fun q => i (finBasis2 (e'.symm q).1) * w (e'.symm q).2)
        (fun q => coordFun (e'.symm q).2 (e'.symm q).1) (fun q => G h hh (e'.symm q).2 (e'.symm q).1)
        setV2 hV1 hne1 hLinIndep19 (fun q => hTransfer setV2 h hh (hf.mono A _ hVSubset2) hRank8 _ _) (fun z hz => by
          obtain ⟨hQz, hPz2⟩ := hPQ z (hVSubset2 hz)
          have hDz := hD z (hPointSpec4 z (hPointMem4 (hVSubset2 hz)))
          rw [show (∑ q, i (finBasis2 (e'.symm q).1) * w (e'.symm q).2 *
              G h hh (e'.symm q).2 (e'.symm q).1 z) =
              ∑ p : Fin d × Fin m, i (finBasis2 p.1) * w p.2 * G h hh p.2 p.1 z from
            e'.symm.sum_comp (fun p : Fin d × Fin m => i (finBasis2 p.1) * w p.2 * G h hh p.2 p.1 z),
            Fintype.sum_prod_type, Finset.sum_comm]
          have hj : ∀ j, ∑ l, i (finBasis2 l) * w j * G h hh j l z =
              w j * (h z * (thetaPolynomialEval i Ω M (gradQ j) z / D z) - thetaPolynomialEval i Ω M (gradP j) z / D z) := by
            intro j
            rw [← ((hY j) z hz).1, ← ((hY j) z hz).2, ← hEvalComp h hh j z, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
          rw [Finset.sum_congr rfl fun j _ => hj j]
          have hPz : eval (fun c => thetaSeries M Ω z c) P =
              ∑ j, w j * thetaPolynomialEval i Ω M (gradP j) z := hPEq _
          have hQEval : eval (fun c => thetaSeries M Ω z c) Q =
              ∑ j, w j * thetaPolynomialEval i Ω M (gradQ j) z := hQSpec8 _
          have key : h z * eval (fun c => thetaSeries M Ω z c) Q -
              eval (fun c => thetaSeries M Ω z c) P = 0 := by
            rw [hPz2, div_mul_cancel₀ _ hQz, sub_self]
          rw [hPz, hQEval] at key
          have : ∑ j, w j * (h z * (thetaPolynomialEval i Ω M (gradQ j) z / D z) -
              thetaPolynomialEval i Ω M (gradP j) z / D z) =
              (h z * ∑ j, w j * thetaPolynomialEval i Ω M (gradQ j) z -
                ∑ j, w j * thetaPolynomialEval i Ω M (gradP j) z) / D z := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
            exact Finset.sum_congr rfl fun _ _ => by field_simp
          rw [this, key, zero_div])
      intro j l
      simpa [e'] using hIndep78 (e' (l, j))
    obtain ⟨z₁, hz₁⟩ := hNonzero
    have hSumNe : ∑ j, w j * thetaPolynomialEval i Ω M (gradQ j) z₁ ≠ 0 := by
      have : eval (fun c => thetaSeries M Ω z₁ c) Q =
          ∑ j, w j * thetaPolynomialEval i Ω M (gradQ j) z₁ := hQSpec8 _
      rw [← this]
      exact (hPQ z₁ hz₁).1
    obtain ⟨j₀, -, hwNe⟩ := Finset.exists_ne_zero_of_sum_ne_zero hSumNe
    have hRightNeZero : thetaPolynomialEval i Ω M (gradQ j₀) z₁ ≠ 0 := right_ne_zero_of_mul hwNe
    have hNotMem : gradQ j₀ ∉ thetaRelationIdeal L i Ω M := fun hmem =>
      hRightNeZero ((mem_theta_ideal_iff i Ω _).1 hmem z₁)
    refine ⟨ρ (gradP j₀) / ρ (gradQ j₀), ?_, ?_⟩
    · have hPowNe : ρ (X zc) ^ e ≠ 0 := pow_ne_zero _ hThetaNe2
      rw [← div_div_div_cancel_right₀ hPowNe, homog_div_pow_eq_aeval_ratios ρ hThetaNe2 (hjAux j₀),
        homog_div_pow_eq_aeval_ratios ρ hThetaNe2 (hjAuxTwo j₀)]
      exact div_mem (hPolyAux4 _) (hPolyAux4 _)
    · intro V₀ hVAux hSubNeZero
      obtain ⟨hSingleton, hHeightAux12, hAux, hLocalSpec8, hQSpec13⟩ :=
        exists_open_nonvanishing_theta_eval (A := A) hSAux hOmegaPos hNotMem hVAux hSubNeZero
      obtain ⟨setW, hSubset11, hOpen, hMulAux5, hPowSpec⟩ :=
        exists_open_nonvanishing_theta_eval (A := A) hSAux hOmegaPos hAvoid4 hAux hLocalSpec8
      obtain ⟨setV, hSubsetAux, hV2, hne2, hh, hRank8, hCoord12⟩ := hrv setW hOpen hMulAux5
      obtain ⟨hf', chartSet, hVThreeSubset, hV3, hDiff, -, hfv⟩ := hFirst f setV hV2 hne2
      refine ⟨chartSet, hVThreeSubset.trans (hSubsetAux.trans (hSubset11.trans hHeightAux12)), hV3, hDiff, hf', hfv, gradP j₀,
        gradQ j₀, rfl, fun z hz => ⟨hQSpec13 z (hSubset11 (hSubsetAux (hVThreeSubset hz))), ?_⟩⟩
      have hThetaNe : ∀ z ∈ chartSet, thetaPolynomialEval i Ω M (X zc) z ≠ 0 := fun z hz => hPowSpec z (hSubsetAux (hVThreeSubset hz))
      have hFamilySpec9 : ∀ k, A.representsLocallyOn (A.scaledMatrixUniformization u N M) (hRep k) (hh k) chartSet := fun k =>
        (hRank8 k).mono A _ hVThreeSubset
      have hG : ∀ l, G hf' hh j₀ l z = 0 := by
        intro l
        have hEvalZero := hTransfer chartSet hf' hh hfv hFamilySpec9 j₀ l
        rw [hQuadZero j₀ l] at hEvalZero
        have hConicZero : A.representsLocallyOn (A.scaledMatrixUniformization u N M) (0 : A.functionField2) (fun _ => 0) chartSet := by
          simpa using A.function_field_eval_const (A.scaledMatrixUniformization u N M) (0 : K) chartSet
        exact hEvalZero.eq_on_of_same_function A _ hConicZero z hz
      have hSumZero := hEvalComp hf' hh j₀ z
      simp only [hG, mul_zero, Finset.sum_const_zero] at hSumZero
      have h1 := hCoord12 (Fin.castAdd m j₀)
      have h2 := hCoord12 (Fin.natAdd m j₀)
      rw [hConicLeft] at h1
      rw [hConicRight] at h2
      have e1 := (h1.mono hVThreeSubset).eq_on (hPolyLocal _ _ hThetaNe) z hz
      have e2 := (h2.mono hVThreeSubset).eq_on (hPolyLocal _ _ hThetaNe) z hz
      rw [e1, e2] at hSumZero
      have hDz := hD z (hThetaNe z hz)
      have hQz := hQSpec13 z (hSubset11 (hSubsetAux (hVThreeSubset hz)))
      rw [eq_div_iff hQz]
      field_simp at hSumZero
      linear_combination -hSumZero
  choose φ₀ hEvalCompat4 hφ using hex
  have hPhiEval : ∀ f x, matchesThetaFraction M A i Ω (A.scaledMatrixUniformization u N M) f x → φ₀ f = x :=
    fun f x hx => (hφ f).eq hSAux hOmegaPos hx
  have hFamilyBound6 : ∀ k : K, matchesThetaFraction M A i Ω (A.scaledMatrixUniformization u N M)
      (algebraMap K A.functionField2 k) (algebraMap L _ (algebraMap K L k)) :=
    matches_theta_fraction_algebra_map hCompEq
  let φ : A.functionField2 →+* thetaFunctionField hM (thetaPolynomialMap M L i Ω) :=
    { toFun := fun f => ⟨φ₀ f, hEvalCompat4 f⟩
      map_one' := Subtype.ext (hPhiEval 1 1 (by simpa using hFamilyBound6 1))
      map_mul' := fun f f' => Subtype.ext (hPhiEval _ _ ((hφ f).mul (hφ f')))
      map_zero' := Subtype.ext (hPhiEval 0 0 (by simpa using hFamilyBound6 0))
      map_add' := fun f f' => Subtype.ext (hPhiEval _ _ ((hφ f).add (hφ f'))) }
  have hPhiCoe : ∀ f, ((φ f : thetaFunctionField hM (thetaPolynomialMap M L i Ω)) :
      thetaFractionField M L i Ω) = φ₀ f := fun f => rfl
  refine ⟨thetaFractionField M L i Ω, inferInstance, inferInstance, thetaPolynomialMap M L i Ω, φ,
    theta_polynomial_map_realizes_ideal M L i Ω, ?_, ?_, ?_⟩
  · exact RingHom.ext fun k => Subtype.ext (hPhiEval _ _ (hFamilyBound6 k))
  · intro n x hx
    haveI : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
    let finBasis2 := Module.finBasis K L
    rw [Fintype.linearIndependent_iff] at hx
    apply linear_independent_of_sum_eq_zero
    intro g hg
    obtain ⟨V, -, hV, hNonzero, h, hh⟩ := matchesThetaFraction.exists_common_support n x (fun k => φ₀ (x k))
      (fun k => hφ (x k)) Set.univ isOpen_univ Set.univ_nonempty
    have hQuadZero : ∑ k, algebraMap L (thetaFractionField M L i Ω) (g k) * φ₀ (x k) = 0 := by
      have := congrArg Subtype.val hg
      rw [AddSubmonoidClass.coe_finset_sum] at this
      exact this
    have hRel := theta_fraction_eval_linear_combination hNonzero g (fun k => φ₀ (x k)) h (fun k => (hh k).2)
    rw [hQuadZero] at hRel
    have hZeroMem : isThetaFractionEval M i Ω (0 : thetaFractionField M L i Ω) (fun _ => 0) V := by
      simpa using theta_fraction_eval_const M i Ω (0 : L) V
    have hsum : ∀ z ∈ V, ∑ k, i (g k) * h k z = 0 := hRel.eq_on hZeroMem
    let cc : Fin n → Fin (Module.finrank K L) → K := fun k l => finBasis2.repr (g k) l
    have hig : ∀ k, i (g k) = ∑ l, σ (cc k l) * i (finBasis2 l) := by
      intro k
      conv_lhs => rw [← finBasis2.sum_repr (g k)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Algebra.smul_def, map_mul, ← hCompEq]
      rfl
    have hLinIndep19 : (letI := σ.toAlgebra; LinearIndependent K fun l => i (finBasis2 l)) := by
      letI := σ.toAlgebra
      let e : L →ₗ[K] ℂ :=
        { toFun := i
          map_add' := map_add i
          map_smul' := fun k ℓ => by
            simp only [Algebra.smul_def, map_mul, RingHom.id_apply, RingHom.algebraMap_toAlgebra,
              ← hCompEq, RingHom.comp_apply] }
      exact finBasis2.linearIndependent.map' e (LinearMap.ker_eq_bot.2 i.injective)
    have hIndep78 := hindep _ (fun l => i (finBasis2 l))
      (fun l => ∑ k, algebraMap K A.functionField2 (cc k l) * x k)
      (fun l z => ∑ k, σ (cc k l) * h k z) V hV hNonzero hLinIndep19
      (fun l => A.function_field_eval_linear_combination (A.scaledMatrixUniformization u N M) (fun k => cc k l) x h fun k => (hh k).1)
      (fun z hz => by
        rw [← hsum z hz]
        simp only [hig, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    have hcc : ∀ l k, cc k l = 0 := fun l =>
      hx (fun k => cc k l) (by simpa [Algebra.smul_def] using hIndep78 l)
    intro k
    exact finBasis2.ext_elem fun l => by rw [map_zero, Finsupp.zero_apply]; exact hcc l k
  · let S := Subfield.closure
      (Set.range (algebraMap L (thetaFunctionField hM (thetaPolynomialMap M L i Ω))) ∪ Set.range φ)
    let S' : Subfield (thetaFractionField M L i Ω) :=
      S.map (thetaFunctionField hM (thetaPolynomialMap M L i Ω)).val.toRingHom
    have hAlgMem : ∀ a : L, algebraMap L (thetaFractionField M L i Ω) a ∈ S' := fun a =>
      Subfield.mem_map.2 ⟨algebraMap L (thetaFunctionField hM (thetaPolynomialMap M L i Ω)) a, Subfield.subset_closure (Or.inl ⟨a, rfl⟩), rfl⟩
    have hPhiMem7 : ∀ f, φ₀ f ∈ S' := fun f =>
      Subfield.mem_map.2 ⟨φ f, Subfield.subset_closure (Or.inr ⟨f, rfl⟩), hPhiCoe f⟩
    have hRatioMem : ∀ c, thetaPolynomialMap M L i Ω (X c) /
        thetaPolynomialMap M L i Ω (X (zeroCharacteristic hM)) ∈ S' := by
      intro c
      obtain ⟨hPoint15, -, hFrame29, hInterpretationSpec, hPointSpec4⟩ := exists_open_nonvanishing_theta_eval (A := A) hSAux hOmegaPos hAvoid4
        isOpen_univ Set.univ_nonempty
      obtain ⟨n, a, f, hSpec⟩ := hLogHeight M hM hAuxBound K A σ Ω U t u N hOmegaPos
        ⟨hExp, hDetSize, hExtra⟩ L j i y hCompEq hy hTorsion2 c
      obtain ⟨h, V, hPointMem4, hV, hNonzero, hf, hrel⟩ := hSpec hPoint15 hFrame29 hInterpretationSpec
      obtain ⟨V', hVOpen, hV', hne', h', hh'⟩ := matchesThetaFraction.exists_common_support n f
        (fun k => φ₀ (f k)) (fun k => hφ (f k)) V hV hNonzero
      have hsum := theta_fraction_eval_linear_combination hne' a (fun k => φ₀ (f k)) h' (fun k => (hh' k).2)
      have hRatio : isThetaFractionEval M i Ω
          (thetaPolynomialMap M L i Ω (X c) / thetaPolynomialMap M L i Ω (X (zeroCharacteristic hM)))
          (fun z => ∑ k, i (a k) * h' k z) V' := by
        refine ⟨X c, X (zeroCharacteristic hM), rfl, fun z hz => ⟨hPointSpec4 z (hPointMem4 (hVOpen hz)), ?_⟩⟩
        have e1 : ∀ k, h' k z = h k z := fun k =>
          (hh' k).1.eq_on_of_same_function A _ ((hf k).mono A _ hVOpen) z hz
        simp only [e1, theta_polynomial_eval_X]
        rw [← hrel z (hVOpen hz)]
        rfl
      rw [← hsum.eq hSAux hOmegaPos hV' hne' hRatio]
      exact sum_mem fun k _ => mul_mem (hAlgMem _) (hPhiMem7 _)
    let I' := S'.toIntermediateField hAlgMem
    have hle : thetaFunctionField hM (thetaPolynomialMap M L i Ω) ≤ I' := IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨c, rfl⟩; exact hRatioMem c)
    refine eq_top_iff.2 fun s _ => ?_
    have hs : (s : thetaFractionField M L i Ω) ∈ S' := hle s.2
    obtain ⟨s', hs', hss'⟩ := hs
    have : s' = s := Subtype.ext hss'
    exact this ▸ hs'


end ArithmeticCore.AbelianHeights2
