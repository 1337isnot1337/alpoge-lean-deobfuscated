/- Reading edition
Shows the specialization kernel equals the theta ideal and that coordinate ratios are
realized by theta quotients off a null set, then assembles a theta function field
statement from supporting inputs.
-/

module
public import P.AbelianHeights.R.RegularModelHeightFinitenessAssembly

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial MeasureTheory Filter Topology

variable {g M : ℕ}

private lemma eval_two_hom_theta_series_apply {L : Type} [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (P : MvPolynomial (ThetaCharacteristic g M) L) (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
        (fun c z => thetaSeries M τ z c) P z =
      MvPolynomial.eval₂ i (fun c => thetaSeries M τ z c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Pi.add_apply, hp, hq, eval₂_add]
  | mul_X p c hp => rw [map_mul, Pi.mul_apply, hp, eval₂Hom_X', eval₂_mul, eval₂_X]

private lemma theta_polynomial_eval_continuous (hAn : ThetaSeriesAnalyticity) {L : Type} [Field L] (i : L →+* ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) (P : MvPolynomial (ThetaCharacteristic g M) L) :
    Continuous fun z => MvPolynomial.eval₂ i (fun c => thetaSeries M τ z c) P := by
  have hθ : ∀ c, Continuous fun z => thetaSeries M τ z c := fun c =>
    continuous_iff_continuousAt.2 fun z => (hAn g M τ hτ c z (Set.mem_univ z)).continuousAt
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval₂_C]; exact continuous_const
  | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
  | mul_X p c hp => simp only [eval₂_mul, eval₂_X]; exact hp.mul (hθ c)

private lemma ker_eq_theta_ideal {L : Type} [Field L] {i : L →+* ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F}
    (hρ : isThetaRealization L i τ M F ρ) :
    RingHom.ker ρ = thetaRelationIdeal2 L i τ M (Equiv.refl _) (fun _ => 1) := by
  rw [hρ]
  simp only [thetaRelationIdeal, thetaRelationIdeal2, one_mul, Equiv.refl_apply]

private lemma exists_theta_ratio_representation (hAn : ThetaSeriesAnalyticity) (hSep13 : nonIdealPolyAeNonzero) (hM : 0 < M)
    {L : Type} [Field L] (i : L →+* ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ)
    {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F}
    (hρ : isThetaRealization L i τ M F ρ) (h0 : ρ (X (zeroCharacteristic hM)) ≠ 0)
    (c : ThetaCharacteristic g M) :
    ∃ Q : MvPolynomial (ThetaCharacteristic g M) L,
      (Continuous fun z => MvPolynomial.eval₂ i (fun c => thetaSeries M τ z c) Q) ∧
      (∀ᵐ z, MvPolynomial.eval₂ i (fun c => thetaSeries M τ z c) Q ≠ 0) ∧
      ∀ z, MvPolynomial.eval₂ i (fun c => thetaSeries M τ z c) Q ≠ 0 →
        thetaSeries M τ z (zeroCharacteristic hM) ≠ 0 →
        evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ
            (ρ (X c) / ρ (X (zeroCharacteristic hM))) z =
          thetaSeries M τ z c / thetaSeries M τ z (zeroCharacteristic hM) := by
  have hex : ∃ PQ : MvPolynomial (ThetaCharacteristic g M) L × MvPolynomial (ThetaCharacteristic g M) L,
      ρ PQ.2 ≠ 0 ∧ ρ (X c) / ρ (X (zeroCharacteristic hM)) = ρ PQ.1 / ρ PQ.2 :=
    ⟨(X c, X (zeroCharacteristic hM)), h0, rfl⟩
  obtain ⟨hQ, hPQ⟩ := hex.choose_spec
  have hChooseNotMem : hex.choose.2 ∉ thetaRelationIdeal L i τ M := by
    rw [← hρ]; exact fun h => hQ (RingHom.mem_ker.mp h)
  have hrel : X c * hex.choose.2 - hex.choose.1 * X (zeroCharacteristic hM) ∈
      thetaRelationIdeal L i τ M := by
    rw [← hρ, RingHom.mem_ker, map_sub, map_mul, map_mul, sub_eq_zero]
    exact (div_eq_div_iff h0 hQ).mp hPQ
  refine ⟨hex.choose.2, theta_polynomial_eval_continuous hAn i hτ _, hSep13 g M τ hτ L i _ hChooseNotMem,
    fun z hQz hZRel => ?_⟩
  have hz := congrFun (RingHom.mem_ker.mp hrel) z
  rw [eval_two_hom_theta_series_apply] at hz
  simp only [eval₂_sub, eval₂_mul, eval₂_X] at hz
  simp only [evalFieldElement, hex, ↓reduceDIte]
  simp only [evalThetaPolynomial, one_mul, Equiv.refl_apply]
  rw [div_eq_div_iff hQz hZRel]
  exact (sub_eq_zero.mp hz).symm

theorem theta_function_field_assembly : constJacobianOfAnalyticInputs := by
  intro hWeight hPairs hAn hSep13 hAnalyticInput hSpanAux g
  obtain ⟨M₁, hM₁, hS⟩ := hPairs g
  obtain ⟨M₂, hM₂, hI⟩ := hAnalyticInput g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂,
    fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ m hm => ?_⟩
  have hRhoAux := ker_eq_theta_ideal hρ
  have hnorm : ∀ c : ThetaCharacteristic g M, ‖(fun _ => (1 : ℂ)) c‖ = 1 := fun _ => by simp
  have hsep := hS M hM (Dvd.dvd.trans ⟨M₂, rfl⟩ hdvd) τ hτ L i y hy F ρ hρ i τ
    (Equiv.refl _) (fun _ => 1) hτ hnorm hRhoAux
  obtain ⟨c, hc⟩ := hWeight g M hM L F ρ i τ (Equiv.refl _) (fun _ => 1) m hτ hnorm hRhoAux hsep hm
  refine ⟨c, ?_, hc⟩
  rintro rfl
  have hAeDet : ∀ r : Fin g → thetaFunctionField hM ρ, ∀ᵐ z, (Matrix.of fun j k : Fin g =>
      fderiv ℂ (evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ
        ((r j : thetaFunctionField hM ρ) : F)) z (Pi.single k 1)).det = 0 := by
    intro r
    obtain ⟨J, -, hJSpec⟩ := hSpanAux g M hM τ hτ L i F ρ hρ m r
    filter_upwards [hJSpec, hc] with z hz hcz
    rw [← hz, hcz, mul_zero]
  by_cases h0 : ρ (X (zeroCharacteristic hM)) = 0
  · have hg : g = 0 := by
      by_contra hg
      have hbot : thetaFunctionField hM ρ ≤ ⊥ := by
        refine IntermediateField.adjoin_le_iff.2 ?_
        rintro _ ⟨c, rfl⟩
        have hRhoZero : ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0 := h0
        simp only [hRhoZero, div_zero, SetLike.mem_coe]
        exact zero_mem _
      obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1
        (hbot (m.coord ⟨0, Nat.pos_of_ne_zero hg⟩ : thetaFunctionField hM ρ).2)
      apply m.isTranscendenceBasis.1.transcendental ⟨0, Nat.pos_of_ne_zero hg⟩
      have hk : ((m.coord ⟨0, Nat.pos_of_ne_zero hg⟩ : thetaFunctionField hM ρ)) =
          algebraMap L (thetaFunctionField hM ρ) a := Subtype.ext ha.symm
      rw [hk]
      exact isAlgebraic_algebraMap a
    have : IsEmpty (Fin g) := by rw [hg]; infer_instance
    obtain ⟨z, -, hz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (isOpen_univ.measure_ne_zero volume Set.univ_nonempty) (ae_restrict_of_ae (hAeDet isEmptyElim))
    simp [Matrix.det_isEmpty] at hz
  have hθ : ∀ c, Continuous fun z => thetaSeries M τ z c := fun c =>
    continuous_iff_continuousAt.2 fun z => (hAn g M τ hτ c z (Set.mem_univ z)).continuousAt
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, thetaSeries M τ z₀ (zeroCharacteristic hM) ≠ 0 := by
    by_contra imported_bound_spec
    push Not at imported_bound_spec
    apply h0
    have hX : X (zeroCharacteristic hM) ∈ RingHom.ker ρ := by
      rw [hρ, thetaRelationIdeal, RingHom.mem_ker]
      funext z
      rw [eval_two_hom_theta_series_apply]
      simpa using imported_bound_spec z
    exact RingHom.mem_ker.mp hX
  obtain ⟨I, hI⟩ :=
    hI M hM (Dvd.dvd.trans ⟨M₁, by ring⟩ hdvd) τ hτ (zeroCharacteristic hM) z₀ hz₀
  choose Q hDenPos hNonVanish hQ using fun j => exists_theta_ratio_representation hAn hSep13 hM i hτ hρ h0 (I j)
  have hDetCont : ContinuousAt (fun z => (Matrix.of fun j k : Fin g => fderiv ℂ
      (fun z => thetaSeries M τ z (I j) / thetaSeries M τ z (zeroCharacteristic hM)) z
        (Pi.single k 1)).det) z₀ := by
    have hMatCont : ContinuousAt (fun z => Matrix.of fun j k : Fin g => fderiv ℂ
        (fun z => thetaSeries M τ z (I j) / thetaSeries M τ z (zeroCharacteristic hM)) z
          (Pi.single k 1)) z₀ :=
      continuousAt_pi.2 fun j => continuousAt_pi.2 fun k =>
        (((hAn g M τ hτ (I j) z₀ (Set.mem_univ _)).fun_div
          (hAn g M τ hτ _ z₀ (Set.mem_univ _)) hz₀).fderiv.continuousAt).clm_apply
          continuousAt_const
    exact continuous_id.matrix_det.continuousAt.comp hMatCont
  obtain ⟨U, hU, hUo, hUSpec⟩ :=
    eventually_nhds_iff.1 (((hθ _).continuousAt.eventually_ne hz₀).and (hDetCont.eventually_ne hI))
  obtain ⟨z, hzMem, hzGood, hzAux⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hUo.measure_ne_zero volume ⟨z₀, hUSpec⟩)
    (ae_restrict_of_ae ((hAeDet fun j => thetaRatio2 hM ρ (I j)).and (ae_all_iff.2 hNonVanish)))
  obtain ⟨hThetaNe, hDz⟩ := hU z hzMem
  refine hDz (Eq.trans ?_ hzGood)
  congr 1
  ext j k
  simp only [Matrix.of_apply]
  congr 1
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [((hθ _).continuousAt.eventually_ne hThetaNe).and
    ((hDenPos j).continuousAt.eventually_ne (hzAux j))] with w hw
  exact (hQ j w hw.2 hw.1).symm

end ArithmeticCore.AbelianHeights2
