/- Reading edition
Bounds the integral of a squared norm over the period parallelotope by an archimedean
squared norm. It assembles almost-everywhere evaluation of theta quotients with a
point-separation hypothesis.
-/

module
public import P.AbelianHeights.T.ThetaModelArchimedeanAndLocalInputs
import P.AbelianHeights.T.ThetaSeriesMeasureTheory

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.ThetaArchimedeanEnergyBound

open MeasureTheory MvPolynomial ThetaAnalysis

section Realize

variable {g M : ℕ} {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F} {s : L →+* ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M}
  {ε : ThetaCharacteristic g M → ℂ}

private theorem eval_hom_apply_eq_theta_eval2 (P : MvPolynomial (ThetaCharacteristic g M) L)
    (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
      (fun c z => ε c * thetaSeries M τ z (σ c)) P z = evalThetaPolynomial s τ σ ε P z := by
  have h2 := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) (fun c z => ε c * thetaSeries M τ z (σ c)) P
  have h3 : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) = s := RingHom.ext fun _ => rfl
  rw [h3] at h2
  exact h2

private theorem theta_eval_mul2 (P Q : MvPolynomial (ThetaCharacteristic g M) L)
    (z : Fin g → ℂ) :
    evalThetaPolynomial s τ σ ε (P * Q) z =
      evalThetaPolynomial s τ σ ε P z * evalThetaPolynomial s τ σ ε Q z := by
  simp [evalThetaPolynomial, MvPolynomial.eval₂_mul]

private theorem theta_eval_add2 (P Q : MvPolynomial (ThetaCharacteristic g M) L)
    (z : Fin g → ℂ) :
    evalThetaPolynomial s τ σ ε (P + Q) z =
      evalThetaPolynomial s τ σ ε P z + evalThetaPolynomial s τ σ ε Q z := by
  simp [evalThetaPolynomial, MvPolynomial.eval₂_add]

private theorem theta_eval_eq_zero_of_map_eq_zero3
    (hVanish33 : RingHom.ker ρ = thetaRelationIdeal2 L s τ M σ ε)
    {P : MvPolynomial (ThetaCharacteristic g M) L} (h : ρ P = 0) (z : Fin g → ℂ) :
    evalThetaPolynomial s τ σ ε P z = 0 := by
  have hP : P ∈ thetaRelationIdeal2 L s τ M σ ε := by
    rw [← hVanish33]
    exact h
  have h1 := congrFun (RingHom.mem_ker.1 hP) z
  rw [← eval_hom_apply_eq_theta_eval2]
  exact h1

private theorem differentiable_theta_eval2 (hτ : sourceSiegel τ)
    (P : MvPolynomial (ThetaCharacteristic g M) L) :
    Differentiable ℂ (evalThetaPolynomial s τ σ ε P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : evalThetaPolynomial s τ σ ε (MvPolynomial.C a) = fun _ => s a :=
      funext fun z => by simp [evalThetaPolynomial]
    rw [this]
    exact differentiable_const _
  | add p q hp hq =>
    have : evalThetaPolynomial s τ σ ε (p + q) =
        fun z => evalThetaPolynomial s τ σ ε p z + evalThetaPolynomial s τ σ ε q z :=
      funext fun z => theta_eval_add2 p q z
    rw [this]
    exact hp.add hq
  | mul_X p c hp =>
    have : evalThetaPolynomial s τ σ ε (p * MvPolynomial.X c) =
        fun z => evalThetaPolynomial s τ σ ε p z * (ε c * thetaSeries M τ z (σ c)) := by
      funext z
      rw [theta_eval_mul2]
      simp [evalThetaPolynomial]
    rw [this]
    exact hp.mul ((differentiable_const _).mul (differentiable_theta_series hτ.2 (σ c)))

private theorem theta_eval_eq_of_map_eq3
    (hVanish33 : RingHom.ker ρ = thetaRelationIdeal2 L s τ M σ ε)
    {P Q : MvPolynomial (ThetaCharacteristic g M) L} (h : ρ P = ρ Q) (z : Fin g → ℂ) :
    evalThetaPolynomial s τ σ ε P z = evalThetaPolynomial s τ σ ε Q z := by
  have h0 : ρ (P - Q) = 0 := by rw [map_sub, h, sub_self]
  have h1 := theta_eval_eq_zero_of_map_eq_zero3 hVanish33 h0 z
  simp only [evalThetaPolynomial, MvPolynomial.eval₂_sub] at h1 ⊢
  exact sub_eq_zero.1 h1

private theorem ae_theta_eval_ne_zero_of_map_ne_zero (hτ : sourceSiegel τ)
    (hVanish33 : RingHom.ker ρ = thetaRelationIdeal2 L s τ M σ ε)
    {P : MvPolynomial (ThetaCharacteristic g M) L} (h : ρ P ≠ 0) :
    ∀ᵐ z, evalThetaPolynomial s τ σ ε P z ≠ 0 := by
  refine ae_ne_zero_of_differentiable (differentiable_theta_eval2 hτ P) ?_
  by_contra hAe2
  push Not at hAe2
  apply h
  have hP : P ∈ thetaRelationIdeal2 L s τ M σ ε := by
    rw [thetaRelationIdeal2, RingHom.mem_ker]
    funext z
    rw [eval_hom_apply_eq_theta_eval2]
    exact hAe2 z
  rw [← hVanish33] at hP
  exact hP

private theorem exists_div_repr (hM : 0 < M) (k : thetaFunctionField hM ρ) :
    ∃ P Q : MvPolynomial (ThetaCharacteristic g M) L, ρ Q ≠ 0 ∧ (k : F) = ρ P / ρ Q := by
  obtain ⟨k, hk⟩ := k
  simp only
  induction hk using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    by_cases h0 : ρ (MvPolynomial.X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0
    · exact ⟨0, 1, by simp, by simp [h0]⟩
    · exact ⟨MvPolynomial.X c, _, h0, rfl⟩
  | algebraMap x => exact ⟨MvPolynomial.C x, 1, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨P', Q', hQ', rfl⟩ := hy
    exact ⟨P * Q' + P' * Q, Q * Q', by simp [hQ, hQ'], by
      rw [div_add_div _ _ hQ hQ']; simp only [map_add, map_mul]; ring⟩
  | inv x _ hx =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    by_cases hP : ρ P = 0
    · exact ⟨0, 1, by simp, by simp [hP]⟩
    · exact ⟨Q, P, hP, by rw [inv_div]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨P', Q', hQ', rfl⟩ := hy
    exact ⟨P * P', Q * Q', by simp [hQ, hQ'], by rw [map_mul, map_mul, mul_div_mul_comm]⟩

private theorem exists_pair_div_repr (hM : 0 < M) (k : thetaFunctionField hM ρ) :
    ∃ PQ : MvPolynomial (ThetaCharacteristic g M) L × MvPolynomial (ThetaCharacteristic g M) L,
      ρ PQ.2 ≠ 0 ∧ (k : F) = ρ PQ.1 / ρ PQ.2 := by
  obtain ⟨P, Q, hQ, hk⟩ := exists_div_repr hM k
  exact ⟨(P, Q), hQ, hk⟩

private theorem ae_eq_div_and_differentiable_at (hτ : sourceSiegel τ)
    (hVanish33 : RingHom.ker ρ = thetaRelationIdeal2 L s τ M σ ε) {k : F}
    {P Q : MvPolynomial (ThetaCharacteristic g M) L} (hQ : ρ Q ≠ 0) (hk : k = ρ P / ρ Q) :
    ∀ᵐ z, evalFieldElement s τ σ ε ρ k z =
        evalThetaPolynomial s τ σ ε P z / evalThetaPolynomial s τ σ ε Q z ∧
      DifferentiableAt ℂ (evalFieldElement s τ σ ε ρ k) z := by
  have hex : ∃ PQ : MvPolynomial (ThetaCharacteristic g M) L × MvPolynomial (ThetaCharacteristic g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, hk⟩
  obtain ⟨polyPair, hQNonneg, hDominance, hFun⟩ : ∃ polyPair : MvPolynomial (ThetaCharacteristic g M) L ×
      MvPolynomial (ThetaCharacteristic g M) L, ρ polyPair.2 ≠ 0 ∧ k = ρ polyPair.1 / ρ polyPair.2 ∧
      evalFieldElement s τ σ ε ρ k = fun z =>
        evalThetaPolynomial s τ σ ε polyPair.1 z / evalThetaPolynomial s τ σ ε polyPair.2 z :=
    ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2, by
      funext z
      rw [evalFieldElement, dite_eq_left_of_eq_true (eq_true hex)]⟩
  have hRhoMul : ρ (polyPair.1 * Q) = ρ (P * polyPair.2) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hQNonneg hQ).1 (hDominance.symm.trans hk)
  have hP0 := differentiable_theta_eval2 (s := s) (σ := σ) (ε := ε) hτ polyPair.1
  have hApplied := differentiable_theta_eval2 (s := s) (σ := σ) (ε := ε) hτ polyPair.2
  filter_upwards [ae_theta_eval_ne_zero_of_map_ne_zero hτ hVanish33 hQNonneg,
    ae_theta_eval_ne_zero_of_map_ne_zero hτ hVanish33 hQ] with z hNe40 hz
  rw [hFun]
  refine ⟨?_, ?_⟩
  · have h1 := theta_eval_eq_of_map_eq3 hVanish33 hRhoMul z
    rw [theta_eval_mul2, theta_eval_mul2] at h1
    rw [div_eq_div_iff hNe40 hz]
    exact h1
  · simp only [div_eq_mul_inv]
    exact (hP0 z).fun_mul ((hApplied z).fun_inv hNe40)

private theorem countable_of_fg_subalgebra2 [NumberField L] {K : Type} [Field K] [Algebra L K]
    (R : Subalgebra L K) (hR : R.FG) : Countable R := by
  have : Countable L := Countable.of_equiv _ (Module.finBasis ℚ L).equivFun.toEquiv.symm
  obtain ⟨t, rfl⟩ := hR
  rw [Algebra.adjoin_eq_range]
  exact (MvPolynomial.aeval _).rangeRestrict_surjective.countable

private theorem ae_eval_properties_of_fg_subalgebra [NumberField L] (hM : 0 < M) (hτ : sourceSiegel τ)
    (hVanish33 : RingHom.ker ρ = thetaRelationIdeal2 L s τ M σ ε)
    (R : Subalgebra L (thetaFunctionField hM ρ)) (hR : R.FG) :
    ∀ᵐ z, (∀ a b : R, evalFieldElement s τ σ ε ρ (((a * b : R) : thetaFunctionField hM ρ) : F) z =
        evalFieldElement s τ σ ε ρ ((a : thetaFunctionField hM ρ) : F) z *
          evalFieldElement s τ σ ε ρ ((b : thetaFunctionField hM ρ) : F) z) ∧
      (∀ a b : R, evalFieldElement s τ σ ε ρ (((a + b : R) : thetaFunctionField hM ρ) : F) z =
        evalFieldElement s τ σ ε ρ ((a : thetaFunctionField hM ρ) : F) z +
          evalFieldElement s τ σ ε ρ ((b : thetaFunctionField hM ρ) : F) z) ∧
      (∀ a : L, evalFieldElement s τ σ ε ρ
        (((algebraMap L R a : R) : thetaFunctionField hM ρ) : F) z = s a) ∧
      (∀ a : R, a ≠ 0 → evalFieldElement s τ σ ε ρ ((a : thetaFunctionField hM ρ) : F) z ≠ 0) ∧
      (∀ a : R, DifferentiableAt ℂ
        (evalFieldElement s τ σ ε ρ ((a : thetaFunctionField hM ρ) : F)) z) := by
  have : Countable L := Countable.of_equiv _ (Module.finBasis ℚ L).equivFun.toEquiv.symm
  have : Countable R := countable_of_fg_subalgebra2 R hR
  choose PQ hPQ3 hPQ using fun a : R => exists_pair_div_repr hM (a : thetaFunctionField hM ρ)
  have h1 : ∀ᵐ z, ∀ a : R, (evalFieldElement s τ σ ε ρ ((a : thetaFunctionField hM ρ) : F) z =
        evalThetaPolynomial s τ σ ε (PQ a).1 z / evalThetaPolynomial s τ σ ε (PQ a).2 z ∧
      DifferentiableAt ℂ (evalFieldElement s τ σ ε ρ ((a : thetaFunctionField hM ρ) : F)) z) ∧
      evalThetaPolynomial s τ σ ε (PQ a).2 z ≠ 0 ∧
      (ρ (PQ a).1 ≠ 0 → evalThetaPolynomial s τ σ ε (PQ a).1 z ≠ 0) := by
    refine ae_all_iff.2 fun a => ?_
    by_cases hP : ρ (PQ a).1 = 0
    · filter_upwards [ae_eq_div_and_differentiable_at hτ hVanish33 (hPQ3 a) (hPQ a),
        ae_theta_eval_ne_zero_of_map_ne_zero hτ hVanish33 (hPQ3 a)] with z hz hz'
      exact ⟨hz, hz', fun h => absurd hP h⟩
    · filter_upwards [ae_eq_div_and_differentiable_at hτ hVanish33 (hPQ3 a) (hPQ a),
        ae_theta_eval_ne_zero_of_map_ne_zero hτ hVanish33 (hPQ3 a),
        ae_theta_eval_ne_zero_of_map_ne_zero hτ hVanish33 hP] with z hz hz' hEq62
      exact ⟨hz, hz', fun _ => hEq62⟩
  have h2 : ∀ᵐ z, ∀ a b : R,
      evalFieldElement s τ σ ε ρ (((a * b : R) : thetaFunctionField hM ρ) : F) z =
        evalThetaPolynomial s τ σ ε ((PQ a).1 * (PQ b).1) z /
          evalThetaPolynomial s τ σ ε ((PQ a).2 * (PQ b).2) z := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
    refine (ae_eq_div_and_differentiable_at hτ hVanish33 (P := (PQ a).1 * (PQ b).1) ?_ ?_).mono fun z hz => hz.1
    · rw [map_mul]
      exact mul_ne_zero (hPQ3 a) (hPQ3 b)
    · rw [map_mul, map_mul, ← div_mul_div_comm, ← hPQ a, ← hPQ b]
      rfl
  have h3 : ∀ᵐ z, ∀ a b : R,
      evalFieldElement s τ σ ε ρ (((a + b : R) : thetaFunctionField hM ρ) : F) z =
        evalThetaPolynomial s τ σ ε ((PQ a).1 * (PQ b).2 + (PQ a).2 * (PQ b).1) z /
          evalThetaPolynomial s τ σ ε ((PQ a).2 * (PQ b).2) z := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
    refine (ae_eq_div_and_differentiable_at hτ hVanish33
      (P := (PQ a).1 * (PQ b).2 + (PQ a).2 * (PQ b).1) ?_ ?_).mono fun z hz => hz.1
    · rw [map_mul]
      exact mul_ne_zero (hPQ3 a) (hPQ3 b)
    · rw [map_add, map_mul, map_mul, map_mul, ← div_add_div _ _ (hPQ3 a) (hPQ3 b), ← hPQ a,
        ← hPQ b]
      rfl
  have h4 : ∀ᵐ z, ∀ a : L, evalFieldElement s τ σ ε ρ
      (((algebraMap L R a : R) : thetaFunctionField hM ρ) : F) z = s a := by
    refine ae_all_iff.2 fun a => ?_
    have hC : ρ (MvPolynomial.C a) = algebraMap L F a := ρ.commutes a
    refine (ae_eq_div_and_differentiable_at hτ hVanish33
      (k := (((algebraMap L R a : R) : thetaFunctionField hM ρ) : F)) (P := MvPolynomial.C a)
      (Q := 1) (by simp) ?_).mono
      fun z hz => ?_
    · rw [hC, map_one, div_one]
      rfl
    · rw [hz.1]
      simp [evalThetaPolynomial]
  filter_upwards [h1, h2, h3, h4] with z h1 h2 h3 h4
  refine ⟨fun a b => ?_, fun a b => ?_, h4, fun a ha => ?_, fun a => (h1 a).1.2⟩
  · rw [h2 a b, (h1 a).1.1, (h1 b).1.1, theta_eval_mul2, theta_eval_mul2,
      div_mul_div_comm]
  · rw [h3 a b, (h1 a).1.1, (h1 b).1.1, theta_eval_add2, theta_eval_mul2,
      theta_eval_mul2, theta_eval_mul2, div_add_div _ _ (h1 a).2.1 (h1 b).2.1]
  · rw [(h1 a).1.1]
    refine div_ne_zero ((h1 a).2.2 fun h0 => ha ?_) (h1 a).2.1
    have h5 : ((a : thetaFunctionField hM ρ) : F) = 0 := by rw [hPQ a, h0, zero_div]
    apply Subtype.ext
    apply Subtype.ext
    exact h5

private theorem ae_eval_div (hM : 0 < M) (hτ : sourceSiegel τ)
    (hVanish33 : RingHom.ker ρ = thetaRelationIdeal2 L s τ M σ ε) (a b : thetaFunctionField hM ρ) :
    ∀ᵐ z, evalFieldElement s τ σ ε ρ ((a / b : thetaFunctionField hM ρ) : F) z =
      evalFieldElement s τ σ ε ρ (a : F) z / evalFieldElement s τ σ ε ρ (b : F) z := by
  obtain ⟨⟨numA, denA⟩, hQa, ha⟩ := exists_pair_div_repr hM a
  obtain ⟨⟨numB, denB⟩, hQb, hb⟩ := exists_pair_div_repr hM b
  dsimp only at hQa ha hQb hb
  by_cases hPb : ρ numB = 0
  · have hBZero : (b : F) = 0 := by rw [hb, hPb, zero_div]
    have hab : ((a / b : thetaFunctionField      hM ρ) : F) = ρ 0 / ρ 1 := by
      rw [IntermediateField.coe_div,  hBZero, div_zero, map_zero, zero_div]
    filter_upwards [ae_eq_div_and_differentiable_at           hτ hVanish33 (by simp) hab,
      ae_eq_div_and_differentiable_at hτ hVanish33 hQb          hb] with z hz hzb
    rw [hz.1, hzb.1, theta_eval_eq_zero_of_map_eq_zero3          hVanish33 hPb z]
    simp [evalThetaPolynomial]
  · have hab : ((a / b : thetaFunctionField hM ρ) : F) = ρ (numA * denB) / ρ (denA * numB) := by
      rw [IntermediateField.coe_div, ha, hb, map_mul, map_mul, div_div_div_eq]
    filter_upwards [ae_eq_div_and_differentiable_at hτ hVanish33 (by rw [map_mul]; exact mul_ne_zero hQa hPb) hab,
      ae_eq_div_and_differentiable_at hτ hVanish33 hQa ha, ae_eq_div_and_differentiable_at hτ hVanish33 hQb hb]
      with z hz hza hzb
    rw [hz.1, hza.1, hzb.1, theta_eval_mul2, theta_eval_mul2, div_div_div_eq]

end Realize

theorem integral_sqNorm_le_archSqNorm {g M : ℕ} (hM : 0 < M) {L : Type} [Field L]
    [NumberField L] {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F} {s : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M}
    {ε : ThetaCharacteristic g M → ℂ} (m : ImportedTopFormModel L (thetaFunctionField hM ρ) g) (hτ : sourceSiegel τ)
    (hVanish33 : RingHom.ker ρ = thetaRelationIdeal2 L s τ M σ ε)
    (hsep : separatesPointsAe hM ρ s τ σ ε) :
    ∫⁻ z in periodParallelotope τ M, (‖modelJacobianFunction hM m s τ σ ε z‖₊ : ENNReal) ^ 2 ≤ m.archSqNorm2 s := by
  have := m.isFractionRing
  choose p q _ hpq using fun c' : ThetaCharacteristic g M =>
    IsFractionRing.div_surjective (A := m.ring) (thetaRatio2 hM ρ c')
  have hAeEq : ∀ c', ∀ᵐ z, evalFieldElement s τ σ ε ρ (ρ (X c') / ρ (X (zeroCharacteristic hM))) z =
      evalFieldElement s τ σ ε ρ ((p c' : thetaFunctionField hM ρ) : F) z /
        evalFieldElement s τ σ ε ρ ((q c' : thetaFunctionField hM ρ) : F) z := by
    intro c'
    filter_upwards [ae_eval_div hM hτ hVanish33 (p c' : thetaFunctionField hM ρ) (q c')] with z hz
    have e : ρ (X c') / ρ (X (zeroCharacteristic hM)) =
        (((p c' : thetaFunctionField hM ρ) / (q c' : thetaFunctionField hM ρ) :
          thetaFunctionField hM ρ) : F) := by
      rw [← (show ((thetaRatio2 hM ρ c' : thetaFunctionField hM ρ) : F) =
        ρ (X c') / ρ (X (zeroCharacteristic hM)) from rfl), ← hpq c']
      rfl
    rw [e]
    exact hz
  have hAe2 := (ae_eval_properties_of_fg_subalgebra hM hτ hVanish33 m.ring m.ringFinitelyGenerated).and (ae_all_iff.2 hAeEq)
  obtain ⟨v, hVMem, hVAux⟩ := hAe2.exists_mem
  obtain ⟨Z, fibreInterpInt, hSepZ⟩ := hsep
  have hNullUnion : volume (toMeasurable volume vᶜ ∪ toMeasurable volume Z) = 0 := by
    rw [measure_union_null_iff, measure_toMeasurable, measure_toMeasurable]
    exact ⟨mem_ae_iff.1 hVMem, fibreInterpInt⟩
  set goodSet := periodParallelotope τ M \ (toMeasurable volume vᶜ ∪ toMeasurable volume Z) with hNonneg
  have hMeasSet3 : MeasurableSet goodSet := (measurableSet_periodParallelotope hτ M).diff
    ((measurableSet_toMeasurable _ _).union (measurableSet_toMeasurable _ _))
  let x : (Fin g → ℂ) → (Fin g → ℂ) := fun z j =>
    evalFieldElement s τ σ ε ρ ((m.coord j : thetaFunctionField hM ρ) : F) z
  let jacDet : (Fin g → ℂ) → ℂ := fun z =>
    (Matrix.of fun j k : Fin g => fderiv ℂ (fun w => x w j) z (Pi.single k 1)).det
  have hJacMeas : Measurable jacDet := by
    have he : ∀ j k : Fin g, Measurable fun z => fderiv ℂ (fun w => x w j) z (Pi.single k 1) :=
      fun j k => measurable_fderiv_apply_const ℂ _ _
    have hJacExpand : jacDet = fun z => ∑ π : Equiv.Perm (Fin g), (Equiv.Perm.sign π : ℤ) •
        ∏ i, fderiv ℂ (fun w => x w (π i)) z (Pi.single i 1) := by
      funext z
      simp only [jacDet, Matrix.det_apply, Matrix.of_apply, Units.smul_def]
    rw [hJacExpand]
    refine Finset.measurable_sum _ fun π _ => ?_
    exact (Finset.measurable_prod _ fun i _ => he (π i) i).const_smul _
  set A := goodSet ∩ jacDet ⁻¹' {0}ᶜ with hA
  have hAMeas : MeasurableSet A := hMeasSet3.inter (hJacMeas (measurableSet_singleton 0).compl)
  have hSubset14 : ∀ z ∈ goodSet, z ∈ v := fun z hz => by
    by_contra h
    exact hz.2 (Or.inl (subset_toMeasurable _ _ h))
  have hASubV : ∀ z ∈ A, z ∈ v := fun z hz => hSubset14 z hz.1
  have hASubPar : ∀ z ∈ A, z ∈ periodParallelotope τ M \ Z := fun z hz =>
    ⟨hz.1.1, fun h => hz.1.2 (Or.inr (subset_toMeasurable _ _ h))⟩
  let φ : ∀ z, z ∈ A → (m.ring →+* ℂ) := fun z hz =>
    { toFun := fun a => evalFieldElement s τ σ ε ρ ((a : thetaFunctionField hM ρ) : F) z
      map_one' := by simpa using (hVAux z (hASubV z hz)).1.2.2.1 1
      map_mul' := (hVAux z (hASubV z hz)).1.1
      map_zero' := by simpa using (hVAux z (hASubV z hz)).1.2.2.1 0
      map_add' := (hVAux z (hASubV z hz)).1.2.1 }
  let emb : ∀ X : Fin g → ℂ, {z // z ∈ A ∧ x z = X} →
      {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = X j} :=
    fun X z => ⟨φ z.1 z.2.1, RingHom.ext fun a => (hVAux _ (hASubV _ z.2.1)).1.2.2.1 a,
      fun j => congrFun z.2.2 j⟩
  have hinj : ∀ X, Function.Injective (emb X) := by
    intro X z z' h
    have hφ : φ z.1 z.2.1 = φ z'.1 z'.2.1 := congrArg Subtype.val h
    by_contra hNonzero
    obtain ⟨c', hc'⟩ := hSepZ z.1 (hASubPar _ z.2.1) z'.1 (hASubPar _ z'.2.1)
      (fun e => hNonzero (Subtype.ext e))
    apply hc'
    rw [(hVAux _ (hASubV _ z.2.1)).2 c', (hVAux _ (hASubV _ z'.2.1)).2 c']
    exact congrArg₂ (· / ·) (RingHom.congr_fun hφ (p c')) (RingHom.congr_fun hφ (q c'))
  have hdx : ∀ z ∈ A, ∀ j, DifferentiableAt ℂ (fun w => x w j) z := fun z hz j =>
    (hVAux _ (hASubV _ hz)).1.2.2.2.2 (m.coord j)
  have hfd : ∀ z ∈ A, HasFDerivWithinAt x ((fderiv ℂ x z).restrictScalars ℝ) A z :=
    fun z hz => ((differentiableAt_pi.2 (hdx z hz)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hRealDet : ∀ z ∈ A, ((fderiv ℂ x z).restrictScalars ℝ).det = Complex.normSq (jacDet z) := by
    intro z hz
    have hFderivPi : fderiv ℂ x z = ContinuousLinearMap.pi fun j => fderiv ℂ (fun w => x w j) z :=
      fderiv_pi (hdx z hz)
    rw [det_restrictScalars_eq_normSq, hFderivPi]
    rfl
  have hIntegrandEq : ∀ z, modelJacobianFunction hM m s τ σ ε z =
      evalFieldElement s τ σ ε ρ ((m.coeff : thetaFunctionField hM ρ) : F) z * jacDet z :=
    fun z => rfl
  have hDetNe : ∀ z ∈ A, ((fderiv ℂ x z).restrictScalars ℝ).det ≠ 0 := by
    intro z hz h0
    rw [hRealDet z hz, Complex.normSq_eq_zero] at h0
    exact hz.2 h0
  have key : ∀ f d : ℂ, ENNReal.ofReal |Complex.normSq d| * (‖f‖₊ : ENNReal) ^ 2 =
      (‖f * d‖₊ : ENNReal) ^ 2 := by
    intro f d
    rw [abs_of_nonneg (Complex.normSq_nonneg d), Complex.normSq_eq_norm_sq, nnnorm_mul,
      ENNReal.coe_mul, mul_pow, mul_comm, ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm]
    rfl
  calc ∫⁻ z in periodParallelotope τ M, (‖modelJacobianFunction hM m s τ σ ε z‖₊ : ENNReal) ^ 2
      = ∫⁻ z in goodSet, (‖modelJacobianFunction hM m s τ σ ε z‖₊ : ENNReal) ^ 2 :=
        (setLIntegral_congr (sdiff_null_ae_eq_self hNullUnion)).symm
    _ = ∫⁻ z in goodSet, A.indicator (fun z => (‖modelJacobianFunction hM m s τ σ ε z‖₊ : ENNReal) ^ 2) z := by
        refine setLIntegral_congr_fun hMeasSet3 fun z hz => ?_
        by_cases hzA : z ∈ A
        · rw [Set.indicator_of_mem hzA]
        · rw [Set.indicator_of_notMem hzA]
          have h0 : jacDet z = 0 := by
            by_contra h
            exact hzA ⟨hz, h⟩
          rw [hIntegrandEq, h0, mul_zero]
          simp
    _ ≤ ∫⁻ z, A.indicator (fun z => (‖modelJacobianFunction hM m s τ σ ε z‖₊ : ENNReal) ^ 2) z :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ z in A, (‖modelJacobianFunction hM m s τ σ ε z‖₊ : ENNReal) ^ 2 := lintegral_indicator hAMeas _
    _ = ∫⁻ z in A, ENNReal.ofReal |((fderiv ℂ x z).restrictScalars ℝ).det| *
        (‖evalFieldElement s τ σ ε ρ ((m.coeff : thetaFunctionField hM ρ) : F) z‖₊ : ENNReal) ^ 2 := by
        refine setLIntegral_congr_fun hAMeas fun z hz => ?_
        rw [hRealDet z hz, key, ← hIntegrandEq]
    _ ≤ ∫⁻ X, ∑' z : {z // z ∈ A ∧ x z = X},
        (‖evalFieldElement s τ σ ε ρ ((m.coeff : thetaFunctionField hM ρ) : F) z‖₊ : ENNReal) ^ 2 :=
      lintegral_det_le_lintegral_fiber_tsum volume hAMeas hfd hDetNe _
    _ ≤ m.archSqNorm2 s := by
      unfold ImportedTopFormModel.archSqNorm2
      exact lintegral_mono fun X =>
        ENNReal.tsum_comp_le_tsum_of_injective (hinj X) fun φ => (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2

end ArithmeticCore.AbelianHeights2.ThetaArchimedeanEnergyBound
