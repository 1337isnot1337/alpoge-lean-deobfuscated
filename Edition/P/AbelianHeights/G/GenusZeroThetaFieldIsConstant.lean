/- Reading edition
Handles genus zero, where theta field elements are constants of the base field and nonzero
polynomials have nonvanishing evaluations, yielding the initial column property.
-/

module
public import P.AbelianHeights.T.ThetaFunctionFieldDescent

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial MeasureTheory

private theorem genus_zero_mem_range_algebraMap {L : Type} [Field L] {M : ℕ} (hM : 0 < M)
    {F : Type} [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic 0 M) L →ₐ[L] F)
    (k : thetaFunctionField hM ρ) : (k : F) ∈ Set.range (algebraMap L F) := by
  have hle : thetaFunctionField hM ρ ≤ ⊥ := by
    unfold thetaFunctionField
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨c, rfl⟩
    obtain rfl : c = (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) := Subsingleton.elim _ _
    by_cases hx : ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : ThetaCharacteristic 0 M)) = 0
    · simp [hx]
    · simp [div_self hx]
  exact IntermediateField.mem_bot.mp (hle k.2)

private theorem genus_zero_isAlgebraic {L : Type} [Field L] {M : ℕ} (hM : 0 < M)
    {F : Type} [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic 0 M) L →ₐ[L] F)
    (k : thetaFunctionField hM ρ) : IsAlgebraic L k := by
  obtain ⟨a, ha⟩ := genus_zero_mem_range_algebraMap hM ρ k
  have hk : k = algebraMap L (thetaFunctionField hM ρ) a := Subtype.ext ha.symm
  rw [hk]
  exact isAlgebraic_algebraMap a

private theorem genus_zero_thetaPoly_ne_zero {L : Type} [Field L] {M : ℕ} {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic 0 M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin 0) (Fin 0) ℂ) (σ : ThetaCharacteristic 0 M ≃ ThetaCharacteristic 0 M)
    (ε : ThetaCharacteristic 0 M → ℂ) (hKer : RingHom.ker ρ = thetaRelationIdeal2 L s τ M σ ε)
    (P : MvPolynomial (ThetaCharacteristic 0 M) L) (hP : ρ P ≠ 0) (z : Fin 0 → ℂ) :
    evalThetaPolynomial s τ σ ε P z ≠ 0 := by
  intro hz
  apply hP
  rw [← RingHom.mem_ker, hKer, thetaRelationIdeal2, RingHom.mem_ker]
  funext w
  obtain rfl : w = z := Subsingleton.elim _ _
  exact (eval₂_comp_left (Pi.evalRingHom (fun _ : Fin 0 → ℂ => ℂ) w) _ _ P).trans hz

private theorem genus_zero_eval_ne_zero {L : Type} [Field L] {M : ℕ} (hM : 0 < M) {F : Type}
    [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic 0 M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin 0) (Fin 0) ℂ) (σ : ThetaCharacteristic 0 M ≃ ThetaCharacteristic 0 M)
    (ε : ThetaCharacteristic 0 M → ℂ) (hKer : RingHom.ker ρ = thetaRelationIdeal2 L s τ M σ ε)
    (k : thetaFunctionField hM ρ) (hk : k ≠ 0) (z : Fin 0 → ℂ) :
    evalFieldElement s τ σ ε ρ (k : F) z ≠ 0 := by
  obtain ⟨a, ha⟩ := genus_zero_mem_range_algebraMap hM ρ k
  have hex : ∃ PQ : MvPolynomial (ThetaCharacteristic 0 M) L × MvPolynomial (ThetaCharacteristic 0 M) L,
      ρ PQ.2 ≠ 0 ∧ (k : F) = ρ PQ.1 / ρ PQ.2 := ⟨(C a, 1), by simp, by simp [← ha]⟩
  simp only [evalFieldElement, hex, ↓reduceDIte]
  obtain ⟨hQ, hChosenAux⟩ := hex.choose_spec
  have hP : ρ hex.choose.1 ≠ 0 := by
    intro h
    rw [h, zero_div] at hChosenAux
    exact hk (Subtype.ext hChosenAux)
  exact div_ne_zero (genus_zero_thetaPoly_ne_zero ρ s τ σ ε hKer _ hP z)
    (genus_zero_thetaPoly_ne_zero ρ s τ σ ε hKer _ hQ z)

public theorem genus_zero_initial_column : AnalyticDescentGenusZero := by
  intro M hM τ _ L _ _ i y _ _ F _ _ ρ _ s τ' σ ε _ _ hKer n r c hc hae
  refine (?_ : ∃ e : Fin n → thetaFunctionField hM ρ, e ≠ 0 ∧ ∑ j, e j * r j = 0).imp
    fun e he => ⟨fun j => genus_zero_isAlgebraic hM ρ (e j), he⟩
  by_cases hrNe : ∃ j, r j = 0
  · obtain ⟨j, hj⟩ := hrNe
    refine ⟨Pi.single j 1, fun h =>
      (one_ne_zero : (1 : thetaFunctionField hM ρ) ≠ 0) (by simpa using congrFun h j), ?_⟩
    simp [Pi.single_apply, hj]
  push Not at hrNe
  match n, r, c, hc, hae, hrNe with
  | 0, _, c, hc, _, _ => exact absurd (Subsingleton.elim c 0) hc
  | 1, r, c, hc, hae, hrNe =>
    exfalso
    have : (ae (volume : Measure (Fin 0 → ℂ))).NeBot :=
      ae_neBot.2 (by rw [volume_pi, Measure.pi_of_empty]; exact Measure.dirac_ne_zero)
    obtain ⟨z, hz⟩ := hae.exists
    have hc0 : c 0 ≠ 0 := fun h0 => hc (funext fun j => by fin_cases j; simpa using h0)
    rw [Fin.sum_univ_one] at hz
    exact mul_ne_zero hc0 (genus_zero_eval_ne_zero hM ρ s τ' σ ε hKer (r 0) (hrNe 0) z) hz
  | m + 2, r, _, _, _, hrNe =>
    refine ⟨Pi.single 0 (r 1) - Pi.single 1 (r 0), fun h => hrNe 1 ?_, ?_⟩
    · simpa using congrFun h 0
    · simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring

end ArithmeticCore.AbelianHeights2
