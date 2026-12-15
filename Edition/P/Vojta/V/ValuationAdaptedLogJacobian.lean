/- Reading edition
Uses column replacement and the adjugate matrix to construct derivations whose logarithmic
derivatives satisfy valuation bounds on a finite set.
-/

module
public import P.Vojta.V.ValuationExtensionAndJacobianBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.TensorValuationExtension

theorem derivation_sum_apply3 {M ι : Type} [Field M] [CharZero M] (s : Finset ι) (f : ι → Derivation ℚ M M) (x : M) :
    (∑ b ∈ s, f b) x = ∑ b ∈ s, f b x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, Derivation.add_apply, ih]

theorem log_jacobian_det_update {M : Type} [Field M] [CharZero M] {t : ℕ} (D : Fin t → Derivation ℚ M M) (τ : Fin t → M)
    (a : Fin t) (g : M) :
    logJacobianDet D (Function.update τ a g) =
      ((Matrix.of fun b i => D b (τ i) / τ i).updateCol a fun b => D b g / g).det := by
  unfold logJacobianDet
  congr 1
  ext b i
  by_cases h : i = a
  · subst h; simp
  · simp [h]

theorem adjugate_log_deriv_eq_det_ratio {M : Type} [Field M] [CharZero M] {t : ℕ} (D : Fin t → Derivation ℚ M M) (τ : Fin t → M)
    (a : Fin t) (g : M) :
    (∑ b, ((Matrix.of fun b i => D b (τ i) / τ i).adjugate a b / logJacobianDet D τ) • D b) g / g =
      logJacobianDet D (Function.update τ a g) / logJacobianDet D τ := by
  rw [log_jacobian_det_update, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, derivation_sum_apply3]
  simp only [Derivation.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  rw [Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem derivationExtension_holds : ValuationAdaptedLogJacobian := by
  classical
  intro M _ _ O t D Ξ τ₀ hDetNeZero hJ₀
  let S := (Fintype.piFinset fun _ : Fin t => Ξ).filter fun τ => logJacobianDet D τ ≠ 0
  have hTau0Mem : τ₀ ∈ S := by simp [S, Fintype.mem_piFinset, hDetNeZero, hJ₀]
  obtain ⟨τ₁, hτ₁, hTauMax⟩ := S.exists_max_image (fun τ => O.valuation (logJacobianDet D τ)) ⟨τ₀, hTau0Mem⟩
  let S' := S.filter fun τ => O.valuation (logJacobianDet D τ) = O.valuation (logJacobianDet D τ₁)
  have hS₁ : τ₁ ∈ S' := by simp [S', hτ₁]
  obtain ⟨τ, hτ, hmax⟩ := S'.exists_max_image
    (fun τ => (Finset.univ.filter fun a => O.valuation (τ a) = 1).card) ⟨τ₁, hS₁⟩
  have hTauMem : τ ∈ S := (Finset.mem_filter.1 hτ).1
  have hValEq : O.valuation (logJacobianDet D τ) = O.valuation (logJacobianDet D τ₁) := (Finset.mem_filter.1 hτ).2
  have hTauVals : ∀ a, τ a ∈ Ξ := Fintype.mem_piFinset.1 (Finset.mem_filter.1 hTauMem).1
  have hDetNe : logJacobianDet D τ ≠ 0 := (Finset.mem_filter.1 hTauMem).2
  have hpos : 0 < O.valuation (logJacobianDet D τ) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hDetNe
  refine ⟨τ, fun a => ∑ b, ((Matrix.of fun b i => D b (τ i) / τ i).adjugate a b / logJacobianDet D τ) • D b, hTauVals, hDetNe,
    fun a g => adjugate_log_deriv_eq_det_ratio D τ a g, fun a g hg => ?_⟩
  dsimp only [LogDerivBounded]
  rw [adjugate_log_deriv_eq_det_ratio]
  have hu : ∀ i, Function.update τ a g i ∈ Ξ := by
    intro i
    by_cases h : i = a
    · subst h; simpa using hg
    · simpa [Function.update_of_ne h] using hTauVals i
  rw [Valuation.map_div]
  by_cases h0 : logJacobianDet D (Function.update τ a g) = 0
  · rw [h0, Valuation.map_zero, zero_div]
    exact ⟨zero_le, fun _ _ => zero_lt_one⟩
  have hUpdateMem2 : Function.update τ a g ∈ S := by simp [S, Fintype.mem_piFinset, hu, h0]
  have hle : O.valuation (logJacobianDet D (Function.update τ a g)) ≤ O.valuation (logJacobianDet D τ) :=
    hValEq ▸ hTauMax _ hUpdateMem2
  refine ⟨(div_le_one₀ hpos).2 hle, fun hna hgu => (div_lt_one₀ hpos).2 ?_⟩
  refine lt_of_le_of_ne hle fun heq => ?_
  have hUpdateMem : Function.update τ a g ∈ S' := by simp [S', hUpdateMem2, heq, hValEq]
  have hcard := hmax _ hUpdateMem
  refine absurd hcard (not_le.2 (Finset.card_lt_card ?_))
  refine Finset.ssubset_iff_of_subset ?_ |>.2 ⟨a, by simp [hgu], by simp [hna]⟩
  intro i hi
  have hi' : O.valuation (τ i) = 1 := (Finset.mem_filter.1 hi).2
  have hia : i ≠ a := fun h => hna (h ▸ hi')
  simp [Function.update_of_ne hia, hi']

end ArithmeticCore.V.TensorValuationExtension
