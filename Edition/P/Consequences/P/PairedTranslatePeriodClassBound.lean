/- Reading edition
Proves the period class bound obtained from paired translates by unfolding the hypotheses
and carrying out nonnegativity and counting estimates for the resulting curve and form
data.
-/

module
public import P.Consequences.E.ExplicitModularPeriodAndDegreeBounds
public import P.Consequences.C.CountingDistinctModularPeriods

@[expose] public section

namespace ArithmeticResults

open StatementData Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

open PeriodClassCountOfTranslateBounds in
theorem period_class_bound_of_paired_translates_proof : PeriodClassBoundOfPairedTranslates := by
  intro C hC hLevel hErrorCard hY hH hE W L M N f a hΔ hL hN hMN hCoeffRel hf t δ hδ hinj
  push_cast
  have hCNonneg : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hM : 1 ≤ M := Nat.pos_of_dvd_of_pos hMN hN
  have ha : a 1 = 1 := hCoeffRel.2.1
  have hDeltaMem : ∀ i, δ i ∈ Gamma0 M := fun i => gamma1_mem_gamma0_of_dvd hMN (hδ i)
  have hMain := reciprocal_y_primitive_admissible hE hY hH hΔ hL hM hf hCoeffRel
  have hUniform : ∀ τ : ℍ,
      uniformizedNegInverseY (W.map (Int.castRingHom ℂ)) L (eichlerIntegral a (lowerUnipotent3 N • τ)) =
      uniformizedNegInverseY (W.map (Int.castRingHom ℂ)) L (eichlerIntegral a τ) := fun τ => by
    rw [primitive_lower_unipotent_invariant hE hM hMN hf τ]
  have hFinite : ∀ i j, i ≠ j → ∀ ρ : SL(2, ℤ),
      {τ : ℍ | uniformizedNegInverseY (W.map (Int.castRingHom ℂ)) L (eichlerIntegral a ((δ i * ρ) • τ)) =
        uniformizedNegInverseY (W.map (Int.castRingHom ℂ)) L (eichlerIntegral a ((δ j * ρ) • τ))}.Countable :=
    fun i j hij ρ => reciprocal_y_coincidence_countable hE hY hM hf ha (hDeltaMem i) (hDeltaMem j)
      (fun h => hij (hinj i j h)) ρ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hLogTwoNNonneg : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  by_cases hFiveLeN2 : 5 ≤ N
  · obtain ⟨w, hIntegral, hwInvMem, hwSpec⟩ := hLevel N hFiveLeN2
    obtain ⟨s, hs, hsSpec⟩ := hErrorCard N hN
    have hbound := hC N w _ hN hIntegral hMain (fun τ => hwInvMem _ (lower_unipotent_mem_gamma1 N) τ)
      hUniform (Fin t × s) (fun p => δ p.1 * p.2) ?_
    · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul] at hbound
      have hs' : (N : ℝ) ^ 2 ≤ 8 * s.card := by exact_mod_cast hs
      have e1 : (t : ℝ) * N ^ 2 ≤ 8 * ((t : ℝ) * s.card) := by
        have := mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg t : (0 : ℝ) ≤ t)
        linarith
      have key : (t : ℝ) * N ^ 2 ≤ (8 * (C : ℝ) * Real.log (2 * N)) * N ^ 2 := by linarith
      have ht := le_of_mul_le_mul_right key (by positivity)
      have := mul_nonneg hCNonneg hLogTwoNNonneg
      linarith
    · rintro ⟨i, σ⟩ ⟨j, σ'⟩ hNe
      by_cases hσ : σ = σ'
      · subst hσ
        have hij : i ≠ j := fun h => hNe (by rw [h])
        exact (hFinite i j hij σ).mono fun τ hτ => hτ.2
      · have hρ : σ.1 * (σ'.1)⁻¹ ∉ Gamma1 N ∧ -(σ.1 * (σ'.1)⁻¹) ∉ Gamma1 N := by
          constructor
          · exact fun h => hσ (Subtype.ext (hsSpec _ σ.2 _ σ'.2 (Or.inl h)))
          · exact fun h => hσ (Subtype.ext (hsSpec _ σ.2 _ σ'.2 (Or.inr h)))
        refine ((hwSpec _ hρ.1 hρ.2).preimage (MulAction.injective σ'.1)).mono fun τ hτ => ?_
        have h1 := hτ.1
        simp only [mul_smul, hwInvMem _ (hδ i), hwInvMem _ (hδ j)] at h1
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        rw [mul_smul, inv_smul_smul]
        exact h1
  · have hNLeFour : (N : ℝ) ≤ 4 := by exact_mod_cast (by omega : N ≤ 4)
    have hbound := hC N _ _ hN hMain hMain hUniform hUniform (Fin t) δ ?_
    · rw [Fintype.card_fin] at hbound
      have hsq : (N : ℝ) ^ 2 ≤ 16     := by nlinarith
      have := mul_le_mul_of_nonneg_right hsq (mul_nonneg hCNonneg hLogTwoNNonneg)
      linarith
    · intro i j hij
      exact (hFinite i j hij 1).mono  fun τ hτ => by simpa using hτ.1

end ArithmeticResults
