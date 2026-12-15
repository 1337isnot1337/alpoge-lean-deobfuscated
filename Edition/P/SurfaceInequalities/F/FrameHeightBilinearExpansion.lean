/- Reading edition
Expands a bilinear form evaluated on a monomial divisor as a double sum over exponent
products. Uses this to show a quantity is invariant under change of monomial order and
frame.
-/

import P.SurfaceInequalities.R.ResidueCompatibleMonomialComparison
import P.SurfaceInequalities.R.RegularFunctionsInputAssembly
import P.SurfaceInequalities.V.VolumeAndDivisorBasicLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem leading_bound_of_local_refinement : FrameHeightStep := by
  intro ⟨hC, hA⟩ hDom hArithmetic hLocal hLift hValid hTranslate hTop hLocalRefinement hUp L Ω K _ _ _ _ _ t x ht hx B hB W σ _ _ _ o G e M
    hc hσ o' M' hc'
  have := hx.closed
  obtain ⟨F, _, _, _, _, _, y, l, H, H', hy, -, hH, hHPrimeSpec, hd⟩ := hLift L Ω K t x ht hx B hB W σ o G e M hc o' M' hc' 0
  generalize 0 + listPoleDivisor K l = E at hH hHPrimeSpec
  obtain ⟨E', l', hL⟩ := hLocal L Ω K t x ht hx B hB F y hy
  choose q R hqMem32 nR hBudget11 using fun i => hDom L Ω K t x ht hx F y hy _ (hHPrimeSpec i).2.1
  have my := nonconstant_singleton_of_map_eq hx hy
  obtain ⟨S₀, hW⟩ := hValid Ω F (σ ⊕ σ ⊕ σ) (Sum.elim (fun i => (H i).image (· i))
      (Sum.elim (fun i => (H' i).image (· i)) fun i => {1, y} * R i)) (by
    rintro (i | i | i)
    · exact ⟨(hH i).2.1, (hd i).1⟩
    · exact ⟨(hHPrimeSpec i).2.1, (hd i).2⟩
    · have n := (hasNonzero_pair_one y).mul (nR i)
      have := (hL.add _ _ (finsetDivisor K ({1, y} * R i)) (towerSubmodules_valClosure (hasNonzero_pair_one y)) (towerSubmodules_valClosure (nR i)) fun V _ => by
        rw [divisorValue_add, ← budget_valClosure_mul (hasNonzero_pair_one y) (nR i)]).1
      rw [(hL.cl _ n).1, (hL.cl _ (nR i)).1, (hL.cl _ (hasNonzero_pair_one y)).1] at this
      refine ⟨n, ?_⟩
      change 0 < (divisorOfFinset Ω ({1, y} * R i)).indexWeight
      have h1 := ((hArithmetic Ω F).1 _ (nR i)).2.1
      have h2 := ((hArithmetic Ω F).2.2 y my).2
      rw [this, Divisor2.degree_add3]
      omega)
  have hHImage : ∀ i, IsAdmissible9 Ω S₀ ((H i).image (· i)) := fun i => hW (.inl i)
  have hHPrimeImage : ∀ i, IsAdmissible9 Ω S₀ ((H' i).image (· i)) := fun i => hW (.inr (.inl i))
  obtain ⟨C₁, hT⟩ := hTop L Ω K t x ht hx B hB F y hy W σ o G e M hc hσ _ H hH S₀ hHImage
  obtain ⟨_, hT'⟩ := hTop L Ω K t x ht hx B hB F y hy W σ o' G e M' hc' hσ _ H' hHPrimeSpec S₀ hHPrimeImage
  obtain ⟨C₂, hU⟩ := hUp L Ω K t x ht hx B hB F y hy σ S₀ _ (fun i => {1, y} * R i) fun i =>
    ⟨hHPrimeImage i, hW (.inr (.inr i)), y :: q i, fun u hu => (List.mem_cons.mp hu).elim (fun h => my u (by simp [h])) (hqMem32 i u),
      fun V hV => by rw [listPoleDivisor_cons, divisorValue_add, hBudget11 i V hV, divisorValue_add, divisorValue_add, budget_valClosure_mul (hasNonzero_pair_one y) (nR i), mul_left_comm]⟩
  refine ⟨E, finsetDivisor K S₀, 2 * |C₁ + C₂|, fun m I hI => ?_⟩
  have low : ∀ o : MonomialOrd σ, VolumeUpperBound o m I := fun o α h => ⟨(hI α).mp h, fun β hβ _ => (hI β).mpr hβ⟩
  obtain ⟨ν, U, a1, a2, a3⟩ := hT m I (low o)
  obtain ⟨ν', U', hNuSpec, hUSpec, -⟩ := hT' m I (low o')
  obtain ⟨_, p, hp⟩ := (hTranslate L Ω K t x ht hx F W σ o G e M hc m I).1.orderedProjections
  obtain ⟨_, _, -, -, -, k⟩ := hLocalRefinement L Ω K t x ht hx B hB F y hy _ I _ p _ ν' U' (hp _) hNuSpec
  have le := (k fun α => (slotIndex_of_congruence hArithmetic hL hHImage hσ.some α.1).of_mutually_comparable hB (monomial_divisor_comparable hH S₀ ((hI α).mp α.2))).1
  clear k hp p
  obtain ⟨_, p, hp⟩ := (hTranslate L Ω K t x ht hx F W σ o' G e M' hc' m I).1.orderedProjections
  obtain ⟨ν₁, U₁, -, e2, hRefine, k⟩ := hLocalRefinement L Ω K t x ht hx B hB F y hy _ I _ p _ ν U (hp _) a1
  have s' := fun α : I => monomial_divisor_comparable hHPrimeSpec S₀ ((hI α).mp α.2)
  obtain ⟨le', full⟩ := k fun α => (slotIndex_of_congruence hArithmetic hL hHPrimeImage hσ.some α.1).of_mutually_comparable hB (s' α)
  have hCardBound22 : avgLogCovolume ν U ≤ ∑ α : I, (scaledIntersection Ω y B (mono M' α + (finsetDivisor K S₀ + (m : ℚ) • E))
      (mono M' α + (finsetDivisor K S₀ + (m : ℚ) • E)) / 2 + C₂ * (m + 1)) := by
    rw [e2]
    refine Finset.sum_le_sum fun α _ => ?_
    have := hU α.1 _ _ ((hRefine α).1.of_mutually_comparable (s' α)) ((full (by linarith) α).trans ((s' α).toMvPolynomial3.fiberEulerCharacteristic hB))
    rw [(s' α).toMvPolynomial3.scaledIntersection hB (s' α).toMvPolynomial3, ← (hI α).mp α.2]
    push_cast
    exact this
  have hSumEq : ∀ (M : σ → RationalDivisor K), ∑ α ∈ I, B (mono (fun i => M i + E) α + finsetDivisor K S₀) (mono (fun i => M i + E) α + finsetDivisor K S₀) =
      ∑ α : I, B (mono M α + (finsetDivisor K S₀ + (m : ℚ) • E)) (mono M α + (finsetDivisor K S₀ + (m : ℚ) • E)) := fun M => by
    rw [← Finset.sum_coe_sort I]
    exact Finset.sum_congr rfl fun α _ => by rw [mono_add_const, (hI α).mp α.2, add_assoc, add_comm (finsetDivisor K S₀)]
  rw [hSumEq, hSumEq]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at hCardBound22
  simp only [scaledIntersection] at a3 hCardBound22
  rw [← Finset.sum_div, ← Finset.mul_sum] at a3 hCardBound22
  have d1 := one_le_finrank_adjoin hC hx hy
  have hLeAbs : (C₁ + C₂) * (m + 1) * I.card ≤ |C₁ + C₂| * (m + 1) * I.card := by gcongr; exact le_abs_self _
  have hAbsNonneg : 0 ≤ |C₁ + C₂| * (m + 1) * I.card := by positivity
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le d1)
  nlinarith [mul_le_mul_of_nonneg_right d1 hAbsNonneg]

theorem bilinear_mono_self_expand {K σ : Type} [Field K] [Fintype σ] (B : RationalDivisor K →ₗ[ℚ] RationalDivisor K →ₗ[ℚ] ℝ) (M : σ → RationalDivisor K) (α : σ →₀ ℕ) :
    B (mono M α) (mono M α) = ∑ i, ∑ j, α i * α j * B (M i) (M j) := by
  rw [mono, LinearMap.map_sum₂]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by simp [Nat.cast_smul_eq_nsmul]; ring

theorem order_change_invariance : MinimalFlagEnergyReduction := by
  intro hCompatFst hCompatSnd hComp L Ω K _ _ _ _ _ t x ht hx B hB W σ _ _ _ o G e M hc o' M' hc'
  have := hx.closed
  rcases isEmpty_or_nonempty σ with _ | hσ
  · simp
  obtain ⟨E, D, C, h⟩ := hComp L Ω K t x ht hx B hB W σ o G e M hc hσ o' M' hc'
  have s := (hCompatFst L Ω K t x ht hx W σ o G e M hc o' M' hc').toMvPolynomial3
  obtain ⟨c, c0, hb⟩ := exists_abs_mono_le_mul_total_degree (B D) fun i => M i + E
  obtain ⟨c', hcMem, hb'⟩ := exists_abs_mono_le_mul_total_degree (B D) fun i => M' i + E
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Fintype.card σ := ⟨_, rfl⟩
  have hRhoGeOne : 1 ≤ ρ := by rw [hρ]; exact_mod_cast Fintype.card_pos
  have e1 : ∑ i, ∑ j, B (M i + E) (M j + E) = ∑ i, ∑ j, B (M' i + E) (M' j + E) := by
    have := s.add (LinearlyEquivalent.rfl (D := ∑ _i : σ, E))
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at this
    have := this.both hB this
    rw [LinearMap.map_sum₂, LinearMap.map_sum₂] at this
    simpa only [map_sum] using this
  have e2 : ∀ M : σ → RationalDivisor K, ∑ i, B (M i + E) (M i + E) = ∑ i, B (M i) (M i) + 2 * B E (∑ i, M i) + ∑ _i : σ, B E E :=
    fun M => by
      rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [map_add, LinearMap.add_apply, hB.symm (M i) E]; ring
  by_contra hn
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ∑ i, B (M i) (M i) - ∑ i, B (M' i) (M' i) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (ρ * (ρ + 1) * (|C| + 2 * c + 2 * c') / δ)
  rw [div_lt_iff₀ δ0] at hm
  obtain ⟨I, hI⟩ : ∃ I : Finset (σ →₀ ℕ), ∀ α, α ∈ I ↔ ∑ i, α i = m :=
    ⟨Finset.finsuppAntidiag Finset.univ m, fun α => by simp⟩
  have hCardPos : (0 : ℝ) < I.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨Finsupp.single hσ.some m, (hI _).mpr (by simp [Finsupp.single_apply])⟩
  have k : ∑ α ∈ I, B (mono (fun i => M i + E) α) (mono (fun i => M i + E) α) ≤
      ∑ α ∈ I, B (mono (fun i => M' i + E) α) (mono (fun i => M' i + E) α) + (|C| + 2 * c + 2 * c') * (m + 1) * I.card := by
    have h1 := h m I hI
    simp only [map_add, LinearMap.add_apply, hB.symm _ D, Finset.sum_add_distrib] at h1
    have a1 := Finset.card_nsmul_le_sum I (fun α => B D (mono (fun i => M i + E) α)) (-(c * m)) fun α hα => by
      rw [← (hI α).mp hα]; exact (abs_le.mp (hb α)).1
    have a2 := Finset.sum_le_card_nsmul I (fun α => B D (mono (fun i => M' i + E) α)) (c' * m) fun α hα => by
      rw [← (hI α).mp hα]; exact (abs_le.mp (hb' α)).2
    have a3 : C * (m + 1) * I.card ≤ |C| * (m + 1) * I.card := by gcongr; exact le_abs_self _
    rw [nsmul_eq_mul] at a1 a2
    nlinarith [mul_nonneg c0 hCardPos.le, mul_nonneg hcMem hCardPos.le]
  simp only [bilinear_mono_self_expand] at k
  have k' := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ ρ * (ρ + 1))
  rw [mul_add (ρ * (ρ + 1)), hCompatSnd σ m I hI _ ρ hρ, hCompatSnd σ m I hI _ ρ hρ, e1, e2, e2, s.right hB] at k'
  have m0 : (0 : ℝ) ≤ m := by positivity
  have hCardBound22 : I.card * (m * (m + ρ) * δ) ≤ I.card * (ρ * (ρ + 1) * (|C| + 2 * c + 2 * c') * (m + 1)) := by
    rw [hδ]; linarith
  have hLeCancel := le_of_mul_le_mul_left hCardBound22 hCardPos
  nlinarith [mul_lt_mul_of_pos_right hm (by positivity : (0 : ℝ) < m + 1), mul_nonneg (mul_nonneg m0 δ0.le) (sub_nonneg.mpr hRhoGeOne)]

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
