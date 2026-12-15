/- Reading edition
Expands homogeneous polynomials into monomial sums and converts a family of bounded-degree
homogeneous number-field polynomials into an equivalent integer system with auxiliary
coefficient variables.
-/

import P.AdditionalResults.E.EffectiveOptimalSubvarietyInputs
import P.MixedShimura.C.ClosedSetTransportUnderSymmetries
import P.MixedShimura.B.BlockParabolicLieAlgebra

set_option autoImplicit false
noncomputable section
namespace ZilberPink3.ProjectiveTransfer
open Siegel2 Matrix MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem aeval_eq_sum_box_of_homogeneous {κ K : Type} [Fintype κ] [DecidableEq κ] [Field K] [Algebra K ℂ] {δ k : ℕ} {P : MvPolynomial κ K}
    (h : P.IsHomogeneous k) (hk : k ≤ δ) (x : κ → ℂ) : aeval x P = ∑ m : κ → Fin (δ + 1),
      P.coeff (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)) • ∏ i, x i ^ (m i : ℕ) := by
  classical
  have inj : Function.Injective fun m : κ → Fin (δ + 1) => Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ) :=
    fun m m' e => funext fun i => Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective e) i)
  rw [aeval_def, eval₂_eq', Finset.sum_subset (s₂ := Finset.univ.image fun m : κ → Fin (δ + 1) =>
    Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)), Finset.sum_image fun _ _ _ _ e => inj e]
  · simp only [Algebra.smul_def]; rfl
  · intro d hd
    refine Finset.mem_image.2 ⟨fun i => ⟨d i, Nat.lt_succ_of_le ?_⟩, Finset.mem_univ _, Finsupp.ext fun _ => rfl⟩
    exact ((monomial_le_degreeOf i hd).trans (degreeOf_le_totalDegree P i)).trans (h.totalDegree_le.trans hk)
  · intro d _ hd
    rw [notMem_support_iff.1 hd, map_zero, zero_mul]

theorem exists_bounded_coefficient_presentation {κ K : Type} [Fintype κ] [DecidableEq κ] [Field K] [Algebra K ℂ] {n δ R : ℕ} (e : Fin n ≃ κ)
    (𝒢 : Set (MvPolynomial κ K)) (h : ∀ P ∈ 𝒢, ∃ k ≤ δ, P.IsHomogeneous k) (h1 : δ + 1 ≤ R) (h2 : (δ + 1) ^ n ≤ R) :
    ∃ μ ≤ (δ + 1) ^ n * (δ + 1) ^ n, ∃ (a : Fin μ → K) (𝒢' : Set (MvPolynomial (Fin μ ⊕ Fin n) ℤ)), RankPresentation R 𝒢' ∧
      (∀ i, ∃ P ∈ 𝒢, ∃ m, a i = P.coeff m) ∧ ∀ x : κ → ℂ,
        (∀ F ∈ 𝒢', aeval (Sum.elim (fun i => algebraMap K ℂ (a i)) fun i => x (e i)) F = 0) ↔ ∀ P ∈ 𝒢, aeval x P = 0 := by
  classical
  have cm : Fintype.card (κ → Fin (δ + 1)) = (δ + 1) ^ n := by simp [← Fintype.card_congr e]
  obtain ⟨b, hScaledBound, hCapacity, hbIndep⟩ := exists_linearIndependent K ((fun (P : MvPolynomial κ K) (m : κ → Fin (δ + 1)) =>
    P.coeff (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))) '' 𝒢)
  have := hbIndep.finite
  have := Fintype.ofFinite b
  have hCardLe : Fintype.card b ≤ (δ + 1) ^ n := by simpa [cm] using hbIndep.fintype_card_le_finrank
  choose P p1 p2 using fun v : b => hScaledBound v.2
  choose k k1_2 k2 using fun v => h _ (p1 v)
  let ι := Fintype.equivFin (b × (κ → Fin (δ + 1)))
  let F : b → MvPolynomial (Fin (Fintype.card (b × (κ → Fin (δ + 1)))) ⊕ Fin n) ℤ := fun v =>
    ∑ m ∈ Finset.univ.filter (fun m : κ → Fin (δ + 1) => ∑ i, (m i : ℕ) = k v),
      X (.inl (ι (v, m))) * ∏ i, X (.inr (e.symm i)) ^ (m i : ℕ)
  refine ⟨_, by rw [Fintype.card_prod, cm]; exact Nat.mul_le_mul_right _ hCardLe, fun i => (ι.symm i).1.1 (ι.symm i).2,
    Set.range F, ?_, fun i => ⟨_, p1 _, _, (congrFun (p2 _) _).symm⟩, fun x => ?_⟩
  · rintro _ ⟨v, rfl⟩
    refine ⟨fun t ρ r1 r2 => ?_, k v, IsWeightedHomogeneous.sum _ _ _ fun m hm => ?_⟩
    · simp only [F, map_sum, map_mul, map_prod, map_pow, aeval_X]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (ρ ^ R) fun m hm => ?_).trans ?_)
      · rw [norm_mul, norm_prod]
        have pr : ∏ i, ‖t (.inr (e.symm i)) ^ (m i : ℕ)‖ ≤ ∏ i, ρ ^ (m i : ℕ) := by
          simp only [norm_pow]; gcongr; exact r2 _
        refine (mul_le_mul (r2 _) pr (by positivity) (by positivity)).trans ?_
        rw [Finset.prod_pow_eq_pow_sum, (Finset.mem_filter.1 hm).2, ← pow_succ']
        exact pow_le_pow_right₀ r1 ((Nat.succ_le_succ (k1_2 v)).trans h1)
      · rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast ((Finset.card_le_univ _).trans (cm.le.trans h2)).trans Nat.lt_two_pow_self.le
    · have := (isWeightedHomogeneous_X ℤ (Sum.elim (fun _ => 0) fun _ => 1 : _ ⊕ Fin n → ℕ) (.inl (ι (v, m)))).mul
        (IsWeightedHomogeneous.prod Finset.univ _ _ fun i _ =>
          (isWeightedHomogeneous_X ℤ (Sum.elim (fun _ => 0) fun _ => 1 : _ ⊕ Fin n → ℕ) (.inr (e.symm i))).pow (m i))
      simpa [(Finset.mem_filter.1 hm).2] using this
  have ev : ∀ v : b, aeval (Sum.elim (fun i => algebraMap K ℂ ((ι.symm i).1.1 (ι.symm i).2)) fun i => x (e i)) (F v) =
      aeval x (P v) := fun v => by
    rw [aeval_eq_sum_box_of_homogeneous (k2 v) (k1_2 v)]
    simp only [F, map_sum, map_mul, map_prod, map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply,
      Equiv.apply_symm_apply, ← p2 v, Algebra.smul_def]
    refine Finset.sum_filter_of_ne fun m _ hm => by_contra fun hn => hm ?_
    rw [(k2 v).coeff_eq_zero (by rw [Finsupp.degree_eq_sum]; exact hn), map_zero, zero_mul]
  refine ⟨fun H Q hQ => ?_, fun H => by rintro _ ⟨v, rfl⟩; rw [ev]; exact H _ (p1 v)⟩
  obtain ⟨j, hjMem, hjNe⟩ := h Q hQ
  have : Submodule.span K b ≤ LinearMap.ker (Fintype.linearCombination K fun m : κ → Fin (δ + 1) => ∏ i, x i ^ (m i : ℕ)) :=
    Submodule.span_le.2 fun v hvMem => by
      have := (ev ⟨v, hvMem⟩).symm.trans (H _ ⟨_, rfl⟩)
      rw [aeval_eq_sum_box_of_homogeneous (k2 _) (k1_2 _)] at this
      rw [show v = _ from (p2 ⟨v, hvMem⟩).symm]
      exact this
  rw [aeval_eq_sum_box_of_homogeneous hjNe hjMem]
  exact this (hCapacity.ge (Submodule.subset_span ⟨Q, hQ, rfl⟩))

end ZilberPink3.ProjectiveTransfer
