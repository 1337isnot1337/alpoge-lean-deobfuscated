/- Reading edition
Bounds the number of coset representatives of the level-M congruence subgroup inside the
level-3 subgroup by (M^n)^n and records an arithmetic inequality used in later assembly.
-/

import P.SpecialPoints.G.GrowthMonotonicityLemmas
import P.PureShimura.T.ThetaFieldDiscriminantBoundProof
import P.Siegel.D.DiscriminantPrimeFactorBound

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Z.logT
open Matrix PureShimura2.Datum2 PureShimura2.H PureShimura2.L PureShimura2.LinearGroup IntermediateField Module NumberField
open PureShimuraBounds2 (A flagWeightsSatisfy)
open PureShimuraBounds2.Z (A_mono_left A_apply_A scale2 ad_cube_zero_real_cast le_ack_iterate2)

theorem exists_congruence_coset_reps (D : Datum2) {M : ℕ} (M0 : 0 < M) : ∃ Δ : Finset (IntGL D.n), Δ.card ≤ (M ^ D.n) ^ D.n ∧
    ∀ γ ∈ D.level2 3, ∃ δ ∈ Δ, δ ∈ D.level2 3 ∧ γ * δ⁻¹ ∈ D.level2 M := by
  classical
  haveI : NeZero M := ⟨M0.ne'⟩
  choose! r r1 r2 using fun (t : Fin D.n → Fin D.n → ZMod M) (h : ∃ γ ∈ D.level2 3, γ.1.map (Int.castRingHom (ZMod M)) = t) => h
  exact ⟨Finset.univ.image r, Finset.card_image_le.trans (by simp), fun γ g => ⟨_, Finset.mem_image_of_mem r (Finset.mem_univ _),
    r1 _ ⟨γ, g, rfl⟩, (mul_inv_mem_iff_congr g (r1 _ ⟨γ, g, rfl⟩)).2 (congr_iff_reduce_eq2.2 (r2 _ ⟨γ, g, rfl⟩).symm)⟩⟩
theorem div_add_le_pow_mul {d d' Y c : ℕ} {l R : ℝ} (hRPos6 : 0 ≤ R) (d0 : 0 < d') (h : d' ≤ d * Y) (h' : l ≤ d' ^ 2 * (R + Y))
    (e : Y + 1 + Y ≤ c) : l / d' + d' ≤ (d + 2) ^ c * (R + 1) := by
  have t : Y + 1 ≤ (d + 2) ^ Y := Nat.lt_pow_self (by omega)
  have k : (d' * (Y + 1) : ℝ) ≤ (d + 2) ^ c := by
    exact_mod_cast (Nat.mul_le_mul (h.trans (Nat.mul_le_mul (d.le_add_right 2) (Y.le_succ.trans t))) t).trans
      (by rw [← pow_succ', ← pow_add]; exact Nat.pow_le_pow_right (by omega) e)
  have u : l / d' ≤ d' * (R + Y) := (div_le_iff₀' (Nat.cast_pos.2 d0)).2 (h'.trans_eq (by ring))
  linarith [mul_le_mul_of_nonneg_right k (show 0 ≤ R + 1 by linarith), mul_nonneg (mul_nonneg d'.cast_nonneg Y.cast_nonneg) hRPos6]

theorem exists_bounded_coordinate_field (f1 : ThetaMatrixArithmetic.pairedRowProduct) (x_of_ground_relation_and_m : Siegel2.uniformHeightOrSubspace.EffectiveConductorInertiaBound) (r2 : InertiaImpliesRamifiedDiscriminant) (ga : GaloisActionOnDomainPoints) (fl : PureShimuraBounds2.K.boundedPrimitiveElementStatement) (fr : PureShimuraBounds2.Z.ValuativeCongruenceLevel) : PureShimuraBounds2.Z.CoordinateFieldDegreeBound2 := by
  intro D C b M a 𝒜 B hAdm y k _ R I hI x m p c₀
  classical
  have L := hAdm.lv.1
  have hL := residue_zero_iff_exists_nsmul L
  have hN := fr D C b M a 𝒜 B hAdm
  obtain ⟨Δ, hDelta, hΔ⟩ := exists_congruence_coset_reps D L.1
  obtain ⟨E, _, e1, e2, hEProps⟩ : ∃ (E : IntermediateField ℚ ℂ) (_ : NumberField E), (∀ z : ℂ, flagWeightsSatisfy b z → z ∈ E) ∧
      finrank ℚ E ≤ A 1 b ∧ |discr E| ≤ A 1 b := by
    obtain ⟨-, -, ζ, -, i, e, -, h⟩ := fl b {z | flagWeightsSatisfy b z} B fun _ => id
    haveI : FiniteDimensional ℚ (adjoin ℚ {z : ℂ | flagWeightsSatisfy b z}) := e ▸ adjoin.finiteDimensional i.tower_top
    haveI binaryEquiv : NumberField (adjoin ℚ {z : ℂ | flagWeightsSatisfy b z}) := {}
    exact ⟨_, binaryEquiv, fun z m => subset_adjoin _ _ m, h⟩
  have hNeZero := mul_ne_zero (A 30 b).factorial_ne_zero (Int.natAbs_ne_zero.2 (discr_ne_zero E))
  have hFactDisc : (A 30 b).factorial * (discr E).natAbs ≤ A 31 b := (Nat.mul_le_mul (Nat.factorial_le_pow _)
    (le_trans (by rw [Int.abs_eq_natAbs] at hEProps; exact_mod_cast hEProps) (A_mono_left (by omega) b))).trans
      (((pow_succ _ _).ge.trans (scale2 (by omega) (by omega))).trans_eq (A_apply_A 1 30 b))
  have sz := hAdm.sz.1
  have hDegCard : finrank ℚ E * Δ.card ≤ A 31 b := ((Nat.mul_le_mul (e2.trans (le_ack_iterate2 1 _)) (hDelta.trans (scale2 (b := A 1 b)
    ((scale2 (by omega) (by omega)).trans (Nat.le_add_right _ _)) (by have := le_ack_iterate2 1 b; omega)))).trans
      ((pow_two _).ge.trans (scale2 (Nat.le_add_right _ 3) (by omega)))).trans (by rw [A_apply_A, A_apply_A]; exact A_mono_left (by omega) b)
  obtain ⟨c₁, n1⟩ := Function.ne_iff.1 ((first_index_card_le_two_pow_T C).model.ne x m)
  have key : ∀ σ : ℂ ≃+* ℂ, (∀ b ∈ k, σ b = b) → (∀ b ∈ E, σ b = b) → ∃ γ ∈ D.level2 3,
      Siegel2.F.GaloisRelated D.X (C.θ M) σ x (act2 γ x) ∧ ∀ c₀ j, σ (etaOfScale C M 𝒜 c₀ x j) = etaOfScale C M 𝒜 c₀ (act2 γ x) j := fun σ s z => by
    have hzE := z _ (e1 _ hAdm.sz.2.1)
    obtain ⟨γ, g, u, a1, a2⟩ := exists_mem_congruence_of_galois_fixed C L.1 hL (s _ I.2.2.1) hzE m n1 fun i =>
      s _ (Set.mem_of_eq_of_mem (ratio_eq_of_proportional2 p c₁ i) (I.2.2.2 i c₁))
    exact ⟨γ, g, (C.ex M σ L.1 hL hzE).2 _ _ _ a1 a2, ga D C M _ 𝒜 σ x _ u L (s _ I.2.2.1) hzE a1 a2⟩
  have fin := fun c₀ => f1 (k ⊔ E) _ (etaOfScale C M 𝒜 c₀ x) (Δ.image fun δ => etaOfScale C M 𝒜 c₀ (act2 δ x)) fun σ s => by
    obtain ⟨γ, g, -, h⟩ := key σ (fun b w => s b (le_sup_left (a := k) w)) fun b w => s b (le_sup_right (a := k) w)
    obtain ⟨δ, d1, d2, d3⟩ := hΔ γ g
    refine Finset.mem_image.2 ⟨δ, d1, ?_⟩
    rw [funext (h c₀), ← etaOfScale_congruence_invariant C L d3 (action_mem_domain2 d2 m), ← EntrywiseAnalyticAt.P.arithmeticAction_mul_apply, inv_mul_cancel_right]
  obtain ⟨K, _, K0, K1, K2⟩ := fin c₀
  have le : adjoin ℚ (Set.range (etaOfScale C M 𝒜 c₀ x)) ⊔ E ≤ K :=
    sup_le (adjoin_le_iff.2 (Set.range_subset_iff.2 K2)) (le_sup_right.trans K0)
  haveI := FiniteDimensional.of_injective (inclusion le).toLinearMap (inclusion le).injective
  haveI binaryEquiv : NumberField ↥(adjoin ℚ (Set.range (etaOfScale C M 𝒜 c₀ x)) ⊔ E) := {}
  have hLogNatNonneg : ∀ q : ℕ, 0 ≤ Real.log q := Real.log_natCast_nonneg
  refine ⟨_, binaryEquiv, fun j => le_sup_left (b := E) (subset_adjoin _ _ ⟨j, rfl⟩), fun z w => le_sup_right (b := E) (e1 z w),
    div_add_le_pow_mul (Y := A 31 b) (Finset.sum_empty.ge.trans (hI ∅ (by simp))) finrank_pos ((LinearMap.finrank_le_finrank_of_injective
      (f := (inclusion le).toLinearMap) (inclusion le).injective).trans (K1.trans ((Nat.mul_le_mul (finrank_sup_le _ _)
        Finset.card_image_le).trans ((mul_assoc _ _ _).trans_le (Nat.mul_le_mul_left _ hDegCard)))))
      ((Siegel2.ValuationGaloisDescent.DiscriminantPrimeFactorBound.P.hKRate _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      ((le_trans (by rw [pow_two]; nlinarith only []) (scale2 (b := A 31 b) (k := 2) le_rfl (by omega))).trans
        (by rw [A_apply_A]; exact A_mono_left (by omega) b))⟩
  rw [← Finset.sum_filter_add_sum_filter_not _ fun q : ℕ => (q : ℤ) ∣ discr k ∨
    ∃ O : ValuationSubring ℂ, O.valuation (q : ℂ) < 1 ∧ errorSubspace C y O]
  refine add_le_add (hI _ fun q h => (Finset.mem_filter.1 h).imp_left Nat.prime_of_mem_primeFactors)
    ((Finset.sum_le_sum_of_subset_of_nonneg (t := ((A 30 b).factorial * (discr E).natAbs).primeFactors) (fun q h => ?_)
      fun q _ _ => hLogNatNonneg q).trans ?_)
  swap
  · rw [← Real.log_prod fun q h => Nat.cast_ne_zero.2 (Nat.pos_of_mem_primeFactors h).ne', ← Nat.cast_prod]
    exact (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero hNeZero) (Nat.prod_primeFactors_dvd _)).trans hFactDisc))
  obtain ⟨h, h'⟩ := Finset.mem_filter.1 h
  have qp := Nat.prime_of_mem_primeFactors h
  refine Nat.mem_primeFactors.2 ⟨qp, by_contra fun nd => ?_, hNeZero⟩
  obtain ⟨O, σ, v, hValuation, b, hB, hPrimeAux⟩ := x_of_ground_relation_and_m _ q qp (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors h))
  have hFixed : ∀ b ∈ E, σ b = b := fun b w => by_contra fun z =>
    nd ((Int.natCast_dvd.1 (r2 _ q O σ qp v hValuation ⟨_, w, z⟩)).mul_left _)
  obtain ⟨γ, g, j, h⟩ := key σ (fun b w => by_contra fun z => h' (.inl (r2 k q O σ qp v hValuation ⟨b, w, z⟩))) hFixed
  obtain ⟨s, s1, s2⟩ := exists_maximizer O ((C.base M L.1 hL).1.model.ne x m)
  obtain ⟨K', _, -, -, hK⟩ := fin s
  have hNq := hN q qp (not_le.1 fun z => nd ((qp.dvd_factorial.2 z).mul_right _)) O v x m γ g s
    (fun ⟨t, t1, t2, hTCond⟩ => h' (.inr ⟨O, v, t, by simpa only [ratio_eq_of_proportional2 p] using t1, (ne_zero_iff_of_proportional3 p t).1 t2,
      by simpa only [ratio_eq_of_proportional2 p] using hTCond⟩)) s1 ((theta_ne_zero_iff_of_translation j s).2 s1) fun i => ⟨s2 i, by
        rw [← aut_projEmbed_eq j]
        exact hValuation _ (isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, hK (.inl i)⟩ : K'))) (s2 i)⟩
  obtain ⟨F, hF⟩ := exists_fixed_subfield σ
  exact hPrimeAux ((hF b).1 (sup_le (c := F) (adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => (hF _).2 ((h c₀ i).trans
    (congrFun (etaOfScale_congruence_invariant C L hNq m c₀) i)))) (fun z w => (hF z).2 (hFixed z w)) hB))

end PureShimura2.Z.logT
