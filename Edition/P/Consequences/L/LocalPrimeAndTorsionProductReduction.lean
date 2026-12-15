/- Reading edition
Combines existence of a place above a prime, compatibility of extended absolute values and
bounds on factors of a unit product in a conditional torsion argument.
-/

module
public import P.Consequences.I.InertiaTorsionDegreeCorollaries

@[expose] public section

namespace ArithmeticResults

open IsDedekindDomain NumberField Module WeierstrassCurve

private lemma exists_place_above_prime (F : Type) [Field F] [NumberField F] {p : ℕ}
    (hp : p.Prime) : ∃ w : HeightOneSpectrum (𝓞 F), w.valuation F (p : F) < 1 := by
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible
      (Nat.prime_iff_prime_int.mp hp).irreducible
  obtain ⟨Q, hQMax, hQ⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) (Ideal.span {(p : ℤ)})
  have hSpanPNeBot : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  have hQb : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hSpanPNeBot Q
  refine ⟨⟨Q, hQMax.isPrime, hQb⟩, ?_⟩
  have hmem : ((p : ℤ) : ℤ) ∈ Q.under ℤ := by
    rw [← hQ.over]
    exact Ideal.subset_span rfl
  rw [Ideal.under, Ideal.mem_comap] at hmem
  have hcast : (p : F) = algebraMap (𝓞 F) F (p : 𝓞 F) := (map_natCast _ p).symm
  rw [hcast, HeightOneSpectrum.valuation_lt_one_iff_mem]
  simpa using hmem

private lemma one_lt_absNorm5 {F : Type} [Field F] [NumberField F]
    (w : HeightOneSpectrum (𝓞 F)) : (1 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) := by
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact w.ne_bot
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact w.isPrime.ne_top
  exact_mod_cast (by omega : 1 < Ideal.absNorm w.asIdeal)

private lemma extended_abs_lt_one {F : Type} [Field F] [NumberField F] {w : HeightOneSpectrum (𝓞 F)}
    {v : AbsoluteValue (AlgebraicClosure F) ℝ}
    {D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)} (hWitness : IsDecompositionData w v D)
    {x : F} (hx : x ≠ 0) (hw : w.valuation F x < 1) : v (algebraMap F _ x) < 1 := by
  rw [hWitness.2.2.1 x hx]
  have h0 : w.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hpos : 0 < projectiveVanishingOrder w x := by
    rw [projectiveVanishingOrder, neg_pos, WithZero.log_lt_iff_lt_exp h0, WithZero.exp_zero]
    exact hw
  exact zpow_lt_one_of_neg₀ (one_lt_absNorm5 w) (by omega)

private lemma extended_abs_le_one {F : Type} [Field F] [NumberField F] {w : HeightOneSpectrum (𝓞 F)}
    {v : AbsoluteValue (AlgebraicClosure F) ℝ}
    {D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)} (hWitness : IsDecompositionData w v D)
    (x : F) (hw : w.valuation F x ≤ 1) : v (algebraMap F _ x) ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [hWitness.2.2.1 x hx]
  have h0 : w.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hnn : 0 ≤ projectiveVanishingOrder w x := by
    rw [projectiveVanishingOrder, neg_nonneg, WithZero.log_le_iff_le_exp h0, WithZero.exp_zero]
    exact hw
  exact zpow_le_one_of_nonpos₀ (one_lt_absNorm5 w).le (by omega)

private lemma one_le_prod_of_one_le2 {s : Finset ℕ} {f : ℕ → ℝ} (h : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  revert h
  refine Finset.induction_on s (fun _ => by simp) ?_
  intro a s ha ih h
  rw [Finset.prod_insert ha]
  have h1 := h a (Finset.mem_insert_self a s)
  have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
  nlinarith

private lemma factor_le_one_of_prod_eq_one {s : Finset ℕ} {f : ℕ → ℝ} (h : ∀ i ∈ s, 1 ≤ f i)
    (hProdOne5 : ∏ i ∈ s, f i = 1) {k : ℕ} (hk : k ∈ s) : f k ≤ 1 := by
  have hProdGeOne : 1 ≤ ∏ i ∈ s.erase k, f i :=
    one_le_prod_of_one_le2 fun i hi => h i (Finset.mem_of_mem_erase hi)
  have hsplit := Finset.mul_prod_erase s f hk
  rw [hProdOne5] at hsplit
  nlinarith [h k hk]

theorem torsion_reduction_of_local_products : LineStabilizerBoundReduction := by
  classical
  intro hCardIter hSmallPrime hPairs hCongLemma hZetaExists hValExists hTorsionProd F _ _ W p K hΔ hp hp20 hK hj hScalar
  have : Fact p.Prime := ⟨hp⟩
  have : FiniteDimensional F K := hK
  by_contra hle
  have hlt : 12 * finrank F K * finrank ℚ F < p := by omega
  obtain ⟨w, hw⟩ := exists_place_above_prime F hp
  obtain ⟨v, D, hValEq⟩ := hValExists F w
  have hvNonarch : IsNonarchimedean v := hValEq.1
  have hp0 : (p : F) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hvp : v (p : AlgebraicClosure F) < 1 := by
    simpa using extended_abs_lt_one hValEq hp0 hw
  have hDeltaW : (W.baseChange (AlgebraicClosure F)).Δ ≠ 0 := by
    simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using hΔ
  have hC4Cube : v (W.baseChange (AlgebraicClosure F)).c₄ ^ 3 ≤
      v (W.baseChange (AlgebraicClosure F)).Δ := by
    have hjBound := extended_abs_le_one hValEq (jInv2 W) (hj w hw)
    have hpos : 0 < v (W.baseChange (AlgebraicClosure F)).Δ := v.pos hDeltaW
    simp only [jInv2, map_div₀, map_pow] at hjBound
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
      at hpos ⊢
    rwa [div_le_one hpos] at hjBound
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (W.baseChange (AlgebraicClosure F)).Δ
    (by norm_num : 0 < 12)
  have hp5 : 5 ≤ p := by omega
  have hHouseOneLe : ∀ T : GeometricPoints W, addOrderOf T = p →
      1 ≤ v (normalizedTorsionProduct (W.baseChange (AlgebraicClosure F)) p T) := by
    intro T hT
    rw [hCardIter _ v _ δ p T hvNonarch hDeltaW hp hp5 hvp hC4Cube hδ hT]
    exact one_le_prod_of_one_le2 fun k _ => one_le_pow₀ (le_max_left _ _)
  obtain ⟨e, he, hProdOne5⟩ := hTorsionProd F W p hΔ (by omega)
  obtain ⟨T₀, hT₀, hρ⟩ := hSmallPrime F W p K w v D e hΔ hp5 hK hw hValEq he hProdOne5 hScalar hHouseOneLe hlt
  have hint : ∀ k ∈ Finset.Ico 1 p,
      v (normalizedX (W.baseChange (AlgebraicClosure F)) δ (k • T₀)) ≤ 1 := by
    have hEq := le_antisymm hρ (hHouseOneLe T₀ hT₀)
    rw [hCardIter _ v _ δ p T₀ hvNonarch hDeltaW hp hp5 hvp hC4Cube hδ hT₀] at hEq
    intro k hk
    have hProdBound2 := factor_le_one_of_prod_eq_one (fun i _ => one_le_pow₀ (le_max_left _ _)) hEq hk
    have hmax : max 1 (v (normalizedX (W.baseChange (AlgebraicClosure F)) δ (k • T₀))) ≤ 1 :=
      (pow_le_one_iff_of_nonneg (zero_le_one.trans (le_max_left _ _)) (by norm_num)).mp hProdBound2
    exact (le_max_right _ _).trans hmax
  have hDvdOfSmul : ∀ n : ℤ, n • T₀ = 0 → (p : ℤ) ∣ n := fun n hn => by
    rw [← hT₀]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hn
  have hT0Ne : T₀ ≠ 0 := by
    rintro rfl
    rw [addOrderOf_zero] at hT₀
    exact hp.one_lt.ne hT₀
  have hOneSmulNe : (1 : ℤ) • T₀ ≠ 0 := by rwa [one_zsmul]
  have hcyc := hZetaExists F W p K w v D T₀ hΔ hp hp20 hK hw hValEq hScalar hT₀ (by
    intro σ hσ
    have hpT : p • T₀ = 0 := by rw [← hT₀]; exact addOrderOf_nsmul_eq_zero T₀
    obtain ⟨c, hc⟩ := AddSubgroup.mem_zmultiples_iff.mp (hScalar σ hσ.1 T₀ hpT)
    refine ⟨c, hc.symm, ?_⟩
    have hValLeOne : v (normalizedX (W.baseChange (AlgebraicClosure F)) δ T₀) ≤ 1 := by
      simpa using hint 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    have hcong := hCongLemma F W v δ p σ T₀ c hvNonarch hΔ hp hp5 hvp hδ hσ.2 hc.symm hValLeOne
    have hinj : Function.Injective (galoisAction W σ) := by
      unfold galoisAction
      exact WeierstrassCurve.Affine.Point.map_injective _
    have hPowSmulNe : (c ^ 6) • T₀ ≠ 0 := by
      intro h0
      have hpc : (p : ℤ) ∣ c := Int.Prime.dvd_pow' hp (hDvdOfSmul _ h0)
      have hcSmulZero : c • T₀ = 0 := by
        rw [← addOrderOf_dvd_iff_zsmul_eq_zero, hT₀]
        exact hpc
      apply hT0Ne
      apply hinj
      rw [← hc, hcSmulZero, map_zero]
    have hsep := hPairs _ v _ δ p T₀ hvNonarch hDeltaW hp hp5 hvp hC4Cube hδ hT₀ hint (c ^ 6) 1 hPowSmulNe hOneSmulNe
      (by rwa [one_zsmul])
    rw [one_zsmul] at hsep
    rcases hsep with h | h
    · have hz : (c ^ 6 - 1) • T₀ = 0 := by rw [sub_zsmul, h, one_zsmul]; abel
      have hd : ((c ^ 6 - 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hDvdOfSmul _ hz)
      push_cast at hd
      have hSixthPow : (c : ZMod p) ^ 6 = 1 := sub_eq_zero.mp hd
      calc (c : ZMod p) ^ 12 = ((c : ZMod p) ^ 6) ^ 2 := by ring
        _ = 1 := by rw [hSixthPow, one_pow]
    · have hz : (c ^ 6 + 1) • T₀ = 0 := by rw [add_zsmul, h, one_zsmul]; abel
      have hd : ((c ^ 6 + 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hDvdOfSmul _ hz)
      push_cast at hd
      have hSixthPow : (c : ZMod p) ^ 6 = -1 := eq_neg_of_add_eq_zero_left hd
      calc (c : ZMod p) ^ 12 = ((c : ZMod p) ^ 6) ^ 2 := by ring
        _ = 1 := by rw [hSixthPow]; ring)
  have hpos : 0 < finrank F K * finrank ℚ F :=
    Nat.mul_pos Module.finrank_pos Module.finrank_pos
  rw [Nat.mul_assoc] at hcyc hlt
  generalize finrank F K * finrank ℚ F = n at hcyc hlt hpos
  omega

end ArithmeticResults
