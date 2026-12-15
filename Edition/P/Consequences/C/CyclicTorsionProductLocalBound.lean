/- Reading edition
Uses generator independence and Galois equivariance of a cyclic torsion product together
with field degree estimates to obtain a point of order p whose product has absolute value
at most one.
-/

module

public import P.Consequences.I.InertiaTorsionDegreeCorollaries

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Module WeierstrassCurve Polynomial

private lemma zmultiples_symm_of_prime_order {G : Type} [AddCommGroup G] {p : ℕ} (hp : p.Prime) {A C : G}
    (hA : addOrderOf A = p) (hC : addOrderOf C = p) (h : A ∈ AddSubgroup.zmultiples C) :
    C ∈ AddSubgroup.zmultiples A := by
  obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  have hm : ¬ (p : ℤ) ∣ m := by
    intro hd
    have h0 : m • C = 0 := by
      rw [← hC] at hd
      exact addOrderOf_dvd_iff_zsmul_eq_zero.mp hd
    rw [h0, addOrderOf_zero] at hA
    exact hp.one_lt.ne hA
  have hcop : IsCoprime (p : ℤ) m :=
    (Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp).irreducible).mpr hm
  obtain ⟨u, v, huv⟩ := hcop
  have hpC : (p : ℤ) • C = 0 := by rw [natCast_zsmul, ← hC, addOrderOf_nsmul_eq_zero]
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨v, ?_⟩
  calc v • m • C = (u * p + v * m) • C := by
        rw [add_smul, mul_smul, hpC, smul_zero, zero_add, mul_smul]
    _ = C := by rw [huv, one_smul]

private lemma mem_image_iff_nonzero_zmultiple {G : Type} [AddCommGroup G] [DecidableEq G] {p : ℕ}
    (hp : p.Prime) {P : G} (hP : addOrderOf P = p) (x : G) :
    x ∈ (Finset.Ico 1 p).image (· • P) ↔ x ∈ AddSubgroup.zmultiples P ∧ x ≠ 0 := by
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
    rw [Finset.mem_Ico] at hk
    refine ⟨AddSubgroup.nsmul_mem_zmultiples P k, fun h0 => ?_⟩
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h0
    rw [hP] at hd
    exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  · rintro ⟨hx, h0⟩
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have h1 := Int.emod_nonneg m hp0.ne'
    have h2 := Int.emod_lt_of_pos m hp0
    have hModSmul : ((m % p).toNat : ℕ) • P = m • P := by
      rw [← natCast_zsmul, Int.toNat_of_nonneg h1, ← hP, mod_addOrderOf_zsmul]
    refine Finset.mem_image.mpr ⟨(m % p).toNat, ?_, hModSmul⟩
    rw [Finset.mem_Ico]
    refine ⟨?_, by omega⟩
    by_contra hc
    have hz : (m % p).toNat = 0 := by omega
    rw [hz, zero_smul] at hModSmul
    exact h0 hModSmul.symm

open Classical in
private lemma cyclic_product_eq_of_generator {K : Type} [Field K] (W : WeierstrassCurve K) {p : ℕ}
    (hp : p.Prime) {P Q : W.toAffine.Point} (hP : addOrderOf P = p) (hQ : addOrderOf Q = p)
    (h : Q ∈ AddSubgroup.zmultiples P) : normalizedTorsionProduct W p Q = normalizedTorsionProduct W p P := by
  have hZmultEq : AddSubgroup.zmultiples Q = AddSubgroup.zmultiples P :=
    le_antisymm (AddSubgroup.zmultiples_le_of_mem h)
      (AddSubgroup.zmultiples_le_of_mem (zmultiples_symm_of_prime_order hp hQ hP h))
  have himage : (Finset.Ico 1 p).image (· • Q) = (Finset.Ico 1 p).image (· • P) := by
    ext x
    rw [mem_image_iff_nonzero_zmultiple hp hQ, mem_image_iff_nonzero_zmultiple hp hP, hZmultEq]
  have hinj : ∀ R : W.toAffine.Point, addOrderOf R = p →
      Set.InjOn (· • R) (Finset.Ico 1 p : Set ℕ) := by
    intro R hR k hk l hl hNeKL
    rw [Finset.coe_Ico, Set.mem_Ico] at hk hl
    exact nsmul_injOn_Iio_addOrderOf (x := R) (by rw [hR]; exact hk.2) (by rw [hR]; exact hl.2) hNeKL
  unfold normalizedTorsionProduct
  congr 2
  rw [← Finset.prod_image (f := fun R => importedTwoCubic W (R.xRep 0)) (hinj Q hQ),
    ← Finset.prod_image (f := fun R => importedTwoCubic W (R.xRep 0)) (hinj P hP), himage]

section Galois

variable {F : Type} [Field F]

open Classical in
private lemma xRep_galoisAction2 (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : GeometricPoints W) :
    (galoisAction W σ P).xRep 0 = σ (P.xRep 0) := by
  cases P with
  | zero => exact (map_one σ).symm
  | some h => simp [galoisAction, Affine.Point.map_some]

private lemma galois_two_cubic_eval (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (x : AlgebraicClosure F) :
    σ (importedTwoCubic (W.baseChange (AlgebraicClosure F)) x) =
      importedTwoCubic (W.baseChange (AlgebraicClosure F)) (σ x) := by
  simp [importedTwoCubic, WeierstrassCurve.baseChange, map_ofNat]

private lemma galois_discriminant_fixed (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    σ (W.baseChange (AlgebraicClosure F)).Δ = (W.baseChange (AlgebraicClosure F)).Δ := by
  simp [WeierstrassCurve.baseChange]

open Classical in
private lemma galois_cyclic_torsion_product (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (p : ℕ) (P : GeometricPoints W) :
    σ (normalizedTorsionProduct (W.baseChange (AlgebraicClosure F)) p P) =
      normalizedTorsionProduct (W.baseChange (AlgebraicClosure F)) p (galoisAction W σ P) := by
  unfold normalizedTorsionProduct
  rw [map_div₀, map_pow, map_pow, map_prod, galois_discriminant_fixed]
  congr 2
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [galois_two_cubic_eval, ← xRep_galoisAction2, map_nsmul]

end Galois

private lemma one_lt_absNorm4 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) :
    1 < Ideal.absNorm w.asIdeal := by
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr w.ne_bot
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr w.isPrime.ne_top
  omega

private lemma exists_nat_order_prime_le_finrank {F : Type} [Field F] [NumberField F]
    (w : HeightOneSpectrum (𝓞 F)) {p : ℕ} (hp : p.Prime) :
    ∃ k : ℕ, projectiveVanishingOrder w (p : F) = k ∧ k ≤ finrank ℚ F := by
  have hValuationIntP : w.valuation F (p : F) = w.intValuation (p : 𝓞 F) := by
    rw [← w.valuation_of_algebraMap (K := F)]
    simp
  have hx0 : w.valuation F (p : F) ≠ 0 := by simpa using hp.ne_zero
  have hx1 : w.valuation F (p : F) ≤ 1 := hValuationIntP ▸ w.intValuation_le_one _
  have hLogLe := (WithZero.log_le_log hx0 one_ne_zero).mpr hx1
  rw [WithZero.log_one] at hLogLe
  obtain ⟨k, hk⟩ : ∃ k : ℕ, projectiveVanishingOrder w (p : F) = k :=
    ⟨(projectiveVanishingOrder w (p : F)).toNat, (Int.toNat_of_nonneg (by simp only [projectiveVanishingOrder]; omega)).symm⟩
  refine ⟨k, hk, ?_⟩
  have hxk : w.valuation F (p : F) = WithZero.exp (-(k : ℤ)) := by
    rw [← hk]
    simp only [projectiveVanishingOrder, neg_neg, WithZero.exp_log hx0]
  have hdvd : w.asIdeal ^ k ∣ Ideal.span {(p : 𝓞 F)} :=
    (w.intValuation_le_pow_iff_dvd _ k).mp (hValuationIntP ▸ hxk.le)
  have hnorm : Algebra.norm ℤ (p : 𝓞 F) = (p : ℤ) ^ finrank ℚ F := by
    rw [show (p : 𝓞 F) = algebraMap ℤ (𝓞 F) (p : ℤ) by simp, Algebra.norm_algebraMap,
      RingOfIntegers.rank]
  have hN : Ideal.absNorm w.asIdeal ^ k ∣ p ^ finrank ℚ F := by
    have h := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
    rwa [map_pow, Ideal.absNorm_span_singleton, hnorm, Int.natAbs_pow, Int.natAbs_natCast] at h
  rcases Nat.eq_zero_or_pos k with rfl | hkPos
  · exact Nat.zero_le _
  have hN1 : Ideal.absNorm w.asIdeal ∣ p ^ finrank ℚ F := (dvd_pow_self _ hkPos.ne').trans hN
  obtain ⟨f, -, hf⟩ := (Nat.dvd_prime_pow hp).mp hN1
  have hf1 : 1 ≤ f := by
    rcases Nat.eq_zero_or_pos f with rfl | hf
    · have := one_lt_absNorm4 w
      rw [hf, pow_zero] at this
      omega
    · exact hf
  rw [hf, ← pow_mul] at hN
  have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hN
  exact (Nat.le_mul_of_pos_left k hf1).trans hle

private lemma mem_of_fixed_by_fixingSubgroup {F : Type} [Field F] [NumberField F]
    (K : IntermediateField F (AlgebraicClosure F)) {x : AlgebraicClosure F}
    (h : ∀ σ ∈ K.fixingSubgroup, σ x = x) : x ∈ K := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup K]
  exact (IntermediateField.mem_fixedField_iff _ _).mpr h

open Classical in
private lemma absNorm_le_abs_pow_finrank {F : Type} [Field F] [NumberField F]
    {w : HeightOneSpectrum (𝓞 F)} {v : AbsoluteValue (AlgebraicClosure F) ℝ}
    {D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)} (hDecomp61 : IsDecompositionData w v D)
    (K : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F K]
    {x : AlgebraicClosure F} (hx : x ∈ K) (h1 : 1 < v x) :
    (Ideal.absNorm w.asIdeal : ℝ) ≤ v x ^ finrank F K := by
  obtain ⟨-, hOneMem, hF, hD, hFactor59⟩ := hDecomp61
  obtain ⟨s, c, hs, hc⟩ := hFactor59 x
  have hps : v (∏ y ∈ s, y) = v x ^ s.card := by
    rw [map_prod, Finset.prod_congr rfl fun y hy => ?_, Finset.prod_const]
    obtain ⟨σ, hσ, rfl⟩ := (hs y).mp hy
    exact hD σ hσ x
  have hCardNe : s.card ≠ 0 := Finset.card_ne_zero.mpr ⟨x, (hs x).mpr ⟨1, hOneMem, rfl⟩⟩
  have hMinpolyNe : minpoly F x ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  have hCardLe : s.card ≤ finrank F K := by
    have hSubsetRoots : ∀ y ∈ s, y ∈ ((minpoly F x).aroots (AlgebraicClosure F)).toFinset := by
      intro y hy
      obtain ⟨σ, -, rfl⟩ := (hs y).mp hy
      rw [Multiset.mem_toFinset, mem_aroots]
      exact ⟨hMinpolyNe, by rw [aeval_algHom_apply, minpoly.aeval, map_zero]⟩
    have hDegLe : (minpoly F x).natDegree ≤ finrank F K := by
      have h := minpoly.natDegree_le (A := F) (⟨x, hx⟩ : K)
      rwa [IntermediateField.minpoly_eq] at h
    calc s.card ≤ ((minpoly F x).aroots (AlgebraicClosure F)).toFinset.card :=
          Finset.card_le_card hSubsetRoots
      _ ≤ Multiset.card ((minpoly F x).aroots (AlgebraicClosure F)) :=
          Multiset.toFinset_card_le _
      _ ≤ ((minpoly F x).map (algebraMap F (AlgebraicClosure F))).natDegree := card_roots' _
      _ ≤ (minpoly F x).natDegree := natDegree_map_le
      _ ≤ finrank F K := hDegLe
  have hgt : 1 < v x ^ s.card := one_lt_pow₀ h1 hCardNe
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [← hps, hc, map_zero, map_zero] at hgt
    exact absurd hgt (by norm_num)
  have hN : (1 : ℝ) < Ideal.absNorm w.asIdeal := by exact_mod_cast one_lt_absNorm4 w
  rw [← hps, hc, hF c hc0] at hgt
  have hm : 0 < -projectiveVanishingOrder w c := (one_lt_zpow_iff_right₀ hN).mp hgt
  calc (Ideal.absNorm w.asIdeal : ℝ) = (Ideal.absNorm w.asIdeal : ℝ) ^ (1 : ℤ) := (zpow_one _).symm
    _ ≤ (Ideal.absNorm w.asIdeal : ℝ) ^ (-projectiveVanishingOrder w c) := zpow_le_zpow_right₀ hN.le (by omega)
    _ = v x ^ s.card := by rw [← hF c hc0, ← hc, hps]
    _ ≤ v x ^ finrank F K := pow_le_pow_right₀ h1.le hCardLe

open Classical in
theorem exists_torsion_cyclic_product_le_one : ExistsTorsionPointSmallProduct := by
  intro F _ _ W p _ K w v D e _ _ hK _ hDecomp61 he hFactor59 hScalar _ hAux
  have hp : p.Prime := Fact.out
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have hN : (1 : ℝ) < Ideal.absNorm w.asIdeal := by exact_mod_cast one_lt_absNorm4 w
  set n := finrank F K
  set N : ℝ := (Ideal.absNorm w.asIdeal : ℝ)
  obtain ⟨k, hk, hkSpec⟩ := exists_nat_order_prime_le_finrank w hp
  have hpe : ∀ a, p • e a = 0 := by
    intro a
    rw [← map_nsmul]
    convert map_zero e
    ext i
    simp
  have hOrderEq : ∀ a, a ≠ 0 → addOrderOf (e a) = p :=
    fun a ha => addOrderOf_eq_prime (hpe a) ((map_ne_zero_iff e he.1).mpr ha)
  have hmem : ∀ a, a ≠ 0 → normalizedTorsionProduct (W.baseChange (AlgebraicClosure F)) p (e a) ∈ K := by
    intro a ha
    refine mem_of_fixed_by_fixingSubgroup K fun σ hσ => ?_
    have hScalarApp := hScalar σ hσ (e a) (hpe a)
    have hGalOrder : addOrderOf (galoisAction W σ (e a)) = p := by
      rw [addOrderOf_injective (galoisAction W σ) (Affine.Point.map_injective _), hOrderEq a ha]
    rw [galois_cyclic_torsion_product]
    exact cyclic_product_eq_of_generator _ hp (hOrderEq a ha) hGalOrder hScalarApp
  have hNonzeroProp : ∀ a ∈ Finset.univ.erase (0 : Fin 2 → ZMod p),
      N ≤ v (normalizedTorsionProduct (W.baseChange (AlgebraicClosure F)) p (e a)) ^ n := by
    intro a ha
    have ha0 := Finset.ne_of_mem_erase ha
    exact absNorm_le_abs_pow_finrank hDecomp61 K (hmem a ha0) (hcon _ (hOrderEq a ha0))
  have hvp : v (p : AlgebraicClosure F) * N ^ k = 1 := by
    have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [← map_natCast (algebraMap F (AlgebraicClosure F)), hDecomp61.2.2.1 _ hp0, hk, zpow_neg,
      zpow_natCast, inv_mul_cancel₀ (pow_pos (zero_lt_one.trans hN) k).ne']
  have hP : ∏ a ∈ Finset.univ.erase (0 : Fin 2 → ZMod p),
      v (normalizedTorsionProduct (W.baseChange (AlgebraicClosure F)) p (e a)) = (N ^ k) ^ (12 * (p - 1)) := by
    have h := congrArg v hFactor59
    rw [map_mul, map_pow, map_prod, map_one] at h
    have hpPowNe : v (p : AlgebraicClosure F) ^ (12 * (p - 1)) ≠ 0 := by
      refine pow_ne_zero _ fun h0 => ?_
      rw [h0, zero_mul] at hvp
      exact zero_ne_one hvp
    refine mul_left_cancel₀ hpPowNe (h.trans ?_)
    rw [← mul_pow, hvp, one_pow]
  have hcard : (Finset.univ.erase (0 : Fin 2 → ZMod p)).card = p ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
  have hineq : N ^ (p ^ 2 - 1) ≤ N ^ (k * (12 * (p - 1)) * n) := by
    calc N ^ (p ^ 2 - 1) = ∏ _a ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), N := by
          rw [Finset.prod_const, hcard]
      _ ≤ ∏ a ∈ Finset.univ.erase (0 : Fin 2 → ZMod p),
            v (normalizedTorsionProduct (W.baseChange (AlgebraicClosure F)) p (e a)) ^ n :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) hNonzeroProp
      _ = N ^ (k * (12 * (p - 1)) * n) := by
          rw [Finset.prod_pow, hP, ← pow_mul, ← pow_mul, ← mul_assoc]
  have hExpLe := (pow_le_pow_iff_right₀ hN).mp hineq
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_lt.le).symm⟩
  have hq : 0 < q := by have := hp.two_le; omega
  have hsq : (q + 1) ^ 2 - 1 = q * (q + 2) := by
    have h : (q + 1) ^ 2 = q * (q + 2) + 1 := by ring
    omega
  rw [hsq, Nat.add_sub_cancel] at hExpLe
  have h1 : q + 2 ≤ 12 * (k * n) :=
    Nat.le_of_mul_le_mul_left (by nlinarith [hExpLe]) hq
  have h2 : k * n ≤ finrank ℚ F * n := Nat.mul_le_mul_right n hkSpec
  nlinarith [hAux, h1, h2]

end ArithmeticResults
