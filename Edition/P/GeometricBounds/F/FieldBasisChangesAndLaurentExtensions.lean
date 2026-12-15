/- Reading edition
Uses approximation by Laurent polynomials to establish uniqueness of scaled basis changes
and extend compatible filtration ring maps to Laurent series automorphisms.
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations

variable {K : Type} [Field K]

private theorem le_order_top_of_coeff_zero {x : K⸨X⸩} {M : ℤ} (h : ∀ m < M, x.coeff m = 0) :
    (M : WithTop ℤ) ≤ x.orderTop :=
  HahnSeries.le_orderTop_iff_forall.2 fun j hj => h j (by exact_mod_cast hj)

private theorem order_top_scaled_auto {μ : Kˣ} {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : IsLeadingScaledAuto μ Φ) (y : K⸨X⸩) :
    (Φ y).orderTop = y.orderTop := by
  by_cases hy : y = 0
  · simp [hy]
  have h := hΦ y.order y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
  have hc : (Φ y).coeff y.order ≠ 0 := by
    rw [h.2]
    refine mul_ne_zero (Units.ne_zero _) ?_
    rw [← HahnSeries.leadingCoeff_eq]
    exact HahnSeries.leadingCoeff_ne_zero.2 hy
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hy]
  exact le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero hc) (le_order_top_of_coeff_zero h.1)

private theorem eq_zero_of_forall_le_order_top {x : K⸨X⸩} (h : ∀ M : ℤ, (M : WithTop ℤ) ≤ x.orderTop) : x = 0 := by
  by_contra hx
  have h' := h (x.order + 1)
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx] at h'
  have h'' : x.order + 1 ≤ x.order := by exact_mod_cast h'
  omega

private theorem single_eq_uniformizer_zpow (n : ℤ) : (single n (1 : K) : K⸨X⸩) = single 1 1 ^ n := by
  have hpos : ∀ k : ℕ, (single (k : ℤ) (1 : K) : K⸨X⸩) = single 1 1 ^ k := fun k => by
    rw [HahnSeries.single_pow]
    simp
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, hpos]
  · rw [zpow_neg, zpow_natCast, ← hpos]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [HahnSeries.single_mul_single]
    simp

private theorem order_leading_coeff_of_monic_pole {k : ℕ} {y : K⸨X⸩} (hy : IsMonicPole k y) :
    y ≠ 0 ∧ y.order = -(k : ℤ) ∧ y.leadingCoeff = 1 := by
  have hc : y.coeff (-(k : ℤ)) ≠ 0 := by
    rw [hy.1]
    exact one_ne_zero
  have hy0 : y ≠ 0 := fun h => hc (by simp [h])
  have ho : y.order = -(k : ℤ) :=
    le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc) ((HahnSeries.le_order_iff_forall hy0).2 hy.2)
  refine ⟨hy0, ho, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, ho, hy.1]

private theorem coeffs_of_order_one {u : K⸨X⸩} {c : K} (h1 : u.order = 1) (h2 : u.leadingCoeff = c) :
    u.coeff 1 = c ∧ ∀ n < 1, u.coeff n = 0 := by
  refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [h1]; exact hn)⟩
  have h := HahnSeries.leadingCoeff_eq (x := u)
  rw [h1] at h
  rw [← h, h2]

private theorem exists_laurent_approximation_in_uniformizer {Θ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΘ : IsLeadingScaledAuto (1 : Kˣ) Θ) (z : K⸨X⸩) (M : ℤ) :
    ∃ (s : Finset ℤ) (c : ℤ → K), (M : WithTop ℤ) ≤ (z - ∑ n ∈ s, c n • Θ (single 1 1) ^ n).orderTop := by
  obtain ⟨y, rfl⟩ : ∃ y, z = Θ y := ⟨Θ.symm z, by simp⟩
  refine ⟨Finset.Ico y.order M, fun n => y.coeff n, ?_⟩
  have e : Θ y - ∑ n ∈ Finset.Ico y.order M, y.coeff n • Θ (single 1 1) ^ n =
      Θ (y - ∑ n ∈ Finset.Ico y.order M, single n (y.coeff n)) := by
    rw [map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← map_zpow₀, ← single_eq_uniformizer_zpow, ← algEquiv_smul]
    congr 1
    ext m
    simp only [HahnSeries.coeff_smul, HahnSeries.coeff_single]
    split_ifs <;> simp
  rw [e]
  refine le_order_top_of_coeff_zero (hΘ M _ fun m hm => ?_).1
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_single]
  by_cases hmem : m ∈ Finset.Ico y.order M
  · rw [Finset.sum_eq_single_of_mem m hmem]
    · simp
    · intro n _ hn
      simp only [ite_eq_right_iff]
      exact fun h => absurd h.symm hn
  · rw [Finset.sum_eq_zero, sub_zero]
    · apply HahnSeries.coeff_eq_zero_of_lt_order
      simp only [Finset.mem_Ico, not_and, not_lt] at hmem
      by_contra hle
      exact absurd (hmem (not_lt.1 hle)) (not_le.2 hm)
    · intro n hn
      simp only [ite_eq_right_iff]
      intro h
      exact absurd (h ▸ hn) hmem

private theorem clear_laurent_sum_denominators (x y q : K⸨X⸩) (hx : x ≠ 0) (hy : y ≠ 0) (s : Finset ℤ) (c : ℤ → K) (E E' : ℕ)
    (hs : ∀ n ∈ s, -(E' : ℤ) ≤ n ∧ n ≤ E) :
    x ^ E' * y ^ E * q - ∑ n ∈ s, c n • (x ^ (n + E').toNat * y ^ ((E : ℤ) - n).toNat) =
      x ^ E' * y ^ E * (q - ∑ n ∈ s, c n • (x * y⁻¹) ^ n) := by
  rw [mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨h1, h2⟩ := hs n hn
  have e1 : x ^ (n + E').toNat = x ^ (n + E') := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  have e2 : y ^ ((E : ℤ) - n).toNat = y ^ ((E : ℤ) - n) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  rw [smul_eq_algebraMap_mul, smul_eq_algebraMap_mul, e1, e2, zpow_add₀ hx, zpow_sub₀ hy, mul_zpow, inv_zpow,
    zpow_natCast, zpow_natCast, div_eq_mul_inv]
  ring

private theorem hom_eq_of_dense_ratio (A : Subalgebra K K⸨X⸩) (ψ₁ ψ₂ : A →ₐ[K] K⸨X⸩)
    (h₁ : ∀ z, (ψ₁ z).orderTop = (z : K⸨X⸩).orderTop) (h₂ : ∀ z, (ψ₂ z).orderTop = (z : K⸨X⸩).orderTop)
    (a b : A) (ha : (a : K⸨X⸩) ≠ 0) (hb : (b : K⸨X⸩) ≠ 0) (hab : ψ₁ a * ψ₂ b = ψ₂ a * ψ₁ b)
    (hApprox64 : ∀ (z : K⸨X⸩) (M : ℤ), ∃ (s : Finset ℤ) (c : ℤ → K),
      (M : WithTop ℤ) ≤ (z - ∑ n ∈ s, c n • ((a : K⸨X⸩) * (b : K⸨X⸩)⁻¹) ^ n).orderTop) :
    ψ₁ = ψ₂ := by
  have key2 : ∀ ψ : A →ₐ[K] K⸨X⸩, (∀ z, (ψ z).orderTop = (z : K⸨X⸩).orderTop) →
      ∀ z : A, (z : K⸨X⸩) ≠ 0 → ψ z ≠ 0 := fun ψ hψ z hz h0 => by
    have h := hψ z
    rw [h0, HahnSeries.orderTop_zero] at h
    exact hz (HahnSeries.orderTop_eq_top.1 h.symm)
  have key : ∀ ψ : A →ₐ[K] K⸨X⸩, (∀ z, (ψ z).orderTop = (z : K⸨X⸩).orderTop) →
      ∀ (z : A) (s : Finset ℤ) (c : ℤ → K) (M : ℤ),
      (M : WithTop ℤ) ≤ ((z : K⸨X⸩) - ∑ n ∈ s, c n • ((a : K⸨X⸩) * (b : K⸨X⸩)⁻¹) ^ n).orderTop →
      (M : WithTop ℤ) ≤ (ψ z - ∑ n ∈ s, c n • (ψ a * (ψ b)⁻¹) ^ n).orderTop := by
    intro ψ hψ z s c M hM
    set E : ℕ := s.sup fun n => n.toNat
    set E' : ℕ := s.sup fun n => (-n).toNat
    have hs : ∀ n ∈ s, -(E' : ℤ) ≤ n ∧ n ≤ E := fun n hn => by
      have h1 : (-n).toNat ≤ E' := Finset.le_sup (f := fun n : ℤ => (-n).toNat) hn
      have h2 : n.toNat ≤ E := Finset.le_sup (f := fun n : ℤ => n.toNat) hn
      omega
    set w : A := a ^ E' * b ^ E * z - ∑ n ∈ s, c n • (a ^ (n + E').toNat * b ^ ((E : ℤ) - n).toNat) with hwDef
    have hPairA := key2 ψ hψ a ha
    have hPairB := key2 ψ hψ b hb
    have e1 : (w : K⸨X⸩) = (a : K⸨X⸩) ^ E' * (b : K⸨X⸩) ^ E *
        ((z : K⸨X⸩) - ∑ n ∈ s, c n • ((a : K⸨X⸩) * (b : K⸨X⸩)⁻¹) ^ n) := by
      rw [← clear_laurent_sum_denominators _ _ _ ha hb s c E E' hs, hwDef]
      simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_pow]
      congr 1
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Subalgebra.coe_smul, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_pow]
      rw [Algebra.smul_def, smul_eq_algebraMap_mul]
    have e2 : ψ w = ψ a ^ E' * ψ b ^ E * (ψ z - ∑ n ∈ s, c n • (ψ a * (ψ b)⁻¹) ^ n) := by
      rw [← clear_laurent_sum_denominators _ _ _ hPairA hPairB s c E E' hs, hwDef]
      simp only [map_sub, map_mul, map_pow, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Algebra.smul_def, map_mul, AlgHom.commutes, map_mul, map_pow, map_pow, smul_eq_algebraMap_mul]
    set r := (z : K⸨X⸩) - ∑ n ∈ s, c n • ((a : K⸨X⸩) * (b : K⸨X⸩)⁻¹) ^ n
    set r' := ψ z - ∑ n ∈ s, c n • (ψ a * (ψ b)⁻¹) ^ n
    by_cases hr' : r' = 0
    · rw [hr', HahnSeries.orderTop_zero]
      exact le_top
    have hD : (a : K⸨X⸩) ^ E' * (b : K⸨X⸩) ^ E ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)
    have hD' : ψ a ^ E' * ψ b ^ E ≠ 0 := mul_ne_zero (pow_ne_zero _ hPairA) (pow_ne_zero _ hPairB)
    have hw' : ψ w ≠ 0 := by
      rw [e2]
      exact mul_ne_zero hD' hr'
    have hw0 : (w : K⸨X⸩) ≠ 0 := by
      intro h
      apply hw'
      have hwZero : w = 0 := Subtype.ext h
      rw [hwZero, map_zero]
    have hr : r ≠ 0 := by
      intro h
      apply hw0
      rw [e1, h, mul_zero]
    have hwo : (ψ w).order = (w : K⸨X⸩).order := by
      have h := hψ w
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hw', ← HahnSeries.order_eq_orderTop_of_ne_zero hw0] at h
      exact_mod_cast h
    have hOrderEq : (ψ a ^ E' * ψ b ^ E).order = ((a : K⸨X⸩) ^ E' * (b : K⸨X⸩) ^ E).order := by
      have h := hψ (a ^ E' * b ^ E)
      simp only [map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow] at h
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hD', ← HahnSeries.order_eq_orderTop_of_ne_zero hD] at h
      exact_mod_cast h
    rw [e2, e1, HahnSeries.order_mul hD' hr', HahnSeries.order_mul hD hr, hOrderEq] at hwo
    have hro : r'.order = r.order := by omega
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hr']
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hr] at hM
    rw [hro]
    exact hM
  refine AlgHom.ext fun z => ?_
  have hPsiOneB := key2 ψ₁ h₁ b hb
  have hPsiTwoB := key2 ψ₂ h₂ b hb
  have hτ : ψ₁ a * (ψ₁ b)⁻¹ = ψ₂ a * (ψ₂ b)⁻¹ := by
    field_simp
    linear_combination hab
  apply sub_eq_zero.1
  apply eq_zero_of_forall_le_order_top
  intro M
  obtain ⟨s, c, hM⟩ := hApprox64 z M
  have hKey1 := key ψ₁ h₁ z s c M hM
  have hKey2 := key ψ₂ h₂ z s c M hM
  rw [hτ] at hKey1
  have h := (HahnSeries.addVal ℤ K).map_sub (ψ₁ z - ∑ n ∈ s, c n • (ψ₂ a * (ψ₂ b)⁻¹) ^ n)
    (ψ₂ z - ∑ n ∈ s, c n • (ψ₂ a * (ψ₂ b)⁻¹) ^ n)
  simp only [HahnSeries.addVal_apply, sub_sub_sub_cancel_right] at h
  exact le_trans (le_min hKey1 hKey2) h

private theorem mem_map_iff_symm_mem {A : Subalgebra K K⸨X⸩} {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} {x : K⸨X⸩} :
    x ∈ A.map (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩) ↔ Φ.symm x ∈ A := by
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨_, h, by simp⟩

private theorem is_leading_scaled_auto_symm (hS : FiltrationProperties) {μ : Kˣ} {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : IsLeadingScaledAuto μ Φ) :
    IsLeadingScaledAuto μ⁻¹ Φ.symm :=
  (((hS.base2 K).2 μ).2 Φ hΦ).1

private theorem is_leading_scaled_auto_trans (hS : FiltrationProperties) {μ ν : Kˣ} {Φ Ψ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : IsLeadingScaledAuto μ Φ)
    (hΨ : IsLeadingScaledAuto ν Ψ) : IsLeadingScaledAuto (μ * ν) (Φ.trans Ψ) :=
  (((hS.base2 K).2 μ).2 Φ hΦ).2.1 ν Ψ hΨ

private theorem exists_admissible_basis_change2 (hS : FiltrationProperties) {g : ℕ} {C : SaturatedFiltration K g} (hC : C.IsStandard) {μ : Kˣ}
    {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : IsLeadingScaledAuto μ Φ) : ∃ C' : SaturatedFiltration K g, C'.IsStandard ∧ C'.IsAdmissibleZeta ∧ C.EquivariantBasisChanges C' μ Φ := by
  obtain ⟨hneg, hMinimal, -⟩ := (hS.hMinimalVectors K g C.ring).2 C hC rfl
  have hOrderPres : ∀ f : K⸨X⸩, (Φ f).order = f.order := fun f => by
    by_cases hf : f = 0
    · simp [hf]
    · have h := order_top_scaled_auto hΦ f
      have hf' : Φ f ≠ 0 := by simpa using hf
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf', ← HahnSeries.order_eq_orderTop_of_ne_zero hf] at h
      exact_mod_cast h
  have hmem : ∀ y, y ∈ C.ring.map (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩) ↔ Φ.symm y ∈ C.ring := fun y => mem_map_iff_symm_mem
  have h1 : ∀ f ∈ C.ring.map (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩), f.order ≤ 0 := by
    intro f hf
    have h := hneg _ ((hmem f).1 hf)
    rwa [← hOrderPres, AlgEquiv.apply_symm_apply] at h
  have h2 : {k : ℕ | ∀ f ∈ C.ring.map (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩), f.order ≠ -k}.encard = g := by
    convert hMinimal using 2
    ext k
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h f hf
      have h' := h (Φ f) ((hmem _).2 (by simpa using hf))
      rwa [hOrderPres] at h'
    · intro h f hf
      have h' := h _ ((hmem f).1 hf)
      rwa [← hOrderPres, AlgEquiv.apply_symm_apply] at h'
  obtain ⟨C', hMemMap, he, hr⟩ := (hS.hMinimalVectors K g (C.ring.map (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩))).1 h1 h2
  exact ⟨C', hMemMap, he, hΦ, hr.symm⟩

private theorem equivariant_basis_change_unique (hS : FiltrationProperties) (hN : UniqueNormalization) {g : ℕ} {C : SaturatedFiltration K g} (hC : C.IsStandard) {μ : Kˣ}
    (hg : 0 < g) (hSmallNe3 : (small g : K) ≠ 0) {C' : SaturatedFiltration K g} {Φ Ψ : K⸨X⸩ ≃ₐ[K] K⸨X⸩}
    (hΦ : C.EquivariantBasisChanges C' μ Φ) (hΨ : C.EquivariantBasisChanges C' μ Ψ) : Φ = Ψ := by
  have hu : IsUnit (small g : K) := hSmallNe3.isUnit
  obtain ⟨D, hDSpec, hScoreEq, -, hD⟩ := exists_admissible_basis_change2 hS hC (hS.base2 K).1
  obtain ⟨-, ⟨b, D', ⟨⟨-, hStandardPrime, -, Θ, hΘ, -⟩, hDPrimeSpec, -⟩, hReductionAdm⟩, -⟩ := hN K g D hg hu hDSpec hScoreEq
  have hThetaMem11 : ∀ x, x ∈ D'.ring ↔ Θ.symm x ∈ C.ring := fun x => by
    rw [← hΘ.2, mem_map_iff_symm_mem, ← hD, mem_map_iff_symm_mem]
    rfl
  have hPhiMemIff : ∀ y, Φ y ∈ C'.ring ↔ y ∈ C.ring := fun y => by
    rw [← hΦ.2, mem_map_iff_symm_mem, AlgEquiv.symm_apply_apply]
  have hPsiMemIff : ∀ y, Ψ y ∈ C'.ring ↔ y ∈ C.ring := fun y => by
    rw [← hΨ.2, mem_map_iff_symm_mem, AlgEquiv.symm_apply_apply]
  set χ := Θ.symm.trans ((Φ.trans Ψ.symm).trans Θ) with hChiDef
  have hχ : IsLeadingScaledAuto 1 χ := by
    have h := is_leading_scaled_auto_trans hS (is_leading_scaled_auto_symm hS hΘ.1)
      (is_leading_scaled_auto_trans hS (is_leading_scaled_auto_trans hS hΦ.1 (is_leading_scaled_auto_symm hS hΨ.1)) hΘ.1)
    simpa using h
  have hMapEq : D'.ring.map (χ : K⸨X⸩ →ₐ[K] K⸨X⸩) = D'.ring := by
    ext x
    rw [mem_map_iff_symm_mem, hThetaMem11, hThetaMem11]
    have h := hPhiMemIff (Φ.symm (Ψ (Θ.symm x)))
    rw [AlgEquiv.apply_symm_apply, hPsiMemIff] at h
    simpa [hChiDef] using h.symm
  obtain ⟨-, hChiSpec⟩ := (hN K g D' hg hu hStandardPrime hReductionAdm).2.2 D' χ hDPrimeSpec hStandardPrime hDPrimeSpec rfl ⟨hχ, hMapEq⟩
  refine AlgEquiv.ext fun y => ?_
  have h := DFunLike.congr_fun hChiSpec (Θ y)
  simp only [hChiDef, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, AlgEquiv.coe_refl, id_eq] at h
  have h' := Θ.injective h
  rw [AlgEquiv.symm_apply_eq] at h'
  exact h'

private theorem exists_scaled_auto_extending_hom (hS : FiltrationProperties) {g : ℕ} {C : SaturatedFiltration K g} (hC : C.IsStandard) {μ : Kˣ}
    (ι : C.ring →ₐ[K] K⸨X⸩)
    (hι : ∀ f, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = (μ : K) ^ f.1.order * f.1.leadingCoeff) :
    ∃ Φ, IsLeadingScaledAuto μ Φ ∧ ∀ f, ι f = Φ f.1 := by
  have hSpec := (hS.hReduce K g C hC).2.1
  have hmem : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  set a : C.ring := ⟨C.f (2 * g), hmem _⟩ with ha
  set b : C.ring := ⟨C.f (2 * g + 1), hmem _⟩ with hb
  obtain ⟨ha0, hao, haLeading⟩ := order_leading_coeff_of_monic_pole (hSpec (2 * g) le_rfl)
  obtain ⟨hBaseNeZero, hbo, hbl⟩ := order_leading_coeff_of_monic_pole (hSpec (2 * g + 1) (by omega))
  have hIotaNeZero : ∀ f : C.ring, f.1 ≠ 0 → ι f ≠ 0 := fun f hf h0 => by
    have h := (hι f).2
    rw [h0, HahnSeries.leadingCoeff_zero] at h
    exact mul_ne_zero (zpow_ne_zero _ μ.ne_zero) (HahnSeries.leadingCoeff_ne_zero.2 hf) h.symm
  have hIotaOrder2 : ∀ f : C.ring, (ι f).orderTop = f.1.orderTop := fun f => by
    by_cases hf : f.1 = 0
    · have : f = 0 := Subtype.ext hf
      simp [this]
    · rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf, ← HahnSeries.order_eq_orderTop_of_ne_zero (hIotaNeZero f hf),
        (hι f).1]
  have hIotaANe := hIotaNeZero a ha0
  have hIotaCoeffNe := hIotaNeZero b hBaseNeZero
  set t := (a : K⸨X⸩) * (b : K⸨X⸩)⁻¹ with ht
  set t' := ι a * (ι b)⁻¹ with ht'
  have htNeZero : t ≠ 0 := mul_ne_zero ha0 (inv_ne_zero hBaseNeZero)
  have htPrimeNeZero : t' ≠ 0 := mul_ne_zero hIotaANe (inv_ne_zero hIotaCoeffNe)
  have htMulB2 : t * b = a := inv_mul_cancel_right₀ hBaseNeZero _
  have htMulB : t' * ι b = ι a := inv_mul_cancel_right₀ hIotaCoeffNe _
  have hto : t.order = 1 := by
    have h := HahnSeries.order_mul htNeZero hBaseNeZero
    rw [htMulB2, hao, hbo] at h
    push_cast at h
    omega
  have htLeadingCoeff2 : t.leadingCoeff = 1 := by
    have h := HahnSeries.leadingCoeff_mul t (b : K⸨X⸩)
    rw [htMulB2, haLeading, hbl, mul_one] at h
    exact h.symm
  have htPrimeOrder : t'.order = 1 := by
    have h := HahnSeries.order_mul htPrimeNeZero hIotaCoeffNe
    rw [htMulB, (hι a).1, (hι b).1, hao, hbo] at h
    push_cast at h
    omega
  have htLeadingCoeff : t'.leadingCoeff = μ := by
    have h := HahnSeries.leadingCoeff_mul t' (ι b)
    rw [htMulB, (hι a).2, (hι b).2, hao, hbo, haLeading, hbl, mul_one, mul_one] at h
    have hμ : (μ : K) ^ (-((2 * g + 1 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ μ.ne_zero
    have e : (μ : K) ^ (-((2 * g : ℕ) : ℤ)) = (μ : K) * (μ : K) ^ (-((2 * g + 1 : ℕ) : ℤ)) := by
      rw [← zpow_one_add₀ μ.ne_zero]
      congr 1
      push_cast
      ring
    rw [e] at h
    exact (mul_right_cancel₀ hμ h).symm
  obtain ⟨hOrderOne, hMemAll⟩ := coeffs_of_order_one hto htLeadingCoeff2
  obtain ⟨hSep, htPrimeAux⟩ := coeffs_of_order_one htPrimeOrder htLeadingCoeff
  obtain ⟨Θ, hΘ, hThetaEq⟩ := (hS.hBaseInput8 K 1 t (by simpa using hOrderOne) hMemAll).exists
  obtain ⟨Ψ, hΨ, hPsiSpec10⟩ := (hS.hBaseInput8 K μ t' hSep htPrimeAux).exists
  have hΦ : IsLeadingScaledAuto μ (Θ.symm.trans Ψ) := by
    simpa using is_leading_scaled_auto_trans hS (is_leading_scaled_auto_symm hS hΘ) hΨ
  refine ⟨Θ.symm.trans Ψ, hΦ, ?_⟩
  have hTransEq : (Θ.symm.trans Ψ) t = t' := by
    rw [AlgEquiv.trans_apply, ← hThetaEq, AlgEquiv.symm_apply_apply, hPsiSpec10]
  have hTransBNeZero : (Θ.symm.trans Ψ) (b : K⸨X⸩) ≠ 0 := (map_ne_zero_iff _ (AlgEquiv.injective _)).2 hBaseNeZero
  have hab : ι a * (Θ.symm.trans Ψ) b = (Θ.symm.trans Ψ) a * ι b := by
    rw [ht, map_mul, map_inv₀, ht'] at hTransEq
    field_simp at hTransEq
    linear_combination -hTransEq
  have h := hom_eq_of_dense_ratio C.ring ι (((Θ.symm.trans Ψ : K⸨X⸩ ≃ₐ[K] K⸨X⸩) : K⸨X⸩ →ₐ[K] K⸨X⸩).comp C.ring.val)
    hIotaOrder2 (fun z => by simpa using order_top_scaled_auto hΦ z) a b ha0 hBaseNeZero (by simpa using hab)
    (fun z M => by simpa [hThetaEq] using exists_laurent_approximation_in_uniformizer hΘ z M)
  intro f
  simpa using DFunLike.congr_fun h f

theorem field_basis_change_and_extension : FieldExtensionFromNormalForm := by
  intro hS hN K _ g C μ hC
  exact ⟨fun C' Φ Ψ hg hs hΦ hΨ => equivariant_basis_change_unique hS hN hC hg hs hΦ hΨ,
    fun Φ hΦ => exists_admissible_basis_change2 hS hC hΦ, fun ι hι => exists_scaled_auto_extending_hom hS hC ι hι⟩

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
