/- Reading edition
Combines matrix Fourier identities with cyclotomic automorphisms and bilinear q-expansions
to construct auxiliary data for nonzero determinant and primes p ≥ 37.
-/

module
public import P.Consequences.M.ModularRatioInterpolationFromThirtySeven
public import P.Consequences.L.LevelPModularRatioInvarianceP37
public import P.Consequences.C.CyclotomicActionOnModularRatioExpansionsPart2
public import P.Consequences.T.TriangularFactorsOfTruncatedSeries
public import P.Consequences.B.BivariateQExpansionUniquenessAndShiftPart2
public import P.Consequences.S.SecondCuspOrderExponentialEstimate

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : CoeffFamily p}
  {F : ModMatrix p → ModMatrix p → ℍ → ℂ} {ψ : ModMatrix p}

private theorem det_map_SL_eq_one (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  change ((Int.castRingHom (ZMod p)).mapMatrix g.1).det = 1
  rw [← RingHom.map_det, g.2, map_one]

private theorem det_map_SL_mul_eq_of_det (g : SL(2, ℤ)) (hψ : ψ.det = t) :
    (g.1.map ((↑) : ℤ → ZMod p) * ψ).det = t := by
  rw [Matrix.det_mul, det_map_SL_eq_one, one_mul, hψ]

private theorem det_mul_map_SL_eq (g : SL(2, ℤ)) (hψ : ψ.det = t) :
    (ψ * g.1.map ((↑) : ℤ → ZMod p)).det = t := by
  rw [Matrix.det_mul, det_map_SL_eq_one, mul_one, hψ]

private theorem map_mul_map_inv_eq_one2 (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 := by
  change (Int.castRingHom (ZMod p)).mapMatrix g.1 * (Int.castRingHom (ZMod p)).mapMatrix (g⁻¹).1 = 1
  rw [← map_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, map_one]

private theorem adjugate_map_sl (g : SL(2, ℤ)) :
    (g.1.map ((↑) : ℤ → ZMod p)).adjugate = (g⁻¹).1.map ((↑) : ℤ → ZMod p) := by
  change ((Int.castRingHom (ZMod p)).mapMatrix g.1).adjugate =
    (Int.castRingHom (ZMod p)).mapMatrix (g⁻¹).1
  rw [← RingHom.map_adjugate, Matrix.SpecialLinearGroup.coe_inv]

private theorem det_adjugate_eq_of_det (hψ : ψ.det = t) : ψ.adjugate.det = t := by
  rw [Matrix.det_adjugate, Fintype.card_fin, hψ]
  norm_num

omit [Fact p.Prime] in
private theorem has_sum_bilinear_right {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, HasShiftedQExpansion p A (b i) (β i)) (M : Fin r → Fin r → ℂ) (w : Fin r → ℂ) (τ : ℍ) :
    HasSum (fun l => (∑ i, ∑ i', M i i' * w i * β i' l) * qParam p τ ^ l)
      (qParam p τ ^ A * ∑ i, ∑ i', M i i' * w i * b i' τ) := by
  have h := hasSum_sum fun i (_ : i ∈ Finset.univ) => hasSum_sum fun i' (_ : i' ∈ Finset.univ) =>
    ((hb i').2 τ).mul_left (M i i' * w i)
  convert h using 1
  · funext l
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

omit [Fact p.Prime] in
private theorem has_sum_bilinear_left {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, HasShiftedQExpansion p A (b i) (β i)) (M : Fin r → Fin r → ℂ) (v : Fin r → ℂ) (τ : ℍ) :
    HasSum (fun k => (∑ i, ∑ i', M i i' * β i k * v i') * qParam p τ ^ k)
      (qParam p τ ^ A * ∑ i, ∑ i', M i i' * b i τ * v i') := by
  have h := hasSum_sum fun i (_ : i ∈ Finset.univ) => hasSum_sum fun i' (_ : i' ∈ Finset.univ) =>
    ((hb i).2 τ).mul_left (M i i' * v i')
  convert h using 1
  · funext k
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

omit [Fact p.Prime] in
private theorem bilinear_eq_of_q_coeff_eq {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, HasShiftedQExpansion p A (b i) (β i)) {M M' : Fin r → Fin r → ℂ}
    (h : ∀ k l, ∑ i, ∑ i', M i i' * β i k * β i' l = ∑ i, ∑ i', M' i i' * β i k * β i' l)
    (τ₁ τ₂ : ℍ) :
    ∑ i, ∑ i', M i i' * b i τ₁ * b i' τ₂ = ∑ i, ∑ i', M' i i' * b i τ₁ * b i' τ₂ := by
  have hAction4 : ∀ k, ∑ i, ∑ i', M i i' * β i k * b i' τ₂ = ∑ i, ∑ i', M' i i' * β i k * b i' τ₂ := by
    intro k
    have h1 := has_sum_bilinear_right hb M (fun i => β i k) τ₂
    have h2 := has_sum_bilinear_right hb M' (fun i => β i k) τ₂
    simp only [h k] at h1
    exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h1.unique h2)
  have h1 := has_sum_bilinear_left hb M (fun i' => b i' τ₂) τ₁
  have h2 := has_sum_bilinear_left hb M' (fun i' => b i' τ₂) τ₁
  simp only [hAction4] at h1
  exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h1.unique h2)

private theorem single_add_single_eq (e : Fin 2 →₀ ℕ) :
    Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) = e := by
  ext i
  fin_cases i <;> simp

private theorem exists_galois_zetaP_pow (σ : cyclotomicIntegers p ≃+* cyclotomicIntegers p) :
    ∃ s : ZMod p, s ≠ 0 ∧ σ (zetaP p) = zetaP p ^ s.val := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hζ : ((zetaP p : cyclotomicIntegers p) : ℂ) = ZMod.stdAddChar (1 : ZMod p) := rfl
  have hPowBound8 : ∀ l : ℕ, ((zetaP p : cyclotomicIntegers p) : ℂ) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [hζ, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  have hprim : IsPrimitiveRoot ((zetaP p : cyclotomicIntegers p) : ℂ) p := by
    refine ⟨by rw [hPowBound8, ZMod.natCast_self, AddChar.map_zero_eq_one], fun l hl => ?_⟩
    rw [hPowBound8, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).mp (ZMod.injective_stdAddChar hl)
  have hRoot5 : zetaP p ^ p = 1 := Subtype.ext (by push_cast; exact hprim.pow_eq_one)
  have hSigmaMem : ((σ (zetaP p) : cyclotomicIntegers p) : ℂ) ^ p = 1 := by
    have h1 : σ (zetaP p) ^ p = 1 := by rw [← map_pow, hRoot5, map_one]
    exact_mod_cast congrArg (fun x : cyclotomicIntegers p => (x : ℂ)) h1
  obtain ⟨i, hi, hi'⟩ := hprim.eq_pow_of_pow_eq_one hSigmaMem
  have hVal2 : ((i : ZMod p)).val = i := ZMod.val_natCast_of_lt hi
  refine ⟨(i : ZMod p), fun h0 => ?_, ?_⟩
  · have hiBound3 : i = 0 := by rw [← hVal2, h0, ZMod.val_zero]
    subst hiBound3
    have h1 : σ (zetaP p)     = σ 1 := by
      refine Subtype.ext ?_
      rw [map_one, ← hi', pow_zero]
      rfl
    have h2 := σ.injective h1
    have h3 : ZMod.stdAddChar   (1 : ZMod p) = ZMod.stdAddChar (0 : ZMod p) := by
      rw [AddChar.map_zero_eq_one, ← hζ, h2]
      rfl
    exact one_ne_zero (ZMod.injective_stdAddChar h3)
  · refine Subtype.ext ?_
    rw [hVal2]
    push_cast
    exact hi'.symm

theorem IsAdmissibleData.exists_auxiliary_data3 (hF : MatrixFourierIdentities) (H : IsAdmissibleData t N₀ m₀ c F)
    (hp : 37 ≤ p) (ht : t ≠ 0) :
    ∃ A r b β n m R, AuxiliaryData c m₀ N₀ t A r b β n m R := by
  classical
  have hDet : (!![1, 0; 0, t] : ModMatrix p).det = t := by simp [Matrix.det_fin_two_of]
  set A : ℕ := (secondCuspOrder 0 c !![1, 0; 0, t] m₀ N₀).toNat with hADef
  have hA : ∀ ψ : ModMatrix p, ψ.det = t → ∀ k, secondCuspOrder k c ψ m₀ N₀ ≤ A := fun ψ hψ k =>
    (H.secondCuspOrder_eq_of_det_eq hF hp ht hψ hDet k 0).le.trans (Int.self_le_toNat _)
  have hN : 10 ^ 7 ≤ N₀ := H.1
  have hAFour : A ≤ 1980 * p * N₀ := by
    have h := H.second_cusp_order_le hF hp ht hDet 0
    exact Int.toNat_le.mpr (by exact_mod_cast h)
  have hUpperEstimate : A ≤ 10 ^ 8 * p * (N₀ / 50000) :=
    calc A ≤ p * (1980 * N₀) := hAFour.trans_eq (by ring)
      _ ≤ p * (10 ^ 8 * (N₀ / 50000)) := Nat.mul_le_mul_left p (by omega)
      _ = 10 ^ 8 * p * (N₀ / 50000) := by ring
  obtain ⟨degreeBound3, S, K, r, e, n, m, R, hn, hT⟩ := H.exists_bivariate_modular_ratio_expansion hF hp ht hA
  obtain ⟨G, hG, -⟩ := H.exists_equivariant_double_q_expansion ht hA
  have hDistEq : ∀ ψ : ModMatrix p, ψ.det = t → ∀ (g : SL(2, ℤ)) (k : ℕ) τ,
      degreeBound3 (g.1.map ((↑) : ℤ → ZMod p) * ψ) k (g • τ) = degreeBound3 ψ k τ := by
    intro ψ hψ g k τ
    have h := (hT ψ hψ).2.2.1 g k τ
    rw [H.first_cusp_order_left_mul hF hp ht hψ g, sub_self] at h
    rw [h]
    split_ifs with hk
    · exact absurd hk (not_lt.mpr (Int.natCast_nonneg k))
    · simp
  have hSmulCompat : ∀ ψ : ModMatrix p, ψ.det = t → ∀ (g : SL(2, ℤ)) k τ,
      degreeBound3 ψ k (g • τ) = degreeBound3 ((g⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ) k τ := by
    intro ψ hψ g k τ
    have h := hDistEq _ (det_map_SL_mul_eq_of_det g⁻¹ hψ) g k τ
    rwa [← Matrix.mul_assoc, map_mul_map_inv_eq_one2, Matrix.one_mul] at h
  let b : Fin r → ℍ → ℂ := fun i => degreeBound3 (e i).1.1 (e i).2
  let β : Fin r → ℕ → cyclotomicIntegers p := fun i j =>
    MvPowerSeries.coeff (Finsupp.single 0 ((e i).2 : ℕ) + Finsupp.single 1 j) (S (e i).1.1)
  have hb : ∀ i, HasShiftedQExpansion p A (b i) fun j => (β i j : ℂ) := fun i => (hT _ (e i).1.2).2.1 _
  have hm : ∀ ψ : ModMatrix p, ψ.det = t → ∀ k l, ∑ i, ∑ i', m ψ i i' * β i k * β i' l =
      n * MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) (S ψ) :=
    fun ψ hψ => (hT ψ hψ).2.2.2.2.1
  refine ⟨A, r, b, β, n, m, R,
    { pos := ⟨by omega, hn⟩
      pole := hUpperEstimate
      expansion := hb
      base12 := ?_
      level := ?_
      tensor := fun ψ τ₁ τ₂ hψ => (hT ψ hψ).2.2.2.2.2.1 τ₁ τ₂
      twist := ?_
      center_equivariant := ?_
      cusp_of_orders_11223 := ?_
      agree := fun ψ hψ => (hT ψ hψ).2.2.2.2.2.2.2.2
      pole_eq_red := fun ψ hψ => by rw [H.secondCuspOrder_eq_of_det_eq hF hp ht hψ hDet 0 0]
      shape := fun ψ hψ => ⟨G ψ, fun x => by
        rw [hm ψ hψ, single_add_single_eq, HasDoubleQExpansion.unique2 (hT ψ hψ).1 (hG ψ hψ),
          mul_comm (G ψ)]⟩ }⟩
  ·
    intro g i
    refine ⟨e.symm (⟨(g⁻¹).1.map ((↑) : ℤ → ZMod p) * (e i).1.1, det_map_SL_mul_eq_of_det g⁻¹ (e i).1.2⟩,
      (e i).2), fun τ => ?_⟩
    simp only [b, Equiv.apply_symm_apply]
    exact hSmulCompat _ (e i).1.2 g _ τ
  ·
    intro g i hg τ
    have h := hDistEq _ (e i).1.2 g (e i).2 τ
    rwa [hg, Matrix.one_mul] at h
  ·
    intro σ
    obtain ⟨s, hs, hσ⟩ := exists_galois_zetaP_pow σ
    let D : ModMatrix p → ModMatrix p := fun ψ => !![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]
    let D' : ModMatrix p → ModMatrix p := fun ψ => !![1, 0; 0, s] * ψ * !![1, 0; 0, s⁻¹]
    have hd₁ : (!![1, 0; 0, s⁻¹] : ModMatrix p) * !![1, 0; 0, s] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hs]
    have hd₂ : (!![1, 0; 0, s] : ModMatrix p) * !![1, 0; 0, s⁻¹] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hs]
    have hDPreserve : ∀ ψ : ModMatrix p, (D ψ).det = ψ.det := by
      intro ψ
      simp only [D, Matrix.det_mul, Matrix.det_fin_two_of]
      field_simp
      ring
    have hDPrimePreserve : ∀ ψ : ModMatrix p, (D' ψ).det = ψ.det := by
      intro ψ
      simp only [D', Matrix.det_mul, Matrix.det_fin_two_of]
      field_simp
      ring
    have hDLeftInv : ∀ ψ, D (D' ψ) = ψ := by
      intro ψ
      have h : D (D' ψ) =
          (!![1, 0; 0, s⁻¹] * !![1, 0; 0, s]) * ψ * (!![1, 0; 0, s⁻¹] * !![1, 0; 0, s]) := by
        simp only [D, D', Matrix.mul_assoc]
      rw [h, hd₁, Matrix.one_mul, Matrix.mul_one]
    have hDRightInv : ∀ ψ, D' (D ψ) = ψ := by
      intro ψ
      have h : D' (D ψ) =
          (!![1, 0; 0, s] * !![1, 0; 0, s⁻¹]) * ψ * (!![1, 0; 0, s] * !![1, 0; 0, s⁻¹]) := by
        simp only [D, D', Matrix.mul_assoc]
      rw [h, hd₂, Matrix.one_mul, Matrix.mul_one]
    let slotDegree : {ψ : ModMatrix p // ψ.det = t} × Fin (K + 1) ≃
        {ψ : ModMatrix p // ψ.det = t} × Fin (K + 1) :=
      { toFun := fun x => (⟨D x.1.1, (hDPreserve _).trans x.1.2⟩, x.2)
        invFun := fun x => (⟨D' x.1.1, (hDPrimePreserve _).trans x.1.2⟩, x.2)
        left_inv := fun x => Prod.ext (Subtype.ext (hDRightInv _)) rfl
        right_inv := fun x => Prod.ext (Subtype.ext (hDLeftInv _)) rfl }
    let u : Equiv.Perm (Fin r) := (e.trans slotDegree).trans e.symm
    have hu : ∀ i, e (u i) = slotDegree (e i) := fun i => by simp [u]
    have hBetaCompat : ∀ i k, σ (β i k) = β (u i) k := by
      intro i k
      have hMapEq12 := H.map_galois_doubleQExpansion ht (e i).1.2 σ hs hσ (hT _ (e i).1.2).1
        (hT _ ((hDPreserve _).trans (e i).1.2)).1
      simp only [β, hu]
      have h :=
        congrArg (MvPowerSeries.coeff (Finsupp.single 0 ((e i).2 : ℕ) + Finsupp.single 1 k)) hMapEq12
      rw [MvPowerSeries.coeff_map] at h
      exact h
    refine ⟨u, hBetaCompat, fun ψ hψ => ⟨D ψ, (hDPreserve ψ).trans hψ, fun τ₁ τ₂ => ?_⟩⟩
    have hDPsi : (D ψ).det = t := (hDPreserve ψ).trans hψ
    have hMapEq12 := H.map_galois_doubleQExpansion ht hψ σ hs hσ (hT ψ hψ).1 (hT _ hDPsi).1
    rw [(hT _ hDPsi).2.2.2.2.2.1 τ₁ τ₂]
    have hTailBound : ∑ i, ∑ i', (σ (m ψ i i') : ℂ) * b (u i) τ₁ * b (u i') τ₂ =
        ∑ j, ∑ j', (σ (m ψ (u.symm j) (u.symm j')) : ℂ) * b j τ₁ * b j' τ₂ :=
      Fintype.sum_equiv u _ _ fun i => Fintype.sum_equiv u _ _ fun i' => by simp
    rw [hTailBound]
    refine bilinear_eq_of_q_coeff_eq hb (fun k l => ?_) τ₁ τ₂
    have key : ∑ j, ∑ j', σ (m ψ (u.symm j) (u.symm j')) * β j k * β j' l =
        n * MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) (S (D ψ)) := by
      have h1 : ∑ j, ∑ j', σ (m ψ (u.symm j) (u.symm j')) * β j k * β j' l =
          σ (∑ i, ∑ i', m ψ i i' * β i k * β i' l) := by
        rw [map_sum]
        symm
        refine Fintype.sum_equiv u _ _ fun i => ?_
        rw [map_sum]
        refine Fintype.sum_equiv u _ _ fun i' => ?_
        simp only [Equiv.symm_apply_apply, map_mul, hBetaCompat]
      rw [h1, hm ψ hψ, map_mul, map_natCast]
      congr 1
      have h := congrArg (MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l)) hMapEq12
      rw [MvPowerSeries.coeff_map] at h
      exact h
    have h2 := congrArg (fun x : cyclotomicIntegers p => (x : ℂ)) key
    have h3 := congrArg (fun x : cyclotomicIntegers p => (x : ℂ)) (hm _ hDPsi k l)
    push_cast at h2 h3
    rw [h3, ← h2]
  ·
    intro ψ g₁ g₂ τ₁ τ₂ hψ
    have hPsiSpec2 : ψ.adjugate.det = t := det_adjugate_eq_of_det hψ
    constructor
    · have h1 := (hT _ (det_map_SL_mul_eq_of_det g₂ hψ)).2.2.2.2.2.2.1 τ₁ (g₂ • τ₂)
      have h2 := (hT ψ hψ).2.2.2.2.2.2.1 τ₁ τ₂
      simp only [hDistEq ψ hψ g₂] at h1
      exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h1.unique h2)
    · have h1 := (hT ψ hψ).2.2.2.2.2.2.2.1 (g₁ • τ₁) τ₂
      have h2 := (hT _ (det_mul_map_SL_eq g₁ hψ)).2.2.2.2.2.2.2.1 τ₁ τ₂
      have hadj : (ψ * g₁.1.map ((↑) : ℤ → ZMod p)).adjugate =
          (g₁⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ.adjugate := by
        rw [Matrix.adjugate_mul_distrib, adjugate_map_sl]
      simp only [hSmulCompat _ hPsiSpec2 g₁, ← hadj] at h1
      exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h1.unique h2)
  ·
    intro ψ s hψ hs
    obtain ⟨G₂, hG₂⟩ := H.truncated_series_factorization hψ s hs
    have hSLeG : S ψ = truncatedSeries c ψ m₀ * G ψ := HasDoubleQExpansion.unique2 (hT ψ hψ).1 (hG ψ hψ)
    refine ⟨zetaP p, G ψ * G₂, rfl, fun x => ?_⟩
    rw [hm ψ hψ, single_add_single_eq, hSLeG, hG₂]
    congr 2
    ring

end ArithmeticResults
