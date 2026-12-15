/- Reading edition
Combines matrix Fourier identities, bilinear expansion uniqueness and cyclotomic
automorphisms to establish the core assembly statement under the prescribed cusp order
bounds.
-/

module

public import P.AdditionalResults.M.ModularRatioFourierDecomposition
public import P.AdditionalResults.M.ModularRatioCuspTransformations
public import P.AdditionalResults.C.CyclotomicDoubleExpansionTransport
public import P.Consequences.B.BivariateQExpansionUniquenessAndShiftPart2
public import P.AdditionalResults.S.SecondCuspOrderSymmetries

@[expose] public section

namespace LargeGaloisImages.E
open ArithmeticResults hiding CoeffFamily IsAdmissibleData triangularCoeff finiteProduct logTail singleLogTail exponentSum2 normalizedProduct partialProduct
  jExponent modularRatio firstCuspOrder secondCuspOrder truncatedSeries fourierTransformRow latticeCoeff summedCoeff AuxiliaryData

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : CoeffFamily p}
  {F : LevelSubspace p → ModMatrix p → ℍ → ℂ} {ψ : LevelSubspace p}

private theorem det_map_zmod_eq_one (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  change ((Int.castRingHom (ZMod p)).mapMatrix g.1).det = 1
  rw [← RingHom.map_det, g.2, map_one]

private theorem det_map_mul (g : SL(2, ℤ)) (hψ : ψ.IsAdmissible13 t) :
    (g.1.map ((↑) : ℤ → ZMod p) * ψ).IsAdmissible13 t := by
  exact hψ.map_SL2Z_mul g

private theorem det_mul_sl_map (g : SL(2, ℤ)) (hψ : ψ.IsAdmissible13 t) :
    (ψ * g.1.map ((↑) : ℤ → ZMod p)).IsAdmissible13 t := by
  exact hψ.right (by simp [det_map_zmod_eq_one])

private theorem map_mul_inv_eq_one (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 := by
  change (Int.castRingHom (ZMod p)).mapMatrix g.1 * (Int.castRingHom (ZMod p)).mapMatrix (g⁻¹).1 = 1
  rw [← map_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, map_one]

private theorem adjugate_map_sl (g : SL(2, ℤ)) :
    (g.1.map ((↑) : ℤ → ZMod p)).adjugate = (g⁻¹).1.map ((↑) : ℤ → ZMod p) := by
  change ((Int.castRingHom (ZMod p)).mapMatrix g.1).adjugate =
    (Int.castRingHom (ZMod p)).mapMatrix (g⁻¹).1
  rw [← RingHom.map_adjugate, Matrix.SpecialLinearGroup.coe_inv]

private theorem det_adjugate_eq (hψ : ψ.IsAdmissible13 t) : ψ.adjugateMap.IsAdmissible13 t := by
  exact hψ.adjugate_map

omit [Fact p.Prime] in
private theorem hasSum_bilinear_left {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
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
private theorem hasSum_bilinear_right {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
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
private theorem bilinear_sum_congr {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, HasShiftedQExpansion p A (b i) (β i)) {M M' : Fin r → Fin r → ℂ}
    (h : ∀ k l, ∑ i, ∑ i', M i i' * β i k * β i' l = ∑ i, ∑ i', M' i i' * β i k * β i' l)
    (τ₁ τ₂ : ℍ) :
    ∑ i, ∑ i', M i i' * b i τ₁ * b i' τ₂ = ∑ i, ∑ i', M' i i' * b i τ₁ * b i' τ₂ := by
  have hAction4 : ∀ k, ∑ i, ∑ i', M i i' * β i k * b i' τ₂ = ∑ i, ∑ i', M' i i' * β i k * b i' τ₂ := by
    intro k
    have h1 := hasSum_bilinear_left hb M (fun i => β i k) τ₂
    have h2 := hasSum_bilinear_left hb M' (fun i => β i k) τ₂
    simp only [h k] at h1
    exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h1.unique h2)
  have h1 := hasSum_bilinear_right hb M (fun i' => b i' τ₂) τ₁
  have h2 := hasSum_bilinear_right hb M' (fun i' => b i' τ₂) τ₁
  simp only [hAction4] at h1
  exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h1.unique h2)

private theorem single_add_single_eq (e : Fin 2 →₀ ℕ) :
    Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) = e := by
  ext i
  fin_cases i <;> simp

private theorem exists_galois_exponent (σ : cyclotomicIntegers p ≃+* cyclotomicIntegers p) :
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

theorem core_assembly : AuxiliaryExistence := fun p _ t N₀ m₀ c F A hp ht H hA hUpperEstimate => by
  classical
  have hF := matrix_fourier_identities
  obtain ⟨degreeBound3, S, K, r, e, n, m, R, hn, hT⟩ := H.exists_auxiliary_expansion hF hp ht hA
  obtain ⟨G, hG, -⟩ := H.exists_galois_series ht hA
  have hDistEq : ∀ ψ : LevelSubspace p, ψ.IsAdmissible13 t → ∀ (g : SL(2, ℤ)) (k : ℕ) τ,
      degreeBound3 (g.1.map ((↑) : ℤ → ZMod p) * ψ) k (g • τ) = degreeBound3 ψ k τ := by
    intro ψ hψ g k τ
    have h := (hT ψ hψ).2.2.1 g k τ
    rw [H.firstCuspOrder_mul_left hF hp ht hψ g, sub_self] at h
    rw [h]
    split_ifs with hk
    · exact absurd hk (not_lt.mpr (Int.natCast_nonneg k))
    · simp
  have hSmulCompat : ∀ ψ : LevelSubspace p, ψ.IsAdmissible13 t → ∀ (g : SL(2, ℤ)) k τ,
      degreeBound3 ψ k (g • τ) = degreeBound3 ((g⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ) k τ := by
    intro ψ hψ g k τ
    have h := hDistEq _ (det_map_mul g⁻¹ hψ) g k τ
    rwa [LevelSubspace.left_mul_assoc, map_mul_inv_eq_one, LevelSubspace.one_mul2] at h
  let b : Fin r → ℍ → ℂ := fun i => degreeBound3 (e i).1.1 (e i).2
  let β : Fin r → ℕ → cyclotomicIntegers p := fun i j =>
    MvPowerSeries.coeff (Finsupp.single 0 ((e i).2 : ℕ) + Finsupp.single 1 j) (S (e i).1.1)
  have hb : ∀ i, HasShiftedQExpansion p A (b i) fun j => (β i j : ℂ) := fun i => (hT _ (e i).1.2).2.1 _
  have hm : ∀ ψ : LevelSubspace p, ψ.IsAdmissible13 t → ∀ k l, ∑ i, ∑ i', m ψ i i' * β i k * β i' l =
      n * MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) (S ψ) :=
    fun ψ hψ => (hT ψ hψ).2.2.2.2.1
  refine ⟨r, b, β, n, m, R,
    { pos := ⟨H.1, hn⟩
      pole := hUpperEstimate
      expansion := hb
      base12 := ?_
      level := ?_
      tensor := fun ψ τ₁ τ₂ hψ => (hT ψ hψ).2.2.2.2.2.1 τ₁ τ₂
      twist := ?_
      center_equivariant := ?_
      integral := fun ψ hψ k l => ⟨_, hm ψ hψ k l⟩
      agree := fun ψ hψ => (hT ψ hψ).2.2.2.2.2.2.2.2
      kappaWeight_le := hA
      shape := fun ψ hψ => ⟨G ψ, fun x => by
        rw [hm ψ hψ, single_add_single_eq, HasDoubleQExpansion.unique2 (hT ψ hψ).1 (hG ψ hψ),
          mul_comm (G ψ)]⟩ }⟩
  ·
    intro g i
    refine ⟨e.symm (⟨(g⁻¹).1.map ((↑) : ℤ → ZMod p) * (e i).1.1, det_map_mul g⁻¹ (e i).1.2⟩,
      (e i).2), fun τ => ?_⟩
    simp only [b, Equiv.apply_symm_apply]
    exact hSmulCompat _ (e i).1.2 g _ τ
  ·
    intro g i hg τ
    have h := hDistEq _ (e i).1.2 g (e i).2 τ
    rwa [show g.1.map ((↑) : ℤ → ZMod p) = 1 from hg, LevelSubspace.one_mul2] at h
  ·
    intro σ
    obtain ⟨s, hs, hσ⟩ := exists_galois_exponent σ
    let D : LevelSubspace p → LevelSubspace p := fun ψ => !![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]
    let D' : LevelSubspace p → LevelSubspace p := fun ψ => !![1, 0; 0, s] * ψ * !![1, 0; 0, s⁻¹]
    have hd₁ : (!![1, 0; 0, s⁻¹] : ModMatrix p) * !![1, 0; 0, s] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hs]
    have hd₂ : (!![1, 0; 0, s] : ModMatrix p) * !![1, 0; 0, s⁻¹] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hs]
    have hDPreserve : ∀ {ψ : LevelSubspace p}, ψ.IsAdmissible13 t → (D ψ).IsAdmissible13 t := fun h => h.conj hs
    have hDPrimePreserve : ∀ {ψ : LevelSubspace p}, ψ.IsAdmissible13 t → (D' ψ).IsAdmissible13 t := fun h => (h.left (by simpa using hs)).right (by simpa using hs)
    have hDLeftInv : ∀ ψ, D (D' ψ) = ψ := fun ψ => by
      simp only [D, D', LevelSubspace.left_right_mul_comm, LevelSubspace.left_mul_assoc, LevelSubspace.right_mul_assoc, hd₁, LevelSubspace.one_mul2, LevelSubspace.mul_one2]
    have hDRightInv : ∀ ψ, D' (D ψ) = ψ := fun ψ => by
      simp only [D, D', LevelSubspace.left_right_mul_comm, LevelSubspace.left_mul_assoc, LevelSubspace.right_mul_assoc, hd₂, LevelSubspace.one_mul2, LevelSubspace.mul_one2]
    let slotDegree : {ψ : LevelSubspace p // ψ.IsAdmissible13 t} × Fin (K + 1) ≃
        {ψ : LevelSubspace p // ψ.IsAdmissible13 t} × Fin (K + 1) :=
      { toFun := fun x => (⟨D x.1.1, hDPreserve x.1.2⟩, x.2)
        invFun := fun x => (⟨D' x.1.1, hDPrimePreserve x.1.2⟩, x.2)
        left_inv := fun x => Prod.ext (Subtype.ext (hDRightInv _)) rfl
        right_inv := fun x => Prod.ext (Subtype.ext (hDLeftInv _)) rfl }
    let u : Equiv.Perm (Fin r) := (e.trans slotDegree).trans e.symm
    have hu : ∀ i, e (u i) = slotDegree (e i) := fun i => by simp [u]
    have hBetaCompat : ∀ i k, σ (β i k) = β (u i) k := by
      intro i k
      have hMapEq12 := H.doubleQExpansion_map_galois ht (e i).1.2 σ hs hσ (hT _ (e i).1.2).1
        (hT _ (hDPreserve (e i).1.2)).1
      simp only [β, hu]
      have h :=
        congrArg (MvPowerSeries.coeff (Finsupp.single 0 ((e i).2 : ℕ) + Finsupp.single 1 k)) hMapEq12
      rw [MvPowerSeries.coeff_map] at h
      exact h
    refine ⟨u, hBetaCompat, fun ψ hψ => ⟨D ψ, hDPreserve hψ, fun τ₁ τ₂ => ?_⟩⟩
    have hDPsi : (D ψ).IsAdmissible13 t := hDPreserve hψ
    have hMapEq12 := H.doubleQExpansion_map_galois ht hψ σ hs hσ (hT ψ hψ).1 (hT _ hDPsi).1
    rw [(hT _ hDPsi).2.2.2.2.2.1 τ₁ τ₂]
    have hTailBound : ∑ i, ∑ i', (σ (m ψ i i') : ℂ) * b (u i) τ₁ * b (u i') τ₂ =
        ∑ j, ∑ j', (σ (m ψ (u.symm j) (u.symm j')) : ℂ) * b j τ₁ * b j' τ₂ :=
      Fintype.sum_equiv u _ _ fun i => Fintype.sum_equiv u _ _ fun i' => by simp
    rw [hTailBound]
    refine bilinear_sum_congr hb (fun k l => ?_) τ₁ τ₂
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
    suffices k : ∀ (ψ : LevelSubspace p) (g₁ g₂ : SL(2, ℤ)) τ₁ τ₂, ψ.IsAdmissible13 t →
        R (g₂.1.map ((↑) : ℤ → ZMod p) * ψ) τ₁ (g₂ • τ₂) = R ψ τ₁ τ₂ ∧
          R ψ (g₁ • τ₁) τ₂ = R (ψ * g₁.1.map ((↑) : ℤ → ZMod p)) τ₁ τ₂ from fun ψ g h τ₁ τ₂ hψ =>
      (congrArg (R · τ₁ (g • τ₂)) ((LevelSubspace.left_right_mul_comm _ _ ψ).trans (LevelSubspace.mul_mul_eq_action _ _ ψ)).symm).trans
        ((k _ h g τ₁ τ₂ (det_mul_sl_map h hψ)).1.trans (k ψ h g τ₁ τ₂ hψ).2.symm)
    intro ψ g₁ g₂ τ₁ τ₂ hψ
    have hPsiSpec2 : ψ.adjugateMap.IsAdmissible13 t := det_adjugate_eq hψ
    constructor
    · have h1 := (hT _ (det_map_mul g₂ hψ)).2.2.2.2.2.2.1 τ₁ (g₂ • τ₂)
      have h2 := (hT ψ hψ).2.2.2.2.2.2.1 τ₁ τ₂
      simp only [hDistEq ψ hψ g₂] at h1
      exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h1.unique h2)
    · have h1 := (hT ψ hψ).2.2.2.2.2.2.2.1 (g₁ • τ₁) τ₂
      have h2 := (hT _ (det_mul_sl_map g₁ hψ)).2.2.2.2.2.2.2.1 τ₁ τ₂
      have hadj : (ψ * g₁.1.map ((↑) : ℤ → ZMod p)).adjugateMap =
          (g₁⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ.adjugateMap := by
        rw [LevelSubspace.adjugate_mul_right, adjugate_map_sl]
      simp only [hSmulCompat _ hPsiSpec2 g₁, ← hadj] at h1
      exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h1.unique h2)

end LargeGaloisImages.E
