/- Reading edition
Combines modularity, integrality, composition, and height hypotheses with an initial
estimate to establish the stated conditional bound.
-/

module
public import P.Consequences.I.IntegralModularFormCuspExpansions

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open ArithmeticResults.ModularCuspExpansions
open scoped MatrixGroups ModularForm

theorem bound_of_modularity_and_height_inputs : LocalThetaNonvanishingOfModularInputs := by
  classical
  intro hMod hInt hEigen hComp formHeight extension hUnitAux hFirstStep p n s k _ κ ρ S J a b c F _ _ φ j x y τ w hp hT
    hκ hρ hc ha hb haJ hNotMem2 hlead hj hx hy hUpperEstimate hAux3 hxw hyw hVanish85
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp0 : 0 < p := by omega
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
  set M : ℕ := p ^ 8 with hM
  have hMNeZero : M ≠ 0 := by positivity
  obtain ⟨L, v, hV, hImageMemL, hPowLt, hint, hValCompat⟩ := extension F φ w M (Nat.one_le_iff_ne_zero.mpr hMNeZero)
  set ζ : ℂ := Complex.exp (2 * π * Complex.I / M) with hζ
  have hZetaPrim2 : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp M hMNeZero
  have hZetaMemL : ζ ∈ L := hPowLt ζ hZetaPrim2.pow_eq_one
  set zetaL : L := ⟨ζ, hZetaMemL⟩
  have hZetaPrimSub : IsPrimitiveRoot zetaL M := IsPrimitiveRoot.coe_submonoidClass_iff.mp hZetaPrim2
  have hValZeta : v zetaL = 1 := absValue_eq_one_of_pow_eq_one v hMNeZero hZetaPrimSub.pow_eq_one
  have hZetaNe : zetaL ≠ 0 := hZetaPrimSub.ne_zero hMNeZero
  have hvp : v (p : L) = 1 := (hValCompat (p : F) (p : L) (by simp)).2 hAux3
  have hValM : v (M : L) = 1 := by simp [hM, hvp]
  have hpL : (p : L) ≠ 0 := fun h => by simp [h] at hvp
  have hCharPow : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    simp
  have hAddCharMem : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L := by
    apply hPowLt
    rw [hM, pow_succ', pow_mul, hCharPow, one_pow]
  have hCycMemL : ∀ b : cyclotomicIntegers p, (b : ℂ) ∈ L := by
    have hle : cyclotomicIntegers p ≤ L.toSubring := by
      unfold cyclotomicIntegers
      exact Subring.closure_le.mpr (Set.singleton_subset_iff.mpr hAddCharMem)
    exact fun b => hle b.2
  have hCycIntegral : ∀ b : cyclotomicIntegers p, IsIntegral ℤ (b : ℂ) := by
    have hi : IsIntegral ℤ (ZMod.stdAddChar (1 : ZMod p) : ℂ) :=
      IsIntegral.of_pow hp0 (by rw [hCharPow]; exact isIntegral_one)
    have hle : cyclotomicIntegers p ≤ (integralClosure ℤ ℂ).toSubring := by
      unfold cyclotomicIntegers
      exact Subring.closure_le.mpr (Set.singleton_subset_iff.mpr hi)
    exact fun b => hle b.2
  set B := unitBallSubring2 v hV with hB
  have hInvPPowMem : ∀ i : ℕ, ((p : L) ^ i)⁻¹ ∈ B := fun i => by
    change v _ ≤ 1
    rw [map_inv₀, map_pow, hvp, one_pow, inv_one]
  have hCycMemB : ∀ b : cyclotomicIntegers p, (⟨b, hCycMemL b⟩ : L) ∈ B := fun b => hint _ (hCycIntegral b)
  have hZetaPowMem : ∀ i : ℕ, zetaL ^ i ∈ B := fun i => by
    change v _ ≤ 1
    rw [map_pow, hValZeta, one_pow]
  obtain ⟨K, _, χ, hχ⟩ := hFirstStep p L v hV hCycMemL hint
  have hChiPNeZero : χ (p : cyclotomicIntegers p) ≠ 0 := by
    intro h
    rw [hχ (p : cyclotomicIntegers p) (p : L) (by simp), hvp] at h
    exact lt_irrefl _ h
  choose coeffs36 hc1 hCoeffInt3 hc3 hcFour using fun γ : SL(2, ZMod p) => hComp p n s k κ ρ S γ hMod hp hT hκ hρ
  set t : ℕ := (n + p * s) / 24 with ht
  let coeffL : SL(2, ZMod p) → ℕ → (Fin 3 → ZMod p) → L := fun γ m z =>
    ((p : L) ^ 6)⁻¹ * ⟨(p : ℂ) ^ 6 * coeffs36 γ m z, hCycMemL ⟨_, hCoeffInt3 γ m z⟩⟩
  have hCoeffLCoe : ∀ γ m z, ((coeffL γ m z : L) : ℂ) = coeffs36 γ m z := by
    intro γ m z
    simp only [coeffL]
    push_cast
    field_simp
  have hCoeffLMem : ∀ γ m z, coeffL γ m z ∈ B := fun γ m z => B.mul_mem (hInvPPowMem 6) (hCycMemB ⟨_, hCoeffInt3 γ m z⟩)
  let nonzeroConjugateSet := {γ : SL(2, ZMod p) // ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) 1 0 ≠ 0}
  have hUnitTerm2 : ∀ i : nonzeroConjugateSet, ∃ z, v (coeffL i.1 t z) = 1 := by
    intro i
    obtain ⟨z, hz⟩ := hlead i.1 i.2 K χ (fun z => ⟨(p : ℂ) ^ 6 * coeffs36 i.1 t z, hCoeffInt3 i.1 t z⟩) hChiPNeZero
      (fun z => by
        change (p : ℂ) ^ 6 * coeffs36 i.1 t z = _
        rw [hcFour i.1 z])
    refine ⟨z, ?_⟩
    have h1 : v ⟨(p : ℂ) ^ 6 * coeffs36 i.1 t z, hCycMemL ⟨_, hCoeffInt3 i.1 t z⟩⟩ = 1 :=
      le_antisymm (hint _ (hCycIntegral ⟨_, hCoeffInt3 i.1 t z⟩)) (not_lt.mp fun h => hz ((hχ _ _ rfl).mpr h))
    simp only [coeffL, map_mul, map_inv₀, map_pow, hvp, one_pow, inv_one, one_mul, h1]
  have hCardSLBound : Fintype.card SL(2, ZMod p) ≤ p ^ 4 := by
    calc Fintype.card SL(2, ZMod p) ≤ Fintype.card (Fin 2 → Fin 2 → ZMod p) :=
          Fintype.card_le_of_injective (fun g : SL(2, ZMod p) => (g : Fin 2 → Fin 2 → ZMod p))
            Subtype.val_injective
      _ = p ^ 4 := by simp [ZMod.card]; ring
  have hCardProdLtM : Fintype.card nonzeroConjugateSet * Fintype.card (Fin 3 → ZMod p) < M := by
    have h2 : Fintype.card (Fin 3 → ZMod p) = p ^ 3 := by simp [ZMod.card]
    calc _ ≤ p ^ 4 * p ^ 3 := by
          rw [h2]; exact Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans hCardSLBound)
      _ < p ^ 8 := by rw [← pow_add]; exact Nat.pow_lt_pow_right hp1 (by norm_num)
  obtain ⟨e, he⟩ := hUnitAux L v nonzeroConjugateSet (Fin 3 → ZMod p) (fun i z => coeffL i.1 t z) M zetaL hV hZetaPrimSub hValM
    hCardProdLtM (fun i z => hCoeffLMem i.1 t z) hUnitTerm2
  let gaussSum2 : SL(2, ZMod p) → L := fun γ => ∑ z, zetaL ^ e z * coeffL γ t z
  have hGaussMem : ∀ γ, gaussSum2 γ ∈ B := fun γ =>
    B.sum_mem fun z _ => B.mul_mem (hZetaPowMem _) (hCoeffLMem γ t z)
  obtain ⟨q, hq⟩ : 24 ∣ n + p * s := by
    rcases hT with ⟨hn, hTBound, ⟨h3, rfl, rfl⟩ | ⟨h3, rfl, rfl⟩⟩ <;> omega
  have hTEqQ : t = q := by rw [ht, hq]; omega
  set r : ℕ := (n + p * s) / 2 with hr
  have hrq : r = 12 * q := by rw [hr, hq]; omega
  have hNLeNineteen : n ≤ 19 := by rcases hT.1 with h | h | h | h <;> omega
  set m' : ℕ := (p - n) / 2 + 1 with hm'
  let xL : L := ⟨φ x, hImageMemL x⟩
  let jL : L := ⟨φ j, hImageMemL j⟩
  have hOneLtValJ : 1 < v jL := (hValCompat j jL rfl).1 hUpperEstimate
  have hNeZeroAux2 : jL ≠ 0 := fun h => by rw [h, map_zero] at hOneLtValJ; linarith
  have hvx : v xL < 1 := by
    by_cases hx0 : x = 0
    · have : xL = 0 := by ext; simp [xL, hx0]
      rw [this, map_zero];      norm_num
    · have hinv : 1 < w.valuation F x⁻¹ := by
        rw [map_inv₀]
        exact (one_lt_inv₀ ((Valuation.pos_iff _).mpr hx0)).mpr hxw
      have h1 := (hValCompat x⁻¹ xL⁻¹ (by simp [xL])).1 hinv
      have hXLNeZero : xL ≠ 0 := fun h => by rw [h, _root_.inv_zero, map_zero] at h1; linarith
      rw [map_inv₀] at h1
      exact (one_lt_inv₀ (v.pos hXLNeZero)).mp h1
  let scaledRatio : L := xL / jL ^ (p - 1)
  have hvs : v scaledRatio < 1 := by
    have h1 : 1 ≤ v jL ^ (p - 1) := one_le_pow₀ hOneLtValJ.le
    calc v scaledRatio = v xL / v jL ^ (p - 1) := by simp [scaledRatio, map_div₀, map_pow]
      _ ≤ v xL := div_le_self (v.nonneg _) h1
      _ < 1 := hvx
  have hRatMem3 : scaledRatio ∈ B := hvs.le
  let constL : SL(2, ZMod p) → L := fun γ =>
    (if (a ᵥ* γ.1) 0 = 0 then ((p : L) ^ 12)⁻¹ else 0) +
      (if (b ᵥ* γ.1) 0 = 0 then ((p : L) ^ 12)⁻¹ else 0)
  have hConstMem3 : ∀ γ, constL γ ∈ B := fun γ =>
    B.add_mem (by split_ifs; exacts [hInvPPowMem 12, B.zero_mem])
      (by split_ifs; exacts [hInvPPowMem 12, B.zero_mem])
  have hVecMulNeZero : ∀ (γ : SL(2, ZMod p)) (u : Fin 2 → ZMod p), u ≠ 0 → u ᵥ* γ.1 ≠ 0 := by
    intro γ u hu h
    apply hu
    have hγ : γ.1 * (γ⁻¹ : SL(2, ZMod p)).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have : (u ᵥ* γ.1) ᵥ* (γ⁻¹ : SL(2, ZMod p)).1 = 0 ᵥ* (γ⁻¹ : SL(2, ZMod p)).1 := by rw [h]
    rwa [Matrix.vecMul_vecMul, hγ, Matrix.vecMul_one, Matrix.zero_vecMul] at this
  have hConjugateZeroCase : ∀ γ : SL(2, ZMod p), ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) 1 0 = 0 →
      constL γ = ((p : L) ^ 12)⁻¹ := by
    intro γ hConjugateEntryZero
    have hγ : γ.1 * (γ⁻¹ : SL(2, ZMod p)).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have hγ' : (γ⁻¹ : SL(2, ZMod p)).1 * γ.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    have hEigenvector : ∀ (u : Fin 2 → ZMod p) (d : ZMod p), u ᵥ* J = d • u →
        (u ᵥ* γ.1) ᵥ* ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) = d • (u ᵥ* γ.1) := by
      intro u d hu
      rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hγ, Matrix.one_mul,
        ← Matrix.vecMul_vecMul, hu, Matrix.smul_vecMul]
    have hVecMulGammaNeZero := hVecMulNeZero γ
    obtain ⟨h1, h2⟩ := opposite_eigenvectors_first_coords (by omega) _ (a ᵥ* γ.1) (b ᵥ* γ.1) c hc (hVecMulGammaNeZero a ha)
      (hVecMulGammaNeZero b hb) (hEigenvector a c haJ) (hEigenvector b (-c) hNotMem2)
    rcases h2 hConjugateEntryZero with h | h
    · have h' : ¬ (b ᵥ* γ.1) 0 = 0 := fun h' => h1 ⟨h, h'⟩
      simp [constL, h, h']
    · have h' : ¬ (a ᵥ* γ.1) 0 = 0 := fun h' => h1 ⟨h', h⟩
      simp [constL, h, h']
  let pairVec : SL(2, ZMod p) → Fin 2 → L := fun γ => ![gaussSum2 γ ^ (12 * p), constL γ - scaledRatio]
  have hPairLe2 : ∀ γ i, v (pairVec γ i) ≤ 1 := by
    intro γ i
    fin_cases i
    · exact B.pow_mem (hGaussMem γ) _
    · exact B.sub_mem (hConstMem3 γ) hRatMem3
  have hPairEq7 : ∀ γ, ∃ i, v (pairVec γ i) = 1 := by
    intro γ
    by_cases hg : ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) 1 0 ≠ 0
    · refine ⟨0, ?_⟩
      change v (gaussSum2 γ ^ (12 * p)) = 1
      rw [map_pow, he ⟨γ, hg⟩, one_pow]
    · refine ⟨1, ?_⟩
      change v (constL γ - scaledRatio) = 1
      have hValInvPPow : v ((p : L) ^ 12)⁻¹ = 1 := by rw [map_inv₀, map_pow, hvp, one_pow, inv_one]
      rw [hConjugateZeroCase γ (not_not.mp hg), absValue_sub_eq_of_lt v hV (by rw [hValInvPPow]; exact hvs), hValInvPPow]
  have hCardSLMulTwoLtM : Fintype.card SL(2, ZMod p) * Fintype.card (Fin 2) < M := by
    calc _ ≤ p ^ 4 * 2 := by rw [Fintype.card_fin]; exact Nat.mul_le_mul_right _ hCardSLBound
      _ < p ^ 4 * p ^ 4 := Nat.mul_lt_mul_of_pos_left (by
          calc 2 < p := by omega
            _ ≤ p ^ 4 := Nat.le_self_pow (by norm_num) p) (by positivity)
      _ ≤ p ^ 8 := by rw [← pow_add]
  obtain ⟨f2, hf2⟩ := hUnitAux L v SL(2, ZMod p) (Fin 2) pairVec M zetaL hV hZetaPrimSub hValM hCardSLMulTwoLtM hPairLe2 hPairEq7
  let zetaRatio : L := zetaL ^ f2 1 * (zetaL ^ f2 0)⁻¹
  have hZetaRatioMem : zetaRatio ∈ B := B.mul_mem (hZetaPowMem _) (by
    change v _ ≤ 1
    rw [map_inv₀, map_pow, hValZeta, one_pow, inv_one])
  have hValGaussSumExpr : ∀ γ, v (gaussSum2 γ ^ (12 * p) + zetaRatio * (constL γ - scaledRatio)) = 1 := by
    intro γ
    have h := hf2 γ
    rw [Fin.sum_univ_two] at h
    have heq : gaussSum2 γ ^ (12 * p) + zetaRatio * (constL γ - scaledRatio) =
        (zetaL ^ f2 0)⁻¹ * (zetaL ^ f2 0 * pairVec γ 0 + zetaL ^ f2 1 * pairVec γ 1) := by
      simp only [pairVec, zetaRatio, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
    rw [heq, map_mul, h, mul_one, map_inv₀, map_pow, hValZeta, one_pow, inv_one]
  let red : SL(2, ℤ) → SL(2, ZMod p) := fun γ =>
    SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ
  let f : SL(2, ℤ) → ℍ → ℂ := fun γ τ =>
    ∑ z, ζ ^ e z * ∑ h ∈ S, tensorAction ρ (h * red γ) (etaTwist κ s τ) z
  let c' : SL(2, ℤ) → ℕ → ℂ := fun γ m => ∑ z, ζ ^ e z * coeffs36 (red γ) m z
  have hsum : ∀ γ (τ : ℍ), HasSum (fun m => c' γ m * Function.Periodic.qParam p τ ^ m)
      (f γ τ) := by
    intro γ τ
    have := hasSum_sum (s := Finset.univ) fun z _ => (hc1 (red γ) τ z).mul_left (ζ ^ e z)
    convert this using 1
    funext m
    simp only [c', Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => by ring
  have hSlashMul : ∀ γ δ : SL(2, ℤ), f γ ∣[(k : ℤ)] δ = f (γ * δ) := by
    intro γ δ
    funext τ
    rw [ModularForm.SL_slash_apply]
    have hθ : ∀ y, etaTwist κ s (δ • τ) y * denom δ τ ^ (-(k : ℤ)) =
        tensorAction ρ (red δ) (etaTwist κ s τ) y := by
      intro y
      have := (hMod p n s k κ ρ hp hT hκ hρ).1 δ τ y
      simpa only [ModularForm.SL_slash_apply] using this
    simp only [f, Finset.sum_mul, mul_assoc]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← tensorAction_mul_const]
    simp only [hθ]
    rw [tensorAction_comp]
    simp [red, map_mul, mul_assoc]
  have hGammaInvariant : ∀ γ ∈ CongruenceSubgroup.Gamma p, f γ = f 1 := by
    intro γ hγ
    have h1 : red γ = 1 := CongruenceSubgroup.Gamma_mem'.mp hγ
    have h2 : red 1 = 1 := map_one _
    simp only [f, h1, h2]
  obtain ⟨g₀, hg₀, hFormSpec⟩ := formHeight p (k : ℤ) f c' hp1.le hsum hSlashMul hGammaInvariant
  obtain ⟨eigenData, hExponent, hEigenAux, hEigenD, hEigenE⟩ := hEigen p (by omega)
  obtain ⟨P, coordPair, hPMatEq, hPProdNe, hPExpansion⟩ := exists_gamma_product_cusp_expansion formHeight p r (3 * m') hp1.le
  obtain ⟨Q, RatCharSpace, hQMatEq, hQBound, hQExpansion⟩ :=
    exists_gamma_product_cusp_expansion formHeight p r (3 * (p - 1) + 3 * m') hp1.le
  have hSKCases : s = 1 ∧ k = 2 ∨ s = 17 ∧ k = 10 := by
    rcases hT.2.2 with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  have hWeightMul : ((12 * (p * k) : ℕ) : ℤ) = ((12 * p : ℕ) : ℤ) * (k : ℤ) := by push_cast; ring
  have hWeightExpanded : 12 * (p * k) = r * 12 + 3 * m' * 4 + 12 * (p - 1) := by
    rcases hSKCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hWeightGrouped : 12 * (p * k) = r * 12 + (3 * (p - 1) + 3 * m') * 4 := by
    rcases hSKCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hWeightSplitP : ((12 * (p * k) : ℕ) : ℤ) =
      ((r : ℤ) * 12 + ((3 * m' : ℕ) : ℤ) * 4) + ((12 * (p - 1) : ℕ) : ℤ) := by
    rw [hWeightExpanded]; push_cast; ring
  have hWeightSplitQ : ((12 * (p * k) : ℕ) : ℤ) = (r : ℤ) * 12 + ((3 * (p - 1) + 3 * m' : ℕ) : ℤ) * 4 := by
    rw [hWeightGrouped]; push_cast; ring
  set lam : ℂ := (zetaRatio : ℂ) with hLamDef
  set constantC : ℂ := (scaledRatio : ℂ) with hLamEq6
  let Φ : ModularForm (Gamma p) ((12 * (p * k) : ℕ) : ℤ) :=
    ModularForm.mcast hWeightMul.symm (g₀.pow (12 * p)) +
      lam • ModularForm.mcast hWeightSplitP.symm (P.mul (eigenData a + eigenData b)) +
      (-(lam * constantC)) • ModularForm.mcast hWeightSplitQ.symm Q
  have hPhiDef4 : ⇑Φ = ⇑g₀ ^ (12 * p) + lam • (⇑P * (⇑(eigenData a) + ⇑(eigenData b))) +
      (-(lam * constantC)) • ⇑Q := by
    simp only [Int.natCast_mul, Nat.cast_ofNat, Int.natCast_add, _root_.neg_smul,
      FunLike.coe_add, ModularForm.coe_mcast, FunLike.coe_smul, ModularForm.coe_mul,
      FunLike.coe_neg, add_left_inj, Φ]
    exact ModularForm.coe_pow g₀ (12 * p)
  have hPhiSlash : ∀ γ : SL(2, ℤ), ⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ =
      (⇑g₀ ∣[(k : ℤ)] γ) ^ (12 * p) +
        lam • ((⇑P ∣[(r : ℤ) * 12 + ((3 * m' : ℕ) : ℤ) * 4] γ) *
          (⇑(eigenData (a ᵥ* (red γ).1)) + ⇑(eigenData (b ᵥ* (red γ).1)))) +
        (-(lam * constantC)) • (⇑Q ∣[(r : ℤ) * 12 + ((3 * (p - 1) + 3 * m' : ℕ) : ℤ) * 4] γ) := by
    intro γ
    have h1 : (⇑g₀ ^ (12 * p)) ∣[((12 * (p * k) : ℕ) : ℤ)] γ = (⇑g₀ ∣[(k : ℤ)] γ) ^ (12 * p) := by
      rw [hWeightMul]
      exact slash_pow_mul_weight _ _ _ _
    have h2 : (⇑P * (⇑(eigenData a) + ⇑(eigenData b))) ∣[((12 * (p * k) : ℕ) : ℤ)] γ =
        (⇑P ∣[(r : ℤ) * 12 + ((3 * m' : ℕ) : ℤ) * 4] γ) *
          (⇑(eigenData (a ᵥ* (red γ).1)) + ⇑(eigenData (b ᵥ* (red γ).1))) := by
      rw [hWeightSplitP, ModularForm.mul_slash_SL2, SlashAction.add_slash, hEigenAux a γ ha, hEigenAux b γ hb]
    have h3 : ⇑Q ∣[((12 * (p * k) : ℕ) : ℤ)] γ =
        ⇑Q ∣[(r : ℤ) * 12 + ((3 * (p - 1) + 3 * m' : ℕ) : ℤ) * 4] γ := by
      rw [hWeightSplitQ]
    rw [hPhiDef4, SlashAction.add_slash, SlashAction.add_slash, ModularForm.SL_smul_slash,
      ModularForm.SL_smul_slash, h1, h2, h3]
  have hper : ∀ u, AnalyticAt ℂ (cuspFunction p ⇑(eigenData u)) 0 := fun u =>
    ModularFormClass.analyticAt_cuspFunction_zero (eigenData u) (by exact_mod_cast hp0) (by simp)
  have hPhiExpansion : ∀ γ : SL(2, ℤ), qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ) =
      PowerSeries.mk (c' γ) ^ (12 * p) +
        lam • (PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X ^ (p * r) * coordPair) *
          (qExpansion p ⇑(eigenData (a ᵥ* (red γ).1)) + qExpansion p ⇑(eigenData (b ᵥ* (red γ).1)))) +
        (-(lam * constantC)) • PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X ^ (p * r) * RatCharSpace) := by
    intro γ
    obtain ⟨hCuspAnalytic, hCuspExpansion⟩ := hFormSpec γ
    obtain ⟨hPa, hPExpansionEq⟩ := hPExpansion γ
    obtain ⟨hQa, hQq⟩ := hQExpansion γ
    have hCuspPow := analytic_qExpansion_pow_succ p _ hCuspAnalytic (12 * p - 1)
    rw [show 12 * p - 1 + 1 = 12 * p by omega] at hCuspPow
    have hCuspAddAnalytic := analyticAt_cuspFunction_add (hper (a ᵥ* (red γ).1)) (hper (b ᵥ* (red γ).1))
    have hCuspMulAnalytic := analyticAt_cuspFunction_mul hPa hCuspAddAnalytic
    rw [hPhiSlash, qExpansion_add (analyticAt_cuspFunction_add hCuspPow.1
        (analyticAt_cuspFunction_smul _ hCuspMulAnalytic)) (analyticAt_cuspFunction_smul _ hQa),
      qExpansion_add hCuspPow.1 (analyticAt_cuspFunction_smul _ hCuspMulAnalytic), qExpansion_smul hCuspMulAnalytic,
      qExpansion_smul hQa, qExpansion_mul hPa hCuspAddAnalytic, qExpansion_add (hper _) (hper _), hCuspPow.2, hCuspExpansion,
      hPExpansionEq, hQq]
  let R : Subring ℂ := B.map L.subtype
  have hCoeMemR : ∀ u : L, u ∈ B → (u : ℂ) ∈ R := fun u hu => ⟨u, hu, rfl⟩
  have hSC : ∀ z ∈ R, PowerSeries.C z ∈ (PowerSeries.map R.subtype).range := by
    intro z hz
    refine (mem_power_series_map_range_iff R _).mpr fun m => ?_
    rw [PowerSeries.coeff_C]
    split_ifs
    exacts [hz, R.zero_mem]
  have hIntSeriesMemRange : ∀ T : PowerSeries ℤ,
      PowerSeries.map (Int.castRingHom ℂ) T ∈ (PowerSeries.map R.subtype).range := by
    intro T
    refine (mem_power_series_map_range_iff R _).mpr fun m => ?_
    rw [PowerSeries.coeff_map]
    simp
  have hCoeffSumEq : ∀ γ m, c' γ m = ((∑ z, zetaL ^ e z * coeffL (red γ) m z : L) : ℂ) := by
    intro γ m
    push_cast
    simp only [c', hCoeffLCoe]
    rfl
  have hCoeffMemR : ∀ γ m, c' γ m ∈ R := fun γ m => by
    rw [hCoeffSumEq]
    exact hCoeMemR _ (B.sum_mem fun z _ => B.mul_mem (hZetaPowMem _) (hCoeffLMem _ _ _))
  have hShearCoeffMemR : ∀ (u : Fin 2 → ZMod p) (i : ℕ), u ≠ 0 → (qExpansion p ⇑(eigenData u)).coeff i ∈ R := by
    intro u i hu
    have h := hCoeMemR (((p : L) ^ 12)⁻¹ * ⟨_, hCycMemL ⟨_, hEigenD u i hu⟩⟩)
      (B.mul_mem (hInvPPowMem 12) (hCycMemB ⟨_, hEigenD u i hu⟩))
    convert h using 1
    push_cast
    field_simp
  have hLamMemR : lam ∈ R := hCoeMemR _ hZetaRatioMem
  have hMixedThetaMemR : constantC ∈ R := hCoeMemR _ hRatMem3
  have hmem : ∀ γ : SL(2, ℤ), qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ) ∈
      (PowerSeries.map R.subtype).range := by
    intro γ
    rw [hPhiExpansion γ, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul]
    refine Subring.add_mem _ (Subring.add_mem _ (Subring.pow_mem _
      ((mem_power_series_map_range_iff R _).mpr fun m => by rw [PowerSeries.coeff_mk]; exact hCoeffMemR γ m) _)
      (Subring.mul_mem _ (hSC _ hLamMemR) (Subring.mul_mem _ (hIntSeriesMemRange _) (Subring.add_mem _
        ((mem_power_series_map_range_iff R _).mpr fun m => hShearCoeffMemR _ m (hVecMulNeZero _ a ha))
        ((mem_power_series_map_range_iff R _).mpr fun m => hShearCoeffMemR _ m (hVecMulNeZero _ b hb)))))) ?_
    exact Subring.mul_mem _ (hSC _ (R.neg_mem (R.mul_mem hLamMemR hMixedThetaMemR))) (hIntSeriesMemRange _)
  have hPhiCoeffLift : ∀ (γ : SL(2, ℤ)) (i : ℕ), ∃ u : L,
      (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff i = u ∧ v u ≤ 1 := by
    intro γ i
    obtain ⟨u, hu, hCoeEqCoeff⟩ := Subring.mem_map.mp ((mem_power_series_map_range_iff R _).mp (hmem γ) i)
    exact ⟨u, hCoeEqCoeff.symm, hu⟩
  have hCoeffVanish5 : ∀ γ, ∀ m < t, c' γ m = 0 := by
    intro γ m hm
    simp [c', hc3 (red γ) m _ hm]
  have hidx : 12 * p * t = p * r := by rw [hTEqQ, hrq]; ring
  have hPhiCoeff3 : ∀ γ : SL(2, ℤ),
      (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff (p * r) =
        ((gaussSum2 (red γ) ^ (12 * p) + zetaRatio * (constL (red γ) - scaledRatio) : L) : ℂ) ∧
      ∀ i < p * r, (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff i = 0 := by
    intro γ
    obtain ⟨hPowCoeffVanish, hPowLeadingCoeff⟩ := series_pow_leading_coeff (c' γ) t (12 * p) (hCoeffVanish5 γ)
    rw [hidx] at hPowCoeffVanish hPowLeadingCoeff
    have hConstLEq : ((constL (red γ) : L) : ℂ) = (qExpansion p ⇑(eigenData (a ᵥ* (red γ).1))).coeff 0 +
        (qExpansion p ⇑(eigenData (b ᵥ* (red γ).1))).coeff 0 := by
      rw [hEigenE _ (hVecMulNeZero _ a ha), hEigenE _ (hVecMulNeZero _ b hb)]
      simp only [constL]
      split_ifs <;> push_cast <;> simp
    have hPCoeffZero : coordPair.coeff 0 = 1 := by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hPProdNe]
    have hQCoeffZero : RatCharSpace.coeff 0 = 1 := by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hQBound]
    have hCoeffEqGaussSum : c' γ t = ((gaussSum2 (red γ) : L) : ℂ) := hCoeffSumEq γ t
    rw [hPhiExpansion γ]
    simp only [map_mul, map_pow, PowerSeries.map_X, mul_assoc]
    refine ⟨?_, fun i hi => ?_⟩
    · rw [map_add, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_smul, hPowCoeffVanish,
        PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl,
        ite_eq_left le_rfl,
        Nat.sub_self, coeff_zero_map_int_mul, PowerSeries.coeff_map, map_add, hPCoeffZero, hQCoeffZero, ← hConstLEq,
        hCoeffEqGaussSum]
      simp only [map_one, Int.cast_one, smul_eq_mul, one_mul, mul_one]
      rw [hLamDef, hLamEq6]
      push_cast
      ring
    · rw [map_add, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_smul, hPowLeadingCoeff i hi,
        PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hi),
        ite_eq_right (not_le.mpr hi)]
      ring
  have hExistsUnitCoeff : ∀ γ : SL(2, ℤ), ∃ (r' : ℕ) (u : L), v u = 1 ∧
      (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff r' = u ∧
      ∀ i < r', (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff i = 0 := fun γ =>
    ⟨p * r, _, hValGaussSumExpr (red γ), (hPhiCoeff3 γ).1, (hPhiCoeff3 γ).2⟩
  have hθ : etaTwist κ s τ =
      (fun y : Fin 3 → ZMod p => thetaComponent κ τ y * ModularForm.eta τ ^ s) := rfl
  have hf1 : f 1 τ = 0 := by
    refine Finset.sum_eq_zero fun z _ => ?_
    have h0 := congrFun hVanish85 z
    rw [Finset.sum_apply] at h0
    have h2 : red 1 = 1 := map_one _
    have : ∑ h ∈ S, tensorAction ρ (h * red 1) (etaTwist κ s τ) z = 0 := by
      simp only [h2, mul_one, hθ, tensorAction_mul_const]
      rw [← Finset.sum_mul, h0, Pi.zero_apply, zero_mul]
    rw [this, mul_zero]
  have hg0 : g₀ τ = 0 := by rw [hg₀]; exact hf1
  have hPhiJNeZero : φ j ≠ 0 := fun h => hNeZeroAux2 (by ext; simp [jL, h])
  have hMixedThetaMulE : constantC * ModularForm.E₄ τ ^ (3 * (p - 1)) =
      φ x * ModularForm.discriminant τ ^ (p - 1) := by
    have hs : constantC = φ x / φ j ^ (p - 1) := by simp [constantC, scaledRatio, xL, jL]
    rw [hs, pow_mul, ← hj, mul_pow]
    field_simp
  have hPhiZero6 : Φ τ = 0 := by
    have h := congrFun hPhiDef4 τ
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul] at h
    rw [h, hg0, hPMatEq, hQMatEq, hExponent a τ ha, hExponent b τ hb, zero_pow (by positivity), pow_add]
    linear_combination
      (-lam * ModularForm.discriminant τ ^ r * ModularForm.E₄ τ ^ (3 * m')) * hMixedThetaMulE +
        (-lam * ModularForm.discriminant τ ^ r * ModularForm.E₄ τ ^ (3 * m') *
          ModularForm.discriminant τ ^ (p - 1)) * hx
  have hΔ : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  set μ : ℂ := (ModularForm.discriminant τ)⁻¹ ^ ((12 : ℕ) : ℂ)⁻¹ with hμ
  have hMuPowTwelve : μ ^ 12 = (ModularForm.discriminant τ)⁻¹ := Complex.cpow_nat_inv_pow _ (by norm_num)
  have hμ0 : μ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hMuPowTwelve
    exact (inv_ne_zero hΔ) hMuPowTwelve.symm
  have hjc : (jL : ℂ) = μ ^ 12 * ModularForm.E₄ τ ^ 3 := by
    rw [hMuPowTwelve, ← hj]
    change φ j = _
    field_simp
  have hDL : ((1 : L) : ℂ) = μ ^ 12 * ModularForm.discriminant τ := by
    rw [hMuPowTwelve, inv_mul_cancel₀ hΔ]
    simp
  exact (hInt p (p * k) Φ L v τ μ jL 1 hp1.le hV hμ0 hjc hDL hPhiCoeffLift).2
    (by rw [AbsoluteValue.map_one]; exact hOneLtValJ) hExistsUnitCoeff hPhiZero6

end ArithmeticResults
