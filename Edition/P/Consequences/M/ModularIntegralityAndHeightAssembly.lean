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
  intro hMod hInt hEigen4 hComp9 formHeight2 extension7 hUnitAux3 hFirstStep p n s k _ κ ρ S J a b c F _ _ φ j x y τ w hp hT
    hκ hρ hc ha hb haJ hNotMem2 hlead hj hx hy hUpperEstimate hAux3 hxw hyw hZeroTerm
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp0 : 0 < p := by omega
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
  set M : ℕ := p ^ 8 with hM
  have hMBound : M ≠ 0 := by positivity
  obtain ⟨L, v, hWitness, hInjective5, hPowLt, hint, hVal2⟩ := extension7 F φ w M (Nat.one_le_iff_ne_zero.mpr hMBound)
  set ζ : ℂ := Complex.exp (2 * π * Complex.I / M) with hζ
  have hZetaPrim2 : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp M hMBound
  have hLAux9 : ζ ∈ L := hPowLt ζ hZetaPrim2.pow_eq_one
  set zeta2 : L := ⟨ζ, hLAux9⟩
  have hZetaPrimSub : IsPrimitiveRoot zeta2 M := IsPrimitiveRoot.coe_submonoidClass_iff.mp hZetaPrim2
  have hValZeta : v zeta2 = 1 := absValue_eq_one_of_pow_eq_one v hMBound hZetaPrimSub.pow_eq_one
  have hZetaNe : zeta2 ≠ 0 := hZetaPrimSub.ne_zero hMBound
  have hvp : v (p : L) = 1 := (hVal2 (p : F) (p : L) (by simp)).2 hAux3
  have hvAux5 : v (M : L) = 1 := by simp [hM, hvp]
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
  set B := unitBallSubring2 v hWitness with hB
  have hPInvMem : ∀ i : ℕ, ((p : L) ^ i)⁻¹ ∈ B := fun i => by
    change v _ ≤ 1
    rw [map_inv₀, map_pow, hvp, one_pow, inv_one]
  have hCycMemB : ∀ b : cyclotomicIntegers p, (⟨b, hCycMemL b⟩ : L) ∈ B := fun b => hint _ (hCycIntegral b)
  have hZetaPowMem : ∀ i : ℕ, zeta2 ^ i ∈ B := fun i => by
    change v _ ≤ 1
    rw [map_pow, hValZeta, one_pow]
  obtain ⟨K, _, χ, hχ⟩ := hFirstStep p L v hWitness hCycMemL hint
  have hChiNe : χ (p : cyclotomicIntegers p) ≠ 0 := by
    intro h
    rw [hχ (p : cyclotomicIntegers p) (p : L) (by simp), hvp] at h
    exact lt_irrefl _ h
  choose hcLe2 hc1 hcBound3 hc3 hcFour using fun γ : SL(2, ZMod p) => hComp9 p n s k κ ρ S γ hMod hp hT hκ hρ
  set t : ℕ := (n + p * s) / 24 with ht
  let c1_2 : SL(2, ZMod p) → ℕ → (Fin 3 → ZMod p) → L := fun γ m z =>
    ((p : L) ^ 6)⁻¹ * ⟨(p : ℂ) ^ 6 * hcLe2 γ m z, hCycMemL ⟨_, hcBound3 γ m z⟩⟩
  have hcLarge : ∀ γ m z, ((c1_2 γ m z : L) : ℂ) = hcLe2 γ m z := by
    intro γ m z
    simp only [c1_2]
    push_cast
    field_simp
  have hTermMem2 : ∀ γ m z, c1_2 γ m z ∈ B := fun γ m z => B.mul_mem (hPInvMem 6) (hCycMemB ⟨_, hcBound3 γ m z⟩)
  let goodSet3 := {γ : SL(2, ZMod p) // ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) 1 0 ≠ 0}
  have hUnitTerm2 : ∀ i : goodSet3, ∃ z, v (c1_2 i.1 t z) = 1 := by
    intro i
    obtain ⟨z, hz⟩ := hlead i.1 i.2 K χ (fun z => ⟨(p : ℂ) ^ 6 * hcLe2 i.1 t z, hcBound3 i.1 t z⟩) hChiNe
      (fun z => by
        change (p : ℂ) ^ 6 * hcLe2 i.1 t z = _
        rw [hcFour i.1 z])
    refine ⟨z, ?_⟩
    have h1 : v ⟨(p : ℂ) ^ 6 * hcLe2 i.1 t z, hCycMemL ⟨_, hcBound3 i.1 t z⟩⟩ = 1 :=
      le_antisymm (hint _ (hCycIntegral ⟨_, hcBound3 i.1 t z⟩)) (not_lt.mp fun h => hz ((hχ _ _ rfl).mpr h))
    simp only [c1_2, map_mul, map_inv₀, map_pow, hvp, one_pow, inv_one, one_mul, h1]
  have hCardSL : Fintype.card SL(2, ZMod p) ≤ p ^ 4 := by
    calc Fintype.card SL(2, ZMod p) ≤ Fintype.card (Fin 2 → Fin 2 → ZMod p) :=
          Fintype.card_le_of_injective (fun g : SL(2, ZMod p) => (g : Fin 2 → Fin 2 → ZMod p))
            Subtype.val_injective
      _ = p ^ 4 := by simp [ZMod.card]; ring
  have hOneLeCard2 : Fintype.card goodSet3 * Fintype.card (Fin 3 → ZMod p) < M := by
    have h2 : Fintype.card (Fin 3 → ZMod p) = p ^ 3 := by simp [ZMod.card]
    calc _ ≤ p ^ 4 * p ^ 3 := by
          rw [h2]; exact Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans hCardSL)
      _ < p ^ 8 := by rw [← pow_add]; exact Nat.pow_lt_pow_right hp1 (by norm_num)
  obtain ⟨e, he⟩ := hUnitAux3 L v goodSet3 (Fin 3 → ZMod p) (fun i z => c1_2 i.1 t z) M zeta2 hWitness hZetaPrimSub hvAux5
    hOneLeCard2 (fun i z => hTermMem2 i.1 t z) hUnitTerm2
  let gaussSum2 : SL(2, ZMod p) → L := fun γ => ∑ z, zeta2 ^ e z * c1_2 γ t z
  have hGaussMem : ∀ γ, gaussSum2 γ ∈ B := fun γ =>
    B.sum_mem fun z _ => B.mul_mem (hZetaPowMem _) (hTermMem2 γ t z)
  obtain ⟨q, hq⟩ : 24 ∣ n + p * s := by
    rcases hT with ⟨hn, hAuxBound, ⟨h3, rfl, rfl⟩ | ⟨h3, rfl, rfl⟩⟩ <;> omega
  have hCeilLtSize : t = q := by rw [ht, hq]; omega
  set r : ℕ := (n + p * s) / 2 with hr
  have hrq : r = 12 * q := by rw [hr, hq]; omega
  have hnLeNineteen : n ≤ 19 := by rcases hT.1 with h | h | h | h <;> omega
  set m' : ℕ := (p - n) / 2 + 1 with hm'
  let hxPowPos : L := ⟨φ x, hInjective5 x⟩
  let isAction_right : L := ⟨φ j, hInjective5 j⟩
  have hvAux4 : 1 < v isAction_right := (hVal2 j isAction_right rfl).1 hUpperEstimate
  have hNeZeroAux2 : isAction_right ≠ 0 := fun h => by rw [h, map_zero] at hvAux4; linarith
  have hvx : v hxPowPos < 1 := by
    by_cases hx0 : x = 0
    · have : hxPowPos = 0 := by ext; simp [hxPowPos, hx0]
      rw [this, map_zero];      norm_num
    · have hinv : 1 < w.valuation F x⁻¹ := by
        rw [map_inv₀]
        exact (one_lt_inv₀ ((Valuation.pos_iff _).mpr hx0)).mpr hxw
      have h1 := (hVal2 x⁻¹ hxPowPos⁻¹ (by simp [hxPowPos])).1 hinv
      have hXPowNe : hxPowPos ≠ 0 := fun h => by rw [h, _root_.inv_zero, map_zero] at h1; linarith
      rw [map_inv₀] at h1
      exact (one_lt_inv₀ (v.pos hXPowNe)).mp h1
  let hf3 : L := hxPowPos / isAction_right ^ (p - 1)
  have hvs : v hf3 < 1 := by
    have h1 : 1 ≤ v isAction_right ^ (p - 1) := one_le_pow₀ hvAux4.le
    calc v hf3 = v hxPowPos / v isAction_right ^ (p - 1) := by simp [hf3, map_div₀, map_pow]
      _ ≤ v hxPowPos := div_le_self (v.nonneg _) h1
      _ < 1 := hvx
  have hRatMem3 : hf3 ∈ B := hvs.le
  let constL : SL(2, ZMod p) → L := fun γ =>
    (if (a ᵥ* γ.1) 0 = 0 then ((p : L) ^ 12)⁻¹ else 0) +
      (if (b ᵥ* γ.1) 0 = 0 then ((p : L) ^ 12)⁻¹ else 0)
  have hConstMem3 : ∀ γ, constL γ ∈ B := fun γ =>
    B.add_mem (by split_ifs; exacts [hPInvMem 12, B.zero_mem])
      (by split_ifs; exacts [hPInvMem 12, B.zero_mem])
  have hVecMulNe : ∀ (γ : SL(2, ZMod p)) (u : Fin 2 → ZMod p), u ≠ 0 → u ᵥ* γ.1 ≠ 0 := by
    intro γ u hu h
    apply hu
    have hγ : γ.1 * (γ⁻¹ : SL(2, ZMod p)).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have : (u ᵥ* γ.1) ᵥ* (γ⁻¹ : SL(2, ZMod p)).1 = 0 ᵥ* (γ⁻¹ : SL(2, ZMod p)).1 := by rw [h]
    rwa [Matrix.vecMul_vecMul, hγ, Matrix.vecMul_one, Matrix.zero_vecMul] at this
  have hBadCard : ∀ γ : SL(2, ZMod p), ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) 1 0 = 0 →
      constL γ = ((p : L) ^ 12)⁻¹ := by
    intro γ hAux2
    have hγ : γ.1 * (γ⁻¹ : SL(2, ZMod p)).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have hγ' : (γ⁻¹ : SL(2, ZMod p)).1 * γ.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    have hEigen5 : ∀ (u : Fin 2 → ZMod p) (d : ZMod p), u ᵥ* J = d • u →
        (u ᵥ* γ.1) ᵥ* ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) = d • (u ᵥ* γ.1) := by
      intro u d hu
      rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hγ, Matrix.one_mul,
        ← Matrix.vecMul_vecMul, hu, Matrix.smul_vecMul]
    have hNonzero := hVecMulNe γ
    obtain ⟨h1, h2⟩ := opposite_eigenvectors_first_coords (by omega) _ (a ᵥ* γ.1) (b ᵥ* γ.1) c hc (hNonzero a ha)
      (hNonzero b hb) (hEigen5 a c haJ) (hEigen5 b (-c) hNotMem2)
    rcases h2 hAux2 with h | h
    · have h' : ¬ (b ᵥ* γ.1) 0 = 0 := fun h' => h1 ⟨h, h'⟩
      simp [constL, h, h']
    · have h' : ¬ (a ᵥ* γ.1) 0 = 0 := fun h' => h1 ⟨h', h⟩
      simp [constL, h, h']
  let pairVec : SL(2, ZMod p) → Fin 2 → L := fun γ => ![gaussSum2 γ ^ (12 * p), constL γ - hf3]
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
      change v (constL γ - hf3) = 1
      have hValPInv : v ((p : L) ^ 12)⁻¹ = 1 := by rw [map_inv₀, map_pow, hvp, one_pow, inv_one]
      rw [hBadCard γ (not_not.mp hg), absValue_sub_eq_of_lt v hWitness (by rw [hValPInv]; exact hvs), hValPInv]
  have hCardSum2 : Fintype.card SL(2, ZMod p) * Fintype.card (Fin 2) < M := by
    calc _ ≤ p ^ 4 * 2 := by rw [Fintype.card_fin]; exact Nat.mul_le_mul_right _ hCardSL
      _ < p ^ 4 * p ^ 4 := Nat.mul_lt_mul_of_pos_left (by
          calc 2 < p := by omega
            _ ≤ p ^ 4 := Nat.le_self_pow (by norm_num) p) (by positivity)
      _ ≤ p ^ 8 := by rw [← pow_add]
  obtain ⟨f2, hf2⟩ := hUnitAux3 L v SL(2, ZMod p) (Fin 2) pairVec M zeta2 hWitness hZetaPrimSub hvAux5 hCardSum2 hPairLe2 hPairEq7
  let zetaRatio : L := zeta2 ^ f2 1 * (zeta2 ^ f2 0)⁻¹
  have hZetaRatioMem : zetaRatio ∈ B := B.mul_mem (hZetaPowMem _) (by
    change v _ ≤ 1
    rw [map_inv₀, map_pow, hValZeta, one_pow, inv_one])
  have hLamBound : ∀ γ, v (gaussSum2 γ ^ (12 * p) + zetaRatio * (constL γ - hf3)) = 1 := by
    intro γ
    have h := hf2 γ
    rw [Fin.sum_univ_two] at h
    have heq : gaussSum2 γ ^ (12 * p) + zetaRatio * (constL γ - hf3) =
        (zeta2 ^ f2 0)⁻¹ * (zeta2 ^ f2 0 * pairVec γ 0 + zeta2 ^ f2 1 * pairVec γ 1) := by
      simp only [pairVec, zetaRatio, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
    rw [heq, map_mul, h, mul_one, map_inv₀, map_pow, hValZeta, one_pow, inv_one]
  let red : SL(2, ℤ) → SL(2, ZMod p) := fun γ =>
    SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ
  let f : SL(2, ℤ) → ℍ → ℂ := fun γ τ =>
    ∑ z, ζ ^ e z * ∑ h ∈ S, tensorAction ρ (h * red γ) (etaTwist κ s τ) z
  let c' : SL(2, ℤ) → ℕ → ℂ := fun γ m => ∑ z, ζ ^ e z * hcLe2 (red γ) m z
  have hsum : ∀ γ (τ : ℍ), HasSum (fun m => c' γ m * Function.Periodic.qParam p τ ^ m)
      (f γ τ) := by
    intro γ τ
    have := hasSum_sum (s := Finset.univ) fun z _ => (hc1 (red γ) τ z).mul_left (ζ ^ e z)
    convert this using 1
    funext m
    simp only [c', Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => by ring
  have hSlash2 : ∀ γ δ : SL(2, ℤ), f γ ∣[(k : ℤ)] δ = f (γ * δ) := by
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
  have hInvariant15 : ∀ γ ∈ CongruenceSubgroup.Gamma p, f γ = f 1 := by
    intro γ hγ
    have h1 : red γ = 1 := CongruenceSubgroup.Gamma_mem'.mp hγ
    have h2 : red 1 = 1 := map_one _
    simp only [f, h1, h2]
  obtain ⟨g₀, hg₀, hDetNotMem⟩ := formHeight2 p (k : ℤ) f c' hp1.le hsum hSlash2 hInvariant15
  obtain ⟨hEq6, hExponent, hEigenAux, hEigenD, hEigenE⟩ := hEigen4 p (by omega)
  obtain ⟨P, coordPair, hMatEq, hProdNe, hProdExpansion⟩ := exists_gamma_product_cusp_expansion formHeight2 p r (3 * m') hp1.le
  obtain ⟨Q, RatCharSpace, hGeneralAux3, hQBound18, hQSpec24⟩ :=
    exists_gamma_product_cusp_expansion formHeight2 p r (3 * (p - 1) + 3 * m') hp1.le
  have hSKCases : s = 1 ∧ k = 2 ∨ s = 17 ∧ k = 10 := by
    rcases hT.2.2 with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  have hGAuxiliary2 : ((12 * (p * k) : ℕ) : ℤ) = ((12 * p : ℕ) : ℤ) * (k : ℤ) := by push_cast; ring
  have hWeightExpanded : 12 * (p * k) = r * 12 + 3 * m' * 4 + 12 * (p - 1) := by
    rcases hSKCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hWeightGrouped : 12 * (p * k) = r * 12 + (3 * (p - 1) + 3 * m') * 4 := by
    rcases hSKCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hWP : ((12 * (p * k) : ℕ) : ℤ) =
      ((r : ℤ) * 12 + ((3 * m' : ℕ) : ℤ) * 4) + ((12 * (p - 1) : ℕ) : ℤ) := by
    rw [hWeightExpanded]; push_cast; ring
  have hW3 : ((12 * (p * k) : ℕ) : ℤ) = (r : ℤ) * 12 + ((3 * (p - 1) + 3 * m' : ℕ) : ℤ) * 4 := by
    rw [hWeightGrouped]; push_cast; ring
  set lam : ℂ := (zetaRatio : ℂ) with hLamDef
  set hScaleBound11 : ℂ := (hf3 : ℂ) with hLamEq6
  let Φ : ModularForm (Gamma p) ((12 * (p * k) : ℕ) : ℤ) :=
    ModularForm.mcast hGAuxiliary2.symm (g₀.pow (12 * p)) +
      lam • ModularForm.mcast hWP.symm (P.mul (hEq6 a + hEq6 b)) +
      (-(lam * hScaleBound11)) • ModularForm.mcast hW3.symm Q
  have hPhiDef4 : ⇑Φ = ⇑g₀ ^ (12 * p) + lam • (⇑P * (⇑(hEq6 a) + ⇑(hEq6 b))) +
      (-(lam * hScaleBound11)) • ⇑Q := by
    simp only [Int.natCast_mul, Nat.cast_ofNat, Int.natCast_add, _root_.neg_smul,
      FunLike.coe_add, ModularForm.coe_mcast, FunLike.coe_smul, ModularForm.coe_mul,
      FunLike.coe_neg, add_left_inj, Φ]
    exact ModularForm.coe_pow g₀ (12 * p)
  have hPhiSlash : ∀ γ : SL(2, ℤ), ⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ =
      (⇑g₀ ∣[(k : ℤ)] γ) ^ (12 * p) +
        lam • ((⇑P ∣[(r : ℤ) * 12 + ((3 * m' : ℕ) : ℤ) * 4] γ) *
          (⇑(hEq6 (a ᵥ* (red γ).1)) + ⇑(hEq6 (b ᵥ* (red γ).1)))) +
        (-(lam * hScaleBound11)) • (⇑Q ∣[(r : ℤ) * 12 + ((3 * (p - 1) + 3 * m' : ℕ) : ℤ) * 4] γ) := by
    intro γ
    have h1 : (⇑g₀ ^ (12 * p)) ∣[((12 * (p * k) : ℕ) : ℤ)] γ = (⇑g₀ ∣[(k : ℤ)] γ) ^ (12 * p) := by
      rw [hGAuxiliary2]
      exact slash_pow_mul_weight _ _ _ _
    have h2 : (⇑P * (⇑(hEq6 a) + ⇑(hEq6 b))) ∣[((12 * (p * k) : ℕ) : ℤ)] γ =
        (⇑P ∣[(r : ℤ) * 12 + ((3 * m' : ℕ) : ℤ) * 4] γ) *
          (⇑(hEq6 (a ᵥ* (red γ).1)) + ⇑(hEq6 (b ᵥ* (red γ).1))) := by
      rw [hWP, ModularForm.mul_slash_SL2, SlashAction.add_slash, hEigenAux a γ ha, hEigenAux b γ hb]
    have h3 : ⇑Q ∣[((12 * (p * k) : ℕ) : ℤ)] γ =
        ⇑Q ∣[(r : ℤ) * 12 + ((3 * (p - 1) + 3 * m' : ℕ) : ℤ) * 4] γ := by
      rw [hW3]
    rw [hPhiDef4, SlashAction.add_slash, SlashAction.add_slash, ModularForm.SL_smul_slash,
      ModularForm.SL_smul_slash, h1, h2, h3]
  have hper : ∀ u, AnalyticAt ℂ (cuspFunction p ⇑(hEq6 u)) 0 := fun u =>
    ModularFormClass.analyticAt_cuspFunction_zero (hEq6 u) (by exact_mod_cast hp0) (by simp)
  have hQAux16 : ∀ γ : SL(2, ℤ), qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ) =
      PowerSeries.mk (c' γ) ^ (12 * p) +
        lam • (PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X ^ (p * r) * coordPair) *
          (qExpansion p ⇑(hEq6 (a ᵥ* (red γ).1)) + qExpansion p ⇑(hEq6 (b ᵥ* (red γ).1)))) +
        (-(lam * hScaleBound11)) • PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X ^ (p * r) * RatCharSpace) := by
    intro γ
    obtain ⟨hAux7, hQParam⟩ := hDetNotMem γ
    obtain ⟨hPa, hPrimeBound⟩ := hProdExpansion γ
    obtain ⟨hQa, hQq⟩ := hQSpec24 γ
    have hPowBound8 := analytic_qExpansion_pow_succ p _ hAux7 (12 * p - 1)
    rw [show 12 * p - 1 + 1 = 12 * p by omega] at hPowBound8
    have hEtale := analyticAt_cuspFunction_add (hper (a ᵥ* (red γ).1)) (hper (b ᵥ* (red γ).1))
    have hDetermined2 := analyticAt_cuspFunction_mul hPa hEtale
    rw [hPhiSlash, qExpansion_add (analyticAt_cuspFunction_add hPowBound8.1
        (analyticAt_cuspFunction_smul _ hDetermined2)) (analyticAt_cuspFunction_smul _ hQa),
      qExpansion_add hPowBound8.1 (analyticAt_cuspFunction_smul _ hDetermined2), qExpansion_smul hDetermined2,
      qExpansion_smul hQa, qExpansion_mul hPa hEtale, qExpansion_add (hper _) (hper _), hPowBound8.2, hQParam,
      hPrimeBound, hQq]
  let R : Subring ℂ := B.map L.subtype
  have hSizeAux : ∀ u : L, u ∈ B → (u : ℂ) ∈ R := fun u hu => ⟨u, hu, rfl⟩
  have hSC : ∀ z ∈ R, PowerSeries.C z ∈ (PowerSeries.map R.subtype).range := by
    intro z hz
    refine (mem_power_series_map_range_iff R _).mpr fun m => ?_
    rw [PowerSeries.coeff_C]
    split_ifs
    exacts [hz, R.zero_mem]
  have hSetSpec5 : ∀ T : PowerSeries ℤ,
      PowerSeries.map (Int.castRingHom ℂ) T ∈ (PowerSeries.map R.subtype).range := by
    intro T
    refine (mem_power_series_map_range_iff R _).mpr fun m => ?_
    rw [PowerSeries.coeff_map]
    simp
  have hcPrime4 : ∀ γ m, c' γ m = ((∑ z, zeta2 ^ e z * c1_2 (red γ) m z : L) : ℂ) := by
    intro γ m
    push_cast
    simp only [c', hcLarge]
    rfl
  have hCondition2 : ∀ γ m, c' γ m ∈ R := fun γ m => by
    rw [hcPrime4]
    exact hSizeAux _ (B.sum_mem fun z _ => B.mul_mem (hZetaPowMem _) (hTermMem2 _ _ _))
  have hCoeffMem2 : ∀ (u : Fin 2 → ZMod p) (i : ℕ), u ≠ 0 → (qExpansion p ⇑(hEq6 u)).coeff i ∈ R := by
    intro u i hu
    have h := hSizeAux (((p : L) ^ 12)⁻¹ * ⟨_, hCycMemL ⟨_, hEigenD u i hu⟩⟩)
      (B.mul_mem (hPInvMem 12) (hCycMemB ⟨_, hEigenD u i hu⟩))
    convert h using 1
    push_cast
    field_simp
  have hLam2 : lam ∈ R := hSizeAux _ hZetaRatioMem
  have hsAux2 : hScaleBound11 ∈ R := hSizeAux _ hRatMem3
  have hmem : ∀ γ : SL(2, ℤ), qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ) ∈
      (PowerSeries.map R.subtype).range := by
    intro γ
    rw [hQAux16 γ, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul]
    refine Subring.add_mem _ (Subring.add_mem _ (Subring.pow_mem _
      ((mem_power_series_map_range_iff R _).mpr fun m => by rw [PowerSeries.coeff_mk]; exact hCondition2 γ m) _)
      (Subring.mul_mem _ (hSC _ hLam2) (Subring.mul_mem _ (hSetSpec5 _) (Subring.add_mem _
        ((mem_power_series_map_range_iff R _).mpr fun m => hCoeffMem2 _ m (hVecMulNe _ a ha))
        ((mem_power_series_map_range_iff R _).mpr fun m => hCoeffMem2 _ m (hVecMulNe _ b hb)))))) ?_
    exact Subring.mul_mem _ (hSC _ (R.neg_mem (R.mul_mem hLam2 hsAux2))) (hSetSpec5 _)
  have hCoeffBound : ∀ (γ : SL(2, ℤ)) (i : ℕ), ∃ u : L,
      (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff i = u ∧ v u ≤ 1 := by
    intro γ i
    obtain ⟨u, hu, huAux2⟩ := Subring.mem_map.mp ((mem_power_series_map_range_iff R _).mp (hmem γ) i)
    exact ⟨u, huAux2.symm, hu⟩
  have hCoeffVanish5 : ∀ γ, ∀ m < t, c' γ m = 0 := by
    intro γ m hm
    simp [c', hc3 (red γ) m _ hm]
  have hidx : 12 * p * t = p * r := by rw [hCeilLtSize, hrq]; ring
  have hPhiCoeff3 : ∀ γ : SL(2, ℤ),
      (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff (p * r) =
        ((gaussSum2 (red γ) ^ (12 * p) + zetaRatio * (constL (red γ) - hf3) : L) : ℂ) ∧
      ∀ i < p * r, (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff i = 0 := by
    intro γ
    obtain ⟨h6, hLow4⟩ := series_pow_leading_coeff (c' γ) t (12 * p) (hCoeffVanish5 γ)
    rw [hidx] at h6 hLow4
    have hConstLEq : ((constL (red γ) : L) : ℂ) = (qExpansion p ⇑(hEq6 (a ᵥ* (red γ).1))).coeff 0 +
        (qExpansion p ⇑(hEq6 (b ᵥ* (red γ).1))).coeff 0 := by
      rw [hEigenE _ (hVecMulNe _ a ha), hEigenE _ (hVecMulNe _ b hb)]
      simp only [constL]
      split_ifs <;> push_cast <;> simp
    have hPCoeffZero : coordPair.coeff 0 = 1 := by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hProdNe]
    have hQCoeffZero : RatCharSpace.coeff 0 = 1 := by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hQBound18]
    have hCoeffEq6 : c' γ t = ((gaussSum2 (red γ) : L) : ℂ) := hcPrime4 γ t
    rw [hQAux16 γ]
    simp only [map_mul, map_pow, PowerSeries.map_X, mul_assoc]
    refine ⟨?_, fun i hi => ?_⟩
    · rw [map_add, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_smul, h6,
        PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl,
        ite_eq_left le_rfl,
        Nat.sub_self, coeff_zero_map_int_mul, PowerSeries.coeff_map, map_add, hPCoeffZero, hQCoeffZero, ← hConstLEq,
        hCoeffEq6]
      simp only [map_one, Int.cast_one, smul_eq_mul, one_mul, mul_one]
      rw [hLamDef, hLamEq6]
      push_cast
      ring
    · rw [map_add, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_smul, hLow4 i hi,
        PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hi),
        ite_eq_right (not_le.mpr hi)]
      ring
  have hExistsUnitCoeff : ∀ γ : SL(2, ℤ), ∃ (r' : ℕ) (u : L), v u = 1 ∧
      (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff r' = u ∧
      ∀ i < r', (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff i = 0 := fun γ =>
    ⟨p * r, _, hLamBound (red γ), (hPhiCoeff3 γ).1, (hPhiCoeff3 γ).2⟩
  have hθ : etaTwist κ s τ =
      (fun y : Fin 3 → ZMod p => thetaComponent κ τ y * ModularForm.eta τ ^ s) := rfl
  have hf1 : f 1 τ = 0 := by
    refine Finset.sum_eq_zero fun z _ => ?_
    have h0 := congrFun hZeroTerm z
    rw [Finset.sum_apply] at h0
    have h2 : red 1 = 1 := map_one _
    have : ∑ h ∈ S, tensorAction ρ (h * red 1) (etaTwist κ s τ) z = 0 := by
      simp only [h2, mul_one, hθ, tensorAction_mul_const]
      rw [← Finset.sum_mul, h0, Pi.zero_apply, zero_mul]
    rw [this, mul_zero]
  have hg0 : g₀ τ = 0 := by rw [hg₀]; exact hf1
  have hJRelation2 : φ j ≠ 0 := fun h => hNeZeroAux2 (by ext; simp [isAction_right, h])
  have hAux : hScaleBound11 * ModularForm.E₄ τ ^ (3 * (p - 1)) =
      φ x * ModularForm.discriminant τ ^ (p - 1) := by
    have hs : hScaleBound11 = φ x / φ j ^ (p - 1) := by simp [hScaleBound11, hf3, hxPowPos, isAction_right]
    rw [hs, pow_mul, ← hj, mul_pow]
    field_simp
  have hPhiZero6 : Φ τ = 0 := by
    have h := congrFun hPhiDef4 τ
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul] at h
    rw [h, hg0, hMatEq, hGeneralAux3, hExponent a τ ha, hExponent b τ hb, zero_pow (by positivity), pow_add]
    linear_combination
      (-lam * ModularForm.discriminant τ ^ r * ModularForm.E₄ τ ^ (3 * m')) * hAux +
        (-lam * ModularForm.discriminant τ ^ r * ModularForm.E₄ τ ^ (3 * m') *
          ModularForm.discriminant τ ^ (p - 1)) * hx
  have hΔ : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  set μ : ℂ := (ModularForm.discriminant τ)⁻¹ ^ ((12 : ℕ) : ℂ)⁻¹ with hμ
  have hMuPowTwelve : μ ^ 12 = (ModularForm.discriminant τ)⁻¹ := Complex.cpow_nat_inv_pow _ (by norm_num)
  have hμ0 : μ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hMuPowTwelve
    exact (inv_ne_zero hΔ) hMuPowTwelve.symm
  have hjc : (isAction_right : ℂ) = μ ^ 12 * ModularForm.E₄ τ ^ 3 := by
    rw [hMuPowTwelve, ← hj]
    change φ j = _
    field_simp
  have hDL : ((1 : L) : ℂ) = μ ^ 12 * ModularForm.discriminant τ := by
    rw [hMuPowTwelve, inv_mul_cancel₀ hΔ]
    simp
  exact (hInt p (p * k) Φ L v τ μ isAction_right 1 hp1.le hWitness hμ0 hjc hDL hCoeffBound).2
    (by rw [AbsoluteValue.map_one]; exact hvAux4) hExistsUnitCoeff hPhiZero6

end ArithmeticResults
