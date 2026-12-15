/- Reading edition
Characterizes γ with ±γ in Γ1(M) as exactly those leaving a weight‑4 Eisenstein sum over
vectors with first entry ±1 mod M invariant, by comparing cusp limit values against 2.
-/

module
public import P.Consequences.M.ModularTranslateAndPeriodClassBounds

@[expose] public section

namespace ArithmeticResults

open StatementData Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace GammaOneEisensteinCharacterization

open EisensteinSeries Filter Topology Matrix

abbrev PlusMinusOneVectors (M : ℕ) : Type :=
  {v : Fin 2 → ℤ // v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]}

theorem modEq_one_or_neg_iff_zmod (M : ℕ) (x : ℤ) :
    (x ≡ 1 [ZMOD M] ∨ x ≡ -1 [ZMOD M]) ↔ ((x : ZMod M) = 1 ∨ (x : ZMod M) = -1) := by
  simp [← ZMod.intCast_eq_intCast_iff]

theorem slash_eisenstein_eq_tsum (M : ℕ) (σ : SL(2, ℤ)) (τ : ℍ) :
    (restrictedEisensteinSeries M ∣[(4 : ℤ)] σ) τ = ∑' v : PlusMinusOneVectors M, eisSummand 4 (v.1 ᵥ* σ) τ := by
  rw [ModularForm.SL_slash_apply, restrictedEisensteinSeries, ← tsum_mul_right]
  congr 1
  ext v
  have h := zpow_ne_zero (4 : ℤ) (denom_ne_zero σ τ)
  rw [eisSummand_SL2_apply, mul_comm _ (eisSummand 4 _ τ), mul_assoc, ← zpow_add₀ (denom_ne_zero σ τ)]
  simp

def imaginaryPoint (n : ℕ) : ℍ :=
  UpperHalfPlane.mk (((n : ℂ) + 1) * Complex.I) (by simp; positivity)

theorem norm_eisSummand_four (w : Fin 2 → ℤ) (τ : ℍ) :
    ‖eisSummand 4 w τ‖ = (Complex.normSq ((w 0 : ℂ) * τ + w 1) ^ 2)⁻¹ := by
  rw [eisSummand, norm_zpow, Complex.normSq_eq_norm_sq, _root_.zpow_neg]
  congr 1
  norm_cast
  ring

theorem normSq_at_imaginaryPoint (w : Fin 2 → ℤ) (n : ℕ) :
    Complex.normSq ((w 0 : ℂ) * imaginaryPoint n + w 1) = (w 1 : ℝ) ^ 2 + ((w 0 : ℝ) * (n + 1)) ^ 2 := by
  simp [imaginaryPoint, Complex.normSq_apply]
  ring

theorem norm_eisSummand_antitone (w : Fin 2 → ℤ) (n : ℕ) :
    ‖eisSummand 4 w (imaginaryPoint n)‖ ≤ ‖eisSummand 4 w (imaginaryPoint 0)‖ := by
  rw [norm_eisSummand_four, norm_eisSummand_four, normSq_at_imaginaryPoint, normSq_at_imaginaryPoint]
  simp only [Nat.cast_zero, zero_add, mul_one]
  by_cases h : w = 0
  · simp [h]
  have hw : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
    by_contra! hw
    exact h (funext fun i => by fin_cases i <;> simp [hw.1, hw.2])
  have hpos : 0 < (w 1 : ℝ) ^ 2 + (w 0 : ℝ) ^ 2 := by
    rcases hw with hw | hw
    · have : (0 : ℝ) < (w 0 : ℝ) ^ 2 := by positivity
      nlinarith [sq_nonneg (w 1 : ℝ)]
    · have : (0 : ℝ) < (w 1 : ℝ) ^ 2 := by positivity
      nlinarith [sq_nonneg (w 0 : ℝ)]
  apply inv_anti₀ (by positivity)
  apply pow_le_pow_left₀ hpos.le
  have : (1 : ℝ) ≤ (n : ℝ) + 1 := by simp
  nlinarith [sq_nonneg (w 0 : ℝ), mul_le_mul_of_nonneg_left this (sq_nonneg (w 0 : ℝ))]

noncomputable def limitSummand (w : Fin 2 → ℤ) : ℝ :=
  if w 0 = 0 then ((w 1 : ℝ) ^ 4)⁻¹ else 0

theorem tendsto_eisSummand_imaginary (w : Fin 2 → ℤ) :
    Tendsto (fun n => eisSummand 4 w (imaginaryPoint n)) atTop (𝓝 (limitSummand w : ℂ)) := by
  by_cases h : w 0 = 0
  · simp [eisSummand, limitSummand, h, _root_.zpow_neg]
  simp only [limitSummand, h, ↓reduceIte, Complex.ofReal_zero]
  apply squeeze_zero_norm (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [norm_eisSummand_four, normSq_at_imaginaryPoint]
  have h1 : (1 : ℝ) ≤ (w 0 : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ w 0 ^ 2 := by nlinarith [Int.one_le_abs h, sq_abs (w 0)]
    exact_mod_cast this
  have h2 : (n : ℝ) + 1 ≤ (w 1 : ℝ) ^ 2 + ((w 0 : ℝ) * (n + 1)) ^ 2 := by
    have : (0 : ℝ) ≤ n := by positivity
    nlinarith [sq_nonneg (w 1 : ℝ), mul_le_mul_of_nonneg_right h1 (sq_nonneg ((n : ℝ) + 1))]
  rw [one_div]
  apply inv_anti₀ (by positivity)
  nlinarith [sq_nonneg ((w 1 : ℝ) ^ 2 + ((w 0 : ℝ) * (n + 1)) ^ 2)]

theorem vecMul_injective (σ : SL(2, ℤ)) :
    Function.Injective fun w : Fin 2 → ℤ => w ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ) := by
  intro a b h
  have := congrArg (fun w => w ᵥ* ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) h
  simp only [Matrix.vecMul_vecMul] at this
  rwa [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
    Matrix.vecMul_one, Matrix.vecMul_one] at this

theorem summable_norm_slash_terms (M : ℕ) (σ : SL(2, ℤ)) :
    Summable fun v : PlusMinusOneVectors M => ‖eisSummand 4 (v.1 ᵥ* σ) (imaginaryPoint 0)‖ :=
  (summable_norm_eisSummand (k := 4) (by norm_num) (imaginaryPoint 0)).comp_injective
    ((vecMul_injective σ).comp Subtype.val_injective)

theorem limitSummand_le_norm (w : Fin 2 → ℤ) : limitSummand w ≤ ‖eisSummand 4 w (imaginaryPoint 0)‖ := by
  rw [limitSummand]
  split_ifs with h
  · rw [norm_eisSummand_four, normSq_at_imaginaryPoint, h]
    apply le_of_eq
    push_cast
    ring
  · exact norm_nonneg _

theorem limitSummand_nonneg (w : Fin 2 → ℤ) : 0 ≤ limitSummand w := by
  rw [limitSummand]
  split_ifs <;> positivity

noncomputable def transformedLimitSum (M : ℕ) (σ : SL(2, ℤ)) : ℝ :=
  ∑' v : PlusMinusOneVectors M, limitSummand (v.1 ᵥ* σ)

theorem summable_limitSummand (M : ℕ) (σ : SL(2, ℤ)) :
    Summable fun v : PlusMinusOneVectors M => limitSummand (v.1 ᵥ* σ) :=
  (summable_norm_slash_terms M σ).of_nonneg_of_le (fun _ => limitSummand_nonneg _) (fun _ => limitSummand_le_norm _)

theorem tendsto_slash_cusp (M : ℕ) (σ : SL(2, ℤ)) :
    Tendsto (fun n => (restrictedEisensteinSeries M ∣[(4 : ℤ)] σ) (imaginaryPoint n)) atTop
      (𝓝 (transformedLimitSum M σ : ℂ)) := by
  simp_rw [slash_eisenstein_eq_tsum, transformedLimitSum, Complex.ofReal_tsum]
  exact tendsto_tsum_of_dominated_convergence (summable_norm_slash_terms M σ)
    (fun v => tendsto_eisSummand_imaginary _)
    (Eventually.of_forall fun n v => norm_eisSummand_antitone _ n)


theorem sl2_det_eq_one (σ : SL(2, ℤ)) : σ 0 0 * σ 1 1 - σ 0 1 * σ 1 0 = 1 := by
  have := σ.2
  rwa [Matrix.det_fin_two] at this

theorem neg_modEq_one_or_neg_iff (M : ℕ) (x : ℤ) :
    (-x ≡ 1 [ZMOD M] ∨ -x ≡ -1 [ZMOD M]) ↔ (x ≡ 1 [ZMOD M] ∨ x ≡ -1 [ZMOD M]) := by
  rw [modEq_one_or_neg_iff_zmod, modEq_one_or_neg_iff_zmod]
  push_cast
  rw [neg_eq_iff_eq_neg, neg_eq_iff_eq_neg, neg_neg, or_comm]

def bottomRowVector (σ : SL(2, ℤ)) : Fin 2 → ℤ := ![-σ 1 0, σ 0 0]

theorem smul_bottomRow_vecMul (σ : SL(2, ℤ)) (t : ℤ) :
    (t • bottomRowVector σ) ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ) = ![0, t] := by
  ext i
  fin_cases i
  · simp [bottomRowVector, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    ring
  · simp [bottomRowVector, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination t * sl2_det_eq_one σ

theorem limitSummand_zero_left (t : ℤ) : limitSummand ![0, t] = ((t : ℝ) ^ 4)⁻¹ := by
  simp [limitSummand]

theorem eq_smul_bottomRow_of_vecMul_zero (σ : SL(2, ℤ)) (v : Fin 2 → ℤ)
    (h : (v ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ)) 0 = 0) :
    v = (v ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ)) 1 • bottomRowVector σ := by
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h ⊢
  have hCongr9 := sl2_det_eq_one σ
  ext i
  fin_cases i
  · simp [bottomRowVector]
    linear_combination σ 1 1 * h - v 0 * hCongr9
  · simp [bottomRowVector]
    linear_combination -(σ 0 1) * h - v 1 * hCongr9

theorem two_le_cuspLimit_of_modEq (M : ℕ) (σ : SL(2, ℤ)) (h : σ 1 0 ≡ 1 [ZMOD M] ∨ σ 1 0 ≡ -1 [ZMOD M]) :
    2 ≤ transformedLimitSum M σ := by
  have hu : bottomRowVector σ 0 ≡ 1 [ZMOD M] ∨ bottomRowVector σ 0 ≡ -1 [ZMOD M] := by
    rw [show bottomRowVector σ 0 = -σ 1 0 from rfl, neg_modEq_one_or_neg_iff]
    exact h
  have hWitness : (-bottomRowVector σ) 0 ≡ 1 [ZMOD M] ∨ (-bottomRowVector σ) 0 ≡ -1 [ZMOD M] := by
    rw [show (-bottomRowVector σ) 0 = σ 1 0 by simp [bottomRowVector]]
    exact h
  have hpq : (⟨bottomRowVector σ, hu⟩ : PlusMinusOneVectors M) ≠ ⟨-bottomRowVector σ, hWitness⟩ := by
    intro hpq
    have h0 := congrArg (fun x : PlusMinusOneVectors M => x.1 0) hpq
    have h1 := congrArg (fun x : PlusMinusOneVectors M => x.1 1) hpq
    simp only [bottomRowVector, Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hSigma10 : σ 1 0 = 0 := by omega
    have hSigma00 : σ 0 0 = 0 := by omega
    have := sl2_det_eq_one σ
    rw [hSigma10, hSigma00] at this
    simp at this
  have hsum := (summable_limitSummand M σ).sum_le_tsum {⟨bottomRowVector σ, hu⟩, ⟨-bottomRowVector σ, hWitness⟩}
    (fun _ _ => limitSummand_nonneg _)
  rw [Finset.sum_pair hpq] at hsum
  have e1 : bottomRowVector σ ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ) = ![0, 1] := by
    simpa using smul_bottomRow_vecMul σ 1
  have e2 : (-bottomRowVector σ) ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ) = ![0, -1] := by
    simpa using smul_bottomRow_vecMul σ (-1)
  simp only [e1, e2, limitSummand_zero_left] at hsum
  norm_num at hsum
  exact hsum

theorem hasSum_inv_int_pow_four :
    HasSum (fun t : ℤ => ((t : ℝ) ^ 4)⁻¹) (π ^ 4 / 45) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four
  have h' : HasSum (fun n : ℕ => (((n : ℝ) + 1) ^ 4)⁻¹) (π ^ 4 / 90) := by
    convert h using 1
    · funext n
      push_cast
      rw [one_div]
    · simp
  have heAux16 : (fun n : ℕ => ((((n : ℤ) + 1 : ℤ) : ℝ) ^ 4)⁻¹) = fun n : ℕ => (((n : ℝ) + 1) ^ 4)⁻¹ := by
    funext n
    push_cast
    ring
  have hFunEq : (fun n : ℕ => (((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 4)⁻¹) =
      fun n : ℕ => (((n : ℝ) + 1) ^ 4)⁻¹ := by
    funext n
    push_cast
    congr 1
    ring
  have hpos : HasSum (fun n : ℕ => ((((n : ℤ) + 1 : ℤ) : ℝ) ^ 4)⁻¹) (π ^ 4 / 90) := by
    rw [heAux16]
    exact h'
  have hneg : HasSum (fun n : ℕ => (((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 4)⁻¹) (π ^ 4 / 90) := by
    rw [hFunEq]
    exact h'
  convert HasSum.of_add_one_of_neg_add_one (f := fun t : ℤ => ((t : ℝ) ^ 4)⁻¹) hpos hneg using 1
  simp
  ring

theorem cuspLimit_lt_two_of_not_modEq (M : ℕ) (σ : SL(2, ℤ))
    (h : ¬(σ 1 0 ≡ 1 [ZMOD M] ∨ σ 1 0 ≡ -1 [ZMOD M])) : transformedLimitSum M σ < 2 := by
  set F : (Fin 2 → ℤ) → ℝ := {v : Fin 2 → ℤ | v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]}.indicator
    (fun v => limitSummand (v ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ))) with hF
  have h1 : transformedLimitSum M σ = ∑' v, F v :=
    tsum_subtype {v : Fin 2 → ℤ | v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]}
      (fun v => limitSummand (v ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ)))
  have hu0 : bottomRowVector σ ≠ 0 := by
    intro hu
    have h0 := congrFun hu 0
    have h1 := congrFun hu 1
    simp only [bottomRowVector, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply, neg_eq_zero] at h0 h1
    have := sl2_det_eq_one σ
    rw [h0, h1] at this
    simp at this
  have hinj : Function.Injective fun t : ℤ => t • bottomRowVector σ := smul_left_injective ℤ hu0
  have hsupp : Function.support F ⊆ Set.range fun t : ℤ => t • bottomRowVector σ := by
    intro v hWitness
    rw [Function.mem_support, hF, Set.indicator_apply] at hWitness
    split_ifs at hWitness with hmem
    · have h0 : (v ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ)) 0 = 0 := by
        by_contra h0
        exact hWitness (by simp [limitSummand, h0])
      exact ⟨_, (eq_smul_bottomRow_of_vecMul_zero σ v h0).symm⟩
    · exact absurd rfl hWitness
  have h2 : ∑' v, F v = ∑' t : ℤ, F (t • bottomRowVector σ) := (hinj.tsum_eq hsupp).symm
  set k : ℤ → ℝ := fun t => ((t : ℝ) ^ 4)⁻¹ with hk
  have hkSummable : Summable k := hasSum_inv_int_pow_four.summable
  set kDropOne : ℤ → ℝ := fun t => if t = 1 then 0 else k t with hfDef6
  set kDropBoth : ℤ → ℝ := fun t => if t = -1 then 0 else kDropOne t with hgDef8
  have hSummableAux2 : Summable kDropOne := hkSummable.of_nonneg_of_le (fun t => by simp only [hfDef6, hk]; split_ifs <;> positivity)
    (fun t => by simp only [hfDef6, hk]; split_ifs <;> first | positivity | exact le_rfl)
  have hSummableShift2 : Summable kDropBoth := hSummableAux2.of_nonneg_of_le
    (fun t => by simp only [hgDef8, hfDef6, hk]; split_ifs <;> positivity)
    (fun t => by simp only [hgDef8, hfDef6, hk]; split_ifs <;> first | positivity | exact le_rfl)
  have hFBound : ∀ t : ℤ, F (t • bottomRowVector σ) ≤ kDropBoth t := by
    intro t
    rw [hF, Set.indicator_apply]
    split_ifs with hmem
    · rw [smul_bottomRow_vecMul, limitSummand_zero_left]
      simp only [Set.mem_ofPred_eq, Pi.smul_apply, bottomRowVector, Matrix.cons_val_zero,
        smul_eq_mul] at hmem
      simp only [hgDef8, hfDef6, hk]
      split_ifs with hSignEq2 hSq
      · subst hSignEq2
        rw [neg_one_mul, neg_neg] at hmem
        exact absurd hmem h
      · subst hSq
        rw [one_mul, neg_modEq_one_or_neg_iff] at hmem
        exact absurd hmem h
      · exact le_rfl
    · simp only [hgDef8, hfDef6, hk]
      split_ifs <;> positivity
  have hFs : Summable fun t : ℤ => F (t • bottomRowVector σ) := hSummableShift2.of_nonneg_of_le
    (fun t => Set.indicator_nonneg (fun _ _ => limitSummand_nonneg _) _) hFBound
  have hle : transformedLimitSum M σ ≤ ∑' t, kDropBoth t := by
    rw [h1, h2]
    exact hFs.tsum_le_tsum hFBound hSummableShift2
  have e1 := hkSummable.tsum_eq_add_tsum_ite 1
  have e2 := hSummableAux2.tsum_eq_add_tsum_ite (-1)
  have hkOne : k 1 = 1 := by simp [hk]
  have hAuxNegOne : kDropOne (-1) = 1 := by norm_num [hfDef6, hk]
  have hAuxEq8 : (fun n => if n = (1 : ℤ) then 0 else k n) = kDropOne := rfl
  have hShiftEq9 : (fun n => if n = (-1 : ℤ) then 0 else kDropOne n) = kDropBoth := rfl
  rw [hAuxEq8] at e1
  rw [hShiftEq9] at e2
  rw [hasSum_inv_int_pow_four.tsum_eq, hkOne] at e1
  rw [hAuxNegOne] at e2
  have hpi : π ^ 4 < 3.15 ^ 4 := pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by norm_num)
  norm_num at hpi
  linarith

theorem vecMul_preserves_plusMinusOne (M : ℕ) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 M ∨ -γ ∈ Gamma1 M) {v : Fin 2 → ℤ}
    (hWitness : v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]) :
    (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) 0 ≡ 1 [ZMOD M] ∨
      (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) 0 ≡ -1 [ZMOD M] := by
  rw [modEq_one_or_neg_iff_zmod] at hWitness ⊢
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  push_cast
  rcases hγ with hγ | hγ
  · rw [Gamma1_mem] at hγ
    rw [hγ.1, hγ.2.2]
    simpa using hWitness
  · rw [Gamma1_mem] at hγ
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg] at hγ
    have h0 : (γ 0 0 : ZMod M) = -1 := by linear_combination -hγ.1
    have h1 : (γ 1 0 : ZMod M) = 0 := by linear_combination -hγ.2.2
    rw [h0, h1]
    rcases hWitness with hWitness | hWitness <;> simp [hWitness]

theorem inv_mem_gamma1_up_to_sign {M : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 M ∨ -γ ∈ Gamma1 M) :
    γ⁻¹ ∈ Gamma1 M ∨ -γ⁻¹ ∈ Gamma1 M :=
  hγ.imp (Subgroup.inv_mem _) fun h => by
    rw [neg_inv]
    exact Subgroup.inv_mem _ h

def plusMinusOneEquiv (M : ℕ) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma1 M ∨ -γ ∈ Gamma1 M) :
    PlusMinusOneVectors M ≃ PlusMinusOneVectors M where
  toFun v := ⟨v.1 ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ), vecMul_preserves_plusMinusOne M hγ v.2⟩
  invFun v := ⟨v.1 ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ), vecMul_preserves_plusMinusOne M (inv_mem_gamma1_up_to_sign hγ) v.2⟩
  left_inv v := Subtype.ext <| by
    simp only [Matrix.vecMul_vecMul]
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
      Matrix.vecMul_one]
  right_inv v := Subtype.ext <| by
    simp only [Matrix.vecMul_vecMul]
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
      Matrix.vecMul_one]

end GammaOneEisensteinCharacterization

open GammaOneEisensteinCharacterization in
theorem gamma1_iff_eisenstein_invariant : GammaOneEisensteinCharacterization := by
  intro M hM γ
  constructor
  · intro hγ
    have key : ∀ σ : SL(2, ℤ), transformedLimitSum M (γ * σ) = transformedLimitSum M σ := fun σ => by
      have h1 := tendsto_slash_cusp M (γ * σ)
      rw [SlashAction.slash_mul, hγ] at h1
      exact_mod_cast tendsto_nhds_unique h1 (tendsto_slash_cusp M σ)
    have hResidue : ∀ d : ℤ,
        γ 1 0 * d + γ 1 1 ≡ 1 [ZMOD M] ∨ γ 1 0 * d + γ 1 1 ≡ -1 [ZMOD M] := by
      intro d
      let σ : SL(2, ℤ) := ⟨!![d, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
      have hσ : σ 1 0 = 1 := by simp [σ]
      have h2 : 2 ≤ transformedLimitSum M σ := two_le_cuspLimit_of_modEq M σ (Or.inl (by rw [hσ]))
      have hMulEntry : (γ * σ) 1 0 = γ 1 0 * d + γ 1 1 := by
        rw [Matrix.SpecialLinearGroup.coe_mul]
        simp [σ, Matrix.mul_apply, Fin.sum_univ_two]
      by_contra hNonzero
      rw [← hMulEntry] at hNonzero
      have := cuspLimit_lt_two_of_not_modEq M (γ * σ) hNonzero
      rw [key] at this
      linarith
    have hA := hResidue 0
    have hB := hResidue 1
    have hC := hResidue 2
    rw [modEq_one_or_neg_iff_zmod] at hA hB hC
    push_cast at hA hB hC
    simp only [mul_zero, zero_add, mul_one] at hA hB
    have hCongr9 := congrArg (Int.cast : ℤ → ZMod M) (sl2_det_eq_one γ)
    push_cast at hCongr9
    have h2 : (2 : ZMod M) ≠ 0 := by
      have : ((2 : ℕ) : ZMod M) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro h
        have := Nat.le_of_dvd (by norm_num) h
        omega
      exact_mod_cast this
    have h4 : (4 : ZMod M) ≠ 0 := by
      have : ((4 : ℕ) : ZMod M) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro h
        have := Nat.le_of_dvd (by norm_num) h
        omega
      exact_mod_cast this
    rw [Gamma1_mem, Gamma1_mem]
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg]
    rcases hA with hA | hA <;> rcases hB with hB | hB <;> rcases hC with hC | hC
    all_goals first
      | exact (h2 (by linear_combination hC - 2 * hB + hA)).elim
      | exact (h2 (by linear_combination -(hC - 2 * hB + hA))).elim
      | exact (h4 (by linear_combination hC - 2 * hB + hA)).elim
      | exact (h4 (by linear_combination -(hC - 2 * hB + hA))).elim
      | skip
    all_goals
      have hc : (γ 1 0 : ZMod M) = 0 := by linear_combination hB - hA
    · exact Or.inl ⟨by linear_combination hCongr9 - (γ 0 0 : ZMod M) * hA + (γ 0 1 : ZMod M) * hc,
        hA, hc⟩
    · exact Or.inr ⟨by linear_combination hCongr9 - (γ 0 0 : ZMod M) * hA + (γ 0 1 : ZMod M) * hc,
        by linear_combination -hA, by linear_combination -hc⟩
  · intro hγ
    funext τ
    rw [slash_eisenstein_eq_tsum, restrictedEisensteinSeries]
    exact (plusMinusOneEquiv M γ hγ).tsum_eq (fun v => EisensteinSeries.eisSummand 4 v.1 τ)

end ArithmeticResults
