/- Reading edition
Collects monotonicity, conjugation and denominator lemmas for integrally bounded algebraic
numbers, and combines action, reduction and slope inputs to bound coefficient sizes of a
GL-translated model.
-/

import P.Varieties.E.EquationAndFormLawImplications
import P.Hypersurfaces.I.IntegralCoefficientDescent

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2
open MvPolynomial NumberField Module
open SmoothHypersurfaces2 (IntegralSize Size2)
open SmoothHypersurfaces2.IntegralCoefficientDescent (HasNonnegativePolynomialGrowth comap_valuation_eq_one valuation_eq_one_of_mul_eq_one)

namespace BoundedIntegral
variable {L : Type} [Field L] {H H' : ℝ} {x : L}

theorem mono (h : IntegralSize H x) (l : H ≤ H') : IntegralSize H' x := ⟨h.1, fun ι => (h.2 ι).trans l⟩
theorem conj (h : IntegralSize H x) (f : L →+* L) : IntegralSize H (f x) := ⟨h.1.map f.toIntAlgHom, fun ι => h.2 (ι.comp f)⟩
theorem size (h : IntegralSize H x) (l : 1 ≤ H) : Size2 H x := ⟨⟨1, one_pos, by simpa using l, by simpa using h.1⟩, h.2⟩

theorem den {ι : Type} [Fintype ι] {y : ι → L} {n : ℕ} (c : Fintype.card ι ≤ n) (h0 : 0 ≤ H) (h : ∀ i, Size2 H (y i)) :
    ∃ b : ℕ, 0 < b ∧ (b : ℝ) ≤ ((1 : ℕ) + H) ^ n ∧ ∀ i, IsIntegral ℤ ((b : L) * y i) := by
  choose b hbPos5 hbLe5 hbMul using fun i => (h i).1
  refine ⟨∏ i, b i, Finset.prod_pos fun i _ => hbPos5 i, ?_, fun i => ?_⟩
  · rw [Nat.cast_prod, Nat.cast_one]
    calc ∏ i, (b i : ℝ) ≤ ∏ _i : ι, (1 + H) := Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => by linarith [hbLe5 i]
      _ = (1 + H) ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) c
  · obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem b (Finset.mem_univ i)
    have q := (hbMul i).nsmul e
    rwa [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, mul_comm e, ← he] at q

theorem act_inv_mul_act (hActionLaws : ActionLaws) {s N : ℕ} (h : GL (Fin N) L) (w : Matrix (Fin N) (Fin N) L) (F : MultiForm s N L) :
    linearSubst4 ((h⁻¹).val * w) (linearSubst4 h.val F) = linearSubst4 w F := by
  rw [(hActionLaws s N L F).2.1, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

theorem exists_gl_descent_integral_size_bound (hActionLaws : ActionLaws) (sh : SmoothHypersurfaces2.SizeHeightComparison) (de : SmoothHypersurfaces2.QuantitativeMatrixDescent) (hNiceInv : NiceFormInvariance) (fl : GoodModelLaws) (sf : GoodModelRigidity) (size_conjugate_product_le : BoundedStabilizingMatrix)
    (ta : ShiftChainCondition) (sl : FoundationalBounds) {a : ℕ} (ha : 0 < a) (b s N n d r : ℕ) : ∃ c₂ c₃ c₄ hConst12 : ℕ, ∀ (K L : Type) [Field K] [NumberField K]
      [Field L] [NumberField L] [Algebra K L] [IsGalois ℚ L] (M : ℕ) (H : ℝ) (F : MultiForm s N K) (h : GL (Fin N) L), finrank ℚ L ≤ r →
      0 < M → 1 ≤ H → IsNiceForm n d a b F → (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → HasGoodModelAt n d a b O F) →
      (∀ α, IntegralSize H ((linearSubst4 h.val (map (algebraMap K L) F)).coeff α)) → ∃ g : GL (Fin N) K, ∀ α, IntegralSize (c₂ * (H + hConst12 *
        ((1 : ℕ) + c₃ * H ^ c₃) ^ (r * (N * N)) * (c₄ * H ^ c₄) * ((M : ℝ) * |(discr K : ℝ)|) * (c₃ * H ^ c₃)) ^ c₂)
          ((linearSubst4 g.val F).coeff α) := by
  obtain ⟨c₂, h2⟩ := sl.2 s N d
  obtain ⟨c₃, h3⟩ := size_conjugate_product_le s N d r
  obtain ⟨c₄, h4⟩ := ta s N n d a b r
  obtain ⟨hConst12, h5⟩ := de N r
  refine ⟨c₂, c₃, c₄, hConst12, ?_⟩
  intro K L _ _ _ _ _ _ M H F h hr hM hH hF hG hT
  have hHNonneg : (0 : ℝ) ≤ H := by linarith
  have hF' : IsNiceForm n d a b (map (algebraMap K L) F) := ((hNiceInv s N n d a b K F).2 L _).2 hF
  have hF0 : IsNiceForm n d a b (linearSubst4 h.val (map (algebraMap K L) F)) := (((hNiceInv s N n d a b L _).1 hF').1 h).1
  have z : ∀ p : (L ≃ₐ[K] L) × Fin N × Fin N, Size2 (c₃ * H ^ c₃) (((h⁻¹).val * h.val.map p.1) p.2.1 p.2.2) := by
    rintro ⟨σ, i, j⟩
    let f : L →+* L := (σ : L →+* L)
    have e0 : map f (map (algebraMap K L) F) = map (algebraMap K L) F := by
      rw [map_map]
      congr 2
      ext x
      exact σ.commutes x
    let u : GL (Fin N) L := h⁻¹ * Matrix.GeneralLinearGroup.map f h
    have hUVal : u.val = (h⁻¹).val * h.val.map f := rfl
    have e1 : linearSubst4 u.val (linearSubst4 h.val (map (algebraMap K L) F)) = map f (linearSubst4 h.val (map (algebraMap K L) F)) := by
      rw [hUVal, act_inv_mul_act hActionLaws, ((hActionLaws s N L _).2.2.2.2.2.1 L f).1, e0]
    exact h3 L _ u H hr hH hF0.isMultihomogeneous_action hF0.trans (fun α => ⟨size (hT α) hH, by
      rw [e1, coeff_map]
      exact size (conj (hT α) f) hH⟩) i j
  have : Module.Finite K L := Module.Finite.right ℚ K L
  obtain ⟨t, t0, t1, t2⟩ := den (n := r * (N * N)) (by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    refine Nat.mul_le_mul_right _ (AlgEquiv.card_le.trans (le_trans ?_ hr))
    rw [← finrank_mul_finrank ℚ K L]
    exact Nat.le_mul_of_pos_left _ finrank_pos) (by positivity) z
  obtain ⟨D, hD, hDBound, hW⟩ := h4 L _ H hr hH hF0 hT
  obtain ⟨γ, hγ⟩ := h5 K L h t (M * D) (c₃ * H ^ c₃) hr t0 (Nat.mul_pos hM hD) (fun σ i j => ⟨t2 (σ, i, j), (z (σ, i, j)).2⟩) (by
    intro O hO
    rw [Nat.cast_mul] at hO
    obtain ⟨v1, v2⟩ := valuation_eq_one_of_mul_eq_one O _ _ (natCast_mem O M) (natCast_mem O D) hO
    have := sl.1 L O
    exact (sf s N n d a b L O _ 1 h ha hF.pos hF'.isMultihomogeneous_action (((fl s N n d a b K _ F hF.isMultihomogeneous_action).2.2
      (hG _ (comap_valuation_eq_one O _ _ (by rw [map_natCast]; exact v1)))).2.2 L O rfl)
      (by rw [Units.val_one, C_1, one_mul]; exact hW O v2)).2 rfl)
  refine ⟨γ, fun α => ((sh K _).2.2 L _).2.1 ?_⟩
  rw [← coeff_map, ((hActionLaws s N K F).2.2.2.2.2.1 L (algebraMap K L)).1, ← act_inv_mul_act hActionLaws h]
  refine (h2 L _ _ hF0.isMultihomogeneous_action (hH.trans (le_add_of_nonneg_right (by positivity)))).1 _
    (fun α => mono (hT α) (le_add_of_nonneg_right (by positivity))) (fun i j => mono (hγ i j) ?_) α
  have h7 := mul_le_mul t1 hDBound (Nat.cast_nonneg D) (by positivity)
  have hMulLe := mul_le_mul_of_nonneg_left h7 (show (0 : ℝ) ≤ hConst12 * ((M : ℝ) * |(discr K : ℝ)|) * (c₃ * H ^ c₃) by positivity)
  rw [Nat.cast_mul]
  generalize (((1 : ℕ) : ℝ) + c₃ * H ^ c₃) ^ (r * (N * N)) = A at hMulLe ⊢
  linarith

end BoundedIntegral

theorem integral_bound_of_extension_bound : FormLaws → SmoothHypersurfaces2.ValuationIntegralityCriteria → SmoothHypersurfaces2.SizeHeightComparison → SmoothHypersurfaces2.QuantitativeMatrixDescent → SmoothHypersurfaces2.BoundedGaloisExtensionDegree → NiceFormInvariance → GoodModelLaws → GoodModelRigidity → ModelGivesSmoothReduction →
    BoundedStabilizingMatrix → ShiftChainCondition → FoundationalBounds → ∀ a b, 0 < a → SmoothReductionBound a b → IntegralCoefficientBound a b := by
  intro k _ sh de minimalWeight hNiceInv fl sf fg size_conjugate_product_le ta sl a b ha ge s N n d r
  have hActionLaws := k.linearSubst4
  obtain ⟨q, q0, hq⟩ := fg s N d
  obtain ⟨c₀, h0⟩ := ge s N n d r
  obtain ⟨c₁, h1⟩ := minimalWeight c₀
  obtain ⟨c₆, hBoundC⟩ := sl.2 s N d
  obtain ⟨c₂, c₃, c₄, hConst12, h3⟩ := BoundedIntegral.exists_gl_descent_integral_size_bound hActionLaws sh de hNiceInv fl sf size_conjugate_product_le ta sl ha b s N n d c₁
  have hBoundFun : HasNonnegativePolynomialGrowth fun X => (c₆ : ℝ) * ((c₀ : ℝ) * ((q : ℝ) * X) ^ c₀) ^ c₆ :=
    (HasNonnegativePolynomialGrowth.const c₆).mul (((HasNonnegativePolynomialGrowth.const c₀).mul (((HasNonnegativePolynomialGrowth.const q).mul HasNonnegativePolynomialGrowth.identity2).pow c₀)).pow c₆)
  have hConstPow := (HasNonnegativePolynomialGrowth.const c₃).mul (hBoundFun.pow c₃)
  obtain ⟨c, hc⟩ := (HasNonnegativePolynomialGrowth.const c₂).mul ((hBoundFun.add (((((HasNonnegativePolynomialGrowth.const hConst12).mul (((HasNonnegativePolynomialGrowth.const 1).add hConstPow).pow (c₁ * (N * N)))).mul
    ((HasNonnegativePolynomialGrowth.const c₄).mul (hBoundFun.pow c₄))).mul HasNonnegativePolynomialGrowth.identity2).mul hConstPow)).pow c₂)
  refine ⟨c, ?_⟩
  intro K _ _ hr M F hM hF hG
  obtain ⟨L, _, _, _, g, hL, hS⟩ := h0 K hr (q * M) F (Nat.mul_pos q0 hM) hF fun O hO => by
    rw [Nat.cast_mul] at hO
    obtain ⟨v1, v2⟩ := valuation_eq_one_of_mul_eq_one O _ _ (natCast_mem O q) (natCast_mem O M) hO
    exact hq n a b K O F ha v1 hF (hG O v2)
  rw [Nat.cast_mul, mul_assoc] at hS
  obtain ⟨L', _, _, _, hExt, hL'⟩ := h1 L hL
  letI : Algebra K L' := ((algebraMap L L').comp (algebraMap K L)).toAlgebra
  have eK : algebraMap K L' = (algebraMap L L').comp (algebraMap K L) := rfl
  have hX : (1 : ℝ) ≤ (M : ℝ) * |(discr K : ℝ)| := by
    have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by
      have := Int.one_le_abs (discr_ne_zero K)
      exact_mod_cast this
    exact one_le_mul_of_one_le_of_one_le a1 a2
  have hc0 : (1 : ℝ) ≤ c₀ := by
    have := (finrank_pos (R := ℚ) (M := L)).trans_le hL
    exact_mod_cast this
  have hH : (1 : ℝ) ≤ c₀ * ((q : ℝ) * ((M : ℝ) * |(discr K : ℝ)|)) ^ c₀ :=
    one_le_mul_of_one_le_of_one_le hc0 (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by exact_mod_cast q0) hX))
  have hF' : IsMultihomogeneous d (map (algebraMap K L') F) := ((hActionLaws s N K F).2.2.2.2.2.1 L' _).2.2.2.2 d hF.isMultihomogeneous_action
  let g' : GL (Fin N) L' := Matrix.GeneralLinearGroup.map (algebraMap L L') g
  have e1 : linearSubst4 g'.val (map (algebraMap K L') F) = map (algebraMap L L') (linearSubst4 g.val (map (algebraMap K L) F)) := by
    rw [((hActionLaws s N L _).2.2.2.2.2.1 L' _).1, map_map, eK]
    rfl
  obtain ⟨t, ht, hTSpec, hT⟩ := (hBoundC L' (linearSubst4 g'.val (map (algebraMap K L') F)) _ (((hActionLaws s N L' _).2.2.2.1 d hF').1 _) hH).2 hF.pos (by
    intro α
    rw [e1, coeff_map]
    exact ((sh L _).2.2 L' _).1.2 (hS α))
  have hb' : (t : L') ≠ 0 := Nat.cast_ne_zero.2 ht.ne'
  let h : GL (Fin N) L' := ⟨(t : L') • g'.val, (t : L')⁻¹ • (g'⁻¹).val, by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hb', one_smul, Units.mul_inv], by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hb', one_smul, Units.inv_mul]⟩
  rw [← ((hActionLaws s N L' _).2.2.2.1 d hF').2.1] at hT
  obtain ⟨γ, hγ⟩ := h3 K L' M _ F h hL' hM (le_trans (by exact_mod_cast ht) hTSpec) hF hG hT
  exact ⟨γ, fun α => BoundedIntegral.mono (hγ α) (hc _ hX).2⟩

end ProjectiveVarieties2
