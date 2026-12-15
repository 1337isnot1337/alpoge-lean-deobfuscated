/- Reading edition
Combines denominator control, level bounds after extension and polynomial height estimates
for linear transforms to produce a change of variables with transformed coefficients
bounded by height and discriminant.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Varieties.M.ModelHeightBoundAssembly
import P.AdditionalResults.F.FactorialDegreeGaloisExtension
import P.Varieties.N.NumberFieldEmbeddingBounds

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2.E
open MvPolynomial NumberField Module
open SmoothHypersurfaces2 (IntegralSize Size2)
open SmoothHypersurfaces2.Vojta (rowSchedule)
open SmoothHypersurfaces2.IntegralCoefficientDescent (comap_valuation_eq_one valuation_eq_one_of_mul_eq_one)


theorem exists_small_transform_of_height : DirectionsIncluded → ArithmeticToolkit → StabilizerEntryHeightBound → ShallowRatioOverExtensions → CoefficientSizeTransport → ReducedFormExists := by
  intro o optionElimMap ⟨c₃, k₃, h3⟩ ⟨c₄, k₄, h4⟩ ⟨c₆, hK6, hValBounds⟩
  obtain ⟨constFn, hConstFn, h5⟩ := optionElimMap.galoisDescent
  have hFormula := o.linearSubst4
  have sh := o.sizeHeightComparison
  have hComp := o.combineInputs
  have hShiftProd := optionElimMap.heightBound19
  have A := fun {f g : ℕ → ℕ} (a : Computable f) (b : Computable g) => ((optionElimMap.addClosure f g).2 a b).1
  have P := fun {f g : ℕ → ℕ} (a : Computable f) (b : Computable g) => ((optionElimMap.addClosure f g).2 a b).2.1
  refine ⟨fun σ => c₃ σ * (σ * σ + 1) + c₄ σ * (σ + 1) + (c₆ σ + c₆ σ + constFn σ + (σ + σ + 4)) +
      ((8 + 2 * (σ * (σ * σ))) * c₆ σ + 1),
    A (A (A (P k₃ (A (P .id .id) (.const 1))) (P k₄ (A .id (.const 1)))) (A (A (A hK6 hK6) hConstFn) (A (A .id .id) (.const 4))))
      (A (P (A (.const 8) (P (.const 2) (P .id (P .id .id)))) hK6) (.const 1)), ?_⟩
  intro σ s N n d a b K _ _ F hσ ha hF M H hM H1 hG ⟨L, _, _, _, g, hL, hS⟩
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hY := one_le_mul_of_one_le_of_one_le a1 a2
  have hX := one_le_mul_of_one_le_of_one_le hY H1
  have l1 : H ≤ (M : ℝ) * |(discr K : ℝ)| * H := le_mul_of_one_le_left (zero_le_one.trans H1) hY
  have hMulH : (M : ℝ) * |(discr K : ℝ)| ≤ (M : ℝ) * |(discr K : ℝ)| * H := le_mul_of_one_le_right (zero_le_one.trans hY) H1
  beta_reduce
  generalize (M : ℝ) * |(discr K : ℝ)| * H = X₀ at hX l1 hMulH ⊢
  generalize hC : c₃ σ * (σ * σ + 1) + c₄ σ * (σ + 1) + (c₆ σ + c₆ σ + constFn σ + (σ + σ + 4)) = baseConst7
  have hNatBound := fun {c : ℕ} (l : c ≤ baseConst7) {x : ℝ} (p : 1 ≤ x) (q : x ≤ X₀) => (hShiftProd c _ _ _ 0 x _ r1 p).2.2.1 l le_rfl q
  have hZeroBound := fun {c : ℕ} (l : c ≤ baseConst7) => (hShiftProd 0 0 _ 0 c _ 0 r1 hX).2.1.trans (hNatBound l hX le_rfl)
  have hTwoLe : (2 : ℝ) ≤ rowSchedule baseConst7 (finrank ℚ K) X₀ := Nat.cast_ofNat.symm.trans_le (hZeroBound (c := 2) (by omega))
  have x1 := one_le_two.trans hTwoLe
  have H2 : (1 : ℝ) ≤ rowSchedule (c₆ σ + (0 + c₆ σ) + 1) (finrank ℚ K) X₀ := hX.trans (hShiftProd _ 0 _ 0 0 _ 0 r1 hX).1
  have hCHLe : c₆ σ * H ^ c₆ σ ≤ rowSchedule (c₆ σ + (0 + c₆ σ) + 1) (finrank ℚ K) X₀ :=
    (mul_le_mul (hShiftProd 0 0 _ 0 (c₆ σ) _ 0 r1 hX).2.1 ((pow_le_pow_left₀ (zero_le_one.trans H1) (l1.trans (hShiftProd 0 0 _ 0 0 _ 0 r1 hX).1) _).trans
      (hShiftProd 0 0 _ 0 (c₆ σ) _ 0 r1 hX).2.2.2.2.1) (pow_nonneg (zero_le_one.trans H1) _)
      ((Nat.cast_nonneg _).trans (hShiftProd 0 0 _ 0 (c₆ σ) _ 0 r1 hX).2.1)).trans (hShiftProd _ _ _ 0 0 _ 0 r1 hX).2.2.2.1
  have hMapF : IsNiceForm n d a b (map (algebraMap K L) F) := ((hComp s N n d a b K F).2 L _).2 hF
  have hFieldSpec := fun w => (((hComp s N n d a b L _).1 hMapF).1 w).1
  obtain ⟨t, ht, -, hT⟩ := (hValBounds σ s N n d a b L _ hσ ha (hFieldSpec g) H H1).2 hS
  have hb' : (t : L) ≠ 0 := Nat.cast_ne_zero.2 ht.ne'
  rw [← ((hFormula s N L _).2.2.2.1 d hMapF.isMultihomogeneous_action).2.1] at hT
  obtain ⟨h, hhEq⟩ : ∃ h : GL (Fin N) L, h.val = (t : L) • g.val := ⟨⟨(t : L) • g.val, (t : L)⁻¹ • (g⁻¹).val, by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hb', one_smul, Units.mul_inv], by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hb', one_smul, Units.inv_mul]⟩, rfl⟩
  rw [← hhEq] at hT
  replace hT := fun α => BoundedIntegral.mono (hT α) hCHLe
  obtain ⟨D, hD, hDBound, hW⟩ := h4 σ s N n d a b L _ hσ ha (hFieldSpec h) _ H2 hT
  obtain ⟨L', _, _, _, hLExt, hL'⟩ := SmoothHypersurfaces2.IsGaloisClosure.embed2 _ L le_rfl
  let _ : Algebra K L' := ((algebraMap L L').comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L L' := .of_algebraMap_eq fun _ => rfl
  have : Module.Finite K L := Module.Finite.right ℚ K L
  have := Fintype.ofFinite (L →ₐ[K] L')
  obtain ⟨d1, d2⟩ := NumberFieldEmbeddingBounds.card (L' := L') (N := N) hL (by omega)
  let ι := IsScalarTower.toAlgHom K L L'
  have z : ∀ p : (L →ₐ[K] L') × Fin N × Fin N,
      Size2 (rowSchedule baseConst7 (finrank ℚ K) X₀) (∑ k, ι ((h⁻¹).val p.2.1 k) * p.1 (h.val k p.2.2)) := by
    rintro ⟨τ, i, j⟩
    obtain ⟨E, _, _, _, _, ι', τ', e1, e2, hE⟩ := NumberFieldEmbeddingBounds.exists_compositum_embeddings ι τ
    have q := ((sh E _).2.2 L' _).1.2 (NumberFieldEmbeddingBounds.size_conjugate_product_le hFormula ι' τ' h F H2 hT (fun w => h3 σ s N n d a b E _ hσ ha
      (((hComp s N n d a b L _).2 E _).2 (hFieldSpec h)) w _ H2) i j)
    simp only [map_sum, map_mul, e1, e2] at q
    have le := ((hShiftProd (c₃ σ) (c₆ σ + (0 + c₆ σ) + 1) _ (finrank ℚ E) (σ * σ) _ 0 r1 hX).2.2.2.2.2.2.1 (by
      rw [← NumberFieldEmbeddingBounds.finrank_mul_finrank_tower K E, mul_comm]
      exact Nat.mul_le_mul_right _ (hE.trans (Nat.mul_le_mul d1 d1)))).1.trans (hNatBound (by omega) hX le_rfl)
    exact ⟨q.1.imp fun _ k => ⟨k.1, k.2.1.trans le, k.2.2⟩, fun e => (q.2 e).trans le⟩
  obtain ⟨u, u0, u1, hu⟩ := BoundedIntegral.den d2 (zero_le_one.trans x1) z
  have hF' : IsNiceForm n d a b (map (algebraMap K L') F) := ((hComp s N n d a b K F).2 L' _).2 hF
  let h' : GL (Fin N) L' := Matrix.GeneralLinearGroup.map (ι : L →+* L') h
  have hMapEq : map (algebraMap L L') (linearSubst4 h.val (map (algebraMap K L) F)) = linearSubst4 h'.val (map (algebraMap K L') F) :=
    NumberFieldEmbeddingBounds.map_transformForm_algebraMap hFormula ι h.val F
  obtain ⟨γ, hγ⟩ := h5 σ N (by omega) K L' h' u (M * D) _ u0 (Nat.mul_pos hM hD)
    (fun w i j => ⟨hu ((w : L' →ₐ[K] L').comp ι, i, j), (z ((w : L' →ₐ[K] L').comp ι, i, j)).2⟩) (by
    intro O hO
    rw [Nat.cast_mul] at hO
    obtain ⟨v1, v2⟩ := valuation_eq_one_of_mul_eq_one O _ _ (natCast_mem O M) (natCast_mem O D) hO
    have := o.reductionLemma2.1 L' O
    exact (o.separationCriterion s N n d a b L' O _ 1 h' ha hF.pos hF'.isMultihomogeneous_action (((o.pointCriterion s N n d a b K _ F hF.isMultihomogeneous_action).2.2
      (hG _ (comap_valuation_eq_one O _ _ (by rw [map_natCast]; exact v1)))).2.2 L' O rfl)
      (by rw [Units.val_one, C_1, one_mul, ← hMapEq]; exact hW L' O v2)).2 rfl)
  obtain ⟨hLeFirst, hTagCapacity⟩ := (hShiftProd (c₄ σ) (c₆ σ + (0 + c₆ σ) + 1) _ _ _ _ 0 r1 hX).2.2.2.2.2.2.1 hL
  have hBoundMul := NumberFieldEmbeddingBounds.discriminant_estimates_le_bound hTwoLe (abs_nonneg (discr K : ℝ)) (hNatBound (c := constFn σ) (by omega) le_rfl hX)
    ((Nat.cast_le.2 hL').trans (hTagCapacity.trans (hNatBound (by omega) hX le_rfl))) u1 (hDBound.trans (hLeFirst.trans (hNatBound (by omega) hX le_rfl)))
    (hMulH.trans (hShiftProd baseConst7 0 _ 0 0 _ 0 r1 hX).1)
  have hLePow : rowSchedule baseConst7 (finrank ℚ K) X₀ ≤ rowSchedule baseConst7 (finrank ℚ K) X₀ ^ (8 + 2 * (σ * (σ * σ))) := le_self_pow₀ x1 (by omega)
  refine ⟨γ, fun α => ((sh K _).2.2 L' _).2.1 ?_⟩
  rw [← coeff_map, ((hFormula s N K F).2.2.2.2.2.1 L' (algebraMap K L')).1, ← BoundedIntegral.act_inv_mul_act hFormula h']
  refine BoundedIntegral.mono ((hValBounds σ s N n d a b L' _ hσ ha (((hComp s N n d a b L' _).1 hF').1 h').1 _ (x1.trans hLePow)).1 _ (fun β => ?_)
    (fun i j => BoundedIntegral.mono (hγ i j) hBoundMul) α) (le_trans ?_ (hShiftProd baseConst7 0 _ 0 _ _ 0 r1 hX).2.2.2.2.1)
  · rw [← hMapEq, coeff_map]
    exact BoundedIntegral.mono (NumberFieldEmbeddingBounds.up (hT β) _) ((hNatBound (by omega) hX le_rfl).trans hLePow)
  · rw [← pow_mul, pow_succ']
    exact mul_le_mul_of_nonneg_right (hZeroBound (by omega)) (pow_nonneg (zero_le_one.trans x1) _)

end ProjectiveVarieties2.E
