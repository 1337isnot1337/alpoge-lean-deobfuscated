/- Reading edition
Combines complex point approximation and reducedness assumptions with a period point
estimate to rule out the stated simultaneous valuation conditions on normalized polynomial
values.
-/

import P.Hyperbolicity.F.FiniteDenominatorsAndPeriodEvaluations
import P.Hyperbolicity.C.ComplexPointDetectionOfTensorSums
import P.Hyperbolicity.E.ExtendingEvaluationsByInvertingAnElement

noncomputable section

open MvPolynomial

namespace ArithmeticCore.Hyperbolic2.PeriodValuationObstruction

open ArithmeticCore.Hyperbolic2

theorem false_of_period_bound_and_valuations (hD : PrincipalOpenApproximation) {k K κ ι : Type} [Field k] [Algebra k ℂ]
    [Field K] [Algebra k K]
    [Fintype κ] [Fintype ι] {n : ℕ} {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k}
    {Z : PeriodRepresentation n}
    {c : ι → ℂ} {F : ι → Polynomial (MvPolynomial (Fin n) k)}
    {G : κ → Polynomial (MvPolynomial (Fin n) k)}
    {B : ℝ}
    (hChartExists : ∀ (B : Type) [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B],
      IsReduced (TensorProduct k ℂ B))
    (hDataZ : IsPrimitiveElementRepresentation ξ t Δ Z) (hc : LinearIndependent k c)
    (hB : ∀ p ∈ Z.periodPoints2, ‖∑ a, c a * evalAt4 (complexifyPolynomial (F a)) p‖ ^ 2 ≤
      B * normSq2 fun j => evalAt4 (complexifyPolynomial (G j)) p)
    (O : ValuationSubring K) (hO : ∀ a : k, algebraMap k K a ∈ O) (a0 : ι)
    (hDenNe16 : evalPolynomialAtParams ξ t (F a0) ≠ 0)
    (hu : ∀ a, evalPolynomialAtParams ξ t (F a) / evalPolynomialAtParams ξ t (F a0) ∈ O)
    (hw : ∀ j, O.valuation (evalPolynomialAtParams ξ t (G j) / evalPolynomialAtParams ξ t (F a0)) < 1) : False := by
  classical
  set baseFraction := evalPolynomialAtParams ξ t (F a0) with hValueDef
  set u : ι → K := fun a => evalPolynomialAtParams ξ t (F a) / baseFraction with huEq
  set w : κ → K := fun j => evalPolynomialAtParams ξ t (G j) / baseFraction with hwDef
  set integralXi : Fin n → K := fun i => if ξ i ∈ O then ξ i else (ξ i)⁻¹ with hAuxEq4
  set t' : K := if t ∈ O then t else t⁻¹ with htPrimeDef3
  have hIntegralXiMem : ∀ i, integralXi i ∈ O := fun i => by
    simp only [hAuxEq4]
    split_ifs with h
    exacts [h, (O.mem_or_inv_mem _).resolve_left h]
  have hTPrimeMem : t' ∈ O := by
    simp only [htPrimeDef3]
    split_ifs with h
    exacts [h, (O.mem_or_inv_mem _).resolve_left h]
  set generatorSet : Set K := Set.range u ∪ Set.range w ∪ Set.range integralXi ∪ {t'} with hInvGen
  set A : Subalgebra k K := Algebra.adjoin k generatorSet with hADef
  have hgf : generatorSet.Finite :=
    (((Set.finite_range u).union (Set.finite_range w)).union (Set.finite_range integralXi)).union
      (Set.finite_singleton t')
  have : Algebra.FiniteType k A := by
    rw [← Subalgebra.fg_iff_finiteType, hADef, ← hgf.coe_toFinset]
    exact Subalgebra.fg_adjoin_finset _
  have hASubO : ∀ x ∈ A, x ∈ O := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ((⟨a, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩) | hx
      · exact hu a
      · exact (O.valuation_le_one_iff _).1 (hw j).le
      · exact hIntegralXiMem i
      · rw [Set.mem_singleton_iff.1 hx]; exact hTPrimeMem
    | algebraMap r => exact hO r
    | add x y _ _ hx hy => exact O.add_mem _ _ hx hy
    | mul x y _ _ hx hy => exact O.mul_mem _ _ hx hy
  have hUMem : ∀ a, u a ∈ A := fun a => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, rfl⟩)))
  have hWMem : ∀ j, w j ∈ A := fun j => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
  have hXiOrInvMem : ∀ i, ξ i ∈ A ∨ (ξ i)⁻¹ ∈ A := fun i => by
    have : integralXi i ∈ A := Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
    simp only [hAuxEq4] at this
    split_ifs at this
    exacts [Or.inl this, Or.inr this]
  have htA : t ∈ A ∨ t⁻¹ ∈ A := by
    have : t' ∈ A := Algebra.subset_adjoin (Or.inr rfl)
    simp only [htPrimeDef3] at this
    split_ifs at this
    exacts [Or.inl this, Or.inr this]
  obtain ⟨h, hHMem, hHNeZero, hhx⟩ := exists_common_denominator31 A (exists_fraction_of_coords_or_inv hDataZ A hXiOrInvMem htA)
    (Sum.elim ξ ![t, (aeval ξ Δ)⁻¹, baseFraction, baseFraction⁻¹] : Fin n ⊕ Fin 4 → K)
  let ρ : A →+* O := (A.val.toRingHom).codRestrict O.toSubring (fun x => hASubO x x.2)
  let q : Ideal A := (IsLocalRing.maximalIdeal O).comap ρ
  have : q.IsPrime := Ideal.comap_isPrime _ _
  let φ : ι → A ⧸ q := fun a => Ideal.Quotient.mk q ⟨u a, hUMem a⟩
  have hu0 : (⟨u a0, hUMem a0⟩ : A) = 1 := Subtype.ext (show baseFraction / baseFraction = 1 from div_self hDenNe16)
  have hφ : φ ≠ 0 := by
    intro h0
    have := congrFun h0 a0
    simp only [φ, hu0, map_one, Pi.zero_apply] at this
    exact one_ne_zero this
  obtain ⟨zMap, hzb⟩ := exists_eval_sum_ne_zero_of_reduced (hChartExists (A ⧸ q)) hc hφ
  let z : A →ₐ[k] ℂ := zMap.comp (Ideal.Quotient.mkₐ k q)
  have hzw : ∀ j, z ⟨w j, hWMem j⟩ = 0 := by
    intro j
    have : (⟨w j, hWMem j⟩ : A) ∈ q := by
      change ρ _ ∈ IsLocalRing.maximalIdeal O
      rw [ValuationSubring.valuation_lt_one_iff]
      exact hw j
    simp [z, Ideal.Quotient.eq_zero_iff_mem.2 this]
  obtain ⟨ε, hε, hEpsilonBound⟩ := exists_pos_mul_norm_sq_lt_linear_form_sq (κ := κ) c (fun a => z ⟨u a, hUMem a⟩) B hzb
  have hSubtypeNeZero : (⟨h, hHMem⟩ : A) ≠ 0 := fun h0 => hHNeZero (congrArg Subtype.val h0)
  obtain ⟨z', hZPrimeNonzero, hz'⟩ := hD k A (ι ⊕ κ) ⟨h, hHMem⟩
    (Sum.elim (fun a => (⟨u a, hUMem a⟩ : A)) (fun j => (⟨w j, hWMem j⟩ : A))) z hSubtypeNeZero ε hε
  obtain ⟨R, hRFinite, homR, hR, hHomSpec⟩ := exists_alg_hom_extension_inverting A ⟨h, hHMem⟩ hSubtypeNeZero z' hZPrimeNonzero
  have hxR : ∀ e, (Sum.elim ξ ![t, (aeval ξ Δ)⁻¹, baseFraction, baseFraction⁻¹] : Fin n ⊕ Fin 4 → K) e ∈ R :=
    fun e => hR _ (hhx e)
  have hXiMemR : ∀ i, ξ i ∈ R := fun i => hxR (Sum.inl i)
  have hTMemR : t ∈ R := hxR (Sum.inr 0)
  have hDetInvMemR : (aeval ξ Δ)⁻¹ ∈ R := hxR (Sum.inr 1)
  have hElemMemR : baseFraction ∈ R := hxR (Sum.inr 2)
  have hElemInvMemR : baseFraction⁻¹ ∈ R := hxR (Sum.inr 3)
  obtain ⟨p, hp, hpS⟩ := exists_period_point_of_alg_hom hDataZ R hXiMemR hTMemR hDetInvMemR homR
  set imageElem := homR ⟨baseFraction, hElemMemR⟩ with hInterpDef2
  have hImageNeZero : imageElem ≠ 0 := by
    intro h0
    have h1 : (⟨baseFraction, hElemMemR⟩ * ⟨baseFraction⁻¹, hElemInvMemR⟩ : R) = 1 := Subtype.ext (mul_inv_cancel₀ hDenNe16)
    have := congrArg homR h1
    rw [map_mul, ← hInterpDef2, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have hFractionRepr : ∀ (S : Polynomial (MvPolynomial (Fin n) k))
      (x : K) (hx : x ∈ A), evalPolynomialAtParams ξ t S = x * baseFraction →
      evalAt4 (complexifyPolynomial S) p = z' ⟨x, hx⟩ * imageElem := by
    intro S x hx hS
    rw [← point_eval_eq_eval_complexification, hpS, ← hHomSpec, hInterpDef2, ← map_mul]
    congr 1
    apply Subtype.ext
    simp [coe_subalgebraEval_eq_fractionValue, hS]
  have hFa : ∀ a, evalAt4 (complexifyPolynomial (F a)) p = z' ⟨u a, hUMem a⟩ * imageElem := fun a =>
    hFractionRepr _ _ _ (by simp [huEq, div_mul_cancel₀ _ hDenNe16])
  have hEvalEq : ∀ j, evalAt4 (complexifyPolynomial (G j)) p = z' ⟨w j, hWMem j⟩ * imageElem := fun j =>
    hFractionRepr _ _ _ (by simp [hwDef, div_mul_cancel₀ _ hDenNe16])
  have hbound := hB p hp
  simp only [hFa, hEvalEq] at hbound
  have hsum : ∑ a, c a * (z' ⟨u a, hUMem a⟩ * imageElem) = (∑ a, c a * z' ⟨u a, hUMem a⟩) * imageElem := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hNormSqScale : (normSq2 fun j => z' ⟨w j, hWMem j⟩ * imageElem) = (normSq2 fun j => z' ⟨w j, hWMem j⟩) * ‖imageElem‖ ^ 2 := by
    unfold normSq2
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [norm_mul, mul_pow]
  rw [hsum, hNormSqScale, norm_mul, mul_pow] at hbound
  have hlt := hEpsilonBound (fun a => z' ⟨u a, hUMem a⟩) (fun j => z' ⟨w j, hWMem j⟩)
    (fun a => by simpa using hz' (Sum.inl a)) (fun j => by simpa [hzw] using hz' (Sum.inr j))
  have hW : 0 < ‖imageElem‖ ^ 2 := by positivity
  nlinarith

end ArithmeticCore.Hyperbolic2.PeriodValuationObstruction
